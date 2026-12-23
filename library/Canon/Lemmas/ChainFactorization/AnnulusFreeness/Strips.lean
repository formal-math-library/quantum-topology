/-
Absorbing strips in composites along open boundaries.
-/
import Canon.Lemmas.ChainFactorization.Cellular.PermSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Classes
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface

/-!
# Absorbing strips

A strip of the second cell of a composite, between an outgoing boundary and the node at an
incoming one, is absorbed without a sign: the first cell then has that outgoing boundary.

* `ChainFactorization.chainClass_absorb_strip`: absorbing one strip.
* `ChainFactorization.CellList.chainClass_openGlue_strips`: absorbing all strips of the second cell.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

/-- A relation read from a surface with a unit as coefficient leads to a surface and is an
equation of chains. -/
theorem chainClass_step {l l' : CellList α β} {c : ℤˣ} (hl : l.IsNodal)
    (h : CellRelation d l (c : ℤ) l') :
    chainClass K d l = ((c : ℤ) : K) • chainClass K d l' ∧ l'.IsNodal :=
  ⟨chainClass_eq_smul hl (h.degree_eq c.ne_zero) h, h.isNodal hl c.ne_zero⟩

/-- A block of items of degree zero moves without a sign. -/
theorem chainClass_move_block (pre X Y post : CellList α β) (hX : X.degree d = 0) :
    chainClass K d (pre ++ (X ++ (Y ++ post))) = chainClass K d (pre ++ (Y ++ (X ++ post))) := by
  rw [chainClass_block_swap, hX, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one]
  exact one_smul K (α := SurfaceChains K d α β) _

/-- The signs of exchanging an outgoing boundary and a node and of reversing the node cancel. -/
private theorem koszul_square_mul {M : Type*} [AddCommGroup M] [Module K M] (d : ℤ) (x : M) :
    (((d * -1 * (d * -1)).negOnePow : ℤ) : K) •
      ((d.negOnePow : ℤ) : K) • (1 : K) • (1 : K) • x = x := by
  rw [one_smul, one_smul, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
    Int.negOnePow_even]
  · simp
  · rw [show d * -1 * (d * -1) + d = d * (d + 1) by ring]
    exact Int.even_mul_succ_self d

/-- **Absorbing a strip**: the outgoing boundary takes the place of the far end of the node. -/
theorem chainClass_absorb_strip (pre mid post : CellList α β) {p q b : ℕ} {la lb : Option L}
    {o : Fin β.numOpen}
    (hl : CellList.IsNodal
      (pre ++ (.disc [(p, la), (q, lb)] :: .openOut o p :: (mid ++ .edge q b :: post)))) :
    chainClass K d (pre ++
      (.disc [(p, la), (q, lb)] :: .openOut o p :: (mid ++ .edge q b :: post))) =
        chainClass K d (pre ++ (mid ++ .openOut o b :: post)) ∧
      CellList.IsNodal (pre ++ (mid ++ .openOut o b :: post)) := by
  -- the strip moves to its node
  have e₁ := chainClass_move_block (K := K) (d := d) pre [.disc [(p, la), (q, lb)], .openOut o p]
    mid (.edge q b :: post) (by simp [CellList.degree, CellItem.degree, CellItem.cellDim,
      CellItem.detCount])
  have h₁ := hl.of_perm (l' := pre ++ (mid ++
      (.disc [(p, la), (q, lb)] :: .openOut o p :: .edge q b :: post)))
    (List.Perm.append_left pre (by
      exact (List.perm_append_comm_assoc [_, _] mid (_ :: post))))
  set P := pre ++ mid ++ [CellItem.disc [(p, la), (q, lb)]] with hP
  -- boundary and node change places, the node is reversed, the disc turned
  obtain ⟨e₂, h₂⟩ := chainClass_step (K := K) (d := d)
    (l := P ++ .openOut o p :: .edge q b :: post)
    (by simpa [hP, List.append_assoc] using h₁) (CellRelation.exchange P post _ _)
  obtain ⟨e₃, h₃⟩ := chainClass_step (K := K) (d := d) h₂
    (CellRelation.reverse P (.openOut o p :: post) q b)
  have h₃' : CellList.IsNodal (pre ++ mid ++
      .disc [(p, la), (q, lb)] :: .edge b q :: .openOut o p :: post) := by
    simpa [hP, List.append_assoc] using h₃
  obtain ⟨e₄, h₄⟩ := chainClass_step (K := K) (d := d) (c := 1) h₃'
    (l' := pre ++ mid ++ .disc [(q, lb), (p, la)] :: .edge b q :: .openOut o p :: post) (by
      have hr := CellRelation.rotate (d := d) (pre ++ mid) (.edge b q :: .openOut o p :: post)
        (p, la) [(q, lb)]
      simpa [CellItem.rotationSign] using hr)
  -- the slots of the strip are no other ends
  have hn := h₄.nodup_ends
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, CellItem.ends,
    List.nodup_append, List.nil_append, List.cons_append, List.nodup_cons, List.mem_append,
    List.mem_cons, not_or] at hn
  have hb : b ≠ p := hn.2.1.1.2.1
  have hfix : ∀ B : CellList α β, p ∉ (B.map CellItem.ends).flatten →
      B.map (CellItem.mapEnds fun x => if x = p then b else x) = B := by
    intro B hB
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id B)
    have hx' : p ∉ x.ends := fun h => hB (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, h⟩)
    cases x <;> simp [CellItem.ends] at hx' <;> simp [CellItem.mapEnds, Ne.symm, hx', eq_comm]
  have hres : ((pre ++ mid ++ .openOut o p :: post : CellList α β).map
      (CellItem.mapEnds fun x => if x = p then b else x)) =
        pre ++ (mid ++ .openOut o b :: post) := by
    rw [List.map_append, List.map_append, List.map_cons, hfix pre, hfix mid, hfix post]
    · simp [CellItem.mapEnds]
    all_goals intro hp
    · exact hn.2.1.2.2.1 hp
    · exact hn.2.2 _ (Or.inr hp) p (by simp) rfl
    · exact hn.2.2 _ (Or.inl hp) p (by simp) rfl
  obtain ⟨e₅, h₅⟩ := chainClass_step (K := K) (d := d) (c := 1) h₄
    (l' := pre ++ (mid ++ .openOut o b :: post)) (by
      have ha := CellRelation.absorbBivalent (d := d) (pre ++ mid) (.openOut o p :: post) q p b
        lb la hb
      rw [hres] at ha
      simpa using ha)
  refine ⟨?_, h₅⟩
  simp only [hP, List.append_assoc, List.cons_append, List.nil_append,
    Units.val_one, Int.cast_one] at e₁ e₂ e₃ e₄ e₅ ⊢
  rw [e₁, e₂, e₃, e₄, e₅]
  simp only [CellItem.degree, CellItem.cellDim, CellItem.detCount, zero_add]
  exact koszul_square_mul (K := K) (M := SurfaceChains K d α β) d _

namespace CellList

/-- A strip of a cell: an incoming boundary `i`, an outgoing one `o`, and their slots. -/
abbrev Strip (β γ : OpenClosedBoundary L) : Type := Fin β.numOpen × Fin γ.numOpen × ℕ × ℕ

/-- The items of a strip. -/
def stripItems : Strip β γ → CellList β γ := fun (i, o, p, q) =>
  [.disc [(p, some (γ.src o)), (q, some (γ.tgt o))], .openOut o p, .openIn i q]

/-- The items of the second cell without its strips are glued; an outgoing boundary of the first
cell at a strip becomes the one of the strip. -/
def routeItem (σ : Fin β.numOpen → Option (Fin γ.numOpen)) (s : Fin β.numOpen → Option ℕ) :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
      Option (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen))
  | .openOut i b =>
    match σ i with
    | some o => some (.openOut o (2 * b))
    | none => glueLeftItem s (.openOut i b)
  | x => glueLeftItem s x

/-- The outgoing boundaries at the strips `S`, given those at other ones. -/
def routeTable (σ : Fin β.numOpen → Option (Fin γ.numOpen)) :
    List (Strip β γ) → Fin β.numOpen → Option (Fin γ.numOpen)
  | [] => σ
  | z :: S => routeTable (Function.update σ z.1 (some z.2.1)) S

/-- Routing agrees for tables that agree at the outgoing boundaries of the items. -/
theorem filterMap_routeItem_congr {σ σ' : Fin β.numOpen → Option (Fin γ.numOpen)}
    (s : Fin β.numOpen → Option ℕ) (l : CellList α β)
    (h : ∀ i b, CellItem.openOut i b ∈ l → σ i = σ' i) :
    l.filterMap (routeItem σ s) = l.filterMap (routeItem (γ := γ) σ' s) := by
  refine List.filterMap_congr fun x hx => ?_
  cases x with
  | openOut i b => simp only [routeItem, h i b hx]
  | _ => rfl

/-- An outgoing boundary of a surface occurs at one place. -/
theorem IsNodal.exists_split_openOut {l : CellList α β} (hl : l.IsNodal) (i : Fin β.numOpen) :
    ∃ l₁ l₂ b, l = l₁ ++ .openOut i b :: l₂ ∧ (∀ c, CellItem.openOut i c ∉ l₁) ∧
      ∀ c, CellItem.openOut i c ∉ l₂ := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hl.openOut_perm.mem_iff.2 (List.mem_finRange i))
  obtain ⟨x, hx, hxz⟩ := List.mem_filterMap.1 hz
  cases x <;> simp [CellItem.openOutIndex] at hxz
  subst hxz
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  have hn := hl.openOut_perm.nodup_iff.2 (List.nodup_finRange _)
  simp only [List.filterMap_append, List.filterMap_cons, CellItem.openOutIndex, List.map_append,
    List.map_cons, List.nodup_append, List.nodup_cons] at hn
  refine ⟨l₁, l₂, _, rfl, fun c hc => ?_, fun c hc => ?_⟩
  · exact hn.2.2 _ (List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨_, hc, rfl⟩, rfl⟩) _
      List.mem_cons_self rfl
  · exact hn.2.1.1 (List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨_, hc, rfl⟩, rfl⟩)

/-- Absorbing strips from a composite in which strips already routed are absorbed. -/
theorem chainClass_absorb_strips {l : CellList α β} (hl : l.IsNodal)
    (s : Fin β.numOpen → Option ℕ) (A : CellList α γ) :
    ∀ (S : List (Strip β γ)) (σ : Fin β.numOpen → Option (Fin γ.numOpen)),
      (S.map (·.1)).Nodup → (∀ z ∈ S, σ z.1 = none) → (∀ z ∈ S, s z.1 = some z.2.2.2) →
      IsNodal (A ++ ((S.flatMap stripItems).filterMap (glueRightItem (α := α)) ++
        l.filterMap (routeItem σ s))) →
      chainClass K d (A ++ ((S.flatMap stripItems).filterMap (glueRightItem (α := α)) ++
          l.filterMap (routeItem σ s))) =
        chainClass K d (A ++ l.filterMap (routeItem (routeTable σ S) s)) ∧
        IsNodal (A ++ l.filterMap (routeItem (routeTable σ S) s)) := by
  intro S
  induction S with
  | nil => exact fun σ _ _ _ hs => ⟨rfl, hs⟩
  | cons z S ih =>
    obtain ⟨i, o, p, q⟩ := z
    intro σ hnd hσ hq hs
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hσi : σ i = none := hσ _ List.mem_cons_self
    have hqi : s i = some q := hq _ List.mem_cons_self
    obtain ⟨l₁, l₂, b, hsplit, h₁, h₂⟩ := hl.exists_split_openOut i
    set σ' := Function.update σ i (some o) with hσ'
    have e₁ : l₁.filterMap (routeItem σ' s) = l₁.filterMap (routeItem (γ := γ) σ s) :=
      filterMap_routeItem_congr s l₁ fun j c hj => by
        rw [hσ', Function.update_of_ne (fun e : j = i => h₁ c (e ▸ hj))]
    have e₂ : l₂.filterMap (routeItem σ' s) = l₂.filterMap (routeItem (γ := γ) σ s) :=
      filterMap_routeItem_congr s l₂ fun j c hj => by
        rw [hσ', Function.update_of_ne (fun e : j = i => h₂ c (e ▸ hj))]
    have hlist : A ++ ((((i, o, p, q) :: S).flatMap stripItems).filterMap
          (glueRightItem (α := α)) ++ l.filterMap (routeItem σ s)) =
        A ++ (CellItem.disc [(2 * p + 1, some (γ.src o)), (2 * q + 1, some (γ.tgt o))] ::
          CellItem.openOut o (2 * p + 1) ::
          (((S.flatMap stripItems).filterMap glueRightItem ++ l₁.filterMap (routeItem σ s)) ++
            CellItem.edge (2 * q + 1) (2 * b) :: l₂.filterMap (routeItem σ s))) := by
      simp [hsplit, stripItems, glueRightItem, routeItem, hσi, glueLeftItem, hqi,
        List.filterMap_cons]
    rw [hlist] at hs ⊢
    obtain ⟨e, hs'⟩ := chainClass_absorb_strip (K := K) (d := d) _ _ _ hs
    have hlist' : A ++ (((S.flatMap stripItems).filterMap glueRightItem ++
          l₁.filterMap (routeItem σ s)) ++
            CellItem.openOut o (2 * b) :: l₂.filterMap (routeItem σ s)) =
        A ++ ((S.flatMap stripItems).filterMap (glueRightItem (α := α)) ++
          l.filterMap (routeItem σ' s)) := by
      rw [hsplit, List.filterMap_append, List.filterMap_cons, e₁, e₂]
      simp [routeItem, hσ', List.append_assoc]
    rw [hlist'] at e hs'
    rw [e]
    exact ih σ' hnd.2 (fun z hz => by
        rw [hσ', Function.update_of_ne (fun h : z.1 = i => hnd.1 (h ▸ List.mem_map_of_mem hz))]
        exact hσ z (List.mem_cons_of_mem _ hz))
      (fun z hz => hq z (List.mem_cons_of_mem _ hz)) hs'

/-- **Gluing with strips**: a composite along open boundaries is, as a chain, the one in which all
strips of the second cell are absorbed. -/
theorem chainClass_openGlue_strips (hβ : β.numClosed = 0) {l : CellList α β} (hl : l.IsNodal)
    {X : CellList β γ} {S : List (Strip β γ)} (hr : IsNodal (X ++ S.flatMap stripItems)) :
    chainClass K d (openGlue l (X ++ S.flatMap stripItems)) =
        chainClass K d (X.filterMap glueRightItem ++ l.filterMap
          (routeItem (routeTable (fun _ => none) S) (inSlot (X ++ S.flatMap stripItems)))) ∧
      IsNodal (X.filterMap glueRightItem ++ l.filterMap
        (routeItem (routeTable (fun _ => none) S) (inSlot (X ++ S.flatMap stripItems)))) := by
  have hroute : l.filterMap (routeItem (fun _ => none) (inSlot (X ++ S.flatMap stripItems))) =
      l.filterMap (glueLeftItem (γ := γ) (inSlot (X ++ S.flatMap stripItems))) :=
    List.filterMap_congr fun x _ => by cases x <;> rfl
  have h := hl.openGlue hβ hr
  have hnd : (S.map (·.1)).Nodup := by
    have hn := hr.openIn_perm.nodup_iff.2 (List.nodup_finRange _)
    rw [List.filterMap_append, List.map_append] at hn
    have hS := List.Nodup.of_append_right hn
    simpa [stripItems, List.filterMap_flatMap, CellItem.openInIndex, List.map_flatMap,
      List.filterMap_cons, ← List.map_eq_flatMap, Function.comp_def] using hS
  have key := chainClass_absorb_strips (K := K) (d := d) hl (inSlot (X ++ S.flatMap stripItems))
    (X.filterMap glueRightItem) S (fun _ => none) hnd (fun _ _ => rfl) (fun z hz =>
      hr.inSlot_eq (List.mem_append_right _ (List.mem_flatMap.2 ⟨z, hz, by simp [stripItems]⟩))) (by
      rw [hroute]
      simpa [openGlue, List.append_assoc] using h)
  rw [hroute] at key
  simpa [openGlue, List.append_assoc] using key

end CellList

end ChainFactorization
