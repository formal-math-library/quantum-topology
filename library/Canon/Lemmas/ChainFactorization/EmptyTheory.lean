/-
The open–closed theory of the zero category.
-/
import Canon.ChainFactorization.FieldTheory
import Canon.ChainFactorization.OpenCategory

/-!
# The theory concentrated at the empty boundary type

The open–closed theory of the Calabi–Yau category with all complexes of morphisms zero: its value
is the ground field at the empty boundary type and zero elsewhere, the empty surface acts by `1`
and every other surface by `0`.  It is an example of an open–closed theory for every set of branes
and every dimension, and restricts to an open one.
-/

universe w u

noncomputable section

namespace ChainFactorization.EmptyTheory

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct
open CellList (boundaryChain glueChain)

section Count

variable {L : Type u} {α β γ α' β' : OpenClosedBoundary L}

/-- The items that gluing keeps: discs and the annuli of the outgoing boundary. -/
def keep {W W' CI OI OO : Type} : CellItem L (W ⊕ W') CI OI OO → Bool
  | .freeDisc _ => true
  | .disc _ => true
  | .annulus (.inl _) _ => true
  | _ => false

/-- A surface with an item has a disc or an annulus. -/
theorem exists_component {l : CellList α β} (hl : l.IsNodal) (h : l ≠ []) :
    ∃ x ∈ l, (∃ a, x = .freeDisc a) ∨ (∃ w, x = .disc w) ∨ ∃ c w, x = .annulus c w := by
  by_contra hne
  push Not at hne
  have hw : l.slots = [] := by
    rw [CellList.slots, List.map_eq_nil_iff, List.flatMap_eq_nil_iff]
    intro x hx
    cases x with
    | disc w => exact absurd rfl ((hne _ hx).2.1 w)
    | annulus c w => exact absurd rfl ((hne _ hx).2.2 c w)
    | _ => rfl
  have he := hl.ends_perm
  rw [hw, List.perm_nil, List.flatMap_eq_nil_iff] at he
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l h
  have hx' := he x hx
  cases x with
  | freeDisc a => exact (hne _ hx).1 a rfl
  | disc w => exact (hne _ hx).2.1 w rfl
  | annulus c w => exact (hne _ hx).2.2 c w rfl
  | _ => simp [CellItem.ends] at hx'

/-- An empty list is a surface only between empty boundary types. -/
theorem boundary_eq_zero_of_nil (h : CellList.IsNodal (α := α) (β := β) []) :
    α.numClosed = 0 ∧ α.numOpen = 0 ∧ β.numClosed = 0 ∧ β.numOpen = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h.closedIn_perm.length_eq.symm
  · simpa using h.openIn_perm.length_eq.symm
  · simpa using h.annulus_perm.length_eq.symm
  · simpa using h.openOut_perm.length_eq.symm

theorem keep_modifyWord {W W' CI OI OO : Type}
    (f : List (ℕ × Option L) → List (ℕ × Option L)) (x : CellItem L (W ⊕ W') CI OI OO) :
    keep (x.modifyWord f) = keep x := by
  cases x with
  | annulus c w => cases c <;> rfl
  | _ => rfl

theorem closedInIndex_of_keep {W W' CI OI OO : Type} {x : CellItem L (W ⊕ W') CI OI OO}
    (h : keep x = true) : x.closedInIndex = none := by
  cases x <;> first | rfl | simp [keep] at h

theorem exists_keep_insertAfter {W W' CI OI OO : Type} (d : ℤ) (x : ℕ)
    (B : List (ℕ × Option L)) {g : List (CellItem L (W ⊕ W') CI OI OO)}
    (h : ∃ y ∈ g, keep y = true) : ∃ y ∈ (insertAfter d x B g).2, keep y = true := by
  induction g with
  | nil => simp at h
  | cons z g ih =>
    obtain ⟨y, hy, hk⟩ := h
    rw [insertAfter]
    split
    · next i hi =>
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, List.mem_cons_self, by rw [keep_modifyWord, hk]⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, hk⟩
    · next hi =>
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨y, List.mem_cons_self, hk⟩
      · obtain ⟨y', hy', hk'⟩ := ih ⟨y, hy, hk⟩
        exact ⟨y', List.mem_cons_of_mem _ hy', hk'⟩

theorem exists_keep_glueClosed (d : ℤ) (g₀ : List (CellList.PairItem α β γ)) (c : Fin β.numClosed)
    {t : ℤ × List (CellList.PairItem α β γ)} (h : ∃ y ∈ t.2, keep y = true)
    {t' : ℤ × List (CellList.PairItem α β γ)} (ht : t' ∈ CellList.glueClosed d g₀ c t) :
    ∃ y ∈ t'.2, keep y = true := by
  obtain ⟨y, hy, hk⟩ := h
  set pre := t.2.takeWhile fun x => x.annulusIndex != some (.inr c) with hpre
  rw [CellList.glueClosed, ← hpre] at ht
  split at ht
  · next s cc first rest post hs hdrop =>
    obtain ⟨pieces, -, rfl⟩ := List.mem_map.1 ht
    have hd : t.2.dropWhile (fun x => x.annulusIndex != some (.inr c)) =
        .annulus cc (first :: rest) :: post := by
      rw [← hdrop]
      conv_rhs => rw [← List.takeWhile_append_dropWhile (l := t.2)
        (p := fun x => x.annulusIndex != some (.inr c)), ← hpre, List.drop_left]
    have hcc : cc = .inr c := by
      have h' := List.head?_dropWhile_not
        (fun x : CellList.PairItem α β γ => x.annulusIndex != some (.inr c)) t.2
      rw [hd] at h'
      have h'' : (some cc != some (Sum.inr c)) = false := h'
      have h₃ : (some cc == some (Sum.inr c : Fin γ.numClosed ⊕ Fin β.numClosed)) = true :=
        (Bool.not_eq_false' _).mp h''
      cases cc with
      | inl a => exact absurd h₃ Bool.false_ne_true
      | inr a => exact congrArg Sum.inr (beq_iff_eq.1 (show (a == c) = true from h₃))
    have hy' : y ∈ pre ++ post := by
      rw [← List.takeWhile_append_dropWhile (l := t.2)
        (p := fun x => x.annulusIndex != some (.inr c)), ← hpre, hd, hcc] at hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      rcases hy with hy | rfl | hy
      · exact .inl hy
      · simp [keep] at hk
      · exact .inr hy
    have hins : ∀ (bs : List (ℕ × List (ℕ × Option L))) (e : ℤ),
        ∃ z ∈ (bs.foldr (fun b acc => ((acc.1 + (insertAfter d b.1 b.2 acc.2).1),
          (insertAfter d b.1 b.2 acc.2).2)) (e, pre ++ post)).2, keep z = true := by
      intro bs e
      induction bs with
      | nil => exact ⟨y, hy', hk⟩
      | cons b bs ih => exact exists_keep_insertAfter d _ _ ih
    obtain ⟨z, hz, hkz⟩ := hins _ _
    exact ⟨_, List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, by
      rw [closedInIndex_of_keep hkz]; rfl⟩, rfl⟩, by rw [keep_modifyWord, hkz]⟩
  · simp at ht

/-- No term of a composite is empty unless both surfaces are. -/
theorem glueTerms_ne_nil (d : ℤ) {l : CellList α β} (hl : l.IsNodal) {r : CellList β γ}
    (hr : r.IsNodal) (h : ¬ (l = [] ∧ r = [])) {t : ℤ × CellList α γ}
    (ht : t ∈ CellList.glueTerms d l r) : t.2 ≠ [] := by
  have h₀ : ∃ y ∈ CellList.pairList l r, keep y = true := by
    by_cases hr0 : r = []
    · have hl0 : l ≠ [] := fun e => h ⟨e, hr0⟩
      obtain ⟨x, hx, hx'⟩ := exists_component hl hl0
      have hβ := (boundary_eq_zero_of_nil (hr0 ▸ hr)).1
      refine ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
      rcases hx' with ⟨a, rfl⟩ | ⟨w, rfl⟩ | ⟨c, w, rfl⟩
      · simp [CellItem.mapSlots, CellItem.mapIndex, keep]
      · simp [CellItem.mapSlots, CellItem.mapIndex, keep]
      · exact absurd c.isLt (by omega)
    · obtain ⟨x, hx, hx'⟩ := exists_component hr hr0
      refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
      rcases hx' with ⟨a, rfl⟩ | ⟨w, rfl⟩ | ⟨c, w, rfl⟩ <;>
        simp [CellItem.mapSlots, CellItem.mapIndex, keep]
  have h₁ : ∃ y ∈ CellList.joinOpen (CellList.pairList l r), keep y = true := by
    obtain ⟨y, hy, hk⟩ := h₀
    refine ⟨y, List.mem_filterMap.2 ⟨y, hy, ?_⟩, hk⟩
    cases y <;> simp_all [keep]
  have hfold : ∀ (cs : List (Fin β.numClosed)) (ts : List (ℤ × List (CellList.PairItem α β γ))),
      (∀ t ∈ ts, ∃ y ∈ t.2, keep y = true) →
      ∀ t ∈ cs.foldl (fun ts c => ts.flatMap (CellList.glueClosed d (CellList.pairList l r) c)) ts,
        ∃ y ∈ t.2, keep y = true := by
    intro cs
    induction cs with
    | nil => exact fun ts hts => hts
    | cons c cs ih =>
      refine fun ts hts => ih _ fun t ht => ?_
      obtain ⟨t₀, ht₀, ht⟩ := List.mem_flatMap.1 ht
      exact exists_keep_glueClosed d _ c (hts t₀ ht₀) ht
  rw [CellList.glueTerms, List.mem_map] at ht
  obtain ⟨t, ht, rfl⟩ := ht
  obtain ⟨y, hy, hk⟩ := hfold _ _ (fun t ht => by
    obtain rfl := List.mem_singleton.1 ht
    exact h₁) t ht
  intro he
  have hlow := List.filterMap_eq_nil_iff.1 he y hy
  cases y <;> try simp [keep] at hk
  · simp [CellList.lowerItem] at hlow
  · simp [CellList.lowerItem] at hlow
  · next c w => cases c <;> simp_all [CellList.lowerItem, keep]

/-- No term of the boundary of a cell is empty. -/
theorem boundaryTerms_ne_nil (d : ℤ) (l : CellList α β) {t : ℤ × CellList α β}
    (ht : t ∈ CellList.boundaryTerms d l) : t.2 ≠ [] := by
  rw [CellList.boundaryTerms] at ht
  generalize l.map (CellItem.mapSlots (· + 2)) = g at ht
  induction g generalizing t with
  | nil => simp [CellList.splitList] at ht
  | cons x g ih =>
    simp only [CellList.splitList, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨t, ht, rfl⟩ | ⟨t, -, rfl⟩
    · intro e
      obtain ⟨e, -⟩ := List.append_eq_nil_iff.1 e
      cases x with
      | disc w =>
        obtain ⟨⟨P, B, R⟩, -, hc⟩ := List.mem_filterMap.1 ht
        dsimp only at hc
        split at hc
        · obtain rfl := Option.some.inj hc; exact List.cons_ne_nil _ _ e
        · exact nomatch hc
      | annulus c w =>
        rcases List.mem_append.1 ht with ht | ht <;>
        · obtain ⟨⟨P, B, R⟩, -, hc⟩ := List.mem_filterMap.1 ht
          dsimp only at hc
          split at hc
          · obtain rfl := Option.some.inj hc; exact List.cons_ne_nil _ _ e
          · exact nomatch hc
      | _ => simp [CellItem.splitTerms] at ht
    · simp

open Classical in
/-- The value `1` on the empty surface and `0` on the others respects the relations. -/
theorem respectsRelations_count (K : Type w) [Field K] [CharZero K] (d : ℤ) :
    RespectsRelations K d fun l : CellList α β => if l = [] then (1 : K) else 0 := by
  intro l c l' hs h
  have key : (l = [] ↔ l' = []) ∧ (l = [] → c = 1) ∨ l ≠ [] ∧ c = 0 := by
    cases h with
    | rename l f => exact .inl ⟨by simp, fun _ => rfl⟩
    | exchange pre post x y => exact .inl ⟨by simp, by simp⟩
    | rotate pre post a t => exact .inl ⟨by simp, by simp⟩
    | reverse pre post a b => exact .inl ⟨by simp, by simp⟩
    | absorbBivalent pre post a b y la lb hy =>
      refine .inl ⟨⟨by simp, fun he => absurd ?_ hy⟩, by simp⟩
      obtain ⟨rfl, rfl⟩ : pre = [] ∧ post = [] := by simpa using he
      have h' : [y, a].Perm [a, b] := by
        simpa [CellList.slots, CellItem.word, CellItem.ends] using hs.ends_perm
      exact List.singleton_perm_singleton.1
        ((List.perm_cons a).1 ((List.Perm.swap y a []).trans h'))
    | absorbUnit pre post a b la lb q r hla hlast => exact .inl ⟨by simp, by simp⟩
    | absorbUnitPair pre post a b x lb hlb => exact .inl ⟨by simp, by simp⟩
    | unitAtDisc pre post a b la lb w hw hla hlast => exact .inr ⟨by simp, rfl⟩
    | unitAtAnnulus pre post a b la lb c v w hv hla hlast => exact .inr ⟨by simp, rfl⟩
  rcases key with ⟨he, h1⟩ | ⟨hne, h0⟩
  · by_cases hl : l = []
    · subst hl
      obtain rfl := he.1 rfl
      exact ⟨fun _ _ => by simp [h1 rfl], fun hn => absurd ⟨hs, rfl⟩ hn⟩
    · exact ⟨fun _ _ => by simp [hl, mt he.2 hl], fun _ => by simp [hl]⟩
  · exact ⟨fun _ _ => by simp [hne, h0], fun _ => by simp [hne]⟩

variable (K : Type w) [Field K] [CharZero K] (d : ℤ)

/-- The coefficient of the empty surface in a chain. -/
def count (α β : OpenClosedBoundary L) : SurfaceChains K d α β →ₗ[K] K :=
  open Classical in
  liftChains (fun l => if l = [] then (1 : K) else 0) (respectsRelations_count K d)

variable {K d}

theorem count_chainClass {l : CellList α β} (hl : l.IsNodal) :
    count K d α β (chainClass K d l) = open Classical in if l = [] then 1 else 0 :=
  liftChains_chainClass _ hl

theorem count_eq_zero (h : ¬ (α.numClosed = 0 ∧ α.numOpen = 0 ∧ β.numClosed = 0 ∧ β.numOpen = 0))
    (x : SurfaceChains K d α β) : count K d α β x = 0 := by
  refine DFunLike.congr_fun (g := 0) (surfaceChains_ext fun l hl => ?_) x
  rw [count_chainClass hl, if_neg]
  · rfl
  · rintro rfl
    exact h (boundary_eq_zero_of_nil hl)

theorem count_eq_zero_of_degree {p : ℤ} (hp : p ≠ 0) {x : SurfaceChains K d α β}
    (hx : x ∈ chainsOfDegree K d α β p) : count K d α β x = 0 :=
  (Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree (count K d α β) ⊥ (fun l hl e => by
    rw [Submodule.mem_bot, count_chainClass hl, if_neg]
    rintro rfl
    exact hp (by simpa [CellList.degree] using e.symm)) hx)

theorem count_boundary (x : SurfaceChains K d α β) :
    count K d α β (boundaryChain K d α β x) = 0 := by
  refine DFunLike.congr_fun (f := count K d α β ∘ₗ boundaryChain K d α β) (g := 0)
    (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply, boundaryChain_chainClass hl, CellList.boundarySum,
    map_signedSum_chainClass _ (g := fun _ => (0 : K)) fun t ht => ?_]
  · simp [signedSum]
  · rw [count_chainClass (CellList.isNodal_boundaryTerms d hl ht).1,
      if_neg (boundaryTerms_ne_nil d l ht)]

theorem count_comp (x : SurfaceChains K d α β) (y : SurfaceChains K d β γ) :
    count K d α γ (glueChain K d α β γ x y) = count K d α β x * count K d β γ y := by
  refine DFunLike.congr_fun (f := count K d α γ ∘ₗ glueChain K d α β γ x)
    (g := count K d α β x • count K d β γ) (surfaceChains_ext fun r hr => ?_) y
  refine DFunLike.congr_fun (f := count K d α γ ∘ₗ (glueChain K d α β γ).flip (chainClass K d r))
    (g := count K d β γ (chainClass K d r) • count K d α β)
    (surfaceChains_ext fun l hl => ?_) x |>.trans (by simp [mul_comm])
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [glueChain_chainClass hl hr, count_chainClass hl, count_chainClass hr, CellList.glueSum]
  by_cases h : l = [] ∧ r = []
  · obtain ⟨rfl, rfl⟩ := h
    have hβ := (boundary_eq_zero_of_nil hr).1
    have hc : List.finRange β.numClosed = [] := List.eq_nil_of_length_eq_zero (by simp [hβ])
    have hterms : CellList.glueTerms d ([] : CellList α β) ([] : CellList β γ) = [(0, [])] := by
      simp [CellList.glueTerms, hc, CellList.pairList, CellList.joinOpen]
    rw [map_signedSum_chainClass _ (g := fun _ => (1 : K)) fun t ht => ?_, hterms]
    · simp [signedSum]
    · rw [count_chainClass (CellList.isNodal_glueTerms hl hr d ht)]
      rw [hterms, List.mem_singleton] at ht
      simp [ht]
  · rw [map_signedSum_chainClass _ (g := fun _ => (0 : K)) fun t ht => ?_]
    · rcases not_and_or.1 h with e | e <;> simp [signedSum, e]
    · rw [count_chainClass (CellList.isNodal_glueTerms hl hr d ht),
        if_neg (glueTerms_ne_nil d hl hr h ht)]

theorem count_union (x : SurfaceChains K d α β) (y : SurfaceChains K d α' β') :
    count K d _ _ (CellList.unionChains K d α β α' β' x y) =
      count K d α β x * count K d α' β' y := by
  refine DFunLike.congr_fun (f := count K d _ _ ∘ₗ CellList.unionChains K d α β α' β' x)
    (g := count K d α β x • count K d α' β') (surfaceChains_ext fun r hr => ?_) y
  refine DFunLike.congr_fun
    (f := count K d _ _ ∘ₗ (CellList.unionChains K d α β α' β').flip (chainClass K d r))
    (g := count K d α' β' (chainClass K d r) • count K d α β)
    (surfaceChains_ext fun l hl => ?_) x |>.trans (by simp [mul_comm])
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [CellList.unionChains_chainClass, count_chainClass (hl.disjointUnion hr),
    count_chainClass hl, count_chainClass hr]
  by_cases h₁ : l = [] <;> by_cases h₂ : r = [] <;>
    simp [h₁, h₂, CellList.disjointUnion, CellList.union]

/-- An identification of empty boundary types is the empty surface. -/
theorem count_relabel (h : α.numClosed = 0 ∧ α.numOpen = 0) (e : BoundaryIso α β) :
    count K d α β (surfaceRelabel K d e) = 1 := by
  rw [surfaceRelabel, count_chainClass (isNodal_relabelling_iso e), if_pos]
  rw [CellList.relabelling, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    List.flatMap_eq_nil_iff]
  exact ⟨fun o => absurd o.isLt (by omega), fun c => absurd c.isLt (by omega)⟩

end Count

section Theory

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- Whether an object has no boundaries. -/
def IsBare (X : OpenClosed K d L) : Prop := X.boundary.numClosed = 0 ∧ X.boundary.numOpen = 0

open Classical in
/-- The values: the field at the empty boundary type, zero elsewhere. -/
def values (X : OpenClosed K d L) : Submodule K K := if IsBare K d L X then ⊤ else ⊥

variable {K d L} {X Y Z : OpenClosed K d L}

theorem eq_zero_of_not (h : ¬ IsBare K d L X) (x : values K d L X) : (x : K) = 0 := by
  have hx := x.2
  simp only [values, if_neg h, Submodule.mem_bot] at hx
  exact hx

theorem mem_values_of (h : IsBare K d L X) (x : K) : x ∈ values K d L X := by
  simp [values, h]

theorem isBare_tensorObj :
    IsBare K d L (tensorObj (R := K) X Y) ↔ IsBare K d L X ∧ IsBare K d L Y := by
  show X.boundary.numClosed + Y.boundary.numClosed = 0 ∧
    X.boundary.numOpen + Y.boundary.numOpen = 0 ↔ _
  simp only [IsBare]
  omega

theorem count_mul_mem (φ : X ⟶ Y) (x : K) :
    count K d X.boundary Y.boundary φ * x ∈ values K d L Y := by
  by_cases h : IsBare K d L Y
  · exact mem_values_of h _
  · rw [count_eq_zero (fun h' => h h'.2.2) φ, zero_mul]
    exact Submodule.zero_mem _

theorem mul_mem (x : values K d L X) (y : values K d L Y) :
    (x : K) * y ∈ values K d L (tensorObj (R := K) X Y) := by
  by_cases h : IsBare K d L (tensorObj (R := K) X Y)
  · exact mem_values_of h _
  · rcases not_and_or.1 (mt isBare_tensorObj.2 h) with h | h <;> simp [eq_zero_of_not h]

variable (K d L)

/-- Degree zero is everything, the other degrees are zero. -/
def grading (X : OpenClosed K d L) (n : ℤ) : Submodule K (values K d L X) :=
  if n = 0 then ⊤ else ⊥

theorem eq_zero_of_mem {X : OpenClosed K d L} {n : ℤ} {x : values K d L X}
    (hx : x ∈ grading K d L X n) : n = 0 ∨ x = 0 := by
  by_cases h : n = 0
  · exact .inl h
  · exact .inr (by simpa [grading, h] using hx)

theorem mem_grading_zero {X : OpenClosed K d L} (x : values K d L X) :
    x ∈ grading K d L X 0 := by
  simp [grading]

/-- The decomposition into the one degree. -/
@[instance_reducible]
def decomposition (X : OpenClosed K d L) : DirectSum.Decomposition (grading K d L X) where
  decompose' x := DirectSum.of (fun n => grading K d L X n) 0 ⟨x, by simp [grading]⟩
  left_inv x := by simp
  right_inv z := by
    refine DirectSum.ext fun n => Subtype.ext ?_
    by_cases h : n = 0
    · subst h
      rw [DirectSum.of_eq_same]
      induction z using DirectSum.induction_on with
      | zero => simp
      | of i x =>
        by_cases hi : i = 0
        · subst hi; simp
        · rcases eq_zero_of_mem K d L x.2 with h | h
          · exact absurd h hi
          · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)]
            simpa using h
      | add a b ha hb =>
        simp only [map_add, DirectSum.add_apply, Submodule.coe_add] at ha hb ⊢
        rw [← ha, ← hb]
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      rcases eq_zero_of_mem K d L (z n).2 with h' | h'
      · exact absurd h' h
      · simpa using h'.symm

/-- The action of chains: the coefficient of the empty surface. -/
def action {X Y : OpenClosed K d L} : (X ⟶ Y) →ₗ[K] values K d L X →ₗ[K] values K d L Y :=
  LinearMap.mk₂ K (fun φ x => ⟨count K d X.boundary Y.boundary φ * x, count_mul_mem φ x⟩)
    (fun φ φ' x => Subtype.ext (by
      show count K d _ _ (φ + φ') * (x : K) = _
      rw [map_add, add_mul]; rfl))
    (fun r φ x => Subtype.ext (by
      show count K d _ _ (r • φ) * (x : K) = _
      rw [map_smul, smul_eq_mul, mul_assoc]; rfl))
    (fun φ x y => Subtype.ext (by simp [mul_add]))
    (fun r φ x => Subtype.ext (by simp [mul_left_comm]))

/-- The product of two values. -/
def product (X Y : OpenClosed K d L) :
    values K d L X ⊗[K] values K d L Y →ₗ[K] values K d L (tensorObj (R := K) X Y) :=
  TensorProduct.lift (LinearMap.mk₂ K (fun x y => ⟨(x : K) * y, mul_mem x y⟩)
    (fun x x' y => Subtype.ext (by simp [add_mul]))
    (fun r x y => Subtype.ext (by simp [mul_assoc]))
    (fun x y y' => Subtype.ext (by simp [mul_add]))
    (fun r x y => Subtype.ext (by simp [mul_left_comm])))

/-- The functor: the field at the empty boundary type, zero elsewhere, in degree zero. -/
def functor : LeftModule.{u, u, u, u} K (OpenClosed K d L) where
  obj X := ModuleCat.of K (values K d L X)
  deg := grading K d L
  decomposition := decomposition K d L
  d _ := 0
  d_mem _ := Submodule.zero_mem _
  d_d _ := rfl
  act := action K d L
  act_mem {a a' p q φ x} hφ hx := by
    rcases eq_zero_of_mem K d L hx with rfl | rfl
    · by_cases hp : p = 0
      · subst hp; simp [grading]
      · have e : action K d L φ x = 0 :=
          Subtype.ext (by
            show count K d _ _ φ * (x : K) = 0
            rw [count_eq_zero_of_degree hp hφ, zero_mul])
        exact e ▸ Submodule.zero_mem _
    · rw [map_zero]; exact Submodule.zero_mem _
  d_act {a a' p φ} x hφ := by
    refine Subtype.ext ?_
    show (0 : K) = count K d _ _ (boundaryChain K d _ _ φ) * (x : K) + _
    rw [count_boundary]
    simp
  act_id {a} x := Subtype.ext (by
    show count K d _ _ (surfaceId K d a.boundary) * (x : K) = x
    by_cases h : IsBare K d L a
    · rw [← surfaceRelabel_refl, count_relabel h, one_mul]
    · simp [eq_zero_of_not h x])
  act_comp φ ψ x := Subtype.ext (by
    show count K d _ _ (glueChain K d _ _ _ φ ψ) * (x : K) =
      count K d _ _ ψ * (count K d _ _ φ * x)
    rw [count_comp]; ring)
  μ := product K d L
  μ_mem {a a' p q x y} hx hy := by
    rcases eq_zero_of_mem K d L hx with rfl | rfl
    · rcases eq_zero_of_mem K d L hy with rfl | rfl
      · simp [grading]
      · rw [TensorProduct.tmul_zero, map_zero]; exact Submodule.zero_mem _
    · rw [TensorProduct.zero_tmul, map_zero]; exact Submodule.zero_mem _
  d_μ _ _ := by simp
  μ_act {a b a' b' p q} φ {ψ x} y hx hψ := by
    refine Subtype.ext ?_
    rcases eq_zero_of_mem K d L hx with rfl | rfl
    · show count K d _ _ φ * (x : K) * (count K d _ _ ψ * y) = _
      simp only [zero_mul, Int.negOnePow_zero, one_smul]
      show _ = count K d _ _ (CellList.unionChains K d _ _ _ _ φ ψ) * ((x : K) * y)
      rw [count_union]; ring
    · simp
  μ_assoc {a a' a''} x y z := Subtype.ext (by
    show count K d _ _ (surfaceRelabel K d _) * (((x : K) * y) * z) = x * (y * z)
    by_cases h : IsBare K d L a
    · by_cases h' : IsBare K d L a'
      · by_cases h'' : IsBare K d L a''
        · erw [count_relabel (isBare_tensorObj.2 ⟨isBare_tensorObj.2 ⟨h, h'⟩, h''⟩), one_mul,
            mul_assoc]
        · simp [eq_zero_of_not h'' z]
      · simp [eq_zero_of_not h' y]
    · simp [eq_zero_of_not h x])
  μ_braiding {a a' p q x y} hx hy := by
    refine Subtype.ext ?_
    rcases eq_zero_of_mem K d L hx with rfl | rfl
    · show count K d _ _ (surfaceRelabel K d _) * ((x : K) * y) = _
      simp only [zero_mul, Int.negOnePow_zero, one_smul]
      show _ = (y : K) * x
      by_cases h : IsBare K d L a
      · by_cases h' : IsBare K d L a'
        · erw [count_relabel (isBare_tensorObj.2 ⟨h, h'⟩), one_mul, mul_comm]
        · simp [eq_zero_of_not h' y]
      · simp [eq_zero_of_not h x]
    · simp

variable {K d L} in
theorem product_injective (a a' : OpenClosed K d L) :
    Function.Injective (product K d L a a') := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun z hz => ?_)
  by_cases h : IsBare K d L a ∧ IsBare K d L a'
  · let one : values K d L a := ⟨1, mem_values_of h.1 1⟩
    have key : ∀ z, z = one ⊗ₜ (⟨(product K d L a a' z : K), mem_values_of h.2 _⟩ :
        values K d L a') := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, Submodule.coe_zero]; exact (TensorProduct.tmul_zero _ _).symm
      | tmul x y =>
        conv_lhs => rw [show x = (x : K) • one from Subtype.ext (by simp [one])]
        rw [TensorProduct.smul_tmul]
        rfl
      | add z z' hz hz' =>
        conv_lhs => rw [hz, hz', ← TensorProduct.tmul_add]
        exact congrArg _ (Subtype.ext (by simp))
    refine (key z).trans ?_
    rw [show (⟨(product K d L a a' z : K), mem_values_of h.2 _⟩ : values K d L a') = 0 from
      Subtype.ext (congrArg Subtype.val hz :)]
    exact TensorProduct.tmul_zero _ _
  · clear hz
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y =>
      rcases not_and_or.1 h with h | h
      · rw [Subtype.ext (a1 := x) (a2 := 0) (eq_zero_of_not h x), TensorProduct.zero_tmul]
      · rw [Subtype.ext (a1 := y) (a2 := 0) (eq_zero_of_not h y), TensorProduct.tmul_zero]
    | add z z' hz hz' => rw [hz, hz', add_zero]

variable {K d L} in
theorem product_surjective (a a' : OpenClosed K d L) :
    Function.Surjective (product K d L a a') := fun z => by
  by_cases h : IsBare K d L a ∧ IsBare K d L a'
  · exact ⟨⟨1, mem_values_of h.1 1⟩ ⊗ₜ ⟨z.1, mem_values_of h.2 _⟩, Subtype.ext (one_mul (z.1 : K))⟩
  · exact ⟨0, Subtype.ext (by
      rw [map_zero, Submodule.coe_zero, eq_zero_of_not (mt isBare_tensorObj.1 h) z])⟩

/-- The differential of the tensor product of two values is zero. -/
theorem tensorD_functor (a a' : OpenClosed K d L) :
    tensorD (functor K d L).toComplexFamily (functor K d L).toComplexFamily a a' = 0 := by
  simp only [tensorD, show ∀ b, (functor K d L).d b = 0 from fun _ => rfl]
  refine TensorProduct.ext' fun x y => ?_
  simp

omit [Field K] [CharZero K] in
/-- A bijection between complexes without differentials is a quasi-isomorphism. -/
theorem isHomologyIso_of_bijective {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    IsHomologyIso (0 : M →ₗ[R] M) (0 : N →ₗ[R] N) f :=
  ⟨by simp, fun x _ ⟨w, hw⟩ => ⟨0, hf.1 (by simpa using hw)⟩, fun z _ =>
    let ⟨x, hx⟩ := hf.2 z
    ⟨x, rfl, 0, by simp [hx]⟩⟩

/-- The functor is h-split. -/
theorem isHSplit_functor : IsHSplit (functor K d L) := fun a a' => by
  rw [tensorD_functor]
  exact isHomologyIso_of_bijective ⟨product_injective a a', product_surjective a a'⟩

/-- The functor has the homology of the ground field at the empty boundary type. -/
theorem hasUnitHomology_functor :
    HasUnitHomology (functor K d L) (⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩ : OpenClosed K d L) := by
    have hb : IsBare K d L (⟨⟨0, 0, Fin.elim0, Fin.elim0⟩⟩ : OpenClosed K d L) := ⟨rfl, rfl⟩
    refine ⟨(⟨1, mem_values_of hb 1⟩ : values K d L _), mem_grading_zero K d L _, ?_⟩
    refine isHomologyIso_of_bijective ⟨fun r r' h => ?_, fun z => ⟨z.1, Subtype.ext (mul_one _)⟩⟩
    have h' := congrArg Subtype.val h
    change r * (1 : K) = r' * 1 at h'
    rwa [mul_one, mul_one] at h'

end Theory

end ChainFactorization.EmptyTheory

end
