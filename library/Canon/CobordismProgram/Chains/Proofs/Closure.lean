import Canon.CobordismLow.DimensionOne.Proofs.Cells.ClosureCell
import Canon.CobordismLow.Structured.Proofs.Stage.Segal
import Canon.CobordismProgram.Chains.Proofs.Cells
import Canon.CobordismProgram.Chains.Proofs.Slots

/-!
# Closing a class of chains under composition

If a class `W` has no list of at most one component outside a smaller class `V`, then `V` is
local in `W`: a chain with `R` components which turn in `K` slabs comes from the index with one
label and `(R, K)`, one component in each slot, and there the maps seeing it earlier contain the
unit intervals of direction `0`, so they are local by the Segal condition.

## Main definitions

* `CobordismProgram.Chains.usedSlabs`: the slabs in which some component turns.
* `CobordismProgram.Chains.below`: the classes between the two.

## Main results

* `CobordismProgram.Chains.isLocal_closure`: the closure lemma.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow
open CobordismLow.DimensionOne.Lists

namespace CobordismProgram.Chains

variable {k k' K R : ℕ} {V W : AtomClass}

/-! ### Used slabs -/

/-- The slabs in which some component of a list turns. -/
def usedSlabs (A : List (List (Crossing k Unit))) : Finset ℕ :=
  (A.flatMap turns).toFinset

/-- A used slab is a turn of a component. -/
theorem mem_usedSlabs {A : List (List (Crossing k Unit))} {x : ℕ} :
    x ∈ usedSlabs A ↔ ∃ l ∈ A, x ∈ turns l := by
  simp [usedSlabs]

/-- The used slabs are inner. -/
theorem usedSlabs_subset {A : List (List (Crossing k Unit))} (hA : ∀ l ∈ A, IsList l) :
    usedSlabs A ⊆ Finset.Icc 1 k := fun x hx ↦ by
  obtain ⟨l, hl, hx⟩ := mem_usedSlabs.1 hx
  exact Finset.mem_Icc.2 ((shape_eq_word (hA l hl)).1.mem_bounds hx)

/-- More components use more slabs. -/
theorem usedSlabs_mono {A B : List (List (Crossing k Unit))} (h : A ⊆ B) :
    usedSlabs A ⊆ usedSlabs B := fun x hx ↦ by
  obtain ⟨l, hl, hx⟩ := mem_usedSlabs.1 hx
  exact mem_usedSlabs.2 ⟨l, h hl, hx⟩

variable (θ : Fin (k' + 1) →o Fin (k + 1)) {A : List (List (Crossing k Unit))}

/-- The used slabs of the pieces are images of used slabs, and inner. -/
theorem mem_usedSlabs_pieces (hA : ∀ l ∈ A, IsList l) {x : ℕ}
    (hx : x ∈ usedSlabs (A.flatMap (pieces θ))) :
    x ∈ (usedSlabs A).image (slabMap θ) ∧ 1 ≤ x ∧ x ≤ k' := by
  obtain ⟨c, hc, hx⟩ := mem_usedSlabs.1 hx
  obtain ⟨l, hl, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨h, hb⟩ := mem_turns_pieces θ (hA l hl) hc hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact ⟨Finset.mem_image_of_mem _ (mem_usedSlabs.2 ⟨l, hl, hy⟩), hb⟩

/-- Pieces do not use more slabs. -/
theorem card_usedSlabs_pieces_le (hA : ∀ l ∈ A, IsList l) :
    (usedSlabs (A.flatMap (pieces θ))).card ≤ (usedSlabs A).card :=
  (Finset.card_le_card fun _ hx ↦ (mem_usedSlabs_pieces θ hA hx).1).trans Finset.card_image_le

/-- Pieces which use as many slabs come from maps of levels separating the used slabs. -/
theorem injOn_of_card_usedSlabs_le (hA : ∀ l ∈ A, IsList l)
    (h : (usedSlabs A).card ≤ (usedSlabs (A.flatMap (pieces θ))).card) :
    Set.InjOn (slabMap θ) (usedSlabs A) ∧
      (∀ x ∈ usedSlabs A, 1 ≤ slabMap θ x ∧ slabMap θ x ≤ k') ∧
      usedSlabs (A.flatMap (pieces θ)) = (usedSlabs A).image (slabMap θ) := by
  have heq : usedSlabs (A.flatMap (pieces θ)) = (usedSlabs A).image (slabMap θ) :=
    Finset.eq_of_subset_of_card_le (fun _ hx ↦ (mem_usedSlabs_pieces θ hA hx).1)
      (Finset.card_image_le.trans h)
  refine ⟨Finset.card_image_iff.1 (le_antisymm Finset.card_image_le (heq ▸ h)),
    fun x hx ↦ (mem_usedSlabs_pieces θ hA ?_).2, heq⟩
  rw [heq]
  exact Finset.mem_image_of_mem _ hx

/-- Maps of levels separating the used slabs leave one piece of each component. -/
theorem exists_pieces_singleton (hA : ∀ l ∈ A, IsList l)
    (h : (usedSlabs A).card ≤ (usedSlabs (A.flatMap (pieces θ))).card) :
    ∀ l ∈ A, ∃ c, pieces θ l = [c] := fun l hl ↦ by
  obtain ⟨hinj, hinner, -⟩ := injOn_of_card_usedSlabs_le θ hA h
  obtain ⟨c, hc, -⟩ := exists_piece_of_injOn θ (hA l hl)
    (fun x hx ↦ mem_usedSlabs.2 ⟨l, hl, hx⟩) hinj hinner
  exact ⟨c, hc⟩

/-- When each component leaves one piece there are as many pieces as components. -/
theorem length_flatMap_pieces (h : ∀ l ∈ A, ∃ c, pieces θ l = [c]) :
    (A.flatMap (pieces θ)).length = A.length := by
  induction A with
  | nil => rfl
  | cons l A ih =>
    obtain ⟨c, hc⟩ := h l (List.mem_cons_self ..)
    simp [hc, ih fun m hm ↦ h m (List.mem_cons_of_mem _ hm)]

/-- A map of levels which fixes the used slabs keeps the components. -/
theorem flatMap_pieces_of_fixed {η : Fin (k + 1) →o Fin (k + 1)} (hA : ∀ l ∈ A, IsList l)
    (hη : ∀ x ∈ usedSlabs A, slabMap η x = x) : A.flatMap (pieces η) = A := by
  have hone : ∀ l ∈ A, pieces η l = [l] := fun l hl ↦ by
    obtain ⟨c, hc, hup, ht⟩ := exists_piece_of_injOn η (hA l hl)
      (fun x hx ↦ mem_usedSlabs.2 ⟨l, hl, hx⟩)
      (fun x hx y hy e ↦ by rwa [hη x hx, hη y hy] at e)
      (fun x hx ↦ (hη x hx).symm ▸ Finset.mem_Icc.1 (usedSlabs_subset hA hx))
    have e := shape_eq_of_turns (isList_of_mem_pieces (hA l hl) (hc ▸ List.mem_singleton_self c))
      (hA l hl) hup (ht.trans ((List.map_congr_left fun x hx ↦
        hη x (mem_usedSlabs.2 ⟨l, hl, hx⟩)).trans (List.map_id _)))
    rw [shape_unit, shape_unit] at e
    rw [hc, e]
  rw [List.flatMap_congr hone]
  exact List.flatMap_singleton' A

/-- Components are closed under successive changes of levels. -/
theorem flatMap_pieces_comp {k'' : ℕ} (ψ : Fin (k'' + 1) →o Fin (k' + 1))
    (hA : ∀ l ∈ A, IsList l) :
    (A.flatMap (pieces θ)).flatMap (pieces ψ) = A.flatMap (pieces (θ.comp ψ)) := by
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun l hl ↦ flatMap_pieces θ ψ (hA l hl)

/-- A map into the image of another one factors through it. -/
theorem exists_comp_eq {k'' : ℕ} (η : Fin (k'' + 1) →o Fin (k + 1))
    (h : ∀ x, ∃ y, θ y = η x) : ∃ ψ : Fin (k'' + 1) →o Fin (k' + 1), θ.comp ψ = η := by
  classical
  refine ⟨⟨fun x ↦ Function.invFun θ (η x), fun x y hxy ↦ ?_⟩,
    OrderHom.ext _ _ (funext fun x ↦ Function.invFun_eq (h x))⟩
  rcases eq_or_lt_of_le (η.monotone hxy) with e | e
  · simp [e]
  · refine le_of_lt (lt_of_not_ge fun hle ↦ ?_)
    have h' := θ.monotone hle
    rw [Function.invFun_eq (h x), Function.invFun_eq (h y)] at h'
    exact e.not_ge h'

/-! ### The classes in between -/

/-- The lists in `V`, and those in `W` with fewer than `K` used slabs or `K` of them and fewer
than `R` components. -/
def below (V W : AtomClass) (K R : ℕ) : AtomClass where
  Mem A := V.Mem A ∨
    W.Mem A ∧ ((usedSlabs A).card < K ∨ (usedSlabs A).card = K ∧ A.length < R)
  mem_infix {k A B} h hB := hB.imp (V.mem_infix h) fun ⟨hW, hl⟩ ↦ by
    have hc := Finset.card_le_card (usedSlabs_mono h.subset)
    have hlen := h.length_le
    exact ⟨W.mem_infix h hW, by omega⟩
  mem_pieces θ A hA h := h.imp (V.mem_pieces θ hA) fun ⟨hW, hl⟩ ↦ by
    refine ⟨W.mem_pieces θ hA hW, ?_⟩
    rcases lt_or_ge (usedSlabs (A.flatMap (pieces θ))).card (usedSlabs A).card with hlt | hge
    · exact Or.inl (by omega)
    · have hlen := length_flatMap_pieces θ (exists_pieces_singleton θ hA hge)
      have hle := card_usedSlabs_pieces_le θ hA
      omega

/-- The stages grow with the number of components. -/
theorem below_le_succ (V W : AtomClass) (K R : ℕ) : below V W K R ≤ below V W K
    (R + 1) := fun _ _ h ↦
  h.imp id fun h ↦ ⟨h.1, h.2.imp id fun h ↦ ⟨h.1, Nat.lt_succ_of_lt h.2⟩⟩

/-! ### The cells -/

/-- The multi-index of a chain with `R` slots over `K + 1` levels. -/
def multiIndex (R K : ℕ) : Fin 2 → SimplexCategory :=
  ![⦋R⦌, ⦋K⦌]

/-- The new chains with one component in each of `R` slots which turn in all of `K` slabs. -/
abbrev NewChain (V W : AtomClass) (K R : ℕ) : Type :=
  {c : Chain (op (multiIndex R K)) // IsSlotwise c ∧ usedSlabs (atoms c) = Finset.Icc 1 K ∧
    W.Mem (atoms c) ∧ ¬ V.Mem (atoms c)}

/-- A new chain has `R` components. -/
theorem NewChain.length_atoms (c : NewChain V W K R) : (atoms c.1).length = R := by
  have h := c.2.1.length_split (Fin.zero_le (Fin.last _))
  simp only [Fin.val_zero, add_zero, Fin.val_last] at h
  exact h

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- Maps out of an index with the same slots and levels are equal. -/
theorem hom_ext_levels {q' : Fin 2 → SimplexCategory} {g g' : op q' ⟶ q}
    (h₀ : (g.unop 0).toOrderHom = (g'.unop 0).toOrderHom)
    (h₁ : levels (g.unop 1) = levels (g'.unop 1)) : g = g' := by
  refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
  fin_cases i
  · exact SimplexCategory.Hom.ext _ _ h₀
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    have := congrArg (fun θ : _ →o _ ↦ (θ x.rev).rev) h₁
    simpa [levels] using this

/-- An image keeping the first cut and one piece of each component counts the slots. -/
theorem length_split_pull {q' : Fin 2 → SimplexCategory} {c : Chain (op q')} (hc : IsSlotwise c)
    (g : op q' ⟶ q) (h₀ : (g.unop 0).toOrderHom 0 = 0)
    (hone : ∀ l ∈ atoms c, ∃ e, pieces (levels (g.unop 1)) l = [e])
    (i : Fin ((q.unop 0).len + 1)) :
    (split ((c.pull g).map (homOfLE (Fin.zero_le i))).1).length =
      ((g.unop 0).toOrderHom i : ℕ) := by
  have hi := (g.unop 0).toOrderHom.monotone (Fin.zero_le i)
  change (split ((pullWalks (levels (g.unop 1))).map (c.map (homOfLE hi))).1).length = _
  rw [split_pullWalks, length_flatMap_pieces _ fun l hl ↦ hone l
    ((split_infix c hi (Fin.zero_le _) (Fin.le_last _)).subset hl)]
  have := hc.length_split hi
  have := congrArg Fin.val h₀
  simp only [Fin.val_zero] at this
  omega

/-- An image of a new chain outside the earlier class keeps its components and slabs. -/
theorem NewChain.spec (c : NewChain V W K R) (g : op (multiIndex R K) ⟶ q)
    (h : ¬ (below V W K R).Mem (atoms (c.1.pull g))) :
    (g.unop 0).toOrderHom 0 = 0 ∧
      (∀ i, (split ((c.1.pull g).map (homOfLE (Fin.zero_le i))).1).length =
        ((g.unop 0).toOrderHom i : ℕ)) ∧
      Set.InjOn (slabMap (levels (g.unop 1))) (Finset.Icc 1 K) ∧
      (∀ x ∈ Finset.Icc 1 K, 1 ≤ slabMap (levels (g.unop 1)) x ∧
        slabMap (levels (g.unop 1)) x ≤ (q.unop 1).len) ∧
      usedSlabs (atoms (c.1.pull g)) =
        (Finset.Icc 1 K).image (slabMap (levels (g.unop 1))) ∧
      atoms (c.1.pull g) = (atoms c.1).flatMap (pieces (levels (g.unop 1))) := by
  have hφ : (g.unop 0).toOrderHom 0 ≤ (g.unop 0).toOrderHom (Fin.last _) :=
    (g.unop 0).toOrderHom.monotone (Fin.zero_le _)
  have hseg := split_infix c.1 hφ (Fin.zero_le _) (Fin.le_last _)
  have heq := atoms_pull g c.1
  have hlist : ∀ l ∈ split (c.1.map (homOfLE hφ)).1, IsList l := fun l hl ↦
    isList_of_mem_atoms (hseg.subset hl)
  have hlen := c.2.1.length_split hφ
  have hR : (Fin.val ((g.unop 0).toOrderHom (Fin.last _))) ≤ R :=
    Nat.le_of_lt_succ ((g.unop 0).toOrderHom (Fin.last _)).isLt
  have hW : W.Mem (atoms (c.1.pull g)) := by
    rw [heq]
    exact W.mem_pieces _ hlist (W.mem_infix hseg c.2.2.2.1)
  have hused : usedSlabs (split (c.1.map (homOfLE hφ)).1) ⊆ Finset.Icc 1 K :=
    (usedSlabs_mono hseg.subset).trans c.2.2.1.subset
  have hcard : (usedSlabs (split (c.1.map (homOfLE hφ)).1)).card ≤ K :=
    (Finset.card_le_card hused).trans (Nat.card_Icc 1 K).le
  have hle := card_usedSlabs_pieces_le (levels (g.unop 1)) hlist
  have hnew : ¬ ((usedSlabs (atoms (c.1.pull g))).card < K ∨
      (usedSlabs (atoms (c.1.pull g))).card = K ∧ (atoms (c.1.pull g)).length < R) :=
    fun h' ↦ h (Or.inr ⟨hW, h'⟩)
  rw [heq] at hnew
  have hall : usedSlabs (split (c.1.map (homOfLE hφ)).1) = Finset.Icc 1 K :=
    Finset.eq_of_subset_of_card_le hused (by rw [Nat.card_Icc]; omega)
  have hge : (usedSlabs (split (c.1.map (homOfLE hφ)).1)).card ≤
      (usedSlabs ((split (c.1.map (homOfLE hφ)).1).flatMap
        (pieces (levels (g.unop 1))))).card := by omega
  have hpieces := exists_pieces_singleton _ hlist hge
  have hcount := length_flatMap_pieces _ hpieces
  obtain ⟨hinj, hinner, himage⟩ := injOn_of_card_usedSlabs_le _ hlist hge
  rw [hall] at hinj hinner himage
  have h₀ : (g.unop 0).toOrderHom 0 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
  have hwhole : split (c.1.map (homOfLE hφ)).1 = atoms c.1 :=
    hseg.eq_of_length_le (by
      change (atoms c.1).length ≤ _
      rw [c.length_atoms]
      omega)
  exact ⟨h₀, length_split_pull c.2.1 g h₀ fun l hl ↦ hpieces l (hwhole.symm ▸ hl), hinj,
    hinner, by rw [heq, himage], by rw [heq, hwhole]⟩

/-- Images outside the earlier class determine the new chain and the map. -/
theorem NewChain.eq_of_pull (c c' : NewChain V W K R) (g g' : op (multiIndex R K) ⟶ q)
    (h : ¬ (below V W K R).Mem (atoms (c.1.pull g))) (e : c.1.pull g = c'.1.pull g') :
    c = c' ∧ g = g' := by
  obtain ⟨h₀, hpre, hinj, hinner, hused, hat⟩ := c.spec g h
  obtain ⟨h₀', hpre', hinj', -, hused', hat'⟩ := c'.spec g' (e ▸ h)
  have hφ : (g.unop 0).toOrderHom = (g'.unop 0).toOrderHom :=
    OrderHom.ext _ _ (funext fun i ↦ Fin.ext (by rw [← hpre i, ← hpre' i, e]))
  have hθ : levels (g.unop 1) = levels (g'.unop 1) :=
    eq_of_image_slabMap hinj hinj' (hused.symm.trans ((by rw [e] :
      usedSlabs (atoms (c.1.pull g)) = usedSlabs (atoms (c'.1.pull g'))).trans hused'))
  refine ⟨Subtype.ext (Chain.ext_of_atoms ?_ ?_ fun i ↦ ?_), hom_ext_levels hφ hθ⟩
  · have := congrArg (fun z : Chain q ↦ (z.obj 0).top) e
    change (c.1.obj ((g.unop 0).toOrderHom 0)).top = (c'.1.obj ((g'.unop 0).toOrderHom 0)).top
      at this
    rwa [h₀, h₀'] at this
  · obtain ⟨s, hs⟩ := exists_section_orderHom (surjective_of_injOn_slabMap _ hinj hinner)
    have hback : ∀ c : NewChain V W K R,
        ((atoms c.1).flatMap (pieces (levels (g.unop 1)))).flatMap (pieces s) = atoms c.1 :=
      fun c ↦ by
        rw [flatMap_pieces_comp _ _ fun l hl ↦ isList_of_mem_atoms hl, hs]
        exact flatMap_pieces_of_fixed (fun l hl ↦ isList_of_mem_atoms hl) fun x hx ↦
          slabMap_id (by
            have := (Finset.mem_Icc.1 (c.2.2.1 ▸ hx)).2
            change x ≤ K + 1
            omega)
    rw [← hback c, ← hback c', ← hat, e, hat', hθ]
  · have h₁ := c.2.1.length_split (Fin.zero_le i)
    have h₂ := c'.2.1.length_split (Fin.zero_le i)
    omega

/-- A chain with one component in each slot gives every chain whose components are single pieces
of its own, with the same first side. -/
theorem exists_pull_eq {q' : Fin 2 → SimplexCategory} {c : Chain (op q')} (hc : IsSlotwise c)
    {z : Chain q} (θ : Fin ((q.unop 1).len + 1) →o Fin ((q' 1).len + 1))
    (h₀ : (c.obj 0).top = (z.obj 0).top) (hone : ∀ l ∈ atoms c, ∃ e, pieces θ l = [e])
    (h : (atoms c).flatMap (pieces θ) = atoms z) :
    ∃ g : op q' ⟶ q, levels (g.unop 1) = θ ∧ c.pull g = z := by
  have hR : (atoms c).length = (q' 0).len :=
    (Nat.add_zero _).symm.trans (hc.length_split (Fin.zero_le (Fin.last (q' 0).len)))
  have hzR : (atoms z).length = (q' 0).len := by
    rw [← h, length_flatMap_pieces _ hone]
    exact hR
  have hcount : ∀ i, (split (z.map (homOfLE (Fin.zero_le i))).1).length < (q' 0).len + 1 :=
    fun i ↦ by
      have := (split_infix z (Fin.zero_le i) le_rfl (Fin.le_last i)).length_le
      change _ ≤ (atoms z).length at this
      omega
  let φ : Fin ((q.unop 0).len + 1) →o Fin ((q' 0).len + 1) :=
    ⟨fun i ↦ ⟨_, hcount i⟩, fun i j hij ↦ by
      change (split _).length ≤ (split _).length
      rw [split_map_trans z (Fin.zero_le i) hij, List.length_append]
      omega⟩
  let g : op q' ⟶ q := Quiver.Hom.op fun i ↦
    match i with
    | 0 => SimplexCategory.Hom.mk φ
    | 1 => SimplexCategory.rev.map (SimplexCategory.Hom.mk θ)
  have hlev : levels (g.unop 1) = θ :=
    OrderHom.ext _ _ (funext fun x ↦ by
      change Fin.rev (Fin.rev (θ (Fin.rev (Fin.rev x)))) = θ x
      rw [Fin.rev_rev, Fin.rev_rev])
  have hφ₀ : φ 0 = 0 := Fin.ext (by
    change (split _).length = 0
    rw [show homOfLE (Fin.zero_le (0 : Fin ((q.unop 0).len + 1))) = 𝟙 _ from
      Subsingleton.elim _ _, z.map_id]
    rfl)
  refine ⟨g, hlev, ?_⟩
  have hsplit : ∀ i, split ((c.pull g).map (homOfLE (Fin.zero_le i))).1 =
      (split (c.map (homOfLE (φ.monotone (Fin.zero_le i)))).1).flatMap (pieces θ) := fun i ↦
    (split_pullWalks (levels (g.unop 1)) _).trans (by rw [hlev]; rfl)
  refine Chain.ext_of_atoms ?_ ?_ fun i ↦ ?_
  · change (c.obj (φ 0)).top = _
    rw [hφ₀]
    exact h₀
  · refine (hsplit (Fin.last _)).trans ?_
    have hlast : (φ (Fin.last _) : ℕ) = (q' 0).len := hzR
    rw [(split_infix c (φ.monotone (Fin.zero_le (Fin.last _))) (Fin.zero_le _)
      (Fin.le_last _)).eq_of_length_le ?_]
    · exact h
    · have h' := (Nat.add_zero _).symm.trans ((congrArg (_ + ·) (congrArg Fin.val hφ₀).symm).trans
        (hc.length_split (φ.monotone (Fin.zero_le (Fin.last _)))))
      exact le_of_eq (hR.trans (hlast.symm.trans h'.symm))
  · refine (congrArg List.length (hsplit i)).trans ((length_flatMap_pieces _ fun l hl ↦ hone l
      ((split_infix c (φ.monotone (Fin.zero_le i)) (Fin.zero_le _)
        (Fin.le_last _)).subset hl)).trans
      ?_)
    exact (Nat.add_zero _).symm.trans ((congrArg (_ + ·) (congrArg Fin.val hφ₀).symm).trans
      (hc.length_split (φ.monotone (Fin.zero_le i))))

/-- The first side of a chain with components is that of any chain of which they are the
pieces. -/
theorem top_eq_of_atoms {q' : (Fin 2 → SimplexCategory)ᵒᵖ} {c : Chain q'} {z : Chain q}
    (θ : Fin ((q.unop 1).len + 1) →o Fin ((q'.unop 1).len + 1)) (hne : atoms z ≠ [])
    (h : (atoms c).flatMap (pieces θ) = atoms z) : (c.obj 0).top = (z.obj 0).top := by
  have hval : ((pullWalks θ).map (c.map' 0 (q'.unop 0).len)).1 = total z := by
    rw [← flatten_split ((pullWalks θ).map _), split_pullWalks]
    exact (congrArg List.flatten h).trans (flatten_split _)
  have hnil : total z ≠ [] := fun e ↦ hne (by rw [atoms, e]; rfl)
  have h₁ := ((pullWalks θ).map (c.map' 0 (q'.unop 0).len)).2
  rw [hval] at h₁
  exact congrArg Walks.top (Walks.slab_injective
    ((h₁.out_getLast hnil).symm.trans ((z.map' 0 (q.unop 0).len).2.out_getLast hnil)))

/-- A chain of the next class is a new chain seen along a map, or earlier. -/
theorem exists_newChain_pull {z : Chain q} (hz : (below V W K (R + 1)).Mem (atoms z))
    (hz' : ¬ (below V W K R).Mem (atoms z)) :
    ∃ (c : NewChain V W K R) (g : op (multiIndex R K) ⟶ q), c.1.pull g = z := by
  obtain ⟨hV, hlow⟩ := not_or.1 hz'
  obtain ⟨hW, hl⟩ := hz.resolve_left hV
  obtain ⟨hK, hR⟩ : (usedSlabs (atoms z)).card = K ∧ (atoms z).length = R := by
    have h' : ¬ ((usedSlabs (atoms z)).card < K ∨
        (usedSlabs (atoms z)).card = K ∧ (atoms z).length < R) := fun h ↦ hlow ⟨hW, h⟩
    omega
  subst hK
  set T := usedSlabs (atoms z)
  have hlist : ∀ l ∈ atoms z, IsList l := fun l hl ↦ isList_of_mem_atoms hl
  have hT : T ⊆ Finset.Icc 1 (q.unop 1).len := usedSlabs_subset hlist
  set θ := usedMap (q.unop 1).len T
  obtain ⟨s, hs⟩ := exists_section_orderHom (usedMap_surjective hT)
  have hfix : ((atoms z).flatMap (pieces s)).flatMap (pieces θ) = atoms z := by
    rw [flatMap_pieces_comp _ _ hlist]
    exact flatMap_pieces_of_fixed hlist fun x hx ↦
      slabMap_comp_section hT (fun i ↦ congrArg (fun t : _ →o _ ↦ t i) hs) hx
  have hlist' : ∀ l ∈ (atoms z).flatMap (pieces s), IsList l := fun l hl ↦ by
    obtain ⟨m, hm, hl⟩ := List.mem_flatMap.1 hl
    exact isList_of_mem_pieces (hlist m hm) hl
  have hle₁ := card_usedSlabs_pieces_le s hlist
  have hle₂ := card_usedSlabs_pieces_le θ hlist'
  rw [hfix] at hle₂
  let w : (⟨(z.obj 0).top⟩ : Walks T.card) ⟶ ⟨(z.obj (Fin.last _)).top⟩ :=
    (pullWalks s).map (z.map (homOfLE (Fin.zero_le (Fin.last _))))
  have hw : split w.1 = (atoms z).flatMap (pieces s) := split_pullWalks s _
  obtain ⟨c, hc₀, hc₁, hc, hslot⟩ := exists_slotwise R w (by
    rw [hw, length_flatMap_pieces _ (exists_pieces_singleton s hlist hle₂), hR])
  let c' : Chain (op (multiIndex R T.card)) := c
  have hat : atoms c' = (atoms z).flatMap (pieces s) := (congrArg split hc).trans hw
  have hmem : ¬ V.Mem (atoms c') := fun h ↦ hV <| by
    rw [← hfix, ← hat]
    exact V.mem_pieces θ (fun l hl ↦ isList_of_mem_atoms hl) h
  have hused : usedSlabs (atoms c') = Finset.Icc 1 T.card :=
    Finset.eq_of_subset_of_card_le (usedSlabs_subset fun l hl ↦ isList_of_mem_atoms hl)
      (by
        rw [Nat.card_Icc, Nat.add_sub_cancel, hat]
        exact hle₂)
  have hone : ∀ l ∈ atoms c', ∃ e, pieces θ l = [e] :=
    exists_pieces_singleton θ (fun l hl ↦ isList_of_mem_atoms hl)
      (by rw [hat, hfix]; exact hle₁)
  obtain ⟨g, -, hg⟩ := exists_pull_eq (c := c') hslot θ (congrArg Walks.top hc₀) hone
    ((congrArg (List.flatMap (pieces θ)) hat).trans hfix)
  exact ⟨⟨c', hslot, hused, hat ▸ W.mem_pieces s hlist hW, hmem⟩, g, hg⟩

/-- The earlier maps out of the index of a new chain with two components or more are local. -/
theorem NewChain.isLocal_old (hR : 2 ≤ R) (c : NewChain V W K R) :
    Local.IsLocal (Local.Sub.preimage (cellHom c.1) (below V W K R).sub).ι := by
  refine Local.isLocal_of_unitIntervals _ 0 (fun {d d' _ _} f g hL hlo hhi hface hg ↦ ?_)
    fun {d _} f hunit ↦ ?_
  · change (below V W K R).HasMem (imageElement c.1 g) at hg
    change (below V W K R).HasMem (imageElement c.1 f)
    refine (hasMem_imageElement_iff _ c.1 f).2 fun h0 ↦ ?_
    have hmem := (hasMem_imageElement_iff _ c.1 g).1 hg (hL h0)
    obtain ⟨ψ, hψ⟩ := exists_comp_eq (levels (g.2.unop 1)) (levels (f.2.unop 1)) fun x ↦ by
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1
        (hface 1 (by decide) (Finset.mem_image_of_mem _ (Finset.mem_univ x.rev)))
      refine ⟨y.rev, ?_⟩
      change Fin.rev ((g.2.unop 1).toOrderHom y.rev.rev) =
        Fin.rev ((f.2.unop 1).toOrderHom x.rev)
      rw [Fin.rev_rev]
      exact congrArg Fin.rev hy
    rw [atoms_pull] at hmem ⊢
    rw [← hψ, ← flatMap_pieces_comp _ _ fun l hl ↦
      isList_of_mem_atoms ((split_infix c.1 _ (Fin.zero_le _) (Fin.le_last _)).subset hl)]
    refine (below V W K R).mem_pieces ψ (fun l hl ↦ ?_) ((below V W K R).mem_infix ?_ hmem)
    · obtain ⟨m, hm, hl⟩ := List.mem_flatMap.1 hl
      exact isList_of_mem_pieces
        (isList_of_mem_atoms ((split_infix c.1 _ (Fin.zero_le _) (Fin.le_last _)).subset hm)) hl
    · obtain ⟨u, v, e⟩ := split_infix c.1
        ((f.2.unop 0).toOrderHom.monotone (Fin.zero_le (Fin.last _))) hlo hhi
      refine ⟨u.flatMap (pieces (levels (g.2.unop 1))), v.flatMap (pieces (levels (g.2.unop 1))),
        ?_⟩
      rw [← List.flatMap_append, ← List.flatMap_append, e]
      rfl
  · change (below V W K R).HasMem (imageElement c.1 f)
    refine (hasMem_imageElement_iff _ c.1 f).2 fun _ ↦ by_contra fun hnew ↦ ?_
    obtain ⟨h₀, hpre, -, -, -, hat⟩ := c.spec f.2 hnew
    have h₁ := congrArg List.length (atoms_pull f.2 c.1 ▸ hat)
    have hlen := c.2.1.length_split ((f.2.unop 0).toOrderHom.monotone (Fin.zero_le (Fin.last _)))
    change ((f.2.unop 0).toOrderHom (Fin.last _)).val ≤ ((f.2.unop 0).toOrderHom 0).val + 1 at hunit
    have h₂ := hpre (Fin.last _)
    change (atoms (c.1.pull f.2)).length = _ at h₂
    have h0v := congrArg Fin.val h₀
    simp only [Fin.val_zero] at h0v
    refine hnew (Or.inr ⟨?_, ?_⟩)
    · rw [hat]
      exact W.mem_pieces _ (fun l hl ↦ isList_of_mem_atoms hl) c.2.2.2.1
    · have := card_usedSlabs_pieces_le (levels (f.2.unop 1)) (A := atoms c.1)
        fun l hl ↦ isList_of_mem_atoms hl
      rw [c.2.2.1, Nat.card_Icc, Nat.add_sub_cancel] at this
      rw [hat] at h₂ ⊢
      omega

/-! ### The closure lemma -/

/-- Adding the chains with given numbers of used slabs and components is local. -/
theorem isLocal_below_succ {K R : ℕ} (hnil : ∀ k, V.Mem ([] : List (List (Crossing k Unit))))
    (hsmall : ∀ {k : ℕ} (l : List (Crossing k Unit)), W.Mem [l] → V.Mem [l]) :
    Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono (below_le_succ V W K R))) := by
  rcases lt_or_ge R 2 with hR | hR
  · have hle : below V W K (R + 1) ≤ below V W K R := fun k A h ↦ by
      rcases h with hV | ⟨hW, h | ⟨hK, hl⟩⟩
      · exact Or.inl hV
      · exact Or.inr ⟨hW, Or.inl h⟩
      · rcases A with _ | ⟨l, _ | ⟨m, A⟩⟩
        · exact Or.inl (hnil k)
        · exact Or.inl (hsmall l hW)
        · simp only [List.length_cons] at hl
          omega
    have : IsIso (Local.Sub.homOfLE (AtomClass.sub_mono (below_le_succ V W K R))) :=
      ⟨Local.Sub.homOfLE (AtomClass.sub_mono hle), rfl, rfl⟩
    exact Local.isLocal_of_isIso _
  · refine isLocal_homOfLE_of_cells (fun _ : NewChain V W K R ↦ multiIndex R K) (fun c ↦ c.1)
      (below_le_succ V W K R) (fun c ↦ ?_) (fun x hx hx' ↦ ?_) (fun c c' g g' hg e ↦ ?_)
      fun c ↦ c.isLocal_old hR
    · exact Or.inr ⟨c.2.2.2.1, Or.inr ⟨by rw [c.2.2.1, Nat.card_Icc, Nat.add_sub_cancel],
        Nat.lt_succ_of_le c.length_atoms.le⟩⟩
    · exact exists_newChain_pull hx hx'
    · obtain ⟨rfl, rfl⟩ := c.eq_of_pull c' g g' hg e
      exact ⟨rfl, (Category.id_comp _).symm⟩

/-- The first of a chain of classes is local in their union when all steps are. -/
theorem isLocal_homOfLE_of_chain (P : ℕ → AtomClass) (hP : ∀ n, P n ≤ P (n + 1))
    (h : ∀ n, Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono (hP n)))) {Q : AtomClass}
    (hle : ∀ n, P n ≤ Q)
    (hQ : ∀ {k : ℕ} (A : List (List (Crossing k Unit))), Q.Mem A → ∃ n, (P n).Mem A) :
    Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono (hle 0))) := by
  let s : ℕ → Local.Sub chainsDiagram := fun n ↦ (P n).sub
  have hsQ : Local.Sub.iUnion s ≤ Q.sub := fun _ _ z hz ↦ by
    obtain ⟨n, hn⟩ := hz
    exact AtomClass.sub_mono (hle n) z hn
  have hQs : Q.sub ≤ Local.Sub.iUnion s := fun d _ z hz ↦ by
    rcases (show Element d from z).eq_none_or_eq_some with hzx | ⟨x, hzx⟩
    · exact ⟨0, fun x hx ↦ (Option.some_ne_none x (hx.symm.trans hzx)).elim⟩
    · obtain ⟨n, hn⟩ := hQ _ (hz x hzx)
      exact ⟨n, fun y hy ↦ Option.some.inj (hzx.symm.trans hy) ▸ hn⟩
  have hu : IsIso (Local.Sub.homOfLE hsQ) := ⟨Local.Sub.homOfLE hQs, rfl, rfl⟩
  have h₁ := Local.Sub.isLocal_of_chain s (fun n ↦ AtomClass.sub_mono (hP n)) h
  have h₂ := h₁.comp (@Local.isLocal_of_isIso _ _ _ _ hu)
  rw [Local.Sub.homOfLE_comp] at h₂
  exact h₂

/-- **The closure lemma.**  A class is local in a larger one which has no new list of at most one
component. -/
theorem isLocal_closure (h : V ≤ W) (hnil : ∀ k, V.Mem ([] : List (List (Crossing k Unit))))
    (hsmall : ∀ {k : ℕ} (l : List (Crossing k Unit)), W.Mem [l] → V.Mem [l]) :
    Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono h)) := by
  have hW : ∀ K R, below V W K R ≤ W := fun K R _ A hA ↦ hA.elim (h A) And.left
  have hK : ∀ K, below V W K 0 ≤ below V W (K + 1) 0 := fun K _ _ hA ↦
    hA.imp id fun ⟨hW, h⟩ ↦ ⟨hW, Or.inl (by omega)⟩
  have hslabs : ∀ K, Local.IsLocal (Local.Sub.homOfLE (AtomClass.sub_mono (hK K))) := fun K ↦ by
    refine isLocal_homOfLE_of_chain (below V W K) (fun R ↦ below_le_succ V W K R)
      (fun R ↦ isLocal_below_succ hnil hsmall) (Q := below V W (K + 1) 0) (fun R _ A hA ↦ ?_)
      fun A hA ↦ ?_
    · exact hA.imp id fun ⟨hW, h⟩ ↦ ⟨hW, Or.inl (by omega)⟩
    · rcases hA with hV | ⟨hW, hlt⟩
      · exact ⟨0, Or.inl hV⟩
      · exact ⟨A.length + 1, Or.inr ⟨hW, by omega⟩⟩
  have h₀ : V ≤ below V W 0 0 := fun _ _ hA ↦ Or.inl hA
  have h₀' : below V W 0 0 ≤ V := fun _ _ hA ↦ hA.elim id fun ⟨_, hl⟩ ↦ absurd hl (by omega)
  have : IsIso (Local.Sub.homOfLE (AtomClass.sub_mono h₀)) :=
    ⟨Local.Sub.homOfLE (AtomClass.sub_mono h₀'), rfl, rfl⟩
  have hall := (Local.isLocal_of_isIso (Local.Sub.homOfLE (AtomClass.sub_mono h₀))).comp
    (isLocal_homOfLE_of_chain (fun K ↦ below V W K 0) hK hslabs (fun K ↦ hW K 0) fun A hA ↦
      ⟨(usedSlabs A).card + 1, Or.inr ⟨hA, Or.inl (Nat.lt_succ_self _)⟩⟩)
  rw [Local.Sub.homOfLE_comp] at hall
  exact hall

end CobordismProgram.Chains
