import Canon.Lemmas.DefectTQFT.Bord.Disjoint
import Canon.Lemmas.DefectTQFT.Orbifold.DualBordism
import Canon.Lemmas.DefectTQFT.Orbifold.DualMove
import Canon.Lemmas.DefectTQFT.Orbifold.LowerSphereModels
import Canon.Lemmas.DefectTQFT.Orbifold.MovePiece
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.SideFilling

/-!
# Sides of moves for data with the transverse spheres

For an orbifold tuple around whose labels the data put the transverse spheres of duals, the dual
of the boundary of the simplex is modelled, the dual of the common boundary of two opposite sides
of a move is an object and the duals of the sides are bordisms from the empty object to it.

## Main results

* `DefectTQFT.OrbifoldLabels.isModelledAt_sphereComplex`: the compatibility.
* `DefectTQFT.OrbifoldLabels.exists_sideBordisms_of_lowerSpheres`: the object and the bordisms.
-/

noncomputable section

open Finset Pachner CategoryTheory

namespace DefectTQFT

universe u

variable {m : ℕ}

/-- The vertices of a side on `ℕ`. -/
theorem mem_ballFaces_iff_not_subset {T : Finset (Fin (m + 1 + 2))} (hT : T.Nonempty)
    {t : Finset ℕ} : t ∈ ballFaces (m + 1) T ↔
      t ⊆ T.image Fin.val ∪ Tᶜ.image Fin.val ∧ ¬T.image Fin.val ⊆ t := by
  have e : T.image Fin.val ∪ Tᶜ.image Fin.val = range (m + 1 + 2) := by
    rw [← image_union, union_compl]
    ext x
    simp [Fin.exists_iff]
  rw [e, mem_ballFaces]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro (rfl | ⟨i, hi, hit⟩) h
    · exact (hT.image _).ne_empty (subset_empty.1 h)
    · exact hit (h (mem_image_of_mem _ hi))
  · obtain ⟨x, hx, hxt⟩ := not_subset.1 h
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact Or.inr ⟨i, hi, hxt⟩

/-- The faces of both sides of a move. -/
theorem mem_ballFaces_inter_iff_not_subset {T : Finset (Fin (m + 1 + 2))} (hT : T.Nonempty)
    (hTc : Tᶜ.Nonempty) {t : Finset ℕ} : t ∈ ballFaces (m + 1) T ∩ ballFaces (m + 1) Tᶜ ↔
      t ⊆ T.image Fin.val ∪ Tᶜ.image Fin.val ∧ ¬T.image Fin.val ⊆ t ∧
        ¬Tᶜ.image Fin.val ⊆ t := by
  rw [Set.mem_inter_iff, mem_ballFaces_iff_not_subset hT, mem_ballFaces_iff_not_subset hTc,
    compl_compl, union_comm (Tᶜ.image Fin.val)]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩

/-- The signs of the boundary of the simplex on `0, …, m + 2` with sign `ε`. -/
def facetSigns (m : ℕ) (ε : ℤˣ) (F : Finset ℕ) : ℤˣ :=
  ε * (-1) ^ ((range (m + 1 + 2) \ F).sum id)

/-- The signs that the side with the opposite vertices `R` puts on the common boundary. -/
def boundarySigns (m : ℕ) (R : Finset ℕ) (ε : ℤˣ) (F : Finset ℕ) : ℤˣ :=
  natSign (facetSigns m ε) ((R \ F).sort (· ≤ ·) ++ F.sort (· ≤ ·))

/-- The sets of a move in numbers. -/
theorem move_sets (T : Finset (Fin (m + 1 + 2))) :
    Disjoint (T.image Fin.val) (Tᶜ.image Fin.val) ∧
      (T.image Fin.val).card + (Tᶜ.image Fin.val).card = m + 1 + 2 ∧
      T.image Fin.val ∪ Tᶜ.image Fin.val = range (m + 1 + 2) := by
  refine ⟨(disjoint_image Fin.val_injective).2 disjoint_compl_right, ?_, ?_⟩
  · rw [card_image_of_injective _ Fin.val_injective, card_image_of_injective _ Fin.val_injective,
      card_add_card_compl, Fintype.card_fin]
  · rw [← image_union, union_compl]
    ext x
    simp [Fin.exists_iff]

/-- The boundary values of an orientation are a cycle. -/
theorem IsOrientation.isCycleAround_bound {B K : Set (Finset ℕ)}
    {α : (Fin (m + 1 + 1) → ℕ) → ℤ} (hα : IsOrientation (m + 1) B K α) {W : Finset ℕ}
    (hW : ∀ t ∈ K, t ⊆ W) {σ : Finset ℕ → ℤˣ} (s : Finset ℕ)
    (hσ : ∀ f : Fin (m + 1) → ℕ, Function.Injective f → univ.image f ∈ B →
      ∑ᶠ y, α (Fin.cons y f) = ((natSign σ (List.ofFn f) : ℤˣ) : ℤ)) :
    IsCycleAround m B s σ fun f => ∑ᶠ y, α (Fin.cons y f) := by
  refine ⟨fun f hf => ?_, ?_, fun f τ => finsum_cons_perm hα.alternating f τ, fun g _ => ?_,
    fun f hf hm => (hσ f hf hm).symm⟩
  · obtain ⟨y, hy⟩ : ∃ y, α (Fin.cons y f) ≠ 0 := by
      by_contra! h
      exact hf (finsum_eq_zero_of_forall_eq_zero h)
    refine ⟨(Fin.cons_injective_iff.1 (hα.mem_of_ne_zero _ hy).1).2, ?_⟩
    by_contra hm
    exact hf (hα.boundary f hm)
  · refine (hα.finite.image Fin.tail).subset fun f hf => ?_
    obtain ⟨y, hy⟩ : ∃ y, α (Fin.cons y f) ≠ 0 := by
      by_contra! h
      exact hf (finsum_eq_zero_of_forall_eq_zero h)
    exact ⟨Fin.cons y f, hy, Fin.tail_cons (α := fun _ => ℕ) y f⟩
  · set F : ℕ → ℕ → ℤ := fun x y => α (Fin.cons y (Fin.cons x g)) with hF
    have hanti : ∀ x y, F y x = -F x y := fun x y => by
      have := hα.alternating (Fin.cons y (Fin.cons x g)) (Equiv.swap 0 1)
      rw [Equiv.Perm.sign_swap (by simp)] at this
      have e : (Fin.cons y (Fin.cons x g) : Fin (m + 1 + 1) → ℕ) ∘ Equiv.swap 0 1 =
          Fin.cons x (Fin.cons y g) := by
        funext i
        induction i using Fin.cases with
        | zero => simp
        | succ i =>
          induction i using Fin.cases with
          | zero => simp
          | succ j =>
            rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              (by simp [Fin.ext_iff])]
            rfl
      rw [e] at this
      simpa [hF] using this
    have hmem : ∀ x y, F x y ≠ 0 → x ∈ W ∧ y ∈ W := fun x y h => by
      have hs := hW _ (hα.mem_of_ne_zero _ h).2
      exact ⟨hs (mem_image.2 ⟨(0 : Fin (m + 1)).succ, mem_univ _, by simp⟩),
        hs (mem_image.2 ⟨0, mem_univ _, by simp⟩)⟩
    have h1 : ∑ᶠ x, ∑ᶠ y, F x y = ∑ x ∈ W, ∑ y ∈ W, F x y := by
      rw [finsum_eq_sum_of_support_subset]
      · exact sum_congr rfl fun x _ =>
          finsum_eq_sum_of_support_subset _ fun y hy => (hmem x y hy).2
      · intro x hx
        obtain ⟨y, hy⟩ : ∃ y, F x y ≠ 0 := by
          by_contra! h
          exact hx (finsum_eq_zero_of_forall_eq_zero h)
        exact (hmem x y hy).1
    change ∑ᶠ x, ∑ᶠ y, F x y = 0
    rw [h1]
    have h2 : ∑ x ∈ W, ∑ y ∈ W, F x y = -∑ x ∈ W, ∑ y ∈ W, F x y := by
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib, ← hanti]
    omega

namespace OrbifoldLabels

variable {D : DefectData.{u} (m + 1)} (A : OrbifoldLabels D)

/-- The whole boundary of the simplex on `ℕ`. -/
theorem sphereComplex_eq_natDual_boundary (ε : ℤˣ) :
    A.sphereComplex ε = A.natDual 0 (boundary (range (m + 1 + 2)))
      (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _)))
      (natSign (facetSigns m ε)) := by
  have h := A.natDual_ball (univ : Finset (Fin (m + 1 + 2))) ε (Equiv.refl ℕ)
    (fun _ _ _ _ h => h) (σ := facetSigns m ε)
    (L := boundary (range (m + 1 + 2))) (fun i _ => by
      simp [facetSigns, sdiff_erase_self (mem_range.2 i.isLt)])
    (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _))) (by
      rw [Equiv.coe_refl, rename_id]
      exact (natFaces_simplexBoundaryBall_univ (m + 1)).symm)
  rw [h, StratifiedComplex.map_congr (f := barycentreMap (Equiv.refl ℕ)) (g := id)
    (fun v _ => by simp [barycentreMap]) (barycentreMap_injective Function.injective_id).injOn,
    StratifiedComplex.map_id]
  rfl

/-- The dual of a side on `ℕ`. -/
theorem ballComplex_eq_natDual_ballFaces (T : Finset (Fin (m + 1 + 2))) (ε : ℤˣ) :
    A.ballComplex T ε = A.natDual 0 (ballFaces (m + 1) T)
      (isFiniteComplex_ballFaces (m + 1) T) (natSign (facetSigns m ε)) := by
  rw [A.natDual_ball T ε (Equiv.refl ℕ) (fun _ _ _ _ h => h) (σ := facetSigns m ε)
      (fun i _ => by simp [facetSigns, sdiff_erase_self (mem_range.2 i.isLt)])
      (isFiniteComplex_ballFaces (m + 1) T) (by rw [Equiv.coe_refl, rename_id]),
    StratifiedComplex.map_congr (f := barycentreMap (Equiv.refl ℕ)) (g := id)
      (fun v _ => by simp [barycentreMap])
      (barycentreMap_injective Function.injective_id).injOn,
    StratifiedComplex.map_id]

theorem isFiniteComplex_sides (T : Finset (Fin (m + 1 + 2))) :
    IsFiniteComplex (ballFaces (m + 1) T ∩ ballFaces (m + 1) Tᶜ) :=
  ⟨⟨(isFiniteComplex_ballFaces _ T).empty_mem, (isFiniteComplex_ballFaces _ Tᶜ).empty_mem⟩,
    fun hs hts => ⟨(isFiniteComplex_ballFaces _ T).mem_of_subset hs.1 hts,
      (isFiniteComplex_ballFaces _ Tᶜ).mem_of_subset hs.2 hts⟩,
    (isFiniteComplex_ballFaces _ T).bounded.imp fun _ h t ht => h t ht.1⟩

/-- The dual of the common boundary on `ℕ`. -/
theorem seamComplex_eq_natDual_sides (T : Finset (Fin (m + 1 + 2))) (ε : ℤˣ) :
    A.seamComplex T ε = A.natDual 1 (ballFaces (m + 1) T ∩ ballFaces (m + 1) Tᶜ)
      (isFiniteComplex_sides T) (natSign (boundarySigns m (Tᶜ.image Fin.val) ε)) := by
  have hfaces : natFaces (simplexBoundarySeam (m + 1) T) =
      ballFaces (m + 1) T ∩ ballFaces (m + 1) Tᶜ := by
    ext t
    constructor
    · rintro ⟨s, rfl | hs, rfl⟩
      · exact ⟨⟨∅, Or.inl rfl, rfl⟩, ∅, Or.inl rfl, rfl⟩
      · exact ⟨⟨s, Or.inr hs.1, rfl⟩, s, Or.inr hs.2, rfl⟩
    · rintro ⟨⟨s, hs, rfl⟩, s', hs', e⟩
      rw [show s' = s from image_injective Fin.val_injective e] at hs'
      refine ⟨s, ?_, rfl⟩
      rcases hs with rfl | hs
      · exact Or.inl rfl
      · exact Or.inr ⟨hs, hs'.resolve_left fun h => hs.1.ne_empty h⟩
  have h := A.dualComplex_eq_natDual (c := 1) (simplexBoundarySeam (m + 1) T)
    (seamSign (m + 1) T ε) (hfaces ▸ isFiniteComplex_sides T)
    (natSign (boundarySigns m (Tᶜ.image Fin.val) ε)) fun l => by
      have hmono : StrictMono (Fin.val : Fin (m + 1 + 2) → ℕ) := Fin.val_strictMono
      have e : range (m + 1 + 2) \ (((Tᶜ \ l.toFinset).sort (· ≤ ·) ++
          l.toFinset.sort (· ≤ ·)).toFinset.image Fin.val) =
          (univ \ ((Tᶜ \ l.toFinset).sort (· ≤ ·) ++
            l.toFinset.sort (· ≤ ·)).toFinset).image Fin.val := by
        rw [image_sdiff _ _ Fin.val_injective]
        congr 1
        ext x
        simp [Fin.exists_iff]
      have hmap : ∀ l' : List (Fin (m + 1 + 2)),
          (l'.map Fin.val).toFinset = l'.toFinset.image Fin.val :=
        fun l' => by ext x; simp
      rw [natSign, inversions_map (hmono.strictMonoOn _), hmap, boundarySigns,
        listingSign, seamSign, ← image_sdiff _ _ Fin.val_injective,
        sort_image_eq_map _ (hmono.strictMonoOn _), sort_image_eq_map _ (hmono.strictMonoOn _),
        ← List.map_append, natSign, inversions_map (hmono.strictMonoOn _), hmap,
        facetSigns, simplexBoundaryOrientation, e,
        sum_image fun a _ b _ h => Fin.val_injective h, pow_add]
      simp only [id_eq, mul_assoc]
  refine h.trans ?_
  simp only [hfaces]

variable {A} {T : Finset (Fin (m + 1 + 2))} {ε : ℤˣ}

/-- The two sides induce one common boundary. -/
theorem seamComplex_compl_neg (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) :
    A.seamComplex Tᶜ (-ε) = A.seamComplex T ε := by
  classical
  obtain ⟨hd, hcard, hU⟩ := move_sets T
  obtain ⟨ω, hω⟩ := exists_isCycleSigns_boundary (m + 1) ε
  obtain ⟨α, hα, hαv, hαb⟩ := exists_isOrientation_side hd hcard
    (fun _ => mem_ballFaces_iff_not_subset hT)
    (fun _ => mem_ballFaces_inter_iff_not_subset hT hTc) (σ := facetSigns m ε)
    (by rw [hU]; exact hω)
  have hneg : IsCycleSigns (m + 1) (boundary (range (m + 1 + 2))) (facetSigns m (-ε))
      fun g => -ω g :=
    ⟨⟨fun g hg => hω.mem_of_ne_zero g fun e => hg (by simp [e]),
      hω.finite.subset fun g hg => fun e => hg (by simp [show ω g = 0 from e]),
      fun g τ => by rw [hω.alternating g τ]; ring,
      fun h => by rw [finsum_neg_distrib, hω.boundary h, neg_zero]⟩,
    fun g hg hm => by
      rw [show facetSigns m (-ε) =
          fun F : Finset ℕ => (-1 : ℤˣ) * (ε * (-1) ^ ((range (m + 1 + 2) \ F).sum id)) from
        funext fun F => by rw [facetSigns, ← mul_assoc, neg_one_mul], natSign_mul, Units.val_mul,
        hω.natSign_eq g hg hm]
      simp⟩
  obtain ⟨α', hα', hαv', hαb'⟩ := exists_isOrientation_side (K := ballFaces (m + 1) Tᶜ)
    (B := ballFaces (m + 1) T ∩ ballFaces (m + 1) Tᶜ) hd.symm (by omega)
    (fun _ => by rw [mem_ballFaces_iff_not_subset hTc, compl_compl])
    (fun _ => by
      rw [mem_ballFaces_inter_iff_not_subset hT hTc, union_comm]
      exact and_congr_right fun _ => and_comm)
    (σ := facetSigns m (-ε)) (ω := fun g => -ω g)
    (by rw [union_comm, hU]; exact hneg)
  have hsum : ∀ g : Fin (m + 1 + 1) → ℕ, ω g = α g - α' g := fun g => by
    by_cases hg : Function.Injective g ∧ univ.image g ∈ boundary (range (m + 1 + 2))
    swap
    · have h0 : α g = 0 := by
        by_contra h0
        obtain ⟨hi, hm⟩ := hα.mem_of_ne_zero g h0
        obtain ⟨hs, hn⟩ := (mem_ballFaces_iff_not_subset hT).1 hm
        exact hg ⟨hi, mem_boundary.2 ⟨hU ▸ hs, fun h =>
          hn ((subset_union_left.trans hU.subset).trans h)⟩⟩
      have h0' : α' g = 0 := by
        by_contra h0
        obtain ⟨hi, hm⟩ := hα'.mem_of_ne_zero g h0
        obtain ⟨hs, hn⟩ := (mem_ballFaces_iff_not_subset hTc).1 hm
        rw [compl_compl] at hs
        exact hg ⟨hi, mem_boundary.2 ⟨hU ▸ union_comm (T.image Fin.val) _ ▸ hs, fun h =>
          hn ((subset_union_right.trans hU.subset).trans h)⟩⟩
      rw [h0, h0', sub_zero]
      by_contra hne
      exact hg (hω.mem_of_ne_zero g hne)
    obtain ⟨hi, hm⟩ := hg
    obtain ⟨hs, hn⟩ := mem_boundary.1 hm
    have hc : (univ.image g).card = m + 1 + 1 := by simp [card_image_of_injective _ hi]
    by_cases hTg : T.image Fin.val ⊆ univ.image g
    · have h0 : α g = 0 := by
        by_contra h0
        exact ((mem_ballFaces_iff_not_subset hT).1 (hα.mem_of_ne_zero g h0).2).2 hTg
      rw [h0, zero_sub, ← hαv' g hi ((mem_ballFaces_iff_not_subset hTc).2 ⟨by
        rwa [compl_compl, union_comm, hU], fun h => hn (hU ▸ union_subset hTg h)⟩),
        hneg.natSign_eq g hi hm, neg_neg]
    · have hTcg : Tᶜ.image Fin.val ⊆ univ.image g := by
        obtain ⟨a, ha⟩ := card_eq_one.1 (show (range (m + 1 + 2) \ univ.image g).card = 1 by
          rw [card_sdiff_of_subset hs, card_range, hc]; omega)
        obtain ⟨x, hx, hxg⟩ := not_subset.1 hTg
        intro y hy
        by_contra hyg
        have h1 : x = a := mem_singleton.1 (ha ▸ mem_sdiff.2
          ⟨hU ▸ mem_union_left _ hx, hxg⟩)
        have h2 : y = a := mem_singleton.1 (ha ▸ mem_sdiff.2
          ⟨hU ▸ mem_union_right _ hy, hyg⟩)
        exact disjoint_left.1 hd hx (h1 ▸ h2 ▸ hy)
      have h0 : α' g = 0 := by
        by_contra h0
        exact ((mem_ballFaces_iff_not_subset hTc).1 (hα'.mem_of_ne_zero g h0).2).2 hTcg
      rw [h0, sub_zero, ← hαv g hi ((mem_ballFaces_iff_not_subset hT).2 ⟨hU.symm ▸ hs, hTg⟩)]
      exact (hω.natSign_eq g hi hm).symm
  rw [A.seamComplex_eq_natDual_sides, A.seamComplex_eq_natDual_sides]
  simp only [compl_compl, Set.inter_comm (ballFaces (m + 1) Tᶜ)]
  refine A.natDual_congr _ fun l hnd hl hlen => ?_
  obtain ⟨f, rfl⟩ : ∃ f : Fin (m + 1) → ℕ, List.ofFn f = l :=
    ⟨fun i => l[i.1]'(by omega),
      List.ext_getElem (by rw [List.length_ofFn]; omega) fun i h₁ h₂ => List.getElem_ofFn h₁⟩
  rw [toFinset_ofFn] at hl
  have hf := List.nodup_ofFn.1 hnd
  have hfin : ∀ {γ : (Fin (m + 1 + 1) → ℕ) → ℤ}, (Function.support γ).Finite →
      (Function.support fun x => γ (Fin.cons x f)).Finite := fun h =>
    h.preimage (f := fun x : ℕ => (Fin.cons x f : Fin (m + 1 + 1) → ℕ))
      (Fin.cons_left_injective (α := fun _ => ℕ) f).injOn
  have e := hω.boundary f
  simp only [hsum] at e
  rw [finsum_sub_distrib (hfin hα.finite) (hfin hα'.finite), hαb f hf hl, hαb' f hf hl,
    sub_eq_zero] at e
  exact (Units.ext e).symm

/-- The dual of a move backwards is that of the opposite move. -/
theorem Move.symm {M N : DefectObj D} {f f' : M ⟶ N} (h : A.Move f f') : A.Move f' f := by
  obtain ⟨hf, hf', S, ε, E, B, B', U, hS, hS', hE, hB, hBo, hB', hBo', e, e'⟩ := h
  have hSc : Sᶜ.Nonempty := nonempty_iff_ne_empty.2 fun h => hS' (compl_eq_empty_iff _ |>.1 h)
  exact ⟨hf', hf, Sᶜ, -ε, E, B', B, U, hSc, fun h => hS.ne_empty (compl_eq_univ_iff _ |>.1 h),
    hE.trans (seamComplex_compl_neg hS hSc).symm, hB', hBo', by rw [compl_compl, neg_neg, hB],
    hBo, e', e⟩

variable (hA : A.HasLowerSpheres)

include hA in
/-- The dual of the boundary of the simplex is modelled on the data. -/
theorem isModelledAt_sphereComplex (ε : ℤˣ) :
    ∀ v ∈ (A.sphereComplex ε).vertices,
      StratifiedComplex.IsModelledAt D.adjacency (A.sphereComplex ε) v := by
  intro v hv
  rw [sphereComplex_eq_natDual_boundary] at hv ⊢
  obtain ⟨hmem, hne, hcard⟩ := A.mem_vertices_natDual.1 hv
  obtain ⟨ω, hω⟩ := exists_isCycleSigns_boundary (m + 1) ε
  have := A.isModelledAt_natDual_of_lowerSpheres hA (Nat.succ_pos m) (c := 0) (N := m + 1) rfl
    zero_le_one (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero _))) hmem hne
    (by omega)
    (isSphere_link_boundary hmem (by rw [card_range]; omega))
    (σ := facetSigns m ε) (ω := ω)
    ⟨hω.mem_of_ne_zero, hω.finite, hω.alternating, fun f _ => hω.boundary f, hω.natSign_eq⟩
  rwa [Equiv.symm_apply_apply] at this

include hA in
/-- The common boundary of two sides is an object. -/
theorem exists_seamObject_of_lowerSpheres (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) (ε : ℤˣ) :
    ∃ E : DefectObj D, E.complex = A.seamComplex T ε := by
  classical
  obtain ⟨hd, hcard, hU⟩ := move_sets T
  obtain ⟨ω, hω⟩ := exists_isCycleSigns_boundary (m + 1) ε
  have hfill := isFilling_side hd (hT.image _) (hTc.image _) hcard
    (fun _ => mem_ballFaces_iff_not_subset hT)
    (fun _ => mem_ballFaces_inter_iff_not_subset hT hTc)
  obtain ⟨α, hα, -, hαb⟩ := exists_isOrientation_side hd hcard
    (fun _ => mem_ballFaces_iff_not_subset hT)
    (fun _ => mem_ballFaces_inter_iff_not_subset hT hTc) (σ := facetSigns m ε)
    (by rw [hU]; exact hω)
  refine ⟨⟨A.seamComplex T ε, fun v hv => ?_⟩, rfl⟩
  rw [A.seamComplex_eq_natDual_sides] at hv ⊢
  obtain ⟨hmem, hne, -⟩ := A.mem_vertices_natDual.1 hv
  obtain ⟨hc, hlink⟩ := hfill.isSphere_link_bound _ hmem hne
  have hm := A.isModelledAt_natDual_of_lowerSpheres hA (Nat.succ_pos m) (c := 1) (N := m) rfl
    le_rfl (isFiniteComplex_sides T) hmem hne (by omega) (by simpa using hlink)
    (hα.isCycleAround_bound (W := range (m + 1 + 2))
      (fun t ht => hU ▸ ((mem_ballFaces_iff_not_subset hT).1 ht).1) _ hαb)
  rwa [Equiv.symm_apply_apply] at hm

include hA in
/-- A side is a bordism to its boundary. -/
theorem exists_sideBordism_of_lowerSpheres (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) {ε : ℤˣ}
    {E : DefectObj D} (hE : E.complex = A.seamComplex T ε) :
    ∃ B : DefectBordism (DefectObj.empty D) E,
      B.complex = A.ballComplex T ε ∧ B.outMap = id := by
  classical
  obtain ⟨hd, hcard, hU⟩ := move_sets T
  obtain ⟨ω, hω⟩ := exists_isCycleSigns_boundary (m + 1) ε
  have hfill := isFilling_side hd (hT.image _) (hTc.image _) hcard
    (fun _ => mem_ballFaces_iff_not_subset hT)
    (fun _ => mem_ballFaces_inter_iff_not_subset hT hTc)
  obtain ⟨α, hα, hαv, hαb⟩ := exists_isOrientation_side hd hcard
    (fun _ => mem_ballFaces_iff_not_subset hT)
    (fun _ => mem_ballFaces_inter_iff_not_subset hT hTc) (σ := facetSigns m ε)
    (by rw [hU]; exact hω)
  have hball := A.ballComplex_eq_natDual_ballFaces T ε
  have hseam := hE.trans (A.seamComplex_eq_natDual_sides T ε)
  refine ⟨{
    complex := A.ballComplex T ε
    inMap := id
    outMap := id
    injOn_in := Set.injOn_id _
    injOn_out := Set.injOn_id _
    label_in := fun s hs => absurd hs (by
      simp [DefectObj.empty, StratifiedComplex.mem_faces, StratifiedComplex.empty])
    label_out := fun s hs => ?_
    disjoint_ends := ?_
    isModelled := fun v hv _ hv' => ?_
    cone_in := fun v hv => absurd hv (by
      simp [DefectObj.empty, StratifiedComplex.vertices, StratifiedComplex.mem_faces,
        StratifiedComplex.empty])
    cone_out := fun v hv => ?_ }, rfl, rfl⟩
  · rw [image_id, hball]
    rw [hseam] at hs ⊢
    exact A.natLabel_end (fun _ h => h.1) _ _ hs
  · refine Set.disjoint_left.2 ?_
    rintro x ⟨y, hy, -⟩ -
    simp [DefectObj.empty, StratifiedComplex.vertices, StratifiedComplex.mem_faces,
      StratifiedComplex.empty] at hy
  · rw [hball] at hv ⊢
    obtain ⟨hmem, hne, hc⟩ := A.mem_vertices_natDual.1 hv
    have hnB : Finset.equivBitIndices v ∉ ballFaces (m + 1) T ∩ ballFaces (m + 1) Tᶜ := fun h => by
      refine hv' ⟨v, ?_, rfl⟩
      rw [hseam, A.mem_vertices_natDual]
      exact ⟨h, hne, by have := (hfill.isSphere_link_bound _ h hne).1; omega⟩
    have hm := A.isModelledAt_natDual_of_lowerSpheres hA (Nat.succ_pos m) (c := 0) (N := m + 1)
      rfl zero_le_one (isFiniteComplex_ballFaces (m + 1) T) hmem hne (by omega)
      (hfill.isSphere_link _ hmem hnB)
      (IsCycleAround.of_isOrientation hα hαv
        (fun ht hu => hfill.isFiniteComplex_bound.mem_of_subset ht hu) hnB)
    rwa [Equiv.symm_apply_apply] at hm
  · rw [hball]
    rw [hseam] at hv ⊢
    obtain ⟨hmem, hne, -⟩ := A.mem_vertices_natDual.1 hv
    have h := A.equivalentRel_natDual_end hfill hfill.isFiniteComplex_bound Set.Subset.rfl hα hαv 1
      (σB := boundarySigns m (Tᶜ.image Fin.val) ε) hmem hne rfl
      fun f hf hm _ => by
        rw [hαb f hf hm, one_mul]
        rfl
    rw [Equiv.symm_apply_apply] at h
    exact h

include hA in
/-- **The sides of a move are bordisms** from the empty object to one object. -/
theorem exists_sideBordisms_of_lowerSpheres (hT : T.Nonempty) (hTc : Tᶜ.Nonempty) (ε : ℤˣ) :
    ∃ (E : DefectObj D) (B B' : DefectBordism (DefectObj.empty D) E),
      E.complex = A.seamComplex T ε ∧ B.complex = A.ballComplex T ε ∧ B.outMap = id ∧
      B'.complex = A.ballComplex Tᶜ (-ε) ∧ B'.outMap = id := by
  obtain ⟨E, hE⟩ := exists_seamObject_of_lowerSpheres hA hT hTc ε
  obtain ⟨B, hB, hBo⟩ := exists_sideBordism_of_lowerSpheres hA hT hTc hE
  obtain ⟨B', hB', hBo'⟩ := exists_sideBordism_of_lowerSpheres hA (T := Tᶜ) (ε := -ε) hTc
    (by rwa [compl_compl]) (hE.trans (seamComplex_compl_neg hT hTc).symm)
  exact ⟨E, B, B', hE, hB, hBo, hB', hBo'⟩

end OrbifoldLabels

end DefectTQFT

end
