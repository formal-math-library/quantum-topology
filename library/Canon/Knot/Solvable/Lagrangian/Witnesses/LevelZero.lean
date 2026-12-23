/-
The intersection form of a bordism with a Lagrangian with duals is hyperbolic.
-/
import Canon.Knot.Solvable.Lagrangian
import Canon.Lemmas.Knot.Solvable.DualLagrangians
import Canon.Lemmas.Knot.Solvable.TrivialCovering
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorCover
import Canon.FurtherNotions.IntersectionNumber.Witnesses.WallForm

/-!
# Lagrangians with duals and hyperbolic forms

The intersection form of an `H₁`-bordism with a Lagrangian with duals is hyperbolic, whatever the
orientation.  At the level zero the coverings are the manifold itself, and nothing more is asked.

## Main results

* `Supplements.exists_hyperbolicBasis`: the hyperbolic basis.
* `TopManifold.hasLagrangianWithDuals_zero_iff`: the level zero.
-/

open AlgebraicTopology CategoryTheory FurtherNotions.Wall MixedLemmas TopManifold Topology

noncomputable section

/-- The second half of a basis may be replaced by its negatives. -/
theorem Supplements.exists_basis_neg_inr {R ι κ H : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] (B : Module.Basis (ι ⊕ κ) R H) : ∃ B' : Module.Basis (ι ⊕ κ) R H,
      (∀ i, B' (.inl i) = B (.inl i)) ∧ ∀ i, B' (.inr i) = -B (.inr i) :=
  ⟨B.unitsSMul (Sum.elim (fun _ => 1) fun _ => -1),
    fun i => by rw [B.unitsSMul_apply, Sum.elim_inl, one_smul],
    fun i => by rw [B.unitsSMul_apply, Sum.elim_inr, Units.neg_smul, one_smul]⟩

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)}

/-- **Hyperbolic forms.**  If an `H₁`-bordism has an `(a)`-Lagrangian with `(b)`-duals, its second
homology has a basis on which the intersection form, for either orientation, is the hyperbolic
one. -/
theorem Supplements.exists_hyperbolicBasis {a b : ℕ} {h : IsH1Bordism i}
    (hL : HasLagrangianWithDuals a b h) (o : Orientation (2 + 2) W) : ∃ (k : ℕ)
      (B : Module.Basis (Fin k ⊕ Fin k) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))),
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inl j)) 0) ∧
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inr i)) (B (.inr j)) 0) ∧
      ∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inr j))
        (if i = j then 1 else 0) := by
  have hW : IsTopologicalManifold (2 + 2) W := h.1.1
  have := hW.t2Space
  have := h.1.2.1
  have := hW.locallyPathConnectedSpace
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 h.2.1
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have := HalfSolvable.pathConnectedSpace_manifoldInterior hW
  obtain ⟨-, -, -, -, -, -, -, -, -, oW, -, -, ⟨k, B, hll, hdd, hld⟩, -⟩ := hL
  rcases orientation_eq_or_eq_neg oW o with rfl | h
  · exact ⟨k, B, hll, hdd, hld⟩
  · obtain ⟨B', hl', hr'⟩ := Supplements.exists_basis_neg_inr B
    refine ⟨k, B', fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [hl', hl']
      exact neg_zero (G := ℤ) ▸ (hll i j).neg_orientation h
    · have h1 := (((hdd i j).neg_orientation h).zsmul_left (-1)).zsmul_right (-1)
      rw [neg_zero, mul_zero, mul_zero, neg_one_zsmul, neg_one_zsmul] at h1
      rwa [hr', hr']
    · have h1 := ((hld i j).neg_orientation h).zsmul_right (-1)
      rw [neg_one_zsmul, neg_one_mul, neg_neg] at h1
      rwa [hl', hr']

/-- **Level zero.**  An `H₁`-bordism has a `(0)`-Lagrangian with `(0)`-duals exactly if its second
homology has a basis on which the intersection form is the hyperbolic one. -/
theorem TopManifold.hasLagrangianWithDuals_zero_iff (h : IsH1Bordism i)
    (o : Orientation (2 + 2) W) :
    HasLagrangianWithDuals 0 0 h ↔ ∃ (k : ℕ)
      (B : Module.Basis (Fin k ⊕ Fin k) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))),
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inl j)) 0) ∧
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inr i)) (B (.inr j)) 0) ∧
      ∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inr j))
        (if i = j then 1 else 0) := by
  refine ⟨fun hL => Supplements.exists_hyperbolicBasis hL o, ?_⟩
  rintro ⟨k, B, hll, -, hld⟩
  have hW : IsTopologicalManifold (2 + 2) W := h.1.1
  have := hW.t2Space
  have := hW.locallyPathConnectedSpace
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 h.2.1
  obtain ⟨e⟩ := (inferInstance : Nonempty W)
  have := Module.Free.of_basis B
  refine Supplements.HasDualClasses.hasLagrangianWithDuals ⟨W, W, _, _, .id W, .id W, e, o, o, k,
    fun i => B (.inl i), fun i => B (.inr i), fun i j => ?_, fun i j => ?_, ?_⟩ le_rfl h
  · have h1 := isIntersectionNumber_id (P := False) (w := e)
      (by rw [if_neg not_false]; exact hll i j)
    rwa [if_neg not_false] at h1
  · exact (push_id (B (.inl i))).symm ▸ isIntersectionNumber_id (hld i j)
  · rw [← B.mk_eq_rank'']
    simp [two_mul]
