import Canon.Geometry.Manifold.HomotopySphere
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.ConnectedSum.Sanity

noncomputable section

namespace HomotopySphereSanity

open ComplementaryLemmas BordismB Manifold Manifold3.ConnectedSumTest
open scoped ContinuousMap ContDiff

variable {n : ℕ}

/-- The round sphere is a homotopy sphere, with either orientation. -/
theorem isHomotopySphere_sphere (n : ℕ)
    (o : Manifold.Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    IsHomotopySphere ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, o⟩ :=
  ⟨.refl _⟩

/-- The empty manifold is no homotopy sphere. -/
theorem not_isHomotopySphere_of_isEmpty (M : ClosedOrientedManifold n) [IsEmpty M.carrier] :
    ¬ IsHomotopySphere M := fun ⟨h⟩ ↦
  isEmptyElim (h.invFun ⟨EuclideanSpace.single 0 1, by simp⟩)

/-- Every closed oriented manifold is h-cobordant to itself, by the cylinder over it. -/
theorem isHCobordant_refl (M : ClosedOrientedManifold n) : IsHCobordant M M := by
  refine ⟨cylinder M, ⟨⟨_, cylinderProj M, ?_, homotopic_inEnd_comp_cylinderProj M⟩, rfl⟩,
    ⟨_, cylinderProj M, ?_, ((homotopic_inEnd_outEnd_cylinder M).symm.comp (.refl _)).trans
      (homotopic_inEnd_comp_cylinderProj M)⟩, rfl⟩
  · rw [cylinderProj_comp_inEnd]
  · rw [cylinderProj_comp_outEnd]

/-- Manifolds that are h-cobordant are homotopy equivalent. -/
theorem nonempty_homotopyEquiv {M N : ClosedOrientedManifold n} (h : IsHCobordant M N) :
    Nonempty (M.carrier ≃ₕ N.carrier) := by
  obtain ⟨W, ⟨e, -⟩, e', -⟩ := h
  exact ⟨e.trans e'.symm⟩

/-- The empty manifold is not h-cobordant to a manifold with a point, although there are bordisms
from it to spheres. -/
theorem not_isHCobordant_of_isEmpty (M N : ClosedOrientedManifold n) [IsEmpty M.carrier]
    [h : Nonempty N.carrier] : ¬ IsHCobordant M N := fun hMN ↦
  (nonempty_homotopyEquiv hMN).elim fun e ↦ isEmptyElim (e.invFun h.some)

/-- The class of a connected sum of homotopy spheres is the sum of their classes. -/
theorem mk_eq_add {M N P : ClosedOrientedManifold n} (hM : IsHomotopySphere M)
    (hN : IsHomotopySphere N) (hP : IsHomotopySphere P)
    (h : Manifold3.IsConnectedSum M.orientation N.orientation P.orientation) :
    (QuotientAddGroup.mk (.of ⟨P, hP⟩) : HomotopySphereGroup n) =
      QuotientAddGroup.mk (.of ⟨M, hM⟩) + QuotientAddGroup.mk (.of ⟨N, hN⟩) :=
  sub_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
    ⟨⟨M, hM⟩, ⟨N, hN⟩, ⟨P, hP⟩, P, h, isHCobordant_refl P, rfl⟩))

/-- The class of the round sphere is zero. -/
theorem mk_sphere [NeZero n] (h : IsHomotopySphere
    ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, sphereOrientation n⟩) :
    (QuotientAddGroup.mk (.of ⟨_, h⟩) : HomotopySphereGroup n) = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact left_eq_add.1 (mk_eq_add h h h (isConnectedSum_sphere (sphereOrientation n)))

/-- Homotopy spheres that are h-cobordant have the same class. -/
theorem mk_eq_of_isHCobordant [NeZero n] {M N : ClosedOrientedManifold n}
    (hM : IsHomotopySphere M) (hN : IsHomotopySphere N) (h : IsHCobordant M N) :
    (QuotientAddGroup.mk (.of ⟨M, hM⟩) : HomotopySphereGroup n) =
      QuotientAddGroup.mk (.of ⟨N, hN⟩) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty M.carrier := hM.elim fun h ↦ ⟨h.invFun ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hS := isHomotopySphere_sphere n (sphereOrientation n)
  refine (sub_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
    ⟨⟨M, hM⟩, ⟨_, hS⟩, ⟨N, hN⟩, M, isConnectedSum_sphere_right M.orientation (sphereOrientation n),
      h, rfl⟩)) : (QuotientAddGroup.mk (.of ⟨N, hN⟩) : HomotopySphereGroup n) =
        QuotientAddGroup.mk (.of ⟨M, hM⟩) + QuotientAddGroup.mk (.of ⟨_, hS⟩)).symm ▸ ?_
  rw [mk_sphere, add_zero]

/-- Every additive invariant of homotopy spheres up to h-cobordism is a homomorphism on the group:
there are no other relations. -/
theorem exists_addMonoidHom {A : Type*} [AddCommGroup A]
    (f : {M : ClosedOrientedManifold n // IsHomotopySphere M} → A)
    (hf : ∀ M N : {M : ClosedOrientedManifold n // IsHomotopySphere M},
      IsHCobordant M.1 N.1 → f M = f N)
    (hf' : ∀ M N P : {M : ClosedOrientedManifold n // IsHomotopySphere M},
      Manifold3.IsConnectedSum M.1.orientation N.1.orientation P.1.orientation → f P = f M + f N) :
    ∃ F : HomotopySphereGroup n →+ A, ∀ M, F (QuotientAddGroup.mk (.of M)) = f M := by
  refine ⟨QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) ?_, fun M ↦ ?_⟩
  · refine (AddSubgroup.closure_le (FreeAbelianGroup.lift f).ker).2 ?_
    rintro _ ⟨M, N, P, Q, h, h', rfl⟩
    have hQ : IsHomotopySphere Q :=
      ⟨(nonempty_homotopyEquiv h').some.trans P.2.some⟩
    simp [← hf ⟨Q, hQ⟩ P h', hf' M N ⟨Q, hQ⟩ h]
  · exact (QuotientAddGroup.lift_mk _ _ _).trans (FreeAbelianGroup.lift_apply_of _ _)

end HomotopySphereSanity

end
