import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Along
import Mathlib.LinearAlgebra.Determinant

/-!
# Automorphisms of a complex and its determinant line

If the cohomology of a complex `M₀ ⟶ M₁` is free of finite rank, an automorphism of the complex acts
on its determinant line by the quotient of its determinants on the two cohomology groups.

## Main definitions

* `DetCohomology.CohomologyOver`: the cohomology of a complex, as modules over an isomorphic ring.

## Main results

* `DetCohomology.CohomologyOver.exists_value`.
-/

open Matrix

universe u w

namespace DetCohomology

variable {R : Type u} [CommRing R]

/-- The determinant of a quasi-isomorphism of a complex with differential zero. -/
theorem TwoTerm.Hom.det_mul_det_of_d_eq_zero {C : TwoTerm R} (hC : C.d = 0) {F : TwoTerm.Hom C C}
    (hF : F.IsQuis) : F.det * F.f₁.det = F.f₀.det := by
  obtain ⟨s⟩ := hF
  have h := congrArg Matrix.det s.section_eq
  rw [hC, Matrix.zero_mul, sub_zero, det_mul, det_one] at h
  rw [det_eq s, blockDet, dif_pos rfl, numberedDet_self, block, hC, det_fromBlocks_zero₂₁, sign,
    (Nat.even_mul_succ_self C.rk₁).neg_one_pow, one_mul, mul_assoc, mul_comm s.v.det, h, mul_one]

variable {M₀ M₁ : Type u} [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]

section Square

variable {d : M₀ →ₗ[R] M₁} {u₀ : M₀ →+ M₀} {u₁ : M₁ →+ M₁}
  (h₀ : (RingHom.id R).IsBaseChangeMap u₀) (h₁ : (RingHom.id R).IsBaseChangeMap u₁)
  (hj : ∀ m, d (u₀ m) = u₁ (d m))

/-- The identity is a change of base along the identity. -/
theorem isBaseChangeMap_id (M : Type u) [AddCommGroup M] [Module R M] :
    (RingHom.id R).IsBaseChangeMap (AddMonoidHom.id M) where
  map_smul _ _ := rfl
  existsUnique _ _ _ v hv :=
    ⟨{ v with map_smul' := hv }, fun _ ↦ rfl, fun _ hw ↦ LinearMap.ext hw⟩

/-- The map of a complex to itself given by changes of base along the identity. -/
def idSquare : Square d d where
  φ₀ := { u₀ with map_smul' := h₀.map_smul }
  φ₁ := { u₁ with map_smul' := h₁.map_smul }
  comm := hj

/-- Changes of base along the identity are bijective. -/
theorem isQuis_idSquare : (idSquare h₀ h₁ hj).IsQuis := by
  have b₀ := (isBaseChangeMap_id M₀).bijective_of_comp h₀ (idSquare h₀ h₁ hj).φ₀ fun _ ↦ rfl
  have b₁ := (isBaseChangeMap_id M₁).bijective_of_comp h₁ (idSquare h₀ h₁ hj).φ₁ fun _ ↦ rfl
  have hc := (idSquare h₀ h₁ hj).comm
  refine ⟨fun m _ h ↦ b₀.1 (h.trans (map_zero _).symm), fun n hn ↦ ?_, fun y n h ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := b₀.2 n
    exact ⟨m, b₁.1 ((hc m).symm.trans (hn.trans (map_zero _).symm)), rfl⟩
  · obtain ⟨m, rfl⟩ := b₀.2 n
    exact ⟨m, b₁.1 ((hc m).symm.trans h.symm)⟩
  · obtain ⟨y, rfl⟩ := b₁.2 n
    exact ⟨y, 0, by simp⟩

/-- The image of an approximation along changes of base along the identity is its push. -/
theorem mapAlong_id (a : Approx d) :
    a.mapAlong (RingHom.id R) h₀ h₁ hj = a.push (idSquare h₀ h₁ hj) := by
  obtain ⟨⟨n₀, n₁, D⟩, ψ₀, ψ₁, h⟩ := a
  have key : ∀ (E : Matrix (Fin n₁) (Fin n₀) R) (_ : E = D) (χ₀ : (Fin n₀ → R) →ₗ[R] M₀)
      (χ₁ : (Fin n₁ → R) →ₗ[R] M₁) (_ : χ₀ = (idSquare h₀ h₁ hj).φ₀ ∘ₗ ψ₀)
      (_ : χ₁ = (idSquare h₀ h₁ hj).φ₁ ∘ₗ ψ₁) (hc : ∀ x, d (χ₀ x) = χ₁ (E *ᵥ x)),
      (⟨⟨n₀, n₁, E⟩, χ₀, χ₁, hc⟩ : Approx d) =
        Approx.push (idSquare h₀ h₁ hj) ⟨⟨n₀, n₁, D⟩, ψ₀, ψ₁, h⟩ := by
    rintro _ rfl _ _ rfl rfl _
    rfl
  exact key _ (Matrix.map_id D) _ _ (ext_single fun i ↦ by rw [ofColumns_single]; rfl)
    (ext_single fun i ↦ by rw [ofColumns_single]; rfl) _

end Square

/-- The cohomology of the complex `d`, as modules over a ring with a map to that of the complex. -/
structure CohomologyOver {K : Type*} [CommRing K] (θ : K →+* R) (d : M₀ →ₗ[R] M₁) (W₀ W₁ : Type*)
    [AddCommGroup W₀] [Module K W₀] [AddCommGroup W₁] [Module K W₁] where
  /-- The kernel. -/
  ι : W₀ →+ M₀
  ι_smul (c : K) (w : W₀) : ι (c • w) = θ c • ι w
  ι_injective : Function.Injective ι
  d_ι (w : W₀) : d (ι w) = 0
  exists_ι_eq {m : M₀} (hm : d m = 0) : ∃ w, ι w = m
  /-- The cokernel. -/
  π : M₁ →+ W₁
  π_smul (c : K) (m : M₁) : π (θ c • m) = c • π m
  π_surjective : Function.Surjective π
  π_d (m : M₀) : π (d m) = 0
  exists_d_eq {m : M₁} (hm : π m = 0) : ∃ n, d n = m

variable {K : Type*} [CommRing K] {θ : K →+* R} (hθ : Function.Bijective θ) {d : M₀ →ₗ[R] M₁}
  {W₀ W₁ : Type*} [AddCommGroup W₀] [Module K W₀] [AddCommGroup W₁] [Module K W₁]
  (h : CohomologyOver θ d W₀ W₁)

/-- A semilinear map of free modules on coordinates. -/
theorem ofColumns_comp {M W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup W] [Module K W]
    {f : W →+ M} (hf : ∀ (c : K) w, f (c • w) = θ c • f w) {n : ℕ} (b : Module.Basis (Fin n) K W)
    (c : Fin n → K) : ofColumns (R := R) (fun i ↦ f (b i)) (fun i ↦ θ (c i)) =
      f (b.equivFun.symm c) := by
  rw [b.equivFun_symm_apply, map_sum, ofColumns, Module.Basis.constr_apply_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ (hf _ _).symm

/-- A matrix with the coordinates of the images of basis vectors as columns has the determinant of
the endomorphism. -/
theorem det_eq_of_forall_single {W : Type*} [AddCommGroup W] [Module K W] {n : ℕ}
    (b : Module.Basis (Fin n) K W) (f : Module.End K W) (F : Matrix (Fin n) (Fin n) R)
    (hF : ∀ i, F *ᵥ Pi.single i 1 = fun j ↦ θ (b.equivFun (f (b i)) j)) :
    F.det = θ (LinearMap.det f) := by
  rw [← LinearMap.det_toMatrix b, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  have h := congrFun (hF j) i
  rw [mulVec_single_one] at h
  exact h.trans (congrArg θ (LinearMap.toMatrix_apply b b f i j).symm)

include hθ in
/-- **Free cohomology as a resolution.** If the cohomology of a complex is free of finite rank, then
some resolution changes under each automorphism of the complex by the quotient of its determinants
on cohomology. -/
theorem CohomologyOver.exists_transition {n₀ n₁ : ℕ} (b₀ : Module.Basis (Fin n₀) K W₀)
    (b₁ : Module.Basis (Fin n₁) K W₁) :
    ∃ a : Res d, ∀ (χ : Square d d) (hχ : χ.IsQuis) (f₀ : Module.End K W₀)
      (_ : ∀ w, χ.φ₀ (h.ι w) = h.ι (f₀ w)) (f₁ : Module.End K W₁)
      (_ : ∀ m, h.π (χ.φ₁ m) = f₁ (h.π m)),
      transition (a.push hχ) a * θ (LinearMap.det f₁) = θ (LinearMap.det f₀) := by
  have hs {n : ℕ} (x : Fin n → R) : ∃ c : Fin n → K, (fun i ↦ θ (c i)) = x :=
    ⟨fun i ↦ (hθ.2 (x i)).choose, funext fun i ↦ (hθ.2 (x i)).choose_spec⟩
  choose m hm using fun i ↦ h.π_surjective (b₁ i)
  let ψ₀ : (Fin n₀ → R) →ₗ[R] M₀ := ofColumns fun i ↦ h.ι (b₀ i)
  let ψ₁ : (Fin n₁ → R) →ₗ[R] M₁ := ofColumns m
  have hψ₀ : ∀ c : Fin n₀ → K, ψ₀ (fun i ↦ θ (c i)) = h.ι (b₀.equivFun.symm c) :=
    ofColumns_comp h.ι_smul b₀
  have hψ₁ : ∀ c : Fin n₁ → K, h.π (ψ₁ fun i ↦ θ (c i)) = b₁.equivFun.symm c := fun c ↦ by
    rw [b₁.equivFun_symm_apply]
    refine (congrArg h.π (Module.Basis.constr_apply_fintype ..)).trans ((map_sum h.π _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ (h.π_smul _ _).trans (congrArg _ (hm i))))
  let a : Approx d := ⟨⟨n₀, n₁, 0⟩, ψ₀, ψ₁, fun x ↦ by
    obtain ⟨c, rfl⟩ := hs x
    rw [hψ₀, h.d_ι, Matrix.zero_mulVec, map_zero]⟩
  have ha : a.IsQuis := by
    refine ⟨fun x _ hx ↦ ?_, fun m hm ↦ ?_, fun y m hy ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := hs x
      have hc := h.ι_injective ((hψ₀ c).symm.trans (hx.trans (map_zero h.ι).symm))
      rw [b₀.equivFun.symm.map_eq_zero_iff.1 hc]
      exact funext fun _ ↦ map_zero θ
    · obtain ⟨w, rfl⟩ := h.exists_ι_eq hm
      exact ⟨fun i ↦ θ (b₀.equivFun w i), Matrix.zero_mulVec _,
        (hψ₀ _).trans (congrArg h.ι (b₀.equivFun.symm_apply_apply w))⟩
    · obtain ⟨c, rfl⟩ := hs y
      have hc := (hψ₁ c).symm.trans ((congrArg h.π hy).trans (h.π_d m))
      rw [b₁.equivFun.symm.map_eq_zero_iff.1 hc]
      exact ⟨0, (Matrix.mulVec_zero _).trans (funext fun _ ↦ (map_zero θ).symm)⟩
    · obtain ⟨n, hn⟩ := h.exists_d_eq (m := m - ψ₁ fun i ↦ θ (b₁.equivFun (h.π m) i)) (by
        rw [map_sub, hψ₁, b₁.equivFun.symm_apply_apply, sub_self])
      exact ⟨_, n, by rw [hn]; exact (add_sub_cancel _ _).symm⟩
  refine ⟨⟨a, ha⟩, fun χ hχ f₀ h₀ f₁ h₁ ↦ ?_⟩
  obtain ⟨F, g, hF⟩ := Approx.exists_lift (a.push χ) a ha
  have e₀ : F.f₀.det = θ (LinearMap.det f₀) := det_eq_of_forall_single b₀ f₀ _ fun i ↦ by
    obtain ⟨c, hc⟩ := hs (F.f₀ *ᵥ Pi.single i 1)
    have hi := hF.1 (Pi.single i 1)
    rw [← hc, Matrix.zero_mulVec, map_zero, add_zero] at hi
    rw [← hc, ← h.ι_injective ((hψ₀ c).symm.trans (hi.trans ((congrArg χ.φ₀
      (ofColumns_single _ i)).trans (h₀ _)))), b₀.equivFun.apply_symm_apply]
  have e₁ : F.f₁.det = θ (LinearMap.det f₁) := det_eq_of_forall_single b₁ f₁ _ fun i ↦ by
    obtain ⟨c, hc⟩ := hs (F.f₁ *ᵥ Pi.single i 1)
    have hi := congrArg h.π (hF.2 (Pi.single i 1))
    rw [← hc, map_add, h.π_d, add_zero] at hi
    rw [← hc, ← hm, ← h₁, ← (hψ₁ c).symm.trans (hi.trans (congrArg (fun z ↦ h.π (χ.φ₁ z))
      (ofColumns_single _ i))), b₁.equivFun.apply_symm_apply]
  have hq := Approx.isQuis_of_isLift (ha.push hχ) ha hF
  rw [← det_eq_transition (a := Res.push hχ ⟨a, ha⟩) (b := ⟨a, ha⟩) hF, ← e₀, ← e₁]
  exact TwoTerm.Hom.det_mul_det_of_d_eq_zero rfl hq

include hθ in
/-- **The determinant line under an automorphism.** If the cohomology of a complex is free of finite
rank, then an automorphism of the complex acts on its determinant line by the quotient of its
determinants on cohomology. -/
theorem CohomologyOver.exists_value [Module.Projective R M₁] {η : R →+* R} (hη : η = RingHom.id R)
    {u₀ : M₀ →+ M₀} {u₁ : M₁ →+ M₁} (h₀ : η.IsBaseChangeMap u₀) (h₁ : η.IsBaseChangeMap u₁)
    (hj : ∀ m, d (u₀ m) = u₁ (d m)) {n₀ n₁ : ℕ} (b₀ : Module.Basis (Fin n₀) K W₀)
    (b₁ : Module.Basis (Fin n₁) K W₁) {f₀ : Module.End K W₀} (hf₀ : ∀ w, u₀ (h.ι w) = h.ι (f₀ w))
    {f₁ : Module.End K W₁} (hf₁ : ∀ m, h.π (u₁ m) = f₁ (h.π m)) :
    ∃ a : Res d, ∀ ω ω' : detLine d,
      ω'.1 ⟨_, Approx.isQuis_mapAlong h₀ h₁ hj a.2⟩ = η (ω.1 a) →
        θ (LinearMap.det f₁) * ω'.1 a = θ (LinearMap.det f₀) * ω.1 a := by
  subst hη
  obtain ⟨a, ha⟩ := h.exists_transition hθ b₀ b₁
  refine ⟨a, fun ω ω' hω ↦ ?_⟩
  have e : (⟨_, Approx.isQuis_mapAlong h₀ h₁ hj a.2⟩ : Res d) =
    a.push (isQuis_idSquare h₀ h₁ hj) := Subtype.ext (mapAlong_id h₀ h₁ hj a.1)
  rw [e] at hω
  rw [detLine_apply ω' (a.push (isQuis_idSquare h₀ h₁ hj)) a, hω,
    ← ha _ (isQuis_idSquare h₀ h₁ hj) f₀ hf₀ f₁ hf₁, RingHom.id_apply]
  ring

end DetCohomology
