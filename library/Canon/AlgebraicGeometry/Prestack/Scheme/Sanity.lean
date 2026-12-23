import Canon.AlgebraicGeometry.Prestack.Scheme
import Canon.AlgebraicGeometry.Prestack.AffineScheme.Sanity
import Mathlib.CategoryTheory.MorphismProperty.Representable

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace AlgebraicGeometry.ConnectiveCommAlgebraModel

/-- `baseChangeMap g hg (r' ⊗ x) = r' • g x`. -/
theorem baseChangeMap_tmul {R R' N N' : Type u} [CommRing R] [CommRing R'] {inst : Algebra R R'}
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N'] (g : N →+ N')
    (hg : ∀ (r : R) (x : N), g (r • x) = algebraMap R R' r • g x) (r' : R') (x : N) :
    baseChangeMap g hg (r' ⊗ₜ[R] x) = r' • g x :=
  rfl

/-- If `R → R'` and `g` are bijective, `R' ⊗_R N → N'` is bijective. -/
theorem baseChangeMap_bijective_of_bijective {R R' N N' : Type u} [CommRing R] [CommRing R']
    (inst : Algebra R R') [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N']
    (hR : Function.Bijective (algebraMap R R')) (g : N →+ N') (hgb : Function.Bijective g)
    (hg : ∀ (r : R) (x : N), g (r • x) = algebraMap R R' r • g x) :
    Function.Bijective (baseChangeMap g hg) := by
  let e := AddEquiv.ofBijective g hgb
  have key : ∀ z : R' ⊗[R] N, (1 : R') ⊗ₜ[R] e.symm (baseChangeMap g hg z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, TensorProduct.tmul_zero]
    | tmul r' x =>
      obtain ⟨s, rfl⟩ := hR.2 r'
      rw [baseChangeMap_tmul, ← hg, show g (s • x) = e (s • x) from rfl, e.symm_apply_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    | add a b ha hb => rw [map_add, map_add, TensorProduct.tmul_add, ha, hb]
  refine ⟨fun a b hab => ?_, fun y => ⟨(1 : R') ⊗ₜ[R] e.symm y, ?_⟩⟩
  · rw [← key a, ← key b, hab]
  · rw [baseChangeMap_tmul, one_smul]
    exact e.apply_symm_apply y

/-- `baseChangeMap` bijectivity transfers along ring and additive isomorphisms on both
sides (`g' = β ∘ g ∘ α` over `ψ = σ ∘ φ ∘ ρ`). -/
theorem baseChangeMap_bijective_of_equiv {T R R' T' M N N' M' : Type u} [CommRing T]
    [CommRing R] [CommRing R'] [CommRing T'] [Algebra R R'] [Algebra T T'] [AddCommGroup M]
    [Module T M] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R' N']
    [AddCommGroup M'] [Module T' M'] (ρ : T ≃+* R) (σ : R' ≃+* T')
    (hψ : ∀ t, algebraMap T T' t = σ (algebraMap R R' (ρ t)))
    (α : M ≃+ N) (hα : ∀ (t : T) (m : M), α (t • m) = ρ t • α m)
    (β : N' ≃+ M') (hβ : ∀ (r : R') (n : N'), β (r • n) = σ r • β n)
    (g : N →+ N') (hg : ∀ (r : R) (x : N), g (r • x) = algebraMap R R' r • g x)
    (g' : M →+ M') (hg' : ∀ (t : T) (x : M), g' (t • x) = algebraMap T T' t • g' x)
    (hgg : ∀ m, g' m = β (g (α m))) (h : Function.Bijective (baseChangeMap g hg)) :
    Function.Bijective (baseChangeMap g' hg') := by
  have hα' : ∀ (r : R) (n : N), α.symm (r • n) = ρ.symm r • α.symm n := fun r n => by
    apply α.injective
    rw [hα, α.apply_symm_apply, α.apply_symm_apply, ρ.apply_symm_apply]
  have hβ' : ∀ (t : T') (m : M'), β.symm (t • m) = σ.symm t • β.symm m := fun t m => by
    apply β.injective
    rw [hβ, β.apply_symm_apply, β.apply_symm_apply, σ.apply_symm_apply]
  let Ψ : R' ⊗[R] N →+ T' ⊗[T] M := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun r' => (TensorProduct.mk T T' M (σ r')).toAddMonoidHom.comp
      α.symm.toAddMonoidHom) (fun a b => by
        ext n
        simp only [map_add, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp,
            LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_coe, Function.comp_apply,
            LinearMap.add_apply, TensorProduct.mk_apply, AddMonoidHom.add_apply]))
    (fun r r' n => by
      simp only [AddEquiv.toAddMonoidHom_eq_coe, Algebra.smul_def, AddMonoidHom.mk'_apply, map_mul,
          AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_coe,
          Function.comp_apply, TensorProduct.mk_apply, hα', map_smul]
      rw [TensorProduct.smul_tmul', Algebra.smul_def, hψ, RingEquiv.apply_symm_apply])
  let Ψ' : T' ⊗[T] M →+ R' ⊗[R] N := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x => (TensorProduct.mk R R' N (σ.symm x)).toAddMonoidHom.comp
      α.toAddMonoidHom) (fun a b => by
        ext n
        simp only [map_add, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp,
            LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_coe, Function.comp_apply,
            LinearMap.add_apply, TensorProduct.mk_apply, AddMonoidHom.add_apply]))
    (fun t x m => by
      simp only [AddEquiv.toAddMonoidHom_eq_coe, Algebra.smul_def, hψ, AddMonoidHom.mk'_apply,
          map_mul, RingEquiv.symm_apply_apply, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
          AddMonoidHom.coe_coe, Function.comp_apply, TensorProduct.mk_apply, hα, map_smul]
      rw [TensorProduct.smul_tmul', Algebra.smul_def])
  have E1 : ∀ z, baseChangeMap g' hg' (Ψ z) = β (baseChangeMap g hg z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r' n => simp only [baseChangeMap, hgg, AddEquiv.toAddMonoidHom_eq_coe,
        TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp,
        LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_coe, Function.comp_apply,
        TensorProduct.mk_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        AddEquiv.apply_symm_apply, hβ, Ψ]
    | add a b ha hb => simp only [map_add, ha, hb]
  have E2 : ∀ z, baseChangeMap g hg (Ψ' z) = β.symm (baseChangeMap g' hg' z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x m => simp only [baseChangeMap, AddEquiv.toAddMonoidHom_eq_coe,
        TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp,
        LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_coe, Function.comp_apply,
        TensorProduct.mk_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, hgg, hβ',
        AddEquiv.symm_apply_apply, Ψ']
    | add a b ha hb => simp only [map_add, ha, hb]
  have E3 : ∀ z, Ψ (Ψ' z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x m => simp only [AddEquiv.toAddMonoidHom_eq_coe, TensorProduct.liftAddHom_tmul,
        AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
        AddMonoidHom.coe_coe, Function.comp_apply, TensorProduct.mk_apply,
        RingEquiv.apply_symm_apply, AddEquiv.symm_apply_apply, Ψ, Ψ']
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine ⟨fun z₁ z₂ hz => ?_, fun y => ?_⟩
  · have := h.1 ((E2 z₁).trans ((congrArg β.symm hz).trans (E2 z₂).symm))
    rw [← E3 z₁, ← E3 z₂, this]
  · obtain ⟨z, hz⟩ := h.2 (β.symm y)
    exact ⟨Ψ z, by rw [E1, hz, β.apply_symm_apply]⟩

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- Every identity `A → A` is flat. -/
theorem isFlatHom_id (A : M.Alg) : M.IsFlatHom (𝟙 A) := by
  have hφ : (M.H0.map (𝟙 A)).right.hom = RingHom.id _ := by
    simp only [CategoryTheory.Functor.map_id, Under.id_right, CommRingCat.hom_id]
  dsimp only [IsFlatHom]
  refine ⟨?_, fun i => baseChangeMap_bijective_of_bijective _ ?_ _ ?_ _⟩
  · rw [hφ]; exact RingHom.Flat.id _
  · show Function.Bijective (M.H0.map (𝟙 A)).right.hom
    rw [hφ]; exact Function.bijective_id
  · rw [M.cohomologyMap_id]; exact Function.bijective_id

/-- Every identity of affine schemes is étale. -/
theorem etale_id (S : M.AffineScheme) : M.etale (𝟙 S) := by
  refine ⟨M.isFlatHom_id _, ?_⟩
  rw [show (M.H0.map (𝟙 S).unop).right = 𝟙 _ by simp only [unop_id, CategoryTheory.Functor.map_id,
      Under.id_right], Spec.map_id]
  infer_instance

/-- Sanity (non-instance): if `H^{-1}(A) ≠ 0`, then `Spec A → Spec k` is not flat, though its
classical truncation may be an isomorphism (e.g. `A = k[ε]`, `|ε| = -1`). -/
theorem not_isFlatHom_of_nontrivial (A : M.Alg) (hA : Nontrivial (M.cohomology A 1))
    (f : M.one ⟶ A) : ¬ M.IsFlatHom f := by
  intro h
  dsimp only [IsFlatHom] at h
  obtain ⟨-, h⟩ := h
  have : Subsingleton (M.cohomology M.one (0 + 1)) := M.one_cohomology (0 + 1) Nat.one_pos
  have : Nontrivial (M.cohomology A (0 + 1)) := hA
  obtain ⟨y, hy⟩ := exists_ne (0 : M.cohomology A (0 + 1))
  obtain ⟨z, hz⟩ := (h 0).2 y
  apply hy
  rw [← hz]
  clear hz hy
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul r x => rw [baseChangeMap_tmul, Subsingleton.elim x 0, map_zero, smul_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

/-- Sanity (non-instance): if `H^{-1}(A) ≠ 0`, `Spec A → Spec k` is not étale. -/
theorem not_etale_of_nontrivial (A : M.Alg) (hA : Nontrivial (M.cohomology A 1))
    (f : M.one ⟶ A) : ¬ M.etale f.op :=
  fun h => M.not_isFlatHom_of_nontrivial A hA f h.1

/-- `H^{-i}` of an isomorphism `A ≅ B`, as an additive equivalence. -/
def cohomologyAddEquiv {A B : M.Alg} (e : A ≅ B) (i : ℕ) : M.cohomology A i ≃+ M.cohomology B i :=
  { M.cohomologyMap e.hom i with
    invFun := M.cohomologyMap e.inv i
    left_inv := fun x => by
      change (M.cohomologyMap e.inv i).comp (M.cohomologyMap e.hom i) x = x
      rw [← M.cohomologyMap_comp, e.hom_inv_id, M.cohomologyMap_id]
      rfl
    right_inv := fun x => by
      change (M.cohomologyMap e.hom i).comp (M.cohomologyMap e.inv i) x = x
      rw [← M.cohomologyMap_comp, e.inv_hom_id, M.cohomologyMap_id]
      rfl }

/-- `H^0` of an isomorphism `A ≅ B`, as a ring isomorphism. -/
def H0RingEquiv {A B : M.Alg} (e : A ≅ B) : (M.H0.obj A).right ≃+* (M.H0.obj B).right :=
  ((Under.forget _).mapIso (M.H0.mapIso e)).commRingCatIsoToRingEquiv

/-- Flatness is invariant under composing with isomorphisms on both sides. -/
theorem isFlatHom_iso_comp {A A' B B' : M.Alg} (a : A' ≅ A) (b : B ≅ B') (f : A ⟶ B)
    (hf : M.IsFlatHom f) : M.IsFlatHom (a.hom ≫ f ≫ b.hom) := by
  have hH : (M.H0.map (a.hom ≫ f ≫ b.hom)).right.hom =
      (M.H0.map b.hom).right.hom.comp ((M.H0.map f).right.hom.comp (M.H0.map a.hom).right.hom) := by
    rw [Functor.map_comp, Functor.map_comp, Under.comp_right, Under.comp_right]
    rfl
  obtain ⟨hf₁, hf₂⟩ := hf
  refine ⟨?_, fun i => ?_⟩
  · rw [hH]
    refine RingHom.Flat.comp (RingHom.Flat.comp ?_ hf₁) ?_
    · exact RingHom.Flat.of_bijective (M.H0RingEquiv a).bijective
    · exact RingHom.Flat.of_bijective (M.H0RingEquiv b).bijective
  · let _ := (M.H0.map f).right.hom.toAlgebra
    let _ := (M.H0.map (a.hom ≫ f ≫ b.hom)).right.hom.toAlgebra
    refine baseChangeMap_bijective_of_equiv (M.H0RingEquiv a) (M.H0RingEquiv b) (fun t => ?_)
      (M.cohomologyAddEquiv a (i + 1)) (fun t m => M.cohomologyMap_smul a.hom _ t m)
      (M.cohomologyAddEquiv b (i + 1)) (fun r n => M.cohomologyMap_smul b.hom _ r n)
      _ _ _ _ (fun m => ?_) (hf₂ i)
    · change (M.H0.map (a.hom ≫ f ≫ b.hom)).right.hom t = _
      rw [hH]
      rfl
    · rw [M.cohomologyMap_comp, M.cohomologyMap_comp]
      rfl

/-- The classical condition of `flatWithClassical P` is invariant under composing with
isomorphisms on both sides, for `P` respecting isomorphisms. -/
theorem classical_iso_comp (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {A A' B B' : M.Alg}
    (a : A' ≅ A) (b : B ≅ B') (f : A ⟶ B) (hf : P (Spec.map (M.H0.map f).right)) :
    P (Spec.map (M.H0.map (a.hom ≫ f ≫ b.hom)).right) := by
  have : IsIso (M.H0.map a.hom).right := (Under.forget _).map_isIso (M.H0.map a.hom)
  have : IsIso (M.H0.map b.hom).right := (Under.forget _).map_isIso (M.H0.map b.hom)
  rw [Functor.map_comp, Functor.map_comp, Under.comp_right, Under.comp_right, Spec.map_comp,
    Spec.map_comp, P.cancel_right_of_respectsIso, P.cancel_left_of_respectsIso]
  exact hf

/-- Sanity (agreement): for `P` respecting isomorphisms of classical schemes,
`flatWithClassical P` respects isomorphisms of `Sch^aff`. -/
theorem flatWithClassical_respectsIso (P : MorphismProperty Scheme.{u}) [P.RespectsIso] :
    (M.flatWithClassical P).RespectsIso := by
  refine MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun f g e hf => ?_
  have hg : g.hom.unop = (Iso.unop (Arrow.rightFunc.mapIso e)).hom ≫ f.hom.unop ≫
      (Iso.unop (Arrow.leftFunc.mapIso e).symm).hom := by
    rw [Arrow.iso_w e]
    simp only [unop_comp, Category.assoc]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hg]
    exact M.isFlatHom_iso_comp _ _ _ hf.1
  · rw [hg]
    exact M.classical_iso_comp P _ _ _ hf.2

/-- A prestack whose values are all singletons is a stack. -/
theorem isStack_of_subsingleton (Y : M.Alg ⥤ Type u) (h1 : ∀ A, Subsingleton (Y.obj A))
    (h2 : ∀ A, Nonempty (Y.obj A)) : M.IsStack Y := by
  intro S ι Si f _ x _
  obtain ⟨t⟩ := h2 S.unop
  exact ⟨t, fun _ _ _ => @Subsingleton.elim _ (h1 _) _ _,
    fun _ _ => @Subsingleton.elim _ (h1 _) _ _⟩

/-- Sanity (degenerate): a prestack with no points over an affine `S` with `H⁰(S) = 0` (the empty
scheme, covered by the empty family) is not a stack. -/
theorem not_isStack_of_isEmpty (Y : M.Alg ⥤ Type u) (S : M.AffineScheme)
    (hS : Subsingleton (M.H0.obj S.unop).right) (hY : IsEmpty (Y.obj S.unop)) :
    ¬ M.IsStack Y := by
  intro h
  have hc : M.IsEtaleCovering (S := S) (Si := fun i : PEmpty.{u + 1} => i.elim)
      (fun i => i.elim) :=
    ⟨fun i => i.elim, fun x => (PrimeSpectrum.isEmpty_iff_subsingleton.2 hS).elim x⟩
  obtain ⟨t, -⟩ := h S PEmpty _ _ hc
    (fun _ _ hf => False.elim (by cases hf with | mk i => exact i.elim))
    (by
      intro _ _ _ _ _ _ _ h₁
      cases h₁ with | mk i => exact i.elim)
  exact hY.elim t

/-- The affine scheme `Spec k` is a stack. -/
theorem isStack_spec_one : M.IsStack (coyoneda.obj (M.spec M.one)) :=
  M.isStack_of_subsingleton _ (fun _ => ⟨fun a b => M.isInitial_one.hom_ext a b⟩)
    fun A => ⟨M.isInitial_one.to A⟩

end AlgebraicGeometry.ConnectiveCommAlgebraModel
