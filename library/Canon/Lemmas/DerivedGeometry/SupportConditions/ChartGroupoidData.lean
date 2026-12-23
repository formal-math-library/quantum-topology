/-
The groupoid of a chart of an admissible nerve.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.PushTwisted
import Canon.Lemmas.DerivedGeometry.SupportConditions.SectionDimension
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.AdmissibleOfFiniteType
import Mathlib.RingTheory.Localization.Away.Lemmas

/-!
# The groupoid of a chart

Let `U` be an admissible nerve with smooth arrows and `C` the quotient of the functions at the
point cut out by an idempotent `ε`, as for a chart of an atlas.  The arrows with both ends in the
chart form an algebra `C₁` over `C` with two maps from `C` and a diagonal: `C₁` is smooth, so flat
and Noetherian, and the diagonal has finite projective dimension.  The matrix changing the
coordinates of sections spanning a bundle over the chart is the unit matrix on the diagonal.

## Main results

* `DerivedGeometry.SupportConditions.exists_chartGroupoid`: the arrows of a chart.
* `DerivedGeometry.SupportConditions.diag_arrowMatrix`: the matrix on the diagonal.
* `DerivedGeometry.SupportConditions.exists_chartCoordinates`: sections and dual forms at the
  point from a basis over the chart.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule ChangeOfRings ModuleCat

/-- The diagonal, as a map of sets. -/
def foldHom : arrowSet ⟶ point :=
  homMk fun _ => PUnit.unit

theorem inlHom_foldHom : inlHom point point ≫ foldHom = 𝟙 point :=
  FintypeCat.hom_ext _ _ fun _ => rfl

theorem inrHom_foldHom : inrHom point point ≫ foldHom = 𝟙 point :=
  FintypeCat.hom_ext _ _ fun _ => rfl

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

theorem map_foldHom_inlHom (a : U.obj point) :
    U.map foldHom (U.map (inlHom point point) a) = a := by
  rw [← ConcreteCategory.comp_apply, ← U.map_comp, inlHom_foldHom, U.map_id]
  rfl

theorem map_foldHom_inrHom (a : U.obj point) :
    U.map foldHom (U.map (inrHom point point) a) = a := by
  rw [← ConcreteCategory.comp_apply, ← U.map_comp, inrHom_foldHom, U.map_id]
  rfl

/-- Smooth arrows are smooth over their second end. -/
theorem smooth_inrHom (hsm : (U.map (vertex (1 : of (Fin 2)))).hom.Smooth) :
    (U.map (inrHom point point)).hom.Smooth := by
  let σ : of (Fin 2) ≅ arrowSet :=
    FintypeCat.equivEquivIso
      ((finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit.{0, 0}) : Fin 2 ≃ PUnit ⊕ PUnit)
  have h : inrHom point point = vertex (1 : of (Fin 2)) ≫ σ.hom :=
    FintypeCat.hom_ext _ _ fun _ => rfl
  rw [h, U.map_comp, CommRingCat.hom_comp]
  exact RingHom.Smooth.respectsIso.1 _ (U.mapIso σ).commRingCatIsoToRingEquiv hsm

variable {C : Type u} [CommRing C] [Algebra (U.obj point) C]

/-- **The groupoid of a chart.** -/
theorem exists_chartGroupoid {d : ℕ} (hU : IsAdmissible U d)
    (hsm : (U.map (vertex (1 : of (Fin 2)))).hom.Smooth) (ε : U.obj point)
    (hidem : IsIdempotentElem ε) (hε : algebraMap (U.obj point) C ε = 1)
    (hsurj : Function.Surjective (algebraMap (U.obj point) C))
    (hzero : ∀ a, algebraMap (U.obj point) C a = 0 → ε * a = 0) :
    IsNoetherianRing C ∧
    ∃ (C₁ : Type u) (_ : CommRing C₁) (_ : Algebra C C₁) (σ : C →+* C₁)
      (ρ : U.obj arrowSet →+* C₁) (ε₁ : C₁ →+* C),
      (∀ c, ρ (U.map (inlHom point point) c) = σ (algebraMap (U.obj point) C c)) ∧
      (∀ c, ρ (U.map (inrHom point point) c) =
        algebraMap C C₁ (algebraMap (U.obj point) C c)) ∧
      Function.Surjective ρ ∧
      (∀ a, ρ a = 0 ↔ U.map (inlHom point point) ε * U.map (inrHom point point) ε * a = 0) ∧
      (∀ a, ε₁ (ρ a) = algebraMap (U.obj point) C (U.map foldHom a)) ∧
      (∀ c, ε₁ (algebraMap C C₁ c) = c) ∧ (∀ c, ε₁ (σ c) = c) ∧
      IsNoetherianRing C₁ ∧ Algebra.Smooth C C₁ ∧ Module.Flat C C₁ ∧
      ∃ D, letI := Module.compHom C ε₁
        HasProjectiveDimensionLT (ModuleCat.of C₁ C) (D + 1) := by
  have := hU.isNoetherianRing
  have hC : IsNoetherianRing C := isNoetherianRing_of_surjective _ _ _ hsurj
  refine ⟨hC, ?_⟩
  obtain ⟨k, _, _, f, -, -⟩ := hU.base
  let e : U.obj arrowSet := U.map (inlHom point point) ε * U.map (inrHom point point) ε
  have he : IsIdempotentElem e :=
    (hidem.map (U.map (inlHom point point)).hom).mul (hidem.map (U.map (inrHom point point)).hom)
  let C₁ : Type u := U.obj arrowSet ⧸ Ideal.span {1 - e}
  let ρ : U.obj arrowSet →+* C₁ := Ideal.Quotient.mk _
  have hρ : Function.Surjective ρ := Ideal.Quotient.mk_surjective
  have hker : ∀ a, ρ a = 0 ↔ e * a = 0 := fun a => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨?_, fun h => ⟨a, ?_⟩⟩
    · rintro ⟨b, rfl⟩
      rw [mul_comm b, ← mul_assoc, mul_sub, he.eq, mul_one, sub_self, zero_mul]
    · rw [mul_sub, mul_one, mul_comm, h, sub_zero]
  have hend : ∀ (i : U.obj point →+* U.obj arrowSet), e * i ε = e →
      RingHom.ker (algebraMap (U.obj point) C) ≤ RingHom.ker (ρ.comp i) := fun i hi a ha => by
    rw [RingHom.mem_ker, RingHom.comp_apply, hker, ← hi, mul_assoc, ← map_mul,
      hzero a (RingHom.mem_ker.1 ha), map_zero, mul_zero]
  have hel : e * U.map (inlHom point point) ε = e := by
    change U.map (inlHom point point) ε * U.map (inrHom point point) ε *
      U.map (inlHom point point) ε = _
    rw [mul_right_comm, (hidem.map (U.map (inlHom point point)).hom).eq]
  have her : e * U.map (inrHom point point) ε = e := by
    change U.map (inlHom point point) ε * U.map (inrHom point point) ε *
      U.map (inrHom point point) ε = _
    rw [mul_assoc, (hidem.map (U.map (inrHom point point)).hom).eq]
  let σ : C →+* C₁ := RingHom.liftOfSurjective (algebraMap (U.obj point) C) hsurj
    ⟨ρ.comp (U.map (inlHom point point)).hom, hend _ hel⟩
  let τ : C →+* C₁ := RingHom.liftOfSurjective (algebraMap (U.obj point) C) hsurj
    ⟨ρ.comp (U.map (inrHom point point)).hom, hend _ her⟩
  have hσ : ∀ c, σ (algebraMap (U.obj point) C c) = ρ (U.map (inlHom point point) c) := fun c =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ c
  have hτ : ∀ c, τ (algebraMap (U.obj point) C c) = ρ (U.map (inrHom point point) c) := fun c =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ c
  let δ : C₁ →+* C := Ideal.Quotient.lift _
    ((algebraMap (U.obj point) C).comp (U.map foldHom).hom) fun a ha => by
      have h := (hker a).1 (Ideal.Quotient.eq_zero_iff_mem.2 ha)
      have hfe : algebraMap (U.obj point) C (U.map foldHom e) = 1 := by
        rw [map_mul, map_foldHom_inlHom, map_foldHom_inrHom, map_mul, hε, one_mul]
      have := congrArg (fun z => algebraMap (U.obj point) C (U.map foldHom z)) h
      simp only [map_mul, map_zero, hfe, one_mul] at this
      exact this
  have hδ : ∀ a, δ (ρ a) = algebraMap (U.obj point) C (U.map foldHom a) := fun a => rfl
  have hδτ : ∀ c, δ (τ c) = c := fun c => by
    obtain ⟨c, rfl⟩ := hsurj c
    rw [hτ, hδ, map_foldHom_inrHom]
  have hδσ : ∀ c, δ (σ c) = c := fun c => by
    obtain ⟨c, rfl⟩ := hsurj c
    rw [hσ, hδ, map_foldHom_inlHom]
  let := τ.toAlgebra
  let : Algebra (U.obj point) (U.obj arrowSet) := (U.map (inrHom point point)).hom.toAlgebra
  have : IsScalarTower (U.obj point) C C₁ := .of_algebraMap_eq fun c => (hτ c).symm
  have : Algebra.Smooth (U.obj point) (U.obj arrowSet) := smooth_inrHom hsm
  have : IsLocalization.Away e C₁ :=
    IsLocalization.away_of_isIdempotentElem he Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Smooth (U.obj arrowSet) C₁ := Algebra.Smooth.of_isLocalization_Away e
  have : Algebra.Smooth (U.obj point) C₁ := Algebra.Smooth.comp _ (U.obj arrowSet) C₁
  have : IsLocalization.Away ε C := by
    refine IsLocalization.away_of_isIdempotentElem hidem (le_antisymm (fun a ha => ?_) ?_) hsurj
    · refine Ideal.mem_span_singleton'.2 ⟨a, ?_⟩
      rw [mul_sub, mul_one, mul_comm a, hzero a (RingHom.mem_ker.1 ha), sub_zero]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
        map_one, hε, sub_self]
  have : Algebra.FormallySmooth C C₁ :=
    Algebra.FormallySmooth.localization_base (R := U.obj point) (Submonoid.powers ε)
  have : Algebra.FiniteType (U.obj point) C :=
    .of_surjective (Algebra.ofId (U.obj point) C) hsurj
  have : Algebra.FinitePresentation C C₁ :=
    .of_restrict_scalars_finitePresentation (U.obj point) C C₁
  have hsmooth : Algebra.Smooth C C₁ := ⟨inferInstance, inferInstance⟩
  let : Algebra ℚ C :=
    ((algebraMap (U.obj point) C).comp (f.comp (algebraMap ℚ k))).toAlgebra
  exact ⟨C₁, inferInstance, τ.toAlgebra, σ, ρ, δ, fun c => (hσ c).symm, fun c => (hτ c).symm, hρ,
    hker, hδ, hδτ, hδσ, Algebra.FiniteType.isNoetherianRing C C₁, hsmooth, inferInstance,
    exists_hasProjectiveDimensionLT_of_smooth_section C C₁ { δ with commutes' := hδτ }⟩

variable {E : NerveModule U} (hE : IsCartesian E) {n : ℕ} (b : Fin n → (eval U point).obj E)
  (ξ : Fin n → (eval U point).obj E →ₗ[U.obj point] U.obj point)

omit [Algebra (U.obj point) C] [CommRing C] in
/-- A form pulled back to the arrows, on the diagonal. -/
theorem map_foldHom_formPull_pointCoords (j : Fin n) (e : (eval U point).obj E) :
    U.map foldHom (formPull ξ j (pointCoords hE point e)) = ξ j e := by
  let z := (hE.extendEquiv (inrHom point point) PUnit.unit).symm
    (transition E (inlHom point point) e)
  have hz : pointCoords hE point e = z :=
    DFunLike.congr_fun (show mapExtend (𝟙 ((eval U point).obj E)) point = AddMonoidHom.id _ from
      extendScalars_addHom_ext fun a m => mapExtend_tmul _ point a m) z
  have hid : ∀ (f : point ⟶ arrowSet) (x : (eval U point).obj E), f ≫ foldHom = 𝟙 point →
      transition E foldHom (transition E f x) = x := fun f x hf => by
    have h₁ := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (E.presheaf.map_comp f.op.op foldHom.op.op)) x
    refine h₁.symm.trans ((congrArg (fun g : point ⟶ point => E.presheaf.map g.op.op x) hf).trans ?_)
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (E.presheaf.map_id (op (op point)))) x
  have key : ∀ w : Extend (inrHom point point) ((eval U point).obj E),
      U.map foldHom (formPull ξ j w) =
        ξ j (transition E foldHom (liftAddHom ((restriction U (inrHom point point)).app E) w)) := by
    intro w
    refine extend_induction (p := fun w => U.map foldHom (formPull ξ j w) =
      ξ j (transition E foldHom (liftAddHom ((restriction U (inrHom point point)).app E) w)))
      _ w ?_ (fun a x => ?_) fun p q hp hq => ?_
    · simp only [map_zero]
    · rw [formPull_tmul, map_mul, map_foldHom_inrHom, liftAddHom_tmul]
      have h := toSemilinearAddHom_smul ((restriction U foldHom).app E) a
        (transition E (inrHom point point) x)
      refine Eq.trans ?_ (congrArg (ξ j) h).symm
      rw [map_smul, smul_eq_mul]
      exact congrArg (_ * ξ j ·) (hid _ x inrHom_foldHom).symm
    · simp only [map_add, hp, hq]
  rw [hz, key]
  exact congrArg (ξ j) ((congrArg (transition E foldHom)
    ((hE.extendEquiv (inrHom point point) PUnit.unit).apply_symm_apply _)).trans
      (hid _ e inlHom_foldHom))

/-- **The matrix changing coordinates is the unit matrix on the diagonal.** -/
theorem diag_arrowMatrix {C₁ : Type u} [CommRing C₁] (ρ : U.obj arrowSet →+* C₁)
    (ε₁ : C₁ →+* C) (hρ : ∀ a, ε₁ (ρ a) = algebraMap (U.obj point) C (U.map foldHom a))
    (hdual : ∀ i j, algebraMap (U.obj point) C (ξ j (b i)) = if i = j then 1 else 0)
    (i j : Fin n) : ε₁ (arrowMatrix hE b ξ ρ i j) = if i = j then 1 else 0 := by
  rw [arrowMatrix, hρ, map_foldHom_formPull_pointCoords, hdual]

omit hE b ξ in
/-- **Coordinates at a chart.**  A basis over the chart lifts to sections at the point with forms
dual to them on the chart, spanning what the idempotent of the chart cuts out. -/
theorem exists_chartCoordinates {ε : U.obj point} (hε : algebraMap (U.obj point) C ε = 1)
    (hsurj : Function.Surjective (algebraMap (U.obj point) C))
    (hzero : ∀ a, algebraMap (U.obj point) C a = 0 → ε * a = 0)
    {F : Type u} [AddCommGroup F] [Module C F] (π : (eval U point).obj E →+ F)
    (hπsmul : ∀ (a : U.obj point) (x : (eval U point).obj E),
      π (a • x) = algebraMap (U.obj point) C a • π x)
    (hπsurj : Function.Surjective π)
    (hπzero : ∀ x : (eval U point).obj E, π x = 0 → ε • x = 0)
    (v : Module.Basis (Fin n) C F) :
    ∃ (b : Fin n → (eval U point).obj E)
      (ξ : Fin n → (eval U point).obj E →ₗ[U.obj point] U.obj point),
      (∀ i, π (b i) = v i) ∧
      (∀ j x, algebraMap (U.obj point) C (ξ j x) = v.repr (π x) j) ∧
      (∀ i j, algebraMap (U.obj point) C (ξ j (b i)) = if i = j then 1 else 0) ∧
      ∀ x : (eval U point).obj E, ∃ c : Fin n → U.obj point, ε • x = ∑ i, c i • b i := by
  classical
  choose b hb using fun i => hπsurj (v i)
  let s := Function.surjInv hsurj
  have hs : ∀ x : C, algebraMap (U.obj point) C (s x) = x := Function.surjInv_eq hsurj
  have hcut : ∀ a a', algebraMap (U.obj point) C a = algebraMap (U.obj point) C a' →
      ε * a = ε * a' := fun a a' h => by
    rw [← sub_eq_zero, ← mul_sub]
    exact hzero _ (by rw [map_sub, h, sub_self])
  let ξ : Fin n → (eval U point).obj E →ₗ[U.obj point] U.obj point := fun j =>
    { toFun := fun x => ε * s (v.repr (π x) j)
      map_add' := fun x y => (hcut _ _ (by simp [hs])).trans (mul_add _ _ _)
      map_smul' := fun a x => (hcut _ _ (by simp [hs, hπsmul, Algebra.smul_def])).trans (mul_left_comm _ a _) }
  have hξ : ∀ j x, algebraMap (U.obj point) C (ξ j x) = v.repr (π x) j := fun j x => by
    change algebraMap (U.obj point) C (ε * _) = _
    rw [map_mul, hε, one_mul, hs]
  refine ⟨b, ξ, hb, hξ, fun i j => ?_, fun x => ⟨fun i => ξ i x, ?_⟩⟩
  · rw [hξ, hb, v.repr_self, Finsupp.single_apply]
  · have h : π (x - ∑ i, ξ i x • b i) = 0 := by
      rw [map_sub, map_sum]
      simp only [hπsmul, hξ, hb, v.sum_repr, sub_self]
    have h0 := hπzero _ h
    rw [smul_sub, sub_eq_zero, Finset.smul_sum] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    change (ε * (ε * s _)) • b i = (ε * s _) • b i
    exact congrArg (· • b i) (hcut _ _ (by rw [map_mul, hε, one_mul]))

end DerivedGeometry.SupportConditions
