import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartGroupoidData
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ExteriorFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.KoszulFunctor
import Canon.Lemmas.DerivedGeometry.SupportConditions.PushTwisted
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# The arrows between two charts and their forms

Two charts cut out of the point of a nerve by idempotents have the algebra of the arrows from one
to the other.  Coordinates of the forms at the charts compatible with a pairing map to the forms
on these arrows, which pair with the bundle there as they do at the charts.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.SupportConditions.exists_endMap`: the map from a chart at one end.
* `DerivedGeometry.SupportConditions.exists_baseChangePairing`: pairings on base changes.
* `DerivedGeometry.SupportConditions.exists_pairArrows`: the arrows, their forms and the pairing.
* `DerivedGeometry.SupportConditions.smooth_endMap`: the arrows are smooth over either chart.
-/

universe u

open CategoryTheory FintypeCat

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {E W : NerveModule U}

/-- **An end of the arrows.**  Where the idempotent of a chart becomes one, the functions and the
coordinates of the chart map to those of the arrows. -/
theorem exists_endMap {k : Type u} [CommRing k] [∀ S, Algebra k (U.obj S)]
    (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
      U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r)
    {C C₁ : Type u} [CommRing C] [Algebra k C] [CommRing C₁] [Algebra k C₁]
    (g : U.obj point →ₐ[k] C) {ε : U.obj point} (hgsurj : Function.Surjective g)
    (hgzero : ∀ a, g a = 0 → ε * a = 0)
    {V : Type u} [AddCommGroup V] [Module C V] {wc : (eval U point).obj W →+ V}
    (hwc : g.toRingHom.IsBaseChangeMap wc)
    {W₁ : Type u} [AddCommGroup W₁] [Module C₁ W₁]
    {S : FintypeCat.{0}} (ρ : U.obj S →ₐ[k] C₁) {τ : (eval U S).obj W →+ W₁}
    (hτ : ∀ c x, τ (c • x) = ρ c • τ x) (f : point ⟶ S) (hf : ρ (U.map f ε) = 1) :
    ∃ (g' : C →ₐ[k] C₁) (w : V →+ W₁), (∀ a, g' (g a) = ρ (U.map f a)) ∧
      (∀ c x, w (c • x) = g' c • w x) ∧ ∀ x, w (wc x) = τ (transition W f x) := by
  let φ : U.obj point →ₐ[k] C₁ :=
    { ρ.toRingHom.comp (U.map f).hom with
      commutes' := fun r => (congrArg ρ (hk f r)).trans (ρ.commutes r) }
  have hφ : ∀ a, g a = 0 → φ a = 0 := fun a ha => by
    show ρ (U.map f a) = 0
    rw [← one_mul (ρ (U.map f a)), ← hf, ← map_mul, ← map_mul, hgzero a ha, map_zero, map_zero]
  let g' : C →ₐ[k] C₁ :=
    { RingHom.liftOfSurjective g.toRingHom hgsurj
        ⟨φ.toRingHom, fun a ha => RingHom.mem_ker.2 (hφ a (RingHom.mem_ker.1 ha))⟩ with
      commutes' := fun r => by
        rw [← g.commutes r]
        exact (RingHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans (φ.commutes r) }
  have hg' : ∀ a, g' (g a) = ρ (U.map f a) := fun a =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ a
  let : Module C W₁ := Module.compHom W₁ g'.toRingHom
  obtain ⟨w, hw, -⟩ := hwc.existsUnique W₁ (τ.comp (transition W f)) fun a x => by
    show τ (transition W f (a • x)) = g' (g a) • τ (transition W f x)
    rw [hg' a]
    exact (congrArg τ ((transitionMap W f).map_smulₛₗ a x)).trans (hτ _ _)
  exact ⟨g', w.toAddMonoidHom, hg', fun c x => w.map_smul c x, hw⟩

/-- A pairing at the arrows restricts to that of a chart at an end. -/
theorem pairing_endMap (pW : Pairing W E) {C C₁ : Type u} [CommRing C] [CommRing C₁]
    {g : U.obj point →+* C} {n : ℕ}
    {wc : (eval U point).obj W →+ (Fin n → C)} (hwc : g.IsBaseChangeMap wc)
    {E' : Type u} [AddCommGroup E'] [Module C E'] {e : (eval U point).obj E →ₛₗ[g] E'}
    (b : Module.Basis (Fin n) C E')
    (hpair : ∀ x z, ∑ j, b.repr (e z) j * wc x j = g (pW.app point ⟨PUnit.unit⟩ x z))
    {W₁ : Type u} [AddCommGroup W₁] [Module C₁ W₁] {ρ : U.obj arrowSet →+* C₁}
    {τ : (eval U arrowSet).obj W →+ W₁}
    {l : W₁ →ₗ[C₁] (eval U arrowSet).obj E →ₛₗ[ρ] C₁}
    (hl : ∀ x z, l (τ x) z = ρ (pW.app arrowSet ⟨Sum.inl PUnit.unit⟩ x z))
    {f : point ⟶ arrowSet} {g' : C →+* C₁} (hg' : ∀ a, g' (g a) = ρ (U.map f a))
    {w : (Fin n → C) →+ W₁} (hw : ∀ c x, w (c • x) = g' c • w x)
    (hwx : ∀ x, w (wc x) = τ (transition W f x)) (x : Fin n → C) (z : (eval U point).obj E) :
    l (w x) (transition E f z) = g' (∑ j, b.repr (e z) j * x j) := by
  have hx : x ∈ Submodule.span C (Set.range wc) := hwc.span_range ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, rfl⟩ := hy
    rw [hwx, hl, pW.app_transition f ⟨PUnit.unit⟩ _ y z, hpair, hg']
  | zero => simp
  | add y y' _ _ hy hy' => simp [hy, hy', mul_add, Finset.sum_add_distrib]
  | smul a y _ hy =>
    rw [hw, map_smul, LinearMap.smul_apply, hy, smul_eq_mul, ← map_mul, Finset.mul_sum]
    refine congrArg g' (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- A pairing extends to the base change along a map of rings. -/
theorem exists_baseChangePairing {R C₁ M N : Type u} [CommRing R] [CommRing C₁] (ρ : R →+* C₁)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] Module.Dual R N) :
    ∃ (W₁ : Type u) (_ : AddCommGroup W₁) (_ : Module C₁ W₁) (τ : M →+ W₁)
      (l : W₁ →ₗ[C₁] N →ₛₗ[ρ] C₁), (∀ c x, τ (c • x) = ρ c • τ x) ∧
      ∀ x z, l (τ x) z = ρ (p x z) := by
  let := ρ.toAlgebra
  let : Module R (N →ₛₗ[ρ] C₁) := Module.compHom _ ρ
  have : IsScalarTower R C₁ (N →ₛₗ[ρ] C₁) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l₀ : M →ₗ[R] N →ₛₗ[ρ] C₁ :=
    { toFun := fun x =>
        { toFun := fun z => ρ (p x z)
          map_add' := fun z z' => by rw [map_add, map_add]
          map_smul' := fun c z => by rw [map_smul, smul_eq_mul, map_mul]; rfl }
      map_add' := fun x x' => LinearMap.ext fun z => by
        show ρ (p (x + x') z) = ρ _ + ρ _
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c x => LinearMap.ext fun z => by
        show ρ (p (c • x) z) = ρ c * ρ (p x z)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul] }
  refine ⟨TensorProduct R C₁ M, inferInstance, inferInstance,
    (TensorProduct.mk R C₁ M 1).toAddMonoidHom, l₀.liftBaseChange C₁, fun c x => ?_, fun x z => ?_⟩
  · exact (TensorProduct.tmul_smul c (1 : C₁) x).trans (algebraMap_smul C₁ c _).symm
  · exact LinearMap.congr_fun ((LinearMap.liftBaseChange_tmul C₁ l₀ 1 x).trans (one_smul C₁ _)) z

/-- **The arrows between two charts.**  The functions on the arrows from the chart of `ε₂` to that
of `ε`, with the forms there and their pairing with the bundle. -/
theorem exists_pairArrows {k : Type u} [CommRing k] [∀ S, Algebra k (U.obj S)]
    (pW : Pairing W E) {ε ε₂ : U.obj point} (hidem : IsIdempotentElem ε)
    (hidem₂ : IsIdempotentElem ε₂) :
    ∃ (C₁ : Type u) (_ : CommRing C₁) (_ : Algebra k C₁) (W₁ : Type u) (_ : AddCommGroup W₁)
      (_ : Module C₁ W₁) (_ : Module k W₁) (_ : IsScalarTower k C₁ W₁)
      (ρ : U.obj arrowSet →ₐ[k] C₁) (τ : (eval U arrowSet).obj W →+ W₁)
      (l : W₁ →ₗ[C₁] (eval U arrowSet).obj E →ₛₗ[ρ.toRingHom] C₁),
      Function.Surjective ρ ∧
      (∀ a, ρ a = 0 ↔ U.map (point.inlHom point) ε₂ * U.map (point.inrHom point) ε * a = 0) ∧
      ρ (U.map (point.inlHom point) ε₂) = 1 ∧ ρ (U.map (point.inrHom point) ε) = 1 ∧
      (∀ c x, τ (c • x) = ρ c • τ x) ∧
      ∀ x z, l (τ x) z = ρ (pW.app arrowSet ⟨Sum.inl PUnit.unit⟩ x z) := by
  let a₂ : U.obj arrowSet := U.map (point.inlHom point) ε₂
  let a : U.obj arrowSet := U.map (point.inrHom point) ε
  have ha₂ : IsIdempotentElem a₂ := hidem₂.map (U.map (point.inlHom point)).hom
  have ha : IsIdempotentElem a := hidem.map (U.map (point.inrHom point)).hom
  have he : IsIdempotentElem (a₂ * a) := ha₂.mul ha
  let I : Ideal (U.obj arrowSet) := Ideal.span {1 - a₂ * a}
  let C₁ : Type u := U.obj arrowSet ⧸ I
  let ρ : U.obj arrowSet →ₐ[k] C₁ := Ideal.Quotient.mkₐ k I
  have hker : ∀ x, ρ x = 0 ↔ a₂ * a * x = 0 := fun x => by
    show Ideal.Quotient.mk I x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨?_, fun h => ⟨x, ?_⟩⟩
    · rintro ⟨b, rfl⟩
      rw [mul_comm b, ← mul_assoc, mul_sub, he.eq, mul_one, sub_self, zero_mul]
    · rw [mul_sub, mul_one, mul_comm x, h, sub_zero]
  have hone : ∀ x, a₂ * a * x = a₂ * a → ρ x = 1 := fun x hx => by
    rw [← sub_eq_zero, ← map_one ρ, ← map_sub, hker, mul_sub, hx, mul_one, sub_self]
  obtain ⟨W₁, _, _, τ, l, hτ, hl⟩ :=
    exists_baseChangePairing ρ.toRingHom (pW.app arrowSet ⟨Sum.inl PUnit.unit⟩)
  refine ⟨C₁, inferInstance, inferInstance, W₁, inferInstance, inferInstance,
    Module.compHom W₁ (algebraMap k C₁), ?_, ρ, τ, l, Ideal.Quotient.mk_surjective, hker,
    hone a₂ ?_, hone a ?_, hτ, hl⟩
  · exact let := Module.compHom W₁ (algebraMap k C₁)
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  · rw [mul_right_comm, ha₂.eq]
  · rw [mul_assoc, ha.eq]

/-- Smooth arrows are smooth over their first end. -/
theorem smooth_inlHom (hsm : (U.map (vertex (1 : of (Fin 2)))).hom.Smooth) :
    (U.map (point.inlHom point)).hom.Smooth := by
  let σ : of (Fin 2) ≅ arrowSet :=
    FintypeCat.equivEquivIso
      ((finTwoEquiv.trans (Equiv.boolEquivPUnitSumPUnit.{0, 0}.trans (Equiv.sumComm _ _))) :
        Fin 2 ≃ PUnit ⊕ PUnit)
  have h : point.inlHom point = vertex (1 : of (Fin 2)) ≫ σ.hom :=
    FintypeCat.hom_ext _ _ fun _ => rfl
  rw [h, U.map_comp, CommRingCat.hom_comp]
  exact RingHom.Smooth.respectsIso.1 _ (U.mapIso σ).commRingCatIsoToRingEquiv hsm

/-- **The arrows are smooth over a chart at one end.** -/
theorem smooth_endMap {R A C C₁ : Type u} [CommRing R] [CommRing A] [CommRing C] [CommRing C₁]
    {g : R →+* C} (hg : Function.Surjective g) {f : R →+* A} (hf : f.Smooth) {a : A}
    (ha : IsIdempotentElem a) {ρ : A →+* C₁} (hρ : Function.Surjective ρ)
    (hker : ∀ x, ρ x = 0 ↔ a * x = 0) {g' : C →+* C₁} (hg' : ∀ x, g' (g x) = ρ (f x)) :
    g'.Smooth := by
  let := g.toAlgebra
  let := f.toAlgebra
  let := ρ.toAlgebra
  let := g'.toAlgebra
  let := (g'.comp g).toAlgebra
  have : IsScalarTower R C C₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R A C₁ := IsScalarTower.of_algebraMap_eq hg'
  have : Algebra.Smooth R A := hf
  have hone : ρ a = 1 := by
    rw [← sub_eq_zero, ← map_one ρ, ← map_sub, hker, mul_sub, ha.eq, mul_one, sub_self]
  have : IsLocalization.Away a C₁ := by
    refine IsLocalization.away_of_isIdempotentElem ha
      (le_antisymm (fun x hx => Ideal.mem_span_singleton'.2 ⟨x, ?_⟩) ?_) hρ
    · rw [mul_sub, mul_one, mul_comm x, (hker x).1 (RingHom.mem_ker.1 hx), sub_zero]
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
        RingHom.algebraMap_toAlgebra, map_sub, map_one, hone, sub_self]
  have : Algebra.Smooth A C₁ := Algebra.Smooth.of_isLocalization_Away a
  have : Algebra.Smooth R C₁ := Algebra.Smooth.comp R A C₁
  have : Algebra.FormallyUnramified R C :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId R C) hg
  have : Algebra.FormallySmooth C C₁ := Algebra.FormallySmooth.of_restrictScalars R C C₁
  have : Algebra.FiniteType R C := .of_surjective (Algebra.ofId R C) hg
  have : Algebra.FinitePresentation C C₁ :=
    .of_restrict_scalars_finitePresentation R C C₁
  exact RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩

/-- A map to an exterior algebra bijective on homology of degree zero reads it as the scalars. -/
theorem exists_zeroHomologyEquiv {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C]
    {V : Type u} [AddCommGroup V] [Module C V] [Module k V] [IsScalarTower k C V]
    {R : CommDGAlgCat.{u} k} (ρ : R ⟶ exteriorDG k C V)
    (hρ : Function.Bijective (CommDGAlgCat.zeroHomologyMap ρ)) :
    ∃ e : R.zeroHomology ≃ₐ[k] C, ∀ a : CommDGAlgCat.zeroCycles R,
      ρ.hom.toAlgHom a.1 =
        algebraMap C (ExteriorAlgebra C V) (e (CommDGAlgCat.toZeroHomology R a)) := by
  refine ⟨(AlgEquiv.ofBijective _ hρ).trans (exteriorZeroHomology k C V).symm, fun a => ?_⟩
  have hmem : (ρ.hom.toAlgHom a.1 : ExteriorAlgebra C V) ∈ ⋀[C]^0 V :=
    mem_exteriorDeg.1 (show _ ∈ exteriorDeg k C V ((0 : ℕ) : ℤ) from ρ.hom.map_mem a.2.1)
  rw [show ⋀[C]^0 V = 1 from pow_zero _, Submodule.mem_one] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [← hc]
  refine congrArg _ ?_
  show c = (exteriorZeroHomology k C V).symm
    (CommDGAlgCat.zeroHomologyMap ρ (CommDGAlgCat.toZeroHomology R a))
  rw [AlgEquiv.eq_symm_apply, exteriorZeroHomology_apply]
  exact (congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext hc)).trans
    (CommDGAlgCat.zeroHomologyMap_toZeroHomology ρ a).symm

end DerivedGeometry.SupportConditions

end
