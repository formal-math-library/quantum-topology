import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.LevelClasses
import Canon.Lemmas.DerivedGeometry.SupportConditions.StageSupport
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.KoszulFunctor
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap

/-!
# Stages are killed at every chart

Let `G` be a graded chart module killed by forms whose zeros are points of the locus at its chart,
and take a stage of its push-forward.  At a level over this chart and a second one the classes of
the two charts are related through the change of coordinates along the arrows, so powers of every
form vanishing on the locus at the second chart kill the base change of the stage there.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.SupportConditions.arrow_pairing_transition`: a pairing with a section at the
  first end in those with the sections of the chart at the second.
* `DerivedGeometry.SupportConditions.zeroHomologyMap_of_path`: the level read on degree zero.
* `DerivedGeometry.SupportConditions.exists_pow_smul_eq_zero_of_stage`: the stages are killed.
-/

open CategoryTheory FintypeCat Opposite ModuleCat
open scoped TensorProduct

universe u

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule
open DGModule (homClass homCycles)

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {E : NerveModule U}

/-- **The arrows change the coordinates.**  On the arrows into a chart a form evaluated at a
section from the first end is the combination of its values at the sections of the chart from the
second end by the coordinates of the section there. -/
theorem arrow_pairing_transition (hE : IsCartesian E) {n : ℕ}
    (b : Fin n → (eval U point).obj E)
    (ξ : Fin n → (eval U point).obj E →ₗ[U.obj point] U.obj point)
    {C B : Type u} [CommRing C] [CommRing B] [Algebra (U.obj point) C] [Algebra C B]
    (ρ : U.obj arrowSet →+* B)
    (hout : ∀ c, ρ (U.map (inrHom point point) c) = algebraMap C B (algebraMap (U.obj point) C c))
    {ε : U.obj point} (hε : algebraMap (U.obj point) C ε = 1)
    (hdual : ∀ i j, algebraMap (U.obj point) C (ξ j (b i)) = if i = j then 1 else 0)
    (hgen : ∀ x : (eval U point).obj E, ∃ c : Fin n → U.obj point, ε • x = ∑ i, c i • b i)
    (l : (eval U arrowSet).obj E →ₛₗ[ρ] B) (x : (eval U point).obj E) :
    l (transition E (inlHom point point) x) = ∑ j, ρ (formPull ξ j (pointCoords hE point x)) *
      l (transition E (inrHom point point) (b j)) := by
  classical
  let z := (hE.extendEquiv (inrHom point point) PUnit.unit).symm
    (transition E (inlHom point point) x)
  have hz : pointCoords hE point x = z :=
    DFunLike.congr_fun (show mapExtend (𝟙 ((eval U point).obj E)) point = AddMonoidHom.id _ from
      extendScalars_addHom_ext fun a m => mapExtend_tmul _ point a m) z
  have key : ∀ w : Extend (inrHom point point) ((eval U point).obj E),
      l (liftAddHom ((restriction U (inrHom point point)).app E) w) =
        ∑ j, ρ (formPull ξ j w) * l (transition E (inrHom point point) (b j)) := fun w => by
    induction w using extend_induction _ with
    | zero => simp only [map_zero, zero_mul, Finset.sum_const_zero]
    | tmul a y =>
      obtain ⟨c, hc⟩ := hgen y
      have hcoef : ∀ j, algebraMap (U.obj point) C (c j) = algebraMap (U.obj point) C (ξ j y) :=
        fun j => by
          have h := congrArg (fun v => algebraMap (U.obj point) C (ξ j v)) hc
          simp only [map_smul, map_sum, smul_eq_mul, map_mul, hε, one_mul, hdual, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
          exact h.symm
      have hy : l (transition E (inrHom point point) y) =
          l (transition E (inrHom point point) (ε • y)) := by
        rw [(transitionMap E (inrHom point point)).map_smulₛₗ ε y |> fun h =>
          (show transition E (inrHom point point) (ε • y) = _ from h), map_smulₛₗ, smul_eq_mul]
        exact ((congrArg (· * _) ((hout ε).trans ((congrArg (algebraMap C B) hε).trans
          (map_one _)))).trans (one_mul _)).symm
      have hsum : transition E (inrHom point point) (∑ j, c j • b j) =
          ∑ j, U.map (inrHom point point) (c j) • transition E (inrHom point point) (b j) :=
        (map_sum (transition E (inrHom point point)) _ _).trans (Finset.sum_congr rfl fun j _ =>
          (transitionMap E (inrHom point point)).map_smulₛₗ (c j) (b j))
      rw [ModuleCat.liftAddHom_tmul]
      refine (l.map_smulₛₗ a (transition E (inrHom point point) y)).trans ?_
      rw [smul_eq_mul, hy, hc, hsum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smulₛₗ, smul_eq_mul, formPull_tmul, map_mul, hout, hcoef, ← hout, mul_assoc]
    | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  rw [hz, ← key z]
  exact congrArg l
    ((hE.extendEquiv (inrHom point point) PUnit.unit).apply_symm_apply _).symm

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A level read on degree zero.**  When the maps to exterior algebras agree up to a path the
map on homology of degree zero is the map of scalars. -/
theorem zeroHomologyMap_of_path {R R₁ : CommDGAlgCat.{u} k} {C C₁ : Type u} [CommRing C]
    [Algebra k C] [CommRing C₁] [Algebra k C₁] {W W₁ : Type u} [AddCommGroup W] [Module C W]
    [Module k W] [IsScalarTower k C W] [AddCommGroup W₁] [Module C₁ W₁] [Module k W₁]
    [IsScalarTower k C₁ W₁] {ρ : R ⟶ exteriorDG k C W} {e : R.zeroHomology ≃ₐ[k] C}
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R, ρ.hom.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C W) (e (CommDGAlgCat.toZeroHomology R a)))
    {ρ₁ : R₁ ⟶ exteriorDG k C₁ W₁} {e₁ : R₁.zeroHomology ≃ₐ[k] C₁}
    (hρ₁ : ∀ a : CommDGAlgCat.zeroCycles R₁, ρ₁.hom.toAlgHom a.1 =
      algebraMap C₁ (ExteriorAlgebra C₁ W₁) (e₁ (CommDGAlgCat.toZeroHomology R₁ a)))
    {φ : R ⟶ R₁} {g : C →ₐ[k] C₁} {w : W →+ W₁} {hw : ∀ c x, w (c • x) = g c • w x}
    {P : R ⟶ PathForms.obj (exteriorDG k C₁ W₁)} {v v' : Fin 2}
    (hv : P ≫ PathForms.eval _ v = φ ≫ ρ₁)
    (hv' : P ≫ PathForms.eval _ v' = ρ ≫ exteriorMap g w hw) (x : R.zeroHomology) :
    e₁ (CommDGAlgCat.zeroHomologyMap φ x) = g (e x) := by
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective x
  obtain ⟨y, hy⟩ := (CommDGAlgCat.bijective_zeroHomologyMap_of_isHomologyBijective
    (PathForms.isHomologyBijective_const (exteriorDG k C₁ W₁))).2
      (CommDGAlgCat.zeroHomologyMap P (CommDGAlgCat.toZeroHomology R a))
  have hend : ∀ i : Fin 2, CommDGAlgCat.zeroHomologyMap (P ≫ PathForms.eval _ i)
      (CommDGAlgCat.toZeroHomology R a) = y := fun i => by
    rw [CommDGAlgCat.zeroHomologyMap_comp, AlgHom.comp_apply, ← hy, ← AlgHom.comp_apply,
      ← CommDGAlgCat.zeroHomologyMap_comp]
    obtain ⟨b, rfl⟩ := DG.toZeroHomology_surjective y
    rw [CommDGAlgCat.zeroHomologyMap_toZeroHomology]
    exact congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext (PathForms.eval_const i b.1))
  have h := (hend v).trans (hend v').symm
  rw [hv, hv', CommDGAlgCat.zeroHomologyMap_toZeroHomology,
    CommDGAlgCat.zeroHomologyMap_toZeroHomology] at h
  rw [CommDGAlgCat.zeroHomologyMap_toZeroHomology]
  refine (exteriorZeroHomology k C₁ W₁).injective ?_
  rw [exteriorZeroHomology_apply, exteriorZeroHomology_apply]
  refine (congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext ?_)).trans (h.trans
    (congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext ?_)))
  · exact (hρ₁ (CommDGAlgCat.zeroCyclesMap φ a)).symm
  · show exteriorRingHom g.toRingHom w hw (ρ.hom.toAlgHom a.1) =
      algebraMap C₁ (ExteriorAlgebra C₁ W₁) _
    rw [hρ, exteriorRingHom_algebraMap]
    rfl

variable [IsNoetherianRing k] (hE : IsCartesian E) (hU : IsGroupoidNerve U)

set_option synthInstance.maxHeartbeats 100000 in
/-- **The stages are killed at every chart.**  At a chart `R₂` the base change of a stage of the
push-forward from a chart `R` of a graded module killed by the forms `Z` is killed, element by
element, by powers of the forms vanishing on the locus, when a level over the two charts reads
them up to paths and compares their forms by the change of coordinates along the arrows. -/
theorem exists_pow_smul_eq_zero_of_stage {R R₂ R₁ : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    [Fact (IsSemifree R₂)] [Fact (IsSemifree R₁)] (hR : IsSemifree R) (hR₂ : IsSemifree R₂)
    (hR₁ : IsSemifree R₁) [Algebra.FiniteType k R.zeroHomology]
    [Algebra.FiniteType k R₂.zeroHomology] [Algebra.FiniteType k R₁.zeroHomology]
    (hqR : DG.IsQuasiSmoothAlgebra ⟨R, hR⟩) (hqR₂ : DG.IsQuasiSmoothAlgebra ⟨R₂, hR₂⟩)
    (hqR₁ : DG.IsQuasiSmoothAlgebra ⟨R₁, hR₁⟩)
    {φ : R ⟶ R₁} (hφ : CommDGAlgCat.IsFlatMap φ)
    (hφs : (CommDGAlgCat.zeroHomologyMap φ).toRingHom.Smooth)
    {φ₂ : R₂ ⟶ R₁} (hφ₂ : CommDGAlgCat.IsFlatMap φ₂)
    (hφ₂s : (CommDGAlgCat.zeroHomologyMap φ₂).toRingHom.Smooth)
    {N : Set (PrimeSpectrum (DG.SingularityRing R))}
    {N₂ : Set (PrimeSpectrum (DG.SingularityRing R₂))}
    {N₁ : Set (PrimeSpectrum (DG.SingularityRing R₁))}
    (hN : ∀ q p, DG.LiesOver φ q p → (q ∈ N₁ ↔ p ∈ N))
    (hN₂ : ∀ q p, DG.LiesOver φ₂ q p → (q ∈ N₁ ↔ p ∈ N₂))
    -- the first chart and the module
    {n : ℕ} (ξ : Fin n → (eval U point).obj E →ₗ[U.obj point] U.obj point)
    {C : Type u} [CommRing C] [Algebra k C] [Algebra (U.obj point) C]
    {ρR : R ⟶ exteriorDG k C (Fin n → C)} {e : R.zeroHomology ≃ₐ[k] C}
    (hρR : ∀ a : CommDGAlgCat.zeroCycles R, ρR.hom.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
    {cls : Fin n → homCycles (DG.differentials R) (DGModule.self R.obj) (-1)}
    (hcls : ∀ j a, ρR.hom.toAlgHom ((DG.derivationOfCycle (cls j)).1 a) =
      (contractionDerivation k (LinearMap.proj j : (Fin n → C) →ₗ[C] C)).1 (ρR.hom.toAlgHom a))
    (hspan : Submodule.span R.zeroHomology (Set.range fun j => homClass (cls j)) = ⊤)
    (ε : U.obj point) (hε : algebraMap (U.obj point) C ε = 1)
    (hsurj : Function.Surjective (algebraMap (U.obj point) C))
    {M : Type u} [AddCommGroup M] [Module C M] [Module (U.obj point) M]
    [IsScalarTower (U.obj point) C M]
    [Module (MvPolynomial (Fin n) C) M] [IsScalarTower C (MvPolynomial (Fin n) C) M]
    (G : PolyGrading C n M) {Z : Set (MvPolynomial (Fin n) C)}
    (hkill : ∀ f ∈ Z, ∀ v : M, f • v = 0)
    (hZ : ∀ P : Ideal (MvPolynomial (Fin n) C), P.IsPrime → Z ⊆ P →
      ∃ p ∈ N, p.asIdeal.comap (chartForm e cls) = P)
    (L : EquivariantGraded E) (ι : ∀ m, L.piece m ⟶ (pushPoly hE hU ξ G).piece m)
    [∀ m, Mono (ι m)]
    (hact : ∀ m x v, (eval U point).map (ι (m - 2)) (L.act m point ⟨PUnit.unit⟩ x v) =
      (pushPoly hE hU ξ G).act m point ⟨PUnit.unit⟩ x ((eval U point).map (ι m) v))
    -- the second chart and the base change of the stage
    {n₂ : ℕ} {C₂ : Type u} [CommRing C₂] [Algebra k C₂] [Algebra (U.obj point) C₂]
    {ρR₂ : R₂ ⟶ exteriorDG k C₂ (Fin n₂ → C₂)} {e₂ : R₂.zeroHomology ≃ₐ[k] C₂}
    (hρR₂ : ∀ a : CommDGAlgCat.zeroCycles R₂, ρR₂.hom.toAlgHom a.1 =
      algebraMap C₂ (ExteriorAlgebra C₂ (Fin n₂ → C₂)) (e₂ (CommDGAlgCat.toZeroHomology R₂ a)))
    {cls₂ : Fin n₂ → homCycles (DG.differentials R₂) (DGModule.self R₂.obj) (-1)}
    (hcls₂ : ∀ j a, ρR₂.hom.toAlgHom ((DG.derivationOfCycle (cls₂ j)).1 a) =
      (contractionDerivation k (LinearMap.proj j : (Fin n₂ → C₂) →ₗ[C₂] C₂)).1
        (ρR₂.hom.toAlgHom a))
    (ε₂ : U.obj point) (hε₂ : algebraMap (U.obj point) C₂ ε₂ = 1)
    (hsurj₂ : Function.Surjective (algebraMap (U.obj point) C₂))
    (b : Fin n₂ → (eval U point).obj E) {E₂ : Type u} [AddCommGroup E₂] [Module C₂ E₂]
    {e' : (eval U point).obj E →ₛₗ[algebraMap (U.obj point) C₂] E₂}
    (b₂ : Module.Basis (Fin n₂) C₂ E₂) (hb₂ : ∀ i, e' (b i) = b₂ i)
    {F : GradedAction C₂ E₂}
    (f : GradedAction.Hom (L.gradedAction (S := point) ⟨PUnit.unit⟩) F
      (algebraMap (U.obj point) C₂) e')
    (hf : ∀ m, (algebraMap (U.obj point) C₂).IsBaseChangeMap (f.app m).toAddMonoidHom)
    -- the arrows between the charts
    {B : Type u} [CommRing B] [Algebra C B] (σ : C₂ →+* B) (ρ : U.obj arrowSet →+* B)
    (hin : ∀ c, ρ (U.map (inlHom point point) c) = σ (algebraMap (U.obj point) C₂ c))
    (hout : ∀ c, ρ (U.map (inrHom point point) c) =
      algebraMap C B (algebraMap (U.obj point) C c))
    (hρ : Function.Surjective ρ)
    (hker : ∀ a, ρ a = 0 ↔
      U.map (inlHom point point) ε₂ * U.map (inrHom point point) ε * a = 0)
    -- the level over the two charts
    {C₁ : Type u} [CommRing C₁] [Algebra k C₁] {W₁ : Type u} [AddCommGroup W₁] [Module C₁ W₁]
    [Module k W₁] [IsScalarTower k C₁ W₁] {ρR₁ : R₁ ⟶ exteriorDG k C₁ W₁}
    {e₁ : R₁.zeroHomology ≃ₐ[k] C₁}
    (hρR₁ : ∀ a : CommDGAlgCat.zeroCycles R₁, ρR₁.hom.toAlgHom a.1 =
      algebraMap C₁ (ExteriorAlgebra C₁ W₁) (e₁ (CommDGAlgCat.toZeroHomology R₁ a)))
    {g : C →ₐ[k] C₁} {w : (Fin n → C) →+ W₁} {hw : ∀ c x, w (c • x) = g c • w x}
    {P : R ⟶ PathForms.obj (exteriorDG k C₁ W₁)} {v v' : Fin 2}
    (hv : P ≫ PathForms.eval _ v = φ ≫ ρR₁)
    (hv' : P ≫ PathForms.eval _ v' = ρR ≫ exteriorMap g w hw)
    {g₂ : C₂ →ₐ[k] C₁} {w₂ : (Fin n₂ → C₂) →+ W₁} {hw₂ : ∀ c x, w₂ (c • x) = g₂ c • w₂ x}
    {P₂ : R₂ ⟶ PathForms.obj (exteriorDG k C₁ W₁)} {v₂ v₂' : Fin 2}
    (hv₂ : P₂ ≫ PathForms.eval _ v₂ = φ₂ ≫ ρR₁)
    (hv₂' : P₂ ≫ PathForms.eval _ v₂' = ρR₂ ≫ exteriorMap g₂ w₂ hw₂)
    (κ : C₁ →+* B) (hκ : ∀ c, κ (g c) = algebraMap C B c) (hκ₂ : ∀ c, κ (g₂ c) = σ c)
    {m : Fin n → Module.Dual C₁ W₁} (hm : ∀ j x, m j (w x) = g (x j))
    {a : Fin n₂ → Fin n → C₁} (ha : ∀ i x, ∑ j, a i j * m j (w₂ x) = g₂ (x i))
    (haκ : ∀ i j, κ (a i j) = ρ (formPull ξ j (pointCoords hE point (b i))))
    -- the form
    {h : MvPolynomial (Fin n₂) C₂}
    (hh : chartForm e₂ cls₂ h ∈ PrimeSpectrum.vanishingIdeal N₂)
    (x : (F.toFamily b₂).Total) : ∃ r : ℕ, h ^ r • x = 0 := by
  obtain ⟨η, hη, hη₂⟩ := exists_isRelatedClass_levelClasses hR hR₂ hR₁ hqR hqR₂ hqR₁ hρR hρR₂
    hρR₁ (l := fun j => (LinearMap.proj j : (Fin n → C) →ₗ[C] C))
    (l₂ := fun i => (LinearMap.proj i : (Fin n₂ → C₂) →ₗ[C₂] C₂)) hcls hcls₂ hv hv' hv₂ hv₂'
    hm ha
  let ι₁ : B →+* B ⊗[C] MvPolynomial (Fin n) C := Algebra.TensorProduct.includeLeftRingHom
  obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero_of_pullbackLocus hR hR₂ hR₁ hqR hqR₂ hqR₁ hφ hφs hφ₂
    hφ₂s (α := ι₁.comp (algebraMap C B)) (α₂ := ι₁.comp σ) e hspan e₂ hN hN₂
    (a := fun i j => e₁.symm (a i j)) (fun i => ⟨η, hη, hη₂ i⟩) hZ
    (ι₁.comp (κ.comp e₁.toRingHom)) (fun j => (1 : B) ⊗ₜ MvPolynomial.X j)
    (fun y => congrArg ι₁ ((congrArg κ (zeroHomologyMap_of_path hρR hρR₁ hv hv' y)).trans (hκ _)))
    (fun y => congrArg ι₁
      ((congrArg κ (zeroHomologyMap_of_path hρR₂ hρR₁ hv₂ hv₂' y)).trans (hκ₂ _)))
    hh
  obtain ⟨j, hj, hlin⟩ := exists_chartEmbedding hE hU ξ σ ρ G hin hout ε ε₂ hε hsurj hρ hker hε₂
    hsurj₂ L ι hact f hf b b₂ hb₂
  let : Module (B ⊗[C] MvPolynomial (Fin n) C) (B ⊗[C] M) :=
    Module.compHom (B ⊗[C] M) (TwistedTensor.action C B n B M).toRingHom
  refine ⟨r, hr (B ⊗[C] M) (fun p hp t => ?_) (F.toFamily b₂).Total j hj (fun p t => ?_) x⟩
  · have hright : MvPolynomial.eval₂Hom (ι₁.comp (algebraMap C B))
        (fun j => (1 : B) ⊗ₜ MvPolynomial.X j) =
        (Algebra.TensorProduct.includeRight : MvPolynomial (Fin n) C →ₐ[C] _).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        exact ((Algebra.TensorProduct.includeRight :
          MvPolynomial (Fin n) C →ₐ[C] B ⊗[C] _).commutes c).symm) fun j => by
        rw [MvPolynomial.eval₂Hom_X']
        rfl
    rw [hright]
    change TwistedTensor.action C B n B M ((1 : B) ⊗ₜ p) t = 0
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | tmul c y => rw [TwistedTensor.action_tmul, hkill p hp, TensorProduct.tmul_zero]
    | add y z hy hz => rw [map_add, hy, hz, add_zero]
  · refine (hlin p t).trans ?_
    change TwistedTensor.action C B n B M _ (j t) = TwistedTensor.action C B n B M _ (j t)
    refine congrArg (fun q : MvPolynomial (Fin n₂) C₂ →+* B ⊗[C] MvPolynomial (Fin n) C =>
      TwistedTensor.action C B n B M (q p) (j t)) ?_
    refine congrArg (MvPolynomial.eval₂Hom _) (funext fun i => Finset.sum_congr rfl fun l _ => ?_)
    show _ = ι₁ (κ (e₁ (e₁.symm (a i l)))) * ((1 : B) ⊗ₜ MvPolynomial.X l)
    rw [e₁.apply_symm_apply, haκ, Algebra.TensorProduct.includeLeftRingHom_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end DerivedGeometry.SupportConditions

end
