import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff
import Canon.Lemmas.DerivedGeometry.SingularSupport.ClassPairing
import Canon.Lemmas.DerivedGeometry.SingularSupport.SingularityMap
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift

/-!
# Classes of degree two with values in another algebra

Let `f : A ⟶ B` be a map of semifree algebras.  The classes of maps of degree `-1` from the
differentials of `A` to `B` are given by their values in `H₀(B)` on the generators of degree one, up
to values coming from degree zero.  When `A` is quasi-smooth, of finite type on `H₀`, they are the
base change to `H₀(B)` of the classes of degree two of `A`.

## Main definitions and results

* `DerivedGeometry.valueHom`: the values of a class;
* `DerivedGeometry.isSemilinearBaseChange_pullbackClass`: the base change.
-/

universe u

open CategoryTheory CommDGAlgCat
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

open DGModule FreeGenerators DG

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B) (f : A ⟶ B)

omit [Algebra ℚ k] in
theorem evalValues_smul (c : B.zeroHomology) (φ : GA.Index → B.zeroHomology)
    (z : GA.LinearModule) : evalValues GA f (c • φ) z = c * evalValues GA f φ z := by
  have h := evalValues_sum_mul GA f Finset.univ (fun _ : Unit => c) (fun _ => φ) z
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  exact h

omit [Algebra ℚ k] in
/-- The values that in degree one come from degree zero. -/
def trivialValues : Submodule B.zeroHomology (GA.Index → B.zeroHomology) where
  carrier := {e | ∃ ψ : GA.Index → B.zeroHomology, ∀ i, GA.degree i = 1 →
    e i = evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i)))}
  zero_mem' := ⟨0, fun _ _ => (evalValues_zero GA f _).symm⟩
  add_mem' := fun ⟨ψ, h⟩ ⟨ψ', h'⟩ => ⟨ψ + ψ', fun i hi => by
    rw [evalValues_add, ← h i hi, ← h' i hi, Pi.add_apply]⟩
  smul_mem' := fun c _ ⟨ψ, h⟩ => ⟨c • ψ, fun i hi => by
    rw [evalValues_smul, ← h i hi, Pi.smul_apply, smul_eq_mul]⟩

variable [Fact (IsSemifree A)]

/-- The values of a class of maps from the differentials of `A` to `B`. -/
def valueHom : DegreeTwoClassAlong f →ₗ[B.zeroHomology]
    (GA.Index → B.zeroHomology) ⧸ trivialValues GA f where
  toFun := QuotientAddGroup.lift _ ((trivialValues GA f).mkQ.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun c : homCycles (differentials A) (valueModule f) (-1) =>
      classValue GA GB c.1) fun c c' => classValue_add GA GB c.1 c'.1)) fun c hc => by
    obtain ⟨ψ, hψ⟩ := classValue_eq_of_mem_boundaries GA GB (AddSubgroup.mem_addSubgroupOf.1 hc)
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨ψ, fun i _ => hψ i⟩
  map_add' := map_add _
  map_smul' b ζ := by
    obtain ⟨b, rfl⟩ := toZeroHomology_surjective b
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    refine congrArg Submodule.Quotient.mk (funext fun i => ?_)
    refine (map_mul GB.classZero b.1 _).trans ?_
    rw [classZero_cycle]
    rfl

variable {GA GB f}

variable (hexact : Amplitude.IsExactAfterTensor GA)
  (hcontract : ∀ d, ∃ h : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ z, GA.linearDiff (d + 1) (h (GA.linearDiff (d + 1) z)) = GA.linearDiff (d + 1) z)

include hexact hcontract in
/-- A class is given by its values. -/
theorem valueHom_injective : Function.Injective (valueHom GA GB f) := by
  refine (injective_iff_map_eq_zero _).2 fun ζ hζ => ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective ζ
  obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hζ
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
    (mem_homBoundaries_of_classValue GA GB f hexact hcontract c ψ hψ))

/-- The values of a combination of pullbacks of classes of `A`. -/
theorem valueHom_sum_smul_pullbackClass {ι : Type*} (s : Finset ι) (t : ι → B.zeroHomology)
    (g : ι → homCycles (differentials A) (DGModule.self A.obj) (-1)) :
    valueHom GA GB f (∑ l ∈ s, t l • pullbackClass f (homClass (g l))) = Submodule.Quotient.mk
      fun i => ∑ l ∈ s, t l * mapZeroHomology f (classValue GA GA (g l).1 i) := by
  rw [map_sum, show (fun i => ∑ l ∈ s, t l * mapZeroHomology f (classValue GA GA (g l).1 i)) =
    ∑ l ∈ s, t l • fun i => mapZeroHomology f (classValue GA GA (g l).1 i) from
      funext fun i => by simp, ← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul]
  exact congrArg (t l • ·) (congrArg Submodule.Quotient.mk
    (funext fun i => classZero_map GB GA f _))

/-- **Base change of classes of degree two.** For a quasi-smooth algebra `A`, of finite type on
`H₀`, the classes of maps from its differentials to `B` are the base change of its classes of
degree two. -/
theorem isSemilinearBaseChange_pullbackClass [IsNoetherianRing k]
    [Algebra.FiniteType k A.zeroHomology] (hA : IsSemifree A) (hB : IsSemifree B)
    (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (f : A ⟶ B) :
    (pullbackClass f).IsSemilinearBaseChange := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree hB
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := A)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hqA
  have cA := Amplitude.exists_contraction GA x hx eA fA
  rw [LinearMap.isSemilinearBaseChange_iff]
  let _ := (zeroHomologyMap f).toRingHom.toAlgebra
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun ζ => ?_⟩
  · obtain ⟨S, rfl⟩ := TensorProduct.exists_finset y
    choose g hg using fun ξ : DegreeTwoClass A => QuotientAddGroup.mk_surjective ξ
    have hy' : ∑ r ∈ S, r.1 • pullbackClass f (homClass (g r.2)) = 0 := by
      rw [← hy, map_sum]
      exact Finset.sum_congr rfl fun r _ =>
        congrArg (fun ξ => r.1 • pullbackClass f ξ) (hg r.2)
    have h := valueHom_sum_smul_pullbackClass (GA := GA) (GB := GB) (f := f) S Prod.fst
      fun r => g r.2
    rw [hy', map_zero] at h
    obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h.symm
    let T := B.zeroHomology ⊗[A.zeroHomology] DegreeTwoClass A
    have key := sum_mul_eq_zero_of_values_trivial GA hx eA fA f
      (algebraMap B.zeroHomology (SymmetricAlgebra B.zeroHomology T))
      ((SymmetricAlgebra.ι B.zeroHomology T).toAddMonoidHom.comp
        (TensorProduct.mk A.zeroHomology B.zeroHomology (DegreeTwoClass A) 1).toAddMonoidHom)
      (fun c ξ => by
        refine (congrArg (SymmetricAlgebra.ι B.zeroHomology T)
          (?_ : (1 : B.zeroHomology) ⊗ₜ (c • ξ) =
            zeroHomologyMap f c • ((1 : B.zeroHomology) ⊗ₜ[A.zeroHomology] ξ))).trans ?_
        · rw [TensorProduct.tmul_smul]
          exact (algebraMap_smul B.zeroHomology c _).symm
        · rw [map_smul, Algebra.smul_def, mapZeroHomology_eq_zeroHomologyMap]
          rfl)
      (fun r : S => r.1.1) (fun r : S => g r.1.2) ψ fun i hi => by
        rw [← hψ i hi]
        exact Finset.sum_coe_sort S fun r => r.1 * mapZeroHomology f (classValue GA GA (g r.2).1 i)
    refine SymmetricAlgebra.ι_injective B.zeroHomology T ?_
    rw [map_zero, ← key, map_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Algebra.smul_def]
    refine Eq.trans ?_ (map_smul (SymmetricAlgebra.ι B.zeroHomology T) r.1.1 _)
    refine congrArg _ ?_
    rw [show homClass (g r.1.2) = r.1.2 from hg r.1.2]
    exact (congrArg (· ⊗ₜ[A.zeroHomology] r.1.2) (mul_one r.1.1)).symm
  · obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective ζ
    obtain ⟨m, φ, t, ψ, hφ₁, hφ₂, hψ⟩ := Amplitude.exists_values_combination GA hx eA fA f
      (classValue GA GB c.1) fun i _ => evalValues_classValue_linearPart_d GA GB f c (GA.gen i)
    choose g hg using fun l => exists_homCycles_classValue GA GA (𝟙 A) eA cA (φ l) (hφ₁ l)
      fun i hi => by rw [evalValues_id]; exact hφ₂ l i hi
    refine ⟨∑ l, t l ⊗ₜ homClass ⟨(g l).1, (g l).2⟩, valueHom_injective (GB := GB) eA cA ?_⟩
    rw [map_sum]
    refine (valueHom_sum_smul_pullbackClass Finset.univ t fun l => ⟨(g l).1, (g l).2⟩).trans ?_
    refine ((Submodule.Quotient.eq (trivialValues GA f)).2 ?_).symm
    refine ⟨ψ, fun i hi => ?_⟩
    rw [← hψ i hi, ← funext hg]
    rfl

/-- The pullbacks of the classes of a quasi-smooth algebra generate. -/
theorem span_range_pullbackClass [IsNoetherianRing k] [Algebra.FiniteType k A.zeroHomology]
    (hA : IsSemifree A) (hB : IsSemifree B) (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (f : A ⟶ B) :
    Submodule.span B.zeroHomology (Set.range (pullbackClass f)) = ⊤ := by
  refine eq_top_iff.2 fun ζ _ => ?_
  let _ := (zeroHomologyMap f).toRingHom.toAlgebra
  obtain ⟨y, rfl⟩ := ((LinearMap.isSemilinearBaseChange_iff _).1
    (isSemilinearBaseChange_pullbackClass hA hB hqA f)).2 ζ
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul b ξ => exact Submodule.smul_mem _ b (Submodule.subset_span ⟨ξ, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)

/-- **Semilinear functions on the classes of a quasi-smooth algebra extend** to the classes of maps
to `B`. -/
theorem exists_extension_pullbackClass [IsNoetherianRing k] [Algebra.FiniteType k A.zeroHomology]
    (hA : IsSemifree A) (hB : IsSemifree B) (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) {f : A ⟶ B}
    {L : Type*} [CommRing L] (w : B.zeroHomology →+* L) (Λ : DegreeTwoClass A →+ L)
    (hΛ : ∀ a ξ, Λ (a • ξ) = w (zeroHomologyMap f a) * Λ ξ) :
    ∃ l : DegreeTwoClassAlong f →+ L, (∀ c ζ, l (c • ζ) = w c * l ζ) ∧
      ∀ ξ, l (pullbackClass f ξ) = Λ ξ := by
  obtain ⟨l, hl⟩ := (isSemilinearBaseChange_pullbackClass hA hB hqA f).exists_liftAlong w
    (show DegreeTwoClass A →ₛₗ[w.comp (zeroHomologyMap f).toRingHom] L from
      { toFun := Λ, map_add' := map_add Λ, map_smul' := hΛ }) rfl
  exact ⟨l, fun c ζ => l.map_smulₛₗ c ζ, hl⟩

/-- A semilinear function on the classes of a quasi-smooth algebra vanishes on the combinations that
related classes of `B` satisfy. -/
theorem sum_mul_eq_zero_of_sum_smul_eq_zero [IsNoetherianRing k]
    [Algebra.FiniteType k A.zeroHomology] [Fact (IsSemifree B)] (hA : IsSemifree A)
    (hB : IsSemifree B) (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) {f : A ⟶ B} {L : Type*} [CommRing L]
    (w : B.zeroHomology →+* L) (Λ : DegreeTwoClass A →+ L)
    (hΛ : ∀ a ξ, Λ (a • ξ) = w (zeroHomologyMap f a) * Λ ξ) {ι : Type*} [Fintype ι]
    (c : ι → B.zeroHomology) (ξ : ι → DegreeTwoClass A) (η : ι → DegreeTwoClass B)
    (hrel : ∀ r, IsRelatedClass f (ξ r) (η r)) (h : ∑ r, c r • η r = 0) :
    ∑ r, w (c r) * Λ (ξ r) = 0 := by
  obtain ⟨l, hl, hlΛ⟩ := exists_extension_pullbackClass hA hB hqA w Λ hΛ
  have h' := congrArg (fun ζ => l (tangentClassMap f ζ)) h
  simp only [map_sum, map_smul, map_zero, hl] at h'
  exact (Finset.sum_congr rfl fun r _ => by
    rw [(isRelatedClass_iff_tangentClassMap f).1 (hrel r), hlΛ]).trans h'

/-- **Evaluations extend.** For quasi-smooth `A` an evaluation of the functions on its singularities
and a compatible one of `H₀(B)` give one of the functions on the singularities over `B`. -/
theorem exists_singularityRingAlong_eval [IsNoetherianRing k]
    [Algebra.FiniteType k A.zeroHomology] (hA : IsSemifree A) (hB : IsSemifree B)
    (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (f : A ⟶ B) {L : Type*} [CommRing L]
    (ev : SingularityRing A →+* L) (w : B.zeroHomology →+* L)
    (hw : w.comp (zeroHomologyMap f).toRingHom = ev.comp (algebraMap A.zeroHomology _)) :
    ∃ ev' : SingularityRingAlong f →+* L, ev'.comp (singularityProjection f) = ev ∧
      ev'.comp (algebraMap B.zeroHomology _) = w := by
  obtain ⟨l, hl, hlι⟩ := exists_extension_pullbackClass hA hB hqA w
    (ev.toAddMonoidHom.comp (SymmetricAlgebra.ι A.zeroHomology _).toAddMonoidHom) fun a ξ => by
      refine (congrArg ev (map_smul (SymmetricAlgebra.ι A.zeroHomology _) a ξ)).trans ?_
      rw [Algebra.smul_def, map_mul]
      exact congrArg (· * _) (RingHom.congr_fun hw a).symm
  let _ : Algebra B.zeroHomology L := w.toAlgebra
  let E : SingularityRingAlong f →ₐ[B.zeroHomology] L := SymmetricAlgebra.lift
    { toFun := l, map_add' := map_add l, map_smul' := hl }
  refine ⟨E.toRingHom, RingHom.ext fun s => ?_, RingHom.ext fun b => E.commutes b⟩
  induction s using SymmetricAlgebra.induction with
  | algebraMap a =>
    refine ((congrArg E (singularityProjection_algebraMap f a)).trans (E.commutes _)).trans ?_
    exact RingHom.congr_fun hw a
  | ι ξ =>
    refine ((congrArg E (singularityProjection_ι f ξ)).trans
      (SymmetricAlgebra.lift_ι_apply _ _)).trans ?_
    exact hlι ξ
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end DerivedGeometry
