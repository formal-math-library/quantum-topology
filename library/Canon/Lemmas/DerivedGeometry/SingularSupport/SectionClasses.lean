import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothLocality

/-!
# Related classes along homotopy sections of smooth maps

Values of degree two on the target of a smooth map are trivial when they are trivial on the
source. So, if `s` is a homotopy section of a smooth map `f : A ⟶ B`, classes related along `f`
are related backwards along `s`. As these generate, every class of `B` has a related class along
`s`, and so every map homotopic to a smooth map followed by such a section has related classes.

## Main results

* `DerivedGeometry.isRelatedClass_homotopySection`: related classes turn around along a section.
* `DerivedGeometry.exists_isRelatedClass_of_section`: existence along sections of smooth maps.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry.DG

namespace DerivedGeometry

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B) {f : A ⟶ B} (hflat : IsFlatMap f)
  (hs : (mapZeroHomology f).toRingHom.Smooth)

variable (hexact : Amplitude.IsExactAfterTensor GA)
  (hcontract : ∀ d, ∃ h : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ z, GA.linearDiff (d + 1) (h (GA.linearDiff (d + 1) z)) = GA.linearDiff (d + 1) z)
  (hexactB : Amplitude.IsExactAfterTensor GB)
  (hcontractB : ∀ d, ∃ h : GB.linearPiece (d + 1) →ₗ[B.zeroHomology] GB.linearPiece (d + 2),
    ∀ z, GB.linearDiff (d + 1) (h (GB.linearDiff (d + 1) z)) = GB.linearDiff (d + 1) z)

open DGModule in
include GA GB hflat hs hexact hcontract hexactB hcontractB in
/-- **Related classes turn around along a homotopy section** of a smooth map. -/
theorem isRelatedClass_homotopySection [Fact (IsSemifree A)] [Fact (IsSemifree B)] {s : B ⟶ A}
    {H : A ⟶ PathForms.obj A} (h₀ : H ≫ PathForms.eval A 0 = f ≫ s)
    (h₁ : H ≫ PathForms.eval A 1 = 𝟙 A) {ξ : DegreeTwoClass A} {η : DegreeTwoClass B}
    (h : IsRelatedClass f ξ η) :
    IsRelatedClass s η ξ := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective η
  have hid : IsRelatedClass (f ≫ s) (homClass g) (homClass g) := by
    rw [← h₀, isRelatedClass_eval_iff GA hexact hcontract GA H 0 1, h₁,
      isRelatedClass_id_iff GA hexact hcontract]
  obtain ⟨ψ, hψ⟩ := (isRelatedClass_iff_values GA GB hexact hcontract f g g').1 h
  obtain ⟨ψ₂, hψ₂⟩ := (isRelatedClass_iff_values GA GA hexact hcontract _ g g).1 hid
  refine (isRelatedClass_iff_values GB GA hexactB hcontractB s g' g).2 ?_
  let φ := classValue GA GA g.1
  let φ' := classValue GB GB g'.1
  let D : GB.Index → A.zeroHomology := fun j => mapZeroHomology s (φ' j) -
    Finsupp.linearCombination A.zeroHomology φ (GA.linearPart (s.hom.toAlgHom (GB.gen j)))
  have hφ : ∀ i, GA.degree i ≠ 1 → φ i = 0 := fun i hi =>
    classValue_of_degree_ne GA GA (𝟙 A) (n := -1) g.2.1 (by omega)
  have hφ' : ∀ j, GB.degree j ≠ 1 → φ' j = 0 := fun j hj =>
    classValue_of_degree_ne GB GB (𝟙 B) (n := -1) g'.2.1 (by omega)
  have hD₁ : ∀ j, GB.degree j ≠ 1 → D j = 0 := fun j hj => by
    show mapZeroHomology s (φ' j) - _ = 0
    rw [hφ' j hj, map_zero, zero_sub, neg_eq_zero, ← evalValues_id]
    exact evalValues_eq_zero_of_degree GA hφ fun l hl =>
      GA.linearPart_apply_eq_zero (s.hom.map_mem (GB.gen_mem j)) (by omega)
  have hD : ∀ z, evalValues GB s D z = mapZeroHomology s (Finsupp.linearCombination _ φ' z) -
      Finsupp.linearCombination A.zeroHomology φ (linearComplexMap GA GB s z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, map_zero, map_zero, LinearMap.map_zero, map_zero, sub_zero]
    | add p q hp hq =>
      rw [LinearMap.map_add, hp, hq, map_add, map_add, LinearMap.map_add, map_add]
      abel
    | single j c =>
      simp only [evalValues_single, Finsupp.linearCombination_single, smul_eq_mul, map_mul,
        linearComplexMap_single, LinearMap.map_smul, D, mul_sub]
  have hDd : ∀ z, evalValues GB s D (GB.linearD z) = 0 := fun z => by
    rw [hD, linearComplexMap_linearD, linearCombination_classValue_linearD,
      linearCombination_classValue_linearD, map_zero, sub_zero]
  have hpush : ∀ z, evalValues GA (f ≫ s) (fun i => mapZeroHomology s (ψ i)) z =
      mapZeroHomology s (evalValues GA f ψ z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
    | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
    | single l c => rw [evalValues_single, evalValues_single, map_mul, mapZeroHomology_comp_apply]
  obtain ⟨ψ', hψ'⟩ := exists_trivial_values_of_smooth GA GB hflat hs s D hD₁ hDd
    (ψ₂ + -fun i => mapZeroHomology s (ψ i)) fun i hi => by
      rw [hD, ← linearPart_map GA GB s, evalValues_add, evalValues_neg, hpush, ← hψ i hi,
        ← hψ₂ i hi, map_sub, mapZeroHomology_comp_apply]
      show _ - Finsupp.linearCombination A.zeroHomology φ
        (GA.linearPart (s.hom.toAlgHom (f.hom.toAlgHom (GA.gen i)))) =
        _ - Finsupp.linearCombination A.zeroHomology φ
          (GA.linearPart (s.hom.toAlgHom (f.hom.toAlgHom (GA.gen i)))) + _
      abel
  exact ⟨ψ', hψ'⟩

end DerivedGeometry

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
  {A A' P : CommDGAlgCat.{u} k} (hA : IsSemifree A) (hA' : IsSemifree A') (hP : IsSemifree P)
  [Algebra.FiniteType k A.zeroHomology] [Algebra.FiniteType k A'.zeroHomology]
  [Algebra.FiniteType k P.zeroHomology]
  (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (hqA' : IsQuasiSmoothAlgebra ⟨A', hA'⟩)
  (hqP : IsQuasiSmoothAlgebra ⟨P, hP⟩)
  {a : A ⟶ P} {b : A' ⟶ P} {s : P ⟶ A'} {φ : A ⟶ A'}
  (ha : IsFlatMap a) (has : (zeroHomologyMap a).toRingHom.Smooth)
  (hb : IsFlatMap b) (hbs : (zeroHomologyMap b).toRingHom.Smooth)
  {H : A' ⟶ PathForms.obj A'} (h₀ : H ≫ PathForms.eval A' 0 = b ≫ s)
  (h₁ : H ≫ PathForms.eval A' 1 = 𝟙 A')
  {K : A ⟶ PathForms.obj A'} (k₀ : K ≫ PathForms.eval A' 0 = a ≫ s)
  (k₁ : K ≫ PathForms.eval A' 1 = φ)

include hA hA' hP hqA hqA' hqP ha has hb hbs h₀ h₁ k₀ k₁ in
/-- **Related classes exist along a map homotopic to a smooth map followed by a homotopy section
of a smooth map.** -/
theorem exists_isRelatedClass_of_section [Fact (IsSemifree A)] [Fact (IsSemifree A')]
    [Fact (IsSemifree P)] (ξ : DegreeTwoClass A) : ∃ ξ', IsRelatedClass φ ξ ξ' := by
  obtain ⟨η, hη⟩ := (exists_isRelatedClass_and_span_eq_top hA hP hqA hqP ha has).1 ξ
  have hspan := (exists_isRelatedClass_and_span_eq_top hA' hP hqA' hqP hb hbs).2
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨GA'⟩ := FreeGenerators.nonempty_of_isSemifree hA'
  obtain ⟨GP⟩ := FreeGenerators.nonempty_of_isSemifree hP
  have : IsNoetherianRing A.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing A'.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing P.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨n, x, hx⟩ := exists_surjective_classMap (A := A)
  obtain ⟨n', x', hx'⟩ := exists_surjective_classMap (A := A')
  obtain ⟨m, y, hy⟩ := exists_surjective_classMap (A := P)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hqA
  obtain ⟨eA', fA'⟩ := (isQuasiSmoothAlgebra_iff GA').1 hqA'
  obtain ⟨eP, fP⟩ := (isQuasiSmoothAlgebra_iff GP).1 hqP
  have cA := Amplitude.exists_contraction GA x hx eA fA
  have cA' := Amplitude.exists_contraction GA' x' hx' eA' fA'
  have cP := Amplitude.exists_contraction GP y hy eP fP
  rw [← mapZeroHomology_eq_zeroHomologyMap] at hbs
  suffices hsec : ∀ η : DegreeTwoClass P, ∃ ξ', IsRelatedClass s η ξ' by
    obtain ⟨ξ', hξ'⟩ := hsec η
    refine ⟨ξ', ?_⟩
    rw [← k₁, isRelatedClass_eval_iff GA eA cA GA' K 1 0, k₀]
    exact isRelatedClass_comp GA GP eA cA eP cP GA' hη hξ'
  intro η
  have hmem : η ∈ Submodule.span P.zeroHomology {η | ∃ ξ', IsRelatedClass b ξ' η} :=
    hspan ▸ Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨ξ', hξ'⟩ := hη
    exact ⟨ξ', isRelatedClass_homotopySection GA' GP hb hbs eA' cA' eP cP h₀ h₁ hξ'⟩
  | zero =>
    exact ⟨0, isRelatedClass_zero s⟩
  | add p q _ _ hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', isRelatedClass_add hp' hq'⟩
  | smul c p _ hp =>
    obtain ⟨p', hp'⟩ := hp
    exact ⟨_, isRelatedClass_smul c hp'⟩

end DerivedGeometry
