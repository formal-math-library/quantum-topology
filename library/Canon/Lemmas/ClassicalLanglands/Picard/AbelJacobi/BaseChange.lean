import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.SectionBundle
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.BaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Morphism

/-!
# The bundle of a moving point commutes with change of base

For an `R`-algebra `R'` the pullback of the bundle of an `R`-point of the second chart is the
bundle of its composite with `R → R'`. The comparison is multiplication into the ideals; it is
surjective on each chart, hence bijective, both sides being invertible.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.exists_ofSection_baseChange_iso`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k) {R : Type u} [CommRing R] [Algebra k R]
  (e : C.A₁ →ₐ[k] R) (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
  [IsScalarTower k R R']

/-- The composite of a point of the second chart with a change of base. -/
noncomputable abbrev sectionMap : C.A₁ →ₐ[k] R' :=
  (IsScalarTower.toAlgHom k R R').comp e

omit e in
theorem coord_chartAlgebra :
    letI := chartAlgebra (k := k) (R := R) R' C.A
    algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (C.coord R : R ⊗[k] C.A) =
      (C.coord R' : R' ⊗[k] C.A) := by
  simp [coord, RingHom.algebraMap_toAlgebra]

omit e in
theorem res₀_chartAlgebra (a : R ⊗[k] C.A₀) :
    letI := chartAlgebra (k := k) (R := R) R' C.A₀
    letI := chartAlgebra (k := k) (R := R) R' C.A
    C.res₀ R' (algebraMap (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀) a) =
      algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (C.res₀ R a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r a => rfl

omit e in
theorem res₁_chartAlgebra (a : R ⊗[k] C.A₁) :
    letI := chartAlgebra (k := k) (R := R) R' C.A₁
    letI := chartAlgebra (k := k) (R := R) R' C.A
    C.res₁ R' (algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁) a) =
      algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (C.res₁ R a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r a => rfl

theorem evalSection₁_chartAlgebra (x : R ⊗[k] C.A₁) :
    letI := chartAlgebra (k := k) (R := R) R' C.A₁
    C.evalSection₁ (C.sectionMap e R') (algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁) x) =
      algebraMap R R' (C.evalSection₁ e x) := by
  let _ := chartAlgebra (k := k) (R := R) R' C.A₁
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp [evalSection₁, RingHom.algebraMap_toAlgebra, sectionMap]

theorem map_sectionIdeal₁_eq :
    letI := chartAlgebra (k := k) (R := R) R' C.A₁
    (C.sectionIdeal₁ e).map (algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)) =
      C.sectionIdeal₁ (C.sectionMap e R') := by
  let _ := chartAlgebra (k := k) (R := R) R' C.A₁
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [Ideal.mem_comap, sectionIdeal₁, RingHom.mem_ker, evalSection₁_chartAlgebra,
      show C.evalSection₁ e x = 0 from hx, map_zero]
  · have key : ∀ x, x - C.evalSection₁ (C.sectionMap e R') x ⊗ₜ[k] (1 : C.A₁) ∈
        (C.sectionIdeal₁ e).map (algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, TensorProduct.add_tmul, add_sub_add_comm]
        exact add_mem hx hy
      | tmul s a =>
        have hmem : (1 : R) ⊗ₜ[k] a - e a ⊗ₜ[k] (1 : C.A₁) ∈ C.sectionIdeal₁ e := by
          simp [sectionIdeal₁, RingHom.mem_ker, evalSection₁]
        convert Ideal.mul_mem_left _ (s ⊗ₜ[k] (1 : C.A₁))
          (Ideal.mem_map_of_mem (algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)) hmem) using 1
        simp [evalSection₁, RingHom.algebraMap_toAlgebra, sectionMap, mul_sub]
    simpa [show C.evalSection₁ (C.sectionMap e R') x = 0 from hx] using key x

theorem map_sectionIdeal_eq :
    letI := chartAlgebra (k := k) (R := R) R' C.A
    (C.sectionIdeal e).map (algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A)) =
      C.sectionIdeal (C.sectionMap e R') := by
  let _ := chartAlgebra (k := k) (R := R) R' C.A
  let _ := chartAlgebra (k := k) (R := R) R' C.A₁
  have hinv : algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (↑(C.coord R)⁻¹ : R ⊗[k] C.A) =
      (↑(C.coord R')⁻¹ : R' ⊗[k] C.A) := by
    simp [coord, RingHom.algebraMap_toAlgebra]
  have h₁ := C.map_sectionIdeal₁_eq e R'
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨n, p, hp⟩ := (C.isLocalChart_sectionIdeal₁ e).exists_pow ⟨x, hx⟩
    have hp' : C.res₁ R p.1 = (↑(C.coord R)⁻¹ : R ⊗[k] C.A) ^ n * x := congrArg Subtype.val hp
    have hmem : algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁) p.1 ∈
        C.sectionIdeal₁ (C.sectionMap e R') := h₁ ▸ Ideal.mem_map_of_mem _ p.2
    have := (C.sectionIdealRes₁ (C.sectionMap e R') ⟨_, hmem⟩).2
    change C.res₁ R' (algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁) p.1) ∈ _ at this
    rw [res₁_chartAlgebra, hp', map_mul, map_pow, hinv, Ideal.unit_mul_mem_iff_mem _
      ((Units.isUnit _).pow n)] at this
    exact this
  · obtain ⟨n, p, hp⟩ := (C.isLocalChart_sectionIdeal₁ (C.sectionMap e R')).exists_pow ⟨x, hx⟩
    have hp' : C.res₁ R' p.1 = (↑(C.coord R')⁻¹ : R' ⊗[k] C.A) ^ n * x :=
      congrArg Subtype.val hp
    rw [← Ideal.unit_mul_mem_iff_mem _ ((C.coord R')⁻¹.isUnit.pow n), ← hp']
    suffices ∀ y ∈ (C.sectionIdeal₁ e).map (algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)),
        C.res₁ R' y ∈ (C.sectionIdeal e).map (algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A)) from
      this _ (h₁.ge p.2)
    intro y hy
    rw [← Ideal.mem_comap]
    refine Ideal.map_le_iff_le_comap.2 (fun z hz ↦ ?_) hy
    rw [Ideal.mem_comap, Ideal.mem_comap, res₁_chartAlgebra]
    exact Ideal.mem_map_of_mem _ (C.sectionIdealRes₁ e ⟨z, hz⟩).2

theorem map_sectionIdeal₀_eq :
    letI := chartAlgebra (k := k) (R := R) R' C.A₀
    (C.sectionIdeal₀ e).map (algebraMap (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀)) =
      C.sectionIdeal₀ (C.sectionMap e R') := by
  let _ := chartAlgebra (k := k) (R := R) R' C.A₀
  let _ := chartAlgebra (k := k) (R := R) R' C.A
  have h := C.map_sectionIdeal_eq e R'
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_) fun x hx ↦ ?_
  · have := Ideal.mem_map_of_mem (algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A))
      (C.sectionIdealRes₀ e ⟨x, hx⟩).2
    rw [h] at this
    change algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (C.res₀ R x) ∈ _ at this
    rw [← res₀_chartAlgebra] at this
    exact this
  · have hclear : ∀ y ∈ (C.sectionIdeal e).map (algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A)),
        ∃ n : ℕ, ∃ z ∈ (C.sectionIdeal₀ e).map (algebraMap (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀)),
          C.res₀ R' z = (C.coord R' : R' ⊗[k] C.A) ^ n * y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨n, p, hp⟩ := (C.isLocalChart_sectionIdeal₀ e).exists_pow ⟨x, hx⟩
        refine ⟨n, _, Ideal.mem_map_of_mem _ p.2, ?_⟩
        rw [res₀_chartAlgebra, show C.res₀ R p.1 = _ from congrArg Subtype.val hp]
        rw [Submodule.coe_smul, smul_eq_mul, map_mul, map_pow, coord_chartAlgebra]
      | zero => exact ⟨0, 0, zero_mem _, by simp⟩
      | add y y' _ _ hy hy' =>
        obtain ⟨n, z, hz, hzy⟩ := hy
        obtain ⟨m, z', hz', hzy'⟩ := hy'
        refine ⟨n + m, ((1 : R') ⊗ₜ C.t) ^ m * z + ((1 : R') ⊗ₜ C.t) ^ n * z',
          add_mem (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_left _ _ hz'), ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, C.res₀_tmul_t, hzy, hzy', pow_add]
        ring
      | smul b y _ hy =>
        obtain ⟨n, z, hz, hzy⟩ := hy
        obtain ⟨d, b₀, hb : C.res₀ R' b₀ = _⟩ := C.exists_pow_res₀ R' b
        refine ⟨d + n, b₀ * z, Ideal.mul_mem_left _ _ hz, ?_⟩
        rw [map_mul, hb, hzy, smul_eq_mul, pow_add]
        ring
    obtain ⟨n, z, hz, hzx⟩ := hclear _ (h.ge (C.sectionIdealRes₀ _ ⟨x, hx⟩).2)
    have hzx' : ((1 : R') ⊗ₜ C.t) ^ n * x = z := C.res₀_injective R' (by
      rw [hzx, map_mul, map_pow, C.res₀_tmul_t]
      rfl)
    let a : R ⊗[k] C.A₀ := 1 - (e C.s) ⊗ₜ C.t
    have ha : a ∈ C.sectionIdeal₀ e := by
      rw [sectionIdeal₀, RingHom.mem_ker]
      simp only [a, AlgHom.comp_apply, map_sub, map_one, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, evalSection, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
      rw [mul_comm, sectionOverlap_i₀_mul, sub_self]
    set a' := algebraMap (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀) a
    let c : R' ⊗[k] C.A₀ := algebraMap R R' (e C.s) ⊗ₜ 1
    have hac : a' + c * ((1 : R') ⊗ₜ C.t) = 1 := by
      simp [a', a, c, RingHom.algebraMap_toAlgebra]
    obtain ⟨d, hd⟩ : a' ∣ 1 - (c * ((1 : R') ⊗ₜ C.t)) ^ n :=
      dvd_trans (dvd_of_eq (eq_sub_of_add_eq hac)) (one_sub_dvd_one_sub_pow _ n)
    rw [show x = (1 - (c * ((1 : R') ⊗ₜ C.t)) ^ n) * x + c ^ n * z by rw [← hzx']; ring, hd]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)))
      (Ideal.mul_mem_left _ _ hz)

/-- An invertible ideal extends bijectively to an invertible ideal it generates. -/
theorem _root_.ClassicalLanglands.Picard.exists_linearMap_bijective_of_map_eq {B B' : Type u} [CommRing B] [CommRing B']
    [Algebra B B'] (I : Ideal B) (I' : Ideal B') [Module.Invertible B I]
    [Module.Invertible B' I'] (h : I.map (algebraMap B B') = I') :
    ∃ g : B' ⊗[B] I →ₗ[B'] I',
      Function.Bijective g ∧ ∀ c x, (g (c ⊗ₜ x) : B') = c * algebraMap B B' x := by
  let g₀ : I →ₗ[B] I' :=
    { toFun := fun x ↦ ⟨algebraMap B B' x, h ▸ Ideal.mem_map_of_mem _ x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (algebraMap B B') _ _)
      map_smul' := fun c x ↦ Subtype.ext (by simp [Algebra.smul_def]) }
  refine ⟨g₀.liftBaseChange B', Module.Invertible.bijective_of_surjective fun y ↦ ?_,
    fun c x ↦ by simp [g₀]⟩
  suffices ∀ w ∈ I.map (algebraMap B B'), ∃ z, (g₀.liftBaseChange B' z : B') = w by
    obtain ⟨z, hz⟩ := this y (h ▸ y.2)
    exact ⟨z, Subtype.ext hz⟩
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨1 ⊗ₜ ⟨x, hx⟩, by simp [g₀]⟩
  | zero => exact ⟨0, by simp⟩
  | add w w' _ _ hw hw' =>
    obtain ⟨z, rfl⟩ := hw
    obtain ⟨z', rfl⟩ := hw'
    exact ⟨z + z', by simp⟩
  | smul c w _ hw =>
    obtain ⟨z, rfl⟩ := hw
    exact ⟨c • z, by simp⟩

/-- The pullback of the bundle of a point is the bundle of the pulled back point. -/
theorem exists_ofSection_baseChange_iso [IsAlgClosed k] :
    ∃ g : Bundle.Hom ((Bundle.ofSection C e).baseChange R')
        (Bundle.ofSection C (C.sectionMap e R')),
      Function.Bijective g.map₀ ∧ Function.Bijective g.map₁ ∧ Function.Bijective g.map := by
  let _ := chartAlgebra (k := k) (R := R) R' C.A₀
  let _ := chartAlgebra (k := k) (R := R) R' C.A₁
  let _ := chartAlgebra (k := k) (R := R) R' C.A
  have := C.invertible_sectionIdeal₀ e
  have := C.invertible_sectionIdeal₁ e
  have := C.invertible_sectionIdeal e
  have := C.invertible_sectionIdeal₀ (C.sectionMap e R')
  have := C.invertible_sectionIdeal₁ (C.sectionMap e R')
  have := C.invertible_sectionIdeal (C.sectionMap e R')
  obtain ⟨g₀, hg₀, hg₀'⟩ :=
    exists_linearMap_bijective_of_map_eq _ _ (C.map_sectionIdeal₀_eq e R')
  obtain ⟨g₁, hg₁, hg₁'⟩ :=
    exists_linearMap_bijective_of_map_eq _ _ (C.map_sectionIdeal₁_eq e R')
  obtain ⟨g, hg, hg'⟩ := exists_linearMap_bijective_of_map_eq _ _ (C.map_sectionIdeal_eq e R')
  have k₀ : ∀ (c : R' ⊗[k] C.A₀) (x : C.sectionIdeal₀ e),
      g (C.res₀ R' c ⊗ₜ C.sectionIdealRes₀ e x) = C.sectionIdealRes₀ _ (g₀ (c ⊗ₜ x)) := fun c x ↦
    Subtype.ext <| by
      change _ = C.res₀ R' (g₀ (c ⊗ₜ x))
      rw [hg', hg₀', map_mul, res₀_chartAlgebra]
      rfl
  have k₁ : ∀ (c : R' ⊗[k] C.A₁) (x : C.sectionIdeal₁ e),
      g (C.res₁ R' c ⊗ₜ C.sectionIdealRes₁ e x) = C.sectionIdealRes₁ _ (g₁ (c ⊗ₜ x)) := fun c x ↦
    Subtype.ext <| by
      change _ = C.res₁ R' (g₁ (c ⊗ₜ x))
      rw [hg', hg₁', map_mul, res₁_chartAlgebra]
      rfl
  refine ⟨⟨g₀, g₁, g, fun p ↦ ?_, fun p ↦ ?_⟩, hg₀, hg₁, hg⟩
  · induction p using TensorProduct.induction_on with
    | zero => erw [map_zero, map_zero, map_zero]
    | add p q hp hq => erw [map_add, map_add, hp, hq, map_add, map_add]
    | tmul c x => exact k₀ c x
  · induction p using TensorProduct.induction_on with
    | zero => erw [map_zero, map_zero, map_zero]
    | add p q hp hq => erw [map_add, map_add, hp, hq, map_add, map_add]
    | tmul c x => exact k₁ c x

end ClassicalLanglands.Picard.TwoChartCurve
