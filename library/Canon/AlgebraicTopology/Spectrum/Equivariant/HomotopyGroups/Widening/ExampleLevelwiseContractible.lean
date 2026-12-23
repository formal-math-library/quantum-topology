import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups


universe w u

open CategoryTheory OnePoint Topology unitInterval

noncomputable section

namespace CoordinateFree.GPrespectrum.LevelwiseContractibleExample

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

def gaussWeight (E : Type*) [NormedAddCommGroup E] [ProperSpace E] : C(OnePoint E, ℝ) :=
  OnePoint.continuousMapMk ⟨fun a => Real.exp (-‖a‖ ^ 2), by fun_prop⟩ 0 (by
    rw [Filter.coclosedCompact_eq_cocompact]
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)))

theorem gaussWeight_coe {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (a : E) :
    gaussWeight E a = Real.exp (-‖a‖ ^ 2) :=
  rfl

theorem gaussWeight_infty {E : Type*} [NormedAddCommGroup E] [ProperSpace E] :
    gaussWeight E ∞ = 0 :=
  rfl

def gaussPrespectrum (𝒰 : GUniverse G U) : GPrespectrum.{w, u, 0} 𝒰 where
  space _ := ℝ
  base _ := 0
  structureMap V W _ :=
    haveI := W.2.1
    ⟨fun p => p.1 * gaussWeight ↥(W.1 ⊓ V.1ᗮ) p.2,
      continuous_fst.mul ((gaussWeight _).continuous.comp continuous_snd)⟩
  structureMap_base _ _ _ _ := zero_mul _
  structureMap_infty _ _ _ _ := mul_zero _
  structureMap_self V x := by
    show x * Real.exp (-‖((0 : ↥(V.1 ⊓ V.1ᗮ)) : U)‖ ^ 2) = x
    rw [Submodule.coe_zero, norm_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero, mul_one]
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    show x * Real.exp (-‖(a : U)‖ ^ 2) * Real.exp (-‖(b : U)‖ ^ 2) =
      x * Real.exp (-‖(a : U) + (b : U)‖ ^ 2)
    rw [norm_add_sq_real, Submodule.inner_right_of_mem_orthogonal a.2.1 b.2.2, mul_zero,
      add_zero, neg_add, Real.exp_add, mul_assoc]
  act _ _ x := x
  continuous_act _ := continuous_snd
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  structureMap_act V W _ g x a b hb := by
    show x * Real.exp (-‖(b : U)‖ ^ 2) = x * Real.exp (-‖(a : U)‖ ^ 2)
    rw [hb, LinearIsometryEquiv.norm_map]

theorem gaussPrespectrum_isStablyContractible (𝒰 : GUniverse G U) :
    (gaussPrespectrum 𝒰).IsStablyContractible := by
  intro H _ T _ n
  let c0 : (gaussPrespectrum 𝒰).StableRep H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞}
      (fun _ y => y) T :=
    { le := le_rfl
      toFun := ContinuousMap.const _ (0 : ℝ)
      map_infty := fun _ => rfl
      map_base := fun _ _ _ => rfl
      map_act := fun _ _ _ _ _ _ => rfl }
  have key : ∀ x : (gaussPrespectrum 𝒰).homotopyGroup H T n, x = c0.cls := by
    intro x
    induction x using Quot.ind with
    | mk f =>
      obtain ⟨W, f⟩ := f
      let φ : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin n → OnePoint ℝ), ℝ) := f.toFun
      refine (Quot.sound ⟨f.le,
        ⟨fun x => (1 - (x.1 : ℝ)) * φ x.2,
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (φ.continuous.comp continuous_snd)⟩,
        fun x => ?_, fun p y q r _ => ?_, fun t y => ?_, fun t p y hy => ?_,
        fun t g hg p q y hq => ?_⟩).symm
      · show (1 - ((0 : I) : ℝ)) * φ x = φ x
        rw [Set.Icc.coe_zero, sub_zero, one_mul]
      · show (1 - ((1 : I) : ℝ)) * φ (.some p, y) = (0 : ℝ) * _
        rw [Set.Icc.coe_one, sub_self, zero_mul, zero_mul]
      · exact (congrArg (fun z : ℝ => (1 - (t : ℝ)) * z) (f.map_infty y)).trans (mul_zero _)
      · exact (congrArg (fun z : ℝ => (1 - (t : ℝ)) * z) (f.map_base p y hy)).trans
          (mul_zero _)
      · exact congrArg (fun z : ℝ => (1 - (t : ℝ)) * z) (f.map_act g hg p q y hq)
  exact ⟨fun c c' => (key c).trans (key c').symm⟩

theorem gaussPrespectrum_nondegenerate (𝒰 : GUniverse G U) :
    (∀ W, ¬ Subsingleton ((gaussPrespectrum 𝒰).space W)) ∧
      ∀ (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) (a : ↥(W.1 ⊓ V.1ᗮ)),
        (gaussPrespectrum 𝒰).structureMap V W h ((1 : ℝ), .some a) = Real.exp (-‖(a : U)‖ ^ 2) ∧
        (gaussPrespectrum 𝒰).structureMap V W h ((1 : ℝ), .some a) ≠
          (gaussPrespectrum 𝒰).base W := by
  refine ⟨fun W hW => zero_ne_one (@Subsingleton.elim ℝ hW 0 1), fun V W h a => ?_⟩
  have e : (gaussPrespectrum 𝒰).structureMap V W h ((1 : ℝ), .some a) =
      Real.exp (-‖(a : U)‖ ^ 2) := by
    show (1 : ℝ) * Real.exp (-‖(a : U)‖ ^ 2) = Real.exp (-‖(a : U)‖ ^ 2)
    exact one_mul _
  exact ⟨e, e.trans_ne (Real.exp_pos _).ne'⟩

theorem circle_gaussPrespectrum_isStablyContractible :
    (gaussPrespectrum OrthogonalSpectrum.circleUniverse).IsStablyContractible ∧
      ∀ W, ¬ Subsingleton ((gaussPrespectrum OrthogonalSpectrum.circleUniverse).space W) :=
  ⟨gaussPrespectrum_isStablyContractible _, (gaussPrespectrum_nondegenerate _).1⟩

end CoordinateFree.GPrespectrum.LevelwiseContractibleExample
