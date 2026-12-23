import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle


noncomputable section

namespace FiniteGaugeBundleWidening.BundleMapProbe

open MulOpposite Topology PrincipalBundle

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

variable (G) in
abbrev trivialBundle (M : Type) [TopologicalSpace M] : PrincipalBundle.{0} G M :=
  letI : MulAction Gᵐᵒᵖ (M × G) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Gᵐᵒᵖ (M × G) := ⟨(continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst))⟩
  { E := M × G
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (M × G)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by
          simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ]
        target_eq := by
          simp only [Homeomorph.toOpenPartialHomeomorph_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, True.intro, fun _ _ _ => rfl⟩ }

def translateMap (M : Type) [TopologicalSpace M] (g : G) :
    BundleMap (trivialBundle G M) (trivialBundle G M) :=
  ⟨⟨fun x : M × G => (x.1, g * x.2), by fun_prop⟩, ContinuousMap.id M, fun _ => rfl,
    fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm⟩

def translateHom (M : Type) [TopologicalSpace M] (g : G) :
    trivialBundle G M ⟶ trivialBundle G M :=
  Hom.mk ⟨fun x : M × G => (x.1, g * x.2), by fun_prop⟩ (fun _ => rfl)
    (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)

theorem infinite_multiplicative_int : Infinite (Multiplicative ℤ) :=
  Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

theorem not_finite_multiplicative_int : ¬ Finite (Multiplicative ℤ) :=
  haveI := infinite_multiplicative_int
  not_finite_iff_infinite.2 inferInstance

theorem bundleMap_int_prop :
    (translateMap (G := Multiplicative ℤ) Prop (Multiplicative.ofAdd 1)).toFun
        (True, (1 : Multiplicative ℤ)) ≠ (True, 1) ∧
      Nonempty (trivialBundle (Multiplicative ℤ) Prop ⟶ trivialBundle (Multiplicative ℤ) Prop) ∧
      Equivalent (trivialBundle (Multiplicative ℤ) Prop) (trivialBundle (Multiplicative ℤ) Prop) ∧
      ¬ Finite (Multiplicative ℤ) ∧ ¬ T2Space Prop := by
  refine ⟨fun h => ?_, ⟨translateHom Prop (Multiplicative.ofAdd 1)⟩,
    ⟨translateHom Prop (Multiplicative.ofAdd 1)⟩, not_finite_multiplicative_int, fun h => ?_⟩
  · have h2 := congrArg Prod.snd h
    change Multiplicative.ofAdd (1 : ℤ) * 1 = 1 at h2
    rw [mul_one] at h2
    exact one_ne_zero (Multiplicative.ofAdd.injective h2)
  · have hd := disjoint_nhds_nhds.2 (show (False : Prop) ≠ True from false_ne_true)
    rw [nhds_false, top_disjoint] at hd
    exact (nhds_neBot (x := True)).ne hd

end FiniteGaugeBundleWidening.BundleMapProbe
