import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle

noncomputable section

namespace FiniteGaugeBundleWidening.BunRelProbe

open CategoryTheory MulOpposite Topology PrincipalBundle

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

theorem not_t2Space_prop : ¬ T2Space Prop := by
  intro h
  have hd := disjoint_nhds_nhds.2 (show (False : Prop) ≠ True from false_ne_true)
  rw [nhds_false, top_disjoint] at hd
  exact (nhds_neBot (x := True)).ne hd

theorem not_isClosed_singleton_true : ¬ IsClosed ({True} : Set Prop) := by
  intro h
  have h1 : ({True}ᶜ : Set Prop) ∈ 𝓝 False :=
    h.isOpen_compl.mem_nhds (Set.mem_compl_singleton_iff.2 false_ne_true)
  rw [nhds_false, Filter.mem_top] at h1
  exact (Set.eq_univ_iff_forall.1 h1 True) (Set.mem_singleton True)

theorem bunRel_prop_true :
    Nonempty (BunRel G ({True} : Set Prop)
        ((restrictFunctor (F := G) ({True} : Set Prop)).core.obj ⟨trivialBundle G Prop⟩)) ∧
      ¬ T2Space Prop ∧ ¬ IsClosed ({True} : Set Prop) :=
  ⟨⟨CostructuredArrow.mk (𝟙 ((restrictFunctor (F := G) ({True} : Set Prop)).core.obj
      ⟨trivialBundle G Prop⟩))⟩, not_t2Space_prop, not_isClosed_singleton_true⟩

end FiniteGaugeBundleWidening.BunRelProbe
