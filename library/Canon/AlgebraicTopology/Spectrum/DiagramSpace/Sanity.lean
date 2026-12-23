import Canon.AlgebraicTopology.Spectrum.DiagramSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

universe u

open CategoryTheory MonoidalCategory OnePoint LinearIsometryCat

noncomputable section

namespace LinearIsometryCat

/-- The zero space as an object of `I_c`. -/
abbrev zeroObj : LinearIsometryCat.{0} := ⟨PUnit, by simp⟩

/-- The real line as an object of `I_c`. -/
abbrev realLine : LinearIsometryCat.{0} := ⟨ℝ, by simp⟩

/-- The standard basis vectors of `ℓ²(ℕ)` are linearly independent. -/
theorem linearIndependent_lpSingle :
    LinearIndependent ℝ fun n : ℕ => (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) := by
  refine Orthonormal.linearIndependent (orthonormal_iff_ite.2 fun i j => ?_)
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `I_c` has an infinite-dimensional object: `ℝ^∞`, of dimension `ℵ₀`. -/
theorem exists_not_finiteDimensional : ∃ V : LinearIsometryCat.{0}, ¬FiniteDimensional ℝ V := by
  have hr := rank_span linearIndependent_lpSingle
  rw [Cardinal.mk_range_eq _ linearIndependent_lpSingle.injective, Cardinal.mk_nat] at hr
  refine ⟨⟨Submodule.span ℝ (Set.range fun n : ℕ =>
    (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)), hr.le⟩, fun h => ?_⟩
  exact absurd hr (Module.rank_lt_aleph0_iff.2 h).ne

/-- There is a morphism `0 → ℝ` in `I_c`, and none is an isomorphism. -/
theorem not_isIso_zeroObj_realLine :
    Nonempty (zeroObj ⟶ realLine) ∧ ∀ f : zeroObj ⟶ realLine, ¬IsIso f := by
  refine ⟨⟨⟨{ toLinearMap := 0, norm_map' := fun x => by simp }⟩⟩, fun f hf => ?_⟩
  have h1 : (inv f ≫ f).hom (1 : ℝ) = 1 := by rw [IsIso.inv_hom_id]; rfl
  have h2 : (inv f ≫ f).hom (1 : ℝ) = 0 := by
    change f.hom ((inv f).hom 1) = 0
    rw [Subsingleton.elim ((inv f).hom 1) 0, map_zero]
  exact one_ne_zero (h1.symm.trans h2)

/-- In `ℝ ⊕ ℝ` the monoidal product is orthogonal: `‖(3, 4)‖ = 5`. -/
theorem norm_tensor_realLine :
    ‖(WithLp.toLp 2 ((3 : ℝ), (4 : ℝ)) : (realLine ⊗ realLine : LinearIsometryCat.{0}))‖ = 5 := by
  change ‖(WithLp.toLp 2 ((3 : ℝ), (4 : ℝ)) : WithLp 2 (ℝ × ℝ))‖ = 5
  rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  change (5 : ℝ) * 5 = ‖(3 : ℝ)‖ ^ 2 + ‖(4 : ℝ)‖ ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num

/-- A constant functor `I_c ⥤ Top` is continuous (an `I_c`-space). -/
theorem isContinuousFunctor_const (X : TopCat.{0}) :
    IsContinuousFunctor ((Functor.const LinearIsometryCat.{0}).obj X) := fun _ _ =>
  continuous_from_compactlyGenerated _ fun _ g => continuous_snd.comp g.continuous

/-- The colimit topology of a finite-dimensional space is its norm topology. -/
theorem colimitTopology_eq {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] :
    CoordinateFree.colimitTopology U = (inferInstance : TopologicalSpace U) := by
  refine le_antisymm (iSup_le fun _ => continuous_iff_coinduced_le.1 continuous_subtype_val)
    (le_iSup_of_le ⟨⊤, inferInstance⟩ fun s hs => ?_)
  rw [isOpen_coinduced, isOpen_induced_iff] at hs
  obtain ⟨o, ho, hos⟩ := hs
  have hsurj : Function.Surjective ((↑) : (⊤ : Submodule ℝ U) → U) :=
    fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  rwa [← hsurj.preimage_injective hos]

/-- `V ↦ V` with the discrete topology is a functor `I_c ⥤ Top` that is not continuous. -/
theorem not_isContinuousFunctor_discrete :
    ¬IsContinuousFunctor (forgetToType.{0} ⋙ TopCat.discrete) := by
  intro h
  let P : LinearIsometryCat.{0} := realLine ⊗ realLine
  have : FiniteDimensional ℝ P := Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm
  let e : unitInterval → P := fun t => WithLp.toLp 2 (Real.cos t, Real.sin t)
  have hec : Continuous e := (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
    ((Real.continuous_cos.comp continuous_subtype_val).prodMk
      (Real.continuous_sin.comp continuous_subtype_val))
  have he : ∀ t, ‖e t‖ = 1 := fun t => by
    change ‖(WithLp.toLp 2 (Real.cos t, Real.sin t) : WithLp 2 (ℝ × ℝ))‖ = 1
    rw [WithLp.prod_norm_eq_of_L2]
    change √(‖Real.cos t‖ ^ 2 + ‖Real.sin t‖ ^ 2) = 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  let γ : unitInterval → CoordinateFree.LinearIsometrySpace realLine P := fun t =>
    ⟨{ toLinearMap := LinearMap.toSpanSingleton ℝ P (e t), norm_map' := fun x => by
        change ‖x • e t‖ = ‖x‖
        rw [norm_smul, he, mul_one] }⟩
  have hγ : Continuous γ := by
    have key : @Continuous (unitInterval × realLine.carrier) P.carrier
        (@instTopologicalSpaceProd _ _ _ (CoordinateFree.colimitTopology _))
        (CoordinateFree.colimitTopology _) fun p => p.2 • e p.1 := by
      rw [colimitTopology_eq, colimitTopology_eq]
      exact continuous_snd.smul (hec.comp continuous_fst)
    exact continuous_induced_rng.2 (@ContinuousMap.continuous_of_continuous_uncurry unitInterval
      realLine.carrier P.carrier _ (CoordinateFree.colimitTopology _)
      (CoordinateFree.colimitTopology _) _ key)
  have : DiscreteTopology ((forgetToType.{0} ⋙ TopCat.discrete).obj P) :=
    inferInstanceAs (DiscreteTopology (TopCat.discrete.obj P))
  have hc : Continuous fun _ : unitInterval =>
      (show (forgetToType.{0} ⋙ TopCat.discrete).obj realLine from (1 : ℝ)) := continuous_const
  let p : C(unitInterval, CoordinateFree.LinearIsometrySpace realLine P ×
      (forgetToType.{0} ⋙ TopCat.discrete).obj realLine) := ⟨_, hγ.prodMk hc⟩
  have hk : @Continuous _ _ _ (TopologicalSpace.compactlyGenerated.{0} _) p := by
    let Y := CoordinateFree.LinearIsometrySpace realLine P ×
      (forgetToType.{0} ⋙ TopCat.discrete).obj realLine
    let F : (Σ i : (S : CompHaus.{0}) × C(S, Y), i.1) → Y := fun x => x.1.2 x.2
    exact @Continuous.comp _ _ _ _ _ (TopologicalSpace.compactlyGenerated.{0} Y)
      (Sigma.mk ⟨CompHaus.of unitInterval, p⟩) F continuous_coinduced_rng continuous_sigmaMk
  have hg := @Continuous.comp _ _ _ _ (TopologicalSpace.compactlyGenerated.{0} _) _ _ _
    (h realLine P) hk
  have h01 := PreconnectedSpace.constant inferInstance hg (x := 0) (y := 1)
  have h2 : (1 : ℝ) • e 0 = (1 : ℝ) • e 1 := h01
  rw [one_smul, one_smul] at h2
  have h3 := congrArg WithLp.snd h2
  change Real.sin 0 = Real.sin 1 at h3
  rw [Real.sin_zero] at h3
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne h3

end LinearIsometryCat

namespace IcFCP

/-- The Whitney sum of an `I_c`-FCP is commutative: `T(β)(μ(x, y)) = μ(y, x)`. -/
theorem whitneySum_comm (T : IcFCP.{u}) (U V : LinearIsometryCat.{u}) (x : T.toFunctor.obj U)
    (y : T.toFunctor.obj V) :
    (T.toFunctor.map (β_ U V).hom).hom
        (Functor.LaxMonoidal.μ (T.toFunctor ⋙ forget TopCat) U V (x, y)) =
      Functor.LaxMonoidal.μ (T.toFunctor ⋙ forget TopCat) V U (y, x) :=
  types_congr_hom (Functor.LaxBraided.braided (F := T.toFunctor ⋙ forget TopCat) U V) (x, y)

/-- The structure maps `T(V) → T(W)` of an `I_c`-FCP are injective. -/
theorem injective_map (T : IcFCP.{u}) {V W : LinearIsometryCat.{u}} (f : V ⟶ W) :
    Function.Injective (T.toFunctor.map f).hom :=
  (T.isClosedEmbedding_map f).injective

/-- Lax braided structure on the constant functor at the point, composed with `forget`. -/
instance laxBraidedConstPUnit :
    ((Functor.const LinearIsometryCat.{u}).obj (TopCat.of PUnit.{u + 1}) ⋙
      forget TopCat.{u}).LaxBraided where
  ε := TypeCat.ofHom fun _ => PUnit.unit
  μ _ _ := TypeCat.ofHom fun _ => PUnit.unit
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  braided _ _ := rfl

/-- The constant functor at the one-point space is an `I_c`-FCP. -/
theorem nonempty : Nonempty IcFCP.{u} :=
  ⟨{ toFunctor := (Functor.const LinearIsometryCat.{u}).obj (TopCat.of PUnit.{u + 1})
     laxBraided := inferInstance
     continuous_μ := fun _ _ => @continuous_of_const _ _ (_) (_) _ fun _ _ => rfl
     isContinuousFunctor := fun _ _ =>
       continuous_from_compactlyGenerated _ fun _ g => continuous_snd.comp g.continuous
     isClosedEmbedding_map := fun _ => Topology.IsClosedEmbedding.id
     iUnion_range := fun _ => Set.eq_univ_of_forall fun x =>
       Set.mem_iUnion₂.2 ⟨⊥, inferInstance, x, rfl⟩
     str_eq_iSup := fun _ => @Subsingleton.elim (TopologicalSpace PUnit.{u + 1}) _ _ _ }⟩

/-- Condition (2) of an `I_c`-FCP holds at every finite-dimensional `W` for every functor
`T : I_c ⥤ Top`: it constrains only the infinite-dimensional levels. -/
theorem iUnion_range_and_str_eq_iSup_of_finiteDimensional (T : LinearIsometryCat.{u} ⥤ TopCat.{u})
    (W : LinearIsometryCat.{u}) [FiniteDimensional ℝ W] :
    ⋃ (V : Submodule ℝ W) (_ : FiniteDimensional ℝ V),
        Set.range (T.map (LinearIsometryCat.ofSubmoduleIncl W V)).hom = Set.univ ∧
      (T.obj W).str = ⨆ (V : Submodule ℝ W) (_ : FiniteDimensional ℝ V),
        TopologicalSpace.coinduced (T.map (LinearIsometryCat.ofSubmoduleIncl W V)).hom
          inferInstance := by
  have hsurj : Function.Surjective (⊤ : Submodule ℝ W).subtypeₗᵢ := fun w => ⟨⟨w, trivial⟩, rfl⟩
  let i := isoOfLinearIsometryEquiv (W := W)
    (V := ⟨(⊤ : Submodule ℝ W), (Submodule.rank_le _).trans W.rank_le_aleph0⟩)
    (LinearIsometryEquiv.ofSurjective (⊤ : Submodule ℝ W).subtypeₗᵢ hsurj)
  have hi : i.hom = LinearIsometryCat.ofSubmoduleIncl W ⊤ := rfl
  let e := TopCat.homeoOfIso (T.mapIso i)
  have he : ⇑e = (T.map (LinearIsometryCat.ofSubmoduleIncl W ⊤)).hom := by rw [← hi]; rfl
  have hfin : FiniteDimensional ℝ (⊤ : Submodule ℝ W) := inferInstance
  refine ⟨Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.2 ⟨⊤, hfin, ?_⟩, le_antisymm ?_ ?_⟩
  · rw [← he]; exact e.surjective x
  · refine le_iSup₂_of_le (f := fun (V : Submodule ℝ W) (_ : FiniteDimensional ℝ V) =>
      TopologicalSpace.coinduced (T.map (LinearIsometryCat.ofSubmoduleIncl W V)).hom
        inferInstance) ⊤ hfin ?_
    rw [← he, e.coinduced_eq]
  · exact iSup₂_le fun V _ => continuous_iff_coinduced_le.1 (T.map _).hom.continuous

end IcFCP

/-- `F(0)` is the single point `id`: the only based self-equivalence of `S^0` is the identity. -/
theorem SphereSelfEquiv.eq_id_zeroObj (f : SphereSelfEquiv LinearIsometryCat.zeroObj) :
    f.1 = ContinuousMap.id _ := by
  obtain ⟨_, ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩, ⟨H⟩, -⟩, rfl⟩ := f
  refine ContinuousMap.ext fun x => ?_
  induction x using OnePoint.rec with
  | infty => exact hφ
  | coe a =>
    by_cases hx : φ (OnePoint.some a) = ∞
    · exfalso
      have hp : Continuous fun t : unitInterval => H (t, OnePoint.some a) :=
        H.continuous.comp (continuous_id.prodMk continuous_const)
      have hpre : ((↑) : LinearIsometryCat.zeroObj → OnePoint LinearIsometryCat.zeroObj) ⁻¹'
          {∞} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => coe_ne_infty y hy
      have hclosed : IsClosed (Set.range ((↑) : LinearIsometryCat.zeroObj →
          OnePoint LinearIsometryCat.zeroObj)) := by
        rw [← isOpen_compl_iff, compl_range_coe, isOpen_iff_of_mem (Set.mem_singleton _), hpre,
          Set.compl_empty]
        exact ⟨isClosed_univ, isCompact_univ⟩
      have hsub := (isPreconnected_range hp).subset_isClopen ⟨hclosed, isOpen_range_coe⟩
        ⟨OnePoint.some a, ⟨1, H.apply_one _⟩, ⟨a, rfl⟩⟩
      have h0 : H (0, OnePoint.some a) = ∞ := by rw [H.apply_zero]; exact (congrArg ψ hx).trans hψ
      have h5 : H (0, OnePoint.some a) ∈ Set.range ((↑) : LinearIsometryCat.zeroObj →
          OnePoint LinearIsometryCat.zeroObj) := hsub ⟨0, rfl⟩
      rw [h0] at h5
      exact infty_notMem_range_coe h5
    · obtain ⟨b, hb⟩ := ne_infty_iff_exists.1 hx
      rw [← hb, Subsingleton.elim b a]
      rfl

/-- The identity of `S^V` is a point of `F(V)`. -/
theorem SphereSelfEquiv.exists_eq_id (V : LinearIsometryCat.{u}) :
    ∃ f : SphereSelfEquiv V, f.1 = ContinuousMap.id _ :=
  ⟨⟨_, ⟨⟨ContinuousMap.id _, rfl⟩, ⟨ContinuousMap.id _, rfl⟩,
    ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _),
    ContinuousMap.HomotopicWith.refl _ (Set.mapsTo_id _)⟩, rfl⟩, rfl⟩

namespace SphereUnitsFCP

/-- In the `I_c`-FCP `F`, the unit map `T(0) → T(W)` lands on `id_{S^W}`: `id_{S^0} ∧ id = id`. -/
theorem levelHomeomorph_map_zeroObj (M : SphereUnitsFCP.{0}) (W : LinearIsometryCat.{0})
    (hW : FiniteDimensional ℝ W) (φ : LinearIsometryCat.zeroObj ⟶ W)
    (x : M.fcp.toFunctor.obj LinearIsometryCat.zeroObj) (w : W) :
    (M.levelHomeomorph W hW ((M.fcp.toFunctor.map φ).hom x)).1 (OnePoint.some w) =
      OnePoint.some w := by
  have h0 : FiniteDimensional ℝ LinearIsometryCat.zeroObj :=
    Module.rank_lt_aleph0_iff.1 (by simp [Cardinal.aleph0_pos])
  have hw : w ∈ (LinearMap.range φ.hom.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [Subsingleton.elim v 0, map_zero, inner_zero_left]
  have key := M.levelHomeomorph_map h0 hW φ x 0 w hw
  rw [SphereSelfEquiv.eq_id_zeroObj (M.levelHomeomorph _ h0 x)] at key
  simpa using key

/-- In `F`, the Whitney sum with a point of `T(0)` is `g ↦ id_{S^0} ∧ g`. -/
theorem levelHomeomorph_μ_zeroObj (M : SphereUnitsFCP.{0}) (V : LinearIsometryCat.{0})
    (hV : FiniteDimensional ℝ V)
    (hUV : FiniteDimensional ℝ ((LinearIsometryCat.zeroObj ⊗ V : LinearIsometryCat.{0}) : Type))
    (x : M.fcp.toFunctor.obj LinearIsometryCat.zeroObj) (y : M.fcp.toFunctor.obj V) (b : V) :
    (M.levelHomeomorph (LinearIsometryCat.zeroObj ⊗ V) hUV
        (Functor.LaxMonoidal.μ (M.fcp.toFunctor ⋙ forget TopCat) _ V (x, y))).1
        (OnePoint.some (WithLp.toLp 2 (PUnit.unit, b))) =
      ((M.levelHomeomorph V hV y).1 (OnePoint.some b)).elim ∞ fun b' =>
        OnePoint.some (WithLp.toLp 2 (PUnit.unit, b')) := by
  have h0 : FiniteDimensional ℝ LinearIsometryCat.zeroObj :=
    Module.rank_lt_aleph0_iff.1 (by simp [Cardinal.aleph0_pos])
  have key := M.levelHomeomorph_μ h0 hV hUV x y PUnit.unit b
  rw [SphereSelfEquiv.eq_id_zeroObj (M.levelHomeomorph _ h0 x)] at key
  simpa using key

end SphereUnitsFCP

end
