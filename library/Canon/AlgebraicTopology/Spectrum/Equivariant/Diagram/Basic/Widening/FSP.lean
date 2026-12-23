import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith

noncomputable section

namespace FSPWidening

open CategoryTheory ContAction ContAction.Based CoordinateFree Topology OnePoint Filter

theorem continuous_elim_infty_of_proper {P X Z : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [TopologicalSpace Z] [T2Space X] (g : P → X → OnePoint Z)
    (hg : Continuous fun q : P × X => g q.1 q.2)
    (hp : ∀ p₀ (t : Set Z), IsClosed t → IsCompact t → ∃ U ∈ 𝓝 p₀, ∃ L : Set X, IsCompact L ∧
      ∀ p ∈ U, ∀ x, g p x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) :
    Continuous fun q : P × OnePoint X => q.2.elim ∞ (g q.1) := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
  induction x₀ using OnePoint.rec with
  | infty =>
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨htc, htk⟩ => ?_
    obtain ⟨U, hU, L, hL, hUL⟩ := hp p₀ t htc htk
    have hN : ((↑) '' Lᶜ ∪ {∞} : Set (OnePoint X)) ∈ 𝓝 ∞ :=
      hasBasis_nhds_infty.mem_of_mem ⟨hL.isClosed, hL⟩
    filter_upwards [prod_mem_nhds hU hN] with ⟨p, x⟩ ⟨hp', hx⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      rw [← compl_image_coe]
      intro hxt
      obtain ⟨y, hy, hyx⟩ :=
        hx.resolve_right (by simp only [Set.mem_singleton_iff, coe_ne_infty, not_false_eq_true])
      rw [coe_injective hyx] at hy
      exact hy (hUL p hp' x hxt)
  | coe x₀ =>
    have he : IsOpenEmbedding (Prod.map id (↑) : P × X → P × OnePoint X) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    exact (he.continuousAt_iff (x := (p₀, x₀))).1 hg.continuousAt

theorem continuous_pair_of_norm_le {V W Z : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] [NormedAddCommGroup Z] [ProperSpace V] [ProperSpace W]
    (φ : V → W → Z) (hφ : Continuous fun p : W × V => φ p.2 p.1) (hl : ∀ a b, ‖a‖ ≤ ‖φ a b‖)
    (hr : ∀ a b, ‖b‖ ≤ ‖φ a b‖) :
    Continuous fun p : OnePoint V × OnePoint W =>
      p.2.elim ∞ fun b => p.1.elim ∞ fun a => ((φ a b : Z) : OnePoint Z) := by
  have hin : Continuous fun q : W × OnePoint V =>
      q.2.elim ∞ fun a => ((φ a q.1 : Z) : OnePoint Z) := by
    refine continuous_elim_infty_of_proper (fun b a => ((φ a b : Z) : OnePoint Z))
      (continuous_coe.comp hφ) fun b₀ t _ ht => ?_
    obtain ⟨r, hr'⟩ := ht.isBounded.subset_closedBall 0
    refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun b _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    have h := hr' (hwe ▸ hw)
    simp only [Metric.mem_closedBall, dist_zero_right] at h ⊢
    exact (hl a b).trans h
  refine continuous_elim_infty_of_proper (fun (x : OnePoint V) (b : W) => x.elim ∞ fun a =>
    ((φ a b : Z) : OnePoint Z)) (hin.comp continuous_swap) fun x₀ t _ ht => ?_
  obtain ⟨r, hr'⟩ := ht.isBounded.subset_closedBall 0
  refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp only [elim_infty, Set.mem_image, coe_ne_infty, and_false, exists_const] at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    have h := hr' (hwe ▸ hw)
    simp only [Metric.mem_closedBall, dist_zero_right] at h ⊢
    exact (hr a b).trans h

section Sphere

variable {G U : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})

theorem norm_inl_add_inr_sq (V W : GIsoCat 𝒲.carrier) (a : V.obj) (b : W.obj) :
    ‖𝒲.inl V W a + 𝒲.inr V W b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, (𝒲.chosenSum V W).isOrthSum.inner_eq_zero a b, mul_zero, add_zero,
    LinearIsometry.norm_map, LinearIsometry.norm_map]

def sphereMul (V W : GIsoCat 𝒲.carrier) (x : OnePoint V.obj) (y : OnePoint W.obj) :
    OnePoint (𝒲.sum V W).obj :=
  y.elim ∞ fun b => x.elim ∞ fun a =>
    ((𝒲.inl V W a + 𝒲.inr V W b : (𝒲.sum V W).obj) : OnePoint (𝒲.sum V W).obj)

theorem continuous_sphereMul (V W : GIsoCat 𝒲.carrier) :
    Continuous fun p : OnePoint V.obj × OnePoint W.obj => sphereMul 𝒲 V W p.1 p.2 :=
  continuous_pair_of_norm_le (fun a b => 𝒲.inl V W a + 𝒲.inr V W b)
    (((𝒲.inl V W).continuous.comp continuous_snd).add ((𝒲.inr V W).continuous.comp continuous_fst))
    (fun a b => by
      have h := norm_inl_add_inr_sq 𝒲 V W a b
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (𝒲.inl V W a + 𝒲.inr V W b)])
    (fun a b => by
      have h := norm_inl_add_inr_sq 𝒲 V W a b
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (𝒲.inl V W a + 𝒲.inr V W b)])

variable {𝒲}

theorem tensorEquiv_inl_add_inr {A A' B B' : GIsoCat 𝒲.carrier}
    (f : A.obj ≃ₗᵢ[ℝ] A'.obj) (g : B.obj ≃ₗᵢ[ℝ] B'.obj) (a : A.obj) (b : B.obj) :
    GIsoCat.tensorEquiv f g (𝒲.inl A B a + 𝒲.inr A B b) =
      𝒲.inl A' B' (f a) + 𝒲.inr A' B' (g b) := by
  simp only [GIsoCat.tensorEquiv, map_add, LinearIsometry.IsOrthSum.equiv_inl,
    LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry, Function.comp_apply,
    LinearIsometry.IsOrthSum.equiv_inr]

theorem rightUnitorEquiv_inl (A : GIsoCat 𝒲.carrier) (a : A.obj) :
    GIsoCat.rightUnitorEquiv A (𝒲.inl A 𝒲.zero a + 𝒲.inr A 𝒲.zero 0) = a := by
  simp only [GIsoCat.rightUnitorEquiv, map_zero, add_zero, LinearIsometry.IsOrthSum.equiv_inl,
    LinearIsometry.id_apply]

theorem assocEquiv_inl_add_inr (A B C : GIsoCat 𝒲.carrier) (a : A.obj) (b : B.obj)
    (c : C.obj) :
    GIsoCat.assocEquiv A B C (𝒲.inl (𝒲.sum A B) C (𝒲.inl A B a + 𝒲.inr A B b) +
      𝒲.inr (𝒲.sum A B) C c) = 𝒲.inl A (𝒲.sum B C) a +
        𝒲.inr A (𝒲.sum B C) (𝒲.inl B C b + 𝒲.inr B C c) := by
  simp only [GIsoCat.assocEquiv, map_add, add_assoc, LinearIsometry.IsOrthSum.equiv_inl,
    LinearIsometry.IsOrthSum.isometry_inl, LinearIsometry.IsOrthSum.isometry_inr,
    LinearIsometry.coe_comp, Function.comp_apply, LinearIsometry.IsOrthSum.equiv_inr]

theorem braidingEquiv_inl_add_inr (A B : GIsoCat 𝒲.carrier) (a : A.obj)
    (b : B.obj) :
    GIsoCat.braidingEquiv A B (𝒲.inl A B a + 𝒲.inr A B b) = 𝒲.inl B A b + 𝒲.inr B A a := by
  simp only [GIsoCat.braidingEquiv, map_add, LinearIsometry.IsOrthSum.equiv_inl,
    LinearIsometry.IsOrthSum.equiv_inr, add_comm]

variable (𝒲)

def sphereUnit :
    NaturalGMap (GIsoCat.sphereFunctor 𝒲.carrier) (GIsoCat.sphereFunctor 𝒲.carrier) where
  app V := 𝟙 _
  naturality _ _ _ := by rw [Category.id_comp, Category.comp_id]
  smul_app V g := Arrows.hom_ext fun x => by
    change act _ g (act _ g⁻¹ x) = x
    rw [← act_mul_apply, mul_inv_cancel, act_one_apply]

def sphere : IGSpace.FSP 𝒲 where
  toIGSpace := GIsoCat.sphereFunctor 𝒲.carrier
  unit := sphereUnit 𝒲
  mul := sphereMul 𝒲
  continuous_mul V W := continuous_sphereMul 𝒲 V W
  mul_pt_left V W y := by induction y using OnePoint.rec <;> rfl
  mul_pt_right V W x := rfl
  mul_act V W g x y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        change OnePoint.some (𝒲.inl V W (V.obj.act g a) + 𝒲.inr V W (W.obj.act g b)) =
          OnePoint.some ((𝒲.sum V W).obj.act g (𝒲.inl V W a + 𝒲.inr V W b))
        rw [map_add, (𝒲.chosenSum V W).inl_isEquivariant, (𝒲.chosenSum V W).inr_isEquivariant]
  mul_natural {V V' W W'} f f' x y := by
    induction y using OnePoint.rec with
    | infty => induction x using OnePoint.rec <;> rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        exact congrArg OnePoint.some (tensorEquiv_inl_add_inr (A := V) (A' := V') (B := W)
          (B' := W') f f' a b).symm
  unit_mul V W a b := rfl
  mul_unit_zero V x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a => exact congrArg OnePoint.some (rightUnitorEquiv_inl V a)
  mul_assoc V W Z x y z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe c =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe b =>
        induction x using OnePoint.rec with
        | infty => rfl
        | coe a => exact congrArg OnePoint.some (assocEquiv_inl_add_inr V W Z a b c)
  unit_central V W a x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe b => exact congrArg OnePoint.some (braidingEquiv_inl_add_inr W V b a)

theorem isCommutative_sphere : (sphere 𝒲).IsCommutative := by
  intro V W x y
  induction y using OnePoint.rec with
  | infty => induction x using OnePoint.rec <;> rfl
  | coe b =>
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a => exact congrArg OnePoint.some (braidingEquiv_inl_add_inr V W a b)

end Sphere

abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

theorem exists_isometry_orthogonal {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

def trivialUniverse : GUniverse (Multiplicative ℤ) realInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

def cyclicSphere : IGSpace.FSP trivialUniverse.repsCofinal := sphere _

theorem isCommutative_cyclicSphere : cyclicSphere.IsCommutative :=
  isCommutative_sphere _

theorem smul_id_cyclicSphere :
    Multiplicative.ofAdd (1 : ℤ) • 𝟙 cyclicSphere = 𝟙 cyclicSphere :=
  IGSpace.FSP.Hom.ext (InducedCategory.Hom.ext (NatTrans.ext (funext fun V =>
    Arrows.hom_ext fun x => by
      change act _ _ (act _ _ x) = x
      rw [← act_mul_apply, mul_inv_cancel, act_one_apply])))

theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := by
  intro h
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact not_finite (Multiplicative ℤ)

end FSPWidening
