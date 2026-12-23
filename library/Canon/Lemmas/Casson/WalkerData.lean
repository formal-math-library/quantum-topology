/-
The data of Walker's surgery formula exist for every knot in a rational homology sphere.
-/
import Canon.Casson.Walker
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.Duality.Oriented.EndHalfDimension
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.FreeFirstHomology
import Canon.Lemmas.Manifold3.SurgeryGroup
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Surface.Torus

/-!
# The data of Walker's surgery formula

Let `K` be a knot with a tube in a closed connected oriented 3-manifold `M` whose first homology
is finite, of order `n`.  The homology of the complement of `K` is then infinite, by half lives,
and `n` times it lies in the multiples of the meridian.  So the meridian has infinite order, a
primitive class of the boundary torus has finite order, which gives the rational longitude, and
the complement has a homomorphism onto `ℤ`, whose Alexander module has an order.

## Main results

* `Knot.Tube.exists_addMonoidHom_rat_ne_zero`: the complement of a knot in a compact oriented
  3-manifold has a non-zero rational character.
* `Knot.Tube.abelianization_pow_card_mem_zpowers`: `n` times a class of the complement is a
  multiple of the meridian.
* `Manifold3.IsRationalHomologySphere.finite_abelianization`: the abelianised fundamental group
  of a rational homology sphere is finite.
* `Casson.IsWalkerInvariant.exists_isLongitude`: the rational longitude.
* `Casson.IsWalkerInvariant.exists_surjective_and_isOrder`: the homomorphism and the order.
* `Casson.IsWalkerInvariant.exists_data`: both.
-/

open scoped Manifold ContDiff
open Topology Set

noncomputable section

namespace Knot.Tube

section Group

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1}

/-- The complement of a knot in a path connected manifold is path connected. -/
theorem pathConnectedSpace_complement_of_pathConnectedSpace [PathConnectedSpace M] (T : Tube K) :
    PathConnectedSpace K.complement := by
  have h : IsPathConnected (K.complement : Set M) := by
    rw [coe_complement_eq_compl_range K]
    exact T.isPathConnected_compl_range 0
  exact isPathConnected_iff_pathConnectedSpace.1 h

/-- If the abelianised group of the manifold is finite of order `n`, the `n`th power of every
element of the abelianised group of a knot is a power of the meridian. -/
theorem abelianization_pow_card_mem_zpowers [PathConnectedSpace M] (T : Tube K)
    [Finite (Abelianization (FundamentalGroup M (T.basePoint 0 : M)))]
    (a : Abelianization (FundamentalGroup K.complement (T.basePoint 0))) :
    a ^ Nat.card (Abelianization (FundamentalGroup M (T.basePoint 0 : M))) ∈
      Subgroup.zpowers (Abelianization.of (T.meridianClass 0)) := by
  set H := Subgroup.zpowers (Abelianization.of (T.meridianClass 0))
  let q := (QuotientGroup.mk' H).comp (Abelianization.of
    (G := FundamentalGroup K.complement (T.basePoint 0)))
  have hset := coe_complement_eq_compl_range K
  have hto : ∀ x : ↥(Set.range (K 0))ᶜ, (x : M) ∈ K.complement := fun x =>
    hset.ge x.2
  have hfrom : ∀ x : K.complement, (x : M) ∈ (Set.range (K 0))ᶜ := fun x => hset.le x.2
  let j : C(↥(Set.range (K 0))ᶜ, K.complement) :=
    ⟨fun x => ⟨x, hto x⟩, continuous_subtype_val.subtype_mk _⟩
  let j' : C(K.complement, ↥(Set.range (K 0))ᶜ) :=
    ⟨fun x => ⟨x, hfrom x⟩, continuous_subtype_val.subtype_mk _⟩
  let b : ↥(Set.range (K 0))ᶜ := j' (T.basePoint 0)
  let μ : Path b b := (T.torusLoop 0 1 0).map j'.continuous
  have hμ : ∀ s : unitInterval,
      (μ s : M) = T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)) := fun s => by
    change T 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
      Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
    simp
  let φ : FundamentalGroup ↥(Set.range (K 0))ᶜ b →*
      Abelianization (FundamentalGroup K.complement (T.basePoint 0)) ⧸ H :=
    q.comp (FundamentalGroup.map j b)
  have hφ : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) = 1 := by
    have h : FundamentalGroup.map j b (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
        T.meridianClass 0 :=
      congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
        (show μ.map j.continuous = T.torusLoop 0 1 0 from Path.ext (funext fun s => rfl))
    change q (FundamentalGroup.map j b _) = 1
    rw [h]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_eq 0 (T.isPathConnected_compl_range 0) μ hμ φ hφ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
  change (Abelianization.of g) ^ _ ∈ H
  have hg : FundamentalGroup.map j b (FundamentalGroup.map j' (T.basePoint 0) g) = g := by
    induction g using Quotient.ind with
    | _ p =>
      exact congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
        (show (p.map j'.continuous).map j.continuous = p from Path.ext (funext fun s => rfl))
  set y := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range (K 0))ᶜ, M))
    b (FundamentalGroup.map j' (T.basePoint 0) g)
  have hq : q g = Abelianization.lift ψ (Abelianization.of y) := by
    rw [Abelianization.lift_apply_of]
    have h := DFunLike.congr_fun hψ (FundamentalGroup.map j' (T.basePoint 0) g)
    change ψ y = q (FundamentalGroup.map j b (FundamentalGroup.map j' (T.basePoint 0) g)) at h
    rw [h, hg]
  refine (QuotientGroup.eq_one_iff _).1 ?_
  rw [QuotientGroup.mk_pow]
  change (q g) ^ _ = 1
  rw [hq, ← map_pow]
  exact (congrArg _ (pow_card_eq_one' (x := Abelianization.of y))).trans (map_one _)

end Group

section HalfLives

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1}

/-- The polar coordinates of the punctured tube. -/
private def puncturedCoord : ℝ × (Circle × Circle) ≃ₜ {q : Circle × ℂ | q.2 ≠ 0} where
  toFun p := ⟨(p.2.1, (Real.exp p.1 : ℂ) * p.2.2),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) p.2.2.coe_ne_zero⟩
  invFun q := (Real.log ‖q.1.2‖, q.1.1, ⟨q.1.2 / (‖q.1.2‖ : ℂ), by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    simp [norm_ne_zero_iff.2 q.2]⟩)
  left_inv p := by
    obtain ⟨s, a, u⟩ := p
    have h : ‖((Real.exp s : ℂ) * (u : ℂ))‖ = Real.exp s := by
      simp [u.norm_coe]
    ext
    · simp only [h, Real.log_exp]
    · rfl
    · simp only [h]
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero s))]
  right_inv q := by
    obtain ⟨⟨a, w⟩, hw⟩ := q
    have h : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    refine Subtype.ext (Prod.ext rfl ?_)
    change ((Real.exp (Real.log ‖w‖) : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
    rw [Real.exp_log (norm_pos_iff.2 hw), mul_div_cancel₀ _ h]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have h1 : Continuous fun q : {q : Circle × ℂ | q.2 ≠ 0} => (‖q.1.2‖ : ℝ) := by fun_prop
    refine (h1.log fun q => norm_ne_zero_iff.2 q.2).prodMk
      ((continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _))
    exact (continuous_snd.comp continuous_subtype_val).div (Complex.continuous_ofReal.comp h1)
      fun q => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2)

/-- The collar of the end of the complement at the knot: the point of height `s` over a point
of the torus is the point of the tube at distance `e ^ s` from the knot. -/
private def endMap (T : Tube K) : C(ℝ × (Circle × Circle), K.complement) :=
  ⟨fun p => ⟨T.circleTubeMap (puncturedCoord p).1,
      (T.circleTubeMap_notMem_carrier_iff _).2 (puncturedCoord p).2⟩,
    (T.circleTubeMap.continuous.comp
      (continuous_subtype_val.comp puncturedCoord.continuous)).subtype_mk _⟩

omit [IsManifold (𝓡 3) ∞ M] in
private theorem isOpenEmbedding_endMap (T : Tube K) : IsOpenEmbedding (endMap T) := by
  refine IsOpenEmbedding.of_comp _ K.complement.2.isOpenEmbedding_subtypeVal ?_
  exact T.isOpenEmbedding_circleTubeMap.comp
    (((isOpen_ne_fun continuous_snd continuous_const).isOpenEmbedding_subtypeVal).comp
      puncturedCoord.isOpenEmbedding)

omit [IsManifold (𝓡 3) ∞ M] in
private theorem isClosed_image_endMap (T : Tube K) (a : ℝ) :
    IsClosed (endMap T '' (Iic a ×ˢ univ)) := by
  have h : endMap T '' (Iic a ×ˢ univ) = (Subtype.val : K.complement → M) ⁻¹'
      (T.circleTubeMap '' (univ ×ˢ Metric.closedBall (0 : ℂ) (Real.exp a))) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(puncturedCoord p).1, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
      change ‖((Real.exp p.1 : ℂ) * (p.2.2 : ℂ))‖ ≤ _
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 hp.1
    · rintro ⟨q, hq, hx⟩
      have hne : q.2 ≠ 0 := (T.circleTubeMap_notMem_carrier_iff q).1 (hx ▸ x.2)
      refine ⟨puncturedCoord.symm ⟨q, hne⟩, ⟨?_, mem_univ _⟩, Subtype.ext ?_⟩
      · change Real.log ‖q.2‖ ≤ a
        exact (Real.log_le_iff_le_exp (norm_pos_iff.2 hne)).2 (mem_closedBall_zero_iff.1 hq.2)
      · change T.circleTubeMap (puncturedCoord (puncturedCoord.symm ⟨q, hne⟩)).1 = x
        rw [puncturedCoord.apply_symm_apply]
        exact hx
  rw [h]
  exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
    T.circleTubeMap.continuous).isClosed.preimage continuous_subtype_val

omit [IsManifold (𝓡 3) ∞ M] in
private theorem isCompact_compl_band_endMap [CompactSpace M] (T : Tube K) :
    IsCompact (AlgebraicTopology.End.band (endMap T))ᶜ := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have h : (Subtype.val : K.complement → M) '' (AlgebraicTopology.End.band (endMap T))ᶜ =
      (T.circleTubeMap '' (univ ×ˢ Metric.ball (0 : ℂ) 1))ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨q, hq, hx⟩
      have hne : q.2 ≠ 0 := (T.circleTubeMap_notMem_carrier_iff q).1 (hx ▸ y.2)
      refine hy ⟨puncturedCoord.symm ⟨q, hne⟩, ⟨?_, mem_univ _⟩, Subtype.ext ?_⟩
      · change Real.log ‖q.2‖ < 0
        exact Real.log_neg (norm_pos_iff.2 hne) (mem_ball_zero_iff.1 hq.2)
      · change T.circleTubeMap (puncturedCoord (puncturedCoord.symm ⟨q, hne⟩)).1 = y
        rw [puncturedCoord.apply_symm_apply]
        exact hx
    · intro hx
      have hxc : x ∈ K.complement := fun hK => by
        obtain ⟨q, rfl⟩ := T.carrier_subset_range_circleTubeMap hK
        refine hx ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, rfl⟩
        rw [not_ne_iff.1 fun h => (T.circleTubeMap_notMem_carrier_iff q).2 h hK]
        simp
      refine ⟨⟨x, hxc⟩, ?_, rfl⟩
      rintro ⟨p, hp, hpx⟩
      refine hx ⟨(puncturedCoord p).1, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩,
        congrArg Subtype.val hpx⟩
      change ‖((Real.exp p.1 : ℂ) * (p.2.2 : ℂ))‖ < _
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact hp.1
  rw [h]
  exact (T.isOpenEmbedding_circleTubeMap.isOpenMap _
    (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl.isCompact

/-- **Half lives for a knot.**  The group of a knot in a compact oriented 3-manifold has a
non-zero character with values in the rational numbers. -/
theorem exists_addMonoidHom_rat_ne_zero [CompactSpace M] [PathConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube K) :
    ∃ f : Additive (FundamentalGroup K.complement (T.basePoint 0)) →+ ℚ, f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have := T.pathConnectedSpace_complement_of_pathConnectedSpace
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hO := (Manifold.isOrientation_isLocalCycleAt o finrank_euclideanSpace_fin
    (by norm_num : (2 + 1) ≠ 0) fun _ => BoundarylessManifold.isInteriorPoint).pullback
    (p := (⟨Subtype.val, continuous_subtype_val⟩ : C(K.complement, M)))
    K.complement.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hV := Manifold.isOrientation_isLocalCycleAt
    Surface.torusOrientation (n := 2) (by simp) two_ne_zero
    fun _ => BoundarylessManifold.isInteriorPoint
  have h := AlgebraicTopology.End.finrank_le_two_mul_finrank_restrictionClasses (k := 1)
    (isOpenEmbedding_endMap T) hV hO two_ne_zero rfl (isClosed_image_endMap T)
    (isCompact_compl_band_endMap T)
  have h0 : AlgebraicTopology.End.restrictionClasses (endMap T) 1 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨c, rfl⟩
    have hc : c = 0 :=
      (AlgebraicTopology.singularCohomologyOneEquivHom ℚ K.complement ℚ (T.basePoint 0)).injective
        ((hcon _).trans (map_zero _).symm)
    rw [hc, map_zero]
  rw [h0, finrank_bot, mul_zero,
    (AlgebraicTopology.singularCohomologyOneTorusEquiv ℚ ℚ).finrank_eq] at h
  simp at h

/-- If the first homology of the manifold is finite, the meridian of a knot has infinite order
in the first homology of the complement. -/
theorem not_isOfFinOrder_abelianization_meridianClass [CompactSpace M] [PathConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube K)
    [Finite (Abelianization (FundamentalGroup M (T.basePoint 0 : M)))] :
    ¬ IsOfFinOrder (Abelianization.of (T.meridianClass 0)) := by
  intro hμ
  obtain ⟨f, hf⟩ := exists_addMonoidHom_rat_ne_zero o T
  refine hf (AddMonoidHom.ext fun g => ?_)
  let F : Abelianization (FundamentalGroup K.complement (T.basePoint 0)) →* Multiplicative ℚ :=
    Abelianization.lift (AddMonoidHom.toMultiplicativeRight f)
  obtain ⟨k, hk⟩ := T.abelianization_pow_card_mem_zpowers (Abelianization.of g.toMul)
  have hn : Nat.card (Abelianization (FundamentalGroup M (T.basePoint 0 : M))) ≠ 0 :=
    Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  have hfin : IsOfFinOrder (Abelianization.of g.toMul) := by
    refine IsOfFinOrder.of_pow ?_ hn
    rw [← hk]
    exact hμ.zpow
  have h := F.isOfFinOrder hfin
  rw [show F (Abelianization.of g.toMul) = Multiplicative.ofAdd (f g) from rfl,
    isOfFinOrder_ofAdd_iff, isOfFinAddOrder_iff_nsmul_eq_zero] at h
  obtain ⟨m, hm, hm0⟩ := h
  exact (smul_eq_zero.1 hm0).resolve_left hm.ne'

end HalfLives

end Knot.Tube

namespace MonoidHom

/-- An abelian group in which the `n`th power of everything is a power of `μ`, of infinite
order, has a homomorphism onto `ℤ`. -/
theorem exists_surjective_int_of_pow_mem_zpowers {A : Type*} [CommGroup A] {μ : A} {n : ℕ} (hn : n ≠ 0)
    (hμ : ¬ IsOfFinOrder μ) (h : ∀ a : A, a ^ n ∈ Subgroup.zpowers μ) :
    ∃ φ : A →* Multiplicative ℤ, Function.Surjective φ := by
  have hinj : Function.Injective fun k : ℤ => μ ^ k := injective_zpow_iff_not_isOfFinOrder.2 hμ
  choose e he using fun a => Subgroup.mem_zpowers_iff.1 (h a)
  let φ₀ : A →* Multiplicative ℤ :=
    { toFun := fun a => Multiplicative.ofAdd (e a)
      map_one' := congrArg _ (hinj (show μ ^ e 1 = μ ^ (0 : ℤ) by rw [he, one_pow, zpow_zero]))
      map_mul' := fun a b => congrArg _ (hinj (show μ ^ e (a * b) = μ ^ (e a + e b) by
        rw [he, zpow_add, he, he, mul_pow])) }
  have hne : φ₀.range ≠ ⊥ := fun hbot => hn (by
    have h1 : φ₀ μ = 1 := Subgroup.mem_bot.1 (hbot ▸ ⟨μ, rfl⟩)
    have h2 : (n : ℤ) = e μ := hinj (show μ ^ (n : ℤ) = μ ^ e μ by rw [he, zpow_natCast])
    exact Int.ofNat_eq_zero.1 (h2.trans (congrArg Multiplicative.toAdd h1)))
  obtain ⟨d, hd⟩ := (IsCyclic.exists_generator (α := φ₀.range))
  have hrange : φ₀.range = Subgroup.zpowers (d : Multiplicative ℤ) := le_antisymm
    (fun x hx => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hd ⟨x, hx⟩)
      exact ⟨k, congrArg Subtype.val hk⟩)
    (Subgroup.zpowers_le.2 d.2)
  have hd0 : Multiplicative.toAdd (d : Multiplicative ℤ) ≠ 0 := fun h0 => hne (by
    rw [hrange, Subgroup.zpowers_eq_bot]
    exact h0)
  have hdvd : ∀ a, Multiplicative.toAdd (d : Multiplicative ℤ) ∣ e a := fun a => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 
      (show φ₀ a ∈ Subgroup.zpowers (d : Multiplicative ℤ) from hrange.le ⟨a, rfl⟩)
    have h := congrArg Multiplicative.toAdd hk
    rw [toAdd_zpow, smul_eq_mul] at h
    exact ⟨k, h.symm.trans (mul_comm _ _)⟩
  refine ⟨{ toFun := fun a => Multiplicative.ofAdd (e a / Multiplicative.toAdd d.1)
            map_one' := ?_, map_mul' := ?_ }, fun k => ?_⟩
  · rw [show e 1 = 0 from congrArg Multiplicative.toAdd φ₀.map_one, Int.zero_ediv]
    rfl
  · intro a b
    rw [show e (a * b) = e a + e b from congrArg Multiplicative.toAdd (φ₀.map_mul a b),
      Int.add_ediv_of_dvd_left (hdvd a)]
    rfl
  · obtain ⟨a, ha⟩ : (d : Multiplicative ℤ) ^ Multiplicative.toAdd k ∈ φ₀.range :=
      φ₀.range.zpow_mem d.2 _
    refine ⟨a, Multiplicative.toAdd.injective ?_⟩
    have h : e a = Multiplicative.toAdd k * Multiplicative.toAdd (d : Multiplicative ℤ) := by
      have h := congrArg Multiplicative.toAdd ha
      rwa [toAdd_zpow, smul_eq_mul] at h
    change e a / _ = _
    rw [h, Int.mul_ediv_cancel _ hd0]

end MonoidHom

namespace Manifold3

/-- The first homology of a rational homology sphere, read on the fundamental group, is
finite. -/
theorem IsRationalHomologySphere.finite_abelianization {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : IsRationalHomologySphere (𝓡 3) M) (x : M) :
    Finite (Abelianization (FundamentalGroup M x)) := by
  obtain ⟨-, -, -, -, hconn, hfin⟩ := hM
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : Finite (Additive (Abelianization (FundamentalGroup M x))) :=
    Finite.of_equiv _ (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv x).toEquiv.symm
  exact Finite.of_equiv _ Additive.toMul

end Manifold3

namespace Casson.IsWalkerInvariant

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {K : Knot.Link (𝓡 3) M 1}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The rational longitude exists.**  For every tube of a knot in a rational
homology sphere a primitive class of the torus has finite order in the complement. -/
theorem exists_isLongitude
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (T : Knot.Tube K) :
    ∃ x y δ, IsLongitude (torusClass T) x y δ := by
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have := hM.finite_abelianization (T.basePoint 0 : M)
  set n := Nat.card (Abelianization (FundamentalGroup M (T.basePoint 0 : M)))
  have hn : n ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  set μ := Abelianization.of (T.meridianClass 0) with hμdef
  set l := Abelianization.of (T.parallelClass 0) with hldef
  obtain ⟨k, hk⟩ : l ^ n ∈ Subgroup.zpowers μ := T.abelianization_pow_card_mem_zpowers l
  have hk' : μ ^ (-k) * l ^ (n : ℤ) = 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_mul_eq_one.2 hk
  have hg : Int.gcd (-k) (n : ℤ) ≠ 0 := by
    rw [Ne, Int.gcd_eq_zero_iff]
    exact fun h => hn (by exact_mod_cast h.2)
  set g := Int.gcd (-k) (n : ℤ) with hgdef
  obtain ⟨p, hp⟩ : (g : ℤ) ∣ -k := Int.gcd_dvd_left _ _
  obtain ⟨q, hq⟩ : (g : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right _ _
  have hcop : p * Int.gcdA (-k) n + q * Int.gcdB (-k) n = 1 := by
    have h := Int.gcd_eq_gcd_ab (-k) (n : ℤ)
    rw [← hgdef] at h
    have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg
    refine mul_left_cancel₀ hg' ?_
    linear_combination (1 : ℤ) * h.symm - Int.gcdA (-k) n * hp - Int.gcdB (-k) n * hq
  refine ⟨(Int.gcdB (-k) n, -Int.gcdA (-k) n), (p, q), _, ?_, ?_, rfl⟩
  · change Int.gcdB (-k) n * q - -Int.gcdA (-k) n * p = 1
    linear_combination hcop
  · have hfin : IsOfFinOrder (μ ^ p * l ^ q) := by
      refine IsOfFinOrder.of_pow (n := g) ?_ hg
      have h : (μ ^ p * l ^ q) ^ g = 1 := by
        rw [← hk', hp, hq, ← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm p,
          mul_comm q]
      rw [h]
      exact IsOfFinOrder.one
    refine (IsOfFinAddOrder.addOrderOf_pos ?_)
    change IsOfFinAddOrder (Additive.ofMul (Abelianization.of
      (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q)))
    rw [map_mul, map_zpow, map_zpow]
    exact isOfFinAddOrder_ofMul_iff.2 hfin

/-- The complement of a knot in an oriented rational homology sphere has a homomorphism onto
`ℤ`, and its Alexander module an order. -/
theorem exists_surjective_and_isOrder (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (T : Knot.Tube K) :
    ∃ (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ),
      Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ := by
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have := hM.finite_abelianization (T.basePoint 0 : M)
  obtain ⟨φ, hφ⟩ := MonoidHom.exists_surjective_int_of_pow_mem_zpowers
    (Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩)
    (T.not_isOfFinOrder_abelianization_meridianClass o) T.abelianization_pow_card_mem_zpowers
  have := AddMonoidAlgebra.uniqueFactorizationMonoid_int_of_free ℤ
  have : IsGCDMonoid (AddMonoidAlgebra ℤ ℤ) :=
    nonempty_normalizedGCDMonoid_iff_isGCDMonoid.1 inferInstance
  exact ⟨φ.comp Abelianization.of, hφ.comp (QuotientGroup.mk'_surjective _), Module.exists_isOrder⟩

/-- **The data of Walker's formula exist** for every tube of a knot in an oriented rational
homology sphere. -/
theorem exists_data (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (T : Knot.Tube K) :
    ∃ (x y : ℤ × ℤ) (δ : ℕ)
      (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ),
      IsLongitude (torusClass T) x y δ ∧
        Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ := by
  obtain ⟨x, y, δ, h⟩ := exists_isLongitude hM T
  obtain ⟨φ, hφ, Δ, hΔ⟩ := exists_surjective_and_isOrder o hM T
  exact ⟨x, y, δ, φ, hφ, Δ, h, hΔ⟩

end

end Casson.IsWalkerInvariant
