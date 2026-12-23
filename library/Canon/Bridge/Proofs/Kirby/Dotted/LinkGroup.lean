/-
The group of a link with dotted components and the group of the hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.HollowGroup
import Canon.Bridge.Proofs.Kirby.DotTorus
import Canon.Knot.PeripheralPair
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.Longitude
import Canon.WRT.LinkTrace

/-!
# The group of a link with dotted components and the group of the hollow ball

Let some components of a link of the 3-sphere have the solid tori `‖w - c i‖ ≤ ε` of a dot
configuration.  The exterior of these components lies in the hollow ball and has its fundamental
group, so the complement of the link maps to the hollow ball, the identity on the exterior of the
tube, and on fundamental groups this kills exactly the meridians of the components without a dot.
After a twist the parallels of the components with a dot have linking number zero and bound discs
in the hollow ball.

## Main results

* `Kirby.exists_complementToHollowBall`
* `Kirby.exists_twist_nullhomotopic_parallel`
-/

open Set Metric Topology Kirby.Straightening
open scoped Manifold unitInterval

noncomputable section

universe v

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L) {d : Set (Fin n)} {c : Fin n → ℂ}
  {ε : ℝ}

/-- The exterior of the dotted components is the part of the sphere in the hollow ball. -/
theorem exterior_sublink_eq (hS : IsDotConfiguration (c '' d) ε)
    (hd : ∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : S3 | ‖secondCoord (x : E4) - c i‖ ≤ ε})
    {k : ℕ} (f : Fin k ↪ Fin n) (hf : range f = d) :
    (T.sublink f).exterior = {x : S3 | ∀ a ∈ c '' d, ε ≤ ‖secondCoord (x : E4) - a‖} := by
  have hball : ∀ i ∈ d,
      T i '' (univ ×ˢ ball (0 : ℂ) 1) = {x : S3 | ‖secondCoord (x : E4) - c i‖ < ε} :=
    fun i hi => T.image_ball_eq_of_dot hS.2.1 (hS.2.2.1 _ (mem_image_of_mem c hi)) (hd i hi)
  ext x
  have hiff : x ∈ (T.sublink f).openTube ↔ ∃ i ∈ d, x ∈ T i '' (univ ×ˢ ball (0 : ℂ) 1) :=
    ⟨fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact ⟨f j, hf ▸ mem_range_self j, hj⟩,
    fun ⟨i, hi, hx⟩ => by
      obtain ⟨j, rfl⟩ := hf.symm.subset hi
      exact mem_iUnion.2 ⟨j, hx⟩⟩
  show x ∉ (T.sublink f).openTube ↔ ∀ a ∈ c '' d, ε ≤ ‖secondCoord (x : E4) - a‖
  rw [hiff]
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    exact not_lt.1 fun hlt => h ⟨i, hi, (hball i hi).symm.subset hlt⟩
  · rintro h ⟨i, hi, hx⟩
    exact (h _ (mem_image_of_mem c hi)).not_gt (show _ < ε from (hball i hi).subset hx)

/-- The inclusion into the hollow ball of its part on the sphere is bijective on fundamental
groups. -/
theorem bijective_map_sphereToHollowBall {S : Set ℂ} (hS : IsDotConfiguration S ε)
    (k : C({x : S3 | ∀ a ∈ S, ε ≤ ‖secondCoord (x : E4) - a‖}, hollowBall S ε))
    (hk : ∀ x, (k x : E4) = (x : S3)) (x) :
    Function.Bijective (FundamentalGroup.map k x) := by
  have := hS.pathConnectedSpace_hollowDisc
  have h1 : (1 : ℂ) ∈ hollowDisc S ε := ⟨by simp, fun a ha => (hS.lt_norm_one_sub ha).le⟩
  have hP : hollowDisc S ε ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1
  let e : {x : S3 | ∀ a ∈ S, ε ≤ ‖secondCoord (x : E4) - a‖} ≃ₜ discFibred (hollowDisc S ε) ∅ :=
    { toFun := fun y => ⟨((y : S3) : E4), (mem_sphere_zero_iff_norm.1 y.1.2).le,
        ⟨(norm_secondCoord_le _).trans (mem_sphere_zero_iff_norm.1 y.1.2).le, y.2⟩,
        Or.inl (mem_sphere_zero_iff_norm.1 y.1.2)⟩
      invFun := fun y => ⟨⟨y, mem_sphere_zero_iff_norm.2 (y.2.2.2.resolve_right id)⟩, y.2.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hb : Function.Bijective (FundamentalGroup.map
      ((discFibredProj _ _).comp (ContinuousMap.mk e e.continuous)) x) := by
    rw [funext (FundamentalGroup.map_comp_apply _ _ x)]
    refine (bijective_map_discFibredProj hP h1 (fun w hw => ?_) (e x)).comp
      (FundamentalGroup.map_homeomorph_bijective e x)
    obtain ⟨δ, hδ, hδv⟩ := hS.exists_rim hw
    exact ⟨δ, hδ, fun v hv hvw => ⟨(hδv v hv hvw).1, notMem_empty v⟩⟩
  have hcomp : (hollowBallProj S ε).comp k =
      (discFibredProj _ _).comp (ContinuousMap.mk e e.continuous) :=
    ContinuousMap.ext fun y => Subtype.ext (congrArg secondCoord (hk y))
  have hb' : Function.Bijective (FundamentalGroup.map ((hollowBallProj S ε).comp k) x) := by
    rw [hcomp]
    exact hb
  rw [funext (FundamentalGroup.map_comp_apply _ _ x)] at hb'
  exact ((bijective_map_hollowBallProj _).of_comp_iff' _).1 hb'

/-- A homomorphism on the group of a link that is trivial on the meridians of a component kills the
meridian circle of every tube of that component, whatever its orientation. -/
theorem killsLoop_meridian [PathConnectedSpace L.complement] {G : Type v} [Group G]
    {x : L.complement} (φ : FundamentalGroup L.complement x →* G) (i : Fin n)
    (hφ : ∀ g, L.IsMeridian i g → φ g = 1) (γ : C(Circle, L.complement))
    (hγ : ∀ z, (γ z : S3) = T i (0, (z : ℂ))) : FundamentalGroup.KillsLoop φ γ := by
  obtain ⟨cb, hcb⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  set T₁ := T.conjOn cb
  let γ₁ : C(Circle, L.complement) :=
    ⟨fun z => ⟨T₁ i (0, (z : ℂ)), T₁.mem_complement i 0 z.coe_ne_zero⟩,
      ((T₁.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _⟩
  have h₁ : FundamentalGroup.KillsLoop φ γ₁ := by
    have hb : T₁.basePoint i = γ₁ 1 := Subtype.ext (by simp [Knot.Tube.basePoint, γ₁])
    let δ : Path (T₁.basePoint i) x := PathConnectedSpace.somePath _ _
    have hrep : FundamentalGroup.RepresentsLoop (T₁.meridianClass i) γ₁ := by
      refine ⟨(Path.refl (γ₁ 1)).cast hb rfl, ?_⟩
      rw [Knot.Tube.meridianClass]
      refine FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl hb
        (T₁.torusLoop i 1 0) (FundamentalGroup.circleLoop γ₁) fun s => Subtype.ext ?_
      show T₁ i _ = T₁ i (0, ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ))
      rw [Circle.coe_exp]
      simp
    exact FundamentalGroup.KillsLoop.of_representsLoop
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff δ).2 hrep)
      (hφ _ ⟨T₁, hcb, δ, rfl⟩)
  rcases h : cb i with _ | _
  · refine h₁.of_homotopic ?_
    rw [show γ₁ = γ from ContinuousMap.ext fun z => Subtype.ext (by
      rw [hγ]
      show T.conjOn cb i (0, (z : ℂ)) = _
      rw [Knot.Tube.conjOn_apply, h]
      rfl)]
  · refine h₁.inv fun z => Subtype.ext ?_
    rw [hγ]
    show _ = T.conjOn cb i (0, ((z⁻¹ : Circle) : ℂ))
    rw [Knot.Tube.conjOn_apply, h, Circle.coe_inv_eq_conj]
    exact congrArg (fun w => T i (0, w)) (Complex.conj_conj (z : ℂ)).symm

/-- **The group of a link with dotted components maps onto the group of the hollow ball.**  There
is a map of the complement of the link to the hollow ball, the identity on the exterior of the
tube, that is surjective on fundamental groups and kills exactly the meridians of the components
without a dot. -/
theorem exists_complementToHollowBall (hS : IsDotConfiguration (c '' d) ε)
    (hd : ∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : S3 | ‖secondCoord (x : E4) - c i‖ ≤ ε}) :
    ∃ F : C(L.complement, hollowBall (c '' d) ε),
      (∀ x : L.complement, (x : S3) ∈ T.exterior → (F x : E4) = (x : S3)) ∧
      (∀ x, Function.Surjective (FundamentalGroup.map F x)) ∧
      (∀ i ∉ d, ∀ x g, L.IsMeridian i (x := x) g → FundamentalGroup.map F x g = 1) ∧
      ∀ (G : Type v) [Group G] (x : L.complement) (φ : FundamentalGroup L.complement x →* G),
        (∀ i ∉ d, ∀ g, L.IsMeridian i g → φ g = 1) →
          ∃ ψ : FundamentalGroup (hollowBall (c '' d) ε) (F x) →* G,
            ψ.comp (FundamentalGroup.map F x) = φ := by
  classical
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  set D : Finset (Fin n) := d.toFinset
  set f : Fin D.card ↪ Fin n := (D.orderEmbOfFin rfl).toEmbedding
  have hf : range f = d := by
    show range (D.orderEmbOfFin rfl) = d
    rw [Finset.range_orderEmbOfFin, Set.coe_toFinset]
  set Ts := T.sublink f
  have hext := exterior_sublink_eq T hS hd f hf
  -- the complement of the dotted components deforms into the hollow ball
  have hmem : ∀ y : S3, y ∈ L.complementOf D → y ∈ (L.sublink f).complement := fun y hy => by
    rw [Knot.Link.mem_complement]
    intro j t
    exact (L.mem_complementOf D y).1 hy (f j) (Set.mem_toFinset.2 (hf ▸ mem_range_self j)) t
  have hmem' : ∀ y : S3, y ∈ (L.sublink f).complement → y ∈ L.complementOf D := fun y hy => by
    rw [Knot.Link.mem_complementOf]
    intro i hi t
    obtain ⟨j, rfl⟩ := hf.symm.subset (Set.mem_toFinset.1 hi)
    exact (Knot.Link.mem_complement _ _).1 hy j t
  let e : L.complementOf D ≃ₜ (L.sublink f).complement :=
    { toFun := fun y => ⟨y, hmem y y.2⟩
      invFun := fun y => ⟨y, hmem' y y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let e' := Homeomorph.setCongr hext
  let k : C({x : S3 | ∀ a ∈ c '' d, ε ≤ ‖secondCoord (x : E4) - a‖}, hollowBall (c '' d) ε) :=
    ⟨fun y => ⟨((y : S3) : E4), (mem_sphere_zero_iff_norm.1 y.1.2).le, y.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let R : C(L.complementOf D, hollowBall (c '' d) ε) :=
    k.comp ((ContinuousMap.mk e' e'.continuous).comp
      (Ts.exteriorRetraction.comp (ContinuousMap.mk e e.continuous)))
  have hR : ∀ y, Function.Bijective (FundamentalGroup.map R y) := fun y => by
    simp only [R, funext (FundamentalGroup.map_comp_apply _ _ _)]
    exact (((bijective_map_sphereToHollowBall hS k (fun _ => rfl) _).comp
      (FundamentalGroup.map_homeomorph_bijective e' _)).comp
        (FundamentalGroup.mulEquivOfHomotopyEquiv Ts.exteriorHomotopyEquiv.symm (e y)).bijective).comp
        (FundamentalGroup.map_homeomorph_bijective e y)
  -- the other components are filled in
  let U : L.complement ≃ₜ L.complementOf Finset.univ :=
    { toFun := fun y => ⟨y, L.complementOf_univ.ge y.2⟩
      invFun := fun y => ⟨y, L.complementOf_univ.le y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let Uc : C(L.complement, L.complementOf Finset.univ) := ⟨U, U.continuous⟩
  let Ui : C(L.complementOf Finset.univ, L.complement) := ⟨U.symm, U.symm.continuous⟩
  let J : C(L.complementOf Finset.univ, L.complementOf D) := L.inclusionOf (Finset.subset_univ D)
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf _)
  have : PathConnectedSpace L.complement :=
    U.symm.surjective.pathConnectedSpace U.symm.continuous
  refine ⟨R.comp (J.comp Uc), fun x hx => ?_, fun x => ?_, fun i hi x g hg => ?_,
    fun G _ x φ hφ => ?_⟩
  · show ((Ts.exteriorRetraction (e (J (U x))) : S3) : E4) = (x : S3)
    refine congrArg Subtype.val (Ts.shrink_of_mem_exterior le_rfl fun h => hx ?_)
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨f j, hj⟩
  · rw [funext (FundamentalGroup.map_comp_apply _ _ x),
      funext (FundamentalGroup.map_comp_apply _ _ x)]
    exact (hR _).surjective.comp ((T.map_inclusionOf_surjective _ _).comp
      (FundamentalGroup.map_homeomorph_bijective U x).surjective)
  · obtain ⟨T₀, -, δ, rfl⟩ := hg
    have hiD : i ∉ D := fun h => hi (Set.mem_toFinset.1 h)
    rw [FundamentalGroup.map_comp_apply]
    refine (congrArg _ ?_).trans (map_one _)
    set h := (J.comp Uc)
    let γ : C(Circle, L.complementOf D) :=
      ⟨fun z => ⟨T₀ i (0, (z : ℂ)), T₀.apply_mem_complementOf hiD _⟩,
        ((T₀.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _⟩
    have hnull : γ.Nullhomotopic :=
      ⟨⟨T₀ i (0, 0), T₀.apply_mem_complementOf hiD _⟩, ⟨{
        toFun := fun p => ⟨T₀ i (0, (1 - ((p.1 : ℝ) : ℂ)) * (p.2 : ℂ)),
          T₀.apply_mem_complementOf hiD _⟩
        continuous_toFun := ((T₀.contMDiff i).continuous.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun z => Subtype.ext (by simp [γ])
        map_one_left := fun z => Subtype.ext (by simp) }⟩⟩
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    refine (congrArg _ ?_).trans (map_one _)
    have hb : h (T₀.basePoint i) = γ 1 :=
      Subtype.ext (by simp [h, J, Uc, U, Knot.Tube.basePoint, γ, Knot.Link.coe_inclusionOf])
    refine (FundamentalGroup.RepresentsLoop.eq_one_iff_nullhomotopic
      (γ := γ) ⟨(Path.refl (γ 1)).cast hb rfl, ?_⟩).2 hnull
    refine FundamentalGroup.fundamentalGroupMulEquivOfPath_cast_refl hb
      ((T₀.torusLoop i 1 0).map h.continuous) (FundamentalGroup.circleLoop γ) fun s =>
        Subtype.ext ?_
    show T₀ i _ = T₀ i (0, ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ))
    rw [Circle.coe_exp]
    simp
  · let φ' : FundamentalGroup (L.complementOf Finset.univ) (U x) →* G :=
      φ.comp (FundamentalGroup.map Ui (U x))
    have hk : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ D →
        FundamentalGroup.KillsLoop φ' (T.meridianOf Finset.univ i) := fun i _ hi =>
      FundamentalGroup.KillsLoop.comp_map Ui (killsLoop_meridian T φ i
        (hφ i fun h => hi (Set.mem_toFinset.2 h)) _ fun z => rfl)
    obtain ⟨ψ₁, hψ₁⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.subset_univ D) φ' hk
    let E := MulEquiv.ofBijective (FundamentalGroup.map R (J (U x))) (hR _)
    refine ⟨ψ₁.comp E.symm.toMonoidHom, MonoidHom.ext fun g => ?_⟩
    show ψ₁ (E.symm (FundamentalGroup.map (R.comp (J.comp Uc)) x g)) = φ g
    rw [FundamentalGroup.map_comp_apply R (J.comp Uc) x g, FundamentalGroup.map_comp_apply J Uc x g]
    refine (congrArg ψ₁ (E.symm_apply_apply _)).trans ((DFunLike.congr_fun hψ₁ _).trans ?_)
    refine congrArg φ ?_
    induction g using Quotient.inductionOn with
    | _ l => rfl

/-- **The parallels of the components with a dot.**  Some twist of the tube on the components with
a dot has parallels there of linking number zero, which are null-homotopic in the hollow ball
under every map of the complement that is the identity on the exterior of the tube. -/
theorem exists_twist_nullhomotopic_parallel (hS : IsDotConfiguration (c '' d) ε)
    (hd : ∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : S3 | ‖secondCoord (x : E4) - c i‖ ≤ ε}) :
    ∃ T' : Knot.Tube L, (∀ i ∉ d, T' i = T i) ∧
      (∀ i ∉ d, T'.corePair i = T.corePair i) ∧
      T'.exterior = T.exterior ∧
      (∀ i, T' i '' (univ ×ˢ closedBall (0 : ℂ) 1) = T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) ∧
      (∀ i ∈ d, (T'.corePair i).sphereLinkingNumber 0 1 = 0) ∧
      ∀ F : C(L.complement, hollowBall (c '' d) ε),
        (∀ x : L.complement, (x : S3) ∈ T.exterior → (F x : E4) = (x : S3)) →
          ∀ i ∈ d, ∀ γ : C(Circle, L.complement),
            (∀ t : ℝ, (γ (Circle.exp t) : S3) = T' i (t, 1)) → (F.comp γ).Nullhomotopic := by
  classical
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  choose a ha using fun i => T.exists_hasFraming i
  set k : Fin n → ℤ := fun i => if i ∈ d then -a i else 0
  set T' := T.twist k
  have hoff : ∀ i ∉ d, T' i = T i := fun i hi => funext fun p => by
    rw [show T' i p = T.twist k i (p.1, p.2) from rfl, Knot.Tube.twist_apply]
    simp [k, hi]
  have h0 : ∀ i ∈ d, T'.HasFraming i 0 := fun i hi => by
    have h := (T.hasFraming_twist_iff k i (a i)).2 (ha i)
    rwa [show a i + k i = 0 by simp [k, hi]] at h
  have himg : ∀ i, T' i '' (univ ×ˢ closedBall (0 : ℂ) 1) = T i '' (univ ×ˢ closedBall (0 : ℂ) 1) :=
    fun i => T.twist_image k i fun w w' h hw => by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rwa [← h]
  refine ⟨T', hoff, fun i hi => Knot.Link.ext fun j t => ?_, T.exterior_twist k, himg,
    fun i hi => ?_, fun F hF i hi γ hγ => ?_⟩
  · show T' i (t, _) = T i (t, _)
    rw [hoff i hi]
  · have h := h0 i hi
    rw [Knot.Tube.HasFraming, zpow_zero] at h
    exact (T'.abelianization_parallel_eq_one_iff i (T'.parallelLoop i) fun _ => rfl).1 h
  obtain ⟨hε, hca⟩ := hS.2.1, hS.2.2.1 _ (mem_image_of_mem c hi)
  obtain ⟨sg, hsg, -⟩ := T'.exists_homeomorph_flatDot hε hca ((himg i).trans (hd i hi)) (h0 i hi)
  let D : closedBall (0 : ℂ) 1 → hollowBall (c '' d) ε := fun z =>
    ⟨overDisc (((sg (z, 1)).1 : ℂ), c i + ε * ((sg (z, 1)).2 : ℂ)),
      norm_overDisc_le_one (mem_closedBall_zero_iff.1 (sg (z, 1)).1.2)
        (norm_add_mul_lt_one hε.le hca (sg (z, 1)).2.norm_coe.le).le,
      fun b hb => by
        show ε ≤ ‖c i + ε * ((sg (z, 1)).2 : ℂ) - b‖
        have hn : ‖(ε : ℂ) * ((sg (z, 1)).2 : ℂ)‖ = ε := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le]
        rcases eq_or_ne (c i) b with rfl | hne
        · rw [add_sub_cancel_left, hn]
        · have := hS.2.2.2 _ (mem_image_of_mem c hi) b hb hne
          have := norm_sub_le_norm_add (c i - b) ((ε : ℂ) * ((sg (z, 1)).2 : ℂ))
          rw [show c i + ε * ((sg (z, 1)).2 : ℂ) - b = c i - b + ε * ((sg (z, 1)).2 : ℂ) by ring]
          linarith⟩
  have hD : Continuous D :=
    (continuous_overDisc.comp ((continuous_subtype_val.comp (continuous_fst.comp
      (sg.continuous.comp (continuous_id.prodMk continuous_const)))).prodMk
      (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp
        (sg.continuous.comp (continuous_id.prodMk continuous_const)))))))).subtype_mk _
  let H : C(I × Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [p.1.2.2])]
      linarith [p.1.2.1])⟩, (by fun_prop : Continuous fun p : I × Circle =>
        ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)).subtype_mk _⟩
  refine ⟨D ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩, ⟨{
    toFun := fun p => D (H p)
    continuous_toFun := hD.comp H.continuous
    map_zero_left := fun u => Subtype.ext ?_
    map_one_left := fun u => ?_ }⟩⟩
  · have hu : Circle.exp (Complex.arg (u : ℂ)) = u := Circle.exp_arg u
    have hval : (γ u : S3) = T' i (Complex.arg (u : ℂ), 1) := by rw [← hγ, hu]
    have hext : (γ u : S3) ∈ T.exterior := by
      rw [← T.exterior_twist k, hval, Knot.Tube.apply_mem_exterior_iff]
      simp
    show _ = (F (γ u) : E4)
    rw [hF _ hext, hval]
    have h := hsg u 1
    rw [Circle.coe_one] at h
    rw [← h]
    have hu0 : H (0, u) = SolidTorusExtension.circleToDisc u := Subtype.ext (by
      simp [H, SolidTorusExtension.circleToDisc])
    rw [hu0]
  · show D (H (1, u)) = D _
    exact congrArg D (Subtype.ext (by simp [H]))

end Kirby

end
