/-
A circle carried over a handle, found off its feet below a circle which is apart from the belt.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.NullLift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.TopHandle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Kernel

/-!
# Circles below circles apart from the belt

A circle of the outgoing surface of a handle of index one which is apart from the belt is the lift
of a circle off the feet; if it is carried from a circle, the lifted circle can be chosen
the same as that one, the choice being needed when both are null-homotopic in different
components.

## Main results

* `BordismPresentation.Surgery.sameCircle_comp_family`: circles moved by a family.
* `BordismPresentation.Surgery.isEmbedding_of_belt`: belts are embedded.
* `BordismPresentation.Surgery.exists_lifted_circle`: the circle off the feet.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}

/-- A circle moved by a family of homeomorphisms from the identity. -/
theorem sameCircle_comp_family {X : Type*} [TopologicalSpace X] {P : I → X ≃ₜ X}
    (hP : Continuous fun p : I × X => P p.1 p.2) (hP0 : P 0 = Homeomorph.refl X) (t : I)
    (γ : C(Circle, X)) : SameCircle γ ((P t : C(X, X)).comp γ) :=
  .inl ⟨{
    toFun := fun p => P (p.1 * t) (γ p.2)
    continuous_toFun := hP.comp (((by fun_prop : Continuous fun p : I × Circle => p.1 * t)).prodMk
      (γ.continuous.comp continuous_snd))
    map_zero_left := fun u => by simp [hP0]
    map_one_left := fun u => by simp }⟩

/-- A circle which is the middle circle of a solid cylinder is embedded. -/
theorem isEmbedding_of_belt (H : IsHandlePieces W d e h) {b : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)) :
    IsEmbedding b :=
  (b.continuous.isClosedEmbedding fun u v huv => Subtype.ext
    (Complex.orthonormalBasisOneI.repr.injective (congrArg Subtype.val (congrArg Prod.snd
      (H.injective (((hb u).symm.trans (congrArg W.outEnd huv)).trans (hb v))))))).isEmbedding

/-- Circles of the incoming surface which are the same in the bordism are in one component
there. -/
theorem mem_connectedComponent_of_sameCircle {X : Type*} [TopologicalSpace X]
    {γ δ : C(Circle, X)} (h : SameCircle γ δ) : δ 1 ∈ connectedComponent (γ 1) := by
  have key : ∀ {δ' : C(Circle, X)}, γ.Homotopic δ' → δ' 1 ∈ connectedComponent (γ 1) :=
    fun {δ'} ⟨G⟩ => (isPreconnected_range (f := fun t : I => G (t, 1))
      (G.continuous.comp (Continuous.prodMk_left 1))).subset_connectedComponent
        ⟨0, G.apply_zero 1⟩ ⟨1, G.apply_one 1⟩
  rcases h with h | h
  · exact key h
  · simpa using key h

/-- **The circle off the feet.**  A circle apart from the belt which is carried from a circle
`a` lies over an embedded circle off the feet which is the same as `a`. -/
theorem exists_lifted_circle (H : IsHandlePieces W d e h) {b : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u))
    {a : C(Circle, L.carrier)} {a' : C(Circle, M.carrier)}
    (hc : SameCircle (W.inEnd.comp a) (W.outEnd.comp a')) (hap : Apart (some a') (some b)) :
    ∃ (a₁ : C(Circle, L.carrier)) (a₂ : C(Circle, M.carrier)), IsEmbedding a₁ ∧
      (∀ u, a₁ u ∉ feet d) ∧ SameCircle a a₁ ∧ (∀ u, W.outEnd (a₂ u) = e (a₁ u, 1)) ∧
        SameCircle a' a₂ := by
  obtain ⟨c, b', hc', hb', hce, hbe', hdisj⟩ := hap a' rfl b rfl
  have hbe := isEmbedding_of_belt H hb
  obtain ⟨K, hK, hK0, -, hKb⟩ := isotopic_of_sameCircle hbe' hbe hb'.symm
  obtain ⟨T, hT, hTe, hTr⟩ := H.exists_topMap
  obtain ⟨τ, hτ, hband, hmid⟩ := H.exists_openTube
  have hτb : τ '' (univ ×ˢ {0}) = range b := by
    refine image_injective.2 (injective_outEnd W) ?_
    rw [hmid]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      refine ⟨_, ⟨⟨Complex.orthonormalBasisOneI.repr.symm z, mem_sphere_zero_iff_norm.2
        ((LinearIsometryEquiv.norm_map _ _).trans hz)⟩, rfl⟩, (hb _).trans ?_⟩
      refine congrArg h (Prod.ext (Subtype.ext ht.symm) (Subtype.ext ?_))
      exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨_, ⟨rfl, (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u)⟩, (hb u).symm⟩
  -- the circle pushed off the band
  obtain ⟨P, hP, hP0, -, hPd⟩ := exists_family_off_band hτ
    ((isCompact_range c.continuous).image (K 1).continuous) (by
      rw [hτb, ← hKb]
      exact (disjoint_image_iff (K 1).injective).2 hdisj)
  have hoff : ∀ u, P 1 (K 1 (c u)) ∈ range T := fun u => by
    rw [hTr, mem_compl_iff, ← hband]
    exact fun hm => disjoint_left.1 hPd ⟨_, ⟨_, mem_range_self u, rfl⟩, rfl⟩ hm
  choose x hx using hoff
  have hxc : Continuous x := hT.isInducing.continuous_iff.2
    (((P 1).continuous.comp ((K 1).continuous.comp c.continuous)).congr fun u => (hx u).symm)
  let a₁ : C(Circle, L.carrier) := ⟨fun u => x u, continuous_subtype_val.comp hxc⟩
  let a₂ : C(Circle, M.carrier) := ⟨fun u => T (x u), hT.continuous.comp hxc⟩
  have ha₁ : IsEmbedding a₁ := (a₁.continuous.isClosedEmbedding fun u v huv => hce.injective
    ((K 1).injective ((P 1).injective (((hx u).symm.trans
      (congrArg T (Subtype.ext huv))).trans (hx v))))).isEmbedding
  have ha₂ : SameCircle a' a₂ := by
    refine hc'.trans ((sameCircle_comp_family hK hK0 1 c).trans ?_)
    convert sameCircle_comp_family hP hP0 1 _ using 1
    exact ContinuousMap.ext hx
  have hlift : ∀ {γ : C(Circle, L.carrier)} {γ' : C(Circle, M.carrier)},
      (∀ u, W.outEnd (γ' u) = e (γ u, 1)) → SameCircle (W.inEnd.comp γ) (W.outEnd.comp γ') :=
    fun {γ γ'} hγ => .inl ⟨{
      toFun := fun p => e (γ p.2, p.1)
      continuous_toFun := H.cylinder.continuous.comp
        ((γ.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun u => H.cylinder.apply_zero _
      map_one_left := fun u => (hγ u).symm }⟩
  have hinW : SameCircle (W.inEnd.comp a) (W.inEnd.comp a₁) :=
    (hc.trans (ha₂.map W.outEnd)).trans (hlift fun u => hTe (x u)).symm
  rcases (IsAscending.of_isOneHandle H.isOneHandle).sameCircle_or_nullhomotopic hinW with
    h' | ⟨han, ha₁n⟩
  · exact ⟨a₁, a₂, ha₁, fun u => (x u).2, h', fun u => hTe (x u), ha₂⟩
  by_cases hcomp : a₁ 1 ∈ connectedComponent (a 1)
  · exact ⟨a₁, a₂, ha₁, fun u => (x u).2, sameCircle_of_nullhomotopic han ha₁n hcomp,
      fun u => hTe (x u), ha₂⟩
  -- null circles in two components, each with a foot
  have hcomp' : a 1 ∉ connectedComponent (a₁ 1) := fun hm =>
    hcomp (connectedComponent_eq hm ▸ mem_connectedComponent)
  obtain ⟨i, hi⟩ := H.connectedComponent_inEnd (mem_connectedComponent_of_sameCircle hinW) hcomp
  obtain ⟨j, hj⟩ :=
    H.connectedComponent_inEnd (mem_connectedComponent_of_sameCircle hinW.symm) hcomp'
  obtain rfl : i = !j := by
    cases i <;> cases j <;> first
      | rfl
      | exact absurd (connectedComponent_eq hi ▸ connectedComponent_eq hj ▸
          mem_connectedComponent : a₁ 1 ∈ connectedComponent (a 1)) hcomp
  have hdc : ∀ i, Continuous (d i) := fun i =>
    (H.disc.isLocalDiffeomorph i).contMDiff.continuous
  have hrc : Continuous fun u : Circle => (discBoundary u : EuclideanSpace ℝ (Fin 2)) :=
    Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val
  have hrn : ∀ u, ‖(discBoundary u : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun u =>
    (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u)
  -- the circles which miss the closed feet around a foot
  have hfar : ∀ i v, 1 < ‖v‖ → d i v ∉ feet d := fun i v hv hm => by
    obtain ⟨i', w, hw, he⟩ := mem_iUnion.1 hm
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (@H.disc.injective (i', w) (i, v) he)
    linarith [mem_closedBall_zero_iff.1 hw]
  have hcirc : ∀ i {r : ℝ}, 1 < r →
      ∃ γ : C(Circle, L.carrier), ∃ γ' : C(Circle, M.carrier),
        (∀ u, γ u = d i (r • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ u, W.outEnd (γ' u) = e (γ u, 1)) ∧ SameCircle γ' b := by
    intro i r hr
    have hm : ∀ u, d i (r • (discBoundary u : EuclideanSpace ℝ (Fin 2))) ∉ feet d := fun u =>
      hfar i _ (by rw [norm_smul, hrn, mul_one, Real.norm_of_nonneg (by linarith)]; exact hr)
    refine ⟨⟨_, (hdc i).comp (hrc.const_smul r)⟩, ⟨fun u => T ⟨_, hm u⟩, hT.continuous.comp
      (((hdc i).comp (hrc.const_smul r)).subtype_mk _)⟩, fun u => rfl, fun u => hTe _,
      H.sameCircle_of_radius hb i hr.le fun u => hTe _⟩
  rcases H.nullhomotopic_or_sameCircle (c := a₂) ha₁ ha₁n (fun u => (x u).2) hj
      (fun hm => hcomp (connectedComponent_eq hi ▸ connectedComponent_eq hm ▸
        mem_connectedComponent)) hb (fun u => hTe (x u)) with hn | hb₂
  · -- a small circle beside the foot in the component of `a`
    let v₀ : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • (discBoundary 1 : EuclideanSpace ℝ (Fin 2))
    let w : I × Circle → EuclideanSpace ℝ (Fin 2) := fun p =>
      v₀ + ((1 - (p.1 : ℝ)) / 2) • (discBoundary p.2 : EuclideanSpace ℝ (Fin 2))
    have hwc : Continuous w := continuous_const.add
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2).smul
        (hrc.comp continuous_snd))
    have hwo : ∀ p, d (!j) (w p) ∉ feet d := fun p => hfar _ _ (by
      have h1 : ‖v₀‖ = 3 := by simp [v₀, norm_smul, hrn]
      have h2 : ‖((1 - (p.1 : ℝ)) / 2) • (discBoundary p.2 : EuclideanSpace ℝ (Fin 2))‖ ≤
          1 / 2 := by
        rw [norm_smul, hrn, mul_one, Real.norm_of_nonneg (by linarith [p.1.2.2])]
        linarith [p.1.2.1]
      have h3 := norm_sub_le (w p)
        (((1 - (p.1 : ℝ)) / 2) • (discBoundary p.2 : EuclideanSpace ℝ (Fin 2)))
      simp only [w, add_sub_cancel_right] at h3 ⊢
      linarith)
    let γ : C(Circle, L.carrier) :=
      ⟨fun u => d (!j) (w (0, u)), (hdc _).comp (hwc.comp (Continuous.prodMk_right 0))⟩
    let γ' : C(Circle, M.carrier) := ⟨fun u => T ⟨_, hwo (0, u)⟩, hT.continuous.comp
      (((hdc _).comp (hwc.comp (Continuous.prodMk_right 0))).subtype_mk _)⟩
    have hγn : γ.Nullhomotopic := ⟨d (!j) v₀, ⟨{
      toFun := fun p => d (!j) (w p)
      continuous_toFun := (hdc _).comp hwc
      map_zero_left := fun u => rfl
      map_one_left := fun u => by simp [w] }⟩⟩
    have hγn' : γ'.Nullhomotopic := ⟨T ⟨_, hwo (1, 1)⟩, ⟨{
      toFun := fun p => T ⟨_, hwo p⟩
      continuous_toFun := hT.continuous.comp (((hdc _).comp hwc).subtype_mk _)
      map_zero_left := fun u => rfl
      map_one_left := fun u => congrArg T (Subtype.ext (by simp [w])) }⟩⟩
    refine ⟨γ, γ', (γ.continuous.isClosedEmbedding fun u v huv => ?_).isEmbedding,
      fun u => hwo _, sameCircle_of_nullhomotopic han hγn ?_, fun u => hTe _,
      ha₂.trans (sameCircle_of_nullhomotopic hn hγn' ?_)⟩
    · have h1 : w (0, u) = w (0, v) :=
        (Prod.ext_iff.1 (@H.disc.injective (!j, _) (!j, _) huv)).2
      simp only [w, add_right_inj, Icc.coe_zero, sub_zero] at h1
      exact Subtype.ext (Complex.orthonormalBasisOneI.repr.injective
        (smul_right_injective _ (by norm_num) h1))
    · exact connectedComponent_eq hi ▸ (isPreconnected_range (hdc (!j))).subset_connectedComponent
        (mem_range_self 0) (mem_range_self _)
    · -- both lie in the component of the belt
      obtain ⟨γ₂, γ₂', hγ₂, hγ₂', hb₂⟩ := hcirc j one_lt_two
      obtain ⟨γ₃, γ₃', hγ₃, hγ₃', hb₃⟩ := hcirc (!j) (show (1 : ℝ) < 3 + 1 / 2 by norm_num)
      have e₃ : γ' 1 = γ₃' 1 := injective_outEnd W <| by
        rw [hγ₃', hγ₃, show W.outEnd (γ' 1) = _ from hTe _]
        simp [w, v₀, add_smul]
      have e₂ : γ₂' 1 ∈ connectedComponent (a₂ 1) := by
        obtain ⟨-, hpre⟩ := isPreconnected_component_diff_discs (Finset.univ : Finset Bool)
          H.disc.isLocalDiffeomorph
          (fun i v v' he => (Prod.ext_iff.1 (@H.disc.injective (i, v) (i, v') he)).2)
          (fun i i' hne => disjoint_left.2 fun _ ⟨v, hv⟩ ⟨v', hv'⟩ => hne
            (Prod.ext_iff.1 (@H.disc.injective (i, v) (i', v') (hv.trans hv'.symm))).1) (a₁ 1)
        rw [show (⋃ i ∈ (Finset.univ : Finset Bool), d i '' closedBall 0 1) = feet d by
          simp [feet]] at hpre
        have himg : IsPreconnected (T '' (Subtype.val ⁻¹' connectedComponent (a₁ 1))) := by
          refine IsPreconnected.image ?_ T hT.continuous.continuousOn
          rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
            inter_comm, ← sdiff_eq]
          exact hpre
        obtain ⟨y, hy⟩ : ∃ y, T y = γ₂' 1 := ⟨⟨γ₂ 1, hγ₂ 1 ▸ hfar j _ (by
          rw [norm_smul, hrn, mul_one]; norm_num)⟩,
            injective_outEnd W ((hTe _).trans (hγ₂' 1).symm)⟩
        refine himg.subset_connectedComponent ⟨x 1, mem_connectedComponent, rfl⟩ ⟨y, ?_, hy⟩
        have hy' : (y : L.carrier) = γ₂ 1 := congrArg Prod.fst (H.cylinder.injective
          ((hTe y).symm.trans ((congrArg W.outEnd hy).trans (hγ₂' 1))))
        show (y : L.carrier) ∈ connectedComponent (a₁ 1)
        rw [hy', hγ₂, connectedComponent_eq hj]
        exact (isPreconnected_range (hdc j)).subset_connectedComponent (mem_range_self 0)
          (mem_range_self _)
      rw [e₃]
      rw [connectedComponent_eq e₂]
      exact mem_connectedComponent_of_sameCircle (hb₂.trans hb₃.symm)
  · -- a circle around the foot in the component of `a`
    obtain ⟨γ, γ', hγ, hγ', hγb⟩ := hcirc (!j) one_lt_two
    refine ⟨γ, γ', (γ.continuous.isClosedEmbedding fun u v huv => ?_).isEmbedding, fun u => ?_,
      sameCircle_of_nullhomotopic han ⟨d (!j) 0, ⟨{
        toFun := fun p => d (!j) (((1 - (p.1 : ℝ)) * 2) •
          (discBoundary p.2 : EuclideanSpace ℝ (Fin 2)))
        continuous_toFun := (hdc _).comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            continuous_const).smul (hrc.comp continuous_snd))
        map_zero_left := fun u => by simp [hγ]
        map_one_left := fun u => by simp }⟩⟩ ?_, hγ', (ha₂.trans hb₂).trans hγb.symm⟩
    · rw [hγ, hγ] at huv
      exact Subtype.ext (Complex.orthonormalBasisOneI.repr.injective (smul_right_injective _
        (two_ne_zero' ℝ) (Prod.ext_iff.1 (@H.disc.injective (!j, _) (!j, _) huv)).2))
    · rw [hγ]
      exact hfar _ _ (by rw [norm_smul, hrn, mul_one]; norm_num)
    · rw [hγ]
      exact connectedComponent_eq hi ▸ (isPreconnected_range (hdc (!j))).subset_connectedComponent
        (mem_range_self 0) (mem_range_self _)

end BordismPresentation.Surgery
