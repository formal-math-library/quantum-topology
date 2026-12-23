/-
Maps to the circle on the cut pieces of two matched levels.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Band
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.TietzeExtension

/-!
# Maps to the circle after a cut

A map of a cut piece to the circle extends over the band: its restrictions to the two sides differ
by an exponential, as they are homotopic across the chart of an end.  A map of the other level with
the same values on the frontier becomes, after multiplying by an exponential that is one on the
frontier, a map with the same values on the two sides.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertBand.exists_circle_extension`: a map extends over the band.
* `LowDimensionalTopology.Tower.IsSeifertBand.exists_circle_correction`: a map with given values on the sides.
* `LowDimensionalTopology.Tower.exists_circle_seifertCut`: maps to the circle correspond on the cut pieces.

This file contains auxiliary lemmas only.
-/

open Set Real
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A circle valued map on a product with the interval lifts from a lift of its start. -/
theorem exists_exp_lift_unitInterval {Y : Type*} [TopologicalSpace Y] (f : C(Y × I, Circle))
    (a : C(Y, ℝ)) (ha : ∀ y, f (y, 0) = Circle.exp (a y)) :
    ∃ A : C(Y × I, ℝ), (∀ p, Circle.exp (A p) = f p) ∧ ∀ y, A (y, 0) = a y := by
  let H : C(I × Y, Circle) := f.comp ⟨Prod.swap, continuous_swap⟩
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy H a ha).comp ⟨Prod.swap, continuous_swap⟩,
    fun p => ?_, fun y => Circle.isCoveringMap_exp.liftHomotopy_zero H a ha y⟩
  exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H a ha) p.swap

/-- A function on the points of the source gives one on a compact injective image. -/
theorem exists_continuousOn_image {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] [TopologicalSpace Y] [Nonempty A] {s : Set A} (hs : IsCompact s) {f : A → B}
    (hf : ContinuousOn f s) (hi : InjOn f s) {φ : A → Y} (hφ : ContinuousOn φ s) :
    ∃ ψ : B → Y, ContinuousOn ψ (f '' s) ∧ ∀ a ∈ s, ψ (f a) = φ a :=
  ⟨φ ∘ Function.invFunOn f s, continuousOn_image_of_comp hs hf
    (hφ.congr fun _ ha => congrArg φ (hi.leftInvOn_invFunOn ha)),
    fun _ ha => congrArg φ (hi.leftInvOn_invFunOn ha)⟩

/-- Points of a box with height in the interval. -/
theorem mem_seifertBandBox {r : ℝ} {z : Circle} {u : ℝ} {s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (-r) r) : (z, u, s) ∈ seifertBandBox r :=
  ⟨mem_univ z, hu, hs⟩

/-- The two sides of the unit box lie in it. -/
theorem side_mem_seifertBandBox {r : ℝ} (hr : 1 ≤ r) (z : Circle) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s = -1 ∨ s = 1) : (z, u, s) ∈ seifertBandBox r :=
  mem_seifertBandBox hu (by rcases hs with rfl | rfl <;> constructor <;> linarith)

namespace IsSeifertBand

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The sides lie in the cut piece. -/
theorem side_mem_seifertCut (hb : IsSeifertBand X h β) (z : Circle) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s = -1 ∨ s = 1) : β (z, u, s) ∈ seifertCut X β :=
  (hb.inter_seifertCut.symm.subset
    ⟨(z, u, s), ⟨mem_univ z, hu, hs⟩, rfl⟩).1

/-- **A map of the cut piece to the circle extends over the band.** -/
theorem exists_circle_extension (hb : IsSeifertBand X h β) (hX : IsCompact X)
    (F : C(seifertCut X β, Circle)) :
    ∃ G : C(X, Circle), ∀ (x : seifertCut X β) (y : X), (y : EuclideanSpace ℝ (Fin 3)) = x →
      G y = F x := by
  classical
  -- the values of the map, on space
  set f : EuclideanSpace ℝ (Fin 3) → Circle :=
    fun x => if hx : x ∈ seifertCut X β then F ⟨x, hx⟩ else 1 with hf
  have hfc : ContinuousOn f (seifertCut X β) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun x => by simp [hf, x.2]
  have hfF : ∀ x : seifertCut X β, f x = F x := fun x => dif_pos x.2
  obtain ⟨τ, hτc, -, hτ, harc⟩ := hb.exists_arc hX (e := 0) (.inl rfl)
  -- the quotient of the sides at the end is an exponential
  let θ : I → ℝ := fun t => 5 * π / 3 - t * (4 * π / 3)
  have hθ : ∀ t : I, θ t ∈ Icc (π / 3) (5 * (π / 3)) := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> simp only [θ] <;> nlinarith [pi_pos]
  have hend : ∀ z, τ (z, Circle.exp (θ 1)) = β (z, 0, 1) ∧
      τ (z, Circle.exp (θ 0)) = β (z, 0, -1) := fun z => by
    constructor
    · rw [← hτ z 1 (by norm_num)]
      congr 3
      show 5 * π / 3 - (1 : ℝ) * (4 * π / 3) = _
      ring
    · rw [← hτ z (-1) (by norm_num), show θ 0 = (-1 : ℝ) * (π / 3) + 2 * π by simp [θ]; ring,
        Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hkc : Continuous fun p : Circle × I =>
      f (τ (p.1, Circle.exp (θ p.2))) / f (β (p.1, 0, -1)) := by
    refine Continuous.div' (hfc.comp_continuous (by fun_prop) fun p => (harc _ _ (hθ _)).2) ?_
    exact hfc.comp_continuous ((hb.continuousOn.comp_continuous
      (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), (-1 : ℝ))))) fun z =>
        mem_seifertBandBox (by norm_num) (by norm_num)).comp continuous_fst) fun p =>
      hb.side_mem_seifertCut _ (by norm_num) (.inl rfl)
  obtain ⟨a₀, ha₀, -⟩ := exists_exp_lift_unitInterval ⟨_, hkc⟩ (.const Circle 0)
    fun z => by simp [(hend z).2]
  -- and so is the quotient of the sides
  have hside : ∀ s : ℝ, (s = -1 ∨ s = 1) →
      Continuous fun p : Circle × I => f (β (p.1, (p.2 : ℝ), s)) := fun s hs =>
    hfc.comp_continuous (hb.continuousOn.comp_continuous (by fun_prop) fun p =>
      side_mem_seifertBandBox one_le_two _ p.2.2 hs) fun p =>
        hb.side_mem_seifertCut _ p.2.2 hs
  obtain ⟨a, ha, -⟩ := exists_exp_lift_unitInterval
    ⟨_, (hside 1 (.inr rfl)).div' (hside (-1) (.inl rfl))⟩
    ⟨fun z => a₀ (z, 1), by fun_prop⟩ fun z => by
      show f (β (z, ((0 : I) : ℝ), 1)) / f (β (z, ((0 : I) : ℝ), -1)) = Circle.exp (a₀ (z, 1))
      rw [ha₀]
      simp [(hend z).1]
  -- the map on the band
  let φ : Circle × ℝ × ℝ → Circle := fun p => f (β (p.1, (projIcc 0 1 zero_le_one p.2.1 : ℝ), -1)) *
    Circle.exp ((p.2.2 + 1) / 2 * a (p.1, projIcc 0 1 zero_le_one p.2.1))
  have hpr : Continuous fun p : Circle × ℝ × ℝ =>
      ((p.1, projIcc 0 1 zero_le_one p.2.1) : Circle × I) := by fun_prop
  have hφ : Continuous φ := ((hside (-1) (.inl rfl)).comp hpr).mul (by fun_prop)
  obtain ⟨ψ, hψc, hψ⟩ := exists_continuousOn_image (isCompact_seifertBandBox 1)
    (hb.continuousOn.mono (seifertBandBox_mono one_le_two))
    (hb.injOn.mono (seifertBandBox_mono one_le_two)) hφ.continuousOn
  let G : EuclideanSpace ℝ (Fin 3) → Circle := fun x => if x ∈ seifertCut X β then f x else ψ x
  have hGcut : EqOn G f (seifertCut X β) := fun x hx => if_pos hx
  have hGband : EqOn G ψ (β '' seifertBandBox 1) := fun x hx => by
    by_cases hxc : x ∈ seifertCut X β
    swap
    · exact if_neg hxc
    obtain ⟨⟨z, u, s⟩, ⟨-, hu, hs⟩, rfl⟩ := hb.inter_seifertCut.subset ⟨hxc, hx⟩
    rw [hGcut hxc, hψ _ (side_mem_seifertBandBox le_rfl z hu hs)]
    simp only [φ, projIcc_of_mem _ hu]
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · norm_num
    · norm_num
      rw [ha (z, ⟨u, hu⟩)]
      simp
  have hGc : ContinuousOn G X := by
    rw [← hb.union_seifertCut]
    exact (hfc.congr hGcut).union_of_isClosed (hψc.congr hGband)
      (hb.isCompact_seifertCut hX).isClosed
      ((isCompact_seifertBandBox 1).image_of_continuousOn
        (hb.continuousOn.mono (seifertBandBox_mono one_le_two))).isClosed
  refine ⟨⟨X.domRestrict G, hGc.domRestrict⟩, fun x y hxy => ?_⟩
  show G y = F x
  rw [hxy, hGcut x.2, hfF]

/-- **A map of the level with given values on the sides**, when these agree with it on the ends:
it is changed by an exponential that is one on the old frontier. -/
theorem exists_circle_correction (hb : IsSeifertBand X h β) (hX : IsCompact X) (F : C(X, Circle))
    {φ : Circle × ℝ × ℝ → Circle} (hφ : ContinuousOn φ (seifertBandBox 1))
    (hends : ∀ p ∈ seifertBandBox 1, (p.2.1 = 0 ∨ p.2.1 = 1) →
      ∀ y : X, (y : EuclideanSpace ℝ (Fin 3)) = β p → F y = φ p) :
    ∃ G : C(seifertCut X β, Circle),
      (∀ (x : seifertCut X β) (y : X), (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
        (y : EuclideanSpace ℝ (Fin 3)) = x → G x = F y) ∧
      ∀ p ∈ seifertBandBox 1, (p.2.2 = -1 ∨ p.2.2 = 1) →
        ∀ x : seifertCut X β, (x : EuclideanSpace ℝ (Fin 3)) = β p → G x = φ p := by
  classical
  have : PreconnectedSpace Circle :=
    ⟨Circle.exp_surjective.range_eq ▸ isPreconnected_range Circle.exp.continuous⟩
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hfr : frontier X ⊆ X := hX.isClosed.frontier_subset
  have hβ : ∀ p : Circle × I × Icc (-1 : ℝ) 1,
      (p.1, (p.2.1 : ℝ), (p.2.2 : ℝ)) ∈ seifertBandBox 1 := fun p =>
    mem_seifertBandBox p.2.1.2 p.2.2.2
  have hpar : Continuous fun p : (Circle × Icc (-1 : ℝ) 1) × I =>
      ((p.1.1, (p.2 : ℝ), (p.1.2 : ℝ)) : Circle × ℝ × ℝ) := by fun_prop
  have hq : Continuous fun p : (Circle × Icc (-1 : ℝ) 1) × I =>
      φ (p.1.1, (p.2 : ℝ), (p.1.2 : ℝ)) /
        F ⟨β (p.1.1, (p.2 : ℝ), (p.1.2 : ℝ)),
          hb.mapsTo (seifertBandBox_mono one_le_two (hβ (p.1.1, p.2, p.1.2)))⟩ :=
    (hφ.comp_continuous hpar fun p => hβ (p.1.1, p.2, p.1.2)).div'
      (F.continuous.comp ((hb.continuousOn.comp_continuous hpar fun p =>
        seifertBandBox_mono one_le_two (hβ (p.1.1, p.2, p.1.2))).subtype_mk _))
  obtain ⟨δ, hδ, hδ0⟩ := exists_exp_lift_unitInterval ⟨_, hq⟩ (.const _ 0) fun y => by
    show φ _ / F _ = _
    rw [← hends _ (hβ (y.1, 0, y.2)) (.inl rfl)
      ⟨_, hb.mapsTo (seifertBandBox_mono one_le_two (hβ (y.1, 0, y.2)))⟩ rfl]
    simp
  have hone : ∀ y, Circle.exp (δ (y, 1)) = 1 := fun y => by
    rw [hδ]
    show φ _ / F _ = _
    rw [← hends _ (hβ (y.1, 1, y.2)) (.inr rfl)
      ⟨_, hb.mapsTo (seifertBandBox_mono one_le_two (hβ (y.1, 1, y.2)))⟩ rfl, div_self']
  set y₀ : Circle × Icc (-1 : ℝ) 1 := (1, ⟨0, by norm_num⟩)
  set c := δ (y₀, 1)
  have hδ1 : ∀ y, δ (y, 1) = c := fun y =>
    Circle.isCoveringMap_exp.const_of_comp (g := fun y => δ (y, 1)) (by fun_prop)
      (fun y y' => (hone y).trans (hone y').symm) y y₀
  -- a part of the old frontier around the far end
  obtain ⟨P, hP, hfar, hnear⟩ : ∃ P : Set (EuclideanSpace ℝ (Fin 3)),
      (IsClosed P ∧ IsClosed (frontier X \ P)) ∧
      connectedComponentIn (frontier X) (β (1, 1, 0)) ⊆ P ∧
      Disjoint (connectedComponentIn (frontier X) (β (1, 0, 0))) P := by
    have : CompactSpace (frontier X) :=
      isCompact_iff_compactSpace.1 (hX.of_isClosed_subset isClosed_frontier hfr)
    have hm : ∀ e : ℝ, e = 0 ∨ e = 1 → β (1, e, 0) ∈ frontier X := fun e he =>
      (hb.mem_frontier_iff _ (mem_seifertBandBox (by rcases he with rfl | rfl <;> norm_num)
        (by norm_num))).2 he
    set a : frontier X := ⟨β (1, 1, 0), hm 1 (.inr rfl)⟩
    set b : frontier X := ⟨β (1, 0, 0), hm 0 (.inl rfl)⟩
    have hcomp : ∀ e : frontier X, connectedComponentIn (frontier X) (e : EuclideanSpace ℝ (Fin 3))
        = Subtype.val '' connectedComponent e := fun e => by
      rw [connectedComponentIn_eq_image e.2]
    have hab : b ∉ connectedComponent a := fun hmem => hb.components_ne (by
      rw [hcomp b, hcomp a, connectedComponent_eq hmem])
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter, not_forall] at hab
    obtain ⟨⟨C, hC, haC⟩, hbC⟩ := hab
    refine ⟨Subtype.val '' C, ⟨(hC.1.isCompact.image continuous_subtype_val).isClosed, ?_⟩,
      ?_, ?_⟩
    · rw [show frontier X \ Subtype.val '' C = Subtype.val '' Cᶜ by
        rw [compl_eq_univ_sdiff, image_sdiff Subtype.val_injective, image_univ,
          Subtype.range_coe_subtype]
        rfl]
      exact (hC.2.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
    · rw [hcomp a]
      exact image_mono (hC.connectedComponent_subset haC)
    · rw [hcomp b]
      exact (disjoint_left.2 fun y hy hyC => hbC (hC.connectedComponent_subset hyC
        (connectedComponent_eq hy ▸ mem_connectedComponent))).image
          (Subtype.val_injective.injOn) (subset_univ _) (subset_univ _)
  -- the exponent
  have hsideC : IsCompact (univ ×ˢ Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ) : Set (Circle × ℝ × ℝ)) :=
    isCompact_univ.prod (isCompact_Icc.prod (toFinite _).isCompact)
  have hsub : (univ ×ˢ Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ) : Set (Circle × ℝ × ℝ)) ⊆
      seifertBandBox 1 := fun p hp => side_mem_seifertBandBox le_rfl p.1 hp.2.1 hp.2.2
  obtain ⟨e, hec, he⟩ := exists_continuousOn_image hsideC
    ((hb.continuousOn.mono (seifertBandBox_mono one_le_two)).mono hsub)
    ((hb.injOn.mono (seifertBandBox_mono one_le_two)).mono hsub)
    (φ := fun p => δ ((p.1, projIcc (-1) 1 (by norm_num) p.2.2),
      projIcc 0 1 zero_le_one p.2.1)) (by fun_prop)
  set S := β '' (univ ×ˢ Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ))
  let κ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => if x ∈ P then c else 0
  let ε : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => if x ∈ S then e x else κ x
  have hold : EqOn ε κ (frontier X) := fun x hx => by
    by_cases hxS : x ∈ S
    swap
    · exact if_neg hxS
    obtain ⟨⟨z, u, s⟩, hp, rfl⟩ := hxS
    obtain ⟨-, hu, hs⟩ := hp
    rw [show ε (β (z, u, s)) = e (β (z, u, s)) from
      if_pos ⟨_, ⟨mem_univ z, hu, hs⟩, rfl⟩, he _ ⟨mem_univ z, hu, hs⟩]
    have hp1 := side_mem_seifertBandBox (r := 1) le_rfl z hu hs
    have hs1 : s ∈ Icc (-1 : ℝ) 1 := hp1.2.2
    have hs2 : s ∈ Icc (-2 : ℝ) 2 := (seifertBandBox_mono one_le_two hp1).2.2
    simp only [projIcc_of_mem _ hu, projIcc_of_mem _ hs1]
    rcases (hb.mem_frontier_iff _ (seifertBandBox_mono one_le_two hp1)).1 hx with h0 | h0 <;>
      simp only at h0 <;> subst h0
    · obtain ⟨τ, -, -, hτr, hτ⟩ := hb.exists_chart 0 (.inl rfl)
      have hnP : β (z, 0, s) ∉ P := disjoint_left.1 hnear (hτr ▸ hτ z s hs2 ▸ mem_range_self _)
      rw [show κ (β (z, 0, s)) = 0 from if_neg hnP]
      exact hδ0 (z, ⟨s, hs1⟩)
    · obtain ⟨τ, -, -, hτr, hτ⟩ := hb.exists_chart 1 (.inr rfl)
      have hyP : β (z, 1, s) ∈ P := hfar (hτr ▸ hτ z s hs2 ▸ mem_range_self _)
      rw [show κ (β (z, 1, s)) = c from if_pos hyP]
      exact hδ1 (z, ⟨s, hs1⟩)
  have hεc : ContinuousOn ε (((P ∩ frontier X) ∪ (frontier X \ P)) ∪ S) := by
    refine (ContinuousOn.union_of_isClosed ((continuousOn_const (c := c)).congr fun x hx => ?_)
      ((continuousOn_const (c := (0 : ℝ))).congr fun x hx => ?_) (hP.1.inter isClosed_frontier)
      hP.2).union_of_isClosed (hec.congr fun x hx => if_pos hx)
      ((hP.1.inter isClosed_frontier).union hP.2)
      (hsideC.image_of_continuousOn (hb.continuousOn.mono
        (hsub.trans (seifertBandBox_mono one_le_two)))).isClosed
    · rw [hold hx.2]; exact if_pos hx.1
    · rw [hold hx.1]; exact if_neg hx.2
  have hK : IsClosed (((P ∩ frontier X) ∪ (frontier X \ P)) ∪ S) :=
    ((hP.1.inter isClosed_frontier).union hP.2).union (hsideC.image_of_continuousOn
      (hb.continuousOn.mono (hsub.trans (seifertBandBox_mono one_le_two)))).isClosed
  obtain ⟨E, hE⟩ := ContinuousMap.exists_restrict_eq hK ⟨_, hεc.domRestrict⟩
  have hE' : EqOn E ε (((P ∩ frontier X) ∪ (frontier X \ P)) ∪ S) := fun x hx =>
    DFunLike.congr_fun hE ⟨x, hx⟩
  refine ⟨⟨fun x => F ⟨x, x.2.1⟩ * Circle.exp (E x), by fun_prop⟩, fun x y hx hy => ?_,
    fun p hp hs x hxp => ?_⟩
  · show F _ * Circle.exp (E x) = _
    have hk : Circle.exp (κ x) = 1 := by
      simp only [κ]
      split_ifs
      exacts [hone y₀, Circle.exp_zero]
    rw [hE' (.inl (by by_cases hP' : (x : EuclideanSpace ℝ (Fin 3)) ∈ P
                      exacts [.inl ⟨hP', hx⟩, .inr ⟨hx, hP'⟩])), hold hx, hk, mul_one]
    exact congrArg F (Subtype.ext hy.symm)
  · show F _ * Circle.exp (E x) = _
    have hmem : p ∈ (univ ×ˢ Icc (0 : ℝ) 1 ×ˢ ({-1, 1} : Set ℝ) : Set (Circle × ℝ × ℝ)) :=
      ⟨mem_univ _, hp.2.1, hs⟩
    have hxS : (x : EuclideanSpace ℝ (Fin 3)) ∈ S := hxp ▸ mem_image_of_mem β hmem
    rw [hE' (.inr hxS), show ε x = _ from (if_pos hxS).trans ((congrArg e hxp).trans (he p hmem))]
    simp only [projIcc_of_mem _ hp.2.1, projIcc_of_mem _ hp.2.2]
    rw [hδ]
    show _ * (φ p / F _) = φ p
    rw [show (⟨x, x.2.1⟩ : X) = ⟨β p, hb.mapsTo (seifertBandBox_mono one_le_two hp)⟩ from
      Subtype.ext hxp]
    exact mul_div_cancel _ _

end IsSeifertBand

variable {t t' : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {h' : ∀ x : X', FundamentalGroup X' x}
  {β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {g g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Maps to the circle that correspond on related frontier points do so after two cuts whose ends
and sides are related. -/
theorem exists_circle_cut (hX : IsCompact X) (hX' : IsCompact X') (hb : IsSeifertBand X h β)
    (hb' : IsSeifertBand X' h' β')
    (R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Prop)
    (hpull : ∀ F' : C(X', Circle), ∃ F : C(X, Circle), ∀ (x : X) (x' : X'),
      (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
      (x' : EuclideanSpace ℝ (Fin 3)) ∈ frontier X' → R x x' → F x = F' x')
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → R (β p) (β' p))
    (F' : C(seifertCut X' β', Circle)) :
    ∃ F : C(seifertCut X β, Circle),
      (∀ (x : seifertCut X β) (x' : seifertCut X' β'),
        (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
        (x' : EuclideanSpace ℝ (Fin 3)) ∈ frontier X' → R x x' → F x = F' x') ∧
      ∀ p ∈ seifertBandBox 1, (p.2.2 = -1 ∨ p.2.2 = 1) →
        ∀ (x : seifertCut X β) (x' : seifertCut X' β'), (x : EuclideanSpace ℝ (Fin 3)) = β p →
          (x' : EuclideanSpace ℝ (Fin 3)) = β' p → F x = F' x' := by
  classical
  obtain ⟨G', hG'⟩ := hb'.exists_circle_extension hX' F'
  obtain ⟨F₀, hF₀⟩ := hpull G'
  set φ : Circle × ℝ × ℝ → Circle := fun p => if hp : β' p ∈ X' then G' ⟨β' p, hp⟩ else 1 with hφ
  have hφG : ∀ p (hp : β' p ∈ X'), φ p = G' ⟨β' p, hp⟩ := fun p hp => dif_pos hp
  have hmem : ∀ p ∈ seifertBandBox 1, β' p ∈ X' := fun p hp =>
    hb'.mapsTo (seifertBandBox_mono one_le_two hp)
  have hφc : ContinuousOn φ (seifertBandBox 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (G'.continuous.comp ((continuousOn_iff_continuous_domRestrict.1
      (hb'.continuousOn.mono (seifertBandBox_mono one_le_two))).subtype_mk
        fun p => hmem p p.2)).congr fun p => (hφG p (hmem p p.2)).symm
  obtain ⟨F, hFold, hFside⟩ := hb.exists_circle_correction hX F₀ hφc fun p hp h01 y hy => by
    have hp2 := seifertBandBox_mono one_le_two hp
    rw [hφG p (hmem p hp), hF₀ y ⟨β' p, hmem p hp⟩ (hy ▸ (hb.mem_frontier_iff p hp2).2 h01)
      ((hb'.mem_frontier_iff p hp2).2 h01) (hy ▸ hends p hp2 h01)]
  refine ⟨F, fun x x' hx hx' hR => ?_, fun p hp hs x x' hxp hxp' => ?_⟩
  · rw [hFold x ⟨x, x.2.1⟩ hx rfl, hF₀ ⟨x, x.2.1⟩ ⟨x', x'.2.1⟩ hx hx' hR, hG' x' _ rfl]
  · rw [hFside p hp hs x hxp, hφG p (hmem p hp), hG' x' _ hxp'.symm]

/-- **Maps to the circle correspond on the cut pieces** of two matched levels, for any map that
matches the sides. -/
theorem exists_circle_seifertCut (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t' X' h')
    (hm : IsSeifertMatched X h X' h' g) (hb : IsSeifertBand X h β) (hb' : IsSeifertBand X' h' β')
    (hends : ∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p)
    (hold : EqOn g₁ g (frontier X ∩ seifertCut X β))
    (hside : ∀ p ∈ seifertBandBox 1, (p.2.2 = -1 ∨ p.2.2 = 1) → g₁ (β p) = β' p) :
    (∀ F' : C(seifertCut X' β', Circle), ∃ F : C(seifertCut X β, Circle),
      ∀ (x : seifertCut X β) (x' : seifertCut X' β'), x.1 ∈ frontier (seifertCut X β) →
        x'.1 = g₁ x → F x = F' x') ∧
    (∀ F : C(seifertCut X β, Circle), ∃ F' : C(seifertCut X' β', Circle),
      ∀ (x : seifertCut X β) (x' : seifertCut X' β'), x.1 ∈ frontier (seifertCut X β) →
        x'.1 = g₁ x → F x = F' x') := by
  have hc := hX.polyhedron.isCompact
  have hc' := hX'.polyhedron.isCompact
  -- a point of the new frontier lies on the old one or on a side
  have hcase : ∀ (x : seifertCut X β) (x' : seifertCut X' β'),
      x.1 ∈ frontier (seifertCut X β) → x'.1 = g₁ x →
      (x.1 ∈ frontier X ∧ x'.1 ∈ frontier X' ∧ x'.1 = g x) ∨
        ∃ p ∈ seifertBandBox 1, (p.2.2 = -1 ∨ p.2.2 = 1) ∧ x.1 = β p ∧ x'.1 = β' p := by
    intro x x' hx hxx
    rcases (hb.frontier_seifertCut hc).subset hx with ⟨h0, -⟩ | ⟨p, ⟨-, hu, hs⟩, hp⟩
    · have e := hxx.trans (hold ⟨h0, x.2⟩)
      exact .inl ⟨h0, e ▸ hm.bijOn.mapsTo h0, e⟩
    · have hp1 := side_mem_seifertBandBox (r := 1) le_rfl p.1 hu hs
      exact .inr ⟨p, hp1, hs, hp.symm, by rw [hxx, ← hp, hside p hp1 hs]⟩
  refine ⟨fun F' => ?_, fun F => ?_⟩
  · obtain ⟨F, hF, hFs⟩ := exists_circle_cut hc hc' hb hb' (fun x x' => x' = g x)
      (fun F' => (hm.circle_pullback F').imp fun F hF x x' hx _ e => hF x x' hx e)
      (fun p hp he => (hends p hp he).symm) F'
    refine ⟨F, fun x x' hx hxx => ?_⟩
    rcases hcase x x' hx hxx with ⟨a, b, e⟩ | ⟨p, hp, hs, a, b⟩
    exacts [hF x x' a b e, hFs p hp hs x x' a b]
  · obtain ⟨F', hF, hFs⟩ := exists_circle_cut hc' hc hb' hb (fun x' x => x' = g x)
      (fun F => (hm.circle_pushforward F).imp fun F' hF x' x _ hx e => (hF x x' hx e).symm)
      (fun p hp he => (hends p hp he).symm) F
    refine ⟨F', fun x x' hx hxx => ?_⟩
    rcases hcase x x' hx hxx with ⟨a, b, e⟩ | ⟨p, hp, hs, a, b⟩
    exacts [(hF x' x b a e).symm, (hFs p hp hs x' x b a).symm]

end LowDimensionalTopology.Tower
