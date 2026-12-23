/-
Loops on the inner side of a compressing disc, off the core of a filling.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Compression
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Topology.ExtendHom
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Loops off the core of a filling fix the neighbours of a label

A simply connected open set `X` of a filling meets the core `C` in a relatively closed set near
which `X \ C` is a punctured disc times an interval. A homomorphism of the group of `X \ C` that
kills small loops is trivial, so if each meridian acts trivially on the neighbours of the labels
on the torus, so do all loops of `X \ C` seen in the manifold.

## Main results

* `Manifold3.CyclicSurgery.eq_one_of_kills_small_loops`
* `Manifold3.CyclicSurgery.isPathConnected_diff_core`
* `Manifold3.CyclicSurgery.smul_eq_of_shadow`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold unitInterval

namespace Manifold3.CyclicSurgery

open Canon

/-- A homomorphism of the group of an open part of a simply connected space that kills the small
loops near every point is trivial. -/
theorem eq_one_of_kills_small_loops {X G : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [Group G] {U : Set X} [PathConnectedSpace U] {x₀ : U}
    (ψ : FundamentalGroup U x₀ →* G) (hU : IsOpen U)
    (hbasis : ∀ p ∉ U, ∀ V ∈ 𝓝 p, ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      IsPathConnected ((↑) ⁻¹' W : Set U))
    (hkill : ∀ p : X, ∃ V ∈ 𝓝 p, ∀ (a : U) (c : Path x₀ a) (l : Path a a),
      (∀ t, (l t : X) ∈ V) → ψ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) = 1)
    (γ : FundamentalGroup U x₀) : ψ γ = 1 := by
  obtain ⟨Ψ, hΨ⟩ := exists_perm_extending ψ hU hbasis hkill
  have : Subsingleton (FundamentalGroup X (x₀ : X)) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (x₀ : X) x₀))
  have h := hΨ γ
  rw [Subsingleton.elim (FundamentalGroup.map _ x₀ γ) 1, map_one] at h
  have h1 := congrFun (congrArg DFunLike.coe h) 1
  simpa [eq_comm] using h1

section Core

variable {W : Type*} [TopologicalSpace W] {ν : Circle × ℂ → W}

/-- The core of an open tube. -/
def tubeCentre (ν : Circle × ℂ → W) : Set W := range fun z : Circle => ν (z, 0)

/-- A point of a tube is on the centre exactly when its disc coordinate vanishes. -/
theorem mem_tubeCentre_iff (hν : IsOpenEmbedding ν) {q : Circle × ℂ} :
    ν q ∈ tubeCentre ν ↔ q.2 = 0 :=
  ⟨fun ⟨_, hz⟩ => (congrArg Prod.snd (hν.injective hz)).symm,
    fun h => ⟨q.1, congrArg ν (Prod.ext rfl h.symm)⟩⟩

/-- The centre of a tube is closed. -/
theorem isClosed_tubeCentre [T2Space W] (hν : IsOpenEmbedding ν) : IsClosed (tubeCentre ν) :=
  (isCompact_range (hν.continuous.comp (by fun_prop : Continuous fun z : Circle =>
    ((z, 0) : Circle × ℂ)))).isClosed

/-- A round disc without its centre is path connected. -/
theorem isPathConnected_punctured_ball {δ : ℝ} (hδ : 0 < δ) :
    IsPathConnected (ball (0 : ℂ) δ \ {0}) := by
  have he : ball (0 : ℂ) δ \ {0} =
      (fun q : Circle × ℝ => (q.2 : ℂ) * q.1) '' (univ ×ˢ Ioo 0 δ) := by
    ext w
    constructor
    · rintro ⟨hw, hw0⟩
      have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      refine ⟨(Circle.exp (Complex.arg w), ‖w‖),
        ⟨mem_univ _, hpos, mem_ball_zero_iff.1 hw⟩, ?_⟩
      simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      refine ⟨mem_ball_zero_iff.2 ?_, mul_ne_zero (mod_cast hs.1.ne') (Circle.coe_ne_zero u)⟩
      simpa [abs_of_pos hs.1, Circle.norm_coe] using hs.2
  rw [he]
  have hC : IsPathConnected (univ : Set Circle) := by
    rw [← Circle.exp_surjective.range_eq]
    exact isPathConnected_range Circle.exp.continuous
  exact (hC.prod ((convex_Ioo 0 δ).isPathConnected (nonempty_Ioo.2 hδ))).image (by fun_prop)

/-- Near a point of the centre an open set has small neighbourhoods that are path connected off
the centre. -/
theorem exists_nhds_diff_tubeCentre (hν : IsOpenEmbedding ν) (z₀ : Circle) {V : Set W}
    (hV : V ∈ 𝓝 (ν (z₀, 0))) :
    ∃ N : Set W, IsOpen N ∧ ν (z₀, 0) ∈ N ∧ N ⊆ V ∧ IsPathConnected (N \ tubeCentre ν) := by
  have hsym : Circle.exp (Complex.arg (z₀ : ℂ)) = z₀ := Circle.exp_arg z₀
  have hf : Continuous fun q : ℝ × ℂ => ν (Circle.exp q.1, q.2) :=
    hν.continuous.comp (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    (hf.continuousAt.preimage_mem_nhds (x := (Complex.arg (z₀ : ℂ), (0 : ℂ)))
      (show V ∈ 𝓝 (ν (Circle.exp _, 0)) by rwa [hsym]))
  set I₀ := Ioo (Complex.arg (z₀ : ℂ) - δ) (Complex.arg (z₀ : ℂ) + δ)
  have hopen : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  refine ⟨ν '' ((Circle.exp '' I₀) ×ˢ ball 0 δ),
    hν.isOpenMap _ ((hopen _ isOpen_Ioo).prod isOpen_ball), ?_, ?_, ?_⟩
  · exact ⟨(z₀, 0), ⟨⟨_, by simp [I₀, hδ], hsym⟩, by simp [hδ]⟩, rfl⟩
  · rintro _ ⟨⟨_, w⟩, ⟨⟨s, hs, rfl⟩, hw⟩, rfl⟩
    refine hsub (a := (s, w)) ?_
    rw [← ball_prod_same]
    exact ⟨by simpa [Real.dist_eq, abs_lt, I₀, sub_lt_iff_lt_add, neg_lt_sub_iff_lt_add,
      add_comm] using hs, hw⟩
  · have he : ν '' ((Circle.exp '' I₀) ×ˢ ball 0 δ) \ tubeCentre ν =
        ν '' ((Circle.exp '' I₀) ×ˢ (ball 0 δ \ {0})) := by
      ext x
      constructor
      · rintro ⟨⟨q, ⟨hq1, hq2⟩, rfl⟩, hC⟩
        exact ⟨q, ⟨hq1, hq2, fun h => hC ((mem_tubeCentre_iff hν).2 h)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hq2, hq0⟩, rfl⟩
        exact ⟨⟨q, ⟨hq1, hq2⟩, rfl⟩, fun h => hq0 ((mem_tubeCentre_iff hν).1 h)⟩
    rw [he]
    refine ((((convex_Ioo _ _).isPathConnected ?_).image Circle.exp.continuous).prod
      (isPathConnected_punctured_ball hδ)).image hν.continuous
    exact nonempty_Ioo.2 (by linarith)

/-- An open connected set stays path connected without the centre of a tube. -/
theorem isPathConnected_diff_core [T2Space W] [LocallyPathConnectedSpace W]
    (hν : IsOpenEmbedding ν) {X : Set W} (hXo : IsOpen X) (hX : IsConnected X) :
    IsPathConnected (X \ tubeCentre ν) := by
  have ho : IsOpen (X \ tubeCentre ν) := hXo.sdiff (isClosed_tubeCentre hν)
  have hne : (X \ tubeCentre ν).Nonempty := by
    obtain ⟨x, hx⟩ := hX.nonempty
    by_cases hxC : x ∈ tubeCentre ν
    · obtain ⟨z, rfl⟩ := hxC
      obtain ⟨N, -, -, hNX, hN⟩ := exists_nhds_diff_tubeCentre hν z (hXo.mem_nhds hx)
      exact hN.nonempty.mono (sdiff_subset_sdiff_left hNX)
    · exact ⟨x, hx, hxC⟩
  refine ho.isConnected_iff_isPathConnected.1 ⟨hne, fun A B hA hB hAB hA' hB' => ?_⟩
  by_contra hno
  -- each point of the centre joins one of the two sides
  set A' : Set W := {x | ∃ N : Set W, IsOpen N ∧ x ∈ N ∧ N ⊆ X ∧ N \ tubeCentre ν ⊆ A}
  set B' : Set W := {x | ∃ N : Set W, IsOpen N ∧ x ∈ N ∧ N ⊆ X ∧ N \ tubeCentre ν ⊆ B}
  have hA'o : IsOpen A' := isOpen_iff_forall_mem_open.2 fun x ⟨N, hN, hxN, hNX, hNA⟩ =>
    ⟨N, fun y hy => ⟨N, hN, hy, hNX, hNA⟩, hN, hxN⟩
  have hB'o : IsOpen B' := isOpen_iff_forall_mem_open.2 fun x ⟨N, hN, hxN, hNX, hNB⟩ =>
    ⟨N, fun y hy => ⟨N, hN, hy, hNX, hNB⟩, hN, hxN⟩
  have hcover : X ⊆ A' ∪ B' := fun x hx => by
    by_cases hxC : x ∈ tubeCentre ν
    · obtain ⟨z, rfl⟩ := hxC
      obtain ⟨N, hN, hzN, hNX, hNc⟩ := exists_nhds_diff_tubeCentre hν z (hXo.mem_nhds hx)
      by_cases hB0 : ((N \ tubeCentre ν) ∩ B).Nonempty
      · by_cases hA0 : ((N \ tubeCentre ν) ∩ A).Nonempty
        · obtain ⟨y, hy, hyAB⟩ := hNc.isConnected.2 A B hA hB
            ((sdiff_subset_sdiff_left hNX).trans hAB) hA0 hB0
          exact absurd ⟨y, ⟨hNX hy.1, hy.2⟩, hyAB⟩ hno
        · exact Or.inr ⟨N, hN, hzN, hNX, fun y hy =>
            (hAB ⟨hNX hy.1, hy.2⟩).resolve_left fun h => hA0 ⟨y, hy, h⟩⟩
      · exact Or.inl ⟨N, hN, hzN, hNX, fun y hy =>
          (hAB ⟨hNX hy.1, hy.2⟩).resolve_right fun h => hB0 ⟨y, hy, h⟩⟩
    · rcases hAB ⟨hx, hxC⟩ with h | h
      · exact Or.inl ⟨(X \ tubeCentre ν) ∩ A, ho.inter hA, ⟨⟨hx, hxC⟩, h⟩,
          fun y hy => hy.1.1, fun y hy => hy.1.2⟩
      · exact Or.inr ⟨(X \ tubeCentre ν) ∩ B, ho.inter hB, ⟨⟨hx, hxC⟩, h⟩,
          fun y hy => hy.1.1, fun y hy => hy.1.2⟩
  have hAne : (X ∩ A').Nonempty := by
    obtain ⟨y, hy, hyA⟩ := hA'
    exact ⟨y, hy.1, (X \ tubeCentre ν) ∩ A, ho.inter hA, ⟨hy, hyA⟩,
      fun y hy => hy.1.1, fun y hy => hy.1.2⟩
  have hBne : (X ∩ B').Nonempty := by
    obtain ⟨y, hy, hyB⟩ := hB'
    exact ⟨y, hy.1, (X \ tubeCentre ν) ∩ B, ho.inter hB, ⟨hy, hyB⟩,
      fun y hy => hy.1.1, fun y hy => hy.1.2⟩
  obtain ⟨x, -, ⟨N, hN, hxN, hNX, hNA⟩, ⟨N', hN', hxN', -, hNB⟩⟩ :=
    hX.2 A' B' hA'o hB'o hcover hAne hBne
  obtain ⟨y, hy⟩ : ((N ∩ N') \ tubeCentre ν).Nonempty := by
    by_cases hxC : x ∈ tubeCentre ν
    · obtain ⟨z, rfl⟩ := hxC
      obtain ⟨P, -, -, hPN, hP⟩ := exists_nhds_diff_tubeCentre hν z
        ((hN.inter hN').mem_nhds ⟨hxN, hxN'⟩)
      exact hP.nonempty.mono (sdiff_subset_sdiff_left hPN)
    · exact ⟨x, ⟨hxN, hxN'⟩, hxC⟩
  exact hno ⟨y, ⟨hNX hy.1.1, hy.2⟩, hNA ⟨hy.1.1, hy.2⟩, hNB ⟨hy.1.2, hy.2⟩⟩

end Core

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace 3) W] {x₀ : M} {j : C(M, W)} {ν : Circle × ℂ → W}
  {r : C(↥(tubeCentre ν)ᶜ, M)} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {S : Set M} {X : Set W}

omit [T2Space W] [ChartedSpace (EuclideanHalfSpace 3) W] in
/-- A loop on the torus with angle in an arc is homotopic there to a loop on one meridian. -/
theorem exists_meridian_loop (hν : IsOpenEmbedding ν) (hj : IsEmbedding j)
    (hbd : ∀ z u, ‖u‖ = 1 → ν (z, u) ∈ range j) {z₀ : Circle} {b : M} {m : Path b b}
    (hm : ∀ t, ∃ (z : Circle) (u : ℂ), ‖u‖ = 1 ∧ 0 < ((z : ℂ) / z₀).re ∧ j (m t) = ν (z, u)) :
    ∃ (zb : Circle) (m' : Path b b),
      (∀ t, ∃ u, ‖u‖ = 1 ∧ j (m' t) = ν (zb, u)) ∧ m.Homotopic m' := by
  choose z u hu hz hju using hm
  have hcont : Continuous fun t => (z t, u t) := by
    rw [hν.isInducing.continuous_iff,
      show ν ∘ (fun t => (z t, u t)) = j ∘ m from funext fun t => (hju t).symm]
    exact j.continuous.comp m.continuous
  set zb := z 0
  have hend : z 1 = zb := (congrArg Prod.fst (hν.injective
    ((hju 1).symm.trans ((by rw [m.target, m.source] : j (m 1) = j (m 0)).trans (hju 0)))) :)
  -- angles measured from the base point
  let φ : I → ℝ := fun t => Complex.arg ((z t : ℂ) / zb)
  have hslit : ∀ t, (z t : ℂ) / zb ∈ Complex.slitPlane := by
    intro t
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    have h1 : ((z t / zb : Circle) : ℂ) = -1 := by
      have hn : ‖((z t / zb : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
      rw [Circle.coe_div] at hn ⊢
      set q := (z t : ℂ) / zb
      have hq : q.re = -1 := by
        rw [← Complex.re_add_im q, hcon.2, Complex.ofReal_zero, zero_mul, add_zero,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hcon.1] at hn
        linarith
      exact Complex.ext (by simp [hq]) (by simp [hcon.2])
    rw [Circle.coe_div, div_eq_iff (Circle.coe_ne_zero zb), neg_one_mul] at h1
    have h2 := hz t
    rw [h1, neg_div, Complex.neg_re] at h2
    linarith [hz 0]
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := fun t => (z t : ℂ) / zb) (Complex.continuousAt_arg (hslit t))
      (((continuous_subtype_val.comp hcont.fst).div_const _).continuousAt)
  have hexp : ∀ t, zb * Circle.exp (φ t) = z t := fun t => by
    simp only [φ, ← Circle.coe_div, Circle.exp_arg, mul_div_cancel]
  let H : I × I → W := fun st => ν (zb * Circle.exp ((1 - (st.1 : ℝ)) * φ st.2), u st.2)
  have hH : Continuous H := by
    refine hν.continuous.comp (Continuous.prodMk ?_ (hcont.snd.comp continuous_snd))
    exact continuous_const.mul (Circle.exp.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hφ.comp continuous_snd)))
  have hmem : ∀ st, ∃ y, j y = H st := fun st => hbd _ _ (hu _)
  choose h hh using hmem
  have hhc : Continuous h := hj.continuous_iff.2 (by rw [show j ∘ h = H from funext hh]; exact hH)
  have hφ0 : φ 0 = 0 := by simp [φ, zb]
  have hφ1 : φ 1 = 0 := by simp [φ, hend, Circle.coe_ne_zero]
  have h0 : ∀ t, h (0, t) = m t := fun t => hj.injective (by rw [hh, hju]; simp [H, hexp])
  have hfix : ∀ s t, φ t = 0 → h (s, t) = m t := fun s t h' => hj.injective (by
    rw [hh, hju]
    simp only [H, h', mul_zero, Circle.exp_zero, mul_one]
    have := hexp t
    rw [h', Circle.exp_zero, mul_one] at this
    rw [this])
  let m' : Path b b :=
    { toFun := fun t => h (1, t)
      continuous_toFun := hhc.comp (Continuous.prodMk_right 1)
      source' := (hfix 1 0 hφ0).trans m.source
      target' := (hfix 1 1 hφ1).trans m.target }
  refine ⟨zb, m', fun t => ⟨u t, hu t, (hh (1, t)).trans (by simp [H])⟩, ⟨?_⟩⟩
  exact
    { toFun := h
      continuous_toFun := hhc
      map_zero_left := h0
      map_one_left := fun t => rfl
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        exacts [hfix s 0 hφ0, hfix s 1 hφ1] }

/-- Let `X` be a simply connected open set of a filling whose points off the centre of the tube
retract into the complement of a surface that misses the closed tube, on which the meridian loops
fix the neighbours of the vertices fixed by the torus. Then the loops of `X` off the centre, seen
in the manifold, fix the label and its neighbours. -/
theorem smul_eq_of_shadow (hν : IsOpenEmbedding ν) (hj : IsEmbedding j)
    (hjC : ∀ y, j y ∉ tubeCentre ν) (hr : ∀ y (h : j y ∈ (tubeCentre ν)ᶜ), r ⟨j y, h⟩ = y)
    (hbd : ∀ z u, ‖u‖ = 1 → ν (z, u) ∈ range j)
    (hrtube : ∀ z w (h : ν (z, w) ∈ (tubeCentre ν)ᶜ), ‖w‖ < 1 →
      j (r ⟨ν (z, w), h⟩) = ν (z, (‖w‖ : ℂ)⁻¹ * w))
    (hXo : IsOpen X) (hX : IsSimplyConnected X)
    (hXS : ∀ y ∈ X, ∀ h : y ∈ (tubeCentre ν)ᶜ, r ⟨y, h⟩ ∉ S)
    (htorus : ∀ y, j y ∈ ν '' (univ ×ˢ sphere 0 1) → y ∉ S)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hmer : ∀ (b : M) (z : Circle) (m : Path b b),
      (∀ t, j (m t) ∈ ν '' ({z} ×ˢ sphere 0 1)) →
      ∀ (p : Path.Homotopic.Quotient x₀ b) (v : V),
      (∀ l : Path b b, (∀ t, j (l t) ∈ ν '' (univ ×ˢ sphere 0 1)) →
        FundamentalGroup.fromPath ((p.trans (.mk l)).trans p.symm) • v = v) →
      ∀ w, w = v ∨ T.Adj v w →
        FundamentalGroup.fromPath ((p.trans (.mk m)).trans p.symm) • w = w)
    (L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ)
    {a : M} (ha : a ∈ Sᶜ) (haX : j a ∈ X) {η : Path a a} (hη : IsShadow j r X η)
    (p : Path.Homotopic.Quotient x₀ a) {w : V}
    (hw : w = L.toFun a ha p ∨ T.Adj (L.toFun a ha p) w) :
    FundamentalGroup.fromPath ((p.trans (.mk η)).trans p.symm) • w = w := by
  obtain ⟨p₀, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  set v := L.toFun a ha (Path.Homotopic.Quotient.mk p₀)
  have : LocallyPathConnectedSpace W :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) W
  have hXsc : SimplyConnectedSpace X := hX
  have : LocallyPathConnectedSpace X := hXo.locallyPathConnectedSpace
  set U : Set X := Subtype.val ⁻¹' (tubeCentre ν)ᶜ
  have hUo : IsOpen U := (isClosed_tubeCentre hν).isOpen_compl.preimage continuous_subtype_val
  have hUp : IsPathConnected (X \ tubeCentre ν) :=
    isPathConnected_diff_core hν hXo hX.isPathConnected.isConnected
  have : PathConnectedSpace U := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    rw [IsEmbedding.subtypeVal.isInducing.isPathConnected_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_comm]
    exact hUp
  let a₀ : U := ⟨⟨j a, haX⟩, hjC a⟩
  let rU : C(U, M) := ⟨fun x => r ⟨x.1.1, x.2⟩, r.continuous.comp (by fun_prop)⟩
  have hra : rU a₀ = a := hr a _
  have hrS : ∀ x : U, rU x ∈ Sᶜ := fun x => hXS x.1.1 x.1.2 x.2
  -- the class of a loop, carried to the base point
  let Φ : FundamentalGroup U a₀ →* FundamentalGroup M x₀ :=
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath p₀.symm).toMonoidHom).comp
      (FundamentalGroup.mapOfEq rU hra)
  have hΦ : ∀ l : Path a₀ a₀, Φ (FundamentalGroup.fromPath (.mk l)) =
      FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk p₀).trans
        (.mk ((l.map rU.continuous).cast hra.symm hra.symm)) |>.trans
          (Path.Homotopic.Quotient.mk p₀).symm) := fun l => by
    show FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk p₀.symm).symm.trans
      ((FundamentalGroup.mapOfEq rU hra (FundamentalGroup.fromPath (.mk l))).toPath.trans
        (Path.Homotopic.Quotient.mk p₀.symm))) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm]
    congr 2
    simp only [FundamentalGroup.mapOfEq_apply]
    rfl
  -- they keep the label
  have hlab : ∀ {b : M} (hb : b ∈ Sᶜ) (q : Path.Homotopic.Quotient x₀ b) (l : Path b b),
      (∀ t, l t ∈ Sᶜ) →
      FundamentalGroup.fromPath ((q.trans (.mk l)).trans q.symm) • L.toFun b hb q =
        L.toFun b hb q := by
    intro b hb q l hl
    have h1 := L.map_loop b hb (FundamentalGroup.fromPath ((q.trans (.mk l)).trans q.symm)) q
    have h2 : ((q.trans (.mk l)).trans q.symm).trans q = q.trans (.mk l) := by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    rw [show (FundamentalGroup.fromPath ((q.trans (.mk l)).trans q.symm)).toPath.trans q =
      q.trans (.mk l) from h2, L.map_path b b hb hb q l hl] at h1
    exact (inv_smul_eq_iff.1 h1.symm).symm
  have hΦv : ∀ γ, Φ γ • v = v := fun γ => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    rw [show Φ (Path.Homotopic.Quotient.mk l) = _ from hΦ l]
    exact hlab ha _ _ fun t => hrS (l t)
  -- the permutations of the label and its neighbours
  have hstar : ∀ γ w, (w = v ∨ T.Adj v w) → (Φ γ • w = v ∨ T.Adj v (Φ γ • w)) := by
    rintro γ w (rfl | h)
    · exact Or.inl (hΦv γ)
    · exact Or.inr (by simpa [hΦv γ] using hadj (Φ γ) h)
  let ψ : FundamentalGroup U a₀ →* Equiv.Perm {w // w = v ∨ T.Adj v w} :=
    { toFun := fun γ =>
        { toFun := fun w => ⟨Φ γ • w.1, hstar γ w.1 w.2⟩
          invFun := fun w => ⟨Φ γ⁻¹ • w.1, hstar γ⁻¹ w.1 w.2⟩
          left_inv := fun w => Subtype.ext (by simp)
          right_inv := fun w => Subtype.ext (by simp) }
      map_one' := Equiv.ext fun w => Subtype.ext (show Φ 1 • w.1 = w.1 by rw [map_one, one_smul])
      map_mul' := fun γ γ' => Equiv.ext fun w => Subtype.ext
        (show Φ (γ * γ') • w.1 = Φ γ • Φ γ' • w.1 by rw [map_mul, mul_smul]) }
  have hψ : ∀ γ, ψ γ = 1 ↔ ∀ w, (w = v ∨ T.Adj v w) → Φ γ • w = w := fun γ =>
    ⟨fun h w hw => congrArg Subtype.val (Equiv.congr_fun h ⟨w, hw⟩),
      fun h => Equiv.ext fun w => Subtype.ext (h w.1 w.2)⟩
  have hone : ∀ γ, ψ γ = 1 := by
    refine eq_one_of_kills_small_loops ψ hUo (fun q hq N hN => ?_) fun q => ?_
    · obtain ⟨z, hz⟩ : q.1 ∈ tubeCentre ν := not_not.1 hq
      have hN' : Subtype.val '' N ∈ 𝓝 (ν (z, 0)) := by
        rw [show ν (z, 0) = q.1 from hz]
        exact (hXo.isOpenEmbedding_subtypeVal.isOpenMap).image_mem_nhds hN
      obtain ⟨P, hP, hzP, hPN, hPc⟩ := exists_nhds_diff_tubeCentre hν z hN'
      refine ⟨Subtype.val ⁻¹' P, hP.preimage continuous_subtype_val,
        show q.1 ∈ P from hz ▸ hzP, fun y hy => ?_, ?_⟩
      · obtain ⟨y', hy', he⟩ := hPN hy
        exact Subtype.ext he ▸ hy'
      · rw [IsEmbedding.subtypeVal.isInducing.isPathConnected_iff,
          IsEmbedding.subtypeVal.isInducing.isPathConnected_iff]
        convert hPc using 1
        ext y
        constructor
        · rintro ⟨⟨y', hy'⟩, ⟨⟨y'', hy''⟩, hyP, he⟩, rfl⟩
          exact he ▸ ⟨hyP, hy''⟩
        · rintro ⟨hyP, hyC⟩
          obtain ⟨y', -, rfl⟩ := hPN hyP
          exact ⟨y', ⟨⟨y', hyC⟩, hyP, rfl⟩, rfl⟩
    by_cases hq : q ∈ U
    · obtain ⟨N, hNU, hN, hqN, hNsc⟩ := exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) q.1
        (X ∩ (tubeCentre ν)ᶜ)
        ((hXo.inter (isClosed_tubeCentre hν).isOpen_compl).mem_nhds ⟨q.2, hq⟩)
      refine ⟨Subtype.val ⁻¹' N, (hN.preimage continuous_subtype_val).mem_nhds hqN,
        fun b c l hl => ?_⟩
      have hnull : l.Homotopic (Path.refl b) := by
        let ι : C(N, U) := ⟨fun y => ⟨⟨y.1, (hNU y.2).1⟩, (hNU y.2).2⟩, by fun_prop⟩
        let b' : N := ⟨b.1.1, l.source ▸ hl 0⟩
        let l' : Path b' b' :=
          { toFun := fun t => ⟨(l t).1.1, hl t⟩
            continuous_toFun := (continuous_subtype_val.comp
              (continuous_subtype_val.comp l.continuous)).subtype_mk _
            source' := Subtype.ext (by simp [b'])
            target' := Subtype.ext (by simp [b']) }
        have : SimplyConnectedSpace N := hNsc
        have h := (SimplyConnectedSpace.paths_homotopic l' (Path.refl b')).map ι
        convert h using 1 <;> rfl
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.eq.2 hnull, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_symm]
      exact map_one ψ
    · obtain ⟨z₀, hz₀⟩ : q.1 ∈ tubeCentre ν := not_not.1 hq
      set N : Set W := ν '' ({z : Circle | 0 < ((z : ℂ) / z₀).re} ×ˢ ball 0 1)
      have hNo : IsOpen N := hν.isOpenMap _ (((isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_subtype_val.div_const _)))).prod isOpen_ball)
      refine ⟨Subtype.val ⁻¹' N, (hNo.preimage continuous_subtype_val).mem_nhds
        ⟨(z₀, 0), ⟨by simp [Circle.coe_ne_zero], by simp⟩, hz₀⟩, fun b c l hl => (hψ _).2 ?_⟩
      -- seen in the manifold the small loop lies on the torus
      have hrl : ∀ t, ∃ (z : Circle) (u : ℂ),
          ‖u‖ = 1 ∧ 0 < ((z : ℂ) / z₀).re ∧ j (rU (l t)) = ν (z, u) :=
        fun t => by
        obtain ⟨⟨z, w'⟩, ⟨hz, hw'⟩, he⟩ := hl t
        have hC : ν (z, w') ∈ (tubeCentre ν)ᶜ := by
          show ν (z, w') ∈ (tubeCentre ν)ᶜ
          rw [he]
          exact (l t).2
        have hw0 : w' ≠ 0 := fun h => hC ((mem_tubeCentre_iff hν).2 h)
        refine ⟨z, (‖w'‖ : ℂ)⁻¹ * w', by simp [hw0], hz, ?_⟩
        rw [← hrtube z w' hC (mem_ball_zero_iff.1 hw')]
        exact congrArg j (congrArg r (Subtype.ext he.symm))
      obtain ⟨zb, m', hm', hom⟩ := exists_meridian_loop hν hj hbd (m := l.map rU.continuous) hrl
      set q₁ : Path x₀ (rU b) := p₀.trans ((c.map rU.continuous).cast hra.symm rfl)
      have hbS : rU b ∈ Sᶜ := hrS b
      have hv : L.toFun (rU b) hbS (Path.Homotopic.Quotient.mk q₁) = v := by
        rw [Path.Homotopic.Quotient.mk_trans]
        exact L.map_path a (rU b) ha hbS _ _ fun t => hrS (c t)
      have hel : Φ (FundamentalGroup.fromPath (.mk ((c.trans l).trans c.symm))) =
          FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk q₁).trans (.mk m')).trans
            (Path.Homotopic.Quotient.mk q₁).symm) := by
        rw [hΦ, ← Path.Homotopic.Quotient.eq.2 hom]
        refine congrArg _ ?_
        have hcast : (((c.trans l).trans c.symm).map rU.continuous).cast hra.symm hra.symm =
            (((c.map rU.continuous).cast hra.symm rfl).trans (l.map rU.continuous)).trans
              ((c.map rU.continuous).cast hra.symm rfl).symm :=
          Path.ext (funext fun t => by
            simp [Path.trans_apply])
        rw [hcast, ← Path.Homotopic.Quotient.mk_symm q₁, show q₁.symm =
          ((c.map rU.continuous).cast hra.symm rfl).symm.trans p₀.symm from Path.trans_symm _ _]
        simp only [q₁, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
      intro w hw
      rw [hel]
      refine hmer (rU b) zb m' (fun t => ?_) _ v (fun l' hl' => ?_) w hw
      · obtain ⟨u, hu, he⟩ := hm' t
        exact he ▸ ⟨(zb, u), ⟨rfl, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
      · rw [← hv]
        exact hlab hbS _ l' fun t => htorus _ (hl' t)
  -- the given loop
  obtain ⟨γ, hγ⟩ := hη
  let l : Path a₀ a₀ :=
    { toFun := fun t => ⟨⟨γ t, (hγ t).1⟩, (hγ t).2.1⟩
      continuous_toFun := (γ.continuous.subtype_mk _).subtype_mk _
      source' := Subtype.ext (Subtype.ext γ.source)
      target' := Subtype.ext (Subtype.ext γ.target) }
  have h := (hψ _).1 (hone (FundamentalGroup.fromPath (.mk l))) w hw
  rwa [hΦ, show (l.map rU.continuous).cast hra.symm hra.symm = η from
    Path.ext (funext fun t => (hγ t).2.2)] at h

end Manifold3.CyclicSurgery
