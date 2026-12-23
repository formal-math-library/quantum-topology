import Canon.Export.CGP.TwistWall
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Union
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.RibbonGraph.LoopSystem
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Ribbon graphs of space with added loops

A framed link is drawn in a cube scaled to contain it, so it makes a ribbon graph, and the union
with a graph that it misses is one ribbon graph.  A map that fixes a neighbourhood of the link
carries a union to a union.

## Main results

* `Export.SpaceUnion.exists_isUnionWithLink`
* `Export.SpaceUnion.isImage_isUnionWithLink`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open Skein (ofCoords3 ofCoords3_apply)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Export.SpaceUnion

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- The centre of the model cube. -/
def centre : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)

/-- The model cube scaled by `r` about the origin of space. -/
def scaled (r : ℝ) (p : ℝ × ℝ × ℝ) : Space := ofCoords3 (r • (p - centre))

/-- The differential of the scaling. -/
theorem hasFDerivAt_scaled (r : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (scaled r)
      ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).comp (r • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) p :=
  ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).hasFDerivAt).comp p
    (((hasFDerivAt_id p).sub_const centre).const_smul r)

/-- The scaling is smooth. -/
theorem contMDiff_scaled (r : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (scaled r) :=
  contMDiff_iff_contDiff.2
    ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul r))

/-- A positive scaling is injective and keeps the orientation. -/
theorem injective_preserves_scaled {r : ℝ} (hr : 0 < r) :
    Injective (scaled r) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves o₃ (scaled r) := by
  refine ⟨fun p q h => ?_, fun p => ?_⟩
  · have h' := congrArg (r⁻¹ • ·) (injective_ofCoords3 h)
    simp only [inv_smul_smul₀ hr.ne'] at h'
    exact sub_left_injective h'
  · have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => r • (p - centre) :=
      (contDiff_id.sub contDiff_const).const_smul r
    refine Manifold.Orientation.PreservesAt.comp (preserves_ofCoords3 _)
      (preservesAt_space_of_det3_pos (f := fun p => r • (p - centre)) (q := p) ?_)
      (ofCoords3.contMDiff.mdifferentiable (n := (⊤ : ℕ∞)) (by simp) _)
      ((contMDiff_iff_contDiff.2 hg).mdifferentiable (by simp) p)
    have hf : HasFDerivAt (fun p : ℝ × ℝ × ℝ => r • (p - centre))
        (r • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
      ((hasFDerivAt_id p).sub_const centre).const_smul r
    rw [hf.fderiv]
    simpa [det3] using mul_pos hr (mul_pos hr hr)

/-- A framed link is bounded. -/
theorem exists_bound (L : Knot.FramedLink Space n) :
    ∃ r > (0 : ℝ), ∀ i t m, |L.toFun i t m| < r / 2 := by
  have h : ∀ i, ∃ R, ∀ t, ‖L.toFun i t‖ ≤ R := fun i => by
    obtain ⟨R, hR⟩ := ((L.toLink.periodic i).compact_of_continuous Real.two_pi_pos.ne'
      (L.toLink.contDiff i).continuous).isBounded.exists_norm_le
    exact ⟨R, fun t => hR _ ⟨t, rfl⟩⟩
  choose R hR using h
  refine ⟨2 * (1 + ∑ i, |R i|), by positivity, fun i t m => ?_⟩
  calc |L.toFun i t m| ≤ ‖L.toFun i t‖ := by simpa using PiLp.norm_apply_le (L.toFun i t) m
    _ ≤ |R i| := (hR i t).trans (le_abs_self _)
    _ ≤ ∑ i, |R i| :=
        Finset.single_le_sum (f := fun i => |R i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    _ < _ := by linarith

/-- The framed loops of a link with colours, as elements of the strands of a ribbon graph. -/
def loops (L : Knot.FramedLink Space n) (c : Fin n → C) :
    Set (Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) :=
  {z | ∃ i t, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ⟨L.toFun i t, x • deriv (L.toFun i) t,
      y • L.framing i t + w • deriv (L.toFun i) t, c i⟩}

/-- **A framed link is a ribbon graph.** -/
theorem exists_linkGraph (L : Knot.FramedLink Space n) (c : Fin n → C) :
    ∃ K : InManifold C o₃, K.coupons = ∅ ∧ K.strands = loops L c := by
  obtain ⟨r, hr, hL⟩ := exists_bound L
  let γ : Fin n → ℝ → ℝ × ℝ × ℝ := fun i s =>
    r⁻¹ • Knot.coords3 (L.toFun i (2 * π * s)) + centre
  let ν : Fin n → ℝ → ℝ × ℝ × ℝ := fun i s => r⁻¹ • Knot.coords3 (L.framing i (2 * π * s))
  have hmul : ContDiff ℝ ∞ fun s : ℝ => 2 * π * s := contDiff_const.mul contDiff_id
  have hγ : ∀ i s, HasDerivAt (γ i)
      ((2 * π) • r⁻¹ • Knot.coords3 (deriv (L.toFun i) (2 * π * s))) s := fun i s => by
    have h1 : HasDerivAt (fun s => L.toFun i (2 * π * s))
        ((2 * π * 1) • deriv (L.toFun i) (2 * π * s)) s :=
      ((L.toLink.contDiff i).differentiable (by simp) _).hasDerivAt.scomp s
        ((hasDerivAt_id s).const_mul (2 * π))
    have h2 := ((Knot.coords3.hasFDerivAt.comp_hasDerivAt s h1).const_smul r⁻¹).add_const centre
    rw [mul_one, map_smul, smul_comm] at h2
    exact h2
  have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  have h : IsLoopSystem γ ν := by
    refine ⟨fun i => ((Knot.coords3.contDiff.comp
        ((L.toLink.contDiff i).comp hmul)).const_smul r⁻¹).add contDiff_const,
      fun i => (Knot.coords3.contDiff.comp
        ((L.contDiff_framing i).comp hmul)).const_smul r⁻¹,
      fun i => ⟨fun s => ?_, fun s => ?_⟩, fun i s _ => ?_, fun i j s hs t ht e => ?_,
      fun i s _ => ?_⟩
    · simp only [γ]
      rw [mul_add, mul_one, L.toLink.periodic i]
    · simp only [ν]
      rw [mul_add, mul_one, L.periodic_framing i]
    · rw [(hγ i s).deriv]
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      simp only [ν] at hab
      rw [smul_smul a, smul_comm _ r⁻¹, smul_comm b r⁻¹, ← smul_add, smul_eq_zero_iff_right hr',
        ← map_smul, ← map_smul, ← map_add] at hab
      have h0 := Knot.coords3_injective (hab.trans (map_zero Knot.coords3).symm)
      by_cases hb : b = 0
      · subst hb
        rw [zero_smul, add_zero] at h0
        exact ⟨(mul_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right
          (Knot.Link.deriv_ne_zero L.toLink i _))).resolve_right Real.two_pi_pos.ne', rfl⟩
      · exfalso
        refine L.not_tangent i (2 * π * s) (-(b⁻¹ * (a * (2 * π)))) ?_
        have e := congrArg (fun v => b⁻¹ • v) h0
        simp only [smul_add, smul_zero, inv_smul_smul₀ hb, smul_smul] at e
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right e
    · obtain ⟨rfl, k, hk⟩ := L.toLink.injective
        (Knot.coords3_injective (smul_right_injective _ hr' (add_right_cancel e)))
      refine ⟨rfl, ?_⟩
      have hk' : s - t = k := mul_left_cancel₀ Real.two_pi_pos.ne'
        (by rw [mul_sub, hk, mul_comm])
      have h1 : -1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 := by
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by
        have := (by exact_mod_cast h1.1 : -1 ≤ k)
        have := (by exact_mod_cast h1.2 : k ≤ 1)
        omega
      · exact Or.inr (by rw [hk']; norm_num)
      · exact Or.inl (by push_cast at hk'; linarith)
      · exact Or.inr (by rw [hk']; norm_num)
    · have e : ∀ m, |r⁻¹ * L.toFun i (2 * π * s) m| < 1 / 2 := fun m => by
        rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr]
        linarith [hL i (2 * π * s) m]
      have := fun m => abs_lt.1 (e m)
      simp only [openCube, openSquare, γ, centre, Set.mem_prod, mem_Ioo, Knot.coords3_apply,
        Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [(this 0).1, (this 0).2, (this 1).1, (this 1).2, (this 2).1, (this 2).2]
  obtain ⟨hinj, hpres⟩ := injective_preserves_scaled hr
  let K : InManifold C o₃ := (InManifold.Drawing.mk (Diagram.ofLoops h c) univ (scaled r)
    isOpen_univ (subset_univ _) (contMDiff_scaled r).contMDiffOn hinj.injOn
    fun p _ => hpres p).graph
  have hd : ∀ (p v : ℝ × ℝ × ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (scaled r) p v : Space) =
      ofCoords3 (r • v) := fun p v => by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_scaled r p).fderiv]
    rfl
  have hback : ∀ v : Space, ofCoords3 (r • r⁻¹ • Knot.coords3 v) = v := fun v => by
    rw [smul_inv_smul₀ hr.ne', ofCoords3_apply]
    ext m
    fin_cases m <;> simp [Knot.coords3_apply]
  have hp : ∀ i s, scaled r (γ i s) = L.toFun i (2 * π * s) := fun i s => by
    simp only [scaled, γ, add_sub_cancel_right]
    exact hback _
  have hvel : ∀ i s (a : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (scaled r) (γ i s)
      (a • deriv (γ i) s) : Space) = ((a * (2 * π)) • deriv (L.toFun i) (2 * π * s) : Space) := by
    intro i s a
    refine (hd (γ i s) (a • deriv (γ i) s)).trans ?_
    rw [(hγ i s).deriv, smul_smul a, smul_comm r, map_smul, hback]
  have hfr : ∀ i s, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (scaled r) (γ i s) (ν i s) : Space) =
      L.framing i (2 * π * s) := fun i s => (hd _ _).trans (hback _)
  have hnormal : ∀ i s (b e : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (scaled r) (γ i s)
      (b • ν i s + e • deriv (γ i) s) : Space) =
      (b • L.framing i (2 * π * s) + (e * (2 * π)) • deriv (L.toFun i) (2 * π * s) : Space) :=
    fun i s b e => by
      refine (hd (γ i s) (b • ν i s + e • deriv (γ i) s)).trans ?_
      rw [smul_add, map_add, ← (hd _ _).symm.trans (hvel i s e), smul_comm r b, map_smul, hback]
  refine ⟨K, ?_, ?_⟩
  · refine eq_empty_of_forall_notMem ?_
    rintro w ⟨w₀, hw₀, -⟩
    change w₀ ∈ (Diagram.ofLoops h c).figure.2 at hw₀
    rw [Diagram.figure_ofLoops] at hw₀
    exact hw₀
  · change (Figure.image (𝓡 3) (scaled r) (Diagram.ofLoops h c).figure).1 = _
    rw [Diagram.figure_ofLoops]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz₀
      obtain ⟨s, -, a, ha, b, hb, e, rfl⟩ := hi
      refine ⟨i, 2 * π * s, a * (2 * π), by positivity, b, hb, e * (2 * π), ?_⟩
      refine sigma_tangent_ext (hp i s) (Prod.ext ?_ (Prod.ext (hnormal i s b e) rfl))
      rw [mul_one]
      exact hvel i s a
    · rintro ⟨i, t, x, hx, y, hy, w, rfl⟩
      obtain ⟨t', ⟨ht0, ht1⟩, ht⟩ : ∃ t' ∈ Ico (0 : ℝ) (2 * π),
          ∃ k : ℤ, t = t' + k * (2 * π) :=
        ⟨toIcoMod Real.two_pi_pos 0 t, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t,
          toIcoDiv Real.two_pi_pos 0 t, by
            simp⟩
      obtain ⟨k, rfl⟩ := ht
      have e1 : L.toFun i (t' + k * (2 * π)) = L.toFun i t' :=
        ((L.toLink.periodic i).int_mul k) t'
      have e2 : L.framing i (t' + k * (2 * π)) = L.framing i t' :=
        ((L.periodic_framing i).int_mul k) t'
      have e3 : deriv (L.toFun i) (t' + k * (2 * π)) = deriv (L.toFun i) t' := by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f t') (funext ((L.toLink.periodic i).int_mul k))
      refine ⟨_, mem_iUnion.2 ⟨i, t' / (2 * π), ⟨by positivity, ?_⟩, x / (2 * π),
        by positivity, y, hy, w / (2 * π), rfl⟩, ?_⟩
      · rw [div_le_one (by positivity)]
        exact ht1.le
      · have hts : 2 * π * (t' / (2 * π)) = t' := by field_simp
        refine sigma_tangent_ext ((hp i _).trans (by rw [hts, e1]))
          (Prod.ext ?_ (Prod.ext ?_ rfl))
        · rw [mul_one]
          refine (hvel i _ _).trans ?_
          rw [hts, div_mul_cancel₀ _ (by positivity), e3]
        · refine (hnormal i _ _ _).trans ?_
          rw [hts, div_mul_cancel₀ _ (by positivity), e2, e3]

/-- **The union exists.** A framed link off a ribbon graph makes a union with it. -/
theorem exists_isUnionWithLink (T : InManifold C o₃) (L : Knot.FramedLink Space n)
    (hd : ∀ i t, L.toFun i t ∉ T.support) (c : Fin n → C) :
    ∃ U, IsUnionWithLink T L c U := by
  obtain ⟨K, hK, hK'⟩ := exists_linkGraph L c
  have hdisj : Disjoint T.support K.support := by
    refine disjoint_right.2 fun x hx => ?_
    rw [InManifold.support_eq_figure, hK, hK'] at hx
    obtain ⟨z, ⟨i, t, _, _, _, _, _, rfl⟩, rfl⟩ | hx := hx
    · exact hd i t
    · simp at hx
  obtain ⟨U, hU⟩ := LatticeConjectures.Skein.exists_union hdisj
  refine ⟨U, hd, ?_, ?_⟩
  · have h := congrArg Prod.snd hU
    simpa [InManifold.figure, hK] using h
  · have h := congrArg Prod.fst hU
    simpa [InManifold.figure, hK', loops] using h

/-- A map that fixes a neighbourhood of the link carries a union with it to a union with it. -/
theorem isImage_isUnionWithLink {T T' A B : InManifold C o₃} {f : Space → Space}
    {L : Knot.FramedLink Space n} {c : Fin n → C} (hT : InManifold.IsImage f T T')
    (hf : ∀ i t, f =ᶠ[𝓝 (L.toFun i t)] id) (hA : IsUnionWithLink T L c A)
    (hB : IsUnionWithLink T' L c B) : InManifold.IsImage f A B := by
  refine ⟨?_, by rw [hB.2.1, hA.2.1]; exact hT.2⟩
  rw [hB.2.2, hA.2.2, image_union, ← hT.1]
  refine congrArg (T'.strands ∪ ·) ((image_congr ?_).trans (image_id _)).symm
  rintro _ ⟨i, t, x, -, y, -, w, rfl⟩
  refine sigma_tangent_ext (hf i t).self_of_nhds ?_
  rw [(hf i t).mfderiv_eq, mfderiv_id]
  rfl

end Export.SpaceUnion

end
