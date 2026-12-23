/-
The four-torus off the poles of the slope with the caps glued to its ends.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CapSpace
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.CassonGordon.Model.EquivariantGluing

/-!
# The glued space

The ends of `Hex.SlopeDomain` over the poles of the slope are glued to the caps off their centres
by `endPoint j y ↦ capPoint j y`.  The result is a compact oriented smooth 4-manifold with a
smooth action of the group of order nine.

## Main definitions

* `Knot.CassonGordon.Hex.capGluing`: the gluing data; `Knot.CassonGordon.Hex.Closed`: the space.

## Main results

* `Knot.CassonGordon.Hex.inl_endMap`: the two coordinate systems agree.
* The manifold, Hausdorff, compactness and action instances.
* `Knot.CassonGordon.Hex.exists_orientation_closed`: the orientation, standard on the torus part,
  preserved by the group.
-/

open Set Filter Topology Complex Function Metric
open scoped Real Manifold ContDiff
open Manifold (FlatTorus polar)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

instance : Nonempty SlopeDomain :=
  ⟨⟨0, mem_slopeDomain.2 (.inl (funext fun _ => rfl))⟩⟩

/-- The parameters as an open subset. -/
def paramOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) := ⟨Param, isOpen_param⟩

/-- The ends, in the torus part. -/
def endMap (j : ZMod 3) (y : paramOpens) : SlopeDomain :=
  ⟨endPoint j y, mem_slopeDomain_of_slope_ne_zero (by
    rw [slope_base_endPoint j y.2]
    exact inv_ne_zero (slopeParam_ne_zero y.2))⟩

/-- The caps, in coordinates. -/
def capMap (j : ZMod 3) (y : paramOpens) : Cap := ⟨capPoint j y, capPoint_mem j y.2⟩

theorem isLocalDiffeomorph_endMap (j : ZMod 3) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (endMap j) := fun y =>
  Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val SlopeDomain _)
    (IsLocalDiffeomorphAt.comp (𝓡 4) (FlatTorus 4)
      (Manifold.isLocalDiffeomorph_subtype_val paramOpens y)
      (isLocalDiffeomorphAt_endPoint j y.2))

theorem isLocalDiffeomorph_capMap (j : ZMod 3) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (capMap j) := fun y =>
  Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val Cap _)
    (IsLocalDiffeomorphAt.comp (𝓡 4) (FlatTorus 4)
      (Manifold.isLocalDiffeomorph_subtype_val paramOpens y)
      (isLocalDiffeomorphAt_capPoint j y.2))

theorem endMap_eq_iff {j j' : ZMod 3} {y y' : paramOpens} :
    endMap j y = endMap j' y' ↔ capMap j y = capMap j' y' :=
  ⟨fun h => Subtype.ext ((capPoint_eq_iff y.2 y'.2).2
      ((endPoint_eq_iff y.2 y'.2).1 (congrArg Subtype.val h))),
    fun h => Subtype.ext ((endPoint_eq_iff y.2 y'.2).2
      ((capPoint_eq_iff y.2 y'.2).1 (congrArg Subtype.val h)))⟩

/-- The ends of the torus part. -/
def endRegion : TopologicalSpace.Opens SlopeDomain :=
  ⟨{a | capRadius⁻¹ < ‖slope (base (a : FlatTorus 4))‖},
    isOpen_lt continuous_const contMDiff_slope_base.continuous.norm⟩

theorem endMap_mem (j : ZMod 3) (y : paramOpens) : endMap j y ∈ endRegion :=
  slope_base_endPoint_gt j y.2

theorem exists_endMap {a : SlopeDomain} (ha : a ∈ endRegion) : ∃ j y, endMap j y = a := by
  obtain ⟨j, y, hy, h⟩ := exists_endPoint ha
  exact ⟨j, ⟨y, hy⟩, Subtype.ext h⟩

open Classical in
/-- The gluing map; off the ends it is a fixed point of the caps. -/
def capSigma (a : SlopeDomain) : Cap :=
  if h : ∃ p : ZMod 3 × paramOpens, endMap p.1 p.2 = a then
    capMap (Classical.choose h).1 (Classical.choose h).2
  else ⟨proj 0, mem_cap.2 ⟨0, 0, by simp [offset, Complex.norm_def, Complex.normSq], rfl⟩⟩

theorem capSigma_endMap (j : ZMod 3) (y : paramOpens) :
    capSigma (endMap j y) = capMap j y := by
  have h : ∃ p : ZMod 3 × paramOpens, endMap p.1 p.2 = endMap j y := ⟨(j, y), rfl⟩
  rw [capSigma, dif_pos h]
  exact endMap_eq_iff.1 (Classical.choose_spec h)

theorem isLocalDiffeomorphAt_capSigma {a : SlopeDomain} (ha : a ∈ endRegion) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ capSigma a := by
  obtain ⟨j, y, rfl⟩ := exists_endMap ha
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_endMap j y)
    (isLocalDiffeomorph_capMap j y) (Eventually.of_forall fun z => capSigma_endMap j z)

theorem injOn_capSigma : InjOn capSigma endRegion := by
  intro a ha b hb h
  obtain ⟨j, y, rfl⟩ := exists_endMap ha
  obtain ⟨j', y', rfl⟩ := exists_endMap hb
  rw [capSigma_endMap, capSigma_endMap] at h
  exact endMap_eq_iff.2 h

theorem exists_capGluing : ∃ D : Manifold.OpenGluing SlopeDomain Cap, D.U = endRegion ∧
    (D.V : Set Cap) = capSigma '' endRegion ∧ D.σ = capSigma ∧ D.IsSmooth (𝓡 4) ∞ :=
  Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt endRegion capSigma injOn_capSigma
    fun _ ha => isLocalDiffeomorphAt_capSigma ha

/-- **The gluing.** -/
def capGluing : Manifold.OpenGluing SlopeDomain Cap := Classical.choose exists_capGluing

theorem capGluing_U : capGluing.U = endRegion := (Classical.choose_spec exists_capGluing).1

theorem capGluing_σ : capGluing.σ = capSigma := (Classical.choose_spec exists_capGluing).2.2.1

theorem isSmooth_capGluing : capGluing.IsSmooth (𝓡 4) ∞ :=
  (Classical.choose_spec exists_capGluing).2.2.2

theorem mem_capGluing_V {q : Cap} : q ∈ capGluing.V ↔ capOffset q ≠ 0 := by
  have hV : (capGluing.V : Set Cap) = capSigma '' endRegion :=
    (Classical.choose_spec exists_capGluing).2.1
  rw [← SetLike.mem_coe, hV]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, y, rfl⟩ := exists_endMap ha
    rw [capSigma_endMap, capMap, capOffset_capPoint j y.2, ← norm_pos_iff,
      Manifold.norm_polar _ y.2.1.le]
    exact y.2.1
  · intro h
    obtain ⟨j, y, hy, h'⟩ := exists_capPoint h
    exact ⟨endMap j ⟨y, hy⟩, endMap_mem _ _, by rw [capSigma_endMap]; exact Subtype.ext h'⟩

/-- **The glued space.** -/
abbrev Closed : Type := capGluing.Space

instance : IsManifold (𝓡 4) ∞ Closed := Manifold.OpenGluing.isManifold isSmooth_capGluing

/-- The two coordinate systems agree. -/
theorem inl_endMap (j : ZMod 3) (y : paramOpens) :
    capGluing.inl (endMap j y) = capGluing.inr (capMap j y) :=
  capGluing.inl_eq_inr_iff.2
    ⟨capGluing_U ▸ endMap_mem j y, by rw [capGluing_σ, capSigma_endMap]⟩

/-- The radial coordinate at a glued pair. -/
theorem norm_capOffset_σ {a : SlopeDomain} (ha : a ∈ capGluing.U) :
    8 * capRadius * ‖capOffset (capGluing.σ a)‖ = ‖slope (base (a : FlatTorus 4))‖⁻¹ := by
  rw [capGluing_U] at ha
  obtain ⟨j, y, rfl⟩ := exists_endMap ha
  rw [capGluing_σ, capSigma_endMap, capMap, capOffset_capPoint j y.2,
    Manifold.norm_polar _ y.2.1.le, endMap, slope_base_endPoint j y.2, norm_inv, inv_inv,
    norm_slopeParam y.2]

instance : T2Space Closed := by
  refine capGluing.t2Space fun a q ha hq => ?_
  have hR := capRadius_pos
  rw [capGluing_U] at ha
  rw [mem_capGluing_V, not_not] at hq
  have ha' : ‖slope (base (a : FlatTorus 4))‖ ≤ capRadius⁻¹ := not_lt.1 ha
  refine ⟨{a' : SlopeDomain | ‖slope (base (a' : FlatTorus 4))‖ < 2 / capRadius},
    {q' : Cap | ‖capOffset q'‖ < 1 / 16},
    isOpen_lt contMDiff_slope_base.continuous.norm continuous_const,
    isOpen_lt contMDiff_capOffset.continuous.norm continuous_const, ?_,
    show ‖capOffset q‖ < 1 / 16 by rw [hq, norm_zero]; norm_num, fun a' ha1 ha2 hb => ?_⟩
  · show ‖slope (base (a : FlatTorus 4))‖ < 2 / capRadius
    exact ha'.trans_lt (by rw [← one_div]; gcongr; norm_num)
  · have h := norm_capOffset_σ ha2
    rw [capGluing_U] at ha2
    have hs : 0 < ‖slope (base (a' : FlatTorus 4))‖ := (inv_pos.2 hR).trans ha2
    have h1 : 8 * capRadius * ‖capOffset (capGluing.σ a')‖ < capRadius / 2 := by
      have : ‖capOffset (capGluing.σ a')‖ < 1 / 16 := hb
      nlinarith
    rw [h] at h1
    have h2 : ‖slope (base (a' : FlatTorus 4))‖ < 2 / capRadius := ha1
    have h3 := (inv_lt_inv₀ (by positivity) hs).2 h2
    rw [inv_div] at h3
    linarith

instance : CompactSpace Closed := by
  have hR := capRadius_pos
  refine capGluing.compactSpace (isCompact_slope_le (2 / capRadius))
    (isCompact_capCore (ρ := 1 / 16) (by norm_num)) (fun a => ?_) fun q => ?_
  · by_cases h : ‖slope (base (a : FlatTorus 4))‖ ≤ 2 / capRadius
    · exact .inl h
    · rw [not_le] at h
      have hU : a ∈ capGluing.U := by
        rw [capGluing_U]
        refine lt_trans (by rw [← one_div]; gcongr; norm_num) h
      refine .inr ⟨hU, ?_⟩
      show ‖capOffset (capGluing.σ a)‖ ≤ 1 / 16
      have h1 := norm_capOffset_σ hU
      have h2 := (inv_lt_inv₀ ((div_pos two_pos hR).trans h) (div_pos two_pos hR)).2 h
      rw [← h1, inv_div] at h2
      nlinarith
  · by_cases h : ‖capOffset q‖ ≤ 1 / 16
    · exact .inl h
    · rw [not_le] at h
      have hV : q ∈ capGluing.V := mem_capGluing_V.2 (norm_pos_iff.1 (lt_trans (by norm_num) h))
      refine .inr ⟨hV, ?_⟩
      show ‖slope (base (capGluing.τ q : FlatTorus 4))‖ ≤ 2 / capRadius
      have h1 := norm_capOffset_σ (capGluing.τ_mem q hV)
      rw [capGluing.σ_τ q hV] at h1
      rw [← inv_inv ‖slope _‖, ← h1, ← inv_div capRadius 2]
      exact inv_anti₀ (by positivity) (by nlinarith)

theorem smul_endMap (g : Multiplicative Deck) (j : ZMod 3) (y : paramOpens) :
    ∃ y' : paramOpens, g • endMap j y = endMap (g.toAdd.2 + j) y' ∧
      g • capMap j y = capMap (g.toAdd.2 + j) y' := by
  set i := g.toAdd.1
  set l := g.toAdd.2
  let y' : EuclideanSpace ℝ (Fin 4) :=
    y + !₂[0, 0, (i.val : ℝ) / 3, (l.val : ℝ) / 3]
  have hy' : y' ∈ Param := by
    have h : y'.ofLp 0 = (y : EuclideanSpace ℝ (Fin 4)) 0 := by simp [y']
    exact ⟨h ▸ y.2.1, h ▸ y.2.2⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ,
      (j.val : ℝ) / 3 + (l.val : ℝ) / 3 - ((l + j).val : ℝ) / 3 = n := by
    rw [add_comm l j]
    rcases coe_third_add j l with h | h
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  refine ⟨⟨y', hy'⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · show deck₄ g.toAdd (endPoint j y) = endPoint (l + j) y'
    rw [endPoint, endPoint, deck₄_deck₄,
      show g.toAdd + (0, j) = ((0, l + j) : Deck) + (i, 0) by simp [i, l, Prod.ext_iff],
      ← deck₄_deck₄]
    congr 1
    set z := (y : EuclideanSpace ℝ (Fin 4)) - shiftVector j
    set z' := y' - shiftVector (l + j)
    have h0 : z' 0 = z 0 := by simp [z, z', y', shiftVector]
    have h1 : z' 1 = z 1 := by simp [z, z', y', shiftVector]
    have h2 : z' 2 = z 2 + (i.val : ℝ) / 3 := by simp [z, z', y', shiftVector]
    have h3 : z' 3 = z 3 + n := by
      simp [z, z', y', shiftVector, -ZMod.natCast_val]
      linarith
    have hu : slopeParam z' = slopeParam z := by
      simp only [slopeParam, polar, h0, h3]
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
      push_cast
      ring
    rw [deck₄, base_endLift, fibre_endLift, ← join₄_fibre_base (proj (endLift z')), base_endLift,
      fibre_endLift, hu]
    simp only [deck, ZMod.val_zero, iterate_zero_apply, zero_smul, add_zero]
    congr 1
    have hi : (i.val • cusp : FlatTorus 2) =
        proj (!₂[2 * (i.val : ℝ) / 3, (i.val : ℝ) / 3] : Plane) := by
      induction i.val with
      | zero =>
        rw [zero_nsmul, ← Manifold.FlatTorus.proj_zero]
        exact congrArg proj (PiLp.ext fun k => by fin_cases k <;> simp)
      | succ m ih =>
        rw [add_nsmul, one_nsmul, ih, cusp, ← Manifold.FlatTorus.proj_add]
        exact congrArg proj (PiLp.ext fun k => by fin_cases k <;> simp <;> ring)
    rw [hi, ← Manifold.FlatTorus.proj_add]
    exact congrArg proj (PiLp.ext fun k => by fin_cases k <;> (simp [h1, h2]; try ring))
  · show capAct g.toAdd (capPoint j y) = capPoint (l + j) y'
    rw [capAct, capPoint, capPoint, Manifold.FlatTorus.addDiffeo_apply,
      ← Manifold.FlatTorus.proj_add, Manifold.FlatTorus.proj_eq_proj_iff]
    intro k
    fin_cases k
    · exact ⟨-n, by simp [capLift, capVector, y', i, l, -ZMod.natCast_val] at *; linarith⟩
    all_goals exact ⟨0, by simp [capLift, capVector, y', i, l, -ZMod.natCast_val] <;> ring⟩

theorem isEquivariantGluing :
    _root_.CassonGordon.IsEquivariantGluing (Multiplicative Deck) capGluing where
  smul_mem g a ha := by
    rw [capGluing_U] at ha ⊢
    obtain ⟨j, y, rfl⟩ := exists_endMap ha
    obtain ⟨y', h, -⟩ := smul_endMap g j y
    exact h ▸ endMap_mem _ _
  σ_smul g a ha := by
    rw [capGluing_U] at ha
    obtain ⟨j, y, rfl⟩ := exists_endMap ha
    obtain ⟨y', h, h'⟩ := smul_endMap g j y
    rw [capGluing_σ, h, capSigma_endMap, capSigma_endMap, h']

instance : MulAction (Multiplicative Deck) Closed :=
  _root_.CassonGordon.gluedAction isEquivariantGluing

theorem smul_inl (g : Multiplicative Deck) (a : SlopeDomain) :
    g • capGluing.inl a = capGluing.inl (g • a) := rfl

theorem smul_inr (g : Multiplicative Deck) (q : Cap) :
    g • capGluing.inr q = capGluing.inr (g • q) :=
  _root_.CassonGordon.gluedSMul_inr isEquivariantGluing g q

theorem contMDiff_smul_closed (g : Multiplicative Deck) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : Closed → Closed) :=
  Manifold.OpenGluing.contMDiff_desc isSmooth_capGluing
    (g := fun q : Cap => capGluing.inr (g • q))
    (fun a ha => capGluing.inl_eq_inr_iff.2
      ⟨isEquivariantGluing.smul_mem g a ha, isEquivariantGluing.σ_smul g a ha⟩)
    ((Manifold.OpenGluing.contMDiff_inl isSmooth_capGluing).comp (contMDiff_smul_slopeDomain g))
    ((Manifold.OpenGluing.contMDiff_inr isSmooth_capGluing).comp (contMDiff_smul_cap g))

instance : ContinuousConstSMul (Multiplicative Deck) Closed :=
  ⟨fun g => (contMDiff_smul_closed g).continuous⟩

/-! ### Orientation -/

/-- A translation of Euclidean space keeps either orientation. -/
theorem preservesAt_sub {o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (ho : o = Manifold.Orientation.euclidean 4 ∨ o = -Manifold.Orientation.euclidean 4)
    (v y : EuclideanSpace ℝ (Fin 4)) : o.PreservesAt o (fun z => z - v) y := by
  have h : (fun z : EuclideanSpace ℝ (Fin 4) => z - v) = fun z => -v + z :=
    funext fun z => (neg_add_eq_sub v z).symm
  rw [h]
  rcases ho with rfl | rfl
  · exact Manifold.Orientation.euclidean_preserves_add_left _ y
  · exact (Manifold.Orientation.euclidean_preserves_add_left _ y).neg_neg

/-- A translation of the torus keeps either orientation. -/
theorem preservesAt_addDiffeo {o : Manifold.Orientation (𝓡 4) (FlatTorus 4)}
    (ho : o = FlatTorus.orientation 4 ∨ o = -FlatTorus.orientation 4) (v q : FlatTorus 4) :
    o.PreservesAt o (Manifold.FlatTorus.addDiffeo v) q := by
  rcases ho with rfl | rfl
  · exact Manifold.FlatTorus.preserves_addDiffeo _ _
  · exact (Manifold.FlatTorus.preserves_addDiffeo _ _).neg_neg

/-- One sign on the parameters and one on the caps fit all the coordinates. -/
theorem exists_coordinate_orientations :
    ∃ (oP : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (oC : Manifold.Orientation (𝓡 4) (FlatTorus 4)),
      ∀ j, ∀ y ∈ Param, oP.PreservesAt (FlatTorus.orientation 4) (endPoint j) y ∧
        oP.PreservesAt oC (capPoint j) y ∧
        (oC = FlatTorus.orientation 4 ∨ oC = -FlatTorus.orientation 4) := by
  have hf : ∀ y ∈ Param, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (fun z => proj (endLift z)) y := fun y hy =>
    IsLocalDiffeomorphAt.comp (𝓡 4) (FlatTorus 4) (isLocalDiffeomorphAt_endLift hy)
      (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _)
  obtain ⟨oP, hoP, hP⟩ : ∃ oP, (oP = Manifold.Orientation.euclidean 4 ∨
      oP = -Manifold.Orientation.euclidean 4) ∧
      ∀ y ∈ Param, oP.PreservesAt (FlatTorus.orientation 4) (fun z => proj (endLift z)) y := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (Manifold.Orientation.euclidean 4) (FlatTorus.orientation 4) (by simp) isPreconnected_param
      hf with h | h
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, fun y hy => (h y hy).of_neg_right⟩
  obtain ⟨oC, hoC, hC⟩ : ∃ oC, (oC = FlatTorus.orientation 4 ∨ oC = -FlatTorus.orientation 4) ∧
      ∀ y ∈ Param, oP.PreservesAt oC (capPoint 0) y := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg oP (FlatTorus.orientation 4)
      (by simp) isPreconnected_param (fun y hy => isLocalDiffeomorphAt_capPoint 0 hy) with h | h
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
  refine ⟨oP, oC, fun j y hy => ⟨?_, ?_, hoC⟩⟩
  · have hy' : y - shiftVector j ∈ Param := by simpa [Param, shiftVector] using hy
    have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (fun z => z - shiftVector j) y :=
      ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt
        (n := ∞) (by simp)
    exact (preservesAt_deck₄ _ _).comp ((hP _ hy').comp (f := fun z => z - shiftVector j)
      (preservesAt_sub hoP _ y)
      ((hf _ hy').mdifferentiableAt (by simp)) hd)
      ((contMDiff_deck₄ _).mdifferentiableAt (by simp))
      (((hf _ hy').mdifferentiableAt (by simp)).comp y hd)
  · have h : capPoint j = Manifold.FlatTorus.addDiffeo
        (proj (((j.val : ℝ) / 3) • EuclideanSpace.single 0 1)) ∘ capPoint 0 := by
      funext z
      rw [comp_apply, capPoint, capPoint, Manifold.FlatTorus.addDiffeo_apply,
        ← Manifold.FlatTorus.proj_add]
      exact congrArg proj (PiLp.ext fun i => by fin_cases i <;> simp [capLift])
    rw [h]
    exact (preservesAt_addDiffeo hoC _ _).comp (hC y hy)
      ((Manifold.FlatTorus.addDiffeo _).mdifferentiable (by simp) _)
      ((isLocalDiffeomorphAt_capPoint 0 hy).mdifferentiableAt (by simp))

/-- **The orientation of the glued space**: standard on the torus part, and preserved by the
group. -/
theorem exists_orientation_closed : ∃ oX : Manifold.Orientation (𝓡 4) Closed,
    ((FlatTorus.orientation 4).restrictOpens SlopeDomain).Preserves oX capGluing.inl ∧
      ∀ g : Multiplicative Deck, oX.Preserves oX (g • · : Closed → Closed) := by
  obtain ⟨oP, oC, h⟩ := exists_coordinate_orientations
  let oT := FlatTorus.orientation 4
  have hval : ∀ (U : TopologicalSpace.Opens (FlatTorus 4)) (x : U),
      MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : U → FlatTorus 4) x := fun U x =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hσ : ∀ a ∈ capGluing.U, (oT.restrictOpens SlopeDomain).PreservesAt
      (oC.restrictOpens Cap) capGluing.σ a := by
    rw [capGluing_U, capGluing_σ]
    intro a ha
    obtain ⟨j, y, rfl⟩ := exists_endMap ha
    obtain ⟨hE, hC, -⟩ := h j y y.2
    have hv : MDifferentiableAt (𝓡 4) (𝓡 4)
        (Subtype.val : paramOpens → EuclideanSpace ℝ (Fin 4)) y :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have hjd := (isLocalDiffeomorph_endMap j y).mdifferentiableAt (n := ∞) (by simp)
    have h1 : (oP.restrictOpens paramOpens).PreservesAt (oT.restrictOpens SlopeDomain)
        (endMap j) y :=
      Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (oT.restrictOpens_preserves SlopeDomain _)
        (hE.comp (oP.restrictOpens_preserves paramOpens y)
          ((isLocalDiffeomorphAt_endPoint j y.2).mdifferentiableAt (by simp)) hv)
        (hval _ _) hjd
    have h2 : (oP.restrictOpens paramOpens).PreservesAt (oC.restrictOpens Cap) (capMap j) y :=
      Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (oC.restrictOpens_preserves Cap _)
        (hC.comp (oP.restrictOpens_preserves paramOpens y)
          ((isLocalDiffeomorphAt_capPoint j y.2).mdifferentiableAt (by simp)) hv)
        (hval _ _) ((isLocalDiffeomorph_capMap j y).mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.of_comp_right h1 ?_
      ((isLocalDiffeomorphAt_capSigma ha).mdifferentiableAt (by simp)) hjd
    exact h2.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (capSigma_endMap j z).symm)
  obtain ⟨oX, hl, hr⟩ := Manifold.OpenGluing.exists_orientation
    (show capGluing.IsSmooth (𝓡 4) 1 from ⟨fun x hx => (isSmooth_capGluing.1 x hx).of_le (by simp),
      fun y hy => (isSmooth_capGluing.2 y hy).of_le (by simp)⟩)
    (oT.restrictOpens SlopeDomain) (oC.restrictOpens Cap) hσ
  refine ⟨oX, hl, fun g p => ?_⟩
  have hgd : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) (g • · : Closed → Closed) x := fun x =>
    (contMDiff_smul_closed g).mdifferentiableAt (by simp)
  have hil : ∀ a, MDifferentiableAt (𝓡 4) (𝓡 4) capGluing.inl a := fun a =>
    (Manifold.OpenGluing.contMDiff_inl isSmooth_capGluing).mdifferentiableAt (by simp)
  have hir : ∀ a, MDifferentiableAt (𝓡 4) (𝓡 4) capGluing.inr a := fun a =>
    (Manifold.OpenGluing.contMDiff_inr isSmooth_capGluing).mdifferentiableAt (by simp)
  obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
  · have hA : (oT.restrictOpens SlopeDomain).PreservesAt (oT.restrictOpens SlopeDomain)
        (g • · : SlopeDomain → SlopeDomain) a :=
      Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (oT.restrictOpens_preserves SlopeDomain _)
        ((preservesAt_deck₄ _ _).comp (oT.restrictOpens_preserves SlopeDomain a)
          ((contMDiff_deck₄ _).mdifferentiableAt (by simp)) (hval _ _))
        (hval _ _) ((contMDiff_smul_slopeDomain g).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.PreservesAt.of_semiconj hA (hl a) (hl _)
      (smul_inl g)
      ((contMDiff_smul_slopeDomain g).mdifferentiableAt (by simp)) (hil a) (hil _) (hgd _) :)
  · have hoC := (h 0 !₂[1 / 16, 0, 0, 0] ⟨by simp, by simp; norm_num⟩).2.2
    have hA : (oC.restrictOpens Cap).PreservesAt (oC.restrictOpens Cap)
        (g • · : Cap → Cap) q :=
      Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (oC.restrictOpens_preserves Cap _)
        ((preservesAt_addDiffeo hoC _ _).comp (oC.restrictOpens_preserves Cap q)
          ((contMDiff_capAct _).mdifferentiableAt (by simp)) (hval _ _))
        (hval _ _) ((contMDiff_smul_cap g).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.PreservesAt.of_semiconj hA (hr q) (hr _)
      (smul_inr g)
      ((contMDiff_smul_cap g).mdifferentiableAt (by simp)) (hir q) (hir _) (hgd _) :)

end Knot.CassonGordon.Hex

end
