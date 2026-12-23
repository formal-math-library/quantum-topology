/-
Flat charts along the strands of a closed braid, and their meridians in the Artin presentation.
-/
import Canon.Lemmas.BranchedCover.FlatChart
import Canon.Lemmas.Braid.ClosedBraidPeripheral
import Canon.Lemmas.FundamentalGroup.CircleTrivial
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The meridians of a closed braid

The closed braid `L` of a non-empty word `w` on `n` strands is flat along each of its strands:
the maps of the plane that follow the braid (`Braid.Straighten.wordMap`, and
`Braid.Straighten.seam` near the depth where the bottom of the braid is glued to its top) carry
a small disc about the slot `k`, at every depth, to a disc about the point of the strand, and
winding these discs around the axis gives an open embedding of the product of the plane and the
line in space under which the closed braid is the axis.  Two such flat charts for every slot,
one for the depths between `0` and the length of `w` and one around the depth `0`, cover `L`.

In both charts the meridian is the slice at the depth `1 / 4` of a small circle of the page about
the slot `k`, and the presentation of the group of `L` by the Artin relators of `w`
(`Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_slice`) carries the generator `x_k` to the
class of this slice, closed up by an arc of the page from its base point
(`Braid.Straighten.cocycle_slotCircle`).  Hence every meridian, carried to the base point along
any path, is conjugate to a generator.

## Main results

* `BranchedCover.FlatChart.exists_source_eq_range`: an open embedding of `ℂ × ℝ` under which a
  set corresponds to the axis is the inverse of a flat chart of the set.
* `FundamentalGroup.isConj_fundamentalGroupMulEquivOfPath`: the classes of one loop carried to a
  point along two paths are conjugate.
* `Braid.Straighten.exists_flatChart_cylMap_comp`: a flat chart from a family of homeomorphisms
  of the plane, wound around the axis.
* `Braid.IsClosedBraid.exists_flatChart_strand`: the two flat charts along a strand.
* `Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_flatChart`: the closed braid is covered by
  finitely many flat charts, whose meridians are conjugate to the generators of the Artin
  presentation of its group.
-/

open Set Topology unitInterval
open scoped Manifold

namespace BranchedCover.FlatChart

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-- An open embedding of `ℂ × ℝ` under which the points of `B` are those of the axis is the
inverse of a flat chart of `B`: the domain of the chart is the image of the embedding, and the
point with the coordinates `(exp (i θ), 0)` is the image of this point. -/
theorem exists_source_eq_range (G : ℂ × ℝ → X) (hG : IsOpenEmbedding G)
    (h : ∀ y : ℂ × ℝ, G y ∈ B ↔ y.1 = 0) :
    ∃ c : FlatChart X B, c.source = range G ∧
      ∀ θ : ℝ, (c.circlePt θ : X) = G (Complex.exp (θ * Complex.I), 0) :=
  ⟨{ source := range G
     isOpen_source := hG.isOpen_range
     toHomeomorph := hG.isEmbedding.toHomeomorph.symm
     mem_iff := fun x => by
       have hx : G (hG.isEmbedding.toHomeomorph.symm x) = x :=
         congrArg Subtype.val (hG.isEmbedding.toHomeomorph.apply_symm_apply x)
       rw [← h, hx] }, rfl, fun _ => rfl⟩

end BranchedCover.FlatChart

namespace FundamentalGroup

variable {Y : Type*} [TopologicalSpace Y]

/-- The classes of one loop, given at two base points that are equal, carried to a point `x`
along any two paths, are conjugate. -/
theorem isConj_fundamentalGroupMulEquivOfPath {b b' x : Y} (μ : Path b b) (μ' : Path b' b')
    (h : ∀ t, μ t = μ' t) (γ : Path b x) (γ' : Path b' x) :
    IsConj (fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk μ)))
      (fundamentalGroupMulEquivOfPath γ' (fromPath (Path.Homotopic.Quotient.mk μ'))) := by
  have hb : b = b' := by simpa using h 0
  subst hb
  have hμ : μ = μ' := Path.ext (funext h)
  subst hμ
  have key := fundamentalGroupMulEquivOfPath_symm_eq_conj γ.symm γ'.symm
    (fromPath (Path.Homotopic.Quotient.mk μ))
  rw [Path.symm_symm, Path.symm_symm, MulAut.conj_apply] at key
  exact isConj_iff.2 ⟨_, key.symm⟩

end FundamentalGroup

namespace Braid.Straighten

/-- An open interval of the line is the image of the line under an open embedding, which can be
chosen to carry `0` to a given point of the interval. -/
theorem exists_isOpenEmbedding_range_eq_Ioo {a b s : ℝ} (ha : a < s) (hb : s < b) :
    ∃ f : ℝ → ℝ, IsOpenEmbedding f ∧ range f = Ioo a b ∧ f 0 = s := by
  have hab : a < b := ha.trans hb
  -- the affine map of the interval from `-1` to `1` onto the interval from `a` to `b`
  let A : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ ((b - a) / 2) (by linarith)).trans
    (Homeomorph.addLeft ((a + b) / 2))
  have hA : ∀ y, A y = (a + b) / 2 + (b - a) / 2 * y := fun y => rfl
  let f' : ℝ → ℝ := fun t => A (Homeomorph.unitBall t : Metric.ball (0 : ℝ) 1)
  have hf' : IsOpenEmbedding f' :=
    A.isOpenEmbedding.comp (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
      Homeomorph.unitBall.isOpenEmbedding)
  have hr : range f' = Ioo a b := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      have h1 := (Homeomorph.unitBall t : Metric.ball (0 : ℝ) 1).2
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h1
      change A _ ∈ Ioo a b
      rw [hA]
      constructor <;> nlinarith [h1.1, h1.2]
    · intro hy
      have h1 : (2 * y - a - b) / (b - a) ∈ Metric.ball (0 : ℝ) 1 := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt, lt_div_iff₀ (by linarith),
          div_lt_iff₀ (by linarith)]
        constructor <;> linarith [hy.1, hy.2]
      refine ⟨Homeomorph.unitBall.symm ⟨_, h1⟩, ?_⟩
      change A (Homeomorph.unitBall (Homeomorph.unitBall.symm ⟨_, h1⟩) : Metric.ball (0 : ℝ) 1) = y
      rw [Homeomorph.apply_symm_apply, hA]
      have hba : b - a ≠ 0 := by linarith
      field_simp
      ring
  obtain ⟨t₀, ht₀⟩ : s ∈ range f' := hr ▸ ⟨ha, hb⟩
  refine ⟨fun t => f' (t₀ + t), hf'.comp (Homeomorph.addLeft t₀).isOpenEmbedding, ?_, ?_⟩
  · rw [← hr]
    exact (Homeomorph.addLeft t₀).surjective.range_comp f'
  · show f' (t₀ + 0) = s
    rw [add_zero, ht₀]

/-- A small disc about a point `c` of the plane is the image of the plane under an open
embedding that carries `0` to `c` and the unit circle to a circle about `c`, run through
from the point below `c`. -/
theorem exists_isOpenEmbedding_disc (c : ℂ) :
    ∃ (β : ℂ → ℂ) (δ : ℝ), IsOpenEmbedding β ∧ β 0 = c ∧ (∀ z, ‖β z - c‖ < 1 / 8) ∧ 0 < δ ∧
      δ ≤ 1 / 8 ∧ ∀ θ : ℝ, β (Complex.exp (θ * Complex.I)) =
        c - δ * Complex.I * Complex.exp (θ * Complex.I) := by
  have hκ : (-(Complex.I) * ((1 / 8 : ℝ) : ℂ)) ≠ 0 := by
    simp
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ _ hκ).trans (Homeomorph.addLeft c)
  have hA : ∀ y, A y = c + -(Complex.I) * ((1 / 8 : ℝ) : ℂ) * y := fun y => rfl
  let β : ℂ → ℂ := fun z => A (Homeomorph.unitBall z : Metric.ball (0 : ℂ) 1)
  have hβ : ∀ z, β z = c + -(Complex.I) * ((1 / 8 : ℝ) : ℂ) *
      (Homeomorph.unitBall z : Metric.ball (0 : ℂ) 1) := fun z => rfl
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine ⟨β, (Real.sqrt 2)⁻¹ / 8, A.isOpenEmbedding.comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding),
    ?_, fun z => ?_, by positivity, ?_, fun θ => ?_⟩
  · rw [hβ, Homeomorph.coe_unitBall_apply_zero, mul_zero, add_zero]
  · have h1 := (Homeomorph.unitBall z : Metric.ball (0 : ℂ) 1).2
    rw [mem_ball_zero_iff] at h1
    rw [hβ, add_sub_cancel_left, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg ((Homeomorph.unitBall z : Metric.ball (0 : ℂ) 1) : ℂ)]
  · have h3 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
    linarith
  · have hn : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    rw [hβ, Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, hn]
    have h4 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
    rw [h4, Complex.real_smul]
    push_cast
    ring

variable {n : ℕ}

/-- A family of homeomorphisms of the plane that preserve the half-plane of the points of real
part less than `n`, applied to the image of an open embedding of the plane in this half-plane at
the depths given by an open embedding of the line in an interval of length `m`, and followed by
the winding map, is an open embedding of the product of the plane and the line. -/
theorem isOpenEmbedding_cylMap_comp_prod {m : ℝ} (hm : 0 < m) {Φ Φ' : ℝ → ℂ → ℂ}
    (hΦ : Continuous fun x : ℝ × ℂ => Φ x.1 x.2) (hΦ' : Continuous fun x : ℝ × ℂ => Φ' x.1 x.2)
    (h₁ : ∀ s p, Φ' s (Φ s p) = p) (h₂ : ∀ s p, Φ s (Φ' s p) = p)
    (hre : ∀ s p, (Φ s p).re < n ↔ p.re < n) {a : ℝ} {β : ℂ → ℂ} {f : ℝ → ℝ}
    (hβ : IsOpenEmbedding β) (hf : IsOpenEmbedding f) (hβre : ∀ z, (β z).re < n)
    (hfm : ∀ t, f t ∈ Ioo a (a + m)) :
    IsOpenEmbedding fun x : ℂ × ℝ => cylMap n m (Φ (f x.2) (β x.1), f x.2) := by
  let H : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun x => (Φ x.2 x.1, x.2)
      invFun := fun x => (Φ' x.2 x.1, x.2)
      left_inv := fun x => Prod.ext (h₁ _ _) rfl
      right_inv := fun x => Prod.ext (h₂ _ _) rfl
      continuous_toFun := (hΦ.comp continuous_swap).prodMk continuous_snd
      continuous_invFun := (hΦ'.comp continuous_swap).prodMk continuous_snd }
  let Ψ : ℂ × ℝ → {p : ℂ // p.re < n} × Ioo a (a + m) := fun x =>
    (⟨Φ (f x.2) (β x.1), (hre _ _).2 (hβre x.1)⟩, ⟨f x.2, hfm x.2⟩)
  have hΨ : IsOpenEmbedding Ψ := by
    have hι : IsOpenEmbedding
        (Prod.map Subtype.val Subtype.val : {p : ℂ // p.re < n} × Ioo a (a + m) → ℂ × ℝ) :=
      (isOpen_lt Complex.continuous_re continuous_const).isOpenEmbedding_subtypeVal.prodMap
        isOpen_Ioo.isOpenEmbedding_subtypeVal
    refine IsOpenEmbedding.of_comp Ψ hι ?_
    exact H.isOpenEmbedding.comp (hβ.prodMap hf)
  exact (isOpenEmbedding_cylMap hm a).comp hΨ

/-- **A flat chart from a family of homeomorphisms of the plane.**  Let the maps `Φ s` be
homeomorphisms of the plane, continuous in the depth `s`, that preserve the half-plane of the
points of real part less than `n`, and `β` an open embedding of the plane in this half-plane.
If, at the depths `s` of an interval of length at most `m`, the point of `β z` under `Φ s`,
wound around the axis, lies in `B` exactly for `z = 0`, then these points, for all `z` and
all depths of the interval, form the domain of a flat chart of `B`, in which the image of the
unit circle under `β` at a chosen depth `s₀` of the interval is the circle of the meridian. -/
theorem exists_flatChart_cylMap_comp {m : ℝ} (hm : 0 < m)
    {B : Set (EuclideanSpace ℝ (Fin 3))} {Φ Φ' : ℝ → ℂ → ℂ}
    (hΦ : Continuous fun x : ℝ × ℂ => Φ x.1 x.2) (hΦ' : Continuous fun x : ℝ × ℂ => Φ' x.1 x.2)
    (h₁ : ∀ s p, Φ' s (Φ s p) = p) (h₂ : ∀ s p, Φ s (Φ' s p) = p)
    (hre : ∀ s p, (Φ s p).re < n ↔ p.re < n) {a b s₀ : ℝ} (ha : a < s₀) (hb : s₀ < b)
    (hab : b ≤ a + m) {β : ℂ → ℂ} (hβ : IsOpenEmbedding β) (hβre : ∀ z, (β z).re < n)
    (hB : ∀ s ∈ Ioo a b, ∀ z, cylMap n m (Φ s (β z), s) ∈ B ↔ z = 0) :
    ∃ c : BranchedCover.FlatChart (EuclideanSpace ℝ (Fin 3)) B,
      (∀ s ∈ Ioo a b, ∀ z, cylMap n m (Φ s (β z), s) ∈ c.source) ∧
      ∀ θ : ℝ, (c.circlePt θ : EuclideanSpace ℝ (Fin 3)) =
        cylMap n m (Φ s₀ (β (Complex.exp (θ * Complex.I))), s₀) := by
  obtain ⟨f, hf, hfr, hf0⟩ := exists_isOpenEmbedding_range_eq_Ioo ha hb
  have hfI : ∀ t, f t ∈ Ioo a b := fun t => hfr ▸ mem_range_self t
  have hfm : ∀ t, f t ∈ Ioo a (a + m) := fun t => ⟨(hfI t).1, (hfI t).2.trans_le hab⟩
  have hG := isOpenEmbedding_cylMap_comp_prod hm hΦ hΦ' h₁ h₂ hre hβ hf hβre hfm
  obtain ⟨c, hcs, hcc⟩ :=
    BranchedCover.FlatChart.exists_source_eq_range _ hG fun y => hB _ (hfI y.2) y.1
  refine ⟨c, fun s hs z => ?_, fun θ => ?_⟩
  · obtain ⟨t, rfl⟩ : s ∈ range f := hfr ▸ hs
    rw [hcs]
    exact ⟨(z, t), rfl⟩
  · rw [hcc, hf0]

/-- **Flat charts along a strand of a closed braid.**  For the closed braid `L` of a non-empty
word `w` and a slot `k` there are two flat charts of `L`, one containing the points of the
strand that starts at `k` at the depths strictly between `0` and the length of `w`, the other
one its point at the depth `0`, in both of which the circle of the meridian is the slice at the
depth `1 / 4` of one circle of the page about `k`, of radius `δ` at most `1 / 8`, run through
from the point below `k`. -/
theorem _root_.Braid.IsClosedBraid.exists_flatChart_strand {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) (k : Fin n) :
    ∃ (c₀ c₁ : BranchedCover.FlatChart (EuclideanSpace ℝ (Fin 3)) L.carrier) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧
      (∀ s ∈ Ioo (0 : ℝ) w.length, cylMap n w.length (strand w k s, s) ∈ c₀.source) ∧
      cylMap n w.length ((k.val : ℂ), 0) ∈ c₁.source ∧
      (∀ θ : ℝ, (c₀.circlePt θ : EuclideanSpace ℝ (Fin 3)) = cylMap n w.length
        (wordMap w (1 / 4) ((k.val : ℂ) - δ * Complex.I * Complex.exp (θ * Complex.I)), 1 / 4)) ∧
      ∀ θ : ℝ, (c₁.circlePt θ : EuclideanSpace ℝ (Fin 3)) = cylMap n w.length
        (wordMap w (1 / 4) ((k.val : ℂ) - δ * Complex.I * Complex.exp (θ * Complex.I)), 1 / 4) := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  obtain ⟨β, δ, hβ, hβ0, hβn, hδ, hδ8, hβc⟩ := exists_isOpenEmbedding_disc (k.val : ℂ)
  -- the disc lies in the half-plane and contains no slot but `k`
  have hβre : ∀ z, (β z).re < n := by
    intro z
    have h1 : (β z - (k.val : ℂ)).re ≤ ‖β z - (k.val : ℂ)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have h2 : (β z - (k.val : ℂ)).re = (β z).re - k.val := by simp
    have h3 : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith [hβn z]
  have hβint : ∀ (z : ℂ) (j : Fin n), β z = (j.val : ℂ) → z = 0 := by
    intro z j h
    have hjk : j = k := by
      by_contra hne
      have h3 : (1 : ℤ) ≤ |(j.val : ℤ) - k.val| :=
        Int.one_le_abs fun h0 => hne (Fin.ext (by omega))
      have h4 : (1 : ℝ) ≤ |(j.val : ℝ) - k.val| := by exact_mod_cast h3
      have h5 : ‖(j.val : ℂ) - (k.val : ℂ)‖ = |(j.val : ℝ) - k.val| := by
        rw [show (j.val : ℂ) - (k.val : ℂ) = (((j.val : ℝ) - k.val : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
      have h6 := hβn z
      rw [h, h5] at h6
      linarith
    subst hjk
    exact hβ.injective (h.trans hβ0.symm)
  -- the points of the closed braid in the two families
  have hmem₀ : ∀ s ∈ Ioo (0 : ℝ) w.length, ∀ z,
      cylMap n w.length (wordMap w s (β z), s) ∈ L.carrier ↔ z = 0 := by
    intro s hs z
    have hre : (wordMap w s (β z)).re < n := (wordMap_re_lt_iff w s _ n (by linarith)).2 (hβre z)
    rw [hL.cylMap_mem_carrier_iff hw hre hs.1.le hs.2.le]
    constructor
    · rintro ⟨j, hj⟩
      rw [← wordMap_natCast] at hj
      exact hβint z j (wordMap_injective w s hj)
    · rintro rfl
      exact ⟨k, by rw [hβ0, wordMap_natCast]⟩
  have hmem₁ : ∀ s ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ z,
      cylMap n w.length (seam w s (β z), s) ∈ L.carrier ↔ z = 0 := by
    intro s hs z
    have hre : (seam w s (β z)).re < n := (seam_re_lt_iff w s _ n (by linarith)).2 (hβre z)
    obtain hs0 | hs0 := le_total 0 s
    · rw [hL.cylMap_mem_carrier_iff hw hre hs0 (by linarith [hs.2]), seam_of_nonneg w hs0]
      constructor
      · rintro ⟨j, hj⟩
        rw [← wordMap_natCast] at hj
        exact hβint z j (wordMap_injective w s hj)
      · rintro rfl
        exact ⟨k, by rw [hβ0, wordMap_natCast]⟩
    · have h : cylMap n w.length (seam w s (β z), s) =
          cylMap n w.length (seam w s (β z), s + w.length) :=
        (cylMap_eq_iff (by linarith) hre hre).2 ⟨rfl, 1, by push_cast; ring⟩
      rw [h, hL.cylMap_mem_carrier_iff hw hre (by linarith [hs.1]) (by linarith),
        seam_of_nonpos w hs0]
      constructor
      · rintro ⟨j, hj⟩
        rw [← wordMap_natCast] at hj
        have hq : β z = ((strandPerm w j).val : ℂ) := by
          rw [← strand_length, ← wordMap_natCast, ← wordMap_injective w _ hj, wordMap_wordInv]
        exact hβint z _ hq
      · rintro rfl
        refine ⟨(strandPerm w).symm k, ?_⟩
        have h1 : wordMap w w.length (((strandPerm w).symm k).val : ℂ) = (k.val : ℂ) := by
          rw [wordMap_natCast, strand_length, Equiv.apply_symm_apply]
        rw [← wordMap_natCast, hβ0, ← h1, wordInv_wordMap]
  obtain ⟨c₀, hc₀s, hc₀c⟩ := exists_flatChart_cylMap_comp (B := L.carrier) (s₀ := 1 / 4)
    (by linarith : (0 : ℝ) < w.length) (continuous_wordMap_prod w) (continuous_wordInv_prod w)
    (wordInv_wordMap w) (wordMap_wordInv w) (fun s p => wordMap_re_lt_iff w s p n (by linarith))
    (by norm_num) (by linarith) (zero_add _).ge hβ hβre hmem₀
  obtain ⟨c₁, hc₁s, hc₁c⟩ := exists_flatChart_cylMap_comp (B := L.carrier) (s₀ := 1 / 4)
    (by linarith : (0 : ℝ) < w.length) (continuous_seam_prod w) (continuous_seamInv_prod w)
    (seamInv_seam w) (seam_seamInv w) (fun s p => seam_re_lt_iff w s p n (by linarith))
    (by norm_num) (by norm_num) (by linarith) hβ hβre hmem₁
  refine ⟨c₀, c₁, δ, hδ, hδ8, fun s hs => ?_, ?_, fun θ => ?_, fun θ => ?_⟩
  · have h := hc₀s s hs 0
    rwa [hβ0, wordMap_natCast] at h
  · have h := hc₁s 0 (by norm_num) 0
    rwa [hβ0, seam_of_nonneg w le_rfl, wordMap_of_nonpos w le_rfl] at h
  · rw [hc₀c, hβc]
  · rw [hc₁c, hβc, seam_of_nonneg w (by norm_num)]

end Braid.Straighten

namespace Braid

open Straighten FundamentalGroup BranchedCover Metric

/-- **The meridians of a closed braid.**  The closed braid `L` of a non-empty word `w` on `n`
strands in `ℝ³` is covered by finitely many flat charts of `(ℝ³, L)`, each attached to a strand
`k j`, and the group of the complement has the presentation by the Artin relators of `w` in
which the meridian of the `j`-th chart, carried to the base point along any path of the
complement, is conjugate to the generator `x_(k j)` or to its inverse. -/
theorem IsClosedBraid.exists_mulEquiv_presentedGroup_flatChart {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) (x : ↥L.carrierᶜ) :
    IsPathConnected L.carrierᶜ ∧
      ∃ (e : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup ↥L.carrierᶜ x)
        (J : Type) (_ : Finite J) (k : J → Fin n)
        (c : J → FlatChart (EuclideanSpace ℝ (Fin 3)) L.carrier),
        Function.Surjective k ∧ L.carrier ⊆ ⋃ j, (c j).source ∧
          ∀ (j : J) (γ : Path (c j).base x),
            IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
                (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian)))
              (e (PresentedGroup.of (k j))) ∨
            IsConj (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
                (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian)))
              (e (PresentedGroup.of (k j)))⁻¹ := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  obtain ⟨hpc, -⟩ := hL.exists_mulEquiv_presentedGroup hw
  have : PathConnectedSpace ↥(L.carrierᶜ) := isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨ζ, ψ, Ψ, e₀, hζ, hM, hH, hC, hS, hψΨ, -, he⟩ :=
    hL.exists_mulEquiv_presentedGroup_slice hw
  -- the presentation at the base point `x`
  let β₀ : Path (ζ ⟨base n, base_mem_page n⟩) x := PathConnectedSpace.somePath _ _
  let e : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup ↥L.carrierᶜ x :=
    e₀.trans (fundamentalGroupMulEquivOfPath β₀)
  -- a loop that is the slice of a small circle about the slot `k` has the class of `x_k`
  have key : ∀ (k : Fin n) (δ : ℝ), 0 < δ → δ ≤ 1 / 8 → ∀ (b : ↥L.carrierᶜ) (μ : Path b b),
      (∀ t, (μ t : EuclideanSpace ℝ (Fin 3)) =
        cylMap n w.length (wordMap w (1 / 4) (slotCircle k δ t), 1 / 4)) →
      ∀ γ : Path b x, IsConj (fundamentalGroupMulEquivOfPath γ
        (fromPath (Path.Homotopic.Quotient.mk μ))) (e (PresentedGroup.of k)) := by
    intro k δ hδ hδ8 b μ hμ γ
    set q₀ : ℂ := (k.val : ℂ) - δ * Complex.I with hq₀
    have hc := fun t => slotCircle_mem_page k hδ hδ8 t
    have hq₀p : q₀ ∈ page n := by simpa using hc 0
    have hbase_re : (base n).re = n - 1 / 4 := rfl
    have hbase_im : (base n).im = -2 := rfl
    have haC : ∀ t, Path.segment (base n) q₀ t ∈ pageCut n := by
      intro t
      have hre : (Path.segment (base n) q₀ t).re = (1 - (t : ℝ)) * (base n).re + t * q₀.re := by
        simp [Path.segment_apply, AffineMap.lineMap_apply_module]
      have him : (Path.segment (base n) q₀ t).im = (1 - (t : ℝ)) * (base n).im + t * q₀.im := by
        simp [Path.segment_apply, AffineMap.lineMap_apply_module]
      have hq₀re : q₀.re = k.val := by simp [hq₀]
      have hq₀im : q₀.im = -δ := by simp [hq₀]
      have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
      have ht0 := t.2.1
      have ht1 := t.2.2
      refine mem_pageCut_of_im_neg ?_ ?_
      · rw [hre, hbase_re, hq₀re]
        nlinarith
      · rw [him, hbase_im, hq₀im]
        nlinarith
    have hcutpage : pageCut n ⊆ page n := by
      rw [← pageCut_union_sheet n]
      exact Set.subset_union_left
    have haP : ∀ t, Path.segment (base n) q₀ t ∈ page n := fun t => hcutpage (haC t)
    set aC : Path (base n) q₀ := Path.segment (base n) q₀ with haCdef
    let a : Path (⟨base n, base_mem_page n⟩ : ↥(page n)) ⟨q₀, hq₀p⟩ := aC.subtypeMk haP
    let c : Path (⟨q₀, hq₀p⟩ : ↥(page n)) ⟨q₀, hq₀p⟩ := (slotCircle k δ).subtypeMk hc
    -- the loop of the page: to the circle, around it, and back
    set μC : Path (base n) (base n) := aC.trans ((slotCircle k δ).trans aC.symm) with hμC
    have hμP : ∀ t, μC t ∈ page n :=
      Path.trans_mem haP (Path.trans_mem hc (Path.symm_mem haP))
    have hΨμ : Ψ _ _ μC = MulOpposite.op (FreeGroup.of k) := by
      rw [hμC, hM _ _ haP (Path.trans_mem hc (Path.symm_mem haP)), hM _ _ hc (Path.symm_mem haP),
        hC aC haC, hC aC.symm (Path.symm_mem haC), cocycle_slotCircle hM hH hC hS k hδ hδ8,
        one_mul, mul_one]
    have h1 : e₀ (PresentedGroup.of k) = fundamentalGroupMulEquivOfPath
        (a.map ζ.continuous).symm
        (fromPath (Path.Homotopic.Quotient.mk (c.map ζ.continuous))) := by
      have h2 : (PresentedGroup.of k : PresentedGroup (Set.range (artinRelator w))) =
          PresentedGroup.mk _ (ψ (VanKampen.loopClass (base_mem_page n) μC hμP)) := by
        rw [hψΨ μC hμP, hΨμ]
        rfl
      rw [h2, he, fundamentalGroupMulEquivOfPath_mk, Path.symm_symm]
      have e0 : μC.subtypeMk hμP = a.trans (c.trans a.symm) := by
        rw [Path.subtypeMk_trans aC _ haP (Path.trans_mem hc (Path.symm_mem haP)),
          Path.subtypeMk_trans _ _ hc (Path.symm_mem haP)]
        rfl
      show fromPath (Path.Homotopic.Quotient.mk ((μC.subtypeMk hμP).map ζ.continuous)) = _
      rw [e0, Path.map_trans, Path.map_trans, Path.map_symm]
    have h3 : e (PresentedGroup.of k) = fundamentalGroupMulEquivOfPath
        ((a.map ζ.continuous).symm.trans β₀)
        (fromPath (Path.Homotopic.Quotient.mk (c.map ζ.continuous))) := by
      rw [fundamentalGroupMulEquivOfPath_trans, ← h1]
      rfl
    rw [h3]
    refine isConj_fundamentalGroupMulEquivOfPath μ (c.map ζ.continuous) (fun t => ?_) γ _
    apply Subtype.ext
    rw [hμ t]
    show _ = (ζ ⟨slotCircle k δ t, hc t⟩ : EuclideanSpace ℝ (Fin 3))
    rw [hζ]
    rfl
  -- the two charts of every strand
  choose c₀ c₁ δ hδ hδ8 hs₀ hs₁ hc₀ hc₁ using fun k : Fin n => hL.exists_flatChart_strand hw k
  refine ⟨hpc, e, Fin n × Bool, inferInstance, Prod.fst,
    fun j => bif j.2 then c₁ j.1 else c₀ j.1, fun k => ⟨(k, true), rfl⟩, ?_, ?_⟩
  · -- the charts cover the closed braid
    intro y hy
    rw [hL.carrier_eq_image_cylMap hw] at hy
    obtain ⟨k, s, hs0, hs1, rfl⟩ := hy
    rw [mem_iUnion]
    rcases hs0.eq_or_lt with rfl | hs0'
    · refine ⟨(k, true), ?_⟩
      rw [strand_zero]
      exact hs₁ k
    · rcases hs1.eq_or_lt with rfl | hs1'
      · refine ⟨(strandPerm w k, true), ?_⟩
        have h := cylMap_add_int_mul (n := n) (w.length : ℝ) (by linarith)
          ((strandPerm w k).val : ℂ) 0 1
        rw [strand_length]
        have h' : cylMap n w.length (((strandPerm w k).val : ℂ), (w.length : ℝ)) =
            cylMap n w.length (((strandPerm w k).val : ℂ), 0) := by
          rw [← h]
          congr 2
          push_cast
          ring
        rw [h']
        exact hs₁ _
      · exact ⟨(k, false), hs₀ k s ⟨hs0', hs1'⟩⟩
  · -- the meridians
    rintro ⟨k, b⟩ γ
    left
    cases b
    · refine key k (δ k) (hδ k) (hδ8 k) _ _ (fun t => ?_) γ
      rw [FlatChart.meridian_apply]
      refine (hc₀ k _).trans ?_
      rw [slotCircle_apply]
      push_cast
      rfl
    · refine key k (δ k) (hδ k) (hδ8 k) _ _ (fun t => ?_) γ
      rw [FlatChart.meridian_apply]
      refine (hc₁ k _).trans ?_
      rw [slotCircle_apply]
      push_cast
      rfl

end Braid
