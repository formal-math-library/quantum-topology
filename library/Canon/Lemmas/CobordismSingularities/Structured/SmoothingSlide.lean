import Canon.Lemmas.CobordismSingularities.Structured.SmoothingRadial
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Smoothings commute with moves of the radial coordinates

A smoothing moves a point of the wall, pushed along a radial coordinate inside the collars, to
the moved point pushed likewise, and a vector is determined by its point and value.  So a
smoothing moves a vector at the wall, moved along the coordinate, to its image moved likewise.

## Main results

* `StructuredSingularityDatum.update_mem_smoothing`: the statement over one parameter.
* `StructuredSingularityDatum.IsSmoothing.exists_radial`: the width of the neighbourhood of the
  wall depends continuously on the parameter.
-/

open Bundle HigherBord Filter Set Function

open scoped Topology ContDiff

namespace CobordismSingularities

namespace StructuredSingularityDatum

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1)) {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l} {s : ExtSimplex l}

/-- Over one parameter, inside the collars, a smoothing moves a vector at the wall of codimension
`i + 1`, moved along the radial coordinate, to its image moved likewise. -/
theorem update_mem_smoothing (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (hmap : ∀ j, IsSmoothingMap k (X.smoothingDomain β j) (S j))
    (hwall : IsWallMap k i (X.below.toStructuredShape.wallDomain i j
      (X.smoothedCylinder β S i.succ)) (X.smoothedWalls β S i j))
    {t : Fin n → ℝ} (ht : (t, s) ∈ boxFamily (linkIntervalsOver n k l))
    (ht₀ : ∀ s₀, (t, s₀) ∈ boxFamily (linkIntervals n k))
    (hh : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2) {c₀ : ℝ}
    (hcol : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
      (X.toStructuredShape.truncate k (Nat.le_succ k)).IsCollared i j (fun _ => c₀)
        (X.toStructuredShape.frameCylinder (Fin.last k) (β s) i.succ)
        (X.toStructuredShape.frameCylinder (Fin.last k) (β s)
          (j.castLE (Nat.succ_le_succ i.isLt.le)))
        (X.toStructuredShape.frameWalls (Fin.last k) (β s) i j))
    {ε : (Fin n → ℝ) × ExtSimplex l → ℝ} (hε : c₀ ≤ ε (t, s))
    (hcol' : X.below.toStructuredShape.IsCollared i j ε (X.smoothedCylinder β S i.succ)
      (X.smoothedCylinder β S (j.castLE (Nat.succ_le_succ i.isLt.le))) (X.smoothedWalls β S i j))
    {e p : PointVector} (hep : ((s, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)))
    (he1 : e.1 (radialCoord k i) = 0) (he2 : e.2 (radialCoord k i) = 0) {a : ℝ} (ha : 0 ≤ a)
    (hac : a < c₀) (b : ℝ) :
    p.1 (radialCoord k i) = 0 ∧ p.2 (radialCoord k i) = 0 ∧
      ((s, (update e.1 (radialCoord k i) a, update e.2 (radialCoord k i) b)),
        (update p.1 (radialCoord k i) a, update p.2 (radialCoord k i) b)) ∈
          S (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
  set jc : Fin (k + 1) := j.castLE (Nat.succ_le_succ i.isLt.le) with hjc
  set rad := radialCoord k i with hrad
  have hc₀ : 0 < c₀ := ha.trans_lt hac
  obtain ⟨σ, hS, -, hinj, -, hsm⟩ := hmap jc
  obtain ⟨U, -, hsU, r, r', Ψ, hΨ, hΨσ⟩ := hsm s
  have hde : ((β s).proj, e) ∈ X.toStructuredShape.linkVectors (Fin.last k) jc :=
    ((exists_mem_iff_of_isSmoothingMap (hmap jc)).1 (s, e)).1 ⟨p, hep⟩
  have hpσ : σ (s, e) = p := by
    rw [hS] at hep
    obtain ⟨q, -, hq⟩ := hep
    rw [← show q = (s, e) from congrArg Prod.fst hq]
    exact congrArg Prod.snd hq
  -- the moved point depends only on the point, and the zero vector goes to zero
  have hpt : ∀ e : PointVector, ((β s).proj, e) ∈ X.toStructuredShape.linkVectors (Fin.last k) jc →
      (σ (s, e)).1 = (σ (s, (e.1, 0))).1 ∧ (σ (s, (e.1, 0))).2 = 0 := fun e he => by
    obtain ⟨a, u, hau, hv⟩ := hΨσ (s, e) he hsU
    obtain ⟨a', u', hau', hv'⟩ :=
      hΨσ (s, (e.1, 0)) (X.zero_vector_mem_linkVectors (Fin.last k) jc he) hsU
    obtain rfl : a = a' := extendZero_injective r
      ((congrArg Prod.fst hau).symm.trans (congrArg Prod.fst hau' :))
    have hu : u' = 0 := extendZero_injective r ((congrArg Prod.snd hau').symm.trans
      (funext fun c => by simp [extendZero]))
    refine ⟨by rw [hv, hv'], ?_⟩
    rw [hv', hu, map_zero]
    exact funext fun c => by simp [extendZero]
  -- the link values at the moved vectors
  have hu := X.update_mem_linkVectors i j (hcol i j) hde (by rw [← hrad, he1]; exact hc₀) ha hac b
  obtain ⟨⟨⟨e', b₀, x, w⟩, y⟩, hl, he'⟩ := hu
  obtain ⟨rfl, rfl⟩ : (β s).proj = x ∧ _ = e' :=
    ⟨(congrArg Prod.fst he').symm, (congrArg Prod.snd he').symm⟩
  obtain ⟨hp1, hp2, e₁, he₁, hl₁⟩ := X.exists_update_of_mem_smoothing i j hmap hwall ht ht₀ hh
    (hcol i j) hε hcol' hep he1 he2 ha hac hac b b₀ ((β s).basis.repr w) (y := y)
    ((congrArg (fun v => ((_, (b₀, (⟨(β s).proj, v⟩ : X.topBundle.Total))), y) ∈
      X.link (Fin.last k) jc) (LinearIsometryEquiv.symm_apply_apply (β s).basis.repr w)).mpr hl)
  refine ⟨hp1, hp2, ?_⟩
  -- the moved point of the pushed point
  have hea : ((β s).proj, ((update e.1 rad a, 0) : PointVector)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) jc := by
    simpa [hrad] using X.update_mem_linkVectors i j (hcol i j)
      (X.zero_vector_mem_linkVectors (Fin.last k) jc hde)
      (he1.trans_lt hc₀) ha hac 0
  have hpush : (σ (s, (update e.1 rad a, 0))).1 = update p.1 rad a := by
    rw [X.smoothing_update_radial i j hmap hwall ht ht₀ hh hcol hε hcol' hS hinj
      ⟨r, r', Ψ s, hΨ.1 s hsU, fun e he => hΨσ (s, e) he hsU⟩
      (X.zero_vector_mem_linkVectors (Fin.last k) jc hde)
      he1 ha hac, ← (hpt e hde).1, hpσ]
  -- so the vector of the collar is the moved one
  have hde₁ : ((β s).proj, e₁) ∈ X.toStructuredShape.linkVectors (Fin.last k) jc :=
    ((exists_mem_iff_of_isSmoothingMap (hmap jc)).1 (s, e₁)).1 ⟨_, he₁⟩
  have hσ₁ : σ (s, e₁) = (update p.1 rad a, update p.2 rad b) := by
    rw [hS] at he₁
    obtain ⟨q, -, hq⟩ := he₁
    rw [← show q = (s, e₁) from congrArg Prod.fst hq]
    exact congrArg Prod.snd hq
  have hpts : ((e₁.1, 0) : PointVector) = (update e.1 rad a, 0) :=
    congrArg Prod.snd (hinj (show (s, ((e₁.1, 0) : PointVector)) ∈ X.smoothingDomain β jc from
        X.zero_vector_mem_linkVectors (Fin.last k) jc hde₁)
      (show (s, ((update e.1 rad a, 0) : PointVector)) ∈ X.smoothingDomain β jc from hea)
      (Prod.ext rfl (Prod.ext (by
        show (σ (s, (e₁.1, 0))).1 = (σ (s, (update e.1 rad a, 0))).1
        rw [← (hpt e₁ hde₁).1, hσ₁, hpush]) (by
        show (σ (s, (e₁.1, 0))).2 = (σ (s, (update e.1 rad a, 0))).2
        rw [(hpt e₁ hde₁).2, (hpt (update e.1 rad a, 0) hea).2]))))
  obtain ⟨rfl, -⟩ := X.eq_of_link_value_eq (Fin.last k) jc (e := e₁)
    (e' := (update e.1 rad a, update e.2 rad b))
    hl₁ ((congrArg (fun v => ((_, (b₀, (⟨(β s).proj, v⟩ : X.topBundle.Total))), y) ∈
      X.link (Fin.last k) jc) (LinearIsometryEquiv.symm_apply_apply (β s).basis.repr w)).mpr hl)
    (congrArg Prod.fst hpts :) rfl
  exact he₁

/-- Where a radial coordinate is less than a width that depends continuously on the parameter, a
smoothing moves a vector at the wall, moved along the coordinate, to its image moved likewise. -/
theorem IsSmoothing.exists_radial (hS : X.IsSmoothing β S) (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
      ∀ s (eS e' e p : PointVector),
        ((((β s).proj, eS), e'), e) ∈ X.toStructuredShape.linkWall (Fin.last k) i j →
        ((s, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)) → ∀ a b : ℝ, 0 ≤ a → a < ε s →
          ((s, (Pi.single (radialCoord k i) a + e.1, Pi.single (radialCoord k i) b + e.2)),
            (Pi.single (radialCoord k i) a + p.1, Pi.single (radialCoord k i) b + p.2)) ∈
              S (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
  obtain ⟨t, hh, ht⟩ := exists_time_linkIntervalsOver n k l
  obtain ⟨-, -, hwall, hcolS, -⟩ := hS.isTuple_cylinder
  obtain ⟨εS, hεc, hεpos, hcol'⟩ := hcolS i j 0
  have hεt : Continuous fun s => εS (t, s) :=
    hεc.comp_continuous (continuous_const.prodMk continuous_id) ht
  let W : ExtSimplex l → Set ℝ := fun s => {c | 0 < c ∧ ∀ (eS e' e p : PointVector),
    ((((β s).proj, eS), e'), e) ∈ X.toStructuredShape.linkWall (Fin.last k) i j →
    ((s, e), p) ∈ S (j.castLE (Nat.succ_le_succ i.isLt.le)) → ∀ a b : ℝ, 0 ≤ a → a < c →
      ((s, (Pi.single (radialCoord k i) a + e.1, Pi.single (radialCoord k i) b + e.2)),
        (Pi.single (radialCoord k i) a + p.1, Pi.single (radialCoord k i) b + p.2)) ∈
          S (j.castLE (Nat.succ_le_succ i.isLt.le))}
  have hconv : ∀ s, Convex ℝ (W s) := fun s => convex_iff_ordConnected.2 ⟨fun c hc d hd u hu =>
    ⟨hc.1.trans_le hu.1, fun eS e' e p hw hep a b ha hau =>
      hd.2 eS e' e p hw hep a b ha (hau.trans_le hu.2)⟩⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv fun s₁ => by
    obtain ⟨U, -, c₁, hU, hsU, hc₁, -, hcolU⟩ :=
      (X.isLinkBundle (Fin.last k)).2.2.2 (β s₁).proj
    refine ⟨min c₁ (εS (t, s₁) / 2), ?_⟩
    filter_upwards [(OrthonormalFrameB.continuous_proj.comp β.continuous).continuousAt
      |>.preimage_mem_nhds (hU.mem_nhds hsU),
      (hεt.tendsto s₁).eventually (lt_mem_nhds (half_lt_self (hεpos _ (ht s₁))))] with s hs hsε
    refine ⟨lt_min hc₁ (half_pos (hεpos _ (ht s₁))), fun eS e' e p hw hep a b ha hac => ?_⟩
    have ht₀ := mem_boxFamily_linkIntervals (ht s)
    obtain ⟨he1, he2⟩ : e.1 (radialCoord k i) = 0 ∧ e.2 (radialCoord k i) = 0 := by
      obtain ⟨ι, hW, -, -, hproj, -⟩ := (X.isLink (Fin.last k) (β s)).2.2.1 i j 0
      let s₀ : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩
      have hmem : ((((eS.1, (t, s₀)), (eS.2, 0)), e'), e) ∈
          X.toStructuredShape.frameWalls (Fin.last k) (β s) i j :=
        ⟨ht₀ s₀, fun d hd => ⟨hh d hd, rfl⟩, hw⟩
      rw [show X.toStructuredShape.frameWalls (Fin.last k) (β s) i j = _ from hW] at hmem
      obtain ⟨q, hq, hq'⟩ := hmem
      exact (show ι q = e from congrArg Prod.snd hq') ▸ (hproj q hq).2.2
    obtain ⟨hp1, hp2, hmem⟩ := X.update_mem_smoothing i j hS.1 (hwall i j 0) (ht s) ht₀ hh
      (c₀ := min c₁ (εS (t, s₁) / 2))
      (fun i' j' z hz => (hcolU (β s) hs).1 i' j' z (hz.trans_le (min_le_left _ _)))
      ((min_le_right _ _).trans hsε.le) hcol' hep he1 he2 ha hac b
    have hupd : ∀ (v : ℕ → ℝ) (τ : ℝ), v (radialCoord k i) = 0 →
        Pi.single (radialCoord k i) τ + v = update v (radialCoord k i) τ := fun v τ hv => by
      funext c
      rcases eq_or_ne c (radialCoord k i) with rfl | hne <;> simp [*]
    rwa [hupd _ _ he1, hupd _ _ he2, hupd _ _ hp1, hupd _ _ hp2]
  exact ⟨g, g.continuous, fun s => (hg s).1, fun s => (hg s).2⟩

end StructuredSingularityDatum

end CobordismSingularities
