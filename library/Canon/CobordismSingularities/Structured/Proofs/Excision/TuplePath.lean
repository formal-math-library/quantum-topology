import Canon.CobordismSingularities.Structured.Proofs.Excision.TopPaths

/-!
# Structured bordisms moved along the paths that forget the new radial coordinate

The paths along `bulkCoord k` and `bulkBody k` and the map back to length `k` carry bordisms with
empty stratum of the greatest codimension, their walls along with their strata, to such bordisms
and to bordisms of the truncated shape.

## Main definitions

* `CobordismSingularities.Structured.Excision.TopEmpty p`: the stratum of the greatest codimension
  of `p` is empty.

## Main results

* `CobordismSingularities.Structured.Excision.isTuple_pathTop`, `isTuple_pathBody`,
  `isTuple_retract`: the moved bordisms.
-/

open Bundle HigherBord
open CobordismSingularities.Collar (bulkBody bulkCoord)
open CobordismSingularities.Reduction (enumTriple enumPath topRetract topTail
  isBundleStratum_pathPos isBundleStratum_path isBundleStratum_down strictMono_bulkCoord
  strictMono_bulkBody enumTriple_bulkCoord_support enumTriple_bulkBody_support
  topTail_apply_eq_zero bulkCoord_zero enumPath_apply_zero radialCoord_ne_bulkCoord
  radialCoord_ne_bulkBody)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k k' m l : ℕ} {K : Fin n → ℕ}

/-- The graphs of a stratum lie in finitely many coordinates. -/
theorem exists_extendZero {c j : ℕ} {B : Type} {E : B → Type} [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
    {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) :
    ∃ r, ∀ β, ∀ z ∈ G β, ∃ a u : Fin r → ℝ, z.1.1.1 = extendZero r a ∧
      z.1.2.1 = extendZero r u := by
  obtain ⟨r, σ, -, hσ⟩ := h
  refine ⟨r, fun β z hz => ?_⟩
  obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
  rw [hG] at hz
  obtain ⟨x, rfl⟩ := hz
  exact ⟨_, _, rfl, rfl⟩

/-- A path keeps the products near a wall. -/
theorem isCollared_path {P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ} (hP : IsCoordPath P P₀)
    {X : StructuredShape n k} {hk : k' ≤ k} {i : Fin k'} {j : Fin ((i : ℕ) + 1)}
    (hi : IsWallPath k k' i P P₀) (hs : KeepsSingle k k' i P) (hs₀ : KeepsSingle k k' i P₀)
    (w : Fin (l + 1) → ℝ) {ε : (Fin n → ℝ) × ExtSimplex l → ℝ}
    {G : Set (X.Graph (i.castLE hk).succ l)}
    {Gj : Set (X.Graph (j.castLE (Nat.succ_le_succ (i.castLE hk).isLt.le)) l)}
    {W : Set (WallGraph n l)} (hG : X.IsCollared (i.castLE hk) j ε G Gj W) :
    (X.truncate k' hk).IsCollared i j ε (pathTriple P P₀ w '' G) (pathTriple P P₀ w '' Gj)
      (pathWall P P₀ w '' W) := by
  intro z hz
  rw [coneGraph_path hP i j hs hs₀]
  constructor <;> rintro ⟨y, hy, rfl⟩ <;>
  · have hy' : y.1.1.1 (radialCoord k i) < ε y.1.1.2 := by
      rw [← hi.radial (ExtSimplex.stepTime w y.1.1.2.2) y.1.1.1]
      exact hz
    first
    | exact ⟨y, (hG y hy').1 hy, rfl⟩
    | exact ⟨y, (hG y hy').2 hy, rfl⟩

/-- A path keeps the identification of a wall over a stratum. -/
theorem isWallMap_pathWall {P P₀ : ℝ → (ℕ → ℝ) → ℕ → ℝ} (hP : IsCoordPath P P₀)
    {X : StructuredShape n k} {hk : k' ≤ k} {i : Fin k'} {j : Fin ((i : ℕ) + 1)}
    (hi : IsWallPath k k' i P P₀) (w : Fin (l + 1) → ℝ) (p : X.Tuple m K l) (β : Fin m) :
    IsWallMap k' i
      ((X.truncate k' hk).wallDomain i j (pathTriple P P₀ w '' p.strata (i.castLE hk).succ β))
      (pathWall P P₀ w '' p.walls (i.castLE hk) j β) := by
  obtain ⟨r, hr⟩ := exists_extendZero (p.2.1 (i.castLE hk).succ)
  rw [wallDomain_path]
  refine isWallMap_path hP hi (p.2.2.2.1 (i.castLE hk) j β) ⟨r, ?_⟩ w
  rintro _ ⟨zS, hS, -, -, -, rfl⟩
  exact hr β zS hS

/-- The path of length `k + 1` keeps units of the radial coordinates of the walls of codimension at
most `k`. -/
theorem keepsSingle_bulkCoord {i : ℕ} (hi : i < k) (c : ℝ) :
    KeepsSingle (k + 1) (k + 1) i fun t => enumPath (bulkCoord k) t c :=
  keepsSingle_enumPath (strictMono_bulkCoord k).injective (radialCoord_ne_bulkCoord hi) c

/-- The path of length `k` keeps units of all radial coordinates. -/
theorem keepsSingle_bulkBody {i : ℕ} (hi : i < k) (c : ℝ) :
    KeepsSingle k k i fun t => enumPath (bulkBody k) t c :=
  keepsSingle_enumPath (strictMono_bulkBody k).injective (radialCoord_ne_bulkBody hi) c

/-! ### Tuples -/

section Top

variable {X : StructuredShape n (k + 1)} {p : X.Tuple m K l}

/-- The deepest stratum of a tuple is empty. -/
def TopEmpty (p : X.Tuple m K l) : Prop := ∀ β, p.strata (Fin.last (k + 1)) β = ∅

variable (hp : TopEmpty p)

include hp

/-- The points of a bordism with empty deepest stratum have radial coordinate of the greatest
codimension bounded below over the boxes. -/
theorem TopEmpty.exists_radial_lower (j : Fin (k + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily p.intervals) ∧
      (∀ q ∈ boxFamily p.intervals, 0 < ε q) ∧
      ∀ z ∈ p.strata (j.castLE (Nat.le_succ (k + 1))) β, ε z.1.1.2 ≤ z.1.1.1 0 := by
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 (Fin.last k) j β
  refine ⟨ε, hc, hpos, fun z hz => not_lt.1 fun hlt => ?_⟩
  have h0 : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := by simp [radialCoord]
  obtain ⟨zS, hS, -⟩ := (hε z (by rw [h0]; exact hlt)).1 hz
  exact (Set.eq_empty_iff_forall_notMem.1 (hp β)) zS hS

/-- The points of a bordism with empty deepest stratum have positive radial coordinate of the
greatest codimension. -/
theorem TopEmpty.radial_pos (j : Fin (k + 1)) {β : Fin m}
    {z : X.Graph (j.castLE (Nat.le_succ (k + 1))) l}
    (hz : z ∈ p.strata (j.castLE (Nat.le_succ (k + 1))) β) : 0 < z.1.1.1 0 := by
  obtain ⟨ε, -, hpos, hε⟩ := hp.exists_radial_lower j β
  exact (hpos _ (p.subset_box _ β hz)).trans_le (hε z hz)

/-- **A bordism with empty deepest stratum moved along the path of length `k + 1` is one.** -/
theorem isTuple_pathTop (w : Fin (l + 1) → ℝ) :
    X.IsTuple p.intervals (fun j β => enumTriple (bulkCoord k) w 1 '' p.strata j β)
      fun i j β => pathWall (fun t => enumPath (bulkCoord k) t 1)
        (fun t => enumPath (bulkCoord k) t 0) w '' p.walls i j β := by
  refine ⟨fun j => ?_, fun j β => ?_, fun i j β => ?_, fun i j β => ?_, fun i i' j β => ?_,
    p.2.isDatumShape⟩
  · induction j using Fin.lastCases with
    | last =>
      have h := p.2.1 (Fin.last (k + 1))
      rw [show p.1.2.1 (Fin.last (k + 1)) = fun _ => ∅ from funext hp] at h
      simpa [hp _] using h
    | cast j =>
      refine isBundleStratum_pathPos (p.2.1 _) ?_ (fun β z hz => (hp.radial_pos j hz).ne')
        (strictMono_bulkCoord k) rfl (fun q => ?_) w one_pos
      · show 0 < k + 1 - (j : ℕ)
        omega
      · show k + 1 - (j : ℕ) ≤ bulkBody k q + 1
        simp only [bulkBody]
        omega
  · induction j using Fin.lastCases with
    | last =>
      intro z hz
      simp [hp β] at hz
    | cast j =>
      rintro _ ⟨z, hz, rfl⟩
      exact enumTriple_bulkCoord_support (Nat.lt_succ_iff.1 j.isLt) w 1 z (p.2.2.1 _ β z hz)
  · induction i using Fin.lastCases with
    | last =>
      have he : ∀ G : Set (X.Graph (Fin.last k).succ l), G = ∅ →
          X.wallDomain (Fin.last k) j G = ∅ := by
        rintro _ rfl
        simp [StructuredShape.wallDomain]
      have e := he (p.strata (Fin.last k).succ β) (hp β)
      obtain ⟨ι, hW, -⟩ := p.2.2.2.1 (Fin.last k) j β
      rw [e, Set.image_empty] at hW
      dsimp only
      rw [he _ (by rw [show p.strata (Fin.last k).succ β = ∅ from hp β, Set.image_empty]),
        show p.walls (Fin.last k) j β = ∅ from hW, Set.image_empty]
      exact ⟨fun _ => 0, (Set.image_empty _).symm, continuousOn_empty _,
        Set.injOn_empty _, fun _ h => h.elim, fun _ h => h.elim,
        fun _ _ => ⟨0, fun _ h => h.elim⟩, fun _ h => h.elim⟩
    | cast i =>
      exact isWallMap_pathWall (hk := le_rfl) (i := i.castSucc)
        (isCoordPath_enumPath (strictMono_bulkCoord k) 1) (isWallPath_bulkCoord i.isLt 1) w p β
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨ε, hc, hpos, hε⟩ := hp.exists_radial_lower j β
      refine ⟨fun q => min (ε q) 1, hc.inf continuousOn_const,
        fun q hq => lt_min (hpos q hq) one_pos, fun z hz => iff_of_false ?_ ?_⟩
      · rintro ⟨y, hy, rfl⟩
        refine not_le.2 hz ?_
        have h0 : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = bulkCoord k 0 :=
          (bulkCoord_zero k).symm
        show min (ε y.1.1.2) 1 ≤ enumPath (bulkCoord k) (ExtSimplex.stepTime w y.1.1.2.2) 1
          y.1.1.1 (radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ))
        rw [h0, enumPath_apply_zero (strictMono_bulkCoord k).injective]
        show _ ≤ (1 - ExtSimplex.stepTime w y.1.1.2.2) * y.1.1.1 0 + _
        nlinarith [Real.smoothTransition.nonneg (∑ a, w a * (y.1.1.2.2).1 a),
          min_le_left (ε y.1.1.2) 1, min_le_right (ε y.1.1.2) 1, hε y hy,
          mul_le_mul_of_nonneg_left ((min_le_left (ε y.1.1.2) 1).trans (hε y hy))
            (sub_nonneg.2 (show ExtSimplex.stepTime w y.1.1.2.2 ≤ 1 from
              Real.smoothTransition.le_one _)),
          show 0 ≤ ExtSimplex.stepTime w y.1.1.2.2 from Real.smoothTransition.nonneg _]
      · rintro ⟨_, ⟨zS, hS, rfl⟩, -⟩
        exact Set.notMem_empty zS (hp β ▸ hS :)
    | cast i =>
      obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i.castSucc j β
      exact ⟨ε, hc, hpos, isCollared_path (hk := le_rfl) (i := i.castSucc)
        (isCoordPath_enumPath (strictMono_bulkCoord k) 1) (isWallPath_bulkCoord i.isLt 1)
        (keepsSingle_bulkCoord i.isLt 1) (keepsSingle_bulkCoord i.isLt 0) w hε⟩
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, ?_⟩
      rintro _ ⟨zS, hS, rfl⟩
      exact (Set.notMem_empty zS (hp β ▸ hS :)).elim
    | cast i =>
      obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 i.castSucc i' j β
      exact ⟨ε, hc, hpos, IsNested.path (hk := le_rfl) (i := i.castSucc)
        (isCoordPath_enumPath (strictMono_bulkCoord k) 1) hε
        (keepsSingle_bulkCoord i.isLt 1) (keepsSingle_bulkCoord i.isLt 0)
        (keepsSingle_bulkCoord (i'.isLt.trans i.isLt) 1)
        (keepsSingle_bulkCoord (i'.isLt.trans i.isLt) 0) w⟩

/-- **The map back to length `k` takes a bordism with empty deepest stratum to a bordism of the
truncated shape.** -/
theorem isTuple_retract :
    (X.truncate k (Nat.le_succ k)).IsTuple p.intervals
      (fun j β => topRetract k '' p.strata j.castSucc β)
      fun i j β => tailWall k '' p.walls i.castSucc j β := by
  refine ⟨fun j => ?_, fun j β => ?_, fun i j β => ?_, fun i j β => ?_, fun i i' j β => ?_,
    p.2.isDatumShape.truncate _⟩
  · have h := p.2.1 (j.castLE (Nat.le_succ (k + 1)))
    rw [show k + 1 - ((j.castLE (Nat.le_succ (k + 1)) : Fin (k + 2)) : ℕ) =
        (k - (j : ℕ)) + 1 by
      show k + 1 - (j : ℕ) = _
      omega] at h
    exact isBundleStratum_down h (fun β z hz => (hp.radial_pos j hz).ne') (strictMono_bulkCoord k)
      rfl (fun q => by
        show _ ≤ bulkBody k q + 1
        simp only [bulkBody]
        omega) 1
  · rintro _ ⟨z, hz, rfl⟩ q hq
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.isLt
    have hs := p.2.2.1 (j.castLE (Nat.le_succ (k + 1))) β z hz
    exact ⟨topTail_apply_eq_zero hj 1 (fun a ha => (hs a ha).1) hq,
      topTail_apply_eq_zero hj 0 (fun a ha => (hs a ha).2) hq⟩
  · exact isWallMap_pathWall (hk := Nat.le_succ k) (i := i) (isCoordPath_topTail k 1)
      (isWallPath_topTail i.isLt 1) (fun _ => 0) p β
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 (i.castLE (Nat.le_succ k)) j β
    exact ⟨ε, hc, hpos, isCollared_path (hk := Nat.le_succ k) (i := i) (isCoordPath_topTail k 1)
      (isWallPath_topTail i.isLt 1) (keepsSingle_topTail i.isLt 1) (keepsSingle_topTail i.isLt 0)
      (fun _ => 0) hε⟩
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 (i.castLE (Nat.le_succ k)) i' j β
    exact ⟨ε, hc, hpos, IsNested.path (hk := Nat.le_succ k) (i := i) (isCoordPath_topTail k 1) hε
      (keepsSingle_topTail i.isLt 1) (keepsSingle_topTail i.isLt 0)
      (keepsSingle_topTail (i'.isLt.trans i.isLt) 1)
      (keepsSingle_topTail (i'.isLt.trans i.isLt) 0) (fun _ => 0)⟩

end Top

/-- **A bordism moved along the path of its length is one.** -/
theorem isTuple_pathBody {Y : StructuredShape n k} (p : Y.Tuple m K l)
    (w : Fin (l + 1) → ℝ) :
    Y.IsTuple p.intervals (fun j β => enumTriple (bulkBody k) w 1 '' p.strata j β)
      fun i j β => pathWall (fun t => enumPath (bulkBody k) t 1)
        (fun t => enumPath (bulkBody k) t 0) w '' p.walls i j β := by
  refine ⟨fun j => isBundleStratum_path (p.2.1 j) (strictMono_bulkBody k) (fun q => ?_) w 1,
    fun j β => ?_, fun i j β => ?_, fun i j β => ?_, fun i i' j β => ?_, p.2.isDatumShape⟩
  · simp only [bulkBody]
    omega
  · rintro _ ⟨z, hz, rfl⟩
    exact enumTriple_bulkBody_support (Nat.lt_succ_iff.1 j.isLt) w 1 z (p.2.2.1 _ β z hz)
  · exact isWallMap_pathWall (hk := le_rfl) (i := i)
      (isCoordPath_enumPath (strictMono_bulkBody k) 1) (isWallPath_bulkBody i.isLt 1) w p β
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i j β
    exact ⟨ε, hc, hpos, isCollared_path (hk := le_rfl) (i := i)
      (isCoordPath_enumPath (strictMono_bulkBody k) 1) (isWallPath_bulkBody i.isLt 1)
      (keepsSingle_bulkBody i.isLt 1) (keepsSingle_bulkBody i.isLt 0) w hε⟩
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 i i' j β
    exact ⟨ε, hc, hpos, IsNested.path (hk := le_rfl) (i := i)
      (isCoordPath_enumPath (strictMono_bulkBody k) 1) hε
      (keepsSingle_bulkBody i.isLt 1) (keepsSingle_bulkBody i.isLt 0)
      (keepsSingle_bulkBody (i'.isLt.trans i.isLt) 1)
      (keepsSingle_bulkBody (i'.isLt.trans i.isLt) 0) w⟩

end CobordismSingularities.Structured.Excision
