/-
The marks of the tubed split in the tube coordinates of the split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Bands

/-!
# The marks of the tubed split

The integral points of the plane of the split along a pushed tube are points of the circles of the
split off the tube, the angle `h` moved on to `h + l + 1`.  The classes of its plane are so those
of lines and circles of the torus closed up by the chosen paths of its surface, and such a path
is, up to homotopy, one of the tubed surface.

## Main definitions

* `CyclicSurgery.Split.markClass`: the chosen class to a mark.

## Main results

* `CyclicSurgery.Split.exists_tubed_markClass`: it comes from the tubed surface.
* `CyclicSurgery.Split.globalClass_eq_closeUp`, `CyclicSurgery.Split.loop_eq_closeUp`: the lines
  and the circles.
-/

open Set Topology Real
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] [T2Space M] (P : Split M) {l : ℕ} (hl : Odd l)
  (hn : 2 ≤ P.num)

/-- A circle at an integral angle off the band is on the new surface. -/
theorem tubeMap_mem_tubeSplit_surface {k : ℕ} (hk : P.rimAngle k ∉ P.band l) :
    P.tubeMap (1, (k : ℝ)) ∈ (P.tubeSplit hl hn).surface := by
  refine (P.torus_mem_pushedTube_iff hl (1, P.rimAngle k)).2 ⟨?_, hk⟩
  rw [P.im_rimAngle_pow, mul_comm, sin_nat_mul_pi]

omit [T2Space M] in
/-- The angles after the window. -/
theorem rimAngle_add_notMem_band {l h : ℕ} (h₁ : 1 ≤ h) (h₂ : h ≤ 2 * (P.num - 1)) :
    P.rimAngle ((h + l + 1 : ℕ) : ℝ) ∉ P.band l := fun hb => by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast h₁
  have h2 : (h : ℝ) ≤ 2 * P.num - 2 := by
    have h3 : (h : ℝ) + 2 ≤ 2 * P.num := by
      exact_mod_cast (show h + 2 ≤ 2 * P.num by have := P.num_pos; omega)
    linarith
  exact P.rimAngle_notMem_window_of_le (t := ((h + l + 1 : ℕ) : ℝ)) (by push_cast; linarith)
    (by push_cast; linarith) (P.band_subset_window l hb)

/-- The plane of the tubed split in the tube coordinates. -/
theorem tubeSplit_plane_zero (x : ℝ) :
    (P.tubeSplit hl hn).plane (0, x) = P.tubeMap (1, mergeAngle (P.num - 1) l x) := by
  show (P.tubeSplit hl hn).torus (Circle.exp (2 * π * 0), unitAngle (P.num - 1) x) = _
  rw [tubeSplit_torus, tubeTurn_unitAngle, mul_zero, Circle.exp_zero]
  rfl

variable [PathConnectedSpace (P.tubeSplit hl hn).surface] (x₀ : (P.tubeSplit hl hn).surface)

/-- The chosen class to a mark at an integral angle off the band. -/
def markClass {k : ℕ} (hk : P.rimAngle k ∉ P.band l) :
    Quotient (x₀ : M) (P.tubeMap (1, (k : ℝ))) :=
  qmk ((PathConnectedSpace.somePath x₀
    ⟨_, P.tubeMap_mem_tubeSplit_surface hl hn hk⟩).map continuous_subtype_val)

/-- The chosen class comes from the tubed surface. -/
theorem exists_tubed_markClass [CompactSpace M] (hx₀ : (x₀ : M) ∈ range P.torus) {k : ℕ}
    (hk : P.rimAngle k ∉ P.band l) :
    ∃ p : Path (x₀ : M) (P.tubeMap (1, (k : ℝ))),
      (∀ t, p t ∈ P.tubedAt l) ∧ qmk p = P.markClass hl hn x₀ hk := by
  obtain ⟨E, K, hK0, hK1, -, hfix⟩ := P.exists_tubedAt_homeomorph_pushedTube hl
  obtain ⟨hx, u₀, k₀, hk₀, hxk⟩ := IsBandSplit.mem_tubedAt_of_mem_torus x₀.2 hx₀
  have hmove : ∀ (z : (P.tubeSplit hl hn).surface) (v : Circle) (j : ℕ),
      P.rimAngle j ∉ P.band l → (z : M) = P.circle j v →
        (E.symm z : M) = z ∧ ∀ s, K (s, E.symm z) = z := by
    intro z v j hj hz
    have hmem : (z : M) ∈ P.tubedAt l := .inl (hz ▸ P.circle_mem_surface j v)
    have hE : E ⟨z, hmem⟩ = z := Subtype.ext
      ((hK1 _).symm.trans ((hfix v j hj 1 ⟨z, hmem⟩ hz).trans hz.symm))
    have hs : E.symm z = ⟨z, hmem⟩ := E.symm_apply_eq.2 hE.symm
    rw [hs]
    exact ⟨rfl, fun s => (hfix v j hj s _ hz).trans hz.symm⟩
  set z : (P.tubeSplit hl hn).surface := ⟨_, P.tubeMap_mem_tubeSplit_surface hl hn hk⟩
  obtain ⟨hz0, hzK⟩ := hmove z 1 k hk rfl
  obtain ⟨hx0, hxK⟩ := hmove x₀ u₀ k₀ hk₀ hxk
  let w := PathConnectedSpace.somePath x₀ z
  let p : Path (x₀ : M) (P.tubeMap (1, (k : ℝ))) :=
    ((w.map E.symm.continuous).map continuous_subtype_val).cast hx0.symm hz0.symm
  refine ⟨p, fun t => (E.symm (w t)).2, Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun v => K (v.1, E.symm (w v.2))
    continuous_toFun := K.continuous.comp
      (continuous_fst.prodMk (E.symm.continuous.comp (w.continuous.comp continuous_snd)))
    map_zero_left := fun t => hK0 _
    map_one_left := fun t =>
      (hK1 _).trans (congrArg Subtype.val (E.apply_symm_apply (w t)))
    prop' := fun s t ht => ?_ }⟩⟩
  rcases ht with rfl | rfl
  · show K (s, E.symm (w 0)) = p 0
    rw [w.source, hxK, p.source]
  · show K (s, E.symm (w 1)) = p 1
    rw [w.target, hzK, p.target]

/-- A path between two marks closed up through the surface. -/
theorem classThrough_mark {a b : ℕ} (ha : P.rimAngle a ∉ P.band l)
    (hb : P.rimAngle b ∉ P.band l) (γ : Path (P.tubeMap (1, (a : ℝ))) (P.tubeMap (1, (b : ℝ)))) :
    classThrough (⟨Subtype.val, continuous_subtype_val⟩ : C((P.tubeSplit hl hn).surface, M)) x₀
      (y := ⟨_, P.tubeMap_mem_tubeSplit_surface hl hn ha⟩)
      (y' := ⟨_, P.tubeMap_mem_tubeSplit_surface hl hn hb⟩) γ =
      closeUp (P.markClass hl hn x₀ ha) (qmk γ) (P.markClass hl hn x₀ hb) := by
  simp only [classThrough, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rfl

/-- A line of the plane of the tubed split along which the turned angle is linear. -/
theorem globalClass_eq_closeUp {p q a b : ℕ} (ha : P.rimAngle a ∉ P.band l)
    (hb : P.rimAngle b ∉ P.band l)
    (hlin : ∀ t ∈ Icc (0 : ℝ) 1, mergeAngle (P.num - 1) l (AffineMap.lineMap (p : ℝ) q t) =
      AffineMap.lineMap (a : ℝ) b t) :
    (P.tubeSplit hl hn).globalClass x₀ (0, (p : ℤ)) (0, (q : ℤ)) =
      closeUp (P.markClass hl hn x₀ ha) (qmk (P.vertPath a b)) (P.markClass hl hn x₀ hb) := by
  rw [← P.classThrough_mark hl hn x₀ ha hb]
  refine (map_classThrough _ _ _ _).trans (classThrough_eq _ _ (Subtype.ext ?_) (Subtype.ext ?_)
    fun t => ?_)
  · show (P.tubeSplit hl hn).plane (((0 : ℤ) : ℝ), ((p : ℤ) : ℝ)) = _
    have h := hlin 0 (left_mem_Icc.2 zero_le_one)
    simp only [AffineMap.lineMap_apply_zero] at h
    rw [Int.cast_zero, Int.cast_natCast, tubeSplit_plane_zero, h]
  · show (P.tubeSplit hl hn).plane (((0 : ℤ) : ℝ), ((q : ℤ) : ℝ)) = _
    have h := hlin 1 (right_mem_Icc.2 zero_le_one)
    simp only [AffineMap.lineMap_apply_one] at h
    rw [Int.cast_zero, Int.cast_natCast, tubeSplit_plane_zero, h]
  · show (P.tubeSplit hl hn).plane (Path.segment (lattice (0, (p : ℤ))) (lattice (0, (q : ℤ))) t) =
      P.tubeMap (1, AffineMap.lineMap (a : ℝ) b (t : ℝ))
    rw [segment_apply_eq, ← hlin t t.2, ← tubeSplit_plane_zero P hl hn,
      AffineMap.lineMap_apply_module]
    simp [lattice]

/-- A circle of the tubed split. -/
theorem loop_eq_closeUp {h k : ℕ} (hk : P.rimAngle k ∉ P.band l)
    (heq : (P.tubeSplit hl hn).circle (h + 1) = P.circle k) :
    (P.tubeSplit hl hn).pieceHomOne x₀
        ((P.tubeSplit hl hn).surfaceHomOne x₀ ((P.tubeSplit hl hn).loop x₀ h)) =
      closeUp (P.markClass hl hn x₀ hk) (qmk (P.circleLoop k)) (P.markClass hl hn x₀ hk) := by
  have hval : ∀ g, (P.tubeSplit hl hn).pieceHomOne x₀ ((P.tubeSplit hl hn).surfaceHomOne x₀ g) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C((P.tubeSplit hl hn).surface, M)) x₀ g := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk w => rfl
  rw [hval, ← P.classThrough_mark hl hn x₀ hk hk]
  have hu : ∀ u, ((P.tubeSplit hl hn).circleMap h u : M) = P.circle k u := fun u =>
    DFunLike.congr_fun heq u
  exact (map_classThrough _ _ _ _).trans
    (classThrough_eq _ _ (Subtype.ext (hu 1)) (Subtype.ext (hu 1)) fun t => hu _)

end CyclicSurgery.Split

end
