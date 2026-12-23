/-
Tests for insertions of diagrams in a box.
-/
import Canon.Export.Skein.BoxInsertion
import Canon.Lemmas.Export.Skein.BoxClosure.Links
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic

/-!
# Tests of insertions of diagrams in a box

* General properties: the ends lie on every link, outside the compact box the links do not depend
  on the diagram, and in the box they are flat.
* The closures of the two diagrams on two strands, two circles and one circle that turns back in
  the box, are an insertion. They are none if the ends are numbered from the right, if the two links
  are exchanged, or if their bands have different widths outside the box.
* In `ℝ³` a planar loop round the point `(-3, 0, 0)` with a straight piece on the line `x = 0` is
  the closure of the single strand in the box `(-1, 1) × (-1, 1) × ℝ`; a tilted band is not, nor is
  the strand in another place.
-/

namespace Export.BoxInsertionTest

open Set Filter
open scoped Manifold ContDiff Topology

section Properties

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
  {L : TemperleyLiebB.Diagram m n → Skein.FramedLink I M}

/-- A drawing joins each end to the end paired with it, in the closed square. -/
theorem drawing_ends {D : TemperleyLiebB.Diagram m n} {T : Set (ℝ × ℝ)}
    (h : IsSquareDrawing x y D T) (p) :
    boxEnd x y p ∈ T ∧ boxEnd x y (D.1 p) ∈ T := by
  obtain ⟨γ, hγ, -, -, rfl⟩ := h
  exact ⟨mem_iUnion.2 ⟨p, 0, by simp, (hγ p).2.2.1⟩, mem_iUnion.2 ⟨p, 1, by simp, (hγ p).2.2.2.1⟩⟩

/-- The fixed points of both rows lie on every link. -/
theorem end_mem (h : IsBoxInsertion o φ x y L) (D) (p) :
    φ (boxPlane (boxEnd x y p)) ∈ L D := by
  obtain ⟨k, b, hb, -⟩ := h.exists_bands
  obtain ⟨⟨-, hL⟩, -, T, hT, hc⟩ := hb D
  obtain ⟨⟨i, s, hs⟩, -⟩ : φ (boxPlane (boxEnd x y p)) ∈ centreLines (b D) ∩ range φ :=
    hc.ge ⟨_, .inl (drawing_ends hT p).1, rfl⟩
  exact hL.ge ⟨i, s, 0, by norm_num, hs⟩

/-- Outside the box the links do not depend on the diagram. -/
theorem eq_outside (h : IsBoxInsertion o φ x y L) (D D') :
    (L D : Set M) \ range φ = (L D' : Set M) \ range φ := by
  obtain ⟨k, b, -, ho⟩ := h.exists_bands
  ext p
  exact ⟨fun hp => ⟨((ho D D').2.le ⟨hp.1, fun h' => hp.2 (image_subset_range _ _ h')⟩).1, hp.2⟩,
    fun hp => ⟨((ho D D').2.ge ⟨hp.1, fun h' => hp.2 (image_subset_range _ _ h')⟩).1, hp.2⟩⟩

/-- The compact box is a part of the coordinate space, and contains the square but no point
beyond it. -/
theorem closedBox_spec {X : Type} (φ : EuclideanSpace ℝ (Fin 3) → X) :
    closedBox φ ⊆ range φ ∧ (∀ w : ℝ × ℝ, |w.1| ≤ 1 → |w.2| ≤ 1 → φ (boxPlane w) ∈ closedBox φ) ∧
      boxPlane ((0 : ℝ), (2 : ℝ)) ∉ closedBox (id : EuclideanSpace ℝ (Fin 3) → _) := by
  refine ⟨image_subset_range _ _, fun w h h' => ⟨_, fun i => ?_, rfl⟩, ?_⟩
  · fin_cases i <;> simp [boxPlane, h, h']
  · rintro ⟨p, hp, rfl⟩
    have := hp 1
    norm_num [boxPlane] at this

/-- Also in the coordinate space the links agree, as soon as one leaves the compact box. -/
theorem eq_outside_closedBox (h : IsBoxInsertion o φ x y L) (D D') {w : ℝ × ℝ}
    (hw : φ (boxPlane w) ∉ closedBox φ) :
    φ (boxPlane w) ∈ L D ↔ φ (boxPlane w) ∈ L D' := by
  obtain ⟨k, b, -, ho⟩ := h.exists_bands
  exact ⟨fun hp => ((ho D D').2.le ⟨hp, hw⟩).1, fun hp => ((ho D D').2.ge ⟨hp, hw⟩).1⟩

/-- An open box meets the links in its middle plane alone. -/
theorem subset_closure_plane (h : IsBoxInsertion o φ x y L) (ho : IsOpen (range φ)) (D) :
    (L D : Set M) ∩ range φ ⊆ closure (range fun w => φ (boxPlane w)) := by
  obtain ⟨k, b, hb, -⟩ := h.exists_bands
  obtain ⟨⟨hband, hL⟩, hflat, -⟩ := hb D
  rintro p ⟨hp, hr⟩
  obtain ⟨i, s, t, ht, rfl⟩ := hL.le hp
  have hc : Continuous fun u : ℝ => b D i (s, u) :=
    (hband.1 i).continuous.comp (Continuous.prodMk_right s)
  have ht' : t ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact abs_le.1 ht
  have hmem : t ∈ closure ((fun u : ℝ => b D i (s, u)) ⁻¹' range φ ∩ Ioo (-1 : ℝ) 1) :=
    (ho.preimage hc).inter_closure ⟨hr, ht'⟩
  refine map_mem_closure (f := fun u : ℝ => b D i (s, u)) hc hmem fun u hu => ?_
  obtain ⟨g, hg, -⟩ := hflat i s u (abs_lt.2 hu.2) hu.1
  exact ⟨g (s, u), hg.self_of_nhds.symm⟩

/-- With a point on a row no link is empty. -/
theorem nonempty_of_pos (h : IsBoxInsertion o φ x y L) (D) (p : Fin m ⊕ Fin n) :
    (L D : Set M).Nonempty :=
  ⟨_, end_mem h D p⟩

/-- The ends of the rows are strictly inside the sides of the square. -/
theorem abs_end_lt (h : IsBoxInsertion o φ x y L) (p) : |(boxEnd x y p).1| < 1 := by
  rcases p with i | j
  exacts [h.abs_bottom_lt i, h.abs_top_lt j]

/-- The tails stay out of the open square. -/
theorem one_le_abs_of_mem_boxTails {k l : ℕ} {u : Fin k → ℝ} {v : Fin l → ℝ} {w : ℝ × ℝ}
    (h : w ∈ boxTails u v) : 1 ≤ |w.2| := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact le_abs.2 (.inr (by linarith))
  · exact le_abs.2 (.inl h)

/-- Inner points of flat bands in the box are in the middle plane. -/
theorem flat_mem_plane {X : Type} [TopologicalSpace X] {ψ : EuclideanSpace ℝ (Fin 3) → X} {k : ℕ}
    {b : Fin k → ℝ × ℝ → X} (h : IsFlatInBox ψ b) {i : Fin k} {s t : ℝ} (ht : |t| < 1)
    (hr : b i (s, t) ∈ range ψ) : ∃ w, ψ (boxPlane w) = b i (s, t) := by
  obtain ⟨g, hg, -⟩ := h i s t ht hr
  exact ⟨g (s, t), hg.self_of_nhds.symm⟩

/-- A plane strip whose first parameter runs to the right is flat, its mirror image has the
wrong side up. -/
theorem flat_strip_and_mirror :
    IsFlatInBox id (fun (_ : Fin 1) (p : ℝ × ℝ) => boxPlane p) ∧
      ¬ IsFlatInBox id (fun (_ : Fin 1) (p : ℝ × ℝ) => boxPlane (p.2, p.1)) := by
  refine ⟨fun i s t _ _ => ⟨id, Eventually.of_forall fun p => rfl,
    by simp [ContinuousLinearMap.det]⟩, fun h => ?_⟩
  obtain ⟨g, hg, hdet⟩ := h 0 0 0 (by norm_num) (by simp)
  have he : g =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] fun p => (p.2, p.1) := by
    filter_upwards [hg] with p hp
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v 0, v 1)) hp
    simpa [boxPlane] using h0.symm
  have hd : fderiv ℝ g ((0 : ℝ), (0 : ℝ)) =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    he.fderiv_eq.trans (hasFDerivAt_snd.prodMk hasFDerivAt_fst).fderiv
  rw [hd, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two] at hdet
  norm_num [LinearMap.toMatrix_apply] at hdet

end Properties

/-- Strands of a crossingless drawing never meet, so different ends are different points, in
particular for the drawings of an insertion in space. -/
theorem ends_injective {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} :
    (∀ (D : TemperleyLiebB.Diagram m n) (T : Set (ℝ × ℝ)), IsSquareDrawing x y D T →
      Function.Injective (boxEnd x y)) ∧
    ∀ (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (L : TemperleyLiebB.Diagram m n → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      IsBoxInsertion o φ x y L → TemperleyLiebB.Diagram m n → Function.Injective (boxEnd x y) := by
  have key : ∀ (D : TemperleyLiebB.Diagram m n) (T : Set (ℝ × ℝ)), IsSquareDrawing x y D T →
      Function.Injective (boxEnd x y) := by
    rintro D T ⟨γ, hγ, -, hd, -⟩ p q hpq
    by_contra hne
    obtain ⟨-, hinj, h0, h1, -⟩ := hγ p
    by_cases hq : q = D.1 p
    · exact zero_ne_one (hinj (by simp) (by simp) (h0.trans ((hpq.trans (hq ▸ rfl)).trans h1.symm)))
    · exact Set.disjoint_left.1 (hd p q (Ne.symm hne) hq) ⟨0, by simp, h0⟩
        ⟨0, by simp, (hγ q).2.2.1.trans hpq.symm⟩
  refine ⟨key, fun o φ L h D => ?_⟩
  obtain ⟨k, b, hb, -⟩ := h.exists_bands
  obtain ⟨-, -, T, hT, -⟩ := hb D
  exact key D T hT


section TwoStrands

variable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)

/-- The closures of the two diagrams on two strands, two concentric circles and one circle that
turns back in the box, are an insertion. -/
theorem isBoxInsertion_link :
    IsBoxInsertion (Manifold.Orientation.euclidean 3) BoxClosure.box BoxClosure.ends
      BoxClosure.ends (BoxClosure.link hε hε1) where
  contMDiff := contMDiff_iff_contDiff.2 BoxClosure.contDiff_box
  preserves := BoxClosure.box_preserves
  injective := BoxClosure.box_injective
  strictMono_bottom := BoxClosure.ends_strictMono
  strictMono_top := BoxClosure.ends_strictMono
  abs_bottom_lt := fun i => (BoxClosure.abs_ends i).trans_lt (by norm_num)
  abs_top_lt := fun i => (BoxClosure.abs_ends i).trans_lt (by norm_num)
  exists_bands := ⟨fun D => (BoxClosure.bands ε D).1, fun D => (BoxClosure.bands ε D).2,
    fun D => ⟨⟨BoxClosure.isBandFamily_bands hε hε1 D, rfl⟩, BoxClosure.bands_flat hε hε1 D,
      have ⟨γ, ⟨h1, h2, h3⟩, h4⟩ := BoxClosure.exists_arcs ε D
      ⟨_, ⟨γ, h1, h2, h3, rfl⟩, h4⟩⟩,
    fun D D' => ⟨by
      simpa [centreLines, closedBox] using
        BoxClosure.bands_diff_eq hε hε1 D D' (A := {0}) (by simp) (by simp),
      BoxClosure.bands_diff_eq hε hε1 D D' (A := {t | |t| ≤ 1}) (fun _ h => h)
        fun _ h _ h' => h'.trans_le h⟩⟩

/-- The ends are numbered from the left. -/
theorem not_isBoxInsertion_reversed :
    ¬ IsBoxInsertion (Manifold.Orientation.euclidean 3) BoxClosure.box
      (BoxClosure.ends ∘ Fin.rev) (BoxClosure.ends ∘ Fin.rev) (BoxClosure.link hε hε1) := fun h =>
  absurd (h.strictMono_bottom (show (0 : Fin 2) < 1 by decide))
    (BoxClosure.ends_strictMono (show (0 : Fin 2) < 1 by decide)).not_gt

/-- Each link is the closure of its own diagram: the closures of the two diagrams exchanged are no
insertion, because two vertical strands pass the middle of the box. -/
theorem not_isBoxInsertion_exchanged :
    ¬ IsBoxInsertion (Manifold.Orientation.euclidean 3) BoxClosure.box BoxClosure.ends
      BoxClosure.ends fun D => BoxClosure.link hε hε1
        (if D = BoxClosure.vertical then BoxClosure.cupCap else BoxClosure.vertical) := by
  intro h
  obtain ⟨k, b, hb, -⟩ := h.exists_bands
  obtain ⟨⟨-, hL⟩, -, T, ⟨γ, hγ, -, -, rfl⟩, hc⟩ := hb BoxClosure.vertical
  obtain ⟨hcont, -, h0, h1, -⟩ := hγ (.inl 0)
  -- the strand passes height `0`
  obtain ⟨u, hu, hu0⟩ : (0 : ℝ) ∈ (fun u => (γ (.inl 0) u).2) '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one (continuous_snd.comp_continuousOn hcont) ⟨?_, ?_⟩
    · simp [h0, boxEnd]
    · simp [h1, boxEnd, BoxClosure.vertical]
  obtain ⟨⟨i, s, hs⟩, -⟩ := hc.ge ⟨γ (.inl 0) u, Or.inl (mem_iUnion.2 ⟨_, u, hu, rfl⟩), rfl⟩
  have hmem := hL.ge ⟨i, s, 0, by simp, hs⟩
  rw [if_pos rfl] at hmem
  change _ ∈ Skein.bandSet (BoxClosure.bands ε BoxClosure.cupCap).2 at hmem
  rw [BoxClosure.bands_cupCap] at hmem
  obtain ⟨j, v, t, ht, he⟩ := hmem
  refine BoxClosure.turn_ne_middle hε hε1 ht j v (γ (.inl 0) u).1 (he.trans ?_)
  show BoxClosure.box !₂[(γ (.inl 0) u).1, (γ (.inl 0) u).2, 0] = _
  rw [show (γ (.inl 0) u).2 = 0 from hu0]

/-- Outside the box the bands coincide, not only their centre lines: the closures with bands of
different widths are no insertion. -/
theorem not_isBoxInsertion_uneven :
    ¬ IsBoxInsertion (Manifold.Orientation.euclidean 3) BoxClosure.box BoxClosure.ends
      BoxClosure.ends BoxClosure.unevenLink := fun h =>
  have ⟨_, _, _, ho⟩ := h.exists_bands
  BoxClosure.unevenLink_diff_ne (ho _ _).2

end TwoStrands

section Closure

/-- Three-dimensional space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The increasing bijection of the line with `(-1, 1)`. -/
noncomputable def squash (u : ℝ) : ℝ := u / Real.sqrt (1 + u ^ 2)

/-- The inverse of `squash`. -/
noncomputable def spread (u : ℝ) : ℝ := u / Real.sqrt (1 - u ^ 2)

theorem abs_squash_lt (u : ℝ) : |squash u| < 1 := by
  have h : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [squash, abs_div, abs_of_pos h, div_lt_one h]
  exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem squash_spread {u : ℝ} (hu : |u| < 1) : squash (spread u) = u := by
  have h : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.1 hu]
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 h
  have h2 : 1 + spread u ^ 2 = 1 / (1 - u ^ 2) := by
    rw [spread, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [squash, h2, Real.sqrt_div' _ h.le, Real.sqrt_one, spread]
  field_simp

theorem spread_squash (u : ℝ) : spread (squash u) = u := by
  have h : 0 < 1 + u ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 h
  have h2 : 1 - squash u ^ 2 = 1 / (1 + u ^ 2) := by
    rw [squash, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  rw [spread, h2, Real.sqrt_div' _ h.le, Real.sqrt_one, squash]
  field_simp

theorem hasDerivAt_squash (u : ℝ) : ∃ c > 0, HasDerivAt squash c u := by
  have h : 0 < 1 + u ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 h
  refine ⟨_, ?_, (hasDerivAt_id u).div (((hasDerivAt_pow 2 u).const_add 1).sqrt h.ne') hs.ne'⟩
  refine div_pos ?_ (by positivity)
  have : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt h.le
  simp only [id_eq, Nat.cast_ofNat, one_mul, Nat.add_one_sub_one, pow_one]
  rw [sub_pos, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem hasDerivAt_spread {u : ℝ} (hu : |u| < 1) : ∃ c > 0, HasDerivAt spread c u := by
  have h : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.1 hu]
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 h
  refine ⟨_, ?_, (hasDerivAt_id u).div (((hasDerivAt_pow 2 u).const_sub 1).sqrt h.ne') hs.ne'⟩
  refine div_pos ?_ (by positivity)
  have : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h.le
  simp only [id_eq, Nat.cast_ofNat, one_mul, Nat.add_one_sub_one, pow_one]
  rw [sub_pos, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- The box `(-1, 1) × (-1, 1) × ℝ`. -/
noncomputable def box (q : Space) : Space := !₂[squash (q 0), squash (q 1), q 2]

theorem box_boxPlane (w : ℝ × ℝ) : box (boxPlane w) = !₂[squash w.1, squash w.2, 0] := by
  simp [box, boxPlane]

theorem contDiff_box : ContDiff ℝ ∞ box := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ContDiff ℝ ∞ squash := contDiff_id.div
    ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => by positivity)
    fun u => (Real.sqrt_pos.2 (by positivity)).ne'
  fin_cases i <;> simp [box]
  · exact h.comp (contDiff_euclidean.1 contDiff_id 0)
  · exact h.comp (contDiff_euclidean.1 contDiff_id 1)
  · exact contDiff_euclidean.1 contDiff_id 2

theorem range_box : range box = {q | |q 0| < 1 ∧ |q 1| < 1} := by
  ext q
  refine ⟨?_, fun ⟨h0, h1⟩ => ⟨!₂[spread (q 0), spread (q 1), q 2], ?_⟩⟩
  · rintro ⟨p, rfl⟩
    simp [box, abs_squash_lt]
  · ext i
    fin_cases i <;> simp [box, squash_spread h0, squash_spread h1]

theorem box_injective : Function.Injective box := fun p q h => by
  have h0 := congrArg (fun v : Space => spread (v 0)) h
  have h1 := congrArg (fun v : Space => spread (v 1)) h
  have h2 := congrArg (fun v : Space => v 2) h
  simp [box, spread_squash] at h0 h1 h2
  ext i
  fin_cases i <;> assumption

theorem box_preserves :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) box := by
  intro z
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  obtain ⟨a, ha, hda⟩ := hasDerivAt_squash (z 0)
  obtain ⟨c, hc, hdc⟩ := hasDerivAt_squash (z 1)
  let D : Space →L[ℝ] Space :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.diagonal ![a, c, 1]))
  have hD : HasFDerivAt box D z := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine (hda.hasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
        ).congr_fderiv ?_
      ext v
      simp [D, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
      ring
    · refine (hdc.hasFDerivAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
        ).congr_fderiv ?_
      ext v
      simp [D, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
      ring
    · refine ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := z)).congr_fderiv ?_
      ext v
      simp [D, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  rw [hD.fderiv]
  show 0 < LinearMap.det (Matrix.toEuclideanLin (Matrix.diagonal ![a, c, 1]))
  rw [LinearMap.det_toLpLin, Matrix.det_diagonal]
  simp [Fin.prod_univ_three, ha, hc]

/-- The reciprocal size of the loop: the cosine near its straight piece, one half far from it. -/
noncomputable def shape (u : ℝ) : ℝ :=
  Real.smoothTransition (10 * u - 7) * u + (1 - Real.smoothTransition (10 * u - 7)) / 2

theorem shape_pos (u : ℝ) : 0 < shape u := by
  unfold shape
  have h0 := Real.smoothTransition.nonneg (10 * u - 7)
  have h1 := Real.smoothTransition.le_one (10 * u - 7)
  rcases le_or_gt u (7 / 10) with hu | hu
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · nlinarith

theorem shape_of_le {u : ℝ} (h : 4 / 5 ≤ u) : shape u = u := by
  rw [shape, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The angle at time `s`. -/
noncomputable def angle (s : ℝ) : ℝ := 2 * Real.pi * s

/-- The distance from the centre of the band. -/
noncomputable def radius (p : ℝ × ℝ) : ℝ := 3 / shape (Real.cos (angle p.1)) * (1 - p.2 / 8)

/-- The band round the centre `(-3, 0, 0)`, rising with slope `c` across its width. -/
noncomputable def band (c : ℝ) (_ : Fin 1) (p : ℝ × ℝ) : Space :=
  !₂[-3 + radius p * Real.cos (angle p.1), radius p * Real.sin (angle p.1), c * p.2]

theorem radius_pos {p : ℝ × ℝ} (h : |p.2| ≤ 1) : 0 < radius p :=
  mul_pos (div_pos (by norm_num) (shape_pos _)) (by linarith [(abs_le.1 h).2])

theorem contDiff_radius : ContDiff ℝ ∞ radius := by
  have hs : ContDiff ℝ ∞ shape := by
    have h : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (10 * u - 7) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact (h.mul contDiff_id).add ((contDiff_const.sub h).div_const 2)
  exact (contDiff_const.div (hs.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
    fun p => (shape_pos _).ne').mul (contDiff_const.sub (contDiff_snd.div_const 8))

theorem contDiff_band (c : ℝ) (i) : ContDiff ℝ ∞ (band c i) := by
  refine contDiff_euclidean.2 fun j => ?_
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (angle p.1) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (angle p.1) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  fin_cases j <;> simp [band]
  · exact contDiff_const.add (contDiff_radius.mul hc)
  · exact contDiff_radius.mul hs
  · exact contDiff_const.mul contDiff_snd

theorem band_add_one (c : ℝ) (i) (s t : ℝ) : band c i (s + 1, t) = band c i (s, t) := by
  simp [band, radius, angle, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem band_eq_band {c : ℝ} {i j : Fin 1} {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : band c i (s, t) = band c j (s', t')) : t = t' ∧ ∃ k : ℤ, s' = s + k := by
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  simp [band] at h0 h1
  have hr := radius_pos (p := (s, t)) ht
  have hr' := radius_pos (p := (s', t')) ht'
  have hsq : radius (s, t) ^ 2 = radius (s', t') ^ 2 := by
    linear_combination (radius (s, t) * Real.cos (angle s) + radius (s', t') * Real.cos (angle s'))
        * h0 + (radius (s, t) * Real.sin (angle s) + radius (s', t') * Real.sin (angle s')) * h1
      - radius (s, t) ^ 2 * Real.sin_sq_add_cos_sq (angle s)
      + radius (s', t') ^ 2 * Real.sin_sq_add_cos_sq (angle s')
  have he : radius (s, t) = radius (s', t') := by nlinarith
  rw [he] at h0 h1
  have hcos := mul_left_cancel₀ hr'.ne' h0
  have hsin := mul_left_cancel₀ hr'.ne' h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hcos.symm hsin.symm)
  refine ⟨?_, k, ?_⟩
  · simp only [radius, hcos] at he
    linarith [mul_left_cancel₀ (div_pos (by norm_num : (0 : ℝ) < 3) (shape_pos _)).ne' he]
  · have hk' : 2 * Real.pi * s' = 2 * Real.pi * (s + k) := by
      rw [angle, angle] at hk
      linear_combination hk
    exact mul_left_cancel₀ Real.two_pi_pos.ne' hk'

theorem injective_fderiv_band (c : ℝ) (i) {s t : ℝ} (ht : |t| ≤ 1) :
    Function.Injective (fderiv ℝ (band c i) (s, t)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hr := radius_pos (p := (s, t)) ht
  have hρ := ((contDiff_radius.differentiable (by simp)) (s, t)).hasFDerivAt
  have ha : HasFDerivAt (fun p : ℝ × ℝ => angle p.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
    hasFDerivAt_fst.const_mul _
  have hb := fun j => hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.1
    ((contDiff_band c i).differentiable (by simp) (s, t)).hasFDerivAt.hasFDerivWithinAt j)
  have h0' : HasFDerivAt (fun p : ℝ × ℝ => -3 + radius p * Real.cos (angle p.1)) _ (s, t) :=
    (hρ.mul ha.cos).const_add (-3)
  have h1' : HasFDerivAt (fun p : ℝ × ℝ => radius p * Real.sin (angle p.1)) _ (s, t) :=
    hρ.mul ha.sin
  have h0 := (hb 0).unique (h0'.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp [band]))
  have h1 := (hb 1).unique (h1'.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp [band]))
  have e0 := DFunLike.congr_fun h0 v
  have e1 := DFunLike.congr_fun h1 v
  simp [hv] at e0 e1
  have hv1 : v.1 = 0 := by
    have : radius (s, t) * (2 * Real.pi * v.1) = 0 := by
      linear_combination (Real.sin (angle s)) * e0 - (Real.cos (angle s)) * e1
        - radius (s, t) * (2 * Real.pi * v.1) * Real.sin_sq_add_cos_sq (angle s)
    simpa [hr.ne', Real.pi_ne_zero] using this
  have hline : HasDerivAt (fun u : ℝ => radius (s, u))
      (3 / shape (Real.cos (angle s)) * -(1 / 8)) t := by
    simpa [radius] using (((hasDerivAt_id t).div_const 8).const_sub 1).const_mul
      (3 / shape (Real.cos (angle s)))
  have hd : fderiv ℝ radius (s, t) (0, 1) = 3 / shape (Real.cos (angle s)) * -(1 / 8) :=
    ((hρ.comp_hasDerivAt t (show HasDerivAt (fun u : ℝ => (s, u)) (0, 1) t from
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique hline)
  have hvr : fderiv ℝ radius (s, t) v = 0 := by
    have hs := Real.sin_sq_add_cos_sq (angle s)
    rw [hv1] at e0 e1
    simp at e0 e1
    rcases e0 with h | h
    · rcases e1 with h' | h'
      · rw [h, h'] at hs; norm_num at hs
      · exact h'
    · exact h
  have hv2 : v.2 = 0 := by
    have hlin : fderiv ℝ radius (s, t) v = v.2 * fderiv ℝ radius (s, t) (0, 1) := by
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      ext <;> simp [hv1]
    rw [hlin, hd] at hvr
    simpa [(shape_pos _).ne'] using hvr
  exact Prod.ext hv1 hv2

theorem isBandFamily_band (c : ℝ) : Skein.IsBandFamily (𝓡 3) (band c) := by
  refine ⟨fun i => contMDiff_iff_contDiff.2 (contDiff_band c i), band_add_one c,
    fun i s t ht => by rw [mfderiv_eq_fderiv]; exact injective_fderiv_band c i ht,
    fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim i j, band_eq_band ht ht' h⟩,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩

/-- The framed link swept out by the band. -/
noncomputable def loop (c : ℝ) : Skein.FramedLink (𝓡 3) Space where
  carrier := Skein.bandSet (band c)
  exists_bands := ⟨1, band c, isBandFamily_band c, rfl⟩

/-- In the box the band is on its straight piece. -/
theorem cos_ge {p : ℝ × ℝ} {c : ℝ} (h : band c 0 p ∈ range box) (ht : |p.2| ≤ 1) :
    4 / 5 ≤ Real.cos (angle p.1) := by
  rw [range_box] at h
  obtain ⟨h0, h1⟩ := h
  simp [band, -abs_mul] at h0 h1
  have hr := radius_pos ht
  have hc : 0 < Real.cos (angle p.1) :=
    pos_of_mul_pos_right (by linarith [(abs_lt.1 h0).1] : 0 < radius p * _) hr.le
  have hlt : (radius p * Real.sin (angle p.1)) ^ 2 * 4 <
      (radius p * Real.cos (angle p.1)) ^ 2 := by
    nlinarith [abs_lt.1 h0, abs_lt.1 h1]
  have h4 : Real.sin (angle p.1) ^ 2 * 4 < Real.cos (angle p.1) ^ 2 := by
    nlinarith [hlt, sq_pos_of_pos hr]
  nlinarith [Real.sin_sq_add_cos_sq (angle p.1)]

/-- The plane coordinates of the band on its straight piece. -/
noncomputable def planar (p : ℝ × ℝ) : ℝ × ℝ :=
  (spread (-(3 * p.2 / 8)), spread (3 * (1 - p.2 / 8) * Real.tan (angle p.1)))

theorem band_straight {p : ℝ × ℝ} {c : ℝ} (h : 4 / 5 ≤ Real.cos (angle p.1)) :
    band c 0 p = !₂[-(3 * p.2 / 8), 3 * (1 - p.2 / 8) * Real.tan (angle p.1), c * p.2] := by
  have hc : Real.cos (angle p.1) ≠ 0 := by linarith
  simp only [band, radius, shape_of_le h, Real.tan_eq_sin_div_cos]
  ext j
  fin_cases j <;> simp <;> field_simp
  ring

theorem straight_lt {p : ℝ × ℝ} {c : ℝ} (h : band c 0 p ∈ range box) (ht : |p.2| ≤ 1) :
    |-(3 * p.2 / 8)| < 1 ∧ |3 * (1 - p.2 / 8) * Real.tan (angle p.1)| < 1 := by
  have hb := band_straight (c := c) (cos_ge h ht)
  rw [range_box, mem_ofPred_eq, hb] at h
  simpa using h

theorem isFlatInBox_band : IsFlatInBox box (band 0) := by
  intro i s t ht hr
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨h0, h1⟩ := straight_lt (p := (s, t)) hr ht.le
  have hc := cos_ge (p := (s, t)) hr ht.le
  have hc0 : Real.cos (angle s) ≠ 0 := by linarith
  have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), band 0 0 p ∈ range box ∧ |p.2| < 1 := by
    rw [range_box]
    have hbc := (contDiff_band 0 0).continuous
    rw [range_box] at hr
    exact ((isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp hbc).abs continuous_const).inter
      (isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp hbc).abs continuous_const) |>.inter
      (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds ⟨hr, ht⟩
  refine ⟨planar, hopen.mono fun p hp => ?_, ?_⟩
  · obtain ⟨h0', h1'⟩ := straight_lt hp.1 hp.2.le
    rw [band_straight (cos_ge hp.1 hp.2.le), box_boxPlane, planar]
    simp [squash_spread h0', squash_spread h1']
  · obtain ⟨a, ha, hda⟩ := hasDerivAt_spread h0
    obtain ⟨c, hc', hdc⟩ := hasDerivAt_spread h1
    have hx : HasFDerivAt (spread ∘ fun p : ℝ × ℝ => -(3 * p.2 / 8)) _ (s, t) :=
      hda.comp_hasFDerivAt (s, t)
        (show HasFDerivAt (fun p : ℝ × ℝ => -(3 * p.2 / 8)) _ (s, t) from
          (((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t))).const_mul 3).mul_const (8 : ℝ)⁻¹).neg)
    have htan : HasFDerivAt (fun p : ℝ × ℝ => Real.tan (angle p.1)) _ (s, t) :=
      ((Real.hasDerivAt_tan hc0).comp_hasFDerivAt (s, t) (show HasFDerivAt
          (fun p : ℝ × ℝ => angle p.1) _ (s, t) from
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, t))).const_mul (2 * Real.pi)) :)
    have hy : HasFDerivAt
        (spread ∘ fun p : ℝ × ℝ => 3 * (1 - p.2 / 8) * Real.tan (angle p.1)) _ (s, t) :=
      hdc.comp_hasFDerivAt (s, t) (((((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t))).mul_const
        (8 : ℝ)⁻¹).const_sub 1).const_mul 3).mul htan)
    rw [(show HasFDerivAt planar _ (s, t) from hx.prodMk hy).fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
    have : 0 < 1 - t / 8 := by linarith [(abs_lt.1 ht).2]
    positivity

/-- The single strand. -/
def one : Fin 1 → ℝ := fun _ => 0

theorem square_union_tails :
    {w : ℝ × ℝ | |w.2| ≤ 1 ∧ w.1 = 0} ∪ boxTails one one = {w | w.1 = 0} := by
  ext w
  refine ⟨?_, fun h => ?_⟩
  · rintro (h | ⟨-, i, h⟩ | ⟨-, i, h⟩)
    exacts [h.2, h, h]
  · rcases le_or_gt |w.2| 1 with h' | h'
    · exact .inl ⟨h', h⟩
    · rcases lt_abs.1 h' with h' | h'
      · exact .inr (.inr ⟨h'.le, 0, h⟩)
      · exact .inr (.inl ⟨by linarith, 0, h⟩)

theorem isSquareDrawing_one (D : TemperleyLiebB.Diagram 1 1) :
    IsSquareDrawing one one D {w : ℝ × ℝ | |w.2| ≤ 1 ∧ w.1 = 0} := by
  have hD : ∀ p, D.1 p = p.swap := by
    rintro (p | p) <;> rcases h : D.1 _ with q | q
    all_goals first
      | exact congrArg _ (Subsingleton.elim _ _)
      | exact absurd (h.trans (congrArg _ (Subsingleton.elim _ _))) (D.2.2.1 _)
  let σ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => 1) fun _ => -1
  let γ : Fin 1 ⊕ Fin 1 → ℝ → ℝ × ℝ := fun p u => (0, σ p * (2 * u - 1))
  have him : ∀ p, γ p '' Icc (0 : ℝ) 1 = {w : ℝ × ℝ | |w.2| ≤ 1 ∧ w.1 = 0} := by
    intro p
    ext ⟨a, c⟩
    refine ⟨?_, fun ⟨h, (ha : a = 0)⟩ => ?_⟩
    · rintro ⟨u, ⟨h0, h1⟩, h⟩
      simp only [← h, mem_ofPred_eq, γ]
      refine ⟨abs_le.2 ?_, trivial⟩
      rcases p with _ | _ <;> simp only [σ, Sum.elim_inl, Sum.elim_inr] <;> constructor <;> linarith
    · subst ha
      obtain ⟨hl, hu⟩ := abs_le.1 h
      refine ⟨(σ p * c + 1) / 2, ?_, ?_⟩ <;> rcases p with _ | _ <;>
        simp only [σ, γ, Sum.elim_inl, Sum.elim_inr, mem_Icc, Prod.mk.injEq, true_and]
      · constructor <;> linarith
      · constructor <;> linarith
      · ring
      · ring
  refine ⟨γ, fun p => ⟨by fun_prop, fun u _ v _ h => ?_, ?_, ?_, fun u ⟨h0, h1⟩ => ?_⟩,
    fun p => by rw [him, him], fun p q h h' => ?_, by simp [him, iUnion_const]⟩
  · have := congrArg Prod.snd h
    rcases p with _ | _ <;> simp only [γ, σ, Sum.elim_inl, Sum.elim_inr] at this <;> linarith
  · rcases p with _ | _ <;> simp [γ, σ, boxEnd, one]
  · rcases p with _ | _ <;> simp [γ, σ, boxEnd, one, hD] <;> norm_num
  · rcases p with _ | _ <;> simp [γ, σ] <;> constructor <;> linarith
  · refine absurd ?_ h'
    rw [hD]
    rcases p with p | p <;> rcases q with q | q
    all_goals first
      | exact congrArg _ (Subsingleton.elim _ _)
      | exact absurd (congrArg _ (Subsingleton.elim q p)) h

theorem centreLines_band :
    centreLines (band 0) ∩ range box =
      (fun w => box (boxPlane w)) '' {w : ℝ × ℝ | w.1 = 0} := by
  ext q
  constructor
  · rintro ⟨⟨i, s, rfl⟩, hr⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨-, h1⟩ := straight_lt (p := (s, (0 : ℝ))) hr (by norm_num)
    refine ⟨(0, spread (3 * Real.tan (angle s))), rfl, ?_⟩
    rw [band_straight (cos_ge (p := (s, (0 : ℝ))) hr (by norm_num))]
    have h1' : |3 * Real.tan (angle s)| < 1 := by simpa [-abs_mul] using h1
    simp [box_boxPlane, squash_spread h1', show squash 0 = 0 by simp [squash]]
  · rintro ⟨⟨a, c⟩, (rfl : a = 0), rfl⟩
    refine ⟨⟨0, Real.arctan (squash c / 3) / (2 * Real.pi), ?_⟩, mem_range_self _⟩
    have he : angle (Real.arctan (squash c / 3) / (2 * Real.pi)) =
        Real.arctan (squash c / 3) := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    have hsq : (squash c / 3) ^ 2 ≤ 1 / 9 := by
      nlinarith [abs_lt.1 (abs_squash_lt c)]
    rw [band_straight]
    · simp [he, Real.tan_arctan, box_boxPlane, show squash 0 = 0 by simp [squash]]
      ring
    · simp only [he, Real.cos_arctan]
      rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
      have : Real.sqrt (1 + (squash c / 3) ^ 2) ≤ 5 / 4 :=
        Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      linarith

/-- The closure of one strand is an insertion. -/
theorem isBoxInsertion_loop :
    IsBoxInsertion (Manifold.Orientation.euclidean 3) box one one
      fun _ : TemperleyLiebB.Diagram 1 1 => loop 0 where
  contMDiff := contMDiff_iff_contDiff.2 contDiff_box
  preserves := box_preserves
  injective := box_injective
  strictMono_bottom := Subsingleton.strictMono _
  strictMono_top := Subsingleton.strictMono _
  abs_bottom_lt := fun _ => by simp [one]
  abs_top_lt := fun _ => by simp [one]
  exists_bands := ⟨fun _ => 1, fun _ => band 0,
    fun D => ⟨⟨isBandFamily_band 0, rfl⟩, isFlatInBox_band, _, isSquareDrawing_one D,
      centreLines_band.trans (by rw [square_union_tails])⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- A band that rises across its width is no insertion: it leaves the middle plane in the box. -/
theorem not_isBoxInsertion_tilted :
    ¬ IsBoxInsertion (Manifold.Orientation.euclidean 3) box one one
      fun _ : TemperleyLiebB.Diagram 1 1 => loop (1 / 10) := by
  intro h
  have ho : IsOpen (range box) := by
    rw [range_box]
    exact (isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const)
  have hs : band (1 / 10) 0 (0, 1 / 2) = !₂[-(3 / 16), 0, 1 / 20] := by
    rw [band_straight (by simp [angle]; norm_num)]
    ext j
    fin_cases j <;> simp [angle] <;> norm_num
  have hmem : band (1 / 10) 0 (0, 1 / 2) ∈
      closure (range fun w => box (boxPlane w)) :=
    subset_closure_plane h ho ⟨Sum.swap, by decide⟩
      ⟨⟨0, 0, 1 / 2, by norm_num [abs_of_pos], rfl⟩, by rw [hs, range_box]; norm_num [abs_of_pos]⟩
  have hsub : closure (range fun w => box (boxPlane w)) ⊆ {q : Space | q 2 = 0} :=
    closure_minimal (range_subset_iff.2 fun w => by simp [box_boxPlane])
      (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const)
  have := hsub hmem
  rw [hs] at this
  simp at this

/-- The closure of the strand at `0` is no insertion at `1 / 2`. -/
theorem not_isBoxInsertion_shifted :
    ¬ IsBoxInsertion (Manifold.Orientation.euclidean 3) box (fun _ : Fin 1 => (1 / 2 : ℝ))
      (fun _ : Fin 1 => (1 / 2 : ℝ)) fun _ : TemperleyLiebB.Diagram 1 1 => loop 0 := by
  intro h
  obtain ⟨i, s, t, ht, he⟩ := end_mem h ⟨Sum.swap, by decide⟩ (Sum.inr 0)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hr : band 0 0 (s, t) ∈ range box := ⟨_, he.symm⟩
  rw [band_straight (cos_ge hr ht)] at he
  have h0 := congrArg (fun v : Space => v 0) he
  simp [box_boxPlane, boxEnd, squash] at h0
  have h4 : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) < 6 / 5 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h5 : (3 / 8 : ℝ) < 1 / 2 / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    linarith
  norm_num at h0 h5
  linarith [(abs_le.1 ht).1]

end Closure

end Export.BoxInsertionTest
