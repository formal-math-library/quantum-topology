/-
Squares on the line of depth one at a boundary point.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Coordinates
import Canon.Lemmas.DefectTQFT.FRS.Existence.SquareFaces
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart

/-!
# Tilted squares at the boundary

At a boundary point a disc of a chart of a collar gives coordinates in which the depth is the
first one and the push adds `1` to it.  A square there is centred on the line of depth `1`, its
bases tilted, its top forwards along the boundary; with the boundary it may be added to a set.

## Main definitions

* `DefectTQFT.FRS.BoundaryFrame c o q`: the coordinates.
* `DefectTQFT.FRS.BoundaryFrame.square F K L`: the square of half height `L` and tilt `K`.

## Main results

* `DefectTQFT.FRS.exists_boundaryFrame`, `DefectTQFT.FRS.BoundaryFrame.fills_square`.
-/

open Set Filter Manifold Metric Topology RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane Disc)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- The points of the plane of depth in `[0, 2)` near the place of the centre of `E`. -/
def strip (E : Disc X) : Set Plane :=
  {z | z 0 ∈ Ico (0 : ℝ) 2 ∧ z 1 ∈ Ioo (E.centre 1 - E.radius) (E.centre 1 + E.radius)}

omit [IsManifold (𝓡∂ 2) ∞ X] in
theorem strip_mem_nhds {E : Disc X} {z : Plane} (hz : z ∈ strip E) (h0 : 0 < z 0) :
    strip E ∈ 𝓝 z :=
  mem_of_superset (((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))).mem_nhds
      ⟨⟨h0, hz.1.2⟩, hz.2⟩) fun _ hw => ⟨Ioo_subset_Ico_self hw.1, hw.2⟩

/-- Coordinates of the collar `c` at the boundary point `q`: the depth is the first, and `sign`
times the second increases forwards for the orientation `o`. -/
structure BoundaryFrame (c : BoundaryCollar X) (o : Manifold.Orientation (𝓡∂ 2) X) (q : X) where
  /-- The disc. -/
  disc : Disc X
  /-- The forward direction. -/
  sign : ℝ
  sign_eq : sign = 1 ∨ sign = -1
  centre_zero : disc.centre 0 = 0
  centrePt_eq : disc.centrePt = q
  radius_le : disc.radius ≤ 1 / 2
  mem_target : ∀ t ∈ Ico (0 : ℝ) 2, ∀ x, |x - disc.centre 1| ≤ disc.radius →
    !₂[t, x] ∈ disc.coord.target
  depth_eq : ∀ t ∈ Ico (0 : ℝ) 2, ∀ x, |x - disc.centre 1| ≤ disc.radius →
    c.depth (disc.coord.symm !₂[t, x]) = t
  proj_eq : ∀ t ∈ Ico (0 : ℝ) 2, ∀ x, |x - disc.centre 1| ≤ disc.radius →
    c.proj (disc.coord.symm !₂[t, x]) = disc.coord.symm !₂[0, x]
  push_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |x - disc.centre 1| ≤ disc.radius →
    c.push (disc.coord.symm !₂[t, x]) = disc.coord.symm !₂[t + 1, x]
  drawing : IsDrawingMap disc.coord.symm (strip disc)
  positive : ∀ z ∈ strip disc, ∀ a b : Plane,
    IsPositivePair o (disc.coord.symm z) (drawDeriv disc.coord.symm (strip disc) z a)
      (drawDeriv disc.coord.symm (strip disc) z b) ↔ 0 < -sign * area a b

/-- **Frames exist**, in every neighbourhood. -/
theorem exists_boundaryFrame (c : BoundaryCollar X) (o : Manifold.Orientation (𝓡∂ 2) X) {q : X}
    (hq : q ∈ (𝓡∂ 2).boundary X) {Nb : Set X} (hNb : Nb ∈ 𝓝 q) :
    ∃ F : BoundaryFrame c o q, F.disc.carrier ⊆ Nb := by
  obtain ⟨φ, hφ, u, δ, hδ, hsrc, hx, hchart⟩ := c.exists_chart hq
  obtain ⟨E₀, hE₀c, hE₀u, hE₀q⟩ := Disc.exists_centred hφ hsrc
  rw [hx] at hE₀u
  obtain ⟨r₀, hr₀, hr₀E, hsub⟩ := E₀.exists_shrink_subset (hE₀q.symm ▸ hNb)
  set r := min r₀ (min (δ / 2) (1 / 2)) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min (half_pos hδ) one_half_pos)
  set E := E₀.shrink r hr0 ((min_le_left _ _).trans hr₀E) with hE
  have hEc : E.centre = !₂[0, u] := hE₀u
  have hcoord : E.coord = φ.extend (𝓡∂ 2) := by rw [← hE₀c]; rfl
  have hband : ∀ x, |x - E.centre 1| ≤ E.radius → x ∈ Ioo (u - δ) (u + δ) := fun x hx' => by
    have h1 : E.centre 1 = u := by rw [hEc]; rfl
    have h2 : E.radius ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [h1] at hx'
    constructor <;> linarith [abs_le.1 hx', h2, hδ]
  have hz : ∀ z : Plane, z = !₂[z 0, z 1] := fun z => by ext i; fin_cases i <;> rfl
  have hne : (interior (strip E)).Nonempty := ⟨!₂[1, E.centre 1], mem_interior_iff_mem_nhds.2
    (strip_mem_nhds ⟨⟨by norm_num, by norm_num⟩, by simp [E.radius_pos]⟩ (by norm_num))⟩
  have hconv : Convex ℝ (strip E) :=
    ((convex_Ico (0 : ℝ) 2).linear_preimage (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap).inter
      ((convex_Ioo (E.centre 1 - E.radius) (E.centre 1 + E.radius)).linear_preimage
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)
  have hD : IsDrawingMap (id ∘ (φ.extend (𝓡∂ 2)).symm ∘ id) (strip E) :=
    isDrawingMap_chart hφ hconv hne contDiff_id (injOn_id _)
      (fun z _ => by rw [fderiv_id]; exact fun a b h => h)
      (fun z hzU => by
        rw [id_eq, hz z]
        exact (hchart _ hzU.1 _ (hband _ (abs_le.2
          ⟨by linarith [hzU.2.1], by linarith [hzU.2.2]⟩))).1)
      contMDiff_id Function.injective_id fun z _ => by rw [mfderiv_id]; exact fun a b h => h
  have hD' : IsDrawingMap E.coord.symm (strip E) := by
    rw [hcoord]
    exact hD
  obtain ⟨σ, hσ, hsign⟩ := hD'.exists_sign o
  refine ⟨⟨E, -σ, hσ.symm.imp (by rintro rfl; norm_num) (by rintro rfl; norm_num), ?_, hE₀q,
    (min_le_right _ _).trans (min_le_right _ _), ?_, ?_, ?_, ?_, hD',
    fun z hzU a b => by rw [neg_neg]; exact hsign z hzU a b⟩,
    hsub r hr0 ((min_le_left _ _).trans hr₀E) (min_le_left _ _)⟩
  · rw [hEc]
    rfl
  all_goals intro t ht x hxE; rw [hcoord]
  · exact (hchart t ht x (hband x hxE)).1
  · exact (hchart t ht x (hband x hxE)).2.1
  · exact (hchart t ht x (hband x hxE)).2.2.1
  · exact (hchart t ⟨ht.1, ht.2.trans_lt one_lt_two⟩ x (hband x hxE)).2.2.2 ht.2

namespace BoundaryFrame

variable {c : BoundaryCollar X} {o : Manifold.Orientation (𝓡∂ 2) X} {q : X}
  (F : BoundaryFrame c o q)

theorem sign_mul_self : F.sign * F.sign = 1 := by
  rcases F.sign_eq with h | h <;> simp [h]

theorem abs_sign : |F.sign| = 1 := by
  rcases F.sign_eq with h | h <;> simp [h]

theorem centre_eq : F.disc.centre = !₂[0, F.disc.centre 1] := by
  ext i
  fin_cases i
  exacts [F.centre_zero, rfl]

theorem eq_pair (z : Plane) : z = !₂[z 0, z 1] := by
  ext i
  fin_cases i <;> rfl

/-- The depth along the drawing is the first coordinate. -/
theorem mfderiv_depth [T2Space X] {z : Plane} (hz : z ∈ strip F.disc) (a : Plane) :
    (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (F.disc.coord.symm z)
      (drawDeriv F.disc.coord.symm (strip F.disc) z a)) = a 0 := by
  have h1 := (c.contMDiff_depth.mdifferentiableAt (x := F.disc.coord.symm z)
      (by simp)).hasMFDerivAt
    |>.comp_hasMFDerivWithinAt z (F.drawing.hasMFDerivWithinAt hz)
  have hd : ∀ w ∈ strip F.disc, c.depth (F.disc.coord.symm w) = w 0 := fun w hw => by
    rw [eq_pair w]
    exact F.depth_eq _ hw.1 _
      (abs_le.2 ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) (c.depth ∘ F.disc.coord.symm) (strip F.disc) z
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0) :=
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ)
      (0 : Fin 2)).hasFDerivWithinAt.hasMFDerivWithinAt).congr_mono hd (hd z hz) Subset.rfl
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L a)
    ((F.drawing.uniqueDiffOn z hz).uniqueMDiffWithinAt.eq h1 h2)

/-- A slot whose velocity points forwards with the sign `d` is one going that way. -/
theorem forward [T2Space X] {z w : Plane} (hz : z ∈ strip F.disc) (hw0 : w 0 = 0) {d : ℝ}
    (hw : 0 < d * (F.sign * w 1)) (v : TangentSpace (𝓡∂ 2) (F.disc.coord.symm z))
    (hv : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (F.disc.coord.symm z) v) < 0) :
    IsPositivePair o (F.disc.coord.symm z) v
      (d • drawDeriv F.disc.coord.symm (strip F.disc) z w) := by
  have hsurj : Function.Surjective (drawDeriv F.disc.coord.symm (strip F.disc) z) :=
    (LinearMap.injective_iff_surjective
      (f := (drawDeriv F.disc.coord.symm (strip F.disc) z).toLinearMap)).1
      (F.drawing.injective_drawDeriv hz)
  obtain ⟨a, rfl⟩ := hsurj v
  rw [F.mfderiv_depth hz a] at hv
  erw [← map_smul]
  refine (F.positive z hz _ _).2 ?_
  simp only [area, PiLp.smul_apply, smul_eq_mul, hw0]
  nlinarith

/-- The second coordinate from the centre, forwards, plus `K` times the depth from `1`. -/
def height (K : ℝ) (z : Plane) : ℝ :=
  F.sign * (z 1 - F.disc.centre 1) + K * (z 0 - 1)

/-- The corner of the square. -/
def corner (K L : ℝ) : Plane :=
  !₂[1 + 2 * L, F.disc.centre 1 - F.sign * (2 * K * L + L)]

/-- The side along the bases. -/
def base (K L : ℝ) : Plane := !₂[-(4 * L), 4 * K * L * F.sign]

/-- The side from bottom to top. -/
def rise (L : ℝ) : Plane := !₂[0, 2 * L * F.sign]

/-- The square, smaller depths on its right. -/
def square (K L : ℝ) : ℝ × ℝ → Plane :=
  affineSquare (F.corner K L) (F.base K L) (F.rise L)

theorem square_apply (K L : ℝ) (p : ℝ × ℝ) :
    F.square K L p 0 = 1 + 2 * L * (1 - 2 * p.1) ∧
      F.square K L p 1 =
        F.disc.centre 1 + F.sign * (2 * K * L * (2 * p.1 - 1) + L * (2 * p.2 - 1)) := by
  constructor <;> simp [square, corner, base, rise, affineSquare] <;> ring

theorem height_square (K L : ℝ) (p : ℝ × ℝ) :
    F.height K (F.square K L p) = L * (2 * p.2 - 1) := by
  obtain ⟨h0, h1⟩ := F.square_apply K L p
  rw [height, h0, h1]
  linear_combination (2 * K * L * (2 * p.1 - 1) + L * (2 * p.2 - 1)) * F.sign_mul_self

/-- The places of a point in the square. -/
theorem square_places {K L : ℝ} (hL : 0 < L) (z : Plane) :
    F.square K L ((1 - (z 0 - 1) / (2 * L)) / 2, (1 + F.height K z / L) / 2) = z := by
  obtain ⟨h0, h1⟩ := F.square_apply K L ((1 - (z 0 - 1) / (2 * L)) / 2, (1 + F.height K z / L) / 2)
  have hL0 := hL.ne'
  ext i
  fin_cases i
  · refine h0.trans ?_
    show _ = z 0
    field_simp
    ring
  · refine h1.trans ?_
    show _ = z 1
    simp only [height]
    field_simp
    linear_combination (z 1 - F.disc.centre 1) * F.sign_mul_self

theorem mem_square_iff {K L : ℝ} (hL : 0 < L) {z : Plane} :
    z ∈ F.square K L '' unitSquare ↔ |z 0 - 1| ≤ 2 * L ∧ |F.height K z| ≤ L := by
  constructor
  · rintro ⟨p, ⟨⟨h10, h11⟩, h20, h21⟩, rfl⟩
    rw [(F.square_apply K L p).1, F.height_square, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h1 h2
    refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, F.square_places hL z⟩ <;> field_simp <;> linarith

theorem area_pos {K L : ℝ} (hL : 0 < L) : 0 < -F.sign * area (F.base K L) (F.rise L) := by
  have h : -F.sign * area (F.base K L) (F.rise L) = 8 * (L * L) * (F.sign * F.sign) := by
    simp [area, base, rise]
    ring
  rw [h, F.sign_mul_self]
  positivity

theorem injective_square {K L : ℝ} (hL : 0 < L) : Function.Injective (F.square K L) :=
  affineSquare_injective fun h => by simpa [h] using F.area_pos (K := K) hL

/-- A square of small size lies well inside the frame. -/
theorem square_small {K L r : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hr : (3 + 2 * K) * L < r)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    |F.square K L p 0 - 1| + |F.square K L p 1 - F.disc.centre 1| < r := by
  obtain ⟨h1, h2⟩ := (F.mem_square_iff hL).1 (mem_image_of_mem _ hp)
  have h3 : |F.square K L p 1 - F.disc.centre 1| ≤
      |F.height K (F.square K L p)| + K * |F.square K L p 0 - 1| := by
    have h := abs_sub (F.height K (F.square K L p)) (K * (F.square K L p 0 - 1))
    rwa [height, add_sub_cancel_right, abs_mul, F.abs_sign, one_mul, abs_mul K,
      abs_of_nonneg hK] at h
  linarith [mul_le_mul_of_nonneg_left h1 hK]

variable {K L r : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (hr : (3 + 2 * K) * L < r)
  (hrR : r ≤ F.disc.radius)

include hK hL hr hrR

theorem square_mem_strip : MapsTo (F.square K L) unitSquare (strip F.disc) := fun p hp => by
  have h := F.square_small hK hL hr hp
  have h0 := abs_nonneg (F.square K L p 0 - 1)
  have h1 := abs_nonneg (F.square K L p 1 - F.disc.centre 1)
  have h0' : |F.square K L p 0 - 1| < 1 := by linarith [F.radius_le]
  have h1' : |F.square K L p 1 - F.disc.centre 1| < F.disc.radius := by linarith
  rw [abs_lt] at h0' h1'
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The square has positive depths. -/
theorem square_pos {p : ℝ × ℝ} (hp : p ∈ unitSquare) : 0 < F.square K L p 0 := by
  have h := F.square_small hK hL hr hp
  linarith [abs_nonneg (F.square K L p 1 - F.disc.centre 1), neg_abs_le (F.square K L p 0 - 1),
    F.radius_le]

/-- The point of depth at least `1` in the square is a moved one near the centre. -/
theorem square_moved {p : ℝ × ℝ} (hp : p ∈ unitSquare) (h : 1 ≤ F.square K L p 0) :
    ∃ y, c.push y = F.disc.coord.symm (F.square K L p) ∧
      y ∈ (F.disc.shrink r (lt_of_le_of_lt (by positivity) hr) hrR).openPart ∧
      F.disc.coord y = !₂[F.square K L p 0 - 1, F.square K L p 1] := by
  have hs := F.square_small hK hL hr hp
  have h0 := abs_nonneg (F.square K L p 0 - 1)
  have h1 := abs_nonneg (F.square K L p 1 - F.disc.centre 1)
  have ht : F.square K L p 0 - 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [le_abs_self (F.square K L p 0 - 1), F.radius_le]⟩
  have hx : |F.square K L p 1 - F.disc.centre 1| ≤ F.disc.radius := by linarith
  have hT := F.mem_target _ ⟨ht.1, ht.2.trans_lt one_lt_two⟩ _ hx
  refine ⟨_, ?_, ⟨?_, ?_⟩, F.disc.coord.right_inv hT⟩
  · rw [F.push_eq _ ht _ hx, sub_add_cancel, ← eq_pair]
  · exact F.disc.coord_source ▸ F.disc.coord.map_target hT
  · show F.disc.coord _ ∈ ball F.disc.centre r
    rw [F.disc.coord.right_inv hT, mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hs
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, F.centre_zero, sub_zero,
      Real.norm_eq_abs]
    nlinarith [mul_nonneg h0 h1]

/-- The square lies over a small disc at the centre. -/
theorem image_square_subset : (F.disc.coord.symm ∘ F.square K L) '' unitSquare ⊆
    c.push '' (F.disc.shrink r (lt_of_le_of_lt (by positivity) hr) hrR).openPart ∪
      {x | c.depth x < 1 ∧
        c.proj x ∈ (F.disc.shrink r (lt_of_le_of_lt (by positivity) hr) hrR).openPart} := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hd, hx'⟩ := F.square_mem_strip hK hL hr hrR hp
  have hs := F.square_small hK hL hr hp
  have hx : |F.square K L p 1 - F.disc.centre 1| ≤ F.disc.radius := by
    linarith [abs_nonneg (F.square K L p 0 - 1)]
  by_cases h : 1 ≤ F.square K L p 0
  · obtain ⟨y, hy, hyW, -⟩ := F.square_moved hK hL hr hrR hp h
    exact Or.inl ⟨y, hyW, hy⟩
  · have hp' := eq_pair (F.square K L p)
    refine Or.inr ⟨?_, ?_⟩
    · rw [Function.comp_apply, hp', F.depth_eq _ hd _ hx]
      exact not_le.1 h
    · rw [Function.comp_apply, hp', F.proj_eq _ hd _ hx]
      have hT := F.mem_target 0 ⟨le_rfl, two_pos⟩ _ hx
      refine ⟨F.disc.coord_source ▸ F.disc.coord.map_target hT, ?_⟩
      show F.disc.coord _ ∈ ball F.disc.centre r
      rw [F.disc.coord.right_inv hT, mem_ball, dist_eq_norm, EuclideanSpace.norm_eq,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, F.centre_zero,
        sub_zero, norm_zero, Real.norm_eq_abs]
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_abs]
      linarith [abs_nonneg (F.square K L p 0 - 1)]

/-- The square crosses the depth `1` along its middle line, over the centre there. -/
theorem crosses : CrossesAt c.depth (F.disc.coord.symm ∘ F.square K L) (1 / 2) ∧
    c.proj (F.disc.coord.symm (F.square K L (1 / 2, 1 / 2))) = q := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨hd, hx⟩ := F.square_mem_strip hK hL hr hrR hp
    rw [Function.comp_apply, eq_pair (F.square K L p), F.depth_eq _ hd _
      (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), (F.square_apply K L p).1]
    constructor <;> constructor <;> intro h <;> nlinarith
  · have he : F.square K L (1 / 2, 1 / 2) = !₂[1, F.disc.centre 1] := by
      obtain ⟨h0, h1⟩ := F.square_apply K L (1 / 2, 1 / 2)
      rw [eq_pair (F.square K L _), h0, h1]
      ext i
      fin_cases i <;> simp
    rw [he, F.proj_eq 1 ⟨zero_le_one, one_lt_two⟩ _ (by simpa using F.disc.radius_pos.le),
      ← F.centre_eq]
    exact F.centrePt_eq

/-- The square is inside. -/
theorem square_interior [T2Space X] {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    F.disc.coord.symm (F.square K L p) ∈ (𝓡∂ 2).interior X := by
  obtain ⟨hd, hx⟩ := F.square_mem_strip hK hL hr hrR hp
  rw [← ModelWithCorners.compl_boundary]
  intro hb
  have h := (c.isCollar.1.eq_zero_iff _).2 hb
  rw [eq_pair (F.square K L p), F.depth_eq _ hd _
    (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)] at h
  exact (F.square_pos hK hL hr hrR hp).ne' h

/-- **The square may be added** to a set with the boundary, if only finitely many points of the
set lie on the edge of the part beyond the depth `1`. -/
theorem fills_square [T2Space X] {G : Set X} (hG : (𝓡∂ 2).boundary X ⊆ G)
    (hfin : {z : Plane | 0 < z 0 ∧ z 0 ≤ 2 * L ∧ |F.height K (z + !₂[1, 0])| ≤ L ∧
      ¬ (z 0 < 2 * L ∧ |F.height K (z + !₂[1, 0])| < L) ∧ F.disc.coord.symm z ∈ G}.Finite) :
    Net.Fills G (c.push ⁻¹' ((F.disc.coord.symm ∘ F.square K L) '' unitSquare)) := by
  set aff : ℝ × ℝ → Plane := fun p =>
    !₂[2 * L * p.1, F.disc.centre 1 + F.sign * (L * (2 * p.2 - 1) - K * (2 * L * p.1))] with haff
  have hto : ∀ p, aff p + !₂[1, 0] = F.square K L ((1 - p.1) / 2, p.2) := fun p => by
    obtain ⟨h0, h1⟩ := F.square_apply K L ((1 - p.1) / 2, p.2)
    rw [eq_pair (F.square K L _), h0, h1]
    ext i
    fin_cases i <;> simp [haff, -mul_eq_mul_left_iff] <;> ring
  have hhalf : ∀ p ∈ unitSquare, ((1 - p.1) / 2, p.2) ∈ unitSquare := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hT : ∀ p ∈ unitSquare, aff p ∈ closedBall F.disc.centre F.disc.radius ∩ Net.upper := by
    intro p hp
    have hs := F.square_small hK hL hr (hhalf p hp)
    rw [← hto] at hs
    refine ⟨?_, mul_nonneg (by positivity) hp.1.1⟩
    rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left F.disc.radius_pos.le]
    simp only [PiLp.sub_apply, F.centre_zero, sub_zero, Real.norm_eq_abs]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_right,
      add_zero] at hs
    nlinarith [abs_nonneg (aff p 0), abs_nonneg (aff p 1 - F.disc.centre 1)]
  have haffi : Function.Injective aff := fun p p' e => by
    have h := congrArg (· + !₂[1, 0]) e
    simp only [hto] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (F.injective_square hL h)
    exact Prod.ext (by linarith) h2
  set g := F.disc.coord.symm ∘ aff with hg
  have hgset : c.push ⁻¹' ((F.disc.coord.symm ∘ F.square K L) '' unitSquare) = g '' unitSquare := by
    ext y
    constructor
    · rintro ⟨p, hp, he⟩
      have hd : 1 ≤ F.square K L p 0 := by
        obtain ⟨hm, hx⟩ := F.square_mem_strip hK hL hr hrR hp
        have h1 : 1 ≤ c.depth (c.push y) := c.range_push.le (mem_range_self y)
        rwa [← he, Function.comp_apply, eq_pair (F.square K L p),
          F.depth_eq _ hm _
            (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)] at h1
      obtain ⟨y', hy', ⟨hsrc, -⟩, hc⟩ := F.square_moved hK hL hr hrR hp hd
      obtain rfl : y' = y := c.injective_push (hy'.trans he)
      have hp1 : p.1 ≤ 1 / 2 := by
        rw [(F.square_apply K L p).1] at hd
        nlinarith
      refine ⟨(1 - 2 * p.1, p.2), ⟨⟨by linarith, by linarith [hp.1.1]⟩, hp.2⟩, ?_⟩
      rw [hg, Function.comp_apply, show aff (1 - 2 * p.1, p.2) = F.disc.coord y' from ?_,
        F.disc.coord.left_inv (F.disc.coord_source.symm ▸ hsrc)]
      rw [hc, eq_pair (aff _)]
      have h := hto (1 - 2 * p.1, p.2)
      rw [show (1 - (1 - 2 * p.1)) / 2 = p.1 by ring, Prod.mk.eta] at h
      rw [← h]
      simp
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, hhalf p hp, ?_⟩
      rw [Function.comp_apply, ← hto, hg, Function.comp_apply]
      obtain ⟨hb, hu⟩ := hT p hp
      rw [mem_closedBall, dist_eq_norm] at hb
      have h0 : |aff p 0| ≤ F.disc.radius := by
        simpa [F.centre_zero] using
          (PiLp.norm_apply_le (aff p - F.disc.centre) (0 : Fin 2)).trans hb
      have h1 : |aff p 1 - F.disc.centre 1| ≤ F.disc.radius := by
        simpa using (PiLp.norm_apply_le (aff p - F.disc.centre) (1 : Fin 2)).trans hb
      conv_rhs => rw [eq_pair (aff p), F.push_eq (aff p 0)
        ⟨hu, by linarith [le_abs_self (aff p 0), F.radius_le]⟩ _ h1]
      congr 1
      ext i
      fin_cases i <;> simp
  rw [hgset]
  have hinto : ∀ p ∈ unitSquare, aff p ∈ F.disc.coord.target := fun p hp =>
    F.disc.subset_target (hT p hp)
  have hcontaff : Continuous aff := by
    rw [haff]
    fun_prop
  refine Net.fills_halfSquare
    (F.disc.continuousOn_coord_symm.comp hcontaff.continuousOn hT)
    (fun p hp p' hp' e => haffi (F.disc.coord.symm.injOn (hinto p hp) (hinto p' hp') e)) ?_ ?_ ?_
  · have himg : aff '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
        {z | z 0 ∈ Ioo 0 (2 * L) ∧ |F.height K (z + !₂[1, 0])| < L} := by
      ext z
      constructor
      · rintro ⟨p, ⟨⟨h10, h11⟩, h20, h21⟩, rfl⟩
        refine ⟨⟨show 0 < 2 * L * p.1 by positivity, show 2 * L * p.1 < 2 * L by nlinarith⟩, ?_⟩
        rw [hto, F.height_square, abs_lt]
        constructor <;> nlinarith
      · rintro ⟨⟨h10, h11⟩, h2⟩
        rw [abs_lt] at h2
        refine ⟨(z 0 / (2 * L), (1 + F.height K (z + !₂[1, 0]) / L) / 2), ?_, ?_⟩
        · refine ⟨⟨by positivity, (div_lt_one (by positivity)).2 h11⟩, ?_, ?_⟩ <;>
            field_simp <;> linarith
        · refine add_right_cancel (b := !₂[(1 : ℝ), 0]) ((hto _).trans
            ((congrArg _ ?_).trans (F.square_places (K := K) hL (z + !₂[1, 0]))))
          simp
    rw [hg, image_comp, F.disc.coord.symm_image_eq_source_inter_preimage
      (fun z hz => by
        obtain ⟨p, hp, rfl⟩ := hz
        exact hinto p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)), himg]
    refine F.disc.chart.continuousOn_extend.isOpen_inter_preimage
      F.disc.chart.isOpen_extend_source ?_
    unfold height
    exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
      (isOpen_lt ((continuous_const.mul (((PiLp.continuous_apply 2 _ (1 : Fin 2)).comp
        (continuous_id.add continuous_const)).sub continuous_const)).add (continuous_const.mul
        (((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp
          (continuous_id.add continuous_const)).sub continuous_const))).abs continuous_const)
  · intro y hy
    have hmem : ((0 : ℝ), y) ∈ unitSquare := ⟨left_mem_Icc.2 zero_le_one, hy⟩
    have hsrc := F.disc.coord.map_target (hinto _ hmem)
    rw [F.disc.coord_source] at hsrc
    refine hG ((Net.isBoundaryPoint_iff_zero F.disc.chart hsrc).2 ?_)
    refine (congrArg (fun z : Plane => z 0) (F.disc.coord.right_inv (hinto _ hmem))).trans ?_
    simp [haff]
  · have hmemT : ∀ t ∈ Ioo (0 : ℝ) 3, Net.threeSides t ∈ unitSquare := fun t ht =>
      Net.closedBall_squareCentre ▸
        sphere_subset_closedBall (Net.threeSides_mem (Ioo_subset_Icc_self ht))
    refine Finite.of_finite_image (f := fun t => aff (Net.threeSides t)) (hfin.subset ?_) ?_
    · rintro _ ⟨t, ⟨ht, htG⟩, rfl⟩
      obtain ⟨⟨h10, h11⟩, h20, h21⟩ := hmemT t ht
      have hpos : 0 < (Net.threeSides t).1 :=
        show 0 < min 1 (min t (3 - t)) from lt_min one_pos (lt_min ht.1 (by linarith [ht.2]))
      refine ⟨show 0 < 2 * L * _ by positivity, show 2 * L * _ ≤ 2 * L by nlinarith, ?_, ?_, htG⟩
      · rw [hto, F.height_square, abs_le]
        constructor <;> nlinarith
      · rintro ⟨ha, hb⟩
        rw [hto, F.height_square, abs_lt] at hb
        have hlt : (Net.threeSides t).1 < 1 := by
          have : 2 * L * (Net.threeSides t).1 < 2 * L * 1 := by simpa [haff] using ha
          exact lt_of_mul_lt_mul_left this (by positivity)
        have hin : Net.threeSides t ∈ ball Net.squareCentre (1 / 2) := by
          rw [Net.ball_squareCentre]
          exact ⟨⟨hpos, hlt⟩, by nlinarith, by nlinarith⟩
        exact (mem_ball.1 hin).ne (mem_sphere.1 (Net.threeSides_mem (Ioo_subset_Icc_self ht)))
    · intro t ht t' ht' e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (haffi e)
      simp only [max_def, min_def] at e1 e2
      have := ht.1
      have := ht'.1
      split_ifs at e1 e2 <;> linarith [ht.1.1, ht.1.2, ht'.1.1, ht'.1.2]

end BoundaryFrame

end DefectTQFT.FRS

end
