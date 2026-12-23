/-
Vertices of spheres with a linear chart near which the picture is a fan.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CubeStar
import Canon.Lemmas.DefectTQFT.Gray.Realise.Fan
import Canon.Lemmas.DefectTQFT.Gray.Realise.VertexModels
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellOrientation

/-!
# Vertices of triangulated spheres

A complex with a chart on the boundary of the cube that is linear on each simplex has a planar
star at each of its vertices, in the projection along the normals. If the picture near a vertex
is a fan whose centre is a bulk, a surface, the line of the two words or a crease between an empty
word and a surface with its reverse, the vertex is modelled on the defect data.

## Main definitions and results

* `DefectTQFT.IsVertexCentre`
* `DefectTQFT.StratifiedComplex.isPlanarStar_starPlane`
* `DefectTQFT.StratifiedComplex.isModelledAt_of_fan`
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}

variable (A) in
/-- The mark `m` at the point `p` is a centre of the fan of `U` and `Lo`: a bulk, a surface that
goes on, the line between the two words seen from outside, or a crease where a surface turns
back. -/
def IsVertexCentre (p : Fin 3 → ℝ) (m : Mark D.Label) (s₀ e₀ : D.Label 3)
    (U Lo : List (D.Label 2 × ℤˣ)) : Prop :=
  (m = .bulk s₀ ∧ U = [] ∧ Lo = []) ∨ (∃ w, m = .surface w ∧ U = [w] ∧ Lo = [w]) ∨
    (∃ (src tgt : SurfaceWord A.data s₀ e₀) (x : D.Label 1) (σ : ℤˣ), m = .line x σ ∧
      src.MeetAt tgt x σ ∧ ((p 2 = 1 ∧ U = src.letters ∧ Lo = tgt.letters) ∨
        p 2 = 0 ∧ U = tgt.letters ∧ Lo = src.letters)) ∨
    ∃ w : D.Label 2 × ℤˣ, m = .crease w.1 ∧
      (U = [] ∧ Lo = [(w.1, -w.2), w] ∨ Lo = [] ∧ U = [(w.1, -w.2), w])

namespace StratifiedComplex

section Linear

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 1} {v : ℕ} {g : ℕ → Fin 3 → ℝ}

/-- The point with given weights on a simplex. -/
theorem exists_point_weights {s : Finset ℕ} (hs : s ∈ P.faces) {b : ℕ → ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ b a) (h1 : ∑ a ∈ s, b a = 1) :
    ∃ x : P.Space, P.support x.1 ⊆ s ∧ (∀ a ∈ s, x.1 a = b a) ∧
      evalAt P g x = ∑ a ∈ s, b a • g a := by
  have hx : (fun a => if a ∈ s then b a else 0) ∈ P.points := mem_points_of_mem_faces hs
    (fun a => by split_ifs with h; exacts [h0 a h, le_rfl]) (fun a ha => if_neg ha)
    (by rw [← h1]; exact Finset.sum_congr rfl fun a ha => if_pos ha)
  have hsupp : P.support (⟨_, hx⟩ : P.Space).1 ⊆ s := fun a ha => by
    by_contra h
    exact (Finset.mem_filter.1 ha).2 (if_neg h)
  refine ⟨⟨_, hx⟩, hsupp, fun a ha => if_pos ha, ?_⟩
  rw [evalAt_eq_sum P g _ (subset_vertexFinset hs) hsupp]
  exact Finset.sum_congr rfl fun a ha => congrArg (· • g a) (if_pos ha)

/-- The projection of a point is the mean of the projections of the vertices. -/
theorem evalAt_starPlane (p : Fin 3 → ℝ) (x : P.Space) :
    evalAt P (fun a => starPlane p (g a - p)) x = starPlane p (evalAt P g x - p) := by
  have h1 : ∑ a ∈ P.vertexFinset, x.1 a = 1 := x.2.2.2.2
  rw [show evalAt P g x - p = ∑ a ∈ P.vertexFinset, x.1 a • (g a - p) by
    simp [evalAt, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1], map_sum]
  simp [evalAt]

/-- Two vectors in the face of the outward normal have the same determinant with it as with the
sum of the normals. -/
theorem det_outward {u w : Fin 3 → ℝ} {x : P.Space} {i : Fin 3} (hu : u i = 0) (hw : w i = 0)
    (hout : cubeOutward (evalAt P g x) = cubeNormals (g v) i • Pi.single i 1) :
    (Matrix.of ![u, w, cubeOutward (evalAt P g x)]).det =
      planeCross (starPlane (g v) u) (starPlane (g v) w) := by
  rw [← det_eq_planeCross, hout]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp_all

variable {μ : (Fin 3 → ℝ) → Mark L} (φ : P.PictureIso cubeBoundary μ fun q => [cubeOutward q])
  (hg : ∀ x, (φ.toHomeomorph x).1 = evalAt P g x)

include φ hg

theorem evalAt_mem_cubeBoundary (x : P.Space) : evalAt P g x ∈ cubeBoundary :=
  hg x ▸ (φ.toHomeomorph x).2

theorem mem_cubeBoundary_of_mem_vertices {a : ℕ} (ha : a ∈ P.vertices) : g a ∈ cubeBoundary := by
  obtain ⟨x, -, -, hx⟩ := exists_point_weights (g := g) (show {a} ∈ P.faces from ha)
    (b := fun _ => 1) (fun _ _ => zero_le_one) (Finset.sum_singleton _ _)
  simpa [hx] using evalAt_mem_cubeBoundary φ hg x

/-- The outward normal at a point of the star belongs to a face through the whole simplex. -/
theorem exists_face_of_star {x : P.Space} (hx : 0 < x.1 v) :
    ∃ i, cubeNormals (g v) i ≠ 0 ∧ (∀ a ∈ P.support x.1, g a i = g v i) ∧
      evalAt P g x i = g v i ∧
      cubeOutward (evalAt P g x) = cubeNormals (g v) i • Pi.single i 1 := by
  classical
  obtain ⟨i, one, hi, hout⟩ := exists_facet_of_cubeBoundary (evalAt_mem_cubeBoundary φ hg x)
  set s := P.support x.1
  have hsV : s ⊆ P.vertexFinset := Finset.filter_subset _ _
  have hvs : v ∈ s := (ne_zero_iff_mem_support x v).1 hx.ne'
  set f := fun j : Fin s.card => s.orderEmbOfFin rfl j
  have hsum : ∀ F : ℕ → ℝ, ∑ a ∈ s, F a = ∑ j, F (f j) := fun F => by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.sum_map]
    rfl
  have hall : ∀ a ∈ s, g a i = if one then 1 else 0 := fun a ha => by
    obtain ⟨j, rfl⟩ : ∃ j, f j = a := by
      have : a ∈ Set.range (s.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      exact this
    refine eq_of_mean_eq (x := fun j => g (f j) i) (w := fun j => x.1 (f j))
      (fun j => (x.2.1 _).lt_of_ne' ((ne_zero_iff_mem_support x _).2
        (Finset.orderEmbOfFin_mem s rfl j))) ((hsum _).symm.trans (sum_eq_one P x hsV subset_rfl))
      one (fun j => (mem_cubeBoundary_of_mem_vertices φ hg (coe_subset_vertices
        (mem_faces.2 (mem_faces.1 x.2.2.2.1)) (Finset.orderEmbOfFin_mem s rfl j))).1 i) ?_ j
    rw [← hsum fun a => x.1 a * g a i, ← hi, evalAt_eq_sum P g x hsV subset_rfl, Finset.sum_apply]
    rfl
  refine ⟨i, ?_, fun a ha => (hall a ha).trans (hall v hvs).symm, hi.trans (hall v hvs).symm, ?_⟩
  · cases one <;> simp [cubeNormals, hall v hvs]
  · rw [hout]
    cases one <;> simp [cubeNormals, hall v hvs]

/-- The star of a vertex is planar in the projection along the normals. -/
theorem isPlanarStar_starPlane (hv : v ∈ P.vertices) :
    IsPlanarStar P v fun a => starPlane (g v) (g a - g v) := by
  classical
  set p := g v
  have hp : p ∈ cubeBoundary := mem_cubeBoundary_of_mem_vertices φ hg hv
  have hinj : InjOn (evalAt P fun a => starPlane p (g a - p)) {x | 0 < x.1 v} := by
    intro x hx y hy e
    rw [evalAt_starPlane, evalAt_starPlane] at e
    obtain ⟨i, hi, -, hxi, -⟩ := exists_face_of_star φ hg hx
    obtain ⟨j, hj, -, hyj, -⟩ := exists_face_of_star φ hg hy
    refine φ.toHomeomorph.injective (Subtype.ext ?_)
    rw [hg, hg]
    exact eq_of_starPlane_eq hp (evalAt_mem_cubeBoundary φ hg x).1
      (evalAt_mem_cubeBoundary φ hg y).1 ⟨i, hi, hxi⟩ ⟨j, hj, hyj⟩ e
  refine ⟨by simp [p], hinj, ?_, fun a b c hab hbc hf hvabc => ?_⟩
  · obtain ⟨x₀, -, hx₀, hx₀e⟩ := exists_point_weights (g := g) (show {v} ∈ P.faces from hv)
      (b := fun _ => 1) (fun _ _ => zero_le_one) (Finset.sum_singleton _ _)
    have hopen : IsOpen {q : cubeBoundary | 0 < (φ.toHomeomorph.symm q).1 v} :=
      isOpen_lt continuous_const
        ((continuous_apply v).comp (continuous_subtype_val.comp φ.toHomeomorph.symm.continuous))
    obtain ⟨W, hW, hWS⟩ := isOpen_induced_iff.1 hopen
    have hpW : p ∈ W := by
      have : (⟨p, hp⟩ : cubeBoundary) = φ.toHomeomorph x₀ :=
        Subtype.ext (by rw [hg, hx₀e]; simp [p])
      show (⟨p, hp⟩ : cubeBoundary) ∈ Subtype.val ⁻¹' W
      rw [hWS, this]
      simp [hx₀ v (Finset.mem_singleton_self v)]
    filter_upwards [eventually_exists_starPlane hp (hW.mem_nhds hpW)] with u ⟨q, hq, hqW, hqu⟩
    refine ⟨φ.toHomeomorph.symm ⟨q, hq⟩, ?_, ?_⟩
    · have : (⟨q, hq⟩ : cubeBoundary) ∈ Subtype.val ⁻¹' W := hqW
      rwa [hWS] at this
    · rw [evalAt_starPlane, ← hg, φ.toHomeomorph.apply_symm_apply, hqu]
  set s : Finset ℕ := {a, b, c}
  have hs : s.card = 2 + 1 := by
    simp [s, hab.ne, hbc.ne, (hab.trans hbc).ne]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
  have htop : P.IsTop s := ⟨z, hz, by
    have h1 := P.card_le hz
    have h2 := z.1.is_le
    omega⟩
  have hord : (s.orderEmbOfFin hs : Fin 3 → ℕ) = ![a, b, c] :=
    (Finset.orderEmbOfFin_unique hs (fun j => by fin_cases j <;> simp [s])
      (Fin.strictMono_iff_lt_succ.2 fun j => by fin_cases j <;> simpa)).symm
  obtain ⟨x, hxs, hor⟩ := φ.exists_point_of_isTop hg hs htop
  obtain ⟨i, -, hface, -, hout⟩ := exists_face_of_star φ hg
    ((x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 (hxs ▸ hvabc)))
  have hfi : ∀ d ∈ s, g d i = p i := fun d hd => hface d (hxs ▸ hd)
  have hsum : ∀ d ∈ s, starPlane p (g d - p) - starPlane p (g a - p) =
      starPlane p (g d - g a) := fun d _ => by
    rw [← map_sub, sub_sub_sub_cancel_right]
  have hlab := φ.labelAt_eq x
  rw [hg, labelAt, hxs, hz, Option.some_inj] at hlab
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, μ (evalAt P g x) = .bulk u₀ := by
    have h1 := P.card_le hz
    have h3 : (z.1 : ℕ) = 3 := by have := z.1.is_le; omega
    rw [hlab] at h3
    cases hμ : μ (evalAt P g x) <;> simp [hμ, Mark.stratum] at h3 ⊢
  rw [hg, hu₀] at hor
  simp only [hord, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
    Mark.orientValue] at hor
  rw [show (Fin.succ 0 : Fin 3) = 1 from rfl, show ((Fin.succ 0 : Fin 2).succ : Fin 3) = 2 from rfl]
    at hor
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hor
  rw [det_outward (by simp [hfi b (by simp [s]), hfi a (by simp [s])])
    (by simp [hfi c (by simp [s]), hfi a (by simp [s])]) hout] at hor
  show 0 < _ * planeCross (starPlane p (g b - p) - starPlane p (g a - p))
    (starPlane p (g c - p) - starPlane p (g a - p))
  rw [hsum b (by simp [s]), hsum c (by simp [s])]
  exact hor

end Linear

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {P : StratifiedComplex D.Label 1}
  {v : ℕ} {g : ℕ → Fin 3 → ℝ} {μ : (Fin 3 → ℝ) → Mark D.Label}
  (φ : P.PictureIso cubeBoundary μ fun q => [cubeOutward q])
  (hg : ∀ x, (φ.toHomeomorph x).1 = evalAt P g x) (hv : v ∈ P.vertices)
  {s₀ e₀ : D.Label 3} {U Lo : List (D.Label 2 × ℤˣ)} {k m : ℕ → ℝ}
  (hgerm : ∀ᶠ q in 𝓝[cubeBoundary] g v, q ≠ g v →
    μ q = fanMark A s₀ e₀ U Lo k m (starPlane (g v) (q - g v)))

include φ hg hgerm

/-- Close to a vertex the points of the segment to a point of its star have the same support, and
the picture there is that of the fan. -/
theorem exists_near_of_germ {x : P.Space} (hx : 0 < x.1 v)
    (hu : starPlane (g v) (evalAt P g x - g v) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioc 0 r, ∃ y : P.Space, P.support y.1 = P.support x.1 ∧
      (∀ a, y.1 a = t * x.1 a + if a = v then 1 - t else 0) ∧
      μ (evalAt P g y) = fanMark A s₀ e₀ U Lo k m (starPlane (g v) (evalAt P g x - g v)) := by
  classical
  set p := g v
  set q := evalAt P g x
  set s := P.support x.1
  have hs : s ∈ P.faces := x.2.2.2.1
  have hvs : v ∈ s := (ne_zero_iff_mem_support x v).1 hx.ne'
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ y : P.Space, P.support y.1 = s ∧
      (∀ a, y.1 a = t * x.1 a + if a = v then 1 - t else 0) ∧
      evalAt P g y = p + t • (q - p) := by
    intro t ht
    have hnn : ∀ a, 0 ≤ t * x.1 a + if a = v then 1 - t else 0 := fun a =>
      add_nonneg (mul_nonneg ht.1.le (x.2.1 a)) (by split_ifs <;> linarith [ht.2])
    have h1 := sum_eq_one P x (subset_vertexFinset hs) subset_rfl
    obtain ⟨y, hy, hyb, hye⟩ := exists_point_weights (g := g) hs (fun a _ => hnn a)
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq' s v, if_pos hvs]
          ring)
    refine ⟨y, subset_antisymm hy fun a ha => (ne_zero_iff_mem_support y a).1 ?_, fun a => ?_, ?_⟩
    · rw [hyb a ha]
      have : 0 < x.1 a := (x.2.1 a).lt_of_ne' ((ne_zero_iff_mem_support x a).2 ha)
      refine (add_pos_of_pos_of_nonneg (mul_pos ht.1 this) ?_).ne'
      split_ifs <;> linarith [ht.2]
    · by_cases ha : a ∈ s
      · exact hyb a ha
      · rw [eq_zero_of_support_subset y hy ha, eq_zero_of_support_subset x subset_rfl ha,
          if_neg fun h => ha (by rw [h]; exact hvs)]
        ring
    · rw [hye, show q = ∑ a ∈ s, x.1 a • g a from evalAt_eq_sum P g x (subset_vertexFinset hs)
        subset_rfl]
      simp only [add_smul, mul_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, Finset.sum_ite_eq' s v, if_pos hvs, p]
      module
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • (q - p) ∈ cubeBoundary := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨y, -, -, hy⟩ := hpt t ht
    exact hy ▸ evalAt_mem_cubeBoundary φ hg y
  have hlim : Tendsto (fun t : ℝ => p + t • (q - p)) (𝓝[>] 0) (𝓝[cubeBoundary] p) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t : ℝ => p + t • (q - p)).tendsto' 0 p
      (by simp)).mono_left nhdsWithin_le_nhds, hmem⟩
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r, hr, hrg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hI.and (hlim.eventually hgerm))
  refine ⟨r, hr, fun t htr => ?_⟩
  obtain ⟨ht, hgt⟩ := hrg htr
  obtain ⟨y, hy, hyb, hye⟩ := hpt t ht
  refine ⟨y, hy, hyb, ?_⟩
  have hne : p + t • (q - p) ≠ p := fun e => hu (by
    rw [add_eq_left, smul_eq_zero] at e
    rw [e.resolve_left ht.1.ne', map_zero])
  rw [hye, hgt hne, add_sub_cancel_left, map_smul, fanMark_smul ht.1]

/-- The strata around a vertex are those of the stack in the angle. -/
theorem labelAt_eq_of_germ (hU : IsChainFrom A.data s₀ U e₀) (hLo : IsChainFrom A.data s₀ Lo e₀)
    (hm : StrictAntiOn m (Iio Lo.length)) {x : P.Space} (hx : 0 < x.1 v)
    (hu : evalAt P (fun a => starPlane (g v) (g a - g v)) x ≠ 0) :
    P.labelAt x = some (stackMark A.source A.target s₀
      (placed (fanLetters U Lo) fun i => -fanAngle U.length Lo.length k m i)
      (-squareAngle (evalAt P (fun a => starPlane (g v) (g a - g v)) x))).stratum := by
  rw [stackMark_fan hU hLo hm hu, evalAt_starPlane] at *
  obtain ⟨r, hr, h⟩ := exists_near_of_germ φ hg hgerm hx hu
  obtain ⟨y, hy, -, hμ⟩ := h r ⟨hr, le_rfl⟩
  have h := φ.labelAt_eq y
  rw [hg, hμ, labelAt, hy] at h
  rw [labelAt, h]
  split_ifs
  · rfl
  · cases fanMark A s₀ e₀ U Lo k m (starPlane (g v) (evalAt P g x - g v)) <;> rfl

include hv in
/-- The sign of a link vertex on a surface is that of the stack in the angle. -/
theorem orient_link_of_germ (h0 : cubeNormals (g v) 0 ≠ 0 → U = [] ∧ Lo = [])
    (hU : IsChainFrom A.data s₀ U e₀) (hLo : IsChainFrom A.data s₀ Lo e₀)
    (hm : StrictAntiOn m (Iio Lo.length)) {w : ℕ} (hw : w ∈ (P.link v).vertices)
    {y : D.Label 2 × ℤˣ}
    (hy : stackMark A.source A.target s₀
      (placed (fanLetters U Lo) fun i => -fanAngle U.length Lo.length k m i)
      (-squareAngle (starPlane (g v) (g w - g v))) = .surface y) :
    (P.link v).orient {w} = y.2 := by
  classical
  obtain ⟨hvw, hf⟩ := mem_vertices_link.1 hw
  set p := g v
  set u := starPlane p (g w - p) with hu
  have hu0 : u ≠ 0 := (isPlanarStar_starPlane φ hg hv).ne_zero hw
  rw [stackMark_fan hU hLo hm hu0] at hy
  -- the sign of the picture and the half plane
  obtain ⟨y', hy', hyy⟩ : ∃ y', fanMark A s₀ e₀ U Lo k m u = .surface y' ∧
      y = if 0 ≤ u.2 then y' else (y'.1, -y'.2) := by
    split_ifs at hy ⊢ with h
    · exact ⟨y, hy, rfl⟩
    · cases hF : fanMark A s₀ e₀ U Lo k m u <;>
        simp [hF, Mark.reverseSurface] at hy ⊢
      exact hy.symm
  have hu2 : u.2 ≠ 0 := ne_zero_of_fanMark hy'
  have hn0 : cubeNormals p 0 = 0 := by
    by_contra h
    obtain ⟨rfl, rfl⟩ := h0 h
    simp only [fanMark, placed, stackMark] at hy'
    split_ifs at hy' <;> simp at hy'
  -- a short piece of the edge
  have hvw' : ({v, w} : Finset ℕ) ∈ P.faces := hf
  obtain ⟨x, hxs, hxb, hxe⟩ := exists_point_weights (g := g) hvw' (b := fun _ => 1 / 2)
    (fun _ _ => by norm_num) (by rw [Finset.sum_pair hvw]; norm_num)
  have hxv : 0 < x.1 v := by rw [hxb v (by simp)]; norm_num
  have hxu : starPlane p (evalAt P g x - p) = (1 / 2 : ℝ) • u := by
    rw [hxe, Finset.sum_pair hvw, hu, ← map_smul]
    congr 1
    simp only [p]
    module
  obtain ⟨r, hr, hnear⟩ := exists_near_of_germ φ hg hgerm hxv
    (by rw [hxu]; exact smul_ne_zero (by norm_num) hu0)
  rw [hxu, fanMark_smul (by norm_num), hy'] at hnear
  have hsupp : P.support x.1 = {v, w} := subset_antisymm hxs fun a ha =>
    (ne_zero_iff_mem_support x a).1 (by rw [hxb a ha]; norm_num)
  set s : Finset ℕ := {v, w}
  have hs : s.card = 1 + 1 := Finset.card_pair hvw
  obtain ⟨y₁, hs₁, hb₁, hμ₁⟩ := hnear r ⟨hr, le_rfl⟩
  obtain ⟨y₂, hs₂, hb₂, -⟩ := hnear (r / 2) ⟨half_pos hr, half_le_self hr.le⟩
  have htop : P.IsTop s := ⟨⟨2, y'.1⟩, by
    have h := φ.labelAt_eq y₁
    rw [hg, hμ₁, labelAt, hs₁, hsupp] at h
    exact h, by rw [hs]; rfl⟩
  obtain ⟨a, b, hab, hset, hcase⟩ : ∃ a b, a < b ∧ s = {a, b} ∧
    (a = v ∧ b = w ∨ a = w ∧ b = v) := by
    rcases hvw.lt_or_gt with h | h
    · exact ⟨v, w, h, rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨w, v, h, Finset.pair_comm v w, .inr ⟨rfl, rfl⟩⟩
  have hord : (s.orderEmbOfFin hs : Fin 2 → ℕ) = ![a, b] :=
    (Finset.orderEmbOfFin_unique hs (fun j => by fin_cases j <;> simp [hset])
      (Fin.strictMono_iff_lt_succ.2 fun j => by fin_cases j; simpa)).symm
  -- a point close to the vertex at which the edge has the sign of the picture
  obtain ⟨c, z, hc0, hz, hzs, hor⟩ := φ.exists_point hg hs htop ![y₁, y₂]
    (fun j => by fin_cases j; exacts [(hs₁.trans hsupp).le, (hs₂.trans hsupp).le]) (by
      rw [frameDet, Matrix.det_fin_two]
      simp only [Matrix.of_apply, hord, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hb₁, hb₂, hxb, s, hvw.symm] <;> nlinarith)
  have hzμ : μ (evalAt P g z) = .surface y' := by
    have hc1 : c.1 0 + c.1 1 = 1 := by simpa [Fin.sum_univ_two] using c.2.2
    obtain ⟨y₃, -, hb₃, hμ₃⟩ := hnear (c.1 0 * r + c.1 1 * (r / 2))
      ⟨by nlinarith [hc0 0, hc0 1], by nlinarith [hc0 0, hc0 1]⟩
    obtain rfl : z = y₃ := Subtype.ext (funext fun d => by
      rw [hz, Fin.sum_univ_two, hb₃]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hb₁, hb₂]
      split_ifs
      · linear_combination hc1
      · ring)
    exact hμ₃
  obtain ⟨i, hi0, hface, -, hout⟩ := exists_face_of_star φ hg
    ((z.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support z v).2 (by simp [hzs, s])))
  have hwi : g w i = p i := hface w (by simp [hzs, s])
  -- the value of the frame is read in the plane
  have hbr : (g w - g v) 2 * cubeOutward (evalAt P g z) 1 -
      (g w - g v) 1 * cubeOutward (evalAt P g z) 2 = -u.2 := by
    rw [hu, starPlane_apply hn0, hout]
    simp only [Pi.sub_apply, p]
    fin_cases i
    · exact absurd hn0 hi0
    all_goals
      simp only [Fin.mk_one, Fin.reduceFinMk] at hwi ⊢
      simp [hwi, p]
      try ring
  replace hor : 0 < ((P.orient s : ℤ) : ℝ) * (((y'.2 : ℤ) : ℝ) * if v < w then -u.2 else u.2) := by
    rw [hg, hzμ] at hor
    refine hor.trans_eq ?_
    simp only [hord, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
      Mark.orientValue, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos hab, hbr]
    · rw [if_neg hab.not_gt, ← neg_neg u.2, ← hbr]
      simp only [Pi.sub_apply]
      ring
  have hlink : (P.link v).orient {w} = P.orient s * (if v < w then -1 else 1) := by
    have hins : insert v ({w} : Finset ℕ) = s := rfl
    obtain ⟨x', hx', hc'⟩ := htop
    have hcard : ({w} : Finset ℕ).card + 2 = x'.1 + 1 := by
      rw [hs] at hc'
      rw [Finset.card_singleton]
      exact hc'
    simp only [link]
    rw [topOrient, if_pos ⟨x', by simpa [hvw, hins] using hx', hcard⟩, hins]
    congr 1
    by_cases h : v < w <;> simp [shuffleSign, Finset.filter_singleton, h]
  rw [hlink, hyy]
  rcases hu2.lt_or_gt with hneg | hpos
  · rw [if_neg (not_le.2 hneg)]
    rcases Int.units_eq_one_or (P.orient s) with e | e <;>
      rcases Int.units_eq_one_or y'.2 with e' | e' <;>
      by_cases hlt : v < w <;> simp [e, e', hlt] at hor ⊢ <;> linarith
  · rw [if_pos hpos.le]
    rcases Int.units_eq_one_or (P.orient s) with e | e <;>
      rcases Int.units_eq_one_or y'.2 with e' | e' <;>
      by_cases hlt : v < w <;> simp [e, e', hlt] at hor ⊢ <;> linarith

include hv in
/-- A vertex near which the picture is a fan around one of its centres is modelled on the defect
data. -/
theorem isModelledAt_of_fan (h0 : cubeNormals (g v) 0 ≠ 0 → U = [] ∧ Lo = [])
    (hU : IsChainFrom A.data s₀ U e₀) (hLo : IsChainFrom A.data s₀ Lo e₀)
    (hk : StrictAntiOn k (Iio U.length)) (hm : StrictAntiOn m (Iio Lo.length))
    (hcentre : IsVertexCentre A (g v) (μ (g v)) s₀ e₀ U Lo) :
    IsModelledAt D.adjacency P v := by
  classical
  have hstar := isPlanarStar_starPlane φ hg hv
  obtain ⟨C, hC⟩ := hstar.exists_cyclicOrder
  obtain ⟨hcol, hword, hlast⟩ := hstar.isColoured_of_fan C hC
    (isChainFrom_fanLetters hU hLo) (strictMonoOn_fanAngle hk hm)
    (fun i _ => fanAngle_mem U.length Lo.length k m i)
    (fun x hx hu => labelAt_eq_of_germ φ hg hgerm hU hLo hm hx hu)
    (fun w hw y hy => orient_link_of_germ φ hg hv hgerm h0 hU hLo hm hw hy)
  -- the point of the vertex
  obtain ⟨x, hxs, hxb, hxe⟩ := exists_point_weights (g := g) (show {v} ∈ P.faces from hv)
    (b := fun _ => 1) (fun _ _ => zero_le_one) (Finset.sum_singleton _ _)
  rw [Finset.sum_singleton, one_smul] at hxe
  have hlab : P.label {v} = some (μ (g v)).stratum := by
    have h := φ.labelAt_eq x
    rwa [hg, hxe, labelAt, subset_antisymm hxs fun a ha =>
      (ne_zero_iff_mem_support x a).1 (by rw [hxb a ha]; exact one_ne_zero)] at h
  rcases hcentre with ⟨hμ, rfl, rfl⟩ | ⟨w, hμ, rfl, rfl⟩ | ⟨src, tgt, X, σ, hμ, hfold, hUL⟩ |
    ⟨w, hμ, hUL⟩
  · rw [hμ] at hlab
    exact isModelledAt_of_region hlab hcol (by simpa [fanLetters] using hword) hlast
  · rw [hμ] at hlab
    refine isModelledAt_of_surface (η := w.2) hlab hcol ?_
    rw [hword]
    simp [fanLetters]
    exact List.IsRotated.refl _
  · rw [hμ] at hlab
    refine isModelledAt_of_line hlab hcol hlast ?_
    -- the orientation of the line
    have htop : P.IsTop {v} := ⟨_, hlab, rfl⟩
    obtain ⟨y, hy, hor⟩ := φ.exists_point_of_isTop hg (Finset.card_singleton v) htop
    obtain rfl : y = x := Subtype.ext ((eq_single_of_support_subset_singleton y hy.le).trans
      (eq_single_of_support_subset_singleton x hxs).symm)
    rw [hg, hxe, hμ] at hor
    simp only [List.ofFn_zero, List.nil_append, Mark.orientValue] at hor
    have hflip : ∀ U' Lo' : List (D.Label 2 × ℤˣ),
        ((fanLetters U' Lo').map fun p => (p.1, -p.2)).reverse = fanLetters Lo' U' :=
      fun U' Lo' => by simp [fanLetters, List.map_reverse, Function.comp_def]
    have hempty : fanLetters Lo U = [] ↔ Lo = [] ∧ U = [] := by simp [fanLetters]
    rw [hword, hflip, hflip, if_congr hempty rfl rfl]
    refine hfold.trans ?_
    rcases hUL with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩ <;>
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or (P.orient {v}) with ho | ho <;>
      simp [cubeOutward, h2, ho] at hor ⊢ <;>
      first
        | (norm_num at hor; done)
        | (simp [SurfaceWord.around, SurfaceWord.comp, SurfaceWord.reverse, fanLetters,
             List.append_eq_nil_iff, and_comm]
           exact if_congr Iff.rfl rfl rfl)
  · rw [hμ] at hlab
    refine isModelledAt_of_surface (η := -w.2) hlab hcol ?_
    rw [hword]
    rcases hUL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fanLetters] <;> exact List.IsRotated.refl _

end StratifiedComplex

end DefectTQFT

end
