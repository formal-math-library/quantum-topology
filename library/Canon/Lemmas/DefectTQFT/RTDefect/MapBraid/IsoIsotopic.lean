/-
Isomorphisms of decorated spheres are isotopic to the identity.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoFrame
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Chart
import Canon.Lemmas.DefectTQFT.RTDefect.StarChart
import Canon.Lemmas.Knot.PlanarPart
import Canon.Lemmas.FurtherNotions.RTDefect.VertexTriangles
import Canon.Lemmas.Topology.IsotopyTransport
import Canon.Lemmas.Topology.SphereIsotopyLocalSign
import Canon.Lemmas.Topology.SphereReflectionIsotopy

/-!
# Isomorphisms of decorated spheres up to isotopy

The signs of the triangles orient a decorated sphere: the plane charts at its vertices, which draw
the triangles counterclockwise, differ from a plane chart of the whole sphere by maps of one local
sign.  An isomorphism keeps the signs of small frames, so in a plane chart of the sphere it is a map
of local sign one, and such maps are isotopic to the identity.

## Main results

* `DefectTQFT.RTDefect.exists_localSign_starMap`: the charts at the vertices have one local sign.
* `DefectTQFT.RTDefect.exists_hasChartSign`: plane charts draw positive frames with one local sign.
* `DefectTQFT.RTDefect.isotopicThrough_top_iff`: the maps that are isotopic to the identity.
* `DefectTQFT.RTDefect.isotopicThrough_top_of_iso`: isomorphisms are isotopic to the identity.
-/

open Finset DefectTQFT.StratifiedComplex FurtherNotions.RTDefect
open scoped Topology OnePoint

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- The signed area of a frame in a triangle at a vertex, drawn in the plane by the chart there, has
the sign of its determinant in the orientation of the triangle. -/
theorem starMap_frame {v : ℕ} (C : CyclicOrder (S.link v)) {s : Finset ℕ} (hs : s.card = 3)
    (hsf : s ∈ S.faces) (hv : v ∈ s) (p : Fin 3 → S.Space) (hps : ∀ i, S.support (p i).1 ⊆ s) :
    (starMap C (p 1) - starMap C (p 0)).re * (starMap C (p 2) - starMap C (p 0)).im -
        (starMap C (p 2) - starMap C (p 0)).re * (starMap C (p 1) - starMap C (p 0)).im =
      Real.sin (2 * Real.pi / C.size) *
        (((S.orient s : ℤ) : ℝ) * frameDet s hs fun i => (p i).1) := by
  obtain ⟨i, rfl⟩ := exists_triangle C (mem_facesOf.2 ⟨hsf, hs⟩) hv
  have ht := isTri_vertex C i
  have hn := ht.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have hd := frameDet_triple hn.1.1 hn.1.2 hn.2.1 hs fun i => (p i).1
  have ho : S.orient {v, C.vertex i, C.vertex (i + 1)} =
      shuffleSign {v} {C.vertex i} * shuffleSign {v, C.vertex i} {C.vertex (i + 1)} :=
    (eq_inv_of_mul_eq_one_left ((mul_assoc _ _ _).symm.trans ht.2.2)).trans
      (Int.units_inv_eq_self _)
  rw [ho, hd]
  set α : ℝ := 2 * Real.pi * i / C.size with hα
  set θ : ℝ := 2 * Real.pi / C.size with hθ
  have h₀ : starRoot C i = Complex.exp (α * Complex.I) := by
    rw [starRoot, hα]
    congr 1
    push_cast
    ring
  have h₁ : starRoot C (i + 1) = Complex.exp ((α + θ : ℝ) * Complex.I) := by
    rw [starRoot, hα, hθ]
    congr 1
    push_cast
    ring
  have hsum (a : Fin 3) : (p a).1 v = 1 - (p a).1 (C.vertex i) - (p a).1 (C.vertex (i + 1)) := by
    have h := sum_eq_one S (p a) (subset_vertexFinset hsf) (hps a)
    rw [sum_insert (by simp [hn.1.1, hn.1.2]), sum_pair hn.2.1] at h
    linarith
  have hθ' : Real.sin θ = Real.cos α * Real.sin (α + θ) - Real.sin α * Real.cos (α + θ) := by
    rw [mul_comm (Real.sin α), mul_comm (Real.cos α), ← Real.sin_sub, add_sub_cancel_left]
  rw [hθ']
  simp only [starMap_eq C (hps _), h₀, h₁, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val, hsum]
  ring

/-- The local sign of an affine map of the plane is the sign of its determinant. -/
theorem localSign_affine_pos {a u w : ℂ} (h : u.re * w.im - w.re * u.im ≠ 0) (z : ℂ) :
    0 < Complex.localSign (fun z => a + z.re * u + z.im * w) z * (u.re * w.im - w.re * u.im) := by
  let L : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight u + Complex.imCLM.smulRight w
  have hL : L.det = u.re * w.im - w.re * u.im := by
    simp [Complex.det_continuousLinearMap, L]
  have hd : HasFDerivAt (fun z : ℂ => a + z.re * u + z.im * w) L z := by
    have h := L.hasFDerivAt (x := z) |>.const_add a
    refine h.congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp [L, add_assoc]
  rcases h.lt_or_gt with h | h
  · rw [Complex.localSign_eq_neg_one_of_hasFDerivAt hd (hL ▸ h)]
    linarith
  · rw [Complex.localSign_eq_one_of_hasFDerivAt hd (.of_forall fun y => by fun_prop) (hL ▸ h)]
    linarith

/-- Local signs are equal if their products with a number are positive. -/
theorem localSign_eq_of_pos {g g' : ℂ → ℂ} {x x' : ℂ} {t : ℝ} (h : 0 < Complex.localSign g x * t)
    (h' : 0 < Complex.localSign g' x' * t) : Complex.localSign g x = Complex.localSign g' x' := by
  rcases Complex.localSign_eq_one_or g x with e | e <;>
    rcases Complex.localSign_eq_one_or g' x' with e' | e' <;> rw [e] at h ⊢ <;> rw [e'] at h' ⊢ <;>
      linarith

/-- The weights of a point of the plane with respect to the triangle `0`, `1`, `i`. -/
def weights (z : ℂ) : Fin 3 → ℝ := ![1 - z.re - z.im, z.re, z.im]

/-- The open triangle. -/
def openTriangle : Set ℂ := {z | ∀ i, 0 < weights z i}

theorem continuous_weights : Continuous weights :=
  continuous_pi fun i => by fin_cases i <;> simp [weights] <;> fun_prop

theorem weights_mem {z : ℂ} (hz : z ∈ openTriangle) : weights z ∈ stdSimplex ℝ (Fin 3) :=
  ⟨fun i => (hz i).le, by
    simp only [weights, Fin.sum_univ_three, Matrix.cons_val]
    ring⟩

theorem isOpen_openTriangle : IsOpen openTriangle := by
  simp only [openTriangle, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((continuous_apply i).comp continuous_weights)

/-- A point of the compactified plane that is not infinity, as a number. -/
theorem coe_elim {x : OnePoint ℂ} (hx : x ≠ ∞) : ((x.elim 0 id : ℂ) : OnePoint ℂ) = x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rfl

/-- The map of the plane triangle to the hull of a frame is continuous and injective. -/
theorem hullMap_spec {s : Finset ℕ} {hs : s.card = 3} {p : Fin 3 → S.Space}
    (h₀ : frameDet s hs (fun i => (p i).1) ≠ 0) {Y : ℂ → S.Space}
    (hY : ∀ z ∈ openTriangle, (Y z).1 = ∑ i, weights z i • (p i).1) :
    ContinuousOn Y openTriangle ∧ Set.InjOn Y openTriangle := by
  constructor
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun w => ∑ i, weights w i • (p i).1)
      (Continuous.continuousOn ?_) hY
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_weights).smul continuous_const
  · intro w hw w' hw' h
    have h := (hY w hw).symm.trans ((congrArg Subtype.val h).trans (hY w' hw'))
    have h₁ := Fintype.linearIndependent_iff.1 (linearIndependent_of_frameDet_ne_zero h₀)
      (fun i => weights w i - weights w' i) (by simp [sub_smul, h])
    have h₂ := h₁ 1
    have h₃ := h₁ 2
    simp only [weights, Matrix.cons_val] at h₂ h₃
    exact Complex.ext (by linarith) (by linarith)

/-- In a plane chart of the sphere it becomes a map between open sets of the plane. -/
theorem hullMap_read (c : S.Space ≃ₜ OnePoint ℂ) {Y : ℂ → S.Space}
    (hY : ContinuousOn Y openTriangle ∧ Set.InjOn Y openTriangle) :
    IsOpen (openTriangle ∩ {w | c (Y w) ≠ ∞}) ∧
      ContinuousOn (fun w => (c (Y w)).elim 0 id) (openTriangle ∩ {w | c (Y w) ≠ ∞}) ∧
        Set.InjOn (fun w => (c (Y w)).elim 0 id) (openTriangle ∩ {w | c (Y w) ≠ ∞}) := by
  have hc := c.continuous.comp_continuousOn hY.1
  refine ⟨hc.isOpen_inter_preimage isOpen_openTriangle isClosed_singleton.isOpen_compl,
    fun w hw => ContinuousAt.comp_continuousWithinAt (f := c ∘ Y)
      (Homeomorph.continuousAt_elim_zero hw.2) (hc.mono Set.inter_subset_left w hw),
    fun w hw w' hw' h => hY.2 hw.1 hw'.1 (c.injective ?_)⟩
  rw [← coe_elim hw.2, ← coe_elim hw'.2]
  exact congrArg _ h

/-- The charts at the vertices of a triangle, read in a plane chart of the sphere, have the same
local sign as the drawing of a positive frame in the triangle. -/
theorem localSign_frame (c : S.Space ≃ₜ OnePoint ℂ) {v : ℕ} (C : CyclicOrder (S.link v))
    {s : Finset ℕ} (hs : s.card = 3) (hsf : s ∈ S.faces) (hv : v ∈ s) {p : Fin 3 → S.Space}
    (hps : ∀ i, S.support (p i).1 ⊆ s) (h₀ : frameDet s hs (fun i => (p i).1) ≠ 0)
    {Y : ℂ → S.Space} (hY : ∀ z ∈ openTriangle, (Y z).1 = ∑ i, weights z i • (p i).1) {z : ℂ}
    (hz : z ∈ openTriangle) (hc : c (Y z) ≠ ∞) :
    0 < Complex.localSign (fun w : ℂ => starMap C (c.symm w)) ((c (Y z)).elim 0 id) *
      (Complex.localSign (fun w => (c (Y w)).elim 0 id) z *
        (((S.orient s : ℤ) : ℝ) * frameDet s hs fun i => (p i).1)) := by
  let κ : ℂ → ℂ := fun w => (c (Y w)).elim 0 id
  let ψ : ℂ → ℂ := fun w => starMap C (c.symm w)
  let U : Set ℂ := openTriangle ∩ {w | c (Y w) ≠ ∞}
  obtain ⟨hU, hκc, hκi⟩ := hullMap_read c (hullMap_spec h₀ hY)
  have hκ {w : ℂ} (hw : w ∈ U) : (κ w : OnePoint ℂ) = c (Y w) := coe_elim hw.2
  have hψc : Continuous ψ :=
    (continuous_starMap C).comp (c.symm.continuous.comp OnePoint.continuous_coe)
  let V : Set ℂ := {w | 0 < (c.symm w).1 v}
  have hV : IsOpen V := isOpen_lt continuous_const (((continuous_apply v).comp
    continuous_subtype_val).comp (c.symm.continuous.comp OnePoint.continuous_coe))
  have hψi : Set.InjOn ψ V := fun w hw w' hw' h =>
    OnePoint.coe_injective (c.symm.injective (injOn_starMap C hw hw' h))
  have hzU : z ∈ U := ⟨hz, hc⟩
  have hzV : κ z ∈ V := by
    change 0 < (c.symm (κ z)).1 v
    rw [hκ hzU, c.symm_apply_apply]
    exact ((Y z).2.1 v).lt_of_ne' ((ne_zero_iff_mem_support _ _).2
      (support_eq_of_pos hps h₀ hz (hY z hz) ▸ hv))
  rw [← mul_assoc, ← Complex.localSign_comp hU hκc hκi hV hψc.continuousOn hψi hzU hzV]
  have hm : ψ ∘ κ =ᶠ[𝓝 z] fun w => starMap C (p 0) + w.re * (starMap C (p 1) - starMap C (p 0)) +
      w.im * (starMap C (p 2) - starMap C (p 0)) := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    have e : starMap C (Y w) = ∑ i, (weights w i : ℂ) * starMap C (p i) := by
      simp only [starMap, hY w hw.1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        push_cast
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    change starMap C (c.symm (κ w)) = _
    rw [hκ hw, c.symm_apply_apply, e]
    simp only [weights, Fin.sum_univ_three, Matrix.cons_val]
    push_cast
    ring
  have hf := starMap_frame C hs hsf hv p hps
  have hθ := Real.sin_pos_of_pos_of_lt_pi (angle_pos_lt C).1 (angle_pos_lt C).2
  have h₁ := localSign_affine_pos (a := starMap C (p 0)) (u := starMap C (p 1) - starMap C (p 0))
    (w := starMap C (p 2) - starMap C (p 0)) (hf ▸ mul_ne_zero hθ.ne' (mul_ne_zero (by simp) h₀)) z
  rw [hf, ← Complex.localSign_congr hm] at h₁
  exact pos_of_mul_pos_right (lt_of_lt_of_eq h₁ (by ring)) hθ.le

/-- The map of the plane triangle to the hull of a frame. -/
theorem exists_hullMap {s : Finset ℕ} (hs : s ∈ S.faces) (p : Fin 3 → S.Space)
    (hps : ∀ i, S.support (p i).1 ⊆ s) :
    ∃ Y : ℂ → S.Space, ∀ z ∈ openTriangle, (Y z).1 = ∑ i, weights z i • (p i).1 := by
  classical
  exact ⟨fun z => if h : z ∈ openTriangle then ⟨_, mean_mem_points hs p hps (weights_mem h)⟩
    else p 0, fun z hz => by simp only [dif_pos hz]⟩

/-- The coordinates in a triangle at its second and third vertex, as a point of the plane. -/
def triangleCoord {s : Finset ℕ} (hs : s.card = 3) (x : ℕ → ℝ) : ℂ :=
  ⟨x (s.orderEmbOfFin hs 1), x (s.orderEmbOfFin hs 2)⟩

/-- The vertices of a triangle form a frame, and the points of the open triangle are the means of
the vertices with positive weights. -/
theorem exists_triangleFrame {s : Finset ℕ} (hs : s.card = 3) (hsf : s ∈ S.faces) :
    ∃ p : Fin 3 → S.Space, (∀ i, S.support (p i).1 ⊆ s) ∧ frameDet s hs (fun i => (p i).1) = 1 ∧
      (∀ z, triangleCoord hs (∑ i, weights z i • (p i).1) = z) ∧
        ∀ x : S.Space, S.support x.1 = s → triangleCoord hs x.1 ∈ openTriangle ∧
          x.1 = ∑ i, weights (triangleCoord hs x.1) i • (p i).1 := by
  have ho (i) : s.orderEmbOfFin hs i ∈ s := s.orderEmbOfFin_mem hs i
  have hsum (F : ℕ → ℝ) : ∑ v ∈ s, F v = ∑ i, F (s.orderEmbOfFin hs i) := by
    conv_lhs => rw [← map_orderEmbOfFin_univ s hs, sum_map]
    rfl
  refine ⟨fun i => ⟨_, single_mem_points (mem_vertices_of_mem hsf (ho i))⟩, fun i v hv => ?_, ?_,
    fun z => ?_, fun x hx => ?_⟩
  · by_contra hvs
    exact (mem_filter.1 hv).2 (Pi.single_eq_of_ne (ne_of_mem_of_not_mem (ho i) hvs).symm _)
  · refine (congrArg Matrix.det ?_).trans Matrix.det_one
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  · simp [triangleCoord, weights, Pi.single_apply]
  have hw : weights (triangleCoord hs x.1) = fun i => x.1 (s.orderEmbOfFin hs i) := by
    have h₁ := (hsum x.1).symm.trans (sum_eq_one S x (subset_vertexFinset hsf) hx.le)
    rw [Fin.sum_univ_three] at h₁
    funext i
    fin_cases i
    · simp only [weights, triangleCoord, Fin.zero_eta, Matrix.cons_val]
      linarith
    · rfl
    · rfl
  refine ⟨fun i => ?_, ?_⟩
  · rw [hw]
    exact (x.2.1 _).lt_of_ne' ((ne_zero_iff_mem_support _ _).2 (hx ▸ ho i))
  · rw [hw]
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hsum fun u => x.1 u * (Pi.single u (1 : ℝ) : ℕ → ℝ) v]
    by_cases hv : v ∈ s
    · simp [Pi.single_apply, hv]
    · simp [Pi.single_apply, hv, eq_zero_of_support_subset x hx.le hv]

variable {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}

/-- The charts at the vertices of a decorated sphere have the same local sign in a plane chart of
the sphere, at all points. -/
theorem exists_localSign_starMap (hS : IsDefectSphere D.adjacency (i := 0) S)
    (c : S.Space ≃ₜ OnePoint ℂ) : ∃ ε : ℝ, ∀ (z : ℂ) (v : ℕ) (C : CyclicOrder (S.link v)),
      0 < (c.symm z).1 v → Complex.localSign (fun w : ℂ => starMap C (c.symm w)) z = ε := by
  have hj : Topology.IsOpenEmbedding fun z : ℂ => c.symm z :=
    c.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hV (v : ℕ) : IsOpen {z : ℂ | 0 < (c.symm z).1 v} := isOpen_lt continuous_const
    (((continuous_apply v).comp continuous_subtype_val).comp hj.continuous)
  have hev {v : ℕ} (C : CyclicOrder (S.link v)) {z : ℂ} (hz : 0 < (c.symm z).1 v) :
      ∀ᶠ z' in 𝓝 z, Complex.localSign (fun w : ℂ => starMap C (c.symm w)) z' =
        Complex.localSign (fun w : ℂ => starMap C (c.symm w)) z :=
    Complex.eventually_localSign_eq (hV v) ((continuous_starMap C).comp hj.continuous).continuousOn
      (fun w hw w' hw' h => hj.injective (injOn_starMap C hw hw' h)) hz
  -- the sign does not depend on the vertex
  have key (z : ℂ) {v v' : ℕ} (C : CyclicOrder (S.link v)) (C' : CyclicOrder (S.link v'))
      (hv : 0 < (c.symm z).1 v) (hv' : 0 < (c.symm z).1 v') :
      Complex.localSign (fun w : ℂ => starMap C (c.symm w)) z =
        Complex.localSign (fun w : ℂ => starMap C' (c.symm w)) z := by
    have hd : c.symm z ∈ closure {x : S.Space | S.support x.1 ∈ facesOf S 3} := by
      rw [closure_setOf_support fun s hs => (mem_facesOf.1 hs).1]
      refine mem_lowerFaces.2 ⟨nonempty_of_mem_faces (c.symm z).2.2.2.1, ?_⟩
      rcases exists_support_subset C hv with h | ⟨i, -, h, -⟩
      · exact ⟨_, triangle_mem_facesOf C 0, h.le.trans (by simp)⟩
      · exact ⟨_, triangle_mem_facesOf C i, h⟩
    obtain ⟨_, ⟨z', ⟨⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩, hs⟩ := mem_closure_iff_nhds.1 hd _
      (hj.image_mem_nhds.2 (((hev C hv).and (hev C' hv')).and
        (((hV v).eventually_mem hv).and ((hV v').eventually_mem hv'))))
    obtain ⟨hsf, hsc⟩ := mem_facesOf.1 hs
    obtain ⟨p, hps, hp, -, hx⟩ := exists_triangleFrame hsc hsf
    obtain ⟨hw, hx⟩ := hx _ rfl
    obtain ⟨Y, hY⟩ := exists_hullMap hsf p hps
    have hYw : c (Y (triangleCoord hsc (c.symm z').1)) = z' := by
      rw [show Y _ = c.symm z' from Subtype.ext ((hY _ hw).trans hx.symm), c.apply_symm_apply]
    have aux {v : ℕ} (C : CyclicOrder (S.link v)) (hv : 0 < (c.symm z').1 v) :=
      localSign_frame c C hsc hsf ((ne_zero_iff_mem_support _ _).1 hv.ne') hps (hp ▸ one_ne_zero)
        hY hw (hYw ▸ OnePoint.coe_ne_infty _)
    have h₅ := localSign_eq_of_pos (aux C h₃) (aux C' h₄)
    rw [hYw] at h₅
    exact h₁.symm.trans (h₅.trans h₂)
  have hC (z : ℂ) : ∃ (v : ℕ) (_ : CyclicOrder (S.link v)), 0 < (c.symm z).1 v := by
    have hf := (c.symm z).2.2.2.1
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hf
    obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hf hv)
    exact ⟨v, C, ((c.symm z).2.1 v).lt_of_ne' ((ne_zero_iff_mem_support _ _).2 hv)⟩
  choose v C hv using hC
  let σ : ℂ → ℝ := fun z => Complex.localSign (fun w : ℂ => starMap (C z) (c.symm w)) z
  have hσ : IsLocallyConstant σ := (IsLocallyConstant.iff_eventually_eq σ).2 fun z => by
    filter_upwards [hev (C z) (hv z), (hV (v z)).eventually_mem (hv z)] with z' h h'
    exact (key z' (C z') (C z) (hv z') h').trans h
  exact ⟨σ 0, fun z v' C' hv' => (key z C' (C z) hv' (hv z)).trans
    (hσ.apply_eq_of_preconnectedSpace z 0)⟩

/-- The plane chart `c` draws the positive frames in triangles with the local sign `ε`. -/
def HasChartSign (c : S.Space ≃ₜ OnePoint ℂ) (ε : ℝ) : Prop :=
  ∀ {s : Finset ℕ} (hs : s.card = 3), s ∈ S.faces → ∀ {p : Fin 3 → S.Space},
    (∀ i, S.support (p i).1 ⊆ s) → frameDet s hs (fun i => (p i).1) ≠ 0 → ∀ {Y : ℂ → S.Space},
      (∀ z ∈ openTriangle, (Y z).1 = ∑ i, weights z i • (p i).1) → ∀ {z}, z ∈ openTriangle →
        c (Y z) ≠ ∞ → 0 < ε * (Complex.localSign (fun w => (c (Y w)).elim 0 id) z *
          (((S.orient s : ℤ) : ℝ) * frameDet s hs fun i => (p i).1))

/-- **A plane chart of a decorated sphere draws all positive frames with one local sign.** -/
theorem exists_hasChartSign (hS : IsDefectSphere D.adjacency (i := 0) S)
    (c : S.Space ≃ₜ OnePoint ℂ) : ∃ ε, HasChartSign c ε := by
  obtain ⟨ε, hε⟩ := exists_localSign_starMap hS c
  refine ⟨ε, fun {s} hs hsf {p} hps h₀ {Y} hY {z} hz hc => ?_⟩
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hsf
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hsf hv)
  have h := localSign_frame c C hs hsf hv hps h₀ hY hz hc
  rwa [hε _ v C] at h
  rw [coe_elim hc, c.symm_apply_apply]
  exact ((Y z).2.1 v).lt_of_ne' ((ne_zero_iff_mem_support _ _).2
    (support_eq_of_pos hps h₀ hz (hY z hz) ▸ hv))

/-- A map of decorated spheres that is affine on a frame in a triangle, read in plane charts of the
spheres, has the sign that compares the frame with its image. -/
theorem HasChartSign.exists_localSign_pos {S' : StratifiedComplex D.Label 1}
    {c : S.Space ≃ₜ OnePoint ℂ} {c' : S'.Space ≃ₜ OnePoint ℂ} {ε ε' : ℝ} (h : HasChartSign c ε)
    (h' : HasChartSign c' ε') (f : S.Space ≃ₜ S'.Space) {s t : Finset ℕ} (hs : s.card = 3)
    (ht : t.card = 3) (hsf : s ∈ S.faces) (htf : t ∈ S'.faces) {p : Fin 3 → S.Space}
    (hps : ∀ i, S.support (p i).1 ⊆ s) (hpt : ∀ i, S'.support (f (p i)).1 ⊆ t)
    (hf : IsAffineOnHull f p) (h₀ : frameDet s hs (fun i => (p i).1) ≠ 0)
    (h₀' : frameDet t ht (fun i => (f (p i)).1) ≠ 0) :
    ∃ z : ℂ, c' (f (c.symm z)) ≠ ∞ ∧
      0 < ε * ε' * (Complex.localSign (fun w : ℂ => (c' (f (c.symm w))).elim 0 id) z *
        (((S.orient s : ℤ) : ℝ) * frameDet s hs (fun i => (p i).1) *
          (((S'.orient t : ℤ) : ℝ) * frameDet t ht fun i => (f (p i)).1))) := by
  obtain ⟨Y, hY⟩ := exists_hullMap hsf p hps
  have hY' (z) (hz : z ∈ openTriangle) : (f (Y z)).1 = ∑ i, weights z i • (f (p i)).1 := by
    obtain ⟨x, hx, hfx⟩ := hf _ (weights_mem hz)
    rwa [show Y z = x from Subtype.ext ((hY z hz).trans hx.symm)]
  obtain ⟨hYc, hYi⟩ := hullMap_spec h₀ hY
  obtain ⟨z, hz, h₁, h₂⟩ : ∃ z ∈ openTriangle, c (Y z) ≠ ∞ ∧ c' (f (Y z)) ≠ ∞ := by
    have hi : (Y '' openTriangle).Infinite := Set.Infinite.image hYi
      (infinite_of_mem_nhds ⟨1 / 4, 1 / 4⟩ (isOpen_openTriangle.mem_nhds fun i => by
        fin_cases i <;> norm_num [weights]))
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := hi.exists_notMem_finite
      (Set.toFinite {c.symm ∞, f.symm (c'.symm ∞)})
    refine ⟨z, hz, fun e => h (.inl ?_), fun e => h (.inr ?_)⟩
    · rw [← e, c.symm_apply_apply]
    · rw [← e, c'.symm_apply_apply, f.symm_apply_apply]
      rfl
  -- the map in the charts
  let g : OnePoint ℂ ≃ₜ OnePoint ℂ := (c.symm.trans f).trans c'
  have hg {x : S.Space} (hx : c x ≠ ∞) : g ((c x).elim 0 id : ℂ) = c' (f x) := by
    rw [coe_elim hx]
    exact congrArg (fun x => c' (f x)) (c.symm_apply_apply x)
  obtain ⟨hU, hκc, hκi⟩ := hullMap_read c ⟨hYc, hYi⟩
  obtain ⟨hV, hgc, hgi⟩ := Homeomorph.isOpen_continuousOn_injOn_plane g
  have hgz : g ((c (Y z)).elim 0 id : ℂ) ≠ ∞ := (hg h₁).symm ▸ h₂
  have hcomp := Complex.localSign_comp hU hκc hκi hV hgc hgi ⟨hz, h₁⟩ hgz
  rw [Complex.localSign_congr (g' := fun w => (c' (f (Y w))).elim 0 id) (by
    filter_upwards [hU.mem_nhds ⟨hz, h₁⟩] with w hw
    exact congrArg (fun x : OnePoint ℂ => x.elim 0 id) (hg hw.2))] at hcomp
  have h₃ := h' ht htf hpt h₀' hY' hz h₂
  rw [hcomp] at h₃
  refine ⟨_, hgz, pos_of_mul_pos_right
    (a := Complex.localSign (fun w => (c (Y w)).elim 0 id) z ^ 2)
    ((mul_pos (h hs hsf hps h₀ hY hz h₁) h₃).trans_eq ?_) (sq_nonneg _)⟩
  change _ = _ * (ε * ε' * (Complex.localSign (fun w : ℂ => (g w).elim 0 id) _ * _))
  ring

/-- A map of the sphere is isotopic to the identity if its local sign in a plane chart is `1`. -/
theorem isotopicThrough_top_iff_localSign {X : Type*} [TopologicalSpace X] (c : X ≃ₜ OnePoint ℂ)
    (f : X ≃ₜ X) {z : ℂ} (hz : c (f (c.symm z)) ≠ ∞) : Homeomorph.IsotopicThrough ⊤ 1 f ↔
      Complex.localSign (fun w : ℂ => (c (f (c.symm w))).elim 0 id) z = 1 := by
  let g : OnePoint ℂ ≃ₜ OnePoint ℂ := (c.symm.trans f).trans c
  have hiff : Homeomorph.IsotopicThrough ⊤ 1 f ↔
      IsOrientationPreservingAt (fun w : ℂ => (g w).elim 0 id) z := by
    rw [← Homeomorph.isotopicB_refl_iff_isOrientationPreservingAt g hz,
      ← Sphere.isotopicThrough_top_iff]
    refine ⟨fun h => (h.transport c).symm, fun h => ?_⟩
    convert h.symm.transport c.symm using 1
    ext x
    simp [g]
  rw [hiff, Complex.localSign]
  split_ifs with h
  · exact iff_of_true h rfl
  · exact iff_of_false h (by norm_num)

/-- **The maps of a decorated sphere that are isotopic to the identity** are those that keep the
sign of a small frame in a triangle. -/
theorem isotopicThrough_top_iff (hS : IsDefectSphere D.adjacency (i := 0) S)
    (f : S.Space ≃ₜ S.Space) {s t : Finset ℕ} (hs : s.card = 3) (ht : t.card = 3)
    (hsf : s ∈ S.faces) (htf : t ∈ S.faces) {p : Fin 3 → S.Space}
    (hps : ∀ i, S.support (p i).1 ⊆ s) (hpt : ∀ i, S.support (f (p i)).1 ⊆ t)
    (hf : IsAffineOnHull f p) (h₀ : frameDet s hs (fun i => (p i).1) ≠ 0)
    (h₀' : frameDet t ht (fun i => (f (p i)).1) ≠ 0) :
    Homeomorph.IsotopicThrough ⊤ 1 f ↔
      0 < ((S.orient s : ℤ) : ℝ) * frameDet s hs (fun i => (p i).1) *
        (((S.orient t : ℤ) : ℝ) * frameDet t ht fun i => (f (p i)).1) := by
  obtain ⟨c⟩ := nonempty_homeomorph_onePoint hS
  obtain ⟨ε, hε⟩ := exists_hasChartSign hS c
  obtain ⟨z, hz, h⟩ := hε.exists_localSign_pos hε f hs ht hsf htf hps hpt hf h₀ h₀'
  replace h := pos_of_mul_pos_right h (mul_self_nonneg ε)
  rw [isotopicThrough_top_iff_localSign c f hz]
  rcases Complex.localSign_eq_one_or (fun w : ℂ => (c (f (c.symm w))).elim 0 id) z with e | e <;>
    rw [e] at h ⊢
  · exact iff_of_true rfl (by linarith)
  · exact iff_of_false (by norm_num) (by linarith)

/-- **Isomorphisms of a decorated sphere are isotopic to the identity**, since they preserve the
orientation of the sphere. -/
theorem isotopicThrough_top_of_iso (hS : IsDefectSphere D.adjacency (i := 0) S) (f : S.Iso S) :
    Homeomorph.IsotopicThrough ⊤ 1 f.toHomeomorph := by
  obtain ⟨c⟩ := nonempty_homeomorph_onePoint hS
  have hf := (c.symm ∞).2.2.2.1
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hf
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem hf hv)
  obtain ⟨hsf, hs⟩ := mem_facesOf.1 (triangle_mem_facesOf C 0)
  obtain ⟨p, t, ht, htT, hps, hpt, haff, hpos⟩ :=
    f.exists_frame (k := 2) hs (isTri_vertex C 0).isTop
  exact (isotopicThrough_top_iff hS f.toHomeomorph hs ht hsf htT.mem_faces hps hpt haff
    (right_ne_zero_of_mul (left_ne_zero_of_mul hpos.ne'))
      (right_ne_zero_of_mul (right_ne_zero_of_mul hpos.ne'))).2 hpos

end DefectTQFT.RTDefect
