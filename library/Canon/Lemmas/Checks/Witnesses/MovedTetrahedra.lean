/-
Maps of glued tetrahedra that are moved off their ideal simplices, or off their points at infinity.
-/
import Canon.Lemmas.FurtherTheory.FoldedOctahedron
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.VertexOrders
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.IdealLift

/-!
# Moved tetrahedra

A map of glued tetrahedra to a hyperbolic manifold may be changed inside one tetrahedron without a
change of its points at infinity, so that the centre goes to any given point. The two tetrahedra
that are folded onto a tetrahedron of the Whitehead link have a vertex in common. It may be sent to
a point of the manifold, while all lifts stay in their ideal simplices.

## Main results

* `Checks.MovedTetrahedra.exists_idealization_centre`: the centre of a tetrahedron is moved.
* `Checks.MovedTetrahedra.exists_idealization_vertexPoint`: a vertex is moved into the manifold, and
  its point at infinity changes.
* `Checks.MovedTetrahedra.exists_idealization_vertex`: a vertex is moved, and its point remains.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Checks.MovedTetrahedra

/-- A function on the tetrahedron that is `1` at the centre and `0` near the boundary. -/
def bump (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  max 0 (min 1 (512 * (x 0 * x 1 * x 2 * x 3) - 1))

theorem continuous_bump : Continuous bump := by
  have h (i : Fin 4) : Continuous fun x : stdSimplex ℝ (Fin 4) => x i :=
    (continuous_apply i).comp continuous_subtype_val
  exact continuous_const.max (continuous_const.min
    ((continuous_const.mul ((((h 0).mul (h 1)).mul (h 2)).mul (h 3))).sub continuous_const))

theorem bump_eq_zero {x : stdSimplex ℝ (Fin 4)} {i : Fin 4} (h : x i = 0) : bump x = 0 := by
  have : x 0 * x 1 * x 2 * x 3 = 0 := by fin_cases i <;> simp_all
  simp [bump, this]

theorem eventually_bump_eq_zero (i : Fin 4) : ∀ᶠ x in 𝓝 (stdSimplex.vertex i), bump x = 0 := by
  have h (i : Fin 4) : Continuous fun x : stdSimplex ℝ (Fin 4) => x i :=
    (continuous_apply i).comp continuous_subtype_val
  have hc : Continuous fun x : stdSimplex ℝ (Fin 4) => 512 * (x 0 * x 1 * x 2 * x 3) - 1 :=
    (continuous_const.mul ((((h 0).mul (h 1)).mul (h 2)).mul (h 3))).sub continuous_const
  have e : 512 * ((stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) 0 *
      (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) 1 *
      (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) 2 *
      (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) 3) - 1 < 0 := by
    fin_cases i <;> simp
  filter_upwards [hc.continuousAt.eventually_lt_const e] with x hx
  exact max_eq_left ((min_le_right _ _).trans hx.le)

/-- The centre of the tetrahedron. -/
def centre : stdSimplex ℝ (Fin 4) :=
  ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩

theorem centre_apply (i : Fin 4) : centre i = 1 / 4 :=
  rfl

theorem centre_ne_vertex (i : Fin 4) : centre ≠ stdSimplex.vertex i :=
  stdSimplex.ne_vertex_of_ne_zero (show (0 : Fin 4) ≠ 1 by decide)
    (by rw [centre_apply]; norm_num) (by rw [centre_apply]; norm_num) i

theorem bump_centre : bump centre = 1 := by
  simp only [bump, centre_apply]
  norm_num

/-- The map `L` moved towards the point `q`, which it reaches at the centre. -/
def push (L : stdSimplex ℝ (Fin 4) → UpperHalfSpace) (q : UpperHalfSpace)
    (x : stdSimplex ℝ (Fin 4)) : UpperHalfSpace :=
  UpperHalfSpace.mk ((1 - bump x : ℝ) * (L x).z + (bump x : ℝ) * q.z)
    ((1 - bump x) * (L x).t + bump x * q.t) (by
      have h₀ : 0 ≤ bump x := le_max_left _ _
      have h₁ : bump x ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rcases h₁.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (L x).t_pos)
          (mul_nonneg h₀ q.t_pos.le)
      · simpa [h] using q.t_pos)

theorem push_of_bump_eq_zero (L : stdSimplex ℝ (Fin 4) → UpperHalfSpace) (q : UpperHalfSpace)
    {x : stdSimplex ℝ (Fin 4)} (h : bump x = 0) : push L q x = L x :=
  UpperHalfSpace.ext (by simp [push, h]) (by simp [push, h])

theorem push_centre (L : stdSimplex ℝ (Fin 4) → UpperHalfSpace) (q : UpperHalfSpace) :
    push L q centre = q :=
  UpperHalfSpace.ext (by simp [push, bump_centre]) (by simp [push, bump_centre])

theorem continuousOn_push {L : stdSimplex ℝ (Fin 4) → UpperHalfSpace}
    {s : Set (stdSimplex ℝ (Fin 4))} (h : ContinuousOn L s) (q : UpperHalfSpace) :
    ContinuousOn (push L q) s := by
  have hz : ContinuousOn (fun x => (L x).z) s :=
    (continuous_fst.comp continuous_subtype_val).comp_continuousOn h
  have ht : ContinuousOn (fun x => (L x).t) s :=
    (continuous_snd.comp continuous_subtype_val).comp_continuousOn h
  have hb := continuous_bump.continuousOn (s := s)
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.prodMk ?_ ?_)
  · exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hb)).mul hz).add
      ((Complex.continuous_ofReal.comp_continuousOn hb).mul continuousOn_const)
  · exact ((continuousOn_const.sub hb).mul ht).add (hb.mul continuousOn_const)

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : OrderedGluing}
  {f : K.Space → CuspCompactification Γ}

open Classical in
/-- The map of the glued space whose lift to the tetrahedron `t₀` is moved. -/
def pushMap (D : IdealizationData Γ K f) (t₀ : Fin K.numTet) (q : UpperHalfSpace) (v : K.Space) :
    CuspCompactification Γ :=
  if h : ∃ x : stdSimplex ℝ (Fin 4), (∀ i, 0 < x i) ∧ K.toSpace t₀ x = v then
    CuspCompactification.mk (CuspidalHalfSpace.ofPoint (push (D.lift t₀) q h.choose))
  else f v

theorem pushMap_of_pos (D : IdealizationData Γ K f) (t₀ : Fin K.numTet) (q : UpperHalfSpace)
    {x : stdSimplex ℝ (Fin 4)} (hx : ∀ i, 0 < x i) : pushMap D t₀ q (K.toSpace t₀ x) =
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (push (D.lift t₀) q x)) := by
  have h : ∃ y : stdSimplex ℝ (Fin 4), (∀ i, 0 < y i) ∧ K.toSpace t₀ y = K.toSpace t₀ x :=
    ⟨x, hx, rfl⟩
  rw [pushMap, dif_pos h, (OrderedGluing.eq_of_toSpace_eq_of_pos hx h.choose_spec.2.symm).2]

theorem pushMap_of_not (D : IdealizationData Γ K f) (t₀ : Fin K.numTet) (q : UpperHalfSpace)
    {t : Fin K.numTet} {x : stdSimplex ℝ (Fin 4)} (h : ¬ (t = t₀ ∧ ∀ i, 0 < x i)) :
    pushMap D t₀ q (K.toSpace t x) = f (K.toSpace t x) := by
  refine dif_neg fun ⟨y, hy, e⟩ => h ?_
  obtain ⟨rfl, rfl⟩ := OrderedGluing.eq_of_toSpace_eq_of_pos hy e
  exact ⟨rfl, hy⟩

/-- **The centre of a tetrahedron is moved.** The points at infinity remain, and the lifts near the
corners. -/
theorem exists_idealization_centre (D : IdealizationData Γ K f) (t₀ : Fin K.numTet)
    (q : UpperHalfSpace) :
    ∃ (f' : K.Space → CuspCompactification Γ) (D' : IdealizationData Γ K f'),
      D'.point = D.point ∧ D'.lift t₀ centre = q ∧
        ∀ t i, D'.lift t =ᶠ[𝓝[≠] stdSimplex.vertex i] D.lift t := by
  classical
  let L : Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace :=
    Function.update D.lift t₀ (push (D.lift t₀) q)
  have hL₀ : L t₀ = push (D.lift t₀) q := Function.update_self _ _ _
  have hL (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4)) (h : bump x = 0) : L t x = D.lift t x := by
    obtain rfl | ht := eq_or_ne t t₀
    · rw [hL₀, push_of_bump_eq_zero _ _ h]
    · exact congrFun (Function.update_of_ne ht _ _) x
  have hev (t : Fin K.numTet) (i : Fin 4) : L t =ᶠ[𝓝[≠] stdSimplex.vertex i] D.lift t :=
    nhdsWithin_le_nhds ((eventually_bump_eq_zero i).mono fun x hx => hL t x hx)
  have hface (i : Fin 4) (x : stdSimplex ℝ (Fin 3)) : bump (stdSimplex.map i.succAbove x) = 0 := by
    refine bump_eq_zero (i := i) ?_
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  refine ⟨pushMap D t₀ q, ⟨D.regime, L, fun t => ?_, fun t x hx => ?_, D.point, D.distinct,
    fun t i => ?_, fun a => ?_⟩, rfl, ?_, hev⟩
  · obtain rfl | ht := eq_or_ne t t₀
    · rw [hL₀]
      exact continuousOn_push (D.continuousOn_lift t) q
    · rw [show L t = D.lift t from Function.update_of_ne ht _ _]
      exact D.continuousOn_lift t
  · by_cases h : t = t₀ ∧ ∀ i, 0 < x i
    · obtain ⟨rfl, hpos⟩ := h
      rw [pushMap_of_pos D t q hpos, hL₀]
    · rw [pushMap_of_not D t₀ q h, ← D.lift_spec t x hx]
      by_cases ht : t = t₀
      · have : ∃ i, x i = 0 := by
          by_contra! h₀
          exact h ⟨ht, fun i => (stdSimplex.zero_le x i).lt_of_ne' (h₀ i)⟩
        obtain ⟨i, hi⟩ := this
        rw [hL t x (bump_eq_zero hi)]
      · rw [show L t = D.lift t from Function.update_of_ne ht _ _]
  · exact (D.tendsto_lift t i).imp (fun h => h.congr' (hev t i).symm)
      fun ⟨p, h⟩ => ⟨p, h.congr' (hev t i).symm⟩
  · obtain ⟨g, hg, h₁, h₂⟩ := D.exists_glue a
    refine ⟨g, hg, fun x hx => ?_, h₂⟩
    rw [hL _ _ (hface _ x), hL _ _ (hface _ x)]
    exact h₁ x hx
  · change L t₀ centre = q
    rw [hL₀, push_centre]

/-! ### A vertex in the manifold -/

open FurtherTheory FiniteTypeFoundations.Whitehead

/-- The affine map of the tetrahedron that fixes the triangle opposite to the vertex `0` and takes
this vertex to the centre. -/
def blunt (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨![x 0 / 4, x 1 + x 0 / 4, x 2 + x 0 / 4, x 3 + x 0 / 4], fun i => by
    have h := fun i => stdSimplex.zero_le x i
    fin_cases i
    · exact div_nonneg (h 0) (by norm_num)
    all_goals exact add_nonneg (h _) (div_nonneg (h 0) (by norm_num)), by
    have h := stdSimplex.sum_eq_one x
    simp only [Fin.sum_univ_four] at h ⊢
    simp
    linarith⟩

theorem blunt_apply (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    blunt x i = ![x 0 / 4, x 1 + x 0 / 4, x 2 + x 0 / 4, x 3 + x 0 / 4] i :=
  rfl

theorem continuous_blunt : Continuous blunt := by
  have h (i : Fin 4) : Continuous fun x : stdSimplex ℝ (Fin 4) => x i :=
    (continuous_apply i).comp continuous_subtype_val
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact (h 0).div_const 4
  all_goals exact (h _).add ((h 0).div_const 4)

theorem blunt_of_eq_zero {x : stdSimplex ℝ (Fin 4)} (h : x 0 = 0) : blunt x = x := by
  refine stdSimplex.ext (funext fun i => ?_)
  fin_cases i <;> simp [blunt_apply, h]

theorem blunt_vertex_zero : blunt (stdSimplex.vertex 0) = centre := by
  refine stdSimplex.ext (funext fun i => ?_)
  fin_cases i <;> simp [blunt_apply, centre_apply]

/-- A point other than a vertex does not go to a vertex. -/
theorem blunt_ne_vertex {x : stdSimplex ℝ (Fin 4)} {i : Fin 4} (h : x ≠ stdSimplex.vertex i) :
    blunt x ≠ stdSimplex.vertex i := fun e => by
  have h₀ : x 0 / 4 = (stdSimplex.vertex i : stdSimplex ℝ (Fin 4)) 0 :=
    congrArg (fun y : stdSimplex ℝ (Fin 4) => y 0) e
  obtain rfl | hi := eq_or_ne i 0
  · have := stdSimplex.le_one x 0
    simp at h₀
    linarith
  · have hx : x 0 = 0 := by simpa [hi.symm] using h₀
    exact h ((blunt_of_eq_zero hx).symm.trans e)

/-- The two tetrahedra that are folded are mapped with their common vertex at the centre. -/
def reposition (t : Fin 6) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  if t < 4 then x else blunt x

theorem reposition_of {t : Fin 6} {i : Fin 4} {x : stdSimplex ℝ (Fin 4)} (h : t < 4 ∨ i = 0)
    (hx : x i = 0) : reposition t x = x := by
  unfold reposition
  split_ifs with ht
  · rfl
  · obtain rfl := h.resolve_left ht
    exact blunt_of_eq_zero hx

/-- Paired triangles are both mapped as before, or are the same triangle of the two tetrahedra. -/
theorem partner_cases : ∀ a : Fin 6 × Fin 4, (a.1 < 4 ∨ a.2 = 0) ∧
    ((FoldedOctahedron.partner a).1 < 4 ∨ (FoldedOctahedron.partner a).2 = 0) ∨
      4 ≤ a.1 ∧ 4 ≤ (FoldedOctahedron.partner a).1 ∧ (FoldedOctahedron.partner a).2 = a.2 ∧
        FoldedOctahedron.under (FoldedOctahedron.partner a).1 = FoldedOctahedron.under a.1 := by
  decide

/-- The map of the glued space with the added vertex in the manifold. -/
def vertexMap : FoldedOctahedron.gluing.Space → CuspCompactification Hyperbolic.Whitehead.group :=
  Quot.lift (fun a => FoldedOctahedron.map
    (FoldedOctahedron.gluing.toSpace a.1 (reposition a.1 a.2))) fun a b h => by
    have hab : FoldedOctahedron.gluing.toSpace a.1 a.2 = FoldedOctahedron.gluing.toSpace b.1 b.2 :=
      Quot.sound h
    obtain ⟨i, hi, hb, hj⟩ := h
    change b.1 = (FoldedOctahedron.partner (a.1, i)).1 at hb
    change ∀ j : Fin 3, b.2.1 ((FoldedOctahedron.partner (a.1, i)).2.succAbove j) =
      a.2.1 (i.succAbove j) at hj
    have h₁ := a.2.2.2
    have h₂ := b.2.2.2
    rw [Fin.sum_univ_succAbove _ i] at h₁
    rw [Fin.sum_univ_succAbove _ (FoldedOctahedron.partner (a.1, i)).2] at h₂
    simp only [hj] at h₂
    have hb₀ : b.2 (FoldedOctahedron.partner (a.1, i)).2 = 0 := by
      have : a.2.1 i = 0 := hi
      show b.2.1 _ = 0
      linarith
    rcases partner_cases (a.1, i) with ⟨ha, hb'⟩ | ⟨ha, hb', e, e'⟩
    · rw [← hb] at hb'
      show FoldedOctahedron.map (FoldedOctahedron.gluing.toSpace a.1 (reposition a.1 a.2)) =
        FoldedOctahedron.map (FoldedOctahedron.gluing.toSpace b.1 (reposition b.1 b.2))
      rw [reposition_of ha hi, reposition_of hb' hb₀, hab]
    · have hx : b.2 = a.2 := by
        refine stdSimplex.ext (funext fun k => ?_)
        rw [e] at hj hb₀
        refine Fin.succAboveCases i (hb₀.trans hi.symm) (fun j => hj j) k
      show octData.homeo (octGluing.toSpace (FoldedOctahedron.under a.1) (reposition a.1 a.2)) =
        octData.homeo (octGluing.toSpace (FoldedOctahedron.under b.1) (reposition b.1 b.2))
      rw [← hb] at hb' e'
      rw [e', hx, reposition, reposition, if_neg (not_lt.2 ha), if_neg (not_lt.2 hb')]

theorem reposition_ne_vertex (t : Fin 6) {x : stdSimplex ℝ (Fin 4)}
    (h : ∀ i, x ≠ stdSimplex.vertex i) (i : Fin 4) : reposition t x ≠ stdSimplex.vertex i := by
  unfold reposition
  split_ifs
  · exact h i
  · exact blunt_ne_vertex (h i)

/-- The points at infinity of the six tetrahedra, with `w` at the common vertex of the folded
ones. -/
def vertexPoint (w : OnePoint ℂ) (t : Fin 6) (i : Fin 4) : OnePoint ℂ :=
  if 4 ≤ t ∧ i = 0 then w else octData.idealization.point (FoldedOctahedron.under t) i

theorem vertexPoint_of {w : OnePoint ℂ} {t : Fin 6} {i : Fin 4} (h : t < 4 ∨ i ≠ 0) :
    vertexPoint w t i = octData.idealization.point (FoldedOctahedron.under t) i :=
  if_neg fun h' => h.elim (not_lt.2 h'.1) (· h'.2)

theorem under_eq_zero : ∀ t : Fin 6, 4 ≤ t → FoldedOctahedron.under t = 0 := by
  decide

/-- With the vertex of the octahedron below it the points are those of the tetrahedra below. -/
theorem vertexPoint_zero :
    vertexPoint (octData.idealization.point (0 : Fin 4) 0) = FoldedOctahedron.idealization.point := by
  funext t i
  by_cases h : t < 4 ∨ i ≠ 0
  · exact vertexPoint_of h
  · push Not at h
    obtain ⟨ht, rfl⟩ := h
    exact (if_pos ⟨ht, rfl⟩).trans
      (congrArg (fun s => octData.idealization.point s 0) (under_eq_zero t ht).symm)

/-- **A vertex is moved into the manifold.** It may have any point at infinity that the other
vertices of its two tetrahedra do not have. -/
theorem exists_idealization_vertexPoint :
    ∃ (f : FoldedOctahedron.gluing.Space → CuspCompactification Hyperbolic.Whitehead.group)
      (L : Fin 6 → stdSimplex ℝ (Fin 4) → UpperHalfSpace),
      (∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
        L t x ∈ idealSimplex (octData.idealization.point (FoldedOctahedron.under t))) ∧
      (∃ p, Tendsto (L 4) (𝓝[≠] stdSimplex.vertex 0) (𝓝 p)) ∧
      ∀ w, (∀ i : Fin 4, i ≠ 0 → octData.idealization.point (0 : Fin 4) i ≠ w) →
        ∃ D : IdealizationData Hyperbolic.Whitehead.group FoldedOctahedron.gluing f,
          D.lift = L ∧ D.point = vertexPoint w := by
  have hc (t : Fin 6) : Continuous (reposition t) := by
    unfold reposition
    split_ifs
    · exact continuous_id
    · exact continuous_blunt
  have hv (t : Fin 6) (i : Fin 4) (h : t < 4 ∨ i ≠ 0) :
      Tendsto (reposition t) (𝓝[≠] stdSimplex.vertex i) (𝓝[≠] stdSimplex.vertex i) := by
    have e : reposition t (stdSimplex.vertex i) = stdSimplex.vertex i := by
      unfold reposition
      split_ifs with ht
      · rfl
      · exact blunt_of_eq_zero (by simp [(h.resolve_left ht).symm])
    refine tendsto_nhdsWithin_iff.2 ⟨(((hc t).tendsto _).mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 e), ?_⟩
    filter_upwards [stdSimplex.eventually_ne_vertex i] with x hx
    exact reposition_ne_vertex t hx i
  have h₀ (t : Fin 6) (ht : ¬ t < 4) : Tendsto
      (fun x => octData.idealization.lift (FoldedOctahedron.under t) (reposition t x))
      (𝓝[≠] stdSimplex.vertex 0)
      (𝓝 (octData.idealization.lift (FoldedOctahedron.under t) centre)) := by
    have e : reposition t (stdSimplex.vertex 0) = centre := by
      rw [reposition, if_neg ht, blunt_vertex_zero]
    have hl := (octData.idealization.continuousOn_lift (FoldedOctahedron.under t)).continuousAt
      (stdSimplex.isOpen_ne_vertex.mem_nhds centre_ne_vertex)
    exact hl.tendsto.comp ((((hc t).tendsto _).mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 e))
  refine ⟨vertexMap,
    fun t x => octData.idealization.lift (FoldedOctahedron.under t) (reposition t x),
    fun t x hx => lift_mem_idealSimplex (FoldedOctahedron.under t) _ (reposition_ne_vertex t hx),
    ⟨_, h₀ 4 (by decide)⟩, fun w hw => ⟨⟨octData.idealization.regime, _, fun t => ?_,
      fun t x hx => ?_, vertexPoint w, fun t i j h => ?_, fun t i => ?_, fun a => ?_⟩, rfl, rfl⟩⟩
  · exact (octData.idealization.continuousOn_lift (FoldedOctahedron.under t)).comp
      (hc t).continuousOn fun x hx => reposition_ne_vertex t hx
  · exact octData.idealization.lift_spec (FoldedOctahedron.under t) _ (reposition_ne_vertex t hx)
  · by_cases ht : t < 4
    · rw [vertexPoint_of (.inl ht), vertexPoint_of (.inl ht)] at h
      exact octData.idealization.distinct _ h
    have e := under_eq_zero t (not_lt.1 ht)
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · rw [vertexPoint_of (.inr hj), e, hi, vertexPoint, if_pos ⟨not_lt.1 ht, rfl⟩] at h
      exact (hw j hj h.symm).elim
    · rw [vertexPoint_of (.inr hi), e, hj, vertexPoint, if_pos ⟨not_lt.1 ht, rfl⟩] at h
      exact (hw i hi h).elim
    · rw [vertexPoint_of (.inr hi), vertexPoint_of (.inr hj)] at h
      exact octData.idealization.distinct _ h
  · by_cases h : t < 4 ∨ i ≠ 0
    · rw [vertexPoint_of h]
      exact (octData.idealization.tendsto_lift (FoldedOctahedron.under t) i).imp
        (fun h' => h'.comp (hv t i h)) fun ⟨p, h'⟩ => ⟨p, h'.comp (hv t i h)⟩
    · push Not at h
      obtain ⟨ht, rfl⟩ := h
      exact .inr ⟨_, h₀ t (not_lt.2 ht)⟩
  · have hz (i : Fin 4) (x : stdSimplex ℝ (Fin 3)) : stdSimplex.map i.succAbove x i = 0 := by
      simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
    rcases partner_cases a with ⟨ha, hb⟩ | ⟨ha, hb, e, e'⟩
    · obtain ⟨g, hg, h₁, h₂⟩ := FoldedOctahedron.idealization.exists_glue a
      have hs {t : Fin 6} {i : Fin 4} (h : t < 4 ∨ i = 0) (j : Fin 3) :
          t < 4 ∨ i.succAbove j ≠ 0 := by
        refine h.imp_right ?_
        rintro rfl
        exact Fin.succAbove_ne 0 j
      refine ⟨g, hg, fun x hx => ?_, fun j => ?_⟩
      swap
      · exact (congrArg _ (vertexPoint_of (hs ha j))).trans
          ((h₂ j).trans (vertexPoint_of (hs hb j)).symm)
      rw [reposition_of ha (hz _ x)]
      refine (h₁ x hx).trans ?_
      show octData.idealization.lift (FoldedOctahedron.under (FoldedOctahedron.partner a).1) _ =
        octData.idealization.lift (FoldedOctahedron.under (FoldedOctahedron.partner a).1)
          (reposition (FoldedOctahedron.partner a).1
            (stdSimplex.map (FoldedOctahedron.partner a).2.succAbove x))
      rw [reposition_of hb (hz _ x)]
    · refine ⟨1, by rw [map_one]; exact Subgroup.one_mem _, fun x _ => ?_, fun j => ?_⟩
      · show moebius 1 (octData.idealization.lift (FoldedOctahedron.under a.1)
            (reposition a.1 (stdSimplex.map a.2.succAbove x))) =
          octData.idealization.lift (FoldedOctahedron.under (FoldedOctahedron.partner a).1)
            (reposition (FoldedOctahedron.partner a).1
              (stdSimplex.map (FoldedOctahedron.partner a).2.succAbove x))
        rw [map_one, e, e', reposition, reposition, if_neg (not_lt.2 ha), if_neg (not_lt.2 hb)]
        rfl
      · show moebiusAtInfinity 1 (vertexPoint w a.1 _) =
          vertexPoint w (FoldedOctahedron.partner a).1 ((FoldedOctahedron.partner a).2.succAbove j)
        simp only [moebiusAtInfinity_one, vertexPoint, e, e', ha, hb, true_and]

/-- The points at infinity can remain, and the lifts stay in their ideal simplices. -/
theorem exists_idealization_vertex :
    ∃ (f : FoldedOctahedron.gluing.Space → CuspCompactification Hyperbolic.Whitehead.group)
      (D : IdealizationData Hyperbolic.Whitehead.group FoldedOctahedron.gluing f),
      D.point = FoldedOctahedron.idealization.point ∧
        (∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → D.lift t x ∈ idealSimplex (D.point t)) ∧
        ∃ p, Tendsto (D.lift (4 : Fin 6)) (𝓝[≠] stdSimplex.vertex 0) (𝓝 p) := by
  obtain ⟨f, L, hL, hp, h⟩ := exists_idealization_vertexPoint
  obtain ⟨D, rfl, hD⟩ := h (octData.idealization.point (0 : Fin 4) 0) fun i hi h =>
    hi (octData.idealization.distinct _ h)
  have e := hD.trans vertexPoint_zero
  exact ⟨f, D, e, fun t x hx => e ▸ hL t x hx, hp⟩

end Checks.MovedTetrahedra

end
