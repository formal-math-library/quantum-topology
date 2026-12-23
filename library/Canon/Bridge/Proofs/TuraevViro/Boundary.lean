/-
In a glued 3-manifold the truncation triangles make up the boundary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The boundary of a manifold obtained by gluing truncated tetrahedra

When the space of a gluing of tetrahedra is homeomorphic to a 3-manifold with boundary, the
truncation triangles go onto the boundary.  Points of open tetrahedra and of open faces have
Euclidean neighbourhoods and points of the truncation triangles have none, by invariance of
domain; what remains is a finite union of arcs, which covers no open part of a surface.

## Main results

* `Canon.TetrahedralGluing.image_truncationTriangles_eq_manifoldBoundary`
-/

noncomputable section

open Set Filter Topology

namespace Canon.TetrahedralGluing

variable (G : TetrahedralGluing) {M : Type*} [TopologicalSpace M]

/-- The coordinates of a point of a truncated tetrahedron. -/
def coord (p : G.TruncatedPieces) : Fin 4 → ℝ := p.1.2.1

/-- The coordinates are continuous. -/
theorem continuous_coord : Continuous G.coord :=
  (continuous_sigma (f := fun z : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4) => (z.2 : Fin 4 → ℝ))
    fun _ => continuous_subtype_val).comp continuous_subtype_val

variable {G} in
/-- Two points of truncated tetrahedra with one tetrahedron and the same coordinates are equal. -/
theorem piece_ext_coord {p q : G.TruncatedPieces} (h : p.1.1 = q.1.1) (h' : G.coord p = G.coord q) :
    p = q := by
  obtain ⟨⟨t, x⟩, hp⟩ := p
  obtain ⟨⟨s, y⟩, hq⟩ := q
  obtain rfl : t = s := h
  obtain rfl : x = y := Subtype.ext h'
  rfl

variable {G} in
/-- A point of an open tetrahedron is glued to nothing. -/
theorem eq_of_mk_eq_of_forall_ne {p q : G.TruncatedPieces} (hp : ∀ v, G.coord p v ≠ 0)
    (h : Quot.mk G.PointRel p = Quot.mk G.PointRel q) : p = q := by
  have key : ∀ a b, Relation.EqvGen G.PointRel a b →
      ((∀ v, G.coord a v ≠ 0) ↔ ∀ v, G.coord b v ≠ 0) ∧ ((∀ v, G.coord a v ≠ 0) → a = b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨i, hi, hab⟩ := hab
      obtain ⟨j, hj⟩ : ∃ j, G.coord b j = 0 := ⟨_, (hab.2 i).trans hi⟩
      exact ⟨iff_of_false (fun h => h i hi) (fun h => h j hj), fun h => absurd hi (h i)⟩
    | refl a => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm⟩
    | trans a b c _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun ha => (ih.2 ha).trans (ih'.2 (ih.1.1 ha))⟩
  exact (key p q (Quot.eqvGen_exact h)).2 hp

/-- A function of the coordinates that is supported in one open tetrahedron, on the glued
space. -/
def openTetCoord (t : G.Tetrahedron) : G.GluedSpace → Fin 4 → ℝ :=
  open Classical in
  Quot.lift (fun p => (if p.1.1 = t then ∏ k, G.coord p k else 0) • G.coord p) fun p q h => by
    obtain ⟨i, hi, hpq⟩ := h
    obtain ⟨j, hj⟩ : ∃ j, G.coord q j = 0 := ⟨_, (hpq.2 i).trans hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show G.coord p i = 0 from hi),
      Finset.prod_eq_zero (Finset.mem_univ j) hj]
    simp

/-- The function supported in one open tetrahedron is continuous. -/
theorem continuous_openTetCoord (t : G.Tetrahedron) : Continuous (G.openTetCoord t) := by
  classical
  refine continuous_quot_lift _ (Continuous.smul (f := fun p : G.TruncatedPieces =>
    if p.1.1 = t then ∏ k, G.coord p k else 0) ?_ G.continuous_coord)
  refine (continuous_sigma (f := fun z : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4) =>
    if z.1 = t then ∏ k, (z.2 : Fin 4 → ℝ) k else 0) fun s => ?_).comp continuous_subtype_val
  by_cases hs : s = t
  · simp only [hs, if_true]
    exact continuous_finsetProd _ fun k _ => (continuous_apply k).comp continuous_subtype_val
  · simp only [hs, if_false]
    exact continuous_const

variable {G} in
/-- Where the function supported in the open tetrahedron does not vanish, it determines the
point and its coordinates. -/
theorem openTetCoord_spec {t : G.Tetrahedron} {p : G.TruncatedPieces}
    (h : 0 < ∑ k, G.openTetCoord t (Quot.mk _ p) k) :
    p.1.1 = t ∧ (∀ v, G.coord p v ≠ 0) ∧
      ∀ v, G.openTetCoord t (Quot.mk _ p) v / ∑ k, G.openTetCoord t (Quot.mk _ p) k =
        G.coord p v := by
  classical
  have hsum : ∑ k, G.coord p k = 1 := p.1.2.2.2
  have hv : ∀ v, G.openTetCoord t (Quot.mk _ p) v =
      (if p.1.1 = t then ∏ k, G.coord p k else 0) * G.coord p v := fun v => rfl
  simp only [hv, ← Finset.mul_sum, hsum, mul_one] at h ⊢
  obtain rfl : p.1.1 = t := by_contra fun hne => by simp [hne] at h
  simp only [if_true] at h ⊢
  exact ⟨trivial, fun v => Finset.prod_ne_zero_iff.1 h.ne' v (Finset.mem_univ v),
    fun v => mul_div_cancel_left₀ _ h.ne'⟩

/-- A point of a truncation triangle with no vanishing coordinate has no Euclidean neighbourhood. -/
theorem notMem_manifoldInterior_of_forall_ne (p : G.TruncatedPieces) {v : Fin 4}
    (hv : G.IsIdealCorner p.1.1 v) (hpv : G.coord p v = 2 / 3) (hp : ∀ k, G.coord p k ≠ 0) :
    Quot.mk G.PointRel p ∉ manifoldInterior 3 G.GluedSpace := by
  rintro ⟨c, hc⟩
  classical
  set t := p.1.1
  set S : G.GluedSpace → ℝ := fun y => ∑ k, G.openTetCoord t y k
  have hS : Continuous S :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).comp (G.continuous_openTetCoord t)
  set W := c.target ∩ c.symm ⁻¹' {y | 0 < S y}
  have hW : IsOpen W := c.isOpen_inter_preimage_symm (isOpen_lt continuous_const hS)
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
    WithLp.toLp 2 fun k => G.openTetCoord t (c.symm u) (v.succAbove k) / S (c.symm u)
  have hφ : ContinuousOn φ W := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    exact (((continuous_apply _).comp (G.continuous_openTetCoord t)).comp_continuousOn
      (c.continuousOn_symm.mono inter_subset_left)).div
        (hS.comp_continuousOn (c.continuousOn_symm.mono inter_subset_left)) fun u hu =>
          ne_of_gt hu.2
  have hlow : ∀ u ∈ W, 1 / 3 ≤ ∑ k, φ u k := fun u hu => by
    obtain ⟨q, hq⟩ := Quot.exists_rep (c.symm u)
    have hu' : 0 < S (Quot.mk _ q) := hq ▸ hu.2
    obtain ⟨hqt, -, hco⟩ := openTetCoord_spec hu'
    have : ∑ k, φ u k = ∑ k : Fin 3, G.coord q (v.succAbove k) := by
      simp only [φ, ← hq]
      exact Finset.sum_congr rfl fun k _ => hco _
    rw [this]
    have hsum : ∑ k, G.coord q k = 1 := q.1.2.2.2
    rw [Fin.sum_univ_succAbove _ v] at hsum
    have : G.coord q v ≤ 2 / 3 := q.2 v (by rw [hqt]; exact hv)
    linarith
  have hinj : InjOn φ W := fun u hu u' hu' h => by
    obtain ⟨q, hq⟩ := Quot.exists_rep (c.symm u)
    obtain ⟨q', hq'⟩ := Quot.exists_rep (c.symm u')
    have h1 : 0 < S (Quot.mk _ q) := hq ▸ hu.2
    have h2 : 0 < S (Quot.mk _ q') := hq' ▸ hu'.2
    obtain ⟨ht, -, hco⟩ := openTetCoord_spec h1
    obtain ⟨ht', -, hco'⟩ := openTetCoord_spec h2
    refine c.symm.injOn hu.1 hu'.1 ?_
    rw [← hq, ← hq', piece_ext_coord (G := G) (p := q) (q := q') (ht.trans ht'.symm)
      (funext fun k => ?_)]
    have hk : ∀ k, G.coord q (v.succAbove k) = G.coord q' (v.succAbove k) := fun k => by
      rw [← hco, ← hco', hq, hq']
      exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) h
    rcases Fin.eq_self_or_eq_succAbove v k with rfl | ⟨k, rfl⟩
    · have h1 : ∑ j, G.coord q j = 1 := q.1.2.2.2
      have h2 : ∑ j, G.coord q' j = 1 := q'.1.2.2.2
      rw [Fin.sum_univ_succAbove _ k] at h1 h2
      rw [Finset.sum_congr rfl fun j _ => hk j] at h1
      linarith
    · exact hk k
  have hSp : 0 < S (Quot.mk _ p) := by
    have hsum : ∑ k, G.coord p k = 1 := p.1.2.2.2
    show 0 < ∑ k, (if p.1.1 = t then ∏ j, G.coord p j else 0) * G.coord p k
    rw [← Finset.mul_sum, hsum, mul_one, if_pos rfl]
    exact Finset.prod_pos fun k _ => lt_of_le_of_ne (p.1.2.2.1 k) (hp k).symm
  set u₀ := c (Quot.mk _ p)
  have hu₀ : u₀ ∈ W := ⟨c.map_source hc, by
    show 0 < S (c.symm u₀)
    rwa [c.left_inv hc]⟩
  have h₀ : ∑ k, φ u₀ k = 1 / 3 := by
    obtain ⟨-, -, hco⟩ := openTetCoord_spec hSp
    have : ∑ k, φ u₀ k = ∑ k : Fin 3, G.coord p (v.succAbove k) := by
      simp only [φ, u₀, c.left_inv hc]
      exact Finset.sum_congr rfl fun k _ => hco _
    have hsum : ∑ k, G.coord p k = 1 := p.1.2.2.2
    rw [Fin.sum_univ_succAbove _ v, hpv] at hsum
    linarith
  let ψ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => φ u₀ + s • EuclideanSpace.single 0 1
  have hψ : Continuous ψ := by fun_prop
  have h0 : ψ 0 = φ u₀ := by simp [ψ]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hψ.continuousAt.preimage_mem_nhds
    ((isOpen_image_of_continuousOn_injOn hW hφ hinj).mem_nhds
      (h0.symm ▸ mem_image_of_mem φ hu₀)))
  obtain ⟨u, hu, hue⟩ := hball (show -(δ / 2) ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    linarith)
  have := hlow u hu
  rw [hue] at this
  simp only [ψ, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul] at this h₀
  simp at this h₀
  linarith

/-- The points of the truncation triangles have no Euclidean neighbourhood. -/
theorem truncationTriangles_subset_manifoldBoundary :
    G.truncationTriangles ⊆ manifoldBoundary 3 G.GluedSpace := by
  rintro _ ⟨p, rfl, v, hv, hpv⟩
  change G.coord p v = 2 / 3 at hpv
  let z : Fin 4 → ℝ := fun k => if k = v then 2 / 3 else 1 / 9
  have hz0 : ∀ k, 0 < z k := fun k => by simp only [z]; split_ifs <;> norm_num
  have hz1 : ∑ k, z k = 1 := by
    rw [Fin.sum_univ_succAbove _ v]
    simp [z, Fin.succAbove_ne]
    norm_num
  have hzle : ∀ k, z k ≤ 2 / 3 := fun k => by simp only [z]; split_ifs <;> norm_num
  let γ : Icc (0 : ℝ) 1 → G.TruncatedPieces := fun s =>
    ⟨(Sigma.mk p.1.1 (⟨fun k => (1 - (s : ℝ)) * G.coord p k + s * z k,
      fun k => add_nonneg (mul_nonneg (by linarith [s.2.2]) (p.1.2.2.1 k))
        (mul_nonneg s.2.1 (hz0 k).le), by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz1,
        show ∑ k, G.coord p k = 1 from p.1.2.2.2]
      ring⟩ : stdSimplex ℝ (Fin 4)) : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4)), fun k hk => by
        have h1 : G.coord p k ≤ 2 / 3 := p.2 k hk
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - (s : ℝ) by linarith [s.2.2])
        have h3 := mul_le_mul_of_nonneg_left (hzle k) s.2.1
        show (1 - (s : ℝ)) * G.coord p k + s * z k ≤ 2 / 3
        linarith⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_sigmaMk (σ := fun _ : G.Tetrahedron => stdSimplex ℝ (Fin 4))).comp
      (Continuous.subtype_mk (by fun_prop) _)
  have h0 : γ ⟨0, by simp⟩ = p := piece_ext_coord rfl (funext fun k => by simp [γ, coord])
  rw [← h0]
  refine map_mem_closure (f := fun s => Quot.mk G.PointRel (γ s))
    (continuous_quot_mk.comp hγ) (s := {s | 0 < (s : ℝ)}) ?_ ?_ |> fun h =>
      isClosed_manifoldBoundary.closure_subset h
  · rw [closure_subtype]
    refine closure_mono (show Ioc (0 : ℝ) 1 ⊆ Subtype.val '' {s : Icc (0 : ℝ) 1 | 0 < (s : ℝ)}
      from fun s hs => ⟨⟨s, hs.1.le, hs.2⟩, hs.1, rfl⟩) ?_
    rw [closure_Ioc zero_ne_one]
    simp
  · intro s hs
    refine G.notMem_manifoldInterior_of_forall_ne (γ s) (v := v) hv ?_ fun k => ?_
    · show (1 - (s : ℝ)) * G.coord p v + s * z v = 2 / 3
      rw [hpv]
      simp [z]
      ring
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [s.2.2]) (p.1.2.2.1 k))
        (mul_pos hs (hz0 k)))

variable {G} in
/-- A point of an open face is glued to one point only, on the partner face. -/
theorem eq_or_eq_of_mk_eq_of_unique_zero {p p' q : G.TruncatedPieces} {i : Fin 4}
    (hi : G.coord p i = 0) (hp : ∀ k ≠ i, G.coord p k ≠ 0)
    (hp't : p'.1.1 = (G.partner (p.1.1, i)).1)
    (hp'c : ∀ k, G.coord p' (G.vertexMap (p.1.1, i) k) = G.coord p k)
    (h : Quot.mk G.PointRel p = Quot.mk G.PointRel q) : q = p ∨ q = p' := by
  have huniq : ∀ b, G.PointRel p b → b = p' := by
    rintro b ⟨j, hj, hbt, hbc⟩
    obtain rfl : j = i := by_contra fun hne => hp j hne hj
    refine piece_ext_coord (hbt.trans hp't.symm) (funext fun k => ?_)
    obtain ⟨k, rfl⟩ := (G.vertexMap (p.1.1, j)).surjective k
    exact (hbc k).trans (hp'c k).symm
  have hpp' : G.PointRel p' p := G.pointRel_symm ⟨i, hi, hp't, hp'c⟩
  have huniq' : ∀ b, G.PointRel p' b → b = p := by
    rintro b ⟨j, hj, hbt, hbc⟩
    obtain ⟨i', hi', ht', hc'⟩ := hpp'
    obtain rfl : j = i' := by
      have h0 : ∀ k, G.coord p' k = 0 → k = G.vertexMap (p.1.1, i) i := fun k hk => by
        obtain ⟨k, rfl⟩ := (G.vertexMap (p.1.1, i)).surjective k
        rw [hp'c] at hk
        rw [show k = i from by_contra fun hne => hp k hne hk]
      exact (h0 j hj).trans (h0 i' hi').symm
    refine piece_ext_coord (hbt.trans ht'.symm) (funext fun k => ?_)
    obtain ⟨k, rfl⟩ := (G.vertexMap (p'.1.1, j)).surjective k
    exact (hbc k).trans (hc' k).symm
  have key : ∀ a b, Relation.EqvGen G.PointRel a b →
      ((a = p ∨ a = p') ↔ (b = p ∨ b = p')) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr (huniq b hab)
        · exact Or.inl (huniq' b hab)
      · rintro (rfl | rfl)
        · exact Or.inr (huniq a (G.pointRel_symm hab))
        · exact Or.inl (huniq' a (G.pointRel_symm hab))
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (key p q (Quot.eqvGen_exact h)).1 (Or.inl rfl)

/-- A point of an open tetrahedron which is below every truncation lies in the interior of a
manifold. -/
theorem mem_manifoldInterior_of_forall_ne (hX : IsTopologicalManifoldWithBoundary 3 G.GluedSpace)
    (p : G.TruncatedPieces) (hp : ∀ k, G.coord p k ≠ 0)
    (hlt : ∀ k, G.IsIdealCorner p.1.1 k → G.coord p k < 2 / 3) :
    Quot.mk G.PointRel p ∈ manifoldInterior 3 G.GluedSpace := by
  classical
  set t := p.1.1
  let x : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun u => Fin.cons (1 - ∑ k, u k) fun k => u k
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | ∀ k, 0 < x u k ∧ (G.IsIdealCorner t k → x u k < 2 / 3)}
  have hxc : ∀ k, Continuous fun u => x u k := fun k => by
    cases k using Fin.cases with
    | zero => simp only [x, Fin.cons_zero]; fun_prop
    | succ k => simp only [x, Fin.cons_succ]; fun_prop
  have hU : IsOpen U := by
    have : U = ⋂ k, {u | 0 < x u k} ∩ {u | G.IsIdealCorner t k → x u k < 2 / 3} := by
      ext u; simp [U, forall_and]
    rw [this]
    refine isOpen_iInter_of_finite fun k => (isOpen_lt continuous_const (hxc k)).inter ?_
    by_cases hk : G.IsIdealCorner t k
    · simpa [hk] using isOpen_lt (hxc k) continuous_const
    · simp [hk]
  let P : U → G.TruncatedPieces := fun u => ⟨⟨t, x u, fun k => (u.2 k).1.le, by
    simp [x, Fin.sum_cons]⟩, fun k hk => ((u.2 k).2 hk).le⟩
  let f : EuclideanSpace ℝ (Fin 3) → G.GluedSpace := fun u =>
    if h : u ∈ U then Quot.mk _ (P ⟨u, h⟩) else Quot.mk _ p
  have hf : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict f = fun u => Quot.mk _ (P u) := funext fun u => dif_pos u.2
    rw [this]
    refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_sigmaMk (σ := fun _ : G.Tetrahedron => stdSimplex ℝ (Fin 4))).comp
      (Continuous.subtype_mk (continuous_pi fun k => (hxc k).comp continuous_subtype_val) _)
  have hfP : ∀ u : U, f u = Quot.mk _ (P u) := fun u => dif_pos u.2
  have hinj : InjOn f U := fun u hu u' hu' h => by
    rw [hfP ⟨u, hu⟩, hfP ⟨u', hu'⟩] at h
    have h2 := congrArg G.coord
      (eq_of_mk_eq_of_forall_ne (p := P ⟨u, hu⟩) (fun k => ((hu k).1).ne') h)
    ext k
    simpa [P, coord, x] using congrFun h2 k.succ
  let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k => G.coord p k.succ
  have hx₀ : x u₀ = G.coord p := funext fun k => by
    cases k using Fin.cases with
    | zero =>
      have hsum : ∑ k, G.coord p k = 1 := p.1.2.2.2
      rw [Fin.sum_univ_succ] at hsum
      simp [x, u₀]
      linarith
    | succ k => simp [x, u₀]
  have hu₀ : u₀ ∈ U := fun k => by
    rw [hx₀]
    exact ⟨lt_of_le_of_ne (p.1.2.2.1 k) (hp k).symm, hlt k⟩
  refine (isOpen_image_and_subset_manifoldInterior hX hU hf hinj).2 ⟨u₀, hu₀, ?_⟩
  exact (hfP ⟨u₀, hu₀⟩).trans (congrArg _ (piece_ext_coord (p := P ⟨u₀, hu₀⟩) (q := p) rfl hx₀))

/-- A point of an open face which is below every truncation lies in the interior of a manifold. -/
theorem mem_manifoldInterior_of_unique_zero (hX : IsTopologicalManifoldWithBoundary 3 G.GluedSpace)
    (p : G.TruncatedPieces) {i : Fin 4} (hi : G.coord p i = 0) (hp : ∀ k ≠ i, G.coord p k ≠ 0)
    (hlt : ∀ k, G.IsIdealCorner p.1.1 k → G.coord p k < 2 / 3) :
    Quot.mk G.PointRel p ∈ manifoldInterior 3 G.GluedSpace := by
  classical
  set t := p.1.1
  set σ := G.vertexMap (t, i)
  set t' := (G.partner (t, i)).1
  -- coordinates: the height over the face and two coordinates in it
  let x : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun u =>
    Fin.insertNth i |u 0| ![u 1, u 2, 1 - |u 0| - u 1 - u 2]
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | |u 0| < 1 / 2 ∧ ∀ k, k ≠ i → |u 0| < x u k ∧ (G.IsIdealCorner t k → x u k < 2 / 3)}
  have hxc : ∀ k, Continuous fun u => x u k := fun k => by
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    · simp only [x, Fin.insertNth_apply_same]; fun_prop
    · simp only [x, Fin.insertNth_apply_succAbove]
      fin_cases k <;> simp <;> fun_prop
  have hsum : ∀ u, ∑ k, x u k = 1 := fun u => by
    rw [Fin.sum_univ_succAbove _ i]
    simp [x, Fin.sum_univ_three]
  have hxi : ∀ u, x u i = |u 0| := fun u => Fin.insertNth_apply_same _ _ _
  have hnn : ∀ u ∈ U, ∀ k, 0 ≤ x u k := fun u hu k => by
    by_cases hk : k = i
    · rw [hk, hxi]; exact abs_nonneg _
    · exact ((abs_nonneg _).trans (hu.2 k hk).1.le)
  have hle : ∀ u ∈ U, ∀ k, G.IsIdealCorner t k → x u k ≤ 2 / 3 := fun u hu k hk => by
    by_cases hki : k = i
    · rw [hki, hxi]; linarith [hu.1]
    · exact ((hu.2 k hki).2 hk).le
  let P : U → G.TruncatedPieces := fun u => ⟨⟨t, x u, hnn u u.2, hsum u⟩, hle u u.2⟩
  let P' : U → G.TruncatedPieces := fun u => ⟨⟨t', fun k => x u (σ.symm k),
    fun k => hnn u u.2 _, (Equiv.sum_comp σ.symm (x u)).trans (hsum u)⟩, fun k hk => by
      show x u (σ.symm k) ≤ 2 / 3
      by_cases hki : σ.symm k = i
      · rw [hki, hxi]; linarith [u.2.1]
      · refine hle u u.2 _ ((G.isIdealCorner_glue (t, i) _ hki).2 ?_)
        rwa [σ.apply_symm_apply]⟩
  let f : EuclideanSpace ℝ (Fin 3) → G.GluedSpace := fun u =>
    if h : u ∈ U then (if 0 ≤ u 0 then Quot.mk _ (P ⟨u, h⟩) else Quot.mk _ (P' ⟨u, h⟩))
    else Quot.mk _ p
  have hU : IsOpen U := by
    have : U = {u : EuclideanSpace ℝ (Fin 3) | |u 0| < 1 / 2} ∩
        ⋂ k : {k // k ≠ i}, {u | |u 0| < x u k.1} ∩
          {u | G.IsIdealCorner t k.1 → x u k.1 < 2 / 3} := by
      ext u; simp [U, forall_and]
    rw [this]
    refine (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_iInter_of_finite fun k =>
      (isOpen_lt (by fun_prop) (hxc k)).inter ?_)
    by_cases hk : G.IsIdealCorner t k.1
    · simpa [hk] using isOpen_lt (hxc k) continuous_const
    · simp [hk]
  have hzero : ∀ u : U, (u : EuclideanSpace ℝ (Fin 3)) 0 = 0 →
      G.PointRel (P u) (P' u) := fun u h0 =>
    ⟨i, by show x u i = 0; rw [hxi, h0, abs_zero], rfl, fun k => by
      show x u (σ.symm (σ k)) = x u k
      rw [σ.symm_apply_apply]⟩
  have hf : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict f = fun u : U => if 0 ≤ (u : EuclideanSpace ℝ (Fin 3)) 0
        then Quot.mk _ (P u) else Quot.mk _ (P' u) := funext fun u => dif_pos u.2
    rw [this]
    refine continuous_if_le continuous_const (by fun_prop) (Continuous.continuousOn ?_)
      (Continuous.continuousOn ?_) fun u hu => Quot.sound (hzero u hu.symm)
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      exact (continuous_sigmaMk (σ := fun _ : G.Tetrahedron => stdSimplex ℝ (Fin 4))).comp
        (Continuous.subtype_mk (continuous_pi fun k => (hxc k).comp continuous_subtype_val) _)
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      exact (continuous_sigmaMk (σ := fun _ : G.Tetrahedron => stdSimplex ℝ (Fin 4))).comp
        (Continuous.subtype_mk (continuous_pi fun k =>
          (hxc (σ.symm k)).comp continuous_subtype_val) _)
  have hrec : ∀ u u' : EuclideanSpace ℝ (Fin 3), x u = x u' → u 0 = u' 0 → u = u' := by
    intro u u' h h0
    ext k
    fin_cases k
    · exact h0
    · simpa [x] using congrFun h (i.succAbove 0)
    · simpa [x] using congrFun h (i.succAbove 1)
  have hpos : ∀ u : U, (u : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 → ∀ k, x u k ≠ 0 := fun u h0 k => by
    by_cases hk : k = i
    · rw [hk, hxi]; exact abs_ne_zero.2 h0
    · exact ((abs_nonneg _).trans_lt (u.2.2 k hk).1).ne'
  -- the two sides are different pieces: the least coordinate is in different places
  have hsplit : ∀ a b : U, P a ≠ P' b := fun a b h => by
    have ht : t = t' := congrArg (fun q : G.TruncatedPieces => q.1.1) h
    have hcoord : ∀ k, x a k = x b (σ.symm k) := fun k => congrFun (congrArg G.coord h) k
    have hj : σ i ≠ i := fun hji => G.partner_ne (t, i)
      (Prod.ext ht.symm ((G.vertexMap_opposite (t, i)).symm.trans hji))
    have hj' : σ.symm i ≠ i := fun hji => hj (by rwa [Equiv.symm_apply_eq, eq_comm] at hji)
    have h1 : x a i < x a (σ i) := by rw [hxi a]; exact (a.2.2 _ hj).1
    have h2 : x b i < x b (σ.symm i) := by rw [hxi b]; exact (b.2.2 _ hj').1
    rw [hcoord i, hcoord (σ i), σ.symm_apply_apply] at h1
    exact lt_asymm h1 h2
  have hsame : ∀ a b : U, Quot.mk G.PointRel (P a) = Quot.mk _ (P b) → P b = P a := by
    intro a b h
    by_cases h0 : (a : EuclideanSpace ℝ (Fin 3)) 0 = 0
    · obtain h | h := eq_or_eq_of_mk_eq_of_unique_zero (p := P a) (p' := P' a) (q := P b) (i := i)
        (by show x a i = 0; rw [hxi, h0, abs_zero])
        (fun k hk => ((abs_nonneg _).trans_lt (a.2.2 k hk).1).ne') rfl
        (fun k => by show x a (σ.symm (σ k)) = x a k; rw [σ.symm_apply_apply]) h
      · exact h
      · exact absurd h (hsplit b a)
    · exact (eq_of_mk_eq_of_forall_ne (p := P a) (hpos a h0) h).symm
  have hfP : ∀ u : U, 0 ≤ (u : EuclideanSpace ℝ (Fin 3)) 0 → f u = Quot.mk _ (P u) :=
    fun u h => (dif_pos u.2).trans (if_pos h)
  have hfP' : ∀ u : U, (u : EuclideanSpace ℝ (Fin 3)) 0 < 0 → f u = Quot.mk _ (P' u) :=
    fun u h => (dif_pos u.2).trans (if_neg (not_le.2 h))
  have hinj : InjOn f U := fun u hu u' hu' h => by
    rcases le_or_gt 0 (u 0) with h0 | h0 <;> rcases le_or_gt 0 (u' 0) with h0' | h0'
    · rw [hfP ⟨u, hu⟩ h0, hfP ⟨u', hu'⟩ h0'] at h
      have hx : x u = x u' := (congrArg G.coord (hsame ⟨u, hu⟩ ⟨u', hu'⟩ h)).symm
      refine hrec u u' hx ?_
      have := congrFun hx i
      rwa [hxi, hxi, abs_of_nonneg h0, abs_of_nonneg h0'] at this
    · rw [hfP ⟨u, hu⟩ h0, hfP' ⟨u', hu'⟩ h0'] at h
      exact absurd (eq_of_mk_eq_of_forall_ne (p := P' ⟨u', hu'⟩)
        (fun k => hpos ⟨u', hu'⟩ h0'.ne _) h.symm).symm (hsplit ⟨u, hu⟩ ⟨u', hu'⟩)
    · rw [hfP' ⟨u, hu⟩ h0, hfP ⟨u', hu'⟩ h0'] at h
      exact absurd (eq_of_mk_eq_of_forall_ne (p := P' ⟨u, hu⟩)
        (fun k => hpos ⟨u, hu⟩ h0.ne _) h).symm (hsplit ⟨u', hu'⟩ ⟨u, hu⟩)
    · rw [hfP' ⟨u, hu⟩ h0, hfP' ⟨u', hu'⟩ h0'] at h
      have hc := congrArg G.coord (eq_of_mk_eq_of_forall_ne (p := P' ⟨u, hu⟩)
        (fun k => hpos ⟨u, hu⟩ h0.ne _) h)
      have hx : x u = x u' := funext fun k => by
        have := congrFun hc (σ k)
        simpa [P', coord] using this
      refine hrec u u' hx ?_
      have := congrFun hx i
      rwa [hxi, hxi, abs_of_neg h0, abs_of_neg h0', neg_inj] at this
  let u₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![0, G.coord p (i.succAbove 0), G.coord p (i.succAbove 1)]
  have hx₀ : x u₀ = G.coord p := funext fun k => by
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    · rw [hxi]; simp [u₀, hi]
    · have h1 : ∑ k, G.coord p k = 1 := p.1.2.2.2
      rw [Fin.sum_univ_succAbove _ i, hi, zero_add, Fin.sum_univ_three] at h1
      fin_cases k <;> simp [x, u₀]
      linarith
  have h00 : u₀ 0 = 0 := by simp [u₀]
  have hu₀ : u₀ ∈ U := ⟨by rw [h00]; norm_num, fun k hk => by
    rw [hx₀, h00, abs_zero]
    exact ⟨lt_of_le_of_ne (p.1.2.2.1 k) (hp k hk).symm, hlt k⟩⟩
  refine (isOpen_image_and_subset_manifoldInterior hX hU hf hinj).2 ⟨u₀, hu₀, ?_⟩
  exact (hfP ⟨u₀, hu₀⟩ h00.ge).trans
    (congrArg _ (piece_ext_coord (p := P ⟨u₀, hu₀⟩) (q := p) rfl hx₀))

/-- The part of a tetrahedron near a vertex on an edge, in the glued space. -/
def halfEdge (t : G.Tetrahedron) (a b : Fin 4) : Set G.GluedSpace :=
  Quot.mk G.PointRel ''
    {p | p.1.1 = t ∧ G.coord p b ≤ G.coord p a ∧ ∀ k, k ≠ a → k ≠ b → G.coord p k = 0}

/-- The truncated tetrahedra form a compact space. -/
theorem compactSpace_truncatedPieces : CompactSpace G.TruncatedPieces := by
  have : CompactSpace (Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4)) := by
    have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin 4))
    infer_instance
  have hc : IsClosed {p : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4) |
      ∀ v, G.IsIdealCorner p.1 v → (p.2 : Fin 4 → ℝ) v ≤ 2 / 3} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_sigma_iff.mpr fun t => ?_
    by_cases hv : G.IsIdealCorner t v
    · simpa [hv] using isClosed_le (f := fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) v)
        ((continuous_apply v).comp continuous_subtype_val) (continuous_const (y := (2 / 3 : ℝ)))
    · simp [hv]
  exact isCompact_iff_compactSpace.mp hc.isCompact

/-- Half edges are compact. -/
theorem isCompact_halfEdge (t : G.Tetrahedron) (a b : Fin 4) : IsCompact (G.halfEdge t a b) := by
  have := G.compactSpace_truncatedPieces
  refine IsCompact.image (IsClosed.isCompact ?_) continuous_quot_mk
  have : {p : G.TruncatedPieces | p.1.1 = t ∧ G.coord p b ≤ G.coord p a ∧
      ∀ k, k ≠ a → k ≠ b → G.coord p k = 0} =
      (fun p : G.TruncatedPieces => p.1) ⁻¹' (range (Sigma.mk t)) ∩
        ({p | G.coord p b ≤ G.coord p a} ∩
          ⋂ k : {k // k ≠ a ∧ k ≠ b}, {p | G.coord p k.1 = 0}) := by
    ext ⟨⟨s, y⟩, hp⟩
    simp only [mem_ofPred, mem_inter_iff, mem_preimage, mem_range, mem_iInter, Subtype.forall]
    constructor
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨⟨y, rfl⟩, h1, fun k hk => h2 k hk.1 hk.2⟩
    · rintro ⟨⟨z, hz⟩, h1, h2⟩
      exact ⟨(congrArg Sigma.fst hz).symm, h1, fun k ha hb => h2 k ⟨ha, hb⟩⟩
  rw [this]
  refine (isClosed_range_sigmaMk.preimage continuous_subtype_val).inter
    ((isClosed_le ((continuous_apply b).comp G.continuous_coord)
      ((continuous_apply a).comp G.continuous_coord)).inter (isClosed_iInter fun k => ?_))
  exact isClosed_eq ((continuous_apply k.1).comp G.continuous_coord) continuous_const

/-- The sum of the squares of the coordinates, on the glued space. -/
def squareSum : G.GluedSpace → ℝ :=
  Quot.lift (fun p => ∑ k, G.coord p k ^ 2) fun p q h => by
    obtain ⟨i, -, -, hpq⟩ := h
    exact (Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (hpq k).symm).trans
      (Equiv.sum_comp (G.vertexMap (p.1.1, i)) (fun k => G.coord q k ^ 2))

/-- The sum of squares is continuous. -/
theorem continuous_squareSum : Continuous G.squareSum :=
  continuous_quot_lift _ (continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp G.continuous_coord).pow 2)

/-- On half an edge the sum of squares is injective. -/
theorem injOn_squareSum (t : G.Tetrahedron) (a b : Fin 4) :
    InjOn G.squareSum (G.halfEdge t a b) := by
  rintro _ ⟨p, ⟨hpt, hpab, hp⟩, rfl⟩ _ ⟨q, ⟨hqt, hqab, hq⟩, rfl⟩ h
  refine congrArg _ (piece_ext_coord (hpt.trans hqt.symm) ?_)
  change ∑ k, G.coord p k ^ 2 = ∑ k, G.coord q k ^ 2 at h
  by_cases hab : b = a
  · subst hab
    have key : ∀ r : G.TruncatedPieces, (∀ k, k ≠ b → k ≠ b → G.coord r k = 0) →
        ∀ k, G.coord r k = if k = b then 1 else 0 := fun r hr k => by
      by_cases hk : k = b
      · rw [if_pos hk, hk, ← show ∑ k, G.coord r k = 1 from r.1.2.2.2,
          Finset.sum_eq_single b (fun j _ hj => hr j hj hj) (by simp)]
      · rw [if_neg hk, hr k hk hk]
    exact funext fun k => (key p hp k).trans (key q hq k).symm
  have two : ∀ (r : G.TruncatedPieces) (g : ℝ → ℝ), g 0 = 0 →
      (∀ k, k ≠ a → k ≠ b → G.coord r k = 0) →
      ∑ k, g (G.coord r k) = g (G.coord r a) + g (G.coord r b) := fun r g hg hr => by
    rw [← Finset.sum_pair (f := fun k => g (G.coord r k)) (Ne.symm hab)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hr k hk.1 hk.2, hg]
  rw [two p (· ^ 2) (by simp) hp, two q (· ^ 2) (by simp) hq] at h
  have hp1 : ∑ k, G.coord p k = 1 := p.1.2.2.2
  have hq1 : ∑ k, G.coord q k = 1 := q.1.2.2.2
  rw [two p (fun z => z) rfl hp] at hp1
  rw [two q (fun z => z) rfl hq] at hq1
  have ha : G.coord p a = G.coord q a := by
    nlinarith [sq_nonneg (G.coord p a - G.coord q a)]
  funext k
  by_cases hka : k = a
  · rw [hka, ha]
  by_cases hkb : k = b
  · rw [hkb]; linarith
  rw [hp k hka hkb, hq k hka hkb]

/-- Where the boundary leaves the truncation triangles it runs through half edges only. -/
theorem exists_mem_halfEdge (hX : IsTopologicalManifoldWithBoundary 3 G.GluedSpace)
    {y : G.GluedSpace} (hy : y ∈ manifoldBoundary 3 G.GluedSpace)
    (hy' : y ∉ G.truncationTriangles) :
    ∃ t a b, y ∈ G.halfEdge t a b := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  have hlt : ∀ k, G.IsIdealCorner p.1.1 k → G.coord p k < 2 / 3 := fun k hk =>
    lt_of_le_of_ne (p.2 k hk) fun h => hy' ⟨p, rfl, k, hk, h⟩
  have h2 : ∃ i j, i ≠ j ∧ G.coord p i = 0 ∧ G.coord p j = 0 := by
    by_contra hne
    push Not at hne
    by_cases h : ∃ i, G.coord p i = 0
    · obtain ⟨i, hi⟩ := h
      exact hy (G.mem_manifoldInterior_of_unique_zero hX p hi (fun k hk => hne i k hk.symm hi) hlt)
    · push Not at h
      exact hy (G.mem_manifoldInterior_of_forall_ne hX p h hlt)
  obtain ⟨i, j, hij, hi, hj⟩ := h2
  obtain ⟨a, b, -, hab⟩ : ∃ a b, a ≠ b ∧ ∀ k, k ≠ a → k ≠ b → k = i ∨ k = j :=
    (show ∀ i j : Fin 4, i ≠ j → ∃ a b, a ≠ b ∧ ∀ k, k ≠ a → k ≠ b → k = i ∨ k = j by decide)
      i j hij
  have hzero : ∀ k, k ≠ a → k ≠ b → G.coord p k = 0 := fun k ha hb => by
    rcases hab k ha hb with rfl | rfl <;> assumption
  rcases le_total (G.coord p b) (G.coord p a) with h | h
  · exact ⟨p.1.1, a, b, p, ⟨rfl, h, hzero⟩, rfl⟩
  · exact ⟨p.1.1, b, a, p, ⟨rfl, h, fun k hb ha => hzero k ha hb⟩, rfl⟩

/-- The boundary of a glued manifold consists of truncation triangles. -/
theorem manifoldBoundary_subset_truncationTriangles
    (hX : IsTopologicalManifoldWithBoundary 3 G.GluedSpace) :
    manifoldBoundary 3 G.GluedSpace ⊆ G.truncationTriangles := by
  have := hX.t2Space
  have hclosed : IsClosed G.truncationTriangles := by
    have := G.compactSpace_truncatedPieces
    have himg : G.truncationTriangles = Quot.mk G.PointRel ''
        ⋃ v, {p : G.TruncatedPieces | G.IsIdealCorner p.1.1 v ∧ G.coord p v = 2 / 3} := by
      ext y
      constructor
      · rintro ⟨p, hp, v, h⟩
        exact ⟨p, mem_iUnion.2 ⟨v, h⟩, hp⟩
      · rintro ⟨p, h, hp⟩
        obtain ⟨v, h⟩ := mem_iUnion.1 h
        exact ⟨p, hp, v, h⟩
    rw [himg]
    have : T2Space (Quot G.PointRel) := hX.t2Space
    refine (IsClosed.isCompact (isClosed_iUnion_of_finite fun v => ?_)).image
      continuous_quot_mk |>.isClosed
    refine IsClosed.inter ?_ (isClosed_eq ((continuous_apply v).comp G.continuous_coord)
      continuous_const)
    refine (isClosed_sigma_iff (s := {z : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4) |
      G.IsIdealCorner z.1 v})).2 (fun s => ?_) |>.preimage continuous_subtype_val
    by_cases hv : G.IsIdealCorner s v <;> simp [hv]
  intro y hy

  by_contra hy'
  obtain ⟨c, hc⟩ := hX.exists_chart y
  have hc0 : (c y).1 0 = 0 := mem_manifoldBoundary_halfSpace_iff.1
    ((OpenPartialHomeomorph.mem_manifoldBoundary_iff c hc).1 hy)
  -- the boundary near `y`, as a map of a plane
  let P : ℝ × ℝ → EuclideanHalfSpace 3 := fun z => ⟨WithLp.toLp 2 ![0, z.1, z.2], le_rfl⟩
  have hP : Continuous P := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k <;> simp <;> fun_prop
  let W : Set (ℝ × ℝ) := P ⁻¹' (c.target ∩ c.symm ⁻¹' G.truncationTrianglesᶜ)
  have hW : IsOpen W := (c.isOpen_inter_preimage_symm hclosed.isOpen_compl).preimage hP
  set z₀ : ℝ × ℝ := ((c y).1 1, (c y).1 2)
  have hPz : P z₀ = c y := Subtype.ext (by
    ext k; fin_cases k <;> simp [P, z₀, hc0])
  have hz₀ : z₀ ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [hPz]; exact c.map_source hc
    · show c.symm (P z₀) ∉ G.truncationTriangles
      rw [hPz, c.left_inv hc]
      exact hy'
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 hW z₀ hz₀
  set B := Metric.closedBall z₀ (δ / 2)
  have hBW : B ⊆ W := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hB
  let f : ℝ × ℝ → G.GluedSpace := fun z => c.symm (P z)
  have hfB : ContinuousOn f B :=
    c.continuousOn_symm.comp hP.continuousOn fun z hz => (hBW hz).1
  let C : Option (G.Tetrahedron × Fin 4 × Fin 4) → Set (ℝ × ℝ) := fun o => o.elim
    (closure Bᶜ) fun w => B ∩ f ⁻¹' G.halfEdge w.1 w.2.1 w.2.2
  have hC : ∀ o, IsClosed (C o) := by
    rintro (_ | w)
    · exact isClosed_closure
    · exact hfB.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
        (G.isCompact_halfEdge _ _ _).isClosed
  have hCu : ⋃ o, C o = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ B
    · obtain ⟨t, a, b, h⟩ := G.exists_mem_halfEdge hX (y := f z)
        ((OpenPartialHomeomorph.mem_manifoldBoundary_iff c (c.map_target (hBW hz).1)).2 (by
          rw [c.right_inv (hBW hz).1, mem_manifoldBoundary_halfSpace_iff]
          simp [P])) (hBW hz).2
      exact mem_iUnion.2 ⟨some (t, a, b), hz, h⟩
    · exact mem_iUnion.2 ⟨none, subset_closure hz⟩
  obtain ⟨z, hzB, hzI⟩ := (dense_iUnion_interior_of_closed hC hCu).exists_mem_open
    Metric.isOpen_ball ⟨z₀, Metric.mem_ball_self (half_pos hδ)⟩
  obtain ⟨o, ho⟩ := mem_iUnion.1 hzB
  cases o with
  | none =>
    have : z ∈ closure Bᶜ := interior_subset ho
    rw [closure_compl] at this
    exact this (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hzI)
  | some w =>
    set S := interior (C (some w))
    have hS : S ⊆ B ∩ f ⁻¹' G.halfEdge w.1 w.2.1 w.2.2 := interior_subset
    let L : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v => (v 0, v 1)
    let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v => WithLp.toLp 2 ![G.squareSum (f (L v)), 0]
    have hL : Continuous L := by fun_prop
    have hk : ContinuousOn k (L ⁻¹' S) := by
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
      fin_cases j
      · exact G.continuous_squareSum.comp_continuousOn
          (hfB.comp hL.continuousOn fun v hv => (hS hv).1)
      · simpa using continuousOn_const
    have hkinj : InjOn k (L ⁻¹' S) := fun v hv v' hv' h => by
      have h' : G.squareSum (f (L v)) = G.squareSum (f (L v')) := by
        simpa [k] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
      have h2 := c.symm.injOn (hBW (hS hv).1).1 (hBW (hS hv').1).1
        (G.injOn_squareSum _ _ _ (hS hv).2 (hS hv').2 h')
      ext j
      fin_cases j
      · simpa [P, L] using congrArg (fun z : EuclideanHalfSpace 3 => z.1 1) h2
      · simpa [P, L] using congrArg (fun z : EuclideanHalfSpace 3 => z.1 2) h2
    set v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z.1, z.2]
    have hv₀ : v₀ ∈ L ⁻¹' S := by simpa [L, v₀] using ho
    let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => k v₀ + s • EuclideanSpace.single 1 1
    have hψ : Continuous ψ := by fun_prop
    have h0 : ψ 0 = k v₀ := by simp [ψ]
    obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.1 (hψ.continuousAt.preimage_mem_nhds
      ((isOpen_image_of_continuousOn_injOn (isOpen_interior.preimage hL) hk hkinj).mem_nhds
        (h0.symm ▸ mem_image_of_mem k hv₀)))
    obtain ⟨v, -, hv⟩ := hεb (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith)
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hv
    simp [k, ψ] at this
    linarith

/-- In a 3-manifold obtained by gluing truncated tetrahedra, the truncation triangles make up the
boundary. -/
theorem image_truncationTriangles_eq_manifoldBoundary (e : G.GluedSpace ≃ₜ M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) :
    e '' G.truncationTriangles = manifoldBoundary 3 M := by
  have := hM.t2Space
  have := hM.secondCountable
  have hX : IsTopologicalManifoldWithBoundary 3 G.GluedSpace :=
    ⟨e.isEmbedding.t2Space, e.isEmbedding.secondCountableTopology, fun y => by
      obtain ⟨c, hc⟩ := hM.exists_chart (e y)
      exact ⟨e.toOpenPartialHomeomorph.trans c, by simpa using hc⟩⟩
  rw [G.truncationTriangles_subset_manifoldBoundary.antisymm
    (G.manifoldBoundary_subset_truncationTriangles hX), image_manifoldBoundary]

end Canon.TetrahedralGluing

end
