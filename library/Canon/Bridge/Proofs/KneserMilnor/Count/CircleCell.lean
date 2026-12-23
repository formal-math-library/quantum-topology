/-
Cells about the spheres which cross no edge of a mesh.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Lemmas.Jordan.Arc
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.PieceSides
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Traces
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh

/-!
# Cells about components of zeros off the edges

Let a function be transverse to a mesh.  A circle of its zeros inside a triangle which is the
rim of discs on both sides gives a component of the zeros in the two tetrahedra at the triangle,
and a component in a tetrahedron off its facets is a component of the zeros.  In both cases the
component is inside the injective image of an open convex set of space, which meets no edge.

* `KneserMilnor.exists_cell_of_trace_circle`.
* `KneserMilnor.exists_cell_of_inner_component`.
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

section Cell

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q r w w₀ w₁ : E}

/-- The affine map from space to the span of a tetrahedron. -/
private def tetMap (p q r w : E) (v : ℝ × ℝ × ℝ) : E :=
  p + v.1 • (q - p) + v.2.1 • (r - p) + v.2.2 • (w - p)

/-- The map that sends the upper half space by one tetrahedron and the lower by the other. -/
private def coneMap (p q r w₀ w₁ : E) (v : ℝ × ℝ × ℝ) : E :=
  p + v.1 • (q - p) + v.2.1 • (r - p) + max v.2.2 0 • (w₀ - p) + max (-v.2.2) 0 • (w₁ - p)

/-- The double cone over a triangle of the plane. -/
private def doubleCone : Set (ℝ × ℝ × ℝ) :=
  {v | 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ v.1 + v.2.1 + |v.2.2| ≤ 1}

private lemma convex_doubleCone : Convex ℝ doubleCone := by
  rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ u v hu hv huv
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  · exact add_nonneg (mul_nonneg hu x1) (mul_nonneg hv y1)
  · exact add_nonneg (mul_nonneg hu x2) (mul_nonneg hv y2)
  · have := abs_add_le (u * x.2.2) (v * y.2.2)
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] at this
    nlinarith

private lemma isCompact_doubleCone : IsCompact doubleCone := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).of_isClosed_subset ?_ fun v hv => ?_
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd).abs) continuous_const))
  · obtain ⟨h1, h2, h3⟩ := hv
    have := abs_nonneg v.2.2
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, abs_le.1 (by linarith)⟩

/-- The half `0 ≤ t` of the double cone covers the tetrahedron and goes into it. -/
private lemma tetMap_mem :
    (∀ v ∈ doubleCone, 0 ≤ v.2.2 → tetMap p q r w v ∈ convexHull ℝ ({p, q, r, w} : Set E)) ∧
      ∀ z ∈ convexHull ℝ ({p, q, r, w} : Set E),
        ∃ v ∈ doubleCone, 0 ≤ v.2.2 ∧ tetMap p q r w v = z := by
  refine ⟨fun v hv ht => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hv
    rw [abs_of_nonneg ht] at h3
    have h := (convex_convexHull ℝ ({p, q, r, w} : Set E)).sum_mem
      (t := Finset.univ) (w := ![1 - v.1 - v.2.1 - v.2.2, v.1, v.2.1, v.2.2]) (z := ![p, q, r, w])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    convert h using 1
    simp [Fin.sum_univ_four, tetMap]
    module
  · suffices h : convexHull ℝ ({p, q, r, w} : Set E) ⊆
        tetMap p q r w '' (doubleCone ∩ {v | 0 ≤ v.2.2}) by
      obtain ⟨v, ⟨hv, ht⟩, rfl⟩ := h hz
      exact ⟨v, hv, ht, rfl⟩
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl | rfl)
      · exact ⟨(0, 0, 0), by simp [doubleCone], by simp [tetMap]⟩
      · exact ⟨(1, 0, 0), by simp [doubleCone], by simp [tetMap]⟩
      · exact ⟨(0, 1, 0), by simp [doubleCone], by simp [tetMap]⟩
      · exact ⟨(0, 0, 1), by simp [doubleCone], by simp [tetMap]⟩
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩ u v hu hv huv
      refine ⟨u • x + v • y, ⟨convex_doubleCone hx hy hu hv huv,
        add_nonneg (mul_nonneg hu hx') (mul_nonneg hv hy')⟩, ?_⟩
      simp only [tetMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      obtain rfl : v = 1 - u := by linarith
      module

open scoped Classical in
/-- On independent vertices the affine map is injective. -/
private lemma tetMap_injective (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hw : w ∉ ({p, q, r} : Finset E))
    (hind : AffineIndependent ℝ ((↑) : ↥(insert w ({p, q, r} : Finset E)) → E)) :
    Function.Injective (tetMap p q r w) := by
  intro x y h
  set d := x - y
  have hd : d.1 • (q - p) + d.2.1 • (r - p) + d.2.2 • (w - p) = 0 := by
    simp only [tetMap] at h
    simp only [d, Prod.fst_sub, Prod.snd_sub]
    linear_combination (norm := module) h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hwp, hwq, hwr⟩ := hw
  let c : E → ℝ := fun z => if z = w then d.2.2 else if z = p then -(d.1 + d.2.1 + d.2.2)
    else if z = q then d.1 else d.2.1
  have hw' : w ∉ ({p, q, r} : Finset E) := by simp [hwp, hwq, hwr]
  have hp : p ∉ ({q, r} : Finset E) := by simp [hpq, hpr]
  have hq : q ∉ ({r} : Finset E) := by simp [hqr]
  have key := hind.eq_zero_of_sum_eq_zero_subtype (w := c)
    (by rw [Finset.sum_insert hw', Finset.sum_insert hp, Finset.sum_insert hq, Finset.sum_singleton]
        simp [c, Ne.symm hwp, Ne.symm hwq, Ne.symm hwr, hpq.symm, hpr.symm, hqr.symm]
        ring)
    (by rw [Finset.sum_insert hw', Finset.sum_insert hp, Finset.sum_insert hq, Finset.sum_singleton]
        simp only [c, if_true, if_neg (Ne.symm hwp), if_neg (Ne.symm hwq), if_neg (Ne.symm hwr),
          if_neg hpq.symm, if_neg hpr.symm, if_neg hqr.symm]
        linear_combination (norm := module) hd)
  have h3 : d.2.2 = 0 := by simpa [c] using key w (by simp)
  have h1 : d.1 = 0 := by simpa [c, Ne.symm hwq, hpq.symm] using key q (by simp)
  have h2 : d.2.1 = 0 := by
    simpa [c, Ne.symm hwr, hpr.symm, hqr.symm] using key r (by simp)
  exact sub_eq_zero.1 (Prod.ext h1 (Prod.ext h2 h3))

/-- Two tetrahedra with a common face and nothing more in common are the injective image of the
double cone. -/
private lemma coneMap_cell (h₀ : Function.Injective (tetMap p q r w₀))
    (h₁ : Function.Injective (tetMap p q r w₁))
    (hmeet : ∀ z ∈ convexHull ℝ ({p, q, r, w₀} : Set E),
      z ∈ convexHull ℝ ({p, q, r, w₁} : Set E) → z ∈ convexHull ℝ ({p, q, r} : Set E)) :
    Continuous (coneMap p q r w₀ w₁) ∧ InjOn (coneMap p q r w₀ w₁) doubleCone ∧
      coneMap p q r w₀ w₁ '' doubleCone =
        convexHull ℝ ({p, q, r, w₀} : Set E) ∪ convexHull ℝ ({p, q, r, w₁} : Set E) := by
  have hup : ∀ v : ℝ × ℝ × ℝ, 0 ≤ v.2.2 → coneMap p q r w₀ w₁ v = tetMap p q r w₀ v := fun v h => by
    simp [coneMap, tetMap, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  have hdn : ∀ v : ℝ × ℝ × ℝ, v.2.2 ≤ 0 →
      coneMap p q r w₀ w₁ v = tetMap p q r w₁ (v.1, v.2.1, -v.2.2) :=
    fun v h => by simp [coneMap, tetMap, max_eq_right h, max_eq_left (neg_nonneg.2 h)]
  have hflip : ∀ v ∈ doubleCone, (v.1, v.2.1, -v.2.2) ∈ doubleCone := fun v hv =>
    ⟨hv.1, hv.2.1, by simpa using hv.2.2⟩
  have hmem₀ : ∀ v ∈ doubleCone, 0 ≤ v.2.2 →
      coneMap p q r w₀ w₁ v ∈ convexHull ℝ ({p, q, r, w₀} : Set E) := fun v hv h =>
    hup v h ▸ tetMap_mem.1 _ hv h
  have hmem₁ : ∀ v ∈ doubleCone, v.2.2 ≤ 0 →
      coneMap p q r w₀ w₁ v ∈ convexHull ℝ ({p, q, r, w₁} : Set E) := fun v hv h =>
    hdn v h ▸ tetMap_mem.1 _ (hflip v hv) (neg_nonneg.2 h)
  have hflat : ∀ v v', v ∈ doubleCone → v' ∈ doubleCone → 0 ≤ v.2.2 → v'.2.2 ≤ 0 →
      coneMap p q r w₀ w₁ v = coneMap p q r w₀ w₁ v' → v = v' := by
    intro v v' hv hv' ht ht' he
    have hz := hmeet _ (hmem₀ v hv ht) (he ▸ hmem₁ v' hv' ht')
    rw [← image_triangleMap] at hz
    obtain ⟨u, -, hu⟩ := hz
    have e₀ : v = (u.1, u.2, 0) := h₀ ((hup v ht).symm.trans (hu.symm.trans (by
      simp [triangleMap, tetMap])))
    have e₁ : (v'.1, v'.2.1, -v'.2.2) = (u.1, u.2, 0) := h₁ ((hdn v' ht').symm.trans
      (he.symm.trans (hu.symm.trans (by simp [triangleMap, tetMap]))))
    simp only [Prod.mk.injEq, neg_eq_zero] at e₁
    exact e₀.trans (Prod.ext e₁.1.symm (Prod.ext e₁.2.1.symm e₁.2.2.symm))
  refine ⟨by unfold coneMap; fun_prop, fun a ha b hb hab => ?_, subset_antisymm ?_ ?_⟩
  · rcases le_total 0 a.2.2 with h | h <;> rcases le_total 0 b.2.2 with h' | h'
    · exact h₀ ((hup a h).symm.trans (hab.trans (hup b h')))
    · exact hflat a b ha hb h h' hab
    · exact (hflat b a hb ha h' h hab.symm).symm
    · have e := h₁ ((hdn a h).symm.trans (hab.trans (hdn b h')))
      simp only [Prod.mk.injEq, neg_inj] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  · rintro _ ⟨v, hv, rfl⟩
    rcases le_total 0 v.2.2 with h | h
    · exact Or.inl (hmem₀ v hv h)
    · exact Or.inr (hmem₁ v hv h)
  · rintro z (hz | hz) <;> obtain ⟨v, hv, h, rfl⟩ := tetMap_mem.2 z hz
    · exact ⟨v, hv, hup v h⟩
    · refine ⟨(v.1, v.2.1, -v.2.2), hflip v hv, ?_⟩
      rw [hdn _ (neg_nonpos.2 h)]
      simp

/-- The interior part of the double cone. -/
private def openCone : Set (ℝ × ℝ × ℝ) :=
  {v | 0 < v.1 ∧ 0 < v.2.1 ∧ v.1 + v.2.1 + |v.2.2| < 1}

private lemma openCone_subset : openCone ⊆ doubleCone := fun _ hv =>
  ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩

private lemma isOpen_openCone : IsOpen openCone :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd).abs) continuous_const))

private lemma convex_openCone : Convex ℝ openCone := by
  rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ u v hu hv huv
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  · rcases hu.eq_or_lt with rfl | hu'
    · rw [zero_add] at huv; subst huv; simpa
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' x1) (mul_nonneg hv y1.le)
  · rcases hu.eq_or_lt with rfl | hu'
    · rw [zero_add] at huv; subst huv; simpa
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' x2) (mul_nonneg hv y2.le)
  · have := abs_add_le (u * x.2.2) (v * y.2.2)
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] at this
    rcases hu.eq_or_lt with rfl | hu'
    · rw [zero_add] at huv; subst huv; simpa
    · have : u * (x.1 + x.2.1 + |x.2.2|) + v * (y.1 + y.2.1 + |y.2.2|) < u * 1 + v * 1 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left x3 hu')
          (mul_le_mul_of_nonneg_left y3.le hv)
      nlinarith

/-- A point of the double cone off the open cone is on a facet beside the triangle. -/
private lemma exists_facet_of_notMem_openCone (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hwp : w ≠ p) (hwq : w ≠ q) (hwr : w ≠ r) {v : ℝ × ℝ × ℝ} (hv : v ∈ doubleCone)
    (hvU : v ∉ openCone) : ∃ c ∈ ({p, q, r} : Set E),
      tetMap p q r w (v.1, v.2.1, |v.2.2|) ∈ convexHull ℝ ({p, q, r, w} \ {c}) := by
  obtain ⟨h1, h2, h3⟩ := hv
  have h4 := abs_nonneg v.2.2
  have comb : ∀ {a b c : E} {x y z : ℝ} {S : Set E}, a ∈ S → b ∈ S → c ∈ S → 0 ≤ x → 0 ≤ y →
      0 ≤ z → x + y + z = 1 → x • a + y • b + z • c ∈ convexHull ℝ S :=
    fun {a b c x y z S} ha hb hc hx hy hz hsum => by
      have h := (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (w := ![x, y, z])
        (z := ![a, b, c]) (fun i _ => by fin_cases i <;> simpa)
        (by simpa [Fin.sum_univ_three] using hsum)
        (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simpa))
      simpa [Fin.sum_univ_three] using h
  rcases h1.eq_or_lt with e1 | h1'
  · refine ⟨q, by simp, ?_⟩
    convert comb (S := {p, q, r, w} \ {q}) (a := p) (b := r) (c := w) (by simp [hpq])
      (by simp [hqr.symm]) (by simp [hwq]) (show (0 : ℝ) ≤ 1 - v.2.1 - |v.2.2| by linarith) h2 h4
      (by ring) using 1
    simp only [tetMap, ← e1]
    module
  rcases h2.eq_or_lt with e2 | h2'
  · refine ⟨r, by simp, ?_⟩
    convert comb (S := {p, q, r, w} \ {r}) (a := p) (b := q) (c := w) (by simp [hpr])
      (by simp [hqr]) (by simp [hwr]) (show (0 : ℝ) ≤ 1 - v.1 - |v.2.2| by linarith) h1 h4
      (by ring) using 1
    simp only [tetMap, ← e2]
    module
  have e3 : v.1 + v.2.1 + |v.2.2| = 1 := h3.eq_of_not_lt fun h => hvU ⟨h1', h2', h⟩
  refine ⟨p, by simp, ?_⟩
  convert comb (S := {p, q, r, w} \ {p}) (a := q) (b := r) (c := w) (by simp [hpq.symm])
    (by simp [hpr.symm]) (by simp [hwp]) h1 h2 h4 e3 using 1
  simp only [tetMap]
  linear_combination (norm := module) (-e3) • p

/-- The affine map sends a level of an affine height to a convex set. -/
private lemma convex_tetMap_image {a b c d : ℝ} :
    Convex ℝ (tetMap p q r w '' {u | a * u.1 + b * u.2.1 + c * u.2.2 = d}) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
  obtain rfl : v = 1 - u := by linarith
  refine ⟨u • x + (1 - u) • y, ?_, ?_⟩
  · simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    linear_combination u * hx + (1 - u) * hy
  · simp only [tetMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    module

/-- A point of the open cone is on no facet beside the triangle. -/
private lemma notMem_facet_of_mem_openCone (hinj : Function.Injective (tetMap p q r w))
    {v : ℝ × ℝ × ℝ} (hv : v ∈ openCone) {c : E} (hc : c ∈ ({p, q, r} : Set E)) :
    tetMap p q r w (v.1, v.2.1, |v.2.2|) ∉ convexHull ℝ ({p, q, r, w} \ {c}) := by
  obtain ⟨h1, h2, h3⟩ := hv
  have key : ∀ a b c' d : ℝ, (∀ z ∈ ({p, q, r, w} : Set E) \ {c},
      z ∈ tetMap p q r w '' {u | a * u.1 + b * u.2.1 + c' * u.2.2 = d}) →
      tetMap p q r w (v.1, v.2.1, |v.2.2|) ∈ convexHull ℝ ({p, q, r, w} \ {c}) →
      a * v.1 + b * v.2.1 + c' * |v.2.2| = d := fun a b c' d hS hmem => by
    obtain ⟨u, hu, he⟩ := convexHull_min hS convex_tetMap_image hmem
    obtain rfl := hinj he
    exact hu
  have e0 : tetMap p q r w (0, 0, 0) = p := by simp [tetMap]
  have eq' : tetMap p q r w (1, 0, 0) = q := by simp [tetMap]
  have er : tetMap p q r w (0, 1, 0) = r := by simp [tetMap]
  have ew : tetMap p q r w (0, 0, 1) = w := by simp [tetMap]
  intro hmem
  rcases hc with rfl | rfl | rfl
  · have := key 1 1 1 1 (fun z ⟨hz, hzc⟩ => by
      rcases hz with rfl | rfl | rfl | rfl
      exacts [absurd rfl hzc, ⟨_, by simp, eq'⟩, ⟨_, by simp, er⟩, ⟨_, by simp, ew⟩]) hmem
    linarith
  · have := key 1 0 0 0 (fun z ⟨hz, hzc⟩ => by
      rcases hz with rfl | rfl | rfl | rfl
      exacts [⟨_, by simp, e0⟩, absurd rfl hzc, ⟨_, by simp, er⟩, ⟨_, by simp, ew⟩]) hmem
    linarith
  · have := key 0 1 0 0 (fun z ⟨hz, hzc⟩ => by
      rcases hz with rfl | rfl | rfl | rfl
      exacts [⟨_, by simp, e0⟩, ⟨_, by simp, eq'⟩, absurd rfl hzc, ⟨_, by simp, ew⟩]) hmem
    linarith

end Cell

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {φ : E → N}

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ N] in
/-- Near a point of the space whose image is inside the mesh the faces through it cover. -/
private lemma eventually_mem_faces (hK : IsMesh K φ) {y : E} (hy : y ∈ K.space)
    (hyi : φ y ∈ interior (φ '' K.space)) :
    ∀ᶠ z in 𝓝 (φ y), ∃ t ∈ K.faces, y ∈ convexHull ℝ (t : Set E) ∧
      z ∈ φ '' convexHull ℝ (t : Set E) :=
  IsMeshed.eventually_mem_faces (h := fun _ _ => -1) (n := 0)
    ⟨hK, fun x hx => absurd hx (by simp), by simp⟩ hy hyi

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ N] in
/-- What holds near a point of the space holds at the preimages of the points near its image. -/
private lemma eventually_preimage (hK : IsMesh K φ) {y : E} (hy : y ∈ K.space) {P : E → Prop}
    (hP : ∀ᶠ z in 𝓝 y, P z) : ∀ᶠ u in 𝓝 (φ y), ∀ z ∈ K.space, φ z = u → P z := by
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.eventually_nhds_iff.1 hP
  have hc : IsCompact (φ '' (K.space \ U)) :=
    (hK.isSmoothComplex.isCompact_space.diff hUo).image_of_continuousOn
      (hK.isSmoothComplex.continuousOn.mono sdiff_subset)
  have hy' : φ y ∉ φ '' (K.space \ U) := fun ⟨z, hz, e⟩ => hz.2 (hK.injOn hz.1 hy e ▸ hyU)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hy'] with u hu z hz e
  exact by_contra fun h' => hu ⟨z, ⟨hz, fun hzU => h' (hU z hzU)⟩, e⟩

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ N] in
/-- The image of one tetrahedron is no neighbourhood of the image of a point inside a triangle of
it. -/
private lemma not_isNeighbourhood_tetrahedron (hK : IsMesh K φ) {s T : Finset E}
    (hs : s ∈ K.faces) (h3 : s.card = 3) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hoff : ∀ p ∈ s, x ∉ convexHull ℝ ((s : Set E) \ {p})) (hT : T ∈ K.faces) (h4 : T.card = 4)
    (hsT : s ⊆ T) : ¬ φ '' convexHull ℝ (T : Set E) ∈ 𝓝 (φ x) := fun hnhds => by
  classical
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1
    (show (T \ s).card = 1 by rw [Finset.card_sdiff_of_subset hsT, h4, h3])
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 h3
  obtain ⟨hwT, hws⟩ := Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self w : w ∈ T \ {p, q, r})
  have hins : insert w ({p, q, r} : Finset E) = T := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hwT hsT) (by rw [Finset.card_insert_of_notMem hws, h3, h4])
  have hcoe : (T : Set E) = {p, q, r, w} := by
    rw [← hins]
    simp only [Finset.coe_insert, Finset.coe_singleton]
    ext u
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have hinj := tetMap_injective hpq hpr hqr hws (hins.symm ▸ K.indep hT)
  set V := doubleCone ∩ {v : ℝ × ℝ × ℝ | 0 ≤ v.2.2}
  have hVc : IsCompact V := isCompact_doubleCone.inter_right
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
  have hmaps : MapsTo (tetMap p q r w) V K.space := fun v hv =>
    K.convexHull_subset_space hT (hcoe ▸ tetMap_mem.1 v hv.1 hv.2)
  set F := φ ∘ tetMap p q r w
  have hFc : ContinuousOn F V := hK.isSmoothComplex.continuousOn.comp
    (by unfold tetMap; fun_prop : Continuous (tetMap p q r w)).continuousOn hmaps
  have hFi : InjOn F V := hK.injOn.comp hinj.injOn hmaps
  have hFV : F '' V ∈ 𝓝 (φ x) := by
    refine mem_of_superset hnhds ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, h0, rfl⟩ := tetMap_mem.2 z (hcoe ▸ hz)
    exact ⟨v, ⟨hv, h0⟩, rfl⟩
  obtain ⟨a, ha, hax⟩ : x ∈ triangleMap p q r '' stdCorner := by
    rw [image_triangleMap]
    simpa using hx
  have haV : ((a.1, a.2, 0) : ℝ × ℝ × ℝ) ∈ V :=
    ⟨⟨ha.1, ha.2.1, by simpa using ha.2.2⟩, le_refl (0 : ℝ)⟩
  have haF : F (a.1, a.2, 0) = φ x := by simp [F, tetMap, ← hax, triangleMap]
  -- the inverse, read in a chart, would be an open map into the half space
  have hG := Jordan.continuousOn_invFunOn hVc hFc hFi
  have hrank : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  set L : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq hrank
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) (φ x)
  set O := c.target ∩ c.symm ⁻¹' interior (F '' V)
  have hO : IsOpen O := c.isOpen_inter_preimage_symm isOpen_interior
  have hsub : ∀ y ∈ O, c.symm y ∈ F '' V := fun y hy => interior_subset hy.2
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y => L (Function.invFunOn F V (c.symm y))
  have hGO : IsOpen (G '' O) := isOpen_image_of_continuousOn_injOn hO
    (L.continuous.comp_continuousOn (hG.comp (c.continuousOn_symm.mono inter_subset_left)
      hsub))
    fun y hy z hz hyz => c.symm.injOn hy.1 hz.1 (by
      rw [← Function.invFunOn_eq (hsub y hy),
        ← Function.invFunOn_eq (hsub z hz),
        L.injective hyz])
  have hLV : L.symm '' (G '' O) ⊆ {v | 0 ≤ v.2.2} := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [L.symm_apply_apply]
    exact (Function.invFunOn_mem (hsub y hy)).2
  have hmem : ((a.1, a.2, 0) : ℝ × ℝ × ℝ) ∈ L.symm '' (G '' O) := by
    refine ⟨_, ⟨c (φ x), ⟨c.map_source (mem_chart_source _ _), ?_⟩, rfl⟩, ?_⟩
    · rw [mem_preimage, c.left_inv (mem_chart_source _ _)]
      exact mem_interior_iff_mem_nhds.2 hFV
    · simp only [G, c.left_inv (mem_chart_source _ _), L.symm_apply_apply]
      rw [← haF]
      exact hFi.leftInvOn_invFunOn haV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (L.symm.isOpenMap _ hGO) _ hmem
  have := hLV (hball (show ((a.1, a.2, -(ε / 2)) : ℝ × ℝ × ℝ) ∈ ball (a.1, a.2, 0) ε by
    simp [Prod.dist_eq, abs_of_pos hε, hε]))
  simp only [mem_ofPred_eq] at this
  linarith

/-- A trace circle off the sides of a triangle is the rim of two discs: when the pieces on both
sides of the triangle are discs, the component of the zeros through the circle is inside a cell,
the two tetrahedra at the triangle, and meets no edge. -/
theorem exists_cell_of_trace_circle (hK : IsMesh K φ) {k : N → ℝ}
    (hd : IsSmoothNear K (k ∘ φ)) (hf : IsTransverseTo K (k ∘ φ))
    (hzero : {u | k u = 0} ⊆ interior (φ '' K.space)) {s : Finset E} (hs : s ∈ K.faces)
    (h3 : s.card = 3) {x : E} (hx : x ∈ {z | k (φ z) = 0} ∩ convexHull ℝ (s : Set E))
    (hoff : ∀ y ∈ connectedComponentIn ({z | k (φ z) = 0} ∩ convexHull ℝ (s : Set E)) x,
      ∀ p ∈ s, y ∉ convexHull ℝ ((s : Set E) \ {p}))
    (hD : ∀ T ∈ K.faces, T.card = 4 → s ⊆ T → ∃ e : closedBall (0 : ℂ) 1 ≃ₜ
        connectedComponentIn ({z | k (φ z) = 0} ∩ convexHull ℝ (T : Set E)) x,
      ∀ z, (∃ v ∈ T, (e z).1 ∈ convexHull ℝ ((T : Set E) \ {v})) ↔ ‖z.1‖ = 1) :
    ∃ (V U : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → N), IsCompact V ∧ Convex ℝ V ∧ IsOpen U ∧
      Convex ℝ U ∧ U ⊆ V ∧ ContinuousOn F V ∧ InjOn F V ∧ MapsTo F V (φ '' K.space) ∧
      connectedComponentIn {u | k u = 0} (φ x) ⊆ F '' U ∧
      ∀ v ∈ U, ∀ t ∈ K.faces, t.card ≤ 2 → F v ∉ φ '' convexHull ℝ (t : Set E) := by
  classical
  have hcont := hK.isSmoothComplex.continuousOn
  set Z : Set E := {z | k (φ z) = 0}
  set C := connectedComponentIn (Z ∩ convexHull ℝ (s : Set E)) x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCs : C ⊆ Z ∩ convexHull ℝ (s : Set E) := connectedComponentIn_subset _ _
  obtain ⟨⟨ψ⟩, -⟩ : Nonempty (C ≃ₜ Circle) ∧ _ :=
    (hf.component hd hs h3 hx).resolve_left fun ⟨e, he⟩ => by
      obtain ⟨p, hp, hp'⟩ := (he ⟨0, left_mem_Icc.2 zero_le_one⟩).2 (Or.inl rfl)
      exact hoff _ (e _).2 p hp (by simpa only [Finset.coe_erase] using hp')
  set 𝒯 : Set (Finset E) := {T | T ∈ K.faces ∧ s ⊆ T ∧ T.card = 4}
  have hspace : ∀ T ∈ 𝒯, convexHull ℝ (T : Set E) ⊆ K.space := fun T hT =>
    K.convexHull_subset_space hT.1
  -- the faces through the points of the circle
  have hface : ∀ y ∈ C, ∀ t ∈ K.faces, y ∈ convexHull ℝ (t : Set E) → t = s ∨ t ∈ 𝒯 := by
    intro y hy t ht hyt
    have hst : s ⊆ t := fun p hp => by_contra fun hpt => hoff y hy p hp (convexHull_mono
      (show (s : Set E) ∩ t ⊆ (s : Set E) \ {p} from
        fun v hv => ⟨hv.1, by rintro rfl; exact hpt hv.2⟩)
      (K.inter_subset_convexHull hs ht ⟨(hCs hy).2, hyt⟩))
    rcases (show t.card ≤ 3 ∨ t.card = 4 by
      have := hK.isSmoothComplex.card_le_four ht; omega) with h | h
    · exact Or.inl (Finset.eq_of_subset_of_card_le hst (h.trans h3.ge)).symm
    · exact Or.inr ⟨ht, hst, h⟩
  -- there is a tetrahedron on the triangle
  obtain ⟨T₀, hT₀⟩ : 𝒯.Nonempty := by
    obtain ⟨t, ht, ht4, z, hz, e⟩ := hK.isSmoothComplex.exists_mem_tetrahedron
      (hzero hx.1)
    rw [hK.injOn (K.convexHull_subset_space ht hz)
      (K.convexHull_subset_space hs hx.2) e] at hz
    exact ⟨t, (hface x hxC t ht hz).resolve_left fun e => by subst e; omega⟩
  -- the pieces over the circle
  set D : Finset E → Set E := fun T => connectedComponentIn (Z ∩ convexHull ℝ (T : Set E)) x
  have hCD : ∀ T ∈ 𝒯, C ⊆ D T := fun T hT => connectedComponentIn_mono x
    (inter_subset_inter_right _ (convexHull_mono (Finset.coe_subset.2 hT.2.1)))
  have hDT : ∀ T, D T ⊆ Z ∩ convexHull ℝ (T : Set E) := fun T => connectedComponentIn_subset _ _
  have hside : ∀ T ∈ 𝒯, ∃ w ∈ T, T.erase w = s := by
    intro T hT
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1
      (show (T \ s).card = 1 by rw [Finset.card_sdiff_of_subset hT.2.1, hT.2.2, h3])
    have hwT : w ∈ T \ s := hw ▸ Finset.mem_singleton_self w
    refine ⟨w, (Finset.mem_sdiff.1 hwT).1, (Finset.eq_of_subset_of_card_le (fun v hv =>
      Finset.mem_erase.2 ⟨by rintro rfl; exact (Finset.mem_sdiff.1 hwT).2 hv, hT.2.1 hv⟩) ?_).symm⟩
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.1 hwT).1, hT.2.2, h3]
  have hinner : ∀ T ∈ 𝒯, ∀ z ∈ D T, z ∉ C →
      ∀ v ∈ T, z ∉ convexHull ℝ ((T : Set E) \ {v}) := by
    intro T hT z hz hzC v hv hzv
    obtain ⟨e, he⟩ := hD T hT.1 hT.2.2 hT.2.1
    let ι : C → D T := fun c => ⟨c, hCD T hT c.2⟩
    have hnorm : ∀ c : C, ‖(e.symm (ι c)).1‖ = 1 := fun c => by
      obtain ⟨w, hw, hws⟩ := hside T hT
      refine (he _).1 ⟨w, hw, ?_⟩
      rw [e.apply_symm_apply, ← Finset.coe_erase, hws]
      exact (hCs c.2).2
    let χ : Circle → Circle := fun u =>
      ⟨(e.symm (ι (ψ.symm u))).1, mem_sphere_zero_iff_norm.2 (hnorm _)⟩
    have hχ : Continuous χ := Continuous.subtype_mk (continuous_subtype_val.comp
      (e.symm.continuous.comp ((continuous_subtype_val.comp ψ.symm.continuous).subtype_mk _))) _
    have hinj : Function.Injective χ := fun u u' huu => ψ.symm.injective (Subtype.ext
      (show (ι (ψ.symm u) : D T).1 = (ι (ψ.symm u')).1 from congrArg Subtype.val
        (e.symm.injective (Subtype.ext (congrArg Subtype.val huu :)))))
    have hzn : ‖(e.symm ⟨z, hz⟩).1‖ = 1 :=
      (he _).1 ⟨v, hv, by rw [e.apply_symm_apply]; exact hzv⟩
    obtain ⟨u, hu⟩ := surjective_of_injective_circle hχ hinj
      ⟨_, mem_sphere_zero_iff_norm.2 hzn⟩
    have h2 : ι (ψ.symm u) = ⟨z, hz⟩ := e.symm.injective (Subtype.ext (congrArg Subtype.val hu :))
    have h' : (ψ.symm u).1 = z := congrArg Subtype.val h2
    exact hzC (h' ▸ (ψ.symm u).2)
  have h𝒯 : 𝒯.Finite := hK.finite.subset fun T hT => hT.1
  set S : Set E := ⋃ T ∈ 𝒯, D T
  have hScl : IsClosed (φ '' S) := by
    have hSK : S ⊆ K.space :=
      iUnion₂_subset fun T hT => ((hDT T).trans inter_subset_right).trans (hspace T hT)
    refine (IsCompact.image_of_continuousOn (h𝒯.isCompact_biUnion fun T hT => ?_)
      (hcont.mono hSK)).isClosed
    obtain ⟨e, -⟩ := hD T hT.1 hT.2.2 hT.2.1
    exact isCompact_iff_compactSpace.2 e.compactSpace
  have hopen : ∀ y ∈ S, ∀ᶠ u in 𝓝 (φ y), k u = 0 → u ∈ φ '' S := by
    intro y hy
    obtain ⟨T, hT, hyT⟩ := mem_iUnion₂.1 hy
    have hyK := hspace T hT (hDT T hyT).2
    have hev : ∀ᶠ z in 𝓝 y, ∀ T' ∈ 𝒯, y ∈ D T' → z ∈ Z ∩ convexHull ℝ (T' : Set E) → z ∈ D T' := by
      refine (eventually_all_finite h𝒯).2 fun T' hT' => ?_
      by_cases hyT' : y ∈ D T'
      · refine (hf.eventually_mem_connectedComponentIn hd hT'.1 (hDT T' hyT')).mono
          fun z hz _ hz' => ?_
        show z ∈ connectedComponentIn _ x
        rw [connectedComponentIn_eq hyT']
        exact hz hz'
      · exact Eventually.of_forall fun z hy' => absurd hy' hyT'
    filter_upwards [eventually_mem_faces hK hyK
      (hzero (hDT T hyT).1),
      eventually_preimage hK hyK hev] with u ⟨t, ht, hyt, z, hzt, hzu⟩ hu h0
    subst hzu
    obtain ⟨T', hT', hyT', hzT'⟩ : ∃ T' ∈ 𝒯, y ∈ D T' ∧ z ∈ convexHull ℝ (T' : Set E) := by
      by_cases hyC : y ∈ C
      · rcases hface y hyC t ht hyt with rfl | ht'
        · exact ⟨T₀, hT₀, hCD T₀ hT₀ hyC, convexHull_mono (Finset.coe_subset.2 hT₀.2.1) hzt⟩
        · exact ⟨t, ht', hCD t ht' hyC, hzt⟩
      · have hTt : T ⊆ t := fun v hv => by_contra fun hvt => hinner T hT y hyT hyC v hv
          (convexHull_mono (show (T : Set E) ∩ t ⊆ (T : Set E) \ {v} from
              fun a ha => ⟨ha.1, by rintro rfl; exact hvt ha.2⟩)
            (K.inter_subset_convexHull hT.1 ht ⟨(hDT T hyT).2, hyt⟩))
        obtain rfl := Finset.eq_of_subset_of_card_le hTt
          ((hK.isSmoothComplex.card_le_four ht).trans hT.2.2.ge)
        exact ⟨T, hT, hyT, hzt⟩
    exact mem_image_of_mem φ (mem_iUnion₂.2 ⟨T', hT',
      hu z (K.convexHull_subset_space ht hzt) rfl T' hT' hyT' ⟨h0, hzT'⟩⟩)
  have hxS : φ x ∈ φ '' S := mem_image_of_mem φ (mem_iUnion₂.2 ⟨T₀, hT₀, hCD T₀ hT₀ hxC⟩)
  have hcomp : connectedComponentIn {u | k u = 0} (φ x) ⊆ φ '' S := by
    intro y hy
    by_contra hyS
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn
      (interior {u | k u = 0 → u ∈ φ '' S}) (φ '' S)ᶜ isOpen_interior hScl.isOpen_compl
      (fun z hz => by
        by_cases hzS : z ∈ φ '' S
        · obtain ⟨a, ha, rfl⟩ := hzS
          exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen a ha))
        · exact Or.inr hzS)
      ⟨φ x, mem_connectedComponentIn hx.1, mem_interior_iff_mem_nhds.2
        (hopen x (mem_iUnion₂.2 ⟨T₀, hT₀, hCD T₀ hT₀ hxC⟩))⟩ ⟨y, hy, hyS⟩
    exact hz2 ((interior_subset hz1 :) (connectedComponentIn_subset _ (φ x) hz))
  -- one tetrahedron alone is no neighbourhood of the point of the triangle
  have hmore : ∃ T ∈ 𝒯, T ≠ T₀ := by
    by_contra! hone
    exact not_isNeighbourhood_tetrahedron hK hs h3 hx.2 (hoff x hxC) hT₀.1 hT₀.2.2 hT₀.2.1
      ((eventually_mem_faces hK (K.convexHull_subset_space hs hx.2) (hzero hx.1)).mono
        fun u ⟨t, ht, hxt, hu⟩ => by
          rcases hface x hxC t ht hxt with rfl | ht'
          · exact image_mono (convexHull_mono (Finset.coe_subset.2 hT₀.2.1)) hu
          · exact hone t ht' ▸ hu)
  obtain ⟨T₁, hT₁, hne⟩ := hmore
  choose! w hw hws using hside
  have hmeet : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' →
      convexHull ℝ (T : Set E) ∩ convexHull ℝ T' ⊆ convexHull ℝ (s : Set E) := by
    intro T hT T' hT' hne z hz
    refine convexHull_mono (fun v hv => ?_) (K.inter_subset_convexHull hT.1 hT'.1 hz)
    by_contra hvs
    refine hne (Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [hT.2.2, hT'.2.2]))
    by_cases huw : u = w T
    · obtain rfl : v = w T := by_contra fun hvw =>
        hvs (hws T hT ▸ Finset.mem_erase.2 ⟨hvw, hv.1⟩ : v ∈ s)
      exact huw ▸ hv.2
    · exact hT'.2.1 (hws T hT ▸ Finset.mem_erase.2 ⟨huw, hu⟩)
  obtain ⟨p, q, r, hpq, hpr, hqr, hs'⟩ := Finset.card_eq_three.1 h3
  have hT4 : ∀ T ∈ 𝒯, (T : Set E) = {p, q, r, w T} := by
    intro T hT
    conv_lhs => rw [← Finset.insert_erase (hw T hT), hws T hT, hs']
    simp only [Finset.coe_insert, Finset.coe_singleton]
    ext v
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have hins : ∀ T ∈ 𝒯, insert (w T) ({p, q, r} : Finset E) = T := fun T hT => by
    rw [← hs', ← hws T hT]
    exact Finset.insert_erase (hw T hT)
  have hinj : ∀ T ∈ 𝒯, Function.Injective (tetMap p q r (w T)) := fun T hT =>
    tetMap_injective hpq hpr hqr
      (by rw [← hs', ← hws T hT]; exact Finset.notMem_erase _ _)
      ((hins T hT).symm ▸ K.indep hT.1)
  have hscoe : (s : Set E) = {p, q, r} := by simp [hs']
  obtain ⟨hec, hei, heB⟩ := coneMap_cell (hinj T₀ hT₀) (hinj T₁ hT₁) fun z h₀ h₁ => by
    rw [← hT4 T₀ hT₀] at h₀
    rw [← hT4 T₁ hT₁] at h₁
    exact hscoe ▸ hmeet T₀ hT₀ T₁ hT₁ hne.symm ⟨h₀, h₁⟩
  rw [← hT4 T₀ hT₀, ← hT4 T₁ hT₁] at heB
  set e := coneMap p q r (w T₀) (w T₁)
  have hemaps : MapsTo e doubleCone K.space := fun v hv =>
    union_subset (hspace T₀ hT₀) (hspace T₁ hT₁) (heB.subset (mem_image_of_mem e hv))
  have hFc : ContinuousOn (φ ∘ e) doubleCone := hcont.comp hec.continuousOn hemaps
  have hFi : InjOn (φ ∘ e) doubleCone := hK.injOn.comp hei hemaps
  -- about the point of the triangle the two tetrahedra fill the manifold
  have htwo : ∀ T ∈ 𝒯, T = T₀ ∨ T = T₁ := by
    intro T hT
    by_contra! h'
    obtain ⟨u, hu, hux⟩ : x ∈ triangleMap p q r '' stdCorner := by
      rw [image_triangleMap, ← hscoe]
      exact hx.2
    have htri := triangleMap_injective hpq hpr hqr (hs' ▸ K.indep hs)
    have hnot : ∀ c ∈ s, ∀ a b, a ∈ s → b ∈ s → a ≠ c → b ≠ c → x ∉ segment ℝ a b :=
      fun c hc' a b ha hb hac hbc hxab => hoff x hxC c hc'
        (segment_subset_convexHull (show a ∈ (s : Set E) \ {c} from ⟨ha, hac⟩)
          (show b ∈ (s : Set E) \ {c} from ⟨hb, hbc⟩) hxab)
    have hu1 : 0 < u.1 := hu.1.lt_of_ne fun e' => hnot q (by simp [hs']) p r (by simp [hs'])
      (by simp [hs']) hpq hqr.symm (hux ▸ (triangleMap_mem_side_fst htri hu).2 e'.symm)
    have hu2 : 0 < u.2 := hu.2.1.lt_of_ne fun e' => hnot r (by simp [hs']) p q (by simp [hs'])
      (by simp [hs']) hpr hqr (hux ▸ (triangleMap_mem_side_snd htri hu).2 e'.symm)
    have hu3 : u.1 + u.2 < 1 := hu.2.2.lt_of_ne fun e' => hnot p (by simp [hs']) q r
      (by simp [hs']) (by simp [hs']) hpq.symm hpr.symm
      (hux ▸ (triangleMap_mem_side_sum htri hu).2 e')
    set U : Set (ℝ × ℝ × ℝ) := {v | 0 < v.1 ∧ 0 < v.2.1 ∧ v.1 + v.2.1 + |v.2.2| < 1}
    have hUd : U ⊆ doubleCone := fun v hv => ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩
    have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd).abs) continuous_const))
    have hmem : ((u.1, u.2, 0) : ℝ × ℝ × ℝ) ∈ U := ⟨hu1, hu2, by simpa using hu3⟩
    have hex : e (u.1, u.2, 0) = x := by simp [e, coneMap, ← hux, triangleMap]
    have hnhd : φ ∘ e '' U ∈ 𝓝 (φ x) :=
      (isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp) hU (hFc.mono hUd)
        (hFi.mono hUd)).mem_nhds ⟨_, hmem, by rw [Function.comp_apply, hex]⟩
    -- points of the third tetrahedron off the triangle come near the point
    let l : ℝ → E := fun ε => tetMap p q r (w T) ((1 - ε) * u.1, (1 - ε) * u.2, ε)
    have hlT : ∀ ε ∈ Icc (0 : ℝ) 1, l ε ∈ convexHull ℝ (T : Set E) := fun ε hε => by
      rw [hT4 T hT]
      exact tetMap_mem.1 _ ⟨mul_nonneg (sub_nonneg.2 hε.2) hu.1,
        mul_nonneg (sub_nonneg.2 hε.2) hu.2.1, by
          rw [abs_of_nonneg hε.1]
          nlinarith [hu.2.2, hε.1, hε.2]⟩ hε.1
    have hl : ContinuousWithinAt (φ ∘ l) (Icc 0 1) 0 :=
      (hcont.comp (by simp only [l, tetMap]; fun_prop : Continuous l).continuousOn
        fun ε hε => hspace T hT (hlT ε hε)).continuousWithinAt (left_mem_Icc.2 zero_le_one)
    have hl0 : l 0 = x := by simp [l, tetMap, ← hux, triangleMap]
    rw [← hl0] at hnhd
    have hev := (hl.eventually hnhd).filter_mono
      (nhdsWithin_mono _ (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1))
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hev
    obtain ⟨ε, ⟨v, hv, hve⟩, hε0, hε1⟩ := (hev.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, hε1⟩
    have hle : l ε ∈ convexHull ℝ (T₀ : Set E) ∪ convexHull ℝ (T₁ : Set E) := by
      rw [← heB]
      exact ⟨v, hUd hv, hK.injOn (hemaps (hUd hv)) (hspace T hT (hlT ε hεI)) hve⟩
    have hls : l ε ∈ convexHull ℝ (s : Set E) := hle.elim
      (fun h0 => hmeet T hT T₀ hT₀ h'.1 ⟨hlT ε hεI, h0⟩)
      fun h1 => hmeet T hT T₁ hT₁ h'.2 ⟨hlT ε hεI, h1⟩
    rw [hscoe, ← image_triangleMap] at hls
    obtain ⟨c, -, hc'⟩ := hls
    have := hinj T hT (show tetMap p q r (w T) (c.1, c.2, 0) = l ε by
      rw [← hc']; simp [triangleMap, tetMap])
    exact hε0.ne' (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) this).symm
  have htet : ∀ T ∈ 𝒯, ∀ v ∈ doubleCone, 0 ≤ v.2.2 →
      tetMap p q r (w T) v ∈ convexHull ℝ (T : Set E) := fun T hT v hv h0 =>
    (hT4 T hT).symm ▸ tetMap_mem.1 v hv h0
  -- a point of the cone off the open cone is on a facet beside the triangle, and conversely
  have hcoord : ∀ T ∈ 𝒯, ∀ v ∈ doubleCone, e v ∈ convexHull ℝ (T : Set E) →
      e v = tetMap p q r (w T) (v.1, v.2.1, |v.2.2|) := by
    intro T hT v hv hvT
    obtain ⟨v', hv', h0', he'⟩ := tetMap_mem.2 (e v) (hT4 T hT ▸ hvT)
    rcases htwo T hT with hT' | hT' <;> rw [hT'] at he' ⊢
    · have hv'' : e v' = tetMap p q r (w T₀) v' := by
        simp [e, coneMap, tetMap, max_eq_left h0', max_eq_right (neg_nonpos.2 h0')]
      obtain rfl : v' = v := hei hv' hv (hv''.trans he')
      rw [abs_of_nonneg h0', ← he']
    · have hw' : (v'.1, v'.2.1, -v'.2.2) ∈ doubleCone :=
        ⟨hv'.1, hv'.2.1, by simpa using hv'.2.2⟩
      have hv'' : e (v'.1, v'.2.1, -v'.2.2) = tetMap p q r (w T₁) v' := by
        simp [e, coneMap, tetMap, max_eq_right (neg_nonpos.2 h0'), max_eq_left h0']
      obtain rfl : (v'.1, v'.2.1, -v'.2.2) = v := hei hw' hv (hv''.trans he')
      simp [abs_of_nonneg h0', ← he']
  have hfacet : ∀ v ∈ doubleCone, v ∉ openCone → ∀ T ∈ 𝒯, e v ∈ convexHull ℝ (T : Set E) →
      ∃ c ∈ s, e v ∈ convexHull ℝ (↑(T.erase c) : Set E) := by
    intro v hv hvU T hT hvT
    have hwT : w T ∉ ({p, q, r} : Finset E) := by
      rw [← hs', ← hws T hT]; exact Finset.notMem_erase _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwT
    obtain ⟨c, hc, hcv⟩ :=
      exists_facet_of_notMem_openCone (w := w T) hpq hpr hqr hwT.1 hwT.2.1 hwT.2.2 hv hvU
    refine ⟨c, by rw [← Finset.mem_coe, hscoe]; exact hc, ?_⟩
    rw [hcoord T hT v hv hvT, Finset.coe_erase, hT4 T hT]
    exact hcv
  have hopenfacet : ∀ v ∈ openCone, ∀ T ∈ 𝒯, ∀ c ∈ s,
      e v ∉ convexHull ℝ ((T : Set E) \ {c}) := by
    intro v hv T hT c hc hcv
    have hvd := openCone_subset hv
    rw [hcoord T hT v hvd (convexHull_mono sdiff_subset hcv), hT4 T hT] at hcv
    exact notMem_facet_of_mem_openCone (hinj T hT) hv (hscoe ▸ hc) hcv
  have hU : IsOpen openCone := isOpen_openCone
  refine ⟨doubleCone, openCone, φ ∘ e, isCompact_doubleCone, convex_doubleCone, hU,
    convex_openCone, openCone_subset, hFc, hFi, fun v hv => mem_image_of_mem φ (hemaps hv),
    fun y hy => ?_, fun v hv t ht ht2 => ?_⟩
  · obtain ⟨z, hzS, rfl⟩ := hcomp hy
    obtain ⟨T, hT, hzT⟩ := mem_iUnion₂.1 hzS
    have hzU : z ∈ convexHull ℝ (T₀ : Set E) ∪ convexHull ℝ (T₁ : Set E) := by
      rcases htwo T hT with rfl | rfl
      exacts [Or.inl (hDT T hzT).2, Or.inr (hDT T hzT).2]
    obtain ⟨v, hv, rfl⟩ : z ∈ e '' doubleCone := by rw [heB]; exact hzU
    refine ⟨v, by_contra fun hvU => ?_, rfl⟩
    obtain ⟨c, hc, hcv⟩ := hfacet v hv hvU T hT (hDT T hzT).2
    by_cases hzC : e v ∈ C
    · exact hoff _ hzC c hc (convexHull_mono
        (show (s : Set E) ∩ ↑(T.erase c) ⊆ (s : Set E) \ {c} from
          fun u hu => ⟨hu.1, (Finset.mem_erase.1 hu.2).1⟩)
        (K.inter_subset_convexHull hs (K.down_closed hT.1 (T.erase_subset c)
          (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (hT.2.1 hc), hT.2.2]; omega)))
          ⟨(hCs hzC).2, hcv⟩))
    · exact hinner T hT _ hzT hzC c (hT.2.1 hc) (by rwa [← Finset.coe_erase])
  · rintro ⟨z, hz, hzv⟩
    have hzv' : z = e v := hK.injOn (K.convexHull_subset_space ht hz)
      (hemaps (openCone_subset hv)) hzv
    subst hzv'
    obtain ⟨T, hT, hvT⟩ : ∃ T ∈ 𝒯, e v ∈ convexHull ℝ (T : Set E) := by
      have := heB.subset (mem_image_of_mem e (openCone_subset hv))
      exact this.elim (fun h' => ⟨T₀, hT₀, h'⟩) fun h' => ⟨T₁, hT₁, h'⟩
    obtain ⟨c, hc, hct⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show t.card < s.card by omega)
    have hcT := convexHull_mono (show (T : Set E) ∩ t ⊆ (T : Set E) \ {c} from
        fun u hu => ⟨hu.1, fun he' => hct (mem_singleton_iff.1 he' ▸ hu.2)⟩)
      (K.inter_subset_convexHull hT.1 ht ⟨hvT, hz⟩)
    exact hopenfacet v hv T hT c hc hcT

/-- A component of the zeros in a tetrahedron which avoids the facets is a whole component of the
zeros, inside a cell which meets no edge. -/
theorem exists_cell_of_inner_component (hK : IsMesh K φ) {k : N → ℝ}
    (hd : IsSmoothNear K (k ∘ φ)) (hf : IsTransverseTo K (k ∘ φ))
    (hzero : {u | k u = 0} ⊆ interior (φ '' K.space)) {T : Finset E} (hT : T ∈ K.faces)
    (h4 : T.card = 4) {x : E} (hx : x ∈ {z | k (φ z) = 0} ∩ convexHull ℝ (T : Set E))
    (hinner : ∀ y ∈ connectedComponentIn ({z | k (φ z) = 0} ∩ convexHull ℝ (T : Set E)) x,
      ∀ v ∈ T, y ∉ convexHull ℝ ((T : Set E) \ {v})) :
    ∃ (V U : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → N), IsCompact V ∧ Convex ℝ V ∧ IsOpen U ∧
      Convex ℝ U ∧ U ⊆ V ∧ ContinuousOn F V ∧ InjOn F V ∧ MapsTo F V (φ '' K.space) ∧
      connectedComponentIn {u | k u = 0} (φ x) ⊆ F '' U ∧
      ∀ v ∈ U, ∀ t ∈ K.faces, t.card ≤ 2 → F v ∉ φ '' convexHull ℝ (t : Set E) := by
  classical
  have hcont := hK.isSmoothComplex.continuousOn
  set Z : Set E := {z | k (φ z) = 0}
  set C := connectedComponentIn (Z ∩ convexHull ℝ (T : Set E)) x
  have hCT : C ⊆ Z ∩ convexHull ℝ (T : Set E) := connectedComponentIn_subset _ _
  -- a face through a point of the component holds the tetrahedron
  have hface : ∀ y ∈ C, ∀ t ∈ K.faces, y ∈ convexHull ℝ (t : Set E) → T ⊆ t :=
    fun y hy t ht hyt v hv => by_contra fun hvt => hinner y hy v hv (convexHull_mono
      (show (T : Set E) ∩ t ⊆ (T : Set E) \ {v} from
        fun u hu => ⟨hu.1, fun he => hvt (mem_singleton_iff.1 he ▸ hu.2)⟩)
      (K.inter_subset_convexHull hT ht ⟨(hCT hy).2, hyt⟩))
  have hTK := K.convexHull_subset_space hT
  have hCc : IsCompact C := by
    refine (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset ?_
      (hCT.trans inter_subset_right)
    refine closure_subset_iff_isClosed.1 ((isPreconnected_connectedComponentIn.closure
      ).subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal hCT ?_))
    rw [inter_comm]
    exact (hd.continuousOn.mono hTK).preimage_isClosed_of_isClosed
      (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed isClosed_singleton
  have hScl : IsClosed (φ '' C) :=
    (hCc.image_of_continuousOn (hcont.mono ((hCT.trans inter_subset_right).trans hTK))).isClosed
  have hopen : ∀ y ∈ C, ∀ᶠ u in 𝓝 (φ y), k u = 0 → u ∈ φ '' C := by
    intro y hy
    filter_upwards [eventually_mem_faces hK (hTK (hCT hy).2) (hzero (hCT hy).1),
      eventually_preimage hK (hTK (hCT hy).2) (hf.eventually_mem_connectedComponentIn hd hT
        (hCT hy))] with u ⟨t, ht, hyt, z, hzt, hzu⟩ hu h0
    subst hzu
    obtain rfl := Finset.eq_of_subset_of_card_le (hface y hy t ht hyt)
      ((hK.isSmoothComplex.card_le_four ht).trans h4.ge)
    refine ⟨z, ?_, rfl⟩
    show z ∈ connectedComponentIn _ x
    rw [connectedComponentIn_eq hy]
    exact hu z (K.convexHull_subset_space ht hzt) rfl ⟨h0, hzt⟩
  have hcomp : connectedComponentIn {u | k u = 0} (φ x) ⊆ φ '' C := by
    intro y hy
    by_contra hyS
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn
      (interior {u | k u = 0 → u ∈ φ '' C}) (φ '' C)ᶜ isOpen_interior hScl.isOpen_compl
      (fun z hz => by
        by_cases hzS : z ∈ φ '' C
        · obtain ⟨a, ha, rfl⟩ := hzS
          exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen a ha))
        · exact Or.inr hzS)
      ⟨φ x, mem_connectedComponentIn (show φ x ∈ {u | k u = 0} from hx.1),
        mem_interior_iff_mem_nhds.2 (hopen x (mem_connectedComponentIn hx))⟩ ⟨y, hy, hyS⟩
    exact hz2 ((interior_subset hz1 :) (connectedComponentIn_subset _ (φ x) hz))
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
  obtain ⟨p, q, r, hpq, hpr, hqr, hTw⟩ := Finset.card_eq_three.1
    (show (T.erase w).card = 3 by rw [Finset.card_erase_of_mem hw, h4])
  have hwn : w ∉ ({p, q, r} : Finset E) := hTw ▸ Finset.notMem_erase w T
  have hins : insert w ({p, q, r} : Finset E) = T := hTw ▸ Finset.insert_erase hw
  have hcoe : (T : Set E) = {p, q, r, w} := by
    rw [← hins]
    simp only [Finset.coe_insert, Finset.coe_singleton]
    ext u
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have hinj := tetMap_injective hpq hpr hqr hwn (hins.symm ▸ K.indep hT)
  set V := doubleCone ∩ {v : ℝ × ℝ × ℝ | 0 ≤ v.2.2}
  set U := openCone ∩ {v : ℝ × ℝ × ℝ | 0 < v.2.2}
  have hUV : U ⊆ V := fun v hv => ⟨openCone_subset hv.1, (show 0 < v.2.2 from hv.2).le⟩
  have hmaps : MapsTo (tetMap p q r w) V (convexHull ℝ (T : Set E)) := fun v hv =>
    hcoe ▸ tetMap_mem.1 v hv.1 hv.2
  -- only the open part of the cell is off all facets
  have hopenfacet : ∀ v ∈ U, ∀ c ∈ T, tetMap p q r w v ∉ convexHull ℝ ((T : Set E) \ {c}) := by
    rintro v ⟨hv, hv0 : 0 < v.2.2⟩ c hc hcv
    rw [hcoe] at hcv
    rw [← Finset.mem_coe, hcoe] at hc
    by_cases hcs : c ∈ ({p, q, r} : Set E)
    · have := notMem_facet_of_mem_openCone hinj hv hcs
      rw [abs_of_pos hv0] at this
      exact this hcv
    obtain rfl : c = w := by
      simp only [mem_insert_iff, mem_singleton_iff] at hc hcs
      tauto
    obtain ⟨u, hu, he⟩ := convexHull_min
      (show ({p, q, r, c} : Set E) \ {c} ⊆
          tetMap p q r c '' {u | 0 * u.1 + 0 * u.2.1 + 1 * u.2.2 = (0 : ℝ)} from fun z hz => by
        obtain ⟨hz, hzc⟩ := hz
        simp only [mem_insert_iff, mem_singleton_iff] at hz hzc
        rcases hz with hz | hz | hz | hz
        exacts [⟨(0, 0, 0), by simp, by simp [tetMap, hz]⟩,
          ⟨(1, 0, 0), by simp, by simp [tetMap, hz]⟩, ⟨(0, 1, 0), by simp, by simp [tetMap, hz]⟩,
          absurd hz hzc])
      convex_tetMap_image hcv
    obtain rfl := hinj he
    simp only [zero_mul, zero_add, one_mul, mem_ofPred_eq] at hu
    exact hv0.ne' hu
  refine ⟨V, U, φ ∘ tetMap p q r w, isCompact_doubleCone.inter_right
      (isClosed_le continuous_const (continuous_snd.comp continuous_snd)),
    convex_doubleCone.inter (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0),
    isOpen_openCone.inter (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)),
    convex_openCone.inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0),
    hUV, hcont.comp (by unfold tetMap; fun_prop : Continuous (tetMap p q r w)).continuousOn
      fun v hv => hTK (hmaps hv),
    hK.injOn.comp hinj.injOn fun v hv => hTK (hmaps hv),
    fun v hv => mem_image_of_mem φ (hTK (hmaps hv)), fun y hy => ?_, fun v hv t ht ht2 => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hcomp hy
    obtain ⟨v, hv, h0, rfl⟩ := tetMap_mem.2 z (hcoe ▸ (hCT hz).2)
    refine ⟨v, by_contra fun hvU => ?_, rfl⟩
    rcases h0.eq_or_lt with e0 | h0'
    · refine hinner _ hz w hw (convexHull_mono (show ({p, q, r} : Set E) ⊆ (T : Set E) \ {w} from
        fun u hu => ⟨hcoe ▸ ?_, fun he => hwn ?_⟩) ?_)
      · rcases hu with rfl | rfl | rfl <;> simp
      · rw [mem_singleton_iff.1 he] at hu
        simpa using hu
      · rw [← image_triangleMap]
        exact ⟨(v.1, v.2.1), ⟨hv.1, hv.2.1, by simpa [← e0] using hv.2.2⟩,
          by simp [triangleMap, tetMap, ← e0]⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
      obtain ⟨c, hc, hcv⟩ := exists_facet_of_notMem_openCone hpq hpr hqr hwn.1 hwn.2.1 hwn.2.2 hv
        fun hvo => hvU ⟨hvo, h0'⟩
      rw [abs_of_nonneg h0, ← hcoe] at hcv
      refine hinner _ hz c ?_ hcv
      rw [← Finset.mem_coe, hcoe]
      rcases hc with rfl | rfl | rfl <;> simp
  · rintro ⟨z, hz, hzv⟩
    obtain rfl : z = tetMap p q r w v :=
      hK.injOn (K.convexHull_subset_space ht hz) (hTK (hmaps (hUV hv))) hzv
    obtain ⟨c, hc, hct⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show t.card < T.card by omega)
    exact hopenfacet v hv c hc (convexHull_mono (show (T : Set E) ∩ t ⊆ (T : Set E) \ {c} from
        fun u hu => ⟨hu.1, fun he' => hct (mem_singleton_iff.1 he' ▸ hu.2)⟩)
      (K.inter_subset_convexHull hT ht ⟨hmaps (hUV hv), hz⟩))

end KneserMilnor
