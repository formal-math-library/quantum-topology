/-
Piecewise linear rigidity of a decorated cube boundary.
-/
import Canon.Lemmas.DefectTQFT.Gray.FaceIsotopy
import Canon.Lemmas.DefectTQFT.Gray.FacetPairs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deforming a map of the boundary of a cube to the identity

A self map of the boundary of the cube that keeps every face, is a marker-keeping face map on
each facet of the last two coordinates, and is arbitrary on the two facets of the first coordinate,
is joined to the identity by a piecewise affine map of the four dimensional cube keeping its
faces: on the facets carrying markers it is the face isotopy, on the others a cone.

## Main results

* `DefectTQFT.exists_sphere_isotopy`.
-/

open Set Function

namespace DefectTQFT

variable {b : ℝ → ℝ}

/-- The path of levels is strictly increasing and onto at each time. -/
theorem strictMono_levelBlend (hb : StrictMono b) (t : ℝ) :
    StrictMono fun s => levelBlend b ![s, t] := fun _ _ h => by
  simpa [levelBlend] using blend_lt_blend h (hb h)

/-- The path of levels takes every value at each time. -/
theorem surjective_levelBlend (hb : IsPiecewiseAffine b)
    (h : ∀ s, s ≤ 0 ∨ 1 ≤ s → b s = s) (t : ℝ) :
    Surjective fun s => levelBlend b ![s, t] := by
  have hc : Continuous fun s => levelBlend b ![s, t] :=
    (isPiecewiseAffine_levelBlend hb).continuous.comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have out : ∀ s, s ≤ 0 ∨ 1 ≤ s → s = levelBlend b ![s, t] := fun s hs => by
    simp [levelBlend, h s hs, blend_self]
  exact hc.surjective
    (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop 1).mono fun s hs => out s (.inr hs)))
    (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot 0).mono fun s hs => out s (.inl hs)))

/-- Monotone changes of the coordinates that fix zero and one keep the faces of the cube. -/
theorem mapsTo_cubeFacet_of_monotone {ι : Type*} {χ : (ι → ℝ) → ι → ℝ} {s : Set (ι → ℝ)}
    (hs : s ⊆ Icc 0 1)
    (h : ∀ q ∈ s, ∀ l, ∃ G : ℝ → ℝ, Monotone G ∧ G 0 = 0 ∧ G 1 = 1 ∧ χ q l = G (q l))
    (r : ι × Bool) : MapsTo χ (s ∩ cubeFacet r) (cubeFacet r) := by
  rintro q ⟨hq, hqr⟩
  refine ⟨⟨fun l => ?_, fun l => ?_⟩, ?_⟩
  · obtain ⟨G, hG, h0, -, e⟩ := h q hq l
    rw [e]
    exact h0.symm.le.trans (hG ((hs hq).1 l))
  · obtain ⟨G, hG, -, h1, e⟩ := h q hq l
    rw [e]
    exact (hG ((hs hq).2 l)).trans h1.le
  · obtain ⟨G, -, h0, h1, e⟩ := h q hq r.1
    have : q r.1 = _ := hqr.2
    show χ q r.1 = _
    rw [e, this]
    split <;> assumption

/-- A point lies on at most one facet of each coordinate. -/
theorem cubeFacet_sign_eq {ι : Type*} {i : ι} {c c' : Bool} {q : ι → ℝ}
    (h : q ∈ cubeFacet (i, c)) (h' : q ∈ cubeFacet (i, c')) : c = c' := by
  have e : (if c then (1 : ℝ) else 0) = if c' then 1 else 0 := h.2.symm.trans h'.2
  cases c <;> cases c' <;> simp_all

/-- The coordinate along the levels of a facet with markers, among three. -/
def levelCoord (k : Fin 2 × Bool) : Fin 3 := k.1.rev.succ

/-- The facet with markers times an interval. -/
def markedFacet (k : Fin 2 × Bool) : Fin 4 × Bool := (k.1.succ.castSucc, k.2)

/-- A move along the levels and across the markers of a facet. -/
def facetMove (k : Fin 2 × Bool) (X S : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  update (update q 0 X) (levelCoord k).castSucc S

/-- The three kinds of coordinates differ. -/
theorem levelCoord_ne (k : Fin 2 × Bool) :
    (levelCoord k).castSucc ≠ (0 : Fin 4) ∧ (levelCoord k).castSucc ≠ (3 : Fin 4) ∧
      (levelCoord k).castSucc ≠ (markedFacet k).1 := by
  obtain ⟨i, c⟩ := k
  fin_cases i <;> decide +revert

theorem facetMove_zero (k : Fin 2 × Bool) (X S : ℝ) (q : Fin 4 → ℝ) :
    facetMove k X S q 0 = X := by
  simp [facetMove, (levelCoord_ne k).1.symm]

theorem facetMove_level (k : Fin 2 × Bool) (X S : ℝ) (q : Fin 4 → ℝ) :
    facetMove k X S q (levelCoord k).castSucc = S := by
  simp [facetMove]

theorem facetMove_time (k : Fin 2 × Bool) (X S : ℝ) (q : Fin 4 → ℝ) :
    facetMove k X S q 3 = q 3 := by
  simp [facetMove, (levelCoord_ne k).2.1.symm]

theorem facetMove_other (k : Fin 2 × Bool) (X S : ℝ) (q : Fin 4 → ℝ) (l : Fin 4) (h0 : l ≠ 0)
    (hj : l ≠ (levelCoord k).castSucc) : facetMove k X S q l = q l := by
  simp [facetMove, h0, hj]

/-- Moving twice is moving once. -/
theorem facetMove_facetMove (k : Fin 2 × Bool) (X S X' S' : ℝ) (q : Fin 4 → ℝ) :
    facetMove k X' S' (facetMove k X S q) = facetMove k X' S' q := by
  funext l
  by_cases hj : l = (levelCoord k).castSucc
  · simp [hj, facetMove]
  by_cases h0 : l = 0
  · subst h0; simp [facetMove_zero]
  simp [facetMove_other, h0, hj]

/-- Nothing moves when the two coordinates are kept. -/
theorem facetMove_self (k : Fin 2 × Bool) (q : Fin 4 → ℝ) :
    facetMove k (q 0) (q (levelCoord k).castSucc) q = q := by
  simp [facetMove]

/-- A piecewise affine move is piecewise affine. -/
theorem isPiecewiseAffine_facetMove (k : Fin 2 × Bool) {X S : (Fin 4 → ℝ) → ℝ}
    (hX : IsPiecewiseAffine X) (hS : IsPiecewiseAffine S) :
    IsPiecewiseAffine fun q => facetMove k (X q) (S q) q := by
  refine IsPiecewiseAffine.pi fun l => ?_
  by_cases hj : l = (levelCoord k).castSucc
  · subst hj; simpa [facetMove_level] using hS
  by_cases h0 : l = 0
  · subst h0; simpa [facetMove_zero] using hX
  simpa [facetMove_other, h0, hj] using IsPiecewiseAffine.id.apply l

/-- Doing nothing at time zero and a map at time one. -/
def endMove (c : Bool) (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if c then Fin.snoc (F (Fin.init q)) 1 else q

/-- Inverse maps of the cube give inverse maps of the two facets at the ends of time. -/
theorem facetPair_endMove {E E' : (Fin 3 → ℝ) → Fin 3 → ℝ} (hE : IsPiecewiseAffine E)
    (hE' : IsPiecewiseAffine E') (hEc : IsCubeMap E) (hE'c : IsCubeMap E')
    (hE1 : ∀ q, E' (E q) = q) (hE2 : ∀ q, E (E' q) = q) (c : Bool) :
    FacetPair (Fin.last 3, c) (endMove c E) (endMove c E') := by
  have init_mem : ∀ q ∈ Icc (0 : Fin 4 → ℝ) 1, Fin.init q ∈ Icc (0 : Fin 3 → ℝ) 1 :=
    fun q hq => ⟨fun i => hq.1 i.castSucc, fun i => hq.2 i.castSucc⟩
  have snoc_init : ∀ q ∈ cubeFacet (Fin.last 3, c),
      (Fin.snoc (Fin.init q) (if c then 1 else 0) : Fin 4 → ℝ) = q := fun q hq => by
    conv_rhs => rw [← Fin.snoc_init_self q]
    rw [show q (Fin.last 3) = _ from hq.2]
  have pa : ∀ F : (Fin 3 → ℝ) → Fin 3 → ℝ, IsPiecewiseAffine F →
      IsPiecewiseAffine fun q : Fin 4 → ℝ => (Fin.snoc (F (Fin.init q)) 1 : Fin 4 → ℝ) :=
    fun F hF => IsPiecewiseAffine.pi fun l => by
      cases l using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact IsPiecewiseAffine.const _
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (hF.comp (IsPiecewiseAffine.pi fun m =>
          IsPiecewiseAffine.id.apply m.castSucc)).apply i
  have keep : ∀ F : (Fin 3 → ℝ) → Fin 3 → ℝ, IsCubeMap F → ∀ r,
      MapsTo (endMove c F) (cubeFacet (Fin.last 3, c) ∩ cubeFacet r) (cubeFacet r) := by
    rintro F hF ⟨l, d⟩ q ⟨hq, hqr⟩
    cases c
    · simpa [endMove] using hqr
    have hm := hF.mapsTo (init_mem q hq.1)
    refine ⟨⟨Fin.lastCases (by simp [endMove, -Fin.reduceLast]) fun i => by
        simpa [endMove] using hm.1 i,
      Fin.lastCases (by simp [endMove, -Fin.reduceLast]) fun i => by
        simpa [endMove] using hm.2 i⟩, ?_⟩
    show endMove true F q l = _
    cases l using Fin.lastCases with
    | last =>
      simp only [endMove, if_true, Fin.snoc_last]
      exact (if_pos rfl).symm.trans (hq.2.symm.trans hqr.2)
    | cast i =>
      cases d
      · simpa [endMove] using hF.face_zero _ (init_mem q hq.1) i hqr.2
      · simpa [endMove] using hF.face_one _ (init_mem q hq.1) i hqr.2
  refine ⟨?_, ?_, keep E hEc, keep E' hE'c, fun q hq => ?_, fun q hq => ?_⟩
  · cases c
    exacts [(IsPiecewiseAffine.id.piecewiseAffineOn _), (pa E hE).piecewiseAffineOn _]
  · cases c
    exacts [(IsPiecewiseAffine.id.piecewiseAffineOn _), (pa E' hE').piecewiseAffineOn _]
  · cases c
    · rfl
    · simpa [endMove, hE1] using snoc_init q hq
  · cases c
    · rfl
    · simpa [endMove, hE2] using snoc_init q hq

/-- A face preserving map of the boundary of the cube which on each facet of the last two
coordinates is joined to the identity by a face path is so joined, by a face preserving piecewise
affine map of the cube times an interval that follows these paths. -/
theorem exists_sphere_isotopy {e e' : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (he : ∀ π : Fin 3 × Bool, FacetPair π e e') {a : Fin 2 × Bool → ℝ × ℝ → ℝ}
    {b : Fin 2 × Bool → ℝ → ℝ} {A : Fin 2 × Bool → ℝ × (Fin 2 → ℝ) → ℝ}
    (hs : ∀ k, IsFacePath (a k) (b k) (A k))
    (heq : ∀ k : Fin 2 × Bool, ∀ q ∈ cubeFacet (k.1.succ, k.2),
      e q 0 = a k (q 0, q (levelCoord k)) ∧ e q (levelCoord k) = b k (q (levelCoord k))) :
    ∃ T T' : (Fin 4 → ℝ) → Fin 4 → ℝ, IsPiecewiseAffine T ∧ IsPiecewiseAffine T' ∧
      IsCubeMap T ∧ IsCubeMap T' ∧ (∀ q, T' (T q) = q) ∧ (∀ q, T (T' q) = q) ∧
      (∀ q ∈ cubeFrontier (Fin 3),
        T (Fin.snoc q 0) = Fin.snoc q 0 ∧ T (Fin.snoc q 1) = Fin.snoc (e q) 1) ∧
      ∀ k, ∀ q ∈ cubeFacet (markedFacet k),
          T q 0 = A k (q 0, ![q (levelCoord k).castSucc, q 3]) ∧
          T q (levelCoord k).castSucc = levelBlend (b k) ![q (levelCoord k).castSucc, q 3] ∧
          T q 3 = q 3 := by
  obtain ⟨E, E', hE, hE', hEc, hE'c, hE1, hE2, hEe, -⟩ := exists_cubeMap_of_facetPairs he
  have hA := fun k => (hs k).pa_fst
  have hAm := fun k => (hs k).strictMono_fst
  have hAs := fun k => (hs k).surjective_fst
  have hAo := fun k => (hs k).fst_outside
  have hA0 := fun k => (hs k).fst_zero
  have hA1 := fun k => (hs k).fst_one
  have hAe := fun k => (hs k).fst_edge
  -- the pairs on the marked facets
  set V : Fin 2 × Bool → (Fin 4 → ℝ) → Fin 2 → ℝ :=
    fun k q => ![q (levelCoord k).castSucc, q 3] with hV
  set R : Fin 2 × Bool → (Fin 4 → ℝ) → Fin 4 → ℝ := fun k q =>
    facetMove k (A k (q 0, V k q)) (levelBlend (b k) (V k q)) q with hR
  set L : Fin 2 × Bool → ℝ × ℝ → ℝ := fun k z => levelBlend (b k) ![z.1, z.2] with hL
  set S₀ : Fin 2 × Bool → (Fin 4 → ℝ) → ℝ :=
    fun k q => fibreInverse (L k) (q (levelCoord k).castSucc, q 3) with hS₀
  set R' : Fin 2 × Bool → (Fin 4 → ℝ) → Fin 4 → ℝ := fun k q =>
    facetMove k (fibreInverse (A k) (q 0, ![S₀ k q, q 3])) (S₀ k q) q with hR'
  have hLm : ∀ k t, StrictMono fun s => L k (s, t) :=
    fun k t => strictMono_levelBlend (hs k).strictMono_snd t
  have hLs : ∀ k t, Surjective fun s => L k (s, t) :=
    fun k t => surjective_levelBlend (hs k).pa_snd (hs k).snd_outside t
  have hL0 : ∀ k t s, s ≤ 0 ∨ 1 ≤ s → L k (s, t) = s := fun k t s h => by
    simp [hL, levelBlend, (hs k).snd_outside s h, blend_self]
  have two : ∀ {u v : (Fin 4 → ℝ) → ℝ}, IsPiecewiseAffine u → IsPiecewiseAffine v →
      IsPiecewiseAffine fun q => (![u q, v q] : Fin 2 → ℝ) := fun hu hv =>
    IsPiecewiseAffine.pi fun i => by fin_cases i <;> assumption
  have hVa : ∀ k, IsPiecewiseAffine (V k) := fun k =>
    two (IsPiecewiseAffine.id.apply _) (IsPiecewiseAffine.id.apply _)
  have hLa : ∀ k, IsPiecewiseAffine (L k) := fun k =>
    (isPiecewiseAffine_levelBlend (hs k).pa_snd).comp (IsPiecewiseAffine.pi fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.fst, IsPiecewiseAffine.snd])
  have hS₀a : ∀ k, IsPiecewiseAffine (S₀ k) := fun k =>
    (isPiecewiseAffine_fibreInverse (hLa k) (hLm k) (hLs k)).comp
      ((IsPiecewiseAffine.id.apply _).prodMk (IsPiecewiseAffine.id.apply _))
  have hring : ∀ k, FacetPair (markedFacet k) (R k) (R' k) := by
    intro k
    refine ⟨(isPiecewiseAffine_facetMove k
        ((hA k).comp ((IsPiecewiseAffine.id.apply 0).prodMk (hVa k)))
        ((isPiecewiseAffine_levelBlend (hs k).pa_snd).comp (hVa k))).piecewiseAffineOn _,
      (isPiecewiseAffine_facetMove k ((isPiecewiseAffine_fibreInverse (hA k) (hAm k) (hAs k)).comp
        ((IsPiecewiseAffine.id.apply 0).prodMk (two (hS₀a k) (IsPiecewiseAffine.id.apply _))))
        (hS₀a k)).piecewiseAffineOn _,
      mapsTo_cubeFacet_of_monotone inter_subset_left fun q _ l => ?_,
      mapsTo_cubeFacet_of_monotone inter_subset_left fun q _ l => ?_, fun q _ => ?_, fun q _ => ?_⟩
    · by_cases hj : l = (levelCoord k).castSucc
      · exact ⟨fun s => L k (s, q 3), (hLm k _).monotone, hL0 k _ _ (.inl le_rfl),
          hL0 k _ _ (.inr le_rfl), by subst hj; simp [R, L, V, facetMove_level]⟩
      by_cases h0 : l = 0
      · exact ⟨fun x => A k (x, V k q), (hAm k _).monotone, hAo k _ _ (.inl le_rfl),
          hAo k _ _ (.inr le_rfl), by subst h0; simp [R, facetMove_zero]⟩
      exact ⟨id, monotone_id, rfl, rfl, by simp [R, facetMove_other, h0, hj]⟩
    · have inv_mono : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℝ × E → ℝ)
          (hm : ∀ u, StrictMono fun x => G (x, u)) (hS : ∀ u, Surjective fun x => G (x, u))
          (u : E), Monotone fun x => fibreInverse G (x, u) := fun G hm hS u x y h =>
        (hm u).le_iff_le.1 (by simpa [apply_fibreInverse hS] using h)
      by_cases hj : l = (levelCoord k).castSucc
      · refine ⟨fun s => fibreInverse (L k) (s, q 3), inv_mono _ (hLm k) (hLs k) _, ?_, ?_,
          by subst hj; simp [R', S₀, facetMove_level]⟩
        · exact (congrArg (fun s => fibreInverse (L k) (s, q 3))
            (hL0 k (q 3) 0 (.inl le_rfl)).symm).trans (fibreInverse_apply (hLm k) _ _)
        · exact (congrArg (fun s => fibreInverse (L k) (s, q 3))
            (hL0 k (q 3) 1 (.inr le_rfl)).symm).trans (fibreInverse_apply (hLm k) _ _)
      by_cases h0 : l = 0
      · refine ⟨fun x => fibreInverse (A k) (x, ![S₀ k q, q 3]), inv_mono _ (hAm k) (hAs k) _,
          ?_, ?_, by subst h0; simp [R', facetMove_zero]⟩
        · exact (congrArg (fun x => fibreInverse (A k) (x, ![S₀ k q, q 3]))
            (hAo k 0 _ (.inl le_rfl)).symm).trans (fibreInverse_apply (hAm k) _ _)
        · exact (congrArg (fun x => fibreInverse (A k) (x, ![S₀ k q, q 3]))
            (hAo k 1 _ (.inr le_rfl)).symm).trans (fibreInverse_apply (hAm k) _ _)
      exact ⟨id, monotone_id, rfl, rfl, by simp [R', facetMove_other, h0, hj]⟩
    · have h1 : S₀ k (R k q) = q (levelCoord k).castSucc := by
        simp only [S₀, R, facetMove_level, facetMove_time]
        exact fibreInverse_apply (hLm k) _ _
      simp only [R', h1]
      simp only [R, facetMove_zero, facetMove_time, facetMove_facetMove]
      rw [show A k (q 0, V k q) = A k (q 0, ![q (levelCoord k).castSucc, q 3]) from rfl,
        fibreInverse_apply (hAm k), facetMove_self]
    · have h1 : V k (R' k q) = ![S₀ k q, q 3] := by
        simp only [V, R', facetMove_level, facetMove_time]
      simp only [R, h1]
      simp only [R', facetMove_zero, facetMove_facetMove, apply_fibreInverse (hAs k)]
      rw [show levelBlend (b k) ![S₀ k q, q 3] = q (levelCoord k).castSucc from
          apply_fibreInverse (hLs k) _ _, facetMove_self]
  -- the pairs at the two ends
  set W : Bool → ((Fin 3 → ℝ) → Fin 3 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ := endMove
  have init_mem : ∀ q ∈ Icc (0 : Fin 4 → ℝ) 1, Fin.init q ∈ Icc (0 : Fin 3 → ℝ) 1 :=
    fun q hq => ⟨fun i => hq.1 i.castSucc, fun i => hq.2 i.castSucc⟩
  have hend : ∀ c, FacetPair (Fin.last 3, c) (W c E) (W c E') :=
    facetPair_endMove hE hE' hEc hE'c hE1 hE2
  -- they agree where they meet
  have facet3 : ∀ k q, q ∈ cubeFacet (markedFacet k) →
      Fin.init q ∈ cubeFacet (k.1.succ, k.2) :=
    fun k q hq => ⟨init_mem q hq.1, hq.2⟩
  have hRR : ∀ k k' : Fin 2 × Bool,
      EqOn (R k) (R k') (cubeFacet (markedFacet k) ∩ cubeFacet (markedFacet k')) := by
    rintro k k' q ⟨hq, hq'⟩
    by_cases hkk : k.1 = k'.1
    · have : k.2 = k'.2 := cubeFacet_sign_eq (i := (markedFacet k).1) hq
        (by rw [show (markedFacet k).1 = (markedFacet k').1 by simp only [markedFacet, hkk]]
            exact hq')
      rw [Prod.ext hkk this]
    · have hj : (levelCoord k).castSucc = (markedFacet k').1 ∧
          (levelCoord k').castSucc = (markedFacet k).1 := by
        obtain ⟨i, c⟩ := k
        obtain ⟨i', c'⟩ := k'
        fin_cases i <;> fin_cases i' <;> first | exact absurd rfl hkk | exact ⟨rfl, rfl⟩
      have key : ∀ l : Fin 2 × Bool, q ∈ cubeFacet (markedFacet l) →
          (q (levelCoord l).castSucc ≤ 0 ∨ 1 ≤ q (levelCoord l).castSucc) →
          R l q = update q 0 (blend 1 (q 3) (q 0) (e (Fin.init q) 0)) := by
        intro l hl hext
        have hx := (heq l _ (facet3 l q hl)).1
        have hlb : levelBlend (b l) (V l q) = q (levelCoord l).castSucc :=
          hL0 l (q 3) _ hext
        simp only [R, hlb, hAe l (q 0) (V l q) (by simpa [V] using hext)]
        simp only [facetMove, V, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show a l (q 0, q (levelCoord l).castSucc) = e (Fin.init q) 0 from hx.symm]
        funext m
        by_cases hm : m = (levelCoord l).castSucc
        · subst hm; simp [(levelCoord_ne l).1]
        · simp [hm]
      have ext : ∀ l, q ∈ cubeFacet (markedFacet l) →
          q (markedFacet l).1 ≤ 0 ∨ 1 ≤ q (markedFacet l).1 := fun l hl => by
        rw [show q (markedFacet l).1 = _ from hl.2]
        split <;> simp
      rw [key k hq (by rw [hj.1]; exact ext k' hq'), key k' hq' (by rw [hj.2]; exact ext k hq)]
  have hRW : ∀ k c, EqOn (R k) (W c E) (cubeFacet (markedFacet k) ∩ cubeFacet (Fin.last 3, c)) := by
    rintro k c q ⟨hq, hq'⟩
    have ht : q 3 = _ := hq'.2
    cases c
    · have hv : V k q = ![q (levelCoord k).castSucc, 0] := by simp [V, ht]
      have hlb : levelBlend (b k) (V k q) = q (levelCoord k).castSucc := by
        simp [hv, levelBlend, blend_zero (abs_sub_le_one_of_fixed_outside
          (hs k).strictMono_snd (hs k).snd_outside _)]
      simp only [R, W, endMove, Bool.false_eq_true, if_false]
      rw [hlb, hv, hA0]
      exact facetMove_self ..
    · have hv : V k q = ![q (levelCoord k).castSucc, 1] := by simp [V, ht]
      have hm := facet3 k q hq
      have hee : E (Fin.init q) = e (Fin.init q) := hEe (mem_iUnion.2 ⟨_, hm⟩)
      obtain ⟨h0, hj⟩ := heq k _ hm
      have hi : e (Fin.init q) k.1.succ = q k.1.succ.castSucc :=
        ((he _).map_mem _ ⟨hm, hm⟩).2.trans hq.2.symm
      simp only [W, endMove, if_true, hee]
      funext l
      simp only [R, hv, hA1, levelBlend, Matrix.cons_val_zero, Matrix.cons_val_one, blend_one]
      cases l using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact (facetMove_time ..).trans ht
      | cast i =>
        rw [Fin.snoc_castSucc]
        have hcases : i = 0 ∨ i = levelCoord k ∨ i = k.1.succ := by
          obtain ⟨i', c'⟩ := k
          fin_cases i' <;> fin_cases i <;> simp [levelCoord]
        rcases hcases with rfl | rfl | rfl
        · rw [h0]; exact facetMove_zero ..
        · rw [hj]; exact facetMove_level ..
        · rw [hi]
          exact facetMove_other k _ _ _ _ (Fin.succ_ne_zero k.1.castSucc) (levelCoord_ne k).2.2.symm
  let π₁ : (Fin 2 × Bool) ⊕ Bool → Fin 4 × Bool := Sum.elim markedFacet fun c => (Fin.last 3, c)
  obtain ⟨f, g, hf, hfp⟩ := exists_glued_facetPairs (π := π₁)
    (φ := Sum.elim R fun c => W c E) (ψ := Sum.elim R' fun c => W c E')
    (fun k => by cases k; exacts [hring _, hend _]) (by
      rintro (k | c) (k' | c')
      · exact hRR k k'
      · exact hRW k c'
      · rw [inter_comm]; exact (hRW k' c).symm
      · intro q hq
        have : c = c' := cubeFacet_sign_eq hq.1 hq.2
        subst this; rfl)
  have hrest : ∀ (i : Fin 3) (c : Bool), FacetPair (i.succ, c) f g := fun i c => by
    fin_cases i
    exacts [hfp (.inl (0, c)), hfp (.inl (1, c)), hfp (.inr c)]
  choose U U' hU hUe using fun β => exists_facetPair_extension (n := 3) hrest β
  let φ₂ : Fin 4 × Bool → (Fin 4 → ℝ) → Fin 4 → ℝ := fun π =>
    Fin.cases (motive := fun _ => (Fin 4 → ℝ) → Fin 4 → ℝ) (U π.2) (fun _ => f) π.1
  let ψ₂ : Fin 4 × Bool → (Fin 4 → ℝ) → Fin 4 → ℝ := fun π =>
    Fin.cases (motive := fun _ => (Fin 4 → ℝ) → Fin 4 → ℝ) (U' π.2) (fun _ => g) π.1
  obtain ⟨F, G, hF, hFp⟩ := exists_glued_facetPairs (π := fun π : Fin 4 × Bool => π)
    (φ := φ₂) (ψ := ψ₂) (fun π => by
      obtain ⟨l, c⟩ := π
      cases l using Fin.cases with
      | zero => exact hU c
      | succ i => exact hrest i c) (by
      rintro ⟨l, c⟩ ⟨l', c'⟩
      cases l using Fin.cases with
      | zero =>
        cases l' using Fin.cases with
        | zero =>
          intro q hq
          have : c = c' := cubeFacet_sign_eq hq.1 hq.2
          subst this; rfl
        | succ i' => exact hUe c i' c'
      | succ i =>
        cases l' using Fin.cases with
        | zero => rw [inter_comm]; exact (hUe c' i c).symm
        | succ i' => intro q _; rfl)
  obtain ⟨T, T', hT, hT', hTc, hT'c, h1, h2, hTF, -⟩ := exists_cubeMap_of_facetPairs hFp
  have onFacet : ∀ (i : Fin 3) (c : Bool), EqOn T f (cubeFacet (i.succ, c)) := fun i c q hq =>
    (hTF (mem_iUnion.2 ⟨_, hq⟩)).trans (hF (i.succ, c) hq)
  refine ⟨T, T', hT, hT', hTc, hT'c, h1, h2, fun q hq => ?_, fun k q hq => ?_⟩
  · have hm : ∀ c : Bool, (Fin.snoc q (if c then 1 else 0) : Fin 4 → ℝ) ∈
        cubeFacet (Fin.last 3, c) := fun c => by
      obtain ⟨h01, -⟩ := mem_cubeFrontier.1 hq
      refine ⟨⟨Fin.lastCases ?_ fun i => ?_, Fin.lastCases ?_ fun i => ?_⟩,
        Fin.snoc_last (α := fun _ => ℝ) _ _⟩
      · cases c <;> simp [-Fin.reduceLast]
      · simpa using h01.1 i
      · cases c <;> simp [-Fin.reduceLast]
      · simpa using h01.2 i
    have key : ∀ c, T (Fin.snoc q (if c then 1 else 0)) =
        W c E (Fin.snoc q (if c then 1 else 0)) := fun c =>
      (onFacet 2 c (hm c)).trans (hf (.inr c) (hm c))
    refine ⟨by simpa [W, endMove] using key false, ?_⟩
    have := key true
    simpa [W, endMove, hEe hq] using this
  · have hTR : T q = R k q := by
      obtain ⟨i, c⟩ := k
      fin_cases i
      · exact (onFacet 0 c hq).trans (hf (.inl (0, c)) hq)
      · exact (onFacet 1 c hq).trans (hf (.inl (1, c)) hq)
    rw [hTR]
    exact ⟨facetMove_zero .., facetMove_level .., facetMove_time ..⟩

end DefectTQFT
