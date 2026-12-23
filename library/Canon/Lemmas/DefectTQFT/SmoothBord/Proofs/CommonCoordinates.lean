/-
Smoothed coordinates of two triangulations that agree near the boundary are linked.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.IsotopicFamilies
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.WhiteheadIsotopy
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.SubdividedFamilies

/-!
# Smoothed coordinates of two triangulations

Two triangulations of class `C¹` of a compact manifold that agree outside a closed set, which meets
no simplex near the boundary, have smoothed coordinates that are linked: both have linear
subdivisions that are isotopic.

## Main result

* `TriangulationB.IsOfClass.areLinked_of_coordinatesIn_eq`
-/

open Set Filter Topology Function AbstractSimplicialComplex Module
open DefectTQFT (coordinates)
open Manifold (AreLinked)
open FieldTheoryResults.Orbifold (mem_simplex_iff)
open scoped Manifold ContDiff

namespace TriangulationB

/-- Smoothed coordinates of a triangulation are such of another one at the points near which both
have the same coordinates. -/
theorem IsSmoothedAt.of_coordinatesIn_eq {M : Type*} [TopologicalSpace M] {T S : TriangulationB M}
    {ε : ℝ} {N : ℕ} {e : Fin T.numVertices → Fin N} {f : Fin S.numVertices → Fin N} {x : M}
    {l : M → Fin T.numVertices → ℝ} {l' : M → Fin S.numVertices → ℝ} (h : T.IsSmoothedAt ε l x)
    (hε : 0 < ε) (he : Injective e) (hf : Injective f)
    (hx : ∀ᶠ y in 𝓝 x, S.coordinatesIn f y = T.coordinatesIn e y)
    (hl : ∀ᶠ y in 𝓝 x, extend f (l' y) (0 : Fin N → ℝ) = extend e (l y) 0) :
    S.IsSmoothedAt ε l' x where
  norm_sub_lt := by
    have h1 (g : Fin S.numVertices → ℝ) := hf.norm_extend_zero g
    have h2 := extend_sub f (l' x) (coordinates S x) (0 : Fin N → ℝ) 0
    have h3 := extend_sub e (l x) (coordinates T x) (0 : Fin N → ℝ) 0
    rw [sub_zero] at h2 h3
    rw [← hf.norm_extend_zero, h2, hl.self_of_nhds]
    have := hx.self_of_nhds
    rw [coordinatesIn, coordinatesIn] at this
    rw [this, ← h3, he.norm_extend_zero]
    exact h.norm_sub_lt
  deriv_pos c hc h0 hcε γ hγ := by
    have hxx := hx.self_of_nhds
    have hcx (i) (hi : extend f c (0 : Fin N → ℝ) i ≠ 0) : ε ≤ T.coordinatesIn e x i := by
      obtain ⟨j, rfl⟩ : i ∈ range f := by_contra fun h => hi (extend_apply' _ _ _ h)
      rw [hf.extend_apply] at hi
      rw [← hxx, coordinatesIn_apply hf]
      exact hcε j hi
    set c₀ : Fin T.numVertices → ℝ := fun v => extend f c 0 (e v)
    have hce : extend e c₀ (0 : Fin N → ℝ) = extend f c 0 := funext fun i => by
      by_cases hi : i ∈ range e
      · obtain ⟨v, rfl⟩ := hi
        exact he.extend_apply _ _ v
      · rw [extend_apply' _ _ _ hi]
        by_contra h1
        have := hcx i (Ne.symm h1)
        rw [coordinatesIn_eq_zero hi] at this
        exact hε.not_ge this
    have hsum (a : Fin T.numVertices → ℝ) (b : Fin S.numVertices → ℝ)
        (hab : extend f b (0 : Fin N → ℝ) = extend e a 0) : ∑ v, c₀ v * a v = ∑ i, c i * b i := by
      have h1 := extend_mul e c₀ a (0 : Fin N → ℝ) 0
      have h2 := extend_mul f c b (0 : Fin N → ℝ) 0
      rw [hce, ← hab, ← h2, mul_zero] at h1
      have h3 := congrArg (fun g => ∑ i, g i) h1
      simpa only [he.sum_extend_zero, hf.sum_extend_zero, Pi.mul_apply] using h3
    have hγx := tendsto_of_eventually_coordinates hγ
    refine (h.deriv_pos c₀ (fun h1 => hc ?_) ?_ (fun v hv => ?_) γ ?_).trans_eq
      (EventuallyEq.deriv_eq ((hγx.eventually hl).mono fun a ha => hsum _ _ ha))
    · rw [h1] at hce
      funext j
      rw [← hf.extend_apply c 0 j, ← hce]
      by_cases hj : f j ∈ range e
      · obtain ⟨v, hv⟩ := hj
        rw [← hv, he.extend_apply]
        rfl
      · exact extend_apply' _ _ _ hj
    · rw [← he.sum_extend_zero, hce, hf.sum_extend_zero, h0]
    · exact (hcx _ hv).trans_eq (coordinatesIn_apply he x v)
    · filter_upwards [hγ, hγx.eventually hx] with a h1 h2
      funext v
      have h3 := congrFun h2 (e v)
      rw [coordinatesIn_apply he, coordinatesIn, h1] at h3
      have h4 := congrFun hxx (e v)
      rw [coordinatesIn_apply he, coordinatesIn] at h4
      have h5 := extend_add f (coordinates S x) (a • c) (0 : Fin N → ℝ) 0
      have h6 := extend_smul a f c (0 : Fin N → ℝ)
      rw [add_zero] at h5
      rw [smul_zero] at h6
      rw [← h3, h5, Pi.add_apply, h4, h6]
      rfl

/-- A simplex that is not divided is a simplex of the subdivision. -/
theorem IsLinearSubdivision.simplex_eq {M : Type*} [TopologicalSpace M] {T S : TriangulationB M}
    {p : Fin S.numVertices → Fin T.numVertices → ℝ} (h : T.IsLinearSubdivision S p)
    {c : Finset (Fin T.numVertices)} {s : Finset (Fin S.numVertices)} (hs : s ∈ S.faces)
    (hsc : s.image p = c.image fun v => Pi.single v 1) : S.simplex s = T.simplex c := by
  have hnn {T : TriangulationB M} (y : M) : coordinates T y ∈ stdSimplex ℝ _ := by
    obtain ⟨c, -, hc⟩ := exists_coordinates_mem (T := T) y
    exact hc.1
  ext y
  refine ⟨fun hy => mem_simplex_iff.2 ⟨hnn y, fun w hw => ?_⟩,
    fun hy => mem_simplex_iff.2 ⟨hnn y, fun i hi => ?_⟩⟩
  · rw [h y, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ s
    · obtain ⟨v, hv, hvi⟩ := Finset.mem_image.1 (hsc ▸ Finset.mem_image_of_mem p hi)
      rw [← hvi]
      simp [show w ≠ v from fun h => hw (h ▸ hv)]
    · rw [(mem_simplex_iff.1 hy).2 i hi, zero_smul, Pi.zero_apply]
  · obtain ⟨q, hq, hyq⟩ := h.exists_coordinates_eq_sum ⟨s, hs, hsc⟩ hy
    rw [hyq, Finset.sum_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hqs : q v ∈ s := by
      obtain ⟨j, hj, hjq⟩ := Finset.mem_image.1 (hsc.symm ▸ Finset.mem_image_of_mem
        (fun v => (Pi.single v 1 : Fin T.numVertices → ℝ)) hv : Pi.single v 1 ∈ s.image p)
      rwa [← h.injective (hjq.trans (hq v hv).symm)]
    simp [show i ≠ q v from fun h => hi (h ▸ hqs)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {T T' : TriangulationB M} {ε : ℝ} {N : ℕ}
  {e : Fin T.numVertices → Fin N} {e' : Fin T'.numVertices → Fin N} {J : Set (Fin N)} {R : Set M}
  {l : M → Fin T.numVertices → ℝ} {l' : M → Fin T'.numVertices → ℝ}

/-- **Smoothed coordinates of two triangulations** are linked if they agree near the boundary and
the triangulations have the same coordinates outside a closed set `R`.  The simplices with all
numbers in `J` do not meet this set, and the others do not meet the boundary. -/
theorem IsOfClass.areLinked_of_coordinatesIn_eq (hT : T.IsOfClass I 1) (hT' : T'.IsOfClass I 1)
    (hε : 0 < ε) (hεE : 4 * ε * (finrank ℝ E + 1) ≤ 1) (he : Injective e) (he' : Injective e')
    (hR : IsClosed R) (hTR : ∀ y ∉ R, T.coordinatesIn e y = T'.coordinatesIn e' y)
    (hJ : ∀ c ∈ T.faces, (∀ v ∈ c, e v ∈ J) → Disjoint (T.simplex c) R)
    (hJ' : ∀ c ∈ T'.faces, (∀ v ∈ c, e' v ∈ J) → Disjoint (T'.simplex c) R)
    (hI : ∀ c ∈ T.faces, ¬(∀ v ∈ c, e v ∈ J) → T.simplex c ⊆ I.interior M)
    (hI' : ∀ c ∈ T'.faces, ¬(∀ v ∈ c, e' v ∈ J) → T'.simplex c ⊆ I.interior M)
    {B : Set (Finset (Fin T.numVertices))} (hB : I.boundary M = ⋃ s ∈ B, T.simplex s)
    (hl : T.IsSmoothed I ε l) (hl' : T'.IsSmoothed I ε l')
    (hl₀ : ∀ᶠ y in 𝓝ˢ (I.boundary M), ∀ v, e v ∉ J → l y v = 0)
    (hll' : ∀ᶠ y in 𝓝ˢ (I.boundary M), extend e' (l' y) (0 : Fin N → ℝ) = extend e (l y) 0) :
    AreLinked I (I.interior M) (fun y => extend e (l y) (0 : Fin N → ℝ))
      fun y => extend e' (l' y) 0 := by
  classical
  have := T.compactSpace
  obtain hM | hM := isEmpty_or_nonempty M
  · rw [Subsingleton.elim (fun y => extend e' (l' y) (0 : Fin N → ℝ)) fun y => extend e (l y) 0]
    exact .refl _
  have hbdI {x} (hx : x ∈ I.boundary M) : x ∉ I.interior M := fun h =>
    (ModelWithCorners.disjoint_interior_boundary (I := I)).le_bot ⟨h, hx⟩
  set V : Set (Fin T.numVertices) := {v | e v ∈ J}
  have hbd : I.boundary M ⊆ Rᶜ := fun x hx hxR => by
    obtain ⟨c, hc, hxc⟩ := exists_coordinates_mem (T := T) x
    have hxc := mem_simplex_iff.2 hxc
    by_cases hcJ : ∀ v ∈ c, e v ∈ J
    · exact disjoint_left.1 (hJ c hc hcJ) hxc hxR
    · exact hbdI hx (hI c hc hcJ hxc)
  let q : Fin T.numVertices → Fin T'.numVertices → ℝ := fun v w => if e' w = e v then 1 else 0
  obtain ⟨S, Φ, p, p', i, O, hp, hp', hi, hpi, hfaces, hO, hbdO, hNO, hΦ⟩ :=
    hT.exists_isotopic_subdivision hT' hR.isOpen_compl hbd (q := q) (fun x hx => by
      funext w
      rw [← coordinatesIn_apply he' x w, ← hTR x hx, coordinatesIn_eq_sum he, Finset.sum_apply,
        Finset.sum_apply]
      exact Finset.sum_congr rfl fun v _ => by simp [q, Pi.single_apply]) (N := V)
      fun c hc hcV => (hJ c hc hcV).subset_compl_right
  have hS : T.IsLinearSubdivision S p := hp
  have hS' : T'.IsLinearSubdivision (S.mapHomeomorph Φ) p' := fun y => by
    obtain ⟨x, rfl⟩ := Φ.surjective y
    rw [hp']
    exact Finset.sum_congr rfl fun j _ => congrArg (· • p' j)
      (congrArg (fun x => (S.toHomeomorph.symm x).1 j) (Φ.symm_apply_apply x).symm)
  have hSC : S.IsOfClass I 1 := hT.of_linear hS.coordinates_toHomeomorph
  have hcard {T₀ : TriangulationB M} (h : T₀.IsOfClass I 1) : ∀ s ∈ T₀.complex.faces,
      4 * ε * s.card ≤ 1 := fun s hs => by
    obtain ⟨t, -, htc, hst⟩ := h.exists_top_containing hs
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hεE
    exact_mod_cast htc ▸ Finset.card_le_card hst
  -- the numbers of the vertices of the subdivision
  have hcast := Fin.castAdd_injective N S.numVertices
  obtain ⟨f, hf, hfi, hfV⟩ : ∃ f : Fin S.numVertices → Fin (N + S.numVertices), Injective f ∧
      (∀ v : V, f (i v) = Fin.castAdd S.numVertices (e v)) ∧
        ∀ j ∉ range i, f j = Fin.natAdd N j := by
    refine ⟨fun j => if h : j ∈ range i then Fin.castAdd _ (e h.choose) else Fin.natAdd N j,
      fun j k hjk => ?_, fun v => ?_, fun j hj => dif_neg hj⟩
    · dsimp only at hjk
      split_ifs at hjk with hj hk hk
      · rw [← hj.choose_spec, ← hk.choose_spec, Subtype.ext (he (hcast hjk))]
      · exact absurd hjk (castAdd_ne_natAdd _ _)
      · exact absurd hjk.symm (castAdd_ne_natAdd _ _)
      · exact Fin.natAdd_injective _ _ hjk
    · have h : i v ∈ range i := ⟨v, rfl⟩
      dsimp only
      rw [dif_pos h, hi.injective h.choose_spec]
  -- the simplices with all numbers in `J` are not divided
  have hV {c} (hc : c ∈ T.faces) (hcV : (c : Set (Fin T.numVertices)) ⊆ V) :
      ∃ s ∈ S.faces, ∀ j, j ∈ s ↔ ∃ v : V, ↑v ∈ c ∧ i v = j := by
    have h1 : (c.subtype (· ∈ V)).map (Embedding.subtype _) = c :=
      Finset.subtype_map_of_mem fun v hv => hcV hv
    exact ⟨(c.subtype (· ∈ V)).image i, hfaces _ (h1.symm ▸ hc), fun j => by
      simp only [Finset.mem_image, Finset.mem_subtype]⟩
  have hVT (c) (hc : c ∈ T.faces) (hcV : (c : Set (Fin T.numVertices)) ⊆ V) :
      ∃ s ∈ S.faces, s.image p = c.image fun v => Pi.single v 1 := by
    obtain ⟨s, hs, hsc⟩ := hV hc hcV
    refine ⟨s, hs, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_image, hsc]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (hpi v).1.symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨⟨v, hcV hv⟩, hv, rfl⟩, (hpi _).1⟩
  have hq {v w} (h : e v = e' w) : q v = Pi.single w 1 := funext fun u => by
    simp [q, h, he'.eq_iff, Pi.single_apply]
  have himage {c'} (hc' : c' ∈ T'.faces) (hc'J : ∀ w ∈ c', e' w ∈ J) :
      ∃ c ∈ T.faces, c.image e = c'.image e' :=
    exists_image_eq he' he (fun y hy => (hTR y hy).symm) hc' (hJ' c' hc' hc'J)
  have hVT' (c') (hc' : c' ∈ T'.faces) (hc'J : ∀ w ∈ c', e' w ∈ J) :
      ∃ s ∈ S.faces, s.image p' = c'.image fun v => Pi.single v 1 := by
    obtain ⟨c, hc, hcc⟩ := himage hc' hc'J
    have h1 {v} (hv : v ∈ c) : ∃ w ∈ c', e' w = e v :=
      Finset.mem_image.1 (hcc ▸ Finset.mem_image_of_mem e hv)
    have hcV : (c : Set (Fin T.numVertices)) ⊆ V := fun v hv => by
      obtain ⟨w, hw, hwv⟩ := h1 hv
      exact show e v ∈ J from hwv ▸ hc'J w hw
    obtain ⟨s, hs, hsc⟩ := hV hc hcV
    refine ⟨s, hs, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_image, hsc]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwv⟩ := h1 hv
      exact ⟨w, hw, (hq hwv.symm).symm.trans (hpi v).2.symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hvw⟩ := Finset.mem_image.1 (hcc.symm ▸ Finset.mem_image_of_mem e' hw)
      exact ⟨_, ⟨⟨v, hcV hv⟩, hv, rfl⟩, (hpi _).2.trans (hq hvw)⟩
  have hef (j) (v) (hv : v ∈ V) (h : p j = Pi.single v 1) : f j = Fin.castAdd _ (e v) := by
    rw [hS.injective (h.trans (hpi ⟨v, hv⟩).1.symm)]
    exact hfi _
  have hef' (j) (w) (hw : e' w ∈ J) (h : p' j = Pi.single w 1) : f j = Fin.castAdd _ (e' w) := by
    obtain ⟨c, -, hc⟩ := himage (T'.singleton_mem w) (by simpa using hw)
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (hc.symm ▸ Finset.mem_image_of_mem e'
      (Finset.mem_singleton_self w))
    rw [hS'.injective (h.trans ((hpi ⟨v, show e v ∈ J from hv ▸ hw⟩).2.trans (hq hv)).symm), hfi,
      hv]
  -- smoothed coordinates of the subdivision
  have hBS : I.boundary M = ⋃ s ∈ {s ∈ S.faces | S.simplex s ⊆ I.boundary M}, S.simplex s := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun s hs => hs.2)
    obtain ⟨c, hc, hxc, hcx⟩ := exists_carrier (T := T) x
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hB.subset hx)
    have hcb : T.simplex c ⊆ I.boundary M := fun y hy => hB.superset (mem_biUnion hb
      (mem_simplex_iff.2 ⟨(mem_simplex_iff.1 hy).1, fun v hv => (mem_simplex_iff.1 hy).2 v
        fun hvc => (hcx v).1 hvc ((mem_simplex_iff.1 hxb).2 v hv)⟩))
    obtain ⟨s, hs, hsc⟩ := hVT c hc (by
      by_contra hcV
      exact hbdI hx (hI c hc hcV (mem_simplex_iff.2 hxc)))
    have := hS.simplex_eq hs hsc
    exact mem_biUnion ⟨hs, this ▸ hcb⟩ (this ▸ mem_simplex_iff.2 hxc)
  let l₀ (y : M) : Fin S.numVertices → ℝ := extend i (fun v : V => l y v) 0
  have hl₀e {y} (hy : ∀ v, e v ∉ J → l y v = 0) : extend f (l₀ y) (0 : Fin _ → ℝ) =
      extend (Fin.castAdd S.numVertices ∘ e) (l y) 0 := funext fun n => by
    by_cases hn : n ∈ range (Fin.castAdd S.numVertices ∘ e)
    · obtain ⟨v, rfl⟩ := hn
      rw [(hcast.comp he).extend_apply]
      by_cases hv : v ∈ V
      · rw [comp_apply, ← hfi ⟨v, hv⟩, hf.extend_apply]
        exact hi.injective.extend_apply _ _ _
      · rw [hy v hv]
        refine extend_apply' _ _ _ fun ⟨j, hj⟩ => ?_
        by_cases hji : j ∈ range i
        · obtain ⟨w, rfl⟩ := hji
          exact hv (he (hcast ((hfi w).symm.trans hj)) ▸ w.2)
        · exact castAdd_ne_natAdd _ _ (hj.symm.trans (hfV j hji))
    · rw [extend_apply' _ _ _ hn]
      by_cases hnf : n ∈ range f
      · obtain ⟨j, rfl⟩ := hnf
        rw [hf.extend_apply]
        exact extend_apply' _ _ _ fun ⟨v, hv⟩ => hn ⟨v, hv ▸ (hfi v).symm⟩
      · exact extend_apply' _ _ _ hnf
  set K := ⋃ c ∈ {c ∈ T.faces | ¬∀ v ∈ c, e v ∈ J}, T.simplex c
  have hK : IsClosed K := isClosed_biUnion_simplex _
  have hKI : K ⊆ I.interior M := iUnion₂_subset fun c hc => hI c hc.1 hc.2
  have hTS {y} (hy : y ∉ K) : S.coordinatesIn f y = T.coordinatesIn (Fin.castAdd _ ∘ e) y := by
    obtain ⟨c, hc, hyc⟩ := exists_coordinates_mem (T := T) y
    have hyc := mem_simplex_iff.2 hyc
    have hcV : ∀ v ∈ c, e v ∈ J := by
      by_contra h
      exact hy (mem_biUnion (⟨hc, h⟩ : c ∈ {c ∈ T.faces | ¬∀ v ∈ c, e v ∈ J}) hyc)
    exact hS.coordinatesIn_eq (hcast.comp he) hf (hVT c hc hcV)
      (fun j v hv => hef j v (hcV v hv)) hyc
  have hsm : ContMDiff I 𝓘(ℝ, Fin S.numVertices → ℝ) ∞ l₀ := contMDiff_pi_space.2 fun j => by
    by_cases hj : j ∈ range i
    · obtain ⟨v, rfl⟩ := hj
      simpa only [l₀, hi.injective.extend_apply] using contMDiff_pi_space.1 hl.contMDiff v
    · simpa only [l₀, extend_apply' _ _ _ hj] using contMDiff_const
  obtain ⟨k, hk, hkl⟩ := hSC.exists_isSmoothed hε hBS.subset (U := interior {y | ∀ v, e v ∉ J →
    l y v = 0} ∩ Kᶜ) (isOpen_interior.inter hK.isOpen_compl) (hBS.superset.trans (subset_inter
      (subset_interior_iff_mem_nhdsSet.2 hl₀) fun x hx hxK => hbdI hx (hKI hxK)))
    (l₀ := l₀) (fun x _ => hsm x) fun x hx =>
      (hl.isSmoothedAt x).of_coordinatesIn_eq hε (hcast.comp he) hf
        ((hK.isOpen_compl.eventually_mem hx.2).mono fun y hy => hTS hy)
        ((isOpen_interior.eventually_mem hx.1).mono fun y hy => hl₀e (interior_subset hy))
  have hkl₀ : ∀ᶠ y in 𝓝ˢ (I.boundary M), extend f (k y) (0 : Fin _ → ℝ) =
      extend (Fin.castAdd S.numVertices ∘ e) (l y) 0 := by
    filter_upwards [hl₀, eventually_nhdsSet_iff_forall.2 fun x hx => hkl x (hBS.subset hx)]
      with y h1 h2
    rw [h2, hl₀e h1]
  obtain ⟨hΦC, k', hk', hkk', h2⟩ :=
    hSC.exists_areLinked_mapHomeomorph hε (hcard hSC) hf hBS hO hbdO hΦ hk
  have happ {n : ℕ} {e : Fin n → Fin N} (he : Injective e) (z : Fin n → ℝ) :
      extend (Fin.castAdd S.numVertices ∘ e) z (0 : Fin _ → ℝ) = Fin.append (extend e z 0) 0 :=
    (he.extend_comp hcast z 0).trans (Manifold.append_zero_eq_extend _).symm
  have hfol {T₀ : TriangulationB M} (hT₀ : T₀.IsOfClass I 1) {l : M → Fin T₀.numVertices → ℝ}
      (hl : T₀.IsSmoothed I ε l) {N₀ : ℕ} {e : Fin T₀.numVertices → Fin N₀} (he : Injective e) :
      ∀ x ∈ I.interior M,
        Manifold.FollowsAt I (coordinates T₀) e ε (fun y => extend e (l y) 0) x := fun x hx =>
    (hT₀.followsAt_of_isSmoothedAt hε hx ((hl.contMDiff x).of_le (by simp))
      (hl.isSmoothedAt x)).extend he
  have h1 := hT.areLinked_subdivision hS hε (hcard hT) (hcard hSC) hVT hI (hcast.comp he) hf hef
    (hfol hT hl (hcast.comp he)) (hfol hSC hk hf) hkl₀
  have h3 := hT'.areLinked_subdivision hS' (V := {w | e' w ∈ J}) hε (hcard hT') (hcard hΦC) hVT' hI'
    (hcast.comp he') hf hef' (hfol hT' hl' (hcast.comp he')) (hfol hΦC hk' hf) (by
      filter_upwards [hkk', hkl₀, hll'] with y h1 h2 h3
      rw [h1, h2, happ he, happ he', h3])
  refine .of_append (m := S.numVertices) ?_
  simpa only [happ he, happ he'] using h1.trans (h2.trans h3.symm)

end TriangulationB
