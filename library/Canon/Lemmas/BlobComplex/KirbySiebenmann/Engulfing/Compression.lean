/-
Compression of a two-dimensional complex into a subset.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Compressible
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Compression of a complex of dimension two

Let a finite simplicial complex of dimension two be mapped to a space such that each simplex is
mapped to `O` or to `U₀`, a part of `U`.  If points, paths and discs of `O` can be moved into `U`,
then the map can be deformed into `U`: simplex by simplex, in the order of their dimensions.

## Main results

* `KirbySiebenmann.exists_compression`: this deformation.
-/

open Set unitInterval

namespace KirbySiebenmann

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- A simplex has barycentric coordinates, and its proper faces lie where one of them vanishes. -/
theorem exists_barycentric {s : Finset E} {k : ℕ} (hs : s.card = k + 1)
    (hi : AffineIndependent ℝ ((↑) : s → E)) :
    ∃ e : stdSimplex ℝ (Fin (k + 1)) ≃ₜ convexHull ℝ (s : Set E),
      ∀ w, (∃ i, w.1 i = 0) ↔ ∃ t ⊂ s, (e w : E) ∈ convexHull ℝ (t : Set E) := by
  classical
  let v : Fin (k + 1) ≃ s := (s.equivFinOfCardEq hs).symm
  have hv : AffineIndependent ℝ fun i => (v i : E) := hi.comp_embedding v.toEmbedding
  let φ (w : Fin (k + 1) → ℝ) : E := ∑ i, w i • (v i : E)
  have hφ : Continuous φ := by fun_prop
  have key {w u : Fin (k + 1) → ℝ} (hw : ∑ i, w i = ∑ i, u i) (h : φ w = φ u) (i) : w i = u i := by
    have := affineIndependent_iff.1 hv Finset.univ (w - u) (by simp [hw])
      (by simpa [sub_smul, sub_eq_zero] using h) i (Finset.mem_univ i)
    simpa [sub_eq_zero] using this
  have hsum (f : E → E) : ∑ i, f (v i) = ∑ y ∈ s, f y := by
    rw [← s.sum_coe_sort, ← v.sum_comp]
  have hsum' (f : E → ℝ) : ∑ i, f (v i) = ∑ y ∈ s, f y := by
    rw [← s.sum_coe_sort, ← v.sum_comp]
  have hmem (w : stdSimplex ℝ (Fin (k + 1))) : φ w.1 ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => w.2.1 i) w.2.2
      fun i _ => subset_convexHull ℝ _ (v i).2
  have hbij : Function.Bijective fun w : stdSimplex ℝ (Fin (k + 1)) =>
      (⟨φ w.1, hmem w⟩ : convexHull ℝ (s : Set E)) := by
    refine ⟨fun w u h => Subtype.ext (funext (key (w.2.2.trans u.2.2.symm)
      (congrArg Subtype.val h))), fun x => ?_⟩
    obtain ⟨w, hw0, hw1, hw⟩ := Finset.mem_convexHull'.1 x.2
    refine ⟨⟨fun i => w (v i), fun i => hw0 _ (v i).2, (hsum' w).trans hw1⟩, Subtype.ext ?_⟩
    exact (hsum fun y => w y • y).trans hw
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ hbij)
    ((hφ.comp continuous_subtype_val).subtype_mk _), fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hw⟩
    refine ⟨s.erase (v i), Finset.erase_ssubset (v i).2, ?_⟩
    change φ w.1 ∈ _
    rw [show φ w.1 = ∑ j ∈ Finset.univ.erase i, w.1 j • (v j : E) by
      change ∑ i, w.1 i • (v i : E) = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hw, zero_smul, zero_add]]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => w.2.1 j) ?_ fun j hj =>
      subset_convexHull ℝ _ ?_
    · have := Finset.add_sum_erase Finset.univ w.1 (Finset.mem_univ i)
      rw [hw, zero_add] at this
      exact this.trans w.2.2
    · simpa [Subtype.val_injective.eq_iff] using hj
  · rintro ⟨t, ht, hw⟩
    change φ w.1 ∈ _ at hw
    obtain ⟨u, hu0, hu1, hu⟩ := Finset.mem_convexHull'.1 hw
    obtain ⟨y, hys, hyt⟩ := Finset.exists_of_ssubset ht
    have h := key (w := w.1) (u := fun i => if (v i : E) ∈ t then u (v i) else 0)
      (w.2.2.trans ?_) ?_ (v.symm ⟨y, hys⟩)
    · exact ⟨_, h.trans (by simp [hyt])⟩
    · rw [hsum' fun y => if y ∈ t then u y else 0, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 ht.1, hu1]
    · rw [← hu]
      change _ = ∑ i, (if (v i : E) ∈ t then u (v i) else 0) • (v i : E)
      rw [hsum fun y => (if y ∈ t then u y else 0) • y]
      simp_rw [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 ht.1]

/-- The time at which the simplices with `m` vertices have arrived. -/
private noncomputable def arrival (m : ℕ) : I := projIcc 0 1 zero_le_one (m / 3 : ℝ)

private theorem monotone_arrival : Monotone arrival := fun _ _ h => monotone_projIcc _ (by gcongr)

private theorem arrival_lt {m : ℕ} (h : m ≤ 2) : arrival m < arrival (m + 1) := by
  have hm : (m : ℝ) ≤ 2 := by exact_mod_cast h
  refine strictMonoOn_projIcc (zero_le_one' ℝ) (mem_Icc.2 ⟨by positivity, by linarith⟩)
    (mem_Icc.2 ⟨by positivity, by push_cast; linarith⟩) ?_
  push_cast
  linarith

private theorem arrival_le_one {m : ℕ} : arrival m ≤ 1 := le_one'

/-- The deformation over the faces that belong to a subcomplex `S`. -/
private theorem IsCompressible.exists_continuousOn {O U U₀ : Set Y} (h : IsCompressible O U)
    (hU₀ : U₀ ⊆ U) {K : Geometry.SimplicialComplex ℝ E} (hcard : ∀ s ∈ K.faces, s.card ≤ 3)
    {f : E → Y} (hf : ContinuousOn f K.space) (hOU : ∀ s ∈ K.faces,
      MapsTo f (convexHull ℝ (s : Set E)) U₀ ∨ MapsTo f (convexHull ℝ (s : Set E)) O) :
    ∀ S : Finset (Finset E), ↑S ⊆ K.faces → (∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S) →
      ∃ F : E × I → Y, ContinuousOn F ((⋃ s ∈ S, convexHull ℝ (s : Set E)) ×ˢ univ) ∧
        ∀ s ∈ S, ∀ x ∈ convexHull ℝ (s : Set E), F (x, 0) = f x ∧
          (MapsTo f (convexHull ℝ (s : Set E)) U₀ → ∀ t, F (x, t) = f x) ∧
          (MapsTo f (convexHull ℝ (s : Set E)) O → ∀ t, F (x, t) ∈ O) ∧
          ∀ t, arrival s.card ≤ t → F (x, t) ∈ U ∧ F (x, t) = F (x, arrival s.card) := by
  classical
  intro S
  induction hS : S.card generalizing S with
  | zero =>
    intro _ _
    obtain rfl := Finset.card_eq_zero.1 hS
    exact ⟨fun p => f p.1, by simp, by simp⟩
  | succ m ih =>
    intro hSK hdown
    obtain ⟨s, hs, hmax⟩ := S.exists_max_image Finset.card (Finset.card_pos.1 (by omega))
    have hsK := hSK hs
    -- the other faces form a subcomplex as well
    obtain ⟨F, hFc, hF⟩ := ih (S.erase s) (by rw [Finset.card_erase_of_mem hs]; omega)
      (fun t ht => hSK (Finset.mem_of_mem_erase ht)) fun t ht r hr hr0 => by
        refine Finset.mem_erase.2 ⟨?_, hdown t (Finset.mem_of_mem_erase ht) r hr hr0⟩
        rintro rfl
        exact Finset.ne_of_mem_erase ht
          (Finset.eq_of_subset_of_card_le hr (hmax t (Finset.mem_of_mem_erase ht))).symm
    set A := ⋃ t ∈ S.erase s, convexHull ℝ (t : Set E) with hA
    have hproper {t : Finset E} (ht : t ⊂ s) {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
        t ∈ S.erase s := by
      refine Finset.mem_erase.2 ⟨ht.ne, hdown s hs t ht.1 ?_⟩
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨x, hx⟩
    have hAs {x : E} (hx : x ∈ A) (hxs : x ∈ convexHull ℝ (s : Set E)) :
        ∃ t ⊂ s, x ∈ convexHull ℝ (t : Set E) := by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      refine ⟨s ∩ t, Finset.inter_subset_left.ssubset_of_ne fun e => ?_, ?_⟩
      · exact Finset.ne_of_mem_erase ht (Finset.eq_of_subset_of_card_le
          (Finset.inter_eq_left.1 e) (hmax t (Finset.mem_of_mem_erase ht))).symm
      · rw [Finset.coe_inter]
        exact K.inter_subset_convexHull hsK (hSK (Finset.mem_of_mem_erase ht)) ⟨hxs, hxt⟩
    -- it suffices to extend the deformation to the new face
    suffices ∃ G : E × I → Y, ContinuousOn G (convexHull ℝ (s : Set E) ×ˢ univ) ∧
        (∀ x ∈ convexHull ℝ (s : Set E), x ∈ A → ∀ t, G (x, t) = F (x, t)) ∧
        ∀ x ∈ convexHull ℝ (s : Set E), G (x, 0) = f x ∧
          (MapsTo f (convexHull ℝ (s : Set E)) U₀ → ∀ t, G (x, t) = f x) ∧
          (MapsTo f (convexHull ℝ (s : Set E)) O → ∀ t, G (x, t) ∈ O) ∧
          ∀ t, arrival s.card ≤ t → G (x, t) ∈ U ∧ G (x, t) = G (x, arrival s.card) by
      obtain ⟨G, hGc, hGF, hG⟩ := this
      have hU : ⋃ t ∈ S, convexHull ℝ (t : Set E) = convexHull ℝ (s : Set E) ∪ A := by
        rw [← Finset.insert_erase hs, Finset.set_biUnion_insert]
      have hclosed (t : Finset E) : IsClosed (convexHull ℝ (t : Set E)) :=
        (t.finite_toSet.isCompact_convexHull ℝ).isClosed
      let F' (p : E × I) : Y := if p.1 ∈ convexHull ℝ (s : Set E) then G p else F p
      have hs' {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) (t : I) : F' (x, t) = G (x, t) :=
        if_pos hx
      have hA' {x : E} (hx : x ∈ A) (t : I) : F' (x, t) = F (x, t) := by
        by_cases hxs : x ∈ convexHull ℝ (s : Set E)
        · rw [hs' hxs, hGF x hxs hx]
        · exact if_neg hxs
      refine ⟨F', ?_, fun t ht x hx => ?_⟩
      · rw [hU, union_prod]
        refine ContinuousOn.union_of_isClosed (hGc.congr fun p hp => hs' hp.1 p.2)
          (hFc.congr fun p hp => hA' hp.1 p.2) ((hclosed s).prod isClosed_univ) ?_
        exact (isClosed_biUnion_finset fun t _ => hclosed t).prod isClosed_univ
      · by_cases hts : t = s
        · subst hts
          simpa only [hs' hx] using hG x hx
        · have ht' := Finset.mem_erase.2 ⟨hts, ht⟩
          simpa only [hA' (mem_biUnion (x := t) ht' hx)] using hF t ht' x hx
    by_cases hUs : MapsTo f (convexHull ℝ (s : Set E)) U₀
    · refine ⟨fun p => f p.1, ?_, fun x hx hxA t => ?_, fun x hx => ?_⟩
      · exact (hf.mono (K.convexHull_subset_space hsK)).comp continuousOn_fst fun p hp => hp.1
      · obtain ⟨r, hr, hxr⟩ := hAs hxA hx
        exact ((hF r (hproper hr hxr) x hxr).2.1
          (hUs.mono_left (convexHull_mono (Finset.coe_subset.2 hr.1))) t).symm
      · exact ⟨rfl, fun _ _ => rfl, fun hO _ => hO hx, fun _ _ => ⟨hU₀ (hUs hx), rfl⟩⟩
    · have hOs := (hOU s hsK).resolve_left hUs
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (K.nonempty_of_mem_faces hsK).card_ne_zero
      obtain ⟨e, he⟩ := exists_barycentric hk (K.indep hsK)
      have hk2 : k ≤ 2 := by have := hcard s hsK; omega
      have hb (w : {w : stdSimplex ℝ (Fin (k + 1)) | ∃ i, w.1 i = 0}) :
          ∃ r ∈ S.erase s, r ⊂ s ∧ (e w.1 : E) ∈ convexHull ℝ (r : Set E) := by
        obtain ⟨r, hr, hw⟩ := (he w.1).1 w.2
        exact ⟨r, hproper hr hw, hr, hw⟩
      obtain ⟨G, hGO, hG0, hGF, hG1⟩ := h.exists_extension hk2
        ⟨fun w => f (e w), hf.comp_continuous (by fun_prop) fun w =>
          K.convexHull_subset_space hsK (e w).2⟩ (fun w => hOs (e w).2)
        ⟨fun p => F (e p.1.1, p.2), hFc.comp_continuous (by fun_prop) fun p => by
          obtain ⟨r, hr, -, hw⟩ := hb p.1
          exact ⟨mem_biUnion (x := r) hr hw, mem_univ _⟩⟩
        (fun p => by
          obtain ⟨r, hr, hrs, hw⟩ := hb p.1
          exact (hF r hr _ hw).2.2.1
            (hOs.mono_left (convexHull_mono (Finset.coe_subset.2 hrs.1))) p.2)
        (fun w => by
          obtain ⟨r, hr, -, hw⟩ := hb w
          exact (hF r hr _ hw).1) (arrival_lt hk2) fun w t ht => by
          obtain ⟨r, hr, hrs, hw⟩ := hb w
          have hle : arrival r.card ≤ arrival k :=
            monotone_arrival (by have := Finset.card_lt_card hrs; omega)
          have h1 := (hF r hr _ hw).2.2.2 t (hle.trans ht)
          have h2 := (hF r hr _ hw).2.2.2 _ hle
          exact ⟨h1.1, h1.2.trans h2.2.symm⟩
      refine ⟨fun p => if hp : p.1 ∈ convexHull ℝ (s : Set E) then G (e.symm ⟨p.1, hp⟩, p.2)
        else F p, ?_, fun x hx hxA t => ?_, fun x hx => ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.congr (f := fun p : ↥(convexHull ℝ (s : Set E) ×ˢ (univ : Set I)) =>
          G (e.symm ⟨p.1.1, p.2.1⟩, p.1.2)) (by fun_prop) fun p => ?_
        simp only [domRestrict_apply, dif_pos p.2.1]
      · have := (he (e.symm ⟨x, hx⟩)).2 (by rw [e.apply_symm_apply]; exact hAs hxA hx)
        simp only [dif_pos hx]
        rw [hGF ⟨_, this⟩]
        simp
      · simp only [dif_pos hx, hG0, hk]
        refine ⟨by simp, fun hU => absurd hU hUs, fun _ t => hGO _, fun t ht => hG1 _ t ht⟩

/-- **Compression.**  A finite complex of dimension two is moved into `U`.  The simplices in `U₀`
stay fixed, and those in `O` move in `O`. -/
theorem exists_compression {O U U₀ : Set Y} (hOU : IsCompressible O U) (hU₀ : U₀ ⊆ U)
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) (hcard : ∀ s ∈ K.faces, s.card ≤ 3)
    (f : C(K.space, Y)) (hf : ∀ s ∈ K.faces,
      f '' {x | x.1 ∈ convexHull ℝ (s : Set E)} ⊆ U₀ ∨
        f '' {x | x.1 ∈ convexHull ℝ (s : Set E)} ⊆ O) :
    ∃ F : C(I × K.space, Y), (∀ x, F (0, x) = f x) ∧ (∀ x, F (1, x) ∈ U) ∧
      ∀ s ∈ K.faces,
        (f '' {x | x.1 ∈ convexHull ℝ (s : Set E)} ⊆ U₀ →
          ∀ t, ∀ x : K.space, x.1 ∈ convexHull ℝ (s : Set E) → F (t, x) = f x) ∧
        (f '' {x | x.1 ∈ convexHull ℝ (s : Set E)} ⊆ O →
          ∀ t, ∀ x : K.space, x.1 ∈ convexHull ℝ (s : Set E) → F (t, x) ∈ O) := by
  classical
  rcases isEmpty_or_nonempty K.space with hE | ⟨⟨x₀⟩⟩
  · exact ⟨⟨fun p => hE.elim p.2, continuous_of_const fun p => hE.elim p.2⟩, fun x => hE.elim x,
      fun x => hE.elim x, fun s hs => ⟨fun _ _ x => hE.elim x, fun _ _ x => hE.elim x⟩⟩
  let g (x : E) : Y := if hx : x ∈ K.space then f ⟨x, hx⟩ else f x₀
  have hg (x : K.space) : g x = f x := dif_pos x.2
  have hgc : ContinuousOn g K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun x => (hg x).symm
  have hmaps {s : Finset E} (hs : s ∈ K.faces) (A : Set Y) :
      MapsTo g (convexHull ℝ (s : Set E)) A ↔
        f '' {x | x.1 ∈ convexHull ℝ (s : Set E)} ⊆ A := by
    rw [image_subset_iff]
    refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · rw [mem_preimage, ← hg]
      exact h hx
    · have := h (a := ⟨x, K.convexHull_subset_space hs hx⟩) hx
      rwa [mem_preimage, ← hg] at this
  obtain ⟨F, hFc, hF⟩ := hOU.exists_continuousOn hU₀ hcard hgc
    (fun s hs => (hf s hs).imp (hmaps hs _).2 (hmaps hs _).2) hK.toFinset
    (fun s hs => hK.mem_toFinset.1 hs) fun s hs t hts ht => hK.mem_toFinset.2
      (K.down_closed (hK.mem_toFinset.1 hs) hts ht)
  have hspace : ⋃ s ∈ hK.toFinset, convexHull ℝ (s : Set E) = K.space := by
    simp [Geometry.SimplicialComplex.space]
  rw [hspace] at hFc
  refine ⟨⟨fun p => F (p.2, p.1), hFc.comp_continuous (by fun_prop) fun p =>
    ⟨p.2.2, mem_univ _⟩⟩, fun x => ?_, fun x => ?_, fun s hs => ⟨fun h t x hx => ?_,
      fun h t x hx => ?_⟩⟩
  · obtain ⟨s, hs, hx⟩ := K.mem_space_iff.1 x.2
    exact (hF s (hK.mem_toFinset.2 hs) x hx).1.trans (hg x)
  · obtain ⟨s, hs, hx⟩ := K.mem_space_iff.1 x.2
    exact ((hF s (hK.mem_toFinset.2 hs) x hx).2.2.2 1 arrival_le_one).1
  · exact ((hF s (hK.mem_toFinset.2 hs) x hx).2.1 ((hmaps hs _).2 h) t).trans (hg x)
  · exact (hF s (hK.mem_toFinset.2 hs) x hx).2.2.1 ((hmaps hs _).2 h) t

end KirbySiebenmann
