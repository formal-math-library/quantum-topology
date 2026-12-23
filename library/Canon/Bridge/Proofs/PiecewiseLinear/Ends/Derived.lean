/-
Derived subdivisions at chosen centres.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# Derived subdivisions at chosen centres

With a point chosen in each open face of a complex, the chains of faces are the faces of a
subdivision.  The function which is affine on the old faces is affine on the new ones, and at the
new vertex in a face it may be given the sign of any vertex of that face, so a signed subdivision
gives signed subdivisions with the same regions.

## Main definitions and results

* `Canon.Ends.IsCentreMap`: a point in each open face.
* `Canon.Ends.derived`: the derived subdivision at such points.
* `Canon.Ends.levelSet_derived`: it keeps the level.
* `Canon.Ends.exists_centres`: centres of given signs.
* `Canon.Ends.IsSignedSubdivision.derived`: the derived signed subdivision.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K₀ K : SimplicialComplex ℝ E} {c : Finset E → E} {v : E} {P : E → ℝ}

/-- A point in each open face. -/
def IsCentreMap (K : SimplicialComplex ℝ E) (c : Finset E → E) : Prop :=
  ∀ s ∈ K.faces, c s ∈ openFace s

/-- Faces any two of which are comparable. -/
def IsFaceChain (K : SimplicialComplex ℝ E) (C : Finset (Finset E)) : Prop :=
  (∀ s ∈ C, s ∈ K.faces) ∧ ∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s

omit [DecidableEq E] in
/-- Part of a chain is a chain. -/
theorem IsFaceChain.mono {C D : Finset (Finset E)} (h : IsFaceChain K C) (hD : D ⊆ C) :
    IsFaceChain K D :=
  ⟨fun s hs ↦ h.1 s (hD hs), fun s hs t ht ↦ h.2 s (hD hs) t (hD ht)⟩

omit [DecidableEq E] in
/-- A chain has a face which contains all its faces. -/
theorem IsFaceChain.exists_top {C : Finset (Finset E)} (h : IsFaceChain K C) (hne : C.Nonempty) :
    ∃ t ∈ C, ∀ s ∈ C, s ⊆ t := by
  obtain ⟨t, ht, hmax⟩ := C.exists_max_image Finset.card hne
  exact ⟨t, ht, fun s hs ↦ (h.2 s hs t ht).elim id fun hts ↦
    (Finset.eq_of_subset_of_card_le hts (hmax s hs)).ge⟩

omit [DecidableEq E] in
/-- Different faces have different centres. -/
theorem IsCentreMap.injOn (hc : IsCentreMap K c) : InjOn c K.faces :=
  fun _ hs _ ht h ↦ face_eq_of_mem_openFace hs ht (hc _ hs) (h ▸ hc _ ht)

omit [DecidableEq E] in
/-- The centre of a vertex is the vertex. -/
theorem IsCentreMap.apply_singleton (hc : IsCentreMap K c) {x : E}
    (hx : ({x} : Finset E) ∈ K.faces) : c {x} = x := by
  simpa [openFace_singleton] using hc _ hx

omit [DecidableEq E] in
/-- A combination of centres of faces in one face lies there, its coordinates being the
combination of theirs. -/
theorem IsCentreMap.bary_sum (hc : IsCentreMap K c) {C : Finset (Finset E)} {t : Finset E}
    (ht : t ∈ K.faces) (hC : ∀ s ∈ C, s ∈ K.faces ∧ s ⊆ t) {l : Finset E → ℝ}
    (hl : ∀ s ∈ C, 0 ≤ l s) (hl1 : ∑ s ∈ C, l s = 1) :
    ∑ s ∈ C, l s • c s ∈ convexHull ℝ (t : Set E) ∧
      ∀ x, bary K x (∑ s ∈ C, l s • c s) = ∑ s ∈ C, l s * bary K x (c s) := by
  classical
  have hct : ∀ s ∈ C, c s ∈ convexHull ℝ (t : Set E) := fun s hs ↦
    convexHull_mono (Finset.coe_subset.2 (hC s hs).2)
      (openFace_subset_convexHull s (hc s (hC s hs).1))
  refine ⟨(convex_convexHull ℝ _).sum_mem hl hl1 hct, fun x ↦ ?_⟩
  have hrep : ∑ s ∈ C, l s • c s = ∑ w ∈ t, (∑ s ∈ C, l s * bary K w (c s)) • w := by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [← Finset.smul_sum, (bary_spec ht (hct s hs)).2.2.2]
  have hsum : ∑ w ∈ t, ∑ s ∈ C, l s * bary K w (c s) = 1 := by
    rw [Finset.sum_comm, ← hl1]
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [← Finset.mul_sum, (bary_spec ht (hct s hs)).2.2.1, mul_one]
  rw [hrep, bary_eq ht (fun w _ ↦ Finset.sum_nonneg fun s hs ↦
    mul_nonneg (hl s hs) ((bary_spec ht (hct s hs)).1 w)) hsum]
  split_ifs with hx
  · rfl
  · exact (Finset.sum_eq_zero fun s hs ↦ by
      rw [(bary_spec ht (hct s hs)).2.1 x hx, mul_zero]).symm

omit [DecidableEq E] in
/-- The weights on a chain are determined by the coordinates of their combination. -/
theorem IsCentreMap.weights_ext (hc : IsCentreMap K c) {F : Finset (Finset E)}
    (hF : ∀ s ∈ F, s ∈ K.faces) {l m : Finset E → ℝ} (hl : ∀ s ∈ F, 0 ≤ l s)
    (hm : ∀ s ∈ F, 0 ≤ m s)
    (hlc : ∀ s ∈ F, ∀ t ∈ F, l s ≠ 0 → l t ≠ 0 → s ⊆ t ∨ t ⊆ s)
    (hmc : ∀ s ∈ F, ∀ t ∈ F, m s ≠ 0 → m t ≠ 0 → s ⊆ t ∨ t ⊆ s)
    (h : ∀ x, ∑ s ∈ F, l s * bary K x (c s) = ∑ s ∈ F, m s * bary K x (c s)) :
    ∀ s ∈ F, l s = m s := by
  classical
  induction hn : (F.filter (l · ≠ 0)).card + (F.filter (m · ≠ 0)).card using Nat.strong_induction_on
    generalizing l m with
  | _ n ih =>
  subst hn
  have hnn : ∀ s ∈ F, ∀ x, 0 ≤ bary K x (c s) := fun s hs ↦
    (bary_spec (hF s hs) (openFace_subset_convexHull s (hc s (hF s hs)))).1
  -- the largest face in use is the same for both
  have htop : ∀ {l m : Finset E → ℝ}, (∀ s ∈ F, 0 ≤ l s) → (∀ s ∈ F, 0 ≤ m s) →
      (∀ s ∈ F, ∀ t ∈ F, m s ≠ 0 → m t ≠ 0 → s ⊆ t ∨ t ⊆ s) →
      (∀ x, ∑ s ∈ F, l s * bary K x (c s) = ∑ s ∈ F, m s * bary K x (c s)) →
      ∀ s ∈ F, l s ≠ 0 → ∃ t ∈ F, m t ≠ 0 ∧ s ⊆ t ∧ ∀ r ∈ F, m r ≠ 0 → r ⊆ t := by
    intro l m hl hm hmc h s hs hls
    have key : ∀ x ∈ s, ∃ r ∈ F, m r ≠ 0 ∧ x ∈ r := fun x hx ↦ by
      by_contra! hno
      have h0 : ∑ r ∈ F, m r * bary K x (c r) = 0 := Finset.sum_eq_zero fun r hr ↦ by
        by_cases hmr : m r = 0
        · simp [hmr]
        · rw [(bary_spec (hF r hr) (openFace_subset_convexHull r (hc r (hF r hr)))).2.1 x
            (hno r hr hmr), mul_zero]
      rw [← h] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
        mul_nonneg (hl r hr) (hnn r hr x)).1 h0 s hs
      exact hls ((mul_eq_zero.1 this).resolve_right
        ((bary_pos_iff (hF s hs) (hc s (hF s hs)) x).2 hx).ne')
    obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces (hF s hs)
    obtain ⟨r, hr, hmr, -⟩ := key x hx
    obtain ⟨t, ht, hmax⟩ := (F.filter (m · ≠ 0)).exists_max_image Finset.card
      ⟨r, Finset.mem_filter.2 ⟨hr, hmr⟩⟩
    obtain ⟨ht, hmt⟩ := Finset.mem_filter.1 ht
    have hle : ∀ r ∈ F, m r ≠ 0 → r ⊆ t := fun r hr hmr ↦ (hmc r hr t ht hmr hmt).elim id fun h ↦
      (Finset.eq_of_subset_of_card_le h (hmax r (Finset.mem_filter.2 ⟨hr, hmr⟩))).ge
    exact ⟨t, ht, hmt, fun y hy ↦ by
      obtain ⟨r, hr, hmr, hyr⟩ := key y hy
      exact hle r hr hmr hyr, hle⟩
  by_cases hne : ∀ s ∈ F, l s = 0
  · intro s hs
    by_contra hms
    rw [hne s hs] at hms
    obtain ⟨t, ht, hlt, -, -⟩ := htop hm hl hlc (fun x ↦ (h x).symm) s hs (Ne.symm hms)
    exact hlt (hne t ht)
  push Not at hne
  obtain ⟨s, hs, hls⟩ := hne
  obtain ⟨t, ht, hmt, -, hmle⟩ := htop hl hm hmc h s hs hls
  obtain ⟨t', ht', hlt', htt', hlle⟩ := htop hm hl hlc (fun x ↦ (h x).symm) t ht hmt
  obtain ⟨t'', ht'', hmt'', ht't'', -⟩ := htop hl hm hmc h t' ht' hlt'
  obtain rfl : t = t' := htt'.antisymm (ht't''.trans (hmle t'' ht'' hmt''))
  -- take away what the two have in common there
  set a := min (l t) (m t)
  have ha : 0 < a := lt_min ((hl t ht).lt_of_ne' hlt') ((hm t ht).lt_of_ne' hmt)
  let l' : Finset E → ℝ := Function.update l t (l t - a)
  let m' : Finset E → ℝ := Function.update m t (m t - a)
  have hsupp : ∀ (f : Finset E → ℝ), f t ≠ 0 → ∀ r, Function.update f t (f t - a) r ≠ 0 →
      f r ≠ 0 := fun f hf r hr ↦ by
    rcases eq_or_ne r t with rfl | hrt
    · exact hf
    · rwa [Function.update_of_ne hrt] at hr
  have hval : ∀ (f : Finset E → ℝ), ∀ x, ∑ r ∈ F, Function.update f t (f t - a) r *
      bary K x (c r) = ∑ r ∈ F, f r * bary K x (c r) - a * bary K x (c t) := fun f x ↦ by
    rw [← Finset.add_sum_erase F _ ht, ← Finset.add_sum_erase F _ ht, Function.update_self,
      Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]]
    ring
  have hrec := @ih _ ?_ l' m' (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (fun r hr r' hr' h1 h2 ↦ hlc r hr r' hr' (hsupp l hlt' r h1) (hsupp l hlt' r' h2))
    (fun r hr r' hr' h1 h2 ↦ hmc r hr r' hr' (hsupp m hmt r h1) (hsupp m hmt r' h2))
    (fun x ↦ by simp only [l', m', hval, h x]) rfl
  · intro r hr
    have := hrec r hr
    rcases eq_or_ne r t with rfl | hrt
    · simpa [l', m'] using this
    · simpa [l', m', Function.update_of_ne hrt] using this
  · have hsub : ∀ (f : Finset E → ℝ), f t ≠ 0 →
        F.filter (Function.update f t (f t - a) · ≠ 0) ⊆ F.filter (f · ≠ 0) := fun f hf r hr ↦
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1, hsupp f hf r (Finset.mem_filter.1 hr).2⟩
    rcases min_cases (l t) (m t) with ⟨he, -⟩ | ⟨he, -⟩
    · refine Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (hsub l hlt')).2
          ⟨t, Finset.mem_filter.2 ⟨ht, hlt'⟩, ?_⟩)) (Finset.card_le_card (hsub m hmt))
      simp [a, he]
    · refine Nat.add_lt_add_of_le_of_lt (Finset.card_le_card (hsub l hlt')) (Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (hsub m hmt)).2
          ⟨t, Finset.mem_filter.2 ⟨ht, hmt⟩, ?_⟩))
      simp [a, he]
  · rcases eq_or_ne r t with rfl | hrt
    · simp [l', a]
    · simpa [l', Function.update_of_ne hrt] using hl r hr
  · rcases eq_or_ne r t with rfl | hrt
    · simp [m', a]
    · simpa [m', Function.update_of_ne hrt] using hm r hr

omit [DecidableEq E] in
/-- The centres of a chain are affinely independent. -/
theorem IsCentreMap.weights_eq_zero (hc : IsCentreMap K c) {C : Finset (Finset E)}
    (hC : IsFaceChain K C) {a : Finset E → ℝ} (ha : ∑ s ∈ C, a s = 0)
    (hac : ∑ s ∈ C, a s • c s = 0) : ∀ s ∈ C, a s = 0 := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨t, ht, hle⟩ := hC.exists_top hne
  have hct : ∀ s ∈ C, c s ∈ convexHull ℝ (t : Set E) := fun s hs ↦
    convexHull_mono (Finset.coe_subset.2 (hle s hs))
      (openFace_subset_convexHull s (hc s (hC.1 s hs)))
  have key : ∀ x, ∑ s ∈ C, a s * bary K x (c s) = 0 := by
    intro x
    by_cases hx : x ∈ t
    · refine weights_unique (K.indep (hC.1 t ht))
        (w := fun y ↦ ∑ s ∈ C, a s * bary K y (c s)) (w' := 0) ?_ ?_ x hx
      · rw [Finset.sum_comm, Finset.sum_congr rfl fun s hs ↦ by
          rw [← Finset.mul_sum, (bary_spec (hC.1 t ht) (hct s hs)).2.2.1, mul_one]]
        simp [ha]
      · simp only [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun s hs ↦ by
          rw [← Finset.smul_sum, (bary_spec (hC.1 t ht) (hct s hs)).2.2.2]]
        simp [hac]
    · exact Finset.sum_eq_zero fun s hs ↦ by
        rw [(bary_spec (hC.1 t ht) (hct s hs)).2.1 x hx, mul_zero]
  have hext := hc.weights_ext hC.1 (l := fun s ↦ max (a s) 0) (m := fun s ↦ max (-a s) 0)
    (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _)
    (fun s hs r hr _ _ ↦ hC.2 s hs r hr) (fun s hs r hr _ _ ↦ hC.2 s hs r hr) fun x ↦ by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) (key x)
      rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  intro s hs
  have := hext s hs
  have h := max_zero_sub_max_neg_zero_eq_self (a s)
  linarith

/-- A point of the hull of the centres of a chain as a combination of them. -/
theorem IsCentreMap.exists_weights (hc : IsCentreMap K c) {C : Finset (Finset E)}
    (hC : ∀ s ∈ C, s ∈ K.faces) {y : E} (hy : y ∈ convexHull ℝ (C.image c : Set E)) :
    ∃ l : Finset E → ℝ, (∀ s, 0 ≤ l s) ∧ (∀ s, s ∉ C → l s = 0) ∧ ∑ s ∈ C, l s = 1 ∧
      ∑ s ∈ C, l s • c s = y := by
  obtain ⟨w, hw, hw1, hwy⟩ := Finset.mem_convexHull'.1 hy
  have hinj : Set.InjOn c C := hc.injOn.mono hC
  rw [Finset.sum_image hinj] at hw1 hwy
  refine ⟨fun s ↦ if s ∈ C then w (c s) else 0, fun s ↦ ?_, fun s hs ↦ if_neg hs, ?_, ?_⟩
  · dsimp only
    split_ifs with hs
    · exact hw _ (Finset.mem_image_of_mem c hs)
    · exact le_rfl
  · rw [← hw1]
    exact Finset.sum_congr rfl fun s hs ↦ if_pos hs
  · rw [← hwy]
    exact Finset.sum_congr rfl fun s hs ↦ by dsimp only; rw [if_pos hs]

/-- The derived subdivision at the centres. -/
def derived (K : SimplicialComplex ℝ E) (c : Finset E → E) (hc : IsCentreMap K c) :
    SimplicialComplex ℝ E where
  faces := {x | ∃ C, IsFaceChain K C ∧ C.Nonempty ∧ C.image c = x}
  isRelLowerSet_faces := by
    rintro x ⟨C, hC, hne, rfl⟩
    refine ⟨hne.image c, fun y hy hyne ↦ ⟨C.filter (c · ∈ y), hC.mono (Finset.filter_subset _ _),
      ?_, ?_⟩⟩
    · obtain ⟨z, hz⟩ := hyne
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hy hz)
      exact ⟨s, Finset.mem_filter.2 ⟨hs, hz⟩⟩
    · ext z
      simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨s, ⟨_, hz⟩, he⟩ ↦ he ▸ hz, fun hz ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hy hz)
        exact ⟨s, ⟨hs, hz⟩, rfl⟩⟩
  indep := by
    rintro x ⟨C, hC, -, rfl⟩
    refine affineIndependent_iff.2 fun s w hw hwp i hi ↦ ?_
    let a : Finset E → ℝ := fun t ↦
      if h : c t ∈ C.image c then (if ⟨c t, h⟩ ∈ s then w ⟨c t, h⟩ else 0) else 0
    let b : E → ℝ := fun y ↦
      if h : y ∈ C.image c then (if ⟨y, h⟩ ∈ s then w ⟨y, h⟩ else 0) else 0
    have hinj : Set.InjOn c C := hc.injOn.mono hC.1
    have hb : ∀ y : ↥(C.image c), b y = if y ∈ s then w y else 0 := fun y ↦ dif_pos y.2
    have h1 : ∑ t ∈ C, a t = 0 := by
      rw [show ∑ t ∈ C, a t = ∑ y ∈ C.image c, b y from
        (Finset.sum_image (f := b) hinj).symm, ← Finset.sum_coe_sort]
      simp only [hb, Finset.sum_ite_mem, Finset.univ_inter, hw]
    have h2 : ∑ t ∈ C, a t • c t = 0 := by
      rw [show ∑ t ∈ C, a t • c t = ∑ y ∈ C.image c, b y • y from
        (Finset.sum_image (f := fun y ↦ b y • y) hinj).symm, ← Finset.sum_coe_sort]
      simp only [hb, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, hwp]
    obtain ⟨t, ht, hti⟩ := Finset.mem_image.1 i.2
    have := hc.weights_eq_zero hC h1 h2 t ht
    simp only [a, hti, i.2, dif_pos, hi, if_true] at this
    exact this
  inter_subset_convexHull := by
    rintro x x' ⟨C, hC, -, rfl⟩ ⟨D, hD, -, rfl⟩ y ⟨hyC, hyD⟩
    obtain ⟨l, hl, hl0, hl1, hly⟩ := hc.exists_weights hC.1 hyC
    obtain ⟨m, hm, hm0, hm1, hmy⟩ := hc.exists_weights hD.1 hyD
    have hext := hc.weights_ext (F := C ∪ D)
      (fun s hs ↦ (Finset.mem_union.1 hs).elim (hC.1 s) (hD.1 s))
      (fun s _ ↦ hl s) (fun s _ ↦ hm s)
      (fun s _ t _ hs ht ↦ hC.2 s (by_contra fun h ↦ hs (hl0 s h)) t
        (by_contra fun h ↦ ht (hl0 t h)))
      (fun s _ t _ hs ht ↦ hD.2 s (by_contra fun h ↦ hs (hm0 s h)) t
        (by_contra fun h ↦ ht (hm0 t h))) ?_
    · have hout : ∀ s ∈ C, s ∉ C ∩ D → l s = 0 := fun s hs hs' ↦ by
        rw [hext s (Finset.mem_union_left D hs),
          hm0 s fun h ↦ hs' (Finset.mem_inter.2 ⟨hs, h⟩)]
      have h1' : ∑ s ∈ C ∩ D, l s = 1 := by
        rw [Finset.sum_subset Finset.inter_subset_left hout, hl1]
      rw [← hly, ← Finset.sum_subset Finset.inter_subset_left fun s hs hs' ↦ by
        rw [hout s hs hs', zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun s _ ↦ hl s) h1' fun s hs ↦
        subset_convexHull ℝ _ ?_
      obtain ⟨h, h'⟩ := Finset.mem_inter.1 hs
      exact ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem c h),
        Finset.mem_coe.2 (Finset.mem_image_of_mem c h')⟩
    · intro z
      rw [← Finset.sum_subset Finset.subset_union_left (fun s _ hs ↦ by rw [hl0 s hs, zero_mul]),
        ← Finset.sum_subset Finset.subset_union_right (fun s _ hs ↦ by rw [hm0 s hs, zero_mul])]
      obtain ⟨t, ht, hlt⟩ := hC.exists_top (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
      obtain ⟨t', ht', hmt⟩ := hD.exists_top (Finset.nonempty_of_sum_ne_zero (hm1 ▸ one_ne_zero))
      rw [← (hc.bary_sum (hC.1 t ht) (fun s hs ↦ ⟨hC.1 s hs, hlt s hs⟩) (fun s _ ↦ hl s) hl1).2,
        ← (hc.bary_sum (hD.1 t' ht') (fun s hs ↦ ⟨hD.1 s hs, hmt s hs⟩) (fun s _ ↦ hm s) hm1).2,
        hly, hmy]

variable {hc : IsCentreMap K c}

/-- The faces of the derived subdivision. -/
theorem mem_derived {x : Finset E} :
    x ∈ (derived K c hc).faces ↔ ∃ C, IsFaceChain K C ∧ C.Nonempty ∧ C.image c = x :=
  Iff.rfl

/-- The vertices of the derived subdivision. -/
theorem singleton_mem_derived {x : E} :
    ({x} : Finset E) ∈ (derived K c hc).faces ↔ ∃ s ∈ K.faces, c s = x := by
  refine ⟨fun ⟨C, hC, ⟨s, hs⟩, h⟩ ↦ ⟨s, hC.1 s hs,
    Finset.mem_singleton.1 (h ▸ Finset.mem_image_of_mem c hs)⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  exact ⟨{s}, ⟨by simpa using hs, by simp⟩, Finset.singleton_nonempty s,
    Finset.image_singleton c s⟩

/-- The centres of two comparable faces make a face. -/
theorem pair_mem_derived {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hst : s ⊆ t ∨ t ⊆ s) : ({c s, c t} : Finset E) ∈ (derived K c hc).faces :=
  ⟨{s, t}, ⟨by simp [hs, ht], by simp [hst, hst.symm]⟩, Finset.insert_nonempty _ _,
    by simp [Finset.image_insert]⟩

/-- The derived subdivision is finite. -/
theorem finite_derived (hK : K.faces.Finite) : (derived K c hc).faces.Finite := by
  refine ((hK.toFinset.image c).powerset.finite_toSet).subset ?_
  rintro x ⟨C, hC, -, rfl⟩
  exact Finset.mem_powerset.2 (Finset.image_subset_image fun s hs ↦ hK.mem_toFinset.2 (hC.1 s hs))

/-- A chain reaches each point. -/
theorem exists_chain_mem_convexHull (hc : IsCentreMap K c) {t : Finset E} (ht : t ∈ K.faces)
    {y : E} (hy : y ∈ openFace t) :
    ∃ C, IsFaceChain K C ∧ C.Nonempty ∧ (∀ s ∈ C, s ⊆ t) ∧
      y ∈ convexHull ℝ (C.image c : Set E) := by
  induction hn : t.card using Nat.strong_induction_on generalizing t y with
  | _ n ih =>
  subst hn
  have hy' := openFace_subset_convexHull t hy
  obtain ⟨-, -, hBsum, hBy⟩ := bary_spec ht hy'
  obtain ⟨-, -, hbsum, hbc⟩ := bary_spec ht (openFace_subset_convexHull t (hc t ht))
  have hbpos : ∀ x ∈ t, 0 < bary K x (c t) := fun x hx ↦ (bary_pos_iff ht (hc t ht) x).2 hx
  obtain ⟨x₀, hx₀, hmin⟩ := t.exists_min_image (fun x ↦ bary K x y / bary K x (c t))
    (K.nonempty_of_mem_faces ht)
  set r := bary K x₀ y / bary K x₀ (c t) with hr
  have hr0 : 0 ≤ r := div_nonneg ((bary_spec ht hy').1 x₀) (hbpos x₀ hx₀).le
  have hle : ∀ x ∈ t, r * bary K x (c t) ≤ bary K x y := fun x hx ↦
    (le_div_iff₀ (hbpos x hx)).1 (hmin x hx)
  have hr1 : r ≤ 1 := by
    have := Finset.sum_le_sum hle
    rwa [← Finset.mul_sum, hbsum, hBsum, mul_one] at this
  rcases hr1.eq_or_lt with hr1 | hr1
  · refine ⟨{t}, ⟨by simpa using ht, by simp⟩, Finset.singleton_nonempty t, by simp, ?_⟩
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by rw [← Finset.mul_sum, hbsum, hBsum, hr1,
      one_mul])
    have : y = c t := by
      rw [← hBy, ← hbc]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [← heq x hx, hr1, one_mul]
    simp [this]
  set y' := ∑ x ∈ t, ((bary K x y - r * bary K x (c t)) / (1 - r)) • x with hy'def
  have hsum' : ∑ x ∈ t, (bary K x y - r * bary K x (c t)) / (1 - r) = 1 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hbsum, hBsum, mul_one]
    exact div_self (by linarith)
  have hzero : (bary K x₀ y - r * bary K x₀ (c t)) / (1 - r) = 0 := by
    rw [hr, div_mul_cancel₀ _ (hbpos x₀ hx₀).ne', sub_self, zero_div]
  have hy'mem : y' ∈ convexHull ℝ (t.erase x₀ : Set E) := by
    refine Finset.mem_convexHull'.2 ⟨fun x ↦ (bary K x y - r * bary K x (c t)) / (1 - r),
      fun x hx ↦ div_nonneg (sub_nonneg.2 (hle x (Finset.mem_of_mem_erase hx))) (by linarith),
      ?_, ?_⟩
    · rw [Finset.sum_erase t hzero, hsum']
    · exact Finset.sum_erase t (by dsimp only; rw [hzero, zero_smul])
  obtain ⟨u, hut, hune, hyu⟩ := exists_mem_openFace hy'mem
  have hut' : u ⊆ t := hut.trans (Finset.erase_subset x₀ t)
  have hu : u ∈ K.faces := K.down_closed ht hut' hune
  obtain ⟨C, hC, -, hCu, hyC⟩ := ih u.card ((Finset.card_le_card hut).trans_lt
    (Finset.card_erase_lt_of_mem hx₀)) hu hyu rfl
  refine ⟨insert t C, ⟨?_, ?_⟩, Finset.insert_nonempty _ _, ?_, ?_⟩
  · exact (Finset.forall_mem_insert _ _ _).2 ⟨ht, hC.1⟩
  · intro a ha b hb
    rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
    · exact .inl (ha'.trans hb'.symm).le
    · exact .inr (((hCu b hb').trans hut').trans ha'.ge)
    · exact .inl (((hCu a ha').trans hut').trans hb'.ge)
    · exact hC.2 a ha' b hb'
  · exact (Finset.forall_mem_insert _ _ _).2 ⟨subset_rfl, fun s hs ↦ (hCu s hs).trans hut'⟩
  · have hy2 : y = r • c t + (1 - r) • y' := by
      conv_rhs => rw [← hbc, hy'def, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      rw [← hBy]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_smul, smul_smul, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - r ≠ 0), hBy, ← add_smul]
      ring_nf
    rw [hy2]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_insert _ _)))
        hyC) hr0 (by linarith) (by ring)

/-- The derived complex is a subdivision. -/
theorem isSubdivision_derived (hc : IsCentreMap K c) : IsSubdivision (derived K c hc) K := by
  have hexists : ∀ x ∈ (derived K c hc).faces, ∃ t ∈ K.faces,
      (x : Set E) ⊆ convexHull ℝ (t : Set E) := by
    rintro x ⟨C, hC, hne, rfl⟩
    obtain ⟨t, ht, hle⟩ := hC.exists_top hne
    refine ⟨t, hC.1 t ht, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨s, hs, rfl⟩
    exact convexHull_mono (Finset.coe_subset.2 (hle s hs))
      (openFace_subset_convexHull s (hc s (hC.1 s hs)))
  refine ⟨Subset.antisymm (fun y hy ↦ ?_) (fun y hy ↦ ?_), hexists⟩
  · obtain ⟨x, hx, hyx⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨t, ht, hxt⟩ := hexists x hx
    exact K.convexHull_subset_space ht (convexHull_min hxt (convex_convexHull ℝ _) hyx)
  · obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace K hy
    obtain ⟨C, hC, hne, -, hyC⟩ := exists_chain_mem_convexHull hc ht hyt
    exact (derived K c hc).convexHull_subset_space
      (mem_derived.2 ⟨C, hC, hne, rfl⟩) hyC

/-- The map affine on the old faces is affine on the new ones. -/
theorem vertexMap_derived (hc : IsCentreMap K c) (P : E → ℝ) {y : E} (hy : y ∈ K.space) :
    vertexMap (derived K c hc) (fun z ↦ vertexMap K P z) y = vertexMap K P y := by
  obtain ⟨x, hx, hyx⟩ := SimplicialComplex.mem_space_iff.1
    ((isSubdivision_derived hc).space_eq.symm ▸ hy)
  obtain ⟨C, hC, hne, rfl⟩ := id hx
  obtain ⟨t, ht, hle⟩ := hC.exists_top hne
  obtain ⟨l, hl, -, hl1, rfl⟩ := hc.exists_weights hC.1 hyx
  obtain ⟨hmem, hb⟩ := hc.bary_sum (hC.1 t ht) (fun s hs ↦ ⟨hC.1 s hs, hle s hs⟩)
    (fun s _ ↦ hl s) hl1
  have hinj : Set.InjOn c C := hc.injOn.mono hC.1
  have hb' : ∀ s ∈ C, bary (derived K c hc) (c s) (∑ r ∈ C, l r • c r) = l s := by
    classical
    let w : E → ℝ := fun z ↦ if h : ∃ r ∈ C, c r = z then l h.choose else 0
    have hw : ∀ r ∈ C, w (c r) = l r := fun r hr ↦ by
      have h : ∃ r' ∈ C, c r' = c r := ⟨r, hr, rfl⟩
      simp only [w, dif_pos h]
      exact congrArg l (hinj h.choose_spec.1 hr h.choose_spec.2)
    intro s hs
    have hp : ∑ z ∈ C.image c, w z • z = ∑ r ∈ C, l r • c r := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [hw r hr]
    rw [← hp, bary_eq hx ?_ ?_, if_pos (Finset.mem_image_of_mem c hs), hw s hs]
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
      exact (hw r hr).symm ▸ hl r
    · rw [Finset.sum_image hinj, ← hl1]
      exact Finset.sum_congr rfl hw
  rw [vertexMap_eq_sum hx hyx, Finset.sum_image hinj, vertexMap_eq_sum (hC.1 t ht) hmem]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl (g := fun s ↦ l s * vertexMap K P (c s)) fun s hs ↦ by rw [hb' s hs],
    Finset.sum_congr rfl (s₁ := t) fun z _ ↦ by rw [hb z, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [vertexMap_eq_sum (hC.1 t ht) (convexHull_mono (Finset.coe_subset.2 (hle s hs))
    (openFace_subset_convexHull s (hc s (hC.1 s hs)))) P, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [smul_eq_mul, mul_assoc]

omit [DecidableEq E] in
/-- Centres at which the sign is that of a given vertex of the face. -/
theorem exists_centres (K : SimplicialComplex ℝ E) (P : E → ℝ) {a : Finset E → E}
    (ha : ∀ s ∈ K.faces, a s ∈ s) (hP : ∀ s ∈ K.faces, P (a s) ≠ 0) :
    ∃ c, IsCentreMap K c ∧
      ∀ s ∈ K.faces, vertexMap K P (c s) ≠ 0 ∧ (0 < vertexMap K P (c s) ↔ 0 < P (a s)) := by
  classical
  have key : ∀ s : Finset E, ∃ y, s ∈ K.faces →
      y ∈ openFace s ∧ vertexMap K P y ≠ 0 ∧ (0 < vertexMap K P y ↔ 0 < P (a s)) := by
    intro s
    by_cases hs : s ∈ K.faces
    swap
    · exact ⟨0, fun h ↦ absurd h hs⟩
    set z := a s
    set D := ∑ w ∈ s, |P w - P z|
    have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 (K.nonempty_of_mem_faces hs).card_pos
    have hD : 0 ≤ D := Finset.sum_nonneg fun w _ ↦ abs_nonneg _
    have hz : 0 < |P z| := abs_pos.2 (hP s hs)
    set ε := min (1 / (2 * (s.card : ℝ))) (|P z| / (2 * (D + 1)))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hεn : (s.card : ℝ) * ε < 1 := by
      have := min_le_left (1 / (2 * (s.card : ℝ))) (|P z| / (2 * (D + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      change ε * _ ≤ 1 at this
      nlinarith
    let w : E → ℝ := fun x ↦ ε + if x = z then 1 - (s.card : ℝ) * ε else 0
    have hw : ∀ x ∈ s, 0 < w x := fun x _ ↦ by
      simp only [w]
      split_ifs <;> linarith
    have hw1 : ∑ x ∈ s, w x = 1 := by
      simp [w, Finset.sum_add_distrib, show z ∈ s from ha s hs]
    refine ⟨∑ x ∈ s, w x • x, fun _ ↦ ⟨⟨w, hw, hw1, rfl⟩, ?_⟩⟩
    have hval : vertexMap K P (∑ x ∈ s, w x • x) = P z + ε * ∑ x ∈ s, (P x - P z) := by
      rw [vertexMap_eq_sum hs (openFace_subset_convexHull s ⟨w, hw, hw1, rfl⟩),
        Finset.sum_congr rfl fun x hx ↦ by rw [bary_eq_of_pos hs hw hw1, if_pos hx]]
      simp [w, add_mul, Finset.sum_add_distrib, show z ∈ s from ha s hs, ite_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib]
      ring
    have hbound : |ε * ∑ x ∈ s, (P x - P z)| < |P z| := by
      rw [abs_mul, abs_of_pos hε]
      have h1 := mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs (fun x ↦ P x - P z) s) hε.le
      have h2 := min_le_right (1 / (2 * (s.card : ℝ))) (|P z| / (2 * (D + 1)))
      rw [le_div_iff₀ (by positivity)] at h2
      change ε * _ ≤ |P z| at h2
      have : ε * ∑ x ∈ s, |P x - P z| = ε * D := rfl
      nlinarith
    rw [hval]
    rcases lt_or_gt_of_ne (hP s hs) with h | h
    · rw [abs_of_neg h, abs_lt] at hbound
      exact ⟨by linarith [hbound.2], iff_of_false (by linarith [hbound.2]) (not_lt.2 h.le)⟩
    · rw [abs_of_pos h, abs_lt] at hbound
      exact ⟨by linarith [hbound.1], iff_of_true (by linarith [hbound.1]) h⟩
  choose c hc using key
  exact ⟨c, fun s hs ↦ (hc s hs).1, fun s hs ↦ (hc s hs).2⟩

omit [DecidableEq E] in
/-- A face with a point on the base lies in the base. -/
theorem convexHull_subset_baseSet (hsub : IsSubdivision K K₀) {s : Finset E} (hs : s ∈ K.faces)
    {y : E} (hy : y ∈ openFace s) (hyb : y ∈ baseSet K₀ v) :
    convexHull ℝ (s : Set E) ⊆ baseSet K₀ v := by
  obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hyb
  obtain ⟨ρ, hρ, hsρ⟩ := hsub.exists_openFace_subset hs
  exact ((convexHull_subset_of_openFace_subset hsρ).trans (convexHull_mono
    (Finset.coe_subset.2 (face_subset_of_mem hρ hr.1 (hsρ hy) hyr)))).trans
    (subset_biUnion_of_mem (u := fun r : Finset E ↦ convexHull ℝ (r : Set E)) hr)

variable {pos : Prop}

omit [DecidableEq E] in
/-- The apex is a vertex of each signed subdivision. -/
theorem IsSignedSubdivision.vertex_mem (h : IsSignedSubdivision K₀ K v P pos)
    (hv : ({v} : Finset E) ∈ K₀.faces) : ({v} : Finset E) ∈ K.faces := by
  have hmem : v ∈ openFace ({v} : Finset E) := openFace_singleton v ▸ mem_singleton v
  obtain ⟨s, hs, hvs⟩ := exists_face_mem_openFace K
    (h.subdivision.space_eq.symm ▸ openFace_subset_space hv hmem)
  obtain ⟨ρ, hρ, hsρ⟩ := h.subdivision.exists_openFace_subset hs
  obtain rfl := face_eq_of_mem_openFace hρ hv (hsρ hvs) hmem
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (le_antisymm
    ((card_le_of_openFace_subset (K.indep hs) hsρ).trans_eq (Finset.card_singleton _))
    (K.nonempty_of_mem_faces hs).card_pos)
  rw [openFace_singleton, mem_singleton_iff] at hvs
  exact hvs ▸ hs

/-- The derived signed subdivision. -/
theorem IsSignedSubdivision.derived (h : IsSignedSubdivision K₀ K v P pos)
    (hv : ({v} : Finset E) ∈ K₀.faces) (hc : IsCentreMap K c)
    (hne : ∀ s ∈ K.faces, vertexMap K P (c s) ≠ 0) :
    IsSignedSubdivision K₀ (Ends.derived K c hc) v (fun z ↦ vertexMap K P z) pos := by
  refine ⟨finite_derived h.finite, ⟨(isSubdivision_derived hc).space_eq.trans
    h.subdivision.space_eq, fun x hx ↦ ?_⟩, fun x hx w hw ↦ ?_, ?_, fun x hx w hw hwb ↦ ?_⟩
  · obtain ⟨t, ht, hxt⟩ := (isSubdivision_derived hc).exists_face x hx
    obtain ⟨r, hr, htr⟩ := h.subdivision.exists_face t ht
    exact ⟨r, hr, hxt.trans (convexHull_min htr (convex_convexHull ℝ _))⟩
  · obtain ⟨C, hC, -, rfl⟩ := hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
    exact hne s (hC.1 s hs)
  · simpa [vertexMap_vertex (h.vertex_mem hv) (Finset.mem_singleton_self v)] using h.vertex_neg
  · obtain ⟨C, hC, -, rfl⟩ := hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
    have hsK := hC.1 s hs
    have hmem := openFace_subset_convexHull s (hc s hsK)
    have hb := convexHull_subset_baseSet h.subdivision hsK (hc s hsK) hwb
    obtain ⟨hnn, -, hsum, -⟩ := bary_spec hsK hmem
    show 0 < vertexMap K P (c s) ↔ pos
    rw [vertexMap_eq_sum hsK hmem]
    simp only [smul_eq_mul]
    constructor
    · intro hpos
      obtain ⟨z, hz, hzpos⟩ := Finset.exists_lt_of_sum_lt
        (f := fun _ ↦ (0 : ℝ)) (g := fun z ↦ bary K z (c s) * P z) (by simpa using hpos)
      exact (h.base_sign s hsK z hz (hb (subset_convexHull ℝ _ hz))).1
        (pos_of_mul_pos_right hzpos (hnn z))
    · intro hp
      have hall : ∀ z ∈ s, 0 < P z := fun z hz ↦
        (h.base_sign s hsK z hz (hb (subset_convexHull ℝ _ hz))).2 hp
      obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces hsK
      exact Finset.sum_pos' (fun y hy ↦ mul_nonneg (hnn y) (hall y hy).le)
        ⟨z, hz, mul_pos ((bary_pos_iff hsK (hc s hsK) z).2 hz) (hall z hz)⟩

/-- The derived subdivision has the same level. -/
theorem levelSet_derived (hc : IsCentreMap K c) (P : E → ℝ) :
    levelSet (derived K c hc) (fun z ↦ vertexMap K P z) = levelSet K P := by
  have hs := (isSubdivision_derived hc).space_eq
  ext y
  exact ⟨fun ⟨hy, h⟩ ↦ ⟨hs ▸ hy, (vertexMap_derived hc P (hs ▸ hy)).symm.trans h⟩,
    fun ⟨hy, h⟩ ↦ ⟨hs.symm ▸ hy, (vertexMap_derived hc P hy).trans h⟩⟩

/-- The derived subdivision has the same regions. -/
theorem sameRegions_derived (hc : IsCentreMap K c) (P : E → ℝ) :
    SameRegions K₀ K v P (derived K c hc) (fun z ↦ vertexMap K P z) := by
  have hs := (isSubdivision_derived hc).space_eq
  have h1 : nonposSet (derived K c hc) (fun z ↦ vertexMap K P z) = nonposSet K P := by
    ext y
    exact ⟨fun ⟨hy, h⟩ ↦ ⟨hs ▸ hy, vertexMap_derived hc P (hs ▸ hy) ▸ h⟩,
      fun ⟨hy, h⟩ ↦ ⟨hs.symm ▸ hy, (vertexMap_derived hc P hy).symm ▸ h⟩⟩
  have h2 : nonnegSet (derived K c hc) (fun z ↦ vertexMap K P z) = nonnegSet K P := by
    ext y
    exact ⟨fun ⟨hy, h⟩ ↦ ⟨hs ▸ hy, vertexMap_derived hc P (hs ▸ hy) ▸ h⟩,
      fun ⟨hy, h⟩ ↦ ⟨hs.symm ▸ hy, (vertexMap_derived hc P hy).symm ▸ h⟩⟩
  have hid : ∀ S : Set E, IsPiecewiseAffineBijOn id S S := fun S ↦
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) S, bijOn_id S⟩
  exact ⟨⟨id, h1 ▸ hid _, by rw [levelSet_derived hc P, image_id], rfl⟩,
    ⟨id, h2 ▸ hid _, by rw [levelSet_derived hc P, image_id], fun _ _ ↦ rfl⟩⟩

end Canon.Ends
