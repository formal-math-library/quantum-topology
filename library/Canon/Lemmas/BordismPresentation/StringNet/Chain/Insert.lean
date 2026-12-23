import Canon.Lemmas.BordismPresentation.StringNet.Chain.Layout
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Parts
import Canon.Lemmas.CombinatorialMap.VertexErasureWalk
import Canon.Lemmas.CombinatorialMap.VertexInsertion

/-!
# A vertex put on an edge of a layout

A new vertex on an edge keeps the charts and the polygons; the two halves of the edge are the
pieces of its path.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {q : ℕ}

/-- The intervals of time of the sides after a vertex is put at the time `u` of a side. -/
def cutIntervals (u : ℝ) : Set (ℝ × ℝ) :=
  {(0, 1), (0, u), (u, 1), (0, 1 - u), (1 - u, 1)}

open Classical in
/-- The steps of the face walk, the other end and the erased darts after a vertex is put on the
edge of `b`. -/
theorem insertVertex_steps {V₂ E₂ F₂ : Type t} {M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂}
    (h : M₂.IsVertexErasure M Sum.inl (Sum.inr false)) {b : D}
    (hflip : M₂.flip (Sum.inl b) = Sum.inr true) :
    M₂.flip (Sum.inr false) = Sum.inl (M.flip b) ∧ M₂.rot (Sum.inr false) = Sum.inr true ∧
    (∀ a, M₂.flip (Sum.inl a) = if a = b then Sum.inr true else if a = M.flip b then Sum.inr false
      else Sum.inl (M.flip a)) ∧
    (∀ a, nextDart M₂ (Sum.inl a) = if a = b then Sum.inr false else
      if a = M.flip b then Sum.inr true else Sum.inl (nextDart M a)) ∧
    nextDart M₂ (Sum.inr false) = Sum.inl (nextDart M b) ∧
    nextDart M₂ (Sum.inr true) = Sum.inl (nextDart M (M.flip b)) := by
  have hd : M₂.rot (Sum.inr false) = Sum.inr true := by
    rcases hr : M₂.rot (Sum.inr false) with z | (_ | _)
    · exact absurd hr.symm (h.ne_right z)
    · exact absurd hr h.rot_ne
    · rfl
  have hd' : M₂.rot (Sum.inr true) = Sum.inr false := by rw [← hd, h.rot_rot]
  have hflipt : M₂.flip (Sum.inr true) = Sum.inl b := by rw [← hflip, M₂.flip_flip]
  have hflipf : M₂.flip (Sum.inr false) = Sum.inl (M.flip b) := by
    rw [h.flip_apply_flip_rot b]
    rw [hd, ← hflip, M₂.flip_flip]
  have hne : M.flip b ≠ b := M.flip_ne b
  have hflipa : ∀ a, M₂.flip (Sum.inl a) = if a = b then Sum.inr true else
      if a = M.flip b then Sum.inr false else Sum.inl (M.flip a) := by
    intro a
    split_ifs with h1 h2
    · rw [h1, hflip]
    · rw [h2, ← hflipf, M₂.flip_flip]
    · refine (h.flip_apply a ?_ ?_).symm
      · rw [hflipf]; exact fun e => h2 (Sum.inl_injective e)
      · rw [hd, hflipt]; exact fun e => h1 (Sum.inl_injective e)
  have hrot : ∀ z, M₂.rot⁻¹ (Sum.inl z) = Sum.inl (M.rot⁻¹ z) := fun z =>
    (h.rot_symm_apply z).symm
  have hrott : M₂.rot⁻¹ (Sum.inr true) = Sum.inr false := Equiv.Perm.inv_eq_iff_eq.2 hd.symm
  have hrotf : M₂.rot⁻¹ (Sum.inr false) = Sum.inr true := Equiv.Perm.inv_eq_iff_eq.2 hd'.symm
  refine ⟨hflipf, hd, hflipa, fun a => ?_, ?_, ?_⟩
  · rw [nextDart, Equiv.Perm.mul_apply, hflipa]
    split_ifs
    · exact hrott
    · exact hrotf
    · exact hrot _
  · rw [nextDart, Equiv.Perm.mul_apply, hflipf, hrot]; rfl
  · rw [nextDart, Equiv.Perm.mul_apply, hflipt, hrot, nextDart, Equiv.Perm.mul_apply, M.flip_flip]

/-- A vertex put on an edge between two faces leaves the vertices of every face distinct. -/
theorem injOn_vert_insertVertex {V₂ E₂ F₂ : Type t} {M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂}
    (h : M₂.IsVertexErasure M Sum.inl (Sum.inr false)) {b : D}
    (hflip : M₂.flip (Sum.inl b) = Sum.inr true) (hne : M.face b ≠ M.face (M.flip b))
    (hinj : ∀ f, InjOn M.vert {d | M.face d = f}) :
    ∀ f, InjOn M₂.vert {d | M₂.face d = f} := by
  obtain ⟨-, hd, -, hnexta, -, -⟩ := insertVertex_steps h hflip
  have hfa : ∀ a, M₂.face (Sum.inl a) = h.faceEquiv (M.face a) := fun a =>
    (h.faceEquiv_face a).symm
  have hff : M₂.face (Sum.inr false) = h.faceEquiv (M.face b) := by
    have := face_nextDart M₂ (Sum.inl b)
    rw [hnexta, if_pos rfl, hfa] at this
    exact this
  have hft : M₂.face (Sum.inr true) = h.faceEquiv (M.face (M.flip b)) := by
    have := face_nextDart M₂ (Sum.inl (M.flip b))
    rw [hnexta, if_neg (M.flip_ne b), if_pos rfl, hfa] at this
    exact this
  have hnewv : M₂.vert (Sum.inr true) = M₂.vert (Sum.inr false) := by rw [← hd, M₂.vert_rot_eq]
  have hold : ∀ a, M₂.vert (Sum.inl a) ≠ M₂.vert (Sum.inr false) := fun a e => by
    have h1 : h.vertMap (M.vert a) ∈ range h.vertMap := ⟨_, rfl⟩
    rw [h.range_vertMap, h.vertMap_vert, e] at h1
    exact h1 rfl
  rintro f (a | (_ | _)) ha (a' | (_ | _)) ha' e <;> simp only [mem_ofPred_eq] at ha ha'
  · rw [hfa] at ha ha'
    exact congrArg _ (hinj _ rfl (h.faceEquiv.injective (ha'.trans ha.symm))
      ((h.vert_eq_iff a a').2 e))
  · exact absurd e (hold a)
  · exact absurd (e.trans hnewv) (hold a)
  · exact absurd e.symm (hold a')
  · rfl
  · rw [hff] at ha; rw [hft] at ha'
    exact absurd (h.faceEquiv.injective (ha.trans ha'.symm)) hne
  · exact absurd (hnewv.symm.trans e).symm (hold a')
  · rw [hft] at ha; rw [hff] at ha'
    exact absurd (h.faceEquiv.injective (ha'.trans ha.symm)) hne
  · rfl

/-- A vertex can be put on an edge of a layout at the time `u`, with `Q` parts to each new side
when these parts do not straddle the parts of the old sides. -/
theorem Layout.exists_insertVertex (L : Layout σ M q) (b : D) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {Q : ℕ} (hQ : 0 < Q) (hfit : ∀ p ∈ cutIntervals u, ∀ r : Fin Q, ∃ r₀ : Fin q,
      (r₀.1 : ℝ) ≤ (p.1 + (p.2 - p.1) * (r.1 / Q)) * q ∧
        (p.1 + (p.2 - p.1) * ((r.1 + 1) / Q)) * q ≤ r₀.1 + 1) :
    ∃ (V₂ E₂ F₂ : Type t) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂)
      (h : M₂.IsVertexErasure M Sum.inl (Sum.inr false)) (L₂ : Layout σ M₂ Q),
      M₂.flip (Sum.inl b) = Sum.inr true ∧ L₂.path (Sum.inr false) 0 = L.path b u ∧
      (∀ a, ∃ c ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, L.path a (c * t) = L₂.path (Sum.inl a) t) ∧
      (∀ a, sideCurve M₂ L₂.pos (Sum.inl a) 0 = sideCurve M L.pos a 0) ∧
      sideCurve M₂ L₂.pos (Sum.inr false) 0 = sideCurve M L.pos b u ∧
      sideCurve M₂ L₂.pos (Sum.inr true) 0 = sideCurve M L.pos (M.flip b) (1 - u) ∧
      ∀ f, L₂.chart (h.faceEquiv f) = L.chart f ∧
        facePolygon M₂ L₂.pos (h.faceEquiv f) = facePolygon M L.pos f ∧
        openFacePolygon M₂ L₂.pos (h.faceEquiv f) = openFacePolygon M L.pos f := by
  classical
  obtain ⟨V₂, E₂, F₂, M₂, h, hflip⟩ := M.exists_isVertexErasure_inl b
  obtain ⟨hflipf, hd, hflipa, hnexta, hnextf, hnextt⟩ := insertVertex_steps h hflip
  have hne : M.flip b ≠ b := M.flip_ne b
  have hflipt : M₂.flip (Sum.inr true) = Sum.inl b := by rw [← hflip, M₂.flip_flip]
  let src : D ⊕ Bool → D := Sum.elim id fun z => bif z then M.flip b else b
  let I : D ⊕ Bool → ℝ × ℝ := Sum.elim
    (fun a => if a = b then (0, u) else if a = M.flip b then (0, 1 - u) else (0, 1))
    fun z => bif z then (1 - u, 1) else (u, 1)
  have hI : ∀ y, I y ∈ cutIntervals u := by
    rintro (a | (_ | _)) <;> simp only [cutIntervals, I, Sum.elim_inl, Sum.elim_inr]
    · split_ifs <;> simp
    · simp
    · simp
  have hI01 : ∀ y, 0 ≤ (I y).1 ∧ (I y).1 < (I y).2 ∧ (I y).2 ≤ 1 := by
    intro y
    have h1 := hI y
    simp only [cutIntervals, mem_insert_iff, mem_singleton_iff] at h1
    rcases h1 with e | e | e | e | e <;> rw [e] <;> refine ⟨?_, ?_, ?_⟩ <;> simp <;>
      linarith [hu.1, hu.2]
  -- the face of a dart and of its piece
  have hface : ∀ y, M₂.face y = h.faceEquiv (M.face (src y)) := by
    rintro (a | (_ | _))
    · exact (h.faceEquiv_face a).symm
    · have := face_nextDart M₂ (Sum.inl b)
      rw [hnexta, if_pos rfl, ← h.faceEquiv_face] at this
      exact this
    · have := face_nextDart M₂ (Sum.inl (M.flip b))
      rw [hnexta, if_neg hne, if_pos rfl, ← h.faceEquiv_face] at this
      exact this
  let curve : D ⊕ Bool → ℝ → ℂ := fun y t =>
    sideCurve M L.pos (src y) ((I y).1 + ((I y).2 - (I y).1) * t)
  have hnext : ∀ y, curve (nextDart M₂ y) 0 = curve y 1 := by
    rintro (a | (_ | _))
    · rw [hnexta]
      by_cases h1 : a = b
      · subst h1; simp [curve, src, I]
      by_cases h2 : a = M.flip b
      · subst h2; simp [curve, src, I, hne]
      simp only [curve, src, I, if_neg h1, if_neg h2, Sum.elim_inl, id]
      rw [show (0 : ℝ) + (1 - 0) * 1 = 1 by ring, L.sideCurve_one]
      split_ifs <;> simp
    · rw [hnextf]
      simp only [curve, src, I, Sum.elim_inl, Sum.elim_inr, cond_false, id]
      rw [show u + (1 - u) * 1 = 1 by ring, L.sideCurve_one]
      split_ifs <;> simp
    · rw [hnextt]
      simp only [curve, src, I, Sum.elim_inl, Sum.elim_inr, cond_true, id]
      rw [show 1 - u + (1 - (1 - u)) * 1 = 1 by ring, L.sideCurve_one]
      split_ifs <;> simp
  let pos : (D ⊕ Bool) × Fin Q → ℂ := fun a => curve a.1 ((a.2.1 : ℝ) / Q)
  have hpos_next : ∀ a : (D ⊕ Bool) × Fin Q,
      pos (nextPart (nextDart M₂) a) = curve a.1 (((a.2.1 : ℝ) + 1) / Q) := by
    rintro ⟨y, r⟩
    simp only [nextPart]
    split_ifs with hr
    · simp [pos]
    · have : ((r.1 : ℝ) + 1) / Q = 1 := by
        rw [div_eq_one_iff_eq (by exact_mod_cast hQ.ne')]
        have h2 : r.1 + 1 = Q := by have := r.2; omega
        exact_mod_cast h2
      simp only [pos, this, Nat.cast_zero, zero_div]
      exact hnext y
  choose r₀ hr₀ using fun a : (D ⊕ Bool) × Fin Q => hfit _ (hI a.1) a.2
  let T : (D ⊕ Bool) × Fin Q → ℝ → ℝ := fun a w =>
    ((I a.1).1 + ((I a.1).2 - (I a.1).1) * (((a.2.1 : ℝ) + w) / Q)) * q - (r₀ a).1
  have hT : ∀ a, 0 ≤ T a 0 ∧ T a 0 < T a 1 ∧ T a 1 ≤ 1 := by
    intro a
    obtain ⟨h1, h2⟩ := hr₀ a
    obtain ⟨-, h4, -⟩ := hI01 a.1
    refine ⟨by simp only [T, add_zero]; linarith, ?_, by simp only [T]; linarith⟩
    have : (0 : ℝ) < q := by exact_mod_cast L.parts_pos
    have : (0 : ℝ) < Q := by exact_mod_cast hQ
    have : (0 : ℝ) < (I a.1).2 - (I a.1).1 := by linarith
    simp only [T]
    gcongr
    norm_num
  have hcurve : ∀ a, ∀ w ∈ Icc (0 : ℝ) 1, curve a.1 (((a.2.1 : ℝ) + w) / Q) =
      sidePoint (nextPart (nextDart M)) L.pos (src a.1, r₀ a) (T a w) := by
    intro a w hw
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast L.parts_pos.ne'
    have hw' : T a 0 ≤ T a w ∧ T a w ≤ T a 1 := by
      have : (0 : ℝ) ≤ (I a.1).2 - (I a.1).1 := by linarith [(hI01 a.1).2.1]
      simp only [T]
      constructor <;> gcongr <;> linarith [hw.1, hw.2]
    rw [← L.sideCurve_part _ _ ⟨(hT a).1.trans hw'.1, hw'.2.trans (hT a).2.2⟩]
    simp only [curve, T, add_sub_cancel, mul_div_cancel_right₀ _ hq]
  have hfp : ∀ f a, a ∈ faceParts M₂ Q (h.faceEquiv f) ↔ M.face (src a.1) = f := fun f a => by
    rw [mem_faceParts, hface, h.faceEquiv.apply_eq_iff_eq]
  have hcutting : ∀ f, IsCutting (faceParts M q f) (nextPart (nextDart M)) L.pos
      (faceParts M₂ Q (h.faceEquiv f)) (nextPart (nextDart M₂)) pos
      (fun a => (src a.1, r₀ a)) (fun a => T a 0) (fun a => T a 1) := by
    intro f
    have hsrc : ∀ y, src (nextDart M₂ y) = src y ∨ src (nextDart M₂ y) = nextDart M (src y) := by
      rintro (a | (_ | _))
      · rw [hnexta]
        split_ifs with h1 h2
        · subst h1; exact .inl rfl
        · subst h2; exact .inl rfl
        · exact .inr rfl
      · rw [hnextf]; exact .inr rfl
      · rw [hnextt]; exact .inr rfl
    refine ⟨Set.toFinite _, fun a ha => ?_, (injective_nextPart M₂ Q).injOn,
      fun a ha => mem_faceParts.2 ((hfp f a).1 ha),
      ?_, fun a _ => (hT a).1, fun a _ => (hT a).2.1, fun a _ => (hT a).2.2, ?_,
      fun a _ => ?_, fun a _ => ?_⟩
    · rw [hfp] at ha ⊢
      simp only [nextPart]
      split_ifs
      · exact ha
      · rcases hsrc a.1 with e | e <;> rw [e]
        · exact ha
        · rw [face_nextDart, ha]
    · rintro ⟨x, i⟩ hx
      have hq0 : (0 : ℝ) < q := by exact_mod_cast L.parts_pos
      have hi : (i.1 : ℝ) + 1 ≤ q := by exact_mod_cast i.2
      set m : ℝ := ((i.1 : ℝ) + 1 / 2) / q with hm
      have hm01 : m ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by positivity, (div_lt_one hq0).2 ?_⟩
        linarith
      obtain ⟨y, hy, hy1, hy2⟩ : ∃ y, src y = x ∧ (I y).1 ≤ m ∧ m ≤ (I y).2 := by
        by_cases h1 : x = b
        · subst h1
          rcases le_total m u with h2 | h2
          · exact ⟨Sum.inl x, rfl, by simpa [I] using hm01.1.le, by simpa [I] using h2⟩
          · exact ⟨Sum.inr false, rfl, by simpa [I] using h2, by simpa [I] using hm01.2.le⟩
        by_cases h2 : x = M.flip b
        · subst h2
          rcases le_total m (1 - u) with h3 | h3
          · exact ⟨Sum.inl (M.flip b), rfl, by simpa [I, hne] using hm01.1.le,
              by simpa [I, hne] using h3⟩
          · exact ⟨Sum.inr true, rfl, by simpa [I] using h3, by simpa [I] using hm01.2.le⟩
        exact ⟨Sum.inl x, rfl, by simpa [I, h1, h2] using hm01.1.le,
          by simpa [I, h1, h2] using hm01.2.le⟩
      have hlen : 0 < (I y).2 - (I y).1 := by linarith [(hI01 y).2.1]
      obtain ⟨r, w, hw, e⟩ : ∃ (r : Fin Q), ∃ w ∈ Icc (0 : ℝ) 1,
          (m - (I y).1) / ((I y).2 - (I y).1) = ((r.1 : ℝ) + w) / Q := by
        rcases eq_or_lt_of_le ((div_le_one hlen).2 (by linarith : m - (I y).1 ≤ _)) with e | e
        · refine ⟨⟨Q - 1, Nat.sub_lt hQ one_pos⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
          have : ((Q - 1 : ℕ) : ℝ) + 1 = Q := by exact_mod_cast Nat.sub_add_cancel hQ
          rw [e, this, div_self]; exact_mod_cast hQ.ne'
        · obtain ⟨r, w, hw, e'⟩ := exists_part_time hQ ⟨div_nonneg (by linarith) hlen.le, e⟩
          exact ⟨r, w, Ico_subset_Icc_self hw, e'⟩
      refine ⟨(y, r), (hfp f _).2 (by rw [hy]; exact mem_faceParts.1 hx), Prod.ext hy ?_⟩
      obtain ⟨h1, h2⟩ := hr₀ (y, r)
      have hmq : m * q = ((I y).1 + ((I y).2 - (I y).1) * (((r.1 : ℝ) + w) / Q)) * q := by
        rw [← e, mul_div_cancel₀ _ hlen.ne', add_sub_cancel]
      have hmq' : m * q = (i.1 : ℝ) + 1 / 2 := div_mul_cancel₀ _ hq0.ne'
      have hb1 : ((I y).1 + ((I y).2 - (I y).1) * ((r.1 : ℝ) / Q)) * q ≤ m * q := by
        rw [hmq]; gcongr; linarith [hw.1]
      have hb2 : m * q ≤ ((I y).1 + ((I y).2 - (I y).1) * (((r.1 : ℝ) + 1) / Q)) * q := by
        rw [hmq]; gcongr; linarith [hw.2]
      have h3 : ((r₀ (y, r)).1 : ℝ) < (i.1 : ℝ) + 1 := by linarith
      have h4 : (i.1 : ℝ) < ((r₀ (y, r)).1 : ℝ) + 1 := by linarith
      have h3' : (r₀ (y, r)).1 < i.1 + 1 := by exact_mod_cast h3
      have h4' : i.1 < (r₀ (y, r)).1 + 1 := by exact_mod_cast h4
      exact Fin.ext (show (r₀ (y, r)).1 = i.1 by omega)
    · rintro ⟨y, r⟩ - ⟨y', r'⟩ - e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨e1, e2⟩, e3⟩ := e
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast L.parts_pos.ne'
      have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
      simp only [T, e2, add_zero, sub_left_inj, mul_right_cancel_iff_of_pos
        (show (0 : ℝ) < q by exact_mod_cast L.parts_pos)] at e3
      have hs : ∀ (y : D ⊕ Bool) (r : Fin Q), (I y).1 ≤ (I y).1 + ((I y).2 - (I y).1) * (r.1 / Q)
          ∧ (I y).1 + ((I y).2 - (I y).1) * (r.1 / Q) < (I y).2 := fun y r => by
        have := (hI01 y).2.1
        have h0 : 0 ≤ (r.1 : ℝ) / Q := by positivity
        have h1 : (r.1 : ℝ) / Q < 1 := (div_lt_one hQ0).2 (by exact_mod_cast r.2)
        constructor <;> nlinarith
      have hyy : y = y' := by
        have ha := hs y r
        have hb := hs y' r'
        rw [e3] at ha
        have hkey : ∀ z, src z = src y → (I z).1 < (I y).2 → (I y).1 < (I z).2 → z = y := by
          intro z hz h1 h2
          rcases y with a | (_ | _) <;> rcases z with c | (_ | _) <;>
            simp only [src, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, id] at hz <;>
            try subst hz
          all_goals
            first
            | rfl
            | exact absurd hz hne
            | exact absurd hz.symm hne
            | simp [I, hne] at h1 h2
        exact (hkey y' e1.symm (by linarith [hb.1, hb.2]) (by linarith [hb.1, hb.2])).symm
      subst hyy
      have := (hI01 y).2.1
      have e4 : (r.1 : ℝ) / Q = (r'.1 : ℝ) / Q :=
        mul_left_cancel₀ (by linarith : (I y).2 - (I y).1 ≠ 0) (add_left_cancel e3)
      rw [div_left_inj' hQ0.ne', Nat.cast_inj] at e4
      exact Prod.ext rfl (Fin.ext e4)
    · have := hcurve a 0 ⟨le_rfl, zero_le_one⟩
      simpa [pos] using this
    · rw [hpos_next]
      exact hcurve a 1 ⟨zero_le_one, le_rfl⟩
  have hpoly : ∀ f, facePolygon M₂ pos (h.faceEquiv f) = facePolygon M L.pos f ∧
      openFacePolygon M₂ pos (h.faceEquiv f) = openFacePolygon M L.pos f := fun f =>
    ⟨(hcutting f).polygon_eq, (hcutting f).openPolygon_eq⟩
  have hside : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, sideCurve M₂ pos y t = curve y t := by
    intro y t ht
    obtain ⟨r, w, hw, rfl⟩ : ∃ (r : Fin Q), ∃ w ∈ Icc (0 : ℝ) 1, t = ((r.1 : ℝ) + w) / Q := by
      rcases eq_or_lt_of_le ht.2 with e | e
      · refine ⟨⟨Q - 1, Nat.sub_lt hQ one_pos⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        have : ((Q - 1 : ℕ) : ℝ) + 1 = Q := by exact_mod_cast Nat.sub_add_cancel hQ
        rw [e, this, div_self]; exact_mod_cast hQ.ne'
      · obtain ⟨r, w, hw, e'⟩ := exists_part_time hQ ⟨ht.1, e⟩
        exact ⟨r, w, Ico_subset_Icc_self hw, e'⟩
    rw [StringNets.sideCurve_part pos y r hw, hcurve (y, r) w hw,
      (hcutting (M.face (src y))).sidePoint_eq_sidePoint ((hfp _ (y, r)).2 rfl)]
    simp only [T]
    congr 1
    ring
  let time : D ⊕ Bool → ℝ → ℝ := fun y t => (I y).1 + ((I y).2 - (I y).1) * t
  have htime : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1, time y t ∈ Icc (0 : ℝ) 1 := fun y t ht => by
    obtain ⟨h1, h2, h3⟩ := hI01 y
    constructor <;> simp only [time] <;> nlinarith [ht.1, ht.2]
  have htime' : ∀ y, ∀ t ∈ Ioo (0 : ℝ) 1, time y t ∈ Ioo (0 : ℝ) 1 := fun y t ht => by
    obtain ⟨h1, h2, h3⟩ := hI01 y
    constructor <;> simp only [time] <;> nlinarith [ht.1, ht.2]
  let chart : F₂ → ℂ → S := fun f => L.chart (h.faceEquiv.symm f)
  have hpath : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1,
      chart (M₂.face y) (sideCurve M₂ pos y t) = L.path (src y) (time y t) := fun y t ht => by
    simp only [chart, hface, Equiv.symm_apply_apply, hside y t ht]
    rfl
  have hflipsrc : ∀ y, src (M₂.flip y) = M.flip (src y) ∧
      (I (M₂.flip y)).1 = 1 - (I y).2 ∧ (I (M₂.flip y)).2 = 1 - (I y).1 := by
    rintro (a | (_ | _))
    · rw [hflipa]
      split_ifs with h1 h2
      · subst h1; simp [src, I]
      · subst h2; simp [src, I, hne, M.flip_flip]
      · have h3 : M.flip a ≠ b := fun e => h2 (by rw [← e, M.flip_flip])
        have h4 : M.flip a ≠ M.flip b := fun e => h1 (M.flip.injective e)
        simp [src, I, h1, h2, h3, h4]
    · rw [hflipf]; simp [src, I, hne]
    · rw [hflipt]; simp [src, I, M.flip_flip]
  have hflip01 : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hinl : ∀ a, time (Sum.inl a) 0 = 0 := fun a => by
    simp only [time, I, Sum.elim_inl, mul_zero, add_zero]
    split_ifs <;> rfl
  refine ⟨V₂, E₂, F₂, M₂, h,
    { chart := chart
      pos := pos
      parts_pos := hQ
      isPolygon := fun f => by
        obtain ⟨f, rfl⟩ := h.faceEquiv.surjective f
        exact (hcutting f).isPolygon (L.isPolygon f)
      isPLMap := fun f => by
        obtain ⟨f, rfl⟩ := h.faceEquiv.surjective f
        rw [(hpoly f).1]
        simp only [chart, Equiv.symm_apply_apply]
        exact L.isPLMap f
      positive := fun f z hz => by
        obtain ⟨f, rfl⟩ := h.faceEquiv.surjective f
        rw [(hpoly f).2] at hz
        simp only [chart, Equiv.symm_apply_apply]
        exact L.positive f z hz
      seam := fun y t ht => by
        rw [hpath _ t ht, hpath y _ (hflip01 t ht)]
        obtain ⟨h1, h2, h3⟩ := hflipsrc y
        have e : time (M₂.flip y) t = 1 - time y (1 - t) := by
          simp only [time, h2, h3]; ring
        rw [h1, L.path_flip _ (htime _ t ht), e, sub_sub_cancel]
      vert_eq := fun y y' e => by
        rw [hpath y 0 ⟨le_rfl, zero_le_one⟩, hpath y' 0 ⟨le_rfl, zero_le_one⟩] at e
        have hinr : ∀ a, L.path a 0 = L.path b u → False := fun a e => by
          rcases L.eq_of_side b _ u hu _ (L.sideCurve_mem a ⟨le_rfl, zero_le_one⟩) e.symm with
            ⟨hf, h2⟩ | ⟨hf, h2⟩
          · linarith [(L.sideCurve_inj hf ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self hu) h2).2, hu.1]
          · linarith [(L.sideCurve_inj hf ⟨le_rfl, one_pos⟩
              ⟨by linarith [hu.2], by linarith [hu.1]⟩ h2).2, hu.2]
        have hb : ∀ z : Bool, L.path (src (Sum.inr z)) (time (Sum.inr z) 0) = L.path b u := by
          rintro (_ | _)
          · simp [src, time, I]
          · simp only [src, time, I, Sum.elim_inr, cond_true, mul_zero, add_zero]
            rw [L.path_flip b ⟨by linarith [hu.2], by linarith [hu.1]⟩, sub_sub_cancel]
        rcases y with a | z <;> rcases y' with a' | z'
        · rw [hinl, hinl] at e
          exact (h.vert_eq_iff a a').1 (L.vert_eq _ _ e)
        · rw [hinl, hb] at e; exact (hinr a e).elim
        · rw [hinl, hb] at e; exact (hinr a' e.symm).elim
        · rw [M₂.vert_eq_iff]
          cases z <;> cases z'
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact ⟨1, by simpa using hd⟩
          · exact Equiv.Perm.SameCycle.symm ⟨1, by simpa using hd⟩
          · exact Equiv.Perm.SameCycle.refl _ _
      eq_of_open := fun f f' z hz z' hz' e => by
        obtain ⟨f, rfl⟩ := h.faceEquiv.surjective f
        obtain ⟨f', rfl⟩ := h.faceEquiv.surjective f'
        rw [(hpoly f).2] at hz
        rw [(hpoly f').1] at hz'
        simp only [chart, Equiv.symm_apply_apply] at e
        obtain ⟨rfl, e2⟩ := L.eq_of_open f f' z hz z' hz' e
        exact ⟨rfl, e2⟩
      eq_of_side := fun y f' t ht z' hz' e => by
        obtain ⟨f', rfl⟩ := h.faceEquiv.surjective f'
        rw [(hpoly f').1] at hz'
        rw [hpath y t (Ioo_subset_Icc_self ht)] at e
        simp only [chart, Equiv.symm_apply_apply] at e
        obtain ⟨h1, h2, h3⟩ := hflipsrc y
        rcases L.eq_of_side (src y) f' _ (htime' y t ht) z' hz' e with ⟨rfl, e2⟩ | ⟨rfl, e2⟩
        · exact .inl ⟨(hface y).symm, by rw [e2, hside y t (Ioo_subset_Icc_self ht)]⟩
        · refine .inr ⟨by rw [hface, h1], ?_⟩
          rw [e2, hside _ _ (hflip01 t (Ioo_subset_Icc_self ht))]
          simp only [curve, h1, h2, h3, time]
          congr 1
          ring
      cover := fun x => by
        obtain ⟨f, z, hz, rfl⟩ := L.cover x
        exact ⟨h.faceEquiv f, z, (hpoly f).1.symm ▸ hz, by simp [chart]⟩ },
    hflip, ?_, fun a => ⟨(I (Sum.inl a)).2, ⟨?_, (hI01 _).2.2⟩, fun t ht => ?_⟩,
    fun a => ?_, (hside _ 0 ⟨le_rfl, zero_le_one⟩).trans (by simp [curve, src, I]),
    (hside _ 0 ⟨le_rfl, zero_le_one⟩).trans (by simp [curve, src, I]),
    fun f => ⟨by simp [chart], hpoly f⟩⟩
  · refine (hpath (Sum.inr false) 0 ⟨le_rfl, zero_le_one⟩).trans ?_
    simp [src, time, I]
  · exact (hI01 (Sum.inl a)).1.trans_lt (hI01 (Sum.inl a)).2.1
  · refine Eq.trans ?_ (hpath (Sum.inl a) t ht).symm
    have h0 : (I (Sum.inl a)).1 = 0 := by
      have := hinl a
      simpa [time] using this
    show L.path a _ = L.path a _
    congr 1
    simp [time, h0]
  · refine (hside _ 0 ⟨le_rfl, zero_le_one⟩).trans ?_
    show sideCurve M L.pos a (time (Sum.inl a) 0) = _
    rw [hinl]

/-- Middle cuts fit into twice as many parts. -/
theorem fit_half {q : ℕ} : ∀ p ∈ cutIntervals (1 / 2 : ℝ), ∀ r : Fin (2 * q), ∃ r₀ : Fin q,
    (r₀.1 : ℝ) ≤ (p.1 + (p.2 - p.1) * ((r.1 : ℝ) / (2 * q : ℕ))) * q ∧
      (p.1 + (p.2 - p.1) * (((r.1 : ℝ) + 1) / (2 * q : ℕ))) * q ≤ r₀.1 + 1 := by
  intro p hp r
  have hr := r.2
  have hq : (q : ℝ) ≠ 0 := by
    have : q ≠ 0 := by rintro rfl; simp at hr
    exact_mod_cast this
  simp only [cutIntervals, mem_insert_iff, mem_singleton_iff] at hp
  norm_num at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨r.1 / 2, by omega⟩, ?_, ?_⟩
    · have h1 : ((r.1 / 2 : ℕ) : ℝ) * 2 ≤ r.1 := by exact_mod_cast Nat.div_mul_le_self r.1 2
      push_cast; field_simp; linarith
    · have h1 : (r.1 : ℝ) + 1 ≤ ((r.1 / 2 : ℕ) : ℝ) * 2 + 2 := by
        exact_mod_cast (show r.1 + 1 ≤ r.1 / 2 * 2 + 2 by omega)
      push_cast; field_simp; linarith
  · refine ⟨⟨r.1 / 4, by omega⟩, ?_, ?_⟩
    · have h1 : ((r.1 / 4 : ℕ) : ℝ) * 4 ≤ r.1 := by exact_mod_cast Nat.div_mul_le_self r.1 4
      push_cast; field_simp; linarith
    · have h1 : (r.1 : ℝ) + 1 ≤ ((r.1 / 4 : ℕ) : ℝ) * 4 + 4 := by
        exact_mod_cast (show r.1 + 1 ≤ r.1 / 4 * 4 + 4 by omega)
      push_cast; field_simp; linarith
  · refine ⟨⟨(r.1 + 2 * q) / 4, by omega⟩, ?_, ?_⟩
    · have h1 : (((r.1 + 2 * q) / 4 : ℕ) : ℝ) * 4 ≤ (r.1 : ℝ) + 2 * q := by
        exact_mod_cast Nat.div_mul_le_self (r.1 + 2 * q) 4
      push_cast; field_simp; linarith
    · have h1 : (r.1 : ℝ) + 2 * q + 1 ≤ (((r.1 + 2 * q) / 4 : ℕ) : ℝ) * 4 + 4 := by
        exact_mod_cast (show r.1 + 2 * q + 1 ≤ (r.1 + 2 * q) / 4 * 4 + 4 by omega)
      push_cast; field_simp; linarith
  · refine ⟨⟨r.1 / 4, by omega⟩, ?_, ?_⟩
    · have h1 : ((r.1 / 4 : ℕ) : ℝ) * 4 ≤ r.1 := by exact_mod_cast Nat.div_mul_le_self r.1 4
      push_cast; field_simp; linarith
    · have h1 : (r.1 : ℝ) + 1 ≤ ((r.1 / 4 : ℕ) : ℝ) * 4 + 4 := by
        exact_mod_cast (show r.1 + 1 ≤ r.1 / 4 * 4 + 4 by omega)
      push_cast; field_simp; linarith
  · refine ⟨⟨(r.1 + 2 * q) / 4, by omega⟩, ?_, ?_⟩
    · have h1 : (((r.1 + 2 * q) / 4 : ℕ) : ℝ) * 4 ≤ (r.1 : ℝ) + 2 * q := by
        exact_mod_cast Nat.div_mul_le_self (r.1 + 2 * q) 4
      push_cast; field_simp; linarith
    · have h1 : (r.1 : ℝ) + 2 * q + 1 ≤ (((r.1 + 2 * q) / 4 : ℕ) : ℝ) * 4 + 4 := by
        exact_mod_cast (show r.1 + 2 * q + 1 ≤ (r.1 + 2 * q) / 4 * 4 + 4 by omega)
      push_cast; field_simp; linarith

/-- Straight sides cut anywhere stay straight. -/
theorem fit_straight {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ∀ p ∈ cutIntervals u, ∀ r : Fin 1,
    ∃ r₀ : Fin 1, (r₀.1 : ℝ) ≤ (p.1 + (p.2 - p.1) * ((r.1 : ℝ) / (1 : ℕ))) * (1 : ℕ) ∧
      (p.1 + (p.2 - p.1) * (((r.1 : ℝ) + 1) / (1 : ℕ))) * (1 : ℕ) ≤ r₀.1 + 1 := by
  intro p hp r
  simp only [cutIntervals, mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> refine ⟨0, ?_, ?_⟩ <;> simp [Fin.val_eq_zero] <;>
    linarith [hu.1, hu.2]

end BordismPresentation.StringNets
