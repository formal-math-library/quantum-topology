/-
Gluing isomorphisms of stratified complexes along subcomplexes.
-/
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation

/-!
# Subcomplexes and gluing

* `DefectTQFT.StratifiedComplex.Sub P₁ P`: `P₁` is a subcomplex of `P`.
* `DefectTQFT.StratifiedComplex.exists_iso_of_cover`: isomorphisms of the two halves of a complex
  that agree on their common points glue.
* `union_assoc`, `Sub.union_left`, `Sub.union_right`: the subcomplexes of a union.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P P' P₁ P₂ Q Q₁ Q₂ : StratifiedComplex L c}

/-- The simplices of `P₁` are simplices of `P` with the same labels and, where they are top in
their strata, the same signs. -/
structure Sub (P₁ P : StratifiedComplex L c) : Prop where
  label_eq : ∀ s ∈ P₁.faces, P.label s = P₁.label s
  orient_eq : ∀ s, P₁.IsTop s → P.orient s = P₁.orient s

theorem IsTop.mem_faces {s : Finset ℕ} (h : P.IsTop s) : s ∈ P.faces := by
  obtain ⟨x, hx, -⟩ := h
  exact StratifiedComplex.mem_faces.2 (by rw [hx]; rfl)

namespace Sub

theorem refl (P : StratifiedComplex L c) : Sub P P :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem mem_faces (h : Sub P₁ P) {s : Finset ℕ} (hs : s ∈ P₁.faces) : s ∈ P.faces :=
  StratifiedComplex.mem_faces.2 (by rw [h.label_eq s hs]; exact hs)

theorem isTop (h : Sub P₁ P) {s : Finset ℕ} (hs : P₁.IsTop s) : P.IsTop s := by
  obtain ⟨x, hx, hc⟩ := hs
  exact ⟨x, (h.label_eq s (StratifiedComplex.mem_faces.2 (by rw [hx]; rfl))).trans hx, hc⟩

theorem isTop_iff (h : Sub P₁ P) {s : Finset ℕ} (hs : s ∈ P₁.faces) :
    P.IsTop s ↔ P₁.IsTop s := by
  simp only [IsTop, h.label_eq s hs]

theorem trans (h : Sub P₁ P) (h' : Sub P P') : Sub P₁ P' :=
  ⟨fun s hs => (h'.label_eq s (h.mem_faces hs)).trans (h.label_eq s hs),
    fun s hs => (h'.orient_eq s (h.isTop hs)).trans (h.orient_eq s hs)⟩

/-- Every point of a subcomplex is a point of the complex. -/
theorem mem_points (h : Sub P₁ P) (x : P₁.Space) : x.1 ∈ P.points :=
  mem_points_of_mem_faces (h.mem_faces x.2.2.2.1) x.2.1
    (fun _ hv => eq_zero_of_support_subset x subset_rfl hv)
    (sum_eq_one P₁ x (Finset.filter_subset _ _) subset_rfl)

/-- A point of a subcomplex in the complex. -/
def point (h : Sub P₁ P) (x : P₁.Space) : P.Space := ⟨x.1, h.mem_points x⟩

theorem val_point (h : Sub P₁ P) (x : P₁.Space) : (h.point x).1 = x.1 := rfl

theorem continuous_point (h : Sub P₁ P) : Continuous h.point :=
  continuous_induced_rng.2 continuous_subtype_val

theorem injective_point (h : Sub P₁ P) : Function.Injective h.point :=
  fun _ _ he => Subtype.ext (congrArg Subtype.val he :)

theorem support_point (h : Sub P₁ P) (x : P₁.Space) : P.support x.1 = P₁.support x.1 := by
  ext v
  exact (ne_zero_iff_mem_support (h.point x) v).symm.trans (ne_zero_iff_mem_support x v)

theorem labelAt_point (h : Sub P₁ P) (x : P₁.Space) : P.labelAt (h.point x) = P₁.labelAt x := by
  rw [labelAt, labelAt, ← h.label_eq _ x.2.2.2.1]
  exact congrArg P.label (h.support_point x)

/-- A point of the complex whose simplex lies in the subcomplex is a point of it. -/
theorem mem_points_of_support (h : Sub P₁ P) (x : P.Space) {s : Finset ℕ} (hs : s ∈ P₁.faces)
    (hx : P.support x.1 ⊆ s) : x.1 ∈ P₁.points :=
  mem_points_of_mem_faces hs x.2.1 (fun _ hv => eq_zero_of_support_subset x hx hv)
    (sum_eq_one P x (subset_vertexFinset (h.mem_faces hs)) hx)

end Sub

/-- A complex covered by two subcomplexes is covered pointwise. -/
theorem exists_point_of_cover (h₁ : Sub P₁ P) (h₂ : Sub P₂ P)
    (hP : P.faces ⊆ P₁.faces ∪ P₂.faces) (x : P.Space) :
    (∃ y, h₁.point y = x) ∨ ∃ y, h₂.point y = x :=
  (hP x.2.2.2.1).imp (fun hs => ⟨⟨x.1, h₁.mem_points_of_support x hs subset_rfl⟩, rfl⟩)
    fun hs => ⟨⟨x.1, h₂.mem_points_of_support x hs subset_rfl⟩, rfl⟩

/-- A map out of a covered complex that is an affine selection on the halves is one. -/
theorem isAffineSelectionAt_of_cover (h₁ : Sub P₁ P) (h₂ : Sub P₂ P)
    (hP : P.faces ⊆ P₁.faces ∪ P₂.faces) (F : P.Space → ℕ → ℝ)
    (hF₁ : ∀ y, PL.IsAffineSelectionAt Subtype.val (F ∘ h₁.point) y)
    (hF₂ : ∀ y, PL.IsAffineSelectionAt Subtype.val (F ∘ h₂.point) y) (x : P.Space) :
    PL.IsAffineSelectionAt Subtype.val F x := by
  classical
  have key : ∀ {R : StratifiedComplex L c} (h : Sub R P),
      (∀ y, PL.IsAffineSelectionAt Subtype.val (F ∘ h.point) y) →
      ∃ (U : Set P.Space) (A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ))), U ∈ 𝓝 x ∧
        ∀ y, h.point y ∈ U → ∃ a ∈ A, F (h.point y) = a y.1 := fun {R} h hR => by
    by_cases hx : x ∈ range h.point
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨U, hU, A, hA⟩ := hR y
      rw [(h.continuous_point.isClosedEmbedding
        h.injective_point).isEmbedding.isInducing.nhds_eq_comap]
        at hU
      obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
      exact ⟨V, A, hV, fun z hz => hA z (hVU hz)⟩
    · exact ⟨(range h.point)ᶜ, ∅,
        (h.continuous_point.isClosedEmbedding
          h.injective_point).isClosed_range.isOpen_compl.mem_nhds
          hx, fun y hy => absurd (mem_range_self y) hy⟩
  obtain ⟨U₁, A₁, hU₁, hA₁⟩ := key h₁ hF₁
  obtain ⟨U₂, A₂, hU₂, hA₂⟩ := key h₂ hF₂
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, A₁ ∪ A₂, fun y hy => ?_⟩
  rcases exists_point_of_cover h₁ h₂ hP y with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨a, ha, he⟩ := hA₁ z hy.1
    exact ⟨a, Finset.mem_union_left _ ha, he⟩
  · obtain ⟨a, ha, he⟩ := hA₂ z hy.2
    exact ⟨a, Finset.mem_union_right _ ha, he⟩

section Glue

variable (h₁ : Sub P₁ P) (h₂ : Sub P₂ P) (k₁ : Sub Q₁ Q) (k₂ : Sub Q₂ Q)
  (e₁ : Iso P₁ Q₁) (e₂ : Iso P₂ Q₂)

/-- The orientation of a glued map on tuples in a simplex of one half. -/
theorem orientation_glue_aux (F : P.Space → Q.Space)
    (hF : ∀ y, F (h₁.point y) = k₁.point (e₁.toHomeomorph y)) {s t : Finset ℕ} {k : ℕ}
    (hs : s.card = k) (ht : t.card = k) (p : Fin k → P.Space) (hsP : s ∈ P₁.faces)
    (hsT : P.IsTop s) (htT : Q.IsTop t) (hps : ∀ a, P.support (p a).1 ⊆ s)
    (hpt : ∀ a, Q.support (F (p a)).1 ⊆ t) (hp : IsAffineOnHull F p)
    (h0 : frameDet s hs (fun a => (p a).1) ≠ 0)
    (h0' : frameDet t ht (fun a => (F (p a)).1) ≠ 0) :
    0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
      (((Q.orient t : ℤ) : ℝ) * frameDet t ht fun a => (F (p a)).1) := by
  classical
  let q : Fin k → P₁.Space := fun a => ⟨(p a).1, h₁.mem_points_of_support (p a) hsP (hps a)⟩
  have hq : ∀ a, h₁.point (q a) = p a := fun a => rfl
  have himg : ∀ a, (e₁.toHomeomorph (q a)).1 = (F (p a)).1 := fun a =>
    (congrArg Subtype.val (hF (q a))).symm
  have hk : 0 < k := hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces hsP)
  let w : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  have hw : w ∈ stdSimplex ℝ (Fin k) :=
    ⟨fun _ => by positivity, by simp [w, (Nat.cast_pos.2 hk).ne']⟩
  obtain ⟨x, hx1, hx2⟩ := hp w hw
  have hxs : P.support x.1 ⊆ s := fun v hv => by
    by_contra hvs
    refine (ne_zero_iff_mem_support x v).2 hv ?_
    rw [hx1, Finset.sum_apply]
    exact Finset.sum_eq_zero fun a _ => by
      simp [eq_zero_of_support_subset (p a) (hps a) hvs]
  have htQ : t ∈ Q₁.faces := by
    let x' : P₁.Space := ⟨x.1, h₁.mem_points_of_support x hsP hxs⟩
    have hFx : (F x).1 = (e₁.toHomeomorph x').1 := congrArg Subtype.val (hF x')
    have hsub : t ⊆ Q₁.support (e₁.toHomeomorph x').1 := fun v hv => by
      obtain ⟨a, ha⟩ := exists_ne_zero_of_frameDet_ne_zero h0' hv
      refine (ne_zero_iff_mem_support _ v).1 ?_
      rw [← hFx, hx2, Finset.sum_apply]
      refine (Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩).ne'
      · exact mul_nonneg (hw.1 b) ((F (p b)).2.1 v)
      · exact mul_pos (by positivity) (lt_of_le_of_ne ((F (p a)).2.1 v) (Ne.symm ha))
    exact Q₁.isSome_of_subset (e₁.toHomeomorph x').2.2.2.1 hsub
      (Finset.card_pos.1 (ht ▸ hk))
  have hsT₁ := (h₁.isTop_iff hsP).1 hsT
  have htT₁ := (k₁.isTop_iff htQ).1 htT
  have h := e₁.orientation_eq s t k hs ht q hsT₁ htT₁
    (fun a => (h₁.support_point (q a)).ge.trans (hps a))
    (fun a => (k₁.support_point _).ge.trans (by rw [himg]; exact hpt a))
    (fun v hv => by
      obtain ⟨y, hy1, hy2⟩ := hp v hv
      have hys : P.support y.1 ⊆ s := fun u hu => by
        by_contra hus
        refine (ne_zero_iff_mem_support y u).2 hu ?_
        rw [hy1, Finset.sum_apply]
        exact Finset.sum_eq_zero fun a _ => by
          simp [eq_zero_of_support_subset (p a) (hps a) hus]
      refine ⟨⟨y.1, h₁.mem_points_of_support y hsP hys⟩, hy1, ?_⟩
      simp only [himg]
      rw [← hy2]
      exact (congrArg Subtype.val (hF ⟨y.1, h₁.mem_points_of_support y hsP hys⟩)).symm)
    h0 (by simpa only [himg] using h0')
  simp only [himg] at h
  rw [h₁.orient_eq s hsT₁, k₁.orient_eq t htT₁]
  exact h

/-- Isomorphisms of the halves of a complex that agree, in both directions, on the common points
glue to an isomorphism. -/
theorem exists_iso_of_cover (hP : P.faces ⊆ P₁.faces ∪ P₂.faces)
    (hQ : Q.faces ⊆ Q₁.faces ∪ Q₂.faces)
    (agree : ∀ y z, y.1 = z.1 → (e₁.toHomeomorph y).1 = (e₂.toHomeomorph z).1)
    (agree' : ∀ y z, y.1 = z.1 →
      (e₁.toHomeomorph.symm y).1 = (e₂.toHomeomorph.symm z).1) :
    ∃ e : Iso P Q, (∀ y, e.toHomeomorph (h₁.point y) = k₁.point (e₁.toHomeomorph y)) ∧
      ∀ z, e.toHomeomorph (h₂.point z) = k₂.point (e₂.toHomeomorph z) := by
  classical
  have hex : ∀ x, ∃ x' : Q.Space,
      (∀ y, h₁.point y = x → k₁.point (e₁.toHomeomorph y) = x') ∧
      ∀ z, h₂.point z = x → k₂.point (e₂.toHomeomorph z) = x' := fun x => by
    rcases exists_point_of_cover h₁ h₂ hP x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · refine ⟨_, fun y' hy => by rw [h₁.injective_point hy],
        fun z hz => Subtype.ext ?_⟩
      exact (agree y z (congrArg Subtype.val hz).symm).symm
    · refine ⟨_, fun y hy => Subtype.ext ?_,
        fun z' hz => by rw [h₂.injective_point hz]⟩
      exact agree y z (congrArg Subtype.val hy)
  choose F hF₁ hF₂ using hex
  have hF₁' : ∀ y, F (h₁.point y) = k₁.point (e₁.toHomeomorph y) :=
    fun y => (hF₁ _ y rfl).symm
  have hF₂' : ∀ z, F (h₂.point z) = k₂.point (e₂.toHomeomorph z) :=
    fun z => (hF₂ _ z rfl).symm
  have hinj : Function.Injective F := fun x x' he => by
    rcases exists_point_of_cover h₁ h₂ hP x with ⟨y, rfl⟩ | ⟨z, rfl⟩ <;>
      rcases exists_point_of_cover h₁ h₂ hP x' with ⟨y', rfl⟩ | ⟨z', rfl⟩
    · rw [hF₁', hF₁'] at he
      rw [e₁.toHomeomorph.injective (k₁.injective_point he)]
    · rw [hF₁', hF₂'] at he
      have h := agree' _ _ (congrArg Subtype.val he)
      rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h
      exact Subtype.ext h
    · rw [hF₂', hF₁'] at he
      have h := agree' _ _ (congrArg Subtype.val he).symm
      rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h
      exact Subtype.ext h.symm
    · rw [hF₂', hF₂'] at he
      rw [e₂.toHomeomorph.injective (k₂.injective_point he)]
  have hsurj : Function.Surjective F := fun x => by
    rcases exists_point_of_cover k₁ k₂ hQ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨h₁.point (e₁.toHomeomorph.symm y), by rw [hF₁', Homeomorph.apply_symm_apply]⟩
    · exact ⟨h₂.point (e₂.toHomeomorph.symm z), by rw [hF₂', Homeomorph.apply_symm_apply]⟩
  have hr : range h₁.point ∪ range h₂.point = univ := eq_univ_of_forall fun x =>
    (exists_point_of_cover h₁ h₂ hP x).imp id id
  have hon : ∀ {R R' : StratifiedComplex L c} (h : Sub R P) (k : Sub R' Q) (e : Iso R R'),
      (∀ y, F (h.point y) = k.point (e.toHomeomorph y)) → ContinuousOn F (range h.point) :=
    fun {R R'} h k e he => by
      rw [← Set.image_univ]
      refine ((h.continuous_point.isClosedEmbedding h.injective_point).isEmbedding.isInducing
        |>.continuousOn_image_iff).2 ?_
      simp only [continuousOn_univ]
      exact (k.continuous_point.comp e.toHomeomorph.continuous).congr fun y => (he y).symm
  have hcont : Continuous F := continuousOn_univ.1 <| hr ▸
    (hon h₁ k₁ e₁ hF₁').union_of_isClosed (hon h₂ k₂ e₂ hF₂')
      (h₁.continuous_point.isClosedEmbedding h₁.injective_point).isClosed_range
      (h₂.continuous_point.isClosedEmbedding h₂.injective_point).isClosed_range
  let E : P.Space ≃ Q.Space := Equiv.ofBijective F ⟨hinj, hsurj⟩
  let H : P.Space ≃ₜ Q.Space := Continuous.homeoOfEquivCompactToT2 (f := E) hcont
  have hH : ∀ x, H x = F x := fun _ => rfl
  have hH₁ : ∀ y, H (h₁.point y) = k₁.point (e₁.toHomeomorph y) := hF₁'
  have hH₂ : ∀ z, H (h₂.point z) = k₂.point (e₂.toHomeomorph z) := hF₂'
  refine ⟨{
    toHomeomorph := H
    isPL := isAffineSelectionAt_of_cover h₁ h₂ hP _
      (fun y => (e₁.isPL y).congr_of_eventuallyEq
        (Eventually.of_forall fun z => congrArg Subtype.val (hH₁ z)))
      (fun y => (e₂.isPL y).congr_of_eventuallyEq
        (Eventually.of_forall fun z => congrArg Subtype.val (hH₂ z)))
    isPL_symm := isAffineSelectionAt_of_cover k₁ k₂ hQ _
      (fun y => (e₁.isPL_symm y).congr_of_eventuallyEq (Eventually.of_forall fun z =>
        congrArg Subtype.val (a₂ := h₁.point (e₁.toHomeomorph.symm z))
          (H.symm_apply_eq.2 (by
          show k₁.point z = H (h₁.point (e₁.toHomeomorph.symm z))
          rw [hH₁, Homeomorph.apply_symm_apply]))))
      (fun y => (e₂.isPL_symm y).congr_of_eventuallyEq (Eventually.of_forall fun z =>
        congrArg Subtype.val (a₂ := h₂.point (e₂.toHomeomorph.symm z))
          (H.symm_apply_eq.2 (by
          show k₂.point z = H (h₂.point (e₂.toHomeomorph.symm z))
          rw [hH₂, Homeomorph.apply_symm_apply]))))
    labelAt_eq := fun x => by
      rcases exists_point_of_cover h₁ h₂ hP x with ⟨y, rfl⟩ | ⟨z, rfl⟩
      · rw [hH₁, k₁.labelAt_point, h₁.labelAt_point]; exact e₁.labelAt_eq y
      · rw [hH₂, k₂.labelAt_point, h₂.labelAt_point]; exact e₂.labelAt_eq z
    orientation_eq := fun s t k hs ht p hsT htT hps hpt hp h0 h0' =>
      (hP hsT.mem_faces).elim
        (fun h => orientation_glue_aux h₁ k₁ e₁ H hH₁ hs ht p h hsT htT hps hpt hp h0 h0')
        (fun h => orientation_glue_aux h₂ k₂ e₂ H hH₂ hs ht p h hsT htT hps hpt hp h0 h0') },
    hH₁, hH₂⟩

end Glue

/-- The first complex is a subcomplex of the union. -/
theorem Sub.union_left (P Q : StratifiedComplex L c) : Sub P (P.union Q) := by
  refine ⟨fun s hs => Option.or_of_isSome hs, fun s hs => if_pos hs.mem_faces⟩

/-- The second complex is a subcomplex of the union when the first has the same data on the
common simplices. -/
theorem Sub.union_right {P Q : StratifiedComplex L c}
    (hl : ∀ s ∈ P.faces, s ∈ Q.faces → P.label s = Q.label s)
    (ho : ∀ s, P.IsTop s → Q.IsTop s → P.orient s = Q.orient s) : Sub Q (P.union Q) := by
  have hlab : ∀ s ∈ Q.faces, (P.union Q).label s = Q.label s := fun s hs => by
    show (P.label s).or (Q.label s) = _
    by_cases hP : (P.label s).isSome
    · rw [Option.or_of_isSome hP, hl s hP hs]
    · rw [Option.not_isSome_iff_eq_none.1 hP, Option.none_or]
  refine ⟨hlab, fun s hs => ?_⟩
  show (if (P.label s).isSome then P.orient s else Q.orient s) = _
  split_ifs with hP
  · refine ho s ?_ hs
    obtain ⟨x, hx, hc⟩ := hs
    exact ⟨x, (hl s hP (StratifiedComplex.mem_faces.2 (by rw [hx]; rfl))).trans hx, hc⟩
  · rfl

/-- The simplices of a union. -/
theorem faces_union (P Q : StratifiedComplex L c) : (P.union Q).faces = P.faces ∪ Q.faces := by
  ext s
  simp [union, faces]

/-- The union of complexes is associative. -/
theorem union_assoc (P Q R : StratifiedComplex L c) :
    (P.union Q).union R = P.union (Q.union R) := by
  ext s : 2
  · exact Option.or_assoc
  · simp only [union]
    by_cases hP : (P.label s).isSome <;> by_cases hQ : (Q.label s).isSome <;>
      simp [hP, hQ]

end DefectTQFT.StratifiedComplex

end
