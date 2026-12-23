import Canon.Lemmas.DefectTQFT.VectorTheory.StackValue

/-!
# The values of braids

A drawing without coupons whose ribbons run from the bottom to the top sends basis indices to basis
indices.

## Main results

* `RibbonDiagramB.VectorSpaces.existsUnique_label`: the labels of such a drawing are determined at
  the bottom.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe u

noncomputable section

variable {k : Type u} [Field k]

namespace RibbonGraphB.Diagram

variable {A B : Boundary (FGModuleCat.{u} k)} {ι : Type*} {γ : ι → ℝ → ℝ × ℝ × ℝ}

theorem exists_image_subset (D : Diagram A B) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hsub : γ '' Icc 0 1 ⊆ Prod.fst '' D.network.points) :
    ∃ r, γ '' Icc 0 1 ⊆ D.strand r '' Icc 0 1 := by
  rw [image_fst_points_network] at hsub
  have h := exists_range_subset_of_pairwise_disjoint (X := Icc (0 : ℝ) 1) D.isClosed_image_strand
    (fun _ _ h => D.disjoint_image_strand h) (hγ.comp continuous_subtype_val)
  rw [range_comp, Subtype.range_coe] at h
  exact h hsub

theorem exists_eq_level (D : Diagram A B) {r : Fin D.graph.ribbons} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.strand r '' Icc 0 1) (h : p.2.2 = 0 ∨ p.2.2 = 1) :
    ∃ e, p = D.strand r (level e) := by
  obtain ⟨s, hs, rfl⟩ := hp
  by_contra hn
  have := (D.strand_mem_openCube r s hs fun e _ hse => hn ⟨e, hse ▸ rfl⟩).2
  rcases h with h | h <;> simp [h] at this

/-- Curves on the ribbons of a diagram that rise from the bottom to the top are disjoint. -/
theorem pairwise_disjoint (D : Diagram A B) (hγ : ∀ i, Continuous (γ i))
    (hh : ∀ i s, (γ i s).2.2 = s) (hsub : ∀ i, γ i '' Icc 0 1 ⊆ Prod.fst '' D.network.points)
    (hinj : Function.Injective fun i => γ i 0) :
    Pairwise (Function.onFun Disjoint fun i => γ i '' Icc 0 1) := by
  refine fun i j hij => disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨r, hr⟩ := D.exists_image_subset (hγ i) (hsub i)
  obtain ⟨r', hr'⟩ := D.exists_image_subset (hγ j) (hsub j)
  obtain rfl : r = r' := by
    by_contra h
    exact disjoint_left.1 (D.disjoint_image_strand h) (hr hp) (hr' hp')
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨e₁, h₁⟩ := D.exists_eq_level (hr (mem_image_of_mem _ h0)) (.inl (hh i 0))
  obtain ⟨e₂, h₂⟩ := D.exists_eq_level (hr (mem_image_of_mem _ h1)) (.inr (hh i 1))
  obtain ⟨e₃, h₃⟩ := D.exists_eq_level (hr' (mem_image_of_mem _ h0)) (.inl (hh j 0))
  have h₁₂ : e₁ ≠ e₂ := fun e => by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (h₁.trans (e ▸ h₂.symm))
    simp [hh] at this
  have h₂₃ : e₃ ≠ e₂ := fun e => by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (h₃.trans (e ▸ h₂.symm))
    simp [hh] at this
  obtain rfl : e₁ = e₃ := by
    revert h₁₂ h₂₃
    cases e₁ <;> cases e₂ <;> cases e₃ <;> simp
  exact hij (hinj (h₁.trans h₃.symm))

/-- The labels of a diagram are constant along curves on it. -/
theorem label_eq (D : Diagram A B) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hsub : γ '' Icc 0 1 ⊆ Prod.fst '' D.network.points) {c : ℝ × ℝ × ℝ → ℕ}
    (hc : c ∈ DefectTQFT.labels D.network.points) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : c (γ s) = c (γ t) :=
  (isPreconnected_Icc.image γ hγ.continuousOn).constant (hc.1.mono hsub) (mem_image_of_mem γ hs)
    (mem_image_of_mem γ ht)

end RibbonGraphB.Diagram

namespace RibbonDiagramB.VectorSpaces

variable {X Y : Row k} {ι : Type*} [Finite ι] {γ : ι → ℝ → ℝ × ℝ × ℝ} {V : ι → ℕ}

theorem entryIndex_lt (a : Index X) (j : Fin (ends X).length) :
    entryIndex a j < dim (rowEnd X j) :=
  (List.forall₂_iff_get.1 (forall₂_flat a)).2 j.1 (j.2.trans_eq (forall₂_flat a).length_eq.symm) j.2

/-- **The labels of a braid** are determined by those at the bottom, which are arbitrary. -/
theorem existsUnique_label (D : Diagram (boundary X) (boundary Y)) (hγ : ∀ i, Continuous (γ i))
    (hh : ∀ i s, (γ i s).2.2 = s)
    (hD : D.network.points = ⋃ i, (γ i '' Icc 0 1) ×ˢ ({V i} : Set ℕ))
    (hinj : Function.Injective fun i => γ i 0) (a : Index X) :
    ∃! c, c ∈ DefectTQFT.labels D.network.points ∧ (rowPoints X 0).map c = flat a := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hd := D.pairwise_disjoint hγ hh (fun i => by
    rw [hD, DefectTQFT.image_fst_iUnion_prod]
    exact subset_iUnion (fun i => γ i '' Icc 0 1) i) hinj
  have hb := DefectTQFT.bijOn_labels_iUnion (V := V)
    (fun i => (isCompact_Icc.image (hγ i)).isClosed)
    (fun i => isPreconnected_Icc.image _ (hγ i).continuousOn) hd fun i => mem_image_of_mem (γ i) h0
  rw [← hD] at hb
  -- the curve at an entry of the row
  have hex : ∀ j : Fin (ends X).length, ∃ i, γ i 0 = (1 / 2, rowY X j, 0) ∧
      V i = dim (rowEnd X j) := fun j => by
    have hj := mem_points_bottom D _ ((mem_boundary_pts_iff X).2 ⟨j, rfl⟩)
    rw [hD] at hj
    obtain ⟨i, ⟨s, -, hs⟩, hV⟩ := mem_iUnion.1 hj
    obtain rfl : s = 0 := (hh i s).symm.trans (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hs)
    exact ⟨i, hs, hV.symm⟩
  choose τ hτ hV using hex
  have hτ' : Function.Bijective τ := by
    refine ⟨fun j j' h => (strictMono_rowY X).injective ?_, fun i => ?_⟩
    · exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ((hτ j).symm.trans ((congrArg (γ · 0) h).trans
        (hτ j')))
    · have hi : γ i 0 ∈ Prod.fst '' D.network.points := by
        rw [hD, DefectTQFT.image_fst_iUnion_prod]
        exact mem_iUnion.2 ⟨i, mem_image_of_mem _ h0⟩
      obtain ⟨b, hb, e⟩ := mem_rowPoints_iff.1 ((mem_rowPoints_zero_iff D).2 ⟨hi, hh i 0⟩)
      obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 hb
      exact ⟨j, hinj ((hτ j).trans e.symm)⟩
  let σ := Equiv.ofBijective τ hτ'
  have hrow : ∀ c : ℝ × ℝ × ℝ → ℕ, (rowPoints X 0).map c = flat a ↔
      (fun i => c (γ i 0)) = fun i => entryIndex a (σ.symm i) := fun c => by
    rw [map_rowPoints_eq_flat_iff, ← σ.surjective.injective_comp_right.eq_iff]
    refine Eq.congr (funext fun j => congrArg c (hτ j).symm) (funext fun j => ?_)
    exact congrArg (entryIndex a) (σ.symm_apply_apply j).symm
  have hl : (fun i => entryIndex a (σ.symm i)) ∈ {l : ι → ℕ | ∀ i, l i < V i} := fun i => by
    have := hV (σ.symm i)
    rw [show τ (σ.symm i) = i from σ.apply_symm_apply i] at this
    exact this ▸ entryIndex_lt a _
  obtain ⟨c, hc, e⟩ := hb.surjOn hl
  exact ⟨c, ⟨hc, (hrow c).2 e⟩, fun c' hc' => hb.injOn hc'.1 hc (((hrow c').1 hc'.2).trans e.symm)⟩

theorem coupons_network_eq_empty {D : Diagram (boundary X) (boundary Y)} (hD : D.figure.2 = ∅) :
    D.network.coupons = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨c, rfl⟩
  exact hD.subset ⟨c, rfl⟩

/-- The curve of a tube over an entry of a row. -/
def tubeCurve (P : ℝ → Block) (X : Row k) (j : Fin (ends X).length) (t : ℝ) : ℝ × ℝ × ℝ :=
  Block.tube P (1 / 2, rowY X j, t)

theorem continuous_tubeCurve {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (j : Fin (ends X).length) :
    Continuous (tubeCurve P X j) :=
  (Block.contDiff_tube hP).continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem points_tubeFigure {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (X : Row k) :
    (fun z => (z.1, Module.finrank k z.2.2.2)) '' ((boundary X).tubeFigure P).1 =
      ⋃ j, (tubeCurve P X j '' Icc 0 1) ×ˢ ({dim (rowEnd X j)} : Set ℕ) := by
  ext x
  simp only [mem_image, Boundary.mem_tubeFigure_fst _ hP, mem_iUnion]
  constructor
  · rintro ⟨z, ⟨a, ha, t, ht, x, -, y, -, w, rfl⟩, rfl⟩
    obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
    exact ⟨j, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨j, ⟨t, ht, h₁⟩, h₂⟩
    exact ⟨_, ⟨_, (mem_boundary_pts_iff X).2 ⟨j, rfl⟩, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩,
      Prod.ext h₁ h₂.symm⟩

/-- The values of a full turn, or of vertical ribbons. -/
theorem drawnValue_tube {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (h0 : P 0 = Block.one)
    (h1 : P 1 = Block.one) {D : Diagram (boundary X) (boundary X)}
    (hD : D.figure = (boundary X).tubeFigure P) (a b : Index X) :
    drawnValue D a b = if b = a then 1 else 0 := by
  have hpts : D.network.points =
      ⋃ j, (tubeCurve P X j '' Icc 0 1) ×ˢ ({dim (rowEnd X j)} : Set ℕ) := by
    rw [← points_tubeFigure hP, ← hD]
    rfl
  have he : ∀ j, tubeCurve P X j 0 = (1 / 2, rowY X j, 0) := fun j => by
    simp [tubeCurve, Block.tube, h0]
  have he' : ∀ j, tubeCurve P X j 1 = (1 / 2, rowY X j, 1) := fun j => by
    simp [tubeCurve, Block.tube, h1]
  refine DefectTQFT.Network.value_of_existsUnique (coupons_network_eq_empty
    (by rw [hD, Boundary.tubeFigure_snd])) (existsUnique_label D (continuous_tubeCurve hP)
      (fun _ _ => rfl) hpts (fun i j h => (strictMono_rowY X).injective ?_) a) fun c hc => ?_
  · simp only [he] at h
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  · have h : (rowPoints X 1).map c = (rowPoints X 0).map c := by
      rw [map_rowPoints, map_rowPoints]
      refine congrArg List.ofFn (funext fun j => ?_)
      rw [← he, ← he']
      refine D.label_eq (continuous_tubeCurve hP j) ?_ hc (by simp) (by simp)
      rw [hpts, DefectTQFT.image_fst_iUnion_prod]
      exact subset_iUnion (fun j => tubeCurve P X j '' Icc 0 1) j
    rw [h]
    exact and_congr_right fun h => h ▸ (flat_injective.eq_iff.trans eq_comm)

/-- The curve of an entry of a row that slides to its place in another row. -/
def slideCurve {X Y : Row k} (h : ends X = ends Y) (j : Fin (ends X).length) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  Block.tube (Block.slide ((places X)[j.1]'(j.2.trans_eq (length_places X).symm))
    ((places Y)[j.1]'(j.2.trans_eq ((congrArg List.length h).trans (length_places Y).symm))))
    (1 / 2, 1 / 2, t)

theorem points_struct {X Y : Row k} (h : ends X = ends Y) :
    (fun z => (z.1, Module.finrank k z.2.2.2)) ''
      (⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
        (point z.2).tubeFigure (Block.slide z.1.1 z.1.2) : Figure (FGModuleCat.{u} k)).1 =
      ⋃ j, (slideCurve h j '' Icc 0 1) ×ˢ ({dim (rowEnd X j)} : Set ℕ) := by
  have hY : (places Y).length = (ends X).length := by rw [length_places, h]
  rw [iSup_mem_list_eq_iSup_fin (((places X).zip (places Y)).zip (ends X))
    (by rw [List.length_zip, List.length_zip, length_places, hY, min_self, min_self])
    (fun z => (point z.2).tubeFigure (Block.slide z.1.1 z.1.2) : _ → Figure (FGModuleCat.{u} k))]
  ext x
  simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_image, mem_iUnion,
    Boundary.mem_tubeFigure_fst _ (Block.contDiff_slide _ _), List.getElem_zip]
  constructor
  · rintro ⟨z, ⟨j, a, rfl, t, ht, x, -, y, -, w, rfl⟩, rfl⟩
    exact ⟨j, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨j, ⟨t, ht, h₁⟩, h₂⟩
    exact ⟨_, ⟨j, _, rfl, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, Prod.ext h₁ h₂.symm⟩

/-- The values of a rebracketing. -/
theorem drawnValue_struct (s : X ⟶ Y) {D : Diagram (boundary X) (boundary Y)}
    (hD : D.figure = (RibbonDiagramB.struct s : RibbonDiagramB (FGModuleCat.{u} k) X Y).figure)
    (a : Index X) (b : Index Y) : drawnValue D a b = if flat a = flat b then 1 else 0 := by
  have h := ends_eq_of_hom s
  have hpts : D.network.points =
      ⋃ j, (slideCurve h j '' Icc 0 1) ×ˢ ({dim (rowEnd X j)} : Set ℕ) := by
    rw [← points_struct h]
    exact congrArg (fun F : Figure (FGModuleCat k) => (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ) × FGModuleCat k => (z.1, Module.finrank k z.2.2.2)) '' F.1) hD
  have hc : ∀ j, Continuous (slideCurve h j) := fun j =>
    (Block.contDiff_tube (Block.contDiff_slide _ _)).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hfst : ∀ {X : Row k} {m : Block} (hm : m ∈ places X),
      m.app (1 / 2, 1 / 2) = (1 / 2, (m.app (1 / 2, 1 / 2)).2) := fun {X m} hm =>
    Prod.ext (congrArg Prod.fst (app_lin_of_mem_places X hm).1 :) rfl
  have he : ∀ j, slideCurve h j 0 = (1 / 2, rowY X j, 0) := fun j => by
    simp only [slideCurve, Block.tube, Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    rw [hfst (List.getElem_mem _)]
    rfl
  have he' : ∀ j, slideCurve h j 1 =
      (1 / 2, rowY Y (Fin.cast (congrArg List.length h) j), 1) := fun j => by
    simp only [slideCurve, Block.tube, Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    rw [hfst (List.getElem_mem _)]
    rfl
  refine DefectTQFT.Network.value_of_existsUnique (coupons_network_eq_empty ?_)
    (existsUnique_label D hc (fun _ _ => rfl) hpts
      (fun i j h => (strictMono_rowY X).injective ?_) a) fun c hc' => ?_
  · rw [hD]
    exact eq_empty_of_forall_notMem fun w hw => (arrows_figure (.struct s)).le ⟨w, hw, rfl⟩
  · simp only [he] at h
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  · have h : (rowPoints Y 1).map c = (rowPoints X 0).map c := by
      rw [map_rowPoints, map_rowPoints]
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, h]) fun i h₁ h₂ => ?_
      rw [List.length_ofFn] at h₂
      rw [List.getElem_ofFn, List.getElem_ofFn, ← he ⟨i, h₂⟩]
      refine .trans (congrArg c (he' ⟨i, h₂⟩).symm) ?_
      refine D.label_eq (hc ⟨i, h₂⟩) ?_ hc' (by simp) (by simp)
      rw [hpts, DefectTQFT.image_fst_iUnion_prod]
      exact subset_iUnion (fun j => slideCurve h j '' Icc 0 1) _
    rw [h]
    exact and_congr_right fun h => h ▸ Iff.rfl

theorem side_eq_tube {P : ℝ → Block} {t : ℝ} {b : Bool}
    (h : P t = if b then Block.rHalf else Block.lHalf) (x y : ℝ) :
    Block.tube P (x, y, t) = side b (x, y, t) := by
  simp only [side, Block.tube, h]

/-- The values of a crossing. -/
theorem drawnValue_crossing {P Q : ℝ → Block} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hP0 : P 0 = Block.lHalf) (hP1 : P 1 = Block.rHalf) (hQ0 : Q 0 = Block.rHalf)
    (hQ1 : Q 1 = Block.lHalf) {D : Diagram (boundary (X.tensor Y)) (boundary (Y.tensor X))}
    (hD : D.figure = (boundary X).tubeFigure P ⊔ (boundary Y).tubeFigure Q)
    (a : Index (X.tensor Y)) (b : Index (Y.tensor X)) :
    drawnValue D a b = if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0 := by
  let γ : Fin (ends X).length ⊕ Fin (ends Y).length → ℝ → ℝ × ℝ × ℝ :=
    Sum.elim (tubeCurve P X) (tubeCurve Q Y)
  let V : Fin (ends X).length ⊕ Fin (ends Y).length → ℕ :=
    Sum.elim (fun j => dim (rowEnd X j)) fun j => dim (rowEnd Y j)
  have hpts : D.network.points = ⋃ i, (γ i '' Icc 0 1) ×ˢ ({V i} : Set ℕ) := by
    have : D.network.points = (fun z => (z.1, Module.finrank k z.2.2.2)) ''
        (((boundary X).tubeFigure P).1 ∪ ((boundary Y).tubeFigure Q).1) := by
      rw [Diagram.network, hD]
      rfl
    rw [this, image_union, points_tubeFigure hP, points_tubeFigure hQ, iUnion_sum]
    rfl
  have hc : ∀ i, Continuous (γ i) := by
    rintro (j | j)
    exacts [continuous_tubeCurve hP j, continuous_tubeCurve hQ j]
  have hX0 : ∀ j, γ (.inl j) 0 = side false (1 / 2, rowY X j, 0) := fun j => side_eq_tube hP0 _ _
  have hX1 : ∀ j, γ (.inl j) 1 = side true (1 / 2, rowY X j, 1) := fun j => side_eq_tube hP1 _ _
  have hY0 : ∀ j, γ (.inr j) 0 = side true (1 / 2, rowY Y j, 0) := fun j => side_eq_tube hQ0 _ _
  have hY1 : ∀ j, γ (.inr j) 1 = side false (1 / 2, rowY Y j, 1) := fun j => side_eq_tube hQ1 _ _
  have hinj : Function.Injective fun i => γ i 0 := by
    rintro (i | i) (j | j) h
    · simp only [hX0] at h
      rw [(strictMono_rowY X).injective
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (side_injective _ h))]
    · simp only [hX0, hY0] at h
      exact (side_ne (rowY_mem X i) (rowY_mem Y j) h).elim
    · simp only [hX0, hY0] at h
      exact (side_ne (rowY_mem X j) (rowY_mem Y i) h.symm).elim
    · simp only [hY0] at h
      rw [(strictMono_rowY Y).injective
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (side_injective _ h))]
  refine DefectTQFT.Network.value_of_existsUnique (coupons_network_eq_empty
    (by simp [hD, Boundary.tubeFigure_snd])) (existsUnique_label D hc
      (by rintro (j | j) t <;> rfl) hpts hinj a) fun c hc' => ?_
  have hlab : ∀ i, c (γ i 1) = c (γ i 0) := fun i => by
    refine D.label_eq (hc i) ?_ hc' (by simp) (by simp)
    rw [hpts, DefectTQFT.image_fst_iUnion_prod]
    exact subset_iUnion (fun j => γ j '' Icc 0 1) i
  have hX : (rowPoints X 1).map (c ∘ side true) = (rowPoints X 0).map (c ∘ side false) := by
    rw [map_rowPoints, map_rowPoints]
    refine congrArg List.ofFn (funext fun j => ?_)
    rw [Function.comp_apply, Function.comp_apply, ← hX0, ← hX1, hlab]
  have hY : (rowPoints Y 1).map (c ∘ side false) = (rowPoints Y 0).map (c ∘ side true) := by
    rw [map_rowPoints, map_rowPoints]
    refine congrArg List.ofFn (funext fun j => ?_)
    rw [Function.comp_apply, Function.comp_apply, ← hY0, ← hY1, hlab]
  simp only [rowPoints_tensor, List.map_append, List.map_map, hX, hY]
  refine and_congr_right fun h => ?_
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by
    rw [List.length_map, length_rowPoints, (forall₂_flat a.1).length_eq])
  rw [h₁, h₂]
  exact ((flat_injective (X := Y.tensor X)).eq_iff (a := (a.2, a.1)) (b := b)).trans
    (Prod.ext_iff.trans and_comm)

end RibbonDiagramB.VectorSpaces

end
