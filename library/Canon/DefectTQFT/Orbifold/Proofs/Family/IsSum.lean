import Canon.DefectTQFT.Orbifold.Sum
import Canon.DefectTQFT.Orbifold.Proofs.Family.Sum
import Canon.DefectTQFT.Orbifold.Proofs.Family.Signs
import Canon.Lemmas.HQFT.StateSum.Existence.Gluing

/-!
# Ordered triangulations made of two

A triangulation of a disjoint union which restricts to triangulations of the two parts is, up to
the numbering of its vertices, their disjoint union: its vertices are those of the parts and a
simplex is a simplex of one part. The signs are those of the parts.

## Main definitions

* `DefectTQFT.OrderedTriangulation.IsSum.endIso`: the correspondence with the disjoint union.

## Main results

* `DefectTQFT.OrderedTriangulation.isSum_sum`
* `DefectTQFT.OrderedTriangulation.IsSum.sign_left`, `sign_right`
-/

open Set Function AbstractSimplicialComplex CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.OrderedTriangulation

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y}

/-- The disjoint union of two ordered triangulations is made of the two. -/
theorem isSum_sum : IsSum (τ₁.sum τ₂ : OrderedTriangulation (X ⊗ Y)) τ₁ τ₂ inlV inrV := by
  refine ⟨strictMono_inlV, strictMono_inrV, fun y => ?_, fun y => ?_⟩
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T := τ₁.toTriangulation) (T' := τ₁.toTriangulation.sum τ₂.toTriangulation)
      strictMono_inlV.injective (fun s hs => image_inlV_mem.2 hs) y
    have h : ∀ v, w.1 (inlV v) = y.1 v := fun v =>
      (congrFun hw _).trans (strictMono_inlV.injective.extend_apply _ _ v)
    exact ⟨w, h, sum_apply_inlV y w h⟩
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T := τ₂.toTriangulation) (T' := τ₁.toTriangulation.sum τ₂.toTriangulation)
      strictMono_inrV.injective (fun s hs => image_inrV_mem.2 hs) y
    have h : ∀ v, w.1 (inrV v) = y.1 v := fun v =>
      (congrFun hw _).trans (strictMono_inrV.injective.extend_apply _ _ v)
    exact ⟨w, h, sum_apply_inrV y w h⟩

variable {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- A point with given coordinates along an injective map of vertices has no others. -/
theorem eq_extend_of_comp_eq {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}
    {f : Fin T.numVertices → Fin τ.toTriangulation.numVertices} (hf : Function.Injective f)
    (y : T.complex.stdRealization) (y' : τ.toTriangulation.complex.stdRealization)
    (h : ∀ v, y'.1 (f v) = y.1 v) : (y' : _ → ℝ) = extend f (y : _ → ℝ) 0 := by
  classical
  obtain ⟨s, -, hy'⟩ := mem_iUnion₂.1 y'.2
  obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 y.2
  funext v
  by_cases hv : ∃ a, f a = v
  · obtain ⟨a, rfl⟩ := hv
    rw [hf.extend_apply, h]
  · rw [extend_apply' _ _ _ hv]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := y'.1)
      (Finset.subset_univ ((Finset.univ.image f) ∪ {v})) fun j _ _ => hy'.1.1 j
    rw [Finset.sum_union (by simpa using fun a ha => hv ⟨a, ha⟩),
      Finset.sum_image hf.injOn, Finset.sum_congr rfl (fun a _ => h a), hy.1.2, hy'.1.2,
      Finset.sum_singleton] at h1
    exact le_antisymm (show y'.1 v ≤ 0 by linarith) (hy'.1.1 v)

/-- An injective map along which all points are points carries simplices to simplices. -/
theorem image_mem_of_forall_exists {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}
    {f : Fin T.numVertices → Fin τ.toTriangulation.numVertices}
    (h : ∀ y : T.complex.stdRealization, ∃ y' : τ.toTriangulation.complex.stdRealization,
      ∀ v, y'.1 (f v) = y.1 v) {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces) :
    t.image f ∈ τ.toTriangulation.faces := by
  classical
  have hne := T.nonempty_of_mem t ht
  have hpos : (0 : ℝ) < t.card := Nat.cast_pos.2 hne.card_pos
  let w : Fin T.numVertices → ℝ := fun v => if v ∈ t then (t.card : ℝ)⁻¹ else 0
  have hw : w ∈ closedFace t := by
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
    · simp only [w]; split_ifs <;> positivity
    · simp only [w, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hpos.ne'
  obtain ⟨y', hy'⟩ := h ⟨w, closedFace_subset_realization T.complex ht hw⟩
  obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 y'.2
  refine τ.toTriangulation.down_closed r hr _ (fun v hv => ?_) (hne.image f)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
  by_contra hna
  have h0 := (hy' a).symm.trans (hyr.2 _ hna)
  exact (inv_pos.2 hpos).ne' ((if_pos ha).symm.trans h0)

/-- The simplices of the first part are simplices. -/
theorem IsSum.left_mem (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    ∀ s ∈ τ₁.toTriangulation.faces, s.image f₁ ∈ τ.toTriangulation.faces := fun _ hs =>
  image_mem_of_forall_exists (fun y => (h.exists_left y).imp fun _ hy => hy.1) hs

/-- The simplices of the second part are simplices. -/
theorem IsSum.right_mem (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    ∀ s ∈ τ₂.toTriangulation.faces, s.image f₂ ∈ τ.toTriangulation.faces := fun _ hs =>
  image_mem_of_forall_exists (fun y => (h.exists_right y).imp fun _ hy => hy.1) hs

/-- A point with the coordinates of one of the first part is that point. -/
theorem IsSum.left_apply (h : τ.IsSum τ₁ τ₂ f₁ f₂) (y : τ₁.toTriangulation.complex.stdRealization)
    (y' : τ.toTriangulation.complex.stdRealization) (hy : ∀ v, y'.1 (f₁ v) = y.1 v) :
    τ.toTriangulation.toHomeomorph y' = Sum.inl (τ₁.toTriangulation.toHomeomorph y) := by
  obtain ⟨z, hz, hz'⟩ := h.exists_left y
  rw [← hz', Subtype.ext ((eq_extend_of_comp_eq h.strictMono_left.injective y y' hy).trans
    (eq_extend_of_comp_eq h.strictMono_left.injective y z hz).symm)]

/-- A point with the coordinates of one of the second part is that point. -/
theorem IsSum.right_apply (h : τ.IsSum τ₁ τ₂ f₁ f₂) (y : τ₂.toTriangulation.complex.stdRealization)
    (y' : τ.toTriangulation.complex.stdRealization) (hy : ∀ v, y'.1 (f₂ v) = y.1 v) :
    τ.toTriangulation.toHomeomorph y' = Sum.inr (τ₂.toTriangulation.toHomeomorph y) := by
  obtain ⟨z, hz, hz'⟩ := h.exists_right y
  rw [← hz', Subtype.ext ((eq_extend_of_comp_eq h.strictMono_right.injective y y' hy).trans
    (eq_extend_of_comp_eq h.strictMono_right.injective y z hz).symm)]

/-- A point of a triangulation of a disjoint union has its coordinates in one part. -/
theorem IsSum.exists_extend (h : τ.IsSum τ₁ τ₂ f₁ f₂)
    (p : τ.toTriangulation.complex.stdRealization) :
    (∃ y : τ₁.toTriangulation.complex.stdRealization,
      (p : _ → ℝ) = extend f₁ (y : _ → ℝ) 0) ∨
      ∃ y : τ₂.toTriangulation.complex.stdRealization, (p : _ → ℝ) = extend f₂ (y : _ → ℝ) 0 := by
  have key : ∀ {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}
      {f : Fin T.numVertices → Fin τ.toTriangulation.numVertices}
      (j : Z → X.carrier ⊕ Y.carrier), Function.Injective f →
      (∀ s ∈ T.faces, s.image f ∈ τ.toTriangulation.faces) →
      (∀ (y : T.complex.stdRealization) (y' : τ.toTriangulation.complex.stdRealization),
        (∀ v, y'.1 (f v) = y.1 v) → τ.toTriangulation.toHomeomorph y' = j (T.toHomeomorph y)) →
      ∀ z, τ.toTriangulation.toHomeomorph p = j z →
      ∃ y : T.complex.stdRealization, (p : _ → ℝ) = extend f (y : _ → ℝ) 0 := by
    intro Z _ T f j hf hmem happ z hz
    obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hf hmem
      (T.toHomeomorph.symm z)
    refine ⟨T.toHomeomorph.symm z, ?_⟩
    have h' := happ (T.toHomeomorph.symm z) y' fun v =>
      (congrFun hy' _).trans (hf.extend_apply _ _ v)
    rw [Homeomorph.apply_symm_apply] at h'
    rw [τ.toTriangulation.toHomeomorph.injective (hz.trans h'.symm)]
    exact hy'
  rcases hp : τ.toTriangulation.toHomeomorph p with z | z
  · exact Or.inl (key Sum.inl h.strictMono_left.injective h.left_mem h.left_apply z hp)
  · exact Or.inr (key Sum.inr h.strictMono_right.injective h.right_mem h.right_apply z hp)

/-- The corner of a triangulation at one of its vertices. -/
def corner {Z : Type} [TopologicalSpace Z] (T : TriangulationB Z) (v : Fin T.numVertices) :
    T.complex.stdRealization :=
  ⟨Pi.single v 1, mem_iUnion₂.2 ⟨{v}, T.singleton_mem v, single_mem_stdSimplex ℝ v,
    fun _ hi => Pi.single_eq_of_ne (fun h => hi (Finset.mem_singleton.2 h)) 1⟩⟩

/-- The two parts have no common vertex. -/
theorem IsSum.ne (h : τ.IsSum τ₁ τ₂ f₁ f₂) (a : Fin τ₁.toTriangulation.numVertices)
    (b : Fin τ₂.toTriangulation.numVertices) : f₁ a ≠ f₂ b := by
  classical
  intro hab
  have hl := h.left_apply (corner _ a) (corner _ (f₁ a)) fun v => by
    simp [corner, Pi.single_apply, h.strictMono_left.injective.eq_iff]
  have hr := h.right_apply (corner _ b) (corner _ (f₁ a)) fun v => by
    simp [corner, Pi.single_apply, hab, h.strictMono_right.injective.eq_iff]
  exact Sum.inl_ne_inr (hl.symm.trans hr)

/-- Every vertex belongs to one of the parts. -/
theorem IsSum.exists_vertex (h : τ.IsSum τ₁ τ₂ f₁ f₂) (v : Fin τ.toTriangulation.numVertices) :
    (∃ a, f₁ a = v) ∨ ∃ b, f₂ b = v := by
  classical
  have key : ∀ {n : ℕ} {f : Fin n → Fin τ.toTriangulation.numVertices} {y : Fin n → ℝ},
      ((corner τ.toTriangulation v : _ → ℝ) = extend f y 0) → ∃ a, f a = v := fun hy => by
    by_contra hv
    have h1 := congrFun hy v
    rw [extend_apply' _ _ _ hv] at h1
    simp [corner] at h1
  rcases h.exists_extend (corner τ.toTriangulation v) with ⟨y, hy⟩ | ⟨y, hy⟩
  exacts [Or.inl (key hy), Or.inr (key hy)]

/-- The vertices of the disjoint union and those of the triangulation. -/
def IsSum.equiv (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    Fin (τ₁.toTriangulation.sum τ₂.toTriangulation).numVertices ≃
      Fin τ.toTriangulation.numVertices :=
  Equiv.ofBijective (sumCasesV f₁ f₂) ⟨fun a b hab => by
    rcases exists_inlV_or_inrV a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_inlV_or_inrV b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [sumCasesV_inlV, sumCasesV_inrV] at hab
    · rw [h.strictMono_left.injective hab]
    · exact absurd hab (h.ne a b)
    · exact absurd hab.symm (h.ne b a)
    · rw [h.strictMono_right.injective hab],
    fun v => by
      rcases h.exists_vertex v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨inlV a, sumCasesV_inlV _ _ a⟩, ⟨inrV b, sumCasesV_inrV _ _ b⟩]⟩

/-- The vertices of the first part. -/
@[simp]
theorem IsSum.equiv_inlV (h : τ.IsSum τ₁ τ₂ f₁ f₂) (a : Fin τ₁.toTriangulation.numVertices) :
    h.equiv (inlV a) = f₁ a :=
  sumCasesV_inlV _ _ a

/-- The vertices of the second part. -/
@[simp]
theorem IsSum.equiv_inrV (h : τ.IsSum τ₁ τ₂ f₁ f₂) (b : Fin τ₂.toTriangulation.numVertices) :
    h.equiv (inrV b) = f₂ b :=
  sumCasesV_inrV _ _ b

/-- A simplex is a simplex of one part. -/
theorem IsSum.exists_of_mem (h : τ.IsSum τ₁ τ₂ f₁ f₂)
    {s : Finset (Fin τ.toTriangulation.numVertices)} (hs : s ∈ τ.toTriangulation.faces) :
    (∃ t ∈ τ₁.toTriangulation.faces, t.image f₁ = s) ∨
      ∃ t ∈ τ₂.toTriangulation.faces, t.image f₂ = s := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, (Nat.sub_add_cancel
    (Finset.card_pos.2 (τ.toTriangulation.nonempty_of_mem s hs))).symm⟩
  -- the barycentre of `s` has `s` as its support
  let w : Fin τ.toTriangulation.numVertices → ℝ := fun v => if v ∈ s then ((k : ℝ) + 1)⁻¹ else 0
  have hw : w ∈ closedFace s := by
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
    · simp only [w]; split_ifs <;> positivity
    · simp only [w, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hk, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      exact mul_inv_cancel₀ (by positivity)
  have hsupp : ∀ v, w v ≠ 0 ↔ v ∈ s := fun v => by
    simp only [w]
    split_ifs with hv <;> simp [hv] <;> positivity
  have key : ∀ {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}
      {f : Fin T.numVertices → Fin τ.toTriangulation.numVertices}, Function.Injective f →
      ∀ y : T.complex.stdRealization, w = extend f (y : _ → ℝ) 0 →
      ∃ t ∈ T.faces, t.image f = s := by
    intro Z _ T f hf y hy
    refine ⟨_, TriangulationB.support_mem_faces y, Finset.ext fun v => ?_⟩
    rw [← hsupp, hy]
    by_cases hv : ∃ a, f a = v
    · obtain ⟨a, rfl⟩ := hv
      simp [hf.extend_apply, hf.eq_iff]
    · simp only [extend_apply' _ _ _ hv, Pi.zero_apply, ne_eq, not_true_eq_false, iff_false]
      exact fun h' => hv ((Finset.mem_image.1 h').imp fun a ha => ha.2)
  rcases h.exists_extend ⟨w, closedFace_subset_realization τ.toTriangulation.complex hs hw⟩ with
    ⟨y, hy⟩ | ⟨y, hy⟩
  exacts [Or.inl (key h.strictMono_left.injective y hy),
    Or.inr (key h.strictMono_right.injective y hy)]

/-- A triangulation made of two corresponds to their disjoint union. -/
def IsSum.endIso (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    EndIso (τ₁.toTriangulation.sum τ₂.toTriangulation) τ.toTriangulation
      (id : X.carrier ⊕ Y.carrier → X.carrier ⊕ Y.carrier) := by
  have hl : ∀ t : Finset (Fin τ₁.toTriangulation.numVertices),
      (t.image (inlV (T₂ := τ₂.toTriangulation))).image h.equiv = t.image f₁ := fun t => by
    simp [Finset.image_image, Function.comp_def]
  have hr : ∀ t : Finset (Fin τ₂.toTriangulation.numVertices),
      (t.image (inrV (T₁ := τ₁.toTriangulation))).image h.equiv = t.image f₂ := fun t => by
    simp [Finset.image_image, Function.comp_def]
  refine EndIso.ofParts h.equiv (fun s hs => ?_) (fun t ht => (hl t).symm ▸ h.left_mem t ht)
    (fun t ht => (hr t).symm ▸ h.right_mem t ht)
    (fun a y' hy => h.left_apply a y' fun v => by rw [← hy v, h.equiv_inlV])
    fun b y' hy => h.right_apply b y' fun v => by rw [← hy v, h.equiv_inrV]
  rcases h.exists_of_mem hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  exacts [Or.inl ⟨t, ht, hl t⟩, Or.inr ⟨t, ht, hr t⟩]

/-- The signs of the first part. -/
theorem IsSum.sign_left (h : τ.IsSum τ₁ τ₂ f₁ f₂) (s : τ₁.toTriangulation.Simplex m)
    (s' : τ.toTriangulation.Simplex m) (hs : s'.1 = s.1.image f₁) : τ.sign s' = τ₁.sign s :=
  τ₁.sign_eq_of_injective τ ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl _ _)
    (TriangulationB.toSingular_eq_comp h.strictMono_left h.left_apply s s' hs)

/-- The signs of the second part. -/
theorem IsSum.sign_right (h : τ.IsSum τ₁ τ₂ f₁ f₂) (s : τ₂.toTriangulation.Simplex m)
    (s' : τ.toTriangulation.Simplex m) (hs : s'.1 = s.1.image f₂) : τ.sign s' = τ₂.sign s :=
  τ₂.sign_eq_of_injective τ ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr _ _)
    (TriangulationB.toSingular_eq_comp h.strictMono_right h.right_apply s s' hs)

end DefectTQFT.OrderedTriangulation

end
