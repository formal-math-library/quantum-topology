import Canon.Lemmas.Triangulation.SumPoints
import Canon.Lemmas.Triangulation.Amalgam

/-!
# The vertices of a disjoint union of triangulations

The vertices of the first part of a disjoint union come first and those of the second last. A map
between the vertices of two disjoint unions given on both parts carries simplices as its parts do.

## Main definitions

* `DefectTQFT.inlV`, `DefectTQFT.inrV`: the vertices of the parts.
* `DefectTQFT.sumMap`, `DefectTQFT.sumCasesV`: maps given on the two parts.
* `DefectTQFT.sumSwapEquiv`: the exchange of the parts.
-/

open Set Function AbstractSimplicialComplex

universe u

noncomputable section

namespace DefectTQFT

variable {X Y X' Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {T₁ : TriangulationB X} {T₂ : TriangulationB Y}
  {S₁ : TriangulationB X'} {S₂ : TriangulationB Y'}

/-- A vertex of the first part of a disjoint union. -/
def inlV (v : Fin T₁.numVertices) : Fin (T₁.sum T₂).numVertices :=
  Fin.castAdd T₂.numVertices v

/-- A vertex of the second part of a disjoint union. -/
def inrV (v : Fin T₂.numVertices) : Fin (T₁.sum T₂).numVertices :=
  Fin.natAdd T₁.numVertices v

/-- The vertices of the first part keep their order. -/
theorem strictMono_inlV : StrictMono (inlV (T₁ := T₁) (T₂ := T₂)) :=
  Fin.strictMono_castAdd _

/-- The vertices of the second part keep their order. -/
theorem strictMono_inrV : StrictMono (inrV (T₁ := T₁) (T₂ := T₂)) :=
  Fin.strictMono_natAdd _

/-- The first part comes before the second. -/
theorem inlV_lt_inrV (a : Fin T₁.numVertices) (b : Fin T₂.numVertices) :
    inlV (T₂ := T₂) a < inrV b := by
  show (a : ℕ) < T₁.numVertices + b
  omega

/-- The parts have no common vertex. -/
theorem inlV_ne_inrV (a : Fin T₁.numVertices) (b : Fin T₂.numVertices) :
    inlV (T₂ := T₂) a ≠ inrV b :=
  (inlV_lt_inrV a b).ne

/-- Every vertex of a disjoint union is in one of the parts. -/
theorem exists_inlV_or_inrV (v : Fin (T₁.sum T₂).numVertices) :
    (∃ a, inlV a = v) ∨ ∃ b, inrV b = v :=
  Fin.addCases (motive := fun v : Fin (T₁.numVertices + T₂.numVertices) =>
      (∃ a, inlV (T₁ := T₁) (T₂ := T₂) a = v) ∨ ∃ b, inrV (T₁ := T₁) (T₂ := T₂) b = v)
    (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) v

/-- A function on the vertices of a disjoint union given on the parts. -/
def sumCasesV {α : Type*} (f : Fin T₁.numVertices → α) (g : Fin T₂.numVertices → α)
    (v : Fin (T₁.sum T₂).numVertices) : α :=
  Fin.addCases f g v

/-- The value on the first part. -/
@[simp]
theorem sumCasesV_inlV {α : Type*} (f : Fin T₁.numVertices → α) (g : Fin T₂.numVertices → α)
    (a : Fin T₁.numVertices) : sumCasesV f g (inlV a) = f a :=
  Fin.addCases_left a

/-- The value on the second part. -/
@[simp]
theorem sumCasesV_inrV {α : Type*} (f : Fin T₁.numVertices → α) (g : Fin T₂.numVertices → α)
    (b : Fin T₂.numVertices) : sumCasesV f g (inrV b) = g b :=
  Fin.addCases_right b

/-- A map of disjoint unions given on the parts. -/
def sumMap (f : Fin T₁.numVertices → Fin S₁.numVertices)
    (g : Fin T₂.numVertices → Fin S₂.numVertices) :
    Fin (T₁.sum T₂).numVertices → Fin (S₁.sum S₂).numVertices :=
  sumCasesV (fun a => inlV (f a)) fun b => inrV (g b)

variable {f : Fin T₁.numVertices → Fin S₁.numVertices} {g : Fin T₂.numVertices → Fin S₂.numVertices}

/-- A map of disjoint unions of increasing maps is increasing. -/
theorem strictMono_sumMap (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (sumMap f g) := by
  intro x y h
  rcases exists_inlV_or_inrV x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases exists_inlV_or_inrV y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [sumMap, sumCasesV_inlV, sumCasesV_inrV]
  · exact strictMono_inlV (hf (strictMono_inlV.lt_iff_lt.1 h))
  · exact inlV_lt_inrV _ _
  · exact absurd (inlV_lt_inrV b a) h.asymm
  · exact strictMono_inrV (hg (strictMono_inrV.lt_iff_lt.1 h))

/-- The simplices of a disjoint union are those of the parts. -/
theorem mem_sum_faces {s : Finset (Fin (T₁.sum T₂).numVertices)} :
    s ∈ (T₁.sum T₂).faces ↔
      (∃ t ∈ T₁.faces, t.image inlV = s) ∨ ∃ t ∈ T₂.faces, t.image inrV = s :=
  T₁.mem_sum_faces T₂

/-- A set of vertices of the first part is a simplex when it is one of the part. -/
theorem image_inlV_mem {t : Finset (Fin T₁.numVertices)} :
    t.image inlV ∈ (T₁.sum T₂).faces ↔ t ∈ T₁.faces := by
  refine ⟨fun h => ?_, fun h => mem_sum_faces.2 (Or.inl ⟨t, h, rfl⟩)⟩
  rcases mem_sum_faces.1 h with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
  · rwa [← Finset.image_injective strictMono_inlV.injective he]
  · obtain ⟨v, hv⟩ := T₂.nonempty_of_mem u hu
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem inrV hv)
    exact absurd hw (inlV_ne_inrV w v)

/-- A set of vertices of the second part is a simplex when it is one of the part. -/
theorem image_inrV_mem {t : Finset (Fin T₂.numVertices)} :
    t.image inrV ∈ (T₁.sum T₂).faces ↔ t ∈ T₂.faces := by
  refine ⟨fun h => ?_, fun h => mem_sum_faces.2 (Or.inr ⟨t, h, rfl⟩)⟩
  rcases mem_sum_faces.1 h with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
  · obtain ⟨v, hv⟩ := T₁.nonempty_of_mem u hu
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem inlV hv)
    exact absurd hw.symm (inlV_ne_inrV v w)
  · rwa [← Finset.image_injective strictMono_inrV.injective he]

/-- No simplex meets both parts. -/
theorem inrV_notMem_of_inlV_mem {s : Finset (Fin (T₁.sum T₂).numVertices)}
    (hs : s ∈ (T₁.sum T₂).faces) {a : Fin T₁.numVertices} {b : Fin T₂.numVertices}
    (ha : inlV a ∈ s) : inrV b ∉ s := by
  intro hb
  rcases mem_sum_faces.1 hs with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hb
    exact inlV_ne_inrV w b hw
  · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 ha
    exact inlV_ne_inrV a w hw.symm

/-- A set of vertices in one part is the image of its trace there. -/
theorem eq_image_filter {α β : Type*} [Fintype α] [DecidableEq β] (k : α → β) {s : Finset β}
    (h : ∀ v ∈ s, ∃ a, k a = v) : s = (Finset.univ.filter fun a => k a ∈ s).image k :=
  Finset.ext fun v => by
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨i, rfl⟩ := h v hv
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 hi).2

/-- A map given on the parts carries simplices exactly as its parts do. -/
theorem image_sumMap_mem (hf : ∀ s, s.image f ∈ S₁.faces ↔ s ∈ T₁.faces)
    (hg : ∀ s, s.image g ∈ S₂.faces ↔ s ∈ T₂.faces)
    (s : Finset (Fin (T₁.sum T₂).numVertices)) :
    s.image (sumMap f g) ∈ (S₁.sum S₂).faces ↔ s ∈ (T₁.sum T₂).faces := by
  classical
  have hl : ∀ t : Finset (Fin T₁.numVertices), (t.image (inlV (T₂ := T₂))).image (sumMap f g) =
      (t.image f).image inlV := fun t => by
    simp [Finset.image_image, Function.comp_def, sumMap]
  have hr : ∀ t : Finset (Fin T₂.numVertices), (t.image (inrV (T₁ := T₁))).image (sumMap f g) =
      (t.image g).image inrV := fun t => by
    simp [Finset.image_image, Function.comp_def, sumMap]
  constructor
  · intro h
    have key : (∀ v ∈ s, ∃ i, inlV i = v) ∨ ∀ v ∈ s, ∃ j, inrV j = v := by
      rcases mem_sum_faces.1 h with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
      · refine Or.inl fun v hv => (exists_inlV_or_inrV v).resolve_right ?_
        rintro ⟨j, rfl⟩
        obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (ht.symm ▸ Finset.mem_image_of_mem _ hv)
        exact inlV_ne_inrV w (g j) (hw.trans (sumCasesV_inrV _ _ j))
      · refine Or.inr fun v hv => (exists_inlV_or_inrV v).resolve_left ?_
        rintro ⟨i, rfl⟩
        obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (ht.symm ▸ Finset.mem_image_of_mem _ hv)
        exact inlV_ne_inrV (f i) w (hw.trans (sumCasesV_inlV _ _ i)).symm
    rcases key with hk | hk
    · rw [eq_image_filter _ hk] at h ⊢
      rw [hl, image_inlV_mem, hf] at h
      exact image_inlV_mem.2 h
    · rw [eq_image_filter _ hk] at h ⊢
      rw [hr, image_inrV_mem, hg] at h
      exact image_inrV_mem.2 h
  · intro h
    rcases mem_sum_faces.1 h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [hl]; exact image_inlV_mem.2 ((hf t).2 ht)
    · rw [hr]; exact image_inrV_mem.2 ((hg t).2 ht)

/-- A point with the coordinates of a point of the first part gives that point. -/
theorem sum_apply_inlV (a : T₁.complex.stdRealization) (y : (T₁.sum T₂).complex.stdRealization)
    (h : ∀ v, y.1 (inlV v) = a.1 v) :
    (T₁.sum T₂).toHomeomorph y = Sum.inl (T₁.toHomeomorph a) :=
  T₁.sum_toHomeomorph_of_castAdd T₂ a y h

/-- A point with the coordinates of a point of the second part gives that point. -/
theorem sum_apply_inrV (b : T₂.complex.stdRealization) (y : (T₁.sum T₂).complex.stdRealization)
    (h : ∀ v, y.1 (inrV v) = b.1 v) :
    (T₁.sum T₂).toHomeomorph y = Sum.inr (T₂.toHomeomorph b) :=
  T₁.sum_toHomeomorph_of_natAdd T₂ b y h

/-- Every point of a disjoint union has the coordinates of a point of one part. -/
theorem exists_point_of_part (y : (T₁.sum T₂).complex.stdRealization) :
    (∃ a : T₁.complex.stdRealization, ∀ v, y.1 (inlV v) = a.1 v) ∨
      ∃ b : T₂.complex.stdRealization, ∀ v, y.1 (inrV v) = b.1 v := by
  classical
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  rcases mem_sum_faces.1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact Or.inl ⟨⟨_, closedFace_subset_realization T₁.complex ht
      (TriangulationB.comp_mem_closedFace_image strictMono_inlV.injective hy).1⟩, fun v => rfl⟩
  · exact Or.inr ⟨⟨_, closedFace_subset_realization T₂.complex ht
      (TriangulationB.comp_mem_closedFace_image strictMono_inrV.injective hy).1⟩, fun v => rfl⟩

/-- The exchange of the parts of a disjoint union. -/
def sumSwapEquiv (T₁ : TriangulationB X) (T₂ : TriangulationB Y) :
    Fin (T₁.sum T₂).numVertices ≃ Fin (T₂.sum T₁).numVertices where
  toFun := sumCasesV (fun a => inrV a) fun b => inlV b
  invFun := sumCasesV (fun b => inrV b) fun a => inlV a
  left_inv v := by rcases exists_inlV_or_inrV v with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp
  right_inv v := by rcases exists_inlV_or_inrV v with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp

/-- The exchange on the first part. -/
@[simp]
theorem sumSwapEquiv_inlV (a : Fin T₁.numVertices) :
    sumSwapEquiv T₁ T₂ (inlV a) = inrV a :=
  sumCasesV_inlV _ _ a

/-- The exchange on the second part. -/
@[simp]
theorem sumSwapEquiv_inrV (b : Fin T₂.numVertices) :
    sumSwapEquiv T₁ T₂ (inrV b) = inlV b :=
  sumCasesV_inrV _ _ b

end DefectTQFT
