import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Reflecting one position coordinate

A change of sign of one of the position coordinates of the ambient space keeps the times and the
parameters, so it carries bordisms to bordisms over the same intervals and commutes with
reindexing: fields being moved by the differential, it is an endomorphism of the diagram of
bordisms with fields of any kind.

## Main definitions

* `CobordismGeneral.Values.reflectSpace j`: the reflection of the ambient space.
* `CobordismGeneral.Values.reflectFamily j`, `reflectStructured j`: the reflected families.
* `CobordismGeneral.Values.spaceReflection j`: the endomorphism of bordisms with fields.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (value basePoint fieldBord)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Values

variable {n m m' l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} (j : ℕ)

/-- The coefficient of the reflection of one position coordinate. -/
def spaceSign (r : ℕ) : ℝ := if r = j then -1 else 1

/-- The coefficient squares to one. -/
theorem spaceSign_mul_self (r : ℕ) : spaceSign j r * spaceSign j r = 1 := by
  unfold spaceSign
  split_ifs <;> norm_num

/-- The reflection of the ambient space in one position coordinate. -/
def reflectSpace (n : ℕ) (j : ℕ) : Ambient n →L[ℝ] Ambient n :=
  (ContinuousLinearMap.pi fun r ↦ spaceSign j r •
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))

/-- The positions of a reflected vector. -/
@[simp]
theorem reflectSpace_fst (e : Ambient n) (r : ℕ) :
    (reflectSpace n j e).1 r = spaceSign j r * e.1 r := rfl

/-- The reflection keeps the times. -/
@[simp]
theorem reflectSpace_snd (e : Ambient n) : (reflectSpace n j e).2 = e.2 := rfl

/-- Reflecting twice is the identity. -/
@[simp]
theorem reflectSpace_reflectSpace (e : Ambient n) :
    reflectSpace n j (reflectSpace n j e) = e := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  simp [← mul_assoc, spaceSign_mul_self]

/-- The reflection of points, keeping the parameter. -/
def reflectPoint (p : Point n l) : Point n l := (reflectSpace n j p.1, p.2)

/-- Reflecting a point twice is the identity. -/
@[simp]
theorem reflectPoint_reflectPoint (p : Point n l) : reflectPoint j (reflectPoint j p) = p :=
  Prod.ext (reflectSpace_reflectSpace j p.1) rfl

/-- The reflection of points is continuous. -/
theorem continuous_reflectPoint : Continuous (reflectPoint (n := n) (l := l) j) :=
  ((reflectSpace n j).continuous.comp continuous_fst).prodMk continuous_snd

/-- Vertical tangent spaces of reflected sets are reflected. -/
theorem verticalTangent_reflectPoint (M : Set (Point n l)) (p : Point n l) :
    verticalTangent (reflectPoint j ⁻¹' M) p =
      (verticalTangent M (reflectPoint j p)).map
        (reflectSpace n j : Ambient n →ₗ[ℝ] Ambient n) := by
  have key : ∀ (M : Set (Point n l)) (p : Point n l),
      (verticalTangent (reflectPoint j ⁻¹' M) p).map
          (reflectSpace n j : Ambient n →ₗ[ℝ] Ambient n) ≤
        verticalTangent M (reflectPoint j p) := fun M p ↦ by
    rw [verticalTangent, Submodule.map_span, Submodule.span_le, image_subset_iff]
    intro v hv
    refine Submodule.subset_span ?_
    have himage : reflectSpace n j '' fibre (reflectPoint j ⁻¹' M) p.2 ⊆
        fibre M (reflectPoint j p).2 := image_subset_iff.2 fun e he ↦ he
    obtain ⟨α, Fl, hFl, c, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hFl
    refine mem_tangentConeAt_of_seq Fl c (fun r ↦ reflectSpace n j (d r)) ?_
      (hmem.mono fun r hr ↦ himage ⟨_, hr, map_add _ _ _⟩) ?_
    · simpa [Function.comp_def] using ((reflectSpace n j).continuous.tendsto 0).comp hd
    · simpa [Function.comp_def, map_smul] using
        ((reflectSpace n j).continuous.tendsto v).comp hlim
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · exact ⟨_, key M p ⟨v, hv, rfl⟩, reflectSpace_reflectSpace j v⟩
  · have h := key (reflectPoint j ⁻¹' M) (reflectPoint j p)
    rwa [← preimage_comp, show reflectPoint j ∘ reflectPoint j = id from
      funext (reflectPoint_reflectPoint j), preimage_id, reflectPoint_reflectPoint] at h

/-- The reflection of finitely many position coordinates. -/
def reflectSpaceChart (N : ℕ) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun r : Fin N ↦ spaceSign j r •
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.snd ℝ _ _)

/-- Reflecting the coordinates twice is the identity. -/
theorem reflectSpaceChart_reflectSpaceChart (N : ℕ) (e : (Fin N → ℝ) × (Fin n → ℝ)) :
    reflectSpaceChart j N (reflectSpaceChart j N e) = e := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  simp [reflectSpaceChart, ← mul_assoc, spaceSign_mul_self]

/-- The inclusion of finitely many coordinates commutes with the reflection. -/
theorem reflectPoint_inclPoint (N : ℕ)
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    reflectPoint j (inclPoint N q) = inclPoint N (Prod.map (reflectSpaceChart j N) id q) := by
  refine Prod.ext (Prod.ext (funext fun r ↦ ?_) rfl) rfl
  by_cases h : r < N <;> simp [reflectPoint, inclPoint, reflectSpaceChart, h]

/-- A reflected family is a family of bordisms over the same grid. -/
theorem isBordismFamily_reflectPoint {I : IntervalGrid k l} {M : Set (Point n l)}
    (h : IsBordismFamily I M) : IsBordismFamily I (reflectPoint j ⁻¹' M) where
  mem_box p hp := h.mem_box (reflectPoint j p) hp
  exists_chart := by
    obtain ⟨N, hN, hsub⟩ := h.exists_chart
    refine ⟨N, fun p hp r hr ↦ ?_, ?_⟩
    · have := hN (reflectPoint j p) hp r hr
      rw [reflectPoint, reflectSpace_fst] at this
      exact (mul_eq_zero.1 this).resolve_left
        (left_ne_zero_of_mul_eq_one (spaceSign_mul_self j r))
    · convert hsub.image_of_retraction (reflectSpaceChart j N) (reflectSpaceChart j N)
        (reflectSpaceChart_reflectSpaceChart j N) using 1
      ext q
      refine ⟨fun hq ↦ ⟨Prod.map (reflectSpaceChart j N) id q, ?_, ?_⟩, ?_⟩
      · change inclPoint N _ ∈ M
        rw [← reflectPoint_inclPoint]
        exact hq
      · exact Prod.ext (reflectSpaceChart_reflectSpaceChart j N q.1) rfl
      · rintro ⟨q, hq, rfl⟩
        change reflectPoint j _ ∈ M
        rw [← reflectPoint_inclPoint, reflectPoint_reflectPoint]
        exact hq
  isClosed p hp hbox :=
    h.isClosed _ ((continuous_reflectPoint j).closure_preimage_subset M hp) hbox
  proper K hK hKI := by
    convert (h.proper K hK hKI).image (continuous_reflectPoint j) using 1
    ext p
    constructor
    · exact fun hp ↦ ⟨reflectPoint j p, hp, reflectPoint_reflectPoint j p⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨by simpa using hq.1, hq.2⟩
  bounded := Bornology.forall_isBounded_image_eval_iff.1 fun r ↦ by
    have hr := (Bornology.forall_isBounded_image_eval_iff.2 h.bounded r).isCompact_closure.image
      (continuous_const_mul (spaceSign j r))
    refine hr.isBounded.subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨(reflectPoint j p).1.1 r, subset_closure ⟨_, ⟨_, hp, rfl⟩, rfl⟩, ?_⟩
    simp [reflectPoint, ← mul_assoc, spaceSign_mul_self]
  submersive p hp i r hr w := by
    rw [verticalTangent_reflectPoint]
    obtain ⟨v, hv, hvw⟩ := h.submersive _ hp i r hr w
    exact ⟨reflectSpace n j v, ⟨v, hv, rfl⟩, fun i' hi' ↦ hvw i' hi'⟩

/-- **A family of bordisms with one position coordinate reflected.** -/
def reflectFamily (σ : BordismFamily n m k l) : BordismFamily n m k l where
  intervals := σ.intervals
  part β := reflectPoint j ⁻¹' σ.part β
  isBordismFamily β := isBordismFamily_reflectPoint j (σ.isBordismFamily β)
  disjoint _ _ h := (σ.disjoint h).preimage _

/-- The points of a reflected family. -/
theorem mem_total_reflectFamily {σ : BordismFamily n m k l} {p : Point n l} :
    p ∈ (reflectFamily j σ).total ↔ reflectPoint j p ∈ σ.total := by
  simp [BordismFamily.total, reflectFamily]

/-- The points of a reflected family form the preimage of those of the family. -/
theorem total_reflectFamily (σ : BordismFamily n m k l) :
    (reflectFamily j σ).total = reflectPoint j ⁻¹' σ.total :=
  Set.ext fun _ ↦ mem_total_reflectFamily j

/-- Reflection of families commutes with reindexing. -/
theorem reflectFamily_reindex (σ : BordismFamily n m k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    reflectFamily j (σ.reindex φ g f) = (reflectFamily j σ).reindex φ g f :=
  BordismFamily.ext rfl (funext fun _ ↦ rfl)

variable {D : FieldType n}

/-- A family with a field, reflected in one position coordinate, the values moved by the
reflection. -/
def reflectStructured (σ : StructuredFamily (fieldStructure D) m k a) :
    StructuredFamily (fieldStructure D) m k a :=
  ⟨reflectFamily j σ.family, ({
    value := fun p ↦ D.map (reflectSpace n j : Ambient n →ₗ[ℝ] Ambient n)
      (value σ ⟨reflectPoint j p.1, (mem_total_reflectFamily j).1 p.2⟩)
    continuous_value := D.continuous_map
      ((reflectSpace n j).continuous.comp continuous_snd)
      ((σ.str : TangentField D σ.family.total).continuous_value.comp
        (((continuous_reflectPoint j).comp continuous_subtype_val).subtype_mk _))
    isAdmissible := fun p ↦ by
      have e := (congrArg (verticalTangent · p.1) (total_reflectFamily j σ.family)).trans
        (verticalTangent_reflectPoint j σ.family.total p.1)
      rw [e]
      exact D.isAdmissible_map ((σ.str : TangentField D σ.family.total).isAdmissible
          ⟨_, (mem_total_reflectFamily j).1 p.2⟩)
        (Function.LeftInverse.injective (reflectSpace_reflectSpace j)).injOn } :
      TangentField D (reflectFamily j σ.family).total)⟩

/-- Reflection of families with fields commutes with reindexing. -/
theorem reflectStructured_reindex (σ : StructuredFamily (fieldStructure D) m k b)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    reflectStructured j (σ.reindex φ g f) = (reflectStructured j σ).reindex φ g f :=
  StructuredFamily.eq_of_value_eq (reflectFamily_reindex j σ.family φ g f)
    fun _ _ _ ↦ congrArg (fun q ↦ D.map (reflectSpace n j : Ambient n →ₗ[ℝ] Ambient n)
      (value σ q)) (Subtype.ext rfl)

/-- **Reflecting one position coordinate, as a map of the diagram of bordisms with fields.** -/
def spaceReflection (D : FieldType n) (j : ℕ) : fieldBord D ⟶ fieldBord D where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ reflectStructured j
        (σ : StructuredFamily (fieldStructure D) _ _ _)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        reflectStructured_reindex j (σ : StructuredFamily (fieldStructure D) _ _ _) _ _ _ }
  naturality d d' u := NatTrans.ext <| funext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    change reflectStructured j (((fieldBord D).map u).app L σ :
      StructuredFamily (fieldStructure D) _ _ _) = ((fieldBord D).map u).app L
        (reflectStructured j (σ : StructuredFamily (fieldStructure D) _ _ _))
    rw [Opens.fieldBord_map_apply]
    exact (reflectStructured_reindex j (σ : StructuredFamily (fieldStructure D) _ _ _) _ _ _).trans
      (Opens.fieldBord_map_apply u
        (reflectStructured j (σ : StructuredFamily (fieldStructure D) _ _ _))).symm

end CobordismGeneral.Values
