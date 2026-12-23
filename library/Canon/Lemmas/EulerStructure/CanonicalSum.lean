/-
The canonical correspondence of Euler structures on a disjoint union.
-/
import Canon.Lemmas.EulerStructure.CanonicalBall
import Canon.Lemmas.EulerStructure.SmoothSum
import Canon.Lemmas.EulerStructure.Sum
import Canon.Lemmas.Triangulation.SumPoints

/-!
# The canonical correspondence of Euler structures on a disjoint union

On the disjoint union `M ⊕ N` of two compact manifolds, with the triangulation, the CW structure and
the Euler structures made of those of `M` and of `N`, the canonical correspondence is the
correspondence on `M` and the correspondence on `N`
(`SmoothEulerStructure.isCanonical_sum_iff`).  In particular two corresponding Euler structures on
each of two connected manifolds give corresponding Euler structures on a manifold with two
components.

## Main definitions and results

* `TriangulationB.IsPart`: one triangulation as a part of another.  The singular field and the
  barycentres of the part are those of the triangulation.
* `AlgebraicTopology.exists_map_val_eq_inl_add_inr_iff`: singular chains of a subset of `X ⊕ Y`.
* `SmoothEulerStructure.IsSummand.exists_closedBall_iff`: balls in the components of a summand.
* `SmoothEulerStructure.isCanonical_sum_iff`: the correspondence on a disjoint union.
-/

open Set Function AbstractSimplicialComplex Topology
open scoped Manifold

noncomputable section

universe u

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The triangulation `T₀` of `X` is the part of the triangulation `T` of `Y` that lies in the
image of `X` under the injective map `j`, which no other simplex of `T` meets; the map `g` sends the
vertices of `T₀` to vertices of `T`. -/
structure IsPart (T₀ : TriangulationB X) (T : TriangulationB Y) (j : X → Y)
    (g : Fin T₀.numVertices → Fin T.numVertices) : Prop where
  injective : Injective g
  injective_map : Injective j
  image_mem (t : Finset (Fin T₀.numVertices)) : t ∈ T₀.faces → t.image g ∈ T.faces
  exists_image_eq (s : Finset (Fin T.numVertices)) : s ∈ T.faces →
    (∃ t ∈ T₀.faces, t.image g = s) ∨ Disjoint (T.simplex s) (range j)
  apply (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization) :
    (∀ v, (y' : Fin T.numVertices → ℝ) (g v) = (y : Fin T₀.numVertices → ℝ) v) →
      T.toHomeomorph y' = j (T₀.toHomeomorph y)

section Part

variable {T₀ : TriangulationB X} {T : TriangulationB Y} {j : X → Y}
  {g : Fin T₀.numVertices → Fin T.numVertices} {t : Finset (Fin T₀.numVertices)}

/-- The closed simplices of a part of a triangulation. -/
theorem IsPart.simplex_image (h : IsPart T₀ T j g) (ht : t ∈ T₀.faces) :
    T.simplex (t.image g) = j '' T₀.simplex t := by
  ext z
  constructor
  · rintro ⟨y', hy', rfl⟩
    have h1 := (comp_mem_closedFace_image h.injective hy').1
    exact ⟨_, ⟨⟨_, closedFace_subset_realization T₀.complex ht h1⟩, h1, rfl⟩,
      (h.apply _ y' fun _ => rfl).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have h1 := extend_mem_closedFace h.injective hy
    exact ⟨⟨_, closedFace_subset_realization T.complex (h.image_mem t ht) h1⟩, h1,
      h.apply y _ fun v => h.injective.extend_apply _ _ v⟩

/-- A nonempty subset of a part of a triangulation is a closed simplex of the part exactly when it
is a closed simplex of the triangulation. -/
theorem IsPart.exists_simplex_iff (h : IsPart T₀ T j g) {C : Set X} (hC : C.Nonempty) {k : ℕ} :
    (∃ s ∈ T.faces, s.card = k ∧ j '' C = T.simplex s) ↔
      ∃ t ∈ T₀.faces, t.card = k ∧ C = T₀.simplex t := by
  constructor
  · rintro ⟨s, hs, hk, hs'⟩
    obtain ⟨t, ht, rfl⟩ | hd := h.exists_image_eq s hs
    · exact ⟨t, ht, (Finset.card_image_of_injective t h.injective).symm.trans hk,
        h.injective_map.image_injective (hs'.trans (h.simplex_image ht))⟩
    · obtain ⟨x, hx⟩ := hC
      exact (disjoint_left.1 hd (hs' ▸ mem_image_of_mem j hx) (mem_range_self x)).elim
  · rintro ⟨t, ht, hk, rfl⟩
    exact ⟨_, h.image_mem t ht, (Finset.card_image_of_injective t h.injective).trans hk,
      (h.simplex_image ht).symm⟩

/-- The barycentres of the closed simplices of a part of a triangulation. -/
theorem IsPart.isBarycentre_image_iff (h : IsPart T₀ T j g) (ht : t ∈ T₀.faces) {x : X} :
    T.IsBarycentre (t.image g) (j x) ↔ T₀.IsBarycentre t x := by
  have hc : (t.image g).card = t.card := Finset.card_image_of_injective t h.injective
  constructor
  · rintro ⟨y', hy', h1⟩
    have h2 : (y' : Fin T.numVertices → ℝ) ∈ closedFace (t.image g) :=
      ⟨realization_subset_stdSimplex _ y'.2, fun i hi => by rw [hy', if_neg hi]⟩
    have h3 := (comp_mem_closedFace_image h.injective h2).1
    refine ⟨⟨_, closedFace_subset_realization T₀.complex ht h3⟩, fun v => ?_, h.injective_map ?_⟩
    · show (y' : Fin T.numVertices → ℝ) (g v) = _
      rw [hy', hc]
      exact if_congr (by simp [h.injective.eq_iff]) rfl rfl
    · rw [← h1]
      exact (h.apply _ y' fun _ => rfl).symm
  · rintro ⟨y, hy, rfl⟩
    have h2 : (y : Fin T₀.numVertices → ℝ) ∈ closedFace t :=
      ⟨realization_subset_stdSimplex _ y.2, fun i hi => by rw [hy, if_neg hi]⟩
    have h3 := extend_mem_closedFace h.injective h2
    refine ⟨⟨_, closedFace_subset_realization T.complex (h.image_mem t ht) h3⟩, fun a => ?_,
      h.apply y _ fun v => h.injective.extend_apply _ _ v⟩
    show extend g (y : Fin T₀.numVertices → ℝ) 0 a = _
    by_cases ha : ∃ v, g v = a
    · obtain ⟨v, rfl⟩ := ha
      rw [h.injective.extend_apply, hy, hc]
      exact if_congr (by simp [h.injective.eq_iff]) rfl rfl
    · rw [extend_apply' _ _ _ ha, if_neg fun h => ha ((Finset.mem_image.1 h).imp fun _ h => h.2)]
      rfl

/-- Extending by zero commutes with the field `barycentreField`. -/
theorem barycentreField_extend (hg : Injective g) (y : Fin T₀.numVertices → ℝ) :
    barycentreField (extend g y 0) = extend g (barycentreField y) 0 := by
  funext a
  by_cases ha : ∃ v, g v = a
  · obtain ⟨v, rfl⟩ := ha
    rw [hg.extend_apply]
    simp only [barycentreField, hg.extend_apply]
    rw [← Fintype.sum_of_injective g hg (fun v => y v ^ 2) (fun a => extend g y 0 a ^ 2)
      (fun a ha => by rw [extend_apply' _ _ _ ha]; simp) fun v => by rw [hg.extend_apply]]
  · rw [extend_apply' _ _ _ ha]
    simp [barycentreField, extend_apply' _ _ _ ha]

open SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
  [ChartedSpace H Y]

/-- A function on the coordinates of the whole triangulation which agrees with its homeomorphism on
a simplex of the part gives such a function for the part, and the derivatives correspond. -/
theorem IsPart.exists_restrict (h : IsPart T₀ T j g) (hj : IsSummand I j) (ht : t ∈ T₀.faces)
    {G : (Fin T.numVertices → ℝ) → Y}
    (hG : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace (t.image g) → G y = T.toHomeomorph y) (x : X) :
    ∃ G₀ : (Fin T₀.numVertices → ℝ) → X,
      (∀ y : T₀.complex.stdRealization,
        (y : Fin T₀.numVertices → ℝ) ∈ closedFace t → G₀ y = T₀.toHomeomorph y) ∧
      (ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I 1 G (closedFace (t.image g)) →
        ContMDiffOn 𝓘(ℝ, Fin T₀.numVertices → ℝ) I 1 G₀ (closedFace t)) ∧
      ∀ y ∈ closedFace t, ∀ L : (Fin T.numVertices → ℝ) →L[ℝ] E,
        HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I G (closedFace (t.image g))
          (extend g y 0) L →
        HasMFDerivWithinAt 𝓘(ℝ, Fin T₀.numVertices → ℝ) I G₀ (closedFace t) y
          (L.comp (ExtendByZero.linearMap ℝ g).toContinuousLinearMap) := by
  obtain ⟨r, hr, hrj⟩ := hj.exists_retraction x
  have hrj' : ∀ x, r (j x) = x := congrFun hrj
  let Q : (Fin T₀.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    (ExtendByZero.linearMap ℝ g).toContinuousLinearMap
  have hQ : MapsTo Q (closedFace t) (closedFace (t.image g)) :=
    fun y hy => extend_mem_closedFace h.injective hy
  have hGQ : ∀ y : T₀.complex.stdRealization, (y : Fin T₀.numVertices → ℝ) ∈ closedFace t →
      G (Q y) = j (T₀.toHomeomorph y) := fun y hy =>
    (hG ⟨Q y, closedFace_subset_realization T.complex (h.image_mem t ht) (hQ hy)⟩ (hQ hy)).trans
      (h.apply y _ fun v => h.injective.extend_apply _ _ v)
  refine ⟨r ∘ G ∘ Q, fun y hy => ?_, fun hc => ?_, fun y hy L hL => ?_⟩
  · rw [comp_apply, comp_apply, hGQ y hy, hrj']
  · exact hr.comp_contMDiffOn (hc.comp Q.contMDiff.contMDiffOn hQ)
  · have h1 := hL.comp y Q.hasMFDerivAt.hasMFDerivWithinAt hQ
    have h2 := (hr.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt y h1
    have h3 := hGQ ⟨y, closedFace_subset_realization T₀.complex ht hy⟩ hy
    have h4 : mfderiv I I r (G (Q y)) = ContinuousLinearMap.id ℝ E := by
      rw [h3]
      exact hj.mfderiv_retraction hr hrj _
    rw [comp_apply, h4] at h2
    exact h2

/-- A function on the coordinates of a part of a triangulation which agrees with its homeomorphism
on a simplex gives such a function for the whole triangulation, and the derivatives correspond. -/
theorem IsPart.exists_extend (h : IsPart T₀ T j g) (hj : IsSummand I j) (ht : t ∈ T₀.faces)
    {G₀ : (Fin T₀.numVertices → ℝ) → X}
    (hG₀ : ∀ y : T₀.complex.stdRealization,
      (y : Fin T₀.numVertices → ℝ) ∈ closedFace t → G₀ y = T₀.toHomeomorph y) :
    ∃ G : (Fin T.numVertices → ℝ) → Y,
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace (t.image g) → G y = T.toHomeomorph y) ∧
      ∀ y ∈ closedFace t, ∀ L : (Fin T₀.numVertices → ℝ) →L[ℝ] E,
        HasMFDerivWithinAt 𝓘(ℝ, Fin T₀.numVertices → ℝ) I G₀ (closedFace t) y L →
        HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I G (closedFace (t.image g)) (extend g y 0)
          (L.comp (ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (g b))) := by
  let P : (Fin T.numVertices → ℝ) →L[ℝ] (Fin T₀.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (g b)
  have hP : MapsTo P (closedFace (t.image g)) (closedFace t) :=
    fun y hy => (comp_mem_closedFace_image h.injective hy).1
  refine ⟨j ∘ G₀ ∘ P, fun y hy => ?_, fun y hy L hL => ?_⟩
  · have h1 := hG₀ ⟨P y, closedFace_subset_realization T₀.complex ht (hP hy)⟩ (hP hy)
    exact (congrArg j h1).trans (h.apply _ y fun _ => rfl).symm
  · have hy' : P (extend g y 0) = y := funext fun v => h.injective.extend_apply _ _ v
    have h1 := HasMFDerivWithinAt.comp (extend g y 0) (I' := 𝓘(ℝ, Fin T₀.numVertices → ℝ))
      (hy'.symm ▸ hL) P.hasMFDerivAt.hasMFDerivWithinAt hP
    exact (hj.hasMFDerivAt _).comp_hasMFDerivWithinAt _ h1

variable [IsManifold I 1 X] [IsManifold I 1 Y]

/-- A part of a `C¹` triangulation is a `C¹` triangulation. -/
theorem IsPart.isOfClass (h : IsPart T₀ T j g) (hj : IsSummand I j) (hT : T.IsOfClass I 1) :
    T₀.IsOfClass I 1 := by
  refine ⟨le_rfl, fun t ht => ?_⟩
  obtain ⟨G, hG, hGc, hGL⟩ := hT.2 _ (h.image_mem t ht)
  obtain ⟨y₀, hy₀⟩ : (closedFace t).Nonempty := by
    obtain ⟨v, hv⟩ := T₀.nonempty_of_mem t ht
    exact ⟨_, single_mem_closedFace hv⟩
  obtain ⟨G₀, hG₀, hG₀c, -⟩ := h.exists_restrict hj ht hG
    (T₀.toHomeomorph ⟨y₀, closedFace_subset_realization T₀.complex ht hy₀⟩)
  refine ⟨G₀, hG₀, hG₀c hGc, fun y hy L hL v hv hsum h0 => ?_⟩
  obtain ⟨G', hG', hL'⟩ := h.exists_extend hj ht hG₀
  have hGG' : ∀ z ∈ closedFace (t.image g), G z = G' z := fun z hz =>
    (hG ⟨z, closedFace_subset_realization T.complex (h.image_mem t ht) hz⟩ hz).trans
      (hG' ⟨z, closedFace_subset_realization T.complex (h.image_mem t ht) hz⟩ hz).symm
  have hy' := extend_mem_closedFace h.injective hy
  have hv' : ∀ b, extend g v 0 (g b) = v b := h.injective.extend_apply v 0
  have h1 := hGL _ hy' _ ((hL' y hy L hL).congr_mono hGG' (hGG' _ hy') subset_rfl) (extend g v 0)
    (fun a ha => ?_) ?_ ?_
  · exact funext fun b => (hv' b).symm.trans (congrFun h1 (g b))
  · by_cases hb : ∃ b, g b = a
    · obtain ⟨b, rfl⟩ := hb
      rw [hv', hv b fun hb => ha (Finset.mem_image_of_mem g hb)]
    · exact extend_apply' _ _ _ hb
  · exact (Fintype.sum_of_injective g h.injective v _ (fun a ha => extend_apply' v _ a ha)
      fun b => (hv' b).symm).symm.trans hsum
  · exact (congrArg L (funext hv')).trans h0

/-- The singular field of a triangulation restricts to the singular field of a part. -/
theorem IsPart.isCanonicalFieldOn (h : IsPart T₀ T j g) (hj : IsSummand I j)
    {v : ∀ y : Y, TangentSpace I y} {A : Set Y} (hv : T.IsCanonicalFieldOn I v A) :
    T₀.IsCanonicalFieldOn I (fun x => v (j x)) (j ⁻¹' A) := by
  intro t ht G₀ hG₀ y hy hA L hL
  obtain ⟨G, hG, hGL⟩ := h.exists_extend hj ht hG₀
  have h1 := extend_mem_closedFace h.injective hy
  have h2 := h.apply y ⟨_, closedFace_subset_realization T.complex (h.image_mem t ht) h1⟩
    fun v => h.injective.extend_apply _ _ v
  have h3 := hv _ (h.image_mem t ht) G hG _ h1 (by rw [h2]; exact hA) _ (hGL _ hy L hL)
  have h4 : (v (j (T₀.toHomeomorph y)) : E) = v (T.toHomeomorph ⟨_, _⟩) :=
    congrArg (fun z => (v z : E)) h2.symm
  refine h4.trans (h3.trans (congrArg L (funext fun b => ?_)))
  show barycentreField (extend g (y : Fin T₀.numVertices → ℝ) 0) (g b) = _
  rw [barycentreField_extend h.injective, h.injective.extend_apply]

omit [IsManifold I 1 Y] in
/-- A field which is the singular field of a part satisfies the condition for the singular field of
the triangulation at the simplices of the part. -/
theorem IsPart.apply_eq (h : IsPart T₀ T j g) (hj : IsSummand I j)
    {v : ∀ y : Y, TangentSpace I y} {A : Set Y}
    (hv : T₀.IsCanonicalFieldOn I (fun x => v (j x)) (j ⁻¹' A)) (ht : t ∈ T₀.faces)
    {G : (Fin T.numVertices → ℝ) → Y}
    (hG : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) ∈ closedFace (t.image g) → G y = T.toHomeomorph y)
    {y : T.complex.stdRealization} (hy : (y : Fin T.numVertices → ℝ) ∈ closedFace (t.image g))
    (hA : T.toHomeomorph y ∈ A) {L : (Fin T.numVertices → ℝ) →L[ℝ] E}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I G (closedFace (t.image g)) y L) :
    v (T.toHomeomorph y) = L (barycentreField (y : Fin T.numVertices → ℝ)) := by
  obtain ⟨h1, h2⟩ := comp_mem_closedFace_image h.injective hy
  let y₀ : T₀.complex.stdRealization := ⟨_, closedFace_subset_realization T₀.complex ht h1⟩
  have h3 : T.toHomeomorph y = j (T₀.toHomeomorph y₀) := h.apply y₀ y fun _ => rfl
  obtain ⟨G₀, hG₀, -, hGL⟩ := h.exists_restrict hj ht hG (T₀.toHomeomorph y₀)
  have h4 := hv t ht G₀ hG₀ y₀ h1 (by rw [mem_preimage, ← h3]; exact hA) _
    (hGL _ h1 L (h2.symm ▸ hL))
  have h5 : (v (T.toHomeomorph y) : E) = v (j (T₀.toHomeomorph y₀)) :=
    congrArg (fun z => (v z : E)) h3
  refine h5.trans (h4.trans (congrArg L ?_))
  show extend g (barycentreField ((y : Fin T.numVertices → ℝ) ∘ g)) 0 = _
  rw [← barycentreField_extend h.injective, h2]

end Part

section Sum

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The first of two triangulations is a part of their disjoint union. -/
theorem isPart_inl (T : TriangulationB X) (T' : TriangulationB Y) :
    IsPart T (T.sum T') Sum.inl (Fin.castAdd T'.numVertices) where
  injective := Fin.castAdd_injective _ _
  injective_map := Sum.inl_injective
  image_mem t ht := (T.mem_sum_faces T').2 (Or.inl ⟨t, ht, rfl⟩)
  exists_image_eq s hs := by
    refine ((T.mem_sum_faces T').1 hs).imp_right ?_
    rintro ⟨t, ht, rfl⟩
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx⟩
    have h1 := (comp_mem_closedFace_image (Fin.natAdd_injective _ _) hy).1
    rw [T.sum_toHomeomorph_of_natAdd T' ⟨_, closedFace_subset_realization T'.complex ht h1⟩ y
      fun _ => rfl] at hx
    exact Sum.inl_ne_inr hx
  apply := T.sum_toHomeomorph_of_castAdd T'

/-- The second of two triangulations is a part of their disjoint union. -/
theorem isPart_inr (T : TriangulationB X) (T' : TriangulationB Y) :
    IsPart T' (T.sum T') Sum.inr (Fin.natAdd T.numVertices) where
  injective := Fin.natAdd_injective _ _
  injective_map := Sum.inr_injective
  image_mem t ht := (T.mem_sum_faces T').2 (Or.inr ⟨t, ht, rfl⟩)
  exists_image_eq s hs := by
    refine ((T.mem_sum_faces T').1 hs).symm.imp_right ?_
    rintro ⟨t, ht, rfl⟩
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx⟩
    have h1 := (comp_mem_closedFace_image (Fin.castAdd_injective _ _) hy).1
    rw [T.sum_toHomeomorph_of_castAdd T' ⟨_, closedFace_subset_realization T.complex ht h1⟩ y
      fun _ => rfl] at hx
    exact Sum.inr_ne_inl hx
  apply := T.sum_toHomeomorph_of_natAdd T'

end Sum

end TriangulationB

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The sum of a singular chain of `X` and a singular chain of `Y` is carried by a subset `B` of
`X ⊕ Y` exactly when the two chains are carried by the two parts of `B`. -/
theorem exists_map_val_eq_inl_add_inr_iff {B : Set (X ⊕ Y)} {n : ℕ}
    {a : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n}
    {b : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).X n} :
    (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥B)).X n,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X ⊕ Y)))).f n).hom ζ =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f n).hom a +
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f n).hom b) ↔
      (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(Sum.inl ⁻¹' B))).X n,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Sum.inl ⁻¹' B), X)))).f n).hom ζ = a) ∧
      ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(Sum.inr ⁻¹' B))).X n,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Sum.inr ⁻¹' B), Y)))).f n).hom ζ = b := by
  let F := (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))
  let p : C(↥B, X ⊕ Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩
  let k : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩
  let q : C(↥(Sum.inl ⁻¹' B), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(↥(Sum.inr ⁻¹' B), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : ∀ {A A' A'' : Type u} [TopologicalSpace A] [TopologicalSpace A']
      [TopologicalSpace A''] (f : C(A, A')) (g : C(A', A'')) (z : (F.obj (TopCat.of A)).X n),
      ((F.map (TopCat.ofHom g)).f n).hom (((F.map (TopCat.ofHom f)).f n).hom z) =
        ((F.map (TopCat.ofHom (g.comp f))).f n).hom z := fun f g z => by
    rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  constructor
  · rintro ⟨ζ, hζ⟩
    have key : ∃ ζ₁ ζ₂, ((F.map (TopCat.ofHom p)).f n).hom ζ =
        ((F.map (TopCat.ofHom i)).f n).hom (((F.map (TopCat.ofHom q)).f n).hom ζ₁) +
          ((F.map (TopCat.ofHom k)).f n).hom (((F.map (TopCat.ofHom r)).f n).hom ζ₂) := by
      clear hζ
      induction (simplexChainBasis (↥B) n).mem_span ζ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨σ, rfl⟩ := hx
        rw [simplexChainBasis_apply]
        obtain ⟨τ, hτ⟩ | ⟨τ, hτ⟩ := exists_comp_inl_or_comp_inr (p.comp σ)
        · have hw : ∀ w, (σ w : X ⊕ Y) = Sum.inl (τ w) := DFunLike.congr_fun hτ
          have hB : ∀ w, τ w ∈ Sum.inl ⁻¹' B := fun w => by
            rw [mem_preimage, ← hw]
            exact (σ w).2
          refine ⟨simplexChain ⟨fun w => ⟨τ w, hB w⟩, by fun_prop⟩, 0, ?_⟩
          rw [map_zero, map_zero, add_zero, map_simplexChain, map_simplexChain, map_simplexChain,
            hτ]
          rfl
        · have hw : ∀ w, (σ w : X ⊕ Y) = Sum.inr (τ w) := DFunLike.congr_fun hτ
          have hB : ∀ w, τ w ∈ Sum.inr ⁻¹' B := fun w => by
            rw [mem_preimage, ← hw]
            exact (σ w).2
          refine ⟨0, simplexChain ⟨fun w => ⟨τ w, hB w⟩, by fun_prop⟩, ?_⟩
          rw [map_zero, map_zero, zero_add, map_simplexChain, map_simplexChain, map_simplexChain,
            hτ]
          rfl
      | zero => exact ⟨0, 0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨ζ₁, ζ₂, h⟩ := hx
        obtain ⟨ζ₁', ζ₂', h'⟩ := hy
        exact ⟨ζ₁ + ζ₁', ζ₂ + ζ₂', by simp only [map_add, h, h']; abel⟩
      | smul c x _ hx =>
        obtain ⟨ζ₁, ζ₂, h⟩ := hx
        refine ⟨c • ζ₁, c • ζ₂, ?_⟩
        rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← zsmul_add, ← h, ← map_zsmul]
        exact congrArg _ (int_smul_eq_zsmul _ c x)
    obtain ⟨ζ₁, ζ₂, h⟩ := key
    rw [hζ, ← sub_eq_zero, add_sub_add_comm, ← map_sub, ← map_sub] at h
    obtain ⟨h1, h2⟩ := eq_zero_of_map_inl_add_map_inr_eq_zero h
    exact ⟨⟨ζ₁, (sub_eq_zero.1 h1).symm⟩, ⟨ζ₂, (sub_eq_zero.1 h2).symm⟩⟩
  · rintro ⟨⟨ζ₁, rfl⟩, ⟨ζ₂, rfl⟩⟩
    refine ⟨((F.map (TopCat.ofHom (⟨fun x => ⟨Sum.inl x, x.2⟩, by fun_prop⟩ :
        C(↥(Sum.inl ⁻¹' B), ↥B)))).f n).hom ζ₁ +
      ((F.map (TopCat.ofHom (⟨fun x => ⟨Sum.inr x, x.2⟩, by fun_prop⟩ :
        C(↥(Sum.inr ⁻¹' B), ↥B)))).f n).hom ζ₂, ?_⟩
    rw [map_add, hcomp, hcomp, hcomp, hcomp]

end AlgebraicTopology

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Ball

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X]
  [ChartedSpace H Y] {j : X → Y}

/-- A subset of a disjoint union meets the component of a point of a summand in an embedded ball
exactly when its part in the summand does. -/
theorem IsSummand.exists_closedBall_iff [FiniteDimensional ℝ E] (hj : IsSummand I j) {B : Set Y}
    {x : X} :
    (∃ φ : Metric.closedBall (0 : E) 1 → Y, IsEmbedding φ ∧
      B ∩ connectedComponent (j x) = interior (range φ)) ↔
    ∃ φ : Metric.closedBall (0 : E) 1 → X, IsEmbedding φ ∧
      j ⁻¹' B ∩ connectedComponent x = interior (range φ) := by
  have hB : B ∩ connectedComponent (j x) = j '' (j ⁻¹' B ∩ connectedComponent x) := by
    rw [image_preimage_inter, hj.isOpenEmbedding.image_connectedComponent hj.isClosed_range]
  have hint : ∀ φ : Metric.closedBall (0 : E) 1 → X,
      interior (range (j ∘ φ)) = j '' interior (range φ) := fun φ => by
    rw [range_comp, hj.isOpenEmbedding.interior_image]
  constructor
  · rintro ⟨φ, hφ, h⟩
    -- the ball lies in the summand
    have h0 : φ ⟨0, by simp⟩ ∈ interior (range φ) :=
      interior_maximal (image_subset_range _ _) (Manifold.isOpen_image_ball I hφ)
        ⟨_, by simp, rfl⟩
    have hc : PreconnectedSpace (Metric.closedBall (0 : E) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
    have hr : range φ ⊆ range j := (isPreconnected_range hφ.continuous).subset_isClopen
      ⟨hj.isClosed_range, hj.isOpenEmbedding.isOpen_range⟩
      ⟨_, interior_subset h0, by
        rw [← h, hB] at h0
        exact image_subset_range _ _ h0⟩
    obtain ⟨r, hr', hrj⟩ := hj.exists_retraction x
    have hjr : j ∘ r ∘ φ = φ := funext fun z => by
      obtain ⟨x', hx'⟩ := hr (mem_range_self z)
      rw [comp_apply, comp_apply, ← hx', ← comp_apply (f := r), hrj, id]
    refine ⟨r ∘ φ, .of_comp (hr'.continuous.comp hφ.continuous) hj.isOpenEmbedding.continuous
      (hjr.symm ▸ hφ), ?_⟩
    rw [hB, ← hjr, hint] at h
    exact hj.isOpenEmbedding.injective.image_injective h
  · rintro ⟨φ, hφ, h⟩
    exact ⟨j ∘ φ, hj.isOpenEmbedding.isEmbedding.comp hφ, by rw [hB, h, hint]⟩

end Ball

open Topology.CWComplex TriangulationB

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [cwM : CWComplex (univ : Set M)] [finM : CWComplex.Finite (univ : Set M)]
  [cwN : CWComplex (univ : Set N)] [finN : CWComplex.Finite (univ : Set N)]

attribute [local instance] Topology.CWComplex.sum finite_sum

/-- **The canonical correspondence on a disjoint union.**  The disjoint union of two combinatorial
Euler structures corresponds to the disjoint union of two smooth ones exactly when the two pairs
correspond. -/
theorem isCanonical_sum_iff {T : TriangulationB M} {T' : TriangulationB N}
    {a' : EulerStructure M} {b' : EulerStructure N} {a : SmoothEulerStructure I M}
    {b : SmoothEulerStructure I N} :
    IsCanonical I (T.sum T') (a'.sum b') (a.sum b) ↔
      IsCanonical I T a' a ∧ IsCanonical I T' b' b := by
  have hl := isPart_inl T T'
  have hr := isPart_inr T T'
  have hl' : IsSummand I (Sum.inl : M → M ⊕ N) := .inl
  have hr' : IsSummand I (Sum.inr : N → M ⊕ N) := .inr
  have hE : Nonempty (M ⊕ N) → FiniteDimensional ℝ E := fun _ => by
    have : CompactSpace (T.sum T').complex.stdRealization := inferInstance
    have : CompactSpace (M ⊕ N) := (T.sum T').toHomeomorph.compactSpace
    have : T2Space (M ⊕ N) := (T.sum T').toHomeomorph.t2Space
    exact FiniteDimensional.of_locallyCompact_manifold (M ⊕ N) I
  constructor
  · rintro ⟨hT, h2, h3, ξ', hξ', h4, B, hB, hζ, u, v, hu, hue, hv, huv⟩
    obtain ⟨ξ, η, rfl⟩ := ξ'.exists_eq_sum
    rw [← EulerStructure.sum_mk, EulerStructure.sum_eq_sum_iff] at hξ'
    obtain ⟨hζ₁, hζ₂⟩ := AlgebraicTopology.exists_map_val_eq_inl_add_inr_iff.1 hζ
    obtain ⟨hu₁, hu₂⟩ := isRelativeVectorField_sum_iff.1 hu
    obtain ⟨hua, hub⟩ := sum_eq_sum_iff.1 ((sum_mk_restrict hu).trans hue)
    refine ⟨⟨hl.isOfClass hl' hT, fun n i => ?_, fun t ht => ?_, ξ, hξ'.1, fun c t ht hc => ?_,
        Sum.inl ⁻¹' B, fun x => ?_, hζ₁, _, _, hu₁, hua, hl.isCanonicalFieldOn hl' hv,
        fun x hx => huv (Sum.inl x) hx⟩,
      ⟨hr.isOfClass hr' hT, fun n i => ?_, fun t ht => ?_, η, hξ'.2, fun c t ht hc => ?_,
        Sum.inr ⁻¹' B, fun x => ?_, hζ₂, _, _, hu₂, hub, hr.isCanonicalFieldOn hr' hv,
        fun x hx => huv (Sum.inr x) hx⟩⟩
    · have h := h2 n (Sum.inl i)
      rw [closedCell_sum_inl] at h
      exact (hl.exists_simplex_iff (RelCWComplex.closedCell_nonempty n i)).1 h
    · obtain ⟨n, i | i, hc, h⟩ := h3 _ (hl.image_mem t ht)
      · rw [closedCell_sum_inl, hl.simplex_image ht] at h
        exact ⟨n, i, (Finset.card_image_of_injective t hl.injective).symm.trans hc,
          Sum.inl_injective.image_injective h⟩
      · rw [closedCell_sum_inr, hl.simplex_image ht] at h
        obtain ⟨y, hy⟩ := RelCWComplex.closedCell_nonempty (C := (univ : Set N)) n i
        obtain ⟨x, -, hx⟩ := h ▸ mem_image_of_mem Sum.inr hy
        exact (Sum.inl_ne_inr hx).elim
    · exact (hl.isBarycentre_image_iff ht).1 (h4 ⟨c.1, Sum.inl c.2⟩ _ (hl.image_mem t ht)
        (by rw [closedCell_sum_inl, hc, hl.simplex_image ht]))
    · have := hE ⟨Sum.inl x⟩
      exact hl'.exists_closedBall_iff.1 (hB (Sum.inl x))
    · have h := h2 n (Sum.inr i)
      rw [closedCell_sum_inr] at h
      exact (hr.exists_simplex_iff (RelCWComplex.closedCell_nonempty n i)).1 h
    · obtain ⟨n, i | i, hc, h⟩ := h3 _ (hr.image_mem t ht)
      · rw [closedCell_sum_inl, hr.simplex_image ht] at h
        obtain ⟨y, hy⟩ := RelCWComplex.closedCell_nonempty (C := (univ : Set M)) n i
        obtain ⟨x, -, hx⟩ := h ▸ mem_image_of_mem Sum.inl hy
        exact (Sum.inr_ne_inl hx).elim
      · rw [closedCell_sum_inr, hr.simplex_image ht] at h
        exact ⟨n, i, (Finset.card_image_of_injective t hr.injective).symm.trans hc,
          Sum.inr_injective.image_injective h⟩
    · exact (hr.isBarycentre_image_iff ht).1 (h4 ⟨c.1, Sum.inr c.2⟩ _ (hr.image_mem t ht)
        (by rw [closedCell_sum_inr, hc, hr.simplex_image ht]))
    · have := hE ⟨Sum.inr x⟩
      exact hr'.exists_closedBall_iff.1 (hB (Sum.inr x))
  · rintro ⟨⟨hT, h2, h3, ξ, rfl, h4, B, hB, hζ, u, v, hu, rfl, hv, huv⟩, hT', h2', h3', η, rfl, h4',
      B', hB', hζ', u', v', hu', rfl, hv', huv'⟩
    have hBl : Sum.inl ⁻¹' (Sum.inl '' B ∪ Sum.inr '' B') = B := by
      ext x
      simp
    have hBr : Sum.inr ⁻¹' (Sum.inl '' B ∪ Sum.inr '' B') = B' := by
      ext x
      simp
    refine ⟨⟨le_rfl, fun s hs => ?_⟩, ?_, fun s hs => ?_, ξ.sum η, rfl, ?_,
      Sum.inl '' B ∪ Sum.inr '' B', ?_,
      AlgebraicTopology.exists_map_val_eq_inl_add_inr_iff.2 ⟨hBl.symm ▸ hζ, hBr.symm ▸ hζ'⟩,
      sumField u u', sumField v v', isRelativeVectorField_sum_iff.2 ⟨hu, hu'⟩, rfl,
      fun s hs G hG y hy hA L hL => ?_, ?_⟩
    · rcases (T.mem_sum_faces T').1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact exists_classFun_of_piece hl.injective hl'.contMDiff
          (fun x => (hl'.hasMFDerivAt x).mfderiv ▸ injective_id) hl.apply hT ht
      · exact exists_classFun_of_piece hr.injective hr'.contMDiff
          (fun x => (hr'.hasMFDerivAt x).mfderiv ▸ injective_id) hr.apply hT' ht
    · rintro n (i | i)
      · rw [closedCell_sum_inl]
        exact (hl.exists_simplex_iff (RelCWComplex.closedCell_nonempty n i)).2 (h2 n i)
      · rw [closedCell_sum_inr]
        exact (hr.exists_simplex_iff (RelCWComplex.closedCell_nonempty n i)).2 (h2' n i)
    · rcases (T.mem_sum_faces T').1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain ⟨n, i, hc, h⟩ := h3 t ht
        exact ⟨n, Sum.inl i, (Finset.card_image_of_injective t hl.injective).trans hc,
          (closedCell_sum_inl n i).trans ((congrArg _ h).trans (hl.simplex_image ht).symm)⟩
      · obtain ⟨n, i, hc, h⟩ := h3' t ht
        exact ⟨n, Sum.inr i, (Finset.card_image_of_injective t hr.injective).trans hc,
          (closedCell_sum_inr n i).trans ((congrArg _ h).trans (hr.simplex_image ht).symm)⟩
    · rintro ⟨n, i | i⟩ s hs hc
      · have hc' := (closedCell_sum_inl n i).symm.trans hc
        obtain ⟨t, ht, rfl⟩ | hd := hl.exists_image_eq s hs
        · exact (hl.isBarycentre_image_iff ht).2 (h4 ⟨n, i⟩ t ht
            (Sum.inl_injective.image_injective (hc'.trans (hl.simplex_image ht))))
        · obtain ⟨x, hx⟩ := RelCWComplex.closedCell_nonempty (C := (univ : Set M)) n i
          exact (disjoint_left.1 hd (hc' ▸ mem_image_of_mem _ hx) (mem_range_self x)).elim
      · have hc' := (closedCell_sum_inr n i).symm.trans hc
        obtain ⟨t, ht, rfl⟩ | hd := hr.exists_image_eq s hs
        · exact (hr.isBarycentre_image_iff ht).2 (h4' ⟨n, i⟩ t ht
            (Sum.inr_injective.image_injective (hc'.trans (hr.simplex_image ht))))
        · obtain ⟨y, hy⟩ := RelCWComplex.closedCell_nonempty (C := (univ : Set N)) n i
          exact (disjoint_left.1 hd (hc' ▸ mem_image_of_mem _ hy) (mem_range_self y)).elim
    · rintro (x | y)
      · have := hE ⟨Sum.inl x⟩
        exact hl'.exists_closedBall_iff.2 (hBl.symm ▸ hB x)
      · have := hE ⟨Sum.inr y⟩
        exact hr'.exists_closedBall_iff.2 (hBr.symm ▸ hB' y)
    · rcases (T.mem_sum_faces T').1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact hl.apply_eq hl' (v := sumField v v') (by rw [preimage_compl, hBl]; exact hv) ht hG hy
          hA hL
      · exact hr.apply_eq hr' (v := sumField v v') (by rw [preimage_compl, hBr]; exact hv') ht hG hy
          hA hL
    · rintro (x | y) hz
      · exact huv x fun hx => hz (Or.inl ⟨x, hx, rfl⟩)
      · exact huv' y fun hy => hz (Or.inr ⟨y, hy, rfl⟩)

end SmoothEulerStructure

end
