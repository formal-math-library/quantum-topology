/-
The types of elementary discs are their classes under isotopies that preserve the simplices.
-/
import Canon.Lemmas.Checks.NormalSurface.SimplexIsotopy
import Canon.NormalSurface.Basic

/-!
# Disc types as isotopy classes

Two elementary discs of a tetrahedron have the same type exactly when an isotopy of the triangulated
space that preserves every simplex carries one to the other.  So the normal coordinates of a surface
count, for every class of elementary discs under such isotopies, the pieces of the surface that
belong to it.

## Main results

* `Checks.DiscTypes.isElementaryDisc_iff_exists_isotopy`: a type is an isotopy class.
* `Checks.DiscTypes.exists_isElementaryDisc`: every type occurs.
* `Checks.DiscTypes.normalCoord_eq_ncard`: the normal coordinates count the pieces in a class.
-/

open AbstractSimplicialComplex Set Function TriangulationB

noncomputable section

namespace Checks.DiscTypes

open SimplexIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- An isotopy of a triangulated space, through homeomorphisms that map every simplex onto itself,
starting at the identity. -/
structure IsSimplexIsotopy (T : TriangulationB X) (H : unitInterval × X → X) : Prop where
  continuous : Continuous H
  zero : ∀ x, H (0, x) = x
  injective : ∀ t, Injective fun x => H (t, x)
  image_simplex : ∀ t, ∀ s ∈ T.complex, (fun x => H (t, x)) '' T.simplex s = T.simplex s

variable {ι : Type*} [Fintype ι] {s : Finset ι} {l l' x : ι → ℝ}

/-- The coordinates are multiplied by `l`, and the sum is made one again. -/
def scale (l x : ι → ℝ) : ι → ℝ := (∑ i, l i * x i)⁻¹ • (l * x)

/-- With positive factors the rescaled coordinates of a point of the face have a positive sum. -/
theorem sum_mul_pos (hl : ∀ i ∈ s, 0 < l i) (hx : x ∈ closedFace s) : 0 < ∑ i, l i * x i := by
  have h1 : ∑ _i : ι, (0 : ℝ) < ∑ i, x i := by simp [hx.1.2]
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt h1
  have h2 : ∀ j, x j ≠ 0 → j ∈ s := fun j hj => not_imp_comm.1 (hx.2 j) hj
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, mul_pos (hl i (h2 i hi.ne')) hi⟩
  by_cases hj : x j = 0
  · rw [hj, mul_zero]
  · exact mul_nonneg (hl j (h2 j hj)).le (hx.1.1 j)

/-- With positive factors a point of the face is carried to a point of the face. -/
theorem scale_mem (hl : ∀ i ∈ s, 0 < l i) (hx : x ∈ closedFace s) : scale l x ∈ closedFace s := by
  have h := sum_mul_pos hl hx
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [scale, hx.2 i hi]⟩
  · by_cases hi : i ∈ s
    · exact mul_nonneg (inv_nonneg.2 h.le) (mul_nonneg (hl i hi).le (hx.1.1 i))
    · simp [scale, hx.2 i hi]
  · simp only [scale, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ h.ne'

/-- Rescaling by the inverse factors undoes the rescaling. -/
theorem scale_scale (hl : ∀ i ∈ s, 0 < l i) (h : ∀ i ∈ s, l' i * l i = 1)
    (hx : x ∈ closedFace s) : scale l' (scale l x) = x := by
  have h0 := (sum_mul_pos hl hx).ne'
  have h1 : ∀ i, l' i * scale l x i = (∑ i, l i * x i)⁻¹ * x i := fun i => by
    by_cases hi : i ∈ s
    · simp only [scale, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      linear_combination (∑ i, l i * x i)⁻¹ * x i * h i hi
    · simp [scale, hx.2 i hi]
  have h2 : ∑ i, l' i * scale l x i = (∑ i, l i * x i)⁻¹ := by
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, hx.1.2, mul_one]
  funext i
  rw [scale, h2, inv_inv, Pi.smul_apply, Pi.mul_apply, h1, smul_eq_mul, mul_inv_cancel_left₀ h0]

/-- Rescaling the coordinates by positive factors is a homeomorphism of the closed face that
preserves its faces. -/
theorem isFaceMap_scale (hl : ∀ i ∈ s, 0 < l i) : IsFaceMap s (scale l) where
  continuousOn := by
    have h : Continuous fun x : ι → ℝ => ∑ i, l i * x i :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    exact (h.continuousOn.inv₀ fun x hx => (sum_mul_pos hl hx).ne').smul
      (continuous_const.mul continuous_id).continuousOn
  injOn := LeftInvOn.injOn (f₁' := scale l⁻¹) fun x hx =>
    scale_scale hl (fun i hi => inv_mul_cancel₀ (hl i hi).ne') hx
  image_face u hu := by
    have hl' : ∀ i ∈ u, 0 < l⁻¹ i := fun i hi => inv_pos.2 (hl i (hu hi))
    refine Subset.antisymm (image_subset_iff.2 fun x hx => scale_mem (fun i hi => hl i (hu hi)) hx)
      fun x hx => ⟨_, scale_mem hl' hx, ?_⟩
    exact scale_scale hl' (fun i hi => mul_inv_cancel₀ (hl i (hu hi)).ne') hx

/-- Two flat sections that separate the same vertices differ by a homeomorphism of the simplex that
preserves the faces. -/
theorem image_scale {c c' : ι → ℝ} (h : ∀ i ∈ s, 0 < (c / c') i) :
    scale (c / c') '' {x | x ∈ closedFace s ∧ ∑ i, c i * x i = 0} =
      {x | x ∈ closedFace s ∧ ∑ i, c' i * x i = 0} := by
  have h1 : ∀ x ∈ closedFace s, ∑ i, c' i * scale (c / c') x i =
      (∑ i, (c / c') i * x i)⁻¹ * ∑ i, c i * x i := fun x hx => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · have h2 : c' i ≠ 0 := fun h0 => (h i hi).ne' (by simp [h0])
      have h3 : c' i * (c / c') i = c i := mul_div_cancel₀ _ h2
      simp only [scale, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      linear_combination (∑ i, (c / c') i * x i)⁻¹ * x i * h3
    · simp [scale, hx.2 i hi]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨scale_mem h hx.1, by rw [h1 x hx.1, hx.2, mul_zero]⟩
  · rintro ⟨hy, hy0⟩
    rw [← (isFaceMap_scale h).image_face s subset_rfl] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [h1 x hx] at hy0
    exact ⟨x, ⟨hx, (mul_eq_zero.1 hy0).resolve_left (inv_ne_zero (sum_mul_pos h hx).ne')⟩, rfl⟩

/-- An isotopy of the standard simplex that preserves its faces gives one of the triangulated
space. -/
theorem exists_isSimplexIsotopy_of_isFaceIsotopy (T : TriangulationB X)
    {H : unitInterval × stdSimplex ℝ (Fin T.numVertices) → stdSimplex ℝ (Fin T.numVertices)}
    (hH : IsFaceIsotopy H) :
    ∃ K : unitInterval × X → X, IsSimplexIsotopy T K ∧ ∀ t z w, z.1 = w.1 →
      (T.toHomeomorph.symm (K (t, T.toHomeomorph z))).1 = (H (t, w)).1 := by
  have hmem : ∀ z : ↥(⋃ s ∈ T.faces, closedFace s), z.1 ∈ stdSimplex ℝ (Fin T.numVertices) :=
    fun z => realization_subset_stdSimplex T.complex z.2
  have hH' : ∀ t (z : ↥(⋃ s ∈ T.faces, closedFace s)),
      (H (t, ⟨z.1, hmem z⟩)).1 ∈ ⋃ s ∈ T.faces, closedFace s := fun t z => by
    obtain ⟨u, hu, hz⟩ := mem_iUnion₂.1 z.2
    exact mem_iUnion₂.2 ⟨u, hu, (hH.image_face t u).subset ⟨⟨z.1, hmem z⟩, hz, rfl⟩⟩
  let K : unitInterval × X → X := fun p =>
    T.toHomeomorph ⟨_, hH' p.1 (T.toHomeomorph.symm p.2)⟩
  have hK : ∀ t z, K (t, T.toHomeomorph z) = T.toHomeomorph ⟨_, hH' t z⟩ := fun t z => by
    simp only [K, T.toHomeomorph.symm_apply_apply]
  refine ⟨K, ⟨?_, fun x => ?_, fun t x y hxy => ?_, fun t u hu => ?_⟩, fun t z w hzw => ?_⟩
  · exact T.toHomeomorph.continuous.comp ((continuous_subtype_val.comp (hH.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp (T.toHomeomorph.symm.continuous.comp
        continuous_snd)).subtype_mk _)))).subtype_mk _)
  · obtain ⟨z, rfl⟩ := T.toHomeomorph.surjective x
    rw [hK]
    simp only [hH.zero]
  · obtain ⟨z, rfl⟩ := T.toHomeomorph.surjective x
    obtain ⟨w, rfl⟩ := T.toHomeomorph.surjective y
    simp only [hK] at hxy
    have h1 := hH.injective t (Subtype.ext (Subtype.mk.inj (T.toHomeomorph.injective hxy)))
    exact congrArg _ (Subtype.ext (Subtype.mk.inj h1))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, (hH.image_face t u).subset ⟨⟨z.1, hmem z⟩, hz, rfl⟩, (hK t z).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      have h1 : ⟨w.1, hmem w⟩ ∈ Subtype.val ⁻¹' closedFace u := hw
      rw [← hH.image_face t u] at h1
      obtain ⟨y, hy, hyw⟩ := h1
      have h2 : (H (t, y)).1 = w.1 := congrArg Subtype.val hyw
      exact ⟨_, ⟨⟨y.1, mem_iUnion₂.2 ⟨u, hu, hy⟩⟩, hy, rfl⟩,
        (hK t _).trans (congrArg _ (Subtype.ext h2))⟩
  · obtain rfl : ⟨z.1, hmem z⟩ = w := Subtype.ext hzw
    rw [hK, T.toHomeomorph.symm_apply_apply]

/-- A homeomorphism of a simplex that preserves its faces is the end of an isotopy of the
triangulated space. -/
theorem exists_isSimplexIsotopy (T : TriangulationB X) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex) {θ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ}
    (hθ : IsFaceMap s θ) :
    ∃ K : unitInterval × X → X, IsSimplexIsotopy T K ∧ ∀ A ⊆ closedFace s,
      (fun x => K (1, x)) '' (T.toHomeomorph '' (Subtype.val ⁻¹' A)) =
        T.toHomeomorph '' (Subtype.val ⁻¹' (θ '' A)) := by
  obtain ⟨H, hH, hH1⟩ := hθ.exists_isFaceIsotopy
  obtain ⟨K, hK, hKH⟩ := exists_isSimplexIsotopy_of_isFaceIsotopy T hH
  have hKθ : ∀ z : ↥(⋃ s ∈ T.faces, closedFace s), z.1 ∈ closedFace s →
      (T.toHomeomorph.symm (K (1, T.toHomeomorph z))).1 = θ z.1 := fun z hz =>
    (hKH 1 z ⟨z.1, hz.1⟩ rfl).trans (hH1 ⟨z.1, hz.1⟩ hz)
  refine ⟨K, hK, fun A hA => Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z.1, hz, (hKθ z (hA hz)).symm⟩, T.toHomeomorph.apply_symm_apply _⟩
  · rintro _ ⟨w, ⟨a, ha, haw⟩, rfl⟩
    refine ⟨_, ⟨⟨a, mem_iUnion₂.2 ⟨s, hs, hA ha⟩⟩, ha, rfl⟩, ?_⟩
    rw [← T.toHomeomorph.symm_apply_eq]
    exact Subtype.ext ((hKθ _ (hA ha)).trans haw)

/-- A homeomorphism of a triangulated space that preserves the simplices, on one simplex. -/
theorem exists_isFaceMap (T : TriangulationB X) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex) {k : X → X} (hk : Continuous k) (hk' : Injective k)
    (hks : ∀ u ∈ T.complex, k '' T.simplex u = T.simplex u) :
    ∃ θ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ, IsFaceMap s θ ∧ ∀ A ⊆ closedFace s,
      k '' (T.toHomeomorph '' (Subtype.val ⁻¹' A)) =
        T.toHomeomorph '' (Subtype.val ⁻¹' (θ '' A)) := by
  let θ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ :=
    extend Subtype.val (fun z => (T.toHomeomorph.symm (k (T.toHomeomorph z))).1) id
  have hθ : ∀ z : ↥(⋃ s ∈ T.faces, closedFace s),
      θ z.1 = (T.toHomeomorph.symm (k (T.toHomeomorph z))).1 :=
    Subtype.val_injective.extend_apply _ _
  have hθ' : ∀ A ⊆ closedFace s, k '' (T.toHomeomorph '' (Subtype.val ⁻¹' A)) =
      T.toHomeomorph '' (Subtype.val ⁻¹' (θ '' A)) := fun A hA => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z.1, hz, hθ z⟩, T.toHomeomorph.apply_symm_apply _⟩
    · rintro _ ⟨w, ⟨a, ha, haw⟩, rfl⟩
      refine ⟨_, ⟨⟨a, mem_iUnion₂.2 ⟨s, hs, hA ha⟩⟩, ha, rfl⟩, ?_⟩
      rw [← T.toHomeomorph.symm_apply_eq]
      exact Subtype.ext ((hθ _).symm.trans haw)
  have hsub : closedFace s ⊆ ⋃ s ∈ T.faces, closedFace s :=
    closedFace_subset_realization T.complex hs
  refine ⟨θ, ⟨?_, fun x hx y hy hxy => ?_, fun u hu => ?_⟩, hθ'⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (T.toHomeomorph.symm.continuous.comp (hk.comp
      (T.toHomeomorph.continuous.comp (continuous_inclusion hsub))))).congr fun x => ?_
    exact (hθ (inclusion hsub x)).symm
  · have h1 := (hθ ⟨x, hsub hx⟩).symm.trans (hxy.trans (hθ ⟨y, hsub hy⟩))
    exact Subtype.mk.inj
      (T.toHomeomorph.injective (hk' (T.toHomeomorph.symm.injective (Subtype.ext h1))))
  · obtain rfl | hne := u.eq_empty_or_nonempty
    · have h1 : closedFace (∅ : Finset (Fin T.numVertices)) = ∅ :=
        eq_empty_of_forall_notMem fun x hx => absurd (sum_eq_one_of_mem hx) (by simp)
      rw [h1, image_empty]
    have h1 := hks u (T.down_closed s hs u hu hne)
    rw [simplex, hθ' _ (closedFace_mono hu)] at h1
    have h2 : θ '' closedFace u ⊆ ⋃ s ∈ T.faces, closedFace s := image_subset_iff.2 fun x hx => by
      rw [mem_preimage, hθ ⟨x, hsub (closedFace_mono hu hx)⟩]
      exact Subtype.coe_prop _
    have h3 := T.toHomeomorph.injective.image_injective h1
    rwa [Subtype.preimage_coe_eq_preimage_coe_iff, inter_eq_right.2 h2,
      inter_eq_right.2 ((closedFace_mono hu).trans hsub)] at h3

variable {T : TriangulationB X} {s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}}
  {k : Fin 7} {δ δ' : Set X}

/-- Two elementary discs of the same tetrahedron have the same type exactly when an isotopy that
preserves every simplex carries one to the other. -/
theorem isElementaryDisc_iff_exists_isotopy (h : T.IsElementaryDisc s k δ) :
    T.IsElementaryDisc s k δ' ↔
      ∃ H : unitInterval × X → X, IsSimplexIsotopy T H ∧ (fun x => H (1, x)) '' δ = δ' := by
  obtain ⟨φ, c, hφ, hφ', hφs, hc, hc', rfl⟩ := h
  constructor
  · rintro ⟨ψ, d, hψ, hψ', hψs, hd, hd', rfl⟩
    have hcd : ∀ i ∈ s.1, 0 < (c / d) i := fun i hi => by
      by_cases hi' : i ∈ NormalSurface.discCut s.1 k
      · exact div_pos_of_neg_of_neg (hc i hi') (hd i hi')
      · exact div_pos (hc' i (Finset.mem_sdiff.2 ⟨hi, hi'⟩)) (hd' i (Finset.mem_sdiff.2 ⟨hi, hi'⟩))
    have hφm : IsFaceMap s.1 φ := ⟨hφ, hφ', hφs⟩
    obtain ⟨χ, hχ, hχφ, -⟩ := hφm.exists_inverse
    obtain ⟨H, hH, hHA⟩ := exists_isSimplexIsotopy T s.2.1
      (IsFaceMap.comp ⟨hψ, hψ', hψs⟩ ((isFaceMap_scale hcd).comp hχ))
    refine ⟨H, hH, ?_⟩
    rw [hHA _ (image_subset_iff.2 fun x hx => hφm.mapsTo subset_rfl hx.1), image_comp, image_comp,
      hχφ.image_image' fun x hx => hx.1, image_scale hcd]
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨θ, hθ, hθ'⟩ := exists_isFaceMap T s.2.1 (hH.continuous.comp (Continuous.prodMk_right 1))
      (hH.injective 1) (hH.image_simplex 1)
    have hφm : IsFaceMap s.1 φ := ⟨hφ, hφ', hφs⟩
    obtain ⟨h1, h2, h3⟩ := hθ.comp hφm
    refine ⟨θ ∘ φ, c, h1, h2, h3, hc, hc', ?_⟩
    rw [image_comp, ← hθ' _ (image_subset_iff.2 fun x hx => hφm.mapsTo subset_rfl hx.1)]
    rfl

/-- Every tetrahedron has elementary discs of all seven types. -/
theorem exists_isElementaryDisc (T : TriangulationB X)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) (k : Fin 7) :
    ∃ δ, T.IsElementaryDisc s k δ :=
  ⟨_, id, fun v => if v ∈ NormalSurface.discCut s.1 k then -1 else 1, continuousOn_id, injOn_id _,
    fun _ _ => image_id _, fun v hv => by simp [hv],
    fun v hv => by simp [(Finset.mem_sdiff.1 hv).2], rfl⟩

/-- The normal coordinates count the pieces in the isotopy class of an elementary disc. -/
theorem normalCoord_eq_ncard (h : T.IsElementaryDisc s k δ) (S : Set X) :
    T.normalCoord S (s, k) = {δ' | δ' ∈ pieces (S ∩ T.simplex s.1) ∧
      ∃ H : unitInterval × X → X, IsSimplexIsotopy T H ∧ (fun x => H (1, x)) '' δ = δ'}.ncard := by
  simp only [normalCoord, isElementaryDisc_iff_exists_isotopy h]

end Checks.DiscTypes

end
