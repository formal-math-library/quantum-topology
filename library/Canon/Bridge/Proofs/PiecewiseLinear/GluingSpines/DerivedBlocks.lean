/-
The dual blocks of a full subcomplex in the derived subdivision.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Derived
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.CellFamily

/-!
# Blocks of a full subcomplex

Let the faces of a complex `K` with all vertices in a set `A` make up a full subcomplex.  In a
derived subdivision each of its faces `s` has a block, the chains of faces containing `s`, which
is the cone from the centre of `s` on what is below it: the blocks of the larger faces and the
outer parts, one for each class of faces containing `s` but not in the subcomplex, two such faces
being in one class when inclusions join them.  The blocks fill a neighbourhood of the subcomplex.
Two subcomplexes whose blocks and outer parts correspond, the outer parts being cells, have
neighbourhoods matched by a piecewise affine bijection that carries one subcomplex to the other.

## Main definitions and results

* `Canon.GluingSpines.blockFaces`, `outerClass`, `chainSet`: blocks and outer parts.
* `Canon.GluingSpines.exists_blocksBijection`: the matching of the neighbourhoods.
-/

noncomputable section

open Set Geometry Topology
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

section

variable (K : SimplicialComplex ℝ E) (c : Finset E → E) (A : Set E)

/-- The union of the simplices of the chains of faces of a set. -/
def chainSet (S : Set (Finset E)) : Set E :=
  ⋃ C ∈ {C : Finset (Finset E) | IsFaceChain K C ∧ ↑C ⊆ S}, convexHull ℝ (C.image c : Set E)

/-- The faces that contain a given one. -/
def blockFaces (s : Finset E) : Set (Finset E) :=
  {σ | σ ∈ K.faces ∧ s ⊆ σ}

/-- A face containing `s` with a vertex outside `A`. -/
def IsOuterAt (s σ : Finset E) : Prop :=
  σ ∈ K.faces ∧ s ⊆ σ ∧ ¬ ↑σ ⊆ A

/-- Comparable faces outside the subcomplex around `s`. -/
def OuterAdj (s σ τ : Finset E) : Prop :=
  IsOuterAt K A s σ ∧ IsOuterAt K A s τ ∧ (σ ⊆ τ ∨ τ ⊆ σ)

/-- The faces joined to `σ` outside the subcomplex around `s`. -/
def outerClass (s σ : Finset E) : Set (Finset E) :=
  {τ | Relation.ReflTransGen (OuterAdj K A s) σ τ}

/-- The sets of faces of the blocks. -/
def IsBlock (S : Set (Finset E)) : Prop :=
  ∃ s ∈ K.faces, ↑s ⊆ A ∧ S = blockFaces K s

/-- The sets of faces of the outer parts. -/
def IsOuter (S : Set (Finset E)) : Prop :=
  ∃ s σ, s ∈ K.faces ∧ ↑s ⊆ A ∧ IsOuterAt K A s σ ∧ S = outerClass K A s σ

/-- Blocks and outer parts, by inclusion. -/
abbrev BlockIndex : Type _ :=
  {S : Set (Finset E) // IsBlock K A S ∨ IsOuter K A S}

/-- The subcomplex on the vertices in `A`, as a set. -/
def fullSet : Set E :=
  ⋃ s ∈ {s ∈ K.faces | ↑s ⊆ A}, convexHull ℝ (s : Set E)

end

variable {K : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E} {s t σ τ : Finset E}
  {S T : Set (Finset E)} {x y : E}

omit [DecidableEq E] in
/-- A face around `t` is one around a smaller `s`. -/
theorem IsOuterAt.mono (h : IsOuterAt K A t σ) (hst : s ⊆ t) : IsOuterAt K A s σ :=
  ⟨h.1, hst.trans h.2.1, h.2.2⟩

omit [DecidableEq E] in
/-- Classes consist of faces outside the subcomplex around their face. -/
theorem isOuterAt_of_mem (hσ : IsOuterAt K A s σ) (h : τ ∈ outerClass K A s σ) :
    IsOuterAt K A s τ := by
  induction h with
  | refl => exact hσ
  | tail _ h _ => exact h.2.1

omit [DecidableEq E] in
/-- A class is the class of any of its members. -/
theorem outerClass_eq (h : τ ∈ outerClass K A s σ) : outerClass K A s τ = outerClass K A s σ := by
  have hsymm : ∀ {a b}, Relation.ReflTransGen (OuterAdj K A s) a b →
      Relation.ReflTransGen (OuterAdj K A s) b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ h ih => exact .head ⟨h.2.1, h.1, h.2.2.symm⟩ ih
  ext ρ
  exact ⟨fun h' ↦ Relation.ReflTransGen.trans h h',
    fun h' ↦ Relation.ReflTransGen.trans (hsymm h) h'⟩

omit [DecidableEq E] in
/-- The class around a larger face lies in that around a smaller one. -/
theorem outerClass_subset (hst : s ⊆ t) : outerClass K A t σ ⊆ outerClass K A s σ :=
  fun _ h ↦ Relation.ReflTransGen.mono
    (fun _ _ h ↦ ⟨h.1.mono hst, h.2.1.mono hst, h.2.2⟩) _ _ h

/-- A class has a member whose part in `A` is exactly its face. -/
theorem exists_mem_outerClass_filter [DecidablePred (· ∈ A)] (hsA : ↑s ⊆ A)
    (hσ : IsOuterAt K A s σ) :
    ∃ τ ∈ outerClass K A s σ, τ.filter (· ∈ A) = s := by
  obtain ⟨hσK, hsσ, hσA⟩ := hσ
  obtain ⟨v, hv, hvA⟩ := Set.not_subset.1 hσA
  refine ⟨σ.filter (fun x ↦ x ∈ s ∨ x ∉ A), .single ⟨⟨hσK, hsσ, hσA⟩, ⟨?_, ?_, ?_⟩, .inr ?_⟩, ?_⟩
  · exact K.down_closed hσK (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2 ⟨hv, .inr hvA⟩⟩
  · exact fun x hx ↦ Finset.mem_filter.2 ⟨hsσ hx, .inl hx⟩
  · exact fun h ↦ hvA (h (Finset.mem_filter.2 ⟨hv, .inr hvA⟩))
  · exact Finset.filter_subset _ _
  · ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.1.2.resolve_right (not_not.2 h.2), fun h ↦ ⟨⟨hsσ h, .inl h⟩, hsA h⟩⟩

omit [DecidableEq E] in
/-- Members of blocks and outer parts are faces. -/
theorem mem_faces_of_mem_index (i : BlockIndex K A) (h : σ ∈ i.1) : σ ∈ K.faces := by
  obtain ⟨s, -, -, hi⟩ | ⟨s, ρ, -, -, hρ, hi⟩ := i.2
  · exact (hi ▸ h : σ ∈ blockFaces K s).1
  · exact (isOuterAt_of_mem hρ (hi ▸ h)).1

omit [DecidableEq E] in
/-- There are finitely many blocks and outer parts. -/
theorem finite_blockIndex (hK : K.faces.Finite) : Finite (BlockIndex K A) :=
  (hK.finite_subsets.subset fun _ hS _ hσ ↦ mem_faces_of_mem_index ⟨_, hS⟩ hσ).to_subtype

omit [DecidableEq E] in
/-- A block is no outer part. -/
theorem IsBlock.not_isOuter (h : IsBlock K A S) : ¬ IsOuter K A S := by
  obtain ⟨s, hs, hsA, rfl⟩ := h
  rintro ⟨t, σ, -, -, hσ, h⟩
  exact (isOuterAt_of_mem hσ (h ▸ ⟨hs, subset_rfl⟩ : s ∈ outerClass K A t σ)).2.2 hsA

/-- A point of a derived simplex is in the chains of a set exactly when its chain is in it. -/
theorem mem_chainSet_iff (hc : IsCentreMap K c) {C : Finset (Finset E)} (hC : IsFaceChain K C)
    (hne : C.Nonempty) (hx : x ∈ openFace (C.image c)) : x ∈ chainSet K c S ↔ ↑C ⊆ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_iUnion₂.2 ⟨C, ⟨hC, h⟩, openFace_subset_convexHull _ hx⟩⟩
  obtain ⟨D, ⟨hD, hDS⟩, hxD⟩ := mem_iUnion₂.1 h
  have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxD
  have hsub := face_subset_of_mem (mem_derived (hc := hc).2 ⟨C, hC, hne, rfl⟩)
    (mem_derived (hc := hc).2 ⟨D, hD, hDne, rfl⟩) hx hxD
  intro σ hσ
  obtain ⟨τ, hτ, he⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem c hσ))
  exact hc.injOn (hD.1 τ hτ) (hC.1 σ hσ) he ▸ hDS hτ

/-- Each point lies in the open simplex of a chain. -/
theorem exists_chain_openFace (hc : IsCentreMap K c) (hx : x ∈ K.space) :
    ∃ C, IsFaceChain K C ∧ C.Nonempty ∧ x ∈ openFace (C.image c) := by
  obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace (derived K c hc)
    ((isSubdivision_derived hc).space_eq.symm ▸ hx : x ∈ (derived K c hc).space)
  obtain ⟨C, hC, hne, rfl⟩ := hr
  exact ⟨C, hC, hne, hxr⟩

/-- The chains of a set lie in the space. -/
theorem chainSet_subset_space (hc : IsCentreMap K c) : chainSet K c S ⊆ K.space := fun x hx ↦ by
  obtain ⟨D, ⟨hD, -⟩, hxD⟩ := mem_iUnion₂.1 hx
  rw [← (isSubdivision_derived hc).space_eq]
  refine (derived K c hc).convexHull_subset_space (mem_derived.2 ⟨D, hD, ?_, rfl⟩) hxD
  exact Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxD

/-- The chains of a set are compact. -/
theorem isCompact_chainSet (hK : K.faces.Finite) : IsCompact (chainSet K c S) :=
  (hK.toFinset.powerset.finite_toSet.subset fun _ hC ↦ Finset.mem_powerset.2 fun σ hσ ↦
    hK.mem_toFinset.2 (hC.1.1 σ hσ)).isCompact_biUnion fun C _ ↦
      (C.image c).finite_toSet.isCompact_convexHull ℝ

omit [DecidableEq E] in
/-- The face of a block lies in it. -/
theorem self_mem_blockFaces (hs : s ∈ K.faces) : s ∈ blockFaces K s :=
  ⟨hs, subset_rfl⟩

/-- What is below a block are the chains of the strictly larger faces. -/
theorem lowerPart_block (hs : s ∈ K.faces) (hsA : ↑s ⊆ A) (i : BlockIndex K A)
    (hi : i.1 = blockFaces K s) :
    lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i =
      chainSet K c (blockFaces K s \ {s}) := by
  classical
  refine Subset.antisymm (iUnion₂_subset fun j hj ↦ ?_) (fun x hx ↦ ?_)
  · refine biUnion_subset_biUnion_left fun C ⟨hC, hCj⟩ ↦ ⟨hC, fun σ hσ ↦ ?_⟩
    have hlt : j.1 ⊂ blockFaces K s := hi ▸ Subtype.coe_lt_coe.2 (mem_Iio.1 hj)
    refine ⟨hlt.1 (hCj hσ), fun he ↦ hlt.2 ?_⟩
    rw [mem_singleton_iff.1 he] at hσ
    obtain ⟨t, -, htA, hjt⟩ | ⟨t, ρ, -, -, hρ, hjt⟩ := j.2
    · intro τ hτ
      rw [hjt]
      exact ⟨hτ.1, ((hjt ▸ hCj hσ : s ∈ blockFaces K t)).2.trans hτ.2⟩
    · exact absurd hsA (isOuterAt_of_mem hρ (hjt ▸ hCj hσ : s ∈ outerClass K A t ρ)).2.2
  · obtain ⟨C, ⟨hC, hCs⟩, hxC⟩ := mem_iUnion₂.1 hx
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
    obtain ⟨m, hm, hle⟩ : ∃ m ∈ C, ∀ σ ∈ C, m ⊆ σ := by
      obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
      exact ⟨m, hm, fun σ hσ ↦ (hC.2 m hm σ hσ).elim id fun h ↦
        (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge⟩
    obtain ⟨⟨hmK, hsm⟩, hms⟩ := hCs hm
    have hkey : ∀ T : Set (Finset E), ∀ hT : IsBlock K A T ∨ IsOuter K A T, ↑C ⊆ T →
        T ⊂ blockFaces K s → x ∈ lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i :=
      fun T hT hCT hlt ↦ mem_iUnion₂.2 ⟨⟨T, hT⟩,
        mem_Iio.2 (Subtype.coe_lt_coe.1 (show T < i.1 by rw [hi]; exact hlt)),
        mem_iUnion₂.2 ⟨C, ⟨hC, hCT⟩, hxC⟩⟩
    by_cases hmA : ↑m ⊆ A
    · exact hkey (blockFaces K m) (.inl ⟨m, hmK, hmA, rfl⟩) (fun σ hσ ↦ ⟨hC.1 σ hσ, hle σ hσ⟩)
        ⟨fun σ hσ ↦ ⟨hσ.1, hsm.trans hσ.2⟩,
          fun h ↦ hms (Finset.Subset.antisymm (h (self_mem_blockFaces hs)).2 hsm)⟩
    · refine hkey (outerClass K A s m) (.inr ⟨s, m, hs, hsA, ⟨hmK, hsm, hmA⟩, rfl⟩)
        (fun σ hσ ↦ .single ⟨⟨hmK, hsm, hmA⟩, ⟨hC.1 σ hσ, (hCs hσ).1.2,
          fun h ↦ hmA (Subset.trans (Finset.coe_subset.2 (hle σ hσ)) h)⟩, .inl (hle σ hσ)⟩)
        ⟨fun σ hσ ↦ ?_, fun h ↦ ?_⟩
      · exact ⟨(isOuterAt_of_mem ⟨hmK, hsm, hmA⟩ hσ).1, (isOuterAt_of_mem ⟨hmK, hsm, hmA⟩ hσ).2.1⟩
      · exact (isOuterAt_of_mem ⟨hmK, hsm, hmA⟩ (h (self_mem_blockFaces hs))).2.2 hsA

/-- A block is the cone from its centre on what is below it. -/
theorem isConeCell_block [FiniteDimensional ℝ E] (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (hs : s ∈ K.faces) (hsA : ↑s ⊆ A) (i : BlockIndex K A) (hi : i.1 = blockFaces K s) :
    IsConeCell (c s) (lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i)
      (chainSet K c i.1) := by
  classical
  rw [lowerPart_block hs hsA i hi, hi]
  have hins : ∀ C : Finset (Finset E), IsFaceChain K C → ↑C ⊆ blockFaces K s →
      IsFaceChain K (insert s C) := fun C hC hCs ↦
    ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hs, hC.1⟩, fun a ha b hb ↦ by
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact .inl (ha'.trans hb'.symm).le
      · exact .inl (ha'.le.trans (hCs hb').2)
      · exact .inr (hb'.le.trans (hCs ha').2)
      · exact hC.2 a ha' b hb'⟩
  -- a function one on the base and zero at the centre, affine on each derived simplex
  set P : E → ℝ := fun z ↦ if z = c s then 0 else 1
  have hP : ∀ C : Finset (Finset E), IsFaceChain K C → ↑C ⊆ blockFaces K s \ {s} →
      ∀ σ ∈ C, P (c σ) = 1 := fun C hC hCs σ hσ ↦
    if_neg fun he ↦ (hCs hσ).2 (hc.injOn (hC.1 σ hσ) hs he)
  have hfin : {C : Finset (Finset E) | IsFaceChain K C ∧ ↑C ⊆ blockFaces K s \ {s}}.Finite :=
    hK.toFinset.powerset.finite_toSet.subset fun C hC ↦ Finset.mem_powerset.2 fun σ hσ ↦
      hK.mem_toFinset.2 (hC.1.1 σ hσ)
  have hℓex : ∀ C : Finset (Finset E), ∃ ℓ : E →ᴬ[ℝ] ℝ, IsFaceChain K C →
      ↑C ⊆ blockFaces K s \ {s} →
        ℓ (c s) = 0 ∧ ∀ y ∈ convexHull ℝ (C.image c : Set E), ℓ y = 1 := by
    intro C
    by_cases h : IsFaceChain K C ∧ ↑C ⊆ blockFaces K s \ {s}
    swap
    · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
    have hf : (insert s C).image c ∈ (derived K c hc).faces :=
      mem_derived.2 ⟨_, hins C h.1 (h.2.trans sdiff_subset), Finset.insert_nonempty _ _, rfl⟩
    obtain ⟨ℓ, hℓ⟩ := exists_affine_interpolation ((derived K c hc).indep hf) P
    refine ⟨ℓ, fun _ _ ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
    · simpa [P] using hℓ (c s) (Finset.mem_image_of_mem c (Finset.mem_insert_self _ _))
    · refine convexHull_min (t := ℓ ⁻¹' {1}) (fun z hz ↦ ?_)
        ((convex_singleton (1 : ℝ)).affine_preimage (ℓ : E →ᵃ[ℝ] ℝ)) hy
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (hℓ _ (Finset.mem_image_of_mem c (Finset.mem_insert_of_mem hσ))).trans
        (hP C h.1 h.2 σ hσ)
  choose ℓ hℓ using hℓex
  refine ⟨?_, ⟨ℓ '' _, hfin.image ℓ, fun y hy ↦ ?_⟩, ?_⟩
  · refine Subset.antisymm (fun x hx ↦ ?_) (insert_subset
      (mem_iUnion₂.2 ⟨{s}, ⟨⟨by simpa using hs, by simp⟩,
        by simpa using self_mem_blockFaces hs⟩, by simp⟩) ?_)
    · obtain ⟨C, ⟨hC, hCs⟩, hxC⟩ := mem_iUnion₂.1 hx
      obtain ⟨l, hl, hl0, hl1, rfl⟩ := hc.exists_weights hC.1 hxC
      set D := C.erase s
      by_cases hd : ∑ σ ∈ D, l σ = 0
      · left
        have hz : ∀ σ ∈ D, l σ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦ hl σ).1 hd
        have hsC : s ∈ C := by_contra fun h ↦ one_ne_zero <| by
          rw [← hl1, ← hd, show D = C from Finset.erase_eq_of_notMem h]
        rw [← Finset.add_sum_erase C _ hsC, hd, add_zero] at hl1
        rw [← Finset.add_sum_erase C _ hsC, Finset.sum_eq_zero fun σ hσ ↦ by
          rw [hz σ hσ, zero_smul], add_zero, hl1, one_smul]
      · right
        have hd0 : 0 ≤ ∑ σ ∈ D, l σ := Finset.sum_nonneg fun σ _ ↦ hl σ
        set d := ∑ σ ∈ D, l σ with hddef
        have hDs : ↑D ⊆ blockFaces K s \ {s} := fun σ hσ ↦
          ⟨hCs (Finset.mem_of_mem_erase hσ), Finset.ne_of_mem_erase hσ⟩
        have hz : ∑ σ ∈ D, (l σ / d) • c σ ∈ chainSet K c (blockFaces K s \ {s}) :=
          mem_iUnion₂.2 ⟨D, ⟨hC.mono (Finset.erase_subset _ _), hDs⟩,
            (convex_convexHull ℝ _).sum_mem (fun σ _ ↦ div_nonneg (hl σ) hd0)
              (by rw [← Finset.sum_div, div_self hd])
              fun σ hσ ↦ subset_convexHull ℝ _ (by simpa using ⟨σ, hσ, rfl⟩)⟩
        have hle : d ≤ 1 := hl1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun σ _ _ ↦ hl σ
        convert add_smul_mem_coneOver (v := c s) hz (t := d) ⟨hd0, hle⟩ using 1
        rw [smul_sub, Finset.smul_sum, Finset.sum_congr rfl (s₁ := D) fun σ _ ↦ by
          rw [smul_smul, mul_div_cancel₀ _ hd]]
        by_cases hsC : s ∈ C
        · rw [← Finset.add_sum_erase C _ hsC] at hl1 ⊢
          rw [show l s = 1 - d by rw [hddef]; linarith, sub_smul, one_smul]
          abel
        · have hd1 : d = 1 := by rw [hddef, show D = C from Finset.erase_eq_of_notMem hsC, hl1]
          rw [hd1, one_smul, show D = C from Finset.erase_eq_of_notMem hsC]
          abel
    · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
      obtain ⟨C, ⟨hC, hCs⟩, hyC⟩ := mem_iUnion₂.1 hy
      refine mem_iUnion₂.2 ⟨insert s C, ⟨hins C hC (hCs.trans sdiff_subset), ?_⟩, ?_⟩
      · rw [Finset.coe_insert, insert_subset_iff]
        exact ⟨self_mem_blockFaces hs, hCs.trans sdiff_subset⟩
      · exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
          (convexHull_mono (Finset.coe_subset.2
            (Finset.image_subset_image (Finset.subset_insert _ _))) hyC) hr
  · obtain ⟨C, ⟨hC, hCs⟩, hyC⟩ := mem_iUnion₂.1 hy
    exact ⟨ℓ C, mem_image_of_mem ℓ ⟨hC, hCs⟩, (hℓ C hC hCs).1, (hℓ C hC hCs).2 y hyC⟩
  · have hval : ∀ w ∈ chainSet K c (blockFaces K s \ {s}), ∀ r ∈ Ioc (0 : ℝ) 1,
        vertexMap (derived K c hc) P (c s + r • (w - c s)) = r := by
      intro w hw r hr
      obtain ⟨C, ⟨hC, hCs⟩, hwC⟩ := mem_iUnion₂.1 hw
      have hf : (insert s C).image c ∈ (derived K c hc).faces :=
        mem_derived.2 ⟨_, hins C hC (hCs.trans sdiff_subset), Finset.insert_nonempty _ _, rfl⟩
      obtain ⟨g, hg⟩ := exists_affine_interpolation ((derived K c hc).indep hf) P
      rw [vertexMap_eq_affine hf ?_ hg, apply_ray_of_eq_zero]
      · suffices g w = 1 by rw [this, mul_one]
        refine convexHull_min (t := g ⁻¹' {1}) (fun z hz ↦ ?_)
          ((convex_singleton (1 : ℝ)).affine_preimage (g : E →ᵃ[ℝ] ℝ)) hwC
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact (hg _ (Finset.mem_image_of_mem c (Finset.mem_insert_of_mem hσ))).trans
          (hP C hC hCs σ hσ)
      · simpa [P] using hg (c s) (Finset.mem_image_of_mem c (Finset.mem_insert_self _ _))
      · exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
          (convexHull_mono (Finset.coe_subset.2
            (Finset.image_subset_image (Finset.subset_insert _ _))) hwC) ⟨hr.1.le, hr.2⟩
    intro y hy z hz r hr r' hr' he
    obtain rfl : r = r' := by rw [← hval y hy r hr, he, hval z hz r' hr']
    exact ⟨sub_left_injective (smul_right_injective E hr.1.ne' (add_left_cancel he)), rfl⟩

/-- The open part of an index: the chains whose least face has it as its part in `A`. -/
theorem openPart_spec (hc : IsCentreMap K c) (i : BlockIndex K A)
    {C : Finset (Finset E)} (hC : IsFaceChain K C) {m : Finset E} (hm : m ∈ C)
    (hle : ∀ σ ∈ C, m ⊆ σ) (hCi : ↑C ⊆ i.1)
    (hx : x ∈ openFace (C.image c))
    (hxl : x ∉ lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i)
    [DecidablePred (· ∈ A)] :
    (↑m ⊆ A ∧ i.1 = blockFaces K m) ∨
      (¬ ↑m ⊆ A ∧ i.1 = outerClass K A (m.filter (· ∈ A)) m) := by
  have hne : C.Nonempty := ⟨m, hm⟩
  have hmK := hC.1 m hm
  have hnot : ∀ j : BlockIndex K A, j < i → ¬ ↑C ⊆ j.1 := fun j hj hCj ↦
    hxl (mem_iUnion₂.2 ⟨j, hj, (mem_chainSet_iff hc hC hne hx).2 hCj⟩)
  obtain ⟨s, hs, hsA, hi⟩ | ⟨s, ρ, hs, hsA, hρ, hi⟩ := i.2
  · have hsm : s ⊆ m := (hi ▸ hCi hm : m ∈ blockFaces K s).2
    by_cases hmA : ↑m ⊆ A
    · refine .inl ⟨hmA, ?_⟩
      by_contra h
      refine hnot ⟨blockFaces K m, .inl ⟨m, hmK, hmA, rfl⟩⟩
        (Subtype.coe_lt_coe.1 (show blockFaces K m < i.1 from ?_))
        fun σ hσ ↦ ⟨hC.1 σ hσ, hle σ hσ⟩
      exact lt_of_le_of_ne (hi ▸ fun σ hσ ↦ ⟨hσ.1, hsm.trans hσ.2⟩) (Ne.symm h)
    · exfalso
      refine hnot ⟨outerClass K A s m, .inr ⟨s, m, hs, hsA, ⟨hmK, hsm, hmA⟩, rfl⟩⟩
        (Subtype.coe_lt_coe.1 (show outerClass K A s m < i.1 from ?_)) fun σ hσ ↦ ?_
      · refine lt_of_le_of_ne (hi ▸ fun σ hσ ↦ ?_) fun h ↦ ?_
        · exact ⟨(isOuterAt_of_mem ⟨hmK, hsm, hmA⟩ hσ).1,
            (isOuterAt_of_mem ⟨hmK, hsm, hmA⟩ hσ).2.1⟩
        · exact IsBlock.not_isOuter ⟨s, hs, hsA, hi⟩
            ⟨s, m, hs, hsA, ⟨hmK, hsm, hmA⟩, h.symm⟩
      · exact .single ⟨⟨hmK, hsm, hmA⟩, ⟨hC.1 σ hσ, hsm.trans (hle σ hσ),
          fun h ↦ hmA (Subset.trans (Finset.coe_subset.2 (hle σ hσ)) h)⟩, .inl (hle σ hσ)⟩
  · have hm' := isOuterAt_of_mem hρ (hi ▸ hCi hm : m ∈ outerClass K A s ρ)
    refine .inr ⟨hm'.2.2, ?_⟩
    have hsin : s ⊆ m.filter (· ∈ A) := fun v hv ↦ Finset.mem_filter.2 ⟨hm'.2.1 hv, hsA hv⟩
    have hinA : ↑(m.filter (· ∈ A)) ⊆ A := fun v hv ↦ (Finset.mem_filter.1 hv).2
    have hout : IsOuterAt K A (m.filter (· ∈ A)) m :=
      ⟨hmK, Finset.filter_subset _ _, hm'.2.2⟩
    by_contra h
    have hcls : outerClass K A s m = i.1 := hi ▸ outerClass_eq (hi ▸ hCi hm)
    refine hnot ⟨outerClass K A (m.filter (· ∈ A)) m, .inr ⟨_, m,
      K.down_closed hmK (Finset.filter_subset _ _) ((K.nonempty_of_mem_faces hs).mono hsin),
      hinA, hout, rfl⟩⟩ (Subtype.coe_lt_coe.1
        (show outerClass K A (m.filter (· ∈ A)) m < i.1 from
          lt_of_le_of_ne (hcls ▸ outerClass_subset hsin) (Ne.symm h))) fun σ hσ ↦ ?_
    exact .single ⟨hout, ⟨hC.1 σ hσ, (Finset.filter_subset _ _).trans (hle σ hσ),
      fun h ↦ hm'.2.2 (Subset.trans (Finset.coe_subset.2 (hle σ hσ)) h)⟩, .inl (hle σ hσ)⟩

/-- The blocks and outer parts form a family with disjoint open parts. -/
theorem isCellFamily_blocks (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (ctr : BlockIndex K A → E)
    (hctr : ∀ i : BlockIndex K A, ctr i ∈ chainSet K c i.1 \
      lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i) :
    IsCellFamily (fun i : BlockIndex K A ↦ chainSet K c i.1) ctr := by
  classical
  refine ⟨fun i ↦ isCompact_chainSet hK, fun i j hij ↦
    biUnion_subset_biUnion_left fun C hC ↦ ⟨hC.1, hC.2.trans hij⟩, hctr, ?_⟩
  intro i j x hi hj
  obtain ⟨C, hC, hne, hx⟩ := exists_chain_openFace hc (chainSet_subset_space hc hi.1)
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  have hle : ∀ σ ∈ C, m ⊆ σ := fun σ hσ ↦ (hC.2 m hm σ hσ).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge
  have h₁ := openPart_spec hc i hC hm hle ((mem_chainSet_iff hc hC hne hx).1 hi.1) hx hi.2
  have h₂ := openPart_spec hc j hC hm hle ((mem_chainSet_iff hc hC hne hx).1 hj.1) hx hj.2
  refine Subtype.ext ?_
  rcases h₁ with ⟨hA₁, e₁⟩ | ⟨hA₁, e₁⟩ <;> rcases h₂ with ⟨hA₂, e₂⟩ | ⟨hA₂, e₂⟩
  · rw [e₁, e₂]
  · exact absurd hA₁ hA₂
  · exact absurd hA₂ hA₁
  · rw [e₁, e₂]

/-- Each index has a centre in its open part, the centre of a block being that of its face. -/
theorem exists_centres_blocks (hc : IsCentreMap K c) :
    ∃ ctr : BlockIndex K A → E, (∀ i : BlockIndex K A, ctr i ∈ chainSet K c i.1 \
        lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i) ∧
      ∀ (i : BlockIndex K A), ∀ s ∈ K.faces, ↑s ⊆ A → i.1 = blockFaces K s → ctr i = c s := by
  classical
  have hface : ∀ i : BlockIndex K A, ∀ m ∈ i.1,
      (∀ j < i, m ∉ j.1) → c m ∈ chainSet K c i.1 \
        lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i := by
    intro i m hm hnot
    have hmK : m ∈ K.faces := mem_faces_of_mem_index i hm
    have hC : IsFaceChain K {m} := ⟨by simpa using hmK, by simp⟩
    have hx : c m ∈ openFace (({m} : Finset (Finset E)).image c) := by
      simp [openFace_singleton]
    refine ⟨(mem_chainSet_iff hc hC (Finset.singleton_nonempty m) hx).2 (by simpa using hm),
      fun hl ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hl
    exact hnot j hj ((mem_chainSet_iff hc hC (Finset.singleton_nonempty m) hx).1 hxj
      (Finset.mem_singleton_self m))
  have key : ∀ i : BlockIndex K A, ∃ z, z ∈ chainSet K c i.1 \
      lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i ∧
      ∀ s ∈ K.faces, ↑s ⊆ A → i.1 = blockFaces K s → z = c s := by
    intro i
    obtain ⟨s, hs, hsA, hi⟩ | ⟨s, ρ, hs, hsA, hρ, hi⟩ := i.2
    · refine ⟨c s, hface i s (hi ▸ self_mem_blockFaces hs) fun j hj hsj ↦ ?_,
        fun t ht htA hit ↦ ?_⟩
      · have hlt : j.1 ⊂ blockFaces K s := hi ▸ Subtype.coe_lt_coe.2 hj
        obtain ⟨t, -, -, hjt⟩ | ⟨t, ρ, -, -, hρ, hjt⟩ := j.2
        · exact hlt.2 fun τ hτ ↦ hjt ▸
            ⟨hτ.1, ((hjt ▸ hsj : s ∈ blockFaces K t)).2.trans hτ.2⟩
        · exact (isOuterAt_of_mem hρ (hjt ▸ hsj : s ∈ outerClass K A t ρ)).2.2 hsA
      · rw [hi] at hit
        rw [Finset.Subset.antisymm ((hit ▸ self_mem_blockFaces ht : t ∈ blockFaces K s)).2
          ((hit.symm ▸ self_mem_blockFaces hs : s ∈ blockFaces K t)).2]
    · obtain ⟨m, hm, hmA⟩ := exists_mem_outerClass_filter hsA hρ
      refine ⟨c m, hface i m (hi ▸ hm) fun j hj hmj ↦ ?_,
        fun t ht htA hit ↦ absurd ⟨s, ρ, hs, hsA, hρ, hi⟩ (IsBlock.not_isOuter ⟨t, ht, htA, hit⟩)⟩
      have hlt : j.1 ⊂ outerClass K A s ρ := hi ▸ Subtype.coe_lt_coe.2 hj
      obtain ⟨t, ht, htA, hjt⟩ | ⟨t, ρ', -, htA, hρ', hjt⟩ := j.2
      · exact (isOuterAt_of_mem hρ
          (hlt.1 (hjt ▸ self_mem_blockFaces ht) : t ∈ outerClass K A s ρ)).2.2 htA
      · have hm' := hjt ▸ hmj
        have hts : t ⊆ s := fun v hv ↦ hmA ▸ Finset.mem_filter.2
          ⟨(isOuterAt_of_mem hρ' hm').2.1 hv, htA hv⟩
        exact hlt.2 (by
          rw [hjt, ← outerClass_eq hm, ← outerClass_eq hm']
          exact outerClass_subset hts)
  choose ctr h₁ h₂ using key
  exact ⟨ctr, h₁, h₂⟩

/-- A point of the subcomplex is in a chain of its faces. -/
theorem mem_fullSet_iff (hc : IsCentreMap K c) :
    x ∈ fullSet K A ↔ x ∈ chainSet K c {σ | ↑σ ⊆ A} := by
  classical
  constructor
  · intro h
    obtain ⟨t, ⟨ht, htA⟩, hxt⟩ := mem_iUnion₂.1 h
    obtain ⟨u, hut, hu, hxu⟩ := exists_mem_openFace hxt
    obtain ⟨C, hC, -, hCu, hxC⟩ :=
      exists_chain_mem_convexHull hc (K.down_closed ht hut hu) hxu
    exact mem_iUnion₂.2 ⟨C, ⟨hC, fun σ hσ ↦ (Finset.coe_subset.2 ((hCu σ hσ).trans hut)).trans htA⟩,
      hxC⟩
  · intro h
    obtain ⟨C, ⟨hC, hCA⟩, hxC⟩ := mem_iUnion₂.1 h
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
    obtain ⟨t, ht, hle⟩ := hC.exists_top hne
    refine mem_iUnion₂.2 ⟨t, ⟨hC.1 t ht, hCA ht⟩, convexHull_min ?_ (convex_convexHull ℝ _) hxC⟩
    rw [Finset.coe_image]
    rintro _ ⟨σ, hσ, rfl⟩
    exact convexHull_mono (Finset.coe_subset.2 (hle σ hσ))
      (openFace_subset_convexHull σ (hc σ (hC.1 σ hσ)))

/-- The blocks fill a neighbourhood of the subcomplex. -/
theorem iUnion_blocks_mem_nhdsWithin (hK : K.faces.Finite) (hc : IsCentreMap K c)
    (hx : x ∈ fullSet K A) : ⋃ i : BlockIndex K A, chainSet K c i.1 ∈ 𝓝[K.space] x := by
  have hxs := chainSet_subset_space hc ((mem_fullSet_iff hc).1 hx)
  obtain ⟨C, hC, hne, hxC⟩ := exists_chain_openFace hc hxs
  have hCA := (mem_chainSet_iff hc hC hne hxC).1 ((mem_fullSet_iff hc).1 hx)
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds (finite_derived hK)
    (mem_derived (hc := hc).2 ⟨C, hC, hne, rfl⟩) hxC
  refine mem_nhdsWithin.2 ⟨U, hU, hxU, fun y ⟨hyU, hy⟩ ↦ ?_⟩
  obtain ⟨r, hr, hCr, hyr⟩ := hstar y ⟨(isSubdivision_derived hc).space_eq.symm ▸ hy, hyU⟩
  obtain ⟨D, hD, hDne, rfl⟩ := mem_derived.1 hr
  obtain ⟨m, hm, hmin⟩ := D.exists_min_image Finset.card hDne
  have hle : ∀ σ ∈ D, m ⊆ σ := fun σ hσ ↦ (hD.2 m hm σ hσ).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨τ, hτ, he⟩ := Finset.mem_image.1 (hCr (Finset.mem_image_of_mem c hσ))
  have hσD : σ ∈ D := hc.injOn (hD.1 τ hτ) (hC.1 σ hσ) he ▸ hτ
  have hmA : ↑m ⊆ A := (Finset.coe_subset.2 (hle σ hσD)).trans (hCA hσ)
  exact mem_iUnion.2 ⟨⟨blockFaces K m, .inl ⟨m, hD.1 m hm, hmA, rfl⟩⟩,
    (mem_chainSet_iff hc hD hDne hyr).2 fun σ hσ ↦ ⟨hD.1 σ hσ, hle σ hσ⟩⟩

omit [DecidableEq E] in
/-- A point is a cone cell. -/
theorem isConeCell_of_subsingleton {X B : Set E} {z : E} (hX : X.Subsingleton) (hz : z ∈ X \ B)
    (hBX : B ⊆ X) : IsConeCell z B X := by
  obtain rfl : B = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hz.2 (hX (hBX hy) hz.1 ▸ hy)
  refine ⟨?_, ⟨∅, finite_empty, by simp⟩, by simp⟩
  rw [hX.eq_singleton_of_mem hz.1]
  simp [coneOver]

/-- The subcomplex lies in the blocks. -/
theorem fullSet_subset_blocks (hc : IsCentreMap K c) :
    fullSet K A ⊆ ⋃ i : BlockIndex K A, chainSet K c i.1 := by
  intro x hx
  obtain ⟨C, ⟨hC, hCA⟩, hxC⟩ := mem_iUnion₂.1 ((mem_fullSet_iff hc).1 hx)
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card
    (Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC)
  refine mem_iUnion.2 ⟨⟨blockFaces K m, .inl ⟨m, hC.1 m hm, hCA hm, rfl⟩⟩,
    mem_iUnion₂.2 ⟨C, ⟨hC, fun σ hσ ↦ ⟨hC.1 σ hσ, ?_⟩⟩, hxC⟩⟩
  exact (hC.2 m hm σ hσ).elim id fun h ↦ (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge

section Pair

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {K' : SimplicialComplex ℝ F}
  {c' : Finset F → F} {A' : Set F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Along a matching of blocks, the subcomplex of a block goes into the subcomplex. -/
theorem mapsTo_fullSet (hK : K.faces.Finite) (hc : IsCentreMap K c) (hc' : IsCentreMap K' c')
    (e : BlockIndex K A ≃o BlockIndex K' A') {g : E → F}
    (hblock : ∀ i : BlockIndex K A, IsBlock K A i.1 → IsBlock K' A' (e i).1)
    (himg : ∀ i : BlockIndex K A, g '' chainSet K c i.1 = chainSet K' c' (e i).1)
    (hcentre : ∀ (i : BlockIndex K A) (s : Finset E) (s' : Finset F), i.1 = blockFaces K s →
      (e i).1 = blockFaces K' s' → s ∈ K.faces → ↑s ⊆ A → s' ∈ K'.faces → ↑s' ⊆ A' →
        g (c s) = c' s' ∧ ∀ y ∈ chainSet K c (blockFaces K s \ {s}), ∀ t ∈ Icc (0 : ℝ) 1,
          g (c s + t • (y - c s)) = c' s' + t • (g y - c' s')) :
    MapsTo g (fullSet K A) (fullSet K' A') := by
  classical
  have := finite_blockIndex (A := A) hK
  suffices key : ∀ C : Finset (Finset E), IsFaceChain K C → ↑C ⊆ {σ : Finset E | ↑σ ⊆ A} →
      ∀ x ∈ convexHull ℝ (C.image c : Set E), g x ∈ fullSet K' A' by
    intro x hx
    obtain ⟨C, ⟨hC, hCA⟩, hxC⟩ := mem_iUnion₂.1 ((mem_fullSet_iff hc).1 hx)
    exact key C hC hCA x hxC
  intro C
  induction C using Finset.strongInduction with
  | _ C ih =>
  intro hC hCA x hxC
  have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  have hle : ∀ σ ∈ C, m ⊆ σ := fun σ hσ ↦ (hC.2 m hm σ hσ).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge
  have hmK := hC.1 m hm
  set i : BlockIndex K A := ⟨blockFaces K m, .inl ⟨m, hmK, hCA hm, rfl⟩⟩ with hidef
  obtain ⟨m', hm', hm'A, hei⟩ := hblock i ⟨m, hmK, hCA hm, rfl⟩
  obtain ⟨hg0, hgline⟩ := hcentre i m m' rfl hei hmK (hCA hm) hm' hm'A
  have hxi : x ∈ chainSet K c (blockFaces K m) :=
    mem_iUnion₂.2 ⟨C, ⟨hC, fun σ hσ ↦ ⟨hC.1 σ hσ, hle σ hσ⟩⟩, hxC⟩
  obtain ⟨l, hl, hl0, hl1, rfl⟩ := hc.exists_weights hC.1 hxC
  set D := C.erase m
  by_cases hd : ∑ σ ∈ D, l σ = 0
  · have hz : ∀ σ ∈ D, l σ = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦ hl σ).1 hd
    rw [← Finset.add_sum_erase C _ hm, hd, add_zero] at hl1
    rw [← Finset.add_sum_erase C _ hm, Finset.sum_eq_zero fun σ hσ ↦ by rw [hz σ hσ, zero_smul],
      add_zero, hl1, one_smul, hg0]
    exact (mem_fullSet_iff hc').2 (mem_iUnion₂.2
      ⟨{m'}, ⟨⟨by simpa using hm', by simp⟩, by simpa using hm'A⟩, by simp⟩)
  have hd0 : 0 ≤ ∑ σ ∈ D, l σ := Finset.sum_nonneg fun σ _ ↦ hl σ
  set d := ∑ σ ∈ D, l σ with hddef
  have hDC : D ⊆ C := Finset.erase_subset _ _
  have hDs : ↑D ⊆ blockFaces K m \ {m} := fun σ hσ ↦
    ⟨⟨hC.1 σ (hDC hσ), hle σ (hDC hσ)⟩, Finset.ne_of_mem_erase hσ⟩
  have hzD : ∑ σ ∈ D, (l σ / d) • c σ ∈ convexHull ℝ (D.image c : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun σ _ ↦ div_nonneg (hl σ) hd0)
      (by rw [← Finset.sum_div, div_self hd])
      fun σ hσ ↦ subset_convexHull ℝ _ (by simpa using ⟨σ, hσ, rfl⟩)
  have hzlow : ∑ σ ∈ D, (l σ / d) • c σ ∈ chainSet K c (blockFaces K m \ {m}) :=
    mem_iUnion₂.2 ⟨D, ⟨hC.mono hDC, hDs⟩, hzD⟩
  set z := ∑ σ ∈ D, (l σ / d) • c σ with hzdef
  have hgz : g z ∈ fullSet K' A' :=
    ih D (Finset.erase_ssubset hm) (hC.mono hDC) (fun σ hσ ↦ hCA (hDC hσ)) z hzD
  have hgzi : g z ∈ chainSet K' c' (blockFaces K' m') := by
    rw [← hei, ← himg i]
    exact mem_image_of_mem g
      (mem_iUnion₂.2 ⟨D, ⟨hC.mono hDC, hDs.trans sdiff_subset⟩, hzD⟩)
  have hdle : d ≤ 1 := hl1 ▸ Finset.sum_le_sum_of_subset_of_nonneg hDC fun σ _ _ ↦ hl σ
  have hx' : ∑ σ ∈ C, l σ • c σ = c m + d • (z - c m) := by
    rw [smul_sub, hzdef, Finset.smul_sum, Finset.sum_congr rfl (s₁ := D) fun σ _ ↦ by
      rw [smul_smul, mul_div_cancel₀ _ hd]]
    rw [← Finset.add_sum_erase C _ hm] at hl1 ⊢
    rw [show l m = 1 - d by rw [hddef]; linarith, sub_smul, one_smul]
    abel
  rw [hx', hgline z hzlow d ⟨hd0, hdle⟩]
  -- the simplex on the centre and a chain of the subcomplex around it
  obtain ⟨G, hG, hGne, hgG⟩ := exists_chain_openFace hc' (chainSet_subset_space hc' hgzi)
  have hG' := (mem_chainSet_iff hc' hG hGne hgG).1 hgzi
  have hGA := (mem_chainSet_iff hc' hG hGne hgG).1 ((mem_fullSet_iff hc').1 hgz)
  refine (mem_fullSet_iff hc').2 (mem_iUnion₂.2 ⟨insert m' G, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩)
  · exact (Finset.forall_mem_insert _ _ _).2 ⟨hm', hG.1⟩
  · intro a ha b hb
    rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
    · exact .inl (ha'.trans hb'.symm).le
    · exact .inl (ha'.le.trans (hG' hb').2)
    · exact .inr (hb'.le.trans (hG' ha').2)
    · exact hG.2 a ha' b hb'
  · rw [Finset.coe_insert, insert_subset_iff]
    exact ⟨hm'A, hGA⟩
  · exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
      (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_insert _ _)))
        (openFace_subset_convexHull _ hgG)) ⟨hd0, hdle⟩

/-- Full subcomplexes with matched blocks and outer parts, these being points or cells, have
neighbourhoods matched by a piecewise affine bijection carrying one to the other, the centre of a
face in the subcomplex to that of its partner. -/
theorem exists_blocksBijection (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hc : IsCentreMap K c) (hc' : IsCentreMap K' c') (e : BlockIndex K A ≃o BlockIndex K' A')
    (hblock : ∀ i : BlockIndex K A, IsBlock K A i.1 ↔ IsBlock K' A' (e i).1)
    (hcell : ∀ i : BlockIndex K A, IsOuter K A i.1 →
      ((chainSet K c i.1).Subsingleton ∧ (chainSet K' c' (e i).1).Subsingleton) ∨
      ∃ n, IsPLCell n (chainSet K c i.1)
          (lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i) ∧
        IsPLCell n (chainSet K' c' (e i).1)
          (lowerPart (fun j : BlockIndex K' A' ↦ chainSet K' c' j.1) (e i))) :
    ∃ g, IsPiecewiseAffineBijOn g (⋃ i : BlockIndex K A, chainSet K c i.1)
        (⋃ i : BlockIndex K' A', chainSet K' c' i.1) ∧
      (∀ i : BlockIndex K A, g '' chainSet K c i.1 = chainSet K' c' (e i).1) ∧
      g '' fullSet K A = fullSet K' A' ∧
      ∀ (i : BlockIndex K A) (s : Finset E) (s' : Finset F), i.1 = blockFaces K s →
        (e i).1 = blockFaces K' s' → s ∈ K.faces → ↑s ⊆ A → s' ∈ K'.faces → ↑s' ⊆ A' →
          g (c s) = c' s' := by
  classical
  have := finite_blockIndex (A := A) hK
  have := finite_blockIndex (A := A') hK'
  obtain ⟨ctr, hctr, hctrb⟩ := exists_centres_blocks (A := A) hc
  obtain ⟨ctr', hctr', hctrb'⟩ := exists_centres_blocks (A := A') hc'
  have hfam := isCellFamily_blocks hK hc ctr hctr
  have hfam' := isCellFamily_blocks hK' hc' ctr' hctr'
  -- the second family, indexed like the first
  have hlow : ∀ i, lowerPart (fun j ↦ chainSet K' c' (e j).1) i =
      lowerPart (fun j : BlockIndex K' A' ↦ chainSet K' c' j.1) (e i) := by
    intro i
    refine Subset.antisymm (iUnion₂_subset fun j hj ↦ subset_biUnion_of_mem
      (u := fun j : BlockIndex K' A' ↦ chainSet K' c' j.1) (e.lt_iff_lt.2 hj))
      (iUnion₂_subset fun j hj ↦ ?_)
    show chainSet K' c' j.1 ⊆ _
    rw [show chainSet K' c' j.1 = chainSet K' c' (e (e.symm j)).1 by rw [e.apply_symm_apply]]
    exact subset_biUnion_of_mem (u := fun j ↦ chainSet K' c' (e j).1)
      (show e.symm j ∈ Iio i from e.lt_iff_lt.1 (by rwa [e.apply_symm_apply]))
  have hfam'e : IsCellFamily (fun i ↦ chainSet K' c' (e i).1) (fun i ↦ ctr' (e i)) :=
    ⟨fun i ↦ hfam'.isCompact (e i), fun i j h ↦ hfam'.mono (e.monotone h),
      fun i ↦ by rw [hlow]; exact hfam'.centre_mem (e i),
      fun i j x hi hj ↦ e.injective (hfam'.eq_of_mem (e i) (e j) x (by rwa [hlow] at hi)
        (by rwa [hlow] at hj))⟩
  let cones : Set (BlockIndex K A) :=
    {i | IsBlock K A i.1 ∨ ((chainSet K c i.1).Subsingleton ∧
      (chainSet K' c' (e i).1).Subsingleton)}
  obtain ⟨g, hg, himg, hline⟩ := exists_cellwise_bijection hfam hfam'e cones
    (fun i hi ↦ by
      rcases hi with hb | ⟨h₁, h₂⟩
      · obtain ⟨s, hs, hsA, hi⟩ := hb
        obtain ⟨s', hs', hs'A, hi'⟩ := (hblock i).1 ⟨s, hs, hsA, hi⟩
        rw [hctrb i s hs hsA hi, hctrb' (e i) s' hs' hs'A hi', hlow]
        exact ⟨isConeCell_block hK hc hs hsA i hi, isConeCell_block hK' hc' hs' hs'A (e i) hi'⟩
      · exact ⟨isConeCell_of_subsingleton h₁ (hctr i) (hfam.lowerPart_subset i),
          isConeCell_of_subsingleton h₂ (hfam'e.centre_mem i) (hfam'e.lowerPart_subset i)⟩)
    (fun i hi ↦ by
      simp only [cones, mem_ofPred_eq, not_or] at hi
      obtain h | ⟨n, h₁, h₂⟩ := hcell i (i.2.resolve_left hi.1)
      · exact absurd h hi.2
      · exact ⟨n, h₁, hlow i ▸ h₂⟩)
  have hU : ⋃ i, chainSet K' c' (e i).1 = ⋃ i : BlockIndex K' A', chainSet K' c' i.1 :=
    e.surjective.iUnion_comp fun i ↦ chainSet K' c' i.1
  rw [hU] at hg
  refine ⟨g, hg, fun i ↦ (himg i).1, and_comm.1 ⟨fun i s s' hi hi' hs hsA hs' hs'A ↦ ?_, ?_⟩⟩
  · rw [← hctrb i s hs hsA hi, ← hctrb' (e i) s' hs' hs'A hi']
    exact (himg i).2
  have hcentre : ∀ (i : BlockIndex K A) (s : Finset E) (s' : Finset F), i.1 = blockFaces K s →
      (e i).1 = blockFaces K' s' → s ∈ K.faces → ↑s ⊆ A → s' ∈ K'.faces → ↑s' ⊆ A' →
        g (c s) = c' s' ∧ ∀ y ∈ chainSet K c (blockFaces K s \ {s}), ∀ t ∈ Icc (0 : ℝ) 1,
          g (c s + t • (y - c s)) = c' s' + t • (g y - c' s') := by
    intro i s s' hi hi' hs hsA hs' hs'A
    rw [← hctrb i s hs hsA hi, ← hctrb' (e i) s' hs' hs'A hi', ← lowerPart_block hs hsA i hi]
    exact ⟨(himg i).2, fun y hy t ht ↦ hline i (Or.inl ⟨s, hs, hsA, hi⟩) y hy t ht⟩
  refine Subset.antisymm (mapsTo_fullSet hK hc hc' e (fun i ↦ (hblock i).1) (fun i ↦ (himg i).1)
    hcentre).image_subset fun w hw ↦ ?_
  -- the inverse is linear on the same rays
  let f := Function.invFunOn g (⋃ i : BlockIndex K A, chainSet K c i.1)
  have hfg : ∀ z ∈ ⋃ i : BlockIndex K A, chainSet K c i.1, f (g z) = z :=
    fun z hz ↦ hg.bijOn.injOn.leftInvOn_invFunOn hz
  have hgf : ∀ w ∈ ⋃ i : BlockIndex K' A', chainSet K' c' i.1, g (f w) = w :=
    fun w hw ↦ hg.bijOn.surjOn.rightInvOn_invFunOn hw
  have hfimg : ∀ j : BlockIndex K' A', f '' chainSet K' c' j.1 = chainSet K c (e.symm j).1 := by
    intro j
    have h := (himg (e.symm j)).1
    simp only [e.apply_symm_apply] at h
    rw [← h, image_image]
    exact (image_congr fun z hz ↦ hfg z (mem_iUnion.2 ⟨_, hz⟩)).trans (image_id' _)
  have hmaps : MapsTo f (fullSet K' A') (fullSet K A) := by
    refine mapsTo_fullSet hK' hc' hc e.symm (fun j hj ↦ (hblock _).2 (by
      rwa [e.apply_symm_apply])) hfimg fun j s' s hj hj' hs' hs'A hs hsA ↦ ?_
    obtain ⟨h0, hl⟩ := hcentre (e.symm j) s s' hj' (by rwa [e.apply_symm_apply]) hs hsA hs' hs'A
    have hmem : ∀ z ∈ chainSet K c (blockFaces K s), z ∈ ⋃ i : BlockIndex K A, chainSet K c i.1 :=
      fun z hz ↦ mem_iUnion.2 ⟨e.symm j, hj'.symm ▸ hz⟩
    have hcs : c s ∈ chainSet K c (blockFaces K s) := mem_iUnion₂.2
      ⟨({s} : Finset (Finset E)),
        show IsFaceChain K {s} ∧ _ from ⟨⟨by simpa using hs, by simp⟩,
          by simpa using self_mem_blockFaces hs⟩, by simp⟩
    refine ⟨by rw [← h0, hfg _ (hmem _ hcs)], fun y hy t ht ↦ ?_⟩
    have hyJ : y ∈ chainSet K' c' (blockFaces K' s') := by
      obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion₂.2 ⟨C, show IsFaceChain K' C ∧ _ from ⟨hC.1, hC.2.trans sdiff_subset⟩, hyC⟩
    have hyf : f y ∈ chainSet K c (blockFaces K s) :=
      hj' ▸ (hfimg j).subset ⟨y, hj.symm ▸ hyJ, rfl⟩
    have hylow : f y ∈ chainSet K c (blockFaces K s \ {s}) := by
      rw [← lowerPart_block hs' hs'A j hj] at hy
      rw [← lowerPart_block hs hsA (e.symm j) hj']
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
      exact mem_biUnion (show e.symm k ∈ Iio (e.symm j) from e.symm.lt_iff_lt.2 hk)
        ((hfimg k).subset ⟨y, hyk, rfl⟩)
    have := hl (f y) hylow t ht
    rw [hgf y (mem_iUnion.2 ⟨j, hj.symm ▸ hyJ⟩)] at this
    rw [← this, hfg]
    refine hmem _ ?_
    have hcone := (isConeCell_block hK hc hs hsA (e.symm j) hj').1
    rw [lowerPart_block hs hsA (e.symm j) hj', hj'] at hcone
    rw [hcone]
    exact Or.inr (add_smul_mem_coneOver hylow ht)
  exact ⟨f w, hmaps hw, hgf w (fullSet_subset_blocks hc' hw)⟩

end Pair

end Canon.GluingSpines
