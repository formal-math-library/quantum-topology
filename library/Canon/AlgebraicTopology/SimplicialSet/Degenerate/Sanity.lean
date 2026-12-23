import Canon.AlgebraicTopology.DeltaComplex.Cohomology.Sanity
import Canon.AlgebraicTopology.SimplicialSet.Degenerate

universe u

open CategoryTheory Limits Opposite Simplicial

/-- Every `0`-simplex of a simplicial set is nondegenerate, since there is no noninjective
map out of `⦋0⦌`.
Catalogue: ht-def-degenerate-simplex. -/
theorem SSet.zero_simplex_notMem_degenerate (X : SSet.{u}) (x : X _⦋0⦌) :
    x ∉ X.degenerate 0 := by
  simp

namespace Topology.SDeltaComplexStructure

/-- Every subset of a subsingleton space is open. -/
theorem isOpen_of_subsingleton {Y : Type*} [TopologicalSpace Y] [Subsingleton Y] (A : Set Y) :
    IsOpen A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact isOpen_empty
  · have hA : A = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim a x ▸ ha
    rw [hA]
    exact isOpen_univ

/-- The standard sΔ-complex structure on the point `Δ⁰`: one `0`-simplex, whose characteristic
map is the identity (the constant map), and no simplices of positive dimension. -/
noncomputable def stdSimplexZero : SDeltaComplexStructure (stdSimplex ℝ (Fin 1)) where
  simplex
    | 0 => PUnit
    | _ + 1 => PEmpty
  charMap _ _ := ContinuousMap.const _ default
  injOn_charMap n α := by
    rcases n with _ | n
    · exact fun a _ b _ _ ↦ Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) a b
    · exact (α : PEmpty).elim
  existsUnique_mem _ := by
    refine ⟨⟨0, PUnit.unit⟩, ⟨(default : stdSimplex ℝ (Fin 1)), fun i ↦ ?_,
      Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _⟩, ?_⟩
    · have hone : ∀ (t : stdSimplex ℝ (Fin 1)) (i : Fin 1), t i = 1 := fun t i ↦ by
        have ht := (Set.ext_iff.mp (stdSimplex_unique (𝕜 := ℝ) (ι := Fin 1)) t.1).mp t.2
        exact congrFun (Set.mem_singleton_iff.mp ht) i
      exact lt_of_lt_of_eq one_pos (hone _ i).symm
    · rintro ⟨n, α⟩ -
      rcases n with _ | n
      · rfl
      · exact (α : PEmpty).elim
  face_eq _ α := (α : PEmpty).elim
  isOpen_iff A := iff_of_true (isOpen_of_subsingleton A)
    fun _ _ ↦ (ContinuousMap.continuous _).isOpen_preimage A (isOpen_of_subsingleton A)

/-- Test (`n = 0`): `Δ(Δ⁰)`, for the standard structure on `Δ⁰`, is isomorphic to the standard
simplicial `0`-simplex `Δ[0]`: in each degree `k` it has exactly one simplex, the constant map,
which is simplicial because every face of `Δᵏ` collapses onto the vertex.
Catalogue: ht-con-simplicial-set-x-of-an-s-complex. -/
theorem simplicialSet_stdSimplexZero_iso :
    Nonempty ((stdSimplexZero.simplicialSet : SSet.{0}) ≅ Δ[0]) := by
  have hsub : ∀ n, Subsingleton ((stdSimplexZero.simplicialSet : SSet.{0}).obj n) := fun n ↦
    ⟨fun x y ↦ Subtype.ext ((TopCat.toSSetObjEquiv _ n).injective
      (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))⟩
  have hmem : ∀ n, ((TopCat.of (stdSimplex ℝ (Fin 1))).toSSetObjEquiv n).symm
      (ContinuousMap.const _ default) ∈ stdSimplexZero.simplicialSet.obj n := by
    intro n j ι hι
    exact ⟨0, PUnit.unit, fun _ ↦ 0, monotone_const,
      fun _ ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩,
      fun _ ↦ Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _⟩
  have hT : IsTerminal (stdSimplexZero.simplicialSet : SSet.{0}) :=
    IsTerminal.ofUniqueHom
      (fun Y ↦
        { app := fun n ↦ TypeCat.ofHom fun _ ↦ ⟨_, hmem n⟩
          naturality := fun _ _ _ ↦ by
            ext
            exact (hsub _).elim _ _ })
      (fun _ _ ↦ by
        ext n
        exact (hsub n).elim _ _)
  exact ⟨hT.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀⟩

/-- Test, hypothesis form: for an sΔ-complex structure `K` on `Δⁿ` whose `m`-simplices are the
strictly monotone maps `ι : Fin (m + 1) → Fin (n + 1)`, with characteristic maps the faces
`stdSimplex.map ι`, `Δ(Δⁿ)` is isomorphic to the standard simplicial `n`-simplex `Δ[n]`: the
`k`-simplices of `Δ(Δⁿ)` are exactly the maps `stdSimplex.map g` for `g : ⦋k⦌ ⟶ ⦋n⦌`, and `g` is
recovered from the images of the vertices.
Catalogue: ht-con-simplicial-set-x-of-an-s-complex. -/
theorem simplicialSet_iso_stdSimplex_of_faces (n : ℕ)
    (K : SDeltaComplexStructure (stdSimplex ℝ (Fin (n + 1))))
    (e : ∀ m, K.simplex m ≃ {ι : Fin (m + 1) → Fin (n + 1) // StrictMono ι})
    (he : ∀ m α t, K.charMap m α t = stdSimplex.map (e m α).1 t) :
    Nonempty ((K.simplicialSet : SSet.{0}) ≅ Δ[n]) := by
  let Y := TopCat.of (stdSimplex ℝ (Fin (n + 1)))
  have hmem : (Y.toSSetObjEquiv (op ⦋n⦌)).symm (ContinuousMap.id _) ∈
      K.simplicialSet.obj (op ⦋n⦌) := by
    intro j ι hι
    refine ⟨j, (e j).symm ⟨ι, hι⟩, id, monotone_id, Function.surjective_id, fun t ↦ ?_⟩
    rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply, stdSimplex.map_id_apply]
    rfl
  let φ : Δ[n] ⟶ (K.simplicialSet : SSet.{0}) := SSet.yonedaEquiv.symm ⟨_, hmem⟩
  have hφ : ∀ (k : SimplexCategoryᵒᵖ) (f : k.unop ⟶ ⦋n⦌)
      (t : stdSimplex ℝ (Fin (k.unop.len + 1))),
      Y.toSSetObjEquiv k (φ.app k (SSet.stdSimplex.objEquiv.symm f)).1 t =
        stdSimplex.map f t := fun _ _ _ ↦ rfl
  have hbij : ∀ k, Function.Bijective (φ.app k) := by
    intro k
    refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
      obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
      congr 1
      ext i : 3
      have h := congrArg (fun x ↦ Y.toSSetObjEquiv k x.1 (stdSimplex.vertex i)) hxy
      simp only [hφ, stdSimplex.map_vertex] at h
      exact stdSimplex.vertex_injective (S := ℝ) h
    · obtain ⟨σ, hσ⟩ := x
      obtain ⟨m, β, q, hq, -, h⟩ := hσ k.unop.len id strictMono_id
      refine ⟨SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨(e m β).1 ∘ q, (e m β).2.monotone.comp hq⟩), ?_⟩
      refine Subtype.ext ((Y.toSSetObjEquiv k).injective (ContinuousMap.ext fun t ↦ ?_))
      rw [hφ, ← stdSimplex.map_id_apply t, h, he, stdSimplex.map_comp_apply,
        stdSimplex.map_comp_apply]
      rfl
  have : IsIso φ := by
    have := fun k ↦ (isIso_iff_bijective (φ.app k)).mpr (hbij k)
    exact NatIso.isIso_of_isIso_app _
  exact ⟨(asIso φ).symm⟩

/-- Test (`n = 2`): for the standard Δ-complex structure `Triangle.triangle` on `Δ²` (simplices
the faces of `Δ²`, characteristic maps the faces themselves), `Δ(Δ²)` is isomorphic to `Δ[2]`.
Catalogue: ht-con-simplicial-set-x-of-an-s-complex. -/
theorem simplicialSet_triangle_iso :
    Nonempty ((DeltaComplexStructure.Triangle.triangle.toSDeltaComplexStructure.simplicialSet :
      SSet.{0}) ≅ Δ[2]) :=
  simplicialSet_iso_stdSimplex_of_faces 2 _ (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl)

/-- Characterisation (easiest instance): every `0`-simplex of `Δ(X)` is the characteristic map of a
`0`-simplex of `X`, i.e. a vertex; an arbitrary singular `0`-simplex (a point of `X`) is not.
Catalogue: ht-con-simplicial-set-x-of-an-s-complex. -/
theorem exists_charMap_of_zero_simplex {X : Type u} [TopologicalSpace X]
    (K : SDeltaComplexStructure X) (σ : (K.simplicialSet : SSet.{u}) _⦋0⦌) :
    ∃ β : K.simplex 0, (TopCat.of X).toSSetObjEquiv _ σ.1 = K.charMap 0 β := by
  obtain ⟨n, β, q, -, hq, h⟩ := σ.2 0 id strictMono_id
  obtain rfl : n = 0 := by
    have := Fintype.card_le_of_surjective q hq
    simp only [Fintype.card_fin] at this
    omega
  refine ⟨β, ContinuousMap.ext fun t ↦ ?_⟩
  have ht := h t
  rw [stdSimplex.map_id_apply] at ht
  rw [ht]
  exact congrArg _ (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)

/-- Characterisation (easiest instance): the characteristic map `σ_α : Δ¹ → X` of a `1`-simplex
`α` of `X` is a `1`-simplex of `Δ(X)`; its two vertices are collapsed onto `0`-simplices by the
face axiom of the sΔ-complex.
Catalogue: ht-con-simplicial-set-x-of-an-s-complex. -/
theorem charMap_one_mem_simplicialSet {X : Type u} [TopologicalSpace X]
    (K : SDeltaComplexStructure X) (α : K.simplex 1) :
    ((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm (K.charMap 1 α) ∈
      K.simplicialSet.obj (op ⦋1⦌) := by
  intro j ι hι
  simp only [Equiv.apply_symm_apply]
  have hj : j ≤ 1 := by
    have := Fintype.card_le_of_injective ι hι.injective
    simp only [Fintype.card_fin] at this
    omega
  have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  interval_cases j
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 2, ι = Fin.succAbove i := by
      rcases hfin (ι 0) with h | h
      · refine ⟨1, funext fun x ↦ ?_⟩
        rw [show x = 0 from Subsingleton.elim (α := Fin 1) _ _, h]
        decide
      · refine ⟨0, funext fun x ↦ ?_⟩
        rw [show x = 0 from Subsingleton.elim (α := Fin 1) _ _, h]
        decide
    exact K.face_eq 0 α i
  · have hlt : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
    obtain ⟨h0, h1⟩ := hlt (ι 0) (ι 1) (hι (by decide))
    have hid : ι = id := funext fun x ↦ by rcases hfin x with rfl | rfl <;> assumption
    subst hid
    exact ⟨1, α, id, monotone_id, Function.surjective_id, fun _ ↦ rfl⟩

/-- The edge `σ_α ∘ rev : Δ¹ → X` of a `1`-simplex `α`, traversed backwards, as a singular
`1`-simplex of `S(X)`. -/
noncomputable def revEdge {X : Type u} [TopologicalSpace X] (K : SDeltaComplexStructure X)
    (α : K.simplex 1) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  ((TopCat.of X).toSSetObjEquiv _).symm
    ((K.charMap 1 α).comp ⟨stdSimplex.map Fin.rev, stdSimplex.continuous_map _⟩)

/-- The interior point `(1/3, 2/3)` of `Δ¹`, not fixed by the reversal. -/
noncomputable def stdSimplexOneThird : stdSimplex ℝ (Fin 2) :=
  ⟨![1 / 3, 2 / 3], fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

theorem map_rev_stdSimplexOneThird_apply (i : Fin 2) :
    stdSimplex.map Fin.rev stdSimplexOneThird i = stdSimplexOneThird (Fin.rev i) := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_two, stdSimplexOneThird]

theorem stdSimplexOneThird_zero : stdSimplexOneThird 0 = 1 / 3 := rfl

theorem stdSimplexOneThird_one : stdSimplexOneThird 1 = 2 / 3 := rfl

theorem stdSimplexOneThird_pos : ∀ i, 0 < stdSimplexOneThird i := by
  rw [Fin.forall_fin_two, stdSimplexOneThird_zero, stdSimplexOneThird_one]
  norm_num

theorem map_rev_stdSimplexOneThird_pos : ∀ i, 0 < stdSimplex.map Fin.rev stdSimplexOneThird i := by
  intro i
  rw [map_rev_stdSimplexOneThird_apply]
  exact stdSimplexOneThird_pos _

/-- Characterisation (exclusion in degree `1`): for a `1`-simplex `α` of `X`, the edge
`σ_α ∘ rev : Δ¹ → X` traversed backwards is not a `1`-simplex of `Δ(X)`, although it sends
vertices to vertices: it is not `σ_β ∘ q` for any simplex `β` and monotone surjection `q`.
Catalogue: ht-con-simplicial-set-x-of-an-s-complex. -/
theorem revEdge_notMem {X : Type u} [TopologicalSpace X] (K : SDeltaComplexStructure X)
    (α : K.simplex 1) : revEdge K α ∉ K.simplicialSet.obj (op ⦋1⦌) := by
  intro h
  obtain ⟨m, β, q, hq, hqs, hf⟩ := h 1 id strictMono_id
  simp only [revEdge, Equiv.apply_symm_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    stdSimplex.map_id_apply] at hf
  have hrr : stdSimplex.map Fin.rev (stdSimplex.map Fin.rev stdSimplexOneThird) =
      stdSimplexOneThird := by
    rw [stdSimplex.map_comp_apply]
    have : (Fin.rev ∘ Fin.rev : Fin 2 → Fin 2) = id := funext Fin.rev_rev
    rw [this, stdSimplex.map_id_apply]
  have hm : m ≤ 1 := by
    have := Fintype.card_le_of_surjective q hqs
    simp only [Fintype.card_fin] at this
    omega
  have key : K.charMap 1 α (stdSimplex.map Fin.rev stdSimplexOneThird) =
      K.charMap 1 α stdSimplexOneThird := by
    interval_cases m
    · have h2 := hf (stdSimplex.map Fin.rev stdSimplexOneThird)
      rw [hrr] at h2
      rw [hf stdSimplexOneThird, h2]
      exact congrArg _ (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)
    · have hq0 : q 0 = 0 := by
        obtain ⟨x, hx⟩ := hqs 0
        exact le_antisymm ((hq (Fin.zero_le x)).trans hx.le) (Fin.zero_le _)
      have hq1 : q 1 = 1 := by
        obtain ⟨x, hx⟩ := hqs 1
        exact le_antisymm (Fin.le_last _) (hx.ge.trans (hq (Fin.le_last x)))
      have hqid : q = id := funext fun x ↦ by fin_cases x <;> simp [hq0, hq1]
      subst hqid
      simp only [stdSimplex.map_id_apply] at hf
      have hβ : (⟨1, β⟩ : Σ n, K.simplex n) = ⟨1, α⟩ := by
        obtain ⟨p, -, hp⟩ := K.existsUnique_mem (K.charMap 1 β stdSimplexOneThird)
        exact (hp ⟨1, β⟩ ⟨stdSimplexOneThird, stdSimplexOneThird_pos, rfl⟩).trans
          (hp ⟨1, α⟩ ⟨_, map_rev_stdSimplexOneThird_pos, hf stdSimplexOneThird⟩).symm
      obtain rfl : β = α := eq_of_heq (Sigma.mk.inj_iff.mp hβ).2
      exact hf stdSimplexOneThird
  have := congrArg (fun s : stdSimplex ℝ (Fin 2) ↦ s 0)
    (K.injOn_charMap 1 α map_rev_stdSimplexOneThird_pos stdSimplexOneThird_pos key)
  simp only [map_rev_stdSimplexOneThird_apply] at this
  have h10 : stdSimplexOneThird 1 = stdSimplexOneThird 0 := this
  rw [stdSimplexOneThird_zero, stdSimplexOneThird_one] at h10
  norm_num at h10

end Topology.SDeltaComplexStructure
