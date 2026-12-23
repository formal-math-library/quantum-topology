import Canon.AlgebraicTopology.RelativePath

/-!
# Relative cohomology classes of a disjoint union

Let `f : X → Y` be an embedding onto an open and closed subset of `Y`.  A singular simplex of `Y`
that meets the image of `f` comes from a singular simplex of `X`, so a cochain of `X` extends by
zero to a cochain of `Y`, compatibly with coboundaries.  For a disjoint union of two spaces the
sum of the extensions of two classes is the class with these restrictions to the two pieces.

## Main definitions

* `AlgebraicTopology.singularCochainExtend`: the extension by zero of cochains along `f`.
* `AlgebraicTopology.relativeCohomology.extend`: the extension by zero
  `H^n(X, S; A) → H^n(Y, T; A)` of relative classes, for `f⁻¹(T) ⊆ S`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section Simplices

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a singular simplex under a continuous map has the composed underlying map. -/
theorem toMap_toSSet_map (f : C(X, Y)) {n : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ) s =
      f (SingularSimplex.toMap τ s) :=
  rfl

/-- Pushing singular simplices forward along an injective continuous map is injective. -/
theorem toSSet_map_injective (f : C(X, Y)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)) := by
  intro τ τ' h
  refine SingularSimplex.ext_toMap fun s => hf ?_
  rw [← toMap_toSSet_map, ← toMap_toSSet_map, h]

/-- For an embedding `f` onto an open and closed subset, a singular simplex with a point in the
image of `f` is the image under `f` of a singular simplex. -/
theorem exists_toSSet_map_eq_of_mem_range (f : C(X, Y)) (hf : Topology.IsEmbedding f)
    (hcl : IsClopen (Set.range f)) {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    (h : ∃ s, SingularSimplex.toMap σ s ∈ Set.range f) :
    ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = σ := by
  obtain ⟨s₀, hs₀⟩ := h
  have hconn : IsPreconnected (Set.range (SingularSimplex.toMap σ)) :=
    isPreconnected_range (SingularSimplex.toMap σ).continuous
  have hsub : Set.range (SingularSimplex.toMap σ) ⊆ Set.range f :=
    hconn.subset_isClopen hcl ⟨_, ⟨s₀, rfl⟩, hs₀⟩
  have hex : ∀ s, ∃ x, f x = SingularSimplex.toMap σ s := fun s => hsub ⟨s, rfl⟩
  choose g hg using hex
  have hgc : Continuous g := by
    rw [hf.continuous_iff]
    exact (SingularSimplex.toMap σ).continuous.congr fun s => (hg s).symm
  refine ⟨SingularSimplex.ofMap ⟨g, hgc⟩, SingularSimplex.ext_toMap fun s => ?_⟩
  rw [toMap_toSSet_map, SingularSimplex.toMap_ofMap]
  exact hg s

/-- The points of a face of a singular simplex are points of the simplex. -/
theorem toMap_δ_mem_range {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n + 1⦌)
    (i : Fin (n + 2)) (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of Y)).δ i σ) s ∈
      Set.range (SingularSimplex.toMap σ) := by
  have h : (TopCat.toSSet.obj (TopCat.of Y)).δ i σ = SingularSimplex.ofMap
      ((SingularSimplex.toMap σ).comp
        ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) := by
    conv_lhs => rw [← SingularSimplex.ofMap_toMap σ]
    exact SingularSimplex.δ_ofMap _ _
  rw [h, SingularSimplex.toMap_ofMap]
  exact ⟨_, rfl⟩

end Simplices

section Extend

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

open Classical in
/-- The extension by zero of singular cochains along a continuous map `f : X → Y`: the cochain
of `Y` which takes on the image under `f` of a singular simplex `τ` of `X` the value of the
given cochain on `τ`, and the value `0` on the singular simplices of `Y` that do not come from
`X`.  It is used for embeddings onto open and closed subsets. -/
noncomputable def singularCochainExtend (n : ℕ) (f : C(X, Y)) :
    singularCochain X A n →ₗ[R] singularCochain Y A n where
  toFun φ σ :=
    if h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = σ then φ h.choose else 0
  map_add' φ ψ := by
    funext σ
    by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = σ <;> simp [h]
  map_smul' r φ := by
    funext σ
    by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = σ <;> simp [h]

variable {R A}

/-- The extension by zero along an injective map takes on the image of a simplex `τ` the value
of the cochain on `τ`. -/
theorem singularCochainExtend_apply_map (n : ℕ) (f : C(X, Y)) (hf : Function.Injective f)
    (φ : singularCochain X A n) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularCochainExtend R A n f φ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ) =
      φ τ := by
  have h : ∃ τ', (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ' =
      (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ := ⟨τ, rfl⟩
  have key : singularCochainExtend R A n f φ
      ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ) = φ h.choose := dif_pos h
  rw [key, toSSet_map_injective f hf n h.choose_spec]

/-- The extension by zero vanishes on the simplices that do not come from `X`. -/
theorem singularCochainExtend_apply_of_not_exists (n : ℕ) (f : C(X, Y))
    (φ : singularCochain X A n) (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    (h : ¬ ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = σ) :
    singularCochainExtend R A n f φ σ = 0 :=
  dif_neg h

/-- Restricting the extension by zero gives back the cochain. -/
theorem singularCochainMap_singularCochainExtend (n : ℕ) (f : C(X, Y))
    (hf : Function.Injective f) (φ : singularCochain X A n) :
    singularCochainMap R A n f (singularCochainExtend R A n f φ) = φ := by
  funext τ
  rw [singularCochainMap_apply, singularCochainExtend_apply_map n f hf]

/-- For an embedding onto an open and closed subset, the extension by zero commutes with the
coboundary. -/
theorem singularCochainExtend_singularCoboundary (n : ℕ) (f : C(X, Y))
    (hf : Topology.IsEmbedding f) (hcl : IsClopen (Set.range f)) (φ : singularCochain X A n) :
    singularCochainExtend R A (n + 1) f (singularCoboundary R X A n φ) =
      singularCoboundary R Y A n (singularCochainExtend R A n f φ) := by
  funext σ
  by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n + 1⦌) τ = σ
  · obtain ⟨τ, rfl⟩ := h
    rw [singularCochainExtend_apply_map (n + 1) f hf.injective]
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← SSet.δ_naturality_apply, singularCochainExtend_apply_map n f hf.injective]
  · rw [singularCochainExtend_apply_of_not_exists (n + 1) f _ σ h]
    simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [singularCochainExtend_apply_of_not_exists n f φ, smul_zero]
    rintro ⟨τ, hτ⟩
    refine h (exists_toSSet_map_eq_of_mem_range f hf hcl σ ?_)
    obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
    obtain ⟨s, hs⟩ := toMap_δ_mem_range σ i s₀
    exact ⟨s, hs ▸ hτ ▸ ⟨_, (toMap_toSSet_map f τ s₀).symm⟩⟩

/-- The extension by zero of a relative cochain of `(X, S)` is a relative cochain of `(Y, T)`
when `f⁻¹(T) ⊆ S`. -/
theorem singularCochainExtend_mem_relativeCochains {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : Function.Injective f) (hST : f ⁻¹' T ⊆ S) {φ : singularCochain X A n}
    (hφ : φ ∈ relativeCochains R X A S n) :
    singularCochainExtend R A n f φ ∈ relativeCochains R Y A T n := by
  rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff] at hφ ⊢
  intro σ hσ
  by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = σ
  · obtain ⟨τ, rfl⟩ := h
    rw [singularCochainExtend_apply_map n f hf]
    exact hφ τ fun s => hST (hσ s)
  · exact singularCochainExtend_apply_of_not_exists n f φ σ h

end Extend

section Classes

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The extension by zero of relative cocycles along an embedding onto an open and closed
subset. -/
noncomputable def relativeCocycleExtend {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : Topology.IsEmbedding f) (hcl : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S) :
    relativeCocycles R X A S n →ₗ[R] relativeCocycles R Y A T n :=
  (singularCochainExtend R A n f).restrict fun φ hφ =>
    ⟨singularCochainExtend_mem_relativeCochains n f hf.injective hST hφ.1,
      show singularCoboundary R Y A n (singularCochainExtend R A n f φ) = 0 by
        rw [← singularCochainExtend_singularCoboundary n f hf hcl,
          show singularCoboundary R X A n φ = 0 from hφ.2, map_zero]⟩

/-- The extension by zero `H^n(X, S; A) → H^n(Y, T; A)` of relative cohomology classes along an
embedding `f : X → Y` onto an open and closed subset of `Y`, for `f⁻¹(T) ⊆ S`: the class of a
relative cocycle `φ` goes to the class of the cocycle which is `φ` on the singular simplices of
`X` and `0` on the singular simplices of the rest of `Y`. -/
noncomputable def relativeCohomology.extend {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : Topology.IsEmbedding f) (hcl : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S) :
    relativeCohomology R X A S n →ₗ[R] relativeCohomology R Y A T n :=
  Submodule.mapQ _ _ (relativeCocycleExtend R A n f hf hcl hST) <| by
    rintro ⟨φ, hφ⟩ hb
    change singularCochainExtend R A n f φ ∈ relativeCoboundaries R Y A T n
    change φ ∈ relativeCoboundaries R X A S n at hb
    cases n with
    | zero =>
      have h0 : φ = 0 := hb
      subst h0
      rw [map_zero]
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨ψ, hψ, rfl⟩ := hb
      exact ⟨singularCochainExtend R A m f ψ,
        singularCochainExtend_mem_relativeCochains m f hf.injective hST hψ,
        (singularCochainExtend_singularCoboundary m f hf hcl ψ).symm⟩

variable {R A}

/-- The value of the extension by zero of a class on the image of a loop of `X` is the value of
the class on the loop. -/
theorem relativeCohomology.evalLoop_extend {S : Set X} {T : Set Y} (f : C(X, Y))
    (hf : Topology.IsEmbedding f) (hcl : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S) {x : X}
    (γ : Path x x) (c : relativeCohomology R X A S 1) :
    relativeCohomology.evalLoop R A T (γ.map f.continuous)
        (relativeCohomology.extend R A 1 f hf hcl hST c) =
      relativeCohomology.evalLoop R A S γ c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change singularCochainExtend R A 1 f (φ : singularCochain X A 1)
    (SingularSimplex.ofPath (γ.map f.continuous)) = (φ : singularCochain X A 1)
      (SingularSimplex.ofPath γ)
  rw [← SingularSimplex.toSSet_map_ofPath, singularCochainExtend_apply_map 1 f hf.injective]

/-- The extension by zero of a class takes the value `0` on a loop outside the image of `f`. -/
theorem relativeCohomology.evalLoop_extend_of_notMem {S : Set X} {T : Set Y} (f : C(X, Y))
    (hf : Topology.IsEmbedding f) (hcl : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S) {y : Y}
    (hy : y ∉ Set.range f) (γ : Path y y) (c : relativeCohomology R X A S 1) :
    relativeCohomology.evalLoop R A T γ (relativeCohomology.extend R A 1 f hf hcl hST c) = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine singularCochainExtend_apply_of_not_exists (R := R) 1 f _ _ ?_
  rintro ⟨τ, hτ⟩
  have h1 := toMap_toSSet_map f τ (stdSimplex.vertex (S := ℝ) 0)
  rw [hτ, SingularSimplex.toMap_ofPath] at h1
  refine hy ⟨_, h1.symm.trans ?_⟩
  have h0 : (⟨(stdSimplex.vertex (S := ℝ) (0 : Fin 2)) 1, SingularSimplex.coord_one_mem _⟩ :
      unitInterval) = 0 := Subtype.ext (by simp [stdSimplex.vertex])
  rw [h0, γ.source]

end Classes

end AlgebraicTopology
