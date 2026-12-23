/-
Functoriality of the extension by zero of relative singular cohomology classes.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.AlgebraicTopology.RelativeMap

/-!
# Functoriality of the extension by zero of relative cohomology classes

The extension by zero `AlgebraicTopology.relativeCohomology.extend` of relative singular
cohomology classes along embeddings onto open and closed subsets is compatible with composition
and with pull-backs along injective maps.

## Main results

* `AlgebraicTopology.relativeCohomology.extend_extend`: the extension along a composite is the
  composite of the extensions.
* `AlgebraicTopology.relativeCohomology.map_extend`: the pull-back along an injective map `g` of
  the extension along `g ∘ f` is the extension along `f`.
* `AlgebraicTopology.relativeCohomology.map_eq_extend_of_comp_eq_id`: the pull-back along an
  injective map with a right inverse `f` is the extension along `f`.
* `AlgebraicTopology.isClopen_range_comp`: the range of a composite of embeddings with open and
  closed ranges is open and closed.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Type v} [AddCommGroup A] [Module R A]

/-- The image of a singular simplex under a composite is the image of its image. -/
theorem toSSet_map_comp_apply (g : C(Y, Z)) (f : C(X, Y)) {n : ℕ}
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.map (TopCat.ofHom (g.comp f))).app (op ⦋n⦌) τ =
      (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋n⦌)
        ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ) :=
  SingularSimplex.ext_toMap fun s => by
    rw [toMap_toSSet_map, toMap_toSSet_map, toMap_toSSet_map, ContinuousMap.comp_apply]

/-- The extension by zero of cochains along a composite of injective maps is the composite of
the extensions. -/
theorem singularCochainExtend_singularCochainExtend (n : ℕ) (f : C(X, Y)) (g : C(Y, Z))
    (hf : Function.Injective f) (hg : Function.Injective g) (φ : singularCochain X A n) :
    singularCochainExtend R A n g (singularCochainExtend R A n f φ) =
      singularCochainExtend R A n (g.comp f) φ := by
  have hgf : Function.Injective (g.comp f) := hg.comp hf
  funext σ
  by_cases h : ∃ ρ, (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋n⦌) ρ = σ
  · obtain ⟨ρ, rfl⟩ := h
    rw [singularCochainExtend_apply_map n g hg]
    by_cases h' : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = ρ
    · obtain ⟨τ, rfl⟩ := h'
      rw [singularCochainExtend_apply_map n f hf, ← toSSet_map_comp_apply,
        singularCochainExtend_apply_map n (g.comp f) hgf]
    · rw [singularCochainExtend_apply_of_not_exists n f φ ρ h',
        singularCochainExtend_apply_of_not_exists n (g.comp f) φ]
      rintro ⟨τ, hτ⟩
      rw [toSSet_map_comp_apply] at hτ
      exact h' ⟨τ, toSSet_map_injective g hg n hτ⟩
  · rw [singularCochainExtend_apply_of_not_exists n g _ σ h,
      singularCochainExtend_apply_of_not_exists n (g.comp f) φ]
    rintro ⟨τ, hτ⟩
    rw [toSSet_map_comp_apply] at hτ
    exact h ⟨_, hτ⟩

/-- The pull-back along an injective map `g` of the extension by zero of a cochain along `g ∘ f`
is its extension by zero along `f`. -/
theorem singularCochainMap_singularCochainExtend_comp (n : ℕ) (f : C(X, Y)) (g : C(Y, Z))
    (hf : Function.Injective f) (hg : Function.Injective g) (φ : singularCochain X A n) :
    singularCochainMap R A n g (singularCochainExtend R A n (g.comp f) φ) =
      singularCochainExtend R A n f φ := by
  have hgf : Function.Injective (g.comp f) := hg.comp hf
  funext σ
  rw [singularCochainMap_apply]
  by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = σ
  · obtain ⟨τ, rfl⟩ := h
    rw [← toSSet_map_comp_apply, singularCochainExtend_apply_map n (g.comp f) hgf,
      singularCochainExtend_apply_map n f hf]
  · rw [singularCochainExtend_apply_of_not_exists n f φ σ h,
      singularCochainExtend_apply_of_not_exists n (g.comp f) φ]
    rintro ⟨τ, hτ⟩
    rw [toSSet_map_comp_apply] at hτ
    exact h ⟨τ, toSSet_map_injective g hg n hτ⟩

/-- The extension by zero of the class of a relative cocycle is the class of its extension. -/
theorem relativeCohomology.extend_mk {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : Topology.IsEmbedding f) (hcl : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S)
    (φ : relativeCocycles R X A S n) :
    relativeCohomology.extend R A n f hf hcl hST (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk (relativeCocycleExtend R A n f hf hcl hST φ) :=
  rfl

/-- The extension by zero of relative classes along a composite is the composite of the
extensions. -/
theorem relativeCohomology.extend_extend {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ)
    (f : C(X, Y)) (g : C(Y, Z)) (hf : Topology.IsEmbedding f) (hclf : IsClopen (Set.range f))
    (hST : f ⁻¹' T ⊆ S) (hg : Topology.IsEmbedding g) (hclg : IsClopen (Set.range g))
    (hTU : g ⁻¹' U ⊆ T) (hgf : Topology.IsEmbedding (g.comp f))
    (hclgf : IsClopen (Set.range (g.comp f))) (hSU : g.comp f ⁻¹' U ⊆ S)
    (c : relativeCohomology R X A S n) :
    relativeCohomology.extend R A n g hg hclg hTU
        (relativeCohomology.extend R A n f hf hclf hST c) =
      relativeCohomology.extend R A n (g.comp f) hgf hclgf hSU c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.extend_mk (R := R), relativeCohomology.extend_mk (R := R),
    relativeCohomology.extend_mk (R := R)]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact singularCochainExtend_singularCochainExtend (R := R) n f g hf.injective hg.injective
    (φ : singularCochain X A n)

/-- The pull-back along an injective map `g` of the extension by zero of a relative class along
`g ∘ f` is its extension by zero along `f`. -/
theorem relativeCohomology.map_extend {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ)
    (f : C(X, Y)) (g : C(Y, Z)) (hf : Topology.IsEmbedding f) (hclf : IsClopen (Set.range f))
    (hST : f ⁻¹' T ⊆ S) (hg : Function.Injective g) (hgTU : Set.MapsTo g T U)
    (hgf : Topology.IsEmbedding (g.comp f)) (hclgf : IsClopen (Set.range (g.comp f)))
    (hSU : g.comp f ⁻¹' U ⊆ S) (c : relativeCohomology R X A S n) :
    relativeCohomology.map R A n g hgTU
        (relativeCohomology.extend R A n (g.comp f) hgf hclgf hSU c) =
      relativeCohomology.extend R A n f hf hclf hST c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.extend_mk (R := R), relativeCohomology.extend_mk (R := R),
    relativeCohomology.map_mk R A]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact singularCochainMap_singularCochainExtend_comp (R := R) n f g hf.injective hg
    (φ : singularCochain X A n)

/-- The extension by zero of cochains along the identity is the identity. -/
theorem singularCochainExtend_id (n : ℕ) (φ : singularCochain X A n) :
    singularCochainExtend R A n (ContinuousMap.id X) φ = φ := by
  funext σ
  have h : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id X))).app (op ⦋n⦌) σ = σ :=
    SingularSimplex.ext_toMap fun s => by
      rw [toMap_toSSet_map]
      rfl
  conv_lhs => rw [← h]
  exact singularCochainExtend_apply_map n _ Function.injective_id φ σ

/-- The extension by zero of relative classes along a map which is the identity is the
identity. -/
theorem relativeCohomology.extend_of_eq_id {S : Set X} (n : ℕ) (h : C(X, X))
    (hh : h = ContinuousMap.id X) (hh' : Topology.IsEmbedding h) (hcl : IsClopen (Set.range h))
    (hSS : h ⁻¹' S ⊆ S) (c : relativeCohomology R X A S n) :
    relativeCohomology.extend R A n h hh' hcl hSS c = c := by
  subst hh
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.extend_mk (R := R)]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact singularCochainExtend_id (R := R) n (φ : singularCochain X A n)

/-- The pull-back of a relative class along an injective map `g` with a right inverse `f` is
its extension by zero along `f`. -/
theorem relativeCohomology.map_eq_extend_of_comp_eq_id {S : Set X} {T : Set Y} (n : ℕ)
    (f : C(X, Y)) (g : C(Y, X)) (hgf : g.comp f = ContinuousMap.id X)
    (hf : Topology.IsEmbedding f) (hclf : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S)
    (hg : Function.Injective g) (hgTS : Set.MapsTo g T S) (c : relativeCohomology R X A S n) :
    relativeCohomology.map R A n g hgTS c = relativeCohomology.extend R A n f hf hclf hST c := by
  have hemb : Topology.IsEmbedding (g.comp f) := by
    rw [hgf]
    exact Topology.IsEmbedding.id
  have hcl : IsClopen (Set.range (g.comp f)) := by
    rw [hgf, ContinuousMap.coe_id, Set.range_id]
    exact isClopen_univ
  have hSS : g.comp f ⁻¹' S ⊆ S := by
    rw [hgf]
    exact fun _ hx => hx
  rw [← relativeCohomology.map_extend n f g hf hclf hST hg hgTS hemb hcl hSS c,
    relativeCohomology.extend_of_eq_id n (g.comp f) hgf hemb hcl hSS c]

/-- The range of a composite of two embeddings with open and closed ranges is open and
closed. -/
theorem isClopen_range_comp {f : C(X, Y)} {g : C(Y, Z)} (hg : Topology.IsEmbedding g)
    (hclg : IsClopen (Set.range g)) (hclf : IsClopen (Set.range f)) :
    IsClopen (Set.range (g.comp f)) := by
  rw [ContinuousMap.coe_comp, Set.range_comp]
  exact ⟨(Topology.IsClosedEmbedding.mk hg hclg.1).isClosedMap _ hclf.1,
    (Topology.IsOpenEmbedding.mk hg hclg.2).isOpenMap _ hclf.2⟩

/-- The composite of two extensions by zero of relative classes is the extension along the
composite, with its conditions spelled out. -/
theorem relativeCohomology.extend_extend_comp {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ)
    (f : C(X, Y)) (g : C(Y, Z)) (hf : Topology.IsEmbedding f) (hclf : IsClopen (Set.range f))
    (hST : f ⁻¹' T ⊆ S) (hg : Topology.IsEmbedding g) (hclg : IsClopen (Set.range g))
    (hTU : g ⁻¹' U ⊆ T) (c : relativeCohomology R X A S n) :
    relativeCohomology.extend R A n g hg hclg hTU
        (relativeCohomology.extend R A n f hf hclf hST c) =
      relativeCohomology.extend R A n (g.comp f) (hg.comp hf) (isClopen_range_comp hg hclg hclf)
        (fun _ hx => hST (hTU hx)) c :=
  relativeCohomology.extend_extend n f g hf hclf hST hg hclg hTU _ _ _ c

/-- The pull-back along an injective map `g` of the extension by zero of a relative class along
a map `h` which factors as `g ∘ f` is its extension by zero along `f`. -/
theorem relativeCohomology.map_extend_of_eq_comp {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ)
    (f : C(X, Y)) (g : C(Y, Z)) (h : C(X, Z)) (hh : h = g.comp f) (hf : Topology.IsEmbedding f)
    (hclf : IsClopen (Set.range f)) (hST : f ⁻¹' T ⊆ S) (hg : Function.Injective g)
    (hgTU : Set.MapsTo g T U) (hh' : Topology.IsEmbedding h) (hclh : IsClopen (Set.range h))
    (hSU : h ⁻¹' U ⊆ S) (c : relativeCohomology R X A S n) :
    relativeCohomology.map R A n g hgTU (relativeCohomology.extend R A n h hh' hclh hSU c) =
      relativeCohomology.extend R A n f hf hclf hST c := by
  subst hh
  exact relativeCohomology.map_extend n f g hf hclf hST hg hgTU hh' hclh hSU c

end AlgebraicTopology
