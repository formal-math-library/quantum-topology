/-
Homogeneous chain maps of formal complexes over `Cob³/l(∅)` shift the degrees on the homology
over a commutative ring.
-/
import Canon.Lemmas.BarNatan.KhovanovTQFTOver

/-!
# Homogeneous chain maps and the degrees on homology over a ring

Khovanov's topological field theory over a commutative ring `R` takes a homogeneous morphism of
degree `d` of `Cob³/l(∅)` to a homomorphism that raises the degrees by `d`.  So a chain map of
formal complexes all of whose matrix entries are homogeneous of degree `d` takes homogeneous
chains of degree `q` to homogeneous chains of degree `q + d`, and the same holds for the classes
of the homogeneous cycles in the homology.

## Main results

* `BarNatan.π_lift_map_over`: the components of the image of a chain under a morphism of formal
  direct sums.
* `BarNatan.π_lift_map_mem_part_over`: a morphism of formal direct sums with homogeneous entries
  of degree `d` takes a chain with components of degree `q` to one with components of degree
  `q + d`.
* `BarNatan.map_mem_homogeneousChainsOver`: the statement for the chain modules of formal
  complexes.
* `BarNatan.homologyPartOver_map_le_of_homogeneous`: the statement for the homology.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- A sum of homomorphisms of `R`-modules is evaluated term by term. -/
theorem hom_sum_apply_over {M N : ModuleCat.{0} R} {ι : Type} (s : Finset ι) (f : ι → (M ⟶ N))
    (x : M) : (∑ a ∈ s, f a).hom x = ∑ a ∈ s, (f a).hom x := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]

/-- The components of the image of a chain under the homomorphism that Khovanov's topological
field theory over `R` makes of a morphism of formal direct sums: the component in a summand is
the sum of the images of the components of the chain under the homomorphisms of the matrix
entries. -/
theorem π_lift_map_over {M N : Mat_ (Cob3l 0)} (f : M ⟶ N)
    (x : (Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).obj M) (b : N.ι) :
    (Limits.biproduct.π
        (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj (N.X p)) b).hom
        (((Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).map f).hom x) =
      ∑ a : M.ι, ((khovanovTQFTOver R ⋙ GradedModuleCatB.forget).map (f a b)).hom
        ((Limits.biproduct.π
          (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj (M.X p)) a).hom x) := by
  have h : (Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).map f ≫
      Limits.biproduct.π
        (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj (N.X p)) b =
      ∑ a : M.ι, Limits.biproduct.π
        (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj (M.X p)) a ≫
          (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).map (f a b) := by
    change Limits.biproduct.matrix
      (fun a b => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).map (f a b)) ≫ _ = _
    rw [Limits.biproduct.matrix_π, Limits.biproduct.desc_eq]
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
  exact h2.trans (hom_sum_apply_over R _ _ x)

/-- An element of a finite direct sum of `R`-modules lies in the intersection of the preimages
of submodules of the summands exactly when its components lie in these submodules. -/
theorem mem_iInf_comap_π_iff_over {J : Type} [Fintype J] (f : J → ModuleCat.{0} R)
    (Q : ∀ p, Submodule R (f p)) (z : (⨁ f : ModuleCat.{0} R)) :
    z ∈ ⨅ p, Submodule.comap (Limits.biproduct.π f p).hom (Q p) ↔
      ∀ p, (Limits.biproduct.π f p).hom z ∈ Q p := by
  rw [Submodule.mem_iInf]
  rfl

/-- **A morphism of formal direct sums with homogeneous entries shifts the degrees over `R`.**
If every matrix entry of a morphism of formal direct sums over `Cob3l 0` is homogeneous of
degree `d`, the homomorphism that Khovanov's topological field theory over `R` makes of it takes
a chain all of whose components have degree `q` to a chain all of whose components have degree
`q + d`. -/
theorem π_lift_map_mem_part_over {M N : Mat_ (Cob3l 0)} (f : M ⟶ N) (d q : ℤ)
    (hf : ∀ (a : M.ι) (b : N.ι),
      f a b ∈ Cob3l.homogeneous (M.X a).smoothing (N.X b).smoothing d)
    (x : (Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).obj M)
    (hx : ∀ a, (Limits.biproduct.π
        (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj (M.X p)) a).hom x ∈
      ((khovanovTQFTOver R).obj (M.X a)).part q) (b : N.ι) :
    (Limits.biproduct.π
        (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj (N.X p)) b).hom
        (((Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).map f).hom x) ∈
      ((khovanovTQFTOver R).obj (N.X b)).part (q + d) := by
  rw [π_lift_map_over]
  exact Submodule.sum_mem _ fun a _ =>
    Cob3l.map_mem_part_over_of_mem_homogeneous R (hf a b) q _ (hx a)

/-- **A homogeneous chain map shifts the degrees of the chains over `R`.**  If every matrix
entry of a chain map `φ` of formal complexes over `Cob³/l(∅)` is homogeneous of degree `d`, the
chain map that Khovanov's topological field theory over `R` makes of `φ` takes the homogeneous
chains of degree `q` to homogeneous chains of degree `q + d`. -/
theorem map_mem_homogeneousChainsOver {Ω Ω' : Kom (Mat_ (Cob3l 0))} (φ : Ω ⟶ Ω') (d : ℤ)
    (hφ : ∀ (i : ℤ) (p : (Ω.obj.X i).ι) (p' : (Ω'.obj.X i).ι),
      (φ.hom.f i) p p' ∈ Cob3l.homogeneous ((Ω.obj.X i).X p).smoothing
        ((Ω'.obj.X i).X p').smoothing d)
    (i q : ℤ) (x : (tqftComplexOver R Ω).X i) (hx : x ∈ homogeneousChainsOver R Ω i q) :
    ((((Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ.hom).f i).hom x ∈ homogeneousChainsOver R Ω' i (q + d) :=
  (mem_iInf_comap_π_iff_over R _ _ _).2
    (π_lift_map_mem_part_over R (φ.hom.f i) d q (hφ i) x
      ((mem_iInf_comap_π_iff_over R _ _ _).1 hx))

/-- **A homogeneous chain map shifts the degrees on homology over `R`.**  If every matrix entry
of a chain map `φ` of formal complexes over `Cob³/l(∅)` is homogeneous of degree `d`, then the
map that `φ` induces on the homology under Khovanov's topological field theory over `R` sends
the classes of the cycles of degree `q` to classes of cycles of degree `q + d`. -/
theorem homologyPartOver_map_le_of_homogeneous {Ω Ω' : Kom (Mat_ (Cob3l 0))} (φ : Ω ⟶ Ω')
    (d : ℤ)
    (hφ : ∀ (i : ℤ) (p : (Ω.obj.X i).ι) (p' : (Ω'.obj.X i).ι),
      (φ.hom.f i) p p' ∈ Cob3l.homogeneous ((Ω.obj.X i).X p).smoothing
        ((Ω'.obj.X i).X p').smoothing d)
    (i q : ℤ) :
    (homologyPartOver R Ω i q).map
      ((homology (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((KomH.quotient (Mat_ (Cob3l 0))).map φ)).hom ≤ homologyPartOver R Ω' i (q + d) := by
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  let ψ : tqftComplexOver R Ω ⟶ tqftComplexOver R Ω' :=
    ((Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ.hom
  have hmap : (homology (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
      ((KomH.quotient (Mat_ (Cob3l 0))).map φ) = HomologicalComplex.homologyMap ψ i := rfl
  refine ⟨(HomologicalComplex.cyclesMap ψ i).hom c, ?_, ?_⟩
  · have h1 : ((tqftComplexOver R Ω').iCycles i).hom ((HomologicalComplex.cyclesMap ψ i).hom c) =
        (ψ.f i).hom (((tqftComplexOver R Ω).iCycles i).hom c) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i ψ i)) c
    change ((tqftComplexOver R Ω').iCycles i).hom ((HomologicalComplex.cyclesMap ψ i).hom c) ∈
      homogeneousChainsOver R Ω' i (q + d)
    rw [h1]
    exact map_mem_homogeneousChainsOver R φ d hφ i q _ hc
  · rw [hmap]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality ψ i)) c).symm

end BarNatan
