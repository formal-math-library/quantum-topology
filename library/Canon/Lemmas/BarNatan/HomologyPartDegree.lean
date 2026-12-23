/-
Homogeneous chain maps of formal complexes over `Cob³/l(∅)` shift the degrees on the homology.
-/
import Canon.BarNatan.GradedHomology
import Canon.Lemmas.BarNatan.CubeGrading
import Canon.Lemmas.BarNatan.KhovanovDetect

/-!
# Homogeneous chain maps and the degrees on homology

Khovanov's topological field theory takes a homogeneous morphism of degree `d` of `Cob³/l(∅)` to
a homomorphism that raises the degrees by `d`.  So a chain map of formal complexes all of whose
matrix entries are homogeneous of degree `d` takes homogeneous chains of degree `q` to
homogeneous chains of degree `q + d`, and the same holds for the classes of the homogeneous
cycles in the homology.

## Main results

* `BarNatan.Cob3l.map_apply_eq_sum_khovanovCoeff`: the homomorphism of a morphism of `Cob3l 0`
  in terms of its matrix entries.
* `BarNatan.Cob3l.map_mem_part_of_mem_homogeneous`: a homogeneous morphism of degree `d` takes
  the part of degree `q` into the part of degree `q + d`.
* `BarNatan.π_lift_map_mem_part`: a morphism of formal direct sums with homogeneous entries of
  degree `d` takes a chain with components of degree `q` to one with components of degree
  `q + d`.
* `BarNatan.map_mem_homogeneousChains`: the statement for the chain groups of formal complexes.
* `BarNatan.homologyPart_map_le_of_homogeneous`: the statement for the homology.
-/

open CategoryTheory

namespace BarNatan

namespace Cob3l

variable {O O' : Smoothing 0}

/-- The homomorphism that Khovanov's topological field theory makes of a morphism of `Cob3l 0`,
in terms of its matrix entries: the coefficient of a state of the target in the image of a
combination of states is the sum of the coefficients of the combination, multiplied by the
matrix entries. -/
theorem map_apply_eq_sum_khovanovCoeff (f : Cob3l.of O ⟶ Cob3l.of O')
    (w : Finset O.Loop → ℤ) (S' : Finset O'.Loop) :
    (khovanovFunctor.map f).hom w S' = ∑ S, w S * khovanovCoeff f S S' := by
  classical
  have key : ∀ L : (Finset O.Loop → ℤ) →ₗ[ℤ] (Finset O'.Loop → ℤ),
      L w S' = ∑ S, w S * L (Pi.single S 1) S' := fun L => by
    rw [LinearMap.pi_apply_eq_sum_univ L w, Finset.sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    refine congrArg (fun v : Finset O.Loop → ℤ => w S * L v S') ?_
    funext T
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  exact key (khovanovFunctor.map f).hom

/-- **A homogeneous morphism shifts the degrees.**  The homomorphism that Khovanov's topological
field theory makes of a homogeneous morphism of degree `d` of `Cob3l 0` takes the part of degree
`q` of the group of the source into the part of degree `q + d` of the group of the target. -/
theorem map_mem_part_of_mem_homogeneous {d : ℤ} {f : Cob3l.of O ⟶ Cob3l.of O'}
    (hf : f ∈ Cob3l.homogeneous O O' d) (q : ℤ) (w : Finset O.Loop → ℤ)
    (hw : w ∈ (khovanovTQFT.obj (Cob3l.of O)).part q) :
    ((khovanovTQFT ⋙ GradedModuleCatB.forget).map f).hom w ∈
      (khovanovTQFT.obj (Cob3l.of O')).part (q + d) := by
  refine (mem_part_khovanovTQFT_iff _ _ _).2 fun S' hS' => ?_
  change (khovanovFunctor.map f).hom w S' ≠ 0 at hS'
  rw [map_apply_eq_sum_khovanovCoeff] at hS'
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
  have h1 := (mem_part_khovanovTQFT_iff _ _ _).1 hw S (left_ne_zero_of_mul hS)
  have h2 := stateDegree_eq_of_khovanovCoeff_ne_zero hf (right_ne_zero_of_mul hS)
  rw [h2, h1]

end Cob3l

/-- **A morphism of formal direct sums with homogeneous entries shifts the degrees.**  If every
matrix entry of a morphism of formal direct sums over `Cob3l 0` is homogeneous of degree `d`,
the homomorphism that Khovanov's topological field theory makes of it takes a chain all of whose
components have degree `q` to a chain all of whose components have degree `q + d`. -/
theorem π_lift_map_mem_part {M N : Mat_ (Cob3l 0)} (f : M ⟶ N) (d q : ℤ)
    (hf : ∀ (a : M.ι) (b : N.ι),
      f a b ∈ Cob3l.homogeneous (M.X a).smoothing (N.X b).smoothing d)
    (x : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M)
    (hx : ∀ a, (Limits.biproduct.π
        (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (M.X p)) a).hom x ∈
      (khovanovTQFT.obj (M.X a)).part q) (b : N.ι) :
    (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (N.X p)) b).hom
        (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map f).hom x) ∈
      (khovanovTQFT.obj (N.X b)).part (q + d) := by
  rw [π_lift_map]
  exact Submodule.sum_mem _ fun a _ =>
    Cob3l.map_mem_part_of_mem_homogeneous (hf a b) q _ (hx a)

/-- **A homogeneous chain map shifts the degrees of the chains.**  If every matrix entry of a
chain map `φ` of formal complexes over `Cob³/l(∅)` is homogeneous of degree `d`, the chain map
that Khovanov's topological field theory makes of `φ` takes the homogeneous chains of degree `q`
to homogeneous chains of degree `q + d`. -/
theorem map_mem_homogeneousChains {Ω Ω' : Kom (Mat_ (Cob3l 0))} (φ : Ω ⟶ Ω') (d : ℤ)
    (hφ : ∀ (i : ℤ) (p : (Ω.obj.X i).ι) (p' : (Ω'.obj.X i).ι),
      (φ.hom.f i) p p' ∈ Cob3l.homogeneous ((Ω.obj.X i).X p).smoothing
        ((Ω'.obj.X i).X p').smoothing d)
    (i q : ℤ) (x : (tqftComplex Ω).X i) (hx : x ∈ homogeneousChains Ω i q) :
    ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ.hom).f i).hom x ∈ homogeneousChains Ω' i (q + d) :=
  (mem_iInf_comap_π_iff _ _ _).2
    (π_lift_map_mem_part (φ.hom.f i) d q (hφ i) x ((mem_iInf_comap_π_iff _ _ _).1 hx))

/-- **A homogeneous chain map shifts the degrees on homology.**  If every matrix entry of a chain
map `φ` of formal complexes over `Cob³/l(∅)` is homogeneous of degree `d`, then the map that `φ`
induces on the homology under Khovanov's topological field theory sends the classes of the
cycles of degree `q` to classes of cycles of degree `q + d`. -/
theorem homologyPart_map_le_of_homogeneous {Ω Ω' : Kom (Mat_ (Cob3l 0))} (φ : Ω ⟶ Ω') (d : ℤ)
    (hφ : ∀ (i : ℤ) (p : (Ω.obj.X i).ι) (p' : (Ω'.obj.X i).ι),
      (φ.hom.f i) p p' ∈ Cob3l.homogeneous ((Ω.obj.X i).X p).smoothing
        ((Ω'.obj.X i).X p').smoothing d)
    (i q : ℤ) :
    (homologyPart Ω i q).map
      ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((KomH.quotient (Mat_ (Cob3l 0))).map φ)).hom ≤ homologyPart Ω' i (q + d) := by
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  let ψ : tqftComplex Ω ⟶ tqftComplex Ω' :=
    ((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ.hom
  have hmap : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
      ((KomH.quotient (Mat_ (Cob3l 0))).map φ) = HomologicalComplex.homologyMap ψ i := rfl
  refine ⟨(HomologicalComplex.cyclesMap ψ i).hom c, ?_, ?_⟩
  · have h1 : ((tqftComplex Ω').iCycles i).hom ((HomologicalComplex.cyclesMap ψ i).hom c) =
        (ψ.f i).hom (((tqftComplex Ω).iCycles i).hom c) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i ψ i)) c
    change ((tqftComplex Ω').iCycles i).hom ((HomologicalComplex.cyclesMap ψ i).hom c) ∈
      homogeneousChains Ω' i (q + d)
    rw [h1]
    exact map_mem_homogeneousChains φ d hφ i q _ hc
  · rw [hmap]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality ψ i)) c).symm

end BarNatan
