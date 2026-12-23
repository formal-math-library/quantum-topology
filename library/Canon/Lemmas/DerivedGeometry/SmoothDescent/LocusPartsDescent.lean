import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentDecomposition
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductSlice

/-!
# Descent to the parts cut out by idempotents

A complete family of orthogonal idempotents of `H₀ R` is realised by maps to algebras whose
homologies have that of `R` as their product, and these maps are initial in the loci.  So, as
sections over the slice under `R` descend to the factors of such a product, they descend to
the loci.

## Main results

* `DerivedGeometry.exists_initial_idempotentLoci`: initial arrows of the loci of given idempotents.
* `DerivedGeometry.descends_locusParts`: descent to the parts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Initial arrows of the loci**: a complete family of orthogonal idempotents is the family of
a decomposition of the homology, by arrows that are initial in its loci. -/
theorem exists_initial_idempotentLoci {R : (semifreeAlgebras k).Obj} {n : ℕ}
    (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R))
    (hr : CompleteOrthogonalIdempotents r) :
    ∃ (T : Fin n → (semifreeAlgebras k).Obj) (η : ∀ i, R.1 ⟶ (T i).1),
      (∀ m : ℤ, Function.Bijective fun c i => CommDGAlgCat.homologyModuleMap (η i) m c) ∧
      ∀ i, ∃ h : altSlice.edgeVertex (algebraVertex R) (algebraEdge (η i)) ∈
          idempotentLocus R (r i),
        IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ (idempotentLocus R (r i)) :
          SSet.{u + 1})) ⟨_, (vertex_mem_fullSubcomplex_iff _).2 h⟩ := by
  obtain ⟨T, η, hη, hmem⟩ := exists_idempotentDecomposition r hr
  obtain ⟨r₀, hr₀, hinit⟩ := isStronglyInitial_idempotentLocus T η hη
  let e := pointRingEquiv R
  -- a family with each member one on its map is determined by the maps
  have key : ∀ s : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R),
      CompleteOrthogonalIdempotents s →
      (∀ i, altSlice.edgeVertex (algebraVertex R) (algebraEdge (η i)) ∈ idempotentLocus R (s i)) →
      ∀ i j, CommDGAlgCat.homologyZeroMap (η j) (e.symm (s i)) = if j = i then 1 else 0 := by
    intro s hs hs₁ i j
    have h₁ : ∀ l, CommDGAlgCat.homologyZeroMap (η l) (e.symm (s l)) = 1 := fun l =>
      (edgeVertex_mem_idempotentLocus_iff (η l) _).1
        (Set.mem_of_mem_of_subset (hs₁ l) (by rw [e.apply_symm_apply]))
    split_ifs with h
    · subst h
      exact h₁ _
    · rw [← one_mul (CommDGAlgCat.homologyZeroMap (η j) (e.symm (s i))), ← h₁ j, ← map_mul,
        ← map_mul e.symm, hs.ortho h, map_zero, map_zero]
  have hrr : r₀ = r := funext fun i => e.symm.injective
    ((CommDGAlgCat.bijective_pi_homologyZeroMap hη).1 (funext fun j =>
      (key r₀ hr₀ (fun l => (hinit l).1) i j).trans (key r hr hmem i j).symm))
  exact ⟨T, η, hη, fun i => hrr ▸ hinit i⟩

/-- **Descent to the parts**: coCartesian sections of modules over the slice under `R` descend to
the loci of a complete family of orthogonal idempotents of `H₀ R`. -/
theorem descends_locusParts {R : (semifreeAlgebras k).Obj} {n : ℕ}
    (r : Fin n → pointRing (dgAlgebraPiZero k) (𝟙 _) (algebraVertex R))
    (hr : CompleteOrthogonalIdempotents r) :
    Descends (moduleFamilyProj k) (sliceBase R)
      ((InfinityCat.fullSubcomplex _ (locusParts R r)).ι ≫ snd _ _) := by
  obtain ⟨T, η, hη, hinit⟩ := exists_initial_idempotentLoci r hr
  refine descends_locusParts_of_points r _ hinit fun d hd => ?_
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  -- the index is the coproduct of its points
  let ι := ULift.{u + 1} (Fin n)
  let G : Discrete ι ⥤ AsSmall.{u + 1} (Discrete (Fin n)) :=
    Discrete.functor fun i => AsSmall.up.obj (Discrete.mk i.down)
  let G' : AsSmall.{u + 1} (Discrete (Fin n)) ⥤ Discrete ι :=
    AsSmall.down ⋙ Discrete.functor fun i => Discrete.mk (ULift.up i)
  have h₁ : G ⋙ G' = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  have h₂ : G' ⋙ G = 𝟭 _ := CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ULift.ext _ _ (Subsingleton.elim _ _)
  have : IsIso (nerveMap G) := ⟨nerveMap G', congrArg nerveMap h₁, congrArg nerveMap h₂⟩
  have := InfinityCat.isIso_sigmaDesc_nerve_discrete ι
  let f : (∐ fun _ : ι => (Δ[0] : SSet.{u + 1})) ⟶ partsIndex.{u} n :=
    (Limits.Sigma.desc fun i : ι => SSet.const (nerveEquiv.symm (Discrete.mk i))) ≫ nerveMap G
  have hf : Descends (moduleFamilyProj k) (sliceBase R) (f ≫ d) := by
    convert descends_product_slice T η hη using 1
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    simp only [f, Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    exact (const_comp _ _).trans (congrArg SSet.const ((hd _).trans rfl))
  have := hf.comp (MarkedPair.descends_of_isIso hq.1 (inv f))
  rwa [IsIso.inv_hom_id_assoc] at this

end DerivedGeometry

end
