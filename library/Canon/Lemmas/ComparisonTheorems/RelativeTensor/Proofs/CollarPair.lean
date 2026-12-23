import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ModulePair
import Canon.FurtherNotions.CollarPreimages

/-!
# The pair of modules that a collar-gluing gives

Let `f` be a collar-gluing of a manifold `W` whose two pieces and collar are finitary.  The
preimages of the disks in `[-1, 1]` are finitary, and so are the products of the level set over `0`
with the disks in the line.  A symmetric monoidal functor on the finitary manifolds, evaluated on
the preimages, is a pair of modules over the algebra of its values on the products.

## Main results

* `ComparisonTheorems.IntervalModules.exists_isPreimageFunctor_of_isCollarGluing`
-/

universe u

open CategoryTheory Simplicial Set InfinityCat FactorizationHomology FurtherTheory

namespace ComparisonTheorems.IntervalModules

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [InfinityCat.IsSymmetricMonoidal q] {n : ℕ}
  {W : Type u} [TopologicalSpace W] {f : C(W, ℝ)}

/-- A product is a bundle over each part of its second factor. -/
theorem exists_trivialization_snd (Y : Type*) {B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (s : Set B) (t : s) :
    ∃ e : Bundle.Trivialization Y (s.restrictPreimage (Prod.snd : Y × B → B)), t ∈ e.baseSet :=
  let e : Bundle.Trivialization Y (Prod.snd : Y × B → B) :=
    { (Homeomorph.prodComm Y B).toOpenPartialHomeomorph with
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := univ_prod_univ.symm
      proj_toFun := fun _ _ => rfl }
  ⟨e.restrictPreimage ⟨t, t.2, mem_univ _⟩, mem_univ _⟩

/-- **The pair of modules of a collar-gluing.**  The preimages under a collar-gluing of the disks in
`[-1, 1]` form a functor `R`, and the products of the level set over `0` with the disks in the line
form a functor `R₀`.  For every symmetric monoidal functor `F` on the finitary manifolds, `F ∘ R` is
a pair of modules over the `E₁`-algebra `F ∘ R₀`. -/
theorem exists_isPreimageFunctor_of_isCollarGluing (hf : IsCollarGluing n f)
    (left : IsGluedManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
    (right : IsGluedManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
    (collar : IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) :
    ∃ R c R₀ c₀, IsPreimageFunctor n (Icc (-1 : ℝ) 1) f R c ∧
      IsPreimageFunctor n univ (ContinuousMap.snd : C((f ⁻¹' {(0 : ℝ)}) × ℝ, ℝ)) R₀ c₀ ∧
      ∀ F : (GluedMfldOp.{u} n).1 ⟶ V, IsSymMonFunctor (GluedMfldOp n).2 q F →
        IsModulePair q (R₀ ≫ F) (R ≫ F) := by
  have hW : IsGluedManifold n W := .glue f hf left right collar
  have h : FurtherNotions.GluedExcision.IsMemberGluing (P := gluedClass n)
      (M := ⟨TopCat.of W, hW⟩) f := ⟨hf, left, right, collar⟩
  have hI : (Icc (-1 : ℝ) 1).Nontrivial :=
    ⟨-1, left_mem_Icc.2 (by norm_num), 1, right_mem_Icc.2 (by norm_num), by norm_num⟩
  refine ⟨preimageMap f fun _ => h.mem_preimage, preimageCocone f (fun _ => h.mem_preimage) hW,
    preimageMap ContinuousMap.snd fun _ => h.mem_preimage_height,
    preimageCocone ContinuousMap.snd (fun _ => h.mem_preimage_height) collar,
    ⟨ordConnected_Icc, hI, hf.2.1, ?_, hW, _, rfl, rfl⟩,
    ⟨ordConnected_univ, nontrivial_univ, fun _ => mem_univ _, fun t => ?_, collar, _, rfl, rfl⟩,
    fun F => h.isModulePair⟩
  · rw [interior_Icc]
    exact fun t => let ⟨e, he⟩ := hf.2.2.2 t; ⟨_, _, e, hf.2.2.1, he⟩
  · obtain ⟨e, he⟩ := exists_trivialization_snd (f ⁻¹' {(0 : ℝ)}) (interior univ) t
    exact ⟨_, _, e, hf.2.2.1, he⟩

end ComparisonTheorems.IntervalModules
