import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.EtaleLift.ProjectiveTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroModules

/-!
# Connected modules that are not projective

A finitely generated projective module over an animated algebra whose module of components is zero
is zero.  If the module of a split extension of dg algebras is zero, every cycle of the kernel
bounds.  So the module `ℚ` in degree one over `ℚ` is not zero; as its module of components is zero,
it is not projective.

## Main definitions and results

* `InfinityCat.classesMap K`: homotopy classes of maps from `K` to spaces.
* `DerivedGeometry.animatedModules.IsFiniteProjective.isZero`: connected projective modules.
* `DerivedGeometry.exists_d_eq_of_isZero_splitPairVertex`: extensions by a zero module.
* `DerivedGeometry.animatedModules.exists_connected_not_isZero`: a connected module.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat

/-- The map from the infinity-category of spaces to sets that takes the homotopy classes of maps
from `K`. -/
def classesMap (K : SSet.{u}) :
    SSet.infinityCategoryOfSpaces.{u} ⟶ (nerve (Type u) : SSet.{u + 1}) where
  app d := ↾fun S => CoherentNerve.toNerveApp
    (DerivedGeometry.isConstantOnEdges_homotopyClassesFunctor K) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality
      (DerivedGeometry.isConstantOnEdges_homotopyClassesFunctor K) g.unop S

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedModules

/-- The classes of maps from `K` to the value of a pair at `P`. -/
theorem nerveEquiv_classesMap (K : SSet.{u}) (P : PolynomialModuleCat k)
    (X : (animatedModules k) _⦋0⦌) :
    (nerveEquiv ((animatedModules.ι k ≫ SSet.evalAt _ (opVertex P) ≫ classesMap K).app _ X) :
      Type u) = π₀ (sHom K (spaceAt (SSet.homOfVertex X.1) P)) := by
  rw [spaceAt, ← SSet.evalAt_app_eq_homOfVertex_app X.1 (opVertex P)]
  rfl

/-- A retract of a zero module is zero. -/
theorem IsZero.of_compStruct {X Z : (animatedModules k) _⦋0⦌} (hZ : IsZero Z) {v : SSet.Edge X Z}
    {w : SSet.Edge Z X} (c : SSet.Edge.CompStruct v w (SSet.Edge.id X)) : IsZero X := by
  let T := spaceAt (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)
  have : SSet.KanComplex T := kanComplex_spaceAt _ _
  have key : ∀ K : SSet.{u}, Nonempty (π₀ (sHom K T)) ∧ Subsingleton (π₀ (sHom K T)) := fun K => by
    let G := animatedModules.ι k ≫ SSet.evalAt _ (opVertex (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)) ≫
      classesMap K
    have e : nerve.homEquiv (v.map G) ≫ nerve.homEquiv (w.map G) = 𝟙 _ :=
      (nerve.homEquiv_comp (c.map G)).trans
        ((congrArg nerve.homEquiv (SSet.Edge.map_id X G)).trans (nerve.homEquiv_id (G.app _ X)))
    obtain ⟨⟨z⟩, hs⟩ := classesOfPoint K hZ.takesToPoint
    rw [← nerveEquiv_classesMap K ⟨⟨0⟩, 1⟩ Z] at z hs
    rw [← nerveEquiv_classesMap K ⟨⟨0⟩, 1⟩ X]
    exact ⟨⟨nerve.homEquiv (w.map G) z⟩,
      (Function.LeftInverse.injective (g := nerve.homEquiv (w.map G)) fun a => by
        simpa using ConcreteCategory.congr_hom e a).subsingleton⟩
  obtain ⟨⟨g⟩, -⟩ := key (𝟙_ SSet)
  obtain ⟨g, rfl⟩ := classOf_surjective _ g
  refine (isZero_iff_takesToPoint X).2
    ⟨g, nonempty_homotopy_of_classOf_eq ((key T).2.elim _ _), ?_⟩
  rw [toUnit_unique (g ≫ toUnit T) (𝟙 _)]
  exact ⟨.refl _⟩

/-- **A finitely generated projective module without components is zero.** -/
theorem IsFiniteProjective.isZero {X : (animatedModules k) _⦋0⦌} (h : IsFiniteProjective X)
    (h₀ : Subsingleton (π₀ (spaceAt (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))) :
    IsZero X := by
  obtain ⟨Z, v, w, hZ, ⟨c⟩⟩ := exists_compStruct_through_zero h (SSet.Edge.id X)
    ((subsingleton_components_iff _ _).2 h₀)
  exact hZ.of_compStruct c

end animatedModules

section split

variable {B E : CommDGAlgCat.{u} k} (i : B ⟶ E) (q : E ⟶ B)

/-- The sphere of a cycle in the kernel lies in the kernel. -/
theorem sphereCycle_mem_ker {n : ℕ} {c : CommDGAlgCat.homogeneousCycles E (n : ℤ)}
    (hc : q.hom.toAlgHom c.1 = 0) {d : SimplexCategoryᵒᵖ}
    (s : (animatedAlgebras.sphere.{u} n).obj d) :
    (sphereCycle 0 c).1 d s ∈ LinearMap.ker ((cycleAlgebraMap q).app d).hom.toLinearMap := by
  have h := cycleMapsPostcomp_sphereCycle q 0 c
  rw [map_zero, show (⟨q.hom.toAlgHom c.1, CommDGAlgCat.map_mem_cycles q c.2⟩ :
    CommDGAlgCat.homogeneousCycles B (n : ℤ)) = 0 from Subtype.ext hc, sphereCycle_zero] at h
  exact congrFun (congrFun (congrArg Subtype.val h) d) s

/-- The sphere of a cycle in the kernel, in the space of the module of the extension. -/
def kernelSphere {n : ℕ} (c : CommDGAlgCat.homogeneousCycles E (n : ℤ))
    (hc : q.hom.toAlgHom c.1 = 0) : animatedAlgebras.sphere.{u} n ⟶
      (splitPairDiagram i q).flip.obj (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)) where
  app d := ↾fun s => ((MvPolynomial.aeval Fin.elim0, fun _ =>
      ⟨(sphereCycle 0 c).1 d s, sphereCycle_mem_ker q hc s⟩) :
    (MvPolynomial (Fin 0) k →ₐ[k] (cycleAlgebra B).obj d) × (Fin 1 → SplitKernel i q d))
  naturality d e θ := by
    ext s
    refine Prod.ext (MvPolynomial.algHom_ext fun j => j.elim0) (funext fun _ => ?_)
    exact SplitKernel.val_injective ((sphereCycle 0 c).2 θ s)

/-- The elements of the space of the module, as cycles. -/
def kernelCycles : (splitPairDiagram i q).flip.obj (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)) ⟶
    cycleSpace E where
  app d := ↾fun (x : (MvPolynomial (Fin 0) k →ₐ[k] (cycleAlgebra B).obj d) ×
      (Fin 1 → SplitKernel i q d)) => (show (cycleSpace E).obj d from SplitKernel.val i q d (x.2 0))
  naturality d e θ := by
    ext x
    rfl

/-- If the module of a split extension is zero, every cycle of the kernel bounds. -/
theorem exists_d_eq_of_isZero_splitPairVertex [Algebra ℚ k]
    (h : animatedModules.IsZero (splitPairVertex i q)) {n : ℕ}
    (c : CommDGAlgCat.homogeneousCycles E (n : ℤ)) (hc : q.hom.toAlgHom c.1 = 0) :
    ∃ b ∈ E.obj.deg ((n : ℤ) + 1), E.obj.d b = c.1 := by
  rw [animatedModules.isZero_iff_takesToPoint, homOfVertex_splitPairVertex, TakesToPoint,
    spaceAt_spacesOfFunctor] at h
  have h₀ := (classesOfPoint (animatedAlgebras.sphere.{u} n) h).2.elim
    (classOf _ (kernelSphere i q c hc)) (classOf _ (kernelSphere i q 0 (map_zero _)))
  refine (exists_primitives_of_sphereMap (zero_mem _) (map_zero _) c.2.1 c.2.2 ?_).2
  exact (classMap_classOf _ (kernelCycles i q) (kernelSphere i q c hc)).symm.trans
    ((congrArg (classMap _ (kernelCycles i q)) h₀).trans (classMap_classOf _ _ _))

end split

open DGExamples in
/-- The projection of the dual numbers over `ℚ` with `ε` in degree one to the scalars. -/
def oddAugmentation : closedOddDual ⟶ groundAlgebra ℚ :=
  ObjectProperty.homMk
    { toAlgHom := TrivSqZeroExt.fstHom ℚ ℚ ℚ
      map_mem := fun {i x} hx => by
        by_cases h₀ : i = 0
        · subst h₀
          simp [groundDeg]
        · have hx₀ : TrivSqZeroExt.fst (x : DualNumber ℚ) = 0 := by
            by_cases h₁ : i = 1
            · subst h₁
              exact mem_oddGrading_one.1 hx
            · exact (congrArg TrivSqZeroExt.fst ((Submodule.mem_bot ℚ).1
                ((oddGrading_eq_bot h₀ h₁).le hx))).trans (TrivSqZeroExt.fst_zero ..)
          exact (congrArg (· ∈ groundDeg ℚ i) hx₀).mpr (zero_mem _)
      map_d := fun _ => map_zero _ }

open DGExamples in
/-- **A connected module that is not zero**: the module `ℚ` in degree one over `ℚ`. -/
theorem animatedModules.exists_connected_not_isZero :
    ∃ X : (animatedModules ℚ) _⦋0⦌, Subsingleton (π₀ (spaceAt (SSet.homOfVertex X.1)
      (⟨⟨0⟩, 1⟩ : PolynomialModuleCat ℚ))) ∧ ¬ IsZero X := by
  refine ⟨splitPairVertex (fromGround _) oddAugmentation, (subsingleton_components_iff _ _).1
    (subsingleton_components_splitPairVertex _ _ fun x hx hx₀ => ?_), fun h => ?_⟩
  · exact TrivSqZeroExt.ext hx₀ (mem_oddGrading_zero.1 hx)
  · obtain ⟨b, -, hb⟩ := exists_d_eq_of_isZero_splitPairVertex _ _ h (n := 1)
      ⟨(DualNumber.eps : DualNumber ℚ), oddEps_mem, rfl⟩ DualNumber.fst_eps
    exact one_ne_zero ((congrArg TrivSqZeroExt.snd hb).symm : (1 : ℚ) = 0)

end DerivedGeometry

end
