import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.SSet.KanOfAddCommGroup
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The 2-sphere with coefficients in the simplices of a space

For a simplicial set `R` the reduced chains of the quotient of the triangle by its boundary, with
coefficients in the free abelian groups on the simplices of `R`: a simplicial abelian group with
one vertex and one edge.  As a `Γ`-space, constant in both directions of composition, it is a
symmetric monoidal `(∞,2)`-category in which everything is invertible and in which a 2-morphism
may move along `R`.

## Main definitions

* `CobordismProgram.sphereChains R`: the simplicial abelian group.
* `CobordismProgram.sphereGammaTarget R`: the target.

## Main results

* `CobordismProgram.isSymmetricMonoidalComplete_sphereGammaTarget`
* `CobordismProgram.subsingleton_sphereGammaTarget`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

/-- The simplices of the triangle modulo its boundary, other than the base point: the surjections
onto the three vertices. -/
abbrev SphereSimplex (l : SimplexCategoryᵒᵖ) : Type :=
  {θ : l.unop ⟶ ⦋2⦌ // Function.Surjective θ.toOrderHom}

variable (R : SSet.{0})

open scoped Classical in
/-- The image of a generator under an operator: zero when it falls onto the boundary. -/
def sphereGenerator {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l') (p : R.obj l × SphereSimplex l) :
    (R.obj l' × SphereSimplex l') →₀ ℤ :=
  if h : Function.Surjective (g.unop ≫ p.2.1).toOrderHom then
    Finsupp.single (R.map g p.1, ⟨g.unop ≫ p.2.1, h⟩) 1
  else 0

/-- The chains of the sphere with coefficients in the simplices of `R`. -/
def sphereChains : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{0} where
  obj l := AddCommMonCat.of ((R.obj l × SphereSimplex l) →₀ ℤ)
  map g := AddCommMonCat.ofHom
    ((Finsupp.linearCombination ℤ (sphereGenerator R g)).toAddMonoidHom)
  map_id l := by
    refine AddCommMonCat.hom_ext (Finsupp.addHom_ext fun p a => ?_)
    show Finsupp.linearCombination ℤ (sphereGenerator R (𝟙 l)) (Finsupp.single p a) = _
    obtain ⟨r, θ, hθ⟩ := p
    have h : Function.Surjective ((𝟙 l : l ⟶ l).unop ≫ θ).toOrderHom := by
      rw [unop_id, Category.id_comp]
      exact hθ
    simp only [Finsupp.linearCombination_single, sphereGenerator, dif_pos h,
      Finsupp.smul_single_one]
    refine congrArg (Finsupp.single · a) (Prod.ext ?_ (Subtype.ext ?_))
    · exact ConcreteCategory.congr_hom (R.map_id l) r
    · exact Category.id_comp θ
  map_comp {l l' l''} g g' := by
    refine AddCommMonCat.hom_ext (Finsupp.addHom_ext fun p a => ?_)
    show Finsupp.linearCombination ℤ (sphereGenerator R (g ≫ g')) (Finsupp.single p a) =
      Finsupp.linearCombination ℤ (sphereGenerator R g')
        (Finsupp.linearCombination ℤ (sphereGenerator R g) (Finsupp.single p a))
    obtain ⟨r, θ, hθ⟩ := p
    simp only [Finsupp.linearCombination_single, map_zsmul]
    refine congrArg (a • ·) ?_
    have e : ((g ≫ g').unop ≫ θ) = g'.unop ≫ g.unop ≫ θ := by simp
    simp only [sphereGenerator]
    by_cases h : Function.Surjective (g.unop ≫ θ).toOrderHom
    · rw [dif_pos h, Finsupp.linearCombination_single, one_smul]
      by_cases h' : Function.Surjective (g'.unop ≫ g.unop ≫ θ).toOrderHom
      · rw [dif_pos (e ▸ h')]
        refine Eq.trans ?_ (dif_pos h').symm
        refine congrArg (Finsupp.single · 1) (Prod.ext ?_ (Subtype.ext e))
        exact ConcreteCategory.congr_hom (R.map_comp g g') r
      · rw [dif_neg (e ▸ h')]
        simp only [sphereGenerator, dif_neg h']
    · rw [dif_neg h, map_zero, dif_neg fun h' => h ?_]
      rw [e] at h'
      exact Function.Surjective.of_comp h'

/-- The target: the chains of the sphere in tuples, the same in every bidegree. -/
def sphereGammaTarget : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1) :=
  (sphereChains R ⋙ gammaSet).flip ⋙ Functor.const _

/-- The addition of tuples of chains. -/
instance (m : ℕ) (l : SimplexCategoryᵒᵖ) :
    AddCommGroup (((sphereChains R ⋙ gammaSet).flip.obj (m : ℕ)).obj l) :=
  inferInstanceAs (AddCommGroup (Fin m → (R.obj l × SphereSimplex l) →₀ ℤ))

/-- The tuples of chains form a Kan complex. -/
theorem kanComplex_sphereTuples (m : SegalGamma) :
    SSet.KanComplex ((sphereChains R ⋙ gammaSet).flip.obj m) :=
  SSet.kanComplex_of_addCommGroup ((sphereChains R ⋙ gammaSet).flip.obj (show ℕ from m))
    fun θ x y => funext fun β => map_add ((sphereChains R).map θ).hom (x β) (y β)

/-- A tuple of chains is given by its entries. -/
def sphereTuplesIsLimit (m : ℕ) :
    Limits.IsLimit (Limits.Fan.mk ((sphereChains R ⋙ gammaSet).flip.obj (m : ℕ)) fun β : Fin m =>
      (sphereChains R ⋙ gammaSet).flip.map (SegalGamma.segalMorphism m β)) :=
  Limits.Fan.IsLimit.mk _
    (fun s =>
      { app := fun k => ↾fun x β => (s.proj β).app k x 0
        naturality := fun k l f => ConcreteCategory.hom_ext _ _ fun x => funext fun β =>
          congrFun (congrArg (fun φ => φ x) ((s.proj β).naturality f)) 0 })
    (fun s β => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
      funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact gammaPush_segalMorphism m β _ 0))
    (fun s φ hφ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
      funext fun β => (gammaPush_segalMorphism m β _ 0).symm.trans
        (congrFun (congrArg (fun ψ => (ConcreteCategory.hom (NatTrans.app ψ k)) x) (hφ β)) 0)))

/-- It is a symmetric monoidal complete 2-fold Segal space. -/
theorem isSymmetricMonoidalComplete_sphereGammaTarget :
    IsSymmetricMonoidalComplete (sphereGammaTarget R) := by
  refine ⟨⟨fun m => ?_, fun m k => ?_⟩, fun m => ?_⟩
  · have := kanComplex_sphereTuples R m
    exact isNFoldSegal_const _ _
  · have e : (Limits.Pi.lift fun β : Fin m =>
        ((sphereGammaTarget R).map (SegalGamma.segalMorphism m β)).app k) =
        ((sphereTuplesIsLimit R m).conePointUniqueUpToIso
          (Limits.limit.isLimit _)).hom := by
      apply Limits.Pi.hom_ext
      intro β
      rw [Limits.Pi.lift_π]
      erw [Limits.IsLimit.conePointUniqueUpToIso_hom_comp]
      rfl
    rw [e]
    exact @isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)
  · have := kanComplex_sphereTuples R m
    exact isCompleteNFoldSegal_const_of_kanComplex _ ((sphereChains R ⋙ gammaSet).flip.obj m)

/-- At most one simplex lies below dimension two. -/
theorem subsingleton_sphereGammaTarget (d : SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ)
    (l : ℕ) (hl : l < 2) :
    Subsingleton (((Functor.uncurry.obj (sphereGammaTarget R)).obj d) _⦋l⦌) := by
  refine ⟨fun x y => funext fun _ => Finsupp.ext fun p => ?_⟩
  have h := Fintype.card_le_of_surjective _ p.2.2
  simp at h
  omega

end CobordismProgram
