import Canon.Lemmas.CobordismProgram.CalabiYau.MovingLift

/-!
# The spheres of the moving fixed point

On the chain of faces square, upper side, corner, the moving family has at a disc the sphere
labelled by that disc.

## Main definitions and results

* `CobordismProgram.sphereChainOfFaces`: the chain of faces.
* `CobordismProgram.movingSpheres_apply`: the value there.
* `CobordismProgram.movingSpheres_injective`: different labels give different values.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord

noncomputable section

namespace CobordismProgram

/-- The square, its side at the second end, and the corner of that side over the upper height. -/
def sphereChainOfFaces : ComposableArrows (Ends × UnitalArrowShape) 2 :=
  ComposableArrows.mk₂
    (X₀ := (none, ⟨(1, none), Or.inl rfl⟩))
    (X₁ := (none, ⟨(1, some 1), Or.inl rfl⟩))
    (X₂ := (some 1, ⟨(1, some 1), Or.inl rfl⟩))
    (Prod.mkHom (𝟙 _) (ObjectProperty.homMk (Prod.mkHom (𝟙 _) (WidePushoutShape.Hom.init 1))))
    (Prod.mkHom (WidePushoutShape.Hom.init 1) (𝟙 _))

/-- The chain covers the three vertices of the triangle in order. -/
theorem chainPlace_sphereChainOfFaces : chainPlace sphereChainOfFaces = 𝟙 ⦋2⦌ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  fin_cases i <;> rfl

variable (R : SSet.{0})

/-- A vertex of `R`, read in dimension two, over the triangle, with the parameter point. -/
def triangleOver (k : R _⦋0⦌) :
    (R ⊗ Δ[2] ⊗ Δ[0] : SSet.{0}).obj (op ⦋2⦌) :=
  ⟨R.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op k, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)⟩

/-- The value of the moving family there is the sphere labelled by the vertex. -/
theorem movingSpheres_apply (k : R _⦋0⦌) :
    ((movingSpheres R).1 2 sphereChainOfFaces).app (op ⦋2⦌) (triangleOver R k) =
      fun _ => Finsupp.single (R.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op k,
        ⟨𝟙 ⦋2⦌, Function.surjective_id⟩) 1 := by
  funext i
  show sphereCell R _ (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋2⦌)) ≫
    chainPlace sphereChainOfFaces) = _
  rw [Equiv.apply_symm_apply, chainPlace_sphereChainOfFaces, Category.id_comp]
  exact dif_pos Function.surjective_id

/-- Different vertices give different values. -/
theorem movingSpheres_injective :
    Function.Injective fun k : R _⦋0⦌ =>
      ((movingSpheres R).1 2 sphereChainOfFaces).app (op ⦋2⦌) (triangleOver R k) := by
  intro k k' h
  have h' := congrFun ((movingSpheres_apply R k).symm.trans (h.trans (movingSpheres_apply R k')))
    (0 : Fin 1)
  have e := (Prod.ext_iff.1 (Finsupp.single_left_injective one_ne_zero h')).1
  have back : ∀ v : R _⦋0⦌, R.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op
      (R.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v) = v := fun v => by
    rw [← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 = 𝟙 _ from
        SimplexCategory.isTerminalZero.hom_ext _ _, op_id]
    exact ConcreteCategory.congr_hom (R.map_id _) v
  exact (back k).symm.trans ((congrArg _ e).trans (back k'))

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} (α : ncPart E ⟶ A)

/-- The moving fixed point has different values at different discs. -/
theorem movingFamily_injective :
    Function.Injective fun k : (roundDiscs E : SSet.{0}) _⦋0⦌ =>
      ((movingFamily α).1 2 sphereChainOfFaces).app (op ⦋2⦌) (triangleOver _ k) :=
  fun _ _ h => movingSpheres_injective (roundDiscs E : SSet.{0}) (congrArg Prod.snd h)

/-- It is not the fixed point of the theory, whose spheres are zero. -/
theorem movingFamily_ne (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    movingFamily α ≠ (discValues E (movingTarget A (roundDiscs E : SSet.{0}))).app _
      (movingTheory α) := by
  intro h
  have h' := congrArg (fun Φ : (cellFamilies E (movingTarget A (roundDiscs E : SSet.{0}))) _⦋0⦌ =>
    (Φ.1 2 sphereChainOfFaces).app (op ⦋2⦌) (triangleOver _ k)) h
  have h'' := congrFun ((movingSpheres_apply (roundDiscs E : SSet.{0}) k).symm.trans
    (congrArg Prod.snd h')) (0 : Fin 1)
  exact Finsupp.single_ne_zero.2 one_ne_zero h''

end CobordismProgram
