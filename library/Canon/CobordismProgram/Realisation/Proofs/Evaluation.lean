import Canon.CobordismProgram.Realisation.Proofs.Gamma

/-!
# The comparison and evaluation at objects

An object of an n-uple simplicial space is a vertex of its realisation.  The comparison of
coherent transformations out of a realisation with those into constant n-uple simplicial spaces
carries evaluation at the vertex to evaluation at the object.

## Main results

* `CobordismProgram.comparison_evalAt`, `CobordismProgram.constantComparison_evalAt`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open HigherCat (NUpleSimplicialSpace coherentNat zeroIndex)
open Canon (InjectiveReplacement.prism)

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace CobordismProgram

variable {n : ℕ} {E : Type} [SmallCategory E]

/-- The comparison carries evaluation at an object to evaluation at it as a vertex of the
diagonal. -/
theorem comparison_evalAt (F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (H : E ⥤ SSet.{0})
    (e : E) (x : (F.obj (e, op (zeroIndex n))) _⦋0⦌) :
    comparison n F H ≫
        coherentNat.evalAt (F := F) (G := forgetIndex n E ⋙ H) (e, op (zeroIndex n)) x =
      coherentNat.evalAt (F := (diagonalAlongOver (diagonalIndex n) E).obj F) (G := H) e x := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ congrArg SSet.yonedaEquiv ?_
  set K := SSet.stdSimplex.{0}.obj l.unop
  let x₀ : E × (Fin n → SimplexCategory)ᵒᵖ := (e, op (zeroIndex n))
  let σ := ComposableArrows.mk₀ x₀
  let ψ := HigherCat.Bridge.coherentEquiv _ H K φ
  let u := (diagonalOverEquiv (δ := diagonalIndex n) (F ⋙ tensorRight K) _).symm ψ
  let w := toSingAt (δ := diagonalIndex n)
    (X := (Functor.curry.obj (F ⋙ tensorRight K)).obj e) (𝟙 _) (op (zeroIndex n))
  change lift (SSet.const x) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫
      (HigherCat.Bridge.exchange (F.obj x₀) (Δ[0] : SSet.{0}) K).inv ≫
        InjectiveReplacement.prism (u.app x₀ ≫ (powerToCobar n H).app x₀) σ (𝟙 x₀) = _
  refine (congrArg (_ ≫ _ ≫ ·) (prism_comp_powerToCobar (H := H) (u.app x₀) σ (𝟙 x₀))).trans ?_
  have hu : uncurry (u.app x₀) = w ≫ ψ.app e := uncurry_curry _
  refine (congrArg (fun c ↦ _ ≫ _ ≫ pairFirst σ (𝟙 x₀) _ ≫
    InjectiveReplacement.prism c (σ ⋙ forgetIndex n E) (𝟙 e)) hu).trans ?_
  refine (congrArg (_ ≫ _ ≫ pairFirst σ (𝟙 x₀) _ ≫ ·) (Canon.InjectiveReplacement.prism_comp w
    (ψ.app e) (σ ⋙ forgetIndex n E) (𝟙 e))).trans ?_
  have hφ : φ.1 = HigherCat.Bridge.ofNaturalFamily ψ :=
    (congrArg Subtype.val ((HigherCat.Bridge.coherentEquiv _ H K).symm_apply_apply φ)).symm
  rw [hφ]
  change _ = lift (SSet.const (Y := ((diagonalAlongOver (diagonalIndex n) E).obj F).obj e) x)
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫
      (HigherCat.Bridge.exchange (((diagonalAlongOver (diagonalIndex n) E).obj F).obj e)
        (Δ[0] : SSet.{0}) K).inv ≫
        InjectiveReplacement.prism (ψ.app e) (σ ⋙ forgetIndex n E) (𝟙 e)
  simp only [← Category.assoc]
  refine congrArg (· ≫ InjectiveReplacement.prism (ψ.app e) (σ ⋙ forgetIndex n E) (𝟙 e)) ?_
  ext q t
  refine Prod.ext ?_ rfl
  change (F.map (_ : x₀ ⟶ (e, op ((diagonalIndex n).obj q.unop)))).app q
      ((F.obj x₀).map (_ : op (⦋0⦌ : SimplexCategory) ⟶ q) x) =
    (F.map (_ : x₀ ⟶ (e, op ((diagonalIndex n).obj q.unop)))).app q ((F.obj x₀).map _ x)
  refine congrArg (fun a : x₀ ⟶ (e, op ((diagonalIndex n).obj q.unop)) ↦
    (F.map a).app q ((F.obj x₀).map _ x)) (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  exact SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))

/-- The comparison with constant n-uple simplicial spaces carries evaluation at an object to
evaluation at it as a vertex of the realisation. -/
theorem constantComparison_evalAt (A : E ⥤ NUpleSimplicialSpace.{0} n) (D : E ⥤ SSet.{0}) (e : E)
    (x : ((A.obj e).obj (op (zeroIndex n))) _⦋0⦌) :
    constantComparison A D ≫ coherentNat.evalAt (F := Functor.uncurry.obj A)
        (G := Functor.uncurry.obj (D ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ))
        (e, op (zeroIndex n)) x =
      coherentNat.evalAt (F := A ⋙ realisation n) (G := D) e x := by
  have h : coherentNat.postcomp (Functor.uncurry.obj A) (constantUncurryIso n D).hom ≫
      coherentNat.evalAt (e, op (zeroIndex n)) x =
      coherentNat.evalAt (F := Functor.uncurry.obj A) (G := forgetIndex n E ⋙ D)
        (e, op (zeroIndex n)) x := rfl
  rw [constantComparison, Category.assoc, Category.assoc, h]
  refine (congrArg (coherentNat.precomp (uncurryDiagonalIso A).hom D ≫ ·)
    (comparison_evalAt (Functor.uncurry.obj A) D e x)).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

end CobordismProgram
