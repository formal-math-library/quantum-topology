/-
A cone of words of one number that grows.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.OrderedMonoid

/-!
# A growing letter

Among the words of natural numbers, the cone on a point with the word of the number `0` at its base
and that of the number `1` at the cone point.  It is no weak operadic colimit, because its product
grows.  The inclusions of the two ends of the letter are morphisms from it to the empty word.

## Main definitions

* `ComparisonTheorems.CompositeAlgebra.growingLetter`
-/

namespace ComparisonTheorems.CompositeAlgebra

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.MonoidBar

/-- The word of one number. -/
def letter (m : ℕ) : OrderedElements (orderedBarFunctor ℕ) := ⟨op (DeltaN.corolla 1), fun _ => m⟩

/-- The words of one number are ordered as the numbers. -/
def letterHom {a b : ℕ} (h : a ≤ b) : letter a ⟶ letter b :=
  (OrderedElements.fibreIncl (orderedBarFunctor ℕ) (op (DeltaN.corolla 1))).map
    (X := ⟨fun _ => a⟩) (Y := ⟨fun _ => b⟩) ⟨fun _ => h⟩

/-- The empty word. -/
def emptyWord : OrderedElements (orderedBarFunctor ℕ) := ⟨op (DeltaN.of fun _ => ⦋0⦌), Fin.elim0⟩

/-- The words of the numbers `0` and `1`. -/
def letters : ULift.{0} (Fin 2) ⥤ OrderedElements (orderedBarFunctor ℕ) where
  obj i := letter i.down
  map h := letterHom (leOfHom h)
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (Category.comp_id _).symm

/-- The end `i` of the letter, as a morphism to the empty word. -/
def toEmpty (i : Fin 2) : letters ⟶ (Functor.const _).obj emptyWord where
  app _ := ⟨Quiver.Hom.op fun _ => SimplexCategory.const _ _ i, fun j => j.elim0⟩
  naturality _ _ _ := rfl

/-- The projection of the cone on a point to the interval. -/
noncomputable def height : cone (Δ[0] : SSet.{0}) ⟶ nerve (ULift.{0} (Fin 2)) :=
  coneDesc (CartesianMonoidalCategory.snd _ _ ≫ (stdSimplex.isoNerve 1).hom)
    ((stdSimplex.isoNerve 1).hom.app _ (stdSimplex.obj₀Equiv.symm 1))
    (by rw [← Category.assoc, ι₁_snd, const_comp])

/-- The cone on a point with the word of `0` at its base and that of `1` at the cone point. -/
noncomputable def growingLetter :
    cone (Δ[0] : SSet.{0}) ⟶ (activeMorphisms (orderedBarProj ℕ) : SSet.{0}) :=
  toActivePart (height ≫ nerveMap letters) fun _ _ => ⟨rfl, rfl⟩

/-- The product of the growing letter at the cone point is not the least upper bound of the
products at its base. -/
theorem not_isLUB_growingLetter :
    ¬ IsLUB (Set.range fun k => wordProd (growingLetter.app _ ((coneBase _).app _ k)).1)
      (wordProd (growingLetter.app _ (coneVertex _)).1) := by
  have hv : ∀ l, wordProd (growingLetter.app _ l).1 = ((nerveEquiv (height.app _ l)).down : ℕ) :=
    fun _ => segProd_succ (fun _ : Fin 1 => _) 0 Nat.one_pos
  have h₀ : ∀ k, wordProd (growingLetter.app _ ((coneBase _).app _ k)).1 = 0 := fun k =>
    (hv _).trans (congrArg (fun f : Δ[0] ⟶ nerve (ULift (Fin 2)) =>
      ((nerveEquiv (f.app _ k)).down : ℕ)) (coneBase_coneDesc _ _ _))
  have h₁ : wordProd (growingLetter.app _ (coneVertex _)).1 = 1 := (hv _).trans
    (congrArg (fun v : (nerve (ULift (Fin 2))) _⦋0⦌ => ((nerveEquiv v).down : ℕ))
      (coneDesc_coneVertex _ _ _))
  intro h
  exact absurd (h₁.symm.le.trans (h.2 (Set.forall_mem_range.2 fun k => (h₀ k).le))) (by decide)

/-- The edge of `N(Δᵒᵖ)` from `[1]` to `[0]` given by the vertex `i`. -/
def endEdge (i : Fin 2) : (NDelta.{0} 1) _⦋1⦌ :=
  ComposableArrows.mk₁ (Quiver.Hom.op fun _ => SimplexCategory.const _ _ i :
    op (DeltaN.corolla.{0} 1) ⟶ op (DeltaN.of fun _ => ⦋0⦌))

/-- Each end of the growing letter is a transformation to the empty word with coCartesian
components. -/
theorem exists_toEmpty (i : Fin 2) :
    ∃ a : cone (Δ[0] : SSet.{0}) ⊗ Δ[1] ⟶ nerve (OrderedElements (orderedBarFunctor ℕ)),
      ι₀ ≫ a = growingLetter ≫ (activeMorphisms _).ι ∧ ι₁ ≫ a = const (nerveEquiv.symm emptyWord) ∧
      ∀ l, ∃ e, yonedaEquiv (CartesianMonoidalCategory.lift (const l) (𝟙 Δ[1]) ≫ a) = e ∧
        IsCoCartesianEdge (orderedBarProj ℕ) e ∧ (orderedBarProj ℕ).app _ e = endEdge i := by
  refine ⟨height ▷ Δ[1] ≫ nerveHomotopy (toEmpty i), ?_, ?_, fun l => ⟨_, rfl, ?_⟩⟩
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
    rfl
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, nerveMap_const]
    exact comp_const _ _
  · rw [component_whiskerRight_nerveHomotopy]
    exact ⟨(OrderedElements.isCoCartesianEdge_iff _ _).2 (funext fun j => j.elim0),
      nerveMap_app_mk₁ _ _⟩

end ComparisonTheorems.CompositeAlgebra
