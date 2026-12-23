import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.HoCatDiscrete
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.CobordismProgram.MonotoneSquareAdjoint
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The homotopy category of the unit and the object `Z`

The truncation of the 2-category of the unit and `Z` with one-way 2-morphisms has exactly one
morphism between any two objects one of which is `Z`, isomorphic objects are equal, and a
symmetric monoidal structure read off it multiplies truth values, so `Z` is its own dual.

## Main definitions and results

* `HigherCat.monotoneSquareHo.truth`: the truth value of an object.
* `HigherCat.monotoneSquareHo.below`: the action of the 1-morphisms on the truth values below.
* `HigherCat.monotoneSquareHo.hom_unique`, `monotoneSquareHo.truth_eq_of_iso`
* `HigherCat.monotoneSquareHo.truth_tensor`, `monotoneSquareHo.nonempty_exactPairing`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat.NUpleSimplicialSpace (truncation objMap)

namespace HigherCat.monotoneSquareHo

/-- One of the two targets. -/
abbrev target (up : Bool) : NUpleSimplicialSpace.{0} 2 := (monotoneSquareGamma up).obj (1 : ℕ)

/-- Its truncation, with the 1-morphisms only. -/
abbrev truncTarget (up : Bool) : NUpleSimplicialSpace.{0} 1 :=
  (monotoneSquareGamma up ⋙ truncation 1 1).obj (1 : ℕ)

variable {up : Bool}

/-- The truth value of an object: `true` for the unit, `false` for `Z`. -/
def truth (x : (truncTarget up).Obj) : Bool :=
  ((show MonoidChain (monotoneSquares up 0 0) 1 from x).1 0 1).1.val 0 0 0 0

/-- An object is determined by its truth value. -/
theorem truth_injective : Function.Injective (truth (up := up)) := fun _ _ h =>
  MonoidChain.ext_one (monotoneSquares.ext_of_zero h)

/-- The object with a given truth value. -/
def object (up z : Bool) : (target up).Obj :=
  (MonoidChain.ofList
    [⟨ZeroLineSquare.ofChain 0 (ZeroLineChain.alternating 0 z z z), monotoneSquares.mem_zero _⟩]
    1 : MonoidChain (monotoneSquares up 0 0) 1)

/-- The edge of an arrow. -/
noncomputable def arrowEdge {x y : (truncTarget up).Obj}
    (f : ((truncTarget up).homSpace x y).Obj) : SSet.Edge (X := monotoneSquareCol up 1 0) x y :=
  discreteSpace.homObjEquiv (monotoneSquareCol up 1 0) x y f

/-- The pasting diagram of an arrow. -/
noncomputable def arrowSquare {x y : (truncTarget up).Obj}
    (f : ((truncTarget up).homSpace x y).Obj) : ZeroLineSquare 1 0 :=
  ((show MonoidChain (monotoneSquares up 1 0) 1 from (arrowEdge f).edge).1 0 1).1

/-- The ends of an arrow. -/
theorem arrowSquare_ends {x y : (truncTarget up).Obj} (f : ((truncTarget up).homSpace x y).Obj) :
    (arrowSquare f).val 0 0 0 0 = truth x ∧ (arrowSquare f).val 1 1 0 0 = truth y :=
  ⟨congrArg truth (arrowEdge f).src_eq, congrArg truth (arrowEdge f).tgt_eq⟩

/-- An arrow is below its two objects. -/
theorem arrowSquare_eq_false {x y : (truncTarget up).Obj}
    (f : ((truncTarget up).homSpace x y).Obj) (h : truth x = false ∨ truth y = false) :
    (arrowSquare f).val 0 1 0 0 = false := by
  have k := (arrowSquare f).and₁ 0 0 1 0 0 (by decide) (by decide)
  have k' := (arrowSquare f).and₁ 0 1 1 0 0 (by decide) (by decide)
  obtain ⟨h₀, h₁⟩ := arrowSquare_ends f
  rcases h with h | h
  · rw [← k, h₀, h, Bool.false_and]
  · rw [← k', h₁, h, Bool.and_false]

/-- Between two objects one of which is `Z` there is only one arrow. -/
theorem arrow_unique {x y : (truncTarget up).Obj} (f g : ((truncTarget up).homSpace x y).Obj)
    (h : truth x = false ∨ truth y = false) : f = g := by
  refine (discreteSpace.homObjEquiv (monotoneSquareCol up 1 0) x y).injective (SSet.Edge.ext ?_)
  refine MonoidChain.ext_one (M := monotoneSquares up 1 0) (Subtype.ext (ZeroLineSquare.ext ?_))
  funext a b u v
  show (arrowSquare f).val a b u v = (arrowSquare g).val a b u v
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  have e := (arrowSquare_eq_false f h).trans (arrowSquare_eq_false g h).symm
  fin_cases a <;> fin_cases b
  · exact (arrowSquare_ends f).1.trans (arrowSquare_ends g).1.symm
  · exact e
  · exact ((arrowSquare f).symm₁ 1 0 0 0).trans (e.trans ((arrowSquare g).symm₁ 0 1 0 0))
  · exact (arrowSquare_ends f).2.trans (arrowSquare_ends g).2.symm

/-- Between any two objects there is an arrow. -/
theorem exists_arrow (x y : (truncTarget up).Obj) :
    Nonempty ((truncTarget up).homSpace x y).Obj := by
  refine ⟨(discreteSpace.homObjEquiv (monotoneSquareCol up 1 0) x y).symm
    (SSet.Edge.mk (MonoidChain.ofList [⟨ZeroLineSquare.ofChain 0
      (ZeroLineChain.alternating 1 (truth x) (truth y) false), monotoneSquares.mem_zero _⟩] 1 :
        MonoidChain (monotoneSquares up 1 0) 1) ?_ ?_)⟩
  · refine truth_injective ?_
    cases h : truth x <;> cases h' : truth y <;> rfl
  · refine truth_injective ?_
    cases h : truth x <;> cases h' : truth y <;> rfl

/-- Between two objects there is exactly one morphism when one of them is `Z`. -/
theorem hom_unique {p q : hoCat (truncTarget up)}
    (h : truth p.as = false ∨ truth q.as = false) (f g : p ⟶ q) : f = g := by
  have hS : IsSegalSpace (truncTarget up).zeroSlice :=
    isSegalSpace_comp_discrete_of_isStrictSegal (monotoneSquareCol up 1 0)
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hS f
  obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hS g
  exact congrArg hoCat.homMk (arrow_unique a b h)

/-- The truth value of an edge at two of its vertices. -/
def edgeValue {x y : (truncTarget up).Obj} (e : SSet.Edge (X := monotoneSquareCol up 1 0) x y)
    (a b : Fin 2) : Bool :=
  ((show MonoidChain (monotoneSquares up 1 0) 1 from e.edge).1 0 1).1.val a b 0 0

/-- The 1-morphisms act on the truth values below their source: the functor sends an object to
the truth values below it and an arrow to the conjunction with its truth value. -/
noncomputable def below (up : Bool) : hoCat (truncTarget up) ⥤ Type :=
  discreteSpace.hoCatLift (monotoneSquareCol up 1 0)
    (fun x => {v : Bool // v = true → truth (up := up) x = true})
    (fun x y e => ↾fun v => ⟨v.1 && edgeValue e 0 1, fun h => by
      have k := ((show MonoidChain (monotoneSquares up 1 0) 1 from e.edge).1 0 1).1.and₁
        0 1 1 0 0 (by decide) (by decide)
      change (edgeValue e 0 1 && edgeValue e 1 1) = edgeValue e 0 1 at k
      rw [show edgeValue e 1 1 = truth y from congrArg truth e.tgt_eq] at k
      cases hy : truth (up := up) y <;> simp_all⟩)
    (fun x => by
      refine ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_
      show (v.1 && truth (up := up) x) = v.1
      cases hv : v.1
      · rfl
      · exact v.2 hv)
    (fun x y z e₀ e₁ e₂ c => by
      refine ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_
      show (v.1 && edgeValue e₀ 0 1 && edgeValue e₁ 0 1) = (v.1 && edgeValue e₂ 0 1)
      have k := ((show MonoidChain (monotoneSquares up 2 0) 1 from c.simplex).1 0 1).1.and₁
        0 1 2 0 0 (by decide) (by decide)
      rw [Bool.and_assoc]
      unfold edgeValue
      rw [← c.d₀, ← c.d₁, ← c.d₂]
      exact congrArg (v.1 && ·) k)

/-- Isomorphic objects are equal. -/
theorem truth_eq_of_iso {p q : hoCat (truncTarget up)} (i : p ≅ q) : truth p.as = truth q.as := by
  have key : ∀ {p q : hoCat (truncTarget up)} (i : p ≅ q), truth p.as = true →
      truth q.as = true := by
    intro p q i hp
    by_contra hq
    let e := ((below up).mapIso i).toEquiv
    have h := e.injective (a₁ := ⟨true, fun _ => hp⟩) (a₂ := ⟨false, fun h => nomatch h⟩)
      (Subtype.ext ((Bool.eq_false_iff.2 fun h => hq ((e _).2 h)).trans
        (Bool.eq_false_iff.2 fun h => hq ((e _).2 h)).symm))
    exact Bool.noConfusion (congrArg Subtype.val h : true = false)
  exact Bool.eq_iff_iff.2 ⟨key i, key i.symm⟩

section Monoidal

variable [MonoidalCategory (hoCat (truncTarget up))] [SymmetricCategory (hoCat (truncTarget up))]

/-- The unit of a structure read off the target is the object `1`. -/
theorem truth_unit (h : Nonempty (InducedComparisons (monotoneSquareGamma up ⋙ truncation 1 1))) :
    truth (𝟙_ (hoCat (truncTarget up))).as = true := by
  obtain ⟨-, -, ε, -, -, -⟩ := h
  let T : ((monotoneSquareGamma up ⋙ truncation 1 1).obj (0 : ℕ)).Obj :=
    MonoidChain.unit (monotoneSquares up 0 0) 0
  exact (truth_eq_of_iso (ε.app (hoCat.mk T))).trans rfl

/-- The product of a structure read off the target is the conjunction. -/
theorem truth_tensor (h : Nonempty (InducedComparisons (monotoneSquareGamma up ⋙ truncation 1 1)))
    (p q : hoCat (truncTarget up)) : truth (p ⊗ q).as = (truth p.as && truth q.as) := by
  obtain ⟨-, τ, -, -, -, -⟩ := h
  let a (z : Bool) : monotoneSquares up 0 0 :=
    ⟨ZeroLineSquare.ofChain 0 (ZeroLineChain.alternating 0 z z z), monotoneSquares.mem_zero _⟩
  let T : ((monotoneSquareGamma up ⋙ truncation 1 1).obj (2 : ℕ)).Obj :=
    (MonoidChain.ofList [a (truth p.as), a (truth q.as)] 2 :
      MonoidChain (monotoneSquares up 0 0) 2)
  have h₀ : truth (objMap ((monotoneSquareGamma up ⋙ truncation 1 1).map
      (SegalGamma.segalMorphism 2 0)) T) = truth p.as := by
    cases h : truth p.as <;> cases h' : truth q.as <;> simp only [T, a, h, h'] <;>
      cases up <;> decide
  have h₁ : truth (objMap ((monotoneSquareGamma up ⋙ truncation 1 1).map
      (SegalGamma.segalMorphism 2 1)) T) = truth q.as := by
    cases h : truth p.as <;> cases h' : truth q.as <;> simp only [T, a, h, h'] <;>
      cases up <;> decide
  have h₂ : truth (objMap ((monotoneSquareGamma up ⋙ truncation 1 1).map
      (SegalGamma.ofFun ![1, 1])) T) = (truth p.as && truth q.as) := by
    cases h : truth p.as <;> cases h' : truth q.as <;> simp only [T, a, h, h'] <;>
      cases up <;> decide
  obtain ⟨x⟩ := p
  obtain ⟨y⟩ := q
  exact (truth_eq_of_iso ((eqToIso (congrArg hoCat.mk (truth_injective h₀).symm) ⊗ᵢ
    eqToIso (congrArg hoCat.mk (truth_injective h₁).symm)) ≪≫ τ.app (hoCat.mk T))).trans h₂

/-- `Z` is its own dual. -/
theorem nonempty_exactPairing
    (h : Nonempty (InducedComparisons (monotoneSquareGamma up ⋙ truncation 1 1)))
    {p : hoCat (truncTarget up)} (hp : truth p.as = false) : Nonempty (ExactPairing p p) := by
  have ht := truth_tensor h
  obtain ⟨η⟩ := exists_arrow (𝟙_ (hoCat (truncTarget up))).as (p ⊗ p).as
  obtain ⟨ε⟩ := exists_arrow (p ⊗ p).as (𝟙_ (hoCat (truncTarget up))).as
  exact ⟨{ coevaluation' := hoCat.homMk η
           evaluation' := hoCat.homMk ε
           coevaluation_evaluation' :=
             hom_unique (Or.inr ((ht _ _).trans (by simp [hp]))) _ _
           evaluation_coevaluation' :=
             hom_unique (Or.inl ((ht _ _).trans (by simp [hp]))) _ _ }⟩

end Monoidal

end HigherCat.monotoneSquareHo
