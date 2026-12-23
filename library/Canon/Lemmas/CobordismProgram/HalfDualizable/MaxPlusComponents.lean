import Canon.CobordismProgram.HalfDualizable
import Canon.Lemmas.CobordismProgram.HalfDualizable.MaxPlusTarget
import Canon.Lemmas.CobordismProgram.HalfDualizable.Reading

/-!
# The space of objects of the max-plus target is not discrete

The powers of the three-point space over two one-element sets are different objects of the
max-plus target that are isomorphic, and so joined by a path in its space of objects.

## Main results

* `CobordismProgram.HalfDualizableTarget.exists_ne_π₀_eq_threePoints`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram.HalfDualizableTarget

/-- The finite set under a point of the space of objects. -/
def underlyingSet (z : (maxPlusGamma.obj (1 : ℕ)).Obj) : setCat :=
  (((show ComposableArrows (Core (Fin 1 ⥤ ChainCat setCat ⦋0⦌)) 0 from z).obj 0).of.obj 0).obj

/-- The three points at the element `p` and those at the element `q`, matched. -/
def relabelHom (p q : ℕ) : Colouring.single {p} ⟶ Colouring.single {q} where
  val j a b := if j = 1 then -(if a p = b q then 0 else 1) else 0
  val_zero _ _ := if_neg (by decide)
  le_add_dist j a a' b b' := by
    fin_cases j
    · simp [Colouring.dist_zero]
    · have ha : ((Colouring.single {p})).dist 1 a a' = if a p = a' p then 0 else 1 := by
        rw [Colouring.dist, Finset.sum_eq_single p] <;> simp +contextual [Colouring.single,
          Colouring.mem_support]
      have hb : ((Colouring.single {q})).dist 1 b b' = if b q = b' q then 0 else 1 := by
        rw [Colouring.dist, Finset.sum_eq_single q] <;> simp +contextual [Colouring.single,
          Colouring.mem_support]
      simp only [Fin.mk_one, ↓reduceIte, ha, hb]
      split_ifs <;> grind

/-- Matching there and back is the identity. -/
theorem relabelHom_comp (p q : ℕ) :
    relabelHom p q ≫ relabelHom q p = 𝟙 (Colouring.single {p}) := by
  refine Colouring.Hom.ext (funext fun j => funext fun a => funext fun z => ?_)
  rw [Colouring.id_val, Colouring.comp_val]
  fin_cases j
  · simp [Colouring.compVal, Colouring.Hom.val_zero, Colouring.dist_zero]
  · have hd : ((Colouring.single {p})).dist 1 a z = if a p = z p then 0 else 1 := by
      rw [Colouring.dist, Finset.sum_eq_single p] <;> simp +contextual [Colouring.single,
        Colouring.mem_support]
    simp only [Fin.mk_one, hd]
    refine le_antisymm (Colouring.compVal_le fun b => ?_) ?_
    · simp only [relabelHom, ↓reduceIte]
      split_ifs <;> grind
    · refine le_trans ?_ (Colouring.le_compVal _ _ _ _ (fun _ => a p) _)
      simp [relabelHom]

/-- The space of objects of the max-plus target is not discrete: the three-point space is joined
by a path to another object. -/
theorem exists_ne_π₀_eq_threePoints :
    ∃ z : (maxPlusGamma.obj (1 : ℕ)).core _⦋0⦌, z ≠ threePoints ∧
      SSet.π₀.mk z = SSet.π₀.mk (show (maxPlusGamma.obj (1 : ℕ)).core _⦋0⦌ from threePoints) := by
  let G := Core (Fin 1 ⥤ ChainCat setCat ⦋0⦌)
  let pt : Finset ℕ → G := fun S => Core.mk (ComposableArrows.mk₀ ⟨setObj S⟩)
  let i : setObj {1} ≅ setObj {0} :=
    ⟨relabelHom 1 0, relabelHom 0 1, relabelHom_comp 1 0, relabelHom_comp 0 1⟩
  let γ : pt {1} ⟶ pt {0} := ⟨ComposableArrows.isoMk₀ ((singleChain setCat).mapIso i)⟩
  refine ⟨show (maxPlusGamma.obj (1 : ℕ)).core _⦋0⦌ from ComposableArrows.mk₀ (pt {1}), ?_,
    SSet.π₀.sound (SSet.Edge.mk
      (show (maxPlusGamma.obj (1 : ℕ)).core _⦋1⦌ from ComposableArrows.mk₁ γ)
      (ComposableArrows.ext₀ rfl)
      (ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))))⟩
  intro h
  have e : (setObj {1} : setCat) = setObj {0} := congrArg underlyingSet h
  have := congrArg (fun c : Colouring 1 => c.colour 1) e
  simp [Colouring.single] at this

end CobordismProgram.HalfDualizableTarget
