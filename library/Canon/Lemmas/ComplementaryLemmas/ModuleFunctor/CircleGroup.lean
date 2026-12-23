import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.Lemmas.SSet.KanOfAddCommGroup
import Mathlib.Algebra.Category.Grp.Basic

/-!
# A simplicial abelian group with the homotopy type of a circle

The `n`-simplices of `circleGroup` are the additive functions on the edges of the `n`-simplex. It has
one vertex, and it is not contractible.

## Main results

* `ComplementaryLemmas.ModuleFunctor.not_isWeakEquivalence_circleGroup`
-/

open CategoryTheory Simplicial Opposite

namespace ComplementaryLemmas.ModuleFunctor

/-- The additive functions on the pairs of points of a set. -/
def cocycles (I : Type) : AddSubgroup (I → I → ℤ) where
  carrier := {f | ∀ i j k, f i j + f j k = f i k}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg i j k := (add_add_add_comm _ _ _ _).trans (congrArg₂ _ (hf i j k) (hg i j k))
  neg_mem' hf i j k := (neg_add _ _).symm.trans (congrArg _ (hf i j k))

/-- The additive functions on the edges of the simplices, a simplicial abelian group. -/
def circleGroup : SimplicialObject AddCommGrpCat.{0} where
  obj n := .of (cocycles (Fin (n.unop.len + 1)))
  map θ := AddCommGrpCat.ofHom
    { toFun f := ⟨fun i j ↦ f.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j), fun _ _ _ ↦ f.2 _ _ _⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The space of `circleGroup`. -/
abbrev circleSpace : SSet.{0} :=
  ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat)).obj circleGroup

theorem kanComplex_circleSpace : circleSpace.KanComplex :=
  let _ (k : SimplexCategoryᵒᵖ) : AddCommGroup (circleSpace.obj k) :=
    inferInstanceAs (AddCommGroup (circleGroup.obj k))
  SSet.kanComplex_of_addCommGroup _ fun θ ↦ (circleGroup.map θ).hom.map_add

/-- The circle has one vertex. -/
theorem subsingleton_circleSpace : Subsingleton (circleSpace _⦋0⦌) := by
  have h (f : cocycles (Fin 1)) : f = 0 := Subtype.ext (funext fun i ↦ funext fun j ↦ by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact add_eq_left.1 (f.2 0 0 0))
  exact ⟨fun f g ↦ (h f).trans (h g).symm⟩

/-- The length of an edge. -/
def length (f : circleSpace _⦋1⦌) : ℤ := f.1 0 1

/-- Homotopic maps to the circle take a loop to loops of the same length. -/
theorem length_eq_of_homotopy {X : SSet.{0}} {a b : X ⟶ circleSpace} (H : SSet.Homotopy a b)
    (e : X _⦋1⦌) (he : X.δ 0 e = X.δ 1 e) : length (a.app _ e) = length (b.app _ e) := by
  obtain ⟨K⟩ : Nonempty (SimplicialObject.Homotopy a b) := ⟨H.toSimplicialObjectHomotopy⟩
  let c₀ : circleSpace _⦋2⦌ := K.h (n := 1) 0 e
  let c₁ : circleSpace _⦋2⦌ := K.h (n := 1) 1 e
  have h₁ := ConcreteCategory.congr_hom (K.h_zero_comp_δ_zero 1) e
  have h₂ := ConcreteCategory.congr_hom (K.h_last_comp_δ_last 1) e
  have h₃ := ConcreteCategory.congr_hom (K.h_succ_comp_δ_castSucc_succ (n := 0) 0) e
  have h₄ := ConcreteCategory.congr_hom
    (K.h_castSucc_comp_δ_succ_of_lt (n := 0) 1 0 Fin.zero_lt_one) e
  have h₅ := ConcreteCategory.congr_hom (K.h_succ_comp_δ_castSucc_of_lt (n := 0) 0 0 le_rfl) e
  replace h₁ : c₀.1 1 2 = length (b.app _ e) := congrArg length h₁
  replace h₂ : c₁.1 0 1 = length (a.app _ e) := congrArg length h₂
  replace h₃ : c₁.1 0 2 = c₀.1 0 2 := congrArg length h₃
  replace h₄ : c₀.1 0 1 = length (K.h (n := 0) 0 (X.δ 1 e)) := congrArg length h₄
  replace h₅ : c₁.1 1 2 = length (K.h (n := 0) 0 (X.δ 0 e)) := congrArg length h₅
  have := c₀.2 0 1 2
  have := c₁.2 0 1 2
  rw [he] at h₅
  omega

/-- **The circle is not contractible.** -/
theorem not_isWeakEquivalence_circleGroup :
    ¬ SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from circleSpace) := fun h ↦ by
  have := kanComplex_circleSpace
  obtain ⟨c, hc⟩ := (h circleSpace).1 (𝟙 _)
  let e : circleSpace _⦋1⦌ := ⟨fun i j ↦ (j : ℤ) - i, fun i j k ↦ sub_add_sub_cancel' _ _ _⟩
  have he (a b : circleSpace ⟶ circleSpace)
      (h : Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b)) a b) :
      length (a.app _ e) = length (b.app _ e) := by
    induction h with
    | rel a b h => exact length_eq_of_homotopy h.some e (subsingleton_circleSpace.elim _ _)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let x := (SSet.stdSimplex.isTerminalObj₀.from circleSpace).app _ e
  have hx : x = (Δ[0] : SSet.{0}).σ 0 ((Δ[0] : SSet.{0}).δ 0 x) :=
    SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₀ : length (c.app _ x) = length (circleSpace.σ 0 (c.app _ ((Δ[0] : SSet.{0}).δ 0 x))) :=
    congrArg length ((congrArg (c.app _) hx).trans (SSet.σ_naturality_apply c 0 _))
  have h₁ : length (circleSpace.σ 0 (c.app _ ((Δ[0] : SSet.{0}).δ 0 x))) = 0 :=
    congrArg (fun f : circleSpace _⦋0⦌ ↦ f.1 0 0) (subsingleton_circleSpace.elim _
      (0 : cocycles (Fin 1)))
  exact zero_ne_one ((h₀.trans h₁).symm.trans (he _ _ hc))

end ComplementaryLemmas.ModuleFunctor
