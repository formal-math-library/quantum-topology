/-
Cocones under a diagram on the factorisations that define a relative tensor product.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Cocones
import Canon.Lemmas.FurtherNotions.CompositeChains.BarFactorisations

/-!
# Cocones under the bar construction

The relative tensor product of two bimodules is the colimit of a diagram on the factorisations of
the morphism from `[1]` onto the end points of `[2]`.  These factorisations are the chains from `0`
to `2` without gaps.  The chain `0, 1, 2` maps to every other, and the two maps to `0, 1, 1, 2` are
the first faces of the two-sided bar construction: a 2-cell between the 1-cells of two cocones at
`0, 1, 2` extends to all chains as soon as its transports along these two maps agree.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.barShape`: the shape of the bar construction.
* `ComparisonTheorems.TCPresentation.IsBarChain`: the chains from `0` to `2` without gaps;
  `ComparisonTheorems.TCPresentation.barVertex` and `ComparisonTheorems.TCPresentation.barEdge` are the vertices
  and edges that belong to them.
* `ComparisonTheorems.TCPresentation.Diagrams.existsUnique_hom_bar`: the extension of 2-cells.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Opposite InfinityCat DeltaN
open FurtherNotions.CompositeChains

namespace ComparisonTheorems.TCPresentation

variable {q r : ℕ}

/-- A chain of elements of `[2]` from `0` to `2` without gaps. -/
structure IsBarChain (x : Fin (r + 1) →o Fin 3) : Prop where
  /-- The chain begins with `0`. -/
  zero : x 0 = 0
  /-- The chain ends with `2`. -/
  last : x (Fin.last r) = 2
  /-- The chain has no gap. -/
  cellular (i : Fin r) : (x i.succ : ℕ) ≤ (x i.castSucc : ℕ) + 1

/-- A chain from `0` to `2` without gaps as a factorisation of the morphism onto the end points. -/
def barChain {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) : ActCell endPoints.{u} :=
  ⟨⟨of fun _ => ⦋r⦌, fun _ => SimplexCategory.mkOfLe 0 (Fin.last _) (Fin.zero_le _),
    fun _ => SimplexCategory.Hom.mk x⟩, fun _ => ⟨rfl, rfl⟩, fun _ => hx.cellular,
    funext fun k => by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      fin_cases i
      · exact hx.zero
      · exact hx.last⟩

/-- The morphism of factorisations of a map of chains that preserves the ends. -/
def barChainMap {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) {y : Fin (q + 1) →o Fin 3}
    (hy : IsBarChain y) (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) (h₀ : t 0 = 0)
    (h₁ : t (Fin.last q) = Fin.last r) : barChain.{u} hy ⟶ barChain hx :=
  ⟨fun _ => SimplexCategory.Hom.mk t, funext fun k => by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      fin_cases i
      · exact h₀
      · exact h₁, funext fun k => by
      refine SimplexCategory.Hom.ext _ _ h⟩

/-- The shape of the two-sided bar construction: the factorisations of the morphism onto the end
points of `[2]`. -/
abbrev barShape : SSet.{u} :=
  nerve (ActCell endPoints.{u})ᵒᵖ

/-- The vertex of a chain from `0` to `2` without gaps. -/
def barVertex {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) : barShape.{u} _⦋0⦌ :=
  nerveEquiv.symm (op (barChain hx))

/-- The edge of a map of chains that preserves the ends. -/
def barEdge {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) {y : Fin (q + 1) →o Fin 3}
    (hy : IsBarChain y) (t : Fin (q + 1) →o Fin (r + 1)) (h : x.comp t = y) (h₀ : t 0 = 0)
    (h₁ : t (Fin.last q) = Fin.last r) : Edge (barVertex.{u} hx) (barVertex hy) :=
  nerve.edgeMk (barChainMap.{u} hx hy t h h₀ h₁).op

section Homs

variable {x : Fin (r + 1) →o Fin 3} {hx : IsBarChain x} {a : ActCell endPoints.{u}}

/-- A morphism from a chain to a factorisation is determined by its values. -/
theorem barChain_hom_ext {f g : barChain hx ⟶ a}
    (h : ∀ i : Fin (r + 1), (f.1 0).toOrderHom i = (g.1 0).toOrderHom i) : f = g :=
  Subtype.ext (funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

variable (hx) in
/-- A monotone map that preserves the ends and is compatible with the maps to `[2]` is a morphism
from a chain to a factorisation. -/
theorem exists_barChain_hom (t : Fin (r + 1) →o Fin ((a.mid.shape 0).len + 1))
    (h : ∀ i, (a.cell 0).toOrderHom (t i) = x i) (h₀ : t 0 = 0) (h₁ : t (Fin.last r) = Fin.last _) :
    ∃ f : barChain hx ⟶ a, (f.1 0).toOrderHom = t := by
  refine ⟨⟨fun k => (Subsingleton.elim 0 k) ▸ SimplexCategory.Hom.mk t, funext fun k => ?_,
    funext fun k => ?_⟩, rfl⟩ <;>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)) <;>
    obtain rfl : k = 0 := Subsingleton.elim k 0
  · fin_cases i
    · exact h₀.trans (a.2.1 0).1.symm
    · exact h₁.trans (a.2.1 0).2.symm
  · exact h i

/-- A morphism from a chain to a factorisation preserves the first element. -/
theorem barChain_hom_zero (f : barChain hx ⟶ a) : (f.1 0).toOrderHom (0 : Fin (r + 1)) = 0 :=
  (congrArg (fun g : corolla.{u} 1 ⟶ a.mid => (g 0).toOrderHom 0) f.2.1).trans (a.2.1 0).1

/-- A morphism from a chain to a factorisation preserves the last element. -/
theorem barChain_hom_last (f : barChain hx ⟶ a) :
    (f.1 0).toOrderHom (Fin.last r) = Fin.last _ :=
  (congrArg (fun g : corolla.{u} 1 ⟶ a.mid => (g 0).toOrderHom 1) f.2.1).trans (a.2.1 0).2

/-- A morphism from a chain to a factorisation is compatible with the maps to `[2]`. -/
theorem cell_barChain_hom (f : barChain hx ⟶ a) (i : Fin (r + 1)) :
    (a.cell 0).toOrderHom ((f.1 0).toOrderHom i) = x i :=
  congrArg (fun g : (barChain hx).mid ⟶ of.{u} two => (g 0).toOrderHom i) f.2.2

end Homs

/-! ### The first faces of the bar construction -/

/-- The chain `0, 1, 2` has no gap. -/
theorem isBarChain_id : IsBarChain (OrderHom.id : Fin 3 →o Fin 3) :=
  ⟨rfl, rfl, fun _ => le_rfl⟩

/-- The chain `0, 1, 1, 2`. -/
def barOne : Fin 4 →o Fin 3 :=
  ⟨![0, 1, 1, 2], by decide⟩

/-- The chain `0, 1, 1, 2` has no gap. -/
theorem isBarChain_barOne : IsBarChain barOne :=
  ⟨rfl, rfl, by decide⟩

/-- The inclusion of `0, 1, 2` in `0, 1, 1, 2` that takes the first `1`. -/
def cutFst : Fin 3 →o Fin 4 :=
  ⟨![0, 1, 3], by decide⟩

/-- The inclusion of `0, 1, 2` in `0, 1, 1, 2` that takes the second `1`. -/
def cutSnd : Fin 3 →o Fin 4 :=
  ⟨![0, 2, 3], by decide⟩

/-- Taking the first `1` of `0, 1, 1, 2` gives `0, 1, 2`. -/
theorem barOne_comp_cutFst : barOne.comp cutFst = OrderHom.id := by
  ext i; fin_cases i <;> rfl

/-- Taking the second `1` of `0, 1, 1, 2` gives `0, 1, 2`. -/
theorem barOne_comp_cutSnd : barOne.comp cutSnd = OrderHom.id := by
  ext i; fin_cases i <;> rfl

/-- Two morphisms from the chain `0, 1, 2`, in their order, are the restrictions of one morphism
from `0, 1, 1, 2`. -/
theorem exists_barOne_hom {a : ActCell endPoints.{u}} (f g : barChain isBarChain_id ⟶ a)
    (h : (f.1 0).toOrderHom (1 : Fin 3) ≤ (g.1 0).toOrderHom (1 : Fin 3)) :
    ∃ e : barChain isBarChain_barOne ⟶ a,
      barChainMap isBarChain_barOne isBarChain_id cutFst barOne_comp_cutFst rfl rfl ≫ e = f ∧
        barChainMap isBarChain_barOne isBarChain_id cutSnd barOne_comp_cutSnd rfl rfl ≫ e = g := by
  have hm : Monotone (![0, (f.1 0).toOrderHom (1 : Fin 3), (g.1 0).toOrderHom (1 : Fin 3),
      Fin.last _] : Fin 4 → _) := by simp [Fin.le_last, h]
  obtain ⟨e, he⟩ := exists_barChain_hom (a := a) isBarChain_barOne ⟨_, hm⟩ (fun i => by
    fin_cases i
    · exact cell_zero
    · exact cell_barChain_hom f (1 : Fin 3)
    · exact cell_barChain_hom g (1 : Fin 3)
    · exact cell_last) rfl rfl
  refine ⟨e, barChain_hom_ext fun i => ?_, barChain_hom_ext fun i => ?_⟩
  · refine (DFunLike.congr_fun he (cutFst i)).trans ?_
    fin_cases i
    · exact (barChain_hom_zero f).symm
    · rfl
    · exact (barChain_hom_last f).symm
  · refine (DFunLike.congr_fun he (cutSnd i)).trans ?_
    fin_cases i
    · exact (barChain_hom_zero g).symm
    · rfl
    · exact (barChain_hom_last g).symm

namespace Diagrams

variable {B : Type v} [Bicategory.{w, w'} B] {X : Diagrams barShape.{u} B} {Z : B}
  {F G : X ⟶ const _ Z}

/-- **Extension of 2-cells between cocones under the bar construction.**  A 2-cell between the
1-cells of two cocones at the chain `0, 1, 2` extends to exactly one modification if its transports
along the two inclusions in `0, 1, 1, 2` agree. -/
theorem existsUnique_hom_bar
    (θ : leg F (barVertex isBarChain_id) ⟶ leg G (barVertex isBarChain_id))
    (hθ : transport F G (barEdge isBarChain_barOne _ cutFst barOne_comp_cutFst rfl rfl) θ =
      transport F G (barEdge isBarChain_barOne _ cutSnd barOne_comp_cutSnd rfl rfl) θ) :
    ∃! α : F ⟶ G, α.app (barVertex isBarChain_id) = θ := by
  refine existsUnique_hom_nerve (fun a => ?_) (fun {a} f g => ?_) θ hθ
  · obtain ⟨j, hj⟩ := exists_toOrderHom_eq_one (a.unop.cell 0) (a.unop.2.2.1 0) cell_zero cell_last
    have hm : Monotone (![0, j, Fin.last _] : Fin 3 → _) := by simp [Fin.le_last]
    exact ⟨(exists_barChain_hom (a := a.unop) isBarChain_id ⟨_, hm⟩ (fun i => by
      fin_cases i
      · exact cell_zero
      · exact hj
      · exact cell_last) rfl rfl).choose.op⟩
  · wlog h : (f.unop.1 0).toOrderHom (1 : Fin 3) ≤ (g.unop.1 0).toOrderHom (1 : Fin 3)
    · obtain ⟨e, h₁, h₂⟩ := this θ hθ g f (not_le.1 h).le
      exact ⟨e, h₂, h₁⟩
    obtain ⟨e, he, he'⟩ := exists_barOne_hom f.unop g.unop h
    exact ⟨e.op, Or.inl (congrArg Quiver.Hom.op he), Or.inr (congrArg Quiver.Hom.op he')⟩

end Diagrams

end ComparisonTheorems.TCPresentation
