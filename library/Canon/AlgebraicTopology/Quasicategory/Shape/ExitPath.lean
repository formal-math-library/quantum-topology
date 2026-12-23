import Canon.AlgebraicTopology.Quasicategory.Shape.Exodromy
import Canon.AlgebraicTopology.Quasicategory.Recollement
import Mathlib.Order.Filter.Germ.Basic

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Topology Filter
open Topology.WithUpperSet (toUpperSet ofUpperSet)

noncomputable section

namespace AlexandrovStratified

variable {X : TopCat.{u}} {A : Type u} [PartialOrder A]

/-- The exit-path ∞-category `Sing^A(X) ⊆ Sing(X)` of an `A`-stratified space: the singular
simplices `σ : |Δⁿ| → X` admitting a chain `a₀ ≤ ⋯ ≤ aₙ` with `s(σ(t₀, …, tᵢ, 0, …, 0)) = aᵢ`
whenever `tᵢ ≠ 0`, i.e. with `s ∘ σ = ψ(a)`, `ψ : N(A) → Sing(A)` the canonical map.
See more: Lurie, Higher Algebra, Definition A.6.2.
Catalogue: ht-def-exit-path-category. -/
def exitPath (s : C(X, WithUpperSet A)) : (TopCat.toSSet.obj X).Subcomplex :=
  (SSet.Subcomplex.range (SSet.nerveToSingWithUpperSet A)).preimage
    (TopCat.toSSet.map (TopCat.ofHom s))

/-- The projection `Sing^A(X) → N(A)`: an exit path `σ` goes to the unique chain `a` with
`s ∘ σ = ψ(a)`. The chain is unique as `ψ : N(A) → Sing(A)` is a monomorphism: a chain is
recovered from the values of its singular simplex at the vertices of `|Δⁿ|`.
See more: Lurie, Higher Algebra, Definition A.7.3.
Catalogue: ht-def-fiber-of-the-exit-path-category-over-a-simplex-of-n-a. -/
def exitPathProj (s : C(X, WithUpperSet A)) : (exitPath s : SSet.{u}) ⟶ nerve A :=
  haveI : Mono (SSet.nerveToSingWithUpperSet A) := by
    suffices inj : ∀ n, Function.Injective ((SSet.nerveToSingWithUpperSet A).app n) by
      have := fun n => (mono_iff_injective _).2 (inj n)
      exact NatTrans.mono_of_mono_app _
    intro n a b h
    have hv (i : Fin (n.unop.len + 1)) :
        _root_.stdSimplex.lastSupportVertex (_root_.stdSimplex.vertex (S := ℝ) i) = i := by
      refine le_antisymm (Finset.max'_le _ _ _ fun j hj => ?_) (Finset.le_max' _ _ ?_)
      · have hj' : Pi.single (M := fun _ => ℝ) i 1 j ≠ 0 := (Finset.mem_filter.1 hj).2
        by_contra hne
        exact hj' (Pi.single_eq_of_ne (fun e : j = i => hne e.le) 1)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true]⟩
    have key (c : ComposableArrows A n.unop.len)
        (t : _root_.stdSimplex ℝ (Fin (n.unop.len + 1))) :
        TopCat.toSSetObjEquiv _ n ((SSet.nerveToSingWithUpperSet A).app n c) t =
          toUpperSet (c.obj (_root_.stdSimplex.lastSupportVertex t)) := rfl
    refine CategoryTheory.Functor.ext (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
    have e : TopCat.toSSetObjEquiv _ n ((SSet.nerveToSingWithUpperSet A).app n a)
        (_root_.stdSimplex.vertex i) = TopCat.toSSetObjEquiv _ n
          ((SSet.nerveToSingWithUpperSet A).app n b) (_root_.stdSimplex.vertex i) := by rw [h]
    have e' := (key a _).symm.trans (e.trans (key b _))
    rw [hv] at e'
    exact toUpperSet.injective e'
  SSet.Subcomplex.lift ((exitPath s).ι ≫ TopCat.toSSet.map (TopCat.ofHom s))
      (by rintro n _ ⟨⟨σ, a, ha⟩, rfl⟩; all_goals exact ⟨a, ha⟩) ≫
    inv (SSet.Subcomplex.toRange (SSet.nerveToSingWithUpperSet A))

/-- The fiber `Sing^A(X)[a⃗] = Fun(Δⁿ, Sing^A(X)) ×_{Fun(Δⁿ, N(A))} {a⃗}` of the exit-path
∞-category over an `n`-simplex `a⃗` (a chain `a₀ ≤ ⋯ ≤ aₙ`) of `N(A)`: the preimage of the
vertex `a⃗ : Δⁿ → N(A)` of `Fun(Δⁿ, N(A))` under composition with `Sing^A(X) → N(A)`.
See more: Lurie, Higher Algebra, Definition A.7.3.
Catalogue: ht-def-fiber-of-the-exit-path-category-over-a-simplex-of-n-a. -/
def exitPathFiber (s : C(X, WithUpperSet A)) {n : ℕ} (a : (nerve A) _⦋n⦌) :
    ((ihom (Δ[n] : SSet.{u})).obj (exitPath s : SSet.{u})).Subcomplex :=
  (SSet.Subcomplex.range (curry (fst (Δ[n] : SSet.{u}) Δ[0] ≫ SSet.yonedaEquiv.symm a))).preimage
    ((ihom (Δ[n] : SSet.{u})).map (exitPathProj s))

/-- The simplicial set `Sing^A_{a≤b}(X)` of germs of exit paths from `X_a` to `X_b`: an
`n`-simplex is a germ at `|Δⁿ| × {0}`, from the right, of a map `σ : |Δⁿ| × ℝ → X` continuous
on `|Δⁿ| × [0, ε]` with `σ(|Δⁿ| × {0}) ⊆ X_a` and `σ(|Δⁿ| × (0, ε]) ⊆ X_b` for some `ε > 0`;
two such agree if they agree on `|Δⁿ| × [0, δ)` for some `δ > 0`.
See more: Lurie, Higher Algebra, Definition A.7.6.
Catalogue: ht-def-simplicial-set-of-germs-of-exit-paths-from-x-a-to-x-b. -/
def exitGerms (s : C(X, WithUpperSet A)) (a b : A) : SSet.{u} where
  obj n := {g : Germ ((⊤ : Filter (_root_.stdSimplex ℝ (Fin (n.unop.len + 1)))) ×ˢ
      𝓝[≥] (0 : ℝ)) X // ∃ (σ : C(_root_.stdSimplex ℝ (Fin (n.unop.len + 1)) × ℝ, X)) (ε : ℝ),
    0 < ε ∧ (∀ t, ofUpperSet (s (σ (t, 0))) = a) ∧
      (∀ t, ∀ r ∈ Set.Ioc 0 ε, ofUpperSet (s (σ (t, r))) = b) ∧ g = ↑(σ : _ → X)}
  map f := ↾fun g => ⟨g.1.compTendsto (Prod.map (_root_.stdSimplex.map f.unop.toOrderHom) id)
      (tendsto_top.prodMap tendsto_id), by
    obtain ⟨σ, ε, hε, h₀, h₁, hg⟩ := g.2
    refine ⟨σ.comp ⟨Prod.map (_root_.stdSimplex.map f.unop.toOrderHom) id,
      (_root_.stdSimplex.continuous_map _).prodMap continuous_id⟩, ε, hε,
      fun t => h₀ _, fun t r hr => h₁ _ r hr, ?_⟩
    rw [hg]
    rfl⟩
  map_id n := by
    ext ⟨g, σ, ε, -, -, -, rfl⟩
    exact congrArg Germ.ofFun (show ⇑σ ∘ Prod.map (_root_.stdSimplex.map
      (𝟙 n : n ⟶ n).unop.toOrderHom) id = ⇑σ from
        funext fun p => by
          simp only [unop_id, SimplexCategory.id_toOrderHom, Function.comp_apply]
          exact congrArg σ (Prod.ext (_root_.stdSimplex.map_id_apply _) rfl))
  map_comp f g := by
    ext ⟨x, σ, ε, -, -, -, rfl⟩
    exact congrArg Germ.ofFun (show ⇑σ ∘ Prod.map (_root_.stdSimplex.map
      (f ≫ g).unop.toOrderHom) id = (⇑σ ∘ Prod.map (_root_.stdSimplex.map f.unop.toOrderHom) id) ∘
        Prod.map (_root_.stdSimplex.map g.unop.toOrderHom) id from
      funext fun p => by
        simp only [unop_comp, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
          Function.comp_apply]
        exact congrArg σ (Prod.ext (_root_.stdSimplex.map_comp_apply _ _ _).symm rfl))

end AlexandrovStratified

namespace SSet

/-- The essential image of `L : X ⟶ Y` on vertices: the `y` with an equivalence `L x ⟶ y`.
See more: Lurie, Higher Algebra, Definition A.8.1, closing sentence.
Catalogue: ht-def-complementary-localization-functors. -/
def essImageVertices {X Y : SSet.{u}} (L : X ⟶ Y) : Y _⦋0⦌ → Prop := fun y =>
  ∃ (x : X _⦋0⦌) (e : Y _⦋1⦌), IsEquivalenceEdge e ∧ Y.δ 1 e = L.app _ x ∧ Y.δ 0 e = y

/-- `L₀, L₁ : C ⟶ C` are complementary localization functors: `C` is a recollement of their
essential images `L₀C`, `L₁C`, through localizations `C ⟶ LᵢC` whose composites with the
inclusions are equivalent to `L₀` and `L₁`.
See more: Lurie, Higher Algebra, Definition A.8.1, closing sentence.
Catalogue: ht-def-complementary-localization-functors. -/
def IsComplementaryLocalization (C : SSet.{u}) [C.Quasicategory] (L₀ L₁ : C ⟶ C) : Prop :=
  ∃ (_ : (fullSubcomplex C (essImageVertices L₀) : SSet.{u}).Quasicategory)
    (_ : (fullSubcomplex C (essImageVertices L₁) : SSet.{u}).Quasicategory)
    (R : Recollement C (essImageVertices L₀) (essImageVertices L₁)),
    Nonempty (@Iso (_ ⟶ _) (Bicategory.homCategory (B := QCat.{u}) _ _)
      (R.reflector₀ ≫ ObjectProperty.homMk (fullSubcomplex C (essImageVertices L₀)).ι)
      (ObjectProperty.homMk L₀ : (⟨C, ‹_›⟩ : QCat.{u}) ⟶ ⟨C, ‹_›⟩)) ∧
    Nonempty (@Iso (_ ⟶ _) (Bicategory.homCategory (B := QCat.{u}) _ _)
      (R.reflector₁ ≫ ObjectProperty.homMk (fullSubcomplex C (essImageVertices L₁)).ι)
      (ObjectProperty.homMk L₁ : (⟨C, ‹_›⟩ : QCat.{u}) ⟶ ⟨C, ‹_›⟩))

/-- `L₀, L₁ : C ⟶ C` are complementary colocalization functors: `L₀ᵒᵖ` and `L₁ᵒᵖ` are
complementary localizations of `Cᵒᵖ`, i.e. `Cᵒᵖ` is a recollement of `L₀(C)ᵒᵖ` and `L₁(C)ᵒᵖ`.
See more: Lurie, Higher Algebra, Remark A.8.3.
Catalogue: ht-def-complementary-colocalization-functors-dual-recollement. -/
def IsComplementaryColocalization (C : SSet.{u}) [C.op.Quasicategory] (L₀ L₁ : C ⟶ C) :
    Prop :=
  IsComplementaryLocalization C.op (opFunctor.map L₀) (opFunctor.map L₁)

end SSet
