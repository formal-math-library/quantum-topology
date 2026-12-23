import Canon.AlgebraicTopology.Quasicategory.Calculus.CrossEffect
import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
/-!
# Excisive functors and Kan extensions

Functors that preserve filtered colimits, the excisive ones among them, bounded coproducts of the
values of a map, Kan extensions as adjoints of restriction, and jet equivalences.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

/-- A map `F : X ⟶ Y` *preserves small filtered colimits*: it sends colimit cocones of small
`ℵ₀`-filtered diagrams to colimit cocones.
See more: Lurie, Higher Algebra, Notation 6.1.5.3.
Catalogue: ht-not-exc-n-c-c-d-n-excisive-functors-preserving-filtered-colimits. -/
def PreservesFilteredColimits.{w, u} {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    IsCardinalFiltered.{w} Cardinal.aleph0 K → IsColimitCocone c → MapsToColimit F c

/-- `Exc^n_c(C, D)`: the full part of `Fun(C, D)` on the `n`-excisive functors which preserve small
filtered colimits.
See more: Lurie, Higher Algebra, Notation 6.1.5.3.
Catalogue: ht-not-exc-n-c-c-d-n-excisive-functors-preserving-filtered-colimits. -/
noncomputable def excFiltered.{w, u} (n : ℕ) (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦
    IsNExcisive n (homOfVertex F) ∧ PreservesFilteredColimits.{w} (homOfVertex F)

/-- For a map `j : C ⟶ X`, the full subcomplex of `X` spanned by the coproducts
`∐_{i < m} j(X_i)`, `m ≤ n`: apexes of colimit cocones under discrete diagrams of `m` vertices
in the image of `j`. At the Yoneda embedding `j : C ⟶ P(C)` it is `P_{≤n}(C)`.
See more: Lurie, Higher Algebra, Notation 6.1.5.5.
Catalogue: ht-not-p-n-c-presheaves-that-are-coproducts-of-at-most-n-representa. -/
noncomputable def boundedCoproductsAlong.{u} {C X : SSet.{u}} (j : C ⟶ X) (n : ℕ) :
    X.Subcomplex :=
  fullSubcomplex X fun x ↦ ∃ m ≤ n,
    ∃ (p : ∐ (fun _ : ULift.{u} (Fin m) ↦ (Δ[0] : SSet.{u})) ⟶ X)
      (c : (coconeSpace p) _⦋0⦌),
      (∀ i, ∃ a : C _⦋0⦌, Sigma.ι _ i ≫ p = yonedaEquiv.symm (j.app _ a)) ∧
        IsColimitCocone c ∧ coconeApex c = x

/-- `f^* : C^Y ⟶ C^X`, composition with `f : X ⟶ Y`.
See more: Lurie, Higher Algebra, Notation 6.1.6.1.
See more: Nikolaus–Scholze, On topological cyclic homology, §I.1, unnumbered prose, pp. 11-12.
Catalogue: ht-not-left-and-right-kan-extension. -/
noncomputable def restrictAlong.{u} {X Y : SSet.{u}} (f : X ⟶ Y) (C : SSet.{u}) :
    (ihom Y).obj C ⟶ (ihom X).obj C :=
  (pre f).app C

section

universe u

/-- `f_! : C^X ⟶ C^Y`, *left Kan extension* along `f`: a left adjoint of `f^*` in `SSet.QCat`.
This differs from the print: Higher Algebra, Notation 6.1.6.1 writes `f_*` for this functor,
while Example 6.1.6.2, Construction 6.1.6.4 and Nikolaus–Scholze p. 12 write `f_!`. The
adjunction is taken in the homotopy 2-category `SSet.QCat`; `X` and `Y` need not be Kan
complexes, and existence of `f_!` is not asserted.
In `SSet.{0}`, for `f` the map from an initial `K` to `Δ[0]` and `C = nerve (Fin 2)`, the
theorems `SSet.leftKan_initial` (the value at the point is `0`) and
`SSet.LeftKanExtension.obj_app_of_isInitial` show that `f_!` sends every vertex to the constant
functor at `0` (an empty colimit is initial).
See more: Lurie, Higher Algebra, Notation 6.1.6.1.
See more: Nikolaus–Scholze, On topological cyclic homology, §I.1, unnumbered prose, pp. 11-12.
Catalogue: ht-not-left-and-right-kan-extension. -/
structure LeftKanExtension {X Y : SSet.{u}} (f : X ⟶ Y) (C : SSet.{u}) [Quasicategory C] where
  /-- The functor `f_!`. -/
  obj : (ihom X).obj C ⟶ (ihom Y).obj C
  /-- The adjunction `f_! ⊣ f^*` in `SSet.QCat`. -/
  adj : Bicategory.Adjunction
    (ObjectProperty.homMk obj : (⟨(ihom X).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨_, inferInstance⟩)
    (ObjectProperty.homMk (restrictAlong f C))

end

section

universe u

/-- `f_* : C^X ⟶ C^Y`, *right Kan extension* along `f`: a right adjoint of `f^*` in `SSet.QCat`.
This differs from the print: Higher Algebra, Notation 6.1.6.1 names the right adjoint `f_!`,
while Example 6.1.6.2 (the functor `M ↦ M^G`), Construction 6.1.6.4 and Nikolaus–Scholze
p. 12 (homotopy fixed points, along `BG ⟶ ∗`) name it `f_*`. The adjunction is taken
in the homotopy 2-category
`SSet.QCat`; `X` and `Y` need not be Kan complexes, and existence of `f_*` is not asserted. In `SSet.{0}`, for `f` the map from an initial `K` to `Δ[0]` and
`C = nerve (Fin 2)`, the theorems `SSet.rightKan_initial` (the value at the point is `1`)
and `SSet.RightKanExtension.obj_app_of_isInitial` show that
`f_*` sends every vertex to the constant functor at `1` (an empty limit is terminal).
See more: Lurie, Higher Algebra, Notation 6.1.6.1.
See more: Nikolaus–Scholze, On topological cyclic homology, §I.1, unnumbered prose, pp. 11-12.
Catalogue: ht-not-left-and-right-kan-extension. -/
structure RightKanExtension {X Y : SSet.{u}} (f : X ⟶ Y) (C : SSet.{u}) [Quasicategory C] where
  /-- The functor `f_*`. -/
  obj : (ihom X).obj C ⟶ (ihom Y).obj C
  /-- The adjunction `f^* ⊣ f_*` in `SSet.QCat`. -/
  adj : Bicategory.Adjunction
    (ObjectProperty.homMk (restrictAlong f C) : (⟨(ihom Y).obj C, inferInstance⟩ : QCat.{u}) ⟶
      ⟨_, inferInstance⟩) (ObjectProperty.homMk obj)

end

/-- `Fun_S(C, D)`: the simplices of `Fun(C, D)` lying over `S`, for `p : C ⟶ S`, `q : D ⟶ S`.
See more: Lurie, Higher Algebra, Notation 6.2.6.5.
Catalogue: ht-not-exc-c-d. -/
def funRelative.{u} {S C D : SSet.{u}} (p : C ⟶ S) (q : D ⟶ S) : ((ihom C).obj D).Subcomplex where
  obj _ := {σ | uncurry (yonedaEquiv.symm σ) ≫ q = fst _ _ ≫ p}
  map θ σ hσ := by
    have hσ' : uncurry (yonedaEquiv.symm σ) ≫ q = fst _ _ ≫ p := hσ
    have h := yonedaEquiv_symm_naturality_left θ.unop σ
    rw [Quiver.Hom.op_unop] at h
    change uncurry (yonedaEquiv.symm _) ≫ q = _
    rw [← h, uncurry_natural_left, Category.assoc, hσ', whiskerLeft_fst_assoc]

/-- The full part of `Fun(∏ C_s, D)` on the functors that are reduced in each variable and preserve
sequential colimits.
See more: Lurie, Higher Algebra, Notation 6.2.1.21.
Catalogue: ht-not-the-subcategories-fun-d-and-exc-d. -/
noncomputable def funReducedSequential.{u} {ι : Type u} (C : ι → SSet.{u}) (D : SSet.{u}) :
    ((ihom (∏ᶜ C)).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦
    IsReducedInEachVariable C (homOfVertex F) ∧ PreservesSequentialColimits (homOfVertex F)

/-- `Exc^?(∏ C_s, D)`: the full part of `Fun(∏ C_s, D)` on the multilinear (reduced and excisive in
each variable) functors preserving sequential colimits.
See more: Lurie, Higher Algebra, Notation 6.2.1.21.
Catalogue: ht-not-the-subcategories-fun-d-and-exc-d. -/
noncomputable def excSequential.{u} {ι : Type u} (C : ι → SSet.{u}) (D : SSet.{u}) :
    ((ihom (∏ᶜ C)).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦ (IsReducedInEachVariable C (homOfVertex F) ∧
    IsExcisiveInEachVariable C (fun _ ↦ 1) (homOfVertex F)) ∧
      PreservesSequentialColimits (homOfVertex F)

/-- `α : F ⟶ G` is a *jet equivalence*: for every `n` there are approximations `F ⟶ P_n F`,
`G ⟶ P_n G` and a square (`σ`, `τ`) whose induced map `P_n F ⟶ P_n G` is an equivalence.
See more: Lurie, Higher Algebra, Definition 6.3.4.1.
Catalogue: ht-def-jet-equivalence. -/
def IsJetEquivalence.{u} {C D : SSet.{u}} (α : ((ihom C).obj D) _⦋1⦌) : Prop :=
  ∀ n : ℕ, ∃ (cF : (coconeSpace (yonedaEquiv.symm (((ihom C).obj D).δ 1 α))) _⦋0⦌)
    (cG : (coconeSpace (yonedaEquiv.symm (((ihom C).obj D).δ 0 α))) _⦋0⦌)
    (σ τ : ((ihom C).obj D) _⦋2⦌), IsExcisiveApproximation n cF ∧ IsExcisiveApproximation n cG ∧
      ((ihom C).obj D).δ 2 σ = α ∧ ((ihom C).obj D).δ 0 σ = coconeEdge cG ∧
      ((ihom C).obj D).δ 2 τ = coconeEdge cF ∧ ((ihom C).obj D).δ 1 τ = ((ihom C).obj D).δ 1 σ ∧
      IsEquivalenceEdge (((ihom C).obj D).δ 0 τ)

end SSet
