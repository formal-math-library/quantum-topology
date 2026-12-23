import Canon.AlgebraicTopology.Quasicategory.Stable.VerdierQuotient
import Mathlib.CategoryTheory.Functor.OfSequence

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

namespace SSet.Endofunctor

variable {C : SSet.{u}}

/-- A *coalgebra* for an endofunctor `F` of `C`: an object `X` with a morphism `X ⟶ F X`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.5.1.
Catalogue: ht-def-coalgebra-for-an-endofunctor. -/
structure Coalgebra (F : C ⟶ C) where
  /-- The underlying object `X`. -/
  obj : C _⦋0⦌
  /-- The structure morphism `X ⟶ F X`. -/
  str : Edge obj (F.app _ obj)

/-- The ∞-category `CoAlg_F(C)` of `F`-coalgebras: the lax equalizer `LEq(id, F)`, written out
(definitionally `inserter (𝟙 C) F`) so that its objects are reducibly a pullback.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.5.1.
Catalogue: ht-def-category-of-coalgebras-for-an-endofunctor. -/
abbrev coalgebras (F : C ⟶ C) : SSet.{u} :=
  pullback (lift (𝟙 C) F) (lift (evalArrow C 0) (evalArrow C 1))

/-- The structure edge `X ⟶ F X` of an object `(X, φ)` of `CoAlg_F(C)`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.5.1.
Catalogue: ht-def-fixed-point-of-an-endofunctor. -/
def structureEdge (F : C ⟶ C) (v : (coalgebras F) _⦋0⦌) : C _⦋1⦌ :=
  edgeOfArrowVertex ((inserter.arrow _ _).app _ v)

/-- A coalgebra `(X, φ)` is a *fixpoint* of `F` if `φ : X ⟶ F X` is an equivalence.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.5.1.
Catalogue: ht-def-fixed-point-of-an-endofunctor. -/
def Coalgebra.IsFixedPoint {F : C ⟶ C} (c : Coalgebra F) : Prop :=
  IsEquivalenceEdge c.str.edge

/-- The ∞-category `Fix_F(C)`: the full subcategory of `CoAlg_F(C)` on the fixpoints.
An `n`-simplex lies in it iff the structure edge of each of its vertices is an equivalence edge,
i.e. invertible in the homotopy category of `C` (`IsEquivalenceEdge`). Here `C` is any simplicial
set, whereas the source's `C` is an ∞-category; no `Quasicategory C` is assumed, and statements
on `Fix_F` that need it (presentability, the adjoints `Lι`, `Rι` of Proposition II.5.3) must
carry it.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition II.5.1.
Catalogue: ht-def-category-of-fixed-points-of-an-endofunctor. -/
def fixedPoints (F : C ⟶ C) : (coalgebras F).Subcomplex :=
  fullSubcomplex _ fun v => IsEquivalenceEdge (structureEdge F v)

/-- Functoriality of the lax equalizer `LEq(A, B)` along an endofunctor `G` commuting with `A`
and `B`: `(X, f : A X ⟶ B X) ↦ (G X, G f)`.
See more: Nikolaus–Scholze, On topological cyclic homology, Construction II.5.2.
Catalogue: ht-con-the-endofunctor-f-on-coalgebras-and-the-transformation-id-f. -/
def inserterLift (A B G : C ⟶ C) (hA : G ≫ A = A ≫ G) (hB : G ≫ B = B ≫ G) :
    pullback (lift A B) (lift (evalArrow C 0) (evalArrow C 1)) ⟶
      pullback (lift A B) (lift (evalArrow C 0) (evalArrow C 1)) :=
  pullback.lift (pullback.fst _ _ ≫ G) (pullback.snd _ _ ≫ (ihom Δ[1]).map G) (by
    have e (i : Fin 2) : (ihom Δ[1]).map G ≫ evalArrow C i = evalArrow C i ≫ G := by
      simp only [evalArrow, Category.assoc]
      rw [← ihom.ev_naturality, ← Category.assoc, ← Category.assoc]
      congr 1
    have hc := pullback.condition (f := lift A B) (g := lift (evalArrow C 0) (evalArrow C 1))
    have h0 := hc =≫ fst _ _
    have h1 := hc =≫ snd _ _
    simp only [Category.assoc, lift_fst, lift_snd] at h0 h1
    have key : (pullback.fst (lift A B) (lift (evalArrow C 0) (evalArrow C 1)) ≫ G) ≫ lift A B =
        (pullback.snd (lift A B) (lift (evalArrow C 0) (evalArrow C 1)) ≫ (ihom Δ[1]).map G) ≫
          lift (evalArrow C 0) (evalArrow C 1) := by
      simp only [comp_lift, Category.assoc, e, hA, hB]
      rw [← reassoc_of% h0, ← reassoc_of% h1]
    exact key)

/-- An endofunctor `G` commuting with `F` lifts to `CoAlg_F(C)`: `(X, φ) ↦ (G X, G φ)`.
See more: Nikolaus–Scholze, On topological cyclic homology, Construction II.5.2.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 58, prose before Remark II.5.7.
Catalogue: ht-con-the-endofunctor-f-on-coalgebras-and-the-transformation-id-f,
ht-def-coalgebras-for-countably-many-commuting-endofunctors. -/
def coalgebraLift (F G : C ⟶ C) (h : G ≫ F = F ≫ G) : coalgebras F ⟶ coalgebras F :=
  inserterLift _ _ G (by cat_disch) (by cat_disch)

/-- The endofunctor `F̄ : CoAlg_F(C) ⟶ CoAlg_F(C)`, `(X, φ) ↦ (F X, F φ)`.
See more: Nikolaus–Scholze, On topological cyclic homology, Construction II.5.2.
Catalogue: ht-con-the-endofunctor-f-on-coalgebras-and-the-transformation-id-f. -/
def coalgebraEndofunctor (F : C ⟶ C) : coalgebras F ⟶ coalgebras F := coalgebraLift F F rfl

/-- The collapse `Δ¹ × Δ¹ ⟶ Δ²`, `(s, t) ↦ s + t`, folding a square onto a triangle (its
diagonal goes to the long edge `0 ⟶ 2`).
See more: Nikolaus–Scholze, On topological cyclic homology, Construction II.5.2.
Catalogue: ht-con-the-endofunctor-f-on-coalgebras-and-the-transformation-id-f. -/
def squareCollapse : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app _ := ↾fun p => stdSimplex.objMk
    ⟨fun i => ⟨(stdSimplex.asOrderHom p.1 i).val + (stdSimplex.asOrderHom p.2 i).val, by
      have := (stdSimplex.asOrderHom p.1 i).isLt
      have := (stdSimplex.asOrderHom p.2 i).isLt
      change _ < 2 + 1
      omega⟩, fun _ _ h => Fin.mk_le_mk.2 (Nat.add_le_add
        ((stdSimplex.asOrderHom p.1).monotone h) ((stdSimplex.asOrderHom p.2).monotone h))⟩
  naturality _ _ _ := rfl

/-- The transformation `μ : id ⟶ F̄`, a map `CoAlg_F ⟶ Fun(Δ¹, CoAlg_F)` from `id` to `F̄` whose
component at `(X, φ)` lies over `φ` (simplexwise: over the structure map), and whose square in `C`
is the chosen composite `comp : X ⟶ F X ⟶ F² X` (faces `φ` and `F φ`) pulled back along the
collapse `Δ¹ × Δ¹ ⟶ Δ²`, so that its diagonal is that composite.
See more: Nikolaus–Scholze, On topological cyclic homology, Construction II.5.2.
Catalogue: ht-con-the-endofunctor-f-on-coalgebras-and-the-transformation-id-f. -/
structure CoalgebraUnit (F : C ⟶ C) where
  /-- The components. -/
  app : coalgebras F ⟶ (ihom Δ[1]).obj (coalgebras F)
  app_zero : app ≫ evalArrow _ 0 = 𝟙 _
  app_one : app ≫ evalArrow _ 1 = coalgebraEndofunctor F
  app_fst : app ≫ (ihom Δ[1]).map (inserter.fst _ _ : coalgebras F ⟶ C) =
    (inserter.arrow _ _ : coalgebras F ⟶ _)
  /-- The chosen composite `X ⟶ F X ⟶ F² X` of `φ` and `F φ`, a 2-simplex of `C`. -/
  comp : coalgebras F ⟶ (ihom Δ[2]).obj C
  comp_δ₂ : comp ≫ (pre (stdSimplex.δ 2)).app C = (inserter.arrow _ _ : coalgebras F ⟶ _)
  comp_δ₀ : comp ≫ (pre (stdSimplex.δ 0)).app C =
    (inserter.arrow _ _ : coalgebras F ⟶ _) ≫ (ihom Δ[1]).map F
  app_comp : uncurry (uncurry (app ≫ (ihom Δ[1]).map (inserter.arrow _ _))) =
    (α_ _ _ _).inv ≫ squareCollapse ▷ _ ≫ uncurry comp

/-- The edge `F̄ⁿ μ : F̄ⁿ ⟶ F̄ⁿ⁺¹` of `Fun(CoAlg_F, CoAlg_F)`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 55, proof of Proposition II.5.3.
Catalogue: ht-con-the-localization-functor-f-on-coalgebras-and-the-inclusion-s. -/
def CoalgebraUnit.towerEdge {F : C ⟶ C} (μ : CoalgebraUnit F) (n : ℕ) :
    ((ihom (coalgebras F)).obj (coalgebras F)) _⦋1⦌ :=
  yonedaEquiv (curry (lift (snd _ _) (fst _ _) ≫ uncurry μ.app ≫
    @HPow.hPow (End (coalgebras F)) ℕ (End (coalgebras F)) _ (coalgebraEndofunctor F) n))

/-- `F̄∞ = colim(id → F̄ → F̄² → ⋯)`: the tower `N(ℤ≥0) ⟶ Fun(CoAlg_F, CoAlg_F)` with edges
`F̄ⁿ μ`, and a colimit cocone on it.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 55, proof of Proposition II.5.3.
Catalogue: ht-con-the-localization-functor-f-on-coalgebras-and-the-inclusion-s. -/
structure FixedPointLocalization {F : C ⟶ C} (μ : CoalgebraUnit F) where
  /-- The tower `id → F̄ → F̄² → ⋯`. -/
  tower : seqIndex.{u} ⟶ (ihom (coalgebras F)).obj (coalgebras F)
  tower_edge (n : ℕ) : tower.app _ (nerve.edgeMk
    (homOfLE (show (⟨n⟩ : ULift.{u} ℕ) ≤ ⟨n + 1⟩ from Nat.le_succ n))).edge = μ.towerEdge n
  /-- A colimit cocone of the tower. -/
  cocone : (coconeSpace tower) _⦋0⦌
  isColimit : IsColimitCocone cocone

/-- The localization functor `F̄∞ : CoAlg_F ⟶ CoAlg_F`, the apex of the colimit cocone.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 55, proof of Proposition II.5.3.
Catalogue: ht-con-the-localization-functor-f-on-coalgebras-and-the-inclusion-s. -/
def FixedPointLocalization.functor {F : C ⟶ C} {μ : CoalgebraUnit F}
    (L : FixedPointLocalization μ) : coalgebras F ⟶ coalgebras F :=
  homOfVertex (coconeApex L.cocone)

/-- The left adjoint `Lι : CoAlg_F ⟶ Fix_F` of `ι`: `F̄∞` corestricted, given it lands in `Fix_F`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 55, proof of Proposition II.5.3.
Catalogue: ht-con-the-localization-functor-f-on-coalgebras-and-the-inclusion-s. -/
def FixedPointLocalization.reflector {F : C ⟶ C} {μ : CoalgebraUnit F}
    (L : FixedPointLocalization μ) (h : Subcomplex.range L.functor ≤ fixedPoints F) :
    coalgebras F ⟶ (fixedPoints F : SSet.{u}) :=
  Subcomplex.lift L.functor h

/-- Countably many strictly commuting endofunctors `F 0, F 1, …` of `C` (the source's
`F₁, F₂, …`, a strict action of `(ℕ_{>0}, ·) ≅ ⊕_ℕ ℕ`).
See more: Nikolaus–Scholze, On topological cyclic homology, p. 58, prose before Remark II.5.7.
Catalogue: ht-def-coalgebras-for-countably-many-commuting-endofunctors. -/
structure CommutingFamily (C : SSet.{u}) where
  /-- The endofunctors. -/
  F : ℕ → (C ⟶ C)
  comm (i j : ℕ) : F i ≫ F j = F j ≫ F i

namespace CommutingFamily

variable (𝓕 : CommutingFamily C)

/-- The functors `F 1, F 2, …` lifted to `CoAlg_{F 0}(C)`, reindexed from `0`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 58, prose before Remark II.5.7.
Catalogue: ht-def-coalgebras-for-countably-many-commuting-endofunctors. -/
def lift : CommutingFamily (coalgebras (𝓕.F 0)) where
  F j := coalgebraLift (𝓕.F 0) (𝓕.F (j + 1)) (𝓕.comm _ _)
  comm i j := by
    apply pullback.hom_ext
    · simp only [coalgebraLift, inserterLift, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      rw [𝓕.comm]
    · simp only [coalgebraLift, inserterLift, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]
      rw [← Functor.map_comp, ← Functor.map_comp, 𝓕.comm]

/-- Stage `n`: `CoAlg_{F₁,…,Fₙ}(C) = CoAlg_{Fₙ}(CoAlg_{F₁,…,Fₙ₋₁}(C))`, with the remaining
functors lifted to it.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 58, prose before Remark II.5.7.
Catalogue: ht-def-coalgebras-for-countably-many-commuting-endofunctors. -/
def stage (n : ℕ) : Σ D : SSet.{u}, CommutingFamily D :=
  Nat.rec ⟨C, 𝓕⟩ (fun _ s => ⟨coalgebras (s.2.F 0), s.2.lift⟩) n

/-- The forgetful functor `CoAlg_{F₁,…,Fₙ₊₁}(C) ⟶ CoAlg_{F₁,…,Fₙ}(C)`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 58, prose before Remark II.5.7.
Catalogue: ht-def-coalgebras-for-countably-many-commuting-endofunctors. -/
def forget (n : ℕ) : (𝓕.stage (n + 1)).1 ⟶ (𝓕.stage n).1 := pullback.fst _ _

/-- The tower `⋯ ⟶ CoAlg_{F₁,F₂}(C) ⟶ CoAlg_{F₁}(C) ⟶ C` of forgetful functors.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 58, prose before Remark II.5.7.
Catalogue: ht-def-coalgebras-for-countably-many-commuting-endofunctors. -/
abbrev tower : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence (X := fun n => (𝓕.stage n).1) 𝓕.forget

/-- `CoAlg_{(Fᵢ)}(C) = lim_n CoAlg_{F₁,…,Fₙ}(C)`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 58, prose before Remark II.5.7.
Catalogue: ht-def-coalgebras-for-countably-many-commuting-endofunctors. -/
abbrev coalgebras : SSet.{u} := limit 𝓕.tower

/-- The forgetful functor `CoAlg_{F₁,…,Fₙ}(C) ⟶ C`.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 60, prose before Lemma II.5.9.
Catalogue: ht-def-fixed-points-for-countably-many-commuting-endofunctors. -/
def toBase (n : ℕ) : (𝓕.stage n).1 ⟶ C :=
  Nat.rec (motive := fun n => (𝓕.stage n).1 ⟶ C) (𝟙 C) (fun n f => 𝓕.forget n ≫ f) n

/-- `Fix_{(Fᵢ)}(C)`: the full subcategory of `CoAlg_{(Fᵢ)}(C)` on the objects all of whose
structure morphisms `X ⟶ Fᵢ X` (read in `C`) are equivalences.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 60, prose before Lemma II.5.9.
Catalogue: ht-def-fixed-points-for-countably-many-commuting-endofunctors. -/
def fixedPoints : 𝓕.coalgebras.Subcomplex :=
  fullSubcomplex _ fun x => ∀ n, IsEquivalenceEdge ((𝓕.toBase n).app _ (structureEdge
    ((𝓕.stage n).2.F 0) ((limit.π 𝓕.tower (op (n + 1))).app _ x)))

end CommutingFamily

end SSet.Endofunctor
