import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.DerivedGeometry.Laft.UnderPrestack
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.Filtered.NerveCardinal
import Canon.Lemmas.InfinityCat.InitialVertexLocality
import Canon.Lemmas.InfinityCat.LocalOverPullback
import Canon.Lemmas.LanglandsSpectral.SL.FilteredElements
import Canon.Lemmas.LanglandsSpectral.SL.TupleColimits

/-!
# Prestacks whose points depend on components only

The maps from an animated algebra to the stages of its Postnikov tower are isomorphisms on `π₀`, so
a prestack whose points over `A` are determined by `π₀ A` is convergent.  As a left adjoint, `π₀`
carries colimits of truncated animated algebras to colimits of algebras, and passing to reduced
quotients keeps the filtered ones.

## Main results

* `DerivedGeometry.Prestack.isConvergent_of_isPullback_piZero`: convergence.
* `DerivedGeometry.animatedAlgebras.isColimitCocone_comp_piZero`: colimits of components.
* `DerivedGeometry.animatedAlgebras.isColimitCocone_comp_reducedPiZero`: filtered colimits of
  reduced quotients of components.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet InfinityCat

noncomputable section

/-- A terminal object stays terminal when an initial object is adjoined. -/
def CategoryTheory.WithInitial.isTerminalIncl {C : Type u} [Category.{v} C] {c : C}
    (hc : IsTerminal c) : IsTerminal (WithInitial.incl.obj c) :=
  IsTerminal.ofUniqueHom
    (fun a => match a with
      | WithInitial.star => WithInitial.homTo c
      | WithInitial.of b => WithInitial.incl.map (hc.from b))
    (fun a _ => match a with
      | WithInitial.star => WithInitial.starInitial.hom_ext _ _
      | WithInitial.of _ => hc.hom_ext _ _)

/-- An edge of a nerve whose map is an isomorphism is invertible. -/
theorem InfinityCat.isInvertibleEdge_of_isIso_map {C : Type u} [Category.{v} C]
    {x y : (nerve C) _⦋0⦌} (e : SSet.Edge x y)
    (h : IsIso ((e.edge : ComposableArrows C 1).map (homOfLE (Fin.zero_le (1 : Fin 2))))) :
    InfinityCat.IsInvertibleEdge e := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : IsIso f := h
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk f) rfl (isInvertibleEdge_edgeMk_of_isIso f)

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

/-- An edge of animated algebras that is bijective in degree zero is invertible on `π₀`. -/
theorem isInvertibleEdge_map_piZero {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (h : Function.Bijective (homotopyGroupMap 0 e.edge (Fin.zero_le (1 : Fin 2)))) :
    InfinityCat.IsInvertibleEdge (e.map (piZero k)) := by
  have : IsIso ((piZeroChain e.edge).map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_piZeroChain_map e.edge _ h)
  exact isInvertibleEdge_of_isIso_map _ this

/-- **Components of colimits of truncated algebras** are colimits of algebras. -/
theorem isColimitCocone_comp_piZero {n : ℕ} {K : SSet.{u + 1}}
    {h : K ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
    {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone ((h ≫ (truncated n).ι) ≫ piZero k) ((piZero k).app _ x.1) := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  have hG : ∀ R ∈ Set.univ, (ofAlgebraQCat k).hom.app _ R ∈ {A | IsTruncated n A} := by
    rintro R - m hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
    exact DiscreteValues.subsingleton_homotopyGroup l R (0 : Fin 1)
  let ι := (InfinityCat.fullSubcomplex (nerveQCat (CommAlgCat.{u} k)).obj Set.univ).ι
  have : IsIso ι := by
    dsimp only [ι]
    rw [show InfinityCat.fullSubcomplex (nerveQCat (CommAlgCat.{u} k)).obj Set.univ = ⊤ from
      top_le_iff.1 fun _ _ _ _ => trivial]
    infer_instance
  exact (isColimitCocone_comp_iso_iff ι _ _).2
    ((adj.restrict (fun _ _ => Set.mem_univ _) hG).isColimitCocone_comp (K := K) hh)

/-- **Reduced components of filtered colimits of truncated algebras** are colimits of algebras. -/
theorem isColimitCocone_comp_reducedPiZero {n : ℕ} {J : Type u} [SmallCategory J] [IsFiltered J]
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
    {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone ((h ≫ (truncated n).ι) ≫ reducedPiZero k)
      ((reducedPiZero k).app _ x.1) := by
  have := small_nerve_asSmall J
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  exact Category.assoc (h ≫ (truncated n).ι) (piZero k) _ ▸
    LanglandsSpectral.isColimitCocone_comp_nerveMap le_rfl isCardinalFiltered_aleph0_nerve
      (CommAlgCat.nilradicalReduction k)
      (fun _ _ _ _ _ hd => LanglandsSpectral.nonempty_isColimit_nilradicalReduction hd)
      (isColimitCocone_comp_piZero hh)

end animatedAlgebras

/-- **Prestacks whose points over `A` are determined by `π₀ A` are convergent.** -/
theorem Prestack.isConvergent_of_isPullback_piZero {M : SSet.{u + 1}} [Quasicategory M] {V : Over M}
    (hV : leftFibrations V.hom) (r : nerve (CommAlgCat.{u} k) ⟶ M) {Y : Prestack k}
    {t : Y.points ⟶ V.left} (sq : IsPullback t Y.proj V.hom (piZero k ≫ r)) :
    Y.IsConvergent := fun T hT => by
  have h₀ : IsTerminal (op 0 : ℕᵒᵖ) := terminalOpOfInitial isInitialBot
  let e := AsSmall.equiv.{0, 0, u + 1} (C := WithInitial ℕᵒᵖ)
  have hs : IsInitial (e.functor.obj WithInitial.star) :=
    WithInitial.starInitial.isInitialObj e.functor _
  have key : ∀ (a : AsSmall.{u + 1} (WithInitial ℕᵒᵖ)) (f : e.functor.obj WithInitial.star ⟶ a),
      InfinityCat.IsInvertibleEdge ((nerve.edgeMk f).map (T ≫ piZero k ≫ r)) := by
    rintro ⟨a⟩ f
    cases a with
    | star =>
      obtain rfl : f = 𝟙 _ := hs.hom_ext _ _
      exact (isInvertibleEdge_edgeMk_of_isIso (𝟙 _)).map _
    | of n =>
      obtain rfl : f = AsSmall.up.map (WithInitial.homTo n) := hs.hom_ext _ _
      exact (isInvertibleEdge_map_piZero ((nerve.edgeMk _).map T)
        ((hT n.unop).2 0 (Nat.zero_le _))).map r
  exact (SSet.IsLocalOver.iff_of_isPullback (V' := Y.obj) sq towerInclusion T).2
    (isLocalOver_nerveMap_of_isInitial _ (h₀.isTerminalObj AsSmall.equiv.functor _)
      ((WithInitial.isTerminalIncl h₀).isTerminalObj e.functor _) hs hV _ fun a => key a _)

end DerivedGeometry
