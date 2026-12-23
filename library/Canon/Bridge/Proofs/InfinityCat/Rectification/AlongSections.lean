/-
From slice sections along a functor to coCartesian sections along a category.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Bridge.Proofs.InfinityCat.Rectification.Along
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence

/-!
# Slice sections along functors and coCartesian sections

Arrows `β : G a ⟶ H (x, a)` natural in both variables send a simplex with a slice section along
`G : A ⥤ I` to the family of its values at these arrows, a coCartesian section along `P` over
`H : P × A ⥤ I`.  When the arrows at an initial object of `P` are identities, this is a categorical
equivalence over the nerve of `A`.

## Main definitions and results

* `InfinityCat.Rectification.alongToSections`, `alongMap_alongToSections`.
* `InfinityCat.Rectification.isCategoricalEquivalence_alongToSections`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I} {A P P' : Type u}
  [Category.{0} A] [Category.{0} P] [Category.{0} P'] {G G' : A ⥤ I} {H : P × A ⥤ I}

/-- A transformation to `H` from `G` read off the second variable, as a functor to arrows. -/
def arrowFamily (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) : P × A ⥤ Arrow I where
  obj y := Arrow.mk (β.app y)
  map g := Arrow.homMk (G.map g.2) (H.map g) (β.naturality g)
  map_id y := Arrow.hom_ext _ _ (G.map_id y.2) (H.map_id y)
  map_comp f g := Arrow.hom_ext _ _ (G.map_comp f.2 g.2) (H.map_comp f g)

/-- The chain of arrows over a pair of chains. -/
def familyChain (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) {k : ℕ} (x : ComposableArrows P k)
    (t : ComposableArrows A k) : ComposableArrows (Arrow I) k :=
  Functor.prod' x t ⋙ arrowFamily β

/-- The sources of the chain of arrows are the image of the chain. -/
theorem familyChain_mem (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) {Δ : SimplexCategoryᵒᵖ}
    (x : (nerve P).obj Δ) (z : (sectionsAlong p G : SSet.{u}).obj Δ) :
    z.1.2.base = (srcNerve I).app Δ (familyChain β x z.1.1) :=
  z.2.symm

variable (p) in
/-- The values of a simplex with a slice section at the arrows. -/
def alongEval (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) :
    nerve P ⊗ (sectionsAlong p G : SSet.{u}) ⟶ C where
  app Δ := ↾fun w ↦ w.2.1.2.sect.app Δ
    ⟨(genericSimplex Δ, familyChain β w.1 w.2.1.1), generic_mem _ (familyChain_mem β w.1 w.2)⟩
  naturality Δ Δ' f := ConcreteCategory.hom_ext _ _ fun w ↦ by
    refine Eq.trans ?_ (NatTrans.naturality_apply w.2.1.2.sect f _)
    refine congrArg (w.2.1.2.sect.app Δ') (Subtype.ext (Prod.ext ?_ rfl))
    exact stdSimplex.objEquiv.injective
      ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)

/-- The values lie over the image of the pair of chains. -/
theorem alongEval_comp (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) :
    alongEval p β ≫ p = nerve P ◁ alongBase p G ≫ nerveProd P A ≫ nerveMap H :=
  NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun w ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app w.2.1.2.isSection.1 Δ)
      ⟨(genericSimplex Δ, familyChain β w.1 w.2.1.1),
        generic_mem _ (familyChain_mem β w.1 w.2)⟩)

/-- The values along `P` are coCartesian. -/
theorem isCoCartesianEdge_alongEval (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H)
    (e : (nerve P) _⦋1⦌) (y : (sectionsAlong p G : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p
      ((alongEval p β).app _ (e, (sectionsAlong p G : SSet.{u}).σ 0 y)) :=
  y.1.2.isSection.2 _ ⟨stdSimplex.objEquiv.symm (𝟙 ⦋0⦌),
    stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- The values form coCartesian sections. -/
theorem range_alongEval_le (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) :
    Subcomplex.range (lift (MonoidalClosed.curry (alongEval p β)) (alongBase p G)) ≤
      coCartesianSections p (nerveProd P A ≫ nerveMap H) := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections (alongEval p β) (alongBase p G)
    (alongEval_comp β) (isCoCartesianEdge_alongEval β)
  have : lift (MonoidalClosed.curry (alongEval p β)) (alongBase p G) =
      h ≫ (coCartesianSections p (nerveProd P A ≫ nerveMap H)).ι := by
    rw [← h₁, MonoidalClosed.curry_uncurry, ← h₂]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [this]
  rintro Δ _ ⟨x, rfl⟩
  exact (h.app Δ x).2

variable (p) in
/-- Slice sections along `G` give coCartesian sections along `P`. -/
def alongToSections (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) :
    (sectionsAlong p G : SSet.{u}) ⟶
      (coCartesianSections p (nerveProd P A ≫ nerveMap H) : SSet.{u}) :=
  Subcomplex.lift _ (range_alongEval_le β)

/-- The sections with their projection. -/
theorem alongToSections_ι (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) :
    alongToSections p β ≫ (coCartesianSections p (nerveProd P A ≫ nerveMap H)).ι =
      lift (MonoidalClosed.curry (alongEval p β)) (alongBase p G) :=
  rfl

/-- The sections lie over the nerve of `A`. -/
theorem alongToSections_base (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H) :
    alongToSections p β ≫ (coCartesianSections p (nerveProd P A ≫ nerveMap H)).ι ≫ snd _ _ =
      alongBase p G := by
  rw [← Category.assoc, alongToSections_ι, lift_snd]

/-- A transformation of the functors followed by a restriction of `P` commutes with taking
sections. -/
theorem alongMap_alongToSections (k : P' ⥤ P) (α : G ⟶ G')
    (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H)
    (β' : CategoryTheory.Prod.snd P' A ⋙ G' ⟶ k.prod (𝟭 A) ⋙ H)
    (hβ : ∀ x a, α.app a ≫ β'.app (x, a) = β.app (k.obj x, a)) :
    alongMap p α ≫ alongToSections p β' ≫
        (coCartesianSections p (nerveProd P' A ≫ nerveMap (k.prod (𝟭 A) ⋙ H))).ι =
      alongToSections p β ≫ (coCartesianSections p (nerveProd P A ≫ nerveMap H)).ι ≫
        (MonoidalClosed.pre (nerveMap k)).app C ▷ nerve A := by
  have h : (nerve P' ◁ alongMap p α) ≫ alongEval p β' =
      (nerveMap k ▷ _) ≫ alongEval p β := by
    refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
    refine congrArg (w.2.1.2.sect.app Δ) (Subtype.ext (Prod.ext rfl ?_))
    refine chain_ext rfl rfl fun l ↦ ?_
    refine (shift_hom α w.2.1.1 _ l).trans ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (· ≫ _) (Category.comp_id _)).trans (hβ (w.1.obj l) (w.2.1.1.obj l))
  rw [alongToSections_ι, ← Category.assoc (alongToSections p β), alongToSections_ι]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
      MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left, h]
  · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, lift_snd, alongMap_alongBase]

/-- When the arrows at `x₀` are identities, evaluation there gives back the values at the
identities. -/
theorem lift_const_alongEval (x₀ : P) (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H)
    (hG : G = Functor.prod' ((Functor.const A).obj x₀) (𝟭 A) ⋙ H)
    (hβ : ∀ a, β.app (x₀, a) = eqToHom (Functor.congr_obj hG a)) :
    lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 _) ≫ alongEval p β = alongToTotal p G := by
  subst hG
  refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine congrArg (z.1.2.sect.app Δ) (Subtype.ext (Prod.ext rfl ?_))
  refine Eq.trans ?_ (congrArg ((nerveMap (idArrow I)).app Δ) z.2)
  refine chain_ext rfl rfl fun l ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact hβ (z.1.1.obj l)

/-- When the arrows at an initial object are identities, taking sections is a categorical
equivalence. -/
theorem isCategoricalEquivalence_alongToSections (hp : IsCoCartesianFibration p) {x₀ : P}
    (h₀ : IsInitial x₀) (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H)
    (hG : G = Functor.prod' ((Functor.const A).obj x₀) (𝟭 A) ⋙ H)
    (hβ : ∀ a, β.app (x₀, a) = eqToHom (Functor.congr_obj hG a)) :
    IsCategoricalEquivalence_o (alongToSections p β) := by
  have hbase : lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 (nerve A)) ≫ nerveProd P A ≫ nerveMap H =
      nerveMap G := by
    rw [hG]
    exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have sq : IsPullback (pullback.fst p (nerveMap G)) (pullback.snd p (nerveMap G)) p (nerveMap G) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨e₁, h₁π, h₁t, he₁⟩ := hp.exists_evaluation_trivialFibration h₀
    (g := nerveProd P A ≫ nerveMap H) (show IsPullback (pullback.fst p (nerveMap G))
      (pullback.snd p (nerveMap G)) p _ by rw [hbase]; exact sq)
  obtain ⟨e₂, h₂π, h₂t, he₂⟩ := exists_trivialFibration_sectionsAlong (G := G) hp sq
  have e : alongToSections p β ≫ e₁ = e₂ := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, h₁t, h₂t]
      refine (comp_lift_const_assoc (A := nerve P) (nerveEquiv.symm x₀) (alongToSections p β)
        _).trans ?_
      rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc (alongToSections p β),
        alongToSections_ι, lift_fst, MonoidalClosed.uncurry_curry]
      exact lift_const_alongEval x₀ β hG hβ
    · rw [Category.assoc, h₁π, h₂π, alongToSections_base]
  have : InnerFibration p := hp.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : InnerFibration (pullback.snd p (nerveMap G)) :=
    ⟨MorphismProperty.of_isPullback sq hp.1.mem⟩
  have : Quasicategory (pullback p (nerveMap G)) :=
    quasicategory_of_innerFibration (pullback.snd p (nerveMap G))
  have : Quasicategory (sectionsAlong p G : SSet.{u}) := quasicategory_of_rlp he₂
  have : Quasicategory (coCartesianSections p (nerveProd P A ≫ nerveMap H) : SSet.{u}) :=
    quasicategory_of_rlp he₁
  exact IsCategoricalEquivalence_o.of_comp (isCategoricalEquivalence_of_rlp he₁)
    (e ▸ isCategoricalEquivalence_of_rlp he₂)

end

end InfinityCat.Rectification
