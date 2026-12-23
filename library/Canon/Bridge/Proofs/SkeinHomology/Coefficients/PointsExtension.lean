/-
Cocones of points with labels in linear presheaves, from points with labels in the category of
colours.
-/
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.DiscReading
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.Labels

/-!
# Cocones of points on unions of discs

Suppose points on the tame planes of the unions of smooth discs are values in skein categories
with lawful operations, linear in each label, and correspond along the inclusions compatibly with
operations and composition.  Then their composites with the Yoneda functors extend to cocones
with labels in linear presheaves, which correspond along the inclusions compatibly with
composition: the values and comparisons asked by `RibbonGraphB.PointsData`.

## Main results

* `RibbonGraphB.exists_pointsCocones`: the cocones and their comparisons.
-/

open CategoryTheory Limits MonoidalCategory TopologicalSpace Canon
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.DiscSystem
open scoped Manifold ContDiff

attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable
attribute [local instance] Canon.PresentableLinearCategory.Hom.linear
attribute [local instance] Canon.PresentableLinearCategory.Hom.preservesColimits

noncomputable section

namespace RibbonGraphB

universe w

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] {θ : 𝟭 A ≅ 𝟭 A} [BalancedBraided A]
  {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  [MonoidalCategory (LabelModule k A)] [BraidedCategory (LabelModule k A)]
  [BalancedBraided (LabelModule k A)] [(labelYoneda k A).Braided]

omit [BalancedBraided A] [T2Space M] [ParacompactSpace M] [MonoidalCategory (LabelModule k A)]
  [BraidedCategory (LabelModule k A)] [BalancedBraided (LabelModule k A)]
  [(labelYoneda k A).Braided] in
/-- A morphism of skein categories, included and then extended to free cocompletions. -/
theorem freePush_map_comp {U U' : Opens M} (h : U ≤ U') {x y : SkeinCat k θ U} (a : x ⟶ y)
    {x' y' : SkeinCat k θ U'} {μ : (SkeinCat.inclusion k θ h).obj x ⟶ x'}
    {μ' : (SkeinCat.inclusion k θ h).obj y ⟶ y'} {a' : x' ⟶ y'}
    (hμ : (SkeinCat.inclusion k θ h).map a ≫ μ' = μ ≫ a') :
    (freePush k θ h).functor.map ((skeinYoneda k θ U).map a) ≫
        (freePushIso k θ h).inv.app y ≫ (skeinYoneda k θ U').map μ' =
      ((freePushIso k θ h).inv.app x ≫ (skeinYoneda k θ U').map μ) ≫
        (skeinYoneda k θ U').map a' := by
  rw [← Category.assoc, ← Functor.comp_map, (freePushIso k θ h).inv.naturality, Category.assoc,
    Functor.comp_map, ← Functor.map_comp, hμ, Functor.map_comp, Category.assoc]

private theorem map_eqToHom_comp {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {a b c : C}
    (h : a = b) (m : b ⟶ c) (h' : G.obj a = G.obj b) :
    G.map (eqToHom h ≫ m) = eqToHom h' ≫ G.map m := by
  subst h
  simp

private theorem comparison_rearrange {C C' E E' : Type*} [Category C] [Category C'] [Category E]
    [Category E'] {G : C ⥤ C'} {Y : C ⥤ E} {Y' : C' ⥤ E'} {P : E ⥤ E'} (π : G ⋙ Y' ≅ Y ⋙ P)
    {a b : C} {a₂ z z' : C'} (μ : a ⟶ b) (μ' : G.obj b ⟶ z) (c : z ⟶ z') {p : E}
    (u : p ⟶ Y.obj a) {w : E'} (q : w ⟶ P.obj p) (i : a₂ ⟶ G.obj a)
    {r : w ⟶ Y'.obj a₂} (hq : q ≫ P.map u ≫ π.inv.app a = r ≫ Y'.map i) :
    r ≫ Y'.map (i ≫ G.map μ ≫ μ' ≫ c) =
      q ≫ P.map (u ≫ Y.map μ) ≫ (π.inv.app b ≫ Y'.map μ') ≫ Y'.map c := by
  have h := π.inv.naturality μ
  simp only [Functor.comp_obj, Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hq, reassoc_of% h]

private theorem map_eq_id_of_eq_id {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {X : C}
    {a : X ⟶ X} (ha : a = 𝟙 X) : Φ.map a = 𝟙 _ := by simp [ha]

private theorem inv_rearrange {E : Type*} [Category E] {a b c e : E} (α : a ≅ b) (β : b ≅ c)
    (γ : a ≅ e)
    (q : e ⟶ c) (h : α.hom ≫ β.hom = γ.hom ≫ q) {j : a ⟶ a} (hj : j = 𝟙 a) :
    q ≫ β.inv ≫ α.inv = γ.inv ≫ j := by
  rw [hj, Category.comp_id, ← cancel_epi γ.hom, ← reassoc_of% h]
  simp

private theorem chain_eq {E : Type*} [Category E] {a a' b b' c d e a₁ d₁ d₂ : E} {m : a ⟶ a'}
    {x' : a' ⟶ b'} {x : a ⟶ b} {p₁ : b ⟶ b'} {p₂ : b' ⟶ c} {p₃ : c ⟶ d} {p₄ : d ⟶ e}
    {q₁ : b ⟶ a₁} {q₂ : a₁ ⟶ c} {s : a₁ ⟶ d₁} {t : d₁ ⟶ d} {c' : d₁ ⟶ d₂} {u : d₂ ⟶ e}
    (h₀ : m ≫ x' = x ≫ p₁) (h₁ : p₁ ≫ p₂ = q₁ ≫ q₂) (h₂ : q₂ ≫ p₃ = s ≫ t)
    (h₃ : t ≫ p₄ = c' ≫ u) :
    (x ≫ q₁ ≫ s ≫ c') ≫ u = m ≫ x' ≫ p₂ ≫ p₃ ≫ p₄ := by
  rw [reassoc_of% h₀, reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp

variable
  (v : ∀ V : SmoothDiscs (surfaceCopy M),
    DiscSystem.Value (DiscSystem.smooth (discUnion V).1) A (SkeinCat k θ (discOpens V)))
  (O : ∀ V, DiscSystem.Ops (v V)) (hO : ∀ V, (O V).Laws)
  (hv : ∀ V r e, ((v V r).obj e).IsSlotwiseLinear k)
  (μ : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') (r : ℕ),
    (v V).postcomp (SkeinCat.inclusion k θ (discOpens_mono (leOfHom f))) r ≅
      (v V').pullback (DiscSystem.smoothPostMap (discArrow f)) r)
  (hleft : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorLeft X))
  (hright : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorRight X))
  (htw : ∀ a, (BalancedBraided.twist ((labelYoneda k A).obj a)).hom =
    (labelYoneda k A).map (BalancedBraided.twist a).hom)

/-- The comparison of values after the Yoneda functors along an inclusion. -/
def pointsComparison {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') (r : ℕ) :
    ((v V).postcomp (skeinYoneda k θ (discOpens V))).postcomp (discPush k θ f).functor r ≅
      ((v V').postcomp (skeinYoneda k θ (discOpens V'))).pullback
        (DiscSystem.smoothPostMap (discArrow f)) r :=
  Functor.isoWhiskerLeft (v V r) ((Functor.whiskeringRight _ _ _).mapIso
      (freePushIso k θ (discOpens_mono (leOfHom f))).symm) ≪≫
    Functor.isoWhiskerRight (μ f r)
      ((Functor.whiskeringRight _ _ _).obj (skeinYoneda k θ (discOpens V')))

omit [BalancedBraided A] [MonoidalCategory (LabelModule k A)]
  [BraidedCategory (LabelModule k A)] [BalancedBraided (LabelModule k A)]
  [(labelYoneda k A).Braided] in
theorem pointsComparison_app {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') (r : ℕ)
    (e : TamePlanes (discUnion V).1 r) (X : Fin r → A) :
    ((pointsComparison v μ f r).hom.app ⟨e⟩).app X =
      (freePushIso k θ (discOpens_mono (leOfHom f))).inv.app (((v V r).obj ⟨e⟩).obj X) ≫
        (skeinYoneda k θ (discOpens V')).map (((μ f r).hom.app ⟨e⟩).app X) :=
  rfl

omit [BalancedBraided A] [MonoidalCategory (LabelModule k A)]
  [BraidedCategory (LabelModule k A)] [BalancedBraided (LabelModule k A)]
  [(labelYoneda k A).Braided] in
/-- The comparisons compose when those of points do. -/
theorem pointsComparison_comp {V V' V'' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') (g : V' ⟶ V'')
    (r : ℕ) (y : TamePlanes (discUnion V).1 r) (X : Fin r → A)
    (hcomp : ((μ (f ≫ g) r).hom.app ⟨y⟩).app X =
        (SkeinCat.inclusionIso k θ (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g))
            (discOpens_mono (leOfHom (f ≫ g)))).inv.app (((v V r).obj ⟨y⟩).obj X) ≫
          (SkeinCat.inclusion k θ (discOpens_mono (leOfHom g))).map
              (((μ f r).hom.app ⟨y⟩).app X) ≫
            ((μ g r).hom.app ⟨y.postcomp (discArrow f)⟩).app X ≫
              ((v V'').cast (postcomp_postcomp _ _ _ (discArrow_comp f g) y) rfl).hom) :
    ((pointsComparison v μ (f ≫ g) r).hom.app ⟨y⟩).app X =
      (freePushComp k θ (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g))
          (discOpens_mono (leOfHom (f ≫ g)))).hom.app
            ((skeinYoneda k θ (discOpens V)).obj (((v V r).obj ⟨y⟩).obj X)) ≫
        (discPush k θ g).functor.map (((pointsComparison v μ f r).hom.app ⟨y⟩).app X) ≫
          ((pointsComparison v μ g r).hom.app ⟨y.postcomp (discArrow f)⟩).app X ≫
            (((v V'').postcomp (skeinYoneda k θ (discOpens V''))).cast
              (postcomp_postcomp _ _ _ (discArrow_comp f g) y) rfl).hom := by
  refine ((pointsComparison_app v μ (f ≫ g) r y X).trans
    (_ ≫= congrArg (skeinYoneda k θ (discOpens V'')).map hcomp)).trans ?_
  refine (comparison_rearrange (freePushIso k θ (discOpens_mono (leOfHom g)))
    (((μ f r).hom.app ⟨y⟩).app X) (((μ g r).hom.app ⟨y.postcomp (discArrow f)⟩).app X)
    ((v V'').cast (postcomp_postcomp _ _ _ (discArrow_comp f g) y) rfl).hom
    ((freePushIso k θ (discOpens_mono (leOfHom f))).inv.app (((v V r).obj ⟨y⟩).obj X))
    ((freePushComp k θ (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g))
          (discOpens_mono (leOfHom (f ≫ g)))).hom.app
            ((skeinYoneda k θ (discOpens V)).obj (((v V r).obj ⟨y⟩).obj X)))
    ((SkeinCat.inclusionIso k θ (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g))
      (discOpens_mono (leOfHom (f ≫ g)))).inv.app (((v V r).obj ⟨y⟩).obj X)) ?_).trans ?_
  · exact inv_rearrange ((freePushIso k θ (discOpens_mono (leOfHom g))).app _)
      ((discPush k θ g).functor.mapIso
        ((freePushIso k θ (discOpens_mono (leOfHom f))).app (((v V r).obj ⟨y⟩).obj X)))
      ((freePushIso k θ (discOpens_mono (leOfHom (f ≫ g)))).app (((v V r).obj ⟨y⟩).obj X))
      _ (freePushComp_app k θ _ _ _ _)
      (map_eq_id_of_eq_id (skeinYoneda k θ (discOpens V'')) (SkeinCat.inclusionIso_inv_app k θ
        _ _ _ (((v V r).obj ⟨y⟩).obj X)))
  · refine _ ≫= _ ≫= _ ≫= ?_
    simp [Value.cast]
    exact eqToHom_map _ _

include hO hv hleft hright htw in
/-- **Lawful points that correspond along inclusions give cocones on linear presheaves that
correspond along inclusions.** -/
theorem exists_pointsCocones
    (hrelabel : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') {r : ℕ}
      (τ : Equiv.Perm (Fin r)) (e : TamePlanes (discUnion V).1 r) (X : Fin r → A),
      (((O V).postcomp (SkeinCat.inclusion k θ (discOpens_mono (leOfHom f)))).relabelAt τ e X).hom ≫
          ((μ f r).hom.app ⟨e⟩).app X =
        ((μ f r).hom.app ⟨_⟩).app (X ∘ τ) ≫
          (((O V').pullback (DiscSystem.smoothPostMap (discArrow f))).relabelAt τ e X).hom)
    (hfuse : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') {r : ℕ}
      (e : TamePlanes (discUnion V).1 (r + 1)) (X : Fin (r + 2) → A),
      (((O V).postcomp (SkeinCat.inclusion k θ (discOpens_mono (leOfHom f)))).fuseAt e X).hom ≫
          ((μ f (r + 1)).hom.app ⟨e⟩).app ((DiscTuple.merge A r).obj X) =
        ((μ f (r + 2)).hom.app ⟨_⟩).app X ≫
          (((O V').pullback (DiscSystem.smoothPostMap (discArrow f))).fuseAt e X).hom)
    (hunit : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') {r : ℕ}
      (e : TamePlanes (discUnion V).1 (r + 1)) (X : Fin r → A),
      (((O V).postcomp (SkeinCat.inclusion k θ (discOpens_mono (leOfHom f)))).unitAt e X).hom ≫
          ((μ f (r + 1)).hom.app ⟨e⟩).app (Fin.cons (𝟙_ A) X) =
        ((μ f r).hom.app ⟨_⟩).app X ≫
          (((O V').pullback (DiscSystem.smoothPostMap (discArrow f))).unitAt e X).hom)
    (hcomp : ∀ {V V' V'' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') (g : V' ⟶ V'') (r : ℕ)
      (y : TamePlanes (discUnion V).1 r) (X : Fin r → A),
      ((μ (f ≫ g) r).hom.app ⟨y⟩).app X =
        (SkeinCat.inclusionIso k θ (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g))
            (discOpens_mono (leOfHom (f ≫ g)))).inv.app (((v V r).obj ⟨y⟩).obj X) ≫
          (SkeinCat.inclusion k θ (discOpens_mono (leOfHom g))).map
              (((μ f r).hom.app ⟨y⟩).app X) ≫
            ((μ g r).hom.app ⟨y.postcomp (discArrow f)⟩).app X ≫
              ((v V'').cast (postcomp_postcomp _ _ _ (discArrow_comp f g) y) rfl).hom) :
    ∃ (value : ∀ V : SmoothDiscs (surfaceCopy M), DiscSystem.Cocone
          (DiscSystem.smooth (discUnion V).1) (LabelModule k A) (discFree k θ V).carrier k)
      (_κ : ∀ V, LabelComparison ((O V).postcomp (skeinYoneda k θ (discOpens V))) (value V).ops
        (labelYoneda k A))
      (map : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V'),
        (value V).postcomp (discPush k θ f).functor ⟶
          (value V').comap (DiscSystem.smoothPostMap (discArrow f))),
      (∀ V r e, labelFunctors k A r (asPr (discFree k θ V)) (((value V).value r).obj e)) ∧
      ∀ {V V' V'' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') (g : V' ⟶ V'') (r : ℕ)
        (y : TamePlanes (discUnion V).1 r) (X : Fin r → LabelModule k A),
        (((map (f ≫ g)).iso r).hom.app ⟨y⟩).app X =
          (freePushComp k θ (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g))
              (discOpens_mono (leOfHom (f ≫ g)))).hom.app ((value V).value.obj y X) ≫
            (discPush k θ g).functor.map ((((map f).iso r).hom.app ⟨y⟩).app X) ≫
              (((map g).iso r).hom.app ⟨y.postcomp (discArrow f)⟩).app X ≫
                ((value V'').value.cast
                  (postcomp_postcomp _ _ _ (discArrow_comp f g) y) rfl).hom := by
  have hY : ∀ U : Opens M, (skeinYoneda k θ U).Additive := fun U =>
    additive_yonedaModule k (SkeinCat k θ U)
  have hY' : ∀ U : Opens M, (skeinYoneda k θ U).Linear k := fun U =>
    linear_yonedaModule k (SkeinCat k θ U)
  choose value hval κ using fun V => exists_cocone_leftModule (E := asPr (discFree k θ V))
    hleft hright htw _ ((hO V).postcomp (skeinYoneda k θ (discOpens V)))
    (fun r e => (hv V r e).comp (skeinYoneda k θ (discOpens V)))
  replace κ := fun V => (κ V).some
  have hpush : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') r e,
      labelFunctors k A r (asPr (discFree k θ V'))
        ((((value V).postcomp (discPush k θ f).functor).value r).obj e) :=
    fun {V V'} f r e φ hφ => by
    obtain ⟨_, _, _⟩ := hval V r e φ hφ
    exact ⟨inferInstanceAs ((φ.2 ⋙ ((value V).value r).obj e) ⋙
        (discPush k θ f).functor).Additive,
      inferInstanceAs (((φ.2 ⋙ ((value V).value r).obj e) ⋙ (discPush k θ f).functor).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{w, w} ((φ.2 ⋙ ((value V).value r).obj e) ⋙
        (discPush k θ f).functor))⟩
  choose map hmap huniq using fun {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') =>
    existsUnique_hom_leftModule hleft hright (hpush f)
      (σ' := (value V').comap (DiscSystem.smoothPostMap (discArrow f)))
      (fun r e => hval V' r _) ((κ V).postcomp (discPush k θ f).functor)
      ((κ V').pullback (DiscSystem.smoothPostMap (discArrow f))) (pointsComparison v μ f)
      (fun τ e X => by
        refine (freePush_map_comp _ _ (hrelabel f τ e X)).trans (_ ≫= ?_)
        simp [Ops.pullback, Ops.postcomp, Ops.relabelAt, Map.preIso, eqToHom_map, eqToHom_app]
        exact map_eqToHom_comp _ _ _ _)
      (fun e X => by
        refine (freePush_map_comp _ _ (hfuse f e X)).trans (_ ≫= ?_)
        simp [Ops.pullback, Ops.postcomp, Ops.fuseAt, Map.preIso, eqToHom_map, eqToHom_app]
        exact map_eqToHom_comp _ _ _ _)
      (fun e X => by
        refine (freePush_map_comp _ _ (hunit f e X)).trans (_ ≫= ?_)
        simp [Ops.pullback, Ops.postcomp, Ops.unitAt, Map.preIso, eqToHom_map, eqToHom_app]
        exact map_eqToHom_comp _ _ _ _)
  refine ⟨value, κ, map, hval, fun {V V' V''} f g r y X => ?_⟩
  let G := ((value V).value r).obj ⟨y⟩
  let φ := freePushComp k θ (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g))
    (discOpens_mono (leOfHom (f ≫ g)))
  have hy : (y.postcomp (discArrow f)).postcomp (discArrow g) = y.postcomp (discArrow (f ≫ g)) :=
    postcomp_postcomp _ _ _ (discArrow_comp f g) y
  let η : G ⋙ (discPush k θ (f ≫ g)).functor ⟶
      ((value V'').value r).obj ⟨y.postcomp (discArrow (f ≫ g))⟩ :=
    Functor.whiskerLeft G φ.hom ≫
      Functor.whiskerRight (((map f).iso r).hom.app ⟨y⟩) (discPush k θ g).functor ≫
        ((map g).iso r).hom.app ⟨y.postcomp (discArrow f)⟩ ≫
          eqToHom (congrArg (fun e => ((value V'').value r).obj ⟨e⟩) hy)
  have hη : ∀ X, η.app X = φ.hom.app (G.obj X) ≫
      (discPush k θ g).functor.map ((((map f).iso r).hom.app ⟨y⟩).app X) ≫
        (((map g).iso r).hom.app ⟨y.postcomp (discArrow f)⟩).app X ≫
          ((value V'').value.cast hy rfl).hom := fun X => by
    refine (_ ≫= _ ≫= _ ≫= ?_)
    exact eqToHom_app _ _
  refine (congr_app (eq_of_whiskerLeft_eq (η' := η) (hpush (f ≫ g) r ⟨y⟩)
    (hval V'' r ⟨y.postcomp (discArrow (f ≫ g))⟩) fun X₀ => ?_) X).trans (hη X)
  apply (cancel_epi ((discPush k θ (f ≫ g)).functor.map
    ((((κ V).app r).hom.app ⟨y⟩).app X₀))).1
  refine (hmap (f ≫ g) r ⟨y⟩ X₀).trans ?_
  rw [hη, pointsComparison_comp v μ f g r y X₀ (hcomp f g r y X₀)]
  let Z := (piMap (labelYoneda k A) r).obj X₀
  let yf := FundamentalGroupoid.mk (y.postcomp (discArrow f))
  have hn := φ.hom.naturality ((((κ V).app r).hom.app ⟨y⟩).app X₀)
  have h₁ : (discPush k θ g).functor.map
        ((discPush k θ f).functor.map ((((κ V).app r).hom.app ⟨y⟩).app X₀)) ≫
      (discPush k θ g).functor.map ((((map f).iso r).hom.app ⟨y⟩).app Z) =
      (discPush k θ g).functor.map (((pointsComparison v μ f r).hom.app ⟨y⟩).app X₀) ≫
        (discPush k θ g).functor.map ((((κ V').app r).hom.app yf).app X₀) := by
    exact ((Functor.map_comp _ _ _).symm.trans
      (congrArg (discPush k θ g).functor.map (hmap f r ⟨y⟩ X₀))).trans (Functor.map_comp _ _ _)
  have h₂ : (discPush k θ g).functor.map ((((κ V').app r).hom.app yf).app X₀) ≫
      (((map g).iso r).hom.app yf).app Z =
      ((pointsComparison v μ g r).hom.app yf).app X₀ ≫
        (((κ V'').app r).hom.app ⟨(y.postcomp (discArrow f)).postcomp (discArrow g)⟩).app X₀ :=
    hmap g r yf X₀
  have h₃ : (((κ V'').app r).hom.app
        ⟨(y.postcomp (discArrow f)).postcomp (discArrow g)⟩).app X₀ ≫
      ((value V'').value.cast (X := Z) hy rfl).hom =
      (((v V'').postcomp (skeinYoneda k θ (discOpens V''))).cast (X := X₀) hy rfl).hom ≫
        (((κ V'').app r).hom.app ⟨y.postcomp (discArrow (f ≫ g))⟩).app X₀ :=
    app_app_eqToHom ((κ V'').app r).hom (congrArg FundamentalGroupoid.mk hy) X₀
      (congrArg (fun e => ((((value V'').value r).obj ⟨e⟩).obj Z)) hy)
  exact chain_eq hn h₁ h₂ h₃

end RibbonGraphB

end
