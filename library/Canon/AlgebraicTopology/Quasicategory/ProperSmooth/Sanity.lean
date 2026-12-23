import Canon.AlgebraicTopology.Quasicategory.ProperSmooth
import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Canon.AlgebraicTopology.Quasicategory.Cocartesian

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet

/-- Every isomorphism of simplicial sets is proper. Fails if the second square is only
required to commute (not to be Cartesian), since then `u'` is arbitrary.
Catalogue: ht-def-proper-morphism. -/
theorem properMorphisms_of_isIso {A B : SSet.{u}} (p : A ⟶ B) [IsIso p] : properMorphisms p := by
  intro A' B' A'' B'' u p' w u' p'' v h₁ h₂ ⟨C, i, q, hi, hq, hiq⟩
  have : IsIso p' := h₁.isIso_snd_of_isIso
  have : IsIso p'' := h₂.isIso_snd_of_isIso
  refine ⟨C, p'' ≫ i, q ≫ inv p', MorphismProperty.comp_mem _ _ _ (fun _ _ _ _ ↦ inferInstance) hi,
    MorphismProperty.comp_mem _ _ _ hq (fun _ _ _ _ ↦ inferInstance), ?_⟩
  rw [← cancel_mono p']
  simp [hiq, h₂.w]

/-- The base change of a final map along a proper morphism is final (the inner square alone).
Fails if the definition concludes cofinality, or tests the wrong leg of the square.
Catalogue: ht-def-proper-morphism. -/
theorem properMorphisms.final_of_isPullback {A B A'' B'' : SSet.{u}} {p : A ⟶ B}
    (hp : properMorphisms p) {u' : A'' ⟶ A} {p'' : A'' ⟶ B''} {v : B'' ⟶ B}
    (h : IsPullback u' p'' p v) (hv : finalMorphisms v) : finalMorphisms u' :=
  hp (𝟙 A) p (𝟙 B) u' p'' v IsPullback.of_id_fst h hv

/-- Proper morphisms are stable under base change. Fails if the outer square of Definition 4.4.1
is dropped (only final maps `B'' → B` pulled back along `p` itself are tested).
Catalogue: ht-def-proper-morphism. -/
theorem properMorphisms.of_isPullback {A B A₀ B₀ : SSet.{u}} {p : A ⟶ B}
    (hp : properMorphisms p) {u₀ : A₀ ⟶ A} {p₀ : A₀ ⟶ B₀} {w₀ : B₀ ⟶ B}
    (h : IsPullback u₀ p₀ p w₀) : properMorphisms p₀ :=
  fun _ _ _ _ u p' w u' p'' v h₁ h₂ hv ↦ hp (u ≫ u₀) p' (w ≫ w₀) u' p'' v (h₁.paste_horiz h) h₂ hv

/-- Every isomorphism of simplicial sets is smooth.
Catalogue: ht-def-smooth-morphism. -/
theorem smoothMorphisms_of_isIso {A B : SSet.{u}} (p : A ⟶ B) [IsIso p] : smoothMorphisms p :=
  properMorphisms_of_isIso (opFunctor.map p)

/-- The base change of a cofinal map along a smooth morphism is cofinal. Fails if the passage to
opposites is dropped (smooth = proper), which would make it the base change of final maps.
Catalogue: ht-def-smooth-morphism. -/
theorem smoothMorphisms.cofinal_of_isPullback {A B A'' B'' : SSet.{u}} {p : A ⟶ B}
    (hp : smoothMorphisms p) {u' : A'' ⟶ A} {p'' : A'' ⟶ B''} {v : B'' ⟶ B}
    (h : IsPullback u' p'' p v) (hv : cofinalMorphisms v) : cofinalMorphisms u' := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact properMorphisms.final_of_isPullback (p := opFunctor.map p) hp
    (Functor.map_isPullback opFunctor h) hv

/-- Reuse: the module's `leftFibrationClass` is the library's `SSet.leftFibrations`
(`leftHornInclusions.rlp`, Canon.AlgebraicTopology.Quasicategory.LeftFibration). Fails if either
class is changed (e.g. the variance swapped).
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem leftFibrationClass_eq_leftFibrations :
    (leftFibrationClass : MorphismProperty SSet.{u}) = leftFibrations := by
  ext X S p
  constructor
  · intro h A B i hi
    cases hi with
    | intro i hi => exact h _ i hi
  · intro h n i hi
    exact h _ (leftHornInclusions.intro i hi)

/-- The empty simplicial set `∅ = ⊥ ⊂ Δ⁰` has no simplices.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem isEmpty_bot_obj (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) :=
  ⟨fun x ↦ by simpa using x.2⟩

/-- A simplicial set with no vertices has no simplices.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem isEmpty_obj_of_isEmpty_zero {X : SSet.{u}} (hX : IsEmpty (X _⦋0⦌))
    (n : SimplexCategoryᵒᵖ) : IsEmpty (X.obj n) :=
  ⟨fun x ↦ hX.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩

/-- A simplicial set with no vertices maps to every simplicial set.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem nonempty_hom_of_isEmpty {X Y : SSet.{u}} (hX : IsEmpty (X _⦋0⦌)) :
    Nonempty (X ⟶ Y) :=
  ⟨{ app n := ↾(fun x ↦ ((isEmpty_obj_of_isEmpty_zero hX n).false x).elim)
     naturality _ _ _ := by ext x; exact ((isEmpty_obj_of_isEmpty_zero hX _).false x).elim }⟩

/-- Maps out of a simplicial set with no vertices are equal.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hom_ext_of_isEmpty_vertices {X Y : SSet.{u}} (hX : IsEmpty (X _⦋0⦌)) (f g : X ⟶ Y) :
    f = g := by
  ext n x; exact ((isEmpty_obj_of_isEmpty_zero hX n).false x).elim

/-- The empty simplicial set is a Kan complex (horns are non-empty).
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance kanComplex_bot : KanComplex ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  KanComplex.iff.2 fun _ i f _ ↦
    ((isEmpty_bot_obj _).false (yonedaEquiv (f _ (Fin.succAbove_ne i 0)))).elim

/-- A map from a simplicial set with no vertices to one with a vertex is not a weak equivalence
(test against the Kan complex `∅`).
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem not_isWeakEquivalence_of_isEmpty {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsEmpty (X _⦋0⦌))
    (y : Y _⦋0⦌) : ¬ IsWeakEquivalence f := by
  intro h
  obtain ⟨g⟩ := nonempty_hom_of_isEmpty (Y := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})) hX
  obtain ⟨k, -⟩ := (h _).1 g
  exact (isEmpty_bot_obj _).false (k.app _ y)

/-- A map `F ⟶ G` over `C` gives a vertex of `Map_C(F, G)`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem nonempty_relativeMappingSpaceOver {C : SSet.{u}} {F G : Over C} (φ : F ⟶ G) :
    Nonempty ((relativeMappingSpaceOver F G) _⦋0⦌) := by
  refine ⟨yonedaEquiv (toUnit Δ[0] ≫
    pullback.lift (curry (fst F.left (𝟙_ _) ≫ φ.left)) (𝟙 _) ?_)⟩
  rw [← curry_natural_right, Category.assoc, Over.w, Category.id_comp]

/-- A point of `Map_C(F, G)` gives a map `F ⟶ G` over `C`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem nonempty_hom_of_relativeMappingSpaceOver {C : SSet.{u}} {F G : Over C}
    (m : 𝟙_ SSet.{u} ⟶ pullback ((ihom F.left).map G.hom) (curry (fst F.left (𝟙_ _) ≫ F.hom))) :
    Nonempty (F ⟶ G) := by
  have hm : (m ≫ pullback.fst _ _) ≫ (ihom F.left).map G.hom =
      curry (fst F.left (𝟙_ _) ≫ F.hom) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _),
      Category.id_comp]
  refine ⟨Over.homMk (lift (𝟙 F.left) (toUnit _) ≫ uncurry (m ≫ pullback.fst _ _)) ?_⟩
  rw [Category.assoc, ← uncurry_natural_right, hm, uncurry_curry]
  simp

/-- `∅ → Δ⁰` is a right fibration (no horn maps to `∅`).
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem rightFibrations_bot :
    rightFibrations (Subcomplex.ι (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) := fun _ i _ ↦
  ⟨fun {t _} _ ↦ ((isEmpty_bot_obj _).false
    (t.app _ (horn.face i (i.succAbove 0) (Fin.succAbove_ne i 0)))).elim⟩

/-- `weakEquivalencesOver` excludes something: `∅ → Δ⁰` over `Δ⁰` is not a contravariant equivalence
(test object `W = (∅ → Δ⁰)`: `Map(Δ⁰, W) = ∅ → Map(∅, W) = Δ⁰`). Fails if the class is replaced by
all maps, or the test objects are not restricted to `P`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem not_weakEquivalencesOver_rightFibrations_bot :
    ¬ weakEquivalencesOver rightFibrations Δ[0]
      (Over.homMk (Subcomplex.ι ⊥) :
        Over.mk (Subcomplex.ι (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) ⟶ Over.mk (𝟙 Δ[0])) := by
  intro h
  refine not_isWeakEquivalence_of_isEmpty _ ⟨fun x ↦ ?_⟩
    (nonempty_relativeMappingSpaceOver (𝟙 _)).some (h _ rightFibrations_bot)
  obtain ⟨φ⟩ := nonempty_hom_of_relativeMappingSpaceOver
    (stdSimplex.isTerminalObj₀.from (𝟙_ _) ≫ yonedaEquiv.symm x)
  exact (isEmpty_bot_obj _).false (φ.left.app _ (yonedaEquiv (𝟙 Δ[0])))

/-- Identities over `A` are weak equivalences over `A`, for any class of test objects. Fails if
restriction along `f` is replaced by something not sending `𝟙` to `𝟙`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem weakEquivalencesOver_id (P : MorphismProperty SSet.{u}) {A : SSet.{u}} (X : Over A) :
    weakEquivalencesOver P A (𝟙 X) := by
  intro W _
  have : relativeMappingSpaceOver.precomp (𝟙 X) W = 𝟙 _ := by
    apply pullback.hom_ext <;>
      simp [relativeMappingSpaceOver.precomp, MonoidalClosed.pre_id] <;> rfl
  rw [this]
  intro K _
  exact ⟨fun g ↦ ⟨g, by simpa using Relation.EqvGen.refl g⟩, fun h h' H ↦ by simpa using H⟩

/-- Degenerate case: with no fibrant test objects every map over `A` is a weak equivalence over
`A`. Fails if the test objects `W` are not restricted to the class `P`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem weakEquivalencesOver_empty {A : SSet.{u}} {X Y : Over A} (f : X ⟶ Y) :
    weakEquivalencesOver (fun _ _ _ ↦ False) A f := fun _ h ↦ h.elim

/-- The test class of `RFib` is the right fibrations. Fails under the variance swap.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem rightFibrations_iff {X A : SSet.{u}} (p : X ⟶ A) :
    rightFibrations p ↔ IsRightFibration p := Iff.rfl

/-- `sSet/A → RFib(A)` inverts the maps inducing equivalences on `Map_A(−, W)` for every right
fibration `W`. Fails if `RFib` is built from the left fibrations or localizes at another class.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem RFib.inverts (A : SSet.{u}) :
    (weakEquivalencesOver (fun _ _ p ↦ IsRightFibration p) A).IsInvertedBy
      (MorphismProperty.Q _ : Over A ⥤ RFib A) :=
  Localization.inverts _ _

/-- The test class of `LFib` is the left fibrations. Fails under the variance swap.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem leftFibrationClass_iff {X A : SSet.{u}} (p : X ⟶ A) :
    leftFibrationClass p ↔ IsLeftFibration p := Iff.rfl

/-- `sSet/A → LFib(A)` inverts the maps inducing equivalences on `Map_A(−, W)` for every left
fibration `W`. Fails if `LFib` is built from the right fibrations.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem HoLFib.inverts (A : SSet.{u}) :
    (weakEquivalencesOver (fun _ _ p ↦ IsLeftFibration p) A).IsInvertedBy
      (MorphismProperty.Q _ : Over A ⥤ HoLFib A) :=
  Localization.inverts _ _

/-- If `X ↦ Xᵒᵖ` sends contravariant equivalences over `Aᵒᵖ` to covariant ones over `A`, then
`RFib(Aᵒᵖ) → LFib(A)` is induced by it on the localizations. Fails if the functor lands in
`RFib(A)` (variance not flipped) or is not the derived functor of `X ↦ Xᵒᵖ`.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem RFib.opToLFib_iso_of_inverts (A : SSet.{u})
    [(Over.post opFunctor ⋙ Over.map (opFunctorCompOpFunctorIso.hom.app A) ⋙
      (weakEquivalencesOver leftFibrationClass A).Q).HasLeftDerivedFunctor
        (weakEquivalencesOver rightFibrations A.op)]
    (hF : (weakEquivalencesOver rightFibrations A.op).IsInvertedBy
      (Over.post opFunctor ⋙ Over.map (opFunctorCompOpFunctorIso.hom.app A) ⋙
        (weakEquivalencesOver leftFibrationClass A).Q)) :
    Nonempty ((weakEquivalencesOver rightFibrations A.op).Q ⋙ RFib.opToLFib A ≅
      Over.post opFunctor ⋙ Over.map (opFunctorCompOpFunctorIso.hom.app A) ⋙
        (weakEquivalencesOver leftFibrationClass A).Q) :=
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (RFib.opToLFib A)
    (Functor.totalLeftDerivedCounit _ _ _) hF
  ⟨asIso (Functor.totalLeftDerivedCounit _ _ _)⟩

/-- The equivalence `RFib(Aᵒᵖ) ≌ LFib(A)` is induced by `X ↦ Xᵒᵖ`: `Q ⋙ Φ ≅ (−)ᵒᵖ ⋙ Q`. Fails if
the equivalence is not the functor induced on localizations by `overOpEquiv A` (e.g. lands in
`RFib(A)`, or is induced by the identity of `sSet/A`).
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem RFib.opEquivLFib_functor_iso (A : SSet.{u})
    (h : (weakEquivalencesOver rightFibrations A.op).map (overOpEquiv A).functor =
      weakEquivalencesOver leftFibrationClass A) :
    Nonempty ((weakEquivalencesOver rightFibrations A.op).Q ⋙ (RFib.opEquivLFib A h).functor ≅
      (overOpEquiv A).functor ⋙ (weakEquivalencesOver leftFibrationClass A).Q) :=
  ⟨(LocalizerMorphism.catCommSq ⟨(overOpEquiv A).functor,
    fun _ _ _ hf ↦ h ▸ MorphismProperty.map_mem_map _ _ _ hf⟩
      (weakEquivalencesOver rightFibrations A.op).Q
        (weakEquivalencesOver leftFibrationClass A).Q).iso.symm⟩

/-- Degenerate case: the terminal object `𝟙 Aᵒᵖ` of `RFib(Aᵒᵖ)` goes to the terminal object
`𝟙 A` of `LFib(A)`. Fails if `X ↦ Xᵒᵖ` is composed with anything other than `Aᵒᵖᵒᵖ ≅ A`.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem RFib.opEquivLFib_obj_id (A : SSet.{u})
    (h : (weakEquivalencesOver rightFibrations A.op).map (overOpEquiv A).functor =
      weakEquivalencesOver leftFibrationClass A) :
    Nonempty ((RFib.opEquivLFib A h).functor.obj
        ((weakEquivalencesOver rightFibrations A.op).Q.obj (Over.mk (𝟙 A.op))) ≅
      (weakEquivalencesOver leftFibrationClass A).Q.obj (Over.mk (𝟙 A))) :=
  ⟨(RFib.opEquivLFib_functor_iso A h).some.app _ ≪≫
    (weakEquivalencesOver leftFibrationClass A).Q.mapIso
      (Over.isoMk (opFunctorCompOpFunctorIso.app A)
        (by
          change opFunctorCompOpFunctorIso.hom.app A ≫ 𝟙 A =
            opFunctor.map (𝟙 A.op) ≫ opFunctorCompOpFunctorIso.hom.app A
          simp))⟩

namespace ProperSmoothSanity

/-- Precomposition of a homotopy. -/
noncomputable def homotopyPrecomp {X' X Y : SSet.{u}} (a : X' ⟶ X) {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy (a ≫ f) (a ≫ g) where
  h := a ▷ _ ≫ H.h
  h₀ := by
    change ι₀ ≫ a ▷ _ ≫ H.h = a ≫ f
    rw [ι₀_comp_assoc, SSet.Homotopy.h₀]
  h₁ := by
    change ι₁ ≫ a ▷ _ ≫ H.h = a ≫ g
    rw [ι₁_comp_assoc, SSet.Homotopy.h₁]
  rel := by ext _ ⟨x, _⟩; exact x.2.elim

/-- Precomposition preserves the homotopy relation generated by `Δ[1]`-homotopies. -/
lemma eqvGen_precomp {X' X K : SSet.{u}} (a : X' ⟶ X) {f g : X ⟶ K}
    (h : Relation.EqvGen (fun x y : X ⟶ K ↦ Nonempty (SSet.Homotopy x y)) f g) :
    Relation.EqvGen (fun x y : X' ⟶ K ↦ Nonempty (SSet.Homotopy x y)) (a ≫ f) (a ≫ g) := by
  induction h with
  | rel x y hxy => exact .rel _ _ ⟨homotopyPrecomp a hxy.some⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A weak equivalence transported along isomorphisms of source and target. -/
theorem isWeakEquivalence_of_iso {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (eX : X ≅ X') (eY : Y ≅ Y') (w : eX.hom ≫ g = f ≫ eY.hom) (hf : IsWeakEquivalence f) :
    IsWeakEquivalence g := by
  have hg : g = eX.inv ≫ f ≫ eY.hom := by rw [← w, Iso.inv_hom_id_assoc]
  intro K _
  obtain ⟨h₁, h₂⟩ := hf K
  refine ⟨fun k ↦ ?_, fun h h' hh ↦ ?_⟩
  · obtain ⟨h, hh⟩ := h₁ (eX.hom ≫ k)
    refine ⟨eY.inv ≫ h, ?_⟩
    have := eqvGen_precomp eX.inv hh
    simpa [hg] using this
  · have := h₂ _ _ (by simpa [hg] using eqvGen_precomp eX.hom hh)
    simpa using eqvGen_precomp eY.inv this

section MappingSpace

variable {C : SSet.{u}}

/-- The projection `Map_C(F, G) → Hom(F, G)`. -/
noncomputable def π₁ (F G : Over C) : relativeMappingSpaceOver F G ⟶ (ihom F.left).obj G.left :=
  pullback.fst ((ihom F.left).map G.hom) (curry (fst F.left (𝟙_ _) ≫ F.hom))

lemma π₁_condition (F G : Over C) : π₁ F G ≫ (ihom F.left).map G.hom =
    toUnit _ ≫ curry (fst F.left (𝟙_ _) ≫ F.hom) := by
  have h := pullback.condition (f := (ihom F.left).map G.hom)
    (g := curry (fst F.left (𝟙_ _) ≫ F.hom))
  rw [toUnit_unique (pullback.snd _ _) (toUnit _)] at h
  exact h

/-- The evaluation `F × Map_C(F, G) → G`. -/
noncomputable def ev (F G : Over C) : F.left ⊗ relativeMappingSpaceOver F G ⟶ G.left :=
  uncurry (π₁ F G)

@[reassoc]
lemma ev_hom (F G : Over C) : ev F G ≫ G.hom = fst _ _ ≫ F.hom := by
  rw [ev, ← uncurry_natural_right, π₁_condition, uncurry_natural_left, uncurry_curry]
  simp

/-- A map `F × T → G` over `C` as a map `T → Map_C(F, G)`. -/
noncomputable def mk {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : T ⟶ relativeMappingSpaceOver F G :=
  pullback.lift (curry g) (toUnit T) (by
    rw [← curry_natural_right, hg, ← curry_natural_left]
    simp)

lemma mk_π₁ {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : mk g hg ≫ π₁ F G = curry g :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma whiskerLeft_mk_ev {F G : Over C} {T : SSet.{u}} (g : F.left ⊗ T ⟶ G.left)
    (hg : g ≫ G.hom = fst _ _ ≫ F.hom) : (F.left ◁ mk g hg) ≫ ev F G = g := by
  rw [ev, ← uncurry_natural_left, mk_π₁, uncurry_curry]

lemma hom_ext_ev {F G : Over C} {T : SSet.{u}} {φ ψ : T ⟶ relativeMappingSpaceOver F G}
    (h : (F.left ◁ φ) ≫ ev F G = (F.left ◁ ψ) ≫ ev F G) : φ = ψ := by
  refine pullback.hom_ext (f := (ihom F.left).map G.hom)
    (g := curry (fst F.left (𝟙_ _) ≫ F.hom)) ?_ (toUnit_unique _ _)
  apply uncurry_injective
  change uncurry (φ ≫ π₁ F G) = uncurry (ψ ≫ π₁ F G)
  rw [uncurry_natural_left, uncurry_natural_left]
  exact h

lemma precomp_π₁ {F F' : Over C} (i : F' ⟶ F) (G : Over C) :
    relativeMappingSpaceOver.precomp i G ≫ π₁ F' G = π₁ F G ≫ (pre i.left).app G.left :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma precomp_ev {F F' : Over C} (i : F' ⟶ F) (G : Over C) :
    (F'.left ◁ relativeMappingSpaceOver.precomp i G) ≫ ev F' G = (i.left ▷ _) ≫ ev F G := by
  rw [ev, ev, ← uncurry_natural_left, precomp_π₁, uncurry_pre_app]

/-- Maps `F × T → G` over `C`. -/
abbrev OverHom (F G : Over C) (T : SSet.{u}) : Type u :=
  {g : F.left ⊗ T ⟶ G.left // g ≫ G.hom = fst _ _ ≫ F.hom}

/-- Restriction of a map `F × T → G` over `C` along `T' → T`. -/
def OverHom.restrict {F G : Over C} {T T' : SSet.{u}} (t : T' ⟶ T) (g : OverHom F G T) :
    OverHom F G T' :=
  ⟨(F.left ◁ t) ≫ g.1, by rw [Category.assoc, g.2, whiskerLeft_fst_assoc]⟩

/-- Precomposition of a map `F × T → G` over `C` with `F' → F`. -/
def OverHom.precomp {F F' G : Over C} {T : SSet.{u}} (i : F' ⟶ F) (g : OverHom F G T) :
    OverHom F' G T :=
  ⟨(i.left ▷ T) ≫ g.1, by rw [Category.assoc, g.2, whiskerRight_fst_assoc, Over.w]⟩

/-- The evaluation as a map over `C`. -/
noncomputable def evHom (F G : Over C) : OverHom F G (relativeMappingSpaceOver F G) :=
  ⟨ev F G, ev_hom F G⟩

lemma whiskerLeft_ev {F G : Over C} {T : SSet.{u}} (φ : T ⟶ relativeMappingSpaceOver F G) :
    (F.left ◁ φ) ≫ ev F G = ((evHom F G).restrict φ).1 := rfl

end MappingSpace

section IsoOfEquiv

variable {C C' : SSet.{u}} {F G : Over C} {F' G' : Over C'}
  (Φ : ∀ T, OverHom F G T ≃ OverHom F' G' T)
  (hΦ : ∀ (T T' : SSet.{u}) (t : T' ⟶ T) (g : OverHom F G T),
    Φ T' (g.restrict t) = (Φ T g).restrict t)

/-- The map of mapping spaces induced by a natural bijection of maps over the bases. -/
noncomputable def homOfEquiv : relativeMappingSpaceOver F G ⟶ relativeMappingSpaceOver F' G' :=
  mk (Φ _ (evHom F G)).1 (Φ _ (evHom F G)).2

lemma restrict_homOfEquiv :
    (evHom F' G').restrict (homOfEquiv Φ) = Φ _ (evHom F G) :=
  Subtype.ext (whiskerLeft_mk_ev _ _)

include hΦ in
lemma whiskerLeft_homOfEquiv_ev {T : SSet.{u}} (φ : T ⟶ relativeMappingSpaceOver F G) :
    (F'.left ◁ (φ ≫ homOfEquiv Φ)) ≫ ev F' G' = (Φ T ((evHom F G).restrict φ)).1 := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, homOfEquiv, whiskerLeft_mk_ev, hΦ]
  rfl

/-- The isomorphism of mapping spaces induced by a natural bijection. -/
noncomputable def isoOfEquiv : relativeMappingSpaceOver F G ≅ relativeMappingSpaceOver F' G' where
  hom := homOfEquiv Φ
  inv := homOfEquiv (fun T ↦ (Φ T).symm)
  hom_inv_id := by
    have hΨ : ∀ (T T' : SSet.{u}) (t : T' ⟶ T) (g : OverHom F' G' T),
        (Φ T').symm (g.restrict t) = ((Φ T).symm g).restrict t := fun T T' t g ↦ by
      rw [Equiv.symm_apply_eq, hΦ, Equiv.apply_symm_apply]
    apply hom_ext_ev
    rw [whiskerLeft_homOfEquiv_ev _ hΨ, restrict_homOfEquiv, Equiv.symm_apply_apply]
    simp [evHom]
  inv_hom_id := by
    have hΨ : ∀ (T T' : SSet.{u}) (t : T' ⟶ T) (g : OverHom F' G' T),
        (Φ T').symm (g.restrict t) = ((Φ T).symm g).restrict t := fun T T' t g ↦ by
      rw [Equiv.symm_apply_eq, hΦ, Equiv.apply_symm_apply]
    apply hom_ext_ev
    rw [whiskerLeft_homOfEquiv_ev _ hΦ, restrict_homOfEquiv (fun T ↦ (Φ T).symm),
      Equiv.apply_symm_apply]
    simp [evHom]

lemma precomp_homOfEquiv {X : Over C} {X' : Over C'} (i : X ⟶ F) (i' : X' ⟶ F')
    (Ψ : ∀ T, OverHom X G T ≃ OverHom X' G' T)
    (hΨ : ∀ (T T' : SSet.{u}) (t : T' ⟶ T) (g : OverHom X G T),
      Ψ T' (g.restrict t) = (Ψ T g).restrict t)
    (h : ∀ (T : SSet.{u}) (g : OverHom F G T), Ψ T (g.precomp i) = (Φ T g).precomp i') :
    relativeMappingSpaceOver.precomp i G ≫ homOfEquiv Ψ =
      homOfEquiv Φ ≫ relativeMappingSpaceOver.precomp i' G' := by
  apply hom_ext_ev
  rw [whiskerLeft_homOfEquiv_ev _ hΨ, MonoidalCategory.whiskerLeft_comp_assoc, precomp_ev,
    whisker_exchange_assoc, homOfEquiv, whiskerLeft_mk_ev]
  have : (evHom X G).restrict (relativeMappingSpaceOver.precomp i G) =
      (evHom F G).precomp i := Subtype.ext (precomp_ev i G)
  rw [this, h]
  rfl

end IsoOfEquiv

section Pushforward

variable {A B : SSet.{u}} (p : A ⟶ B)

/-- Maps `p_! Y × T → W` over `B` are maps `Y × T → p^* W` over `A`. -/
noncomputable def pushEquiv (Y : Over A) (W : Over B) (T : SSet.{u}) :
    OverHom ((Over.map p).obj Y) W T ≃ OverHom Y ((Over.pullback p).obj W) T where
  toFun g := ⟨pullback.lift g.1 (fst _ _ ≫ Y.hom) (by rw [g.2]; simp), pullback.lift_snd _ _ _⟩
  invFun g := ⟨g.1 ≫ pullback.fst _ _, by
    have := g.2
    simp only [Over.pullback_obj_hom] at this
    simp [pullback.condition, reassoc_of% this]⟩
  left_inv g := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv g := by
    refine Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _) ?_)
    have := g.2
    simp only [Over.pullback_obj_hom] at this
    exact (pullback.lift_snd _ _ _).trans this.symm

lemma pushEquiv_restrict (Y : Over A) (W : Over B) (T T' : SSet.{u}) (t : T' ⟶ T)
    (g : OverHom ((Over.map p).obj Y) W T) :
    pushEquiv p Y W T' (g.restrict t) = (pushEquiv p Y W T g).restrict t :=
  Subtype.ext (pullback.hom_ext
    (by
      dsimp [pushEquiv, OverHom.restrict]
      erw [pullback.lift_fst, Category.assoc, pullback.lift_fst])
    (by
      dsimp [pushEquiv, OverHom.restrict]
      erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      simp))

lemma pushEquiv_precomp {X Y : Over A} (f : X ⟶ Y) (W : Over B) (T : SSet.{u})
    (g : OverHom ((Over.map p).obj Y) W T) :
    pushEquiv p X W T (g.precomp ((Over.map p).map f)) = (pushEquiv p Y W T g).precomp f :=
  Subtype.ext (pullback.hom_ext
    (by
      dsimp [pushEquiv, OverHom.precomp]
      erw [pullback.lift_fst, Category.assoc, pullback.lift_fst])
    (by
      dsimp [pushEquiv, OverHom.precomp]
      erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      simp))

end Pushforward

section Fold

variable {B : SSet.{u}}

/-- The fold map `∇ : B ⊔ B → B`. -/
noncomputable def fold (B : SSet.{u}) : B ⨿ B ⟶ B := coprod.desc (𝟙 B) (𝟙 B)

@[reassoc (attr := simp)]
lemma inl_fold : coprod.inl ≫ fold B = 𝟙 B := coprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_fold : coprod.inr ≫ fold B = 𝟙 B := coprod.inr_desc _ _

/-- The first copy `Y → ∇^* Y`. -/
noncomputable def j₁ (Y : Over B) : Y.left ⟶ pullback Y.hom (fold B) :=
  pullback.lift (𝟙 _) (Y.hom ≫ coprod.inl) (by simp)

/-- The second copy `Y → ∇^* Y`. -/
noncomputable def j₂ (Y : Over B) : Y.left ⟶ pullback Y.hom (fold B) :=
  pullback.lift (𝟙 _) (Y.hom ≫ coprod.inr) (by simp)

@[reassoc (attr := simp)]
lemma j₁_fst (Y : Over B) : j₁ Y ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma j₁_snd (Y : Over B) : j₁ Y ≫ pullback.snd _ _ = Y.hom ≫ coprod.inl :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
lemma j₂_fst (Y : Over B) : j₂ Y ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma j₂_snd (Y : Over B) : j₂ Y ≫ pullback.snd _ _ = Y.hom ≫ coprod.inr :=
  pullback.lift_snd _ _ _

lemma isPullback_j₁ (Y : Over B) :
    IsPullback (j₁ Y) Y.hom (pullback.snd Y.hom (fold B)) coprod.inl := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := fold B) (v₁₃ := Y.hom) ?_
    (j₁_snd Y) (IsPullback.of_hasPullback _ _)
  simpa using IsPullback.of_id_fst (f := Y.hom)

lemma isPullback_j₂ (Y : Over B) :
    IsPullback (j₂ Y) Y.hom (pullback.snd Y.hom (fold B)) coprod.inr := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := fold B) (v₁₃ := Y.hom) ?_
    (j₂_snd Y) (IsPullback.of_hasPullback _ _)
  simpa using IsPullback.of_id_fst (f := Y.hom)

/-- `∇^* Y = Y ⊔ Y`. -/
noncomputable def isColimitJ (Y : Over B) : IsColimit (BinaryCofan.mk (j₁ Y) (j₂ Y)) :=
  Classical.choice <| ((BinaryCofan.isVanKampen_iff _).1
    (FinitaryExtensive.vanKampen _ (coprodIsCoprod B B)) (BinaryCofan.mk (j₁ Y) (j₂ Y))
      Y.hom Y.hom (pullback.snd _ _) (j₁_snd Y).symm (j₂_snd Y).symm).2
    ⟨isPullback_j₁ Y, isPullback_j₂ Y⟩

/-- `∇^* Y × T = Y × T ⊔ Y × T`. -/
noncomputable def isColimitJT (Y : Over B) (T : SSet.{u}) :
    IsColimit (BinaryCofan.mk (j₁ Y ▷ T) (j₂ Y ▷ T)) :=
  (isColimitMapCoconeBinaryCofanEquiv (tensorRight T) _ _)
    (isColimitOfPreserves (tensorRight T) (isColimitJ Y))

lemma hom_ext_JT {Y : Over B} {T Z : SSet.{u}} {a b : pullback Y.hom (fold B) ⊗ T ⟶ Z}
    (h₁ : (j₁ Y ▷ T) ≫ a = (j₁ Y ▷ T) ≫ b) (h₂ : (j₂ Y ▷ T) ≫ a = (j₂ Y ▷ T) ≫ b) : a = b :=
  BinaryCofan.IsColimit.hom_ext (isColimitJT Y T) h₁ h₂

/-- `∇_* W = W₁ ×_B W₂`, the fibre product of the restrictions of `W` to the copies. -/
noncomputable abbrev foldRight (W : Over (B ⨿ B)) : Over B :=
  Over.mk (pullback.fst (pullback.snd W.hom (coprod.inl : B ⟶ B ⨿ B))
    (pullback.snd W.hom (coprod.inr : B ⟶ B ⨿ B)) ≫ pullback.snd _ _)

/-- `∇_* W → W` on the first copy. -/
noncomputable def r₁ (W : Over (B ⨿ B)) : (foldRight W).left ⟶ W.left :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- `∇_* W → W` on the second copy. -/
noncomputable def r₂ (W : Over (B ⨿ B)) : (foldRight W).left ⟶ W.left :=
  pullback.snd _ _ ≫ pullback.fst _ _

lemma r₁_hom (W : Over (B ⨿ B)) : r₁ W ≫ W.hom = (foldRight W).hom ≫ coprod.inl := by
  simp only [r₁, foldRight, Over.mk_hom, Category.assoc]
  rw [pullback.condition (f := W.hom) (g := coprod.inl)]

lemma r₂_hom (W : Over (B ⨿ B)) : r₂ W ≫ W.hom = (foldRight W).hom ≫ coprod.inr := by
  simp only [r₂, foldRight, Over.mk_hom, Category.assoc]
  rw [pullback.condition (f := W.hom) (g := coprod.inr), ← Category.assoc, ← Category.assoc,
    ← pullback.condition]

/-- The map `Y × T → ∇_* W` of a pair of maps `Y × T → W` over the two copies. -/
noncomputable def foldLift {Y : Over B} {W : Over (B ⨿ B)} {T : SSet.{u}}
    (g₁ g₂ : Y.left ⊗ T ⟶ W.left) (h₁ : g₁ ≫ W.hom = fst _ _ ≫ Y.hom ≫ coprod.inl)
    (h₂ : g₂ ≫ W.hom = fst _ _ ≫ Y.hom ≫ coprod.inr) : Y.left ⊗ T ⟶ (foldRight W).left :=
  pullback.lift (pullback.lift g₁ (fst _ _ ≫ Y.hom) (by simp [h₁]))
    (pullback.lift g₂ (fst _ _ ≫ Y.hom) (by simp [h₂]))
    (by erw [pullback.lift_snd, pullback.lift_snd])

@[reassoc (attr := simp)]
lemma foldLift_r₁ {Y : Over B} {W : Over (B ⨿ B)} {T : SSet.{u}}
    (g₁ g₂ : Y.left ⊗ T ⟶ W.left) (h₁ h₂) : foldLift g₁ g₂ h₁ h₂ ≫ r₁ W = g₁ := by
  rw [foldLift, r₁, pullback.lift_fst_assoc]
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma foldLift_r₂ {Y : Over B} {W : Over (B ⨿ B)} {T : SSet.{u}}
    (g₁ g₂ : Y.left ⊗ T ⟶ W.left) (h₁ h₂) : foldLift g₁ g₂ h₁ h₂ ≫ r₂ W = g₂ := by
  rw [foldLift, r₂, pullback.lift_snd_assoc]
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma foldLift_hom {Y : Over B} {W : Over (B ⨿ B)} {T : SSet.{u}}
    (g₁ g₂ : Y.left ⊗ T ⟶ W.left) (h₁ h₂) :
    foldLift g₁ g₂ h₁ h₂ ≫ (foldRight W).hom = fst _ _ ≫ Y.hom := by
  simp only [foldLift, foldRight, Over.mk_hom]
  rw [pullback.lift_fst_assoc]
  exact pullback.lift_snd _ _ _

lemma foldRight_ext {Z : SSet.{u}} {W : Over (B ⨿ B)} {a b : Z ⟶ (foldRight W).left}
    (h₁ : a ≫ r₁ W = b ≫ r₁ W) (h₂ : a ≫ r₂ W = b ≫ r₂ W)
    (h : a ≫ (foldRight W).hom = b ≫ (foldRight W).hom) : a = b := by
  simp only [r₁, r₂, foldRight, Over.mk_hom] at h₁ h₂ h
  refine pullback.hom_ext (pullback.hom_ext (by simpa using h₁) (by simpa using h))
    (pullback.hom_ext (by simpa using h₂) ?_)
  simp only [Category.assoc, ← pullback.condition]
  simpa using h

/-- A map `∇^* Y × T → Z` from its two restrictions `Y × T → Z`. -/
noncomputable def foldDesc {Y : Over B} {T Z : SSet.{u}} (a b : Y.left ⊗ T ⟶ Z) :
    pullback Y.hom (fold B) ⊗ T ⟶ Z :=
  (isColimitJT Y T).desc (BinaryCofan.mk a b)

@[reassoc (attr := simp)]
lemma j₁_foldDesc {Y : Over B} {T Z : SSet.{u}} (a b : Y.left ⊗ T ⟶ Z) :
    (j₁ Y ▷ T) ≫ foldDesc a b = a :=
  (isColimitJT Y T).fac (BinaryCofan.mk a b) ⟨WalkingPair.left⟩

@[reassoc (attr := simp)]
lemma j₂_foldDesc {Y : Over B} {T Z : SSet.{u}} (a b : Y.left ⊗ T ⟶ Z) :
    (j₂ Y ▷ T) ≫ foldDesc a b = b :=
  (isColimitJT Y T).fac (BinaryCofan.mk a b) ⟨WalkingPair.right⟩

/-- `∇^* Y`, with the chosen pullback. -/
noncomputable abbrev foldPull (Y : Over B) : Over (B ⨿ B) := Over.mk (pullback.snd Y.hom (fold B))

lemma overHom_j₁ {Y : Over B} {W : Over (B ⨿ B)} {T : SSet.{u}}
    (g : OverHom (foldPull Y) W T) :
    ((j₁ Y ▷ T) ≫ g.1) ≫ W.hom = fst _ _ ≫ Y.hom ≫ coprod.inl := by
  rw [Category.assoc, g.2]
  erw [whiskerRight_fst_assoc, j₁_snd]

lemma overHom_j₂ {Y : Over B} {W : Over (B ⨿ B)} {T : SSet.{u}}
    (g : OverHom (foldPull Y) W T) :
    ((j₂ Y ▷ T) ≫ g.1) ≫ W.hom = fst _ _ ≫ Y.hom ≫ coprod.inr := by
  rw [Category.assoc, g.2]
  erw [whiskerRight_fst_assoc, j₂_snd]

/-- Maps `∇^* Y × T → W` over `B ⊔ B` are maps `Y × T → ∇_* W` over `B`. -/
noncomputable def foldEquiv (Y : Over B) (W : Over (B ⨿ B)) (T : SSet.{u}) :
    OverHom (foldPull Y) W T ≃ OverHom Y (foldRight W) T where
  toFun g := ⟨foldLift _ _ (overHom_j₁ g) (overHom_j₂ g), foldLift_hom _ _ _ _⟩
  invFun h := ⟨foldDesc (h.1 ≫ r₁ W) (h.1 ≫ r₂ W), by
    refine hom_ext_JT ?_ ?_
    · rw [j₁_foldDesc_assoc, Category.assoc, r₁_hom, ← Category.assoc, h.2]
      erw [whiskerRight_fst_assoc, j₁_snd]
      rw [Category.assoc]
    · rw [j₂_foldDesc_assoc, Category.assoc, r₂_hom, ← Category.assoc, h.2]
      erw [whiskerRight_fst_assoc, j₂_snd]
      rw [Category.assoc]⟩
  left_inv g := Subtype.ext (hom_ext_JT (by simp) (by simp))
  right_inv h := Subtype.ext (foldRight_ext (by simp) (by simp) (by rw [foldLift_hom, h.2]))

lemma foldEquiv_restrict (Y : Over B) (W : Over (B ⨿ B)) (T T' : SSet.{u}) (t : T' ⟶ T)
    (g : OverHom (foldPull Y) W T) :
    foldEquiv Y W T' (g.restrict t) = (foldEquiv Y W T g).restrict t := by
  refine Subtype.ext (foldRight_ext ?_ ?_ ?_)
  · simp only [foldEquiv, OverHom.restrict, Equiv.coe_fn_mk, foldLift_r₁, Category.assoc]
    rw [whisker_exchange_assoc]
    rfl
  · simp only [foldEquiv, OverHom.restrict, Equiv.coe_fn_mk, foldLift_r₂, Category.assoc]
    rw [whisker_exchange_assoc]
    rfl
  · simp only [foldEquiv, OverHom.restrict, Equiv.coe_fn_mk, foldLift_hom, Category.assoc]
    rw [whiskerLeft_fst_assoc]

/-- `∇^*` on morphisms, on the total spaces. -/
noncomputable def foldPullMapLeft {X Y : Over B} (f : X ⟶ Y) :
    pullback X.hom (fold B) ⟶ pullback Y.hom (fold B) :=
  pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _) (by simp [pullback.condition])

@[reassoc (attr := simp)]
lemma foldPullMapLeft_fst {X Y : Over B} (f : X ⟶ Y) :
    foldPullMapLeft f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma foldPullMapLeft_snd {X Y : Over B} (f : X ⟶ Y) :
    foldPullMapLeft f ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- `∇^*` on morphisms, with the chosen pullbacks. -/
noncomputable def foldPullMap {X Y : Over B} (f : X ⟶ Y) : foldPull X ⟶ foldPull Y :=
  Over.homMk (foldPullMapLeft f) (pullback.lift_snd _ _ _)

lemma foldPullMap_eq {X Y : Over B} (f : X ⟶ Y) :
    (Over.pullback (fold B)).map f = foldPullMap f := rfl

lemma j₁_foldPullMap {X Y : Over B} (f : X ⟶ Y) :
    j₁ X ≫ foldPullMapLeft f = f.left ≫ j₁ Y := by
  apply pullback.hom_ext
  · simp only [Category.assoc, foldPullMapLeft_fst, j₁_fst_assoc, j₁_fst, Category.comp_id]
  · simp only [Category.assoc, foldPullMapLeft_snd, j₁_snd, Over.w_assoc]

lemma j₂_foldPullMap {X Y : Over B} (f : X ⟶ Y) :
    j₂ X ≫ foldPullMapLeft f = f.left ≫ j₂ Y := by
  apply pullback.hom_ext
  · simp only [Category.assoc, foldPullMapLeft_fst, j₂_fst_assoc, j₂_fst, Category.comp_id]
  · simp only [Category.assoc, foldPullMapLeft_snd, j₂_snd, Over.w_assoc]

lemma foldEquiv_precomp {X Y : Over B} (f : X ⟶ Y) (W : Over (B ⨿ B)) (T : SSet.{u})
    (g : OverHom (foldPull Y) W T) :
    foldEquiv X W T (g.precomp (foldPullMap f)) = (foldEquiv Y W T g).precomp f := by
  refine Subtype.ext (foldRight_ext ?_ ?_ ?_)
  · simp only [foldEquiv, OverHom.precomp, Equiv.coe_fn_mk, foldLift_r₁, Category.assoc]
    rw [← comp_whiskerRight_assoc]
    erw [j₁_foldPullMap]
    rw [comp_whiskerRight_assoc]
  · simp only [foldEquiv, OverHom.precomp, Equiv.coe_fn_mk, foldLift_r₂, Category.assoc]
    rw [← comp_whiskerRight_assoc]
    erw [j₂_foldPullMap]
    rw [comp_whiskerRight_assoc]
  · simp only [foldEquiv, OverHom.precomp, Equiv.coe_fn_mk, foldLift_hom, Category.assoc]
    rw [whiskerRight_fst_assoc, Over.w]

end Fold

/-- Right fibrations are stable under base change. -/
lemma isRightFibration_of_isPullback {X S X' S' : SSet.{u}} {p : X ⟶ S} {fst' : X' ⟶ X}
    {snd' : X' ⟶ S'} {g : S' ⟶ S} (h : IsPullback fst' snd' p g) (hp : IsRightFibration p) :
    IsRightFibration snd' := fun n i hi ↦ by
  let T := MorphismProperty.ofHoms (fun _ : Unit ↦ Λ[n + 1, i].ι)
  have h' : T.rlp snd' := MorphismProperty.of_isPullback h (fun _ _ _ ⟨_⟩ ↦ hp n i hi)
  exact h' _ (.mk ())

/-- Right fibrations are stable under composition. -/
lemma isRightFibration_comp {X Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsRightFibration p) (hq : IsRightFibration q) : IsRightFibration (p ≫ q) :=
  fun n i hi ↦ have := hp n i hi; have := hq n i hi; inferInstance

lemma isRightFibration_foldRight {B : SSet.{u}} {W : Over (B ⨿ B)}
    (hW : IsRightFibration W.hom) : IsRightFibration (foldRight W).hom :=
  isRightFibration_comp
    (isRightFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
      (isRightFibration_of_isPullback (IsPullback.of_hasPullback _ _) hW))
    (isRightFibration_of_isPullback (IsPullback.of_hasPullback _ _) hW)

/-- `isWeakEquivalence_of_iso` with the isomorphisms the other way round. -/
theorem isWeakEquivalence_of_iso' {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (eX : X' ≅ X) (eY : Y' ≅ Y) (w : g ≫ eY.hom = eX.hom ≫ f) (hf : IsWeakEquivalence f) :
    IsWeakEquivalence g :=
  isWeakEquivalence_of_iso eX.symm eY.symm (by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, ← w, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]) hf

/-- Left fibrations are stable under base change. -/
lemma isLeftFibration_of_isPullback {X S X' S' : SSet.{u}} {p : X ⟶ S} {fst' : X' ⟶ X}
    {snd' : X' ⟶ S'} {g : S' ⟶ S} (h : IsPullback fst' snd' p g) (hp : IsLeftFibration p) :
    IsLeftFibration snd' := fun n i hi ↦ by
  let T := MorphismProperty.ofHoms (fun _ : Unit ↦ Λ[n + 1, i].ι)
  have h' : T.rlp snd' := MorphismProperty.of_isPullback h (fun _ _ _ ⟨_⟩ ↦ hp n i hi)
  exact h' _ (.mk ())

/-- `p_!` sends weak equivalences over `A` to weak equivalences over `B`, for any test class `P`
stable under base change. -/
theorem weakEquivalencesOver_map_of_isPullback {P : MorphismProperty SSet.{u}}
    (hP : ∀ ⦃X S X' S' : SSet.{u}⦄ ⦃q : X ⟶ S⦄ ⦃fst' : X' ⟶ X⦄ ⦃snd' : X' ⟶ S'⦄ ⦃g : S' ⟶ S⦄,
      IsPullback fst' snd' q g → P q → P snd')
    {A B : SSet.{u}} (p : A ⟶ B) {X Y : Over A} (f : X ⟶ Y)
    (hf : weakEquivalencesOver P A f) : weakEquivalencesOver P B ((Over.map p).map f) :=
  fun W hW ↦
  isWeakEquivalence_of_iso' (isoOfEquiv (pushEquiv p Y W) (pushEquiv_restrict p Y W))
    (isoOfEquiv (pushEquiv p X W) (pushEquiv_restrict p X W))
    (precomp_homOfEquiv (pushEquiv p Y W) ((Over.map p).map f) f (pushEquiv p X W)
      (pushEquiv_restrict p X W) (pushEquiv_precomp p f W))
    (hf _ (hP (IsPullback.of_hasPullback W.hom p) hW))

/-- `p_!` sends contravariant weak equivalences to contravariant weak equivalences. -/
theorem weakEquivalencesOver_map {A B : SSet.{u}} (p : A ⟶ B) {X Y : Over A} (f : X ⟶ Y)
    (hf : weakEquivalencesOver rightFibrations A f) :
    weakEquivalencesOver rightFibrations B ((Over.map p).map f) :=
  weakEquivalencesOver_map_of_isPullback (fun _ _ _ _ _ _ _ _ h hq ↦
    isRightFibration_of_isPullback h hq) p f hf

/-- `∇^*` sends contravariant weak equivalences to contravariant weak equivalences. -/
theorem weakEquivalencesOver_fold {B : SSet.{u}} {X Y : Over B} (f : X ⟶ Y)
    (hf : weakEquivalencesOver rightFibrations B f) :
    weakEquivalencesOver rightFibrations (B ⨿ B) ((Over.pullback (fold B)).map f) := fun W hW ↦
  isWeakEquivalence_of_iso' (isoOfEquiv (foldEquiv Y W) (foldEquiv_restrict Y W))
    (isoOfEquiv (foldEquiv X W) (foldEquiv_restrict X W))
    (precomp_homOfEquiv (foldEquiv Y W) (foldPullMap f) f (foldEquiv X W)
      (foldEquiv_restrict X W) (foldEquiv_precomp f W))
    (hf _ (isRightFibration_foldRight hW))

/-- Left fibrations are stable under composition. -/
lemma isLeftFibration_comp {X Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsLeftFibration p) (hq : IsLeftFibration q) : IsLeftFibration (p ≫ q) :=
  fun n i hi ↦ have := hp n i hi; have := hq n i hi; inferInstance

lemma isLeftFibration_foldRight {B : SSet.{u}} {W : Over (B ⨿ B)}
    (hW : IsLeftFibration W.hom) : IsLeftFibration (foldRight W).hom :=
  isLeftFibration_comp
    (isLeftFibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
      (isLeftFibration_of_isPullback (IsPullback.of_hasPullback _ _) hW))
    (isLeftFibration_of_isPullback (IsPullback.of_hasPullback _ _) hW)

/-- `∇^*` sends covariant weak equivalences to covariant weak equivalences. -/
theorem weakEquivalencesOver_fold_left {B : SSet.{u}} {X Y : Over B} (f : X ⟶ Y)
    (hf : weakEquivalencesOver leftFibrationClass B f) :
    weakEquivalencesOver leftFibrationClass (B ⨿ B) ((Over.pullback (fold B)).map f) :=
  fun W hW ↦
  isWeakEquivalence_of_iso' (isoOfEquiv (foldEquiv Y W) (foldEquiv_restrict Y W))
    (isoOfEquiv (foldEquiv X W) (foldEquiv_restrict X W))
    (precomp_homOfEquiv (foldEquiv Y W) (foldPullMap f) f (foldEquiv X W)
      (foldEquiv_restrict X W) (foldEquiv_precomp f W))
    (hf _ (isLeftFibration_foldRight hW))

end ProperSmoothSanity

namespace HoOver

/-- If `p_!` preserves weak equivalences over the bases, `Lp_!` is induced by `p_!`: the counit
`Q ⋙ Lp_! ⟶ p_! ⋙ Q` is an isomorphism. Fails if `Lp_!` is not the left derived functor of `p_!`
between these localizations.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem lowerShriek_iso_of_inverts (P : MorphismProperty SSet.{u}) {A B : SSet.{u}} (p : A ⟶ B)
    [(Over.map p ⋙ (weakEquivalencesOver P B).Q).HasLeftDerivedFunctor (weakEquivalencesOver P A)]
    (hF : (weakEquivalencesOver P A).IsInvertedBy (Over.map p ⋙ (weakEquivalencesOver P B).Q)) :
    Nonempty ((weakEquivalencesOver P A).Q ⋙ lowerShriek P p ≅
      Over.map p ⋙ (weakEquivalencesOver P B).Q) :=
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (lowerShriek P p)
    (Functor.totalLeftDerivedCounit _ _ _) hF
  ⟨asIso (Functor.totalLeftDerivedCounit _ _ _)⟩

/-- If `p^*` preserves weak equivalences over the bases, `Rp^*` is induced by `p^*`: the unit
`p^* ⋙ Q ⟶ Q ⋙ Rp^*` is an isomorphism. Fails if `Rp^*` is not the right derived functor of `p^*`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem upperStar_iso_of_inverts (P : MorphismProperty SSet.{u}) {A B : SSet.{u}} (p : A ⟶ B)
    [(Over.pullback p ⋙ (weakEquivalencesOver P A).Q).HasRightDerivedFunctor
      (weakEquivalencesOver P B)]
    (hF : (weakEquivalencesOver P B).IsInvertedBy
      (Over.pullback p ⋙ (weakEquivalencesOver P A).Q)) :
    Nonempty (Over.pullback p ⋙ (weakEquivalencesOver P A).Q ≅
      (weakEquivalencesOver P B).Q ⋙ upperStar P p) :=
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts (upperStar P p)
    (Functor.totalRightDerivedUnit _ _ _) hF
  ⟨asIso (Functor.totalRightDerivedUnit _ _ _)⟩

/-- If `p^*` preserves weak equivalences over the bases, `Lp^*` is induced by `p^*`: the counit
`Q ⋙ Lp^* ⟶ p^* ⋙ Q` is an isomorphism. Fails if `Lp^*` is not the left derived functor of `p^*`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem upperStarL_iso_of_inverts (P : MorphismProperty SSet.{u}) {A B : SSet.{u}} (p : A ⟶ B)
    [(Over.pullback p ⋙ (weakEquivalencesOver P A).Q).HasLeftDerivedFunctor
      (weakEquivalencesOver P B)]
    (hF : (weakEquivalencesOver P B).IsInvertedBy
      (Over.pullback p ⋙ (weakEquivalencesOver P A).Q)) :
    Nonempty ((weakEquivalencesOver P B).Q ⋙ upperStarL P p ≅
      Over.pullback p ⋙ (weakEquivalencesOver P A).Q) :=
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (upperStarL P p)
    (Functor.totalLeftDerivedCounit _ _ _) hF
  ⟨asIso (Functor.totalLeftDerivedCounit _ _ _)⟩

/-- If `p_*` preserves weak equivalences over the bases, `Rp_*` is induced by `p_*`: the unit
`p_* ⋙ Q ⟶ Q ⋙ Rp_*` is an isomorphism. Fails if `Rp_*` is not the right derived functor of the
dependent product `p_* = pushforward p`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem lowerStar_iso_of_inverts (P : MorphismProperty SSet.{u}) {A B : SSet.{u}} (p : A ⟶ B)
    [(pushforward p ⋙ (weakEquivalencesOver P B).Q).HasRightDerivedFunctor
      (weakEquivalencesOver P A)]
    (hF : (weakEquivalencesOver P A).IsInvertedBy
      (pushforward p ⋙ (weakEquivalencesOver P B).Q)) :
    Nonempty (pushforward p ⋙ (weakEquivalencesOver P B).Q ≅
      (weakEquivalencesOver P A).Q ⋙ lowerStar P p) :=
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts (lowerStar P p)
    (Functor.totalRightDerivedUnit _ _ _) hF
  ⟨asIso (Functor.totalRightDerivedUnit _ _ _)⟩

/-- An endofunctor of `sSet/A` isomorphic to the identity inverts the weak equivalences over `A`
after localization.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem isInvertedBy_of_iso_id (P : MorphismProperty SSet.{u}) {A : SSet.{u}}
    {F : Over A ⥤ Over A} (e : F ≅ 𝟭 _) :
    (weakEquivalencesOver P A).IsInvertedBy (F ⋙ (weakEquivalencesOver P A).Q) :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _
    (Functor.isoWhiskerRight e _ ≪≫ Functor.leftUnitor _)).2
      (Localization.inverts _ (weakEquivalencesOver P A))

section UpperStarAdjId

variable (P : MorphismProperty SSet.{u}) (A : SSet.{u})

/-- `(𝟙 A)_* ≅ 𝟭`: the dependent product along `𝟙 A` is right adjoint to `(𝟙 A)^* ≅ 𝟭`.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
theorem nonempty_pushforward_id_iso :
    Nonempty (pushforward (𝟙 A) ≅ 𝟭 _) :=
  ⟨(pullbackPushforwardAdj (𝟙 A)).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft Over.pullbackId.symm)⟩

/-- `L(𝟙 A)^*` exists.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance hasLeftDerivedFunctor_pullback_id :
    (Over.pullback (𝟙 A) ⋙ (weakEquivalencesOver P A).Q).HasLeftDerivedFunctor
      (weakEquivalencesOver P A) :=
  have := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _
    (isInvertedBy_of_iso_id P (Over.pullbackId (X := A)))
  Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor
    (F := Over.pullback (𝟙 A) ⋙ (weakEquivalencesOver P A).Q) (W := weakEquivalencesOver P A)

/-- `R(𝟙 A)_*` exists.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance hasRightDerivedFunctor_pushforward_id :
    (pushforward (𝟙 A) ⋙ (weakEquivalencesOver P A).Q).HasRightDerivedFunctor
      (weakEquivalencesOver P A) :=
  have := Functor.hasPointwiseRightDerivedFunctor_of_inverts _
    (isInvertedBy_of_iso_id P (nonempty_pushforward_id_iso A).some)
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor
    (F := pushforward (𝟙 A) ⋙ (weakEquivalencesOver P A).Q)
    (W := weakEquivalencesOver P A)

/-- `L(𝟙 A)^* ⋙ R(𝟙 A)_*` is absolutely left derived.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance isLeftDerivedFunctor_upperStarL_lowerStar_id :
    (upperStarL P (𝟙 A) ⋙ lowerStar P (𝟙 A)).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight
        ((Over.pullback (𝟙 A) ⋙ (weakEquivalencesOver P A).Q).totalLeftDerivedCounit
          (weakEquivalencesOver P A).Q (weakEquivalencesOver P A)) (lowerStar P (𝟙 A)))
      (weakEquivalencesOver P A) := by
  have h₁ := isInvertedBy_of_iso_id P (Over.pullbackId (X := A))
  have h₂ := isInvertedBy_of_iso_id P (nonempty_pushforward_id_iso A).some
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (upperStarL P (𝟙 A))
    (Functor.totalLeftDerivedCounit _ _ _) h₁
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts (lowerStar P (𝟙 A))
    (Functor.totalRightDerivedUnit _ _ _) h₂
  refine (Functor.isLeftDerivedFunctor_iff_of_inverts _ _ ?_).2 inferInstance
  exact fun _ _ f hf ↦ have := h₁ f hf; Functor.map_isIso (lowerStar P (𝟙 A)) _

/-- `R(𝟙 A)_* ⋙ L(𝟙 A)^*` is absolutely right derived.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance isRightDerivedFunctor_lowerStar_upperStarL_id :
    (lowerStar P (𝟙 A) ⋙ upperStarL P (𝟙 A)).IsRightDerivedFunctor (Functor.whiskerRight
      ((pushforward (𝟙 A) ⋙ (weakEquivalencesOver P A).Q).totalRightDerivedUnit
        (weakEquivalencesOver P A).Q (weakEquivalencesOver P A)) (upperStarL P (𝟙 A)) ≫
          (Functor.associator _ _ _).hom) (weakEquivalencesOver P A) := by
  have h₁ := isInvertedBy_of_iso_id P (Over.pullbackId (X := A))
  have h₂ := isInvertedBy_of_iso_id P (nonempty_pushforward_id_iso A).some
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (upperStarL P (𝟙 A))
    (Functor.totalLeftDerivedCounit _ _ _) h₁
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts (lowerStar P (𝟙 A))
    (Functor.totalRightDerivedUnit _ _ _) h₂
  refine (Functor.isRightDerivedFunctor_iff_of_inverts _ _ ?_).2 inferInstance
  exact fun _ _ f hf ↦ have := h₂ f hf; Functor.map_isIso (upperStarL P (𝟙 A)) _

/-- A functor `F` of `Ho(sSet/A)` with `Q ⋙ F ≅ Q` is an equivalence.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem isEquivalence_of_comp_Q_iso {F : HoOver P A ⥤ HoOver P A}
    (e : (weakEquivalencesOver P A).Q ⋙ F ≅ (weakEquivalencesOver P A).Q) : F.IsEquivalence :=
  haveI : Localization.Lifting (weakEquivalencesOver P A).Q (weakEquivalencesOver P A)
    (weakEquivalencesOver P A).Q F := ⟨e⟩
  Functor.isEquivalence_of_iso (Localization.liftNatIso (weakEquivalencesOver P A).Q
    (weakEquivalencesOver P A) (weakEquivalencesOver P A).Q (weakEquivalencesOver P A).Q (𝟭 _) F
      (Iso.refl _))

/-- The derived adjunction `Lp^* ⊣ Rp_*` at `p = 𝟙 A`, where every hypothesis of `upperStarAdj`
is discharged: its unit and counit are isomorphisms (both functors are induced by `𝟭`). Fails if
`upperStarAdj` is not the derived adjunction of `p^* ⊣ p_*`, or its hypotheses cannot be met.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem upperStarAdj_id_isIso :
    IsIso (upperStarAdj P (𝟙 A)).unit ∧ IsIso (upperStarAdj P (𝟙 A)).counit := by
  have h₁ := isInvertedBy_of_iso_id P (Over.pullbackId (X := A))
  have h₂ := isInvertedBy_of_iso_id P (nonempty_pushforward_id_iso A).some
  obtain ⟨e₁⟩ := upperStarL_iso_of_inverts P (𝟙 A) h₁
  obtain ⟨e₂⟩ := lowerStar_iso_of_inverts P (𝟙 A) h₂
  have := isEquivalence_of_comp_Q_iso P A
    (e₁ ≪≫ Functor.isoWhiskerRight Over.pullbackId _ ≪≫ Functor.leftUnitor _)
  have := isEquivalence_of_comp_Q_iso P A (e₂.symm ≪≫
    Functor.isoWhiskerRight (nonempty_pushforward_id_iso A).some _ ≪≫
      Functor.leftUnitor _)
  exact ⟨inferInstance, inferInstance⟩

end UpperStarAdjId

/-- Degenerate case: for the class with no fibrant objects every map over a base is a weak
equivalence, `p_!` and `p^*` preserve them, and the derived adjunction `Lp_! ⊣ Rp^*` exists for
EVERY `p`. Fails if its existence is made to depend on `p` (e.g. on `p` being proper).
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hasDerivedPushPull_empty {A B : SSet.{u}} (p : A ⟶ B) :
    HasDerivedPushPull (fun _ _ _ ↦ False) p := by
  have inv : ∀ (C D : SSet.{u}) (F : Over C ⥤ Over D),
      (weakEquivalencesOver (fun _ _ _ ↦ False) C).IsInvertedBy
        (F ⋙ (weakEquivalencesOver (fun _ _ _ ↦ False) D).Q) := fun _ D F _ _ f _ ↦
    Localization.inverts (weakEquivalencesOver (fun _ _ _ ↦ False) D).Q (weakEquivalencesOver _ D) _
      (weakEquivalencesOver_empty (F.map f))
  have := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _ (inv A B (Over.map p))
  have := Functor.hasPointwiseRightDerivedFunctor_of_inverts _ (inv B A (Over.pullback p))
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (lowerShriek _ p)
    (Functor.totalLeftDerivedCounit _ _ _) (inv A B (Over.map p))
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts (upperStar _ p)
    (Functor.totalRightDerivedUnit _ _ _) (inv B A (Over.pullback p))
  refine ⟨(Functor.isLeftDerivedFunctor_iff_of_inverts _ _ ?_).2 inferInstance,
    (Functor.isRightDerivedFunctor_iff_of_inverts _ _ ?_).2 inferInstance⟩
  · exact fun _ _ f hf ↦ have := inv A B (Over.map p) f hf; Functor.map_isIso (upperStar _ p) _
  · exact fun _ _ f hf ↦ have := inv B A (Over.pullback p) f hf;
      Functor.map_isIso (lowerShriek _ p) _

/-- The degenerate instance at `p = 𝟙 Δ⁰` (empty test class): not a model.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hasDerivedPushPull_empty_point :
    HasDerivedPushPull (fun _ _ _ ↦ False : MorphismProperty SSet.{0}) (𝟙 Δ[0]) :=
  hasDerivedPushPull_empty _

/-- If `p_!` and `p^*` preserve the weak equivalences over the bases, the derived adjunction
`Lp_! ⊣ Rp^*` exists: the total derived functors exist (pointwise) and are induced by `p_!`, `p^*`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hasDerivedPushPull_of_inverts (P : MorphismProperty SSet.{u}) {A B : SSet.{u}}
    (p : A ⟶ B)
    (h₁ : (weakEquivalencesOver P A).IsInvertedBy (Over.map p ⋙ (weakEquivalencesOver P B).Q))
    (h₂ : (weakEquivalencesOver P B).IsInvertedBy
      (Over.pullback p ⋙ (weakEquivalencesOver P A).Q)) :
    HasDerivedPushPull P p := by
  have := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _ h₁
  have := Functor.hasPointwiseRightDerivedFunctor_of_inverts _ h₂
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (lowerShriek P p)
    (Functor.totalLeftDerivedCounit _ _ _) h₁
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts (upperStar P p)
    (Functor.totalRightDerivedUnit _ _ _) h₂
  refine ⟨(Functor.isLeftDerivedFunctor_iff_of_inverts _ _ ?_).2 inferInstance,
    (Functor.isRightDerivedFunctor_iff_of_inverts _ _ ?_).2 inferInstance⟩
  · exact fun _ _ f hf ↦ have := h₁ f hf; Functor.map_isIso (upperStar P p) _
  · exact fun _ _ f hf ↦ have := h₂ f hf; Functor.map_isIso (lowerShriek P p) _

/-- The derived adjunction along an identity `𝟙 A` exists for every class `P`: `(𝟙 A)_! ≅ 𝟭` and
`(𝟙 A)^* ≅ 𝟭` both invert the weak equivalences over `A`.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hasDerivedPushPull_id (P : MorphismProperty SSet.{u}) (A : SSet.{u}) :
    HasDerivedPushPull P (𝟙 A) := by
  let Q := (weakEquivalencesOver P A).Q
  refine hasDerivedPushPull_of_inverts P (𝟙 A) ?_ ?_
  · exact (MorphismProperty.IsInvertedBy.iff_of_iso _
      (Functor.isoWhiskerRight (Over.mapId A) Q ≪≫ Functor.leftUnitor Q)).2
        (Localization.inverts Q (weakEquivalencesOver P A))
  · exact (MorphismProperty.IsInvertedBy.iff_of_iso _
      (Functor.isoWhiskerRight Over.pullbackId Q ≪≫ Functor.leftUnitor Q)).2
        (Localization.inverts Q (weakEquivalencesOver P A))

/-- Degenerate instance: `RFib(Δ¹)` (test objects: the right fibrations over `Δ¹`) with the
identity structure map `p = 𝟙 Δ¹`; the derived adjunction `Lp_! ⊣ Rp^*` exists, both functors
induced by the identity of `sSet/Δ¹`. An identity `p` is degenerate: this is not a model.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 2.1.4.10, Remark 2.1.4.12 and
§4.1.2 before Proposition 4.1.2.7.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hasDerivedPushPull_rfib_id_one :
    HasDerivedPushPull (rightFibrations : MorphismProperty SSet.{0}) (𝟙 Δ[1]) :=
  hasDerivedPushPull_id _ _
/-- The derived adjunction `L∇_! ⊣ R∇^*` along the fold map `∇ : B ⊔ B → B`, test objects the
right fibrations: `∇_!` and `∇^*` both preserve contravariant weak equivalences.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 2.1.4.10, Remark 2.1.4.12 and
§4.1.2 before Proposition 4.1.2.7; Nguyen, Covariant & Contravariant Homotopy Theories,
arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hasDerivedPushPull_rightFibrations_fold (B : SSet.{u}) :
    HasDerivedPushPull rightFibrations (ProperSmoothSanity.fold B) :=
  hasDerivedPushPull_of_inverts rightFibrations (ProperSmoothSanity.fold B)
    (fun _ _ f hf ↦ Localization.inverts (weakEquivalencesOver rightFibrations B).Q
      (weakEquivalencesOver rightFibrations B) _
      (ProperSmoothSanity.weakEquivalencesOver_map (ProperSmoothSanity.fold B) f hf))
    (fun _ _ f hf ↦ Localization.inverts (weakEquivalencesOver rightFibrations (B ⨿ B)).Q
      (weakEquivalencesOver rightFibrations (B ⨿ B)) _
      (ProperSmoothSanity.weakEquivalencesOver_fold f hf))

/-- `RFib(Δ¹ ⊔ Δ¹) ⇄ RFib(Δ¹)`: the derived adjunction `Lp_! ⊣ Rp^*` of Cisinski 4.4.8 for the
contravariant model structures (test objects the right fibrations) along the fold map
`p = (1, 1) : Δ¹ ⊔ Δ¹ → Δ¹`, which is neither an identity nor an isomorphism. `Lp_!` sends
`(Y₁, Y₂)` to `Y₁ ⊔ Y₂` and `Rp^*` sends `Y` to `(Y, Y)`; both are induced by `p_!`, `p^*`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Proposition 2.1.4.10, Remark 2.1.4.12 and
§4.1.2 before Proposition 4.1.2.7.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem hasDerivedPushPull_rfib_fold :
    HasDerivedPushPull (rightFibrations : MorphismProperty SSet.{0})
      (coprod.desc (𝟙 Δ[1]) (𝟙 Δ[1])) :=
  hasDerivedPushPull_rightFibrations_fold _

/-- Every morphism of `Ho(sSet/A)` is an isomorphism as soon as the localization functor sends
every morphism of `sSet/A` to an isomorphism.
Catalogue: ht-con-base-change-map-3. -/
theorem isIso_of_forall_isIso_Q_map {P : MorphismProperty SSet.{u}} {A : SSet.{u}}
    (h : ∀ ⦃X Y : Over A⦄ (f : X ⟶ Y), IsIso ((weakEquivalencesOver P A).Q.map f))
    {X Y : HoOver P A} (f : X ⟶ Y) : IsIso f := by
  have := Localization.morphismProperty_eq_top (weakEquivalencesOver P A).Q
    (weakEquivalencesOver P A) (MorphismProperty.isomorphisms _) (fun _ _ f ↦ h f)
    (fun _ _ _ _ ↦ inferInstanceAs (IsIso (Iso.inv _)))
  have hf : MorphismProperty.isomorphisms _ f := by rw [this]; trivial
  exact hf

/-- With no fibrant test objects every morphism of `Ho(sSet/A)` is an isomorphism.
Catalogue: ht-con-base-change-map-3. -/
theorem isIso_of_empty {A : SSet.{u}} {X Y : HoOver ⊥ A} (f : X ⟶ Y) :
    IsIso f :=
  isIso_of_forall_isIso_Q_map (fun _ _ _ ↦ Localization.inverts _ (weakEquivalencesOver ⊥ A) _
    (fun _ h ↦ h.elim)) f

section UpperStarAdjEmpty

variable {A B : SSet.{u}} (p : A ⟶ B)

/-- With no fibrant test objects `Lp^*` exists along every map.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance hasLeftDerivedFunctor_pullback_empty :
    (Over.pullback p ⋙ (weakEquivalencesOver ⊥ A).Q).HasLeftDerivedFunctor
      (weakEquivalencesOver ⊥ B) :=
  have := Functor.hasPointwiseLeftDerivedFunctor_of_inverts
    (Over.pullback p ⋙ (weakEquivalencesOver ⊥ A).Q) (W := weakEquivalencesOver ⊥ B)
      (fun _ _ _ _ ↦ isIso_of_empty _)
  Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor
    (F := Over.pullback p ⋙ (weakEquivalencesOver ⊥ A).Q) (W := weakEquivalencesOver ⊥ B)

/-- With no fibrant test objects `Rp_*` exists along every map.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance hasRightDerivedFunctor_pushforward_empty :
    (pushforward p ⋙ (weakEquivalencesOver ⊥ B).Q).HasRightDerivedFunctor
      (weakEquivalencesOver ⊥ A) :=
  have := Functor.hasPointwiseRightDerivedFunctor_of_inverts
    (pushforward p ⋙ (weakEquivalencesOver ⊥ B).Q) (W := weakEquivalencesOver ⊥ A)
      (fun _ _ _ _ ↦ isIso_of_empty _)
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor
    (F := pushforward p ⋙ (weakEquivalencesOver ⊥ B).Q) (W := weakEquivalencesOver ⊥ A)

/-- With no fibrant test objects `Lp^* ⋙ Rp_*` is absolutely left derived.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance isLeftDerivedFunctor_upperStarL_lowerStar_empty :
    (upperStarL ⊥ p ⋙ lowerStar ⊥ p).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight
        ((Over.pullback p ⋙ (weakEquivalencesOver ⊥ A).Q).totalLeftDerivedCounit
          (weakEquivalencesOver ⊥ B).Q (weakEquivalencesOver ⊥ B)) (lowerStar ⊥ p))
      (weakEquivalencesOver ⊥ B) := by
  refine (Functor.isLeftDerivedFunctor_iff_of_inverts _ _
    (fun _ _ _ _ ↦ isIso_of_empty _)).2 ?_
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun _ ↦ isIso_of_empty _

/-- With no fibrant test objects `Rp_* ⋙ Lp^*` is absolutely right derived.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
instance isRightDerivedFunctor_lowerStar_upperStarL_empty :
    (lowerStar ⊥ p ⋙ upperStarL ⊥ p).IsRightDerivedFunctor (Functor.whiskerRight
      ((pushforward p ⋙ (weakEquivalencesOver ⊥ B).Q).totalRightDerivedUnit
        (weakEquivalencesOver ⊥ A).Q (weakEquivalencesOver ⊥ A)) (upperStarL ⊥ p) ≫
          (Functor.associator _ _ _).hom) (weakEquivalencesOver ⊥ A) := by
  refine (Functor.isRightDerivedFunctor_iff_of_inverts _ _
    (fun _ _ _ _ ↦ isIso_of_empty _)).2 ?_
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun _ ↦ isIso_of_empty _

/-- Degenerate test class, EVERY `p` (not only identities): with no fibrant test objects every
hypothesis of `upperStarAdj` is discharged along any `p : A → B`, and the derived adjunction
`Lp^* ⊣ Rp_*` of `p^* ⊣ p_*` has invertible unit and counit. Fails if `upperStarAdj` needs a
hypothesis on `p` (e.g. that `p^*` is a left adjoint) which is not met.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem upperStarAdj_isIso_of_empty :
    IsIso (upperStarAdj ⊥ p).unit ∧ IsIso (upperStarAdj ⊥ p).counit := by
  refine ⟨?_, ?_⟩ <;> rw [NatTrans.isIso_iff_isIso_app] <;> exact fun _ ↦ isIso_of_empty _

end UpperStarAdjEmpty

/-- `upperStarAdj` at the fold map `p = (1, 1) : Δ¹ ⊔ Δ¹ → Δ¹` (neither an identity nor an
isomorphism), empty test class: its unit and counit are isomorphisms.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
theorem upperStarAdj_fold_isIso_of_empty :
    IsIso (upperStarAdj (⊥ : MorphismProperty SSet.{0}) (coprod.desc (𝟙 Δ[1]) (𝟙 Δ[1]))).unit ∧
      IsIso (upperStarAdj (⊥ : MorphismProperty SSet.{0})
        (coprod.desc (𝟙 Δ[1]) (𝟙 Δ[1]))).counit :=
  upperStarAdj_isIso_of_empty _

/-- Over a base with no vertices, every morphism of `Ho(sSet/A)` is an isomorphism (`sSet/A` is
equivalent to the terminal category).
Catalogue: ht-con-base-change-map-3. -/
theorem isIso_of_isEmpty {P : MorphismProperty SSet.{u}} {A : SSet.{u}} (hA : IsEmpty (A _⦋0⦌))
    {X Y : HoOver P A} (f : X ⟶ Y) : IsIso f := by
  refine isIso_of_forall_isIso_Q_map (fun X Y g ↦ ?_) f
  have hX : IsEmpty (X.left _⦋0⦌) := ⟨fun x ↦ hA.false (X.hom.app _ x)⟩
  have hY : IsEmpty (Y.left _⦋0⦌) := ⟨fun x ↦ hA.false (Y.hom.app _ x)⟩
  obtain ⟨k⟩ := nonempty_hom_of_isEmpty (Y := X.left) hY
  have : IsIso g.left := ⟨k, hom_ext_of_isEmpty_vertices hX _ _, hom_ext_of_isEmpty_vertices hY _ _⟩
  have : IsIso ((Over.forget A).map g) := ‹IsIso g.left›
  have : IsIso g := isIso_of_reflects_iso g (Over.forget A)
  infer_instance

/-- With no fibrant test objects the derived adjunction exists along every map.
Catalogue: ht-con-base-change-map-3. -/
instance hasDerivedPushPull_empty_inst {A B : SSet.{u}} (p : A ⟶ B) :
    HasDerivedPushPull ⊥ p :=
  hasDerivedPushPull_empty p

/-- With no fibrant test objects `Lf_! ⋙ Lg_!` is a left derived functor of `f_! ⋙ g_!`.
Catalogue: ht-con-base-change-map-3. -/
instance isLeftDerivedFunctor_compCounit_empty {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (lowerShriek ⊥ f ⋙ lowerShriek ⊥ g).IsLeftDerivedFunctor
      (compCounit f g) (weakEquivalencesOver ⊥ X) := by
  refine (Functor.isLeftDerivedFunctor_iff_of_inverts _ _
    (fun _ _ _ _ ↦ isIso_of_empty _)).2 ?_
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun _ ↦ isIso_of_empty _

section

variable (P : MorphismProperty SSet.{u}) {A' A B' B : SSet.{u}} {u : A' ⟶ A} {p : A ⟶ B}
  {q : A' ⟶ B'} {v : B' ⟶ B} (sq : u ≫ p = q ≫ v)

/-- Degenerate case (empty test class, every derived functor induced): for EVERY commutative
square, with every hypothesis discharged, `Lq_! Ru^* → Rv^* Lp_!` is an isomorphism. Fails if the
map is only defined for proper `p`, or needs hypotheses the empty class does not meet.
Catalogue: ht-con-base-change-map-3. -/
theorem baseChange_isIso_of_empty : IsIso (baseChange (P := ⊥) sq) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun _ ↦ isIso_of_empty _

/-- Degenerate case (empty test class): for every commutative square, with every hypothesis
discharged, `Lu_! Rq^* → Rp^* Lv_!` is an isomorphism. Fails if the map is only defined for proper
`p`, or needs hypotheses the empty class does not meet.
Catalogue: ht-con-base-change-map-4. -/
theorem baseChange'_isIso_of_empty : IsIso (baseChange' (P := ⊥) sq) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun _ ↦ isIso_of_empty _

variable [HasDerivedPushPull P u] [HasDerivedPushPull P p] [HasDerivedPushPull P q]
  [HasDerivedPushPull P v]

set_option hygiene false in
local notation "𝒲" => weakEquivalencesOver P

/-- Degenerate case (empty base): if `B'` has no vertices, `Lq_! Ru^* → Rv^* Lp_!` is an
isomorphism. Fails if the map does not land in `Ho(sSet/B')`.
Catalogue: ht-con-base-change-map-3. -/
theorem baseChange_isIso_of_isEmpty (hB' : IsEmpty (B' _⦋0⦌))
    [(lowerShriek P u ⋙ lowerShriek P p).IsLeftDerivedFunctor (compCounit u p) (𝒲 A')] :
    IsIso (baseChange (P := P) sq) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun _ ↦ isIso_of_isEmpty hB' _

/-- Degenerate case (empty base): if `A` has no vertices, `Lu_! Rq^* → Rp^* Lv_!` is an
isomorphism. Fails if the map does not land in `Ho(sSet/A)`.
Catalogue: ht-con-base-change-map-4. -/
theorem baseChange'_isIso_of_isEmpty (hA : IsEmpty (A _⦋0⦌))
    [(lowerShriek P q ⋙ lowerShriek P v).IsLeftDerivedFunctor (compCounit q v) (𝒲 A')] :
    IsIso (baseChange' (P := P) sq) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun _ ↦ isIso_of_isEmpty hA _

/-- The source's unit–counit description of (4.4.8.5): `Lq_! Ru^* X → Lq_! Ru^* Rp^* Lp_! X ≅
Lq_! Rq^* Rv^* Lp_! X → Rv^* Lp_! X`, the unit of `Lp_! ⊣ Rp^*`, then the identification
`R(pu)^* ⟶ R(vq)^*` (the conjugate of the comparison of `L(up)_! = L(vq)_!`), then the counit of
`Lq_! ⊣ Rq^*`. Fails if the base change map is not the mate of that comparison.
Catalogue: ht-con-base-change-map-3. -/
theorem baseChange_app
    [(lowerShriek P u ⋙ lowerShriek P p).IsLeftDerivedFunctor (compCounit u p) (𝒲 A')]
    (X : HoOver P A) :
    (baseChange (P := P) sq).app X =
      (lowerShriek P q).map ((upperStar P u).map ((lowerShriekAdj P p).unit.app X) ≫
        (conjugateEquiv ((lowerShriekAdj P u).comp (lowerShriekAdj P p))
          ((lowerShriekAdj P q).comp (lowerShriekAdj P v)) (pushforwardComparison sq.symm)).app
            ((lowerShriek P p).obj X)) ≫
        (lowerShriekAdj P q).counit.app ((upperStar P v).obj ((lowerShriek P p).obj X)) := by
  have h := iterated_mateEquiv_conjugateEquiv (lowerShriekAdj P u) (lowerShriekAdj P v)
    (lowerShriekAdj P q) (lowerShriekAdj P p) (pushforwardComparison sq.symm)
  rw [← h]
  conv_lhs => rw [← (mateEquiv (lowerShriekAdj P p) (lowerShriekAdj P q)).symm_apply_apply
    (baseChange (P := P) sq)]
  simp [baseChange]

/-- The source's unit–counit description of (4.4.8.6): `Lu_! Rq^* Y → Lu_! Rq^* Rv^* Lv_! Y ≅
Lu_! Ru^* Rp^* Lv_! Y → Rp^* Lv_! Y`, the unit of `Lv_! ⊣ Rv^*`, then the identification
`R(vq)^* ⟶ R(pu)^*`, then the counit of `Lu_! ⊣ Ru^*`. Fails if the base change map is not the
mate of that comparison.
Catalogue: ht-con-base-change-map-4. -/
theorem baseChange'_app
    [(lowerShriek P q ⋙ lowerShriek P v).IsLeftDerivedFunctor (compCounit q v) (𝒲 A')]
    (Y : HoOver P B') :
    (baseChange' (P := P) sq).app Y =
      (lowerShriek P u).map ((upperStar P q).map ((lowerShriekAdj P v).unit.app Y) ≫
        (conjugateEquiv ((lowerShriekAdj P q).comp (lowerShriekAdj P v))
          ((lowerShriekAdj P u).comp (lowerShriekAdj P p)) (pushforwardComparison sq)).app
            ((lowerShriek P v).obj Y)) ≫
        (lowerShriekAdj P u).counit.app ((upperStar P p).obj ((lowerShriek P v).obj Y)) := by
  have h := iterated_mateEquiv_conjugateEquiv (lowerShriekAdj P q) (lowerShriekAdj P p)
    (lowerShriekAdj P u) (lowerShriekAdj P v) (pushforwardComparison sq)
  rw [← h]
  conv_lhs => rw [← (mateEquiv (lowerShriekAdj P v) (lowerShriekAdj P u)).symm_apply_apply
    (baseChange' (P := P) sq)]
  simp [baseChange']

end

section

variable {A' A B' B : SSet.{u}} {u : A' ⟶ A} {p : A ⟶ B} {q : A' ⟶ B'} {v : B' ⟶ B}
  (sq : u ≫ p = q ≫ v) [HasDerivedPushPull leftFibrationClass u]
  [HasDerivedPushPull leftFibrationClass p] [HasDerivedPushPull leftFibrationClass q]
  [HasDerivedPushPull leftFibrationClass v]

/-- In `LFib`, the component at `X` of the base change map (Cisinski, Higher categories and
homotopical algebra, (4.4.19.5)) is the source's unit–counit composite: unit of
`Lp_! ⊣ Rp^*`, the identification `R(pu)^* ⟶ R(vq)^*`, counit of `Lq_! ⊣ Rq^*`.
Catalogue: ht-con-base-change-map. -/
theorem LFib.baseChange_app
    [(lowerShriek leftFibrationClass u ⋙ lowerShriek leftFibrationClass p).IsLeftDerivedFunctor
      (compCounit u p) (weakEquivalencesOver leftFibrationClass A')] (X : HoLFib A) :
    (baseChange sq).app X =
      (lowerShriek leftFibrationClass q).map ((upperStar leftFibrationClass u).map
        ((lowerShriekAdj leftFibrationClass p).unit.app X) ≫
          (conjugateEquiv ((lowerShriekAdj leftFibrationClass u).comp
            (lowerShriekAdj leftFibrationClass p)) ((lowerShriekAdj leftFibrationClass q).comp
              (lowerShriekAdj leftFibrationClass v)) (pushforwardComparison sq.symm)).app
                ((lowerShriek leftFibrationClass p).obj X)) ≫
        (lowerShriekAdj leftFibrationClass q).counit.app
          ((upperStar leftFibrationClass v).obj ((lowerShriek leftFibrationClass p).obj X)) :=
  HoOver.baseChange_app (P := leftFibrationClass) sq X

/-- In `LFib`, degenerate case: over a base `B'` with no vertices (4.4.19.5) is an isomorphism.
Catalogue: ht-con-base-change-map. -/
theorem LFib.baseChange_isIso_of_isEmpty (hB' : IsEmpty (B' _⦋0⦌))
    [(lowerShriek leftFibrationClass u ⋙ lowerShriek leftFibrationClass p).IsLeftDerivedFunctor
      (compCounit u p) (weakEquivalencesOver leftFibrationClass A')] :
    IsIso (baseChange (P := leftFibrationClass) sq) :=
  HoOver.baseChange_isIso_of_isEmpty (P := leftFibrationClass) sq hB'

/-- In `LFib`, the component at `Y` of the base change map `baseChange'` (4.4.19.6) is the
source's unit–counit composite: unit of `Lv_! ⊣ Rv^*`, the identification
`R(vq)^* ⟶ R(pu)^*`, counit of `Lu_! ⊣ Ru^*`.
Catalogue: ht-con-base-change-map-2. -/
theorem LFib.baseChange'_app
    [(lowerShriek leftFibrationClass q ⋙ lowerShriek leftFibrationClass v).IsLeftDerivedFunctor
      (compCounit q v) (weakEquivalencesOver leftFibrationClass A')] (Y : HoLFib B') :
    (baseChange' sq).app Y =
      (lowerShriek leftFibrationClass u).map ((upperStar leftFibrationClass q).map
        ((lowerShriekAdj leftFibrationClass v).unit.app Y) ≫
          (conjugateEquiv ((lowerShriekAdj leftFibrationClass q).comp
            (lowerShriekAdj leftFibrationClass v)) ((lowerShriekAdj leftFibrationClass u).comp
              (lowerShriekAdj leftFibrationClass p)) (pushforwardComparison sq)).app
                ((lowerShriek leftFibrationClass v).obj Y)) ≫
        (lowerShriekAdj leftFibrationClass u).counit.app
          ((upperStar leftFibrationClass p).obj ((lowerShriek leftFibrationClass v).obj Y)) :=
  HoOver.baseChange'_app (P := leftFibrationClass) sq Y

/-- In `LFib`, degenerate case: over a base `A` with no vertices (4.4.19.6) is an isomorphism.
Catalogue: ht-con-base-change-map-2. -/
theorem LFib.baseChange'_isIso_of_isEmpty (hA : IsEmpty (A _⦋0⦌))
    [(lowerShriek leftFibrationClass q ⋙ lowerShriek leftFibrationClass v).IsLeftDerivedFunctor
      (compCounit q v) (weakEquivalencesOver leftFibrationClass A')] :
    IsIso (baseChange' (P := leftFibrationClass) sq) :=
  HoOver.baseChange'_isIso_of_isEmpty (P := leftFibrationClass) sq hA

end

end HoOver

/-- `∫_X F` is `Lp_!(F)` for the structural map `p : X → Δ⁰` in the `LFib` setting. Fails if the
integral is some other object of `LFib(Δ⁰)` (a constant, or a derived pushforward in `RFib`).
Catalogue: ht-con-the-integral-a-f-and-the-identification-ho-sset-lfib-rfib. -/
theorem HoLFib.integral_eq_lowerShriek (X : SSet.{u})
    [(Over.map (stdSimplex.isTerminalObj₀.from X) ⋙
      (weakEquivalencesOver leftFibrationClass Δ[0]).Q).HasLeftDerivedFunctor
        (weakEquivalencesOver leftFibrationClass X)] (F : HoLFib X) :
    HoLFib.integral X F =
      (HoOver.lowerShriek leftFibrationClass (stdSimplex.isTerminalObj₀.from X)).obj F :=
  rfl

/-- `p_!` preserves covariant equivalences for every `p` (left fibrations are stable under base
change), so it is inverted after localization and `Lp_!` is induced by `p_!`.
Catalogue: ht-con-the-integral-a-f-and-the-identification-ho-sset-lfib-rfib. -/
theorem HoLFib.isInvertedBy_map {A B : SSet.{u}} (p : A ⟶ B) :
    (weakEquivalencesOver leftFibrationClass A).IsInvertedBy
      (Over.map p ⋙ (weakEquivalencesOver leftFibrationClass B).Q) := fun _ _ f hf ↦
  Localization.inverts (weakEquivalencesOver leftFibrationClass B).Q
    (weakEquivalencesOver leftFibrationClass B) _
    (ProperSmoothSanity.weakEquivalencesOver_map_of_isPullback
      (fun _ _ _ _ _ _ _ _ h hq ↦ ProperSmoothSanity.isLeftFibration_of_isPullback h hq) p f hf)

/-- `Lp_!` exists in the covariant setting for every `p`; in particular the integral `∫_X` is
defined for every `X`.
Catalogue: ht-con-the-integral-a-f-and-the-identification-ho-sset-lfib-rfib. -/
instance HoLFib.hasLeftDerivedFunctor_map {A B : SSet.{u}} (p : A ⟶ B) :
    (Over.map p ⋙ (weakEquivalencesOver leftFibrationClass B).Q).HasLeftDerivedFunctor
      (weakEquivalencesOver leftFibrationClass A) :=
  have := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _ (HoLFib.isInvertedBy_map p)
  Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor
    (F := Over.map p ⋙ (weakEquivalencesOver leftFibrationClass B).Q)
    (W := weakEquivalencesOver leftFibrationClass A)

/-- Degenerate case: the integral over the point is the object itself, `∫_{Δ⁰} F ≅ F`, with the
existence of the derived functor discharged (`HoLFib.hasLeftDerivedFunctor_map`). Fails if the
integral forgets `F` (a constant object) or is not the derived functor of `p_!`.
Catalogue: ht-con-the-integral-a-f-and-the-identification-ho-sset-lfib-rfib. -/
theorem HoLFib.integral_point (F : Over (Δ[0] : SSet.{u})) :
    Nonempty (HoLFib.integral Δ[0] ((weakEquivalencesOver leftFibrationClass Δ[0]).Q.obj F) ≅
      (weakEquivalencesOver leftFibrationClass Δ[0]).Q.obj F) := by
  let e : Over.map (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) ≅ 𝟭 _ :=
    Over.mapCongr _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ≪≫ Over.mapId _
  have h := Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    (HoOver.lowerShriek leftFibrationClass (stdSimplex.isTerminalObj₀.from Δ[0]))
    (Functor.totalLeftDerivedCounit _ _ _) (HoLFib.isInvertedBy_map _)
  exact ⟨(@asIso _ _ _ _ (Functor.totalLeftDerivedCounit _ _ _) h).app F ≪≫
    (weakEquivalencesOver leftFibrationClass Δ[0]).Q.mapIso (e.app F)⟩

/-- `∫_X Q(𝟙 X) ≅ Q(X → Δ⁰)` for every `X`: the integral of the terminal object of `LFib(X)` is
`X` over the point. Fails if the integral forgets `F`, or is a pushforward along another map than
`X → Δ⁰`.
Catalogue: ht-con-the-integral-a-f-and-the-identification-ho-sset-lfib-rfib. -/
theorem HoLFib.integral_id (X : SSet.{u}) :
    Nonempty (HoLFib.integral X ((weakEquivalencesOver leftFibrationClass X).Q.obj
        (Over.mk (𝟙 X))) ≅
      (weakEquivalencesOver leftFibrationClass Δ[0]).Q.obj
        (Over.mk (stdSimplex.isTerminalObj₀.from X))) := by
  have h := Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    (HoOver.lowerShriek leftFibrationClass (stdSimplex.isTerminalObj₀.from X))
    (Functor.totalLeftDerivedCounit _ _ _) (HoLFib.isInvertedBy_map _)
  exact ⟨(@asIso _ _ _ _ (Functor.totalLeftDerivedCounit _ _ _) h).app (Over.mk (𝟙 X)) ≪≫
    (weakEquivalencesOver leftFibrationClass Δ[0]).Q.mapIso (Over.isoMk (Iso.refl _) (by simp))⟩

/-- Isomorphisms of simplicial sets are weak equivalences.
Catalogue: ht-def-locally-constant-object-of-rfib-a. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g ↦ ⟨inv f ≫ g, ?_⟩, fun h h' hh ↦ ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K,
        Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) a b →
          Relation.EqvGen (fun a b : Y ⟶ K ↦ Nonempty (Homotopy a b))
            (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨RelativeMorphism.Homotopy.precomp hab.some
          (RelativeMorphism.botEquiv.symm (inv f)) (Subcomplex.isInitialBot.hom_ext _ _)⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- `Map_A(F, 𝟙 A)` is a point: its projection to `𝟙_` is an isomorphism.
Catalogue: ht-def-locally-constant-object-of-rfib-a. -/
theorem isIso_snd_relativeMappingSpaceOver_id {A : SSet.{u}} (F : Over A) :
    IsIso (pullback.snd ((ihom F.left).map (𝟙 A)) (curry (fst F.left (𝟙_ _) ≫ F.hom))) :=
  inferInstance

/-- The identity right fibration `𝟙 A` is locally constant: every `Map_A(h_b, A)` is a point.
Fails if the restriction is tested on a section, or the definition excludes the terminal object.
Catalogue: ht-def-locally-constant-object-of-rfib-a. -/
theorem RightFibrantOver.isLocallyConstant_id (A : SSet.{u}) :
    RightFibrantOver.IsLocallyConstant (⟨Over.mk (𝟙 A),
      fun _ _ _ ↦ (inferInstance : HasLiftingProperty _ (𝟙 A))⟩ : RightFibrantOver A) := by
  intro u s
  have h₀ : IsIso (pullback.snd ((ihom Δ[0]).map (𝟙 A))
      (curry (fst Δ[0] (𝟙_ _) ≫ stdSimplex.δ 0 ≫ u))) :=
    isIso_snd_relativeMappingSpaceOver_id (Over.mk (stdSimplex.δ 0 ≫ u))
  have h₁ : IsIso (pullback.snd ((ihom Δ[0]).map (𝟙 A))
      (curry (fst Δ[0] (𝟙_ _) ≫ stdSimplex.δ 1 ≫ u))) :=
    isIso_snd_relativeMappingSpaceOver_id (Over.mk (stdSimplex.δ 1 ≫ u))
  have hc : s.map ≫ pullback.snd ((ihom Δ[0]).map (𝟙 A))
      (curry (fst Δ[0] (𝟙_ _) ≫ stdSimplex.δ 1 ≫ u)) =
        pullback.snd ((ihom Δ[0]).map (𝟙 A)) (curry (fst Δ[0] (𝟙_ _) ≫ stdSimplex.δ 0 ≫ u)) :=
    toUnit_unique _ _
  have hcomp : IsIso (s.map ≫ pullback.snd ((ihom Δ[0]).map (𝟙 A))
      (curry (fst Δ[0] (𝟙_ _) ≫ stdSimplex.δ 1 ≫ u))) := by
    rw [hc]; exact h₀
  have := @IsIso.of_isIso_comp_right _ _ _ _ _ s.map _ h₁ hcomp
  exact isWeakEquivalence_of_isIso _

/-- The vertex `{0} → Δ¹` (a right fibration: fibre `Δ⁰` over `0`, `∅` over `1`) is not locally
constant: along the edge `0 → 1`, `u^* : Map(h_1, X) = ∅ → Map(h_0, X) = Δ⁰` is not a weak
equivalence. The right-fibration property of `{0} → Δ¹` is taken as the hypothesis `hX`. Fails if
the definition does not constrain `u^*`, e.g. tests only the section.
Catalogue: ht-def-locally-constant-object-of-rfib-a. -/
theorem RightFibrantOver.not_isLocallyConstant_vertex_zero
    (hX : IsRightFibration (stdSimplex.δ (n := 0) 1 : Δ[0] ⟶ (Δ[1] : SSet.{u}))) :
    ¬ RightFibrantOver.IsLocallyConstant
      (⟨Over.mk (stdSimplex.δ 1), hX⟩ : RightFibrantOver (Δ[1] : SSet.{u})) := by
  intro h
  have hE : IsEmpty ((relativeMappingSpaceOver (Over.mk (stdSimplex.δ 0 ≫ 𝟙 Δ[1]))
      (Over.mk (stdSimplex.δ (n := 0) 1 : Δ[0] ⟶ (Δ[1] : SSet.{u})))) _⦋0⦌) := ⟨fun x ↦ by
    obtain ⟨φ⟩ := nonempty_hom_of_relativeMappingSpaceOver
      (stdSimplex.isTerminalObj₀.from (𝟙_ _) ≫ yonedaEquiv.symm x)
    have hw := Over.w φ
    rw [stdSimplex.isTerminalObj₀.hom_ext φ.left (𝟙 _)] at hw
    simp only [Over.mk_hom, Category.id_comp, Category.comp_id] at hw
    first
    | exact absurd hw (by decide)
    | exact absurd (stdSimplex.{u}.map_injective hw) (by decide)⟩
  obtain ⟨sec⟩ := nonempty_hom_of_isEmpty
    (Y := relativeMappingSpaceOver (Over.mk (𝟙 Δ[1])) (Over.mk (stdSimplex.δ (n := 0) 1 :
      Δ[0] ⟶ (Δ[1] : SSet.{u})))) hE
  exact not_isWeakEquivalence_of_isEmpty _ hE
    (nonempty_relativeMappingSpaceOver (Over.homMk (𝟙 Δ[0]) (by simp) :
      Over.mk (stdSimplex.δ 1 ≫ 𝟙 Δ[1]) ⟶ Over.mk (stdSimplex.δ (n := 0) 1 :
        Δ[0] ⟶ (Δ[1] : SSet.{u})))).some
    (h (𝟙 Δ[1]) ⟨sec, hom_ext_of_isEmpty_vertices hE _ _⟩)

/-- For a locally constant right fibration every restriction `u^* = s.map` is a weak equivalence,
whichever section is chosen. Fails if the section rather than `u^*` is tested, or only some section.
Catalogue: ht-def-locally-constant-object-of-rfib-a. -/
theorem RightFibrantOver.IsLocallyConstant.restriction {A : SSet.{u}} {X : RightFibrantOver A}
    (h : X.IsLocallyConstant) (u : Δ[1] ⟶ A) (s : RestrictionSection X u) :
    IsWeakEquivalence s.map :=
  h u s

/-- Degenerate case: over the empty simplicial set every right fibration is locally constant (there
are no edges). Fails if the definition asks for the existence of an edge.
Catalogue: ht-def-locally-constant-object-of-rfib-a. -/
theorem RightFibrantOver.isLocallyConstant_of_empty
    (X : RightFibrantOver ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})) :
    X.IsLocallyConstant := fun u ↦
  absurd (yonedaEquiv u).2 (by simp)

/-- Over a source with no vertices, any two maps into `Map_C(F, G)` agree. -/
theorem relativeMappingSpaceOver_hom_ext {C : SSet.{u}} {F G : Over C}
    (hF : IsEmpty (F.left _⦋0⦌)) {T : SSet.{u}} (a b : T ⟶ relativeMappingSpaceOver F G) :
    a = b :=
  ProperSmoothSanity.hom_ext_ev (hom_ext_of_isEmpty_vertices
    ⟨fun x ↦ hF.false ((CartesianMonoidalCategory.fst F.left T).app _ x)⟩ _ _)

/-- Over a source with no vertices, `Map_C(F, G)` receives a map from every `T`. -/
theorem nonempty_hom_relativeMappingSpaceOver {C : SSet.{u}} {F G : Over C}
    (hF : IsEmpty (F.left _⦋0⦌)) (T : SSet.{u}) : Nonempty (T ⟶ relativeMappingSpaceOver F G) :=
  have hFT : IsEmpty ((F.left ⊗ T) _⦋0⦌) :=
    ⟨fun x ↦ hF.false ((CartesianMonoidalCategory.fst F.left T).app _ x)⟩
  ⟨ProperSmoothSanity.mk (nonempty_hom_of_isEmpty hFT).some
    (hom_ext_of_isEmpty_vertices hFT _ _)⟩

/-- Over a base with no vertices every map is a weak equivalence over it, for every test class:
the mapping spaces are points.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem weakEquivalencesOver_eq_top_of_isEmpty (P : MorphismProperty SSet.{u}) {A : SSet.{u}}
    (hA : IsEmpty (A _⦋0⦌)) : weakEquivalencesOver P A = ⊤ := by
  ext X Y f
  simp only [MorphismProperty.top_apply, iff_true]
  intro W _
  have hX : IsEmpty (X.left _⦋0⦌) := ⟨fun x ↦ hA.false (X.hom.app _ x)⟩
  have hY : IsEmpty (Y.left _⦋0⦌) := ⟨fun x ↦ hA.false (Y.hom.app _ x)⟩
  have : IsIso (relativeMappingSpaceOver.precomp f W) :=
    ⟨(nonempty_hom_relativeMappingSpaceOver hY _).some,
      relativeMappingSpaceOver_hom_ext hY _ _, relativeMappingSpaceOver_hom_ext hX _ _⟩
  exact isWeakEquivalence_of_isIso _

/-- The hypothesis `h` of `RFib.opEquivLFib` holds over the empty simplicial set `∅ = ⊥ ⊂ Δ⁰`:
over `∅ᵒᵖ` and `∅` both classes are all maps, and `X ↦ Xᵒᵖ` is an equivalence.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem RFib.opEquivLFib_hyp_empty :
    (weakEquivalencesOver rightFibrations
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).op).map
      (overOpEquiv ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).functor =
      weakEquivalencesOver leftFibrationClass ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) := by
  have hA : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).op _⦋0⦌) :=
    ⟨fun x ↦ (isEmpty_bot_obj _).false x⟩
  rw [weakEquivalencesOver_eq_top_of_isEmpty _ hA,
    weakEquivalencesOver_eq_top_of_isEmpty _ (isEmpty_bot_obj _)]
  exact MorphismProperty.map_top_eq_top_of_essSurj_of_full _

/-- The equivalence `RFib(∅ᵒᵖ) ≌ LFib(∅)`, with its hypothesis discharged, sends the terminal
object `𝟙 ∅ᵒᵖ` to the terminal object `𝟙 ∅`. Fails if `X ↦ Xᵒᵖ` is composed with anything other
than `∅ᵒᵖᵒᵖ ≅ ∅`, or if the hypothesis of `opEquivLFib` cannot be met.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
theorem RFib.opEquivLFib_obj_id_empty :
    Nonempty ((RFib.opEquivLFib _ RFib.opEquivLFib_hyp_empty).functor.obj
        ((weakEquivalencesOver rightFibrations
          ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).op).Q.obj
            (Over.mk (𝟙 ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).op))) ≅
      (weakEquivalencesOver leftFibrationClass
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).Q.obj
          (Over.mk (𝟙 ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})))) :=
  RFib.opEquivLFib_obj_id _ RFib.opEquivLFib_hyp_empty

/-- The value of `p_*` over the point: for `p : A → Δ⁰`, the vertices of `p_* X` are the sections
of `X → A`. Fails if `p_*` is not the dependent product (e.g. `p_* X = X` over `B`, or a constant).
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
theorem pushforward_obj_vertices_point {A : SSet.{u}} (p : A ⟶ Δ[0]) (X : Over A) :
    Nonempty (((pushforward p).obj X).left _⦋0⦌ ≃ {s : A ⟶ X.left // s ≫ X.hom = 𝟙 A}) := by
  refine ⟨{ toFun := fun x ↦ ?_, invFun := fun s ↦ ?_, left_inv := ?_, right_inv := ?_ }⟩
  · obtain ⟨b, φ⟩ := x
    have : IsIso b := by rw [stdSimplex.isTerminalObj₀.hom_ext b (𝟙 _)]; infer_instance
    exact ⟨inv (pullback.snd b p) ≫ φ.left, by
      rw [Category.assoc, Over.w φ]
      exact IsIso.inv_hom_id _⟩
  · exact ⟨𝟙 _, Over.homMk (pullback.snd _ _ ≫ s.1) (by
      rw [Category.assoc, s.2, Category.comp_id]
      rfl)⟩
  · rintro ⟨b, φ⟩
    obtain rfl : b = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext : 1
    simp
  · intro s
    exact Subtype.ext (by simp)

/-- Over a source with no vertices (`p : ∅ → B`) the structure map `p_* X → B` is bijective on
`n`-simplices for every `n`: over each `b : Δ[n] → B` the fibre `Δ[n] ×_B A` is empty, and there is
exactly one map from it to `X` over `A`. Computed on the simplices `Pushforward.Sect`, not through
the adjunction. Fails if `p_*` is not the dependent product (e.g. `p_* X = p_! X`, which is empty,
or `p_* X` a constant).
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
theorem pushforward_obj_hom_isIso_of_isEmpty {A B : SSet.{u}} (p : A ⟶ B) (X : Over A)
    (hA : IsEmpty (A _⦋0⦌)) : IsIso ((pushforward p).obj X).hom := by
  have hP (K : SSet.{u}) (b : K ⟶ B) :
      IsEmpty (((Over.pullback p).obj (Over.mk b)).left _⦋0⦌) :=
    ⟨fun x ↦ hA.false (((Over.pullback p).obj (Over.mk b)).hom.app _ x)⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun ⟨b, φ⟩ ⟨b', φ'⟩ h ↦ ?_, fun s ↦ ?_⟩
  · have h' : yonedaEquiv b = yonedaEquiv b' := h
    obtain rfl : b = b' := yonedaEquiv.injective h'
    exact Sigma.ext rfl (heq_of_eq (Over.OverMorphism.ext
      (hom_ext_of_isEmpty_vertices (hP _ b) _ _)))
  · obtain ⟨k⟩ := nonempty_hom_of_isEmpty (Y := X.left) (hP _ (yonedaEquiv.symm s))
    exact ⟨⟨yonedaEquiv.symm s, Over.homMk k (hom_ext_of_isEmpty_vertices (hP _ _) _ _)⟩,
      yonedaEquiv.apply_symm_apply s⟩

/-- The dependent product over an empty fibre is terminal: for `p : ∅ → B` (any `A` with no
vertices), `p_* X ≅ (B, 𝟙 B)` in `sSet/B`, through the structure map of `p_* X`.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
theorem nonempty_pushforward_obj_iso_of_isEmpty {A B : SSet.{u}} (p : A ⟶ B) (X : Over A)
    (hA : IsEmpty (A _⦋0⦌)) : Nonempty ((pushforward p).obj X ≅ Over.mk (𝟙 B)) :=
  haveI := pushforward_obj_hom_isIso_of_isEmpty p X hA
  ⟨Over.isoMk (asIso ((pushforward p).obj X).hom) (Category.comp_id _)⟩

/-- `nonempty_pushforward_obj_iso_of_isEmpty` at the empty simplicial set `∅ = ⊥ ⊂ Δ⁰`, with
`p : ∅ → B` its unique map: `p_* X ≅ (B, 𝟙 B)`.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
theorem nonempty_pushforward_obj_iso_empty {B : SSet.{u}}
    (p : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B)
    (X : Over ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})) :
    Nonempty ((pushforward p).obj X ≅ Over.mk (𝟙 B)) :=
  nonempty_pushforward_obj_iso_of_isEmpty p X (isEmpty_bot_obj _)

namespace HoOver

/-- The derived adjunction `L∇_! ⊣ R∇^*` along the fold map `∇ : B ⊔ B → B`, test objects
the left fibrations: `∇_!` and `∇^*` both preserve covariant weak equivalences. -/
theorem hasDerivedPushPull_leftFibrationClass_fold (B : SSet.{u}) :
    HasDerivedPushPull leftFibrationClass (ProperSmoothSanity.fold B) :=
  hasDerivedPushPull_of_inverts leftFibrationClass (ProperSmoothSanity.fold B)
    (HoLFib.isInvertedBy_map _)
    (fun _ _ f hf ↦ Localization.inverts (weakEquivalencesOver leftFibrationClass (B ⨿ B)).Q
      (weakEquivalencesOver leftFibrationClass (B ⨿ B)) _
      (ProperSmoothSanity.weakEquivalencesOver_fold_left f hf))

/-- `L∇_! ⊣ R∇^*` in `LFib` along `∇ = (1, 1) : Δ¹ ⊔ Δ¹ → Δ¹`. -/
theorem hasDerivedPushPull_lfib_fold :
    HasDerivedPushPull (leftFibrationClass : MorphismProperty SSet.{0})
      (coprod.desc (𝟙 Δ[1]) (𝟙 Δ[1])) :=
  hasDerivedPushPull_leftFibrationClass_fold _

/-- A natural transformation out of `Ho(sSet/A)` is an isomorphism as soon as its
components at the localized objects are. -/
theorem isIso_of_isIso_app_Q {P : MorphismProperty SSet.{u}} {A : SSet.{u}} {D : Type*}
    [Category D] {G₁ G₂ : HoOver P A ⥤ D} (τ : G₁ ⟶ G₂)
    (h : ∀ X : Over A, IsIso (τ.app ((weakEquivalencesOver P A).Q.obj X))) : IsIso τ := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  exact (NatTrans.isIso_app_iff_of_iso τ
    ((weakEquivalencesOver P A).Q.objObjPreimageIso X)).1 (h _)

/-- Along an identity `𝟙 A`, the derived adjunction `Lp_! ⊣ Rp^*` is an adjoint
equivalence (both functors are induced by `𝟭`). -/
theorem lowerShriekAdj_id_isIso (P : MorphismProperty SSet.{u}) (A : SSet.{u})
    [HasDerivedPushPull P (𝟙 A)] :
    IsIso (lowerShriekAdj P (𝟙 A)).unit ∧ IsIso (lowerShriekAdj P (𝟙 A)).counit := by
  have h₁ := isInvertedBy_of_iso_id P (Over.mapId A)
  have h₂ := isInvertedBy_of_iso_id P (Over.pullbackId (X := A))
  obtain ⟨e₁⟩ := lowerShriek_iso_of_inverts P (𝟙 A) h₁
  obtain ⟨e₂⟩ := upperStar_iso_of_inverts P (𝟙 A) h₂
  have := isEquivalence_of_comp_Q_iso P A
    (e₁ ≪≫ Functor.isoWhiskerRight (Over.mapId A) _ ≪≫ Functor.leftUnitor _)
  have := isEquivalence_of_comp_Q_iso P A (e₂.symm ≪≫
    Functor.isoWhiskerRight Over.pullbackId _ ≪≫ Functor.leftUnitor _)
  exact ⟨inferInstance, inferInstance⟩

/-- In `LFib`, `Lf_! ⋙ Lg_!` is a left derived functor of `f_! ⋙ g_!` for all `f`, `g`
(`f_!` and `g_!` preserve covariant equivalences). -/
instance LFib.isLeftDerivedFunctor_compCounit {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasDerivedPushPull leftFibrationClass f] [HasDerivedPushPull leftFibrationClass g] :
    (lowerShriek leftFibrationClass f ⋙ lowerShriek leftFibrationClass g).IsLeftDerivedFunctor
      (compCounit f g) (weakEquivalencesOver leftFibrationClass X) := by
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (lowerShriek leftFibrationClass f)
    (Functor.totalLeftDerivedCounit _ _ _) (HoLFib.isInvertedBy_map f)
  have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (lowerShriek leftFibrationClass g)
    (Functor.totalLeftDerivedCounit _ _ _) (HoLFib.isInvertedBy_map g)
  refine (Functor.isLeftDerivedFunctor_iff_of_inverts _ _ ?_).2 ?_
  · exact fun _ _ φ hφ ↦ HoLFib.isInvertedBy_map g _
      (ProperSmoothSanity.weakEquivalencesOver_map_of_isPullback
        (fun _ _ _ _ _ _ _ _ h hq ↦ ProperSmoothSanity.isLeftFibration_of_isPullback h hq) f φ hφ)
  · unfold compCounit
    infer_instance

/-- In `LFib`, the comparison `Lu_! ⋙ Lp_! ⟶ Lq_! ⋙ Lv_!` of a commutative square is an
isomorphism (both sides are left derived functors of `(up)_! = (vq)_!`). -/
theorem LFib.isIso_pushforwardComparison {A' A B' B : SSet.{u}} {u : A' ⟶ A} {p : A ⟶ B}
    {q : A' ⟶ B'} {v : B' ⟶ B} (sq : u ≫ p = q ≫ v)
    [HasDerivedPushPull leftFibrationClass u] [HasDerivedPushPull leftFibrationClass p]
    [HasDerivedPushPull leftFibrationClass q] [HasDerivedPushPull leftFibrationClass v] :
    IsIso (pushforwardComparison (P := leftFibrationClass) sq) := by
  have hc : ∀ {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
      [HasDerivedPushPull leftFibrationClass f] [HasDerivedPushPull leftFibrationClass g],
      IsIso (compCounit (P := leftFibrationClass) f g) := fun f g ↦
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _ (fun _ _ φ hφ ↦
      HoLFib.isInvertedBy_map g _ (ProperSmoothSanity.weakEquivalencesOver_map_of_isPullback
        (fun _ _ _ _ _ _ _ _ h hq ↦ ProperSmoothSanity.isLeftFibration_of_isPullback h hq) f φ hφ))
  have := hc u p
  have := hc q v
  refine isIso_of_isIso_app_Q _ fun X ↦ ?_
  have h := Functor.leftDerived_fac_app (lowerShriek leftFibrationClass q ⋙
    lowerShriek leftFibrationClass v) (compCounit q v) (weakEquivalencesOver leftFibrationClass A')
    (lowerShriek leftFibrationClass u ⋙ lowerShriek leftFibrationClass p)
    (compCounit u p ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
      ((Over.mapComp u p).symm ≪≫ Over.mapCongr _ _ sq ≪≫ Over.mapComp q v).hom
        (weakEquivalencesOver leftFibrationClass B).Q ≫ (Functor.associator _ _ _).hom) X
  have hβ : IsIso ((compCounit u p ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
      ((Over.mapComp u p).symm ≪≫ Over.mapCongr _ _ sq ≪≫ Over.mapComp q v).hom
        (weakEquivalencesOver leftFibrationClass B).Q ≫ (Functor.associator _ _ _).hom).app X) :=
    inferInstance
  rw [← h] at hβ
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ ((pushforwardComparison sq).app _)
    ((compCounit q v).app X) _ hβ

section FoldSquare

attribute [local instance] hasDerivedPushPull_lfib_fold

local instance (A : SSet.{0}) : HasDerivedPushPull leftFibrationClass (𝟙 A) :=
  hasDerivedPushPull_id _ A

/-- The square `𝟙 ≫ ∇ = ∇ ≫ 𝟙` of the fold map `∇ = (1, 1) : Δ¹ ⊔ Δ¹ → Δ¹`. -/
theorem LFib.fold_sq : 𝟙 (Δ[1] ⨿ Δ[1] : SSet.{0}) ≫ coprod.desc (𝟙 Δ[1]) (𝟙 Δ[1]) =
    coprod.desc (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ 𝟙 (Δ[1] : SSet.{0}) := by
  rw [Category.id_comp, Category.comp_id]

/-- In `LFib`, over the non-empty base `Δ¹`, for the square `𝟙 ≫ ∇ = ∇ ≫ 𝟙` with
`∇ = (1, 1) : Δ¹ ⊔ Δ¹ → Δ¹` (not an identity, not an isomorphism), every hypothesis of
`baseChange` is discharged (the four covariant derived push–pull adjunctions, `L𝟙_! ⋙ L∇_!` left
derived) and the base change map `baseChange` (4.4.19.5) is an isomorphism. Fails if
`baseChange` needs a hypothesis these maps do not meet (e.g. `p` proper), or is not the mate of
the comparison of derived pushforwards under `L𝟙_! ⊣ R𝟙^*`.
Catalogue: ht-con-base-change-map. -/
theorem LFib.baseChange_fold_isIso :
    IsIso (baseChange (P := leftFibrationClass) LFib.fold_sq) := by
  obtain ⟨-, hu⟩ := lowerShriekAdj_id_isIso leftFibrationClass (Δ[1] ⨿ Δ[1])
  obtain ⟨hv, -⟩ := lowerShriekAdj_id_isIso leftFibrationClass Δ[1]
  have := LFib.isIso_pushforwardComparison LFib.fold_sq.symm
  dsimp only [baseChange, mateEquiv, Equiv.coe_fn_mk]
  infer_instance

/-- In `LFib`, over the non-empty base `Δ¹ ⊔ Δ¹`, for the square `𝟙 ≫ ∇ = ∇ ≫ 𝟙` with
`∇ = (1, 1) : Δ¹ ⊔ Δ¹ → Δ¹`, every hypothesis of `baseChange'` is discharged and the base change
map `baseChange'` (4.4.19.6) is an isomorphism (through the source's unit–counit description
`baseChange'_app`). Fails if `baseChange'` needs a hypothesis these maps do not meet
(e.g. `p` proper), or is not that unit–counit composite.
Catalogue: ht-con-base-change-map-2. -/
theorem LFib.baseChange'_fold_isIso :
    IsIso (baseChange' (P := leftFibrationClass) LFib.fold_sq) := by
  obtain ⟨-, hu⟩ := lowerShriekAdj_id_isIso leftFibrationClass (Δ[1] ⨿ Δ[1])
  obtain ⟨hv, -⟩ := lowerShriekAdj_id_isIso leftFibrationClass Δ[1]
  have := LFib.isIso_pushforwardComparison LFib.fold_sq
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  rw [baseChange'_app]
  infer_instance

end FoldSquare

end HoOver

end SSet
