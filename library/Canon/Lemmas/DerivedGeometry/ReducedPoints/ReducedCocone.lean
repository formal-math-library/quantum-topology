import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.Filtered.DiscreteColimit
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints

/-!
# A reduced algebra as a colimit among reduced algebras

The subalgebras of finite type of a reduced algebra give a cocone in reduced algebras.  A functor
to sets whose value at the algebra is the colimit of its values at the subalgebras takes this
cocone to a colimit of spaces, as does every left fibration that comes from one over animated
algebras taking the cocone there to a colimit.

## Main definitions and results

* `ReducedPoints.RedAlg k`, `ReducedPoints.subCocone A`: the cocone.
* `ReducedPoints.isWeakEquivalence_start_subCocone_of_isPullback`: change of base.
* `ReducedPoints.isWeakEquivalence_start_elements`: functors to sets.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open DerivedGeometry InfinityCat

noncomputable section

namespace ReducedPoints

variable {k : Type u} [CommRing k]

/-- Being a reduced algebra. -/
abbrev reducedAlgebras (k : Type u) [CommRing k] : ObjectProperty (CommAlgCat.{u} k) :=
  fun B => IsReduced B

/-- The category of reduced algebras. -/
abbrev RedAlg (k : Type u) [CommRing k] : Type (u + 1) := (reducedAlgebras k).FullSubcategory

variable (A : CommAlgCat.{u} k)

/-- A reduced algebra of finite type over `A`, as a reduced algebra. -/
def indexToRed : Index A ⥤ RedAlg k :=
  (reducedAlgebras k).lift ((isIndex A).ι ⋙ Over.forget A) fun B => B.property.2

variable [IsReduced A]

/-- The algebra `A` among the reduced algebras. -/
abbrev redObj : RedAlg k := ⟨A, ‹_›⟩

/-- The cocone of the reduced algebras of finite type over `A`, among reduced algebras. -/
def reducedIndexCocone : Cocone (indexToRed A) where
  pt := redObj A
  ι :=
    { app := fun B => ObjectProperty.homMk B.obj.hom
      naturality := fun _ _ f => ObjectProperty.hom_ext _
        ((indexForgetCocone A).ι.naturality f) }

/-- The cocone of the subalgebras of finite type, among reduced algebras. -/
def subCocone : (nerve (SubIndex A) : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (RedAlg k) :=
  subMap A ▷ Δ[1] ≫ nerveCocone (reducedIndexCocone A)

/-- In animated algebras it is the cocone of the discrete algebras. -/
@[reassoc]
theorem subCocone_comp :
    subCocone A ≫ nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k =
      subMap A ▷ Δ[1] ≫ indexCocone A := by
  rw [subCocone, Category.assoc, indexCocone, nerveCocone, nerveCocone,
    ← Category.assoc (nerveHomotopy _), nerveHomotopy_comp_nerveMap_eq_whiskerRight]
  rfl

/-- The cocone ends at `A`. -/
theorem ι₁_subCocone : SSet.ι₁ ≫ subCocone A = SSet.const (nerveEquiv.symm (redObj A)) := by
  rw [subCocone, SSet.ι₁_comp_assoc, ι₁_nerveCocone]
  exact SSet.comp_const _ _

/-- A subalgebra of finite type as a reduced algebra. -/
abbrev subRed (S : FGSubalgebra A) : RedAlg k := (indexToRed A).obj (subObj A S)

/-- The inclusion of a subalgebra of finite type. -/
abbrev subLeg (S : FGSubalgebra A) : subRed A S ⟶ redObj A :=
  (reducedIndexCocone A).ι.app (subObj A S)

/-- The leg of the cocone at a subalgebra is its inclusion. -/
theorem homotopyEdge_subCocone (S : FGSubalgebra A) :
    (homotopyEdge (subCocone A) (nerveEquiv.symm (AsSmall.up.obj S))).edge =
      ComposableArrows.mk₁ (subLeg A S) :=
  ComposableArrows.ext₁ rfl rfl (by cat_disch)

/-- The inclusion of a subalgebra in a larger one. -/
abbrev subRedMap {S T : FGSubalgebra A} (h : S ≤ T) : subRed A S ⟶ subRed A T :=
  (indexToRed A).map ((subFunctor A).map (AsSmall.up.map (homOfLE h)))

/-- The edge of an inclusion. -/
abbrev subEdge {S T : FGSubalgebra A} (h : S ≤ T) :
    SSet.Edge (X := (nerve (SubIndex A) : SSet.{u + 1})) (nerveEquiv.symm (AsSmall.up.obj S))
      (nerveEquiv.symm (AsSmall.up.obj T)) :=
  nerve.edgeMk (AsSmall.up.map (homOfLE h))

/-- The diagram sends an inclusion to the inclusion. -/
theorem ι₀_subCocone_subEdge {S T : FGSubalgebra A} (h : S ≤ T) :
    (SSet.ι₀ ≫ subCocone A).app _ (subEdge A h).edge = ComposableArrows.mk₁ (subRedMap A h) := by
  rw [subCocone, SSet.ι₀_comp_assoc, ι₀_nerveCocone]
  exact ComposableArrows.ext₁ rfl rfl (by cat_disch)

/-- A left fibration on animated algebras takes the subalgebras to a colimit exactly when its
restriction to reduced algebras does so. -/
theorem isWeakEquivalence_start_subCocone_iff {P X : SSet.{u + 1}} {t : P ⟶ X}
    {p : P ⟶ nerve (RedAlg k)} {q : X ⟶ animatedAlgebras k}
    (sq : IsPullback t p q (nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀) ↔
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd q
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A)) SSet.ι₀) := by
  let h₀ := snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A
  have sq' : IsPullback (pullback.fst p h₀ ≫ t) (pullback.snd p h₀) q
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A) := by
    rw [comp_whiskerRight_assoc, ← subCocone_comp, ← Category.assoc _ (subCocone A)]
    exact (IsPullback.of_hasPullback p h₀).paste_horiz sq
  let e := sq'.isoPullback
  have : IsIso (pullback.map (pullback.snd p h₀) (SSet.ι₀ : _ ⟶ _)
      (pullback.snd q ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A)) SSet.ι₀
      e.hom (𝟙 _) (𝟙 _) (by simp [e]) (by simp)) := inferInstance
  have e₀ : pullback.fst (pullback.snd p h₀) SSet.ι₀ =
      pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _) (by simp [e]) (by simp) ≫
        pullback.fst (pullback.snd q _) SSet.ι₀ ≫ e.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact (pullback.lift_fst _ _ _).symm
  rw [e₀]
  exact ⟨fun h => HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso _)
      (HigherCat.IsWeakEquivalence.of_comp_left (HigherCat.isWeakEquivalence_of_isIso _) h),
    fun hw => (HigherCat.isWeakEquivalence_of_isIso _).comp
      (hw.comp (HigherCat.isWeakEquivalence_of_isIso _))⟩

/-- A left fibration on reduced algebras that comes from one on animated algebras which takes
the subalgebras to a colimit takes them to a colimit. -/
theorem isWeakEquivalence_start_subCocone_of_isPullback {P X : SSet.{u + 1}} {t : P ⟶ X}
    {p : P ⟶ nerve (RedAlg k)} {q : X ⟶ animatedAlgebras k}
    (sq : IsPullback t p q (nerveMap (reducedAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k))
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd q
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A)) SSet.ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀) :=
  (isWeakEquivalence_start_subCocone_iff A sq).2 hw

section Elements

variable {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ Type u)

/-- The nerve of the elements of a functor to small sets has unique lifts from the first
vertex. -/
theorem isDiscreteLeftFibration_elements_small :
    IsDiscreteLeftFibration (nerveMap (CategoryOfElements.π F) :
      (nerve F.Elements : SSet.{u + 1}) ⟶ nerve C) := by
  let G' := F ⋙ uliftFunctor.{u + 1}
  let a : F.Elements ⥤ G'.Elements :=
    { obj x := ⟨x.1, ⟨x.2⟩⟩
      map f := CategoryOfElements.homMk _ _ f.val (ULift.ext _ _ f.2) }
  let b : G'.Elements ⥤ F.Elements :=
    { obj x := ⟨x.1, x.2.down⟩
      map f := CategoryOfElements.homMk _ _ f.val (congrArg ULift.down f.2) }
  let i : (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G'.Elements := nerveMap a
  let j : (nerve G'.Elements : SSet.{u + 1}) ⟶ nerve F.Elements := nerveMap b
  intro n t x hx
  obtain ⟨y, ⟨hy, hy₀⟩, huniq⟩ := isDiscreteLeftFibration_nerveMap_π G' n t (i.app _ x) hx
  refine ⟨j.app _ y, ⟨hy, ?_⟩, fun z hz => ?_⟩
  · rw [vertexOf_app, hy₀]
    rfl
  · exact congrArg (j.app _) (huniq (i.app _ z) ⟨hz.1, by rw [vertexOf_app, hz.2]⟩)

variable {F}

/-- An edge of elements over an arrow ends at the image of its start. -/
theorem eq_of_elements_edge {B B' : C} {f : B ⟶ B'} {a : F.obj B} {b : F.obj B'}
    (E : SSet.Edge (X := (nerve F.Elements : SSet.{u + 1})) (nerveEquiv.symm (F.elementsMk B a))
      (nerveEquiv.symm (F.elementsMk B' b)))
    (hE : (nerveMap (CategoryOfElements.π F)).app _ E.edge = ComposableArrows.mk₁ f) :
    F.map f a = b := by
  let E' := nerve.edgeMk (CategoryOfElements.homMk (F.elementsMk B a)
    (F.elementsMk B' (F.map f a)) f rfl)
  have h : E.edge = E'.edge := by
    refine (isDiscreteLeftFibration_elements_small F).simplex_ext ?_ ?_
    · exact hE.trans (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · rw [vertexOf_zero_one, vertexOf_zero_one, E.src_eq, E'.src_eq]
  have h₁ := congrArg ((nerve F.Elements).δ 0) h
  rw [E.tgt_eq, E'.tgt_eq] at h₁
  have h₂ := nerveEquiv.symm.injective h₁
  exact (eq_of_heq (Sigma.ext_iff.1 h₂).2).symm

end Elements

/-- **A functor to sets whose value at `A` is the colimit of its values at the subalgebras of
finite type takes them to a colimit of spaces.** -/
theorem isWeakEquivalence_start_elements (G : CommAlgCat.{u} k ⥤ Type u)
    (hsurj : ∀ g : G.obj A, ∃ (S : FGSubalgebra A) (a : G.obj (CommAlgCat.of k S.1)),
      G.map (CommAlgCat.ofHom S.1.val) a = g)
    (hinj : ∀ (S : FGSubalgebra A) (a b : G.obj (CommAlgCat.of k S.1)),
      G.map (CommAlgCat.ofHom S.1.val) a = G.map (CommAlgCat.ofHom S.1.val) b →
      ∃ (T : FGSubalgebra A) (h : S ≤ T), G.map ((diagram A).map (homOfLE h)) a =
        G.map ((diagram A).map (homOfLE h)) b) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G)) :
        (nerve ((reducedAlgebras k).ι ⋙ G).Elements : SSet.{u + 1}) ⟶ nerve (RedAlg k))
      (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ subCocone A)) SSet.ι₀) := by
  let F : RedAlg k ⥤ Type u := (reducedAlgebras k).ι ⋙ G
  refine SSet.Eventual.isWeakEquivalence_start_of_discrete
    (isDiscreteLeftFibration_elements_small _) (leftFibrations_nerveMap_π_small _)
    (x := nerveEquiv.symm (redObj A)) (ι₁_subCocone A) (exists_homotopy_const_sub A)
    fun y hy k₀ M hM hMy => ?_
  obtain ⟨e, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨B, g⟩ := e
  obtain rfl : B = redObj A := nerveEquiv.symm.injective
    ((ComposableArrows.ext₀ rfl : (nerveEquiv.symm B : ComposableArrows _ 0) = _).trans hy)
  obtain ⟨⟨S⟩, rfl⟩ := nerveEquiv.symm.surjective k₀
  -- the starts are elements at the subalgebra with one image
  have hstart : ∀ m ∈ M, ∃ a : G.obj (CommAlgCat.of k S.1),
      m = nerveEquiv.symm (F.elementsMk (subRed A S) a) ∧
        G.map (CommAlgCat.ofHom S.1.val) a = g := by
    intro m hm
    obtain ⟨E, hE⟩ := hMy m hm
    obtain ⟨e, rfl⟩ := nerveEquiv.symm.surjective m
    obtain ⟨B, a⟩ := e
    have hE' : (nerveMap (CategoryOfElements.π F)).app _ E.edge =
        ComposableArrows.mk₁ (subLeg A S) := hE.trans (homotopyEdge_subCocone A S)
    obtain rfl : B = subRed A S := by
      have h₁ := congrArg ((nerve (RedAlg k)).δ 1) hE'
      rw [← SSet.δ_naturality_apply, E.src_eq] at h₁
      exact nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl).trans
        (h₁.trans (nerve.edgeMk (subLeg A S)).src_eq))
    exact ⟨a, rfl, eq_of_elements_edge (F := F) E hE'⟩
  choose a hma hag using hstart
  -- a later subalgebra with one element mapping to `g` and to which all starts map
  have hleg : ∀ {S T : FGSubalgebra A} (h : S ≤ T) (c : G.obj (CommAlgCat.of k S.1)),
      G.map (CommAlgCat.ofHom T.1.val) (G.map ((diagram A).map (homOfLE h)) c) =
        G.map (CommAlgCat.ofHom S.1.val) c := fun h c =>
    (Functor.map_comp_apply G _ _ c).symm
  have hincl : ∀ {S T U : FGSubalgebra A} (h : S ≤ T) (h' : T ≤ U)
      (c : G.obj (CommAlgCat.of k S.1)),
      G.map ((diagram A).map (homOfLE h')) (G.map ((diagram A).map (homOfLE h)) c) =
        G.map ((diagram A).map (homOfLE (h.trans h'))) c := fun h h' c =>
    (Functor.map_comp_apply G _ _ c).symm
  have key : ∃ (T : FGSubalgebra A) (h : S ≤ T) (b : G.obj (CommAlgCat.of k T.1)),
      G.map (CommAlgCat.ofHom T.1.val) b = g ∧
        ∀ m (hm : m ∈ M), G.map ((diagram A).map (homOfLE h)) (a m hm) = b := by
    obtain ⟨S₀, a₀, ha₀⟩ := hsurj g
    obtain ⟨U, hSU, hS₀U⟩ := exists_ge_ge S S₀
    have hp : ∀ m : M, ∃ (T : FGSubalgebra A) (h : U ≤ T),
        G.map ((diagram A).map (homOfLE h)) (G.map ((diagram A).map (homOfLE hSU)) (a m.1 m.2)) =
          G.map ((diagram A).map (homOfLE h)) (G.map ((diagram A).map (homOfLE hS₀U)) a₀) := by
      intro m
      exact hinj U _ _ ((hleg _ _).trans ((hag m.1 m.2).trans ((hleg _ _).trans ha₀).symm))
    choose T hUT hT using hp
    have := hM.to_subtype
    obtain ⟨W, hW⟩ := Finite.exists_le T
    obtain ⟨V, hVW, hVU⟩ := exists_ge_ge W U
    refine ⟨V, hSU.trans hVU, G.map ((diagram A).map (homOfLE (hS₀U.trans hVU))) a₀,
      (hleg _ _).trans ha₀, fun m hm => ?_⟩
    have hle : T ⟨m, hm⟩ ≤ V := (hW _).trans hVW
    have := congrArg (G.map ((diagram A).map (homOfLE hle))) (hT ⟨m, hm⟩)
    rwa [hincl, hincl, hincl, hincl] at this
  obtain ⟨T, hST, b, hb, hab⟩ := key
  refine ⟨_, subEdge A hST, nerveEquiv.symm (F.elementsMk (subRed A T) b),
    ⟨nerve.edgeMk (CategoryOfElements.homMk _ _ (subLeg A T) hb), ?_⟩, fun m hm => ?_⟩
  · rw [homotopyEdge_subCocone]
    exact ComposableArrows.ext₁ rfl rfl (by cat_disch)
  · rw [hma m hm]
    refine ⟨nerve.edgeMk (CategoryOfElements.homMk _ _ (subRedMap A hST) (hab m hm)), ?_⟩
    refine Eq.trans ?_ (ι₀_subCocone_subEdge A hST).symm
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end ReducedPoints

end
