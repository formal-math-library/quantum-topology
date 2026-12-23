import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Setting
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.SpanDiagram.DiagonalSections

/-!
# Sheaves on constant tuples as families over the simplex category

Along the cut functor, the sheaves on the constant tuples of a perfect stack `Y` over `S` act on
the maps out of an object of `Δᵒᵖ` with values in the monoidal infinity-category of sheaves on
`Y`, compatibly with maps of objects and with pullback.  A natural transformation of functors of
`Δᵒᵖ` gives a family of edges of patterns for them.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.underHomotopy`: the edges of patterns of a natural transformation.
* `FieldTheoryResults.SurfaceTFT.constantAt`, `FieldTheoryResults.SurfaceTFT.deltaAction`.
* `FieldTheoryResults.SurfaceTFT.deltaAction_map`, `FieldTheoryResults.SurfaceTFT.deltaAction_pullback`,
  `FieldTheoryResults.SurfaceTFT.isCoCartesianEdge_deltaAction`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

section Patterns

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}

/-- The edges of patterns of a natural transformation: at a map out of `X`, the edge between the
images of this map under the two functors. -/
abbrev underHomotopy (β : F ⟶ G) (X : C) :
    nerve (Under X) ⊗ Δ[1] ⟶ nerve (Under (F.obj X)) :=
  nerveHomotopy (Under.postMap β)

/-- The homotopy of a transformation followed by the nerve of a functor. -/
theorem nerveHomotopy_nerveMap {C' D' : Type u} [Category.{0} C'] [Category.{0} D']
    {F' G' : C' ⥤ D'} (α : F ⟶ G) (α' : F' ⟶ G') (H : D ⥤ D') (K : C ⥤ C')
    (hF : F ⋙ H = K ⋙ F') (hG : G ⋙ H = K ⋙ G')
    (h : ∀ x, H.map (α.app x) =
      eqToHom (Functor.congr_obj hF x) ≫ α'.app (K.obj x) ≫ eqToHom (Functor.congr_obj hG x).symm) :
    nerveHomotopy α ≫ nerveMap H = nerveMap K ▷ Δ[1] ≫ nerveHomotopy α' := by
  have e : transformationFunctor α ⋙ H = (𝟭 (Fin 2)).prod K ⋙ transformationFunctor α' := by
    have ho : ∀ p : Fin 2 × C, (transformationFunctor α ⋙ H).obj p =
        ((𝟭 (Fin 2)).prod K ⋙ transformationFunctor α').obj p := fun ⟨t, x⟩ => by
      fin_cases t
      · exact Functor.congr_obj hF x
      · exact Functor.congr_obj hG x
    refine CategoryTheory.Functor.ext ho ?_
    rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨f, g⟩
    have eF : H.map (F.map g) = eqToHom (Functor.congr_obj hF x) ≫ F'.map (K.map g) ≫
        eqToHom (Functor.congr_obj hF x').symm := Functor.congr_hom hF g
    have eG : H.map (G.map g) = eqToHom (Functor.congr_obj hG x) ≫ G'.map (K.map g) ≫
        eqToHom (Functor.congr_obj hG x').symm := Functor.congr_hom hG g
    match t, t', f with
    | 0, 0, f =>
      change H.map (𝟙 _ ≫ F.map g) = _ ≫ (𝟙 _ ≫ F'.map (K.map g)) ≫ _
      simp [eF]
      rfl
    | 0, 1, f =>
      change H.map (α.app x ≫ G.map g) = _ ≫ (α'.app _ ≫ G'.map (K.map g)) ≫ _
      simp [eG, h]
      exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
    | 1, 0, f => exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    | 1, 1, f =>
      change H.map (𝟙 _ ≫ G.map g) = _ ≫ (𝟙 _ ≫ G'.map (K.map g)) ≫ _
      simp [eG]
      rfl
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact congrArg ((SimplexCategory.toCat.map (stdSimplex.objEquiv z.2)).toFunctor.prod' z.1 ⋙ ·) e

/-- The edges of patterns lie over the homotopy of the transformation. -/
theorem underHomotopy_forget (β : F ⟶ G) (X : C) :
    underHomotopy β X ≫ nerveMap (Under.forget (F.obj X)) =
      nerveMap (Under.forget X) ▷ Δ[1] ≫ nerveHomotopy β :=
  nerveHomotopy_nerveMap _ β _ _ rfl rfl fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edges of patterns are natural in the object. -/
theorem underHomotopy_map (β : F ⟶ G) {X Y : C} (f : X ⟶ Y) :
    underHomotopy β Y ≫ nerveMap (Under.map (F.map f)) =
      nerveMap (Under.map f) ▷ Δ[1] ≫ underHomotopy β X := by
  have under : ∀ {P Q P' Q' : Under (F.obj X)} (_ : P = P') (_ : Q = Q') (w : P ⟶ Q) (w' : P' ⟶ Q'),
      HEq w.right w'.right → HEq w w' := by
    rintro P Q _ _ rfl rfl w w' h
    exact heq_of_eq (Under.UnderMorphism.ext (eq_of_heq h))
  have e₀ : ∀ A : Under Y, (Under.post F ⋙ Under.map (F.map f)).obj A =
      (Under.map f ⋙ Under.post F).obj A := fun A => congrArg Under.mk (F.map_comp _ _).symm
  have e₁ : ∀ A : Under Y, ((Under.post G ⋙ Under.map (β.app Y)) ⋙ Under.map (F.map f)).obj A =
      (Under.map f ⋙ Under.post G ⋙ Under.map (β.app X)).obj A := fun A => congrArg Under.mk (by
    change F.map f ≫ β.app Y ≫ G.map A.hom = β.app X ≫ G.map (f ≫ A.hom)
    rw [β.naturality_assoc, G.map_comp])
  exact nerveHomotopy_nerveMap _ _ _ _
    (CategoryTheory.Functor.hext e₀ fun A B g => under (e₀ A) (e₀ B) _ _ HEq.rfl)
    (CategoryTheory.Functor.hext e₁ fun A B g => under (e₁ A) (e₁ B) _ _ HEq.rfl)
    fun A => (conj_eqToHom_iff_heq _ _ (e₀ A) (e₁ A)).2 (under (e₀ A) (e₁ A) _ _ HEq.rfl)

end Patterns

/-- Two squares of actions composed. -/
theorem whiskered_square {A A' U U' V V' Z : SSet.{u}} {R : A ⟶ A'} {p : U' ⟶ V'} {p' : U ⟶ V}
    {h : U' ⟶ U} {h' : V' ⟶ V} {c : A' ⊗ V' ⟶ Z} {c' : A ⊗ V ⟶ Z}
    (hc : R ▷ V' ≫ c = A ◁ h' ≫ c') (hp : p ≫ h' = h ≫ p') :
    R ▷ U' ≫ A' ◁ p ≫ c = A ◁ h ≫ A ◁ p' ≫ c' := by
  rw [← MonoidalCategory.whisker_exchange_assoc, hc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp,
    MonoidalCategory.whiskerLeft_comp_assoc]

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The constant tuples of a perfect stack on the pointed sets of the universe of the simplices. -/
abbrev constantAt (Y : PerfectOver S) : FinPtd.{u + 1} ⥤ PointedTuple (PerfectOver S) :=
  FinPtd.changeUniverse.{u + 2, u + 1} ⋙ everywhere Y

/-- The pullback along a map of stacks, on constant tuples. -/
abbrev constantPullback {Y' Y : PerfectOver S} (g : Y' ⟶ Y) (d : FinPtd.{u + 1}) :
    (constantAt Y).obj d ⟶ (constantAt Y').obj d :=
  (PointedTuple.constant d.card).map g.op

/-- The sheaves on a constant tuple move as sections along the maps of positions. -/
theorem sheaves_map_constantAt (Y : PerfectOver S) {d d' : FinPtd.{u + 1}} (g : d ⟶ d') :
    (sheaves S).map ((constantAt Y).map g) =
      (tupleSections (simplicialModuleFamilyProj k)).map
        ((constantTuples ((simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y))).map g) :=
  congrArg (tupleSections (simplicialModuleFamilyProj k)).map
    (Hom.ext' rfl fun _ _ _ _ => ((simplicialPointsOver k).congr_map
      ((PerfectOver.forget S).map_id Y)).trans ((simplicialPointsOver k).map_id _))

/-- The sheaves on the constant tuple at an object of `Δᵒᵖ`. -/
abbrev deltaSheaves (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ) : SSet.{u + 1} :=
  (sheaves S).obj ((constantAt Y).obj ((DeltaN.cut 1).obj a))

/-- The action of the sheaves on a constant tuple on the maps out of an object of `Δᵒᵖ`, with
values in the monoidal infinity-category of sheaves on the stack. -/
def deltaAction (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ) :
    deltaSheaves Y a ⊗ nerve (Under a) ⟶
      associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj Y)) :=
  pullback.lift
    (deltaSheaves Y a ◁ nerveMap (Under.post (DeltaN.cut 1)) ≫
      constantSections ((simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y))
        (simplicialModuleFamilyProj k) ((DeltaN.cut 1).obj a))
    (snd _ _ ≫ nerveMap (Under.forget a))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (constantSections_proj
      ((simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y))
      (simplicialModuleFamilyProj k) ((DeltaN.cut 1).obj a))).trans
        ((whiskerLeft_snd_assoc _ _ _).trans (Category.assoc _ _ _).symm)))

/-- The action lies over the maps. -/
theorem deltaAction_proj (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ) :
    deltaAction Y a ≫ associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y)) =
      snd _ _ ≫ nerveMap (Under.forget a) :=
  pullback.lift_snd _ _ _

/-- **The action is natural in the object.** -/
theorem deltaAction_map (Y : PerfectOver S) {a b : (DeltaN.{u + 1} 1)ᵒᵖ} (g : a ⟶ b) :
    (sheaves S).map ((constantAt Y).map ((DeltaN.cut 1).map g)) ▷ nerve (Under b) ≫
        deltaAction Y b =
      deltaSheaves Y a ◁ nerveMap (Under.map g) ≫ deltaAction Y a := by
  let P := (simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y)
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
      (Category.assoc _ _ _).symm)
    have hg : nerveMap (Under.post (DeltaN.cut.{u + 1} 1)) ≫
        nerveMap (Under.map ((DeltaN.cut 1).map g)) =
          nerveMap (Under.map g) ≫ nerveMap (Under.post (DeltaN.cut 1)) := by
      change nerveMap (Under.post (DeltaN.cut 1) ⋙ Under.map ((DeltaN.cut 1).map g)) =
        nerveMap (Under.map g ⋙ Under.post (DeltaN.cut 1))
      refine congrArg nerveMap ?_
      have under : ∀ {d : FinPtd.{u + 1}} {P Q P' Q' : Under d} (_ : P = P') (_ : Q = Q')
          (w : P ⟶ Q) (w' : P' ⟶ Q'), HEq w.right w'.right → HEq w w' := by
        rintro d P Q _ _ rfl rfl w w' h
        exact heq_of_eq (Under.UnderMorphism.ext (eq_of_heq h))
      exact CategoryTheory.Functor.hext (fun A => congrArg Under.mk
          ((DeltaN.cut 1).map_comp _ _).symm)
        fun A B f => under (congrArg Under.mk ((DeltaN.cut 1).map_comp _ _).symm)
          (congrArg Under.mk ((DeltaN.cut 1).map_comp _ _).symm) _ _ HEq.rfl
    exact whiskered_square ((congrArg (fun r => r ▷ _ ≫ _) (sheaves_map_constantAt Y _)).trans
      (constantSections_map P (simplicialModuleFamilyProj k) ((DeltaN.cut 1).map g))) hg
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaAction_proj Y b)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (deltaAction_proj Y a)).symm.trans
      (Category.assoc _ _ _).symm)
    refine (whiskerRight_snd_assoc _ _ _).trans (Eq.trans ?_ (whiskerLeft_snd_assoc _ _ _).symm)
    rfl

/-- **The action commutes with pullback.** -/
theorem deltaAction_pullback {Y' Y : PerfectOver S} (g : Y' ⟶ Y) (a : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (sheaves S).map (constantPullback g ((DeltaN.cut 1).obj a)) ▷ nerve (Under a) ≫
        deltaAction Y' a =
      deltaAction Y a ≫ qcMonoidalPullback ((PerfectOver.forget S).map g) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
      (Category.assoc _ _ _).symm)
    refine (MonoidalCategory.whisker_exchange_assoc _ _ _).symm.trans ?_
    have hc : ∀ Z : Prestack k, constantSections ((simplicialPointsOver k).obj Z)
        (simplicialModuleFamilyProj k) ((DeltaN.cut 1).obj a) =
        spreadFamily (n := ((DeltaN.cut 1).obj a).card) (simplicialModuleFamilyProj k)
          ((simplicialPointsOver k).obj Z) (𝟙 (nerve (Under ((DeltaN.cut 1).obj a)))) := fun Z =>
      MarkedPair.sectionsAlong_congr rfl (Category.id_comp _).symm _ _
    have h := spreadFamily_natural ((PerfectOver.forget S).map g)
      (𝟙 (nerve (Under ((DeltaN.cut 1).obj a))))
    refine (congrArg (_ ≫ ·) (((congrArg (_ ≫ ·) (hc _)).trans h).trans
      (congrArg (· ≫ _) (hc _).symm))).trans ?_
    exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ qcPullback _)
      (pullback.lift_fst _ _ _).symm)).trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaAction_proj Y' a)).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (qcMonoidalPullback_proj _)).symm.trans
      (Category.assoc _ _ _).symm)
    exact (whiskerRight_snd_assoc _ _ _).trans (deltaAction_proj Y a).symm

/-- **Invertible sheaves move along every map to coCartesian edges.** -/
theorem isCoCartesianEdge_deltaAction (Y : PerfectOver S) (a : (DeltaN.{u + 1} 1)ᵒᵖ)
    (x : (deltaSheaves Y a) _⦋1⦌) (v : (nerve (Under a)) _⦋1⦌)
    (hx : (deltaSheaves Y a).IsInvertibleEdge x) :
    IsCoCartesianEdge (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y)))
      ((deltaAction Y a).app _ (x, v)) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have e : deltaAction Y a ≫ pullback.fst _ _ =
      deltaSheaves Y a ◁ nerveMap (Under.post (DeltaN.cut 1)) ≫
        constantSections ((simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y))
          (simplicialModuleFamilyProj k) ((DeltaN.cut 1).obj a) := pullback.lift_fst _ _ _
  refine (congrArg (IsCoCartesianEdge _) (ConcreteCategory.congr_hom (NatTrans.congr_app e _)
    (show (deltaSheaves Y a ⊗ nerve (Under a) : SSet.{u + 1}) _⦋1⦌ from (x, v)))).mpr ?_
  exact isCoCartesianEdge_constantSections
    ((simplicialPointsOver k).obj ((PerfectOver.forget S).obj Y))
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1 _ x _ hx

end FieldTheoryResults.SurfaceTFT

end
