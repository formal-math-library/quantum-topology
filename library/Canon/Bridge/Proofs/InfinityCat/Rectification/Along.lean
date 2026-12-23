/-
Slice-section elements pulled back along functors, natural in the functor.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Prism
import Canon.HigherCat.AlgGamma

/-!
# Slice sections along functors

For `p : C ⟶ nerve I` and a functor `G : A ⥤ I` a simplex of `sectionsAlong p G` is a chain in `A`
with a simplex with a slice section over its image.  Unlike the pullback of `p` itself this is
strictly functorial in `G`: a natural transformation acts by precomposition on the arrows out of
the vertices.  It maps by a trivial fibration onto every pullback of `p` along `G`, and, naturally
in `G`, to the relative nerve of `G ⋙ straighten p`.

## Main definitions and results

* `InfinityCat.Rectification.sectionsAlong`, `alongMap`, `alongFunctor`.
* `InfinityCat.Rectification.exists_trivialFibration_sectionsAlong`.
* `InfinityCat.Rectification.alongToRelativeNerve`, `alongMap_alongToRelativeNerve`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I} {A : Type u}
  [Category.{0} A] {G G' G'' : A ⥤ I}

variable (p G) in
/-- Chains in `A` with simplices with slice sections over their images. -/
def sectionsAlong : (nerve A ⊗ elements p).Subcomplex :=
  eqLocus (fst _ _ ≫ nerveMap G) (snd _ _ ≫ elementsBase p)

variable (p G) in
/-- The chain in `A`. -/
def alongBase : (sectionsAlong p G : SSet.{u}) ⟶ nerve A :=
  (sectionsAlong p G).ι ≫ fst _ _

variable (p G) in
/-- The simplex with a slice section. -/
def alongElements : (sectionsAlong p G : SSet.{u}) ⟶ elements p :=
  (sectionsAlong p G).ι ≫ snd _ _

/-- The simplex with a slice section lies over the image of the chain. -/
theorem alongElements_elementsBase :
    alongElements p G ≫ elementsBase p = alongBase p G ≫ nerveMap G :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2.symm)

variable (p G) in
/-- Slice sections along `G` are the pullback of the simplices with slice sections. -/
theorem isPullback_alongElements :
    IsPullback (alongElements p G) (alongBase p G) (elementsBase p) (nerveMap G) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk alongElements_elementsBase
    (fun s ↦ Subcomplex.lift (lift s.snd s.fst) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m h₁ h₂ ↦ ?_)
  · rintro Δ _ ⟨x, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition Δ) x).symm
  · rfl
  · rfl
  · refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
    exact Prod.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app h₂ Δ) x :))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ) x :))

variable (p G) in
/-- The value at the identities of slice sections along `G`. -/
def alongToTotal : (sectionsAlong p G : SSet.{u}) ⟶ C :=
  alongElements p G ≫ elementsToTotal p

/-- The value at the identities lies over the image of the chain. -/
theorem alongToTotal_comp : alongToTotal p G ≫ p = alongBase p G ≫ nerveMap G := by
  rw [alongToTotal, Category.assoc, elementsToTotal_comp, alongElements_elementsBase]

/-- For a coCartesian fibration slice sections along `G` map by a trivial fibration onto a
pullback of it along `G`, by the values at the identities. -/
theorem exists_trivialFibration_sectionsAlong (hp : IsCoCartesianFibration p) {Y : SSet.{u}}
    {t : Y ⟶ C} {π : Y ⟶ nerve A} (sq : IsPullback t π p (nerveMap G)) :
    ∃ e : (sectionsAlong p G : SSet.{u}) ⟶ Y, e ≫ π = alongBase p G ∧
      e ≫ t = alongToTotal p G ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp e := by
  refine ⟨sq.lift _ _ alongToTotal_comp, sq.lift_snd _ _ _, sq.lift_fst _ _ _, ?_⟩
  have big : IsPullback (alongElements p G) (sq.lift _ _ alongToTotal_comp ≫ π)
      (elementsToTotal p ≫ p) (nerveMap G) := by
    rw [sq.lift_snd, elementsToTotal_comp]
    exact isPullback_alongElements p G
  exact MorphismProperty.of_isPullback
    (IsPullback.of_bot big (sq.lift_fst _ _ alongToTotal_comp).symm sq)
    (rlp_elementsToTotal hp)

/-- The image of a chain in `A`. -/
abbrev imageComp (G : A ⥤ I) {k : ℕ} (t : ComposableArrows A k) : ComposableArrows I k :=
  t ⋙ G

/-- The image of a chain in `A` as a map to the nerve. -/
abbrev imageChain (G : A ⥤ I) {k : ℕ} (t : ComposableArrows A k) :
    (Δ[k] : SSet.{u}) ⟶ nerve I :=
  SSet.yonedaEquiv.symm (show (nerve I) _⦋k⦌ from imageComp G t)

/-- The slice section of a simplex along `G`, on the arrows out of the image of its chain. -/
def alongSect {Δ : SimplexCategoryᵒᵖ} (z : (sectionsAlong p G : SSet.{u}).obj Δ) :
    (arrOver (imageChain G z.1.1) : SSet.{u}) ⟶ C :=
  arrMap (𝟙 _) ((Category.id_comp _).trans
    (congrArg (fun b ↦ SSet.yonedaEquiv.symm b) z.2.symm)) ≫ z.1.2.sect

/-- The slice section of a simplex along `G` is one. -/
theorem isSliceSection_alongSect {Δ : SimplexCategoryᵒᵖ}
    (z : (sectionsAlong p G : SSet.{u}).obj Δ) :
    IsSliceSection p (imageChain G z.1.1)
      (alongSect z) :=
  z.1.2.isSection.arrMap _

/-- A transformation moves the sources of arrows out of a chain in the image of its target to
those out of its image under its source. -/
def shiftSources (α : G ⟶ G') {k : ℕ} (t : ComposableArrows A k) {Δ : SimplexCategoryᵒᵖ}
    (x : (Δ[k] : SSet.{u}).obj Δ) (c : ComposableArrows (Arrow I) Δ.unop.len)
    (h : (imageChain G' t).app Δ x = c ⋙ Arrow.leftFunc) :
    (show ComposableArrows I Δ.unop.len from
      (imageComp G t).whiskerLeft (stdSimplex.objEquiv x).toOrderHom.monotone.functor) ⟶
      c ⋙ Arrow.leftFunc where
  app l := α.app (t.obj ((stdSimplex.objEquiv x).toOrderHom l)) ≫
    eqToHom (Functor.congr_obj h l)
  naturality l l' g := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom _) (α.naturality _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (α.app _ ≫ ·) ?_).trans
        (Category.assoc _ _ _).symm)))
    exact eqToHom_naturality h g

/-- Arrows out of the image of a chain under the target of a transformation give arrows out of
its image under the source. -/
def shift (α : G ⟶ G') {k : ℕ} (t : ComposableArrows A k) :
    (arrOver (imageChain G' t) : SSet.{u}) ⟶
    (arrOver (imageChain G t) : SSet.{u}) where
  app _ := ↾fun z ↦ ⟨(z.1.1, reSource z.1.2 (shiftSources α t z.1.1 z.1.2 z.2)), rfl⟩
  naturality _ _ _ := rfl

/-- The arrows of a shifted chain. -/
theorem shift_hom (α : G ⟶ G') {k : ℕ} (t : ComposableArrows A k) {Δ : SimplexCategoryᵒᵖ}
    (z : (arrOver (imageChain G' t) : SSet.{u}).obj Δ) (l : Fin (Δ.unop.len + 1)) :
    (((shift α t).app Δ z).1.2.obj l).hom =
      (α.app (t.obj ((stdSimplex.objEquiv z.1.1).toOrderHom l)) ≫
        eqToHom (Functor.congr_obj (show (imageChain G' t).app Δ z.1.1 = _ from z.2) l)) ≫
          (z.1.2.obj l).hom :=
  rfl

/-- Moving the sources keeps slice sections. -/
theorem IsSliceSection.shift (α : G ⟶ G') {k : ℕ} (t : ComposableArrows A k)
    {s : (arrOver (imageChain G t) : SSet.{u}) ⟶ C} (hs : IsSliceSection p _ s) :
    IsSliceSection p _ (Rectification.shift α t ≫ s) :=
  ⟨(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hs.1), fun _ ⟨v, hv⟩ ↦ hs.2 _ ⟨v, hv⟩⟩

/-- The action of a transformation on simplices with slice sections along functors. -/
def alongMapApp (α : G ⟶ G') {Δ : SimplexCategoryᵒᵖ}
    (z : (sectionsAlong p G : SSet.{u}).obj Δ) : (sectionsAlong p G' : SSet.{u}).obj Δ :=
  ⟨(z.1.1, { base := z.1.1 ⋙ G'
             sect := shift α z.1.1 ≫ alongSect z
             isSection := (isSliceSection_alongSect z).shift α z.1.1 }), rfl⟩

/-- Simplices along a functor agree when their chains and values do. -/
theorem along_ext {Δ : SimplexCategoryᵒᵖ} {z z' : (sectionsAlong p G : SSet.{u}).obj Δ}
    (h : z.1.1 = z'.1.1)
    (h' : ∀ Δ' (w : ((Δ[Δ.unop.len] : SSet.{u}) ⊗ nerve (Arrow I)).obj Δ') (hs ht),
      z.1.2.sect.app Δ' ⟨w, hs⟩ = z'.1.2.sect.app Δ' ⟨w, ht⟩) : z = z' :=
  Subtype.ext (Prod.ext h (SectionSimplex.ext'
    (z.2.symm.trans ((congrArg (fun t ↦ (nerveMap G).app Δ t) h).trans z'.2)) h'))

variable (p) in
/-- The map of slice sections along functors given by a transformation. -/
def alongMap (α : G ⟶ G') :
    (sectionsAlong p G : SSet.{u}) ⟶ (sectionsAlong p G' : SSet.{u}) where
  app _ := ↾alongMapApp α
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine along_ext ?_ fun Δ' w hs ht ↦ ?_
    · rfl
    · exact congrArg (z.1.2.sect.app Δ') (Subtype.ext (Prod.ext rfl rfl))

/-- The map given by a transformation lies over the nerve of `A`. -/
theorem alongMap_alongBase (α : G ⟶ G') : alongMap p α ≫ alongBase p G' = alongBase p G :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

variable (p) in
/-- Slice sections along functors, as a functor of the functor. -/
def alongFunctor : (A ⥤ I) ⥤ SSet.{u} where
  obj G := (sectionsAlong p G : SSet.{u})
  map α := alongMap p α
  map_id G := NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine along_ext ?_ fun Δ' w hs ht ↦ ?_
    · rfl
    refine congrArg (z.1.2.sect.app Δ') (Subtype.ext (Prod.ext rfl ?_))
    refine chain_ext (hs : (imageChain G z.1.1).app Δ' w.1 = _) rfl fun l ↦ ?_
    refine (shift_hom (𝟙 G) z.1.1 ⟨w, hs⟩ l).trans ?_
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans
      (congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm))
  map_comp α β := NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine along_ext ?_ fun Δ' w hs ht ↦ ?_
    · exact Eq.trans (b := z.1.1) rfl rfl
    refine congrArg (z.1.2.sect.app Δ') (Subtype.ext (Prod.ext rfl ?_))
    refine chain_ext rfl rfl fun l ↦ ?_
    refine (shift_hom (α ≫ β) z.1.1 ⟨w, hs⟩ l).trans ?_
    refine Eq.trans ?_ (congrArg (eqToHom _ ≫ · ≫ eqToHom _)
      ((shift_hom α z.1.1 _ l).trans (congrArg (_ ≫ ·) (shift_hom β z.1.1 ⟨w, ht⟩ l)))).symm
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    simp only [NatTrans.comp_app, Category.assoc]
    exact (Category.assoc (α.app _) _ _).trans
      (congrArg (fun f ↦ f ≫ _) (Category.comp_id (α.app _))).symm)

variable (p G) in
/-- The comparison of slice sections along `G` with the relative nerve. -/
def alongToRelativeNerve :
    (sectionsAlong p G : SSet.{u}) ⟶ Canon.relativeNerve (G ⋙ straighten p) where
  app _ := ↾fun z ↦
    { base := z.1.1
      fibre := SectionSimplex.fibre
        { base := z.1.1 ⋙ G, sect := alongSect z, isSection := isSliceSection_alongSect z }
      compat := SectionSimplex.fibre_compat
        { base := z.1.1 ⋙ G, sect := alongSect z, isSection := isSliceSection_alongSect z } }
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    refine Subtype.ext (NatTrans.ext (funext fun Δ' ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_))
    exact congrArg (z.1.2.sect.app Δ') (Subtype.ext rfl)

/-- The comparison lies over the nerve of `A`. -/
theorem alongToRelativeNerve_base :
    alongToRelativeNerve p G ≫ relativeNerveBase (G ⋙ straighten p) = alongBase p G :=
  rfl

/-- The comparison is natural in the functor. -/
theorem alongMap_alongToRelativeNerve (α : G ⟶ G') :
    alongMap p α ≫ alongToRelativeNerve p G' = alongToRelativeNerve p G ≫
      Canon.RelativeNerve.mapNat (Functor.whiskerRight α (straighten p)) := by
  refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine Canon.RelativeNerve.Simplex.ext (Eq.trans (b := z.1.1) rfl rfl)
    (heq_of_eq (funext fun j ↦ ?_))
  refine Subtype.ext (NatTrans.ext (funext fun Δ' ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_))
  refine congrArg (z.1.2.sect.app Δ') (Subtype.ext (Prod.ext rfl ?_))
  refine chain_ext rfl rfl fun l ↦ ?_
  refine (shift_hom α z.1.1 _ l).trans ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (congrArg (· ≫ _) (Category.comp_id _)).trans ?_
  show α.app _ ≫ G'.map _ ≫ _ = G.map _ ≫ α.app _ ≫ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (α.naturality _).symm).trans (Category.assoc _ _ _))

end

end InfinityCat.Rectification
