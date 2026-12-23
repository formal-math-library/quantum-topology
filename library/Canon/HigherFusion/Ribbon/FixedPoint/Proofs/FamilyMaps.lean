import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FrameFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.PartialDiagram
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FirstVertex
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Canon.Lemmas.Links3.Proofs.SimplicialSet.InjectivelyFibrant

/-!
# Families of maps of diagrams over simplices

Let `A` and `N` be diagrams of simplicial sets on the elements of a diagram `P` on boxes.  The maps
from `A` to `N` over the elements with an operator from their parameters to a simplex form a
simplicial set.  With the homotopies between such maps it is one row of a bisimplicial set.  The
rows have the same homotopy type when `N` is injectively fibrant.

## Main definitions

* `Supplements.operatorsOver P p`: the elements of `P` with an operator to the simplex `p`.
* `Supplements.familyMaps A N`: the families of maps over the simplices.
* `Supplements.familyMapSpaces A N`: the bisimplicial set of their homotopies.
* `Supplements.frameMaps A N`: the families of maps of diagrams on boxes, over families of frames.

## Main results

* `Supplements.familyMaps.rlp_monomorphisms_precomp`: restriction along a monomorphism that is a
  weak equivalence is a trivial fibration.
* `Supplements.isWeakEquivalence_familyMapSpaces_flip_map`: the rows have the same homotopy type.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

section Extension

variable {C : Type} [SmallCategory C] {Q : C ⥤ Type} (U : Subfunctor Q)
  {A B N : Q.Elements ⥤ SSet.{0}}

open Classical in
/-- Maps to an injectively fibrant diagram on elements extend along monomorphisms that are weak
equivalences, with a given extension on a part of the elements. -/
theorem exists_extension_of_part (hN : IsInjectivelyFibrant N) (i : A ⟶ B) [Mono i]
    (hi : ∀ x, IsWeakEquivalence (i.app x))
    (u : CategoryOfElements.map U.ι ⋙ B ⟶ CategoryOfElements.map U.ι ⋙ N) (v : A ⟶ N)
    (h : Functor.whiskerLeft (CategoryOfElements.map U.ι) i ≫ u =
      Functor.whiskerLeft (CategoryOfElements.map U.ι) v) :
    ∃ w : B ⟶ N, Functor.whiskerLeft (CategoryOfElements.map U.ι) w = u ∧ i ≫ w = v := by
  let P (x : Q.Elements) : Prop := x.2 ∈ U.obj x.1
  let part (x : Q.Elements) (hx : P x) : U.toFunctor.Elements := ⟨x.1, ⟨x.2, hx⟩⟩
  have hP {x y : Q.Elements} (f : x ⟶ y) (hx : P x) : P y := by
    change y.2 ∈ _
    rw [← f.2]
    exact U.map f.1 hx
  let S (x : Q.Elements) : (B.obj x).Subcomplex :=
    { obj m := {b | P x ∨ ∃ a, (i.app x).app m a = b}
      map {m m'} θ b hb := hb.imp id fun ⟨a, ha⟩ => ⟨(A.obj x).map θ a, by
        rw [NatTrans.naturality_apply, ha]⟩ }
  have hS {x y : Q.Elements} (g : x ⟶ y) : S x ≤ (S y).preimage (B.map g) :=
    fun m b hb => hb.imp (hP g) fun ⟨a, ha⟩ => ⟨(A.map g).app m a,
      (congrArg (fun t => t.app m a) (i.naturality g)).trans (congrArg ((B.map g).app m) ha)⟩
  have hSw (x : Q.Elements) : IsWeakEquivalence (S x).ι := by
    by_cases hx : P x
    · have (m : SimplexCategoryᵒᵖ) : IsIso ((S x).ι.app m) :=
        (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun b => ⟨⟨b, .inl hx⟩, rfl⟩⟩
      have : IsIso (S x).ι := NatIso.isIso_of_isIso_app _
      exact isWeakEquivalence_of_isIso _
    · have e : S x = SSet.Subcomplex.range (i.app x) := by
        ext m b
        exact ⟨fun hb => hb.resolve_left hx, .inr⟩
      rw [e]
      exact (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange (i.app x))).of_comp_left
        ((SSet.Subcomplex.toRange_ι (i.app x)).symm ▸ hi x)
  let φ (x : Q.Elements) (m : SimplexCategoryᵒᵖ) (b : (S x : SSet.{0}).obj m) : (N.obj x).obj m :=
    if hx : P x then (u.app (part x hx)).app m b.1 else
      (v.app x).app m (b.2.resolve_left hx).choose
  have hφ (x : Q.Elements) (m : SimplexCategoryᵒᵖ) (a : (A.obj x).obj m) :
      φ x m ⟨(i.app x).app m a, .inr ⟨a, rfl⟩⟩ = (v.app x).app m a := by
    by_cases hx : P x
    · refine (dif_pos hx).trans ?_
      exact congrArg (fun t => (t.app (part x hx)).app m a) h
    · refine (dif_neg hx).trans (congrArg ((v.app x).app m) ?_)
      exact (mono_iff_injective ((i.app x).app m)).1 inferInstance
        (Exists.choose_spec (p := fun a' => (i.app x).app m a' = (i.app x).app m a) ⟨a, rfl⟩)
  obtain ⟨w, hw⟩ := hN (subdiagram.ι hS) hSw
    { app x :=
        { app m := ↾φ x m
          naturality m m' θ := ConcreteCategory.hom_ext _ _ fun b => by
            obtain ⟨b, hb⟩ := b
            by_cases hx : P x
            · refine (dif_pos hx).trans (Eq.trans ?_ (congrArg ((N.obj x).map θ) (dif_pos hx)).symm)
              exact NatTrans.naturality_apply (u.app (part x hx)) θ b
            · obtain ⟨a, rfl⟩ := hb.resolve_left hx
              refine Eq.trans ?_ (congrArg ((N.obj x).map θ) (hφ x m a)).symm
              refine Eq.trans ?_ ((hφ x m' ((A.obj x).map θ a)).trans
                (NatTrans.naturality_apply (v.app x) θ a))
              refine congrArg (φ x m') (Subtype.ext ?_)
              exact (NatTrans.naturality_apply (i.app x) θ a).symm }
      naturality x y g := NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun b => by
        obtain ⟨b, hb⟩ := b
        by_cases hx : P x
        · refine (dif_pos (hP g hx)).trans
            (Eq.trans ?_ (congrArg ((N.map g).app m) (dif_pos hx)).symm)
          exact congrArg (fun t => t.app m b) (u.naturality
            (show part x hx ⟶ part y (hP g hx) from ⟨g.1, Subtype.ext g.2⟩))
        · obtain ⟨a, rfl⟩ := hb.resolve_left hx
          refine Eq.trans ?_ (congrArg ((N.map g).app m) (hφ x m a)).symm
          refine Eq.trans ?_ ((hφ y m ((A.map g).app m a)).trans
            (congrArg (fun t => t.app m a) (v.naturality g)))
          exact congrArg (φ y m)
            (Subtype.ext (congrArg (fun t => t.app m a) (i.naturality g)).symm) }
  refine ⟨w, NatTrans.ext <| funext fun x => NatTrans.ext <| funext fun m =>
    ConcreteCategory.hom_ext _ _ fun b => ?_, NatTrans.ext <| funext fun x => NatTrans.ext <|
    funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_⟩
  · refine (congrArg (fun t => (t.app ((CategoryOfElements.map U.ι).obj x)).app m
      ⟨b, .inl x.2.2⟩) hw).trans (dif_pos x.2.2)
  · exact (congrArg (fun t => (t.app x).app m ⟨(i.app x).app m a, .inr ⟨a, rfl⟩⟩) hw).trans
      (hφ x m a)

end Extension

/-! ### The families of maps -/

/-- The elements of a diagram on boxes with an operator from their parameters to a simplex. -/
def operatorsOver (P : PictureCellᵒᵖ ⥤ Type) (p : SimplexCategory) : PictureCellᵒᵖ ⥤ Type where
  obj J := P.obj J × (Fin (J.unop.cell.dim + 1) →o Fin (p.len + 1))
  map f := ↾fun x => (P.map f x.1, x.2.comp (Picture.tube f.unop).param)
  map_id J := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (P.map_id_apply J x.1) rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (P.map_comp_apply f g x.1) rfl

variable {P : PictureCellᵒᵖ ⥤ Type} {p q : SimplexCategory}

namespace operatorsOver

variable (P)

/-- An operator of simplices acts on the operators to them. -/
def map (θ : p ⟶ q) : operatorsOver P p ⟶ operatorsOver P q where
  app _ := ↾fun x => (x.1, θ.toOrderHom.comp x.2)

/-- Forget the operator. -/
def fst (p : SimplexCategory) : operatorsOver P p ⟶ P where
  app _ := ↾fun x => x.1

end operatorsOver

variable {A A' N : P.Elements ⥤ SSet.{0}}

/-- A diagram on the elements of `P`, over the elements with an operator to a simplex. -/
abbrev overOperators (A : P.Elements ⥤ SSet.{0}) (p : SimplexCategory) :
    (operatorsOver P p).Elements ⥤ SSet.{0} :=
  CategoryOfElements.map (operatorsOver.fst P p) ⋙ A

/-- The families of maps from one diagram to another over the simplices. -/
def familyMaps (A N : P.Elements ⥤ SSet.{0}) : SSet.{0} where
  obj p := overOperators A p.unop ⟶ overOperators N p.unop
  map θ := ↾fun φ => Functor.whiskerLeft (CategoryOfElements.map (operatorsOver.map P θ.unop)) φ

/-- The spaces of maps from one diagram to another over the simplices. -/
def familyMapSpaces (A N : P.Elements ⥤ SSet.{0}) : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj p := Canon.mapSpace (overOperators A p.unop) (overOperators N p.unop)
  map θ :=
    { app l := ↾fun φ =>
        Functor.whiskerLeft (CategoryOfElements.map (operatorsOver.map P θ.unop)) φ }

namespace familyMaps

/-- Families of maps restrict along maps of diagrams. -/
def precomp (i : A ⟶ A') (N : P.Elements ⥤ SSet.{0}) : familyMaps A' N ⟶ familyMaps A N where
  app _ := ↾fun φ => Functor.whiskerLeft _ i ≫ φ

/-- The map at an element with an operator. -/
abbrev eval {p : SimplexCategoryᵒᵖ} (φ : (familyMaps A N).obj p) {J : PictureCellᵒᵖ}
    (x : (operatorsOver P p.unop).obj J) :
    A.obj (P.elementsMk J x.1) ⟶ N.obj (P.elementsMk J x.1) :=
  NatTrans.app (F := overOperators A p.unop) (G := overOperators N p.unop) φ ⟨J, x⟩

theorem eval_map {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) (φ : (familyMaps A N).obj p)
    {J : PictureCellᵒᵖ} (x : (operatorsOver P q.unop).obj J) :
    eval ((familyMaps A N).map θ φ) x = eval φ (x.1, θ.unop.toOrderHom.comp x.2) :=
  rfl

end familyMaps

/-! ### Families over a part of a simplex -/

section Part

variable {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex)

variable (P n) in
/-- The simplex of an operator. -/
def operatorSimplex : operatorsOver P ⦋n⦌ ⟶ pictureParam.op ⋙ Δ[n] where
  app J := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk x.2)

variable (P) in
/-- The elements with an operator to a part of a simplex. -/
def partOver : Subfunctor (operatorsOver P ⦋n⦌) where
  obj J := {x | (operatorSimplex P n).app J x ∈ K.obj (pictureParam.op.obj J)}
  map t _ hx := by exact K.map (pictureParam.op.map t) hx

variable {K}

/-- An element with an operator to a simplex of the part. -/
def partOver.mk {m : SimplexCategoryᵒᵖ} (b : (K : SSet.{0}).obj m) {J : PictureCellᵒᵖ}
    (y : (operatorsOver P m.unop).obj J) : (partOver P K).toFunctor.Elements :=
  ⟨J, ⟨(y.1, (SSet.stdSimplex.objEquiv b.1).toOrderHom.comp y.2), K.map (Quiver.Hom.op
    (show pictureParam.obj J.unop ⟶ m.unop from SimplexCategory.Hom.mk y.2)) b.2⟩⟩

/-- A map from a part of a simplex to the families of maps is a map over the operators to it. -/
theorem exists_partMap (f : (K : SSet.{0}) ⟶ familyMaps A N) :
    ∃ u : CategoryOfElements.map (partOver P K).ι ⋙ overOperators A ⦋n⦌ ⟶
        CategoryOfElements.map (partOver P K).ι ⋙ overOperators N ⦋n⦌,
      ∀ {m : SimplexCategoryᵒᵖ} (b : (K : SSet.{0}).obj m) {J : PictureCellᵒᵖ}
        (y : (operatorsOver P m.unop).obj J),
          u.app (partOver.mk b y) = familyMaps.eval (f.app m b) y := by
  let s (x : (partOver P K).toFunctor.Elements) : (K : SSet.{0}).obj (pictureParam.op.obj x.1) :=
    ⟨_, x.2.2⟩
  -- the map at an element is a value of the simplex given by its operator
  let φ (x : (partOver P K).toFunctor.Elements) :
      A.obj (P.elementsMk x.1 x.2.1.1) ⟶ N.obj (P.elementsMk x.1 x.2.1.1) :=
    familyMaps.eval (f.app _ (s x)) (x.2.1.1, OrderHom.id)
  have hφ {m : SimplexCategoryᵒᵖ} (b : (K : SSet.{0}).obj m)
      (x : (partOver P K).toFunctor.Elements) (θ : m ⟶ pictureParam.op.obj x.1)
      (h : s x = (K : SSet.{0}).map θ b) :
      φ x = familyMaps.eval (f.app _ b) (x.2.1.1, θ.unop.toOrderHom.comp OrderHom.id) :=
    (congrArg (fun z => familyMaps.eval z (J := x.1) (x.2.1.1, OrderHom.id))
      ((congrArg (f.app _) h).trans (NatTrans.naturality_apply f θ b))).trans
        (familyMaps.eval_map θ (f.app _ b) (J := x.1) (x.2.1.1, OrderHom.id))
  refine ⟨{ app := φ
            naturality x y t := ?_ }, fun {m} b {J} y => ?_⟩
  · have h := hφ (s x) y (pictureParam.op.map t.1) (Subtype.ext (congrArg
      (fun z : (partOver P K).toFunctor.obj y.1 => (operatorSimplex P n).app y.1 z.1) t.2).symm)
    refine (congrArg (_ ≫ ·) h).trans ?_
    exact NatTrans.naturality (F := overOperators A _) (G := overOperators N _)
      (f.app _ (s x)) (X := ⟨x.1, (x.2.1.1, OrderHom.id)⟩) (Y := ⟨y.1, (y.2.1.1, _)⟩)
        ⟨t.1, Prod.ext (congrArg (fun z : (partOver P K).toFunctor.obj y.1 => z.1.1) t.2) rfl⟩
  · let θ : m ⟶ pictureParam.op.obj J := Quiver.Hom.op
      (show pictureParam.obj J.unop ⟶ m.unop from SimplexCategory.Hom.mk y.2)
    exact hφ b (partOver.mk b y) θ (Subtype.ext rfl)

end Part

/-- **Restriction of families of maps is a trivial fibration** along a monomorphism that is a weak
equivalence at every element, if the target is injectively fibrant. -/
theorem familyMaps.rlp_monomorphisms_precomp (hN : IsInjectivelyFibrant N) (i : A ⟶ A') [Mono i]
    (hi : ∀ x, IsWeakEquivalence (i.app x)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (precomp i N) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨u, hu⟩ := exists_partMap f
  let v : (familyMaps A N).obj (op ⦋n⦌) := SSet.yonedaEquiv g
  have hv {m : SimplexCategoryᵒᵖ} (b : (Δ[n] : SSet.{0}).obj m) :
      g.app m b = (familyMaps A N).map (SSet.stdSimplex.objEquiv b).op v :=
    (congrArg (fun t : Δ[n] ⟶ familyMaps A N => t.app m b)
      (SSet.yonedaEquiv.symm_apply_apply g)).symm
  have huv (x : (partOver P (SSet.boundary.{0} n)).toFunctor.Elements) :
      i.app _ ≫ u.app x = eval v x.2.1 := by
    let b : (SSet.boundary.{0} n : SSet.{0}).obj (pictureParam.op.obj x.1) := ⟨_, x.2.2⟩
    have h : eval (g.app _ b.1) (J := x.1) (x.2.1.1, OrderHom.id) = eval v x.2.1 := by
      rw [hv]
      exact eval_map (SSet.stdSimplex.objEquiv b.1).op v (J := x.1) (x.2.1.1, OrderHom.id)
    refine (congrArg (_ ≫ ·) (hu b (J := x.1) (x.2.1.1, OrderHom.id))).trans ?_
    exact (congrArg (fun t : ∂Δ[n].toSSet ⟶ familyMaps A N =>
      eval (t.app _ b) (J := x.1) (x.2.1.1, OrderHom.id)) sq.w).trans h
  let j := Functor.whiskerLeft (CategoryOfElements.map (operatorsOver.fst P ⦋n⦌)) i
  have (x : (operatorsOver P ⦋n⦌).Elements) : Mono (j.app x) := inferInstanceAs (Mono (i.app _))
  have : Mono j := NatTrans.mono_of_mono_app _
  obtain ⟨w, hw, hw'⟩ := exists_extension_of_part _ (isInjectivelyFibrant_elements hN) j
    (fun x => hi _) u v (NatTrans.ext (funext huv))
  refine ⟨⟨(SSet.yonedaEquiv (X := familyMaps A' N)).symm w, ?_, ?_⟩⟩
  · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun b =>
      NatTrans.ext <| funext fun ⟨J, y⟩ => 
        (congrArg (fun t => t.app (partOver.mk b y)) hw).trans (hu b y)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 hw')

/-- The rows of the spaces of maps over the simplices have the same homotopy type, if the target is
injectively fibrant. -/
theorem isWeakEquivalence_familyMapSpaces_flip_map (hN : IsInjectivelyFibrant N) (n : ℕ) :
    IsWeakEquivalence (X := (familyMapSpaces A N).flip.obj (op ⦋n⦌))
      (Y := (familyMapSpaces A N).flip.obj (op ⦋0⦌))
      ((familyMapSpaces A N).flip.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  have h := FurtherTheory.AnimatedEquivalence.anodyneExtensions_firstVertex.{0} n
  have : Mono (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  let i : A ⋙ tensorRight Δ[0] ⟶ A ⋙ tensorRight Δ[n] := Functor.whiskerLeft A
    ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)))
  have (x : P.Elements) : Mono (i.app x) :=
    ⟨fun g g' e => CartesianMonoidalCategory.hom_ext _ _
      (by simpa [i] using e =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))).1
        (by simpa [i] using e =≫ CartesianMonoidalCategory.snd _ _))⟩
  have : Mono i := NatTrans.mono_of_mono_app _
  exact isWeakEquivalence_of_rlp_monomorphisms (familyMaps.rlp_monomorphisms_precomp hN i fun x =>
    (IsWeakEquivalence.of_anodyneExtensions h).tensor_left _)

/-- The families of maps between two diagrams on boxes, over the families of frames. -/
abbrev frameMaps (A N : PictureCellᵒᵖ ⥤ SSet.{0}) : SSet.{0} :=
  familyMaps (CategoryOfElements.π frameFamilies ⋙ A) (CategoryOfElements.π frameFamilies ⋙ N)

/-- A map of diagrams on boxes, as a constant family over the families of frames. -/
abbrev frameMaps.ofHom {A N : PictureCellᵒᵖ ⥤ SSet.{0}} (u : A ⟶ N) : (frameMaps A N) _⦋0⦌ :=
  Functor.whiskerLeft (CategoryOfElements.π (operatorsOver frameFamilies ⦋0⦌)) u

end Supplements
