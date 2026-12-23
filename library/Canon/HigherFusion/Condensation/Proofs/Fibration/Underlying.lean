import Canon.HigherFusion.Condensation.Proofs.Fibration.Levels
import Canon.HigherFusion.Condensation.Proofs.Fibration.MapsOver
import Canon.HigherFusion.Condensation.Proofs.Fibration.UnderlyingComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SplitFirst
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifySlice
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Underlying fold spaces over a base

A right fibration over a base whose values at each first index are fold Segal spaces receives,
over the base, a right fibration having at each first index the underlying fold Segal space of
the values there. It is complete when the values are complete in every direction, and maps over
the base into it are those into the right fibration out of every diagram whose values at each
first index are constant above their vanishing entries.

## Main results

* `HigherFusion.Condensation.IsRightFibration.exists_underlying`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon Canon.MultiSimplicialSpace

/-- A map of fibre products along Kan fibrations given by weak equivalences of the corners is
one. -/
theorem isWeakEquivalence_of_squares {P A B C P' A' B' C' : SSet.{u}}
    [SSet.KanComplex B] [SSet.KanComplex B'] [SSet.KanComplex C] [SSet.KanComplex C']
    {p₁ : P ⟶ A} {p₂ : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} {p₁' : P' ⟶ A'} {p₂' : P' ⟶ B'}
    {f' : A' ⟶ C'} {g' : B' ⟶ C'} (sq : IsPullback p₁ p₂ f g) (sq' : IsPullback p₁' p₂' f' g')
    [Fibration f] [Fibration f'] {φ : P ⟶ P'} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (h₁ : φ ≫ p₁' = p₁ ≫ a) (h₂ : φ ≫ p₂' = p₂ ≫ b) (w₁ : f ≫ c = a ≫ f')
    (w₂ : g ≫ c = b ≫ g') (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b)
    (hc : IsWeakEquivalence c) : IsWeakEquivalence φ := by
  have e : φ = sq.isoPullback.hom ≫ pullback.map f g f' g' a b c w₁ w₂ ≫ sq'.isoPullback.inv :=
    sq'.hom_ext
      (by rw [h₁, Category.assoc, Category.assoc, IsPullback.isoPullback_inv_fst, pullback.map,
        pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc])
      (by rw [h₂, Category.assoc, Category.assoc, IsPullback.isoPullback_inv_snd, pullback.map,
        pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc])
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp
    ((IsWeakEquivalence.pullback_map w₁ w₂ ha hb hc).comp (IsWeakEquivalence.of_isIso _))

section Spread

variable {D K : Type} [SmallCategory D] [SmallCategory K]

/-- An injective fibration restricts to one on a slice of the indices. -/
theorem isInjectiveFibration_sectR {E B : D × K ⥤ SSet.{u}} {p : E ⟶ B}
    (hp : IsInjectiveFibration p) (d : D) :
    IsInjectiveFibration (Functor.whiskerLeft (Prod.sectR d K) p) := by
  intro S T c hc hw
  refine ⟨fun {u v} sq => ?_⟩
  have : ∀ x, Mono ((sliceSpreadMap d c).app x) := fun x => by
    change Mono (MonoidalCategoryStruct.whiskerLeft _ (c.app x.2))
    exact ⟨fun f g w => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono (c.app x.2)).1
        (by simpa using w =≫ CartesianMonoidalCategory.snd _ _))⟩
  have := hp (sliceSpreadMap d c) (NatTrans.mono_of_mono_app _) fun x => (hw x.2).whiskerLeft _
  have sq' : CommSq ((sliceSpreadEquiv S E).symm u) (sliceSpreadMap d c) p
      ((sliceSpreadEquiv T B).symm v) := ⟨by
    refine NatTrans.ext (funext fun x => SSet.hom_ext fun l => ?_)
    ext ⟨g, s⟩
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (p.naturality (Prod.mkHom g.down (𝟙 x.2) : (d, x.2) ⟶ x)) l) ((u.app x.2).app l s)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w x.2) l) s
    exact h₁.trans (congrArg ((B.map (Prod.mkHom g.down (𝟙 x.2))).app l) h₂)⟩
  refine CommSq.HasLift.mk' ⟨sliceSpreadEquiv T E sq'.lift, ?_, ?_⟩
  · refine Eq.trans ?_ (((sliceSpreadEquiv S E).apply_eq_iff_eq.2 sq'.fac_left).trans
      ((sliceSpreadEquiv S E).apply_symm_apply u))
    exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => rfl)
  · refine Eq.trans ?_ (((sliceSpreadEquiv T B).apply_eq_iff_eq.2 sq'.fac_right).trans
      ((sliceSpreadEquiv T B).apply_symm_apply v))
    exact NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => rfl)

end Spread

variable {n : ℕ}

/-- A multi-index in `n + 1` directions read as one in the first and one in the others. -/
def firstInner (n : ℕ) :
    (MultiSimplex (n + 1))ᵒᵖ ≌ SimplexCategoryᵒᵖ × (MultiSimplex n)ᵒᵖ :=
  (MultiSimplex.splitFirst n).op.trans (prodOpEquiv SimplexCategory)

/-- The restriction of a map to a value of the first index. -/
abbrev sliceMap {X Y : MultiSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (a : SimplexCategory) :
    X.slice.obj (op a) ⟶ Y.slice.obj (op a) :=
  Functor.whiskerLeft (Prod.sectR (op a) _ ⋙ (firstInner n).inverse) f

/-- An injective fibration restricts to one at each value of the first index. -/
theorem isInjectiveFibration_sliceMap {X Y : MultiSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y}
    (hf : IsInjectiveFibration f) (a : SimplexCategory) :
    IsInjectiveFibration (sliceMap f a) :=
  isInjectiveFibration_sectR (hf.comp_equivalence (firstInner n).symm) (op a)

/-- A fibre product of fold Segal spaces along an injective fibration is one. -/
theorem isNFoldSegalSpace_of_isPullback {P A B C : MultiSimplicialSpace.{u} n} {p₁ : P ⟶ A}
    {p₂ : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (sq : IsPullback p₁ p₂ f g)
    (hf : IsInjectiveFibration f) (hA : A.IsNFoldSegalSpace) (hB : B.IsNFoldSegalSpace)
    (hC : C.IsNFoldSegalSpace) : P.IsNFoldSegalSpace := by
  have hs : ∀ i k, (P.direction i k).IsSegalSpace := fun i k =>
    SimplicialSpace.IsSegalSpace.of_isPullback_fibration
      (sq.map ((Functor.whiskeringLeft _ _ _).obj (directionFunctor i k).op))
      (fun _ => hf.fibration_app _) (hA.isSegal i k) (hB.isSegal i k) (hC.isSegal i k)
  refine ⟨⟨fun k => ?_, hs⟩, fun i k hk => ?_⟩
  · have := hf.fibration_app k
    have := hB.isKan k
    have sqk := sq.map ((evaluation _ _).obj k)
    have : Fibration (p₂.app k) := (fibration_iff _).2
      (MorphismProperty.of_isPullback sqk ((fibration_iff _).1 ‹_›))
    exact isFibrant_of_fibration (p₂.app k)
  · have := hB.isKan (op (zeroAbove i k))
    have := hB.isKan (op k)
    have := hC.isKan (op (zeroAbove i k))
    have := hC.isKan (op k)
    have := hf.fibration_app (op (zeroAbove i k))
    have := hf.fibration_app (op k)
    exact isWeakEquivalence_of_squares (B := B.obj (op (zeroAbove i k))) (B' := B.obj (op k))
      (C := C.obj (op (zeroAbove i k))) (C' := C.obj (op k)) (f := f.app (op (zeroAbove i k)))
      (f' := f.app (op k)) (sq.map ((evaluation _ _).obj _))
      (sq.map ((evaluation _ _).obj _)) (p₁.naturality _) (p₂.naturality _)
      (f.naturality _).symm (g.naturality _).symm (hA.essentiallyConstant i k hk)
      (hB.essentiallyConstant i k hk) (hC.essentiallyConstant i k hk)

/-- At each value of the first index the diagram is constant above its vanishing entries. -/
def IsInnerConstant (W : MultiSimplicialSpace.{u} (n + 1)) : Prop :=
  ∀ (a : SimplexCategory) (i : Fin n) (v : MultiSimplex n), v i = ⦋0⦌ →
    IsWeakEquivalence ((W.slice.obj (op a)).map (toZeroAbove i v).op)

section PostcompOver

variable {J : Type} [SmallCategory J] {E E' B X : J ⥤ SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B}

/-- Composition with a map over the base, of maps over the base. -/
noncomputable def postcompOver (φ : E ⟶ E') (w : φ ≫ p' = p) (b : X ⟶ B) :
    mapsOver p b ⟶ mapsOver p' b :=
  (mapsOver.isPullback p' b).lift (mapsOver.forget p b ≫ mapSpace.postcomp X φ)
    (mapsOver.toPoint p b) (by
      rw [Category.assoc, ← mapSpace.postcomp_comp, w]
      exact (mapsOver.isPullback p b).w)

/-- A map over the base which is a weak equivalence on mapping spaces out of a diagram is one on
the maps over the base out of it. -/
theorem isWeakEquivalence_postcompOver (hp : IsInjectiveFibration p)
    (hp' : IsInjectiveFibration p') (hB : IsInjectivelyFibrant B) {φ : E ⟶ E'} (w : φ ≫ p' = p)
    (b : X ⟶ B) (h : IsWeakEquivalence (mapSpace.postcomp X φ)) :
    IsWeakEquivalence (postcompOver φ w b) := by
  have := hp.fibration_postcomp X
  have := hp'.fibration_postcomp X
  have : SSet.KanComplex (mapSpace X B) := mapSpace.kanComplex hB
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_point
  exact isWeakEquivalence_of_squares (mapsOver.isPullback p b) (mapsOver.isPullback p' b)
    (IsPullback.lift_fst _ _ _ _) (a := mapSpace.postcomp X φ) (b := 𝟙 _) (c := 𝟙 _)
    ((IsPullback.lift_snd _ _ _ _).trans (Category.comp_id _).symm)
    (by rw [Category.comp_id, ← mapSpace.postcomp_comp, w])
    (by rw [Category.comp_id, Category.id_comp]) h (.id _) (.id _)

end PostcompOver

section LevelSlice

variable {E B : MultiSimplicialSpace.{u} (n + 1)} (p : E ⟶ B)

/-- The comparison of levels may be formed along any map equal to the last vertex. -/
theorem isWeakEquivalence_levelComparison_iff_lift (k : MultiSimplex (n + 1))
    {r : MultiSimplex (n + 1)} (e : r = resetFirst k) (v : r ⟶ k)
    (hv : eqToHom e ≫ lastFirst k = v) :
    IsWeakEquivalence (levelComparison p k) ↔
      IsWeakEquivalence (pullback.lift (E.map v.op) (p.app (op k)) (p.naturality v.op) :
        E.obj (op k) ⟶ pullback (p.app (op r)) (B.map v.op)) := by
  subst e
  obtain rfl : lastFirst k = v := by simpa using hv
  exact Iff.rfl

/-- Restriction to the last vertex of the first index. -/
abbrev lastSlice (X : MultiSimplicialSpace.{u} (n + 1)) (a : SimplexCategory) :
    X.slice.obj (op a) ⟶ X.slice.obj (op ⦋0⦌) :=
  X.slice.map (SimplexCategory.const ⦋0⦌ a (Fin.last a.len)).op

/-- Restriction to the last vertex commutes with maps. -/
theorem lastSlice_naturality (a : SimplexCategory) :
    lastSlice E a ≫ sliceMap p ⦋0⦌ = sliceMap p a ≫ lastSlice B a :=
  NatTrans.ext (funext fun _ => p.naturality _)

/-- The map to the base at a first index and the values at its last vertex. -/
noncomputable abbrev sliceComparison (a : SimplexCategory) :
    E.slice.obj (op a) ⟶ pullback (sliceMap p ⦋0⦌) (lastSlice B a) :=
  pullback.lift (lastSlice E a) (sliceMap p a) (lastSlice_naturality p a)

/-- The comparisons of levels are the levels of the comparisons at the first indices. -/
theorem isWeakEquivalence_levelComparison_iff_slice (a : SimplexCategory) (l : MultiSimplex n) :
    IsWeakEquivalence (levelComparison p ((MultiSimplex.cons n).obj (a, l))) ↔
      IsWeakEquivalence ((sliceComparison p a).app (op l)) := by
  let k : MultiSimplex (n + 1) := (MultiSimplex.cons n).obj (a, l)
  let v : (MultiSimplex.cons n).obj (⦋0⦌, l) ⟶ k :=
    (MultiSimplex.cons n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a (Fin.last a.len)) (𝟙 l))
  have e : (MultiSimplex.cons n).obj (⦋0⦌, l) = resetFirst k :=
    (Fin.update_cons_zero (α := fun _ => SimplexCategory) a l ⦋0⦌).symm
  rw [isWeakEquivalence_levelComparison_iff_lift p k e v (funext fun j => by
    change (eqToHom e : _ ⟶ _) j ≫ lastFirst k j = v j
    rw [Functor.eqToHom_proj, lastFirst]
    induction j using Fin.cases with
    | zero => rw [dif_pos rfl]; rfl
    | succ i => rw [dif_neg (Fin.succ_ne_zero i), eqToHom_trans]; rfl)]
  let sq := (IsPullback.of_hasPullback (sliceMap p ⦋0⦌) (lastSlice B a)).map
    ((evaluation _ SSet.{u}).obj (op l))
  rw [← IsWeakEquivalence.comp_iff_left (f := (sliceComparison p a).app (op l))
    (IsWeakEquivalence.of_isIso sq.isoPullback.hom)]
  refine Iff.of_eq (congrArg IsWeakEquivalence (pullback.hom_ext ?_ ?_)).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.isoPullback_hom_fst).trans
      ((NatTrans.congr_app (pullback.lift_fst _ _ _) (op l)).trans
        (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.isoPullback_hom_snd).trans
      ((NatTrans.congr_app (pullback.lift_snd _ _ _) (op l)).trans
        (pullback.lift_snd _ _ _).symm))

/-- A right fibration has at each first index the values pulled back from the last vertex. -/
theorem IsRightFibration.isLevelwiseWeakEquivalence_sliceComparison (hp : IsRightFibration p)
    (a : SimplexCategory) : IsLevelwiseWeakEquivalence (sliceComparison p a) := fun l =>
  (isWeakEquivalence_levelComparison_iff_slice p a l.unop).1
    (hp.isWeakEquivalence_levelComparison _)

/-- An injective fibration whose values at each first index are those pulled back from the last
vertex is a right fibration. -/
theorem IsRightFibration.of_slices (hp : IsInjectiveFibration p) (hB : IsInjectivelyFibrant B)
    (h : ∀ a, IsLevelwiseWeakEquivalence (sliceComparison p a)) : IsRightFibration p := by
  refine .of_levels hp hB fun k => ?_
  obtain ⟨a, l, rfl⟩ : ∃ a l, k = (MultiSimplex.cons n).obj (a, l) :=
    ⟨k 0, Fin.tail k, (Fin.cons_self_tail k).symm⟩
  exact (isWeakEquivalence_levelComparison_iff_slice p a l).2 (h a _)

end LevelSlice

/-- Taking underlying fold spaces at each first index keeps the values pulled back from the last
vertex, over a base with fold Segal spaces as values. -/
theorem isLevelwiseWeakEquivalence_sliceComparison_comp {R T U : MultiSimplicialSpace.{u} (n + 1)}
    {p : R ⟶ T} {η : U ⟶ R} (hp : IsRightFibration p) (hT : IsInjectivelyFibrant T)
    (hTf : ∀ a, (T.slice.obj (op a)).IsNFoldSegalSpace) (hηp : IsInjectiveFibration (η ≫ p))
    (hU : IsInjectivelyFibrant U) (hund : ∀ a, IsUnderlyingNFold (sliceMap η a)) :
    ∀ a, IsLevelwiseWeakEquivalence (sliceComparison (η ≫ p) a) := by
  intro a
  have hR : IsInjectivelyFibrant R := hp.isInjectiveFibration.isInjectivelyFibrant hT
  have hT₀ := isInjectivelyFibrant_slice hT ⦋0⦌
  have hTa := isInjectivelyFibrant_slice hT a
  have hf := isInjectiveFibration_sliceMap hηp ⦋0⦌
  have hf' := isInjectiveFibration_sliceMap hp.isInjectiveFibration ⦋0⦌
  have sq := IsPullback.of_hasPullback (sliceMap (η ≫ p) ⦋0⦌) (lastSlice T a)
  have sq' := IsPullback.of_hasPullback (sliceMap p ⦋0⦌) (lastSlice T a)
  have hP := (hf.of_isPullback sq).isInjectivelyFibrant hTa
  have hP' := (hf'.of_isPullback sq').isInjectivelyFibrant hTa
  let m : pullback (sliceMap (η ≫ p) ⦋0⦌) (lastSlice T a) ⟶
      pullback (sliceMap p ⦋0⦌) (lastSlice T a) :=
    pullback.map _ _ _ _ (sliceMap η ⦋0⦌) (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)
  have e : sliceComparison (η ≫ p) a ≫ m = sliceMap η a ≫ sliceComparison p a := by
    refine pullback.hom_ext ?_ ?_
    · simp only [m, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact lastSlice_naturality η a
    · simp only [m, pullback.map, Category.assoc, pullback.lift_snd,
        Category.comp_id]
      rfl
  have key : ∀ W : MultiSimplicialSpace.{u} n, W.IsNFoldSegalSpace →
      IsWeakEquivalence (mapSpace.postcomp W (sliceComparison (η ≫ p) a)) := fun W hW => by
    have := hf.fibration_postcomp W
    have := hf'.fibration_postcomp W
    have : SSet.KanComplex (mapSpace W (T.slice.obj (op a))) := mapSpace.kanComplex hTa
    have : SSet.KanComplex (mapSpace W (T.slice.obj (op ⦋0⦌))) := mapSpace.kanComplex hT₀
    have hm : IsWeakEquivalence (mapSpace.postcomp W m) :=
      isWeakEquivalence_of_squares (mapSpace.isPullback_postcomp sq W)
        (mapSpace.isPullback_postcomp sq' W) (a := mapSpace.postcomp W (sliceMap η ⦋0⦌))
        (b := 𝟙 _) (c := 𝟙 _)
        ((mapSpace.postcomp_comp _ _ _).symm.trans ((congrArg (mapSpace.postcomp W)
          (pullback.lift_fst _ _ _)).trans (mapSpace.postcomp_comp _ _ _)))
        ((mapSpace.postcomp_comp _ _ _).symm.trans ((congrArg (mapSpace.postcomp W)
          ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).trans
            (Category.comp_id _).symm))
        (by rw [Category.comp_id, ← mapSpace.postcomp_comp]; rfl)
        (by rw [Category.comp_id, Category.id_comp]) ((hund _).universal W hW) (.id _) (.id _)
    refine (IsWeakEquivalence.comp_iff_left hm).1 ?_
    rw [← mapSpace.postcomp_comp, e, mapSpace.postcomp_comp]
    exact ((hund a).universal W hW).comp (mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (hp.isLevelwiseWeakEquivalence_sliceComparison _ a) (isInjectivelyFibrant_slice hR a) hP' W)
  exact mapSpace.isLevelwiseWeakEquivalence_of_postcomp _ (isInjectivelyFibrant_slice hU a) hP
    (key _ (hund a).isNFold) (key _
      (isNFoldSegalSpace_of_isPullback sq hf (hund _).isNFold (hTf a) (hTf _)))

/-- A map out of a diagram of underlying fold spaces, read as one of multi-simplicial spaces, is
universal out of inner constant diagrams, and at each first index. -/
theorem exists_underlying_slices {R : MultiSimplicialSpace.{u} (n + 1)}
    (hR : IsInjectivelyFibrant R) (hS : ∀ a, (R.slice.obj (op a)).IsNUpleSegalSpace) :
    ∃ (U : MultiSimplicialSpace.{u} (n + 1)) (η : U ⟶ R), IsInjectivelyFibrant U ∧
      (∀ a, IsUnderlyingNFold (sliceMap η a)) ∧
      ∀ W, IsInnerConstant W → IsWeakEquivalence (mapSpace.postcomp W η) := by
  let E := firstInner n
  have hX : IsInjectivelyFibrant (E.inverse ⋙ R) := hR.comp_equivalence E.symm
  have hX' : IsInjectivelyFibrant (E.functor ⋙ E.inverse ⋙ R) := hX.comp_equivalence E
  obtain ⟨U₀, η₀, hU₀, hη₀, -, -, huniv⟩ := vertexProducts.exists_underlying
    (X := E.inverse ⋙ R) hX fun a => hS a.unop
  let ρ : E.functor ⋙ E.inverse ⋙ R ≅ R := Functor.isoWhiskerRight E.unitIso.symm R
  have hρ : IsLevelwiseWeakEquivalence ρ.hom := fun j => .of_isIso (ρ.app j).hom
  refine ⟨E.functor ⋙ U₀, Functor.whiskerLeft E.functor η₀ ≫ ρ.hom, hU₀.comp_equivalence E,
    fun a => ?_, fun W hW => ?_⟩
  · refine ⟨(hη₀ (op a)).isNFold, hU₀.sectR _, isInjectivelyFibrant_slice hR a, fun W hW => ?_⟩
    change IsWeakEquivalence (mapSpace.postcomp W
      (sliceMap (Functor.whiskerLeft E.functor η₀) a ≫ sliceMap ρ.hom a))
    rw [mapSpace.postcomp_comp]
    exact ((hη₀ (op a)).universal W hW).comp (mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (g := sliceMap ρ.hom a) (fun _ => hρ _) (isInjectivelyFibrant_slice hX' a)
      (isInjectivelyFibrant_slice hR a) W)
  · rw [mapSpace.postcomp_comp]
    exact ((mapSpace.isWeakEquivalence_postcomp_map_iff
      (E.congrLeft (E := SSet.{u})).toAdjunction W η₀).2
        (huniv (E.inverse ⋙ W) fun i ⟨⟨d, ⟨v⟩⟩, hv⟩ => hW d.unop i v hv)).comp
      (mapSpace.isWeakEquivalence_postcomp_of_levelwise hρ hX' hR W)

/-- **Underlying fold spaces over a base.** A right fibration `p : R ⟶ T` whose values at each
first index are uple Segal spaces complete in every direction, over a base having fold Segal
spaces as values, receives by an injective fibration a right fibration over `T` having their
underlying fold Segal spaces as values, which are complete, and universal for maps over `T` out
of inner constant diagrams. -/
theorem IsRightFibration.exists_underlying {R T : MultiSimplicialSpace.{u} (n + 1)} {p : R ⟶ T}
    (hp : IsRightFibration p) (hT : IsInjectivelyFibrant T)
    (hTf : ∀ a, (T.slice.obj (op a)).IsNFoldSegalSpace)
    (hS : ∀ a, (R.slice.obj (op a)).IsNUpleSegalSpace)
    (hc : ∀ (a : SimplexCategory) (i : Fin n) (k : MultiSimplex n),
      (∀ l, i < l → k l = ⦋0⦌) → ((R.slice.obj (op a)).direction i k).IsCompleteSegalSpace) :
    ∃ (U : MultiSimplicialSpace.{u} (n + 1)) (η : U ⟶ R),
      IsInjectiveFibration η ∧ IsRightFibration (η ≫ p) ∧
      (∀ a, IsUnderlyingNFold (sliceMap η a) ∧
        (U.slice.obj (op a)).IsCompleteNFoldSegalSpace) ∧
      ∀ W, IsInnerConstant W → IsWeakEquivalence (mapSpace.postcomp W η) ∧
        ∀ b : W ⟶ T, IsWeakEquivalence (postcompOver η (rfl : η ≫ p = η ≫ p) b) := by
  have hR : IsInjectivelyFibrant R := hp.isInjectiveFibration.isInjectivelyFibrant hT
  obtain ⟨U₁, η₁, hU₁, hund₁, h₁⟩ := exists_underlying_slices hR hS
  obtain ⟨U, s, η, hsη, hs, hη'⟩ := exists_injectiveFibration_factorization η₁ hU₁ hR
  have hU : IsInjectivelyFibrant U := hη'.isInjectivelyFibrant hR
  have hη : ∀ W, IsInnerConstant W → IsWeakEquivalence (mapSpace.postcomp W η) := fun W hW => by
    refine (IsWeakEquivalence.comp_iff_right
      (mapSpace.isWeakEquivalence_postcomp_of_levelwise hs hU₁ hU W)).1 ?_
    rw [← mapSpace.postcomp_comp, hsη]
    exact h₁ W hW
  have hund : ∀ a, IsUnderlyingNFold (sliceMap η a) := fun a => by
    refine ⟨(hund₁ a).isNFold.of_levelwise (F := sliceMap s a) (fun _ => hs _)
      fun _ => hU.kanComplex_obj _, isInjectivelyFibrant_slice hU a,
      isInjectivelyFibrant_slice hR a, fun W hW => ?_⟩
    refine (IsWeakEquivalence.comp_iff_right (mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (g := sliceMap s a) (fun _ => hs _) (isInjectivelyFibrant_slice hU₁ a)
      (isInjectivelyFibrant_slice hU a) W)).1 ?_
    rw [← mapSpace.postcomp_comp, show sliceMap s a ≫ sliceMap η a = sliceMap η₁ a by
      rw [← hsη]; rfl]
    exact (hund₁ a).universal W hW
  have hηp : IsInjectiveFibration (η ≫ p) := hη'.comp hp.isInjectiveFibration
  exact ⟨U, η, hη', .of_slices _ hηp hT
      (isLevelwiseWeakEquivalence_sliceComparison_comp hp hT hTf hηp hU hund),
    fun a => ⟨hund a, isCompleteNFoldSegalSpace_of_isUnderlyingNFold (hund a) (hS a) (hc a)⟩,
    fun W hW => ⟨hη W hW, fun b => isWeakEquivalence_postcompOver hηp hp.isInjectiveFibration hT
      rfl b (hη W hW)⟩⟩

end HigherFusion.Condensation
