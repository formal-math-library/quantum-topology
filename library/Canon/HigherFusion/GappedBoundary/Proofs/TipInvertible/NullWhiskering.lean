/-
Null 2-morphisms stay null when whiskered; the counit of a non-null arrow is not null.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionExistence
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.NullCells

/-!
# Whiskering null 2-morphisms

Being absorbed by an endomorphism of the unit depends on the class of a 2-morphism alone, passes
to composites with any classes and to whiskerings by any 1-morphism. So by a triangle identity
the counit of an adjunction has more than one endomorphism when the left adjoint is not null.

* `HigherFusion.IsNullCell.of_witness`: whiskering.
* `HigherFusion.hasSection_of_adjunction`: a left adjoint which is not null has a section when
  the loops at its target are semisimple with simple unit.
-/

universe u' v'

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Sides

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  {x y z : Y.Obj}
  (c : hoCat (Y.homSpace x y)) (d : hoCat (Y.homSpace y z))

/-- A composite is read from a witness with the two given sides. -/
theorem exists_witness_compFunctor :
    ∃ W : hoCat (Y.compSpace x y z), Nonempty (c ≅ (hoCat.map (Y.compFirst x y z)).obj W) ∧
      Nonempty (d ≅ (hoCat.map (Y.compSecond x y z)).obj W) ∧
      Nonempty ((hoCat.map (Y.compComposite x y z)).obj W ≅
        (compFunctor hY x y z).obj (c, d)) :=
  ⟨(sidesEquivalence hY x y z).inverse.obj (c, d),
    ⟨((CategoryTheory.Prod.fst _ _).mapIso
      ((sidesEquivalence hY x y z).counitIso.app (c, d))).symm⟩,
    ⟨((CategoryTheory.Prod.snd _ _).mapIso
      ((sidesEquivalence hY x y z).counitIso.app (c, d))).symm⟩, ⟨Iso.refl _⟩⟩

omit c d in
/-- A composite of three is read from the composite functors. -/
theorem nonempty_iso_compFunctor_of_homMk_eq {w : Y.Obj} (p : (Y.homSpace w x).Obj)
    (e : (Y.homSpace x y).Obj) (q : (Y.homSpace y z).Obj) (o : (Y.homSpace w z).Obj)
    (h : hoCat.homMk o = hoCat.homMk p ≫ hoCat.homMk e ≫ hoCat.homMk q) :
    Nonempty ((compFunctor hY w x z).obj
      (hoCat.mk p, (compFunctor hY x y z).obj (hoCat.mk e, hoCat.mk q)) ≅ hoCat.mk o) := by
  refine nonempty_iso_of_homMk_eq hY ?_
  refine ((homMk_compFunctor_obj _ _ _).trans
    (congrArg (hoCat.homMk p ≫ ·) (homMk_compFunctor_obj _ _ _))).trans ?_
  exact h.symm

end Sides

section Classes

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {u x z : X.Obj}

/-- A whiskering of a class is a conjugate of the composite of an arrow between composable pairs
of which the second class is a conjugate of that class. -/
theorem exists_witness_of_whiskerLeft {a : (X.homSpace u x).Obj} {b b' : (X.homSpace x z).Obj}
    {d d' : (X.homSpace u z).Obj} {e : ((X.homSpace x z).homSpace b b').Obj}
    {o : ((X.homSpace u z).homSpace d d').Obj}
    (J : (arrowHom hX u z).obj (hoCat.mk d) ⟶
      (arrowHom hX u x).obj (hoCat.mk a) ≫ (arrowHom hX x z).obj (hoCat.mk b))
    (J' : (arrowHom hX u x).obj (hoCat.mk a) ≫ (arrowHom hX x z).obj (hoCat.mk b') ⟶
      (arrowHom hX u z).obj (hoCat.mk d'))
    (h : (arrowHom hX u z).map (hoCat.homMk o) =
      J ≫ _ ◁ (arrowHom hX x z).map (hoCat.homMk e) ≫ J') :
    ∃ (W W' : (X.compSpace u x z).Obj) (b₁ b₂ : (X.homSpace x z).Obj)
      (d₁ d₂ : (X.homSpace u z).Obj) (hb : objMap (X.compSecond u x z) W = b₁)
      (hb' : objMap (X.compSecond u x z) W' = b₂) (hd : objMap (X.compComposite u x z) W = d₁)
      (hd' : objMap (X.compComposite u x z) W' = d₂)
      (w : ((X.compSpace u x z).homSpace W W').Obj) (p : ((X.homSpace x z).homSpace b₁ b).Obj)
      (q : ((X.homSpace x z).homSpace b' b₂).Obj) (i : ((X.homSpace u z).homSpace d d₁).Obj)
      (j : ((X.homSpace u z).homSpace d₂ d').Obj),
      hoCat.homMk (objMap (homSpaceMapOfEq (X.compSecond u x z) hb hb') w) =
          hoCat.homMk p ≫ hoCat.homMk e ≫ hoCat.homMk q ∧
        hoCat.homMk o = hoCat.homMk i ≫
          hoCat.homMk (objMap (homSpaceMapOfEq (X.compComposite u x z) hd hd') w) ≫
            hoCat.homMk j := by
  have hA := isCompleteNFoldSegal_homSpace hX u x
  have hB := isCompleteNFoldSegal_homSpace hX x z
  have hD := isCompleteNFoldSegal_homSpace hX u z
  obtain ⟨a₁, b₁, d₁, τ, ⟨ia⟩, ⟨ib⟩⟩ := (arrowSpan hX u x z).exists_point a b
  obtain ⟨a₂, b₂, d₂, τ', ⟨ia'⟩, ⟨ib'⟩⟩ := (arrowSpan hX u x z).exists_point a b'
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (ia ≪≫ ia'.symm).hom
  obtain ⟨p, hp⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice ib.hom
  obtain ⟨q, hq⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice ib'.inv
  let A := (arrowHom hX u x).mapIso ia
  let B := (arrowHom hX x z).mapIso ib
  let A' := (arrowHom hX u x).mapIso ia'
  let B' := (arrowHom hX x z).mapIso ib'
  obtain ⟨i, hi⟩ := hoCat.exists_homMk_eq hD.1.isSegalSpace_zeroSlice
    ((arrowHom hX u z).preimage
      (J ≫ A.inv ▷ _ ≫ _ ◁ B.inv ≫ ((arrowFrame hX u x z).iso τ).inv))
  obtain ⟨j, hj⟩ := hoCat.exists_homMk_eq hD.1.isSegalSpace_zeroSlice
    ((arrowHom hX u z).preimage
      (((arrowFrame hX u x z).iso τ').hom ≫ _ ◁ B'.hom ≫ A'.hom ▷ _ ≫ J'))
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice
    (hoCat.homMk p ≫ hoCat.homMk e ≫ hoCat.homMk q)
  obtain ⟨w, -, hw, hw'⟩ := exists_witness_arrowComp (arrowSpan hX u x z).isPairSpan τ τ'
    (hoCat.mk k) (hoCat.mk l)
  refine ⟨τ.pt, τ'.pt, b₁, b₂, d₁, d₂, τ.snd_eq, τ'.snd_eq, τ.third_eq, τ'.third_eq, w, p, q,
    i, j, hw.trans hl, (arrowHom hX u z).map_injective ?_⟩
  refine Eq.trans ?_ (congrArg (fun t => (arrowHom hX u z).map
    (hoCat.homMk i ≫ hoCat.homMk t ≫ hoCat.homMk j)) hw').symm
  have hc := (arrowFrame hX u x z).map_comp τ τ' (hoCat.mk k) (hoCat.mk l)
  change _ = _ ≫ ((arrowHom hX u x).map (hoCat.homMk k) ▷ _ ≫
    _ ◁ (arrowHom hX x z).map (hoCat.homMk l)) ≫ _ at hc
  rw [hl, hk, hp, hq] at hc
  change _ = (arrowHom hX u z).map (hoCat.homMk i ≫
    hoCat.homMk (((arrowSpan hX u x z).comp τ τ').obj (hoCat.mk k, hoCat.mk l)).as ≫
      hoCat.homMk j)
  rw [hi, hj, h, Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
    hc]
  simp [A, A', B, B', ← Bicategory.whisker_exchange_assoc]

/-- The counit is read from a class with an adjoint class, of which the identity of the left
adjoint is a conjugate of a whiskering. -/
theorem exists_counit_class {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g)))
    (hε : HasPartner hX adj.counit) :
    ∃ (g₀ : (X.homSpace x u).Obj) (f₀ : (X.homSpace u x).Obj) (c : (X.homSpace x x).Obj)
      (_ : (arrowSpan hX x u x).Point g₀ f₀ c) (_ : hoCat.mk g₀ ≅ hoCat.mk g)
      (_ : hoCat.mk f₀ ≅ hoCat.mk f) (e : ((X.homSpace x x).homSpace c (X.idHom x)).Obj)
      (ψ : hoCat.mk (X.idHom x) ⟶ hoCat.mk c),
      IsAdjointPair (isCompleteNFoldSegal_homSpace hX x x) (hoCat.homMk e) ψ ∧
        ∃ (J : (arrowHom hX u x).obj (hoCat.mk f) ⟶
            (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x x).obj (hoCat.mk c))
          (J' : (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x x).obj (hoCat.mk (X.idHom x)) ⟶
            (arrowHom hX u x).obj (hoCat.mk f)),
          (arrowHom hX u x).map (hoCat.homMk ((X.homSpace u x).idHom f)) =
            J ≫ _ ◁ (arrowHom hX x x).map (hoCat.homMk e) ≫ J' := by
  have hU := isCompleteNFoldSegal_homSpace hX x x
  obtain ⟨g₀, f₀, c, τ, ⟨ig⟩, ⟨if₀⟩⟩ := (arrowSpan hX x u x).exists_point g f
  obtain ⟨jx⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX x
  let E : (arrowHom hX x x).obj (hoCat.mk c) ≅ _ :=
    (arrowFrame hX x u x).iso τ ≪≫ Bicategory.whiskerRightIso ((arrowHom hX x u).mapIso ig) _ ≪≫
      Bicategory.whiskerLeftIso _ ((arrowHom hX u x).mapIso if₀)
  -- the counit, moved between the chosen arrows
  obtain ⟨p, q, j, j', θ, θ', hθ, hadj⟩ := hε.conj E jx
  let k := (arrowHom hX x x).preimageIso j
  let k' := (arrowHom hX x x).preimageIso j'
  obtain ⟨e, he⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice (k.hom ≫ θ ≫ k'.inv)
  have he' : (arrowHom hX x x).map (hoCat.homMk e) = E.hom ≫ adj.counit ≫ jx.inv := by
    rw [he, hθ]
    simp [k, k']
  let F := (arrowHom hX u x).obj (hoCat.mk f)
  refine ⟨g₀, f₀, c, τ, ig, if₀, e, _, isAdjointPair_congr he rfl (hadj.conj k k'),
    (λ_ F).inv ≫ adj.unit ▷ F ≫ (α_ _ _ _).hom ≫ F ◁ E.inv, F ◁ jx.hom ≫ (ρ_ F).hom, ?_⟩
  have t := adj.left_triangle
  simp only [Bicategory.leftZigzag, bicategoricalComp] at t
  rw [he', hoCat.homMk_idHom, CategoryTheory.Functor.map_id]
  simp at t
  simp [F]
  rw [reassoc_of% t]
  simp

/-- A left adjoint whose counit has a partner has a section, when the loops at its target are
semisimple with simple unit and no class with one endomorphism whiskers to a conjugate of the
identity. -/
theorem hasSection_of_forall_not_conjugate {B : Type u'} [Category.{v'} B] [Abelian B]
    [TensorCat.IsSemisimple B] {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX u x).obj (hoCat.mk f))
      ((arrowHom hX x u).obj (hoCat.mk g)))
    (hε : HasPartner hX adj.counit)
    (R : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B) [R.IsEquivalence]
    [Simple (R.obj (hoCat.mk ((X.homSpace x x).idHom (X.idHom x))))]
    (H : ∀ (b : (X.homSpace x x).Obj) (e : ((X.homSpace x x).homSpace b (X.idHom x)).Obj),
      Subsingleton (End (hoCat.mk e)) →
      ∀ (W W' : (X.compSpace u x x).Obj) (b₁ b₂ : (X.homSpace x x).Obj)
        (d₁ d₂ : (X.homSpace u x).Obj) (hb : objMap (X.compSecond u x x) W = b₁)
        (hb' : objMap (X.compSecond u x x) W' = b₂) (hd : objMap (X.compComposite u x x) W = d₁)
        (hd' : objMap (X.compComposite u x x) W' = d₂)
        (w : ((X.compSpace u x x).homSpace W W').Obj)
        (p : ((X.homSpace x x).homSpace b₁ b).Obj)
        (q : ((X.homSpace x x).homSpace (X.idHom x) b₂).Obj)
        (i : ((X.homSpace u x).homSpace f d₁).Obj) (j : ((X.homSpace u x).homSpace d₂ f).Obj),
        hoCat.homMk (objMap (homSpaceMapOfEq (X.compSecond u x x) hb hb') w) =
            hoCat.homMk p ≫ hoCat.homMk e ≫ hoCat.homMk q →
          hoCat.homMk ((X.homSpace u x).idHom f) = hoCat.homMk i ≫
            hoCat.homMk (objMap (homSpaceMapOfEq (X.compComposite u x x) hd hd') w) ≫
              hoCat.homMk j →
            False) :
    HasSection hX f g := by
  obtain ⟨g₀, f₀, c, τ, ig, if₀, e, ψ, he, J, J', hJ⟩ := exists_counit_class adj hε
  refine hasSection_of_isAdjointPair τ ig if₀ he ?_ R
  rcases subsingleton_or_nontrivial (hoCat.mk e ⟶ hoCat.mk e) with hs | hn
  · obtain ⟨W, W', b₁, b₂, d₁, d₂, hb, hb', hd, hd', w, p, q, i, j, hl, ho⟩ :=
      exists_witness_of_whiskerLeft J J' hJ
    exact (H c e hs W W' b₁ b₂ d₁ d₂ hb hb' hd hd' w p q i j hl ho).elim
  · exact hn

end Classes


variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {a₀ : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a₀ ⟶ a₀}
  {u x z : (C.obj (1 : ℕ)).Obj}

namespace IsNullCell

include hC in
/-- A composite with a null class first is null. -/
theorem compFunctor_first {f f' f'' : ((C.obj (1 : ℕ)).homSpace u z).Obj}
    {c : hoCat (((C.obj (1 : ℕ)).homSpace u z).homSpace f f')} (H : IsNullCell φ c)
    (d : hoCat (((C.obj (1 : ℕ)).homSpace u z).homSpace f' f'')) :
    IsNullCell φ
      ((compFunctor (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) u z) f f' f'').obj (c, d)) := by
  have hW := exists_witness_compFunctor
    (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) u z) c d
  simp only [Nat.reduceAdd] at hW
  obtain ⟨W, ⟨i⟩, -, ⟨j⟩⟩ := hW
  exact (compComposite_first hC W (H.of_iso hC i)).of_iso hC j

include hC in
/-- A composite with a null class last is null. -/
theorem compFunctor_second {f f' f'' : ((C.obj (1 : ℕ)).homSpace u z).Obj}
    (c : hoCat (((C.obj (1 : ℕ)).homSpace u z).homSpace f f'))
    {d : hoCat (((C.obj (1 : ℕ)).homSpace u z).homSpace f' f'')} (H : IsNullCell φ d) :
    IsNullCell φ
      ((compFunctor (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) u z) f f' f'').obj (c, d)) := by
  have hW := exists_witness_compFunctor
    (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) u z) c d
  simp only [Nat.reduceAdd] at hW
  obtain ⟨W, -, ⟨i⟩, ⟨j⟩⟩ := hW
  exact (compComposite_second hC W (H.of_iso hC i)).of_iso hC j

include hC in
/-- A conjugate of a null class is null. -/
theorem of_homMk_eq_comp {f₁ f f' f₂ : ((C.obj (1 : ℕ)).homSpace u z).Obj}
    {p : (((C.obj (1 : ℕ)).homSpace u z).homSpace f₁ f).Obj}
    {e : (((C.obj (1 : ℕ)).homSpace u z).homSpace f f').Obj}
    {q : (((C.obj (1 : ℕ)).homSpace u z).homSpace f' f₂).Obj}
    {o : (((C.obj (1 : ℕ)).homSpace u z).homSpace f₁ f₂).Obj} (H : IsNullCell φ (hoCat.mk e))
    (h : hoCat.homMk o = hoCat.homMk p ≫ hoCat.homMk e ≫ hoCat.homMk q) :
    IsNullCell φ (hoCat.mk o) := by
  have hs := @nonempty_iso_compFunctor_of_homMk_eq _ _
    (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) u z) f f' f₂ f₁
  simp only [Nat.reduceAdd] at hs
  obtain ⟨t⟩ := hs p e q o h
  exact (compFunctor_second hC _ (compFunctor_first hC H _)).of_iso hC t

include hC in
/-- **A null 2-morphism stays null when whiskered before**: the conjugate of the composite of an
arrow between composable pairs is null when the second class is a conjugate of a null one. -/
theorem of_witness {b b' : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    {d d' : ((C.obj (1 : ℕ)).homSpace u z).Obj}
    {e : (((C.obj (1 : ℕ)).homSpace x z).homSpace b b').Obj} (H : IsNullCell φ (hoCat.mk e))
    {o : (((C.obj (1 : ℕ)).homSpace u z).homSpace d d').Obj}
    {W W' : ((C.obj (1 : ℕ)).compSpace u x z).Obj} {b₁ b₂ : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    {d₁ d₂ : ((C.obj (1 : ℕ)).homSpace u z).Obj}
    (hb : objMap ((C.obj (1 : ℕ)).compSecond u x z) W = b₁)
    (hb' : objMap ((C.obj (1 : ℕ)).compSecond u x z) W' = b₂)
    (hd : objMap ((C.obj (1 : ℕ)).compComposite u x z) W = d₁)
    (hd' : objMap ((C.obj (1 : ℕ)).compComposite u x z) W' = d₂)
    (w : (((C.obj (1 : ℕ)).compSpace u x z).homSpace W W').Obj)
    {p : (((C.obj (1 : ℕ)).homSpace x z).homSpace b₁ b).Obj}
    {q : (((C.obj (1 : ℕ)).homSpace x z).homSpace b' b₂).Obj}
    {i : (((C.obj (1 : ℕ)).homSpace u z).homSpace d d₁).Obj}
    {j : (((C.obj (1 : ℕ)).homSpace u z).homSpace d₂ d').Obj}
    (hl : hoCat.homMk (objMap (homSpaceMapOfEq ((C.obj (1 : ℕ)).compSecond u x z) hb hb') w) =
      hoCat.homMk p ≫ hoCat.homMk e ≫ hoCat.homMk q)
    (ho : hoCat.homMk o = hoCat.homMk i ≫
      hoCat.homMk (objMap (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite u x z) hd hd') w) ≫
        hoCat.homMk j) :
    IsNullCell φ (hoCat.mk o) := by
  have h := (isUnitMultiple_horizontal hC (W := W) (W' := W') rfl rfl hb hb' hd hd'
    (𝟙 (hoCat.mk w)) (𝟙 (hoCat.mk w)) φ).2 rfl
  simp only [CategoryTheory.Functor.map_id] at h
  exact of_homMk_eq_comp hC (h (of_homMk_eq_comp hC H hl)) ho

end IsNullCell

variable {B : Type u'} [Category.{v'} B] [Abelian B] [TensorCat.IsSemisimple B]

/-- **A left adjoint which is not null has a section**, when its counit has a partner and the
loops at its target are semisimple with simple unit. -/
theorem hasSection_of_adjunction {f : ((C.obj (1 : ℕ)).homSpace u x).Obj}
    {g : ((C.obj (1 : ℕ)).homSpace x u).Obj}
    (adj : Bicategory.Adjunction ((arrowHom (hC.2 (1 : ℕ)) u x).obj (hoCat.mk f))
      ((arrowHom (hC.2 (1 : ℕ)) x u).obj (hoCat.mk g)))
    (hε : HasPartner (hC.2 (1 : ℕ)) adj.counit) {o : hoCat (closedTwoZero (C.obj (0 : ℕ)))}
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj o ≅ a₀)
    (hf : ¬ IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace u x).idHom f)))
    (R : hoCat ((((C.obj (1 : ℕ)).homSpace x x).homSpace ((C.obj (1 : ℕ)).idHom x))
      ((C.obj (1 : ℕ)).idHom x)) ⥤ B) [R.IsEquivalence]
    [Simple (R.obj (hoCat.mk (((C.obj (1 : ℕ)).homSpace x x).idHom ((C.obj (1 : ℕ)).idHom x))))] :
    HasSection (hC.2 (1 : ℕ)) f g := by
  refine hasSection_of_forall_not_conjugate adj hε R ?_
  simp only [Nat.reduceAdd]
  intro b e hs W W' b₁ b₂ d₁ d₂ hb hb' hd hd' w p q i' j hl ho
  exact hf (IsNullCell.of_witness hC (.of_subsingleton hC i (hoCat.mk e)) hb hb' hd hd' w hl ho)

end HigherFusion

end
