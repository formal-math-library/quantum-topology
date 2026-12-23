import Canon.AlgebraicGeometry.IndCoh.TStructure
import Canon.AlgebraicGeometry.Prestack.ClosedEmbedding
import Canon.InfinityCat.AdjointableSquare
import Mathlib.AlgebraicGeometry.Morphisms.Proper

universe w u v₁ u₁ u₂
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
namespace AlgebraicGeometry

/-- The proper maps of `S`, those whose classical truncation `ᶜˡf` is proper.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §5.1.11, unnumbered.
Catalogue: ht-def-the-1-full-subcategory-of-proper-maps-sch-aft-proper. -/
abbrev properAlong {S : Type u₁} [Category.{v₁} S] (cl : S ⥤ Scheme.{u₂}) :
    MorphismProperty S :=
  MorphismProperty.inverseImage @IsProper cl

/-- `properAlong cl` contains identities and is stable under composition, as `IsProper` is.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §5.1.11, unnumbered.
Catalogue: ht-def-the-1-full-subcategory-of-proper-maps-sch-aft-proper. -/
instance {S : Type u₁} [Category.{v₁} S] (cl : S ⥤ Scheme.{u₂}) :
    (properAlong cl).IsMultiplicative where
  id_mem X := show IsProper (cl.map (𝟙 X)) by
    rw [cl.map_id]; exact IsProper.instIsMultiplicativeScheme.toContainsIdentities.id_mem _
  comp_mem f g hf hg := show IsProper (cl.map (f ≫ g)) by rw [cl.map_comp]; exact
    IsProper.instIsMultiplicativeScheme.toIsStableUnderComposition.comp_mem _ _ hf hg

/-- `(Sch_aft)^proper`: the 1-full subcategory of `Sch_aft` with all objects and the proper maps.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §5.1.11, unnumbered.
Catalogue: ht-def-the-1-full-subcategory-of-proper-maps-sch-aft-proper. -/
abbrev ProperSubcategory {S : Type u₁} [Category.{v₁} S] (cl : S ⥤ Scheme.{u₂}) :=
  WideSubcategory (properAlong cl)

namespace IndCohTheory
variable {S : Type u₁} [Category.{v₁} S] (P : IndCohTheory.{w, u} S) (cl : S ⥤ Scheme.{u₂})

/-- `IndCoh(X)` as an object of `SSet.QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4, item (i)
(Part II Introduction).
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
abbrev indCohQCat (X : S) : QCat := ⟨P.indCoh.obj (op X), P.quasicategory_indCoh X⟩

/-- `f_*^IndCoh : IndCoh(X) → IndCoh(Y)`, `P.indCohPush.map f`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4, item (i)
(Part II Introduction).
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
def pushMap {X Y : S} (f : X ⟶ Y) : P.indCoh.obj (op X) ⟶ P.indCoh.obj (op Y) :=
  eqToHom (P.indCohPush_obj X).symm ≫ P.indCohPush.map f ≫ eqToHom (P.indCohPush_obj Y)

/-- For a Cartesian square `gX ≫ f = f' ≫ gY`, `(f')^! ∘ g_Y^! ≃ g_X^! ∘ f^!`
(equality).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4, item (i)
(Part II Introduction).
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
def shriekSquare {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
    (sq : IsPullback gX f' f gY) : P.shriek gY ≫ P.shriek f' ≅ P.shriek f ≫ P.shriek gX :=
  eqToIso (show _ = _ from congrArg ObjectProperty.homMk (by
    simp only [ObjectProperty.homMk_hom, ← Functor.map_comp, ← op_comp, sq.w]))

/-- The open embeddings of `S`: `f` is flat (`f^*` is left t-exact,
`f^*(QCoh(Y)^{≥n}) ⊆ QCoh(X)^{≥n}`) and its classical truncation `ᶜˡf` is an open immersion.
An open immersion of `ᶜˡf` alone does not make `f` an open embedding (for
`Spec k → Spec (k ⊕ k[1])`, `ᶜˡf = id`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4, item (i)
(Part II Introduction).
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
def openEmbeddingAlong : MorphismProperty S := fun X Y f =>
  IsOpenImmersion (cl.map f) ∧ ∀ (n : ℤ) (x : P.qcoh.obj (op Y) _⦋0⦌),
    (P.t Y).ge n x → (P.t X).ge n ((P.qcoh.map f.op).app _ x)

/-- For a Cartesian square `gX ≫ f = f' ≫ gY`, `g_X^* ∘ f^* ≃ (f')^* ∘ g_Y^*` (equality).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4, item (i)
(Part II Introduction).
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
def _root_.ComplementaryLemmas.IndCohTheory.pullbackSquare {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY) :
    P.pullback f ≫ P.pullback gX ≅ P.pullback gY ≫ P.pullback f' :=
  eqToIso (show _ = _ from congrArg ObjectProperty.homMk (by
    simp only [ObjectProperty.homMk_hom, ← Functor.map_comp, ← op_comp, sq.w]))

/-- A Cartesian square `f ∘ g_X = g_Y ∘ f'` is *Tor-independent* if base change holds on it
for quasi-coherent sheaves: `f^*` and `f'^*` have right adjoints `f_*` and `f'_*`, and the exchange
map `g_Y^* ∘ f_* → f'_* ∘ g_X^*` is invertible. For quasi-compact quasi-separated schemes this says
that the fibre product is the derived one (Lipman, Notes on derived functors and Grothendieck
duality, Theorem 3.10.3).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4, item (i)
(Part II Introduction).
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
def _root_.ComplementaryLemmas.IndCohTheory.IsTorIndependent {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY) : Prop :=
  InfinityCat.IsRightAdjointable (ComplementaryLemmas.IndCohTheory.pullbackSquare P sq)

/-- `f_*^IndCoh` with its base-change datum (1.3): for each Tor-independent Cartesian square an
isomorphism `g_Y^! ∘ f_*^IndCoh ≃ (f')_*^IndCoh ∘ g_X^!` (data).
In the source the fibre products are the derived ones and (1.3) holds for all of them; here they are
those of `S`, and (1.3) is asked for where they are derived. For `f`, `f'` open embeddings
`f_*^IndCoh` is right adjoint to `f^!` and (1.3) is the mate of `(f')^! g_Y^! ≃ g_X^! f^!`; for
`f`, `f'` proper it is left adjoint to `f^!` and the inverse of (1.3) is the mate of the same iso.
(1.3) is compatible with the composition of Cartesian squares (it is part of a functor out of
correspondences): on a horizontally or vertically pasted square it is the whiskered composite of the
two pieces. So it is the identity on the squares of a map and two identities.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.4, item (i)
(Part II Introduction).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Part II, Introduction
§1.4(i).
Catalogue: ht-con-indcoh-pushforward-and-its-base-change-datum-introductory-pr. -/
structure PushforwardBaseChange where
  adjOpen {X Y : S} (f : X ⟶ Y) : P.openEmbeddingAlong cl f →
    Bicategory.Adjunction (P.shriek f) (P.push f)
  adjProper {X Y : S} (f : X ⟶ Y) : IsProper (cl.map f) →
    Bicategory.Adjunction (P.push f) (P.shriek f)
  /-- The base-change isomorphisms (1.3). -/
  bc {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
    (sq : IsPullback gX f' f gY) : ComplementaryLemmas.IndCohTheory.IsTorIndependent P sq →
    (P.push f ≫ P.shriek gY ≅ P.shriek gX ≫ P.push f')
  bc_open {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
    (sq : IsPullback gX f' f gY) (h : ComplementaryLemmas.IndCohTheory.IsTorIndependent P sq)
    (hf : P.openEmbeddingAlong cl f) (hf' : P.openEmbeddingAlong cl f') :
    (bc sq h).hom = Bicategory.mateEquiv (adjOpen f hf) (adjOpen f' hf') (P.shriekSquare sq).hom
  bc_proper {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
    (sq : IsPullback gX f' f gY) (h : ComplementaryLemmas.IndCohTheory.IsTorIndependent P sq)
    (hf : IsProper (cl.map f)) (hf' : IsProper (cl.map f')) :
    (bc sq h).inv =
      (Bicategory.mateEquiv (adjProper f hf) (adjProper f' hf')).symm (P.shriekSquare sq).inv
  bc_paste_horiz {X'' X' X Y'' Y' Y : S} {hX : X'' ⟶ X'} {gX : X' ⟶ X} {f'' : X'' ⟶ Y''}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {hY : Y'' ⟶ Y'} {gY : Y' ⟶ Y}
    (sq₂ : IsPullback hX f'' f' hY) (sq₁ : IsPullback gX f' f gY)
    (h₂ : ComplementaryLemmas.IndCohTheory.IsTorIndependent P sq₂)
    (h₁ : ComplementaryLemmas.IndCohTheory.IsTorIndependent P sq₁)
    (h : ComplementaryLemmas.IndCohTheory.IsTorIndependent P (sq₂.paste_horiz sq₁)) :
    (bc (sq₂.paste_horiz sq₁) h).hom =
      eqToHom (show P.push f ≫ P.shriek (hY ≫ gY) = (P.push f ≫ P.shriek gY) ≫ P.shriek hY from
        ObjectProperty.hom_ext _ (show P.pushMap f ≫ P.indCoh.map (hY ≫ gY).op =
          (P.pushMap f ≫ P.indCoh.map gY.op) ≫ P.indCoh.map hY.op by
            simp only [op_comp, Functor.map_comp, Category.assoc])) ≫
      Bicategory.whiskerRight (bc sq₁ h₁).hom (P.shriek hY) ≫ (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft (P.shriek gX) (bc sq₂ h₂).hom ≫ (Bicategory.associator _ _ _).inv ≫
      eqToHom (show (P.shriek gX ≫ P.shriek hX) ≫ P.push f'' = P.shriek (hX ≫ gX) ≫ P.push f''
        from ObjectProperty.hom_ext _ (show (P.indCoh.map gX.op ≫ P.indCoh.map hX.op) ≫
          P.pushMap f'' = P.indCoh.map (hX ≫ gX).op ≫ P.pushMap f'' by
            simp only [Category.assoc, op_comp, Functor.map_comp]))
  bc_paste_vert {X' X Y' Y Z' Z : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
    {k' : Y' ⟶ Z'} {k : Y ⟶ Z} {gZ : Z' ⟶ Z}
    (sq₁ : IsPullback gX f' f gY) (sq₂ : IsPullback gY k' k gZ)
    (h₁ : ComplementaryLemmas.IndCohTheory.IsTorIndependent P sq₁)
    (h₂ : ComplementaryLemmas.IndCohTheory.IsTorIndependent P sq₂)
    (h : ComplementaryLemmas.IndCohTheory.IsTorIndependent P (sq₁.paste_vert sq₂)) :
    (bc (sq₁.paste_vert sq₂) h).hom =
      eqToHom (show P.push (f ≫ k) ≫ P.shriek gZ = (P.push f ≫ P.push k) ≫ P.shriek gZ from
        ObjectProperty.hom_ext _ (show P.pushMap (f ≫ k) ≫ P.indCoh.map gZ.op =
          (P.pushMap f ≫ P.pushMap k) ≫ P.indCoh.map gZ.op by
            simp only [pushMap, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
              eqToHom_refl, Category.id_comp])) ≫
      (Bicategory.associator _ _ _).hom ≫ Bicategory.whiskerLeft (P.push f) (bc sq₂ h₂).hom ≫
      (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight (bc sq₁ h₁).hom (P.push k') ≫
      (Bicategory.associator _ _ _).hom ≫
      eqToHom (show P.shriek gX ≫ (P.push f' ≫ P.push k') = P.shriek gX ≫ P.push (f' ≫ k')
        from ObjectProperty.hom_ext _ (show P.indCoh.map gX.op ≫ (P.pushMap f' ≫
          P.pushMap k') = P.indCoh.map gX.op ≫ P.pushMap (f' ≫ k') by
            simp only [pushMap, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp, Functor.map_comp]))

/-- `f : X → Y` has *finite Tor amplitude*: `f^*(QCoh(Y)^{≥0}) ⊆ QCoh(X)^{≥-n}` for some `n`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.2.3.
Catalogue: ht-con-pullback-functor-f-indcoh-for-morphisms-of-finite-tor-amplit. -/
def IsFiniteTorAmplitude {X Y : S} (f : X ⟶ Y) : Prop :=
  (P.t Y).IsLeftExactUpToShift (P.t X) (P.qcoh.map f.op)

/-- `f^{IndCoh,*} : IndCoh(Y) → IndCoh(X)` for `f` of finite Tor amplitude: the library's
`f^{IndCoh,*}` (`IndCohPullback`, the ind-extension of `f^*` on `Coh`, with
`Ψ_X ∘ f^{IndCoh,*} ≃ f^* ∘ Ψ_Y`; `f` is eventually coconnective, `hf`), together with an
adjunction `f^{IndCoh,*} ⊣ f_*^IndCoh` in `SSet.QCat` (which need not exist for general `f`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.2.3.
Catalogue: ht-con-pullback-functor-f-indcoh-for-morphisms-of-finite-tor-amplit. -/
structure StarPullback {X Y : S} (f : X ⟶ Y) (_ : P.IsFiniteTorAmplitude f)
    (hf : P.IsEventuallyCoconnective f) extends P.IndCohPullback f hf where
  adj : Bicategory.Adjunction (ObjectProperty.homMk functor : P.indCohQCat Y ⟶ P.indCohQCat X)
    (P.push f)

/-- `G : A × B → E` is continuous (and exact) in each variable.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, (3.5), unnumbered.
Catalogue: ht-con-the-tensoring-up-functor-qcoh-x-qcoh-y-indcoh-y-indcoh-x. -/
def IsContinuousExactInEach {A B E : SSet.{u}} (G : A ⊗ B ⟶ E) : Prop :=
  (∀ b : B _⦋0⦌, IsContinuousExact.{w} (lift (𝟙 A) (const b) ≫ G)) ∧
    ∀ a : A _⦋0⦌, IsContinuousExact.{w} (lift (const a) (𝟙 B) ≫ G)

/-- The monoidal structure `⊗` of `QCoh(X)` (unit `O_X`, associator and unitors
invertible homotopies) with its left action on `IndCoh(X)` (associative and unital up to
invertible homotopy, hence compatible with `⊗`), both continuous in each variable. This is the
first-order content of the monoidal action of `QCoh(X)` on `IndCoh(X)`: higher coherences
(pentagon and beyond) are not recorded.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, (3.5), unnumbered.
Catalogue: ht-con-the-tensoring-up-functor-qcoh-x-qcoh-y-indcoh-y-indcoh-x. -/
structure QCohAction (X : S) extends MonoidalData (P.qcoh.obj (op X)) where
  action : toMonoidalData.LeftAction (P.indCoh.obj (op X))
  continuous_tensor : IsContinuousExactInEach.{w} tensor
  continuous_act : IsContinuousExactInEach.{w} action.act

/-- `(a, E, F) ↦ (f^*a ⊗ E, F)`, `QCoh(Y)` acting on `QCoh(X)` through `f^*`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, (3.5), unnumbered.
Catalogue: ht-con-the-tensoring-up-functor-qcoh-x-qcoh-y-indcoh-y-indcoh-x. -/
abbrev balanceLeft {X Y : S} (f : X ⟶ Y) (A : P.QCohAction X) :
    P.qcoh.obj (op Y) ⊗ (P.qcoh.obj (op X) ⊗ P.indCoh.obj (op Y)) ⟶
      P.qcoh.obj (op X) ⊗ P.indCoh.obj (op Y) :=
  lift (lift (fst _ _ ≫ P.qcoh.map f.op) (snd _ _ ≫ fst _ _) ≫ A.tensor) (snd _ _ ≫ snd _ _)

/-- `(a, E, F) ↦ (E, a ⊗ F)`, `QCoh(Y)` acting on `IndCoh(Y)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, (3.5), unnumbered.
Catalogue: ht-con-the-tensoring-up-functor-qcoh-x-qcoh-y-indcoh-y-indcoh-x. -/
abbrev balanceRight (X : S) {Y : S} (A : P.QCohAction Y) :
    P.qcoh.obj (op Y) ⊗ (P.qcoh.obj (op X) ⊗ P.indCoh.obj (op Y)) ⟶
      P.qcoh.obj (op X) ⊗ P.indCoh.obj (op Y) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ A.action.act)

/-- The tensoring-up functor `Id ⊗ f^{IndCoh,*} : QCoh(X) ⊗_{QCoh(Y)} IndCoh(Y) → IndCoh(X)` for
`f` eventually coconnective. `rel` with the balanced `pair`, continuous in each variable, is the
relative tensor product in `DGCat_cont`: every balanced functor continuous in each variable into a
cocomplete stable ∞-category factors through `pair` by a continuous functor (`desc`), uniquely up
to invertible homotopy (`uniq`): `G₁ ≃ G₂` follows from an invertible `H : pair ≫ G₁ ≃ pair ≫ G₂`
compatible with the balancings, i.e. a square `K` in `Fun(QCoh(Y) × QCoh(X) × IndCoh(Y), E)` with
edges `balancing ▷ G₁`, `balancing ▷ G₂` (first direction) and `H` at `balanceLeft`, `H` at
`balanceRight` (second direction), exhibiting
`H_{bR} ∘ (balancing ▷ G₁) ≃ (balancing ▷ G₂) ∘ H_{bL}` (an equivalence of balanced functors, to
first order; any invertible `H` would claim more than the source). `functor` is the continuous
functor induced by `(E, F) ↦ E ⊗ f^{IndCoh,*}F`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, (3.5), unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.1, formula (3.5).
Catalogue: ht-con-the-tensoring-up-functor-qcoh-x-qcoh-y-indcoh-y-indcoh-x. -/
structure TensoringUp {X Y : S} {f : X ⟶ Y} {hf : P.IsEventuallyCoconnective f}
    (F : P.IndCohPullback f hf) (AX : P.QCohAction X) (AY : P.QCohAction Y) where
  rel : SSet.{u}
  quasicategory : rel.Quasicategory
  isStable : IsStable rel
  isCocomplete : IsCocomplete.{w} rel
  pair : P.qcoh.obj (op X) ⊗ P.indCoh.obj (op Y) ⟶ rel
  continuous_pair : IsContinuousExactInEach.{w} pair
  balancing : SSet.Homotopy (P.balanceLeft f AX ≫ pair) (P.balanceRight X AY ≫ pair)
  balancing_invertible : balancing.ComponentwiseInvertible
  desc {E : SSet.{u}} (G : P.qcoh.obj (op X) ⊗ P.indCoh.obj (op Y) ⟶ E)
    (H : SSet.Homotopy (P.balanceLeft f AX ≫ G) (P.balanceRight X AY ≫ G)) : E.Quasicategory →
    IsStable E → IsCocomplete.{w} E → IsContinuousExactInEach.{w} G →
    H.ComponentwiseInvertible → ∃ (G' : rel ⟶ E) (_ : IsContinuousExact.{w} G')
      (H' : SSet.Homotopy (pair ≫ G') G), H'.ComponentwiseInvertible
  uniq {E : SSet.{u}} (G₁ G₂ : rel ⟶ E) : E.Quasicategory → IsStable E →
    IsCocomplete.{w} E → IsContinuousExact.{w} G₁ → IsContinuousExact.{w} G₂ →
    ∀ H : SSet.Homotopy (pair ≫ G₁) (pair ≫ G₂), H.ComponentwiseInvertible →
    (∃ K : ((P.qcoh.obj (op Y) ⊗ (P.qcoh.obj (op X) ⊗ P.indCoh.obj (op Y))) ⊗ Δ[1]) ⊗ Δ[1] ⟶ E,
      ι₀ ≫ K = balancing.h ≫ G₁ ∧ ι₁ ≫ K = balancing.h ≫ G₂ ∧
      ι₀ ▷ Δ[1] ≫ K = P.balanceLeft f AX ▷ Δ[1] ≫ H.h ∧
      ι₁ ▷ Δ[1] ≫ K = P.balanceRight X AY ▷ Δ[1] ≫ H.h) →
      ∃ H' : SSet.Homotopy G₁ G₂, H'.ComponentwiseInvertible
  functor : rel ⟶ P.indCoh.obj (op X)
  continuous : IsContinuousExact.{w} functor
  pair_functor : ∃ H : SSet.Homotopy (pair ≫ functor)
    (lift (fst _ _) (snd _ _ ≫ F.functor) ≫ AX.action.act), H.ComponentwiseInvertible

/-- `Γ(X, -) = (p_X)_*`, a right adjoint of `p_X^*`, the ingredient of the naive
self-duality of `QCoh(X)`. The equivalence `D^naive_X : QCoh(X)^∨ ≃ QCoh(X)` itself is not
realised: the library has no tensor product or dual objects of DG categories, and nothing here
asserts that `counit` is the counit of a duality.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1, item (ii)
(Part II Introduction).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.4.6, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Part II, Introduction
§1.2(ii).
Catalogue: ht-con-naive-duality-equivalence-for-qcoh-of-a-scheme. -/
structure NaiveDuality [HasTerminal S] (X : S) where
  Γ : P.qcoh.obj (op X) ⟶ P.qcoh.obj (op (⊤_ S))
  adj : Bicategory.Adjunction
    (ObjectProperty.homMk (P.qcoh.map (terminal.from X).op) :
      (⟨_, P.quasicategory_qcoh (⊤_ S)⟩ : QCat) ⟶ ⟨_, P.quasicategory_qcoh X⟩)
    (ObjectProperty.homMk Γ)

/-- The functor `QCoh(X × X) → Vect`, `Δ_X^*` followed by `Γ(X, -)`, which the source
shows to be the counit of the naive duality (not asserted here; see `NaiveDuality`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1, item (ii)
(Part II Introduction).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.4.6, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Part II, Introduction
§1.2(ii).
Catalogue: ht-con-naive-duality-equivalence-for-qcoh-of-a-scheme. -/
noncomputable def NaiveDuality.counit [HasTerminal S] {P : IndCohTheory.{w, u} S} {X : S}
    [HasBinaryProduct X X] (D : P.NaiveDuality X) :
    P.qcoh.obj (op (X ⨯ X)) ⟶ P.qcoh.obj (op (⊤_ S)) :=
  P.qcoh.map (diag X).op ≫ D.Γ

/-- `IndCoh(X)_Z = ker(j^!)` for `j : U → X` the complementary open embedding (`j^! =
j^{IndCoh,*}` for open `j`): the full sub-∞-category of `F` with `j^!F` a zero object.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.1.1, unnumbered.
Catalogue: ht-con-right-adjoint-to-the-inclusion-of-sheaves-with-support. -/
def withSupport {U X : S} (j : U ⟶ X) : (P.indCoh.obj (op X)).Subcomplex :=
  fullSubcomplex _ fun F => IsZeroObject _ ((P.indCoh.map j.op).app _ F)

/-- The right adjoint `IndCoh(X) → IndCoh(X)_Z` of the inclusion (`F ↦ ker(F → j_*j^*F)`), for
a closed embedding `i : Z → X` with complementary open embedding `j : U → X` (`j` flat with `ᶜˡj`
an open immersion, `openEmbeddingAlong`; `ᶜˡj` an open immersion alone does not suffice).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.1.1, unnumbered.
Catalogue: ht-con-right-adjoint-to-the-inclusion-of-sheaves-with-support. -/
structure SupportRightAdjoint {Z U X : S} (i : Z ⟶ X) (j : U ⟶ X)
    (_ : closedEmbeddingAlong cl i) (_ : P.openEmbeddingAlong cl j)
    (_ : Set.range (cl.map j) = (Set.range (cl.map i))ᶜ) where
  quasicategory : (P.withSupport j : SSet.{u}).Quasicategory
  functor : P.indCoh.obj (op X) ⟶ P.withSupport j
  adj : Bicategory.Adjunction
    (ObjectProperty.homMk (P.withSupport j).ι : (⟨_, quasicategory⟩ : QCat) ⟶ P.indCohQCat X)
    (ObjectProperty.homMk functor)

end IndCohTheory
end AlgebraicGeometry
