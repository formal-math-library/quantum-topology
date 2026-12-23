import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.Prestack.DerivedScheme
import Canon.AlgebraicGeometry.IndCoh.TStructure
import Canon.CategoryTheory.Presentable.DGCategory.Cocomplete
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite

universe w w₁ v₁ u₁ v u u' w'

open CategoryTheory Opposite Limits
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry

/-- A bicategory `B` of DG categories records which objects are *cocomplete*, which
1-morphisms are *exact* and which are *continuous* (exact and colimit-preserving); exact
1-morphisms compose, and continuous 1-morphisms are exact. On `SSet.QCat` these are
`SSet.IsCocompleteStable`, `SSet.IsExact`, `SSet.IsContinuousExact` (`DGStructure.qcat`), on `Cat`
Mathlib's `HasColimits`,
`PreservesFiniteColimits`, `PreservesColimits` (`DGStructure.cat`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.3, unnumbered.
Catalogue: ht-con-indcoh-direct-image-functor. -/
structure DGStructure (B : Type u₁) [Bicategory.{w₁, v₁} B] where
  /-- The cocomplete DG categories. -/
  IsCocomplete : B → Prop
  /-- The exact functors. -/
  IsExact {a b : B} : (a ⟶ b) → Prop
  /-- The continuous (exact, colimit-preserving) functors. -/
  IsContinuous {a b : B} : (a ⟶ b) → Prop
  isExact_comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c} : IsExact f → IsExact g → IsExact (f ≫ g)
  /-- A continuous functor is exact. -/
  isExact_of_isContinuous {a b : B} {f : a ⟶ b} : IsContinuous f → IsExact f

/-- The DG structure of `SSet.QCat`: cocomplete stable ∞-categories, exact functors, continuous
exact functors (`SSet.IsCocompleteStable`, `SSet.IsExact`, `SSet.IsContinuousExact`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.3, unnumbered.
Catalogue: ht-con-indcoh-direct-image-functor. -/
def DGStructure.qcat : DGStructure SSet.QCat.{u'} where
  IsCocomplete C := SSet.IsCocompleteStable.{w'} C.obj
  IsExact F := SSet.IsExact F.hom
  IsContinuous F := SSet.IsContinuousExact.{w'} F.hom
  isExact_comp {_ _ _} {F G} hF hG := by
    show SSet.IsExact (F.hom ≫ G.hom)
    intro K _ p c hc
    obtain ⟨c₁, a₁, l₁, h₁⟩ := hF K p c hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hG K _ c₁ h₁
    rw [SSet.opFunctor.map_comp, SSet.MapsToColimit, ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩
  isExact_of_isContinuous h := h.1

/-- A structure on `Cat` for examples, not that of the source: categories with all small colimits,
functors preserving finite colimits, functors preserving all small colimits. Nothing is asked to be
linear or stable, so the category of sets counts as cocomplete here. The homotopy category of a
cocomplete DG category does not, as a rule: derived categories lack cokernels. The DG categories of
the source are those of `DGStructure.qcat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.3, unnumbered.
Catalogue: ht-con-indcoh-direct-image-functor. -/
def DGStructure.cat : DGStructure Cat.{v₁, u₁} where
  IsCocomplete C := HasColimits C
  IsExact F := PreservesFiniteColimits F.toFunctor
  IsContinuous F := PreservesColimits F.toFunctor
  isExact_comp {_ _ _} {F G} hF hG := by
    have := hF; have := hG; exact comp_preservesFiniteColimits F.toFunctor G.toFunctor
  isExact_of_isContinuous {_ _ F} h := by
    have := h; exact PreservesColimits.preservesFiniteColimits F.toFunctor

/-- The input of GR's construction, over a category `𝒮` of schemes (aft) and a bicategory `B` of DG
categories with its DG structure `K`: cocomplete `QCoh(X)` with the continuous `f_*` and its unit
and composition isomorphisms; `Coh(X)` with the exact, representably fully faithful
`Coh(X) ↪ QCoh(X)`; cocomplete `IndCoh(X)` with the exact `Coh(X) ↪ IndCoh(X)` and the
ind-extension `IndCoh(X) → c` of an exact `F : Coh(X) → c` into a cocomplete `c`, continuous and
unique among continuous functors restricting to `F`; the proper maps, with an exact `f_*` carrying
`Coh` into `Coh`; the open embeddings `j`, with a continuous `j_*^IndCoh` and
`Ψ_Y ∘ j_*^IndCoh ≃ j_* ∘ Ψ_X`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.3, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §2.3, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 4, Prop. 2.1.2.
Catalogue: ht-con-indcoh-direct-image-functor. -/
structure IndCohData (𝒮 : Type u) [Category.{v} 𝒮] (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (K : DGStructure B) where
  /-- `QCoh(X)`. -/
  qcoh : 𝒮 → B
  /-- `Coh(X)`. -/
  coh : 𝒮 → B
  /-- `IndCoh(X) = Ind(Coh(X))`. -/
  indCoh : 𝒮 → B
  isCocomplete_qcoh (X : 𝒮) : K.IsCocomplete (qcoh X)
  isCocomplete_indCoh (X : 𝒮) : K.IsCocomplete (indCoh X)
  /-- `f_* : QCoh(X) → QCoh(Y)`. -/
  push {X Y : 𝒮} (f : X ⟶ Y) : qcoh X ⟶ qcoh Y
  isContinuous_push {X Y : 𝒮} (f : X ⟶ Y) : K.IsContinuous (push f)
  /-- `(id_X)_* ≃ id`. -/
  pushId (X : 𝒮) : push (𝟙 X) ≅ 𝟙 (qcoh X)
  /-- `(g ∘ f)_* ≃ g_* ∘ f_*`. -/
  pushComp {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) ≅ push f ≫ push g
  /-- The tautological embedding `Coh(X) ↪ QCoh(X)`. -/
  cohIncl (X : 𝒮) : coh X ⟶ qcoh X
  isExact_cohIncl (X : 𝒮) : K.IsExact (cohIncl X)
  /-- `Coh(X)` is a full subcategory of `QCoh(X)`: `Coh(X) ↪ QCoh(X)` is representably fully
  faithful. -/
  full_cohIncl (X : 𝒮) (a : B) :
    (Bicategory.postcomp a (cohIncl X)).Full ∧ (Bicategory.postcomp a (cohIncl X)).Faithful
  /-- `Coh(X) ↪ IndCoh(X)`. -/
  cohYoneda (X : 𝒮) : coh X ⟶ indCoh X
  isExact_cohYoneda (X : 𝒮) : K.IsExact (cohYoneda X)
  /-- The ind-extension of an exact `F : Coh(X) → c` into a cocomplete `c`. -/
  indExt {X : 𝒮} {c : B} (hc : K.IsCocomplete c) (F : coh X ⟶ c) (hF : K.IsExact F) :
    indCoh X ⟶ c
  /-- The ind-extension restricts to `F` on `Coh(X)`: `indExt F ∘ (Coh(X) ↪ IndCoh(X)) ≃ F`. -/
  indExtIso {X : 𝒮} {c : B} (hc : K.IsCocomplete c) (F : coh X ⟶ c) (hF : K.IsExact F) :
    cohYoneda X ≫ indExt hc F hF ≅ F
  isContinuous_indExt {X : 𝒮} {c : B} (hc : K.IsCocomplete c) (F : coh X ⟶ c)
    (hF : K.IsExact F) : K.IsContinuous (indExt hc F hF)
  indExt_unique {X : 𝒮} {c : B} (hc : K.IsCocomplete c) (F : coh X ⟶ c) (hF : K.IsExact F)
    (G : indCoh X ⟶ c) : K.IsContinuous G → (cohYoneda X ≫ G ≅ F) → Nonempty (G ≅ indExt hc F hF)
  /-- The proper maps. -/
  proper : MorphismProperty 𝒮
  /-- The open embeddings. -/
  isOpen : MorphismProperty 𝒮
  /-- `f_*|_{Coh(X)} : Coh(X) → Coh(Y)` for proper `f`. -/
  cohPush {X Y : 𝒮} (f : X ⟶ Y) : proper f → (coh X ⟶ coh Y)
  isExact_cohPush {X Y : 𝒮} (f : X ⟶ Y) (hf : proper f) : K.IsExact (cohPush f hf)
  /-- `f_*|_{Coh(X)}` is `f_*` on `Coh(X)`: `(Coh(Y) ↪ QCoh(Y)) ∘ f_*|_{Coh(X)} ≃
  f_* ∘ (Coh(X) ↪ QCoh(X))`. -/
  cohPushIso {X Y : 𝒮} (f : X ⟶ Y) (hf : proper f) :
    cohPush f hf ≫ cohIncl Y ≅ cohIncl X ≫ push f
  /-- `j_*^IndCoh : IndCoh(U) → IndCoh(X)` for an open embedding `j` (GR Ch. 4, §2). -/
  openPush {X Y : 𝒮} (j : X ⟶ Y) : isOpen j → (indCoh X ⟶ indCoh Y)
  isContinuous_openPush {X Y : 𝒮} (j : X ⟶ Y) (hj : isOpen j) : K.IsContinuous (openPush j hj)
  /-- `Ψ_Y ∘ j_*^IndCoh ≃ j_* ∘ Ψ_X` (GR Ch. 4, Prop. 2.1.2), `Ψ` the ind-extension of
  `Coh ↪ QCoh`. -/
  openPushIso {X Y : 𝒮} (j : X ⟶ Y) (hj : isOpen j) :
    openPush j hj ≫ indExt (isCocomplete_qcoh Y) (cohIncl Y) (isExact_cohIncl Y) ≅
      indExt (isCocomplete_qcoh X) (cohIncl X) (isExact_cohIncl X) ≫ push j

namespace IndCohData

variable {𝒮 : Type u} [Category.{v} 𝒮] {B : Type u₁} [Bicategory.{w₁, v₁} B] {K : DGStructure B}
  (D : IndCohData 𝒮 B K)

/-- `f^{!,QCoh} : QCoh(Y) → QCoh(X)`, the right adjoint of `f_* : QCoh(X) → QCoh(Y)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.2, unnumbered.
Catalogue: ht-def-exceptional-inverse-image-functor. -/
noncomputable def qcohShriek {X Y : 𝒮} (f : X ⟶ Y) [Bicategory.IsLeftAdjoint (D.push f)] :
    D.qcoh Y ⟶ D.qcoh X :=
  Bicategory.rightAdjoint (D.push f)

/-- `f_*` carries `Coh(X)` into `Coh(Y)`: an exact functor `Coh(X) → Coh(Y)` with
`Coh(X) → Coh(Y) ↪ QCoh(Y)` isomorphic to `Coh(X) ↪ QCoh(X) → QCoh(Y)` (unique up to isomorphism,
`Coh(Y) ↪ QCoh(Y)` being fully faithful).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.3, unnumbered.
Catalogue: ht-con-f-indcoh-via-ind-extension-of-f-on-coh. -/
structure CohPushforward {X Y : 𝒮} (f : X ⟶ Y) where
  /-- `f_*|_{Coh(X)}`. -/
  functor : D.coh X ⟶ D.coh Y
  isExact : K.IsExact functor
  /-- `(Coh(Y) ↪ QCoh(Y)) ∘ f_*|_{Coh(X)} ≃ f_* ∘ (Coh(X) ↪ QCoh(X))`. -/
  iso : functor ≫ D.cohIncl Y ≅ D.cohIncl X ≫ D.push f

/-- `f_*^IndCoh : IndCoh(X) → IndCoh(Y)`, the ind-extension of `Coh(X) → Coh(Y) ↪ IndCoh(Y)`, for
`f` with `f_*` carrying `Coh(X)` into `Coh(Y)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.3, unnumbered.
Catalogue: ht-con-f-indcoh-via-ind-extension-of-f-on-coh. -/
def indCohPushOfCoh {X Y : 𝒮} {f : X ⟶ Y} (P : D.CohPushforward f) : D.indCoh X ⟶ D.indCoh Y :=
  D.indExt (D.isCocomplete_indCoh Y) (P.functor ≫ D.cohYoneda Y)
    (K.isExact_comp P.isExact (D.isExact_cohYoneda Y))

/-- `f^! : IndCoh(Y) → IndCoh(X)`, the right adjoint of `f_*^IndCoh` (for `f_*` preserving `Coh`).
Its continuity is a statement, not part of the definition.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.3, unnumbered.
Catalogue: ht-con-f-as-right-adjoint-of-f-indcoh. -/
noncomputable def shriekOfCoh {X Y : 𝒮} {f : X ⟶ Y} (P : D.CohPushforward f)
    [Bicategory.IsLeftAdjoint (D.indCohPushOfCoh P)] : D.indCoh Y ⟶ D.indCoh X :=
  Bicategory.rightAdjoint (D.indCohPushOfCoh P)

/-- `f_*^IndCoh : IndCoh(X) → IndCoh(Y)` for a proper map `f`: the ind-extension of
`f_* : Coh(X) → Coh(Y)` (proper pushforward preserves coherence).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.3, unnumbered.
Catalogue: ht-con-indcoh-direct-image-functor. -/
def properIndCohPush {X Y : 𝒮} (f : X ⟶ Y) (hf : D.proper f) : D.indCoh X ⟶ D.indCoh Y :=
  D.indCohPushOfCoh ⟨D.cohPush f hf, D.isExact_cohPush f hf, D.cohPushIso f hf⟩

/-- `f^! : IndCoh(Y) → IndCoh(X)` for a proper map `f`, the right adjoint of `f_*^IndCoh`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.1.3, unnumbered.
Catalogue: ht-def-exceptional-inverse-image-functor-3. -/
noncomputable def properShriek {X Y : 𝒮} (f : X ⟶ Y) (hf : D.proper f)
    [Bicategory.IsLeftAdjoint (D.properIndCohPush f hf)] : D.indCoh Y ⟶ D.indCoh X :=
  Bicategory.rightAdjoint (D.properIndCohPush f hf)

/-- `j^! : IndCoh(Y) → IndCoh(X)` for an open embedding `j`, the left adjoint of
`j_*^IndCoh`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.5, unnumbered.
Catalogue: ht-con-f-for-a-general-map-of-schemes-via-open-proper-factorization. -/
noncomputable def openShriek {X Y : 𝒮} (j : X ⟶ Y) (hj : D.isOpen j)
    [Bicategory.IsRightAdjoint (D.openPush j hj)] : D.indCoh Y ⟶ D.indCoh X :=
  Bicategory.leftAdjoint (D.openPush j hj)

/-- A factorization `f = f₂ ∘ f₁` with `f₁` an open embedding and `f₂` proper.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.5, unnumbered.
Catalogue: ht-con-f-for-a-general-map-of-schemes-via-open-proper-factorization. -/
structure OpenProperFactorization {X Y : 𝒮} (f : X ⟶ Y) where
  /-- The middle scheme. -/
  mid : 𝒮
  /-- `f₁`. -/
  openPart : X ⟶ mid
  /-- `f₂`. -/
  properPart : mid ⟶ Y
  fac : openPart ≫ properPart = f
  isOpen_openPart : D.isOpen openPart
  proper_properPart : D.proper properPart

/-- `f^! = f₁^! ∘ f₂^! : IndCoh(Y) → IndCoh(X)` along a chosen factorization `f = f₂ ∘ f₁`,
`f₂^!` the right adjoint of `(f₂)_*^IndCoh`, `f₁^!` the left adjoint of `(f₁)_*^IndCoh`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.5, unnumbered.
Catalogue: ht-con-f-for-a-general-map-of-schemes-via-open-proper-factorization. -/
noncomputable def shriekOfFactorization {X Y : 𝒮} {f : X ⟶ Y} (F : D.OpenProperFactorization f)
    [Bicategory.IsLeftAdjoint (D.properIndCohPush F.properPart F.proper_properPart)]
    [Bicategory.IsRightAdjoint (D.openPush F.openPart F.isOpen_openPart)] :
    D.indCoh Y ⟶ D.indCoh X :=
  D.properShriek F.properPart F.proper_properPart ≫ D.openShriek F.openPart F.isOpen_openPart

/-- `Ψ_X : IndCoh(X) → QCoh(X)`, the ind-extension of the tautological `Coh(X) ↪ QCoh(X)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4, unnumbered.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §F.1.4, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 4, §1.1.2.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 5, §0.1.3, unnumbered.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2), §2.5.1,
eq. (2.5).
Catalogue: ht-con-the-comparison-functor-z-indcoh-z-qcoh-z. -/
def psi (X : 𝒮) : D.indCoh X ⟶ D.qcoh X :=
  D.indExt (D.isCocomplete_qcoh X) (D.cohIncl X) (D.isExact_cohIncl X)

/-- `IndCoh^!_Sch : Schᵒᵖ → DGCat`: a pseudofunctor with values `IndCoh(Z)` (up to equivalence)
whose value on `f` is `f^!` of every open/proper factorization of `f`. Maps with no open/proper
factorization are not constrained.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.1(b), (2.2)–(2.3).
Catalogue: ht-con-the-functor-indcoh-sch-sch-op-dgcat. -/
structure ShriekPseudofunctor where
  /-- The pseudofunctor `Z ↦ IndCoh(Z)`, `f ↦ f^!`. -/
  toPseudofunctor : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) B
  /-- Its value at `Z` is `IndCoh(Z)`. -/
  objEquiv (Z : 𝒮) : Bicategory.Equivalence (toPseudofunctor.obj (.mk (op Z))) (D.indCoh Z)
  /-- Through `objEquiv`, its value on `f` is `f^!` along every open/proper factorization of `f`
  whose adjoints exist. -/
  mapIso {X Y : 𝒮} {f : X ⟶ Y} (F : D.OpenProperFactorization f)
    [Bicategory.IsLeftAdjoint (D.properIndCohPush F.properPart F.proper_properPart)]
    [Bicategory.IsRightAdjoint (D.openPush F.openPart F.isOpen_openPart)] :
    (objEquiv Y).inv ≫ toPseudofunctor.map f.op.toLoc ≫ (objEquiv X).hom ≅
      D.shriekOfFactorization F

/-- A Cartesian square `f ∘ g_X = g_Y ∘ f'` is *Tor-independent* if base change holds on it
for quasi-coherent sheaves: `(g_X)_*` and `(g_Y)_*` have left adjoints `g_X^*` and `g_Y^*`, and the
exchange map `g_Y^* ∘ f_* → (f')_* ∘ g_X^*` is invertible. For quasi-compact quasi-separated schemes
this says that the fibre product is the derived one (Lipman, Notes on derived functors and
Grothendieck duality, Theorem 3.10.3).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, unnumbered.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
def _root_.ComplementaryLemmas.IndCohData.IsTorIndependent {X' X Y' Y : 𝒮} {gX : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY) : Prop :=
  ∃ (pX : D.qcoh X ⟶ D.qcoh X') (pY : D.qcoh Y ⟶ D.qcoh Y')
    (aX : Bicategory.Adjunction pX (D.push gX)) (aY : Bicategory.Adjunction pY (D.push gY)),
    IsIso ((Bicategory.mateEquiv aX aY).symm ((D.pushComp gX f).inv ≫
      eqToHom (congrArg D.push sq.w) ≫ (D.pushComp f' gY).hom))

/-- The IndCoh pushforward on schemes, carried to `IndCoh^!_Sch`:
`f_*^IndCoh : Φ(S') → Φ(S)` for every `f`, functorial in `f` up to coherent isomorphism, and
isomorphic (through `objEquiv`) to `(f₂)_*^IndCoh ∘ (f₁)_*^IndCoh`
(`properIndCohPush f₂ ∘ openPush f₁`) along every open/proper factorization `f = f₂ ∘ f₁`, with the
base-change isomorphisms (1.8) `g_Y^! ∘ f_*^IndCoh ≃ (f')_*^IndCoh ∘ g_X^!` for Tor-independent
Cartesian squares, functorial for compositions of the maps `g_Y` and of the maps `f`. In the source
the schemes are derived and every fibre product is the derived one; a Cartesian square of ordinary
schemes has a base-change isomorphism only if it is Tor-independent.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, unnumbered.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
structure SchemePushforward (Φ : D.ShriekPseudofunctor) where
  /-- `f_*^IndCoh : Φ(S') → Φ(S)`. -/
  push {S' S : 𝒮} (f : S' ⟶ S) :
    Φ.toPseudofunctor.obj (.mk (op S')) ⟶ Φ.toPseudofunctor.obj (.mk (op S))
  /-- `(id_S)_*^IndCoh ≃ id`. -/
  pushId (S : 𝒮) : push (𝟙 S) ≅ 𝟙 _
  /-- `(g ∘ f)_*^IndCoh ≃ g_*^IndCoh ∘ f_*^IndCoh`. -/
  pushComp {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z) : push (f ≫ g) ≅ push f ≫ push g
  pushComp_assoc {X Y Z W : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (pushComp (f ≫ g) h).hom ≫ (pushComp f g).hom ▷ push h ≫ (α_ _ _ _).hom =
      eqToHom (congrArg push (Category.assoc f g h)) ≫ (pushComp f (g ≫ h)).hom ≫
        push f ◁ (pushComp g h).hom
  pushComp_id_left {X Y : 𝒮} (f : X ⟶ Y) :
    (pushComp (𝟙 X) f).hom ≫ (pushId X).hom ▷ push f ≫ (λ_ _).hom =
      eqToHom (congrArg push (Category.id_comp f))
  pushComp_id_right {X Y : 𝒮} (f : X ⟶ Y) :
    (pushComp f (𝟙 Y)).hom ≫ push f ◁ (pushId Y).hom ≫ (ρ_ _).hom =
      eqToHom (congrArg push (Category.comp_id f))
  /-- Through `objEquiv`, `f_*^IndCoh ≃ (f₂)_*^IndCoh ∘ (f₁)_*^IndCoh` along every open/proper
  factorization `f = f₂ ∘ f₁`. -/
  pushIso {S' S : 𝒮} {f : S' ⟶ S} (F : D.OpenProperFactorization f) :
    (Φ.objEquiv S').inv ≫ push f ≫ (Φ.objEquiv S).hom ≅
      D.openPush F.openPart F.isOpen_openPart ≫ D.properIndCohPush F.properPart F.proper_properPart
  /-- The base-change isomorphisms (1.8). -/
  baseChange {X' X Y' Y : 𝒮} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
    (sq : IsPullback gX f' f gY) : ComplementaryLemmas.IndCohData.IsTorIndependent D sq →
    (push f ≫ Φ.toPseudofunctor.map gY.op.toLoc ≅ Φ.toPseudofunctor.map gX.op.toLoc ≫ push f')
  /-- (1.8) along `g_Y ∘ h_Y` is (1.8) along `g_Y` followed by (1.8) along `h_Y`. -/
  baseChange_paste_horiz {X'' X' X Y'' Y' Y : 𝒮} {hX : X'' ⟶ X'} {gX : X' ⟶ X} {f'' : X'' ⟶ Y''}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {hY : Y'' ⟶ Y'} {gY : Y' ⟶ Y} (sq₂ : IsPullback hX f'' f' hY)
    (sq₁ : IsPullback gX f' f gY) (h₂ : ComplementaryLemmas.IndCohData.IsTorIndependent D sq₂)
    (h₁ : ComplementaryLemmas.IndCohData.IsTorIndependent D sq₁)
    (h : ComplementaryLemmas.IndCohData.IsTorIndependent D (sq₂.paste_horiz sq₁)) :
    (baseChange (sq₂.paste_horiz sq₁) h).hom ≫
        (Φ.toPseudofunctor.mapComp' gX.op.toLoc hX.op.toLoc (hX ≫ gX).op.toLoc).hom ▷ push f'' =
      push f ◁ (Φ.toPseudofunctor.mapComp' gY.op.toLoc hY.op.toLoc (hY ≫ gY).op.toLoc).hom ≫
        (α_ _ _ _).inv ≫ (baseChange sq₁ h₁).hom ▷ Φ.toPseudofunctor.map hY.op.toLoc ≫
        (α_ _ _ _).hom ≫ Φ.toPseudofunctor.map gX.op.toLoc ◁ (baseChange sq₂ h₂).hom ≫
        (α_ _ _ _).inv
  /-- (1.8) for `k ∘ f` is (1.8) for `k` followed by (1.8) for `f`. -/
  baseChange_paste_vert {X' X Y' Y Z' Z : 𝒮} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {gY : Y' ⟶ Y} {k' : Y' ⟶ Z'} {k : Y ⟶ Z} {gZ : Z' ⟶ Z} (sq₁ : IsPullback gX f' f gY)
    (sq₂ : IsPullback gY k' k gZ) (h₁ : ComplementaryLemmas.IndCohData.IsTorIndependent D sq₁)
    (h₂ : ComplementaryLemmas.IndCohData.IsTorIndependent D sq₂)
    (h : ComplementaryLemmas.IndCohData.IsTorIndependent D (sq₁.paste_vert sq₂)) :
    (baseChange (sq₁.paste_vert sq₂) h).hom ≫
        Φ.toPseudofunctor.map gX.op.toLoc ◁ (pushComp f' k').hom =
      (pushComp f k).hom ▷ Φ.toPseudofunctor.map gZ.op.toLoc ≫ (α_ _ _ _).hom ≫
        push f ◁ (baseChange sq₂ h₂).hom ≫ (α_ _ _ _).inv ≫
        (baseChange sq₁ h₁).hom ▷ push k' ≫ (α_ _ _ _).hom

/-- A family `e_g : (f_g)_* ∘ F_j ≃ F_i` (`g : i → j`) is coherent: at `id_i` it is the
unit isomorphism `(id)_* ≃ id`, along `g ≫ h` it is `(f_h ∘ f_g)_* ≃ (f_h)_* ∘ (f_g)_*` followed by
`e_h` and `e_g`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, formula (1.1).
Catalogue: ht-con-naive-pushforward-colimit-of-qcoh-on-an-ind-scheme. -/
def IsCoherentCocone {I : Type w} [SmallCategory I] (X : I ⥤ 𝒮) {c : B}
    (F : ∀ i, D.qcoh (X.obj i) ⟶ c) (e : ∀ {i j : I} (g : i ⟶ j), D.push (X.map g) ≫ F j ≅ F i) :
    Prop :=
  (∀ i, (e (𝟙 i)).hom =
      (eqToHom (congrArg D.push (X.map_id i)) ≫ (D.pushId _).hom) ▷ F i ≫ (λ_ _).hom) ∧
  ∀ {i j k : I} (g : i ⟶ j) (h : j ⟶ k), (e (g ≫ h)).hom =
    (eqToHom (congrArg D.push (X.map_comp g h)) ≫ (D.pushComp _ _).hom) ▷ F k ≫
      (α_ _ _ _).hom ≫ D.push (X.map g) ◁ (e h).hom ≫ (e g).hom

/-- The naive `colim_i QCoh(X_i)` of an ind-scheme `Y = colim_i X_i` along the `(f_{i,j})_*`, taken
among cocomplete DG categories and continuous functors, by its (first-order) (2,1)-universal
property: a cocomplete object with continuous insertions `ins_i` and coherent
`ins_j ∘ (f_{i,j})_* ≃ ins_i`; every coherent family of continuous functors into a cocomplete `c`
factors through it compatibly by a continuous functor, and two continuous 1-morphisms out of it
are isomorphic once their restrictions are, compatibly with the `insIso`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, formula (1.1).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §1.1.2, unnumbered.
Catalogue: ht-con-naive-pushforward-colimit-of-qcoh-on-an-ind-scheme. -/
structure NaiveQCohColimit {pts : 𝒮 ⥤ AffineScheme.{w}ᵒᵖ ⥤ Type w}
    {Y : AffineScheme.{w}ᵒᵖ ⥤ Type w} (P : IndPresentation pts Y) where
  /-- The colimit category. -/
  cat : B
  isCocomplete_cat : K.IsCocomplete cat
  /-- `ins_i : QCoh(X_i) → colim`. -/
  ins (i : P.I) : D.qcoh (P.X.obj i) ⟶ cat
  isContinuous_ins (i : P.I) : K.IsContinuous (ins i)
  /-- `ins_j ∘ (f_{i,j})_* ≃ ins_i`. -/
  insIso {i j : P.I} (g : i ⟶ j) : D.push (P.X.map g) ≫ ins j ≅ ins i
  isCoherent_ins : D.IsCoherentCocone P.X ins insIso
  exists_desc {c : B} (hc : K.IsCocomplete c) (F : ∀ i, D.qcoh (P.X.obj i) ⟶ c)
    (hF : ∀ i, K.IsContinuous (F i))
    (e : ∀ {i j : P.I} (g : i ⟶ j), D.push (P.X.map g) ≫ F j ≅ F i) :
    D.IsCoherentCocone P.X F e → ∃ (G : cat ⟶ c) (_ : K.IsContinuous G)
      (φ : ∀ i, ins i ≫ G ≅ F i), ∀ {i j : P.I} (g : i ⟶ j), (insIso g).hom ▷ G ≫ (φ i).hom =
        (α_ _ _ _).hom ≫ D.push (P.X.map g) ◁ (φ j).hom ≫ (e g).hom
  uniq {c : B} (G₁ G₂ : cat ⟶ c) (hG₁ : K.IsContinuous G₁) (hG₂ : K.IsContinuous G₂)
    (φ : ∀ i, ins i ≫ G₁ ≅ ins i ≫ G₂) :
    (∀ {i j : P.I} (g : i ⟶ j), (insIso g).hom ▷ G₁ ≫ (φ i).hom =
      (α_ _ _ _).hom ≫ D.push (P.X.map g) ◁ (φ j).hom ≫ (α_ _ _ _).inv ≫ (insIso g).hom ▷ G₂) →
    Nonempty (G₁ ≅ G₂)

end IndCohData

namespace IndCohData

variable {𝒮 : Type u} [Category.{v} 𝒮]

/-- Agreement of `Ψ` with the carrier `IndCohTheory` (over `SSet.QCat`): equivalences of `QCoh(X)`
and `IndCoh(X)` of `D` with those of `P`, under which `psi X` is `P.Ψ X`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.4, unnumbered.
Catalogue: ht-con-the-comparison-functor-z-indcoh-z-qcoh-z. -/
structure PsiAgreement (D : IndCohData 𝒮 SSet.QCat.{u'} DGStructure.qcat.{u', w'})
    (P : IndCohTheory.{w', u'} 𝒮) where
  /-- `QCoh(X)` of `D` is that of `P`. -/
  qcohEquiv (X : 𝒮) :
    Bicategory.Equivalence (D.qcoh X) (⟨P.qcoh.obj (op X), P.quasicategory_qcoh X⟩ : SSet.QCat)
  /-- `IndCoh(X)` of `D` is that of `P`. -/
  indCohEquiv (X : 𝒮) : Bicategory.Equivalence (D.indCoh X)
    (⟨P.indCoh.obj (op X), P.quasicategory_indCoh X⟩ : SSet.QCat)
  /-- Under these equivalences `psi X` is `P.Ψ X`. -/
  psiIso (X : 𝒮) : D.psi X ≫ (qcohEquiv X).hom ≅
    (indCohEquiv X).hom ≫ (ObjectProperty.homMk (P.Ψ X) :
      (⟨P.indCoh.obj (op X), P.quasicategory_indCoh X⟩ : SSet.QCat) ⟶
        ⟨P.qcoh.obj (op X), P.quasicategory_qcoh X⟩)

variable {K : DGStructure Cat.{w₁, u₁}} {D : IndCohData 𝒮 Cat.{w₁, u₁} K}

/-- `IndCoh(X) = lim_{Z → X} IndCoh(Z)` for a prestack `X` on schemes (in the source an
inf-scheme), over `(Sch_{/X})ᵒᵖ` with transitions `f^!` (`IndCoh^!_Sch`): `PresheafLimit`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2, formula (2.1).
Catalogue: ht-con-indcoh-x-for-an-inf-scheme-as-a-limit-over-schemes-mapping-t. -/
abbrev IndCohLimit (Φ : D.ShriekPseudofunctor) (X : 𝒮ᵒᵖ ⥤ Type w) : Type _ :=
  Φ.toPseudofunctor.PresheafLimit X

/-- Evaluation `IndCoh(X) → IndCoh(S)` at a point `y ∈ X(S)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, (1.7).
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
def evalAt (Φ : D.ShriekPseudofunctor) (X : 𝒮ᵒᵖ ⥤ Type w) (S : 𝒮) (y : X.obj (op S)) :
    IndCohLimit Φ X ⥤ Φ.toPseudofunctor.obj (.mk (op S)) where
  obj M := M.obj S y
  map φ := φ.hom S y

variable (D) in
/-- `g : 𝒳 → 𝒴` is *flat*: over every map `f : T → S` of points of `𝒴` the Cartesian square
`T ×_𝒴 𝒳 = T ×_S (S ×_𝒴 𝒳)` is Tor-independent. For a map of schemes this is flatness.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, (1.7).
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
def _root_.ComplementaryLemmas.IndCohData.IsFlat {𝒳 𝒴 : 𝒮ᵒᵖ ⥤ Type v} (g : 𝒳 ⟶ 𝒴) : Prop :=
  ∀ ⦃S S' : 𝒮⦄ ⦃y : 𝒴.obj (op S)⦄ ⦃x' : 𝒳.obj (op S')⦄ ⦃g' : S' ⟶ S⦄,
    IsPullback (yonedaEquiv.symm x') (yoneda.map g') g (yonedaEquiv.symm y) →
      ∀ ⦃T T' : 𝒮⦄ ⦃f : T ⟶ S⦄ ⦃k : T' ⟶ S'⦄ ⦃gT : T' ⟶ T⦄ (c : IsPullback k gT g' f),
        ComplementaryLemmas.IndCohData.IsTorIndependent D c

/-- `g_*^IndCoh : IndCoh(𝒳) → IndCoh(𝒴)` for a flat schematic `g : 𝒳 → 𝒴`, given the IndCoh
pushforward on schemes `PF` (with its base change (1.8)): for every `y : S → 𝒴` a Cartesian square
with `g' : S' = S ×_𝒴 𝒳 → S`, `x' : S' → 𝒳`; for every Cartesian square over a point `y` an
isomorphism `y^! ∘ g_*^IndCoh ≃ (g')_*^IndCoh ∘ x'^!` (1.7), compatible with the comparison maps of
`IndCoh(𝒴)` along every span `f₁ : T → S₁`, `f₂ : T → S₂` of points of `𝒴`: through the maps
`k₁, k₂` of base schemes over `f₁, f₂`, the base change (1.8) of `PF` on their Cartesian squares and
the comparison map of `IndCoh(𝒳)` along `(k₁, k₂)`. The source takes any schematic `g`, and derived
fibre products `S ×_𝒴 𝒳`; here the fibre products are those of `𝒮`, and `g` is flat, so that they
are the derived ones.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, (1.7).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 5, §0.1.2, unnumbered.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
structure SchematicIndCohPush {Φ : D.ShriekPseudofunctor} (PF : D.SchemePushforward Φ)
    {𝒳 𝒴 : 𝒮ᵒᵖ ⥤ Type v} (g : 𝒳 ⟶ 𝒴) (hg : ComplementaryLemmas.IndCohData.IsFlat D g) where
  /-- `g_*^IndCoh`. -/
  functor : IndCohLimit Φ 𝒳 ⥤ IndCohLimit Φ 𝒴
  /-- The scheme `S ×_𝒴 𝒳`. -/
  base (S : 𝒮) (y : 𝒴.obj (op S)) : 𝒮
  /-- `g' : S ×_𝒴 𝒳 → S`. -/
  baseMap (S : 𝒮) (y : 𝒴.obj (op S)) : base S y ⟶ S
  /-- `x' : S ×_𝒴 𝒳 → 𝒳`. -/
  basePoint (S : 𝒮) (y : 𝒴.obj (op S)) : 𝒳.obj (op (base S y))
  isPullback (S : 𝒮) (y : 𝒴.obj (op S)) :
    IsPullback (yonedaEquiv.symm (basePoint S y)) (yoneda.map (baseMap S y)) g (yonedaEquiv.symm y)
  /-- (1.7) on a Cartesian square `S' = S ×_𝒴 𝒳`. -/
  iso {S S' : 𝒮} (y : 𝒴.obj (op S)) (g' : S' ⟶ S) (x' : 𝒳.obj (op S'))
    (sq : IsPullback (yonedaEquiv.symm x') (yoneda.map g') g (yonedaEquiv.symm y)) :
    functor ⋙ evalAt Φ 𝒴 S y ≅ evalAt Φ 𝒳 S' x' ⋙ (PF.push g').toFunctor
  /-- (1.7) is compatible with the comparison maps along a span of points of `𝒴`. -/
  iso_comm {T S₁ S₂ T' S₁' S₂' : 𝒮} (f₁ : T ⟶ S₁) (f₂ : T ⟶ S₂) {y₁ : 𝒴.obj (op S₁)}
    {y₂ : 𝒴.obj (op S₂)} (h : 𝒴.map f₁.op y₁ = 𝒴.map f₂.op y₂) (g₁ : S₁' ⟶ S₁) (g₂ : S₂' ⟶ S₂)
    {x₁ : 𝒳.obj (op S₁')} {x₂ : 𝒳.obj (op S₂')}
    (sq₁ : IsPullback (yonedaEquiv.symm x₁) (yoneda.map g₁) g (yonedaEquiv.symm y₁))
    (sq₂ : IsPullback (yonedaEquiv.symm x₂) (yoneda.map g₂) g (yonedaEquiv.symm y₂))
    (gT : T' ⟶ T) (k₁ : T' ⟶ S₁') (k₂ : T' ⟶ S₂') (c₁ : IsPullback k₁ gT g₁ f₁)
    (c₂ : IsPullback k₂ gT g₂ f₂) (hx : 𝒳.map k₁.op x₁ = 𝒳.map k₂.op x₂)
    (M : IndCohLimit Φ 𝒳) :
    (Φ.toPseudofunctor.map f₁.op.toLoc).toFunctor.map ((iso y₁ g₁ x₁ sq₁).hom.app M) ≫
        (PF.baseChange c₁ (hg sq₁ c₁)).hom.toNatTrans.app (M.obj S₁' x₁) ≫
        (PF.push gT).toFunctor.map (M.hom k₁ k₂ hx) =
      (functor.obj M).hom f₁ f₂ h ≫
        (Φ.toPseudofunctor.map f₂.op.toLoc).toFunctor.map ((iso y₂ g₂ x₂ sq₂).hom.app M) ≫
        (PF.baseChange c₂ (hg sq₂ c₂)).hom.toNatTrans.app (M.obj S₂' x₂)

end IndCohData

end AlgebraicGeometry
