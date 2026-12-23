import Canon.Lemmas.ComplementaryLemmas.Crystal.Thickening
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Sites.MorphismProperty
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Noetherian.OfPrime
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.LocalStructure

noncomputable section

universe u

open CategoryTheory Opposite

namespace CommRingCat

/-- `Hom_A(C, -) ≅ Hom_B(C, Hom_A(B, -))` for `A → B → C`: the composition isomorphism of
coextension of scalars, conjugate (right adjoints) to `ModuleCat.restrictScalarsComp`.
See more: beilinson-drinfeld-hitchin, Definition 7.10.3.
Catalogue: rt-def-d-crystal-x. -/
def coextendScalarsComp {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ModuleCat.coextendScalars.{u} (f ≫ g).hom ≅
      ModuleCat.coextendScalars.{u} f.hom ⋙ ModuleCat.coextendScalars.{u} g.hom :=
  conjugateIsoEquiv (ModuleCat.restrictCoextendScalarsAdj.{u} (f ≫ g).hom)
    ((ModuleCat.restrictCoextendScalarsAdj.{u} g.hom).comp
      (ModuleCat.restrictCoextendScalarsAdj.{u} f.hom))
    (ModuleCat.restrictScalarsComp.{u} f.hom g.hom).symm

open ChangeOfRings in
/-- The pullbacks `f^! = H⁰ R f^!` of modules along quasi-finite maps of finite type between
Noetherian affine schemes. In rings, for `f : A ⟶ B`:
* `f^!` is a functor from `A`-modules to `B`-modules, with associative composition isomorphisms
  `(f ≫ g)^! ≅ f^! ⋙ g^!`;
* `f^! = Hom_A(B, -)` for finite `f` and `f^! = B ⊗_A -` for étale `f`; on such maps the composition
  isomorphisms are the usual ones (`coextendScalarsComp`, `ModuleCat.extendScalarsComp`);
* on a pushout square of a finite `f : A ⟶ B` and an étale `u : A ⟶ A'` the two composition
  isomorphisms identify `B' ⊗_B Hom_A(B, M)` with `Hom_A'(B', A' ⊗_A M)` by base change.

By Zariski's main theorem every such map is finite followed by étale, and these laws determine `f^!`
up to a unique isomorphism (`ComplementaryLemmas.UpperShriek.existsUnique_comparison`). The source takes
schemes locally of finite type over `ℂ`. (Over all commutative rings the laws contradict each other:
`Hom_A(B, -)` need not commute with localization.)
See more: beilinson-drinfeld-hitchin, §7.10.1 and Definition 7.10.3.
Catalogue: rt-def-d-crystal-x. -/
structure UpperShriek where
  /-- The functor `f^!`. -/
  functor {A B : CommRingCat.{u}} [IsNoetherianRing A] (f : A ⟶ B) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) : ModuleCat.{u} A ⥤ ModuleCat.{u} B
  /-- `(g ∘ f)^! ≅ f^! ∘ g^!`, in rings `(f ≫ g)^! ≅ f^! ⋙ g^!`. -/
  compIso {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
    (g : B ⟶ C) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) :
    functor (f ≫ g) (hq'.comp hq) (ht'.comp ht) ≅ functor f hq ht ⋙ functor g hq' ht'
  /-- The composition isomorphisms are associative. -/
  compIso_assoc {A B C D : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B]
    [IsNoetherianRing C] (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) (hq'' : h.hom.QuasiFinite) (ht'' : h.hom.FiniteType) :
    compIso (f ≫ g) h (hq'.comp hq) (ht'.comp ht) hq'' ht'' ≪≫
        Functor.isoWhiskerRight (compIso f g hq ht hq' ht') (functor h hq'' ht'') =
      compIso f (g ≫ h) hq ht (hq''.comp hq') (ht''.comp ht') ≪≫
        Functor.isoWhiskerLeft (functor f hq ht) (compIso g h hq' ht' hq'' ht'')
  /-- For finite `f`, `f^! M = Hom_A(B, M)`. -/
  finiteIso {A B : CommRingCat.{u}} [IsNoetherianRing A] (f : A ⟶ B) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (hf : f.hom.Finite) : functor f hq ht ≅ ModuleCat.coextendScalars f.hom
  /-- For étale `f`, `f^! M = B ⊗_A M`. -/
  etaleIso {A B : CommRingCat.{u}} [IsNoetherianRing A] (f : A ⟶ B) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (he : f.hom.Etale) : functor f hq ht ≅ ModuleCat.extendScalars f.hom
  /-- On finite maps `compIso` is the composition isomorphism of `Hom_A(B, -)`. -/
  compIso_finite {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
    (g : B ⟶ C) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) (hf : f.hom.Finite) (hg : g.hom.Finite) :
    compIso f g hq ht hq' ht' ≪≫ Functor.isoWhiskerRight (finiteIso f hq ht hf) _ ≪≫
        Functor.isoWhiskerLeft _ (finiteIso g hq' ht' hg) =
      finiteIso (f ≫ g) _ _ (hg.comp hf) ≪≫ coextendScalarsComp f g
  /-- On étale maps `compIso` is the composition isomorphism of `B ⊗_A -`. -/
  compIso_etale {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
    (g : B ⟶ C) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite)
    (ht' : g.hom.FiniteType) (hf : f.hom.Etale) (hg : g.hom.Etale) :
    compIso f g hq ht hq' ht' ≪≫ Functor.isoWhiskerRight (etaleIso f hq ht hf) _ ≪≫
        Functor.isoWhiskerLeft _ (etaleIso g hq' ht' hg) =
      etaleIso (f ≫ g) _ _ (RingHom.Etale.stableUnderComposition _ _ hf hg) ≪≫
        ModuleCat.extendScalarsComp f.hom g.hom
  /-- For finite `f`, étale `u` and `B' = B ⊗_A A'` the two composition isomorphisms send `1 ⊗ φ` in
  `B' ⊗_B Hom_A(B, M)` to the map `b ⊗ 1 ↦ 1 ⊗ φ b` in `Hom_A'(B', A' ⊗_A M)`. -/
  compIso_baseChange {A B A' B' : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B]
    [IsNoetherianRing A'] {f : A ⟶ B} {u : A ⟶ A'} {u' : B ⟶ B'} {f' : A' ⟶ B'}
    (h : IsPushout f u u' f') (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    (hqu : u.hom.QuasiFinite) (htu : u.hom.FiniteType) (hqu' : u'.hom.QuasiFinite)
    (htu' : u'.hom.FiniteType) (hq' : f'.hom.QuasiFinite) (ht' : f'.hom.FiniteType)
    (hf : f.hom.Finite) (hu : u.hom.Etale) (hu' : u'.hom.Etale) (hf' : f'.hom.Finite)
    (M : ModuleCat.{u} A) (φ : (ModuleCat.coextendScalars f.hom).obj M) (b : B) :
    let e : (functor (f ≫ u') (hqu'.comp hq) (htu'.comp ht)).obj M ⟶
        (functor (u ≫ f') (hq'.comp hqu) (ht'.comp htu)).obj M := eqToHom (by simp only [h.w])
    let x := e ((compIso f u' hq ht hqu' htu').inv.app M ((etaleIso u' hqu' htu' hu').inv.app _
      ((1 : B') ⊗ₜ[B, u'.hom] (finiteIso f hq ht hf).inv.app M φ)))
    (etaleIso u hqu htu hu).hom.app M ((finiteIso f' hq' ht' hf').hom.app _
      ((compIso u f' hqu htu hq' ht').hom.app M x) (u'.hom b)) = (1 : A') ⊗ₜ[A, u.hom] φ b

end CommRingCat

namespace ComplementaryLemmas.UpperShriek

open CommRingCat ComplementaryLemmas.Thickening

variable (sh : CommRingCat.UpperShriek.{u})

/-- For `f : A ⟶ B`, a closed embedding `Z ⊆ Spec B`, in rings `p : B ⟶ C`, and `g = f ≫ p`: the
inclusion into `f^! M` of its sections supported on `Z`, which are `g^! M`.
See more: beilinson-drinfeld-hitchin, §7.10.1, unnumbered.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
def supportInclusion {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
    (p : B ⟶ C) (g : A ⟶ C) (w : f ≫ p = g) (hp : p.hom.Finite) (hq : f.hom.QuasiFinite)
    (ht : f.hom.FiniteType) (hq' : g.hom.QuasiFinite) (ht' : g.hom.FiniteType) :
    sh.functor g hq' ht' ⋙ ModuleCat.restrictScalars p.hom ⟶ sh.functor f hq ht :=
  Functor.whiskerRight (eqToHom (by subst w; rfl) ≫
      (sh.compIso f p hq ht (.of_finite hp) (.of_finite hp)).hom ≫
      Functor.whiskerLeft _ (sh.finiteIso p _ _ hp).hom) _ ≫
    Functor.whiskerLeft (sh.functor f hq ht) (ModuleCat.restrictCoextendScalarsAdj p.hom).counit

variable {A B : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (J : Ideal B) (f : A ⟶ B)
  (hq : ((Ideal.Quotient.mk J).comp f.hom).QuasiFinite)
  (ht : ((Ideal.Quotient.mk J).comp f.hom).FiniteType)

/-- The pullback `M ↦ f_n^! M` along the restriction `f_n : Y_n → Spec A` of `f` to
`Y_n = Spec (B/Jⁿ) ⊆ Spec B`.
See more: beilinson-drinfeld-hitchin, §7.10.1, unnumbered.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
def formalStage (n : ℕ) : ModuleCat.{u} A ⥤ ModuleCat.{u} (of (B ⧸ J ^ n)) :=
  sh.functor (f ≫ ofHom (Ideal.Quotient.mk (J ^ n)))
    (quasiFinite_mk_pow_comp (IsNoetherian.noetherian J) ht hq n)
    (finiteType_mk_pow_comp (IsNoetherian.noetherian J) ht n)

/-- The inclusion `f_n^! M → f_{n+1}^! M` (sections supported on `Y_n ⊆ Y_{n+1}`).
See more: beilinson-drinfeld-hitchin, §7.10.1, unnumbered.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
def formalStep (n : ℕ) : formalStage sh J f hq ht n ⋙
      ModuleCat.restrictScalars (Ideal.Quotient.factorPowSucc J n) ⟶
    formalStage sh J f hq ht (n + 1) :=
  supportInclusion sh (f ≫ ofHom (Ideal.Quotient.mk (J ^ (n + 1))))
    (ofHom (Ideal.Quotient.factorPowSucc J n)) (f ≫ ofHom (Ideal.Quotient.mk (J ^ n))) rfl
    (.of_surjective _ (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right n.le_succ))) _ _ _ _

/-- The increasing sequence of the `f_n^! M`, as `B`-modules.
See more: beilinson-drinfeld-hitchin, §7.10.1, unnumbered.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
def formalSystem : ℕ ⥤ ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  Functor.ofSequence (X := fun n => formalStage sh J f hq ht n ⋙
      ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ n))) fun n =>
    Functor.whiskerLeft (formalStage sh J f hq ht n)
        (ModuleCat.restrictScalarsComp' (Ideal.Quotient.mk (J ^ (n + 1)))
          (Ideal.Quotient.factorPowSucc J n) (Ideal.Quotient.mk (J ^ n)) rfl).hom ≫
      Functor.whiskerRight (formalStep sh J f hq ht n)
        (ModuleCat.restrictScalars (Ideal.Quotient.mk (J ^ (n + 1))))

end ComplementaryLemmas.UpperShriek

namespace CommRingCat

/-- The extension `f̂^!` of the pullbacks to maps `f̂ : Spf B → Spf A` of Noetherian affine formal
schemes (`A` complete for `I`, `B` for `J`) that are quasi-finite of finite type on the reductions
`Spec (B/J) → Spec (A/I)`: `f̂^! M` is the union of the pullbacks of `M` to the closed subschemes
`Spec (B/Jⁿ)` of `Spf B`. The source considers discrete `M`, whose elements are killed by powers
of `I`; here `M` is any `A`-module, and `f̂^! M` depends only on its elements of that kind.
See more: beilinson-drinfeld-hitchin, §7.10.1, unnumbered.
Catalogue: rt-con-extension-f-quasi-finite-morphisms-formal-algebraic-spaces. -/
structure UpperShriek.FormalExtension (sh : UpperShriek.{u}) where
  /-- `f̂^! M` with the inclusions of the pullbacks of `M` to the `Spec (B/Jⁿ)`. -/
  union {A B : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (I : Ideal A)
    (J : Ideal B) [IsAdicComplete I A] [IsAdicComplete J B] (f : A ⟶ B) (hIJ : I ≤ J.comap f.hom)
    (hq : (Ideal.quotientMap J f.hom hIJ).QuasiFinite)
    (ht : (Ideal.quotientMap J f.hom hIJ).FiniteType) :
    Limits.ColimitCocone (ComplementaryLemmas.UpperShriek.formalSystem sh J f
      (hq.comp (.of_finite (.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)))
      (ht.comp (.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)))

end CommRingCat

namespace AlgebraicGeometry.Scheme

section Site

variable {k : CommRingCat.{u}} (X : Scheme.{u}) (π : X ⟶ Spec k)

/-- A pair `(S, Ŝ)` over `X` and `k`: `Ŝ = Spec ring` with `ring` a `k`-algebra,
`S = Spec (ring ⧸ ideal)` with `ideal` finitely generated, and a quasi-finite `j : S → X` of
finite type, over `Spec k` (`j ≫ π` is `S → Ŝ → Spec k`). For `ideal` nilpotent, `Ŝ` is then of
finite type over `k` when `S` is (BD's §7.10 convention); nilpotence or completeness is
`Crystalline`, `FormalCrystalline`.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
structure ThickeningPair where
  /-- The ring `O(Ŝ)`. -/
  ring : CommRingCat.{u}
  /-- The structure map `k → O(Ŝ)`: `Ŝ` is a `k`-scheme. -/
  structureMap : k ⟶ ring
  /-- The ideal `I ⊆ O(Ŝ)` of `S`. -/
  ideal : Ideal ring
  /-- The map `j : S → X`. -/
  toX : Spec (CommRingCat.of (ring ⧸ ideal)) ⟶ X
  quasiFinite : LocallyQuasiFinite toX
  finiteType : LocallyOfFiniteType toX
  ideal_fg : ideal.FG
  toX_comp_π : toX ≫ π = Spec.map (structureMap ≫ CommRingCat.ofHom (Ideal.Quotient.mk ideal))

variable {X π}

/-- A morphism `φ : (S, Ŝ) → (S', Ŝ')`: a `k`-algebra map `O(Ŝ') → O(Ŝ)` (quasi-finite of finite
type) with `φ(S) ⊆ S'` and `φ|_S` a morphism over `X`.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
@[ext]
structure ThickeningPair.Hom (T T' : X.ThickeningPair π) where
  /-- The ring map `O(Ŝ') → O(Ŝ)`. -/
  ringHom : T'.ring ⟶ T.ring
  structureMap_comp : T'.structureMap ≫ ringHom = T.structureMap
  le_comap : T'.ideal ≤ T.ideal.comap ringHom.hom
  quasiFinite : ringHom.hom.QuasiFinite
  finiteType : ringHom.hom.FiniteType
  toX_comp : Spec.map (CommRingCat.ofHom (Ideal.quotientMap T.ideal ringHom.hom le_comap)) ≫
    T'.toX = T.toX

/-- Pairs over `X` and `k` form a category.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered. -/
instance : Category (X.ThickeningPair π) where
  Hom := ThickeningPair.Hom
  id T := ⟨𝟙 _, Category.comp_id _, fun _ h => h, .of_finite (.id _), .id _, by
    have e : CommRingCat.ofHom (Ideal.quotientMap T.ideal (CommRingCat.Hom.hom (𝟙 T.ring))
        (fun _ h => h : T.ideal ≤ T.ideal.comap (CommRingCat.Hom.hom (𝟙 T.ring)))) =
        𝟙 (CommRingCat.of (T.ring ⧸ T.ideal)) := by
      ext x; rfl
    have h := congrArg (fun q => Spec.map q ≫ T.toX) e
    exact h.trans (by simp only [Spec.map_id, Category.id_comp])⟩
  comp {T T' T''} f g := ⟨g.ringHom ≫ f.ringHom,
    by rw [← Category.assoc, g.structureMap_comp, f.structureMap_comp],
    g.le_comap.trans ((Ideal.comap_mono f.le_comap).trans_eq (Ideal.comap_comap _ _)),
    f.quasiFinite.comp g.quasiFinite, f.finiteType.comp g.finiteType, by
    have e : CommRingCat.ofHom (Ideal.quotientMap T.ideal (g.ringHom ≫ f.ringHom).hom
        (g.le_comap.trans ((Ideal.comap_mono f.le_comap).trans_eq (Ideal.comap_comap _ _)))) =
        CommRingCat.ofHom (Ideal.quotientMap T'.ideal g.ringHom.hom g.le_comap) ≫
          CommRingCat.ofHom (Ideal.quotientMap T.ideal f.ringHom.hom f.le_comap) := by
      ext x; rfl
    have h := congrArg (fun q => Spec.map q ≫ T''.toX) e
    exact h.trans (by simp only [Spec.map_comp, Category.assoc, g.toX_comp, f.toX_comp])⟩
  id_comp f := ThickeningPair.Hom.ext (Category.comp_id f.ringHom)
  comp_id f := ThickeningPair.Hom.ext (Category.id_comp f.ringHom)
  assoc f g h := ThickeningPair.Hom.ext (Category.assoc h.ringHom g.ringHom f.ringHom).symm

/-- A morphism of `X̂_cr`: a `k`-algebra map `O(Ŝ') → O(Ŝ)` with `φ(S) ⊆ S'`, `φ|_S` a morphism
over `X` and `φ|_S : S → S'` (not `φ` itself) quasi-finite of finite type, as for `f̂^!`.
See more: beilinson-drinfeld-hitchin, §7.10.2, unnumbered.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
@[ext]
structure ThickeningPair.FormalHom (T T' : X.ThickeningPair π) where
  /-- The ring map `O(Ŝ') → O(Ŝ)`. -/
  ringHom : T'.ring ⟶ T.ring
  structureMap_comp : T'.structureMap ≫ ringHom = T.structureMap
  le_comap : T'.ideal ≤ T.ideal.comap ringHom.hom
  quasiFinite : (Ideal.quotientMap T.ideal ringHom.hom le_comap).QuasiFinite
  finiteType : (Ideal.quotientMap T.ideal ringHom.hom le_comap).FiniteType
  toX_comp : Spec.map (CommRingCat.ofHom (Ideal.quotientMap T.ideal ringHom.hom le_comap)) ≫
    T'.toX = T.toX

variable (X π)

/-- The condition of `X_cr`: the ideal of `S` in `Ŝ` is nilpotent.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
def ThickeningPair.isNilpotent : ObjectProperty (X.ThickeningPair π) :=
  fun T => IsNilpotent T.ideal

/-- The condition of `X̂_cr`: `Ŝ = Spf R` is an affine adic formal scheme, `R` complete and
separated for the `I`-adic topology (so `Ŝ_red = S_red`).
See more: beilinson-drinfeld-hitchin, §7.10.2, unnumbered.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
def ThickeningPair.isAdicComplete : ObjectProperty (X.ThickeningPair π) :=
  fun T => IsAdicComplete T.ideal T.ring

/-- BD's category `X_cr` of pairs `(S, Ŝ)` over `X` and `k` with nilpotent ideal.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
abbrev Crystalline : Type (u + 1) := (ThickeningPair.isNilpotent X π).FullSubcategory

/-- BD's `X̂_cr`: pairs `(S, Ŝ)` over `X` and `k` with `Ŝ` an affine adic formal scheme;
morphisms are `ThickeningPair.FormalHom` (quasi-finite on the reductions).
See more: beilinson-drinfeld-hitchin, §7.10.2, unnumbered.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
structure FormalCrystalline where
  /-- The pair `(S, Ŝ)`. -/
  obj : X.ThickeningPair π
  isAdicComplete : ThickeningPair.isAdicComplete X π obj

/-- The category `X̂_cr`.
See more: beilinson-drinfeld-hitchin, §7.10.2, unnumbered. -/
instance : Category (X.FormalCrystalline π) where
  Hom T T' := ThickeningPair.FormalHom T.obj T'.obj
  id T := ⟨𝟙 _, Category.comp_id _, fun _ h => h,
    .of_finite (.of_surjective _ (Ideal.quotientMap_surjective fun x => ⟨x, rfl⟩)),
    .of_surjective _ (Ideal.quotientMap_surjective fun x => ⟨x, rfl⟩), by
    have e : CommRingCat.ofHom (Ideal.quotientMap T.obj.ideal (CommRingCat.Hom.hom (𝟙 T.obj.ring))
        (fun _ h => h : T.obj.ideal ≤ T.obj.ideal.comap (CommRingCat.Hom.hom (𝟙 T.obj.ring)))) =
        𝟙 (CommRingCat.of (T.obj.ring ⧸ T.obj.ideal)) := by
      ext x; rfl
    have h := congrArg (fun q => Spec.map q ≫ T.obj.toX) e
    exact h.trans (by simp only [Spec.map_id, Category.id_comp])⟩
  comp {T T' T''} f g :=
    have hle := g.le_comap.trans ((Ideal.comap_mono f.le_comap).trans_eq (Ideal.comap_comap _ _))
    have e : CommRingCat.ofHom (Ideal.quotientMap T.obj.ideal (g.ringHom ≫ f.ringHom).hom hle) =
        CommRingCat.ofHom (Ideal.quotientMap T'.obj.ideal g.ringHom.hom g.le_comap) ≫
          CommRingCat.ofHom (Ideal.quotientMap T.obj.ideal f.ringHom.hom f.le_comap) := by
      ext x; rfl
    have e' : Ideal.quotientMap T.obj.ideal (g.ringHom ≫ f.ringHom).hom hle =
        (Ideal.quotientMap T.obj.ideal f.ringHom.hom f.le_comap).comp
          (Ideal.quotientMap T'.obj.ideal g.ringHom.hom g.le_comap) :=
      congrArg CommRingCat.Hom.hom e
    ⟨g.ringHom ≫ f.ringHom, by rw [← Category.assoc, g.structureMap_comp, f.structureMap_comp],
      hle, by rw [e']; exact f.quasiFinite.comp g.quasiFinite,
      by rw [e']; exact f.finiteType.comp g.finiteType, by
      have h := congrArg (fun q => Spec.map q ≫ T''.obj.toX) e
      exact h.trans (by simp only [Spec.map_comp, Category.assoc, g.toX_comp, f.toX_comp])⟩
  id_comp f := ThickeningPair.FormalHom.ext (Category.comp_id f.ringHom)
  comp_id f := ThickeningPair.FormalHom.ext (Category.id_comp f.ringHom)
  assoc f g h := ThickeningPair.FormalHom.ext (Category.assoc h.ringHom g.ringHom f.ringHom).symm

/-- The inclusion `X_cr → X̂_cr`: a nilpotent ideal is adically complete, and the reduction
`R'/I' → R/I` of a quasi-finite ring map `R' → R` of finite type is quasi-finite of finite type.
See more: beilinson-drinfeld-hitchin, §7.10.2, unnumbered.
Catalogue: rt-def-enlarged-category-x-cr-permitting-formal. -/
def Crystalline.toFormal : X.Crystalline π ⥤ X.FormalCrystalline π where
  obj T := ⟨T.obj, by
    have hT : IsNilpotent T.obj.ideal := T.property
    obtain ⟨N, hN⟩ := hT
    have hpow : ∀ n, N ≤ n → T.obj.ideal ^ n = ⊥ := fun n hn =>
      le_bot_iff.1 ((Ideal.pow_le_pow_right hn).trans (hN.trans Ideal.zero_eq_bot).le)
    have hs : ∀ n, N ≤ n → (T.obj.ideal ^ n • ⊤ : Submodule T.obj.ring T.obj.ring) = ⊥ :=
      fun n hn => eq_bot_iff.2 (Submodule.smul_le.2 fun r hr _ _ => by
        rw [hpow n hn, Ideal.mem_bot] at hr
        rw [hr, zero_smul]
        exact Submodule.zero_mem _)
    refine { haus' := fun x hx => ?_, prec' := fun f hf => ⟨f N, fun n => ?_⟩ }
    · have h' := hx N
      rw [hs N le_rfl, SModEq.bot] at h'
      exact h'
    · rcases le_total n N with h | h
      · exact hf h
      · have h' := hf h
        rw [hs N le_rfl, SModEq.bot] at h'
        rw [hs n h, SModEq.bot]
        exact h'.symm⟩
  map {T T'} φ := ⟨φ.hom.ringHom, φ.hom.structureMap_comp, φ.hom.le_comap,
    RingHom.QuasiFinite.of_comp (g := Ideal.Quotient.mk T'.obj.ideal) (by
      rw [Ideal.quotientMap_comp_mk]
      exact (RingHom.QuasiFinite.of_finite
        (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)).comp φ.hom.quasiFinite),
    RingHom.FiniteType.of_comp_finiteType (f := Ideal.Quotient.mk T'.obj.ideal) (by
      rw [Ideal.quotientMap_comp_mk]
      exact (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
        φ.hom.finiteType),
    φ.hom.toX_comp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The variants of `X_cr` (§7.10.4): `S → X` étale (`P = @Etale`), an open embedding, an
isomorphism or a locally closed embedding (`P = @IsImmersion`).
See more: beilinson-drinfeld-hitchin, §7.10.4, unnumbered.
Catalogue: rt-con-crystalline-site. -/
abbrev Crystalline.variant (P : MorphismProperty Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := X.Crystalline π) fun T => P T.obj.toX

/-- `(S, Ŝ) ↦ Ŝ`.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
def Crystalline.toScheme : X.Crystalline π ⥤ Scheme.{u} where
  obj T := Spec T.obj.ring
  map φ := Spec.map φ.hom.ringHom
  map_id T := Spec.map_id T.obj.ring
  map_comp φ ψ := Spec.map_comp ψ.hom.ringHom φ.hom.ringHom

/-- On a locally Noetherian `X` the rings `O(Ŝ)` of `X_cr` are Noetherian.
See more: beilinson-drinfeld-hitchin, §7.10, unnumbered.
Catalogue: rt-con-crystalline-site. -/
instance _root_.ComplementaryLemmas.Crystal.isNoetherianRing {X} {π : X ⟶ Spec k} [IsLocallyNoetherian X]
    (T : X.Crystalline π) : IsNoetherianRing T.obj.ring := by
  have := T.obj.finiteType
  have hS : IsNoetherianRing (T.obj.ring ⧸ T.obj.ideal) :=
    isLocallyNoetherian_Spec.1 (LocallyOfFiniteType.isLocallyNoetherian T.obj.toX)
  obtain ⟨n, hn⟩ : IsNilpotent T.obj.ideal := T.property
  refine IsNoetherianRing.of_prime fun p hp =>
    Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := Ideal.Quotient.mk T.obj.ideal)
      (IsNoetherian.noetherian _) ?_ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker, inf_eq_right.2 (hp.le_of_pow_le (hn.trans_le bot_le))]
  exact T.obj.ideal_fg

/-- The morphisms `φ : (S, Ŝ) → (S', Ŝ')` of `X_cr` with `S = φ⁻¹(S')`: the ideal of `S` is
generated by that of `S'`.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
def _root_.ComplementaryLemmas.Crystal.cartesian : MorphismProperty (X.Crystalline π) :=
  fun T T' φ => T'.obj.ideal.map φ.hom.ringHom.hom = T.obj.ideal

/-- The étale crystalline topology: `{(S_i, Ŝ_i) → (S, Ŝ)}` covers if `{Ŝ_i → Ŝ}` is an étale
covering and each `S_i` is the preimage of `S` in `Ŝ_i`. (Without the second condition `(S, Ŝ)` would
be covered by `(S₀, Ŝ)` for every smaller `S₀ ⊆ S` with nilpotent ideal.)
Convention: the source names the first condition only; the second makes the ideal of `S` in `O(Ŝ)` the sheaf that the source takes it for.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
def crystallineTopology : GrothendieckTopology (X.Crystalline π) :=
  (etalePrecoverage.comap (Crystalline.toScheme X π) ⊓
    (ComplementaryLemmas.Crystal.cartesian X π).precoverage).toGrothendieck

/-- `O_cr(S, Ŝ) = O(Ŝ)`.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
def crystallineStructurePresheaf : (X.Crystalline π)ᵒᵖ ⥤ CommRingCat.{u} where
  obj T := T.unop.obj.ring
  map φ := φ.unop.hom.ringHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `O*_cr(S, Ŝ) = O(Ŝ)ˣ`.
See more: beilinson-drinfeld-hitchin, §7.10.16, unnumbered.
Catalogue: rt-con-crystalline-site. -/
def crystallineUnits : (X.Crystalline π)ᵒᵖ ⥤ CommGrpCat.{u} :=
  crystallineStructurePresheaf X π ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units

end Site

/-- A D-crystal on the locally Noetherian scheme `X` over `k`: `O(Ŝ)`-modules `M_Ŝ` with
`α_φ : M_Ŝ ≅ φ^! M_Ŝ'`, compatible with composition. Another choice `sh` of the pullbacks gives the
same D-crystals (`ComplementaryLemmas.UpperShriek.crystalEquivalence`). In the source `X` is locally of
finite type over `k = ℂ`.
See more: beilinson-drinfeld-hitchin, Definition 7.10.3.
Catalogue: rt-def-d-crystal-x. -/
structure DCrystal (sh : CommRingCat.UpperShriek.{u}) {k : CommRingCat.{u}} (X : Scheme.{u})
    [IsLocallyNoetherian X] (π : X ⟶ Spec k) where
  /-- The module `M_Ŝ`. -/
  obj (T : X.Crystalline π) : ModuleCat.{u} T.obj.ring
  /-- The identification `α_φ`. -/
  iso {T T' : X.Crystalline π} (φ : T ⟶ T') :
    obj T ≅ (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).obj (obj T')
  iso_comp {T T' T'' : X.Crystalline π} (φ : T ⟶ T') (ψ : T' ⟶ T'') :
    iso (φ ≫ ψ) ≪≫ (sh.compIso ψ.hom.ringHom φ.hom.ringHom ψ.hom.quasiFinite ψ.hom.finiteType
      φ.hom.quasiFinite φ.hom.finiteType).app (obj T'') =
      iso φ ≪≫ (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).mapIso (iso ψ)

section DCrystal

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k} {sh : CommRingCat.UpperShriek.{u}}

/-- A morphism of D-crystals: module maps commuting with the `α_φ`.
See more: beilinson-drinfeld-hitchin, Definition 7.10.3.
Catalogue: rt-def-d-crystal-x. -/
@[ext]
structure DCrystal.Hom [IsLocallyNoetherian X] (M N : DCrystal sh X π) where
  /-- The component at `(S, Ŝ)`. -/
  app (T : X.Crystalline π) : M.obj T ⟶ N.obj T
  naturality {T T' : X.Crystalline π} (φ : T ⟶ T') : app T ≫ (N.iso φ).hom =
    (M.iso φ).hom ≫ (sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType).map (app T')

/-- The category `M_D(X)` of D-crystals.
See more: beilinson-drinfeld-hitchin, Definition 7.10.3. -/
instance [IsLocallyNoetherian X] : Category (DCrystal sh X π) where
  Hom := DCrystal.Hom
  id M := ⟨fun _ => 𝟙 _, fun _ => by
    simp only [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]⟩
  comp f g := ⟨fun T => f.app T ≫ g.app T, fun φ => by
    rw [Category.assoc, g.naturality, reassoc_of% f.naturality, Functor.map_comp]⟩
  id_comp f := DCrystal.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := DCrystal.Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := DCrystal.Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- `(S, Ŝ, j) ↦ (S, Ŝ, e j)` for a rule `e` sending maps to `X` to maps to `Y`, natural in the
source, over `Spec k` and preserving quasi-finiteness and finite type (`Crystalline.map f` is
`e = (· ≫ f)`; stating it for general `e` makes `map (f ≫ g) = map f ⋙ map g` a congruence in
`e`).
See more: beilinson-drinfeld-hitchin, §7.10.5, unnumbered.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
def Crystalline.mapOf {Y : Scheme.{u}} {πY : Y ⟶ Spec k}
    (e : ∀ Z : Scheme.{u}, (Z ⟶ X) → (Z ⟶ Y))
    (he : ∀ (Z Z' : Scheme.{u}) (a : Z ⟶ Z') (b : Z' ⟶ X), e Z (a ≫ b) = a ≫ e Z' b)
    (hπ : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), e Z j ≫ πY = j ≫ π)
    (hq : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), LocallyQuasiFinite j → LocallyQuasiFinite (e Z j))
    (ht : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), LocallyOfFiniteType j → LocallyOfFiniteType (e Z j)) :
    X.Crystalline π ⥤ Y.Crystalline πY where
  obj T := ⟨⟨T.obj.ring, T.obj.structureMap, T.obj.ideal, e _ T.obj.toX,
    hq _ _ T.obj.quasiFinite, ht _ _ T.obj.finiteType, T.obj.ideal_fg,
    (hπ _ _).trans T.obj.toX_comp_π⟩, T.property⟩
  map φ := ⟨⟨φ.hom.ringHom, φ.hom.structureMap_comp, φ.hom.le_comap, φ.hom.quasiFinite,
    φ.hom.finiteType, by rw [← he, φ.hom.toX_comp]⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `(S, Ŝ, j) ↦ (S, Ŝ, f ∘ j)` along a quasi-finite `f : X → Y` of finite type over `Spec k`.
See more: beilinson-drinfeld-hitchin, §7.10.5, unnumbered.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
def Crystalline.map {Y : Scheme.{u}} {πY : Y ⟶ Spec k} (f : X ⟶ Y) (hf : f ≫ πY = π)
    [LocallyQuasiFinite f] [LocallyOfFiniteType f] : X.Crystalline π ⥤ Y.Crystalline πY :=
  Crystalline.mapOf (fun _ j => j ≫ f) (fun _ _ a b => Category.assoc a b f)
    (fun _ j => by rw [Category.assoc, hf])
    (fun _ _ hj => MorphismProperty.comp_mem _ _ _ hj ‹_›)
    (fun _ _ hj => MorphismProperty.comp_mem _ _ _ hj ‹_›)

/-- The restriction `M_D(Y) → M_D(X)` along a rule `e` as in `Crystalline.mapOf`.
See more: beilinson-drinfeld-hitchin, §7.10.5, unnumbered.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
def DCrystal.restrictOf [IsLocallyNoetherian X] {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {πY : Y ⟶ Spec k}
    (e : ∀ Z : Scheme.{u}, (Z ⟶ X) → (Z ⟶ Y))
    (he : ∀ (Z Z' : Scheme.{u}) (a : Z ⟶ Z') (b : Z' ⟶ X), e Z (a ≫ b) = a ≫ e Z' b)
    (hπ : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), e Z j ≫ πY = j ≫ π)
    (hq : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), LocallyQuasiFinite j → LocallyQuasiFinite (e Z j))
    (ht : ∀ (Z : Scheme.{u}) (j : Z ⟶ X), LocallyOfFiniteType j → LocallyOfFiniteType (e Z j)) :
    DCrystal sh Y πY ⥤ DCrystal sh X π where
  obj M := ⟨fun T => M.obj ((Crystalline.mapOf e he hπ hq ht).obj T),
    fun φ => M.iso ((Crystalline.mapOf e he hπ hq ht).map φ),
    fun φ ψ => M.iso_comp ((Crystalline.mapOf e he hπ hq ht).map φ)
      ((Crystalline.mapOf e he hπ hq ht).map ψ)⟩
  map g := ⟨fun T => g.app ((Crystalline.mapOf e he hπ hq ht).obj T),
    fun φ => g.naturality ((Crystalline.mapOf e he hπ hq ht).map φ)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The restriction `M_D(Y) → M_D(X)` along `f` over `Spec k` (for `f` étale: the transition
functors of the fibered category `M_D(X_ét)` over the small étale site).
See more: beilinson-drinfeld-hitchin, §7.10.5, unnumbered.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
def DCrystal.restrict [IsLocallyNoetherian X] {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {πY : Y ⟶ Spec k} (f : X ⟶ Y) (hf : f ≫ πY = π) [LocallyQuasiFinite f] [LocallyOfFiniteType f] :
    DCrystal sh Y πY ⥤ DCrystal sh X π :=
  DCrystal.restrictOf (fun _ j => j ≫ f) (fun _ _ a b => Category.assoc a b f)
    (fun _ j => by rw [Category.assoc, hf])
    (fun _ _ hj => MorphismProperty.comp_mem _ _ _ hj ‹_›)
    (fun _ _ hj => MorphismProperty.comp_mem _ _ _ hj ‹_›)

/-- An étale morphism is locally quasi-finite.
See more: beilinson-drinfeld-hitchin, §7.10.5, unnumbered. -/
instance (priority := low) locallyQuasiFinite_of_etale {Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h : (f.appLE U V e).hom.Etale := HasRingHomProperty.appLE @Etale f (inferInstance) U V e
  algebraize [(f.appLE U V e).hom]
  have : Algebra.Etale Γ(Y, U) Γ(X, V) := h
  exact (inferInstance : Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

/-- An étale `U → X` over a locally Noetherian `X` is locally Noetherian.
See more: beilinson-drinfeld-hitchin, §7.10.5, unnumbered.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
instance _root_.ComplementaryLemmas.Crystal.isLocallyNoetherian_left [IsLocallyNoetherian X]
    (U : X.Etale) : IsLocallyNoetherian U.left :=
  LocallyOfFiniteType.isLocallyNoetherian (Y := X) U.hom

variable (sh X π) in
/-- `U ↦ M_D(U)`, `f ↦ restrict f` on the small étale site, as a functor to `Cat` (`U` over
`Spec k` through `X`).
See more: beilinson-drinfeld-hitchin, §7.10.5, unnumbered.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
def DCrystal.etaleFunctor [IsLocallyNoetherian X] : X.Etaleᵒᵖ ⥤ Cat where
  obj U := Cat.of (DCrystal sh U.unop.left (U.unop.hom ≫ π))
  map f := (DCrystal.restrict f.unop.left
    (by rw [← Category.assoc, MorphismProperty.Over.w f.unop])).toCatHom
  map_id U := Cat.Hom.ext (by
    have key : ∀ (e : ∀ Z : Scheme.{u}, (Z ⟶ U.unop.left) → (Z ⟶ U.unop.left)),
        e = (fun _ j => j) →
        ∀ (he : ∀ (Z Z' : Scheme.{u}) (a : Z ⟶ Z') (b : Z' ⟶ U.unop.left),
            e Z (a ≫ b) = a ≫ e Z' b)
          (hπ : ∀ (Z : Scheme.{u}) (j : Z ⟶ U.unop.left),
            e Z j ≫ (U.unop.hom ≫ π) = j ≫ (U.unop.hom ≫ π))
          (hq : ∀ (Z : Scheme.{u}) (j : Z ⟶ U.unop.left),
            LocallyQuasiFinite j → LocallyQuasiFinite (e Z j))
          (ht : ∀ (Z : Scheme.{u}) (j : Z ⟶ U.unop.left),
            LocallyOfFiniteType j → LocallyOfFiniteType (e Z j)),
        DCrystal.restrictOf (sh := sh) e he hπ hq ht = 𝟭 _ := by
      intro e h; subst h; intros; rfl
    exact key _ (funext fun _ => funext fun j => Category.comp_id j) _ _ _ _)
  map_comp {U V W} f g := Cat.Hom.ext (by
    have key : ∀ (e e' : ∀ Z : Scheme.{u}, (Z ⟶ W.unop.left) → (Z ⟶ U.unop.left)), e = e' →
        ∀ (he : ∀ (Z Z' : Scheme.{u}) (a : Z ⟶ Z') (b : Z' ⟶ W.unop.left),
            e Z (a ≫ b) = a ≫ e Z' b)
          (hπ : ∀ (Z : Scheme.{u}) (j : Z ⟶ W.unop.left),
            e Z j ≫ (U.unop.hom ≫ π) = j ≫ (W.unop.hom ≫ π))
          (hq : ∀ (Z : Scheme.{u}) (j : Z ⟶ W.unop.left),
            LocallyQuasiFinite j → LocallyQuasiFinite (e Z j))
          (ht : ∀ (Z : Scheme.{u}) (j : Z ⟶ W.unop.left),
            LocallyOfFiniteType j → LocallyOfFiniteType (e Z j))
          (he' : ∀ (Z Z' : Scheme.{u}) (a : Z ⟶ Z') (b : Z' ⟶ W.unop.left),
            e' Z (a ≫ b) = a ≫ e' Z' b)
          (hπ' : ∀ (Z : Scheme.{u}) (j : Z ⟶ W.unop.left),
            e' Z j ≫ (U.unop.hom ≫ π) = j ≫ (W.unop.hom ≫ π))
          (hq' : ∀ (Z : Scheme.{u}) (j : Z ⟶ W.unop.left),
            LocallyQuasiFinite j → LocallyQuasiFinite (e' Z j))
          (ht' : ∀ (Z : Scheme.{u}) (j : Z ⟶ W.unop.left),
            LocallyOfFiniteType j → LocallyOfFiniteType (e' Z j)),
        DCrystal.restrictOf (sh := sh) e he hπ hq ht = DCrystal.restrictOf e' he' hπ' hq' ht' := by
      intro e e' h; subst h; intros; rfl
    exact key _ (fun _ j => (j ≫ g.unop.left) ≫ f.unop.left)
      (funext fun _ => funext fun j => (Category.assoc j _ _).symm) _ _ _ _
      (fun _ _ a b => by simp only [Category.assoc])
      (fun _ j => by
        simp only [Category.assoc]
        rw [← Category.assoc f.unop.left, MorphismProperty.Over.w f.unop,
          ← Category.assoc g.unop.left, MorphismProperty.Over.w g.unop])
      (fun _ _ hj => MorphismProperty.comp_mem _ _ _
        (MorphismProperty.comp_mem _ _ _ hj inferInstance) inferInstance)
      (fun _ _ hj => MorphismProperty.comp_mem _ _ _
        (MorphismProperty.comp_mem _ _ _ hj inferInstance) inferInstance))

variable (sh X π) in
/-- The fibered category `M_D(X_ét)` over the small étale site, as a pseudofunctor `U ↦ M_D(U)`
(composition isomorphisms `eqToIso`).
See more: beilinson-drinfeld-hitchin, §7.10.5, unnumbered.
Catalogue: rt-def-fibered-category-m-d-small-tale-site. -/
def DCrystal.etalePseudofunctor [IsLocallyNoetherian X] :
    Pseudofunctor (LocallyDiscrete X.Etaleᵒᵖ) Cat :=
  (DCrystal.etaleFunctor X π sh).toPseudofunctor'

end DCrystal

section Infinitesimal

variable {X : Scheme.{u}}

/-- An object `(U ⊂ V)` of Simpson's `Inf(X/S)`: an `X`-scheme `U`, an `S`-scheme `V` and a
closed immersion `U ↪ V` over `S` whose ideal sheaf `I` has `I^k = 0` for some `k` (Mathlib's
`IsNilpotent ι.ker`, as in `Scheme.FormallyUnramified.hom_ext`).
See more: Simpson, Moduli of representations II, §8, unnumbered (Crystals of schemes).
Catalogue: rt-def-infinitesimal-site-category-infinitesimal-thickenings. -/
structure InfinitesimalThickening {S : Scheme.{u}} (p : X ⟶ S) where
  /-- The subscheme `U`. -/
  sub : Scheme.{u}
  /-- The thickening `V`. -/
  ambient : Scheme.{u}
  /-- The structure map `U → X`. -/
  toX : sub ⟶ X
  /-- The structure map `V → S`. -/
  toS : ambient ⟶ S
  /-- The closed immersion `ι : U ↪ V`. -/
  ι : sub ⟶ ambient
  isClosedImmersion : IsClosedImmersion ι
  comm : ι ≫ toS = toX ≫ p
  nilpotent : IsNilpotent ι.ker

variable {S : Scheme.{u}} {p : X ⟶ S}

/-- A morphism of `Inf(X/S)`: an `S`-map `V → V'` restricting to an `X`-map `U → U'`.
See more: Simpson, Moduli of representations II, §8, unnumbered (Crystals of schemes).
Catalogue: rt-def-infinitesimal-site-category-infinitesimal-thickenings. -/
@[ext]
structure InfinitesimalThickening.Hom (T T' : InfinitesimalThickening p) where
  /-- The map `V → V'`. -/
  hom : T.ambient ⟶ T'.ambient
  comm : hom ≫ T'.toS = T.toS
  restrict : ∃ g : T.sub ⟶ T'.sub, T.ι ≫ hom = g ≫ T'.ι ∧ g ≫ T'.toX = T.toX

/-- Simpson's category `Inf(X/S)`.
See more: Simpson, Moduli of representations II, §8, unnumbered (Crystals of schemes). -/
instance : Category (InfinitesimalThickening p) where
  Hom := InfinitesimalThickening.Hom
  id T := ⟨𝟙 _, Category.id_comp _, 𝟙 _, (Category.comp_id _).trans (Category.id_comp _).symm,
    Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.comm, f.comm], by
    obtain ⟨a, ha, ha'⟩ := f.restrict
    obtain ⟨b, hb, hb'⟩ := g.restrict
    exact ⟨a ≫ b, by rw [reassoc_of% ha, hb, Category.assoc], by rw [Category.assoc, hb', ha']⟩⟩
  id_comp f := InfinitesimalThickening.Hom.ext (Category.id_comp f.hom)
  comp_id f := InfinitesimalThickening.Hom.ext (Category.comp_id f.hom)
  assoc f g h := InfinitesimalThickening.Hom.ext (Category.assoc f.hom g.hom h.hom)

variable (p) in
/-- The condition of `Inf_X(X/S)`: some `S`-map `V → X` extends `U → X` (not part of the data).
See more: Simpson, Moduli of representations II, §8, unnumbered (Crystals of schemes).
Catalogue: rt-def-subcategory-inf-x-thickenings-admitting-retraction-x. -/
def InfinitesimalThickening.admitsRetraction : ObjectProperty (InfinitesimalThickening p) :=
  fun T => ∃ r : T.ambient ⟶ X, T.ι ≫ r = T.toX ∧ r ≫ p = T.toS

end Infinitesimal

end AlgebraicGeometry.Scheme
