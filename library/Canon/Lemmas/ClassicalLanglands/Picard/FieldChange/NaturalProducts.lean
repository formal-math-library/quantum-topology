import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPairs
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps

/-!
# Natural products after a change of the base

Prestacks in groupoids over two base rings may have products of points.  A functor between their
categories of points that respects the products of objects and of morphisms commutes with the
product maps, up to isomorphism.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.IsFibreHom`: morphisms of points over equalities of algebras.

## Main results

* `FurtherTheory.PairProduct.IsNaturalProduct.exists_natTrans`: functors and product maps commute.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open Pseudofunctor.Grothendieck (fibreInclusion)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Functor

/-- Morphisms between the values of two functors at objects that are all objects, natural among
these, are the components of a transformation. -/
theorem exists_natTrans_of_values {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    {ι : Type*} (s : ι → C) (hs : ∀ P, ∃ i, P = s i) (t : ∀ i, F.obj (s i) ⟶ G.obj (s i))
    (ht : ∀ {i j} (ν : s i ⟶ s j), F.map ν ≫ t j = t i ≫ G.map ν) :
    ∃ τ : F ⟶ G, ∀ i, τ.app (s i) = t i := by
  choose r hr using hs
  let τ : F ⟶ G := {
    app P := F.map (eqToHom (hr P)) ≫ t (r P) ≫ G.map (eqToHom (hr P).symm)
    naturality P Q μ := by
      have h := ht (eqToHom (hr P).symm ≫ μ ≫ eqToHom (hr Q))
      simp only [Functor.map_comp, Category.assoc] at h
      rw [← cancel_epi (F.map (eqToHom (hr P).symm)), reassoc_of% h]
      simp [← Functor.map_comp, ← Functor.map_comp_assoc] }
  refine ⟨τ, fun i => ?_⟩
  have h := ht (eqToHom (hr (s i)))
  change F.map (eqToHom (hr (s i))) ≫ t (r (s i)) ≫ G.map (eqToHom (hr (s i)).symm) = t i
  rw [reassoc_of% h, ← Functor.map_comp]
  simp

end CategoryTheory.Functor

namespace DerivedGeometry.ClassicalPrestack

section

variable {k : Type u} [CommRing k] {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  (hΦ : ∀ R, IsGroupoid (Φ.obj R)) {R S : CommAlgCat.{u} k}

/-- An object of a groupoid as a point. -/
def pointAt (x : Φ.obj ⟨R⟩) : (ofPseudofunctor Φ hΦ).obj :=
  (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ)

/-- A morphism over a map of algebras as a morphism of points. -/
def homAt (f : R ⟶ S) {x : Φ.obj ⟨R⟩} {y : Φ.obj ⟨S⟩} (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ y) :
    pointAt hΦ x ⟶ pointAt hΦ y :=
  (⟨f, u⟩ : (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨S, y⟩)

/-- A morphism of a groupoid as a morphism of points. -/
def fibreHomAt {x y : Φ.obj ⟨R⟩} (c : x ⟶ y) : pointAt hΦ x ⟶ pointAt hΦ y :=
  (fibreInclusion Φ R).map c

theorem fibreHomAt_comp_homAt (g : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩} {c : x ⟶ y}
    {c' : x' ⟶ y'} {u : (Φ.map g.toLoc).toFunctor.obj y ⟶ y'}
    {v : (Φ.map g.toLoc).toFunctor.obj x ⟶ x'}
    (h : (Φ.map g.toLoc).toFunctor.map c ≫ u = v ≫ c') :
    fibreHomAt hΦ c ≫ homAt hΦ g u = homAt hΦ g v ≫ fibreHomAt hΦ c' :=
  (Pseudofunctor.Grothendieck.comp_fibreInclusion_map g v u c c' h.symm).symm

end

section

variable {k : Type u} [CommRing k] (Z : ClassicalPrestack k)

/-- A morphism of points over the equality of their algebras. -/
def IsFibreHom {a b : Z.obj} (φ : a ⟶ b) : Prop :=
  ∃ e, Z.p.map φ = eqToHom e

variable {Z}

theorem IsFibreHom.comp {a b c : Z.obj} {φ : a ⟶ b} {ψ : b ⟶ c} (hφ : Z.IsFibreHom φ)
    (hψ : Z.IsFibreHom ψ) : Z.IsFibreHom (φ ≫ ψ) := by
  obtain ⟨e, he⟩ := hφ
  obtain ⟨e', he'⟩ := hψ
  exact ⟨e.trans e', by rw [Functor.map_comp, he, he', eqToHom_trans]⟩

theorem isFibreHom_eqToHom {a b : Z.obj} (h : a = b) : Z.IsFibreHom (eqToHom h) :=
  ⟨congrArg Z.p.obj h, eqToHom_map Z.p h⟩

theorem IsFibreHom.isIso {a b : Z.obj} {φ : a ⟶ b} (hφ : Z.IsFibreHom φ) : IsIso φ := by
  obtain ⟨e, he⟩ := hφ
  have : IsIso (Z.p.map φ) := he ▸ inferInstance
  have := Z.isStronglyCocartesian φ
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map φ) φ

/-- Functors over a functor of algebras keep such morphisms. -/
theorem IsFibreHom.map {κ : Type u} [CommRing κ] {Y : ClassicalPrestack κ}
    {ρ : CommAlgCat.{u} κ ⥤ CommAlgCat.{u} k} {E : Y.obj ⥤ Z.obj} (w : E ⋙ Z.p = Y.p ⋙ ρ)
    {a b : Y.obj} {φ : a ⟶ b} (hφ : Y.IsFibreHom φ) : Z.IsFibreHom (E.map φ) := by
  obtain ⟨e, he⟩ := hφ
  have h := Functor.congr_hom w φ
  rw [Functor.comp_map, Functor.comp_map, he, eqToHom_map, eqToHom_trans, eqToHom_trans] at h
  exact ⟨_, h⟩

theorem IsFibreHom.inv {a b : Z.obj} {φ : a ⟶ b} (hφ : Z.IsFibreHom φ) [IsIso φ] :
    Z.IsFibreHom (CategoryTheory.inv φ) := by
  obtain ⟨e, he⟩ := hφ
  exact ⟨e.symm, by rw [Functor.map_inv]; simp [he]⟩

end

/-- Squares of morphisms to restrictions commute up to isomorphism if those of points do. -/
theorem nonempty_comp_restrictFieldMap {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
    {Y Y' : ClassicalPrestack K} {V W : ClassicalPrestack k}
    {a : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory} {m : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {E : Y.toBasedCategory ⥤ᵇ (W.restrictField K).toBasedCategory}
    {P : Y'.toBasedCategory ⥤ᵇ (V.restrictField K).toBasedCategory}
    (h : ∃ τ : a.toFunctor ⋙ E.toFunctor ⋙ forgetScalars W ⟶
      (P.toFunctor ⋙ forgetScalars V) ⋙ m.toFunctor, ∀ y, W.IsFibreHom (τ.app y)) :
    Nonempty (a.comp E ⟶ P.comp (restrictFieldMap K m)) :=
  h.elim fun τ hτ => ⟨homToRestrictField τ hτ⟩

end DerivedGeometry.ClassicalPrestack

namespace FurtherTheory.PairProduct

variable {κ k : Type u} [CommRing κ] [CommRing k]
  {Φ : LocallyDiscrete (CommAlgCat.{u} κ) ⥤ᵖ Cat.{u, u + 1}} (hΦ : ∀ R, IsGroupoid (Φ.obj R))
  {Ψ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}} (hΨ : ∀ R, IsGroupoid (Ψ.obj R))
  {W : ClassicalPrestack κ} {W' : ClassicalPrestack k}
  {m : W.toBasedCategory ⥤ᵇ (ofPseudofunctor Φ hΦ).toBasedCategory}
  {m' : W'.toBasedCategory ⥤ᵇ (ofPseudofunctor Ψ hΨ).toBasedCategory}
  {pair : ∀ {R : CommAlgCat.{u} κ}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → W.obj}
  {pairHom : ∀ {R S : CommAlgCat.{u} κ} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
    ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
      (pair x y ⟶ pair x' y')}
  {s : ∀ {R : CommAlgCat.{u} κ}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
  {sh : ∀ {R S : CommAlgCat.{u} κ} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
    ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
      ((Φ.map f.toLoc).toFunctor.obj (s x y) ⟶ s x' y')}
  {pair' : ∀ {R : CommAlgCat.{u} k}, Ψ.obj ⟨R⟩ → Ψ.obj ⟨R⟩ → W'.obj}
  {pairHom' : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Ψ.obj ⟨R⟩} {x' y' : Ψ.obj ⟨S⟩},
    ((Ψ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Ψ.map f.toLoc).toFunctor.obj y ⟶ y') →
      (pair' x y ⟶ pair' x' y')}
  {t : ∀ {R : CommAlgCat.{u} k}, Ψ.obj ⟨R⟩ → Ψ.obj ⟨R⟩ → Ψ.obj ⟨R⟩}
  {th : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Ψ.obj ⟨R⟩} {x' y' : Ψ.obj ⟨S⟩},
    ((Ψ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Ψ.map f.toLoc).toFunctor.obj y ⟶ y') →
      ((Ψ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}

/-- **Natural products and a change of the base**: a functor of points that respects products
commutes with natural products up to isomorphism. -/
theorem IsNaturalProduct.exists_natTrans
    (h : IsNaturalProduct Φ (ofPseudofunctor Φ hΦ) W m pair pairHom
      (fun x y => pointAt hΦ (s x y)) fun f _ _ _ _ u v => homAt hΦ f (sh f u v))
    (h' : IsNaturalProduct Ψ (ofPseudofunctor Ψ hΨ) W' m' pair' pairHom'
      (fun x y => pointAt hΨ (t x y)) fun f _ _ _ _ u v => homAt hΨ f (th f u v))
    (hp : ∀ w, ∃ (R : CommAlgCat.{u} κ) (x y : Φ.obj ⟨R⟩), w = pair x y)
    (hph : ∀ {R S : CommAlgCat.{u} κ} {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
      (ν : pair x y ⟶ pair x' y'), ∃ f u v, ν = pairHom f u v)
    {ρ : CommAlgCat.{u} κ ⥤ CommAlgCat.{u} k}
    {E : (ofPseudofunctor Φ hΦ).obj ⥤ (ofPseudofunctor Ψ hΨ).obj}
    (wE : E ⋙ (ofPseudofunctor Ψ hΨ).p = (ofPseudofunctor Φ hΦ).p ⋙ ρ) {P : W.obj ⥤ W'.obj}
    {o : ∀ {R : CommAlgCat.{u} κ}, Φ.obj ⟨R⟩ → Ψ.obj ⟨ρ.obj R⟩}
    {oh : ∀ {R S : CommAlgCat.{u} κ} (f : R ⟶ S) {x : Φ.obj ⟨R⟩} {y : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ y) →
        ((Ψ.map (ρ.map f).toLoc).toFunctor.obj (o x) ⟶ o y)}
    (hE : ∀ {R : CommAlgCat.{u} κ} (x : Φ.obj ⟨R⟩), E.obj (pointAt hΦ x) = pointAt hΨ (o x))
    (hEh : ∀ {R S : CommAlgCat.{u} κ} (f : R ⟶ S) {x : Φ.obj ⟨R⟩} {y : Φ.obj ⟨S⟩}
      (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ y),
      E.map (homAt hΦ f u) ≍ homAt hΨ (ρ.map f) (oh f u))
    (hP : ∀ {R : CommAlgCat.{u} κ} (x y : Φ.obj ⟨R⟩), P.obj (pair x y) = pair' (o x) (o y))
    (hPh : ∀ {R S : CommAlgCat.{u} κ} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
      (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x') (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y'),
      P.map (pairHom f u v) ≍ pairHom' (ρ.map f) (oh f u) (oh f v))
    (c : ∀ {R : CommAlgCat.{u} κ} (x y : Φ.obj ⟨R⟩), o (s x y) ⟶ t (o x) (o y))
    (hc : ∀ {R S : CommAlgCat.{u} κ} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
      (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x') (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y'),
      (Ψ.map (ρ.map f).toLoc).toFunctor.map (c x y) ≫ th (ρ.map f) (oh f u) (oh f v) =
        oh f (sh f u v) ≫ c x' y') :
    ∃ τ : m.toFunctor ⋙ E ⟶ P ⋙ m'.toFunctor,
      ∀ w, (ofPseudofunctor Ψ hΨ).IsFibreHom (τ.app w) := by
  obtain ⟨e, he, hn⟩ := h
  obtain ⟨e', he', hn'⟩ := h'
  have ve {R : CommAlgCat.{u} κ} (x y : Φ.obj ⟨R⟩) : (ofPseudofunctor Φ hΦ).IsFibreHom (e R x y) :=
    exists_map_eq_eqToHom _ (he R x y)
  have ve' {R : CommAlgCat.{u} k} (x y : Ψ.obj ⟨R⟩) :
      (ofPseudofunctor Ψ hΨ).IsFibreHom (e' R x y) :=
    exists_map_eq_eqToHom _ (he' R x y)
  have ie {R : CommAlgCat.{u} κ} (x y : Φ.obj ⟨R⟩) : IsIso (e R x y) := (ve x y).isIso
  let T {R : CommAlgCat.{u} κ} (x y : Φ.obj ⟨R⟩) :
      E.obj (m.obj (pair x y)) ⟶ m'.obj (P.obj (pair x y)) :=
    E.map (inv (e R x y)) ≫ eqToHom (hE (s x y)) ≫ fibreHomAt hΨ (c x y) ≫
      e' (ρ.obj R) (o x) (o y) ≫ eqToHom (congrArg m'.obj (hP x y).symm)
  have hT {R S : CommAlgCat.{u} κ} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
      (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x') (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') :
      E.map (m.map (pairHom f u v)) ≫ T x' y' = T x y ≫ m'.map (P.map (pairHom f u v)) := by
    have h₁ : m.map (pairHom f u v) ≫ inv (e S x' y') =
        inv (e R x y) ≫ homAt hΦ f (sh f u v) := by
      rw [IsIso.comp_inv_eq, Category.assoc, ← hn, IsIso.inv_hom_id_assoc]
    have h₂ : E.map (homAt hΦ f (sh f u v)) = eqToHom (hE (s x y)) ≫
        homAt hΨ (ρ.map f) (oh f (sh f u v)) ≫ eqToHom (hE (s x' y')).symm :=
      (conj_eqToHom_iff_heq _ _ (hE (s x y)) (hE (s x' y'))).2 (hEh f (sh f u v))
    have h₃ : P.map (pairHom f u v) = eqToHom (hP x y) ≫ pairHom' (ρ.map f) (oh f u) (oh f v) ≫
        eqToHom (hP x' y').symm := (conj_eqToHom_iff_heq _ _ (hP x y) (hP x' y')).2 (hPh f u v)
    have h₄ := fibreHomAt_comp_homAt hΨ (ρ.map f) (hc f u v)
    have h₅ := hn' _ _ (ρ.map f) _ _ _ _ (oh f u) (oh f v)
    simp only [T, Category.assoc]
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, h₃]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← reassoc_of% h₄, ← reassoc_of% h₅]
  obtain ⟨τ, hτ⟩ := Functor.exists_natTrans_of_values (F := m.toFunctor ⋙ E)
    (G := P ⋙ m'.toFunctor) (fun i : Σ R : CommAlgCat.{u} κ, Φ.obj ⟨R⟩ × Φ.obj ⟨R⟩ =>
      pair i.2.1 i.2.2) (fun w => by
        obtain ⟨R, x, y, rfl⟩ := hp w
        exact ⟨⟨R, x, y⟩, rfl⟩) (fun i => T i.2.1 i.2.2) fun {i j} ν => by
          obtain ⟨f, u, v, rfl⟩ := hph ν
          exact hT f u v
  refine ⟨τ, fun w => ?_⟩
  obtain ⟨R, x, y, rfl⟩ := hp w
  rw [show τ.app (pair x y) = T x y from hτ ⟨R, x, y⟩]
  exact ((ve x y).inv.map wE).comp ((isFibreHom_eqToHom _).comp
    (IsFibreHom.comp ⟨rfl, rfl⟩ ((ve' _ _).comp (isFibreHom_eqToHom _))))

end FurtherTheory.PairProduct

end
