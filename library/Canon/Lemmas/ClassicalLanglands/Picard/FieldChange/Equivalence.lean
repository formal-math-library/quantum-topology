import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Stack
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Isomorphism
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.UnderField
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses

/-!
# The Picard stack after a change of the base ring is the restriction

Let `K` be an algebra over `k` and `X` a scheme over `k`.  Inverse image along the isomorphisms of
the products of `X_K` over `K` with those of `X` over `k` is bijective on isomorphisms of line
bundles, and reaches every line bundle.

## Main results

* `AlgebraicGeometry.LineBundleTensor.bijective_changeFiberHom`: inverse images along isomorphisms.
* `ClassicalLanglands.isPointEquivalence_picardFieldChange`: the Picard stack of `X_K` is the
  restriction of that of `X`.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.LineBundleTensor
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open CommAlgCat (restrictScalarsAlgebraMap)

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {P P' Q Q' : Scheme.{u}} {s : Q ⟶ P} {s' : Q' ⟶ P'} [IsIso s'] {f : P' ⟶ P} {g : Q' ⟶ Q}
  (e : s' ≫ f = g ≫ s) {L : P.Modules} {L' : P'.Modules}

/-- Moving maps out of inverse images along a square with an isomorphism is bijective. -/
theorem bijective_squarePullback :
    Function.Bijective (squarePullback e : ((pullback f).obj L ⟶ L') → _) := by
  let E := pullbackEquivalence (asIso s')
  let c := pullbackCompCongrIso rfl L ≪≫ (pullbackCompCongrIso e L).symm
  have h (u : (pullback f).obj L ⟶ L') : squarePullback e u = c.hom ≫ E.functor.map u :=
    (Category.assoc _ _ _).symm
  refine ⟨fun u v huv => E.functor.map_injective ((cancel_epi c.hom).1 ?_), fun w => ?_⟩
  · exact (h u).symm.trans (huv.trans (h v))
  · exact ⟨E.functor.preimage (c.inv ≫ w), (h _).trans ((congrArg (c.hom ≫ ·)
      (E.functor.map_preimage _)).trans (Iso.hom_inv_id_assoc c w))⟩

theorem isIso_of_squarePullback (u : (pullback f).obj L ⟶ L') (hu : IsIso (squarePullback e u)) :
    IsIso u := by
  let E := pullbackEquivalence (asIso s')
  let c := pullbackCompCongrIso rfl L ≪≫ (pullbackCompCongrIso e L).symm
  have h : c.inv ≫ squarePullback e u = E.functor.map u :=
    (congrArg (c.inv ≫ ·) (Category.assoc _ _ _).symm).trans (Iso.inv_hom_id_assoc c _)
  have : IsIso (E.functor.map u) := h ▸ IsIso.comp_isIso' c.isIso_inv hu
  exact isIso_of_reflects_iso u E.functor

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.LineBundleTensor

open AlgebraicGeometry.Scheme.Modules (bijective_squarePullback isIso_of_squarePullback)

variable {C C' D D' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] [Category.{u} D]
  [Category.{u} D'] {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ} {F' : C' ⥤ Scheme.{u}} {H' : D' ⥤ C'ᵒᵖ}
  {ρ : D ⥤ D'} (σ : ∀ R : D, F'.obj (H'.obj (ρ.obj R)).unop ⟶ F.obj (H.obj R).unop)
  [∀ R, IsIso (σ R)] (hσ : ∀ (R S : D) (f : R ⟶ S),
    σ S ≫ baseMap (F := F) (H := H) f = baseMap (F := F') (H := H') (ρ.map f) ≫ σ R)

/-- **Inverse image along isomorphisms** is bijective on isomorphisms of line bundles. -/
theorem bijective_changeFiberHom {R S : D} (f : R ⟶ S) (x : (points F H).obj ⟨R⟩)
    (y : (points F H).obj ⟨S⟩) : Function.Bijective
      (changeFiberHom σ hσ f : (((points F H).map f.toLoc).toFunctor.obj x ⟶ y) → _) := by
  refine ⟨fun u v h => hom_ext_moduleHom ?_, fun w => ?_⟩
  · exact (bijective_squarePullback (hσ _ _ f)).1 (congrArg moduleHom h)
  · obtain ⟨u, hu⟩ := (bijective_squarePullback (hσ _ _ f)).2 (moduleHom w)
    have hw : IsIso (moduleHom w) := ((ObjectProperty.ι _).mapIso w.iso).isIso_hom
    let i := @asIso _ _ _ _ u (isIso_of_squarePullback (hσ _ _ f) u (hu ▸ hw))
    exact ⟨⟨ObjectProperty.isoMk _ i⟩, hom_ext_moduleHom hu⟩

variable {a b : Pseudofunctor.Grothendieck (points F H)}

/-- Morphisms over one map are determined by their inverse images. -/
theorem changeHom_injective {φ ψ : a ⟶ b} (hb : φ.base = ψ.base)
    (h : changeHom σ hσ φ = changeHom σ hσ ψ) : φ = ψ := by
  obtain ⟨f, u⟩ := φ
  obtain ⟨g, v⟩ := ψ
  obtain rfl : f = g := hb
  exact congrArg _ ((bijective_changeFiberHom σ hσ f _ _).1
    (eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj h).2))

/-- A morphism of inverse images over the image of a map is the inverse image of one over it. -/
theorem exists_changeHom_eq (f : a.base ⟶ b.base) (χ : changeObj σ a ⟶ changeObj σ b)
    (h : ρ.map f = χ.base) : ∃ φ : a ⟶ b, changeHom σ hσ φ = χ := by
  obtain ⟨g, w⟩ := χ
  obtain rfl : ρ.map f = g := h
  obtain ⟨u, rfl⟩ := (bijective_changeFiberHom σ hσ f _ _).2 w
  exact ⟨⟨f, u⟩, rfl⟩

end AlgebraicGeometry.LineBundleTensor

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]

/-- A morphism of points over the equality of their algebras respects scalars that give one algebra
over `K`. -/
theorem DerivedGeometry.ClassicalPrestack.ScalarPoint.exists_isHomLift_id {V : ClassicalPrestack k}
    {P Q : ScalarPoint K V} (h : ofScalars P.scalars = ofScalars Q.scalars)
    (φ : P.point ⟶ Q.point) (hφ : ∃ e, V.p.map φ = eqToHom e) :
    ∃ χ : P ⟶ Q, (V.restrictField K).p.IsHomLift (𝟙 (ofScalars Q.scalars)) χ := by
  obtain ⟨e, he⟩ := hφ
  refine ⟨⟨φ, (congrArg (fun z : V.p.obj P.point ⟶ V.p.obj Q.point => z.hom.comp P.scalars)
    he).trans (eqToHom_comp_eq h e)⟩, IsHomLift.of_fac' _ _ _ h rfl ?_⟩
  ext x
  refine (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom he) x).trans
    ((eqToHom_ofScalars_apply h e x).symm.trans ?_)
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    ((Category.comp_id (eqToHom h)).symm.trans (congrArg (eqToHom h ≫ ·)
      (Category.id_comp (𝟙 _)).symm))) x

namespace ClassicalLanglands

open LanglandsTheory.BunPicard (ReachesPoints)

variable (K) (X : Over (Spec (CommRingCat.of k)))

instance (A : CommAlgCat.{u} K) : IsIso (productChange K X A) :=
  inferInstanceAs (IsIso (productFieldChange K X A).hom)

theorem bijective_picardFieldChange_map (a b : (picardPrestack (fieldChange K X)).obj) :
    Function.Bijective ((picardFieldChange K X).map : (a ⟶ b) → _) := by
  have hσ := productChange_naturality K X
  refine ⟨fun φ ψ h => ?_, fun χ => ?_⟩
  · have h' : (picardFieldPoints K X).map φ = (picardFieldPoints K X).map ψ :=
      congrArg ScalarPoint.Hom.hom h
    exact changeHom_injective (productChange K X) hσ ((restrictScalarsAlgebraMap k K).map_injective
      (congrArg Pseudofunctor.Grothendieck.Hom.base h')) h'
  · obtain ⟨χ, hχ⟩ := χ
    obtain ⟨f, hf⟩ := exists_restrictScalars_map_eq χ.base hχ
    obtain ⟨φ, rfl⟩ := exists_changeHom_eq (productChange K X) hσ f χ hf
    exact ⟨φ, rfl⟩

theorem reachesPoints_picardFieldChange : ReachesPoints (picardFieldChange K X) := fun P => by
  obtain ⟨⟨A, x⟩, s⟩ := P
  let R := ofScalars s
  let S := (restrictScalarsAlgebraMap k K).obj R
  obtain ⟨y, hy⟩ : ∃ y, (⟨A, x⟩ : Pseudofunctor.Grothendieck (picardPoints X)) = ⟨S, y⟩ := by
    have h (B : CommAlgCat.{u} k) (e : A = B) : ∃ y,
        (⟨A, x⟩ : Pseudofunctor.Grothendieck (picardPoints X)) = ⟨B, y⟩ := by
      subst e
      exact ⟨x, rfl⟩
    exact h _ (eq_restrictScalars_ofScalars s)
  let L : (picardPoints (fieldChange K X)).obj ⟨R⟩ :=
    ⟨⟨(Scheme.Modules.pullback (productFieldChange K X R).inv).obj y.of.obj,
      y.of.property.pullback _⟩⟩
  let a : (picardPrestack (fieldChange K X)).obj :=
    (⟨R, L⟩ : Pseudofunctor.Grothendieck (picardPoints (fieldChange K X)))
  let L' : (picardPoints X).obj ⟨S⟩ := changeFiber (productChange K X) L
  let i : L'.of.obj ≅ y.of.obj :=
    (Scheme.Modules.pullbackEquivalence (productFieldChange K X R)).counitIso.app y.of.obj
  let θ : ((picardPoints X).map (𝟙 S).toLoc).toFunctor.obj L' ⟶ y :=
    ((picardPoints X).mapId ⟨S⟩).hom.toNatTrans.app L' ≫ ⟨ObjectProperty.isoMk _ i⟩
  let α : (⟨S, L'⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ⟶ ⟨S, y⟩ := ⟨𝟙 _, θ⟩
  have h : (picardPrestack X).p.map (α ≫ eqToHom hy.symm) =
      eqToHom (congrArg Pseudofunctor.Grothendieck.base hy.symm) :=
    ((picardPrestack X).p.map_comp α (eqToHom hy.symm)).trans
      ((Category.id_comp _).trans (eqToHom_map _ _))
  obtain ⟨χ, hχ⟩ := ScalarPoint.exists_isHomLift_id (V := picardPrestack X)
    (P := (picardFieldChange K X).obj a) (Q := ⟨⟨A, x⟩, s⟩) ((picardFieldChange K X).w_obj a)
    (α ≫ eqToHom hy.symm) ⟨_, h⟩
  exact ⟨a, χ, hχ⟩

/-- **The Picard stack of `X_K` is the restriction of that of `X`** to algebras over `K`. -/
theorem isPointEquivalence_picardFieldChange :
    SatakeTheory.IsPointEquivalence (picardFieldChange K X) :=
  ⟨bijective_picardFieldChange_map K X, reachesPoints_picardFieldChange K X⟩

end ClassicalLanglands

end
