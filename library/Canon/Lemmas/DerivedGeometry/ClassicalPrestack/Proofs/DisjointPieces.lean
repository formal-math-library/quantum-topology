import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.DiscretePiZero
import Canon.Lemmas.InfinityCat.LocalOver
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.StructuredArrowDescent
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.NonzeroPart

/-!
# Maps out of a prestack covered by disjoint pieces

Let several parts of a prestack in groupoids on ordinary algebras be disjoint over non-zero
algebras, and let the spectrum of every point split into clopen parts over which the point lies in
one of them.  Maps from such a prestack into a derived stack see only the points over non-zero
algebras that lie in a part.  So they are the maps from any prestack that has these points, such as
the coproduct of the parts.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.pieces X Q`: the points over non-zero algebras in a part.

## Main results

* `DerivedGeometry.ClassicalPrestack.restricts_pieces`: restriction to the pieces.
* `DerivedGeometry.ClassicalPrestack.isLocalAlong_animatedPointsMap_of_pieces`: locality along a
  morphism that has the pieces as points.
-/

universe v w u

open CategoryTheory Opposite Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry InfinityCat.LeftLocalization SatakeTheory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map of nerves that is the nerve of a functor has the values of every isomorphic functor,
naturally. -/
private theorem exists_natural_values {C D : Type w} [Category.{v} C] [Category.{v} D]
    {m : nerve C ⟶ nerve D} {Ψ Φ : C ⥤ D} (h : m = nerveMap Ψ) (i : Ψ ≅ Φ) :
    ∃ τ : ∀ b : C, nerveEquiv (m.app (op ⦋0⦌) (nerveEquiv.symm b)) ≅ Φ.obj b,
      ∀ {b c : C} (φ : b ⟶ c),
        nerve.homEquiv ((nerve.edgeMk φ).map m) ≫ (τ c).hom = (τ b).hom ≫ Φ.map φ := by
  subst h
  refine ⟨fun b => i.app b, fun {b c} φ => ?_⟩
  refine Eq.trans (congrArg (· ≫ i.hom.app c) ?_) (i.hom.naturality φ)
  exact (homEquiv_map_nerveMap Ψ (nerve.edgeMk φ)).trans
    (congrArg Ψ.map (nerve.homEquiv_edgeMk φ))

/-- A morphism that is coCartesian for a functor is so for every isomorphic one. -/
private theorem existsUnique_of_iso {C D : Type*} [Category C] [Category D] {Ψ Φ : C ⥤ D}
    (i : Ψ ≅ Φ) {a b : C} {φ : a ⟶ b}
    (h : ∀ ⦃c⦄ (g : a ⟶ c) (w : Φ.obj b ⟶ Φ.obj c), Φ.map φ ≫ w = Φ.map g →
      ∃! h, Φ.map h = w ∧ φ ≫ h = g)
    ⦃c : C⦄ (g : a ⟶ c) (w : Ψ.obj b ⟶ Ψ.obj c) (hw : Ψ.map φ ≫ w = Ψ.map g) :
    ∃! h, Ψ.map h = w ∧ φ ≫ h = g := by
  refine (existsUnique_congr fun χ => and_congr_left fun _ => ?_).1
    (h g (i.inv.app b ≫ w ≫ i.hom.app c) ?_)
  · rw [← NatIso.naturality_1 i χ, cancel_epi, cancel_mono]
  · rw [← NatIso.naturality_1 i φ, ← NatIso.naturality_1 i g, ← hw]
    simp

/-- Splitting off an idempotent passes along isomorphisms of maps. -/
private theorem splitsOff_of_square {R S R' S' : CommAlgCat.{u} k} {f : R ⟶ S} {g : R' ⟶ S'}
    (α : R ≅ R') (β : S ≅ S') (h : f ≫ β.hom = α.hom ≫ g) {x : R'}
    (hx : SplitsOff g.hom.toRingHom x) : SplitsOff f.hom.toRingHom (α.inv.hom x) := by
  have h' : f = α.hom ≫ g ≫ β.inv := ((Iso.eq_comp_inv _).2 h).trans (Category.assoc _ _ _)
  refine SplitsOff.of_equiv (CommAlgCat.algEquivOfIso α).toRingEquiv
    (CommAlgCat.algEquivOfIso β.symm).toRingEquiv (ψ := g.hom.toRingHom)
    (fun y => congrArg (fun f : R ⟶ S => f.hom y) h') ?_
  exact (congrArg (SplitsOff g.hom.toRingHom)
    (congrArg (fun f : R' ⟶ R' => f.hom x) α.inv_hom_id)).mpr hx

section Values

variable {B : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)} {C : Type (u + 1)}
  [Category.{u} C] {A : nerve C ⟶ B} {Ψ : C ⥤ CommAlgCat.{u} k}
  {τ : ∀ b : C, nerveEquiv ((A ≫ π).app (op ⦋0⦌) (nerveEquiv.symm b)) ≅ Ψ.obj b}
  (hτ : ∀ {b c : C} (φ : b ⟶ c),
    nerve.homEquiv ((nerve.edgeMk φ).map (A ≫ π)) ≫ (τ c).hom = (τ b).hom ≫ Ψ.map φ)
  {a b : C} (φ : a ⟶ b)

include hτ

/-- An element is inverted along an edge when its value is inverted. -/
private theorem isUnit_pointMap_iff (x : Ψ.obj a) :
    IsUnit ((pointMap π A (nerve.edgeMk φ)).hom ((τ a).inv.hom x)) ↔
      IsUnit ((Ψ.map φ).hom x) := by
  have h : (τ a).inv ≫ pointMap π A (nerve.edgeMk φ) ≫ (τ b).hom =
      Ψ.map φ := (Iso.inv_comp_eq _).2 (hτ φ)
  rw [← h]
  exact (MulEquiv.isUnit_map (CommAlgCat.algEquivOfIso (τ b))).symm

/-- An edge splits off an idempotent when its value does. -/
private theorem splitsOff_edgeMap_map {x : Ψ.obj a} (hx : SplitsOff (Ψ.map φ).hom.toRingHom x) :
    SplitsOff (edgeMap π ((nerve.edgeMk φ).map A)).hom.toRingHom ((τ a).inv.hom x) :=
  splitsOff_of_square (τ a) (τ b) (hτ φ) hx

end Values

/-- A localisation is one for the algebra structure of its map. -/
private theorem isLocalization_toAlgebra {R S : Type*} [CommRing R] [CommRing S] [A : Algebra R S]
    (r : R) [h : IsLocalization.Away r S] {f : R →+* S} (hf : f = algebraMap R S) :
    letI := f.toAlgebra; IsLocalization.Away r S := by
  subst hf
  have e : (algebraMap R S).toAlgebra = A := Algebra.algebra_ext _ _ fun _ => rfl
  rw [e]
  exact h

/-- A localisation at a non-zero idempotent takes it to the unit of a non-zero ring. -/
private theorem map_eq_one_and_nontrivial {R S : Type u} [CommRing R] [CommRing S] {e : R}
    (he : IsIdempotentElem e) (h : e ≠ 0) {f : R →+* S}
    (hf : letI := f.toAlgebra; IsLocalization.Away e S) : f e = 1 ∧ Nontrivial S := by
  have hs := splitsOff_of_away he hf
  exact ⟨hs.2.1, not_subsingleton_iff_nontrivial.1 fun _ =>
    h ((mul_one e).symm.trans (hs.2.2 1 (Subsingleton.elim _ _)))⟩

/-- The chains in a full subcategory are the full part on its objects. -/
private theorem range_nerveMap_ι_eq {C : Type (u + 1)} [Category.{u} C] (P : ObjectProperty C) :
    SSet.Subcomplex.range (nerveMap P.ι) = fullSubcomplex (nerve C) {x | P (nerveEquiv x)} := by
  refine Subfunctor.ext (funext fun Δ => Set.ext fun c => ?_)
  refine (mem_range_nerveMap_ι.{u, u + 1} P c).trans ⟨fun h v => h _, fun h i => ?_⟩
  exact h (SimplexCategory.const ⦋0⦌ _ i)

/-- Restriction to the full part on the objects of a full subcategory, as locality. -/
private theorem isLocalOver_nerveMap_ι {C : Type (u + 1)} [Category.{u} C] {P : ObjectProperty C}
    {B : SSet.{u + 1}} {A : nerve C ⟶ B} {W : Over B} (hW : SSet.leftFibrations W.hom)
    (h : Restricts (subι A (fullSubcomplex (nerve C) {x | P (nerveEquiv x)})) W) :
    SSet.IsLocalOver W (nerveMap P.ι) A := by
  have := mono_nerveMap_ι.{u, u + 1} P
  let f := SSet.Subcomplex.toRange (nerveMap P.ι) ≫
    (SSet.Subcomplex.eqToIso (range_nerveMap_ι_eq P)).hom
  have hf : SSet.IsLocalOver W f ((fullSubcomplex (nerve C) {x | P (nerveEquiv x)}).ι ≫ A) :=
    SSet.IsLocalOver.of_isIso hW f _
  exact hf.comp (SSet.isLocalAlong_of_restricts hW h)

namespace ClassicalPrestack

variable (X : ClassicalPrestack k)

/-- A point has a push forward along the localisation of its algebra at an element. -/
theorem exists_hom_away (a : X.obj) (r : X.p.obj a) :
    ∃ (b : X.obj) (φ : a ⟶ b), (letI := (X.p.map φ).hom.toRingHom.toAlgebra;
      IsLocalization.Away r (X.p.obj b)) := by
  have key : ∀ {S : CommAlgCat.{u} k} (f : X.p.obj a ⟶ S),
      (letI := f.hom.toRingHom.toAlgebra; IsLocalization.Away r S) →
      ∃ (b : X.obj) (φ : a ⟶ b), (letI := (X.p.map φ).hom.toRingHom.toAlgebra;
        IsLocalization.Away r (X.p.obj b)) := by
    intro S f hf
    obtain ⟨b, φ, hφ⟩ := X.exists_lift a f
    obtain rfl : X.p.obj b = S := IsHomLift.codomain_eq X.p f φ
    obtain rfl : f = X.p.map φ := IsHomLift.eq_of_isHomLift X.p f φ
    exact ⟨b, φ, hf⟩
  refine key (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) (Localization.Away r))) ?_
  exact isLocalization_toAlgebra r rfl

/-- The components of the algebra of a point are its algebra. -/
theorem nonempty_pointRing_iso (x : (nerve X.obj : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (pointRing (animatedAlgebras.piZero k) X.animatedPoints.hom x ≅
      X.p.obj (nerveEquiv x)) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  have h : X.animatedPoints.hom ≫ animatedAlgebras.piZero k =
      nerveMap (X.p ⋙ discretePiZero k) := (Category.assoc _ _ _).trans
    ((congrArg (X.pointsProjection ≫ ·) (ofAlgebraFunctor_piZero_eq k)).trans rfl)
  obtain ⟨τ, -⟩ := exists_natural_values h
    (Functor.isoWhiskerLeft X.p (discretePiZeroIso k) ≪≫ Functor.rightUnitor _)
  exact ⟨τ a⟩

end ClassicalPrestack

variable [Algebra ℚ k]

/-- **Descent along morphisms that invert one of several idempotents**, for a category over the
discrete animated algebras. -/
private theorem restricts_of_functor (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k)} (hW : SSet.leftFibrations W.hom)
    (hP : PreservesFiniteProductsOfPoints W) {C : Type (u + 1)} [Category.{u} C]
    (A : nerve C ⟶ animatedAlgebras k) {Φ Ψ : C ⥤ CommAlgCat.{u} k}
    (hΦ : A ≫ animatedAlgebras.piZero k = nerveMap Φ) (ι : Φ ≅ Ψ) (a : C) {n : ℕ}
    {e : ULift.{u + 1} (Fin n) → Ψ.obj a} (he : CompleteOrthogonalIdempotents e)
    (P : ObjectProperty C)
    (hu : ∀ {b} (φ : a ⟶ b), P b → ∃! i, IsUnit ((Ψ.map φ).hom (e i)))
    (ha : ∀ i, ∃ (b : C) (φ : a ⟶ b), P b ∧
      animatedAlgebras.IsEtale ((nerve.edgeMk φ).map A).edge ∧
      (letI := (Ψ.map φ).hom.toRingHom.toAlgebra; IsLocalization.Away (e i) (Ψ.obj b)) ∧
      ∀ ⦃c⦄ (g : a ⟶ c) (w : Ψ.obj b ⟶ Ψ.obj c), Ψ.map φ ≫ w = Ψ.map g →
        ∃! h, Ψ.map h = w ∧ φ ≫ h = g) :
    Restricts (subι (sliceEnd (S := nerve C) (nerveEquiv.symm a) ≫ A)
      ((fullSubcomplex (nerve C) {x | P (nerveEquiv x)}).preimage
        (sliceEnd (S := nerve C) (nerveEquiv.symm a)))) W := by
  have := innerFibration_of_quasicategory_nerve (A ≫ animatedAlgebras.piZero k)
  obtain ⟨τ, hτ⟩ := exists_natural_values hΦ ι
  refine restricts_of_arrows hT hW hP A (nerveEquiv.symm a)
    (e := fun i => (τ a).inv.hom (e i)) (he.map (τ a).inv.hom.toRingHom) _ ?_ ?_
  · intro z' ζ hz'
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective z'
    obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective ζ
    refine (existsUnique_congr fun i => ?_).2 (hu φ hz')
    exact isUnit_pointMap_iff hτ φ (e i)
  · intro i
    obtain ⟨b, φ, hb, het, hloc, hco⟩ := ha i
    have hsq : (τ a).inv ≫ pointMap (animatedAlgebras.piZero k) A (nerve.edgeMk φ) =
        Ψ.map φ ≫ (τ b).inv :=
      (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (hτ φ)).trans (Category.assoc _ _ _))
    have huniv := existsUnique_of_isLocalization_away (Ψ.map φ).hom hloc (τ a).inv (τ b).inv
      (pointMap (animatedAlgebras.piZero k) A (nerve.edgeMk φ)) hsq
    obtain ⟨c, hc, hce, hci⟩ := exists_isStronglyInitial_unitArrows
      (A ≫ animatedAlgebras.piZero k) (nerve.edgeMk φ) (hΦ ▸
        (isCoCartesianEdge_nerveMap_mk₁_iff Φ φ).2 (existsUnique_of_iso ι hco))
      ((τ a).inv.hom (e i)) huniv.1 huniv.2
    have hedge : (sliceEdge ((sliceMap A (nerveEquiv.symm a)).app _ c)).edge =
        ((nerve.edgeMk φ).map A).edge :=
      (map_sliceEdge_edge _ _ _).symm.trans (congrArg (A.app _) hce)
    refine ⟨c, hc, ?_, ⟨hedge ▸ het, (splitsOff_edgeMap_congr _ _ hedge _).2 ?_⟩, hci⟩
    · have h : (sliceEnd (S := nerve C) (nerveEquiv.symm a)).app _ c = nerveEquiv.symm b :=
        (sliceEdge c).tgt_eq.symm.trans ((congrArg ((nerve C).δ 0) hce).trans
          (nerve.edgeMk φ).tgt_eq)
      exact (congrArg (fun x => P (nerveEquiv x)) h).mpr hb
    · exact splitsOff_edgeMap_map hτ φ (splitsOff_of_away (he.idem i) hloc)

namespace ClassicalPrestack

variable (X : ClassicalPrestack k)

/-- The points over non-zero algebras in one of several parts. -/
def pieces {ι : Type*} (Q : ι → ObjectProperty X.obj) : ObjectProperty X.obj := fun b =>
  Nontrivial (X.p.obj b) ∧ ∃ i, Q i b

variable {ι : Type*} {Q : ι → ObjectProperty X.obj}
  (hQ : ∀ i {a b : X.obj}, (a ⟶ b) → Q i a → Q i b)
  (hdisj : ∀ i j b, Nontrivial (X.p.obj b) → Q i b → Q j b → i = j)
  (hcov : ∀ a : X.obj, ∃ (n : ℕ) (e : ULift.{u + 1} (Fin n) → X.p.obj a)
    (d : ULift.{u + 1} (Fin n) → ι), Function.Injective d ∧ CompleteOrthogonalIdempotents e ∧
      (∀ l, e l ≠ 0) ∧ ∀ l b (φ : a ⟶ b), (X.p.map φ).hom (e l) = 1 → Q (d l) b)

include hQ hdisj hcov in
/-- **Restriction to disjoint pieces** is a trivial fibration on maps into a prestack that keeps
finite products. -/
theorem restricts_pieces (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k)} (hW : SSet.leftFibrations W.hom)
    (hP : PreservesFiniteProductsOfPoints W) :
    Restricts (subι X.animatedPoints.hom
      (fullSubcomplex (nerve X.obj) {x | X.pieces Q (nerveEquiv x)})) W := by
  refine restricts_of_ends (K := nerve X.obj) X.animatedPoints.hom _ hW fun z => ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨n, e, d, hd, he, h0, h⟩ := hcov a
  refine restricts_of_functor hT hW hP X.animatedPoints.hom (Φ := X.p ⋙ discretePiZero k)
    (Ψ := X.p) ?_ (Functor.isoWhiskerLeft X.p (discretePiZeroIso k) ≪≫ Functor.rightUnitor _) a he
    (X.pieces Q) (fun {b} φ hb => ?_) fun l => ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (X.pointsProjection ≫ ·) (ofAlgebraFunctor_piZero_eq k)).trans rfl)
  · obtain ⟨hn, i, hi⟩ := hb
    have hE := he.map (X.p.map φ).hom.toRingHom
    have hl : ∀ l, (X.p.map φ).hom (e l) ≠ 0 → d l = i := fun l hl => by
      obtain ⟨c, ψ, hψ⟩ := X.exists_hom_away b ((X.p.map φ).hom (e l))
      obtain ⟨h₁, h₂⟩ := map_eq_one_and_nontrivial (hE.idem l) hl hψ
      exact hdisj _ _ c h₂ (h l c (φ ≫ ψ) (by rw [Functor.map_comp]; exact h₁)) (hQ i ψ hi)
    obtain ⟨l, hl'⟩ : ∃ l, (X.p.map φ).hom (e l) ≠ 0 := by
      by_contra! h'
      exact one_ne_zero (hE.complete.symm.trans (Finset.sum_eq_zero fun l _ => h' l))
    have hz : ∀ l', l' ≠ l → (X.p.map φ).hom (e l') = 0 := fun l' hne => by
      by_contra h'
      exact hne (hd ((hl l' h').trans (hl l hl').symm))
    refine ⟨l, ?_, fun l' h' => ?_⟩
    · have h₁ : ∑ l, (X.p.map φ).hom (e l) = 1 := hE.complete
      rw [Finset.sum_eq_single l (fun l' _ hne => hz l' hne) fun h' =>
        absurd (Finset.mem_univ l) h'] at h₁
      exact (congrArg IsUnit h₁).mpr isUnit_one
    · by_contra hne
      exact not_isUnit_zero ((congrArg IsUnit (hz l' hne)).mp h')
  · obtain ⟨b, φ, hφ⟩ := X.exists_hom_away a (e l)
    obtain ⟨h₁, h₂⟩ := map_eq_one_and_nontrivial (he.idem l) (h0 l) hφ
    refine ⟨b, φ, ⟨h₂, d l, h l b φ h₁⟩, ?_, hφ, fun {c} g w => X.existsUnique_factor φ g w⟩
    refine (congrArg (fun x => animatedAlgebras.IsEtale
      ((animatedAlgebras.ofAlgebraFunctor k).app _ x)) (nerveMap_app_mk₁ X.p φ)).mpr
        (isEtale_ofAlgebra _ ?_)
    let := (X.p.map φ).hom.toRingHom.toAlgebra
    exact Algebra.Etale.of_isLocalizationAway (e l)

/-- Restriction to the points over non-zero algebras. -/
theorem isLocalOver_nontrivial (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k)} (hW : SSet.leftFibrations W.hom)
    (hP : PreservesFiniteProductsOfPoints W) :
    SSet.IsLocalOver W (nerveMap (ObjectProperty.ι fun b : X.obj => Nontrivial (X.p.obj b)))
      X.animatedPoints.hom := by
  refine isLocalOver_nerveMap_ι hW ?_
  have h := restricts_nonzeroPart hT hW hP (K := nerve X.obj) X.animatedPoints.hom
  refine (congrArg (fun S => Restricts (subι X.animatedPoints.hom (fullSubcomplex (nerve X.obj) S))
    W) (Set.ext fun x => ?_)).mp h
  obtain ⟨i⟩ := X.nonempty_pointRing_iso x
  exact (CommAlgCat.algEquivOfIso i).toEquiv.nontrivial_congr

variable {X} {Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hff : ∀ z z' : Z.obj, Nontrivial (Z.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hG : ∀ z : Z.obj, Nontrivial (Z.p.obj z) → ∃ i, Q i (G.obj z))
  (hess : ∀ b : X.obj, X.pieces Q b → ∃ z : Z.obj, Nonempty (G.obj z ≅ b))

include hQ hdisj hcov hff hG hess in
/-- **Maps into a prestack that keeps finite products see only the pieces.** -/
theorem isLocalAlong_animatedPointsMap_of_pieces (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k)} (hW : SSet.leftFibrations W.hom)
    (hP : PreservesFiniteProductsOfPoints W) : SSet.IsLocalAlong (animatedPointsMap G) W := by
  let Pz : ObjectProperty Z.obj := fun b => Nontrivial (Z.p.obj b)
  let Px : ObjectProperty X.obj := X.pieces Q
  have hn : ∀ z : Z.obj, Nontrivial (Z.p.obj z) ↔ Nontrivial (X.p.obj (G.obj z)) := fun z => by
    rw [G.w_obj]
  let G' : Pz.FullSubcategory ⥤ Px.FullSubcategory := Px.lift (Pz.ι ⋙ G.toFunctor)
    fun z => ⟨(hn z.obj).1 z.property, hG z.obj z.property⟩
  have : G'.Faithful := ⟨fun {z z'} f g h => Pz.hom_ext
    ((hff _ _ z'.property).1 (congrArg (·.hom) h))⟩
  have : G'.Full := ⟨fun {z z'} f => by
    obtain ⟨g, hg⟩ := (hff z.obj z'.obj z'.property).2 f.hom
    exact ⟨Pz.homMk g, Px.hom_ext hg⟩⟩
  have : G'.EssSurj := ⟨fun b => by
    obtain ⟨z, ⟨i⟩⟩ := hess b.obj b.property
    exact ⟨⟨z, (hn z).2 ((CommAlgCat.algEquivOfIso (X.p.mapIso i)).toEquiv.nontrivial_congr.2
      b.property.1)⟩, ⟨Px.isoMk i⟩⟩⟩
  have : G'.IsEquivalence := { }
  have hX := isLocalOver_nerveMap_ι hW (restricts_pieces X hQ hdisj hcov hT hW hP)
  have hZ := Z.isLocalOver_nontrivial hT hW hP
  have h₁ : SSet.IsLocalOver W (nerveMap (Pz.ι ⋙ G.toFunctor)) X.animatedPoints.hom :=
    isLocalOver_nerveMap_comp (F := G') (G := Px.ι) rfl
      (isLocalOver_nerveMap_of_isEquivalence G' _ hW) hX
  have h₂ : SSet.IsLocalOver W (nerveMap G.toFunctor) X.animatedPoints.hom :=
    isLocalOver_nerveMap_of_comp_left (F := Pz.ι) (G := G.toFunctor) rfl
      ((Over.w (animatedPointsMap G)).symm ▸ hZ) h₁
  exact (SSet.IsLocalOver.iff_of_eq _).1 h₂

end ClassicalPrestack

end DerivedGeometry
