import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverDescent
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver

/-!
# Descent along covers and equivalences of the base

Descent of maps into a left fibration along the arrows inverting some elements may be tested
after an equivalence of the base that keeps the ordinary algebras, and among left fibrations with
strongly initial vertices it depends only on the images of those vertices.

## Main results

* `InfinityCat.LeftLocalization.restricts_of_isStronglyInitial`: the dependence on the target.
* `InfinityCat.LeftLocalization.restricts_of_isEquivalence`: sieves along an equivalence.
* `DerivedGeometry.restricts_unitArrows_of_baseEquivalence`: covers along an equivalence of the
  base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B : SSet.{u}}

/-- A left fibration pulled back along an equivalence has a strongly initial vertex when it has
one. -/
theorem exists_isStronglyInitial_pullback_of_isEquivalence [SSet.Quasicategory B]
    {B' X : SSet.{u}} {F : B' ⟶ B}
    (hF : InfinityCat.IsEquivalence F) {q : X ⟶ B} (hq : SSet.leftFibrations q) {c : X _⦋0⦌}
    (hc : IsStronglyInitial c) : ∃ y : (pullback q F) _⦋0⦌, IsStronglyInitial y := by
  obtain ⟨-, -, G, -, hG⟩ := id hF
  obtain ⟨hX, hY, G', ha, hb⟩ :=
    ((isCoCartesianFibration_of_leftFibrations hq).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback q F) hF hG.symm).1
  exact ⟨G'.app _ c,
    (show InfinityCat.IsEquivalence G' from
      ⟨hY, hX, _, hb.symm, ha.symm⟩).isStronglyInitial_app hc⟩

/-- Descent into left fibrations with strongly initial vertices depends only on the images of
these vertices. -/
theorem restricts_of_isStronglyInitial {W W' : Over B} (hW : SSet.leftFibrations W.hom)
    (hW' : SSet.leftFibrations W'.hom) {v : W.left _⦋0⦌} (hv : IsStronglyInitial v)
    {v' : W'.left _⦋0⦌} (hv' : IsStronglyInitial v') (e : W'.hom.app _ v' = W.hom.app _ v)
    {S T : Over B} (j : S ⟶ T) [Mono j.left] (h : Restricts j W) : Restricts j W' := by
  obtain ⟨f, hf, hfv⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hW' W.hom hv v' e
  obtain ⟨g, hg, hgv⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hW W'.hom hv' v e.symm
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hW hv
    (f ≫ g) (𝟙 _) (by rw [Category.assoc, hg, hf, Category.id_comp])
    ((congrArg (g.app _) hfv).trans hgv)
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hW' hv'
    (𝟙 _) (g ≫ f) (by rw [Category.assoc, hf, hg, Category.id_comp])
    ((congrArg (f.app _) hgv).trans hfv).symm
  have hp : ∀ {A : SSet.{u}} (q : A ⟶ B),
      HigherCat.IsWeakEquivalence (mapOver.postcomp q f hf) := fun {A} q ↦
    mapOver.isWeakEquivalence_postcomp q f hf g hg Φ hΦ₀ hΦ₁
      (hΦ.trans (by rw [Category.assoc, hg, hf])) Ψ hΨ₀ hΨ₁ (hΨ.trans (by rw [Category.id_comp]))
  have : Fibration (restr j W') := hW'.fibration_precomp j.left (Over.w j)
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := restr j W') ?_
  refine HigherCat.IsWeakEquivalence.of_comp_left (hp T.hom) ?_
  rw [mapOver.postcomp_precomp]
  exact (CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
    h a (MorphismProperty.monomorphisms.infer_property a)).comp (hp S.hom)

/-- **Sieves along an equivalence.** Descent to a sieve may be tested on its preimage under an
equivalence. -/
theorem restricts_of_isEquivalence [SSet.Quasicategory B] {W : Over B}
    (hW : SSet.leftFibrations W.hom) {L L' : SSet.{u}} {F : L' ⟶ L}
    (hF : InfinityCat.IsEquivalence F) (p : L ⟶ B) {P : Set (L _⦋0⦌)}
    (hP : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P)
    (h : Restricts (subι (F ≫ p) (fullSubcomplex L' (F.app _ ⁻¹' P))) W) :
    Restricts (subι p (fullSubcomplex L P)) W := by
  obtain ⟨-, _, -⟩ := id hF
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have hF' := IsEquivalence.fullMap (P := F.app _ ⁻¹' P) (Q := P) hF rfl fun a b g hg hb ↦ by
    obtain ⟨I⟩ := (isInvertibleEdge_iff_edge g).1 hg
    exact hP (I.ofEq (hom' := g) rfl).inv hb
  have hσ := (SSet.isEquivalence_iff_isWeakEquivalence _).1 (hF.precomp (rfl : F ≫ p = _) hW)
  have hσ' := (SSet.isEquivalence_iff_isWeakEquivalence _).1
    (hF'.precomp (g := (fullSubcomplex L P).ι ≫ p)
      (show _ = (fullSubcomplex L' (F.app _ ⁻¹' P)).ι ≫ F ≫ p from rfl) hW)
  have : Fibration (restr (subι p (fullSubcomplex L P)) W) := hW.fibration_precomp _ rfl
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (p := restr (subι p (fullSubcomplex L P)) W) ?_
  refine HigherCat.IsWeakEquivalence.of_comp_right hσ' ?_
  have hh : HigherCat.IsWeakEquivalence
      (restr (subι (F ≫ p) (fullSubcomplex L' (F.app _ ⁻¹' P))) W) :=
    CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
      h a (MorphismProperty.monomorphisms.infer_property a)
  refine Eq.mpr (congrArg HigherCat.IsWeakEquivalence ?_) (hσ.comp hh)
  simp only [SSet.ArrowRetraction.precomp_comp]
  apply precomp_congr
  rfl

end InfinityCat.LeftLocalization

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B B' : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (π' : B' ⟶ nerve (CommAlgCat.{u} k))

/-- Whether an element becomes invertible along two edges in turn depends only on them as
simplices. -/
theorem isUnit_edgeMap_comp_congr {s t t' v v' : B _⦋0⦌} (a : SSet.Edge s t) (b : SSet.Edge t v)
    (a' : SSet.Edge s t') (b' : SSet.Edge t' v') (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (r : pointRing π (𝟙 B) s) :
    IsUnit ((edgeMap π a ≫ edgeMap π b).hom r) ↔
      IsUnit ((edgeMap π a' ≫ edgeMap π b').hom r) := by
  obtain rfl : t = t' := a.tgt_eq.symm.trans ((congrArg (B.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : v = v' := b.tgt_eq.symm.trans ((congrArg (B.δ 0) hb).trans b'.tgt_eq)
  rw [SSet.Edge.ext ha, SSet.Edge.ext hb]

/-- **Covers along an equivalence of the base.** Let `F` be an equivalence of bases that keeps
the ordinary algebras.  If maps into the pullback of a left fibration descend along all images of
a cover, then maps into the left fibration descend along the cover. -/
theorem restricts_unitArrows_of_baseEquivalence [SSet.Quasicategory B] [SSet.Quasicategory B']
    {F : B' ⟶ B} (hF : InfinityCat.IsEquivalence F)
    (θ : ∀ x : B' _⦋0⦌, pointRing π' (𝟙 B') x ≅ pointRing π (𝟙 B) (F.app _ x))
    (hθ : ∀ {x y : B' _⦋0⦌} (e : SSet.Edge x y),
      nerve.homEquiv (e.map π') ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map (F ≫ π)))
    {W : Over B} (hW : SSet.leftFibrations W.hom) {s : B _⦋0⦌} {n : ℕ}
    (f : Fin n → pointRing π (𝟙 B) s)
    (h : ∀ (x : B' _⦋0⦌) (φ : pointRing π (𝟙 B) s ⟶ pointRing π' (𝟙 B') x),
      Restricts (subι (sliceEnd x) (fullSubcomplex _ (unitArrows π' fun j ↦ φ.hom (f j))))
        (Over.mk (pullback.snd W.hom F))) :
    Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f))) W := by
  obtain ⟨-, -, G, -, hG⟩ := id hF
  have hfst :=
    ((isCoCartesianFibration_of_leftFibrations (leftFibrations_sliceEnd s)
      ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback (sliceEnd s) F) hF hG.symm).1
  refine restricts_of_isEquivalence hW hfst (sliceEnd s) (mem_unitArrows_of_edge π) ?_
  let p := pullback.snd (sliceEnd s) F
  let fst' := pullback.fst (sliceEnd s) F
  have hp : SSet.leftFibrations p := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) (leftFibrations_sliceEnd s)
  let R := fullSubcomplex (pullback (sliceEnd s) F) (fst'.app _ ⁻¹' unitArrows π f)
  suffices hR : Restricts (subι p R) (Over.mk (pullback.snd W.hom F)) by
    refine Restricts.of_arrowIso ?_
      ((restricts_over_pullback_iff (subι p R)).1 hR)
    exact Arrow.isoMk (Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ R.ι ≫ fst' ≫ sliceEnd s = (R.ι ≫ p) ≫ F
        rw [Category.id_comp, pullback.condition, Category.assoc]))
      (Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ fst' ≫ sliceEnd s = p ≫ F
        rw [Category.id_comp, pullback.condition])) (by ext1; simp [R, fst'])
  refine restricts_of_slices hp R (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hW) fun x ↦ ?_
  have cond : ∀ {m : SimplexCategoryᵒᵖ} (z : (pullback (sliceEnd s) F).obj m),
      (sliceEnd s).app m (fst'.app m z) = F.app m (p.app m z) := fun z ↦
    congrArg (fun g : pullback (sliceEnd s) F ⟶ B ↦ g.app _ z) pullback.condition
  let r : SSet.Edge s (F.app _ (p.app _ x)) :=
    SSet.Edge.mk (sliceEdge (fst'.app _ x)).edge (sliceEdge _).src_eq
      ((sliceEdge _).tgt_eq.trans (cond x))
  refine ⟨_, preimage_fullSubcomplex_eq _ _ fun c ↦ exists_congr fun j ↦ ?_,
    h _ (edgeMap π r ≫ (θ (p.app _ x)).inv)⟩
  let e := sliceEdge c
  refine (isUnit_edgeMap_congr π' _ _ (map_sliceEdge_edge p x c).symm _).trans ?_
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun φ ↦ IsUnit (φ.hom (f j)))
    (edgeMap_sliceEdge_comp π (e.map fst'))))
  refine Iff.trans ?_ (isUnit_edgeMap_comp_congr π r ((e.map p).map F)
    (sliceEdge (fst'.app _ x)) ((e.map fst').map (sliceEnd s)) rfl (cond e.edge).symm (f j))
  have hnat : edgeMap π ((e.map p).map F) =
      (θ _).inv ≫ edgeMap π' (e.map p) ≫ (θ _).hom :=
    ((Iso.inv_comp_eq _).2 (hθ (e.map p))).symm
  rw [hnat]
  refine ⟨fun hu ↦ hu.map (θ _).hom.hom, fun hu ↦ ?_⟩
  have := hu.map (θ ((p).app _ ((sliceEnd x).app _ c))).inv.hom
  simpa only [← CommAlgCat.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id] using this

end DerivedGeometry

end
