import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus

/-!
# Rational points of ind-schemes have finitely many equations

A point of an ind-scheme with values in an algebra, whose members are locally of finite type over a
field, becomes a given rational point exactly where finitely many elements of the algebra vanish.

## Main results

* `AlgebraicGeometry.exists_finset_rationalPoint`: the elements, for a scheme;
* `AlgebraicGeometry.IsIndPresentation.exists_finset_rationalPoint`: the elements, for an
  ind-scheme.
-/

universe u w

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- **Rational points of schemes**: finitely many elements of an algebra decide over which reduced
algebras a point becomes the given rational one. -/
theorem exists_finset_rationalPoint {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom]
    (b : (algSpec (.of k)).obj (op (.of k k)) ⟶ Z) {A : CommAlgCat.{u} k}
    (s : (algSpec (.of k)).obj (op A) ⟶ Z) :
    ∃ t : Finset A, ∀ (B : CommAlgCat.{u} k) (φ : A ⟶ B) (η : CommAlgCat.of k k ⟶ B),
      _root_.IsReduced B → ((algSpec (.of k)).map η.op ≫ b = (algSpec (.of k)).map φ.op ≫ s ↔
        ∀ x ∈ t, φ.hom x = 0) := by
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  let bl : Spec (.of k) ⟶ Z.left := b.left
  let sl : Spec (.of A) ⟶ Z.left := s.left
  have hbl : bl ≫ Z.hom = 𝟙 _ := (Over.w b).trans (Spec.map_id _)
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsClosedImmersion bl := isClosedImmersion_of_comp_eq_id Z.hom bl hbl
  have hU : IsOpen (Set.range bl)ᶜ := bl.isClosedEmbedding.isClosed_range.isOpen_compl
  let U : Z.left.Opens := ⟨_, hU⟩
  have hc : IsCompact (sl ⁻¹' (Set.range bl)ᶜ) := by
    have : CompactSpace ↥(pullback sl U.ι) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.fst sl U.ι)
    have h := isCompact_range (pullback.fst sl U.ι).continuous
    rwa [Scheme.Pullback.range_fst, Scheme.Opens.range_ι] at h
  obtain ⟨t, ht⟩ := exists_finset_comap_locus (R := A) (U := sl ⁻¹' (Set.range bl)ᶜ) hc
    (hU.preimage sl.continuous)
  refine ⟨t, fun B φ η hB => Iff.trans ?_ (((ht B φ.hom.toRingHom).2).trans
    (forall₂_congr fun x _ => isNilpotent_iff_eq_zero))⟩
  have hr : Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ⊆ (sl ⁻¹' (Set.range bl)ᶜ)ᶜ ↔
      Set.range ((algSpec (.of k)).map φ.op ≫ s).left ⊆ Set.range bl :=
    Set.range_subset_iff.trans ((forall_congr' fun _ => not_not).trans Set.range_subset_iff.symm)
  rw [hr]
  refine ⟨fun h => h ▸ ?_, fun h => ?_⟩
  · exact Set.range_comp_subset_range _ bl
  · have : IsImmersion b.left := inferInstanceAs (IsImmersion bl)
    have : IsReduced ((algSpec (.of k)).obj (op B)).left :=
      inferInstanceAs (IsReduced (Spec (.of B)))
    obtain ⟨r, hr⟩ := exists_lift_over_of_range_subset b ((algSpec (.of k)).map φ.op ≫ s) h
    have hη : (algSpec (.of k)).map η.op = r := by
      have : Mono ((algSpec (.of k)).obj (op (.of k k))).hom :=
        inferInstanceAs (Mono (Spec.map (𝟙 (CommRingCat.of k))))
      exact Over.OverMorphism.ext ((cancel_mono _).1 ((Over.w _).trans (Over.w r).symm))
    rw [hη, hr]

/-- **Rational points of ind-schemes** of ind-finite type: finitely many elements of an algebra
decide over which reduced algebras a point becomes the given rational one. -/
theorem IsIndPresentation.exists_finset_rationalPoint {F : CommAlgCat.{u} k ⥤ Type (max u w)}
    {J : Type u} [SmallCategory J] [IsFiltered J] {Z : J ⥤ Over (Spec (.of k))}
    {ι : ∀ j, (Scheme.schemePoints (.of k)).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F}
    (hι : IsIndPresentation Z ι) (hZ : ∀ j, LocallyOfFiniteType (Z.obj j).hom)
    (b : F.obj (.of k k)) {A : CommAlgCat.{u} k} (a : F.obj A) :
    ∃ t : Finset A, ∀ (B : CommAlgCat.{u} k) (φ : A ⟶ B) (η : CommAlgCat.of k k ⟶ B),
      _root_.IsReduced B → (F.map η b = F.map φ a ↔ ∀ x ∈ t, φ.hom x = 0) := by
  obtain ⟨i, ⟨z⟩, rfl⟩ := hι.exists_preimage _ a
  obtain ⟨j, ⟨c⟩, rfl⟩ := hι.exists_preimage _ b
  let l := IsFiltered.max i j
  let c' : (algSpec (.of k)).obj (op (.of k k)) ⟶ Z.obj l := c ≫ Z.map (IsFiltered.rightToMax i j)
  let z' : (algSpec (.of k)).obj (op A) ⟶ Z.obj l := z ≫ Z.map (IsFiltered.leftToMax i j)
  have := hZ l
  obtain ⟨t, ht⟩ := AlgebraicGeometry.exists_finset_rationalPoint c' z'
  have ha : (ι i).app A ⟨z⟩ = (ι l).app A ⟨z'⟩ :=
    (ConcreteCategory.congr_hom (C := Type (max u w))
      (NatTrans.congr_app (hι.naturality (IsFiltered.leftToMax i j)) A) ⟨z⟩).symm
  have hb : (ι j).app (.of k k) ⟨c⟩ = (ι l).app (.of k k) ⟨c'⟩ :=
    (ConcreteCategory.congr_hom (C := Type (max u w))
      (NatTrans.congr_app (hι.naturality (IsFiltered.rightToMax i j)) (.of k k)) ⟨c⟩).symm
  have hn {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x) :
      F.map f ((ι l).app R x) = (ι l).app S ⟨(algSpec (.of k)).map f.op ≫ x.down⟩ :=
    (ConcreteCategory.congr_hom (C := Type (max u w)) ((ι l).naturality f) x).symm
  exact ⟨t, fun B φ η hB => ha ▸ hb ▸ ((Eq.congr (hn η _) (hn φ _)).trans
    ((hι.injective l B).eq_iff.trans ULift.up_inj)).trans (ht B φ η hB)⟩

end AlgebraicGeometry

end
