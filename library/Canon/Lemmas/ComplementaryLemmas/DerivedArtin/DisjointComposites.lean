import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.BaseChangeSquares
import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Equivalences
import Canon.Lemmas.DerivedGeometry.OpensOfOpens

/-!
# Disjoint unions over a disjoint union

Let `Z` be a disjoint union of affine schemes, and let the base changes of `f : Y ⟶ Z` to them be
disjoint unions of affine schemes.  Then `Y` is the disjoint union of all these affine schemes.

## Main results

* `ComplementaryLemmas.DerivedArtin.exists_isEquivalence_subprestack`: base changes to affine opens.
* `ComplementaryLemmas.DerivedArtin.IsDisjointAtlas.toSource`: disjoint unions.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

noncomputable section

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k] {Y Z : Prestack k}

/-- **The base change to an affine open** is the part of the source over it. -/
theorem exists_isEquivalence_subprestack (f : Y ⟶ Z) {P : Set (AffineOver Z.obj)}
    (hP : ∀ a b, Edge a b → a ∈ P → b ∈ P) {z : AffineOver Z.obj}
    {hz : z ∈ (InfinityCat.fullSubcomplex Z.points P).obj (op ⦋0⦌)}
    (hi : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1})) ⟨z, hz⟩) :
    ∃ Φ : baseChange f z ⟶ subprestack Y (P := {y | (Hom.points f).app _ y ∈ P})
        fun _ _ e => hP _ _ (e.map (Hom.points f)),
      InfinityCat.IsEquivalence (Hom.points Φ) ∧ ∀ w : AffineOver (baseChange f z).obj,
        ((Hom.points Φ).app _ w).1 = (Hom.points (toSource f z)).app _ w := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Z.property
  let ι := (InfinityCat.fullSubcomplex Z.points P).ι
  have hzl : leftFibrations z.toStack := altSlice.leftFibrations_forget _
  have hι := leftFibrations_fullSubcomplex_ι P hP
  -- the affine scheme of the open is the open
  let g : altSlice (SSet.const z : Δ[0] ⟶ Z.points) ⟶
      (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}) :=
    SSet.Subcomplex.lift z.toStack (range_le_fullSubcomplex _ fun x =>
      hP _ _ (slicePointEdge x) ((vertex_mem_fullSubcomplex_iff _).1 hz))
  have hg : g ≫ ι = z.toStack := SSet.Subcomplex.lift_ι _ _
  have hge : InfinityCat.IsEquivalence g := leftFibrations.isEquivalence_of_isStronglyInitial
    hzl hι g hg (HomInitial.isStronglyInitial_identity z) (by
      have : g.app _ (sliceIdentity z) = ⟨z, hz⟩ := Subtype.ext (SSet.yonedaEquiv_const z)
      rwa [this])
  obtain ⟨f', -, sq'⟩ := exists_isPullback_fullSubcomplex_preimage (Hom.points f) P
  let sq := isPullback_fibreProduct (Hom.points f) z.toStack
  let Φ := sq'.lift ((pointFibreProduct (Hom.points f) z).ι ≫ fst _ _)
    (((pointFibreProduct (Hom.points f) z).ι ≫ snd _ _) ≫ g)
    (sq.w.trans ((congrArg (_ ≫ ·) hg).symm.trans (Category.assoc _ _ _).symm))
  have h₁ : Φ ≫ _ = _ := sq'.lift_fst _ _ _
  have h₂ : Φ ≫ f' = _ := sq'.lift_snd _ _ _
  refine ⟨ObjectProperty.homMk (Over.homMk Φ ?_), isEquivalence_of_isPullback sq sq' hzl hι
    (isEquivalence_of_isIso (𝟙 _)) (isEquivalence_of_isIso (𝟙 _))
    ((Category.id_comp _).trans (Category.comp_id _).symm) hge (hg.trans (Category.comp_id _).symm)
    (h₁.trans (Category.comp_id _).symm) h₂, fun w => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.proj) h₁).trans (Category.assoc _ _ _))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) w

variable [Algebra ℚ k]

/-- **Disjoint unions over a disjoint union.**  If `Z` is the disjoint union of the affine schemes
`z i`, and the base change of `f : Y ⟶ Z` to each `z i` is that of the affine schemes `w i j`, then
`Y` is the disjoint union of all the `w i j`. -/
theorem IsDisjointAtlas.toSource {f : Y ⟶ Z} {ι : Type u} {z : ι → AffineOver Z.obj}
    (hz : IsDisjointAtlas Z z) {κ : ι → Type u} {w : ∀ i, κ i → AffineOver (baseChange f (z i)).obj}
    (hw : ∀ i, IsDisjointAtlas (baseChange f (z i)) (w i)) :
    IsDisjointAtlas Y fun a : (i : ι) × κ i =>
      (Hom.points (toSource f (z a.1))).app _ (w a.1 a.2) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Z.property
  have hr (y : AffineOver Y.obj) : pointRing (animatedAlgebras.piZero k) Z.proj
      ((Hom.points f).app _ y) = pointRing (animatedAlgebras.piZero k) Y.proj y := by
    rw [← Hom.points_proj f]
    rfl
  choose P hP hmem hi using hz.1.1
  choose Φ hΦ hΦw using fun i =>
    exists_isEquivalence_subprestack f (fun _ _ e => (hP i).mem_of_edge e) (hi i)
  have hd (i) := isDisjointAtlas_app (hΦ i) (hw i)
  refine ⟨⟨fun a => ?_, fun x hx => ?_⟩, ?_⟩
  · have hP' : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj
        {y | (Hom.points f).app _ y ∈ P a.1} := Eq.subst (motive := fun q =>
          IsZariskiOpen (animatedAlgebras.piZero k) q {y | (Hom.points f).app _ y ∈ P a.1})
            (Hom.points_proj f) (isZariskiOpen_preimage (hP a.1) (Hom.points f))
    have := IsAffineOpenPoint.of_subprestack hP' ((hd a.1).1.1 a.2)
    rwa [hΦw] at this
  · rw [← hr] at hx
    obtain ⟨i, ⟨e⟩⟩ := hz.1.2 _ hx
    obtain ⟨s, hs, -⟩ := exists_slicePointEdge_eq e
    rw [hr] at hx
    obtain ⟨j, ⟨a⟩⟩ := (hw i).1.2 ⟨(x, s), hs.symm⟩ hx
    exact ⟨⟨i, j⟩, ⟨a.map (Hom.points (DerivedArtin.toSource f (z i)))⟩⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ x ⟨a⟩ ⟨b⟩
    have he : ∀ i j,
        Edge (X := Y.points) ((Hom.points (DerivedArtin.toSource f (z i))).app _ (w i j)) x →
          Nonempty (Edge (z i) ((Hom.points f).app _ x)) := fun i j a =>
      have ⟨c, _⟩ := InfinityCat.exists_compStruct
        ((slicePointEdge (w i j).1.2).ofEq rfl (w i j).2.symm) (a.map (Hom.points f))
      ⟨c⟩
    rcases hz.2 i i' _ (he i j a) (he i' j' b) with rfl | h
    · -- points in two of the affine schemes over `z i` are points of its base change
      obtain ⟨c⟩ := he i j a
      let x' : (InfinityCat.fullSubcomplex Y.points {y | (Hom.points f).app _ y ∈ P i} :
        SSet.{u + 1}) _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2
          ((hP i).mem_of_edge c ((vertex_mem_fullSubcomplex_iff _).1 (hmem i)))⟩
      obtain ⟨a', -⟩ := exists_edge_fullSubcomplex (x := (Hom.points (Φ i)).app _ (w i j))
        (y := x') (a.ofEq (hΦw i _).symm rfl)
      obtain ⟨b', -⟩ := exists_edge_fullSubcomplex (x := (Hom.points (Φ i)).app _ (w i j'))
        (y := x') (b.ofEq (hΦw i _).symm rfl)
      rcases (hd i).2 j j' x' ⟨a'⟩ ⟨b'⟩ with rfl | h
      · exact .inl rfl
      · exact .inr h
    · rw [hr] at h
      exact .inr h

end ComplementaryLemmas.DerivedArtin
