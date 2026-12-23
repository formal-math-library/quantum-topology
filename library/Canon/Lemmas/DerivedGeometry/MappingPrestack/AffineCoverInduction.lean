import Canon.DerivedGeometry.AffineIntersectionCover
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldHull
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.Localisations

/-!
# From affine opens to prestacks with affines meeting in affines

A property of Zariski opens that holds for affine ones and passes from two opens and their
intersection to an open which they cover holds for every prestack with a finite cover by affine
opens that meet in affines.  The intersections of the cover are compact opens of affines, which
finitely many basic opens cover, and basic opens meet in basic opens.

## Main results

* `DerivedGeometry.of_affineIntersectionCover`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

section Points

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {p : X ⟶ B}

/-- An affine open inside another one is seen from the point of the larger as the image of the
spectrum of its ring. -/
theorem coe_eq_range_comap (hp : SSet.leftFibrations p)
    (hfield : ∀ (s : B _⦋0⦌) (q : PrimeSpectrum (pointRing π (𝟙 B) s)), ∃ (t : B _⦋0⦌)
      (e : SSet.Edge s t), IsField (pointRing π (𝟙 B) t) ∧ seenPrimes π e ⊆ {q})
    {P V : Set (X _⦋0⦌)} {y v : X _⦋0⦌}
    {hy : y ∈ (InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex X P : SSet.{u + 1})) ⟨y, hy⟩)
    {hv : v ∈ (InfinityCat.fullSubcomplex X V).obj (op ⦋0⦌)}
    (hvinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex X V : SSet.{u + 1})) ⟨v, hv⟩)
    (hVP : V ⊆ P) {W : TopologicalSpace.Opens (PrimeSpectrum (pointRing π p y))}
    (hW : ∀ z (e : SSet.Edge y z), z ∈ V ↔
      Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ (W : Set _))
    (e : SSet.Edge y v) :
    (W : Set _) = Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) := by
  have hvV := (vertex_mem_fullSubcomplex_iff _).1 hv
  refine (Set.Subset.antisymm ((hW v e).1 hvV) fun q hq ↦ ?_).symm
  obtain ⟨t, g, ht, hg⟩ := hfield (p.app _ y) q
  obtain ⟨g', hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge hp y g.edge g.src_eq
  let gX : SSet.Edge y (X.δ 0 g') := SSet.Edge.mk g' hg₁ rfl
  obtain rfl : p.app _ (X.δ 0 g') = t :=
    (SSet.δ_naturality_apply p 0 g').trans ((congrArg (B.δ 0) hg₂).trans g.tgt_eq)
  obtain rfl : gX.map p = g := SSet.Edge.ext hg₂
  have hz : X.δ 0 g' ∈ V := (hW _ gX).2 (hg.trans (Set.singleton_subset_iff.2 hq))
  obtain ⟨d⟩ := nonempty_edge_of_mem hvinit hz
  have ht' : IsField (pointRing π p (X.δ 0 g')) := ht
  let := ht'.toField
  let r : PrimeSpectrum (pointRing π p (X.δ 0 g')) := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨PrimeSpectrum.comap (pointMap π p d).hom.toRingHom r, Eq.trans ?_ (hg ⟨r, rfl⟩)⟩
  change PrimeSpectrum.comap (pointMap π p e ≫ pointMap π p d).hom.toRingHom r = _
  rw [pointMap_comp_of_mem hinit (hVP hvV) (hVP hz) e d gX]
  rfl

end Points

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (hT : InfinityCat.IsEquivalence (toAnimated k)) {Z : Prestack k}
  {Φ : Set (Z.points _⦋0⦌) → Prop}

section Induction

variable
  (hempty : ∀ U : Set (Z.points _⦋0⦌), IsZariskiOpen (animatedAlgebras.piZero k) Z.proj U →
    (∀ x ∈ U, ¬ IsField (pointRing (animatedAlgebras.piZero k) Z.proj x)) → Φ U)
  (hglue : ∀ U P Q : Set (Z.points _⦋0⦌), IsZariskiOpen (animatedAlgebras.piZero k) Z.proj U →
    IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P →
    IsZariskiOpen (animatedAlgebras.piZero k) Z.proj Q → P ⊆ U → Q ⊆ U →
    (∀ x ∈ U, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) → x ∈ P ∨ x ∈ Q) →
    Φ P → Φ Q → Φ (P ∩ Q) → Φ U)
  (haff : ∀ U : Set (Z.points _⦋0⦌), IsZariskiOpen (animatedAlgebras.piZero k) Z.proj U →
    IsAffineSubprestack U → Φ U)

include hT hempty hglue haff

/-- The property holds for the opens inside an affine one that are seen from its point as compact
opens. -/
theorem of_compactOpen_in_affine {P V : Set (Z.points _⦋0⦌)} {y : Z.points _⦋0⦌}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P)
    {hy : y ∈ (InfinityCat.fullSubcomplex Z.points P).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial
      (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1})) ⟨y, hy⟩)
    (hV : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj V) (hVP : V ⊆ P)
    (W : TopologicalSpace.Opens
      (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Z.proj y)))
    (hW : ∀ z (e : SSet.Edge y z), z ∈ V ↔ Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) Z.proj e).hom.toRingHom) ⊆ (W : Set _))
    (hc : IsCompact (W : Set (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Z.proj y)))) :
    Φ V := by
  have := animatedAlgebras.quasicategory k
  have := Z.2.innerFibration
  have : SSet.Quasicategory Z.points := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨n, f, hfV, hcov⟩ := exists_basicPoints_cover_of_isCompact hinit hVP W hW hc
  have hopen : ∀ c, IsZariskiOpen (animatedAlgebras.piZero k) Z.proj
      (basicPoints (animatedAlgebras.piZero k) Z.proj y c) := fun c ↦
    isZariskiOpen_basicPoints hP hinit (Prestack.exists_isPointLocalisation hT) c
  refine of_opens_induction Z.2 exists_edge_field hempty hglue IsZariskiOpen.inter
    (fun i ↦ basicPoints _ _ y (f i)) (fun i ↦ hopen _) (fun s hs ↦ ?_) hV hfV hcov
  obtain ⟨c, hc⟩ : ∃ c, ⋂ i ∈ s, basicPoints (animatedAlgebras.piZero k) Z.proj y (f i) =
      basicPoints _ _ y c := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨f a, by simp⟩
    | cons a s ha hs ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨f a * c, by rw [basicPoints_mul hinit hP, ← hc, Finset.cons_eq_insert,
        Finset.set_biInter_insert]⟩
  rw [hc]
  refine haff _ (hopen c) ?_
  obtain ⟨t, e, he, -, hu, huniv⟩ := exists_localisation_edge hT (Z.proj.app _ y) c
  obtain ⟨z, hz, hzi⟩ := exists_isStronglyInitial_basicPoints hinit Z.2 hP c
    ⟨t, e, animatedAlgebras.isCoCartesianEdge_of_isEtale hT he,
      ⟨fun g g' h ↦ (huniv _ (edgeMap _ e ≫ g) (hu.map g.hom)).unique rfl h.symm⟩, hu,
      fun A g hg ↦ (huniv A g hg).exists⟩
  exact ⟨_, hzi⟩

/-- **Induction on a cover by affines meeting in affines.** -/
theorem of_affineIntersectionCover
    (hcover : HasAffineIntersectionCover (animatedAlgebras.piZero k) Z.proj) : Φ Set.univ := by
  have := animatedAlgebras.quasicategory k
  have := Z.2.innerFibration
  have : SSet.Quasicategory Z.points := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨n, P, hP, hinter, hcov⟩ := hcover
  refine of_opens_induction Z.2 exists_edge_field hempty hglue IsZariskiOpen.inter P
    (fun i ↦ (hP i).1) (fun s hs ↦ ?_) (fun x ↦ ⟨⊤, fun y _ ↦
      ⟨fun _ _ _ ↦ trivial, fun _ ↦ Set.mem_univ y⟩⟩) (fun i ↦ Set.subset_univ _)
    fun x _ hx ↦ hcov x hx
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨⟨y, hy⟩, hinit⟩ := (hP i₀).2
  choose U hU using fun j ↦ (hP j).1 y
  have hUc : ∀ j, IsCompact (U j : Set (PrimeSpectrum
      (pointRing (animatedAlgebras.piZero k) Z.proj y))) := fun j ↦ by
    obtain ⟨⟨v, hv⟩, hvinit⟩ := hinter i₀ j
    obtain ⟨e⟩ := nonempty_edge_of_mem hinit ((vertex_mem_fullSubcomplex_iff _).1 hv).1
    have hW : ∀ z (e : SSet.Edge y z), z ∈ P i₀ ∩ P j ↔ Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) Z.proj e).hom.toRingHom) ⊆ (U j : Set _) :=
      fun z e ↦ (and_iff_right ((hP i₀).1.mem_of_edge e
        ((vertex_mem_fullSubcomplex_iff _).1 hy))).trans (hU j z e)
    rw [coe_eq_range_comap Z.2 exists_edge_field hinit hvinit Set.inter_subset_left hW e]
    exact isCompact_range (PrimeSpectrum.continuous_comap _)
  refine of_compactOpen_in_affine hT hempty hglue haff (hP i₀).1 hinit (V := ⋂ i ∈ s, P i) ?_
    (Set.biInter_subset_of_mem hi₀) (s.inf U) (fun z e ↦ ?_) ?_
  · have hs : s.Nonempty := ⟨i₀, hi₀⟩
    clear hi₀
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using (hP a).1
    | cons a s ha hs ih =>
      rw [Finset.cons_eq_insert, Finset.set_biInter_insert]
      exact (hP a).1.inter ih
  · rw [Set.mem_iInter₂]
    refine (forall₂_congr fun j _ ↦ hU j z e).trans ?_
    clear hi₀
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha _ => simp [Set.subset_inter_iff]
  · clear hi₀
    induction s using Finset.induction with
    | empty => simpa using isCompact_univ
    | insert a s ha ih =>
      rw [Finset.inf_insert, TopologicalSpace.Opens.coe_inf]
      exact QuasiSeparatedSpace.inter_isCompact _ _ (U a).isOpen (hUc a) (s.inf U).isOpen ih

end Induction

end DerivedGeometry
