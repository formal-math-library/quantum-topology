import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.PointLocus
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion

/-!
# Opens of a prestack are opens of its underlying scheme

Every point of a scheme that underlies a prestack lies in an affine open given by a point over a
discrete algebra, and a Zariski open of the prestack cuts an open out of it.  So the Zariski open
consists of the points that land in one open of the scheme.

## Main results

* `DerivedGeometry.Prestack.exists_eq_pointLocus`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}
  {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {s : ∀ x, (algSpec (CommRingCat.of k)).obj
    (op (pointRing (animatedAlgebras.piZero k) Z.proj x)) ⟶ X₀}
  (hs : ∀ x y (c : SSet.Edge x y),
    (algSpec _).map (pointMap (animatedAlgebras.piZero k) Z.proj c).op ≫ s x = s y)
  (hfull : ∀ x v (g : pointRing (animatedAlgebras.piZero k) Z.proj x ⟶
      pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v)),
    (algSpec _).map g.op ≫ s x = s (Z.classicalPointVertex v) →
      ∃ b : SSet.Edge x (Z.classicalPointVertex v),
        pointMap (animatedAlgebras.piZero k) Z.proj b = g)
  (hsurj : ∀ (S : CommAlgCat.{u} k) (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀),
    ∃ v, ∃ j : pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v) ≅ S,
      (algSpec _).map j.hom.op ≫ s (Z.classicalPointVertex v) = σ)

include hsurj in
/-- Points of the scheme give points over discrete algebras. -/
theorem exists_iso_comp_eq (S : CommAlgCat.{u} k)
    (σ : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X₀) :
    ∃ v, ∃ j : S ≅ pointRing (animatedAlgebras.piZero k) Z.proj (Z.classicalPointVertex v),
      (algSpec _).map j.hom.op ≫ σ = s (Z.classicalPointVertex v) := by
  obtain ⟨v, j, rfl⟩ := hsurj S σ
  refine ⟨v, j.symm, ?_⟩
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, Iso.symm_hom, Iso.hom_inv_id, op_id]
  exact (congrArg (· ≫ _) ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _)

include hfull hsurj in
/-- Every prime of the ring of a point is the image of the spectrum at the end of an edge. -/
theorem exists_edge_range_comap_eq (x : Z.points _⦋0⦌)
    (q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Z.proj x)) :
    ∃ v, ∃ b : SSet.Edge x (Z.classicalPointVertex v), Set.range (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) Z.proj b).hom.toRingHom) = {q} := by
  let R := pointRing (animatedAlgebras.piZero k) Z.proj x
  let g : R ⟶ CommAlgCat.of k q.asIdeal.ResidueField :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R q.asIdeal.ResidueField)
  obtain ⟨v, j, hj⟩ := exists_iso_comp_eq hsurj _ ((algSpec _).map g.op ≫ s x)
  obtain ⟨b, hb⟩ := hfull x v (g ≫ j.hom) (by
    rw [op_comp, Functor.map_comp, Category.assoc]
    exact hj)
  refine ⟨v, b, ?_⟩
  rw [hb, ← PrimeSpectrum.residueField_comap q]
  exact (surjective_comap_of_isIso j.hom).range_comp (PrimeSpectrum.comap g.hom.toRingHom)

include hsurj in
/-- Every point of the scheme lies in an affine open given by a point over a discrete algebra. -/
theorem exists_isOpenImmersion_classicalPoint (z : X₀.left) :
    ∃ v, IsOpenImmersion (s (Z.classicalPointVertex v)).left ∧
      z ∈ Set.range (s (Z.classicalPointVertex v)).left := by
  obtain ⟨V, hV, hz, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X₀.left) (U := ⊤) (x := z) trivial
  obtain ⟨B, i, hi, hr⟩ := Scheme.exists_algSpec_range_eq hV
  obtain ⟨v, j, hj⟩ := exists_iso_comp_eq hsurj B i
  have : IsIso ((algSpec (CommRingCat.of k)).map j.hom.op).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map j.hom.op)))
  obtain ⟨y, rfl⟩ := (hr ▸ hz : z ∈ Set.range i.left)
  obtain ⟨x, rfl⟩ := ((algSpec (CommRingCat.of k)).map j.hom.op).left.surjective y
  refine ⟨v, ?_⟩
  rw [← hj, Over.comp_left]
  exact ⟨inferInstance, x, rfl⟩

include hfull in
/-- There is an edge from a point that gives an open of the scheme to every point in that open. -/
theorem nonempty_edge_of_range_subset {x : Z.points _⦋0⦌} [IsOpenImmersion (s x).left] {v}
    (h : Set.range (s (Z.classicalPointVertex v)).left ⊆ Set.range (s x).left) :
    Nonempty (SSet.Edge x (Z.classicalPointVertex v)) := by
  obtain ⟨g, hg, -⟩ := Scheme.existsUnique_algSpec_lift (s x) (s (Z.classicalPointVertex v)) h
  obtain ⟨b, -⟩ := hfull x v g hg
  exact ⟨b⟩

variable {P : Set (Z.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P)

include hs hfull hsurj hP

/-- An open contains all or none of the points over discrete algebras with one image. -/
theorem classicalPointVertex_mem_of_range_eq {z : X₀.left} {v w}
    (hv : Set.range (s (Z.classicalPointVertex v)).left = {z})
    (hw : Set.range (s (Z.classicalPointVertex w)).left = {z})
    (h : Z.classicalPointVertex v ∈ P) : Z.classicalPointVertex w ∈ P := by
  obtain ⟨u, hu, hz⟩ := exists_isOpenImmersion_classicalPoint hsurj z
  obtain ⟨a⟩ := nonempty_edge_of_range_subset hfull (v := v) (hv ▸ Set.singleton_subset_iff.2 hz)
  obtain ⟨b⟩ := nonempty_edge_of_range_subset hfull (v := w) (hw ▸ Set.singleton_subset_iff.2 hz)
  obtain ⟨W, hW⟩ := hP (Z.classicalPointVertex u)
  refine (hW _ b).2 ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨p, hp⟩ := (hv.symm ▸ rfl : z ∈ Set.range (s (Z.classicalPointVertex v)).left)
  refine Set.mem_of_eq_of_mem
    ((s (Z.classicalPointVertex u)).left.isOpenEmbedding.injective ?_) ((hW _ a).1 h ⟨p, rfl⟩)
  refine (apply_left_comap hs b q).trans
    ((?_ : _ = z).trans (hp.symm.trans (apply_left_comap hs a p).symm))
  exact (hw ▸ Set.mem_range_self q : _ ∈ ({z} : Set X₀.left))

/-- **A Zariski open of a prestack is given by an open of its underlying scheme.** -/
theorem exists_eq_pointLocus : ∃ U : X₀.left.Opens, P = pointLocus s (U : Set X₀.left) := by
  let M : Set X₀.left := {z | ∃ v, Set.range (s (Z.classicalPointVertex v)).left = {z} ∧
    Z.classicalPointVertex v ∈ P}
  have key : ∀ (x : Z.points _⦋0⦌)
      (W : TopologicalSpace.Opens (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Z.proj x))),
      (∀ y (e : SSet.Edge x y), y ∈ P ↔ Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) Z.proj e).hom.toRingHom) ⊆ (W : Set _)) →
      ∀ q, q ∈ W ↔ (s x).left q ∈ M := by
    intro x W hW q
    obtain ⟨v, b, hb⟩ := exists_edge_range_comap_eq hfull hsurj x q
    let f : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Z.proj x) → X₀.left := (s x).left
    have hv : Set.range (s (Z.classicalPointVertex v)).left = {f q} := by
      rw [← Set.image_singleton, ← hb, ← Set.range_comp]
      exact congrArg Set.range (funext fun p => (apply_left_comap hs b p).symm)
    have h := hW _ b
    rw [hb, Set.singleton_subset_iff] at h
    exact h.symm.trans ⟨fun h => ⟨v, hv, h⟩, fun ⟨w, hw, h⟩ =>
      classicalPointVertex_mem_of_range_eq hs hfull hsurj hP hw hv h⟩
  refine ⟨⟨M, isOpen_iff_forall_mem_open.2 fun z hz => ?_⟩, Set.ext fun x => ?_⟩
  · obtain ⟨u, hu, q, rfl⟩ := exists_isOpenImmersion_classicalPoint hsurj z
    obtain ⟨W, hW⟩ := hP (Z.classicalPointVertex u)
    let f : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Z.proj
      (Z.classicalPointVertex u)) → X₀.left := (s (Z.classicalPointVertex u)).left
    refine ⟨f '' (W : Set _), ?_,
      (s (Z.classicalPointVertex u)).left.isOpenEmbedding.isOpenMap _ W.isOpen,
      Set.mem_image_of_mem f ((key _ W hW q).2 hz)⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (key _ W hW p).1 hp
  · obtain ⟨W, hW⟩ := hP x
    have hid : pointMap (animatedAlgebras.piZero k) Z.proj (Edge.id x) = 𝟙 _ := by
      rw [pointMap, Edge.map_id]
      exact nerve.homEquiv_id _
    rw [hW x (Edge.id x), hid]
    refine ⟨?_, fun h => ?_⟩
    · rintro h _ ⟨q, rfl⟩
      exact (key x W hW q).1 (h ⟨q, rfl⟩)
    · rintro q -
      exact (key x W hW q).2 (h ⟨q, rfl⟩)

end DerivedGeometry.Prestack
