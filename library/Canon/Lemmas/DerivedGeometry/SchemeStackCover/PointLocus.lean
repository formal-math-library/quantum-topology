import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.StackificationPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.CoverBaseChange
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# The points of a prestack over an open of a scheme

Let every point of a prestack give, naturally in edges, a point of a scheme in `π₀` of its
algebra.  The points that land in an open of the scheme form a Zariski open subprestack, which is
a derived stack when the prestack is one: finite products of algebras and étale coverings are
jointly surjective on spectra.

## Main definitions and results

* `DerivedGeometry.pointLocus s U`, with `isZariskiOpen_pointLocus`.
* `DerivedGeometry.isDerivedStack_pointLocus`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

/-- Every prime of a finite product comes from a factor. -/
theorem exists_comap_eq_of_bijective_components {ι : Type*} [Finite ι] {A : CommAlgCat.{u} k}
    {B : ι → CommAlgCat.{u} k} (g : ∀ i, A ⟶ B i)
    (hb : Function.Bijective fun (a : A) i => (g i).hom a) (q : PrimeSpectrum A) :
    ∃ (i : ι) (q' : PrimeSpectrum (B i)), PrimeSpectrum.comap (g i).hom.toRingHom q' = q := by
  let e : A ≃+* ∀ i, B i := RingEquiv.ofBijective (RingHom.pi fun i => (g i).hom.toRingHom) hb
  obtain ⟨i, q', hq⟩ :=
    PrimeSpectrum.exists_comap_evalRingHom_eq ((PrimeSpectrum.comapEquiv e) q)
  refine ⟨i, q', ((PrimeSpectrum.comapEquiv e).symm_apply_apply q ▸ ?_ : _)⟩
  rw [← hq]
  rfl

variable {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : Y ⟶ B}
  (s : ∀ x, (algSpec (CommRingCat.of k)).obj (op (pointRing π p x)) ⟶ X)

/-- The points that land in a set of points of the scheme. -/
def pointLocus (U : Set X.left) : Set (Y _⦋0⦌) := {x | Set.range (s x).left ⊆ U}

variable {s} (hs : ∀ x y (e : SSet.Edge x y),
  (algSpec (CommRingCat.of k)).map (pointMap π p e).op ≫ s x = s y) {U : Set X.left}

include hs in
/-- The point of the target of an edge is that of the source on the spectrum of the target. -/
theorem apply_left_comap {x y : Y _⦋0⦌} (e : SSet.Edge x y)
    (q : PrimeSpectrum (pointRing π p y)) :
    (s x).left (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom q) = (s y).left q := by
  rw [← hs x y e]
  rfl

include hs in
/-- The locus contains the targets of edges out of it. -/
theorem pointLocus_edge {x y : Y _⦋0⦌} (e : SSet.Edge x y) (hx : x ∈ pointLocus s U) :
    y ∈ pointLocus s U := by
  rintro _ ⟨q, rfl⟩
  exact hx ⟨_, apply_left_comap hs e q⟩

include hs in
/-- **The points that land in an open form a Zariski open.** -/
theorem isZariskiOpen_pointLocus (U : X.left.Opens) :
    IsZariskiOpen π p (pointLocus s (U : Set X.left)) := by
  intro x
  refine ⟨⟨(s x).left ⁻¹' (U : Set X.left), U.isOpen.preimage (s x).left.continuous⟩,
    fun y e => ⟨?_, fun h => ?_⟩⟩
  · rintro h _ ⟨q, rfl⟩
    change (s x).left (PrimeSpectrum.comap _ q) ∈ (U : Set X.left)
    exact Set.mem_of_eq_of_mem (apply_left_comap hs e q) (h ⟨q, rfl⟩)
  · rintro _ ⟨q, rfl⟩
    exact Set.mem_of_eq_of_mem (apply_left_comap hs e q).symm (h ⟨q, rfl⟩)

/-- Landing in a set of points of the scheme is local along a descent cone. -/
theorem mem_pointLocus_of_descentCone (c : DescentCone k)
    {s : ∀ t : c.cone.left _⦋0⦌, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) c.cone.hom t)) ⟶ X}
    (hs : ∀ x y (e : SSet.Edge x y), (algSpec (CommRingCat.of k)).map
      (pointMap (animatedAlgebras.piZero k) c.cone.hom e).op ≫ s x = s y)
    (h : ∀ t, c.inclusion.left.app _ t ∈ pointLocus s U) (t : c.cone.left _⦋0⦌) :
    t ∈ pointLocus s U := by
  rcases c with ⟨n, F, hF⟩ | ⟨A, B, f, Z, hZ⟩
  · have hleg : ∀ i : ULift.{u + 1} (Fin n), nerveEquiv.symm
        (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) ∈ pointLocus s U :=
      fun i => by
      have e : (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app
          (op ⦋0⦌) (nerveEquiv.symm (op (Discrete.mk i))) = nerveEquiv.symm
            (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) :=
        nerveEquiv.injective rfl
      exact (congrArg (fun z => z ∈ pointLocus s U) e).mp (h _)
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of i => exact hleg i.as
    | star =>
      rintro _ ⟨q, rfl⟩
      obtain ⟨i, q', hq⟩ := exists_comap_eq_of_bijective_components
        (fun i : Fin n => nerve.homEquiv ((productLeg F ⟨i⟩).map (animatedAlgebras.piZero k)))
        (animatedAlgebras.bijective_piZero_productLeg hF) q
      exact Set.mem_of_eq_of_mem
        ((congrArg _ hq.symm).trans (apply_left_comap hs (nerve.edgeMk (Quiver.Hom.op
          ((productShapeCofan.{u} n).inj ⟨i⟩))) q'))
        (hleg ⟨i⟩ ⟨q', rfl⟩)
  · have hcos : ∀ m : SimplexCategory, nerveEquiv.symm
        (AsSmall.up.obj (WithInitial.of m : AugmentedSimplexCategory)) ∈ pointLocus s U :=
      fun m => by
      have e : cosimplicialInclusion.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj m)) =
          nerveEquiv.symm (AsSmall.up.obj (WithInitial.of m : AugmentedSimplexCategory)) :=
        nerveEquiv.injective rfl
      exact (congrArg (fun z => z ∈ pointLocus s U) e).mp (h _)
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of m => exact hcos m
    | star =>
      let a := augmentationEdge (AsSmall.up.{0, 0, u + 1}.obj (WithInitial.of ⦋0⦌))
      have key : ∀ {Y : SSet.{u + 1}} {p : Y ⟶ animatedAlgebras k} {x y : Y _⦋0⦌}
          (e : SSet.Edge x y), animatedAlgebras.IsFaithfullyFlat (e.map p).edge →
            (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom.FaithfullyFlat :=
        fun e he =>
          have key' : ∀ (π : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)),
              (nerve.homEquiv ((e.map _).map π)).hom.toRingHom.FaithfullyFlat →
                (pointMap π _ e).hom.toRingHom.FaithfullyFlat := fun _ h => h
          key' _ ((animatedAlgebras.homEquiv_map_piZero_iff
            RingHom.FaithfullyFlat.respectsIso (e.map _)).2 he.2)
      rintro _ ⟨q, rfl⟩
      let a := augmentationEdge (AsSmall.up.{0, 0, u + 1}.obj (WithInitial.of ⦋0⦌))
      obtain ⟨q', hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
        (key a (augmentationEdge_mem_etaleCoverings f.1 ⟨f.2.1, f.2.2⟩ Z hZ).2)).2 q
      exact Set.mem_of_eq_of_mem ((congrArg _ hq.symm).trans (apply_left_comap hs a q'))
        (hcos ⦋0⦌ ⟨q', rfl⟩)

variable {W : Over (animatedAlgebras k)}
  {s : ∀ x : W.left _⦋0⦌, (algSpec (CommRingCat.of k)).obj
    (op (pointRing (animatedAlgebras.piZero k) W.hom x)) ⟶ X}

/-- **The points of a derived stack that land in a set of points form a derived stack.** -/
theorem isDerivedStack_pointLocus (hW : IsDerivedStack W)
    (hs : ∀ x y (e : SSet.Edge x y), (algSpec (CommRingCat.of k)).map
      (pointMap (animatedAlgebras.piZero k) W.hom e).op ≫ s x = s y) (U : Set X.left) :
    IsDerivedStack (Over.mk
      ((InfinityCat.fullSubcomplex W.left (pointLocus s U)).ι ≫ W.hom)) := by
  refine isDerivedStack_fullSubcomplex hW _ (fun _ _ e h => pointLocus_edge hs e h)
    fun c f h t => ?_
  have main : ∀ (g : c.cone.left ⟶ animatedAlgebras k) (_ : g = c.cone.hom)
      (s' : ∀ t, (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) g t)) ⟶ X),
      (∀ x y (e : SSet.Edge x y), (algSpec (CommRingCat.of k)).map
        (pointMap (animatedAlgebras.piZero k) g e).op ≫ s' x = s' y) →
      (∀ t, c.inclusion.left.app _ t ∈ pointLocus s' U) → ∀ t, t ∈ pointLocus s' U := by
    rintro g rfl s' hs' h'
    exact mem_pointLocus_of_descentCone c hs' h'
  exact main (f.left ≫ W.hom) (Over.w f) (fun t => s (f.left.app _ t))
    (fun _ _ e => hs _ _ (e.map f.left)) h t

end DerivedGeometry

end
