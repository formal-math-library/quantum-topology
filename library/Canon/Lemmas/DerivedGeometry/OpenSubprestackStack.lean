import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.PointLocus
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges

/-!
# Open subprestacks of derived stacks

A Zariski open subprestack of a derived stack is a derived stack: finite products of algebras and
étale coverings are jointly surjective on spectra, so a point lies in an open as soon as it does
so locally.

## Main results

* `DerivedGeometry.Prestack.isDerivedStack_subprestack`: opens of derived stacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A point lies in an open if the primes of its ring come from pushforwards that do. -/
theorem IsZariskiOpen.mem_of_forall_exists {B X : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P)
    {x : X _⦋0⦌} (h : ∀ q : PrimeSpectrum (pointRing π p x), ∃ (y : X _⦋0⦌) (e : SSet.Edge x y)
      (q' : PrimeSpectrum (pointRing π p y)),
      y ∈ P ∧ PrimeSpectrum.comap (pointMap π p e).hom.toRingHom q' = q) : x ∈ P := by
  obtain ⟨W, hW⟩ := hP x
  refine (hW x (.id x)).2 ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨y, e, q', hy, hq⟩ := h (PrimeSpectrum.comap (pointMap π p (.id x)).hom.toRingHom q)
  exact Set.mem_of_eq_of_mem hq.symm ((hW y e).1 hy ⟨q', rfl⟩)

/-- Lying in an open is local along a descent cone. -/
theorem IsZariskiOpen.mem_of_descentCone (c : DescentCone k) {P : Set (c.cone.left _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) c.cone.hom P)
    (h : ∀ t, c.inclusion.left.app _ t ∈ P) (t : c.cone.left _⦋0⦌) : t ∈ P := by
  rcases c with ⟨n, F, hF⟩ | ⟨A, B, f, Z, hZ⟩
  · have hleg : ∀ i : ULift.{u + 1} (Fin n), nerveEquiv.symm
        (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) ∈ P := fun i => by
      have e : (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op).app
          (op ⦋0⦌) (nerveEquiv.symm (op (Discrete.mk i))) = nerveEquiv.symm
            (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)) :=
        nerveEquiv.injective rfl
      exact (congrArg (fun z => z ∈ P) e).mp (h _)
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of i => exact hleg i.as
    | star =>
      refine hP.mem_of_forall_exists fun q => ?_
      obtain ⟨i, q', hq⟩ := exists_comap_eq_of_bijective_components
        (fun i : Fin n => nerve.homEquiv ((productLeg F ⟨i⟩).map (animatedAlgebras.piZero k)))
        (animatedAlgebras.bijective_piZero_productLeg hF) q
      exact ⟨_, nerve.edgeMk (Quiver.Hom.op ((productShapeCofan.{u} n).inj ⟨i⟩)), q', hleg ⟨i⟩, hq⟩
  · have hcos : ∀ m : SimplexCategory, nerveEquiv.symm
        (AsSmall.up.obj (WithInitial.of m : AugmentedSimplexCategory)) ∈ P := fun m => by
      have e : cosimplicialInclusion.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj m)) =
          nerveEquiv.symm (AsSmall.up.obj (WithInitial.of m : AugmentedSimplexCategory)) :=
        nerveEquiv.injective rfl
      exact (congrArg (fun z => z ∈ P) e).mp (h _)
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective t
    cases v with
    | of m => exact hcos m
    | star =>
      have key : ∀ {Y : SSet.{u + 1}} {p : Y ⟶ animatedAlgebras k} {x y : Y _⦋0⦌}
          (e : SSet.Edge x y), animatedAlgebras.IsFaithfullyFlat (e.map p).edge →
            (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom.FaithfullyFlat :=
        fun e he =>
          have key' : ∀ (π : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k)),
              (nerve.homEquiv ((e.map _).map π)).hom.toRingHom.FaithfullyFlat →
                (pointMap π _ e).hom.toRingHom.FaithfullyFlat := fun _ h => h
          key' _ ((animatedAlgebras.homEquiv_map_piZero_iff
            RingHom.FaithfullyFlat.respectsIso (e.map _)).2 he.2)
      refine hP.mem_of_forall_exists fun q => ?_
      let a := augmentationEdge (AsSmall.up.{0, 0, u + 1}.obj (WithInitial.of ⦋0⦌))
      obtain ⟨q', hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
        (key a (augmentationEdge_mem_etaleCoverings f.1 ⟨f.2.1, f.2.2⟩ Z hZ).2)).2 q
      exact ⟨_, a, q', hcos ⦋0⦌, hq⟩

/-- **Zariski opens of derived stacks are derived stacks.** -/
theorem Prestack.isDerivedStack_subprestack {Y : Prestack k} (hY : IsDerivedStack Y.obj)
    {P : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P) :
    IsDerivedStack (Y.subprestack fun _ _ e => hP.mem_of_edge e).obj := by
  refine isDerivedStack_fullSubcomplex hY P (fun _ _ e => hP.mem_of_edge e) fun c f h t => ?_
  have main : ∀ (g : c.cone.left ⟶ animatedAlgebras k) (_ : g = c.cone.hom)
      (P' : Set (c.cone.left _⦋0⦌)), IsZariskiOpen (animatedAlgebras.piZero k) g P' →
      (∀ t, c.inclusion.left.app _ t ∈ P') → ∀ t, t ∈ P' := by
    rintro g rfl P' hP' h'
    exact hP'.mem_of_descentCone c h'
  exact main (f.left ≫ Y.obj.hom) (Over.w f) (f.left.app _ ⁻¹' P)
    (fun x => (hP (f.left.app _ x)).imp fun W hW y e => hW _ (e.map f.left)) h t

end DerivedGeometry

end
