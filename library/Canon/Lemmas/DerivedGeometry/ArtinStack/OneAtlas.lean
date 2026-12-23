import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelIndependence
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothSource

/-!
# One atlas decides

What holds for affines over an Artin stack and is local for smooth maps may be tested on the members
of one atlas, since every affine that is smooth over the stack has a smooth cover by affines that
are smooth over these members.  In particular an affine is smooth over the stack exactly when each
of its base changes to affines has an atlas with members smooth over the affine in question.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I, §4.1 of chapter 2.

## Main results

* `DerivedGeometry.IsArtinOfLevel.exists_smooth_edges`: smooth covers by the members of an atlas.
* `DerivedGeometry.isSmoothOfLevel_succ_iff_exists_atlas`: smooth affines.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {Y : Over (animatedAlgebras k)}

/-- The affines smooth over a fibre product are smooth when the factors are exchanged. -/
theorem isSmoothOfLevel_swap (hY : leftFibrations Y.hom) (n : ℕ) {y z : AffineOver Y}
    {w : AffineOver (y.fibreProduct z)} (hw : IsSmoothOfLevel n (y.fibreProduct z) w) :
    IsSmoothOfLevel n (z.fibreProduct y) ⟨(w.1.2, w.1.1), w.2.symm⟩ := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hY
  let φ : (pointFibreProduct y.toStack z : SSet.{u + 1}) ⟶
      (pointFibreProduct z.toStack y : SSet.{u + 1}) :=
    { app := fun _ => ↾fun b => ⟨(b.1.2, b.1.1), b.2.symm⟩
      naturality := fun _ _ _ => rfl }
  have : ∀ m, IsIso (φ.app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun b b' h => Subtype.ext (Prod.ext (congrArg (fun r => r.1.2) h)
        (congrArg (fun r => r.1.1) h)),
      fun b => ⟨⟨(b.1.2, b.1.1), b.2.symm⟩, rfl⟩⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  have hy := leftFibrations_fibreProduct hY y z
  have hz := leftFibrations_fibreProduct hY z y
  have : Quasicategory (pointFibreProduct y.toStack z : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations hy
  have : Quasicategory (pointFibreProduct z.toStack y : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations hz
  refine (isSmoothOfLevel_iff_of_isEquivalence n hy hz
    (Over.homMk φ ?_) (isEquivalence_of_isIso φ) (Edge.id _) (isInvertibleEdge_id _)).1 hw
  exact (congrArg (· ≫ Y.hom) (isPullback_fibreProduct y.toStack z.toStack).w).symm

/-- The preimage of a prime along a composite of maps of algebras. -/
theorem comap_of_comp {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (e : f ≫ g = h) (p : PrimeSpectrum C) : PrimeSpectrum.comap f.hom.toRingHom
      (PrimeSpectrum.comap g.hom.toRingHom p) = PrimeSpectrum.comap h.hom.toRingHom p := by
  subst e
  rfl

/-- The primes at an affine `y` seen from the points of its slice. -/
theorem comap_slicePointEdge {Y : SSet.{u + 1}} [Quasicategory Y] (q : Y ⟶ animatedAlgebras k)
    {y : Y _⦋0⦌} {w w' : (altSlice (SSet.const y : Δ[0] ⟶ Y)) _⦋0⦌} (s : Edge w w')
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (altSlice.forget _ ≫ q) w')) :
    PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) q
      (slicePointEdge w)).hom.toRingHom (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k)
        (altSlice.forget _ ≫ q) s).hom.toRingHom p) =
      PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) q
        (slicePointEdge w')).hom.toRingHom p := by
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge s
  have h : pointMap (animatedAlgebras.piZero k) q (slicePointEdge w) ≫
      pointMap (animatedAlgebras.piZero k) (altSlice.forget _ ≫ q) s =
        pointMap (animatedAlgebras.piZero k) q (slicePointEdge w') :=
    nerve.homEquiv_comp (t.map (q ≫ _))
  exact comap_of_comp h p

/-- **Smooth covers by the members of an atlas.**  Every prime at an affine that is smooth over an
Artin stack is reached by a smooth map to an affine that is smooth over a member of the atlas. -/
theorem IsArtinOfLevel.exists_smooth_edges {n : ℕ} (hY : leftFibrations Y.hom)
    (h : IsArtinOfLevel n Y) {ι : Type (u + 1)} {v : ι → AffineOver Y}
    (hv : ∀ i, IsSmoothOfLevel n Y (v i))
    (hs : IsJointlySurjective (animatedAlgebras.piZero k) Y.hom v) {y : AffineOver Y}
    (hy : IsSmoothOfLevel n Y y)
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.hom y)) :
    ∃ (i : ι) (z : AffineOver Y) (f : Edge y z) (f' : Edge (v i) z),
      animatedAlgebras.IsSmooth (Y.hom.app _ f.edge) ∧
      animatedAlgebras.IsSmooth (Y.hom.app _ f'.edge) ∧
      p ∈ Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) Y.hom f).hom.toRingHom) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hY
  obtain ⟨i, z, e, e', p', rfl⟩ := hs y p
  obtain ⟨a, rfl, ha⟩ := exists_slicePointEdge_eq e
  obtain rfl : slicePointEdge a = e := Edge.ext ha
  obtain ⟨b, hb, -⟩ := exists_slicePointEdge_eq e'
  have hW := leftFibrations_fibreProduct hY y (v i)
  have h' := h.succ n hY
  obtain ⟨-, κ, -, t, ht, hj⟩ := (h'.fibreProduct hY y (v i)).succ n hW
  obtain ⟨m, x, g, g', p'', rfl⟩ := hj ⟨(a, b), hb.symm⟩ p'
  have htm := (isSmoothOfLevel_succ_iff n hW (h'.fibreProduct hY y (v i))).1 (ht m)
  have h₁ := (isSmoothOfLevel_succ_iff n hY h).2 (hv i) y _ (isSmoothOfLevel_swap hY n htm)
  have h₂ := (isSmoothOfLevel_succ_iff n hY h).2 hy (v i) _ htm
  have h₃ : y.toStack.app _ (t m).1.1 = (v i).toStack.app _ (t m).1.2 := (t m).2
  refine ⟨i, y.toStack.app _ (t m).1.1, slicePointEdge (t m).1.1,
    (slicePointEdge (t m).1.2).ofEq rfl h₃.symm, h₁, h₂, ?_⟩
  let φ := (pointFibreProduct y.toStack (v i)).ι ≫ fst _ _
  exact ⟨_, (comap_slicePointEdge Y.hom (g'.map φ) p'').trans
    (comap_slicePointEdge Y.hom (g.map φ) p'').symm⟩

/-- A map to an affine is smooth if there are smooth maps to its source, jointly surjective on
spectra, whose composites with it are smooth. -/
theorem isSmooth_slicePointEdge_of_cover {X Y : SSet.{u + 1}} [Quasicategory Y]
    {q : Y ⟶ animatedAlgebras k} {r : X ⟶ animatedAlgebras k} {z : Y _⦋0⦌}
    (g : X ⟶ altSlice (SSet.const z : Δ[0] ⟶ Y)) (hg : g ≫ altSlice.forget _ ≫ q = r) {w : X _⦋0⦌}
    (h : ∀ p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) r w),
      ∃ (x : X _⦋0⦌) (f : Edge w x), animatedAlgebras.IsSmooth (r.app _ f.edge) ∧
        animatedAlgebras.IsSmooth (q.app _ (slicePointEdge (g.app _ x)).edge) ∧
        p ∈ Set.range (PrimeSpectrum.comap
          (pointMap (animatedAlgebras.piZero k) r f).hom.toRingHom)) :
    animatedAlgebras.IsSmooth (q.app _ (slicePointEdge (g.app _ w)).edge) := by
  subst hg
  choose x f hf hx hp using h
  have t := fun p => (nonempty_compStruct_slicePointEdge ((f p).map g)).some
  exact animatedAlgebras.IsSmooth.of_smooth_cover (g := (slicePointEdge (g.app _ w)).map q)
    (l := fun p => (forgetEdge ((f p).map g)).map q)
    (c := fun p => (slicePointEdge (g.app _ (x p))).map q) (fun p => (t p).map q) hf
    (fun p => ⟨p, hp p⟩) hx

/-- **Smooth affines by atlases.**  An affine whose base changes to affines are Artin stacks is
smooth exactly when each of these has an atlas whose members are smooth over the affine below it. -/
theorem isSmoothOfLevel_succ_iff_exists_atlas {n : ℕ} (hY : leftFibrations Y.hom) {y : AffineOver Y}
    (h : ∀ z : AffineOver Y, IsArtinOfLevel n (y.fibreProduct z)) : IsSmoothOfLevel (n + 1) Y y ↔
      ∀ z : AffineOver Y, ∃ (ι : Type (u + 1)) (_ : Small.{u} ι)
        (w : ι → AffineOver (y.fibreProduct z)),
        (∀ i, IsSmoothOfLevel n (y.fibreProduct z) (w i)) ∧
          IsJointlySurjective (animatedAlgebras.piZero k) (y.fibreProduct z).hom w ∧
            ∀ i, animatedAlgebras.IsSmooth (Y.hom.app _ (pointFibreProduct.edge (w i))) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hY
  refine ⟨fun hy z => ?_, fun hy z w hw => ?_⟩
  · have hW := leftFibrations_fibreProduct hY y z
    obtain ⟨-, ι, hι, w, hw, hs⟩ := (h z).succ n hW
    have hw' := fun i => ((h z).isSmoothOfLevel_succ_iff n hW).1 (hw i)
    exact ⟨ι, hι, w, hw', hs, fun i => hy z _ (hw' i)⟩
  · obtain ⟨ι, -, v, hv, hs, hvz⟩ := hy z
    refine isSmooth_slicePointEdge_of_cover (r := (y.fibreProduct z).hom)
      ((pointFibreProduct y.toStack z).ι ≫ snd _ _)
      (congrArg (· ≫ Y.hom) (isPullback_fibreProduct y.toStack z.toStack).w).symm fun p => ?_
    obtain ⟨i, x, f, f', hf, hf', hp⟩ := (h z).exists_smooth_edges
      (leftFibrations_fibreProduct hY y z) hv hs hw p
    exact ⟨x, f, hf, edge_mem_of_edge Y.hom (S := {e | animatedAlgebras.IsSmooth e})
      Prestack.isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge (hvz i) f' hf', hp⟩

end DerivedGeometry
