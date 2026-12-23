import Canon.AlgebraicGeometry.Prestack.SeparatedScheme
import Canon.Lemmas.DerivedGeometry.ArtinStack.FunctionLoci
import Canon.Lemmas.DerivedGeometry.ArtinStack.OneAtlas
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.SmoothDescent.InitialEdges

/-!
# Smooth schematic maps and Zariski atlases

The base change of a smooth schematic map to an affine scheme `Spec A` has a Zariski atlas of affine
schemes smooth over `A`.  Over the rationals all its affine opens are then smooth over `A`, as they
are covered by affine opens that lie in members of the atlas, and smoothness is local on the source.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I, 3.6.5 of chapter 2.

## Main results

* `DerivedGeometry.Prestack.isSmooth_edge_of_isZariskiAtlas`
* `DerivedGeometry.Prestack.isSmoothSchematic_tfae`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open ComplementaryLemmas.DerivedScheme

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {V X : Prestack k} {f : V ⟶ X} {x : X.points _⦋0⦌}

/-- The algebra of a point of the base change is that of its image. -/
theorem snd_forget_proj (f : V ⟶ X) (x : X.points _⦋0⦌) :
    ((pointFibreProduct (Hom.points f) x).ι ≫ CartesianMonoidalCategory.snd _ _) ≫
      altSlice.forget (SSet.const x : Δ[0] ⟶ X.points) ≫ X.proj = (baseChange f x).proj := by
  have h := congrArg (· ≫ X.proj) (isPullback_fibreProduct (Hom.points f)
    (altSlice.forget (SSet.const x : Δ[0] ⟶ X.points))).w
  simp only [Category.assoc, Hom.points_proj] at h
  exact (Category.assoc _ _ _).trans h.symm

/-- A point of a slice is smooth over the base if a smooth edge leads to it from a point that is. -/
theorem isSmooth_slicePointEdge_of_edge {A B : SSet.{u + 1}} [Quasicategory B]
    {q : B ⟶ animatedAlgebras k} {r : A ⟶ animatedAlgebras k} {z : B _⦋0⦌}
    (g : A ⟶ altSlice (SSet.const z : Δ[0] ⟶ B)) (hg : g ≫ altSlice.forget _ ≫ q = r)
    {a b : A _⦋0⦌} (e : Edge a b) (he : animatedAlgebras.IsSmooth (r.app _ e.edge))
    (ha : animatedAlgebras.IsSmooth (q.app _ (slicePointEdge (g.app _ a)).edge)) :
    animatedAlgebras.IsSmooth (q.app _ (slicePointEdge (g.app _ b)).edge) := by
  subst hg
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge (e.map g)
  exact animatedAlgebras.IsSmooth.comp (e₀₁ := (slicePointEdge (g.app _ a)).map q)
    (e₁₂ := (forgetEdge (e.map g)).map q) (e₀₂ := (slicePointEdge (g.app _ b)).map q) (t.map q) ha
      he

variable [Algebra ℚ k]

/-- An affine open contains a smaller one around each of its points with values in a field, in any
Zariski open that contains this point. -/
theorem exists_isAffineOpenPoint_mem {W : Prestack k} {y : W.points _⦋0⦌}
    (hy : IsAffineOpenPoint W y) {P : Set (W.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) W.proj P) {t : W.points _⦋0⦌} (ht : t ∈ P)
    (hf : IsField (pointRing (animatedAlgebras.piZero k) W.proj t)) (e : Edge y t) :
    ∃ z ∈ P, IsAffineOpenPoint W z ∧ Nonempty (Edge y z) ∧ Nonempty (Edge z t) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations W.property
  obtain ⟨c, i, hi⟩ := exists_chart_of_isAffineOpenPoint hT hy
  obtain ⟨I⟩ := hi.nonempty_invStruct
  obtain ⟨e', -⟩ := InfinityCat.exists_compStruct I.inv e
  obtain ⟨U, hU⟩ := hP c.1.1.1
  let := hf.toField
  obtain ⟨_, ⟨a, rfl⟩, ha, haU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      ((hU t e').1 ht ⟨⊥, rfl⟩) U.2
  obtain ⟨b, hb⟩ := c.piZeroEquiv.surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨z, -, -, hz⟩ := exists_basicOpen hT c b
  obtain ⟨g, hg⟩ := (hz z.1.1.1).1 ⟨Edge.id _⟩
  obtain ⟨g', -⟩ := InfinityCat.exists_compStruct i g
  refine ⟨z.1.1.1, (hU _ g).2 (((range_comap_subset_basicOpen_iff _ a).2 ?_).trans haU), z.2, ⟨g'⟩,
    (hz t).2 ⟨e', ?_⟩⟩
  · rw [← hb]
    exact hg
  · refine isUnit_iff_ne_zero.2 fun h => ha ?_
    rw [← hb]
    exact h

/-- Near each of its primes an affine open contains one that lies in a member of a given Zariski
atlas. -/
theorem exists_isAffineOpenPoint_of_isZariskiAtlas {W : Prestack k} {ι : Type*}
    {y : ι → W.points _⦋0⦌} (hy : IsZariskiAtlas W y) {z : W.points _⦋0⦌}
    (hz : IsAffineOpenPoint W z)
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.proj z)) :
    ∃ (w : W.points _⦋0⦌) (i : ι) (e : Edge z w), IsAffineOpenPoint W w ∧ Nonempty (Edge (y i) w) ∧
      p ∈ Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) W.proj e).hom.toRingHom) := by
  obtain ⟨t, e, ht, he⟩ := exists_edge_field_point z p
  obtain ⟨i, ⟨a⟩⟩ := hy.2 t ht
  obtain ⟨P, hP, hyP, hi⟩ := hy.1 i
  obtain ⟨w, hw, hwo, ⟨g⟩, ⟨h⟩⟩ := exists_isAffineOpenPoint_mem hz hP
    (hP.mem_of_edge a ((vertex_mem_fullSubcomplex_iff _).1 hyP)) ht e
  obtain ⟨Q, hQ, hzQ, hq⟩ := hz
  have hzQ' := (vertex_mem_fullSubcomplex_iff _).1 hzQ
  have := ht.nontrivial
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.proj t)) :=
    inferInstance
  have hp := he.subset ⟨q, rfl⟩
  have hc := pointMap_comp_of_mem hq (hQ.mem_of_edge g hzQ') (hQ.mem_of_edge e hzQ') g h e
    (π := animatedAlgebras.piZero k) (p := W.proj)
  exact ⟨w, i, g, hwo, nonempty_edge_of_mem hi hw, _, (comap_of_comp hc q).trans hp⟩

/-- **Smoothness is tested on an atlas.**  If the base change of a map to an affine scheme `Spec A`
has a Zariski atlas of affine schemes smooth over `A`, then all its affine opens are smooth over
`A`. -/
theorem isSmooth_edge_of_isZariskiAtlas {ι : Type*} {y : ι → (baseChange f x).points _⦋0⦌}
    (hy : IsZariskiAtlas (baseChange f x) y)
    (hs : ∀ i, animatedAlgebras.IsSmooth (X.proj.app _ (pointFibreProduct.edge (y i))))
    {z : (baseChange f x).points _⦋0⦌} (hz : IsAffineOpenPoint (baseChange f x) z) :
    animatedAlgebras.IsSmooth (X.proj.app _ (pointFibreProduct.edge z)) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have ho {a b : (baseChange f x).points _⦋0⦌} (ha : IsAffineOpenPoint (baseChange f x) a)
      (hb : IsAffineOpenPoint (baseChange f x) b) (e : Edge a b) :
      animatedAlgebras.IsSmooth (e.map (baseChange f x).proj).edge := by
    obtain ⟨P, hP, haP, hi⟩ := ha
    obtain ⟨Q, hQ, hbQ, hj⟩ := hb
    exact isSmooth_proj_of_isStronglyInitial hP hQ hT hi hj e
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  refine isSmooth_slicePointEdge_of_cover _ (snd_forget_proj f x) fun p => ?_
  obtain ⟨w, i, e, hw, ⟨g⟩, hp⟩ := exists_isAffineOpenPoint_of_isZariskiAtlas hy hz p
  exact ⟨w, e, ho hz hw e, isSmooth_slicePointEdge_of_edge _ (snd_forget_proj f x) g
    (ho (hy.1 i) hw g) (hs i), hp⟩

/-- **Smooth schematic maps.**  A map of prestacks is smooth and schematic exactly when it is
schematic and its base changes to affine schemes `Spec A` are smooth over `A`: some Zariski atlas of
the base change, or equivalently every one, consists of affine schemes smooth over `A`. -/
theorem isSmoothSchematic_tfae (f : V ⟶ X) :
    List.TFAE [IsSmoothSchematic f,
      IsSchematic f ∧ ∀ x : X.points _⦋0⦌, ∃ (ι : Type u) (y : ι → (baseChange f x).points _⦋0⦌),
        IsZariskiAtlas (baseChange f x) y ∧
          ∀ i, animatedAlgebras.IsSmooth (X.proj.app _ (pointFibreProduct.edge (y i))),
      IsSchematic f ∧ ∀ (x : X.points _⦋0⦌) (ι : Type u) (y : ι → (baseChange f x).points _⦋0⦌),
        IsZariskiAtlas (baseChange f x) y →
          ∀ i, animatedAlgebras.IsSmooth (X.proj.app _ (pointFibreProduct.edge (y i)))] := by
  tfae_have 1 → 2 := by
    rintro ⟨hsep, h⟩
    have key (x : X.points _⦋0⦌) : ∃ (ι : Type u) (y : ι → (baseChange f x).points _⦋0⦌),
        IsZariskiAtlas (baseChange f x) y ∧
          ∀ i, animatedAlgebras.IsSmooth (X.proj.app _ (pointFibreProduct.edge (y i))) := by
      obtain ⟨-, ι, P, hP, hcov⟩ := h x
      choose hP c hc hs using hP
      refine ⟨ι, fun i => (c i).1, ⟨fun i => ⟨P i, hP i, (c i).2, hc i⟩, fun v hv => ?_⟩, hs⟩
      obtain ⟨i, hi⟩ := hcov v hv
      exact ⟨i, nonempty_edge_of_mem (hc i) hi⟩
    exact ⟨fun x => ⟨(h x).1, hsep x, (key x).imp fun _ => Exists.imp fun _ => And.left⟩, key⟩
  tfae_have 2 → 3 := fun ⟨hf, h⟩ => ⟨hf, fun x ι z hz i => by
    obtain ⟨_, y, hy, hs⟩ := h x
    exact isSmooth_edge_of_isZariskiAtlas hy hs (hz.1 i)⟩
  tfae_have 3 → 1 := fun ⟨hf, h⟩ => ⟨fun x => (hf x).2.1, fun x => ⟨(hf x).1, by
    obtain ⟨ι, y, hy⟩ := (hf x).2.2
    choose P hP hyP hi using hy.1
    refine ⟨ι, P, fun i => ⟨hP i, ⟨y i, hyP i⟩, hi i, h x ι y hy i⟩, fun v hv => ?_⟩
    obtain ⟨i, ⟨e⟩⟩ := hy.2 v hv
    exact ⟨i, (hP i).mem_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 (hyP i))⟩⟩⟩
  tfae_finish

end DerivedGeometry.Prestack

end
