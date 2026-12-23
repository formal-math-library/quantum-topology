import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Charts
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.FullSubcomplex
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields

/-!
# Open subprestacks of open subprestacks

A Zariski open of a Zariski open subprestack is a Zariski open of the whole prestack, so the affine
opens of the part are affine opens of the whole.

## Main results

* `DerivedGeometry.IsZariskiOpen.of_subset`: opens of opens are open.
* `DerivedGeometry.Prestack.IsAffineOpenPoint.of_subprestack`: the affine opens.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat TopologicalSpace

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {p : X ⟶ B} {P Q : Set (X _⦋0⦌)}

/-- **Opens of opens are open.**  A set of points of an open subprestack that is open there is open
in the whole prestack. -/
theorem IsZariskiOpen.of_subset [SSet.Quasicategory B] (hπ : HasLocalisations π)
    (hp : SSet.leftFibrations p)
    (hfield : ∀ (x : X _⦋0⦌) (q : PrimeSpectrum (pointRing π p x)), ∃ (y : X _⦋0⦌) (e : Edge x y),
      IsField (pointRing π p y) ∧
        Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ {q})
    (hP : IsZariskiOpen π p P) (hQP : Q ⊆ P)
    (hQ : ∀ x ∈ P, ∃ W : Opens (PrimeSpectrum (pointRing π p x)),
      ∀ (y : X _⦋0⦌) (e : Edge x y), y ∈ Q ↔
        Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ (W : Set _)) :
    IsZariskiOpen π p Q := by
  have : SSet.Quasicategory X := quasicategory_of_leftFibrations hp
  have hid : ∀ (x : X _⦋0⦌) (q),
      PrimeSpectrum.comap (pointMap π p (Edge.id x)).hom.toRingHom q = q := fun x q => by
    rw [pointMap_edge_id]
    rfl
  intro x
  -- the primes of a point `y` under `x` are seen by points over fields
  have key : ∀ (y : X _⦋0⦌) (e : Edge x y) (q),
      ∃ (z : X _⦋0⦌) (d : Edge y z) (h : Edge x z) (t : _), IsField (pointRing π p z) ∧
        PrimeSpectrum.comap (pointMap π p d).hom.toRingHom t = q ∧
        Set.range (PrimeSpectrum.comap (pointMap π p h).hom.toRingHom) ⊆
          {PrimeSpectrum.comap (pointMap π p e).hom.toRingHom q} := by
    intro y e q
    obtain ⟨z, d, hz, hd⟩ := hfield y q
    have := SSet.quasicategory₂_truncation (E := X)
    obtain ⟨⟨w, s⟩⟩ := SSet.Truncated.Quasicategory₂.fill21 e.toTruncated d.toTruncated
    have hc : pointMap π p e ≫ pointMap π p d = pointMap π p (SSet.Edge.ofTruncated w) :=
      pointMap_compStruct π p (SSet.Edge.CompStruct.ofTruncated s)
    have := hz.nontrivial
    obtain ⟨t⟩ : Nonempty (PrimeSpectrum (pointRing π p z)) := inferInstance
    refine ⟨z, d, SSet.Edge.ofTruncated w, t, hz, hd ⟨t, rfl⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [← hc]
    exact congrArg (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) (hd ⟨t, rfl⟩)
  obtain ⟨V, hV⟩ := hP x
  let G : Set (pointRing π p x) := {g | ∀ (y : X _⦋0⦌) (e : Edge x y),
    IsUnit ((pointMap π p e).hom g) → y ∈ Q}
  refine ⟨⨆ g ∈ G, PrimeSpectrum.basicOpen g, fun y e => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨z, d, h, t, hz, -, hq⟩ := key y e q
    have hunit := isUnit_iff_notMem_of_isField hz _ hq
    have hzQ : z ∈ Q := by
      obtain ⟨W, hW⟩ := hQ y (hQP hy)
      exact (hW z d).2 fun q _ => (hW y (Edge.id y)).1 hy ⟨q, hid y q⟩
    -- a localisation `x₁` of `x` in `P` through which `z` factors
    obtain ⟨_, ⟨r, rfl⟩, hr, hrV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        ((hV z h).1 (hQP hzQ) ⟨t, hq ⟨t, rfl⟩⟩) V.isOpen
    have hru := (hunit r).2 hr
    obtain ⟨x₁, a, ha, hfac⟩ := exists_pointLocalisation hπ hp x r
    obtain ⟨b, hb⟩ := hfac z h hru
    obtain ⟨W, hW⟩ := hQ x₁
      ((hV x₁ a).2 (((range_comap_subset_basicOpen_iff _ r).2 ha.isUnit).trans hrV))
    -- a function `s` at `x₁` that keeps the points in `Q`, as a fraction
    obtain ⟨_, ⟨s, rfl⟩, hs, hsW⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        ((hW z b).1 hzQ ⟨t, rfl⟩) W.isOpen
    obtain ⟨c, n, hc⟩ := exists_mul_pointMap_pow_eq ha s
    have hval : ∀ {y₁ : X _⦋0⦌} {e₁ : Edge x y₁} {b₁ : Edge x₁ y₁},
        pointMap π p a ≫ pointMap π p b₁ = pointMap π p e₁ →
        (pointMap π p b₁).hom s * (pointMap π p e₁).hom r ^ n = (pointMap π p e₁).hom c := by
      intro y₁ e₁ b₁ h₁
      rw [← h₁]
      exact ((map_mul _ _ _).trans (congrArg _ (map_pow _ _ _))).symm.trans
        (congrArg (pointMap π p b₁).hom hc)
    refine Opens.mem_iSup.2 ⟨r * c, Opens.mem_iSup.2 ⟨fun y₁ e₁ hu => ?_, (hunit _).1 ?_⟩⟩
    · rw [map_mul, IsUnit.mul_iff] at hu
      obtain ⟨b₁, hb₁⟩ := hfac y₁ e₁ hu.1
      have := hu.2
      rw [← hval hb₁, IsUnit.mul_iff] at this
      exact (hW y₁ b₁).2 (((range_comap_subset_basicOpen_iff _ s).2 this.1).trans hsW)
    · let := hz.toField
      have hsu : IsUnit ((pointMap π p b).hom s) := IsUnit.mk0 _ fun h₀ => hs (by
        change (pointMap π p b).hom s ∈ t.asIdeal
        exact h₀ ▸ t.asIdeal.zero_mem)
      change IsUnit ((pointMap π p h).hom (r * c))
      rw [map_mul, ← hval hb]
      exact hru.mul (hsu.mul (hru.pow n))
  · have hz : ∀ q, ∃ (z : X _⦋0⦌) (d : Edge y z) (h : Edge x z) (t : _), z ∈ Q ∧
        PrimeSpectrum.comap (pointMap π p d).hom.toRingHom t = q ∧
        PrimeSpectrum.comap (pointMap π p h).hom.toRingHom t =
          PrimeSpectrum.comap (pointMap π p e).hom.toRingHom q := by
      intro q
      obtain ⟨z, d, h, t, hz, hd, hq⟩ := key y e q
      obtain ⟨g, hg⟩ := Opens.mem_iSup.1 (hy ⟨q, rfl⟩)
      obtain ⟨hgG, hg⟩ := Opens.mem_iSup.1 hg
      exact ⟨z, d, h, t, hgG z h ((isUnit_iff_notMem_of_isField hz _ hq g).2 hg), hd, hq ⟨t, rfl⟩⟩
    obtain ⟨W, hW⟩ := hQ y ((hV y e).2 (by
      rintro _ ⟨q, rfl⟩
      obtain ⟨z, d, h, t, hzQ, -, hq⟩ := hz q
      exact hq ▸ (hV z h).1 (hQP hzQ) ⟨t, rfl⟩))
    refine (hW y (Edge.id y)).2 ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨z, d, -, t, hzQ, hd, -⟩ := hz q
    rw [hid, ← hd]
    exact (hW z d).1 hzQ ⟨t, rfl⟩

namespace Prestack

variable [Algebra ℚ k] {Y : Prestack k} {P : Set (Y.points _⦋0⦌)}

/-- **Affine opens of open subprestacks are affine opens.** -/
theorem IsAffineOpenPoint.of_subprestack
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    {x : (subprestack Y fun _ _ e => hP.mem_of_edge e).points _⦋0⦌}
    (hx : IsAffineOpenPoint (subprestack Y fun _ _ e => hP.mem_of_edge e) x) :
    IsAffineOpenPoint Y x.1 := by
  obtain ⟨R, hR, hxR, hinit⟩ := hx
  let Q : Set (Y.points _⦋0⦌) := (InfinityCat.fullSubcomplex Y.points P).ι.app _ '' R
  have hQP : Q ⊆ P := by
    rintro _ ⟨y, -, rfl⟩
    exact (vertex_mem_fullSubcomplex_iff _).1 y.2
  have hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q := by
    have := animatedAlgebras.quasicategory k
    refine .of_subset (hasLocalisations_piZero
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)) Y.property (fun y q => ?_) hP hQP
      fun y hy => ?_
    · obtain ⟨z, d, hz, hd⟩ :=
        SatakeTheory.RankOne.DerivedGeometry.exists_field_point Y.property y q
      exact ⟨z.pt, d, (CommAlgCat.algEquivOfIso z.ringIso).toMulEquiv.isField hz,
        Set.range_subset_iff.2 hd⟩
    · obtain ⟨W, hW⟩ := hR ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
      refine ⟨W, fun z e => ?_⟩
      have hz := (vertex_mem_fullSubcomplex_iff _).2 (hP.mem_of_edge e hy)
      let z' : (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌ := ⟨z, hz⟩
      obtain ⟨e', rfl⟩ := exists_edge_fullSubcomplex
        (x := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩) (y := z') e
      exact ⟨fun ⟨w, hw, h⟩ => (hW z' e').1 ((Subtype.ext h : w = z') ▸ hw),
        fun h => ⟨z', (hW z' e').2 h, rfl⟩⟩
  let t₀ : (InfinityCat.fullSubcomplex Y.points Q : SSet.{u + 1}) ⟶
      InfinityCat.fullSubcomplex Y.points P :=
    SSet.Subcomplex.lift (InfinityCat.fullSubcomplex Y.points Q).ι
      (range_le_fullSubcomplex _ fun y => hQP ((vertex_mem_fullSubcomplex_iff _).1 y.2))
  let t : (InfinityCat.fullSubcomplex Y.points Q : SSet.{u + 1}) ⟶
      InfinityCat.fullSubcomplex (subprestack Y fun _ _ e => hP.mem_of_edge e).points R :=
    SSet.Subcomplex.lift t₀ (range_le_fullSubcomplex _ fun y => by
      obtain ⟨w, hw, h⟩ := (vertex_mem_fullSubcomplex_iff _).1 y.2
      exact (Subtype.ext h : w = t₀.app _ y) ▸ hw)
  have : Mono t₀ := mono_of_mono_fac (SSet.Subcomplex.lift_ι _ _)
  have : Mono t := mono_of_mono_fac (SSet.Subcomplex.lift_ι _ _)
  exact ⟨Q, hQ, (vertex_mem_fullSubcomplex_iff _).2
    ⟨x, (vertex_mem_fullSubcomplex_iff _).1 hxR, rfl⟩,
    isStronglyInitial_of_mono t (fun n z _ => ⟨⟨z.1.1, fun i => ⟨_, z.2 i, rfl⟩⟩, rfl⟩) hinit⟩

end Prestack

end DerivedGeometry

end
