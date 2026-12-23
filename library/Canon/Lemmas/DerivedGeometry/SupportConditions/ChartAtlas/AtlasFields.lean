import Canon.Lemmas.DerivedGeometry.ArtinStack.Smooth
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci

/-!
# Atlases seen from field-valued points

A family of points is jointly surjective as soon as every field-valued point has an edge to a
field-valued point under a member.  An atlas of a smooth stack by one affine gives one by a point
over a discrete algebra, under which all field-valued points come after extending the field.

## Main results

* `DerivedGeometry.exists_field_point`: the field-valued point of a prime.
* `DerivedGeometry.isJointlySurjective_of_fields`: joint surjectivity on fields.
* `DerivedGeometry.Prestack.exists_discretePoint_atlas`: the discrete point of an atlas.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map to a field with given kernel, up to an isomorphism, pulls every prime back to it. -/
private theorem comap_eq_of_ker {A B K : CommAlgCat.{u} k} (hK : IsField K) {m : A ⟶ B}
    (κ : B ≅ K) {φ : A ⟶ K} (h : m ≫ κ.hom = φ) {p : PrimeSpectrum A}
    (hp : RingHom.ker φ.hom = p.asIdeal) (Q : PrimeSpectrum B) :
    PrimeSpectrum.comap m.hom.toRingHom Q = p := by
  subst h
  let := hK.toField
  refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
  rw [← hp]
  have hinj : Function.Injective κ.hom.hom := (ConcreteCategory.bijective_of_isIso κ.hom).1
  refine ⟨fun ha ↦ RingHom.mem_ker.2 (by_contra fun hne ↦ ?_), fun ha ↦ ?_⟩
  · exact Q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
      ((isUnit_hom_iff κ _).1 (isUnit_iff_ne_zero.2 hne)))
  · have h0 : m.hom a = 0 := hinj ((RingHom.mem_ker.1 ha).trans (map_zero _).symm)
    exact (show m.hom a ∈ Q.asIdeal from h0.symm ▸ Q.asIdeal.zero_mem)

/-- The spectrum of an algebra isomorphic to a field has a point. -/
private theorem nonempty_primeSpectrum {B K : CommAlgCat.{u} k} (hK : IsField K) (κ : B ≅ K) :
    Nonempty (PrimeSpectrum B) :=
  let := hK.toField
  ⟨PrimeSpectrum.comap κ.hom.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩⟩

/-- Every prime is the kernel of a map to a field. -/
theorem exists_map_field {A : CommAlgCat.{u} k} (r : PrimeSpectrum A) :
    ∃ (K : CommAlgCat.{u} k) (φ : A ⟶ K), IsField K ∧ RingHom.ker φ.hom = r.asIdeal :=
  ⟨CommAlgCat.of k r.asIdeal.ResidueField,
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A r.asIdeal.ResidueField),
    Field.toIsField r.asIdeal.ResidueField,
    Ideal.ext fun _ ↦ Ideal.algebraMap_residueField_eq_zero⟩

/-- Pullback of primes along a composite. -/
private theorem comap_comp_eq {A B C : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (e : f ≫ g = h) (Q : PrimeSpectrum C) : PrimeSpectrum.comap h.hom.toRingHom Q =
      PrimeSpectrum.comap f.hom.toRingHom (PrimeSpectrum.comap g.hom.toRingHom Q) := by
  subst e
  rfl

variable {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- **The field-valued point of a prime.** -/
theorem exists_field_point (hp : leftFibrations p) (y : P _⦋0⦌)
    (r : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) p y)) :
    ∃ (z : DiscretePoint p) (e : Edge y z.pt), IsField z.R ∧
      ∀ Q, PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) p e).hom.toRingHom Q = r := by
  obtain ⟨K, φ, hK, hφ⟩ := exists_map_field r
  obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint hp y φ
  exact ⟨⟨z, _, hz⟩, e, hK, fun Q ↦
    comap_eq_of_ker hK (DiscretePoint.ringIso ⟨z, _, hz⟩) he hφ Q⟩

/-- **Joint surjectivity on fields.**  A family is jointly surjective when each field-valued point
has an edge to a field-valued point under one of its members. -/
theorem isJointlySurjective_of_fields (hp : leftFibrations p) {ι : Type (u + 1)} {a : ι → P _⦋0⦌}
    (h : ∀ z : DiscretePoint p, IsField z.R → ∃ z' : DiscretePoint p, IsField z'.R ∧
      Nonempty (Edge z.pt z'.pt) ∧ ∃ i, Nonempty (Edge (a i) z'.pt)) :
    IsJointlySurjective (animatedAlgebras.piZero k) p a := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  intro y r
  obtain ⟨z, e, hz, hr⟩ := exists_field_point hp y r
  obtain ⟨z', hz', ⟨e'⟩, i, ⟨d⟩⟩ := h z hz
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj P) e.toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj P) e'.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e e' c).2 hc.symm
  obtain ⟨Q⟩ := nonempty_primeSpectrum hz' z'.ringIso
  refine ⟨i, z'.pt, c, d, Q, ?_⟩
  have key : pointMap (animatedAlgebras.piZero k) p e ≫ pointMap _ p e' = pointMap _ p c :=
    nerve.homEquiv_comp (t.map (p ≫ animatedAlgebras.piZero k))
  exact (comap_comp_eq key Q).trans (hr _)

namespace Prestack

variable {Z : Prestack k}

/-- A point over a smooth point of a smooth stack is equivalent to one over a discrete algebra. -/
theorem exists_discretePoint_of_isSmoothPoint (hZ : IsSmoothStack Z) (hp : leftFibrations p)
    (φ : P ⟶ Z.points) (hφ : φ ≫ Z.proj = p) (y : P _⦋0⦌) (hy : IsSmoothPoint Z (φ.app _ y)) :
    ∃ (z : DiscretePoint p) (e : Edge y z.pt), InfinityCat.IsInvertibleEdge e := by
  subst hφ
  obtain ⟨e, he⟩ := hZ.isSmoothOverBase hy
  exact exists_discretePoint_of_isTruncated hp y
    (isTruncated_of_isFlat e he.1 (isTruncated_discreteVertex (CommAlgCat.of k k)))

/-- **The point of an atlas.**  A one-member smooth atlas of a smooth stack gives a smooth point
over a discrete algebra, under which every field-valued point comes after extending the field. -/
theorem exists_discretePoint_atlas (hZ : IsSmoothStack Z) {u : PUnit.{u + 2} → Z.points _⦋0⦌}
    (hu : IsSmoothAtlas Z u) :
    ∃ z₀ : DiscretePoint Z.proj, IsSmoothPoint Z z₀.pt ∧
      ∀ y : DiscretePoint Z.proj, IsField y.R → ∃ y' : DiscretePoint Z.proj, IsField y'.R ∧
        Nonempty (Edge y.pt y'.pt) ∧ Nonempty (Edge z₀.pt y'.pt) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.points := quasicategory_of_leftFibrations Z.2
  obtain ⟨z₀, j, hj⟩ := exists_discretePoint_of_isSmoothPoint hZ Z.2 (𝟙 _) (Category.id_comp _)
    (u PUnit.unit) (hu.1 PUnit.unit)
  obtain ⟨j', -, -⟩ := exists_inverse_edge hj
  refine ⟨z₀, IsSmoothPoint.of_isInvertibleEdge (hu.1 PUnit.unit) j hj,
    fun y hy ↦ ?_⟩
  obtain ⟨r⟩ := nonempty_primeSpectrum hy y.ringIso
  obtain ⟨i, z, e, d, r', -⟩ := hu.2 y.pt r
  obtain ⟨y', e', hy', -⟩ := exists_field_point Z.2 z r'
  obtain ⟨a, -⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Z.points) e.toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Z.points) e'.toTruncated)
  obtain ⟨b, -⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Z.points) j'.toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Z.points) d.toTruncated ≫
        Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Z.points) e'.toTruncated)
  exact ⟨y', hy', ⟨a⟩, ⟨b⟩⟩

end Prestack

end DerivedGeometry
