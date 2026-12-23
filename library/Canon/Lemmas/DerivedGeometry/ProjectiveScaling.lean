import Canon.DerivedGeometry.QuotientPrestack
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroupPoints
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The action whose quotient is projective space

The multiplicative group scales the complement of the origin in affine space, and the quotient is
projective space.  The complement is a quasi-affine scheme (`scheme`), whose points over an algebra
are the families of elements that generate the unit ideal (`pointsIso`).
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial
open SatakeTheory.DerivedFoundations

noncomputable section

namespace DerivedGeometry.ProjectiveScaling

/-- The families of `n` elements that generate the unit ideal. -/
def Vectors (n : ℕ) (R : Type u) [CommRing R] : Type u :=
  {v : Fin n → R // Ideal.span (Set.range v) = ⊤}

/-- Maps of rings keep these families. -/
def Vectors.map {n : ℕ} {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Vectors n R) : Vectors n S :=
  ⟨fun i => f (v.1 i), by
    have h := congrArg (Ideal.map f) v.2
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
    exact h⟩

/-- The units scale these families. -/
def Vectors.scale (n : ℕ) (R : Type u) [CommRing R] : Rˣ →* Function.End (Vectors n R) where
  toFun u v := ⟨fun i => u * v.1 i, top_le_iff.1 (v.2.ge.trans (Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    have h := Ideal.mul_mem_left (Ideal.span (Set.range fun i => u * v.1 i)) (u⁻¹ : Rˣ)
      (Ideal.subset_span ⟨i, rfl⟩)
    rwa [Units.inv_mul_cancel_left] at h)))⟩
  map_one' := funext fun v => Subtype.ext (funext fun i => one_mul (v.1 i))
  map_mul' u w := funext fun v => Subtype.ext (funext fun i => mul_assoc (u : R) w (v.1 i))

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The families of `n` elements that generate the unit ideal, scaled by the units: the action of
the multiplicative group on the complement of the origin in affine space. -/
def scaling : ActedFunctor (affineGroupFunctor k (AddMonoidAlgebra k ℤ)) where
  space :=
    { obj R := Vectors n R
      map f := ↾(Vectors.map f.hom.toRingHom) }
  act R := (Vectors.scale n R).comp unitOfPoint
  natural f g v := Subtype.ext (funext fun i => map_mul f.hom _ _)

/-- The part of affine space where one of the coordinates is invertible. -/
def awayFromOrigin : (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens :=
  ⨆ i, PrimeSpectrum.basicOpen (X i)

/-- The complement of the origin in affine space, as a scheme over `k`. -/
def scheme : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((awayFromOrigin k n).ι ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))

/-- The complement of the origin lies in affine space. -/
def inclusion : (scheme k n).left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) k)) :=
  (awayFromOrigin k n).ι

instance : IsOpenImmersion (inclusion k n) :=
  inferInstanceAs (IsOpenImmersion (awayFromOrigin k n).ι)

instance : (scheme k n).left.IsQuasiAffine := by
  have h := isCompact_iUnion fun i : Fin n =>
    PrimeSpectrum.isCompact_basicOpen (X i : MvPolynomial (Fin n) k)
  rw [← TopologicalSpace.Opens.coe_iSup] at h
  have : CompactSpace (scheme k n).left := isCompact_iff_compactSpace.1 h
  exact Scheme.IsQuasiAffine.of_isImmersion (inclusion k n)

variable {k n}

/-- A map of an affine scheme to affine space misses the origin if the coordinates generate the
unit ideal. -/
theorem range_subset_iff {R : CommRingCat.{u}}
    (φ : CommRingCat.of (MvPolynomial (Fin n) k) ⟶ R) :
    Set.range (Spec.map φ) ⊆ awayFromOrigin k n ↔
      Ideal.span (Set.range fun i => φ.hom (X i)) = ⊤ := by
  have hq : ∀ q : Spec R, Spec.map φ q ∈ awayFromOrigin k n ↔ ∃ i, φ.hom (X i) ∉ q.asIdeal :=
    fun q => TopologicalSpace.Opens.mem_iSup
  refine ⟨fun h => by_contra fun hne => ?_, fun h => ?_⟩
  · obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨i, hi⟩ := (hq ⟨m, hm.isPrime⟩).1 (h ⟨_, rfl⟩)
    exact hi (hle (Ideal.subset_span ⟨i, rfl⟩))
  · rintro _ ⟨q, rfl⟩
    refine (hq q).2 (by_contra fun hn => q.2.ne_top (top_le_iff.1 (h ▸ Ideal.span_le.2 ?_)))
    push Not at hn
    rintro _ ⟨i, rfl⟩
    exact hn i

variable {R : CommAlgCat.{u} k}

/-- The map of rings of a point of the scheme. -/
def ringMap (x : (algSpec (CommRingCat.of k)).obj (op R) ⟶ scheme k n) :
    CommRingCat.of (MvPolynomial (Fin n) k) ⟶ CommRingCat.of R :=
  Spec.preimage (x.left ≫ inclusion k n)

theorem map_ringMap (x : (algSpec (CommRingCat.of k)).obj (op R) ⟶ scheme k n) :
    Spec.map (ringMap x) = x.left ≫ inclusion k n :=
  Spec.map_preimage _

theorem ringMap_map {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : (algSpec (CommRingCat.of k)).obj (op R) ⟶ scheme k n) :
    ringMap ((algSpec (CommRingCat.of k)).map f.op ≫ x) =
      ringMap x ≫ CommRingCat.ofHom f.hom.toRingHom :=
  Spec.map_injective (by
    rw [map_ringMap, Spec.map_comp, map_ringMap, Over.comp_left, Category.assoc]
    rfl)

theorem ringMap_algebraMap (x : (algSpec (CommRingCat.of k)).obj (op R) ⟶ scheme k n) :
    CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)) ≫ ringMap x =
      CommRingCat.ofHom (algebraMap k R) :=
  Spec.map_injective (by
    rw [Spec.map_comp, map_ringMap]
    exact (Category.assoc _ _ _).trans (Over.w x))

/-- The coordinates of a point. -/
def coordinates (x : (algSpec (CommRingCat.of k)).obj (op R) ⟶ scheme k n) : Vectors n R :=
  ⟨fun i => (ringMap x).hom (X i), by
    refine (range_subset_iff _).1 ?_
    rw [map_ringMap]
    rintro _ ⟨q, rfl⟩
    exact (x.left q).2⟩

theorem bijective_coordinates (R : CommAlgCat.{u} k) :
    Function.Bijective (coordinates (n := n) (R := R)) := by
  refine ⟨fun x y h => ?_, fun v => ?_⟩
  · have h' : ringMap x = ringMap y :=
      CommRingCat.hom_ext (MvPolynomial.ringHom_ext
        (fun a => congrArg (fun φ => φ.hom a)
          ((ringMap_algebraMap x).trans (ringMap_algebraMap y).symm))
        fun i => congrFun (congrArg Subtype.val h) i)
    refine Over.OverMorphism.ext ((cancel_mono (inclusion k n)).1 ?_)
    rw [← map_ringMap, ← map_ringMap, h']
  · let φ : CommRingCat.of (MvPolynomial (Fin n) k) ⟶ CommRingCat.of R :=
      CommRingCat.ofHom (aeval v.1).toRingHom
    have hX : ∀ i, φ.hom (X i) = v.1 i := fun i => aeval_X _ i
    have hφ : Set.range (Spec.map φ) ⊆ Set.range (inclusion k n) := by
      refine ((range_subset_iff φ).2 ?_).trans (awayFromOrigin k n).range_ι.ge
      simp_rw [hX]
      exact v.2
    have hl : IsOpenImmersion.lift (inclusion k n) _ hφ ≫ inclusion k n = Spec.map φ :=
      IsOpenImmersion.lift_fac _ _ _
    let x : (algSpec (CommRingCat.of k)).obj (op R) ⟶ scheme k n :=
      Over.homMk (IsOpenImmersion.lift (inclusion k n) _ hφ) (by
        change IsOpenImmersion.lift (inclusion k n) _ hφ ≫ inclusion k n ≫ Spec.map _ = _
        rw [reassoc_of% hl, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (aeval v.1).comp_algebraMap))
    have hx : ringMap x = φ := Spec.map_injective ((map_ringMap x).trans hl)
    refine ⟨x, Subtype.ext (funext fun i => ?_)⟩
    rw [← hX i, ← hx]
    rfl

variable (k n) in
/-- The points of the complement of the origin are the families that generate the unit ideal. -/
def pointsIso : (Scheme.schemePoints (CommRingCat.of k)).obj (scheme k n) ≅ (scaling k n).space :=
  NatIso.ofComponents (fun R => (Equiv.ofBijective _ (bijective_coordinates R)).toIso) fun f => by
    ext x
    exact Subtype.ext (funext fun i => congrArg (fun φ => φ.hom (X i)) (ringMap_map f x))

end DerivedGeometry.ProjectiveScaling
