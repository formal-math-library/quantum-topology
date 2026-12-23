import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.InitialEdges
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat

/-!
# A point that passes through a smooth affine only over a larger field

Among the algebras over the line take those in which the coordinate is zero or `-1` is a square.
The line with a square root of `-1` is smooth over this locus and passes through the origin, but no
smooth affine of the locus has a rational point.

## Main definitions and results

* `DerivedGeometry.Prestack.isSmoothPoint_algebraLocus`: a smooth algebra is smooth over each locus
  that contains it.
* `DerivedGeometry.Prestack.isEmpty_hom_of_isSmoothPoint`: no smooth affine passes through points
  of a closed subset alone.
* `DerivedGeometry.Prestack.rootLocus`: the example, with `isEmpty_ringHom_rootLocus`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat nonZeroDivisors

noncomputable section

namespace DerivedGeometry.Prestack

section General

variable {k : Type u} [CommRing k] {P : CommAlgCat.{u} k → Prop}
  {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S}

/-- **A smooth algebra is smooth over every locus of algebras that contains it.** -/
theorem isSmoothPoint_algebraLocus [Algebra ℚ k] {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    {c : (algebraLocus P hP).points _⦋0⦌} (hc : c.1 = discreteVertex S) :
    IsSmoothPoint (algebraLocus P hP) c := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (algebraLocus P hP).points :=
    quasicategory_of_leftFibrations (algebraLocus P hP).2
  let B : Prestack k := ⟨Over.mk (𝟙 (animatedAlgebras k)), leftHornInclusions.rlp.id_mem _⟩
  have : Quasicategory B.points := inferInstanceAs (Quasicategory (animatedAlgebras k))
  have h₀ : IsSmoothPoint B (animatedAlgebras.ofAlgebra (k := k) k) :=
    isSmoothPoint_of_isHomInitial _ animatedAlgebras.isStronglyInitial_ofAlgebra.isHomInitial
  have hS : IsSmoothPoint B c.1 := by
    rw [hc]
    exact h₀.of_isSmooth_edge (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
      (discreteEdge (CommAlgCat.ofHom (Algebra.ofId k S)))
      (isSmooth_discreteEdge (RingHom.smooth_algebraMap.2 inferInstance))
  have hmem (d) (x : (altSlice (SSet.const c.1 : Δ[0] ⟶ B.points)).obj d) :
      (altSlice.forget (SSet.const c.1 : Δ[0] ⟶ B.points)).app d x ∈
        (InfinityCat.fullSubcomplex (animatedAlgebras k) (algebraLocusSet P)).obj d := fun v => by
    rw [← NatTrans.naturality_apply]
    obtain ⟨e⟩ := (HomInitial.isStronglyInitial_identity c.1).nonempty_edge
      ((altSlice (SSet.const c.1 : Δ[0] ⟶ B.points)).map v.op x)
    obtain ⟨g⟩ := nonempty_hom_piZero (e.map (altSlice.forget _))
    exact hP g ((congrArg (fun A => P (piZeroObj A)) (SSet.yonedaEquiv_const c.1)).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 c.2))
  let p : altSlice (SSet.const c.1 : Δ[0] ⟶ B.points) ⟶ (algebraLocus P hP).points :=
    SSet.Subcomplex.lift (altSlice.forget _) (by rintro d _ ⟨x, rfl⟩; exact hmem d x)
  have : Mono (algebraLocus P hP).proj := inferInstanceAs (Mono (Subfunctor.ι _))
  have h := isSmoothPoint_of_isPullback (Z := algebraLocus P hP) (algebraLocus P hP).proj
    (Category.comp_id _) hS (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (snd := p) ⟨rfl⟩)
    (HomInitial.isStronglyInitial_identity c.1)
  have e : p.app _ (sliceIdentity c.1) = c := Subtype.ext (SSet.yonedaEquiv_const c.1)
  exact e ▸ h

variable {a : k} {R S : CommAlgCat.{u} k}

/-- A flat algebra in which a non-zero-divisor is zero is zero. -/
private theorem subsingleton_of_flat {φ : R ⟶ S} (hφ : φ.hom.toRingHom.Flat)
    (ha : algebraMap k R a ∈ R⁰) (h : algebraMap k S a = 0) : Subsingleton S := by
  algebraize [φ.hom.toRingHom]
  refine subsingleton_of_zero_eq_one (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) ha ?_)
  show φ.hom _ * _ = φ.hom _ * _
  rw [φ.hom.commutes, h, zero_mul, zero_mul]

private theorem mem_nonZeroDivisors_of_iso [Module.Flat k S] (i : R ≅ S) (h : a ∈ k⁰) :
    algebraMap k R a ∈ R⁰ := by
  let ε := CommAlgCat.algEquivOfIso i
  refine mem_nonZeroDivisors_of_injective (f := ε) ε.injective
    (mem_nonZeroDivisors_iff_right.2 fun x hx =>
      Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) h ?_)
  show a • x = a • 0
  rw [smul_zero, Algebra.smul_def, mul_comm, ← ε.commutes]
  exact hx

private theorem subsingleton_of_hom (f : R ⟶ S) [Subsingleton R] : Subsingleton S :=
  f.hom.toRingHom.codomain_trivial

private theorem algebraMap_eq_zero_of_hom (f : R ⟶ S) (h : algebraMap k R a = 0) :
    algebraMap k S a = 0 :=
  (f.hom.commutes a).symm.trans ((congrArg f.hom h).trans (map_zero f.hom))

/-- **No smooth affine of the locus passes through a point with values in `K`** if `a` is zero in
the algebras of the locus that map to `K`, but no zero divisor in the ground ring, over which an
algebra `S` of the locus is flat. -/
theorem isEmpty_hom_of_isSmoothPoint [Module.Flat k S] {K F : CommAlgCat.{u} k} (hS : P S)
    (ha : a ∈ k⁰) (hK : ∀ R, P R → (R ⟶ K) → algebraMap k R a = 0)
    (g : K ⟶ F) (h : S ⟶ F) [Nontrivial F] {y : (algebraLocus P hP).points _⦋0⦌}
    (hy : IsSmoothPoint (algebraLocus P hP) y) :
    IsEmpty (pointRing (animatedAlgebras.piZero k) (algebraLocus P hP).proj y ⟶ K) := ⟨fun f => by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (algebraLocus P hP).points :=
    quasicategory_of_leftFibrations (algebraLocus P hP).2
  let W : DiscretePoint (algebraLocus P hP).proj := ⟨⟨discreteVertex S,
    (vertex_mem_fullSubcomplex_iff _).2 (hP (discreteRingIso S).inv hS)⟩, S, rfl⟩
  obtain ⟨p, hp, e₀, he₀⟩ := exists_edge_discretePoint (p := (algebraLocus P hP).proj)
    (algebraLocus P hP).2 W.pt (W.ringIso.hom ≫ h)
  obtain ⟨p', hp', e₁, he₁⟩ := exists_edge_discretePoint (p := (algebraLocus P hP).proj)
    (algebraLocus P hP).2 y (f ≫ g)
  obtain rfl : p = p' := Subtype.ext (hp.trans hp'.symm)
  obtain ⟨z, d, d', t, hd, -⟩ := exists_initial_edges (algebraLocus P hP).proj _ hy e₀ e₁
  have hflat :
      (pointMap (animatedAlgebras.piZero k) (algebraLocus P hP).proj d).hom.toRingHom.Flat :=
    nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
      (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Flat)
      (d.map ((algebraLocus P hP).proj ≫ animatedAlgebras.piZero k)) hd.1.1
  have hz := subsingleton_of_flat hflat (mem_nonZeroDivisors_of_iso W.ringIso ha)
    (algebraMap_eq_zero_of_hom (pointMap (animatedAlgebras.piZero k) (algebraLocus P hP).proj d')
      (hK _ ((vertex_mem_fullSubcomplex_iff _).1 y.2) f))
  exact not_subsingleton F (subsingleton_of_hom (pointMap (animatedAlgebras.piZero k)
    (algebraLocus P hP).proj t ≫ (DiscretePoint.ringIso ⟨p, F, hp⟩).hom))⟩

end General

section Root

open Polynomial

/-- The algebra `k[i]` over an algebra `k` over `ℚ`. -/
def gaussianPair (k : Type u) [CommRing k] [Algebra ℚ k] : StandardEtalePair k where
  f := X ^ 2 + 1
  monic_f := by monicity!
  g := 1
  cond := ⟨-C (algebraMap ℚ k (1 / 2)) * X, 1, 0, by
    have h : C (algebraMap ℚ k (1 / 2)) * C (2 : k) = 1 := by
      rw [← map_ofNat (algebraMap ℚ k) 2, ← C_mul, ← map_mul]
      norm_num
    rw [derivative_add, derivative_one, derivative_X_pow, Nat.cast_ofNat]
    linear_combination (-X ^ 2) * h⟩

/-- It maps to each algebra with a square root of `-1`. -/
def gaussianLift {k : Type u} [CommRing k] [Algebra ℚ k] {R : Type u} [CommRing R] [Algebra k R]
    (i : R) (hi : i * i = -1) : (gaussianPair k).Ring →ₐ[k] R :=
  (gaussianPair k).lift i ⟨by simp [gaussianPair, pow_two, hi], by simp [gaussianPair]⟩

/-- The algebras over the line in which the coordinate is zero or `-1` is a square. -/
def rootLocus : Prestack ℚ[X] :=
  algebraLocus (fun R => algebraMap ℚ[X] R X = 0 ∨ IsSquare (-1 : R)) fun _ _ g =>
    Or.imp (algebraMap_eq_zero_of_hom g) fun h => by simpa using h.map g.hom

/-- It contains the line with a square root of `-1`. -/
theorem isSquare_gaussian : IsSquare (-1 : (gaussianPair ℚ[X]).Ring) :=
  ⟨(gaussianPair ℚ[X]).X, by
    have h : aeval (gaussianPair ℚ[X]).X (X ^ 2 + 1 : ℚ[X][X]) = 0 :=
      StandardEtalePair.hasMap_X.1
    rw [map_add, map_pow, aeval_X, map_one] at h
    linear_combination -h⟩

/-- **No smooth affine of the locus has a rational point.** -/
theorem isEmpty_ringHom_rootLocus {y : rootLocus.points _⦋0⦌} (hy : IsSmoothPoint rootLocus y) :
    IsEmpty (pointRing (animatedAlgebras.piZero ℚ[X]) rootLocus.proj y →+* ℚ) := ⟨fun f => by
  let _ : Algebra ℚ[X] ℚ := (f.comp (algebraMap ℚ[X] _)).toAlgebra
  let _ : Algebra ℚ[X] ℂ := ((algebraMap ℚ ℂ).comp (algebraMap ℚ[X] ℚ)).toAlgebra
  refine (isEmpty_hom_of_isSmoothPoint (S := .of ℚ[X] (gaussianPair ℚ[X]).Ring)
    (K := .of ℚ[X] ℚ) (F := .of ℚ[X] ℂ) (a := X) (Or.inr isSquare_gaussian)
    (mem_nonZeroDivisors_of_ne_zero X_ne_zero)
    (fun R hR φ => hR.resolve_right fun h => ?_)
    (CommAlgCat.ofHom { algebraMap ℚ ℂ with commutes' := fun _ => rfl })
    (CommAlgCat.ofHom (gaussianLift Complex.I Complex.I_mul_I)) hy).false
      (CommAlgCat.ofHom { f with commutes' := fun _ => rfl })
  obtain ⟨r, hr⟩ := h.map φ.hom
  have : (-1 : ℚ) = r * r := by simpa using hr
  linarith [mul_self_nonneg r]⟩

/-- No dg algebra of a smooth affine of the locus has one. -/
theorem isEmpty_zeroHomology_ringHom_rootLocus (y : (smoothPoints rootLocus : SSet.{1}) _⦋0⦌) :
    IsEmpty ((algebraOf ((dgPoints.algebra rootLocus).app _ y.1)).1.zeroHomology →+* ℚ) :=
  ⟨fun f => (isEmpty_ringHom_rootLocus (isSmoothPoint_of_mem_smoothPoints y)).false
    (f.comp (dgPoints.pointRingEquiv y.1).symm.toRingEquiv.toRingHom)⟩

end Root

end DerivedGeometry.Prestack

end
