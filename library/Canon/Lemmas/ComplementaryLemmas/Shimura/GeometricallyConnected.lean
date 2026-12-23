/-
A connected algebra over a field with a rational point stays connected over algebraic extensions.
-/
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Connectedness after an algebraic extension of the base field

A connected scheme over a field `K` with a rational point is geometrically connected. This file
proves the affine case, for an algebraic extension `L / K`.

* `ComplementaryLemmas.GeometricallyConnected.connectedSpace_tensorProduct`: if `Spec B` is connected and
  `B` has a `K`-point, then `Spec (L ⊗[K] B)` is connected.
-/

open TensorProduct PrimeSpectrum

namespace ComplementaryLemmas.GeometricallyConnected

variable {K B L : Type*} [Field K] [CommRing B] [Algebra K B] [Field L] [Algebra K L]

/-- The `L`-point of `B ⊗[K] L` over a `K`-point of `B`. -/
noncomputable def basePoint (L : Type*) [Field L] [Algebra K L] (e : B →ₐ[K] K) :
    B ⊗[K] L →ₐ[K] L :=
  Algebra.TensorProduct.lift ((Algebra.ofId K L).comp e) (AlgHom.id K L) fun _ _ => .all _ _

/-- The only prime of `B ⊗[K] L` over the kernel of a `K`-point `e` is the kernel of the `L`-point
over `e`. -/
theorem eq_ker_basePoint (e : B →ₐ[K] K) (q : PrimeSpectrum (B ⊗[K] L))
    (hq : (comap (algebraMap B (B ⊗[K] L)) q).asIdeal = RingHom.ker e) :
    q.asIdeal = RingHom.ker (basePoint L e) := by
  have h : ∀ y : B ⊗[K] L, y - (1 : B) ⊗ₜ[K] basePoint L e y ∈ q.asIdeal := fun y => by
    induction y with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, tmul_add, add_sub_add_comm]
      exact add_mem hy hz
    | tmul y l =>
      have h0 : y - algebraMap K B (e y) ∈
          (comap (algebraMap B (B ⊗[K] L)) q).asIdeal := by
        rw [hq, RingHom.mem_ker, map_sub, AlgHom.commutes]
        exact sub_self _
      have h1 := q.asIdeal.mul_mem_right ((1 : B) ⊗ₜ[K] l)
        (show algebraMap B (B ⊗[K] L) _ ∈ q.asIdeal from h0)
      have h2 : basePoint L e (y ⊗ₜ[K] l) = e y • l := by
        simp [basePoint, Algebra.smul_def, Algebra.ofId_apply]
      rw [h2, tmul_smul, smul_tmul', Algebra.smul_def]
      convert! h1 using 1
      simp [Algebra.TensorProduct.algebraMap_apply, sub_tmul, sub_mul]
  have hmax : (RingHom.ker (basePoint L e)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun l => ⟨1 ⊗ₜ l, by simp [basePoint]⟩
  exact (hmax.eq_of_le q.isPrime.ne_top fun x hx => by
    simpa [RingHom.mem_ker.1 hx] using h x).symm

/-- If `Spec B` is connected and `B` has a `K`-point, then `Spec (B ⊗[K] L)` is connected, for every
algebraic extension `L / K`: an open and closed part maps onto `Spec B`, so it contains the only
point over the rational point. -/
theorem connectedSpace_tensorProduct_right [Algebra.IsAlgebraic K L]
    [ConnectedSpace (PrimeSpectrum B)] (e : B →ₐ[K] K) :
    ConnectedSpace (PrimeSpectrum (B ⊗[K] L)) := by
  have : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hclosed : IsClosedMap (comap (algebraMap B (B ⊗[K] L))) :=
    isClosedMap_comap_of_isIntegral _ (algebraMap_isIntegral_iff.2 inferInstance)
  let b : PrimeSpectrum B := ⟨RingHom.ker e, RingHom.ker_isPrime _⟩
  let c : PrimeSpectrum (B ⊗[K] L) := ⟨RingHom.ker (basePoint L e), RingHom.ker_isPrime _⟩
  have hmem : ∀ s : Set (PrimeSpectrum (B ⊗[K] L)), IsClopen s → s.Nonempty → c ∈ s := by
    intro s hs hne
    have himage : comap (algebraMap B (B ⊗[K] L)) '' s = Set.univ :=
      IsClopen.eq_univ ⟨hclosed s hs.1, isOpenMap_comap_algebraMap_tensorProduct_of_field s hs.2⟩
        (hne.image _)
    obtain ⟨q, hqs, hq⟩ := himage.symm ▸ Set.mem_univ b
    rwa [show c = q from PrimeSpectrum.ext
      (eq_ker_basePoint e q (congrArg PrimeSpectrum.asIdeal hq)).symm]
  refine connectedSpace_iff_clopen.2 ⟨⟨c⟩, fun s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with h | h
  · exact .inl h
  · refine .inr (Set.compl_empty_iff.1 (Set.not_nonempty_iff_eq_empty.1 fun h' => ?_))
    exact hmem _ hs.compl h' (hmem _ hs h)

/-- If `Spec B` is connected and `B` has a `K`-point, then `Spec (L ⊗[K] B)` is connected, for every
algebraic extension `L / K`. -/
theorem connectedSpace_tensorProduct [Algebra.IsAlgebraic K L]
    [ConnectedSpace (PrimeSpectrum B)] (e : B →ₐ[K] K) :
    ConnectedSpace (PrimeSpectrum (L ⊗[K] B)) :=
  have := connectedSpace_tensorProduct_right (L := L) e
  (homeomorphOfRingEquiv (Algebra.TensorProduct.comm K B L).toRingEquiv).surjective.connectedSpace
    (homeomorphOfRingEquiv _).continuous

end ComplementaryLemmas.GeometricallyConnected
