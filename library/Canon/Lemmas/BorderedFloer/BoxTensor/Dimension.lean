/-
Finite complexes over the field with two elements are classified by their homology.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.Matched
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Chain homotopy equivalence from dimensions

A differential vector space over the field with two elements is homotopy equivalent to its
homology with the zero differential, so two finite dimensional ones are homotopy equivalent as
soon as their homologies have the same dimension.  As the homology has the dimension of the space
less twice that of the image of the differential, a comparison of these numbers suffices.

## Main results

* `BorderedFloer.isChainHomotopyEquivalent_homology`: the reduction to homology.
* `BorderedFloer.isChainHomotopyEquivalent_of_finrank_eq`: the criterion.
-/

open Module LinearMap

namespace BorderedFloer

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

/-- **A complex is homotopy equivalent to its homology.** -/
theorem isChainHomotopyEquivalent_homology (d : V →ₗ[ZMod 2] V) (hd : d ∘ₗ d = 0) :
    IsChainHomotopyEquivalent d
      (0 : (ker d ⧸ (range d).comap (ker d).subtype) →ₗ[ZMod 2] _) := by
  have hdd : ∀ v, d (d v) = 0 := fun v => LinearMap.congr_fun hd v
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨q, hq⟩ := (range d).subtype.exists_leftInverse_of_injective (range d).ker_subtype
  have hs' : ∀ b, d (s b) = (b : V) := fun b => congrArg Subtype.val (LinearMap.congr_fun hs b)
  have hq' : ∀ b : range d, q (b : V) = b := fun b => LinearMap.congr_fun hq b
  let h : V →ₗ[ZMod 2] V := s ∘ₗ q
  have hdhd : ∀ v, d (h (d v)) = d v := fun v => by
    change d (s (q (d v))) = d v
    rw [hs', hq' ⟨d v, mem_range_self d v⟩]
  let P : V →ₗ[ZMod 2] V := LinearMap.id + d ∘ₗ h + h ∘ₗ d
  have hPd : ∀ v, P (d v) = 0 := fun v => by
    simp [P, hdd, hdhd, ZModModule.add_self]
  have hdP : ∀ v, d (P v) = 0 := fun v => by
    simp [P, hdd, hdhd, ZModModule.add_self]
  let N := (range d).comap (ker d).subtype
  let π : V →ₗ[ZMod 2] ker d ⧸ N :=
    N.mkQ ∘ₗ P.codRestrict (ker d) fun v => LinearMap.mem_ker.2 (hdP v)
  obtain ⟨σ, hσ⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  let ι : (ker d ⧸ N) →ₗ[ZMod 2] V := (ker d).subtype ∘ₗ σ
  have hπι : π ∘ₗ ι = LinearMap.id := by
    refine LinearMap.ext fun c => ?_
    refine Eq.trans ((Submodule.Quotient.eq N).2 ?_) (LinearMap.congr_fun hσ c)
    change P (σ c : V) - (σ c : V) ∈ range d
    refine ⟨h (σ c : V), ?_⟩
    simp [P, LinearMap.mem_ker.1 (σ c).2]
  have hB : ∀ v, ι (π v) - P v ∈ range d := fun v =>
    (Submodule.Quotient.eq N).1 (LinearMap.congr_fun hσ (π v))
  let t : V →ₗ[ZMod 2] V := s ∘ₗ (ι ∘ₗ π - P).codRestrict (range d) hB
  have hdt : ∀ v, d (t v) = ι (π v) - P v := fun v => hs' _
  have hπd : ∀ v, π (d v) = 0 := fun v => by
    change N.mkQ ⟨P (d v), _⟩ = 0
    simp only [hPd]
    exact map_zero _
  have htd : ∀ v, t (d v) = 0 := fun v => by
    have : (ι ∘ₗ π - P).codRestrict (range d) hB (d v) = 0 :=
      Subtype.ext (by simp [hπd, hPd])
    change s _ = 0
    rw [this, map_zero]
  refine ⟨π, ι, h + t, 0, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun v => by simp [hπd]
  · exact LinearMap.ext fun c => by simp [ι]
  · refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, hdt, htd]
    simp only [P, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    abel
  · simp [hπι]

/-- The dimension of homology. -/
theorem finrank_homology [FiniteDimensional (ZMod 2) V] (d : V →ₗ[ZMod 2] V) (hd : d ∘ₗ d = 0) :
    finrank (ZMod 2) (ker d ⧸ (range d).comap (ker d).subtype) + 2 * finrank (ZMod 2) (range d) =
      finrank (ZMod 2) V := by
  have h₁ := ((range d).comap (ker d).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (LinearMap.range_le_ker_iff.2 hd)).finrank_eq] at h₁
  have h₂ := d.finrank_range_add_finrank_ker
  omega

/-- **Complexes of equal homological dimension are homotopy equivalent.** -/
theorem isChainHomotopyEquivalent_of_finrank_eq [FiniteDimensional (ZMod 2) V]
    [FiniteDimensional (ZMod 2) W] {dV : V →ₗ[ZMod 2] V} {dW : W →ₗ[ZMod 2] W}
    (hV : dV ∘ₗ dV = 0) (hW : dW ∘ₗ dW = 0)
    (h : finrank (ZMod 2) V + 2 * finrank (ZMod 2) (range dW) =
      finrank (ZMod 2) W + 2 * finrank (ZMod 2) (range dV)) :
    IsChainHomotopyEquivalent dV dW := by
  have h₁ := finrank_homology dV hV
  have h₂ := finrank_homology dW hW
  obtain ⟨e⟩ : Nonempty ((ker dV ⧸ (range dV).comap (ker dV).subtype) ≃ₗ[ZMod 2]
      ker dW ⧸ (range dW).comap (ker dW).subtype) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by omega)
  refine (isChainHomotopyEquivalent_homology dV hV).trans (.trans ?_
    (isChainHomotopyEquivalent_homology dW hW).symm)
  exact ⟨e.toLinearMap, e.symm.toLinearMap, 0, 0, by simp, by simp,
    LinearMap.ext fun c => by simp, LinearMap.ext fun c => by simp⟩

end BorderedFloer
