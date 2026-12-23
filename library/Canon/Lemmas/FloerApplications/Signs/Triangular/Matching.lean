/-
A matching by units without alternating cycles makes a complex acyclic over any ring.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Mathlib.Data.Finite.Sum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Matchings of a complex by units

A free module on a finite basis carries a square-zero endomorphism `D`, and the basis is divided
into pairs `(s p, t p)` such that the entry of `D (s p)` at `t p` is a unit and the relation that
the image of `s p` meets `t q`, for `p ≠ q`, has no cycle.  Then the part of `D` from the sources to
the targets is invertible, so every cycle is a boundary.  For the cone of a chain map this says
that the map induces an isomorphism in homology.  No gradings and no ranks enter, so the ring
is arbitrary.

## Main results

* `FarFloer.Signs.ker_eq_range_of_matching`: the complex is acyclic.
* `FarFloer.Signs.bijective_homology_of_matching`: a chain map with matched cone is bijective in
  homology.
* `FarFloer.Signs.nonempty_linearEquiv_of_bijective_homology`: so the two homologies are
  isomorphic.
-/

open Finsupp

noncomputable section

namespace FarFloer.Signs

variable {R : Type*} [CommRing R] {G P : Type*}

/-- **A matching by units without cycles makes a complex acyclic.** -/
theorem ker_eq_range_of_matching [Finite P] {D : (G →₀ R) →ₗ[R] (G →₀ R)} (hD : D ∘ₗ D = 0)
    (e : P ⊕ P ≃ G) (unit : ∀ p, IsUnit (D (single (e (.inl p)) 1) (e (.inr p))))
    (acyclic : ∀ p, ¬ Relation.TransGen
      (fun p q => p ≠ q ∧ D (single (e (.inl p)) 1) (e (.inr q)) ≠ 0) p p) :
    LinearMap.ker D = LinearMap.range D := by
  set ι : (P →₀ R) →ₗ[R] (G →₀ R) := lmapDomain R R fun p => e (.inl p)
  have hs : Function.Injective fun p => e (.inl p) := e.injective.comp Sum.inl_injective
  have ht : Function.Injective fun p => e (.inr p) := e.injective.comp Sum.inr_injective
  set π : (G →₀ R) →ₗ[R] (P →₀ R) := lcomapDomain (fun p => e (.inr p)) ht
  have hM : Function.Bijective (π ∘ₗ D ∘ₗ ι) := by
    refine bijective_of_isUnit_acyclic (Equiv.refl P) _ (fun p => ?_) fun p hp =>
      acyclic p (Relation.TransGen.mono (fun a b h => ⟨h.1, ?_⟩) _ _ hp)
    · simpa [π, ι] using unit p
    · simpa [π, ι] using h.2
  refine le_antisymm (fun v hv => ?_) (LinearMap.range_le_ker_iff.2 hD)
  obtain ⟨a, ha⟩ := hM.2 (π v)
  set w := v - D (ι a)
  have hw : π w = 0 := by
    rw [map_sub, ← ha]
    exact sub_self _
  have hwι : w = ι (comapDomain (fun p => e (.inl p)) w hs.injOn) := by
    refine Finsupp.ext fun g => ?_
    obtain ⟨p | p, rfl⟩ := e.surjective g
    · simp [ι, mapDomain_apply hs]
    · have h : w (e (.inr p)) = 0 := by simpa [π] using DFunLike.congr_fun hw p
      rw [h]
      refine (mapDomain_of_notMem_range _ _ ?_).symm
      rintro ⟨q, hq⟩
      exact Sum.inl_ne_inr (e.injective hq)
  have hDw : D w = 0 := by
    rw [map_sub, LinearMap.mem_ker.1 hv, show D (D (ι a)) = 0 from LinearMap.congr_fun hD _,
      sub_zero]
  have h0 : comapDomain (fun p => e (.inl p)) w hs.injOn = 0 := by
    refine hM.1 ?_
    rw [map_zero, LinearMap.comp_apply, LinearMap.comp_apply, ← hwι, hDw, map_zero]
  refine ⟨ι a, ?_⟩
  have : w = 0 := by rw [hwι, h0, map_zero]
  exact (sub_eq_zero.1 this).symm

variable {X Y E : Type*} {d : (X →₀ R) →ₗ[R] (X →₀ R)} {d' : (Y →₀ R) →ₗ[R] (Y →₀ R)}
  {f : (X →₀ R) →ₗ[R] (Y →₀ R)}

/-- A chain map whose target consists of the partners of the generators of the source and of
matched pairs, all by units and without cycles, is bijective in homology: a cycle that becomes a
boundary is one, and every cycle of the target comes from one up to a boundary. -/
theorem bijective_homology_of_matching [Finite X] [Finite E] (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hf : f ∘ₗ d = d' ∘ₗ f) (e : X ⊕ (E ⊕ E) ≃ Y)
    (unit : ∀ x, IsUnit (f (single x 1) (e (.inl x))))
    (unit' : ∀ i, IsUnit (d' (single (e (.inr (.inl i))) 1) (e (.inr (.inr i)))))
    (acyclic : ∀ p : X ⊕ E, ¬ Relation.TransGen (fun p q => p ≠ q ∧
      Sum.elim (fun x => f (single x 1)) (fun i => d' (single (e (.inr (.inl i))) 1)) p
        (e (Sum.map id Sum.inr q)) ≠ 0) p p) :
    (∀ a, d a = 0 → f a ∈ LinearMap.range d' → a ∈ LinearMap.range d) ∧
      ∀ b, d' b = 0 → ∃ a, d a = 0 ∧ b - f a ∈ LinearMap.range d' := by
  set D₀ : (X →₀ R) × (Y →₀ R) →ₗ[R] (X →₀ R) × (Y →₀ R) :=
    ((-d) ∘ₗ LinearMap.fst R (X →₀ R) (Y →₀ R)).prod (f.coprod d')
  set c : (X ⊕ Y →₀ R) ≃ₗ[R] (X →₀ R) × (Y →₀ R) := sumFinsuppLEquivProdFinsupp R
  set D : (X ⊕ Y →₀ R) →ₗ[R] (X ⊕ Y →₀ R) := c.symm.toLinearMap ∘ₗ D₀ ∘ₗ c.toLinearMap
  have hD₀ : ∀ z, D₀ (D₀ z) = 0 := fun z => by
    have h1 : d (d z.1) = 0 := LinearMap.congr_fun hd z.1
    have h2 : d' (d' z.2) = 0 := LinearMap.congr_fun hd' z.2
    have h3 : f (d z.1) = d' (f z.1) := LinearMap.congr_fun hf z.1
    simp [D₀, h1, h2, h3]
  have hD : D ∘ₗ D = 0 := LinearMap.ext fun z => by simp [D, hD₀]
  let g : (X ⊕ E) ⊕ (X ⊕ E) → X ⊕ Y :=
    Sum.elim (Sum.elim Sum.inl fun i => .inr (e (.inr (.inl i))))
      fun q => .inr (e (Sum.map id Sum.inr q))
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ((x | i) | (x | i)) ((y | j) | (y | j)) h <;> simp_all [g]
    · rintro (x | y)
      · exact ⟨.inl (.inl x), rfl⟩
      · obtain ⟨x | i | i, rfl⟩ := e.surjective y
        · exact ⟨.inr (.inl x), rfl⟩
        · exact ⟨.inl (.inr i), rfl⟩
        · exact ⟨.inr (.inr i), rfl⟩
  have hentry : ∀ (p q : X ⊕ E), D (single (Equiv.ofBijective g hg (.inl p)) 1)
      (Equiv.ofBijective g hg (.inr q)) =
      Sum.elim (fun x => f (single x 1)) (fun i => d' (single (e (.inr (.inl i))) 1)) p
        (e (Sum.map id Sum.inr q)) := fun p q => by
    rcases p with x | i <;>
      simp [Equiv.ofBijective_apply, g, D, D₀, c, sumFinsuppLEquivProdFinsupp,
        sumFinsuppAddEquivProdFinsupp, sumFinsuppEquivProdFinsupp, comapDomain_single]
  have key := ker_eq_range_of_matching hD (Equiv.ofBijective g hg)
    (fun p => by rcases p with x | i <;> rw [hentry] <;> [exact unit x; exact unit' i])
    (fun p hp => acyclic p (Relation.TransGen.mono
      (fun a b h => ⟨h.1, by rw [← hentry]; exact h.2⟩) _ _ hp))
  have hex : ∀ z, D₀ z = 0 → ∃ w, D₀ w = z := fun z hz => by
    obtain ⟨w, hw⟩ : c.symm z ∈ LinearMap.range D := key ▸ by simp [D, hz]
    exact ⟨c w, by simpa [D] using congrArg c hw⟩
  refine ⟨fun a ha ⟨b, hb⟩ => ?_, fun b hb => ?_⟩
  · obtain ⟨w, hw⟩ := hex (a, -b) (by simp [D₀, ha, hb])
    refine ⟨-w.1, ?_⟩
    simpa [D₀] using congrArg Prod.fst hw
  · obtain ⟨w, hw⟩ := hex (0, b) (by simp [D₀, hb])
    have h1 : d w.1 = 0 := by simpa [D₀] using congrArg Prod.fst hw
    have h2 : f w.1 + d' w.2 = b := by simpa [D₀] using congrArg Prod.snd hw
    exact ⟨w.1, h1, w.2, by rw [← h2, add_sub_cancel_left]⟩

/-- A chain map that is bijective in homology gives isomorphic homologies. -/
theorem nonempty_linearEquiv_of_bijective_homology {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {d : M →ₗ[R] M} {d' : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : f ∘ₗ d = d' ∘ₗ f)
    (hinj : ∀ a, d a = 0 → f a ∈ LinearMap.range d' → a ∈ LinearMap.range d)
    (hsurj : ∀ b, d' b = 0 → ∃ a, d a = 0 ∧ b - f a ∈ LinearMap.range d') :
    Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype) ≃ₗ[R]
      LinearMap.ker d' ⧸ (LinearMap.range d').comap (LinearMap.ker d').subtype) := by
  have hker : ∀ a, d a = 0 → d' (f a) = 0 := fun a ha => by
    rw [← show f (d a) = d' (f a) from LinearMap.congr_fun hf a, ha, map_zero]
  let φ : LinearMap.ker d →ₗ[R]
      LinearMap.ker d' ⧸ (LinearMap.range d').comap (LinearMap.ker d').subtype :=
    Submodule.mkQ _ ∘ₗ (f ∘ₗ (LinearMap.ker d).subtype).codRestrict _
      fun a => hker a.1 a.2
  have hφ : LinearMap.ker φ = (LinearMap.range d).comap (LinearMap.ker d).subtype := by
    ext a
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨hinj a.1 a.2, fun ⟨b, hb⟩ => ⟨f b, ?_⟩⟩
    rw [← show f (d b) = d' (f b) from LinearMap.congr_fun hf b, hb]
    rfl
  have hφ' : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun q => by
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, ha, hab⟩ := hsurj b.1 b.2
    refine ⟨⟨a, ha⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    exact hab
  exact ⟨(Submodule.quotEquivOfEq _ _ hφ.symm).trans (φ.quotKerEquivOfSurjective
    (LinearMap.range_eq_top.1 hφ'))⟩

end FarFloer.Signs
