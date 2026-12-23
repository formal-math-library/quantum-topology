import Canon.AltlandZirnbauer.BandInsulator
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Brillouin torus as momentum space modulo the reciprocal lattice

The characters of a lattice of translations in a real vector space are the plane waves, and two
momenta give the same character when they differ by an element of the reciprocal lattice.

## Main results

* `AltlandZirnbauer.BrillouinTorus.exists_homeomorph_momentum`
-/

noncomputable section

open Real Module

namespace AltlandZirnbauer.BrillouinTorus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℤ E)

/-- The character of the lattice that belongs to a momentum. -/
def ofMomentum (k : StrongDual ℝ E) : BrillouinTorus (Multiplicative L) :=
  ({ toFun := fun n => Circle.exp (k (n.toAdd : E))
     map_one' := by simp
     map_mul' := fun m n => by simp [Circle.exp_add] } : Multiplicative L →* Circle)

theorem ofMomentum_apply (k : StrongDual ℝ E) (n : Multiplicative L) :
    ofMomentum L k n = Circle.exp (k (n.toAdd : E)) := rfl

/-- The momenta whose character is trivial. -/
def reciprocal : AddSubgroup (StrongDual ℝ E) where
  carrier := {k | ∀ n ∈ L, ∃ m : ℤ, k n = m * (2 * π)}
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  add_mem' := fun {k l} hk hl n hn => by
    obtain ⟨a, ha⟩ := hk n hn
    obtain ⟨b, hb⟩ := hl n hn
    exact ⟨a + b, by simp [ha, hb, add_mul]⟩
  neg_mem' := fun {k} hk n hn => by
    obtain ⟨a, ha⟩ := hk n hn
    exact ⟨-a, by simp [ha]⟩

theorem ofMomentum_eq_iff (k l : StrongDual ℝ E) :
    ofMomentum L k = ofMomentum L l ↔ -k + l ∈ reciprocal L := by
  refine ⟨fun h n hn => ?_, fun h => DFunLike.ext _ _ fun n => ?_⟩
  · have := DFunLike.congr_fun h (Multiplicative.ofAdd ⟨n, hn⟩)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
    exact ⟨-m, by simp at hm ⊢; rw [hm]; ring⟩
  · obtain ⟨m, hm⟩ := h n.toAdd n.toAdd.2
    refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
    simp at hm ⊢
    linarith

theorem continuous_ofMomentum : Continuous (ofMomentum L) :=
  continuous_induced_rng.2 <| continuous_pi fun n =>
    Circle.exp.continuous.comp (ContinuousLinearMap.apply ℝ ℝ (n.toAdd : E)).continuous

/-- Two homomorphisms from a free abelian group agree if they agree on a basis. -/
theorem monoidHom_ext {ι M G : Type*} [AddCommGroup M] [CommGroup G] (b : Basis ι ℤ M)
    {φ ψ : Multiplicative M →* G}
    (h : ∀ i, φ (Multiplicative.ofAdd (b i)) = ψ (Multiplicative.ofAdd (b i))) : φ = ψ := by
  have h' : (MonoidHom.toAdditiveRight φ).toIntLinearMap =
      (MonoidHom.toAdditiveRight ψ).toIntLinearMap := b.ext h
  exact MonoidHom.ext fun n => LinearMap.congr_fun h' n.toAdd

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- The momentum with given values at a basis of the lattice. -/
def momentum (b : Basis (Free.ChooseBasisIndex ℤ L) ℤ L) :
    (Free.ChooseBasisIndex ℤ L → ℝ) →ₗ[ℝ] StrongDual ℝ E :=
  LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    ((b.ofZLatticeBasis ℝ L).constr ℝ).toLinearMap

theorem momentum_apply (b : Basis (Free.ChooseBasisIndex ℤ L) ℤ L)
    (t : Free.ChooseBasisIndex ℤ L → ℝ) (i : Free.ChooseBasisIndex ℤ L) :
    momentum L b t (b i) = t i := by
  rw [← b.ofZLatticeBasis_apply ℝ L i]
  exact (b.ofZLatticeBasis ℝ L).constr_basis ℝ t i

/-- Every character of a lattice comes from a momentum in a given box. -/
theorem exists_momentum (b : Basis (Free.ChooseBasisIndex ℤ L) ℤ L)
    (χ : BrillouinTorus (Multiplicative L)) :
    ∃ t ∈ Set.pi Set.univ fun _ : Free.ChooseBasisIndex ℤ L => Set.Icc (-π) π,
      ofMomentum L (momentum L b t) = χ := by
  refine ⟨fun i => (χ (Multiplicative.ofAdd (b i)) : ℂ).arg,
    fun i _ => ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, monoidHom_ext b fun i => ?_⟩
  refine (congrArg Circle.exp (momentum_apply L b _ i)).trans ?_
  exact Circle.exp_arg _

/-- **Momentum space modulo the reciprocal lattice.** The Brillouin torus of a lattice of
translations in a real vector space is the space of momenta modulo those that take values in
`2π ℤ` on the lattice; the class of `k` is the character `n ↦ exp(i k(n))`. -/
theorem exists_homeomorph_momentum :
    ∃ (R : AddSubgroup (StrongDual ℝ E))
      (e : StrongDual ℝ E ⧸ R ≃ₜ BrillouinTorus (Multiplicative L)),
      (∀ k, k ∈ R ↔ ∀ n ∈ L, ∃ m : ℤ, k n = m * (2 * π)) ∧
        ∀ (k : StrongDual ℝ E) (n : L),
          e (k : StrongDual ℝ E ⧸ R) (Multiplicative.ofAdd n) = Circle.exp (k n) := by
  have b : Basis (Free.ChooseBasisIndex ℤ L) ℤ L := Free.chooseBasis ℤ L
  let f : StrongDual ℝ E ⧸ reciprocal L → BrillouinTorus (Multiplicative L) :=
    Quotient.lift (ofMomentum L) fun k l h =>
      (ofMomentum_eq_iff L k l).2 (QuotientAddGroup.leftRel_apply.1 h)
  have hi : Function.Injective f := fun x y => by
    induction x using QuotientAddGroup.induction_on with | _ k
    induction y using QuotientAddGroup.induction_on with | _ l
    exact fun h => QuotientAddGroup.eq.2 ((ofMomentum_eq_iff L k l).1 h)
  have hs : f '' ((fun t => (momentum L b t : StrongDual ℝ E ⧸ reciprocal L)) ''
      Set.pi Set.univ fun _ => Set.Icc (-π) π) = Set.univ := by
    refine Set.eq_univ_of_forall fun χ => ?_
    obtain ⟨t, ht, h⟩ := exists_momentum L b χ
    exact ⟨_, ⟨t, ht, rfl⟩, h⟩
  have hf : Function.Bijective f :=
    ⟨hi, Set.range_eq_univ.1 (Set.eq_univ_of_univ_subset (hs ▸ Set.image_subset_range f _))⟩
  have : CompactSpace (StrongDual ℝ E ⧸ reciprocal L) := by
    refine ⟨?_⟩
    rw [← Set.image_injective.2 hi (hs.trans (Set.image_univ_of_surjective hf.2).symm)]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (continuous_quotient_mk'.comp (momentum L b).continuous_of_finiteDimensional)
  have : T2Space (BrillouinTorus (Multiplicative L)) :=
    T2Space.of_injective_continuous (f := fun χ : BrillouinTorus (Multiplicative L) =>
      (χ : Multiplicative L → Circle)) DFunLike.coe_injective continuous_induced_dom
  exact ⟨reciprocal L, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuous_ofMomentum L).quotient_lift _), fun _ => Iff.rfl, fun _ _ => rfl⟩

end AltlandZirnbauer.BrillouinTorus
