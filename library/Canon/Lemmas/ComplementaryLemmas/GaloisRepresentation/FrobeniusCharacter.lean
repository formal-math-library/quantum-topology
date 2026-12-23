/-
Continuous characters of the absolute Galois group of a finite field.
-/
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Characters of the absolute Galois group of a finite field

Let `K` be a finite field with an algebraic closure `L`. The absolute Galois group of `K` is the
free profinite group on the Frobenius automorphism `x ↦ x ^ q`: a continuous homomorphism to a
profinite group can take any value there. So there are many `ℓ`-adic characters of this group, and
most of them do not come from geometry.

## Main results

* `ComplementaryLemmas.FrobeniusCharacter.exists_continuous_hom`: the free profinite group on Frobenius.
* `ComplementaryLemmas.FrobeniusCharacter.exists_padic_character`: an `ℓ`-adic character takes any unit as
  its value at Frobenius.
-/

open FiniteField

noncomputable section

namespace ComplementaryLemmas.FrobeniusCharacter

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- A power of the Frobenius automorphism that fixes a subfield of degree `m` has an exponent
divisible by `m`. -/
theorem finrank_dvd_of_zpow_mem_fixingSubgroup {E : IntermediateField K L} [FiniteDimensional K E]
    {k : ℤ} (h : frobeniusAlgEquivOfAlgebraic K L ^ k ∈ E.fixingSubgroup) :
    (Module.finrank K E : ℤ) ∣ k := by
  have : Finite E := Module.finite_of_finite K
  have hφ : AlgEquiv.restrictNormalHom E (frobeniusAlgEquivOfAlgebraic K L) =
      frobeniusAlgEquivOfAlgebraic K E := AlgEquiv.ext fun x => Subtype.ext
    (AlgEquiv.restrictNormal_commutes (frobeniusAlgEquivOfAlgebraic K L) E x)
  rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_zpow, hφ] at h
  rw [← orderOf_frobeniusAlgEquivOfAlgebraic K E]
  exact orderOf_dvd_iff_zpow_eq_one.2 h

omit [Algebra.IsAlgebraic K L] in
variable (K L) in
/-- An algebraically closed extension has subfields of every degree. -/
theorem exists_finrank_eq [IsAlgClosed L] (m : ℕ) [NeZero m] :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ Module.finrank K E = m := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let j : Extension K p m →ₐ[K] L := IsAlgClosed.lift
  let e := (AlgEquiv.ofInjectiveField j).toLinearEquiv
  exact ⟨j.fieldRange, Module.Finite.equiv e, e.finrank_eq.symm.trans (finrank_extension K p m)⟩

variable (K L) in
/-- An algebraic closure of a finite field is a Galois extension. -/
theorem isGalois_of_isAlgClosed [IsAlgClosed L] : IsGalois K L where
  to_normal := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩

/-- The Frobenius automorphism generates a dense subgroup. -/
theorem eq_top_of_isClosed [IsGalois K L] {H : Subgroup Gal(L/K)} (hH : IsClosed (H : Set Gal(L/K)))
    (h : frobeniusAlgEquivOfAlgebraic K L ∈ H) : H = ⊤ := by
  have h1 : IntermediateField.fixedField H = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    have h2 := (IntermediateField.le_iff_le H (IntermediateField.adjoin K {x})).1
      (IntermediateField.adjoin_simple_le_iff.2 hx) h
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
    rw [← zpow_one (frobeniusAlgEquivOfAlgebraic K L)] at h2
    exact IntermediateField.finrank_adjoin_simple_eq_one_iff.1
      (Int.natCast_dvd_natCast.1 (finrank_dvd_of_zpow_mem_fixingSubgroup h2) |> Nat.dvd_one.1)
  exact (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩).symm.trans
    ((congrArg _ h1).trans IntermediateField.fixingSubgroup_bot)

/-- **The absolute Galois group of a finite field is free on the Frobenius automorphism**: every
element of a profinite group is its image under a continuous homomorphism. -/
theorem exists_continuous_hom [IsAlgClosed L] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (u : G) :
    ∃ χ : Gal(L/K) →* G, Continuous χ ∧ χ (frobeniusAlgEquivOfAlgebraic K L) = u := by
  have := isGalois_of_isAlgClosed K L
  set φ := frobeniusAlgEquivOfAlgebraic K L
  let Z : Subgroup (Gal(L/K) × G) := (Subgroup.zpowers (φ, u)).topologicalClosure
  have hφ : (φ, u) ∈ Z := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have hZ : IsClosed (Z : Set (Gal(L/K) × G)) := Subgroup.isClosed_topologicalClosure _
  have htop : Z.map (MonoidHom.fst _ _) = ⊤ := eq_top_of_isClosed
    (hZ.isCompact.image continuous_fst).isClosed ⟨_, hφ, rfl⟩
  have hone : ∀ g : G, ((1 : Gal(L/K)), g) ∈ Z → g = 1 := fun g hg => by
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := g)) (Ne.symm hne)
    have : Finite (G ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
    have : NeZero N.toSubgroup.index := ⟨Nat.card_pos.ne'⟩
    obtain ⟨E, hE, hm⟩ := exists_finrank_eq K L N.toSubgroup.index
    obtain ⟨_, ⟨h1, h2⟩, k, rfl⟩ := mem_closure_iff.1 hg
      ((E.fixingSubgroup : Set Gal(L/K)) ×ˢ ((g⁻¹ * ·) ⁻¹' (N : Set G)))
      (E.fixingSubgroup_isOpen.prod (N.isOpen'.preimage (continuous_const_mul _)))
      ⟨one_mem _, by simp⟩
    obtain ⟨l, rfl⟩ := finrank_dvd_of_zpow_mem_fixingSubgroup h1
    have h3 : u ^ ((Module.finrank K E : ℤ) * l) ∈ N.toSubgroup := by
      rw [hm, zpow_mul, zpow_natCast]
      exact zpow_mem (N.toSubgroup.pow_index_mem u) l
    refine hN (show g ∈ N.toSubgroup from ?_) rfl
    have h4 : g⁻¹ * u ^ ((Module.finrank K E : ℤ) * l) ∈ N.toSubgroup := h2
    exact inv_mem_iff.1 ((Subgroup.mul_mem_cancel_right _ h3).1 h4)
  have huniq : ∀ {σ : Gal(L/K)} {g g' : G}, (σ, g) ∈ Z → (σ, g') ∈ Z → g = g' := fun h h' =>
    inv_mul_eq_one.1 (hone _ (by simpa using mul_mem (inv_mem h) h'))
  have hex : ∀ σ : Gal(L/K), ∃ g, (σ, g) ∈ Z := fun σ => by
    obtain ⟨⟨_, g⟩, hg, rfl⟩ := htop.ge (Subgroup.mem_top σ)
    exact ⟨g, hg⟩
  choose χ hχ using hex
  refine ⟨.mk' χ fun σ τ => huniq (hχ _) (mul_mem (hχ σ) (hχ τ)), continuous_iff_isClosed.2
    fun C hC => ?_, huniq (hχ φ) hφ⟩
  convert! ((hZ.inter (hC.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  ext σ
  exact ⟨fun h => ⟨(σ, χ σ), ⟨hχ σ, h⟩, rfl⟩, by
    rintro ⟨⟨_, g⟩, ⟨hg, h⟩, rfl⟩
    exact (huniq hg (hχ _)) ▸ h⟩

variable (K L) in
/-- **An `ℓ`-adic character of the absolute Galois group of a finite field takes any unit as its
value at Frobenius.** -/
theorem exists_padic_character [IsAlgClosed L] {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) :
    ∃ χ : Gal(L/K) →* ℤ_[l]ˣ, Continuous χ ∧ χ (frobeniusAlgEquivOfAlgebraic K L) = u :=
  have : TotallyDisconnectedSpace ℤ_[l]ˣ := ⟨fun _ _ hS x hx y hy => Units.ext
    ((hS.image _ Units.continuous_val.continuousOn).subsingleton ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩
  exists_continuous_hom u

end ComplementaryLemmas.FrobeniusCharacter
