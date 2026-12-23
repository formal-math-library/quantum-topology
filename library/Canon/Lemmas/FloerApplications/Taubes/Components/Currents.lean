/-
The sign of a current joined with a current that has no normal deformations.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.FloerApplications.Taubes.Components.Union

/-!
# Signs of joined currents

A current is *rigid* when its normal operator is bijective; so are trivial cylinders over elliptic
orbits.  It glues with a sign as well, with the empty framing in place of translation.  A current
joined with a rigid one, with other components and without hyperbolic ends, has the product of the
two signs.

## Main definitions

* `FarFloer.Taubes.IsRigidSign`: a sign given for a rigid current.

## Main results

* `FarFloer.Taubes.isGivenSign_add`: signs multiply.
* `FarFloer.Taubes.eq_mul_of_hasCurrentSign_add`: the sign of the joined current.
-/

open scoped Manifold ContDiff Topology
open Set EmbeddedContact SingularInstanton FarFloer.Signs

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- The unit `σ` is given by some choices for the *rigid* current `𝒞`: its normal operator is
bijective, so that the empty border frames it, and this border and a complex framing of the complex
linear part glue with the sign `σ`. -/
def IsRigidSign (d : OrientationData α J) (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) (σ : ℤ) :
    Prop :=
  IsUnit σ ∧ ∃ u : ↥𝒞.support → Parametrisation M, Parametrises α J p m 𝒞 u ∧
    (∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)) ∧
    ∃ (lab : EndLabels u) (neg pos : List (Σ k, (u k).Domain))
      (b c : Border (SectionAlong u) (FormAlong u)),
      lab.IsOrderedLabelling d neg pos ∧ b.m = 0 ∧ b.n = 0 ∧
        b.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
          (normalForms u) ∧
        IsComplexNormalFraming α J u c ∧ lab.CarriesWithSign d neg pos b c σ

variable {d : OrientationData α J} {φ : ℝ → M → M}

/-- The framing of an orbit that is not hyperbolic has evenly many unknowns and equations. -/
theorem even_framing (hφ : Manifold3.IsReebFlow α φ) {C : Set M} (hC : C ∈ Manifold3.reebOrbits α)
    (h : ¬ Manifold3.IsHyperbolicOrbit α C) {k : ℕ} (hk : 0 < k) :
    Even (d.framing C k).m ∧ Even (d.framing C k).n := by
  obtain ⟨γ, -, -, hs⟩ := d.isReebOrbit C hC
  have hm := (d.isFraming C hC k ⟨hk, fun h' => absurd h' h⟩ φ hφ (γ 0) hs).2.1
  obtain ⟨_, _, c, ⟨a, b, _, _, _, rfl, -⟩, hT⟩ := d.isCanonical C hC h k hk φ hφ (γ 0) hs
  have hi : (d.framing C k).n + a * 2 = b * 2 + (d.framing C k).m := hT.index_eq one_ne_zero
  refine ⟨hm, ?_⟩
  rw [Nat.even_iff] at hm ⊢
  omega

/-- The orbits at the ends of a current lie in its orbit sets. -/
theorem orbit_mem_support [T2Space M] {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
    {u : ↥𝒞.support → Parametrisation M} (h : Parametrises α J p m 𝒞 u) {k : ↥𝒞.support}
    {z : (u k).Domain} (hz : z ∈ (u k).punctures) {σ : ℤˣ} {C : Set M} {l : ℕ}
    (hC : (u k).IsEnd α z σ C l) : C ∈ p.support ∪ m.support := by
  obtain ⟨P, N, hPN, rfl, rfl⟩ := h.exists_ends
  obtain ⟨σ', C', l', hend, hP, hN⟩ := hPN k
  obtain ⟨rfl, rfl, rfl⟩ := (hend z hz).unique hC
  have hl : 0 < l' z := (hend z hz).1
  have hk : 0 < 𝒞 (k : Set (ℝ × M)) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 k.2)
  have key : ∀ (τ : ℤˣ) (R : ↥𝒞.support → (Set M →₀ ℕ)),
      R k = ∑ z ∈ (u k).punctures with σ' z = τ, Finsupp.single (C' z) (l' z) → σ' z = τ →
        C' z ∈ (∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • R k).support := fun τ R hR hτ => by
    have h1 : l' z ≤ R k (C' z) := by
      rw [hR, Finsupp.finsetSum_apply]
      refine le_trans (by rw [Finsupp.single_eq_same]) (Finset.single_le_sum
        (f := fun z' => Finsupp.single (C' z') (l' z') (C' z)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨hz, hτ⟩))
    have h2 : 𝒞 (k : Set (ℝ × M)) * R k (C' z) ≤
        (∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • R k) (C' z) := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun k : ↥𝒞.support => (𝒞 (k : Set (ℝ × M)) • R k) (C' z))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    exact Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1
      ((Nat.mul_pos hk (hl.trans_le h1)).trans_le h2))
  rcases Int.units_eq_one_or (σ' z) with h | h
  · exact Finset.mem_union_left _ (key 1 P hP h)
  · exact Finset.mem_union_right _ (key (-1) N hN h)

/-- The components of two currents without a common one. -/
theorem exists_components {X : Type*} {𝒞 𝒯 : X →₀ ℕ} (h : Disjoint 𝒞.support 𝒯.support) :
    ∃ e : ↥𝒞.support ⊕ ↥𝒯.support ≃ ↥(𝒞 + 𝒯).support,
      (∀ k, (e (.inl k) : X) = k) ∧ ∀ k, (e (.inr k) : X) = k := by
  classical
  have hs := Finsupp.support_add_eq h
  refine ⟨Equiv.ofBijective (Sum.elim (fun k => ⟨k, hs ▸ Finset.mem_union_left _ k.2⟩)
    fun k => ⟨k, hs ▸ Finset.mem_union_right _ k.2⟩) ⟨?_, fun k => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rintro (a | a) (b | b) hab
    · exact congrArg _ (Subtype.ext (congrArg Subtype.val hab :))
    · exact absurd b.2 (Finset.disjoint_left.1 h ((congrArg Subtype.val hab :) ▸ a.2))
    · exact absurd a.2 (Finset.disjoint_left.1 h ((congrArg Subtype.val hab :) ▸ b.2))
    · exact congrArg _ (Subtype.ext (congrArg Subtype.val hab :))
  · rcases Finset.mem_union.1 ((Finset.ext_iff.1 hs _).1 k.2) with hk | hk
    exacts [⟨.inl ⟨k, hk⟩, rfl⟩, ⟨.inr ⟨k, hk⟩, rfl⟩]

/-- Parametrisations of two currents without a common component parametrise their sum. -/
theorem parametrises_add {p m p' m' : Set M →₀ ℕ} {𝒞 𝒯 : Set (ℝ × M) →₀ ℕ}
    (hd : Disjoint 𝒞.support 𝒯.support) {e : ↥𝒞.support ⊕ ↥𝒯.support ≃ ↥(𝒞 + 𝒯).support}
    (he : ∀ k, (e (.inl k) : Set (ℝ × M)) = k) (he' : ∀ k, (e (.inr k) : Set (ℝ × M)) = k)
    {u : ↥(𝒞 + 𝒯).support → Parametrisation M}
    (h : Parametrises α J p m 𝒞 fun k => u (e (.inl k)))
    (h' : Parametrises α J p' m' 𝒯 fun k => u (e (.inr k))) :
    Parametrises α J (p + p') (m + m') (𝒞 + 𝒯) u := by
  obtain ⟨P, N, hPN, rfl, rfl⟩ := h.exists_ends
  obtain ⟨P', N', hPN', rfl, rfl⟩ := h'.exists_ends
  obtain ⟨R, rfl, rfl⟩ := exists_family (V := fun _ => Set M →₀ ℕ) e P P'
  obtain ⟨S, rfl, rfl⟩ := exists_family (V := fun _ => Set M →₀ ℕ) e N N'
  have hc : ∀ k, (𝒞 + 𝒯) (e (.inl k) : Set (ℝ × M)) = 𝒞 (k : Set (ℝ × M)) := fun k => by
    rw [he, Finsupp.add_apply, Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hd k.2),
      add_zero]
  have hc' : ∀ k, (𝒞 + 𝒯) (e (.inr k) : Set (ℝ × M)) = 𝒯 (k : Set (ℝ × M)) := fun k => by
    rw [he', Finsupp.add_apply, Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 hd k.2),
      zero_add]
  have key : ∀ R : ↥(𝒞 + 𝒯).support → (Set M →₀ ℕ),
      ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) • R (e (.inl k)) +
          ∑ k : ↥𝒯.support, 𝒯 (k : Set (ℝ × M)) • R (e (.inr k)) =
        ∑ k : ↥(𝒞 + 𝒯).support, (𝒞 + 𝒯) (k : Set (ℝ × M)) • R k := fun R => by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [hc, hc']
  refine ⟨fun k => ?_, fun k => ?_, R, S, fun k => ?_, key R, key S⟩
  · obtain ⟨k | k, rfl⟩ := e.surjective k
    exacts [h.isCurve k, h'.isCurve k]
  · obtain ⟨k | k, rfl⟩ := e.surjective k
    exacts [(h.image_eq k).trans (he k).symm, (h'.image_eq k).trans (he' k).symm]
  · obtain ⟨k | k, rfl⟩ := e.surjective k
    exacts [hPN k, hPN' k]

/-- **Signs multiply**: a current joined with a rigid one, with other components and without
hyperbolic ends, has the product of the signs. -/
theorem isGivenSign_add [T2Space M] (hφ : Manifold3.IsReebFlow α φ) {p m p' m' : Set M →₀ ℕ}
    {𝒞 𝒯 : Set (ℝ × M) →₀ ℕ} {σ τ : ℤ} (h : IsGivenSign d p m 𝒞 σ)
    (h' : IsRigidSign d p' m' 𝒯 τ) (hd : Disjoint 𝒞.support 𝒯.support)
    (hell : ∀ C ∈ p'.support ∪ m'.support, ¬ Manifold3.IsHyperbolicOrbit α C) :
    IsGivenSign d (p + p') (m + m') (𝒞 + 𝒯) (σ * τ) := by
  obtain ⟨hσ, u₁, hp₁, him₁, lab₁, neg₁, pos₁, b₁, c₁, hl₁, hb₁, hc₁, hg₁⟩ := isGivenSign_iff.1 h
  obtain ⟨hτ, u₂, hp₂, him₂, lab₂, neg₂, pos₂, b₂, c₂, hl₂, hm, hn, hb₂, hc₂, hg₂⟩ := h'
  obtain ⟨e, he, he'⟩ := exists_components hd
  obtain ⟨u, rfl, rfl⟩ := exists_family (V := fun _ => Parametrisation M) e u₁ u₂
  obtain ⟨lab, rfl, rfl⟩ : ∃ lab : EndLabels u, (fun k => lab (e (.inl k))) = lab₁ ∧
      (fun k => lab (e (.inr k))) = lab₂ :=
    exists_family (V := fun k => (u k).Domain → ℤˣ × Set M × ℕ × ℝ) e lab₁ lab₂
  have heven : ∀ x ∈ neg₂ ++ pos₂, Even (d.framing (lab.orbit (e (.inr x.1)) x.2)
        (lab.cover (e (.inr x.1)) x.2)).m ∧
      Even (d.framing (lab.orbit (e (.inr x.1)) x.2) (lab.cover (e (.inr x.1)) x.2)).n :=
      fun x hx => by
    have hx' : x.2 ∈ (u (e (.inr x.1))).punctures := by
      rcases List.mem_append.1 hx with h | h
      exacts [((hl₂.2.1.2.1 x).1 h).1, ((hl₂.2.2.2.1 x).1 h).1]
    have hend := (hl₂.1 x.1 x.2 hx').1
    obtain ⟨hk, γ, T, -, hγ, hr, -⟩ := id hend
    exact even_framing hφ ⟨γ, T, hγ, hr⟩ (hell _ (orbit_mem_support hp₂ hx' hend)) hk
  obtain ⟨neg, pos, b, c, hl, hb, hc, hg⟩ := exists_carriesWithSign_union e hσ.ne_zero hτ.ne_zero
    hl₁ hl₂ hb₁ hm hn hb₂ hc₁ hc₂ hg₁ hg₂ heven
  refine isGivenSign_iff.2 ⟨hσ.mul hτ, u, parametrises_add hd he he' hp₁ hp₂, fun k => ?_, lab,
    neg, pos, b, c, hl, hb, hc, hg⟩
  obtain ⟨k | k, rfl⟩ := e.surjective k
  exacts [him₁ k, him₂ k]

/-- The sign of the joined current, if it has one, is the product of the signs. -/
theorem eq_mul_of_hasCurrentSign_add [T2Space M] (hφ : Manifold3.IsReebFlow α φ)
    {p m p' m' : Set M →₀ ℕ} {𝒞 𝒯 : Set (ℝ × M) →₀ ℕ} {σ τ ρ : ℤ} (h : HasCurrentSign d p m 𝒞 σ)
    (h' : IsRigidSign d p' m' 𝒯 τ) (hd : Disjoint 𝒞.support 𝒯.support)
    (hell : ∀ C ∈ p'.support ∪ m'.support, ¬ Manifold3.IsHyperbolicOrbit α C)
    (hρ : HasCurrentSign d (p + p') (m + m') (𝒞 + 𝒯) ρ) : ρ = σ * τ :=
  (hρ.2 _ (isGivenSign_add hφ h.1 h' hd hell)).symm

end FarFloer.Taubes

end
