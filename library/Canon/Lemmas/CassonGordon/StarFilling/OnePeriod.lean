/-
The classes of an open set with one period.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.CoverPrimitive
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.CassonGordon.Signature.SignatureOn
import Canon.Lemmas.Duality.MayerVietorisDuality
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen

/-!
# The classes of an open set with one period

An open set is the union of two open sets `A` and `B` without second cohomology, and a closed
cochain on their intersection is, up to a coboundary, the restriction of one on `A` as soon as one
functional `T` vanishes on it.  By Mayer-Vietoris the second cohomology of the union is then at most
one line, read off by `T`.  So the form on the classes with compact support in the union has rank at
most one, and these classes are fixed by every map which keeps `A`, `B` and `T`.

## Main definitions

* `CassonGordon.IsOnePeriodCover A B T`: the hypotheses.

## Main results

* `CassonGordon.IsOnePeriodCover.mem_coboundariesOn_of_period_eq_zero`.
* `CassonGordon.IsOnePeriodCover.signatureOn_classesIn`: the signature is the sign of any nonzero
  value of the form.
* `CassonGordon.IsOnePeriodCover.cohomologyRep_eq_self`: the classes are invariant.
-/

open Set Module AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {X : Type} [TopologicalSpace X]

/-- Two open sets without second cohomology, with the functional `T` deciding whether a closed
cochain of the intersection extends over `A`. -/
structure IsOnePeriodCover (A B : Set X) (T : singularCochain X ℚ 1 →ₗ[ℚ] ℚ) : Prop where
  /-- The first set is open. -/
  isOpen_centre : IsOpen A
  /-- The second set is open. -/
  isOpen_legs : IsOpen B
  /-- The first set has no second cohomology. -/
  centre_two : cocyclesOn A 2 ≤ coboundariesOn A 2
  /-- The second set has no second cohomology. -/
  legs_two : cocyclesOn B 2 ≤ coboundariesOn B 2
  /-- A closed cochain of the intersection without period extends over the first set. -/
  exists_extension : ∀ η ∈ cocyclesOn (A ∩ B) 1, T η = 0 →
    ∃ ζ ∈ cocyclesOn A 1, η - ζ ∈ coboundariesOn (A ∩ B) 1

namespace IsOnePeriodCover

variable {A B : Set X} {T : singularCochain X ℚ 1 →ₗ[ℚ] ℚ}

/-- **A cocycle whose two primitives differ without period is a coboundary.** -/
theorem mem_coboundariesOn_of_period_eq_zero (h : IsOnePeriodCover A B T)
    {ψ : singularCochain X ℚ 2} (hψ : ψ ∈ cocyclesOn (A ∪ B) 2) {α β : singularCochain X ℚ 1}
    (hα : IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 α) A)
    (hβ : IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 β) B) (hT : T (α - β) = 0) :
    ψ ∈ coboundariesOn (A ∪ B) 2 := by
  have hη : α - β ∈ cocyclesOn (A ∩ B) 1 := fun σ hσ => by
    have h1 := hα σ fun s => (hσ s).1
    have h2 := hβ σ fun s => (hσ s).2
    rw [map_sub]
    simp only [Pi.sub_apply] at h1 h2 ⊢
    linarith
  obtain ⟨ζ, hζ, hex⟩ := h.exists_extension _ hη hT
  obtain ⟨u, hu⟩ := mem_coboundariesOn_succ.1 hex
  obtain ⟨c, hc, -, -⟩ := exists_primitive_union (R := ℚ) h.isOpen_centre h.isOpen_legs
    (mem_cocyclesOn.1 hψ) (a := α - ζ) (b := β + singularCoboundary ℚ X ℚ 0 u)
    (fun σ hσ => by
      have h1 := hα σ hσ
      have h2 := hζ σ hσ
      rw [map_sub]
      simp only [Pi.sub_apply] at h1 h2 ⊢
      linarith)
    (by rw [map_add, singularCoboundary_sq_apply, add_zero]; exact hβ)
    (fun σ hσ => by
      have h1 := hu σ hσ
      simp only [Pi.sub_apply, Pi.add_apply] at h1 ⊢
      linarith)
  exact mem_coboundariesOn_succ.2 ⟨c, hc⟩

variable [T2Space X] [CompactSpace X] {O : singularChain X 4 → X → Prop}

/-- A class whose restriction has no period is orthogonal to the classes of the union. -/
theorem selfPairing_eq_zero (hO : IsOrientation O) (h : IsOnePeriodCover A B T)
    {ψ : singularCochain X ℚ 2} (hψ : ψ ∈ singularCocyclesB ℚ X ℚ 2)
    {α β : singularCochain X ℚ 1}
    (hα : IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 α) A)
    (hβ : IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 β) B) (hT : T (α - β) = 0)
    {y : singularCohomologyB ℚ X ℚ 2} (hy : y ∈ classesIn (A ∪ B) 2) :
    Oriented.selfPairing hO (k := 2) rfl (cocycleClass hψ) y = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hy
  have hV := h.isOpen_centre.union h.isOpen_legs
  rw [Oriented.selfPairing_mk, ← Oriented.cupPairing_eq_of_subset hO rfl hV isOpen_univ
    (subset_univ _) (by rw [cocyclesOn_univ]; exact hψ) hφ]
  exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO hV rfl
    (h.mem_coboundariesOn_of_period_eq_zero
      (cocyclesOn_anti (subset_univ _) 2 (by rw [cocyclesOn_univ]; exact hψ)) hα hβ hT) hφ

/-- Of any two classes a nontrivial combination is orthogonal to the classes of the union. -/
theorem exists_combination_orthogonal (hO : IsOrientation O) (h : IsOnePeriodCover A B T)
    (x x' : singularCohomologyB ℚ X ℚ 2) :
    ∃ r r' : ℚ, (r ≠ 0 ∨ r' ≠ 0) ∧ ∀ y ∈ classesIn (A ∪ B) 2,
      r * Oriented.selfPairing hO (k := 2) rfl x y +
        r' * Oriented.selfPairing hO (k := 2) rfl x' y = 0 := by
  have hprim : ∀ x : singularCohomologyB ℚ X ℚ 2, ∃ (ψ : singularCochain X ℚ 2)
      (hψ : ψ ∈ singularCocyclesB ℚ X ℚ 2) (α β : singularCochain X ℚ 1),
      x = cocycleClass hψ ∧ IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 α) A ∧
        IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 β) B := fun x => by
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
    have hψ' : ψ ∈ cocyclesOn (univ : Set X) 2 := by rw [cocyclesOn_univ]; exact hψ
    obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1
      (h.centre_two (cocyclesOn_anti (subset_univ _) 2 hψ'))
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1
      (h.legs_two (cocyclesOn_anti (subset_univ _) 2 hψ'))
    exact ⟨ψ, hψ, α, β, rfl, hα, hβ⟩
  obtain ⟨ψ, hψ, α, β, rfl, hα, hβ⟩ := hprim x
  obtain ⟨ψ', hψ', α', β', rfl, hα', hβ'⟩ := hprim x'
  have key : ∀ r r' : ℚ, r * T (α - β) + r' * T (α' - β') = 0 →
      ∀ y ∈ classesIn (A ∪ B) 2, r * Oriented.selfPairing hO (k := 2) rfl (cocycleClass hψ) y +
        r' * Oriented.selfPairing hO (k := 2) rfl (cocycleClass hψ') y = 0 := by
    intro r r' hr y hy
    have h1 := h.selfPairing_eq_zero hO (ψ := r • ψ + r' • ψ')
      (Submodule.add_mem _ (Submodule.smul_mem _ r hψ) (Submodule.smul_mem _ r' hψ'))
      (α := r • α + r' • α') (β := r • β + r' • β') (fun σ hσ => ?_) (fun σ hσ => ?_) ?_ hy
    · rw [show cocycleClass _ = r • cocycleClass hψ + r' • cocycleClass hψ' from rfl,
        map_add, map_smul, map_smul] at h1
      exact h1
    · have h1 := hα σ hσ
      have h2 := hα' σ hσ
      simp only [map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sub_eq_zero] at h1 h2 ⊢
      rw [h1, h2]
    · have h1 := hβ σ hσ
      have h2 := hβ' σ hσ
      simp only [map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sub_eq_zero] at h1 h2 ⊢
      rw [h1, h2]
    · rw [← hr]
      simp only [map_sub, map_add, map_smul, smul_eq_mul]
      ring
  by_cases h0 : T (α - β) = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, key 1 0 (by rw [h0]; ring)⟩
  · exact ⟨T (α' - β'), -T (α - β), Or.inr (neg_ne_zero.2 h0), key _ _ (by ring)⟩

/-- **The form on the classes of the union has rank at most one**: its signature is the sign of
any nonzero value. -/
theorem signatureOn_classesIn (hO : IsOrientation O) (h : IsOnePeriodCover A B T)
    {x : singularCohomologyB ℚ X ℚ 2} (hx : x ∈ classesIn (A ∪ B) 2)
    (hx0 : Oriented.selfPairing hO (k := 2) rfl x x ≠ 0) :
    (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (A ∪ B) 2) =
      ((SignType.sign (Oriented.selfPairing hO (k := 2) rfl x x) : SignType) : ℤ) := by
  have := Oriented.finiteDimensional_middle hO (by norm_num : (4 : ℕ) ≠ 0) (k := 2) rfl
  set Q := Oriented.selfPairing hO (k := 2) rfl
  have hsymm := Oriented.selfPairing_isSymm hO (k := 2) rfl even_two
  refine (LinearMap.BilinForm.signatureOn_eq_sum_sign_of_span Q (classesIn (A ∪ B) 2)
    (fun _ : Unit => ⟨x, hx⟩) (fun i j hij => absurd rfl hij) fun y => ?_).trans
    (by rw [Fintype.sum_unique]; rfl)
  refine ⟨fun _ => Q y x / Q x x, ?_⟩
  have horth : ∀ z ∈ classesIn (A ∪ B) 2, Q ((y : singularCohomologyB ℚ X ℚ 2) -
      (Q y x / Q x x) • x) z = 0 := by
    obtain ⟨r, r', hne, hr⟩ := h.exists_combination_orthogonal hO
      ((y : singularCohomologyB ℚ X ℚ 2) - (Q y x / Q x x) • x) x
    have h1 : Q ((y : singularCohomologyB ℚ X ℚ 2) - (Q y x / Q x x) • x) x = 0 := by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hx0, sub_self]
    have h2 := hr x hx
    rw [show Oriented.selfPairing hO (k := 2) rfl _ x = Q _ x from rfl, h1, mul_zero, zero_add]
      at h2
    have hr' : r' = 0 := (mul_eq_zero.1 h2).resolve_right hx0
    intro z hz
    have h3 := hr z hz
    rw [hr', zero_mul, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (hne.resolve_right fun hh => hh hr')
  rw [Fintype.sum_unique]
  refine QuadraticMap.mem_radical_iff'.2 ⟨horth _ (Submodule.sub_mem _ y.2
    (Submodule.smul_mem _ _ hx)), fun z => ?_⟩
  set d := (y : singularCohomologyB ℚ X ℚ 2) - (Q y x / Q x x) • x
  show Q (d + z) (d + z) = Q (z : singularCohomologyB ℚ X ℚ 2) z
  have hd : d ∈ classesIn (A ∪ B) 2 := Submodule.sub_mem _ y.2 (Submodule.smul_mem _ _ hx)
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, horth d hd, horth z z.2,
    hsymm.eq (z : singularCohomologyB ℚ X ℚ 2) d, horth z z.2, add_zero, zero_add, zero_add]

/-- **The classes of the union are invariant** under a group which keeps the two sets and the
period. -/
theorem cohomologyRep_eq_self {G : Type} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (h : IsOnePeriodCover A B T) (hA : ∀ g : G, MapsTo (g • ·) A A)
    (hB : ∀ g : G, MapsTo (g • ·) B B)
    (hper : ∀ g : G, ∀ η ∈ cocyclesOn (A ∩ B) 1,
      T (singularCochainMap ℚ ℚ 1 ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) η) = T η)
    (g : G) {x : singularCohomologyB ℚ X ℚ 2} (hx : x ∈ classesIn (A ∪ B) 2) :
    cohomologyRep G X 2 g x = x := by
  refine sub_eq_zero.1 (Oriented.eq_zero_of_selfPairing hO (by norm_num) (k := 2) rfl fun y => ?_)
  have hsymm := Oriented.selfPairing_isSymm hO (k := 2) rfl even_two
  let γ : C(X, X) := ((Homeomorph.smul g : X ≃ₜ X) : C(X, X))
  have h1 : Oriented.selfPairing hO (k := 2) rfl
      (singularCohomologyB.map ℚ ℚ 2 γ y) x = Oriented.selfPairing hO (k := 2) rfl y x := by
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
    have hψ' : ψ ∈ cocyclesOn (univ : Set X) 2 := by rw [cocyclesOn_univ]; exact hψ
    obtain ⟨α, hα⟩ := mem_coboundariesOn_succ.1
      (h.centre_two (cocyclesOn_anti (subset_univ _) 2 hψ'))
    obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1
      (h.legs_two (cocyclesOn_anti (subset_univ _) 2 hψ'))
    have hpull : ∀ {S : Set X} {η : singularCochain X ℚ 1}, MapsTo γ S S →
        IsVanishingOn (ψ - singularCoboundary ℚ X ℚ 1 η) S →
        IsVanishingOn (singularCochainMap ℚ ℚ 2 γ ψ -
          singularCoboundary ℚ X ℚ 1 (singularCochainMap ℚ ℚ 1 γ η)) S := fun {S η} hS hη => by
      have := (hη.singularCochainMap ℚ γ).mono hS
      rwa [map_sub, singularCochainMap_singularCoboundary] at this
    have hcl : α - β ∈ cocyclesOn (A ∩ B) 1 := fun σ hσ => by
      have h1 := hα σ fun s => (hσ s).1
      have h2 := hβ σ fun s => (hσ s).2
      rw [map_sub]
      simp only [Pi.sub_apply] at h1 h2 ⊢
      linarith
    have h0 := h.selfPairing_eq_zero hO (ψ := singularCochainMap ℚ ℚ 2 γ ψ - ψ)
      (Submodule.sub_mem _ (singularCocycleMap ℚ ℚ 2 γ ⟨ψ, hψ⟩).2 hψ)
      (α := singularCochainMap ℚ ℚ 1 γ α - α) (β := singularCochainMap ℚ ℚ 1 γ β - β)
      (fun σ hσ => ?_) (fun σ hσ => ?_) ?_ hx
    · rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
      exact h0
    · have h1 := hpull (hA g) hα σ hσ
      have h2 := hα σ hσ
      simp only [map_sub, Pi.sub_apply] at h1 h2 ⊢
      linarith
    · have h1 := hpull (hB g) hβ σ hσ
      have h2 := hβ σ hσ
      simp only [map_sub, Pi.sub_apply] at h1 h2 ⊢
      linarith
    · have h2 := hper g _ hcl
      simp only [map_sub] at h2 ⊢
      linarith
  have h2 : cohomologyRep G X 2 g⁻¹ y = singularCohomologyB.map ℚ ℚ 2 γ y := by
    show singularCohomologyB.map ℚ ℚ 2 ((Homeomorph.smul g⁻¹⁻¹ : X ≃ₜ X) : C(X, X)) y = _
    rw [inv_inv]
  rw [← h2, ← Oriented.selfPairing_cohomologyRep hO hg rfl g, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply] at h1
  rw [map_sub, LinearMap.sub_apply, hsymm.eq, hsymm.eq x y, h1, sub_self]

end IsOnePeriodCover

end CassonGordon
