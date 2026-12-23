/-
Finite generation of the cohomology of a complex of free modules.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Finite generation of the cohomology of a complex of free modules

Over a principal ideal domain let `C₂ → C₁ → C₀ → C'` be a complex of free modules with finitely
generated homology at `C₁` and `C₀`.  The cocycles of the dual complex at `C₁` are then finitely
generated modulo coboundaries: restriction to generators of the homology at `C₁` and to the
relations among generators at `C₀` separates them.

## Main results

* `Submodule.exists_fg_le_sup_of_fg_map`: finite generation through the image under a map.
* `LinearMap.exists_fg_ker_dualMap_le`: the statement on the dual complex.
-/

open Module

variable {R : Type*} [CommRing R]

/-- A submodule is finitely generated modulo `B` when a map with finitely generated image of
it has its kernel on the submodule inside `B`. -/
theorem Submodule.exists_fg_le_sup_of_fg_map {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Φ : M →ₗ[R] N) {P B : Submodule R M} (hfg : (P.map Φ).FG)
    (h : ∀ x ∈ P, Φ x = 0 → x ∈ B) :
    ∃ G : Submodule R M, G.FG ∧ G ≤ P ∧ P ≤ G ⊔ B := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have hpre : ∀ y ∈ s, ∃ x ∈ P, Φ x = y := fun y hy =>
    Submodule.mem_map.1 (hs ▸ Submodule.subset_span hy)
  choose! f hfP hf using hpre
  have hsub : Submodule.span R (f '' s) ≤ P :=
    Submodule.span_le.2 (Set.image_subset_iff.2 fun y hy => hfP y hy)
  refine ⟨Submodule.span R (f '' s), ⟨s.image f, by rw [Finset.coe_image]⟩, hsub,
    fun x hx => ?_⟩
  have h1 : Φ x ∈ (Submodule.span R (f '' s)).map Φ := by
    rw [Submodule.map_span, ← Set.image_comp]
    have h2 : Φ x ∈ Submodule.span R (s : Set N) := hs.symm ▸ Submodule.mem_map_of_mem hx
    refine Submodule.span_mono ?_ h2
    exact fun y hy => ⟨y, hy, hf y hy⟩
  obtain ⟨g, hg, hgx⟩ := h1
  exact Submodule.mem_sup.2 ⟨g, hg, x - g,
    h _ (P.sub_mem hx (hsub hg)) (by rw [map_sub, hgx, sub_self]), add_sub_cancel g x⟩

/-- A submodule that is finitely generated modulo `B` is so modulo its intersection with `B`,
over a noetherian ring. -/
theorem Submodule.exists_fg_le_sup_inf [IsNoetherianRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {P G B : Submodule R M} (hG : G.FG) (h : P ≤ G ⊔ B) :
    ∃ G' : Submodule R M, G'.FG ∧ G' ≤ P ∧ P ≤ G' ⊔ P ⊓ B := by
  have : IsNoetherian R (G.map B.mkQ) := isNoetherian_of_fg_of_noetherian _ (hG.map B.mkQ)
  refine exists_fg_le_sup_of_fg_map B.mkQ ?_ fun x hx h0 =>
    ⟨hx, (Submodule.Quotient.mk_eq_zero B).1 h0⟩
  have hle : P.map B.mkQ ≤ G.map B.mkQ := by
    refine (Submodule.map_mono h).trans_eq ?_
    rw [Submodule.map_sup, show B.map B.mkQ = ⊥ by simp, sup_bot_eq]
  have : IsNoetherian R (P.map B.mkQ) := isNoetherian_of_le hle
  exact Submodule.FG.of_finite

variable [IsDomain R] [IsPrincipalIdealRing R] {C₂ C₁ C₀ C' : Type*} [AddCommGroup C₂]
  [Module R C₂] [AddCommGroup C₁] [Module R C₁] [Module.Free R C₁] [AddCommGroup C₀]
  [Module R C₀] [Module.Free R C₀] [AddCommGroup C'] [Module R C'] [Module.Free R C']

/-- **Finite generation of the dual cohomology.**  With finitely generated homology at `C₁` and
`C₀`, the functionals on `C₁` that kill boundaries are finitely generated modulo those that
factor through the boundary. -/
theorem LinearMap.exists_fg_ker_dualMap_le (d₂ : C₂ →ₗ[R] C₁) (d₁ : C₁ →ₗ[R] C₀)
    (d₀ : C₀ →ₗ[R] C') (hd : d₀ ∘ₗ d₁ = 0) {G₁ : Submodule R C₁} (hG₁ : G₁.FG)
    (h₁ : LinearMap.ker d₁ ≤ G₁ ⊔ LinearMap.range d₂) {G₀ : Submodule R C₀} (hG₀ : G₀.FG)
    (hG₀d : G₀ ≤ LinearMap.ker d₀) (h₀ : LinearMap.ker d₀ ≤ G₀ ⊔ LinearMap.range d₁) :
    ∃ G : Submodule R (Dual R C₁), G.FG ∧ G ≤ LinearMap.ker d₂.dualMap ∧
      LinearMap.ker d₂.dualMap ≤ G ⊔ LinearMap.range d₁.dualMap := by
  let R₀ : Submodule R C₀ := G₀ ⊓ LinearMap.range d₁
  have : Module.Finite R G₀ := Module.Finite.iff_fg.2 hG₀
  have : Module.Finite R G₁ := Module.Finite.iff_fg.2 hG₁
  have : Module.Finite R R₀ := Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : R₀ ≤ G₀)) (Submodule.inclusion_injective _)
  have := Submodule.free_of_free_of_isPrincipalIdealRing G₁
  have := Submodule.free_of_free_of_isPrincipalIdealRing R₀
  obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property d₁.rangeRestrict
    (Submodule.inclusion (inf_le_right : R₀ ≤ LinearMap.range d₁)) d₁.surjective_rangeRestrict
  have hℓ' : ∀ r : R₀, d₁ (ℓ r) = r := fun r =>
    congrArg Subtype.val (LinearMap.congr_fun hℓ r)
  refine Submodule.exists_fg_le_sup_of_fg_map
    (G₁.subtype.dualMap.prod ℓ.dualMap) (IsNoetherian.noetherian _) fun f hf hΦ => ?_
  obtain ⟨hfG, hfℓ⟩ := Prod.mk_eq_zero.1 hΦ
  have hker : ∀ x, d₁ x = 0 → f x = 0 := fun x hx => by
    obtain ⟨g, hg, y, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h₁ (LinearMap.mem_ker.2 hx))
    rw [map_add, show f g = 0 from LinearMap.congr_fun hfG ⟨g, hg⟩,
      show f (d₂ w) = 0 from LinearMap.congr_fun hf w, add_zero]
  let π : C₁ × G₀ →ₗ[R] LinearMap.ker d₀ := (d₁.coprod G₀.subtype).codRestrict _ fun x =>
    LinearMap.mem_ker.2 (by
      rw [LinearMap.coprod_apply, map_add, show d₀ (d₁ x.1) = 0 from LinearMap.congr_fun hd x.1,
        show d₀ (G₀.subtype x.2) = 0 from hG₀d x.2.2, add_zero])
  have hπ : Function.Surjective π := fun z => by
    obtain ⟨g, hg, y, ⟨x, rfl⟩, hz⟩ := Submodule.mem_sup.1 (h₀ z.2)
    exact ⟨(x, ⟨g, hg⟩), Subtype.ext ((add_comm _ _).trans hz)⟩
  have hfac : LinearMap.ker π ≤ LinearMap.ker (f ∘ₗ LinearMap.fst R C₁ G₀) := by
    rintro ⟨x, g⟩ hxg
    have h : d₁ x + (g : C₀) = 0 := congrArg Subtype.val hxg
    let r : R₀ := ⟨g, g.2, ⟨-x, by rw [map_neg, eq_neg_of_add_eq_zero_right h]⟩⟩
    have h1 := hker (x + ℓ r) (by rw [map_add, hℓ']; exact h)
    rw [map_add, show f (ℓ r) = 0 from LinearMap.congr_fun hfℓ r, add_zero] at h1
    exact h1
  let l : LinearMap.ker d₀ →ₗ[R] R := (LinearMap.ker π).liftQ _ hfac ∘ₗ
    (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  obtain ⟨e, he⟩ := d₀.exists_comp_subtype_eq_of_free l
  refine ⟨e, LinearMap.ext fun x => ?_⟩
  have h1 := LinearMap.congr_fun he (π (x, 0))
  have h2 : l (π (x, 0)) = f x := by
    change (LinearMap.ker π).liftQ _ hfac ((π.quotKerEquivOfSurjective hπ).symm (π (x, 0))) = f x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  rw [← h2, ← h1]
  change e (d₁ x) = e (d₁ x + 0)
  rw [add_zero]
