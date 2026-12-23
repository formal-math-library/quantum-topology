import Canon.FactorizationHomology.CollarGluing
import Canon.FactorizationHomology.Manifold
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval

/-!
# Invariants of the end of a manifold

An embedding `φ` of an open subset `U` in a Hausdorff space `M` gives a map of one-point
compactifications in the other direction, the *collapse* `OnePoint M → OnePoint U`, which sends
`φ u` to `u` and everything else to infinity.  So an invariant of pointed spaces that is
contravariant, such as the germs at the base point of pointed maps to a fixed space, gives a
covariant invariant of manifolds and open embeddings.

## Main definitions

* `Disproofs.collapse φ`: the collapse of the map `φ`.
* `Disproofs.InfinityTheory n`: a contravariant invariant of one-point compactifications
  that has the properties needed for an excisive functor on manifolds of dimension `n`.
-/

open Set Topology OnePoint unitInterval FactorizationHomology

namespace Disproofs

section Collapse

variable {U M : Type*}

open Classical in
/-- The *collapse* of an injective map `φ : U → M`: the map of one-point compactifications in the
other direction that sends `φ u` to `u` and every other point to infinity. -/
noncomputable def collapse (φ : U → M) (p : OnePoint M) : OnePoint U :=
  if h : ∃ u : U, (φ u : OnePoint M) = p then h.choose else ∞

/-- The collapse of an injective map sends the image of a point to the point. -/
theorem collapse_coe {φ : U → M} (hφ : Function.Injective φ) (u : U) :
    collapse φ (φ u : OnePoint M) = u := by
  have h : ∃ v : U, (φ v : OnePoint M) = φ u := ⟨u, rfl⟩
  rw [collapse, dif_pos h]
  exact congrArg _ (hφ (OnePoint.coe_injective h.choose_spec))

/-- The collapse of a map sends the points that are not in its range to infinity. -/
theorem collapse_of_notMem {φ : U → M} {x : M} (hx : x ∉ range φ) :
    collapse φ (x : OnePoint M) = ∞ :=
  dif_neg fun ⟨u, hu⟩ => hx ⟨u, OnePoint.coe_injective hu⟩

/-- The collapse of a map sends infinity to infinity. -/
@[simp]
theorem collapse_infty (φ : U → M) : collapse φ ∞ = ∞ :=
  dif_neg fun ⟨_, hu⟩ => OnePoint.coe_ne_infty _ hu

/-- The points that the collapse of an injective map sends to a given finite point. -/
theorem collapse_eq_coe_iff {φ : U → M} (hφ : Function.Injective φ) {p : OnePoint M} {u : U} :
    collapse φ p = u ↔ p = φ u := by
  refine ⟨fun h => ?_, fun h => h ▸ collapse_coe hφ u⟩
  by_cases hp : ∃ v : U, (φ v : OnePoint M) = p
  · obtain ⟨v, rfl⟩ := hp
    rw [collapse_coe hφ, OnePoint.coe_eq_coe] at h
    rw [h]
  · rw [collapse, dif_neg hp] at h
    exact absurd h.symm (OnePoint.coe_ne_infty u)

/-- Two maps of one-point compactifications that keep infinity agree when they send the same
finite points to each finite point. -/
theorem onePoint_ext {c c' : OnePoint M → OnePoint U} (h : c ∞ = ∞) (h' : c' ∞ = ∞)
    (hc : ∀ (m : M) (u : U), c m = u ↔ c' m = u) : c = c' := by
  funext p
  induction p using OnePoint.rec with
  | infty => rw [h, h']
  | coe m =>
    by_cases hm : c m = ∞
    · by_contra hne
      obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 fun h'' => hne (hm.trans h''.symm)
      exact OnePoint.coe_ne_infty u (((hc m u).2 hu.symm).symm.trans hm)
    · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hm
      rw [← hu, (hc m u).1 hu.symm]

/-- The collapse of the identity is the identity. -/
theorem collapse_id : collapse (id : M → M) = id :=
  onePoint_ext (collapse_infty _) rfl fun m u => by
    rw [collapse_eq_coe_iff Function.injective_id]
    rfl

/-- The collapse of a composite is the composite of the collapses in the other order. -/
theorem collapse_comp {N : Type*} {φ : U → M} {ψ : M → N} (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) : collapse (ψ ∘ φ) = collapse φ ∘ collapse ψ := by
  refine onePoint_ext (collapse_infty _) (by simp) fun x u => ?_
  rw [collapse_eq_coe_iff (hψ.comp hφ), Function.comp_apply, Function.comp_apply,
    collapse_eq_coe_iff hφ, collapse_eq_coe_iff hψ]

variable [TopologicalSpace U] [TopologicalSpace M]

/-- The collapse of an open embedding in a Hausdorff space is continuous. -/
theorem continuous_collapse [T2Space M] {φ : U → M} (hφ : IsOpenEmbedding φ) :
    Continuous (collapse φ) := by
  refine continuous_def.2 fun s hs => ?_
  by_cases h : ∞ ∈ s
  · -- the complement is the image of a compact set
    have hK := ((OnePoint.isOpen_iff_of_mem h).1 hs).2
    have hc : (collapse φ ⁻¹' s)ᶜ = (↑) '' (φ '' ((↑) ⁻¹' s)ᶜ) := by
      ext p
      simp only [mem_compl_iff, mem_preimage, mem_image, exists_exists_and_eq_and]
      constructor
      · intro hp
        have hp' : collapse φ p ≠ ∞ := fun h' => hp (by rwa [h'])
        obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hp'
        exact ⟨u, fun hu' => hp (by rwa [← hu]),
          ((collapse_eq_coe_iff hφ.injective).1 hu.symm).symm⟩
      · rintro ⟨u, hu, rfl⟩
        rwa [collapse_coe hφ.injective]
    rw [← isClosed_compl_iff, hc, OnePoint.isClosed_image_coe]
    exact ⟨(hK.image hφ.continuous).isClosed, hK.image hφ.continuous⟩
  · -- the preimage is the image of an open set
    have hs' := (OnePoint.isOpen_iff_of_notMem h).1 hs
    have hc : collapse φ ⁻¹' s = (↑) '' (φ '' ((↑) ⁻¹' s)) := by
      ext p
      simp only [mem_preimage, mem_image, exists_exists_and_eq_and]
      constructor
      · intro hp
        have hp' : collapse φ p ≠ ∞ := fun h' => h (by rwa [← h'])
        obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hp'
        exact ⟨u, by rwa [hu], ((collapse_eq_coe_iff hφ.injective).1 hu.symm).symm⟩
      · rintro ⟨u, hu, rfl⟩
        rwa [collapse_coe hφ.injective]
    rw [hc, OnePoint.isOpen_image_coe]
    exact hφ.isOpenMap _ hs'

end Collapse

/-- A set-valued invariant of spaces *at infinity*: a contravariant functor `obj` on one-point
compactifications and continuous maps that keep infinity fixed, which is invariant under
homotopies that keep infinity fixed, turns finite disjoint unions of locally compact spaces into
products, and does not see the removal of the middle level of a collar-gluing of manifolds of
dimension `n`.  The example in mind is the set of homotopy classes of germs at infinity of maps to
a fixed pointed space. -/
structure InfinityTheory (n : ℕ) where
  /-- The value of the invariant on a space. -/
  obj (M : Type) [TopologicalSpace M] : Type
  /-- The map of values given by a map of one-point compactifications. -/
  pull {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (c : C(OnePoint N, OnePoint M))
    (hc : c ∞ = ∞) : obj M → obj N
  /-- The identity map gives the identity. -/
  pull_id {M : Type} [TopologicalSpace M] (x : obj M) : pull (.id _) rfl x = x
  /-- The map of values of a composite. -/
  pull_comp {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (c : C(OnePoint N, OnePoint M)) (hc : c ∞ = ∞) (d : C(OnePoint P, OnePoint N))
    (hd : d ∞ = ∞) (x : obj M) :
    pull (c.comp d) (by simp [hc, hd]) x = pull d hd (pull c hc x)
  /-- The two ends of a homotopy that keeps infinity fixed give the same map of values. -/
  pull_eq_of_homotopy {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (H : C(OnePoint N × I, OnePoint M)) (hH : ∀ t, H (∞, t) = ∞)
    (c₀ c₁ : C(OnePoint N, OnePoint M)) (h₀ : ∀ x, H (x, 0) = c₀ x) (h₁ : ∀ x, H (x, 1) = c₁ x) :
    pull c₀ ((h₀ ∞).symm.trans (hH 0)) = pull c₁ ((h₁ ∞).symm.trans (hH 1))
  /-- The value on a finite disjoint union is the product of the values on its members. -/
  bijective_union {ι : Type} [Finite ι] (M : ι → Type) [∀ i, TopologicalSpace (M i)]
    [∀ i, LocallyCompactSpace (M i)] [∀ i, T2Space (M i)]
    (j : ∀ i, C(OnePoint (M i), OnePoint (Σ i, M i))) (hj : ∀ i, j i ∞ = ∞)
    (_ : ∀ i (x : M i), j i x = ((⟨i, x⟩ : Σ i, M i) : OnePoint (Σ i, M i))) :
    Function.Bijective fun (x : obj (Σ i, M i)) i => pull (j i) (hj i) x
  /-- The middle level of a collar-gluing may be removed. -/
  bijective_collar (M : Mfld.{0} n) (f : C(M, ℝ)) (_ : IsCollarGluing n f)
    (_ : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
    (_ : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
    (_ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (c : C(OnePoint M, OnePoint {x : M // f x ≠ 0})) (hc : c ∞ = ∞)
    (_ : ∀ p, c p = collapse Subtype.val p) :
    Function.Bijective (pull c hc)

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
