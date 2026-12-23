/-
The position of the components of a link with Seifert fibred complement.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Classification
import Canon.FurtherTheorems.GraphKnot.Proofs.SphereCoords

/-!
# Links with Seifert fibred complements, component by component

A link of the 3-sphere with Seifert fibred complement is carried by a homeomorphism of the sphere
to orbits of a linear circle action, or to a ring and its keys.  The classification up to isotopy
(`Manifold3.exists_standard_of_seifertFibration`) speaks of the union of the components; here the
homeomorphism is kept, so that it is known which component goes where.

## Main definitions

* `FurtherTheorems.GraphKnot.linearOrbit a b p`: the orbit of `p` under the circle action
  `θ • (z₁, z₂) = (θ ^ a * z₁, θ ^ b * z₂)`.

## Main results

* `FurtherTheorems.GraphKnot.exists_linearOrbits_or_keyChain`
-/

noncomputable section

open Set Topology Metric
open Canon Canon.SphereThree
open Manifold3 (SeifertFibration)
open scoped Function

namespace FurtherTheorems.GraphKnot

/-- The orbit of the point `p` of the 3-sphere under the circle action
`θ • (z₁, z₂) = (θ ^ a * z₁, θ ^ b * z₂)`. -/
def linearOrbit (a b : ℤ) (p : SphereThree) : Set SphereThree :=
  {y | ∃ θ : Circle, firstCoord y = ((θ ^ a : Circle) : ℂ) * firstCoord p ∧
    secondCoord y = ((θ ^ b : Circle) : ℂ) * secondCoord p}

/-- The position of the components of a link with Seifert fibred complement, for numbered
components. -/
theorem exists_linearOrbits_or_keyChain_fin {n : ℕ} (f : Fin n → Circle × ℂ → SphereThree)
    (hf : ∀ i, IsOpenEmbedding (f i)) (hd : Pairwise (Disjoint on fun i => range (f i)))
    (S : SeifertFibration ↥(⋃ i, range fun w => f i (w, 0))ᶜ) :
    ∃ h : SphereThree ≃ₜ SphereThree,
      (∃ a b : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧
        ∀ i, ∃ p, h '' (range fun w => f i (w, 0)) = linearOrbit a b p) ∨
      ∃ (j : Fin n) (c : Fin n → ℂ), h '' (range fun w => f j (w, 0)) = {y | firstCoord y = 0} ∧
        ∀ i ≠ j, ‖c i‖ < 1 ∧ h '' (range fun w => f i (w, 0)) = {y | secondCoord y = c i} := by
  obtain ⟨g, a, b, hg, hgd, hgK, hab, hgs⟩ := S.exists_linearTubes f hf hd rfl
  have hL : (⋃ i, range fun w => f i (w, 0)) = ⋃ i, range fun w => g i (w, 0) :=
    iUnion_congr fun i => (hgK i).symm
  obtain ⟨S₁, hfib, hmer, -⟩ := S.exists_filling
    ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((hf i).continuous.comp (Continuous.prodMk_left 0))).isClosed).isOpen_compl)
    hg hgd hab (congrArg compl hL) hgs rfl
  simp only [← hgK]
  rcases isEmpty_or_nonempty {i // a i = 0} with hJ | ⟨⟨j₀⟩⟩
  · -- every core is a fibre of a fibration of the sphere
    have hU : (⋃ i ∈ {i | a i = 0}, range fun w => g i (w, 0))ᶜ = (univ : Set SphereThree) :=
      compl_univ_iff.2 (eq_empty_of_forall_notMem fun x hx =>
        let ⟨i, hi, _⟩ := mem_iUnion₂.1 hx
        (hJ.false ⟨i, hi⟩).elim)
    obtain ⟨ψ, hψ⟩ := SeifertFibration.exists_fibreSpace_homeomorph_onePoint hU S₁
    obtain ⟨a', b', hab', ha', hb', h, hh⟩ := SeifertFibration.exists_closedModel hU S₁ ψ hψ
    refine ⟨h, Or.inl ⟨a', b', hab', ha', hb', fun i => ⟨h (g i (1, 0)), ?_⟩⟩⟩
    ext y
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [h.injective.mem_set_image, ← hfib i (fun hi => hJ.false ⟨i, hi⟩) _ ⟨1, rfl⟩ x]
    exact hh _ x
  · -- one meridian core, the others fibres about it
    have : Nonempty {i // a i = 0} := ⟨j₀⟩
    obtain ⟨hsub, hreg, hB⟩ := SeifertFibration.exists_regular_plane_of_meridians
      (fun i : {i // a i = 0} => g i) (fun i => hg i)
      (fun i j hij => hgd fun hh => hij (Subtype.ext hh))
      (congrArg compl (by simp [iUnion_subtype])) S₁ (fun i => hmer i i.2)
    have hJeq : (⋃ i ∈ {i | a i = 0}, range fun w => g i (w, 0)) =
        range fun w => g j₀ (w, 0) := by
      refine Subset.antisymm (iUnion₂_subset fun i hi => ?_) fun y hy => mem_biUnion j₀.2 hy
      rw [show i = j₀.1 from congrArg Subtype.val (Subsingleton.elim (⟨i, hi⟩ : {i // a i = 0}) j₀)]
    obtain ⟨h, hring, hh⟩ := SeifertFibration.exists_meridianModel (hg j₀) (congrArg compl hJeq)
      S₁ (hmer j₀ j₀.2) hreg hB
    have hmemU : ∀ i, a i ≠ 0 → ∀ x ∈ range (fun w => g i (w, 0)),
        x ∈ (⋃ i ∈ {i | a i = 0}, range fun w => g i (w, 0))ᶜ := by
      intro i hi x hx hx'
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
      obtain ⟨w, hw⟩ := hx
      obtain ⟨w', hw'⟩ := hxj
      exact disjoint_left.1 (hgd fun hij : i = j => hi (by rw [hij]; exact hj))
        ⟨(w, 0), hw⟩ ⟨(w', 0), hw'⟩
    have hne : ∀ i, i ≠ j₀.1 → a i ≠ 0 := fun i hi h0 =>
      hi (congrArg Subtype.val (Subsingleton.elim (⟨i, h0⟩ : {i // a i = 0}) j₀))
    refine ⟨h, Or.inr ⟨j₀, fun i => secondCoord (h (g i (1, 0))), hring, fun i hi => ⟨?_, ?_⟩⟩⟩
    · have hns : h (g i (1, 0)) ∉ {y | firstCoord y = 0} := by
        rw [← hring, h.injective.mem_set_image]
        exact fun hx => hmemU i (hne i hi) _ ⟨1, rfl⟩ (hJeq ▸ hx)
      have h1 := norm_sq_firstCoord_add (h (g i (1, 0)))
      have h2 : 0 < ‖firstCoord (h (g i (1, 0)))‖ := norm_pos_iff.2 hns
      rw [← sq_lt_one_iff₀ (norm_nonneg _)]
      nlinarith
    · ext y
      obtain ⟨x, rfl⟩ := h.surjective y
      rw [h.injective.mem_set_image, ← hfib i (hne i hi) _ ⟨1, rfl⟩ x,
        hh _ (hmemU i (hne i hi) _ ⟨1, rfl⟩) x]
      refine ⟨fun hx => hx.2, fun hx => ⟨?_, hx⟩⟩
      rw [hJeq, mem_compl_iff, ← h.injective.mem_set_image, hring]
      intro h0
      have h1 := norm_sq_firstCoord_add (h x)
      rw [show firstCoord (h x) = 0 from h0, norm_zero, zero_pow two_ne_zero, zero_add,
        show secondCoord (h x) = secondCoord (h (g i (1, 0))) from hx] at h1
      have h2 := norm_sq_firstCoord_add (h (g i (1, 0)))
      have h3 : ‖firstCoord (h (g i (1, 0)))‖ = 0 := by nlinarith
      refine hmemU i (hne i hi) _ ⟨1, rfl⟩ ?_
      rw [hJeq, ← h.injective.mem_set_image, hring]
      exact norm_eq_zero.1 h3

/-- **Components of a link with Seifert fibred complement.**  A homeomorphism of the 3-sphere
carries all the components to orbits of one linear circle action, or one component to the circle
`z₁ = 0` and the others to circles on which `z₂` is constant. -/
theorem exists_linearOrbits_or_keyChain {κ : Type*} [Finite κ] (f : κ → Circle × ℂ → SphereThree)
    (hf : ∀ i, IsOpenEmbedding (f i)) (hd : Pairwise (Disjoint on fun i => range (f i)))
    (hS : Nonempty (SeifertFibration ↥(⋃ i, range fun w => f i (w, 0))ᶜ)) :
    ∃ h : SphereThree ≃ₜ SphereThree,
      (∃ a b : ℤ, IsCoprime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧
        ∀ i, ∃ p, h '' (range fun w => f i (w, 0)) = linearOrbit a b p) ∨
      ∃ (j : κ) (c : κ → ℂ), h '' (range fun w => f j (w, 0)) = {y | firstCoord y = 0} ∧
        ∀ i ≠ j, ‖c i‖ < 1 ∧ h '' (range fun w => f i (w, 0)) = {y | secondCoord y = c i} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨S⟩ := hS
  obtain ⟨h, hh⟩ := exists_linearOrbits_or_keyChain_fin (fun k => f (e.symm k)) (fun k => hf _)
    (fun i k hik => hd (e.symm.injective.ne hik)) (S.map (Homeomorph.setCongr (congrArg compl
      (e.symm.surjective.iUnion_comp fun i => range fun w => f i (w, 0)).symm)))
  refine ⟨h, hh.imp (fun ⟨a, b, hab, ha, hb, H⟩ => ⟨a, b, hab, ha, hb, fun i => ?_⟩)
    fun ⟨j, c, hj, H⟩ => ⟨e.symm j, fun i => c (e i), hj, fun i hi => ?_⟩⟩
  · simpa using H (e i)
  · simpa using H (e i) fun h' => hi (by simp [← h'])

end FurtherTheorems.GraphKnot
