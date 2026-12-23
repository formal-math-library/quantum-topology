/-
A side of a torus of a cusp that fills, in coordinates of the cusp adapted to the slope.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.SlopeBridge

/-!
# A filled side in coordinates adapted to its slope

Let a closed set of a manifold have the torus of height two of an embedded cusp as the boundary
along which it fills to the manifold by one solid torus.  In coordinates of the cusp changed by
an integer matrix the solid torus is attached by the standard map `(u₁, u₂) ↦ E (u₁, u₂, 2)`.

## Main results

* `Manifold3.CompressibleTorus.exists_chart_solidTorus`
-/

noncomputable section

open Set Metric Topology Function
open Hyperbolic (CompleteStructure UpperHalfSpace)

namespace Manifold3.CompressibleTorus

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **A filled side in coordinates adapted to its slope.** If a set of `M` fills to `M` along
the image of the torus of height two of a cusp, the cusp has coordinates with the same levels in
which the solid torus is glued by the identity of the torus. -/
theorem exists_chart_solidTorus {M : Type*} [TopologicalSpace M] [T2Space M] (C₀ : S.CuspChart)
    {U : Set X} {Ψ : C(U, M)} (hΨ : Injective Ψ) {Vd : Set M}
    (hmem : ∀ u : Circle × Circle, ∃ h : C₀.E (u.1, u.2, Hyperbolic.rayTwo) ∈ U,
      Ψ ⟨C₀.E (u.1, u.2, Hyperbolic.rayTwo), h⟩ ∈ Vd)
    {j : C(Vd, M)} {c : Unit → Circle → Vd}
    (hfill : Manifold3.IsDehnFillingVia j (fun _ : Unit => Subtype.val ⁻¹'
      (Ψ '' (Subtype.val ⁻¹' (C₀.E '' {q | (q.2.2 : ℝ) = 2})))) c) :
    ∃ (C : S.CuspChart) (k : M → M) (solid : closedBall (0 : ℂ) 1 × Circle → M),
      range C.E = range C₀.E ∧
      (∀ I : Set ℝ, C.E '' {q | (q.2.2 : ℝ) ∈ I} = C₀.E '' {q | (q.2.2 : ℝ) ∈ I}) ∧
      ContinuousOn k Vd ∧ InjOn k Vd ∧ Continuous solid ∧ Injective solid ∧
      (∀ (u : Circle × Circle) (h : C.E (u.1, u.2, Hyperbolic.rayTwo) ∈ U),
        k (Ψ ⟨C.E (u.1, u.2, Hyperbolic.rayTwo), h⟩) =
          solid (Manifold3.torusToSolidTorus u)) ∧
      (∀ x ∈ Vd, k x ∈ range solid →
        x ∈ Ψ '' (Subtype.val ⁻¹' (C.E '' {q | (q.2.2 : ℝ) = 2}))) ∧
      k '' Vd ∪ range solid = univ := by
  obtain ⟨g, hj, hg, -, hcov, hint, hbd, -⟩ := hfill
  choose hU hV using hmem
  let P : Circle × Circle → Vd := fun u =>
    ⟨Ψ ⟨C₀.E (u.1, u.2, Hyperbolic.rayTwo), hU u⟩, hV u⟩
  have hPc : Continuous P :=
    (Ψ.continuous.comp ((C₀.isClosedEmbedding.continuous.comp (by fun_prop)).subtype_mk
      hU)).subtype_mk hV
  have hPi : Injective P := fun a b h => by
    have := Prod.mk.inj (C₀.isClosedEmbedding.injective
      (congrArg Subtype.val (hΨ (congrArg Subtype.val h))))
    exact Prod.ext this.1 (Prod.mk.inj this.2).1
  set T : Set Vd := Subtype.val ⁻¹' (Ψ '' (Subtype.val ⁻¹' (C₀.E '' {q | (q.2.2 : ℝ) = 2})))
  have hPr : range P = T := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨(u.1, u.2, Hyperbolic.rayTwo), rfl, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨⟨u, v, t⟩, ht, hq⟩, hy⟩
      obtain rfl : t = Hyperbolic.rayTwo := Subtype.ext ht
      refine ⟨(u, v), Subtype.ext ?_⟩
      exact (congrArg Ψ (Subtype.ext hq)).trans hy
  have hjP : range (j ∘ P) = j '' T := by rw [range_comp, hPr]
  -- the gluing map in the coordinates of the cusp
  obtain ⟨φ, hφ⟩ : ∃ φ : Circle × Circle ≃ₜ Circle × Circle,
      ∀ p, j (P (φ p)) = g () (Manifold3.torusToSolidTorus p) := by
    obtain ⟨a, ha⟩ := Manifold3.exists_homeomorph_of_range_eq_image
      ((hg ()).isEmbedding.comp Manifold3.isEmbedding_torusToSolidTorus)
      (hj.isEmbedding.comp (hPc.isClosedEmbedding hPi).isEmbedding) (T := univ) (by
        rw [range_comp, Manifold3.range_torusToSolidTorus, hbd (), ← hjP, image_univ])
    exact ⟨a.trans (Homeomorph.Set.univ _), fun p => ha p⟩
  obtain ⟨V, τ, hτ⟩ := exists_monomial_extension φ
  obtain ⟨C, hCr, hClev, hCE⟩ := exists_reparametrised_chart C₀ V
  have hτs : ∀ p, j (P (Torus.monomialHomeo V p)) =
      g () (τ.symm (Manifold3.torusToSolidTorus p)) := fun p => by
    obtain ⟨q, rfl⟩ := (φ.trans (Torus.monomialHomeo V).symm).surjective p
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hφ, ← hτ, Homeomorph.symm_apply_apply]
  have hr : range (g () ∘ τ.symm) = range (g ()) := τ.symm.surjective.range_comp (g ())
  let k : M → M := Function.extend (Subtype.val : ↥Vd → M) j id
  have hk : ∀ y : ↥Vd, k y = j y := fun y => Subtype.val_injective.extend_apply _ _ y
  have hkres : Vd.domRestrict k = j := funext hk
  have himage : k '' Vd = range j := by
    rw [← hkres]
    exact (range_domRestrict k Vd).symm
  refine ⟨C, k, g () ∘ τ.symm, hCr, hClev,
    continuousOn_iff_continuous_domRestrict.2 (hkres ▸ j.continuous),
    injOn_iff_injective.2 (hkres ▸ hj.injective), (hg ()).continuous.comp τ.symm.continuous,
    (hg ()).injective.comp τ.symm.injective, fun u h => ?_, fun x hx hxs => ?_, ?_⟩
  · have e : Ψ ⟨C.E (u.1, u.2, Hyperbolic.rayTwo), h⟩ = (P (Torus.monomialHomeo V u) : M) :=
      congrArg Ψ (Subtype.ext (hCE u Hyperbolic.rayTwo))
    rw [e, hk, hτs]
    rfl
  · rw [hr] at hxs
    obtain ⟨y, hy, hyx⟩ := (hint ()).subset ⟨⟨⟨x, hx⟩, (hk ⟨x, hx⟩).symm⟩, hxs⟩
    rw [hk ⟨x, hx⟩] at hyx
    obtain rfl := hj.injective hyx
    rwa [show {q : Circle × Circle × Ici (1 : ℝ) | (q.2.2 : ℝ) = 2} =
      {q | (q.2.2 : ℝ) ∈ ({2} : Set ℝ)} from rfl, hClev {2}]
  · rw [himage, hr, eq_univ_iff_forall]
    intro y
    rcases (hcov.symm ▸ mem_univ y : y ∈ range j ∪ ⋃ i, range (g i)) with h | h
    · exact .inl h
    · obtain ⟨⟨⟩, hi⟩ := mem_iUnion.1 h
      exact .inr hi

end Manifold3.CompressibleTorus
