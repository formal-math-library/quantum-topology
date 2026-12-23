/-
The piece next to a knot, when it is bounded by one torus.
-/
import Canon.FurtherTheorems.GraphKnot.Proofs.AxisTube
import Canon.FurtherTheorems.GraphKnot.Proofs.Model
import Canon.FurtherTheorems.GraphKnot.Proofs.StandardPair

/-!
# The piece next to the knot in a solid torus

If the piece next to a knot is bounded by one torus, then the torus bounds a solid torus about the
knot, and the knot lies in it as a curve on a torus about the core.

## Main results

* `FurtherTheorems.GraphKnot.IsRoot.exists_tube`
-/

noncomputable section

open Set Topology Metric Function
open Canon Canon.SphereThree
open Manifold3 (SeifertFibration)
open Manifold3.CompressibleTorus

namespace FurtherTheorems.GraphKnot

variable {κ : Type*} {L U : Set SphereThree} {c : κ → Torus × ℝ → SphereThree}
  {V : κ → Set SphereThree}

/-- The frontier of the closed domain next to the knot, if it is bounded by one torus. -/
theorem IsRoot.frontier_closure_subset [Subsingleton κ] (h : IsRoot L U c V) (i : κ) :
    frontier (closure U) ⊆ range fun y => c i (y, 0) := fun x hx => by
  rcases h.mem_closure.1 (isClosed_closure.frontier_subset hx) with hxU | ⟨k, hk⟩
  · exact (hx.2 (interior_maximal subset_closure h.isOpen hxU)).elim
  · exact Subsingleton.elim k i ▸ hk

/-- The domain next to the knot is an open solid torus, if it is bounded by one torus. -/
theorem IsRoot.exists_isOpenEmbedding [Subsingleton κ] (h : IsRoot L U c V) (i : κ) :
    ∃ f : Circle × ℂ → SphereThree, IsOpenEmbedding f ∧ f '' {p | ‖p.2‖ ≤ 1} = closure U ∧
      f '' {p | ‖p.2‖ < 1} = U := by
  have := preconnectedSpace_sphereThree
  obtain ⟨τ, hτ, hτb, hτs⟩ := exists_inner_tube (h.isOpenEmbedding i) (h.isOuterIncompressible i)
  obtain ⟨-, hcl, hfr, -, -⟩ := tube_region hτ
  let n : Torus × ℝ ≃ₜ Torus × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
  have hn : IsOpenEmbedding (c i ∘ n) := (h.isOpenEmbedding i).comp n.isOpenEmbedding
  have hn0 : (fun y => (c i ∘ n) (y, 0)) = fun y => c i (y, 0) := by
    funext y
    simp [n]
  have hUfr := h.frontier_closure_subset i
  have hs1 (p) : (c i ∘ n) p ∈ range τ ↔ 0 ≤ p.2 := (hτs _).trans (by simp [n])
  have hs2 (p) : (c i ∘ n) p ∈ closure U ↔ 0 ≤ p.2 := (h.mem_closure_iff i _).trans (by simp [n])
  have hrτ : range τ = closure U :=
    (subset_of_same_sides hn isClosed_closure (hn0 ▸ hfr.trans hτb.subset) (hn0 ▸ hUfr) hs1
      hs2).antisymm (subset_of_same_sides hn hcl (hn0 ▸ hUfr) (hn0 ▸ hfr.trans hτb.subset) hs2 hs1)
  obtain ⟨f, hf, hτf⟩ := id hτ
  have hf1 : f '' {p | ‖p.2‖ ≤ 1} = closure U := by
    rw [← hrτ]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩), hτf _⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1, q.2), mem_closedBall_zero_iff.1 q.2.2, (hτf q).symm⟩
  have hb (p) (hp : f p ∈ range fun y => c i (y, 0)) : ‖p.2‖ = 1 := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hτb.ge hp
    rw [← hf.injective ((hτf _).symm.trans hy)]
    exact Circle.norm_coe y.2
  refine ⟨f, hf, hf1, Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rcases h.mem_closure.1 (hf1 ▸ mem_image_of_mem f (le_of_lt hp : ‖p.2‖ ≤ 1)) with hxU | ⟨k, hk⟩
    · exact hxU
    · exact ((ne_of_lt hp) (hb p (Subsingleton.elim k i ▸ hk))).elim
  · obtain ⟨p, hp, rfl⟩ := hf1.ge (subset_closure hx)
    refine ⟨p, show ‖p.2‖ < 1 from lt_of_le_of_ne hp fun h1 => ?_, rfl⟩
    have h2 : f p ∈ τ '' range SolidTorus.boundaryMap :=
      ⟨_, ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩), rfl⟩, hτf _⟩
    obtain ⟨y, hy⟩ := hτb.subset h2
    exact h.level_notMem i y ((show c i (y, 0) = f p from hy) ▸ hx)

/-- **One torus about the piece next to the knot.**  Then the torus bounds a solid torus, in which
the knot is a curve on a torus about the core. -/
theorem IsRoot.exists_tube [Subsingleton κ] (h : IsRoot L U c V) (i : κ)
    (hS : Nonempty (SeifertFibration ↥(U \ L))) {f : Circle × ℂ → SphereThree}
    (hf : IsOpenEmbedding f) (hL : L = range fun z => f (z, 0)) :
    ∃ T : Circle × ℂ → SphereThree, IsOpenEmbedding T ∧ T '' {p | ‖p.2‖ ≤ 1} = closure U ∧
      ∃ (a b : ℤ) (u : Circle) (v : ℂ), IsCoprime a b ∧ a ≠ 0 ∧
        L = range fun θ : Circle => T (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * v) := by
  have := Finite.of_subsingleton (α := κ)
  obtain ⟨f₀, hf₀, hf₀c, hf₀U⟩ := h.exists_isOpenEmbedding i
  obtain ⟨j, s, hj, hst⟩ := h.exists_isRefilled_standard hS hf hL
  obtain ⟨Ψ, -⟩ := hj.exists_homeomorph h
  have hun (A : κ → Set SphereThree) : ⋃ k, A k = A i :=
    (iUnion_subset fun k => by rw [Subsingleton.elim k i]).antisymm (subset_iUnion A i)
  have hC : Nonempty (↥(range fun z => s i (z, 0))ᶜ ≃ₜ Circle × ℂ) := by
    let r : ℂ → ℂ := fun w => (Homeomorph.unitBall w : ball (0 : ℂ) 1)
    have hr : IsOpenEmbedding r :=
      isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
    have hk : IsOpenEmbedding fun p : Circle × ℂ => f₀ (p.1, r p.2) :=
      hf₀.comp (IsOpenEmbedding.id.prodMap hr)
    have hkU : (range fun p : Circle × ℂ => f₀ (p.1, r p.2)) = U := by
      rw [← hf₀U]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, rfl⟩
        exact ⟨_, mem_ball_zero_iff.1 (Homeomorph.unitBall p.2).2, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨(p.1, Homeomorph.unitBall.symm ⟨p.2, mem_ball_zero_iff.2 hp⟩), ?_⟩
        simp [r]
    exact ⟨(Homeomorph.setCongr (congrArg compl
      (hun fun k => range fun z => s k (z, 0)))).symm.trans
        (Ψ.symm.trans ((Homeomorph.setCongr hkU).symm.trans hk.toHomeomorph.symm))⟩
  obtain ⟨g, a, b, u, v, hab, ha, hgC, hgD⟩ := exists_standard_pair hC
    (D := j '' (Subtype.val ⁻¹' L)) ((hj.disjoint_image i).mono_left
      (range_subset_iff.2 fun z => mem_range_self _)) (by
    rcases hst with ⟨a, b, hab, ha, hb, ⟨p, hp⟩, hs⟩ | ⟨hL, hs⟩ | ⟨k, hk, ⟨z, hz, hL⟩, -⟩
    · obtain ⟨q, hq⟩ := hs i
      exact Or.inl ⟨a, b, hab, ha, hb, q, p, hq, hp⟩
    · obtain ⟨z, hz, hi⟩ := hs i
      exact Or.inr ⟨z, hz, Or.inr ⟨hL, hi⟩⟩
    · obtain rfl := Subsingleton.elim k i
      exact Or.inr ⟨z, hz, Or.inl ⟨hk, hL⟩⟩)
  -- the closed domain is the standard solid torus
  have hj' := hj.homeomorph_comp g
  obtain ⟨r, Θ, hr, hΘ⟩ := exists_homeomorph_solidTorus (hj'.isOpenEmbedding i) (by
    rw [← hgC, ← range_comp]
    rfl)
  let G : closure U ≃ₜ SolidTorus := hj'.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr
    (hj'.range_eq.trans (congrArg compl (hun fun k => (g ∘ s k) '' {p | ‖p.2‖ < 1})))).trans Θ)
  have hG (x : closure U) (hx : (x : SphereThree) ∈ L) :
      g (j x) = sphereTube ((G x).1, r * ((G x).2 : ℂ)) :=
    hΘ ⟨g (j x), _⟩ fun hx' => disjoint_left.1 (hj'.disjoint_image i) hx' ⟨x, hx, rfl⟩
  -- its parameter extends to an open solid torus
  let σ : SolidTorus → SphereThree := fun q => G.symm q
  have hσr : range σ = closure U := by
    rw [range_comp' Subtype.val, G.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  obtain ⟨T, hTo, hT⟩ := isTube_of_side (h.isOpenEmbedding i) (σ := σ)
    (IsEmbedding.subtypeVal.comp G.symm.isEmbedding)
    (by rw [hσr]; exact h.frontier_closure_subset i)
    fun p => by rw [hσr]; exact h.mem_closure_iff i p
  refine ⟨T, hTo, ?_, a, b, u, (r : ℂ)⁻¹ * v, hab, ha, ?_⟩
  · rw [← hσr]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hT (p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1, q.2), mem_closedBall_zero_iff.1 q.2.2, (hT q).symm⟩
  · have key (θ : Circle) (x : closure U) (hx : (x : SphereThree) ∈ L)
        (h : sphereTube (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * v) = g (j x)) :
        T (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * ((r : ℂ)⁻¹ * v)) = x := by
      have h1 := isOpenEmbedding_sphereTube.injective (h.trans (hG x hx))
      simp only [Prod.mk.injEq] at h1
      have h2 : ((θ ^ b : Circle) : ℂ) * ((r : ℂ)⁻¹ * v) = (G x).2 := by
        rw [mul_left_comm, h1.2, inv_mul_cancel_left₀ (by exact_mod_cast hr.ne')]
      rw [h1.1, h2]
      exact (hT (G x)).symm.trans (congrArg Subtype.val (G.symm_apply_apply x))
    refine Subset.antisymm (fun x hx => ?_) ?_
    · let x' : closure U := ⟨x, subset_closure (h.subset hx)⟩
      obtain ⟨θ, hθ⟩ := hgD.subset ⟨j x', ⟨x', hx, rfl⟩, rfl⟩
      exact ⟨θ, key θ x' hx hθ⟩
    · rintro _ ⟨θ, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, hxθ⟩ := hgD.ge ⟨θ, rfl⟩
      exact mem_of_eq_of_mem (key θ x hx hxθ.symm) hx

end FurtherTheorems.GraphKnot
