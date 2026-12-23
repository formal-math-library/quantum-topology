/-
Inner tori of periodic exteriors separate.
-/
import Canon.Bridge.Proofs.SmithConjecture.PeriodicExterior
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Topology.CollarHom
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Inner tori of a periodic exterior separate

A torus in the interior with connected complement gives a homomorphism to `ℤ` which counts the
crossings. It kills the peripheral element `m`, so the normal closure of `m ^ p`, which holds the
`p`-th power of every loop; so it is trivial, though some loop crosses once.

## Main results

* `SmithConjecture.IsPeriodicExterior.not_isPreconnected_compl`
-/

open Set Topology NormalSurfaces.TorusUniqueness
open scoped Manifold

namespace SmithConjecture

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : ℕ}

/-- **An inner torus of a periodic exterior separates.** -/
theorem IsPeriodicExterior.not_isPreconnected_compl (h : IsPeriodicExterior M p) {F : Set M}
    (hF : IsInnerTorus F) : ¬ IsPreconnected Fᶜ := by
  intro hpre
  obtain ⟨⟨c, hc, hint, hcF⟩, -⟩ := hF
  obtain ⟨b, a, φ, hφm, hφker⟩ := h.exists_meridian
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (N := M) (𝓡∂ 3)
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let e : C((Circle × Circle) × ℝ, M) := ⟨c, hc.continuous⟩
  have he : IsOpenEmbedding e := hc
  have hwall : e '' (univ ×ˢ {0}) = F := by
    rw [← hcF]
    ext x
    exact ⟨fun ⟨⟨y, s⟩, ⟨_, hs⟩, hx⟩ ↦ ⟨y, by rw [← hx, show s = 0 from hs]; rfl⟩,
      fun ⟨y, hy⟩ ↦ ⟨(y, 0), ⟨trivial, rfl⟩, hy⟩⟩
  have hclosed : IsClosed (e '' (univ ×ˢ {0})) :=
    ((isCompact_univ.prod isCompact_singleton).image e.continuous).isClosed
  have hbd : ∀ x ∈ Canon.manifoldBoundary 3 M, x ∈ Canon.Collar.rest e := fun x hx ⟨z, _, hz⟩ ↦
    hx (hz ▸ hint ⟨z, rfl⟩)
  have hR : IsPathConnected (Canon.Collar.rest e) :=
    hclosed.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨b, hbd b b.2⟩, show IsPreconnected (e '' (univ ×ˢ {0}))ᶜ from hwall.symm ▸ hpre⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hR
  let y₀ : Circle × Circle := (1, 1)
  -- the count of the crossings
  let β : Path (Canon.Collar.level he (neg_ne_zero.2 one_ne_zero) y₀ : Canon.Collar.rest e)
      (Canon.Collar.level he one_ne_zero y₀) := PathConnectedSpace.somePath _ _
  obtain ⟨ρ, hρ, hρt⟩ := Canon.Collar.exists_hom he y₀ β
    hclosed hR (fun U hU x ↦ by
      obtain ⟨N, hN, hl⟩ := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)
        (M := (⟨U, hU⟩ : TopologicalSpace.Opens M)) x
      exact ⟨N, hN, fun a l hla ↦ hl a l (range_subset_iff.2 hla)⟩)
    (1 : _ →* Multiplicative ℤ) (Multiplicative.ofAdd 1) fun _ ↦ by simp
  -- read at the base point on the boundary
  let i : C(Canon.manifoldBoundary 3 M, Canon.Collar.rest e) :=
    ⟨Set.inclusion hbd, continuous_inclusion hbd⟩
  let γ : Path (i b) (Canon.Collar.level he one_ne_zero y₀) := PathConnectedSpace.somePath _ _
  let Φ : FundamentalGroup M (b : M) ≃* FundamentalGroup M (e (y₀, 1)) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map continuous_subtype_val)
  let χ : FundamentalGroup M (b : M) →* Multiplicative ℤ := ρ.comp Φ.toMonoidHom
  have hm : χ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 M, M)) b a) = 1 := by
    induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
    let l' : Path (i b) (i b) := l.map i.continuous
    refine Eq.trans (congrArg ρ ?_)
      (hρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.symm.trans (l'.trans γ)))))
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γ.map continuous_subtype_val).symm.trans
          ((l.map continuous_subtype_val).trans (γ.map continuous_subtype_val)))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γ.symm.trans (l'.trans γ)).map continuous_subtype_val))
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
    rfl
  -- it is trivial
  have hle : φ.ker ≤ χ.ker := by
    rw [hφker]
    refine Subgroup.normalClosure_le_normal fun x hx ↦ ?_
    rw [hx, SetLike.mem_coe, MonoidHom.mem_ker, map_pow, hm, one_pow]
  have hone : ∀ x, χ x = 1 := fun x ↦ by
    have hx : χ x ^ p = 1 := by
      rw [← map_pow]
      refine hle (MonoidHom.mem_ker.2 ?_)
      rw [map_pow]
      exact Multiplicative.toAdd.injective (by simp)
    exact (pow_eq_one_iff_left h.prime.ne_zero).1 hx
  have h1 := hone (Φ.symm (Canon.Collar.crossing he y₀ β))
  simp only [χ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    hρt] at h1
  exact one_ne_zero (ofAdd_eq_one.1 h1)

end SmithConjecture
