import Canon.Bordism.Bend
import Canon.Bordism.HalfProjective
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.LinearAlgebra.SeamRank

/-!
# The number `μ(W₁, W₂)` of two composable bordisms

Values and laws of `BordismB.gluingRank`, the rank of the connecting homomorphism
`H₁(X) → H₀(N)` of the Mayer–Vietoris sequence of a gluing `X` of `W₁ : M → N` and
`W₂ : N → P`.

## Main results

* `BordismB.gluingRank_eq_zero_of_injective_compOut`,
  `BordismB.gluingRank_eq_zero_of_injective_compIn`: the number is `0` when different components
  of the common end lie in different components of one of the two bordisms.
* `BordismB.gluingRank_ofDiffeo_left`, `BordismB.gluingRank_ofDiffeo_right`,
  `BordismB.gluingRank_cylinder_left`, `BordismB.gluingRank_cylinder_right`: the number is `0`
  when one of the two bordisms is a mapping cylinder.
* `BordismB.Equiv.gluingRank_eq`: equivalent bordisms have the same number.
* `BordismB.IsGluing.gluingRank_add_card`: the count of components of a gluing `X` of `W₁` and
  `W₂` along `N`, `μ(W₁, W₂) + b₀(W₁) + b₀(W₂) = b₀(N) + b₀(X)`.
* `BordismB.gluingRank_add_one_of_card_eq_one`: for connected `W₁` and `W₂` and nonempty `N`,
  the number is `b₀(N) - 1`.
* `BordismB.gluingRank_bendIn_cylinder_reverse`: the number is `1` for the two halves of
  `M × S¹`, with `M` connected.
* `BordismB.gluingRank_zigzag`, `BordismB.gluingRank_zigzag_mate`: the number is `0` for the
  gluings of the two zigzag identities of the bent cylinders.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

/-- The seam map on a basis vector: the component `e` of the common end goes to the pair of the
components of the two bordisms that contain it. -/
theorem seamMap_single (W₁ : BordismB M N) (W₂ : BordismB N P)
    (e : ConnectedComponents N.carrier) (a : ℚ) :
    seamMap W₁ W₂ (Finsupp.single e a) =
      (Finsupp.single (W₁.compOut e) a, Finsupp.single (W₂.compIn e) a) := by
  simp [seamMap, LinearMap.prod_apply]

/-- The seam map is the pair of the maps induced on the free modules by the two inclusions of
the components of the common end. -/
theorem seamMap_apply (W₁ : BordismB M N) (W₂ : BordismB N P)
    (c : ConnectedComponents N.carrier →₀ ℚ) :
    seamMap W₁ W₂ c = (Finsupp.mapDomain W₁.compOut c, Finsupp.mapDomain W₂.compIn c) :=
  rfl

/-- The number `μ(W₁, W₂)` is `0` when different components of the common end lie in different
components of the first bordism. -/
theorem gluingRank_eq_zero_of_injective_compOut (W₁ : BordismB M N) (W₂ : BordismB N P)
    (h : Injective W₁.compOut) : gluingRank W₁ W₂ = 0 := by
  have hker : LinearMap.ker (seamMap W₁ W₂) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c hc => ?_
    rw [seamMap_apply, Prod.mk_eq_zero] at hc
    exact Finsupp.mapDomain_injective h (hc.1.trans Finsupp.mapDomain_zero.symm)
  rw [gluingRank, hker, finrank_bot]

/-- The number `μ(W₁, W₂)` is `0` when different components of the common end lie in different
components of the second bordism. -/
theorem gluingRank_eq_zero_of_injective_compIn (W₁ : BordismB M N) (W₂ : BordismB N P)
    (h : Injective W₂.compIn) : gluingRank W₁ W₂ = 0 := by
  have hker : LinearMap.ker (seamMap W₁ W₂) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c hc => ?_
    rw [seamMap_apply, Prod.mk_eq_zero] at hc
    exact Finsupp.mapDomain_injective h (hc.2.trans Finsupp.mapDomain_zero.symm)
  rw [gluingRank, hker, finrank_bot]

/-- Different components of the outgoing end of a mapping cylinder lie in different components
of the cylinder. -/
theorem injective_compOut_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : Injective (ofDiffeo f hf).compOut := by
  intro c c' h
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe c'
  rw [← f.apply_symm_apply y, ← f.apply_symm_apply y', compOut_ofDiffeo, compOut_ofDiffeo] at h
  have h2 := (bijective_compIn_ofDiffeo f hf).1 h
  have h3 := congrArg f.continuous.connectedComponentsMap h2
  simpa [Continuous.connectedComponentsMap_mk] using h3

/-- Gluing a mapping cylinder to the incoming end: the number `μ` is `0`. -/
theorem gluingRank_ofDiffeo_left (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (W : BordismB N P) :
    gluingRank (ofDiffeo f hf) W = 0 :=
  gluingRank_eq_zero_of_injective_compOut _ _ (injective_compOut_ofDiffeo f hf)

/-- Gluing a mapping cylinder to the outgoing end: the number `μ` is `0`. -/
theorem gluingRank_ofDiffeo_right (W : BordismB M N) (f : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hf : N.orientation.Preserves P.orientation f) : gluingRank W (ofDiffeo f hf) = 0 :=
  gluingRank_eq_zero_of_injective_compIn _ _ (bijective_compIn_ofDiffeo f hf).1

/-- Gluing the cylinder to the incoming end: the number `μ` is `0`. -/
theorem gluingRank_cylinder_left (W : BordismB M N) : gluingRank (cylinder M) W = 0 :=
  gluingRank_ofDiffeo_left (Diffeomorph.refl (𝓡 m) M.carrier ∞) (preserves_refl M) W

/-- Gluing the cylinder to the outgoing end: the number `μ` is `0`. -/
theorem gluingRank_cylinder_right (W : BordismB M N) : gluingRank W (cylinder N) = 0 :=
  gluingRank_ofDiffeo_right W (Diffeomorph.refl (𝓡 m) N.carrier ∞) (preserves_refl N)

/-- Equivalent bordisms have the same number `μ`. -/
theorem Equiv.gluingRank_eq {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P} (h₁ : W₁.Equiv W₁')
    (h₂ : W₂.Equiv W₂') : gluingRank W₁ W₂ = gluingRank W₁' W₂' := by
  obtain ⟨ψ₁, -, hout⟩ := h₁.exists_homeomorph
  obtain ⟨ψ₂, hin, -⟩ := h₂.exists_homeomorph
  have e₁ : ∀ e, W₁'.compOut e = ψ₁.connectedComponentsEquiv (W₁.compOut e) := fun e => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe e
    rw [compOut_mk, compOut_mk, Homeomorph.connectedComponentsEquiv_mk]
    exact congrArg _ (hout y).symm
  have e₂ : ∀ e, W₂'.compIn e = ψ₂.connectedComponentsEquiv (W₂.compIn e) := fun e => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe e
    rw [compIn_mk, compIn_mk, Homeomorph.connectedComponentsEquiv_mk]
    exact congrArg _ (hin y).symm
  have hcomp : seamMap W₁' W₂' =
      ((Finsupp.domLCongr ψ₁.connectedComponentsEquiv).prodCongr
        (Finsupp.domLCongr ψ₂.connectedComponentsEquiv) :
          ((ConnectedComponents W₁.carrier →₀ ℚ) × (ConnectedComponents W₂.carrier →₀ ℚ)) ≃ₗ[ℚ]
            _).toLinearMap ∘ₗ seamMap W₁ W₂ := by
    refine Finsupp.lhom_ext fun e a => ?_
    rw [seamMap_single, LinearMap.comp_apply, seamMap_single, e₁, e₂]
    simp
  rw [gluingRank, gluingRank, hcomp, LinearEquiv.ker_comp]

/-- The count of the components of a gluing `X` of `W₁` and `W₂` along `N`, from the exactness
of the end of the Mayer–Vietoris sequence: `μ(W₁, W₂) + b₀(W₁) + b₀(W₂) = b₀(N) + b₀(X)`. -/
theorem IsGluing.gluingRank_add_card {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    gluingRank W₁ W₂ + Fintype.card (ConnectedComponents W₁.carrier) +
        Fintype.card (ConnectedComponents W₂.carrier) =
      Fintype.card (ConnectedComponents N.carrier) +
        Fintype.card (ConnectedComponents X.carrier) :=
  Finsupp.finrank_ker_prod_lmapDomain_add_card W₁.compOut W₂.compIn h.compMap
    h.compMap_surjective h.compMap_edge h.eqvGen_of_compMap_eq

/-- Equivalent bordisms have the same number of components. -/
theorem Equiv.card_connectedComponents_eq {W W' : BordismB M N} (h : W.Equiv W') :
    Fintype.card (ConnectedComponents W.carrier) =
      Fintype.card (ConnectedComponents W'.carrier) := by
  obtain ⟨ψ, -, -⟩ := h.exists_homeomorph
  exact Fintype.card_congr ψ.connectedComponentsEquiv

/-- A mapping cylinder has as many components as its incoming end. -/
theorem card_connectedComponents_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    Fintype.card (ConnectedComponents (ofDiffeo f hf).carrier) =
      Fintype.card (ConnectedComponents M.carrier) :=
  (Fintype.card_of_bijective (bijective_compIn_ofDiffeo f hf)).symm

/-- The cylinder over `M` has as many components as `M`. -/
theorem card_connectedComponents_cylinder (M : ClosedOrientedManifold m) :
    Fintype.card (ConnectedComponents (cylinder M).carrier) =
      Fintype.card (ConnectedComponents M.carrier) :=
  card_connectedComponents_ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) (preserves_refl M)

/-- The number of components of a disjoint union of bordisms is the sum of the numbers of
components. -/
theorem card_connectedComponents_carrier_sum (W : BordismB M N) (W' : BordismB M' N') :
    Fintype.card (ConnectedComponents (W.sum W').carrier) =
      Fintype.card (ConnectedComponents W.carrier) +
        Fintype.card (ConnectedComponents W'.carrier) :=
  (Fintype.card_congr (α := ConnectedComponents (W.sum W').carrier)
    (ConnectedComponents.equivSum W.carrier W'.carrier)).trans Fintype.card_sum

/-- The number of components of a disjoint union of closed manifolds is the sum of the numbers
of components. -/
theorem ClosedOrientedManifold.card_connectedComponents_sum (M M' : ClosedOrientedManifold m) :
    Fintype.card (ConnectedComponents (M.sum M').carrier) =
      Fintype.card (ConnectedComponents M.carrier) +
        Fintype.card (ConnectedComponents M'.carrier) :=
  (Fintype.card_congr (α := ConnectedComponents (M.sum M').carrier)
    (ConnectedComponents.equivSum M.carrier M'.carrier)).trans Fintype.card_sum

/-- A bordism with its incoming end bent to the outgoing side has the same components. -/
theorem card_connectedComponents_bendIn (W : BordismB M N) :
    Fintype.card (ConnectedComponents W.bendIn.carrier) =
      Fintype.card (ConnectedComponents W.carrier) :=
  rfl

/-- The reversed bordism has the same components. -/
theorem card_connectedComponents_reverse (W : BordismB M N) :
    Fintype.card (ConnectedComponents W.reverse.carrier) =
      Fintype.card (ConnectedComponents W.carrier) :=
  rfl

/-- The empty manifold has no component. -/
theorem ClosedOrientedManifold.card_connectedComponents_empty (m : ℕ) :
    Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty m).carrier) = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun c => by
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c
    exact isEmptyElim y⟩

/-- A connected closed manifold has one component. -/
theorem ClosedOrientedManifold.card_connectedComponents_eq_one (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] : Fintype.card (ConnectedComponents M.carrier) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨ConnectedComponents.mk (Classical.arbitrary M.carrier),
    fun _ => Subsingleton.elim _ _⟩

/-- The number `μ` of the reversed gluing, of `W₂` reversed and `W₁` reversed, is the number
`μ(W₁, W₂)`. -/
theorem gluingRank_reverse (W₁ : BordismB M N) (W₂ : BordismB N P) :
    gluingRank W₂.reverse W₁.reverse = gluingRank W₁ W₂ := by
  have h : LinearMap.ker (seamMap W₂.reverse W₁.reverse) = LinearMap.ker (seamMap W₁ W₂) := by
    simp only [seamMap, LinearMap.ker_prod]
    exact inf_comm _ _
  rw [gluingRank, gluingRank, h]

/-- The number `μ(W₁, W₂)` is not `0` when two different components of the common end lie in
the same component of `W₁` and in the same component of `W₂`. -/
theorem gluingRank_ne_zero (W₁ : BordismB M N) (W₂ : BordismB N P)
    {e e' : ConnectedComponents N.carrier} (hne : e ≠ e') (h₁ : W₁.compOut e = W₁.compOut e')
    (h₂ : W₂.compIn e = W₂.compIn e') : gluingRank W₁ W₂ ≠ 0 := by
  intro h0
  have hmem : Finsupp.single e (1 : ℚ) - Finsupp.single e' 1 ∈
      LinearMap.ker (seamMap W₁ W₂) := by
    rw [LinearMap.mem_ker, map_sub, seamMap_single, seamMap_single, h₁, h₂, sub_self]
  rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hne (Finsupp.single_left_injective one_ne_zero hmem)

/-- For connected bordisms `W₁` and `W₂` with a nonempty common end `N`, the number
`μ(W₁, W₂)` is `b₀(N) - 1`. -/
theorem gluingRank_add_one_of_card_eq_one (W₁ : BordismB M N) (W₂ : BordismB N P)
    [Nonempty N.carrier] (h₁ : Fintype.card (ConnectedComponents W₁.carrier) = 1)
    (h₂ : Fintype.card (ConnectedComponents W₂.carrier) = 1) :
    gluingRank W₁ W₂ + 1 = Fintype.card (ConnectedComponents N.carrier) := by
  have h := (isGluing_glue W₁ W₂).gluingRank_add_card
  have hX : Fintype.card (ConnectedComponents (glue W₁ W₂).carrier) = 1 := by
    obtain ⟨y⟩ := ‹Nonempty N.carrier›
    refine Fintype.card_eq_one_iff.2 ⟨(isGluing_glue W₁ W₂).compMap
      (Sum.inl (W₁.compOut (ConnectedComponents.mk y))), fun c => ?_⟩
    obtain ⟨v, rfl⟩ := (isGluing_glue W₁ W₂).compMap_surjective c
    rcases v with u | v
    · rw [Fintype.card_le_one_iff.1 h₁.le u (W₁.compOut (ConnectedComponents.mk y))]
    · rw [(isGluing_glue W₁ W₂).compMap_edge,
        Fintype.card_le_one_iff.1 h₂.le v (W₂.compIn (ConnectedComponents.mk y))]
  omega

/-- For a connected closed manifold `M`, the cylinder over `M` with both ends outgoing and its
reverse, whose gluing is `M × S¹`: the number `μ` is `1`. -/
theorem gluingRank_bendIn_cylinder_reverse (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] :
    gluingRank (cylinder M).bendIn (cylinder M).bendIn.reverse = 1 := by
  have : Nonempty (M.sum M.reverse).carrier := ⟨Sum.inl (Classical.arbitrary M.carrier)⟩
  have : ConnectedSpace M.reverse.carrier := ‹ConnectedSpace M.carrier›
  have hc : Fintype.card (ConnectedComponents (cylinder M).bendIn.carrier) = 1 :=
    (card_connectedComponents_cylinder M).trans M.card_connectedComponents_eq_one
  have h := gluingRank_add_one_of_card_eq_one (cylinder M).bendIn (cylinder M).bendIn.reverse
    hc hc
  rw [ClosedOrientedManifold.card_connectedComponents_sum, M.card_connectedComponents_eq_one,
    M.reverse.card_connectedComponents_eq_one] at h
  omega

/-- The sphere `S²` is connected. -/
instance ClosedOrientedManifold.connectedSpace_sphere_two :
    ConnectedSpace (ClosedOrientedManifold.sphere 2).carrier := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp only [Fintype.card_fin]
    exact_mod_cast (by norm_num : 1 < 3)
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)

section Zigzag

open ClosedOrientedManifold

/-- The gluing of the first zigzag identity of the bent cylinders has `μ = 0`. -/
theorem gluingRank_zigzag (M : ClosedOrientedManifold m) :
    gluingRank (((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
        (preserves_sumAssoc M M.reverse M)) ((cylinder M).sum (cylinder M).bendOut) = 0 := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_zigzag_cylinder M
  have hc := h.gluingRank_add_card
  have h1 : Fintype.card (ConnectedComponents (((cylinder M).bendIn.sum (cylinder M)).relabelOut
      (sumAssoc M M.reverse M) (preserves_sumAssoc M M.reverse M)).carrier) =
      Fintype.card (ConnectedComponents M.carrier) + Fintype.card (ConnectedComponents M.carrier) :=
    (card_connectedComponents_carrier_sum (cylinder M).bendIn (cylinder M)).trans (by
      rw [card_connectedComponents_bendIn, card_connectedComponents_cylinder])
  have h2 : Fintype.card (ConnectedComponents ((cylinder M).sum (cylinder M).bendOut).carrier) =
      Fintype.card (ConnectedComponents M.carrier) + Fintype.card (ConnectedComponents M.carrier) :=
    (card_connectedComponents_carrier_sum (cylinder M) (cylinder M).bendOut).trans (by
      rw [card_connectedComponents_cylinder]
      congr 1
      exact card_connectedComponents_cylinder M)
  have h3 : Fintype.card (ConnectedComponents (M.sum (M.reverse.sum M)).carrier) =
      Fintype.card (ConnectedComponents M.carrier) + (Fintype.card (ConnectedComponents M.carrier) +
        Fintype.card (ConnectedComponents M.carrier)) := by
    rw [ClosedOrientedManifold.card_connectedComponents_sum,
      ClosedOrientedManifold.card_connectedComponents_sum]
    rfl
  have h4 : Fintype.card (ConnectedComponents (((cylinder M).relabelIn (emptySum M)
      (preserves_emptySum M)).relabelOut (sumEmpty M).symm
      (preserves_symm (sumEmpty M) (preserves_sumEmpty M))).carrier) =
      Fintype.card (ConnectedComponents M.carrier) := card_connectedComponents_cylinder M
  omega

/-- The gluing of the second zigzag identity of the bent cylinders has `μ = 0`. -/
theorem gluingRank_zigzag_mate (M : ClosedOrientedManifold m) :
    gluingRank (((cylinder M.reverse).sum (cylinder M).bendIn).relabelOut
        (sumAssoc M.reverse M M.reverse).symm (preserves_sumAssoc_symm M.reverse M M.reverse))
      ((cylinder M).bendOut.sum (cylinder M.reverse)) = 0 := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_zigzag_mate_cylinder M
  have hc := h.gluingRank_add_card
  have hr : Fintype.card (ConnectedComponents M.reverse.carrier) =
      Fintype.card (ConnectedComponents M.carrier) := rfl
  have h1 : Fintype.card (ConnectedComponents (((cylinder M.reverse).sum
      (cylinder M).bendIn).relabelOut (sumAssoc M.reverse M M.reverse).symm
      (preserves_sumAssoc_symm M.reverse M M.reverse)).carrier) =
      Fintype.card (ConnectedComponents M.carrier) + Fintype.card (ConnectedComponents M.carrier) :=
    (card_connectedComponents_carrier_sum (cylinder M.reverse) (cylinder M).bendIn).trans (by
      rw [card_connectedComponents_bendIn, card_connectedComponents_cylinder,
        card_connectedComponents_cylinder, hr])
  have h2 : Fintype.card (ConnectedComponents ((cylinder M).bendOut.sum
      (cylinder M.reverse)).carrier) =
      Fintype.card (ConnectedComponents M.carrier) + Fintype.card (ConnectedComponents M.carrier) :=
    (card_connectedComponents_carrier_sum (cylinder M).bendOut (cylinder M.reverse)).trans (by
      rw [card_connectedComponents_cylinder, hr]
      congr 1
      exact card_connectedComponents_cylinder M)
  have h3 : Fintype.card (ConnectedComponents ((M.reverse.sum M).sum M.reverse).carrier) =
      Fintype.card (ConnectedComponents M.carrier) + Fintype.card (ConnectedComponents M.carrier) +
        Fintype.card (ConnectedComponents M.carrier) := by
    rw [ClosedOrientedManifold.card_connectedComponents_sum,
      ClosedOrientedManifold.card_connectedComponents_sum, hr]
  have h4 : Fintype.card (ConnectedComponents (((cylinder M.reverse).relabelIn
      (sumEmpty M.reverse) (preserves_sumEmpty M.reverse)).relabelOut (emptySum M.reverse).symm
      (preserves_symm (emptySum M.reverse) (preserves_emptySum M.reverse))).carrier) =
      Fintype.card (ConnectedComponents M.carrier) :=
    (card_connectedComponents_cylinder M.reverse).trans hr
  omega

end Zigzag

end BordismB
