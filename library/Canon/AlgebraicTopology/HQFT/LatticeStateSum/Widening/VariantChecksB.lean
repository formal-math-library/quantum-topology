import Canon.AlgebraicTopology.HQFT.PiSystem
import Canon.AlgebraicTopology.HQFT.Lattice

open Set Topology Topology.CWComplex

universe u v

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π]

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- An earlier form of the definition. The unrenormalized lattice state sum `⟨W⟩_L = Σ_{g ∈ G} ⟨g⟩ ∈ K` of a
closed X-surface `W`: the sum of the §7.3 state sums `⟨g⟩` of a
biangular π-algebra (§7.1 inner product) over the characteristic π-systems on `T`. -/
def XSurface.totalLatticeStateSumOld (h : IsBiangularAlgebra 𝒜) {W : XSurface.{u} X x}
    [CWComplex (univ : Set W.W)] [IsEmpty W.base₀.M] [IsEmpty W.base₁.M] {m : ℕ}
    (P : W.FlagPresentation 0 m 0) (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π) : K :=
  ∑ᶠ (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ)
    (_ : ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints),
    XSurface.latticeStateSum h P φ.toMonoidHom g

/-- The renormalized lattice state sum `(|F_T| / card G) ⟨W⟩_L`, in an earlier form of the
definition, over the biangular state sum. -/
def XSurface.renormalizedLatticeStateSumOld (h : IsBiangularAlgebra 𝒜) {W : XSurface.{u} X x}
    [CWComplex (univ : Set W.W)] [IsEmpty W.base₀.M] [IsEmpty W.base₁.M] {m : ℕ}
    (P : W.FlagPresentation 0 m 0) (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π) : K :=
  (Nat.card (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
      (Subtype.val ⁻¹' W.basepoints)) /
    Nat.card {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ //
      ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints}) •
    XSurface.totalLatticeStateSumOld h P φ

end HQFT

namespace HQFT.LatticeStateSumVariantChecks

/-- As it stood:
Orbit counting: summing `S (γ • b)` over a finite group is summing `S` over the orbit of `b`,
each term `|G| / |orbit|` (the order of the stabilizer) times. -/
theorem sum_smul_eq {G α M : Type*} [Group G] [Fintype G] [MulAction G α] [DecidableEq α]
    [AddCommMonoid M] (b : α) (S : α → M) :
    ∑ γ : G, S (γ • b) = (Fintype.card G / (Finset.univ.image fun γ : G => γ • b).card) •
      ∑ y ∈ Finset.univ.image (fun γ : G => γ • b), S y := by
  have hfib : ∀ y ∈ Finset.univ.image (fun γ : G => γ • b),
      (Finset.univ.filter fun γ : G => γ • b = y).card =
        (Finset.univ.filter fun γ : G => γ • b = b).card := by
    intro y hy
    obtain ⟨γ₀, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.card_equiv (Equiv.mulLeft γ₀⁻¹) fun γ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, mul_smul,
        inv_smul_eq_iff]
  have hcard : Fintype.card G = (Finset.univ.image fun γ : G => γ • b).card *
      (Finset.univ.filter fun γ : G => γ • b = b).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun γ : G => γ • b) Finset.univ,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hpos : 0 < (Finset.univ.image fun γ : G => γ • b).card :=
    Finset.card_pos.2 ⟨b, Finset.mem_image.2 ⟨1, Finset.mem_univ _, one_smul _ _⟩⟩
  calc ∑ γ : G, S (γ • b)
      = ∑ y ∈ Finset.univ.image (fun γ : G => γ • b),
          (Finset.univ.filter fun γ : G => γ • b = y).card • S y :=
        Finset.sum_comp S _
    _ = ∑ y ∈ Finset.univ.image (fun γ : G => γ • b),
          (Finset.univ.filter fun γ : G => γ • b = b).card • S y :=
        Finset.sum_congr rfl fun y hy => by rw [hfib y hy]
    _ = _ := by rw [← Finset.smul_sum, hcard, Nat.mul_div_cancel_left _ hpos]

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π] {X : Type v} [TopologicalSpace X] {x : X}
  (h : IsBiangularAlgebra 𝒜) {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
  [IsEmpty W.base₀.M] [IsEmpty W.base₁.M] {m : ℕ} (P : W.FlagPresentation 0 m 0)
  (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π)

omit [CWComplex (univ : Set W.W)] in
/-- As it stood:
A closed X-surface has no base points, so its CW-decompositions have no base vertices. -/
theorem basepoints_eq_empty : W.basepoints = ∅ := by
  simp only [XCobordism.basepoints, Set.eq_empty_of_isEmpty W.base₀.basepoints,
    Set.eq_empty_of_isEmpty W.base₁.basepoints, Set.image_empty, Set.union_empty]

/-- As it stood:
If `g₀` is the only characteristic π-system, `⟨W⟩_L = ⟨g₀⟩`. -/
theorem totalLatticeStateSum_of_unique_old
    (g₀ : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ)
    (hG : ∀ g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ,
      (∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints) ↔ g = g₀) :
    XSurface.totalLatticeStateSumOld h P φ = XSurface.latticeStateSum h P φ.toMonoidHom g₀ := by
  unfold XSurface.totalLatticeStateSumOld
  refine (finsum_congr fun g => finsum_congr_Prop (propext (hG g)) fun _ => rfl).trans ?_
  exact finsum_cond_eq_left

/-- As it stood:
With no characteristic π-system, `⟨W⟩_L = 0`. This happens exactly when no map sending all
vertices to `x` is homotopic to `W.charMap` (e.g. `W.charMap` leaves the path component of `x`),
which cannot happen in the source, where `X` is connected. -/
theorem totalLatticeStateSum_of_forall_not_old
    (hG : ∀ g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ,
      ¬ ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints) :
    XSurface.totalLatticeStateSumOld h P φ = 0 := by
  unfold XSurface.totalLatticeStateSumOld
  refine finsum_eq_zero_of_forall_eq_zero fun g => ?_
  have : IsEmpty (∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints) :=
    ⟨hG g⟩
  exact finsum_of_isEmpty _

/-- As it stood:
(9.3.a) verbatim: `τ(W) = (|π|^{n_T} / card G) ⟨W⟩_L` with `n_T` the number of vertices of
`T` (a closed X-surface has no base vertices). -/
theorem renormalizedLatticeStateSum_eq_pow_old [Finite (vertices (univ : Set W.W))] :
    XSurface.renormalizedLatticeStateSumOld h P φ =
      (Nat.card π ^ Nat.card (vertices (univ : Set W.W)) /
        Nat.card {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ //
          ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints}) •
        XSurface.totalLatticeStateSumOld h P φ := by
  have hF : Nat.card (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
      (Subtype.val ⁻¹' W.basepoints)) = Nat.card π ^ Nat.card (vertices (univ : Set W.W)) := by
    rw [basepoints_eq_empty, Set.preimage_empty, gaugeGroup, Subgroup.pi_empty, Subgroup.card_top,
      Nat.card_fun, Nat.card_congr φ.toEquiv]
  unfold XSurface.renormalizedLatticeStateSumOld
  rw [hF]

/-- As it stood:
The source's equivalent form: if the characteristic π-systems form the `F_T`-orbit of `g₀`,
then `τ(W) = Σ_{γ ∈ F_T} ⟨γ g₀⟩`. -/
theorem renormalizedLatticeStateSum_eq_sum_gauge_old [Finite π] [Finite (vertices (univ : Set W.W))]
    (g₀ : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ)
    (hG : (fun g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ =>
        (g : OrientedEdge (univ : Set W.W) → (FundamentalGroup X x)ᵐᵒᵖ)) ''
        {g | ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints} =
      MulAction.orbit (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
        (Subtype.val ⁻¹' W.basepoints)) ⇑g₀) :
    XSurface.renormalizedLatticeStateSumOld h P φ =
      ∑ᶠ γ : gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ (Subtype.val ⁻¹' W.basepoints),
        h.stateSum P.toFlagData fun e => φ ((γ • ⇑g₀) (P.edge (.inr (.inl (e, 0))))) := by
  classical
  unfold XSurface.renormalizedLatticeStateSumOld
  set F := gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ (Subtype.val ⁻¹' W.basepoints)
  set b : OrientedEdge (univ : Set W.W) → (FundamentalGroup X x)ᵐᵒᵖ := ⇑g₀
  have : Finite (FundamentalGroup X x)ᵐᵒᵖ := Finite.of_equiv π φ.symm.toEquiv
  let := Fintype.ofFinite F
  have hinj : Function.Injective fun g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ =>
      (g : OrientedEdge (univ : Set W.W) → (FundamentalGroup X x)ᵐᵒᵖ) := DFunLike.coe_injective
  have hOrb : MulAction.orbit F b = ↑(Finset.univ.image fun γ : F => γ • b) := by
    ext y
    simp only [MulAction.mem_orbit_iff, Subtype.exists, Finset.coe_image, Finset.coe_univ,
      image_univ, mem_range]
  have hTotal : XSurface.totalLatticeStateSumOld h P φ =
      ∑ y ∈ Finset.univ.image (fun γ : F => γ • b),
      h.stateSum P.toFlagData fun e => φ (y (P.edge (.inr (.inl (e, 0))))) := by
    unfold XSurface.totalLatticeStateSumOld
    rw [← finsum_mem_coe_finset, ← hOrb, ← hG, finsum_mem_image hinj.injOn]
    rfl
  have hCardG : Nat.card {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ //
      ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints} =
      (Finset.univ.image fun γ : F => γ • b).card := by
    have h1 : Nat.card (MulAction.orbit F b) = (Finset.univ.image fun γ : F => γ • b).card := by
      rw [hOrb]
      exact Nat.card_eq_finsetCard _
    rw [← h1, ← hG, Nat.card_image_of_injective hinj]
    rfl
  rw [hCardG, hTotal, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  exact (sum_smul_eq b fun y => h.stateSum P.toFlagData fun e =>
    φ (y (P.edge (.inr (.inl (e, 0)))))).symm

end HQFT.LatticeStateSumVariantChecks
