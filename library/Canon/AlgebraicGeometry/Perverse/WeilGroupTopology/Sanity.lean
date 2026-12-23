import Canon.AlgebraicGeometry.Perverse.WeilGroupTopology
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

namespace MonoidHom

open FiniteField Polynomial

variable (K : Type*) [Field K] [Fintype K] (Ω : Type*) [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]

variable {K Ω} in
/-- The geometric fundamental group `π₁(X, x) = Ker ρ` is open and closed in the Weil group for
its printed topology. Catches a topology for which the degree is not locally constant, such as
the subspace topology of `G`.
Catalogue: rt-lem-topology-weil-group-scheme-product-topology-geometric-fundam. -/
theorem isClopen_weilTopology_ker {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* Gal(Ω/K)) :
    @IsClopen ρ.weilGroup ρ.weilTopology {σ | ρ (σ : G) = 1} := by
  have key : ∀ σ : (zpowersHom Gal(Ω/K) (geomFrobenius K Ω)).range.comap ρ,
      ρ.weilDegree σ = 1 ↔ ρ (σ : G) = 1 := by
    intro σ
    simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_eq, map_one]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hset : {σ : ρ.weilGroup | ρ (σ : G) = 1} = ρ.weilDegree ⁻¹' {1} := by
    ext σ
    exact (key σ).symm
  have hle : ρ.weilTopology ≤ (⊥ : TopologicalSpace (Multiplicative ℤ)).induced ρ.weilDegree :=
    inf_le_right
  have hopen : ∀ s : Set (Multiplicative ℤ),
      @IsOpen ρ.weilGroup ρ.weilTopology (ρ.weilDegree ⁻¹' s) :=
    fun s => (TopologicalSpace.le_def.mp hle) _ ⟨s, @isOpen_discrete _ ⊥ ⟨rfl⟩ s, rfl⟩
  rw [hset]
  exact ⟨@IsClosed.mk _ ρ.weilTopology _ (hopen {1}ᶜ), hopen _⟩

/-- For `X₀ = Spec F_q` (`ρ = id`) the printed topology on `W(F̄/F_q) = ⟨F⟩ ≅ ℤ` is discrete.
Catches the subspace topology of `Gal(F̄/F_q)` and a topology without the degree.
Catalogue: rt-lem-topology-weil-group-scheme-product-topology-geometric-fundam. -/
theorem weilTopology_id : (MonoidHom.id Gal(Ω/K)).weilTopology = ⊥ := by
  have key : ∀ σ τ : (zpowersHom Gal(Ω/K) (geomFrobenius K Ω)).range.comap
      (MonoidHom.id Gal(Ω/K)), (MonoidHom.id Gal(Ω/K)).weilDegree τ =
        (MonoidHom.id Gal(Ω/K)).weilDegree σ → τ = σ := by
    intro σ τ h
    simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.apply_eq_iff_eq] at h
    exact Subtype.ext (congrArg Subtype.val h)
  refine le_antisymm (le_trans inf_le_right ?_) bot_le
  refine le_of_eq (eq_bot_of_singletons_open fun σ => ?_)
  refine ⟨{(MonoidHom.id Gal(Ω/K)).weilDegree σ}, @isOpen_discrete _ ⊥ ⟨rfl⟩ _, ?_⟩
  ext τ
  constructor
  · intro h
    exact key σ τ h
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    rfl

/-- For `X₀ = Spec F_q` (`ρ = id`) the printed topology of `W(F̄/F_q)` is not the subspace
topology that `W(F̄/F_q)` inherits as a subgroup of `Gal(F̄/F_q)`. Catches the subspace topology
taken for the printed one.
Catalogue: rt-lem-topology-weil-group-scheme-product-topology-geometric-fundam. -/
theorem weilTopology_id_ne_subspace :
    (MonoidHom.id Gal(Ω/K)).weilTopology ≠ instTopologicalSpaceSubtype := by
  intro h
  have hφ : ¬IsOfFinOrder (frobeniusAlgEquivOfAlgebraic K Ω) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    refine Set.infinite_univ (α := Ω) ((finite_setOfPred_isRoot
      (X_pow_card_pow_sub_X_ne_zero Ω (p := Fintype.card K) hn.ne' Fintype.one_lt_card)).subset
      fun x _ => ?_)
    have hx := DFunLike.congr_fun h x
    rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, AlgEquiv.one_apply] at hx
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, Set.mem_ofPred_eq, hx, sub_self]
  have hF : ¬IsOfFinOrder (geomFrobenius K Ω) := by
    rwa [geomFrobenius, isOfFinOrder_inv_iff]
  have : IsAlgClosure K Ω := ⟨‹_›, ‹_›⟩
  have : Finite K := Finite.of_fintype K
  have : PerfectField K := PerfectField.ofFinite
  have : IsSepClosure K Ω := IsSepClosure.of_isAlgClosure_of_perfectField K Ω
  have : IsGalois K Ω := IsSepClosure.isGalois
  have : T2Space Gal(Ω/K) := krullTopology_t2
  have hdisc : DiscreteTopology (MonoidHom.id Gal(Ω/K)).weilGroup :=
    ⟨by rw [← h, weilTopology_id]⟩
  have hclosed : IsClosed ((MonoidHom.id Gal(Ω/K)).weilGroup : Set Gal(Ω/K)) :=
    Subgroup.isClosed_of_discrete
  have : CompactSpace (MonoidHom.id Gal(Ω/K)).weilGroup :=
    isCompact_iff_compactSpace.mp hclosed.isCompact
  have : Finite (MonoidHom.id Gal(Ω/K)).weilGroup := finite_of_compact_of_discrete
  have hmem : geomFrobenius K Ω ∈ (MonoidHom.id Gal(Ω/K)).weilGroup :=
    ⟨Multiplicative.ofAdd 1, by simp⟩
  exact hF ((Subgroup.subtype _).isOfFinOrder
    (isOfFinOrder_of_finite (⟨_, hmem⟩ : (MonoidHom.id Gal(Ω/K)).weilGroup)))

/-- On `F̄₂` the printed topology of `W(F̄₂/F₂)` is not the subspace topology of `Gal(F̄₂/F₂)`.
Catches the subspace topology taken for the printed one.
Catalogue: rt-lem-topology-weil-group-scheme-product-topology-geometric-fundam. -/
theorem weilTopology_id_ne_subspace_zmod_two :
    (MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).weilTopology ≠
      instTopologicalSpaceSubtype :=
  weilTopology_id_ne_subspace _ _

end MonoidHom
