import Canon.AlgebraicTopology.Spectrum.LMS.Universe
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant.Sanity
import Canon.Lemmas.Topology.UniverseComparison
import Canon.Topology.GUniverse.IndexingSequence
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere

universe w w' u u'

open Module

noncomputable section

namespace CoordinateFree.LMSUniverseSanity

open GUniverse EquivariantSanity

variable {G : Type w} [Group G] [TopologicalSpace G] {H : Type w'} [Group H] [TopologicalSpace H]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- `ℝ^∞` with the trivial action has a trivial summand, `ℝ^∞` itself (fails for conditions no
countable universe satisfies).
Catalogue: ht-def-g-universe. -/
theorem nonempty_trivialSummand_trivialUniverse : Nonempty (trivialUniverse G).TrivialSummand :=
  ⟨{ carrier := ⊤
     act_eq := fun _ _ _ => rfl
     rank_eq := by rw [rank_top]; exact isUniverse_realInfty.rank_eq_aleph0 }⟩

/-- A trivial summand is infinite-dimensional (fails if only a trivial line is required).
Catalogue: ht-def-g-universe. -/
theorem TrivialSummand.not_finiteDimensional {𝒰 : GUniverse G U} (T : 𝒰.TrivialSummand) :
    ¬ FiniteDimensional ℝ T.carrier := fun _ =>
  (Module.rank_lt_aleph0 ℝ T.carrier).ne T.rank_eq

/-- If `g u ≠ u` for some `u`, all of `U` is not a trivial summand (fails if pointwise
fixedness is dropped).
Catalogue: ht-def-g-universe. -/
theorem TrivialSummand.carrier_ne_top {𝒰 : GUniverse G U} (T : 𝒰.TrivialSummand) {g : G} {u : U}
    (hu : 𝒰.act g u ≠ u) : T.carrier ≠ ⊤ := fun h =>
  hu (T.act_eq g u (h ▸ Submodule.mem_top))

/-- Every finite-dimensional subspace lies in some `Aₙ` of an indexing sequence (fails without
`⋃ Aₙ = U`).
Catalogue: ht-def-indexing-sequence-in-a-g-universe. -/
theorem IndexingSequence.exists_le {𝒰 : GUniverse G U} (s : 𝒰.IndexingSequence)
    (W : Submodule ℝ U) (hW : FiniteDimensional ℝ W) : ∃ n, W ≤ s.space n := by
  have hc := (Submodule.fg_iff_compact W).1 ((Submodule.fg_iff_finiteDimensional W).2 hW)
  rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at hc
  have hsup : W ≤ sSup (Set.range s.space) := fun w _ => by
    obtain ⟨n, hn⟩ := s.exists_mem w
    exact (le_sSup ⟨n, rfl⟩ : s.space n ≤ sSup (Set.range s.space)) hn
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hc (Set.range s.space) (Set.range_nonempty _)
    (directedOn_range.2 s.monotone_space.directed_le) hsup
  exact ⟨n, hn⟩

/-- The first space `A₀` of an indexing sequence has dimension `0` (fails for sequences starting
at an arbitrary indexing space).
Catalogue: ht-def-indexing-sequence-in-a-g-universe. -/
theorem IndexingSequence.finrank_space_zero {𝒰 : GUniverse G U} (s : 𝒰.IndexingSequence) :
    finrank ℝ (s.space 0) = 0 := by
  rw [s.space_zero]
  exact finrank_bot ℝ U

/-- Every indexing set contains the zero space `{0}` (fails for Rezk's cofinality condition or a
sequence required only from `A₁` on).
Catalogue: ht-def-indexing-set-in-a-g-universe. -/
theorem IndexingSet.bot_mem {𝒰 : GUniverse G U} (𝒜 : 𝒰.IndexingSet) :
    (⊥ : Submodule ℝ U) ∈ 𝒜.carrier :=
  let ⟨s, hs⟩ := 𝒜.exists_indexingSequence
  s.space_zero ▸ hs 0

/-- An indexing set is cofinal: every finite-dimensional subspace lies in a member (agreement with
`CoordinateFree.IndexingSet`; fails without `⋃ Aₙ = U`).
Catalogue: ht-def-indexing-set-in-a-g-universe. -/
theorem IndexingSet.exists_le {𝒰 : GUniverse G U} (𝒜 : 𝒰.IndexingSet) (W : Submodule ℝ U)
    (hW : FiniteDimensional ℝ W) : ∃ V ∈ 𝒜.carrier, W ≤ V :=
  let ⟨s, hs⟩ := 𝒜.exists_indexingSequence
  let ⟨n, hn⟩ := IndexingSequence.exists_le s W hW
  ⟨_, hs n, hn⟩

/-- The standard indexing set is the largest indexing set (fails if it is a single chosen
indexing sequence).
Catalogue: ht-def-standard-indexing-set-in-a-g-universe. -/
theorem subset_standardIndexingSet {𝒰 : GUniverse G U} (𝒜 : 𝒰.IndexingSet) :
    𝒜.carrier ⊆ 𝒰.standardIndexingSet.carrier :=
  𝒜.subset_indexingSet

/-- In `ℝ^∞` with the trivial action every finite-dimensional subspace is in the standard
indexing set (fails if it is a single chosen indexing sequence).
Catalogue: ht-def-standard-indexing-set-in-a-g-universe. -/
theorem mem_standardIndexingSet_trivialUniverse (W : Submodule ℝ realInfty)
    (hW : FiniteDimensional ℝ W) : W ∈ (trivialUniverse G).standardIndexingSet.carrier :=
  ⟨hW, fun _ _ hv => hv⟩

/-- `h ∈ H` acts on `α^*U` as `α(h)` acts on `U` (fails for the trivial action).
Catalogue: ht-not-restriction-functor. -/
theorem restrict_act_apply (𝒰 : GUniverse G U) (α : H →ₜ* G) (h : H) (u : U) :
    (𝒰.restrict α).act h u = 𝒰.act (α h) u :=
  rfl

/-- Restricting a nontrivial universe along the identity gives a nontrivial universe (fails for
the trivial action).
Catalogue: ht-not-restriction-functor. -/
theorem not_isTrivial_restrict_id (𝒰 : GUniverse G U) (h : ¬ 𝒰.IsTrivial) :
    ¬ (𝒰.restrict (ContinuousMonoidHom.id G)).IsTrivial := fun h' =>
  h fun g u => h' g u

/-- The restriction of an indexing set consists of `G`-indexing spaces: `α^*` adds none (fails if
`α^*𝒜` is all indexing spaces of `α^*U`).
Catalogue: ht-not-restriction-functor. -/
theorem IndexingSet.restrict_carrier_subset {𝒰 : GUniverse G U} (𝒜 : 𝒰.IndexingSet)
    (α : H →ₜ* G) : (𝒜.restrict α).carrier ⊆ 𝒰.indexingSet.carrier :=
  𝒜.subset_indexingSet

/-- Restricting an indexing set along the identity does not change it (fails if `α^*𝒜` is all
indexing spaces of `α^*U`).
Catalogue: ht-not-restriction-functor. -/
theorem IndexingSet.restrict_id_carrier {𝒰 : GUniverse G U} (𝒜 : 𝒰.IndexingSet) :
    (𝒜.restrict (ContinuousMonoidHom.id G)).carrier = 𝒜.carrier :=
  rfl

/-- Two universes on one space whose actions agree on `K` give `K ∈ 𝒥(U, U')`, by the identity
(fails if `G`-equivariance is required).
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem mem_isometryFamily_of_act_eq (𝒰 𝒰' : GUniverse G U) (K : ClosedSubgroup G)
    (h : ∀ g ∈ K, 𝒰.act g = 𝒰'.act g) : K ∈ 𝒰.isometryFamily 𝒰' :=
  ⟨LinearIsometry.id, fun g hg u => by simp [h g hg]⟩

/-- If `U` is trivial and `K` moves a vector of `U'`, then `K ∉ ℋ(U, U')` (fails if `ℋ` only
asks for a `K`-isometry).
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem not_mem_isoFamily_of_isTrivial {𝒰 : GUniverse G U} {𝒰' : GUniverse G U'}
    (h𝒰 : 𝒰.IsTrivial) {K : ClosedSubgroup G} {g : G} (hg : g ∈ K) {u : U'}
    (hu : 𝒰'.act g u ≠ u) : K ∉ 𝒰.isoFamily 𝒰' := fun ⟨e, he⟩ => hu (by
  have := he g hg (e.symm u)
  rw [h𝒰, LinearIsometryEquiv.apply_symm_apply, eq_comm] at this
  exact this)

/-- `ℋ(U, U') ⊆ 𝒥(U, U')`.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem isoFamily_subset_isometryFamily (𝒰 : GUniverse G U) (𝒰' : GUniverse G U') :
    𝒰.isoFamily 𝒰' ⊆ 𝒰.isometryFamily 𝒰' := fun _ ⟨e, he⟩ =>
  ⟨e.toLinearIsometry, fun g hg u => he g hg u⟩

/-- `𝒥(U, U')` is closed under passage to closed subgroups.
Catalogue: ht-def-the-families-u-u-and-u-u-associated-to-a-pair-of-g-universes. -/
theorem mem_isometryFamily_of_le {𝒰 : GUniverse G U} {𝒰' : GUniverse G U'}
    {K K' : ClosedSubgroup G} (hle : K ≤ K') (hK : K' ∈ 𝒰.isometryFamily 𝒰') :
    K ∈ 𝒰.isometryFamily 𝒰' :=
  let ⟨f, hf⟩ := hK
  ⟨f, fun g hg => hf g (hle hg)⟩

/-- `V` with the trivial action of `G₀`. -/
def trivRep (G₀ : Type) [Group G₀] [TopologicalSpace G₀] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : GInnerProductSpace.{0, 0} G₀ where
  carrier := V
  act := 1
  continuous_act _ := continuous_const

/-- `S^0` (`V = 0`) has exactly two points, `0` and `∞` (fails for `S^V = V`).
Catalogue: ht-def-representation-sphere. -/
theorem sphere_zero_two_points (G₀ : Type) [Group G₀] [TopologicalSpace G₀] :
    ∃ x y : (trivRep G₀ (EuclideanSpace ℝ (Fin 0))).sphere.right.obj.V,
      x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  refine ⟨((0 : EuclideanSpace ℝ (Fin 0)) : OnePoint (EuclideanSpace ℝ (Fin 0))),
    OnePoint.infty, OnePoint.coe_ne_infty _, fun z => ?_⟩
  induction (z : OnePoint (EuclideanSpace ℝ (Fin 0))) using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z => exact Or.inl (congrArg OnePoint.some
    (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))

/-- `S^ℝ` for the trivial line is homeomorphic to the circle `S¹ ⊆ ℝ²` (fails for an unreduced
or doubled construction).
Catalogue: ht-def-representation-sphere. -/
theorem sphere_trivial_line_homeomorph_circle (G₀ : Type) [Group G₀] [TopologicalSpace G₀] :
    Nonempty ((trivRep G₀ ℝ).sphere.right.obj.V ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (V := ℝ) (by simp)⟩

/-- `S^V` is based at `∞` (fails for `S^V` based at `0`).
Catalogue: ht-def-representation-sphere. -/
theorem sphere_pt_eq_infty (G₀ : Type) [Group G₀] [TopologicalSpace G₀] :
    ContAction.Based.pt (trivRep G₀ ℝ).sphere = (OnePoint.infty : OnePoint ℝ) :=
  rfl

/-- The sign action of `ℤˣ` on `ℝ`, `u x = u x` (`-1` acts by `x ↦ -x`). -/
def signLineAct : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun u := if (u : ℤ) = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun x => ?_ <;> simp [LinearIsometryEquiv.coe_mul]

/-- `u ∈ ℤˣ` acts on the sign line by multiplication by `u`. -/
theorem signLineAct_apply (u : ℤˣ) (x : ℝ) : signLineAct u x = ((u : ℤ) : ℝ) * x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signLineAct]

/-- The sign representation `σ` of `ℤˣ` on `ℝ`. -/
def signRep : GInnerProductSpace.{0, 0} ℤˣ where
  carrier := ℝ
  act := signLineAct
  continuous_act _ := continuous_of_discreteTopology

open CategoryTheory in
/-- `-1 ∈ ℤˣ` does not act on `S^σ` by the identity: it sends `1` to `-1` (fails if `S^V` is given
the trivial `G`-action, ignoring the action on `V`).
Catalogue: ht-def-representation-sphere. -/
theorem sphere_sign_act_neg_one_ne_id : signRep.sphere.right.obj.ρ (-1) ≠ 𝟙 _ := fun h => by
  have h₁ : OnePoint.map (signLineAct (-1)) (OnePoint.some (1 : ℝ)) = OnePoint.some (1 : ℝ) :=
    congrArg (fun f => TopCat.Hom.hom f (OnePoint.some (1 : ℝ))) h
  rw [OnePoint.map_some, OnePoint.coe_eq_coe, signLineAct_apply] at h₁
  norm_num at h₁

/-- The `ℤˣ`-fixed points of `S^σ` are exactly `0` and `∞`, so `(S^σ)^{ℤˣ} = S^0 = S^{σ^{ℤˣ}}`
(fails if `S^V` is given the trivial `G`-action, or if `∞` is not fixed).
Catalogue: ht-def-representation-sphere. -/
theorem sphere_sign_fixed_iff (x : OnePoint ℝ) :
    (∀ u : ℤˣ, (signRep.sphere.right.obj.ρ u).hom x = x) ↔
      x = OnePoint.some (0 : ℝ) ∨ x = OnePoint.infty := by
  change (∀ u : ℤˣ, OnePoint.map (signLineAct u) x = x) ↔ _
  induction x using OnePoint.rec with
  | infty => exact ⟨fun _ => Or.inr rfl, fun _ _ => rfl⟩
  | coe x =>
    simp only [OnePoint.map_some, signLineAct_apply, OnePoint.coe_eq_coe,
      OnePoint.coe_ne_infty, or_false]
    refine ⟨fun h => ?_, fun h u => by rw [h, mul_zero]⟩
    have := h (-1)
    push_cast at this
    linarith

end CoordinateFree.LMSUniverseSanity

noncomputable section

namespace CoordinateFree.LMSUniverseSanity

open GUniverse EquivariantSanity Module

variable (G : Type) [Group G] [Fintype G]

/-- `G → ℝ^∞` with the `L²` norm: our model of `⨁ₙ ℝ[G]`. -/
abbrev RegInfty := PiLp 2 fun _ : G => ↥realInfty

/-- The inner product of `G → ℝ^∞`, `⟪x, y⟫ = ∑ₖ ⟪x k, y k⟫` (a shortcut instance, local to this
namespace). -/
local instance : InnerProductSpace ℝ (RegInfty G) := PiLp.innerProductSpace _

/-- Left translation by `g` on `G → ℝ^∞`, `(g x)(k) = x(g⁻¹k)`, as a linear isometry. -/
def translate (g : G) : RegInfty G ≃ₗᵢ[ℝ] RegInfty G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ realInfty (Equiv.mulLeft g)

variable {G}

/-- `(g x)(k) = x(g⁻¹k)`. -/
theorem translate_apply (g : G) (x : RegInfty G) (k : G) : translate G g x k = x (g⁻¹ * k) :=
  rfl

variable (G)

/-- The action of `G` on `G → ℝ^∞` by left translation. -/
def regAct : G →* (RegInfty G ≃ₗᵢ[ℝ] RegInfty G) where
  toFun := translate G
  map_one' := LinearIsometryEquiv.ext fun x => PiLp.ext fun k => by
    rw [translate_apply, inv_one, one_mul]
    rfl
  map_mul' a b := LinearIsometryEquiv.ext fun x => PiLp.ext fun k => by
    rw [translate_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply, translate_apply,
      translate_apply, mul_inv_rev, mul_assoc]

variable {G}

/-- `(g x)(k) = x(g⁻¹k)` for `regAct`. -/
theorem regAct_apply (g : G) (x : RegInfty G) (k : G) : regAct G g x k = x (g⁻¹ * k) :=
  rfl

/-- `G → ℝ^∞` has countably infinite dimension. -/
theorem isUniverse_regInfty : IsUniverse (RegInfty G) :=
  ⟨by
    rw [(WithLp.linearEquiv 2 ℝ (G → ↥realInfty)).rank_eq, rank_fun_eq_lift_mul,
      isUniverse_realInfty.rank_eq_aleph0, Cardinal.lift_aleph0]
    exact Cardinal.nat_mul_aleph0 Fintype.card_ne_zero⟩

/-- The constant function with value `p`. -/
def constₗ : ↥realInfty →ₗ[ℝ] RegInfty G :=
  (WithLp.linearEquiv 2 ℝ (G → ↥realInfty)).symm.toLinearMap ∘ₗ LinearMap.pi fun _ => LinearMap.id

omit [Group G] [Fintype G] in
/-- The value of `constₗ p` at `k` is `p`. -/
theorem constₗ_apply (p : ↥realInfty) (k : G) : constₗ p k = p :=
  rfl

omit [Fintype G] in
/-- `constₗ` is injective. -/
theorem constₗ_injective : Function.Injective (constₗ (G := G)) := fun p q h => by
  rw [← constₗ_apply (G := G) p 1, h, constₗ_apply]

/-- The coordinate map `x ↦ x k` of `G → ℝ^∞` at `k`. -/
abbrev coordₗ (k : G) : RegInfty G →ₗ[ℝ] ↥realInfty := PiLp.projₗ 2 (fun _ : G => ↥realInfty) k

section Regular

variable (G) [TopologicalSpace G] [DiscreteTopology G]

/-- The `G`-universe `⨁ₙ ℝ[G] = (G → ℝ^∞)` of a finite discrete group `G` (LMS §2, pdf p. 11).
`exists_copy` applies one isometry of `ℝ^∞`, chosen away from the coordinates of `W`, at every
point of `G`; such a map commutes with translation. -/
def regularUniverse : GUniverse G (RegInfty G) where
  act := regAct G
  continuous_act _ := continuous_of_discreteTopology
  isUniverse := isUniverse_regInfty
  exists_invariant_le W hW := exists_invariant_le_of_finite (regAct G) W hW
  exists_fixed := ⟨constₗ basisZero, fun h => basisZero_ne_zero
      (by rw [← constₗ_apply (G := G) basisZero 1, h]; rfl),
    fun _ => PiLp.ext fun _ => rfl⟩
  exists_copy V W hV hW _ := by
    let P : Submodule ℝ ↥realInfty := ⨆ k, V.map (coordₗ k)
    let Q : Submodule ℝ ↥realInfty := ⨆ k, W.map (coordₗ k)
    obtain ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty P _ _ _ Q _
    have hP : ∀ (v : V) k, (v : RegInfty G) k ∈ P := fun v k =>
      Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem v.2)
    let F : V →ₗ[ℝ] RegInfty G :=
      (WithLp.linearEquiv 2 ℝ (G → ↥realInfty)).symm.toLinearMap ∘ₗ
        LinearMap.pi fun k => f.toLinearMap ∘ₗ
          ((coordₗ k).comp V.subtype).codRestrict P fun v => hP v k
    have hF : ∀ v k, F v k = f ⟨(v : RegInfty G) k, hP v k⟩ := fun _ _ => rfl
    refine ⟨⟨F, fun v => ?_⟩, fun g v v' hv => PiLp.ext fun k => ?_, fun v => ?_⟩
    · change ‖F v‖ = ‖(v : RegInfty G)‖
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hF, f.norm_map]
      rfl
    · change F v' k = regAct G g (F v) k
      rw [hF, regAct_apply, hF]
      congr 2
      rw [hv, regAct_apply]
    · rw [Submodule.mem_orthogonal]
      intro w hw
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      change inner ℝ (w k) (F v k) = 0
      rw [hF]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem hw)) (hf _)

/-- The regular universe `⨁ₙ ℝ[G]` is complete: every orthogonal representation of `G` embeds
in it (LMS §2, pdf p. 11).
Proof: for an orthogonal representation `ρ` on `V` and an isometry `e : V → ℝ^∞`,
`v ↦ (k ↦ |G|^{-1/2} e(ρ(k⁻¹) v))` is an equivariant linear isometry into `⨁ₙ ℝ[G]`. -/
theorem regularUniverse_isComplete : (regularUniverse G).IsComplete := by
  intro V _ _ _ ρ _
  obtain ⟨e, -⟩ :=
    @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ _ (⊥ : Submodule ℝ ↥realInfty) _
  set c : ℝ := (Real.sqrt (Fintype.card G))⁻¹
  have hc : (Fintype.card G : ℝ) * c ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  let F : V →ₗ[ℝ] RegInfty G :=
    (WithLp.linearEquiv 2 ℝ (G → ↥realInfty)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun k => c • (e.toLinearMap ∘ₗ (ρ k⁻¹).toLinearEquiv.toLinearMap)
  have hF : ∀ v k, F v k = c • e (ρ k⁻¹ v) := fun _ _ => rfl
  refine ⟨⟨F, fun v => ?_⟩, fun g v => PiLp.ext fun k => ?_⟩
  · change ‖F v‖ = ‖v‖
    rw [PiLp.norm_eq_of_L2]
    simp only [hF, norm_smul, e.norm_map, LinearIsometryEquiv.norm_map]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← mul_assoc, hc, one_mul, Real.sqrt_sq (norm_nonneg _)]
  · change F (ρ g v) k = regAct G g (F v) k
    rw [hF, regAct_apply, hF, mul_inv_rev, inv_inv, map_mul, LinearIsometryEquiv.coe_mul,
      Function.comp_apply]

end Regular

/-- The `n`-th standard basis vector `eₙ` of `ℝ^∞`. -/
def basisVec (n : ℕ) : ↥realInfty :=
  ⟨lp.single 2 n 1, Submodule.subset_span (Set.mem_range_self n)⟩

/-- `ℝⁿ ⊆ ℝ^∞`: the span of `eᵢ` for `i < n`. -/
def stage (n : ℕ) : Submodule ℝ ↥realInfty := Submodule.span ℝ (basisVec '' Set.Iio n)

/-- `ℝⁿ` is finite-dimensional. -/
instance (n : ℕ) : FiniteDimensional ℝ (stage n) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image _)

/-- `ℝᵐ ⊆ ℝⁿ` for `m ≤ n`. -/
theorem stage_mono : Monotone stage := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

/-- `ℝ⁰ = 0`. -/
theorem stage_zero : stage 0 = ⊥ := by
  rw [stage, Set.Iio_eq_empty_iff.2 fun b _ => Nat.zero_le b, Set.image_empty,
    Submodule.span_empty]

/-- `eₙ ∈ ℝⁿ⁺¹`. -/
theorem basisVec_mem_stage (n : ℕ) : basisVec n ∈ stage (n + 1) :=
  Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩

/-- `eₙ ∉ ℝⁿ`: `ℝⁿ` is orthogonal to `eₙ`. -/
theorem basisVec_not_mem_stage (n : ℕ) : basisVec n ∉ stage n := fun h => by
  have hle : stage n ≤ (ℝ ∙ basisVec n)ᗮ := Submodule.span_le.2 <| by
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact orthonormal_single.2 (Set.mem_Iio.1 hi).ne'
  have h₀ := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hle h)
  have h₁ : ‖basisVec n‖ = 1 := orthonormal_single.1 n
  rw [real_inner_self_eq_norm_sq, h₁, one_pow] at h₀
  exact one_ne_zero h₀

/-- `eₙ ≠ 0`. -/
theorem basisVec_ne_zero (n : ℕ) : basisVec n ≠ 0 := fun h =>
  basisVec_not_mem_stage n (h ▸ zero_mem _)

/-- Every vector of `ℝ^∞` lies in some `ℝⁿ`. -/
theorem exists_mem_stage (p : ↥realInfty) : ∃ n, p ∈ stage n := by
  have hrange : Set.range basisVec = ((↑) : ↥realInfty → lp (fun _ : ℕ => ℝ) 2) ⁻¹'
      Set.range fun n : ℕ => lp.single 2 n (1 : ℝ) := by
    ext q
    exact ⟨fun ⟨n, hn⟩ => ⟨n, hn ▸ rfl⟩, fun ⟨n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩
  have htop : (⊤ : Submodule ℝ ↥realInfty) ≤ ⨆ n, stage n := by
    rw [← Submodule.span_span_coe_preimage, ← hrange, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact Submodule.mem_iSup_of_mem (n + 1) (basisVec_mem_stage n)
  exact (Submodule.mem_iSup_of_directed _ stage_mono.directed_le).1 (htop Submodule.mem_top)

/-- `ℝⁿ` has dimension `n`: `e₀, …, eₙ₋₁` are orthonormal. -/
theorem finrank_stage (n : ℕ) : finrank ℝ (stage n) = n := by
  have hli : LinearIndependent ℝ (fun i : Fin n => basisVec i) :=
    LinearIndependent.of_comp realInfty.subtype
      (by exact orthonormal_single.linearIndependent.comp _ Fin.val_injective)
  have hset : basisVec '' Set.Iio n = Set.range fun i : Fin n => basisVec i := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
  rw [stage, hset, finrank_span_eq_card hli, Fintype.card_fin]

/-- `Aₙ ⊆ ⨁ₘ ℝ[G]`: the functions `G → ℝⁿ`. -/
def regStage (n : ℕ) : Submodule ℝ (RegInfty G) where
  carrier := {x | ∀ k, x k ∈ stage n}
  add_mem' hx hy k := add_mem (hx k) (hy k)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hx k := Submodule.smul_mem _ c (hx k)

omit [Group G] in
/-- `Aₙ` is finite-dimensional: it lies in the image of `G → ℝⁿ`. -/
theorem finiteDimensional_regStage (n : ℕ) : FiniteDimensional ℝ (regStage (G := G) n) := by
  let L : (G → ↥(stage n)) →ₗ[ℝ] RegInfty G :=
    (WithLp.linearEquiv 2 ℝ (G → ↥realInfty)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun k => (stage n).subtype ∘ₗ LinearMap.proj k
  exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L)
    fun x hx => ⟨fun k => ⟨x k, hx k⟩, rfl⟩

omit [Group G] in
/-- `Aₙ ≅ (G → ℝⁿ)` has dimension `|G| n`: the dimension of `n` copies; the isomorphism is not
proved here. -/
theorem finrank_regStage (n : ℕ) : finrank ℝ (regStage (G := G) n) = Fintype.card G * n := by
  let e : regStage (G := G) n ≃ₗ[ℝ] (G → ↥(stage n)) :=
    { toFun := fun x k => ⟨(x : RegInfty G) k, x.2 k⟩
      invFun := fun f => ⟨(WithLp.linearEquiv 2 ℝ (G → ↥realInfty)).symm fun k => f k,
        fun k => (f k).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact congrArg (Fintype.card G * ·) (finrank_stage n)

omit [Fintype G] in
/-- `constₗ p ∈ Aₙ` iff `p ∈ ℝⁿ`. -/
theorem constₗ_mem_regStage_iff (p : ↥realInfty) (n : ℕ) :
    constₗ p ∈ regStage (G := G) n ↔ p ∈ stage n :=
  ⟨fun h => h 1, fun h _ => h⟩

omit [Fintype G] in
/-- `Aₙ ≠ 0` for `n ≥ 1`: it contains the constant function `e₀`. -/
theorem regStage_succ_ne_bot (n : ℕ) : regStage (G := G) (n + 1) ≠ ⊥ := fun h => by
  have hmem := (constₗ_mem_regStage_iff (G := G) (basisVec 0) (n + 1)).2
    (stage_mono (Nat.succ_le_succ (Nat.zero_le n)) (basisVec_mem_stage 0))
  rw [h, Submodule.mem_bot] at hmem
  exact basisVec_not_mem_stage 0 ((constₗ_injective (G := G) (hmem.trans (map_zero _).symm)) ▸
    zero_mem _)

omit [Fintype G] in
/-- `n ↦ Aₙ` with `A₂` replaced by `0` is not monotone. -/
theorem not_monotone_update_two :
    ¬ Monotone (Function.update (regStage (G := G)) 2 ⊥) := fun hm => by
  have h₁ := hm (show 1 ≤ 2 by decide)
  rw [Function.update_self, Function.update_of_ne (by decide), le_bot_iff] at h₁
  exact regStage_succ_ne_bot 0 h₁

omit [Fintype G] in
/-- The sequence `0, A₁, A₁, …` does not exhaust `G → ℝ^∞`: the constant function `e₁` lies in
no term. -/
theorem not_exists_mem_min_one :
    ¬ ∀ u : RegInfty G, ∃ n, u ∈ regStage (G := G) (min n 1) := fun h => by
  obtain ⟨n, hn⟩ := h (constₗ (basisVec 1))
  exact basisVec_not_mem_stage 1 (stage_mono (Nat.min_le_right n 1)
    ((constₗ_mem_regStage_iff (G := G) _ _).1 hn))

omit [Fintype G] in
/-- The lines of the constant functions `e₁` and `e₀` differ. -/
theorem constLine_one_ne_zero :
    (ℝ ∙ (constₗ (basisVec 1) : RegInfty G)) ≠ ℝ ∙ constₗ (basisVec 0) := fun h => by
  have hm : constₗ (basisVec 1) ∈ ℝ ∙ (constₗ (basisVec 0) : RegInfty G) :=
    h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  have h₁ := congrArg (fun x : RegInfty G => x 1) hc
  change c • basisVec 0 = basisVec 1 at h₁
  exact basisVec_not_mem_stage 1 (h₁ ▸ Submodule.smul_mem _ c (basisVec_mem_stage 0))

section Single

variable [DecidableEq G]

/-- The embedding `ℝ^∞ → ⨁ₙ ℝ[G]` as the functions supported at `1`. -/
def singleₗ : ↥realInfty →ₗ[ℝ] RegInfty G :=
  (WithLp.linearEquiv 2 ℝ (G → ↥realInfty)).symm.toLinearMap ∘ₗ
    LinearMap.single ℝ (fun _ : G => ↥realInfty) 1

omit [Fintype G] in
/-- `(δ₁ p)(1) = p`. -/
theorem singleₗ_apply_one (p : ↥realInfty) : (singleₗ p : RegInfty G) 1 = p :=
  PiLp.single_eq_same (β := fun _ : G => ↥realInfty) 2 1 p

omit [Fintype G] in
/-- `(δ₁ p)(g) = 0` for `g ≠ 1`. -/
theorem singleₗ_apply_ne {g : G} (hg : g ≠ 1) (p : ↥realInfty) :
    (singleₗ p : RegInfty G) g = 0 :=
  PiLp.single_eq_of_ne (β := fun _ : G => ↥realInfty) 2 hg p

/-- `(g δ₁ p)(g) = p`. -/
theorem regAct_singleₗ_apply_self (g : G) (p : ↥realInfty) : regAct G g (singleₗ p) g = p := by
  rw [regAct_apply, inv_mul_cancel]
  exact singleₗ_apply_one p

/-- If `g ≠ 1`, `g` moves `δ₁ e₀`: `(g δ₁ e₀)(g) = e₀`, while `(δ₁ e₀)(g) = 0`. -/
theorem regAct_singleₗ_ne {g : G} (hg : g ≠ 1) :
    regAct G g (singleₗ (basisVec 0)) ≠ singleₗ (basisVec 0) := fun h =>
  basisVec_ne_zero 0 <| by
    have h₁ := congrArg (fun x : RegInfty G => x g) h
    change regAct G g (singleₗ (basisVec 0)) g = (singleₗ (basisVec 0) : RegInfty G) g at h₁
    rwa [singleₗ_apply_ne hg, regAct_singleₗ_apply_self] at h₁

omit [Fintype G] in
/-- The functions supported at `1`, a copy of `ℝ^∞`, have rank `ℵ₀`. -/
theorem rank_range_singleₗ :
    Module.rank ℝ (LinearMap.range (singleₗ (G := G))) = Cardinal.aleph0 := by
  rw [rank_range_of_injective _ fun p q h => by
    rw [← singleₗ_apply_one (G := G) p, h, singleₗ_apply_one]]
  exact isUniverse_realInfty.rank_eq_aleph0

/-- The line spanned by the function `δ₁ e₀` (value `e₀` at `1`, zero elsewhere). -/
def pointLine : Submodule ℝ (RegInfty G) := ℝ ∙ singleₗ (basisVec 0)

/-- If `g ≠ 1`, the line `ℝ δ₁ e₀` is not `G`-invariant. -/
theorem not_invariant_pointLine {g : G} (hg : g ≠ 1) :
    ¬ ∀ h, ∀ v ∈ pointLine (G := G), regAct G h v ∈ pointLine := fun H => by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (H g _ (Submodule.mem_span_singleton_self (singleₗ (basisVec 0))))
  have h₁ := congrArg (fun x : RegInfty G => x g) hc
  change c • (singleₗ (basisVec 0) : RegInfty G) g = regAct G g (singleₗ (basisVec 0)) g at h₁
  rw [singleₗ_apply_ne hg, regAct_singleₗ_apply_self, smul_zero] at h₁
  exact basisVec_ne_zero 0 h₁.symm

omit [Fintype G] in
/-- `δ₁ e₀ ∈ Aₙ₊₁`. -/
theorem singleₗ_mem_regStage (n : ℕ) :
    singleₗ (basisVec 0) ∈ regStage (G := G) (n + 1) := fun k => by
  by_cases hk : k = 1
  · rw [hk, singleₗ_apply_one]
    exact stage_mono (Nat.succ_le_succ (Nat.zero_le n)) (basisVec_mem_stage 0)
  · rw [singleₗ_apply_ne hk]
    exact zero_mem _

omit [Fintype G] in
/-- If `g ≠ 1` and `p ≠ 0`, no `Aₙ` is the line of the constant function `p`: `A₀ = 0`, and
`Aₙ₊₁` contains `δ₁ e₀`, which is not a multiple of a constant function. -/
theorem regStage_ne_constLine {g : G} (hg : g ≠ 1) {p : ↥realInfty} (hp : p ≠ 0) (n : ℕ) :
    regStage (G := G) n ≠ ℝ ∙ constₗ p := fun hn => by
  cases n with
  | zero =>
    have h₀ : constₗ p ∈ regStage (G := G) 0 := hn ▸ Submodule.mem_span_singleton_self _
    have h₁ := (constₗ_mem_regStage_iff p 0).1 h₀
    rw [stage_zero, Submodule.mem_bot] at h₁
    exact hp h₁
  | succ n =>
    have hs := singleₗ_mem_regStage (G := G) n
    rw [hn] at hs
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hs
    have h₁ := congrArg (fun x : RegInfty G => x 1) hc
    have h₂ := congrArg (fun x : RegInfty G => x g) hc
    change c • p = (singleₗ (basisVec 0) : RegInfty G) 1 at h₁
    change c • p = (singleₗ (basisVec 0) : RegInfty G) g at h₂
    rw [singleₗ_apply_one] at h₁
    rw [singleₗ_apply_ne hg, h₁] at h₂
    exact basisVec_ne_zero 0 h₂

end Single

section Regular

variable [TopologicalSpace G] [DiscreteTopology G]

/-- `Aₙ` is an indexing space of `⨁ₘ ℝ[G]`. -/
theorem regStage_mem (n : ℕ) : regStage n ∈ (regularUniverse G).indexingSet.carrier :=
  ⟨finiteDimensional_regStage n, fun _ _ hv _ => hv _⟩

/-- `G` fixes the line of a constant function pointwise. -/
theorem act_eq_constLine (p : ↥realInfty) :
    ∀ h, ∀ u ∈ (ℝ ∙ (constₗ p : RegInfty G)), (regularUniverse G).act h u = u := by
  intro h u hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
  rw [map_smul]
  exact congrArg (c • ·) (PiLp.ext fun _ => rfl)

/-- The line of a constant function is an indexing space. -/
theorem constLine_mem (p : ↥realInfty) :
    (ℝ ∙ (constₗ p : RegInfty G)) ∈ (regularUniverse G).indexingSet.carrier :=
  ⟨inferInstance, fun k u hu => by rw [act_eq_constLine p k u hu]; exact hu⟩

variable [DecidableEq G]

/-- If `g ≠ 1`, `G` does not fix the functions supported at `1` pointwise. -/
theorem not_act_eq_range_singleₗ {g : G} (hg : g ≠ 1) :
    ¬ ∀ h, ∀ u ∈ LinearMap.range (singleₗ (G := G)), (regularUniverse G).act h u = u :=
  fun H => regAct_singleₗ_ne hg (H g _ ⟨basisVec 0, rfl⟩)

/-- If `g ≠ 1`, `n ↦ Aₙ` with `A₁` replaced by the line `ℝ δ₁ e₀ ⊆ A₁` leaves the indexing
spaces. -/
theorem not_space_mem_update_one {g : G} (hg : g ≠ 1) :
    ¬ ∀ n, Function.update regStage 1 pointLine n ∈ (regularUniverse G).indexingSet.carrier :=
  fun h => by
    have h₁ := (h 1).2
    rw [Function.update_self] at h₁
    exact not_invariant_pointLine hg h₁

/-- If `g ≠ 1`, `{Aₙ}` with the line `ℝ δ₁ e₀` added leaves the indexing spaces. -/
theorem not_subset_insert_pointLine {g : G} (hg : g ≠ 1) :
    ¬ insert pointLine (Set.range regStage) ⊆ (regularUniverse G).indexingSet.carrier := fun h =>
  not_invariant_pointLine hg (h (Set.mem_insert _ _)).2

end Regular

section Regular

variable (G) [TopologicalSpace G] [DiscreteTopology G]

/-- The trivial summand `ℝ^∞ ⊆ ⨁ₙ ℝ[G]`: the constant functions `G → ℝ^∞`, the diagonal copy
of `ℝ^∞`. -/
def regularTrivialSummand : (regularUniverse G).TrivialSummand where
  carrier := LinearMap.range (constₗ (G := G))
  act_eq _ := by
    rintro _ ⟨p, rfl⟩
    exact PiLp.ext fun _ => rfl
  rank_eq := by
    rw [rank_range_of_injective _ constₗ_injective]
    exact isUniverse_realInfty.rank_eq_aleph0

/-- The trivial summand of constant functions is the whole fixed subspace `U^G`. -/
theorem mem_regularTrivialSummand_iff (u : RegInfty G) :
    u ∈ (regularTrivialSummand G).carrier ↔ ∀ g, (regularUniverse G).act g u = u := by
  refine ⟨fun h g => (regularTrivialSummand G).act_eq g u h, fun h => ⟨u 1, PiLp.ext fun k => ?_⟩⟩
  have hk := congrArg (fun x : RegInfty G => x k) (h k)
  change u (k⁻¹ * k) = u k at hk
  rw [inv_mul_cancel] at hk
  exact hk

end Regular

/-- The indexing set `{Aₙ}` formed by the spaces of an indexing sequence `(Aₙ)`
(LMS §2, pdf p. 11). -/
def sequenceIndexingSet {H : Type*} [Group H] [TopologicalSpace H] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {𝒰 : GUniverse H E}
    (s : 𝒰.IndexingSequence) : 𝒰.IndexingSet where
  carrier := Set.range s.space
  subset_indexingSet := Set.range_subset_iff.2 s.space_mem
  exists_indexingSequence := ⟨s, fun n => ⟨n, rfl⟩⟩

section Regular

variable (G) [TopologicalSpace G] [DiscreteTopology G]

/-- The indexing sequence `Aₙ` of the functions `G → ℝⁿ` in `⨁ₘ ℝ[G]`. -/
def regularIndexingSequence : (regularUniverse G).IndexingSequence where
  space := regStage
  space_mem := regStage_mem
  monotone_space _ _ h _ hx k := stage_mono h (hx k)
  space_zero := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => PiLp.ext fun k => ?_
    have hk := hx k
    rwa [stage_zero, Submodule.mem_bot] at hk
  exists_mem u := by
    choose n hn using fun k => exists_mem_stage (u k)
    exact ⟨Finset.univ.sup n, fun k => stage_mono (Finset.le_sup (Finset.mem_univ k)) (hn k)⟩

/-- `Aₙ ⊊ Aₙ₊₁`: the constant function `eₙ` lies in `Aₙ₊₁` but not in `Aₙ`. -/
theorem regularIndexingSequence_strictMono : StrictMono (regularIndexingSequence G).space :=
  strictMono_nat_of_lt_succ fun n => lt_of_le_of_ne
    ((regularIndexingSequence G).monotone_space (Nat.le_succ n)) fun h => by
      have h' : regStage (G := G) n = regStage (n + 1) := h
      exact basisVec_not_mem_stage n ((constₗ_mem_regStage_iff (G := G) _ n).1
        (h' ▸ (constₗ_mem_regStage_iff (G := G) _ (n + 1)).2 (basisVec_mem_stage n)))

/-- The indexing set `{Aₙ}` in `⨁ₘ ℝ[G]`. -/
def regularIndexingSet : (regularUniverse G).IndexingSet :=
  sequenceIndexingSet (regularIndexingSequence G)

/-- The indexing set `{Aₙ} ∪ {ℝ e₀}` in `⨁ₘ ℝ[G]`, `e₀` the constant function: the line `ℝ e₀`
is an indexing space, and the set contains the indexing sequence `(Aₙ)`. -/
def regularConstLineIndexingSet : (regularUniverse G).IndexingSet where
  carrier := insert (ℝ ∙ constₗ (basisVec 0)) (Set.range regStage)
  subset_indexingSet :=
    Set.insert_subset_iff.2 ⟨constLine_mem (basisVec 0), Set.range_subset_iff.2 regStage_mem⟩
  exists_indexingSequence :=
    ⟨regularIndexingSequence G, fun n => Set.mem_insert_of_mem _ ⟨n, rfl⟩⟩

variable {G}

/-- `{Aₙ | n ≥ 1}` contains no indexing sequence, as it does not contain `0`. -/
theorem not_exists_indexingSequence_shift :
    ¬ ∃ s : (regularUniverse G).IndexingSequence,
      ∀ n, s.space n ∈ Set.range fun m => regStage (m + 1) := by
  rintro ⟨s, hs⟩
  obtain ⟨n, hn⟩ := hs 0
  exact regStage_succ_ne_bot n (hn.trans s.space_zero)

/-- The indexing set `{Aₙ}` is not the standard indexing set when `G ≠ 1`: the line of the
constant function `e₀` is an indexing space but no `Aₙ`. -/
theorem regularIndexingSet_ne_standard [DecidableEq G] {g : G} (hg : g ≠ 1) :
    (regularIndexingSet G).carrier ≠ (regularUniverse G).standardIndexingSet.carrier := by
  intro h
  have hmem : (ℝ ∙ (constₗ (basisVec 0) : RegInfty G)) ∈
      (regularUniverse G).standardIndexingSet.carrier :=
    constLine_mem (basisVec 0)
  rw [← h] at hmem
  obtain ⟨n, hn⟩ : ∃ n, regStage (G := G) n = ℝ ∙ (constₗ (basisVec 0) : RegInfty G) := hmem
  exact regStage_ne_constLine hg (basisVec_ne_zero 0) n hn

end Regular

/-- The universe of the models below is complete: `regularUniverse_isComplete` at `G = ℤˣ`. -/
theorem regularUniverse_sign_isComplete : (regularUniverse ℤˣ).IsComplete :=
  regularUniverse_isComplete ℤˣ

/-- The trivial summand `ℝ^∞` of the `ℤˣ`-universe `⨁ₙ ℝ[ℤˣ]`: the constant functions
`ℤˣ → ℝ^∞`. The universe is the source's example (LMS §2, pdf p. 11: the sum of countably many
copies of the regular representation of a finite group), complete by
`regularUniverse_sign_isComplete`; LMS fix a trivial summand `ℝ^∞` in the universe. Ours: the
choice `G = ℤˣ`, the model `ℤˣ → ℝ^∞` of the countable sum, and the constant functions (the
whole fixed subspace) as `ℝ^∞`.
Witness: uncited. -/
def signTrivialSummand : (regularUniverse ℤˣ).TrivialSummand := regularTrivialSummand ℤˣ

/-- Value row (ours): the carrier of `signTrivialSummand` is the fixed subspace `U^{ℤˣ}`. -/
theorem mem_signTrivialSummand_iff (u : RegInfty ℤˣ) :
    u ∈ signTrivialSummand.carrier ↔ ∀ g, (regularUniverse ℤˣ).act g u = u :=
  mem_regularTrivialSummand_iff ℤˣ u

/-- Value row (ours): `signTrivialSummand` is not the whole universe, as `-1` moves `δ₁ e₀`. -/
theorem signTrivialSummand_carrier_ne_top : signTrivialSummand.carrier ≠ ⊤ :=
  TrivialSummand.carrier_ne_top signTrivialSummand (g := -1)
    (regAct_singleₗ_ne (G := ℤˣ) (by decide))

/-- No trivial summand of `⨁ₙ ℝ[ℤˣ]` is the space of functions supported at `1`: it has rank
`ℵ₀` (`rank_range_singleₗ`), but `-1` moves it. -/
theorem sign_not_exists_trivialSummand_range_singleₗ :
    ¬ ∃ T : (regularUniverse ℤˣ).TrivialSummand,
      T.carrier = LinearMap.range (singleₗ (G := ℤˣ)) := fun ⟨T, hT⟩ =>
  not_act_eq_range_singleₗ (g := (-1 : ℤˣ)) (by decide) fun h u hu =>
    T.act_eq h u (hT ▸ hu)

/-- No trivial summand of `⨁ₙ ℝ[ℤˣ]` is the line of the constant function `e₀`: `ℤˣ` fixes it
pointwise (`act_eq_constLine`), but its rank is finite. -/
theorem sign_not_exists_trivialSummand_constLine :
    ¬ ∃ T : (regularUniverse ℤˣ).TrivialSummand,
      T.carrier = ℝ ∙ (constₗ (basisVec 0) : RegInfty ℤˣ) := fun ⟨T, hT⟩ =>
  (Module.rank_lt_aleph0 ℝ (ℝ ∙ (constₗ (basisVec 0) : RegInfty ℤˣ))).ne (hT ▸ T.rank_eq)

/-- The indexing sequence `Aₙ` of the functions `ℤˣ → ℝⁿ` in `⨁ₙ ℝ[ℤˣ]`. The universe is the
source's example (LMS §2, pdf p. 11); the source prints no example of an indexing sequence. Ours:
`G = ℤˣ` and the sequence.
Witness: uncited. -/
def signIndexingSequence : (regularUniverse ℤˣ).IndexingSequence := regularIndexingSequence ℤˣ

/-- Value row (ours): the spaces of `signIndexingSequence` strictly increase. -/
theorem signIndexingSequence_strictMono : StrictMono signIndexingSequence.space :=
  regularIndexingSequence_strictMono ℤˣ

/-- `Aₙ` of `signIndexingSequence` has dimension `2n`: the dimension of
`n` copies; the isomorphism is not proved here. -/
theorem finrank_signIndexingSequence_space (n : ℕ) :
    finrank ℝ (signIndexingSequence.space n) = 2 * n :=
  finrank_regStage (G := ℤˣ) n

/-- Value row (ours): the sign representation occurs in `A₁`: `v = δ₁ e₀ - (-1) δ₁ e₀ ∈ A₁` is
nonzero, and `-1` acts on it by `-1`. -/
theorem exists_neg_act_mem_signIndexingSequence_one :
    ∃ v ∈ signIndexingSequence.space 1, v ≠ 0 ∧ (regularUniverse ℤˣ).act (-1) v = -v := by
  have hw : singleₗ (basisVec 0) ∈ signIndexingSequence.space 1 := singleₗ_mem_regStage 0
  have h2 : regAct ℤˣ (-1) (regAct ℤˣ (-1) (singleₗ (basisVec 0))) = singleₗ (basisVec 0) :=
    PiLp.ext fun k => by
      rw [regAct_apply, regAct_apply, ← mul_assoc, ← mul_inv_rev, Int.units_mul_self, inv_one,
        one_mul]
  refine ⟨singleₗ (basisVec 0) - regAct ℤˣ (-1) (singleₗ (basisVec 0)),
    sub_mem hw ((signIndexingSequence.space_mem 1).2 (-1) _ hw), fun h => ?_, ?_⟩
  · exact regAct_singleₗ_ne (G := ℤˣ) (by decide) (sub_eq_zero.1 h).symm
  · change regAct ℤˣ (-1) (singleₗ (basisVec 0) - regAct ℤˣ (-1) (singleₗ (basisVec 0))) =
      -(singleₗ (basisVec 0) - regAct ℤˣ (-1) (singleₗ (basisVec 0)))
    rw [map_sub, h2, neg_sub]

/-- No indexing sequence of `⨁ₙ ℝ[ℤˣ]` has `A₁` replaced by the line `ℝ δ₁ e₀`: that line is
not invariant. -/
theorem sign_not_exists_indexingSequence_update_one :
    ¬ ∃ s : (regularUniverse ℤˣ).IndexingSequence,
      s.space = Function.update regStage 1 pointLine := fun ⟨s, hs⟩ =>
  not_space_mem_update_one (g := (-1 : ℤˣ)) (by decide) (hs ▸ s.space_mem)

/-- No indexing sequence of `⨁ₙ ℝ[ℤˣ]` has `A₂` replaced by `0`: it would not be monotone. -/
theorem sign_not_exists_indexingSequence_update_two :
    ¬ ∃ s : (regularUniverse ℤˣ).IndexingSequence,
      s.space = Function.update regStage 2 ⊥ := fun ⟨s, hs⟩ =>
  not_monotone_update_two (hs ▸ s.monotone_space)

/-- No indexing sequence of `⨁ₙ ℝ[ℤˣ]` is the shift `n ↦ Aₙ₊₁`: its first space is not `0`. -/
theorem sign_not_exists_indexingSequence_shift :
    ¬ ∃ s : (regularUniverse ℤˣ).IndexingSequence,
      s.space = fun n => regStage (n + 1) := fun ⟨s, hs⟩ =>
  regStage_succ_ne_bot 0 ((congrFun hs 0).symm.trans s.space_zero)

/-- No indexing sequence of `⨁ₙ ℝ[ℤˣ]` is `0, A₁, A₁, …`: the constant function `e₁` lies in no
term. -/
theorem sign_not_exists_indexingSequence_min_one :
    ¬ ∃ s : (regularUniverse ℤˣ).IndexingSequence,
      s.space = fun n => regStage (min n 1) := fun ⟨s, hs⟩ =>
  not_exists_mem_min_one fun u => by
    obtain ⟨n, hn⟩ := s.exists_mem u
    rw [hs] at hn
    exact ⟨n, hn⟩

/-- The indexing set `{Aₙ}` of the spaces of `signIndexingSequence` in `⨁ₙ ℝ[ℤˣ]`. This is the
construction of LMS §2, pdf p. 11, specialised to `G = ℤˣ` and this sequence.
The set is given by its sequence: `exists_indexingSequence` holds by `rfl`;
`signConstLineIndexingSet` is the proper case. -/
def signIndexingSet : (regularUniverse ℤˣ).IndexingSet := regularIndexingSet ℤˣ

/-- Value row (ours): `signIndexingSet` is not the standard indexing set. -/
theorem signIndexingSet_ne_standard :
    signIndexingSet.carrier ≠ (regularUniverse ℤˣ).standardIndexingSet.carrier :=
  regularIndexingSet_ne_standard (G := ℤˣ) (g := -1) (by decide)

/-- No indexing set of `⨁ₙ ℝ[ℤˣ]` is `{Aₙ}` with the line `ℝ δ₁ e₀` added: that line is not
invariant. -/
theorem sign_not_exists_indexingSet_insert_pointLine :
    ¬ ∃ 𝒜 : (regularUniverse ℤˣ).IndexingSet,
      𝒜.carrier = insert pointLine (Set.range regStage) := fun ⟨𝒜, h𝒜⟩ =>
  not_subset_insert_pointLine (g := (-1 : ℤˣ)) (by decide) (h𝒜 ▸ 𝒜.subset_indexingSet)

/-- No indexing set of `⨁ₙ ℝ[ℤˣ]` is `{Aₙ | n ≥ 1}`: it contains no indexing sequence. -/
theorem sign_not_exists_indexingSet_shift :
    ¬ ∃ 𝒜 : (regularUniverse ℤˣ).IndexingSet,
      𝒜.carrier = Set.range fun m => regStage (m + 1) := fun ⟨𝒜, h𝒜⟩ =>
  not_exists_indexingSequence_shift (h𝒜 ▸ 𝒜.exists_indexingSequence)

/-- The indexing set `{Aₙ} ∪ {ℝ e₀}` of `⨁ₙ ℝ[ℤˣ]`, `e₀` the constant function. It contains the
indexing sequence `signIndexingSequence` and one more indexing space, and it lies strictly
between `signIndexingSet` and the standard indexing set. Ours.
Witness: uncited. -/
def signConstLineIndexingSet : (regularUniverse ℤˣ).IndexingSet := regularConstLineIndexingSet ℤˣ

/-- Value row (ours): `signIndexingSet ⊊ signConstLineIndexingSet`: the line `ℝ e₀` is no
`Aₙ`. -/
theorem signIndexingSet_ssubset_signConstLineIndexingSet :
    signIndexingSet.carrier ⊂ signConstLineIndexingSet.carrier :=
  (Set.ssubset_iff_of_subset (Set.subset_insert _ _)).2 ⟨_, Set.mem_insert _ _, fun ⟨n, hn⟩ =>
    regStage_ne_constLine (g := (-1 : ℤˣ)) (by decide) (basisVec_ne_zero 0) n hn⟩

/-- Value row (ours): `signConstLineIndexingSet` is strictly smaller than the standard indexing
set: the line of the constant function `e₁` is an indexing space, neither `ℝ e₀` nor an `Aₙ`. -/
theorem signConstLineIndexingSet_ssubset_standard :
    signConstLineIndexingSet.carrier ⊂ (regularUniverse ℤˣ).standardIndexingSet.carrier :=
  (Set.ssubset_iff_of_subset signConstLineIndexingSet.subset_indexingSet).2
    ⟨_, constLine_mem (basisVec 1), fun h => by
      rcases h with h | ⟨n, hn⟩
      · exact constLine_one_ne_zero h
      · exact regStage_ne_constLine (g := (-1 : ℤˣ)) (by decide) (basisVec_ne_zero 1) n hn⟩

/-- Every trivial summand of `⨁ₙ ℝ[ℤˣ]` consists of constant functions (fails if `ℝ^∞` need only
be `G`-invariant, not fixed pointwise: all of `⨁ₙ ℝ[ℤˣ]` then qualifies).
Catalogue: ht-def-g-universe. -/
theorem sign_trivialSummand_carrier_le_range_constₗ (T : (regularUniverse ℤˣ).TrivialSummand) :
    T.carrier ≤ LinearMap.range (constₗ (G := ℤˣ)) := fun u hu =>
  (mem_regularTrivialSummand_iff ℤˣ u).2 fun g => T.act_eq g u hu

/-- No trivial summand of `⨁ₙ ℝ[ℤˣ]` lies in the constant functions with values in `ℝⁿ`, for any
`n` (fails if `ℝ^∞` may be a finite-dimensional trivial representation, such as the line of the
constant function `e₀`).
Catalogue: ht-def-g-universe. -/
theorem sign_trivialSummand_exists_not_mem_stage (T : (regularUniverse ℤˣ).TrivialSummand)
    (n : ℕ) : ∃ p, constₗ p ∈ T.carrier ∧ p ∉ stage n := by
  by_contra! h
  apply TrivialSummand.not_finiteDimensional T
  have hle : T.carrier ≤ (stage n).map (constₗ (G := ℤˣ)) := fun u hu => by
    obtain ⟨p, rfl⟩ := sign_trivialSummand_carrier_le_range_constₗ T hu
    exact Submodule.mem_map.2 ⟨p, h p hu, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- No space `Aₙ` of an indexing sequence of `⨁ₙ ℝ[ℤˣ]` is the line `ℝ δ₁ e₀`, which `-1` moves
(fails if the spaces of an indexing sequence need only be finite-dimensional).
Catalogue: ht-def-indexing-sequence-in-a-g-universe. -/
theorem sign_indexingSequence_space_ne_pointLine (s : (regularUniverse ℤˣ).IndexingSequence)
    (n : ℕ) : s.space n ≠ pointLine := fun h =>
  not_invariant_pointLine (g := (-1 : ℤˣ)) (by decide) (by rw [← h]; exact (s.space_mem n).2)

/-- No indexing set of `⨁ₙ ℝ[ℤˣ]` contains the line `ℝ δ₁ e₀`, which `-1` moves (fails if the
members of an indexing set need not be indexing spaces).
Catalogue: ht-def-indexing-set-in-a-g-universe. -/
theorem sign_pointLine_not_mem_indexingSet (𝒜 : (regularUniverse ℤˣ).IndexingSet) :
    pointLine ∉ 𝒜.carrier := fun h =>
  not_invariant_pointLine (g := (-1 : ℤˣ)) (by decide) (𝒜.subset_indexingSet h).2

/-- Restricting `⨁ₙ ℝ[ℤˣ]` along the trivial homomorphism `1 : ℤˣ → ℤˣ` gives a trivial
universe, in which the line `ℝ δ₁ e₀`, no indexing space of `⨁ₙ ℝ[ℤˣ]`, is an indexing space:
`h` acts on `α^*U` as `α(h) = 1` acts on `U`.
Catalogue: ht-not-restriction-functor. -/
theorem sign_restrict_one_isTrivial_pointLine_mem :
    ((regularUniverse ℤˣ).restrict (1 : ℤˣ →ₜ* ℤˣ)).IsTrivial ∧
      pointLine ∈ ((regularUniverse ℤˣ).restrict (1 : ℤˣ →ₜ* ℤˣ)).indexingSet.carrier ∧
      pointLine ∉ (regularUniverse ℤˣ).indexingSet.carrier := by
  have htriv : ((regularUniverse ℤˣ).restrict (1 : ℤˣ →ₜ* ℤˣ)).IsTrivial := fun h u => by
    change (regularUniverse ℤˣ).act 1 u = u
    rw [map_one]
    rfl
  refine ⟨htriv, ⟨(inferInstance : FiniteDimensional ℝ
    (ℝ ∙ (singleₗ (basisVec 0) : RegInfty ℤˣ))), fun h v hv => by rw [htriv h v]; exact hv⟩,
    fun h => not_invariant_pointLine (g := (-1 : ℤˣ)) (by decide) h.2⟩

/-- Restricting the indexing set `{Aₙ}` of `⨁ₙ ℝ[ℤˣ]` along `1 : ℤˣ → ℤˣ` does not give the
standard indexing set of the restricted universe: the line `ℝ δ₁ e₀` is an indexing space there
but no `Aₙ` (fails if `α^*𝒜` is all indexing spaces of `α^*U`).
Catalogue: ht-not-restriction-functor. -/
theorem sign_restrict_one_signIndexingSet_ne_standard :
    (signIndexingSet.restrict (1 : ℤˣ →ₜ* ℤˣ)).carrier ≠
      ((regularUniverse ℤˣ).restrict (1 : ℤˣ →ₜ* ℤˣ)).standardIndexingSet.carrier := fun h => by
  have hmem : pointLine ∈
      ((regularUniverse ℤˣ).restrict (1 : ℤˣ →ₜ* ℤˣ)).standardIndexingSet.carrier :=
    sign_restrict_one_isTrivial_pointLine_mem.2.1
  rw [← h] at hmem
  obtain ⟨n, hn⟩ : ∃ n, regStage (G := ℤˣ) n = pointLine := hmem
  exact not_invariant_pointLine (g := (-1 : ℤˣ)) (by decide)
    (by rw [← hn]; exact (regStage_mem (G := ℤˣ) n).2)

/-- The standard indexing set of `⨁ₙ ℝ[ℤˣ]` is not a chain: the lines of the constant functions
`e₀` and `e₁` are both in it, and neither contains the other (fails if the standard indexing set
is one chosen indexing sequence, whose spaces increase).
Catalogue: ht-def-standard-indexing-set-in-a-g-universe. -/
theorem sign_not_isChain_standardIndexingSet :
    ¬ IsChain (· ≤ ·) (regularUniverse ℤˣ).standardIndexingSet.carrier := fun h => by
  have hne : ∀ n, (constₗ (basisVec n) : RegInfty ℤˣ) ≠ 0 := fun n h' =>
    basisVec_ne_zero n (constₗ_injective (h'.trans (map_zero _).symm))
  have hrank : ∀ n, finrank ℝ (ℝ ∙ (constₗ (basisVec n) : RegInfty ℤˣ)) = 1 := fun n =>
    finrank_span_singleton (hne n)
  have h₀ : (ℝ ∙ (constₗ (basisVec 0) : RegInfty ℤˣ)) ∈
      (regularUniverse ℤˣ).standardIndexingSet.carrier := constLine_mem (basisVec 0)
  have h₁ : (ℝ ∙ (constₗ (basisVec 1) : RegInfty ℤˣ)) ∈
      (regularUniverse ℤˣ).standardIndexingSet.carrier := constLine_mem (basisVec 1)
  rcases h.total h₀ h₁ with hle | hle
  · exact constLine_one_ne_zero
      (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, hrank])).symm
  · exact constLine_one_ne_zero (Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, hrank]))

end CoordinateFree.LMSUniverseSanity

namespace CoordinateFree.LMSUniverseSanity

open GUniverse EquivariantSanity

variable {G : Type w} [Group G] [TopologicalSpace G]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A universe is not finite-dimensional: its dimension is countably infinite. -/
theorem not_finiteDimensional_universe (𝒰 : GUniverse G U) : ¬ FiniteDimensional ℝ U := fun _ =>
  (Module.rank_lt_aleph0 ℝ U).ne 𝒰.isUniverse.rank_eq_aleph0

/-- No term of an indexing sequence is the whole universe: the terms are finite-dimensional and
the universe is not (fails if the terms need only be invariant subspaces). -/
theorem IndexingSequence.space_ne_top {𝒰 : GUniverse G U} (s : 𝒰.IndexingSequence) (n : ℕ) :
    s.space n ≠ ⊤ := fun h => by
  have hfin : FiniteDimensional ℝ (s.space n) := (s.space_mem n).1
  rw [h] at hfin
  exact not_finiteDimensional_universe 𝒰 (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := U)))

/-- An indexing sequence never becomes stationary: after every term comes a strictly larger one
(fails if the universe itself may be a term). -/
theorem IndexingSequence.exists_lt {𝒰 : GUniverse G U} (s : 𝒰.IndexingSequence) (n : ℕ) :
    ∃ m, s.space n < s.space m := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ s.space n := by
    by_contra! h
    exact IndexingSequence.space_ne_top s n (eq_top_iff.2 fun u _ => h u)
  obtain ⟨m, hm⟩ := s.exists_mem u
  rcases le_total n m with hnm | hmn
  · exact ⟨m, lt_of_le_of_ne (s.monotone_space hnm) fun h => hu (h ▸ hm)⟩
  · exact absurd (s.monotone_space hmn hm) hu

/-- The dimensions of the terms of an indexing sequence are unbounded. -/
theorem IndexingSequence.exists_lt_finrank {𝒰 : GUniverse G U} (s : 𝒰.IndexingSequence) (d : ℕ) :
    ∃ n, d < finrank ℝ (s.space n) := by
  induction d with
  | zero =>
    obtain ⟨m, hm⟩ := IndexingSequence.exists_lt s 0
    have := (s.space_mem m).1
    exact ⟨m, lt_of_le_of_lt (Nat.zero_le _) (Submodule.finrank_lt_finrank_of_lt hm)⟩
  | succ d ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := IndexingSequence.exists_lt s n
    have := (s.space_mem m).1
    exact ⟨m, lt_of_le_of_lt hn (Submodule.finrank_lt_finrank_of_lt hm)⟩

/-- The sequence `0, U, U, …` of subspaces of a universe `U`. -/
def topSequence (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (n : ℕ) :
    Submodule ℝ U :=
  if n = 0 then ⊥ else ⊤

/-- The sequence `0, U, U, …` has every property of an indexing sequence but one: its terms are
invariant, it is expanding, it starts at `0` and its union is `U`. Yet it is not an indexing
sequence of any universe, as `U` is not finite-dimensional (fails if the terms need only be
invariant subspaces, not finite-dimensional ones). -/
theorem topSequence_laws_and_not_exists_indexingSequence (𝒰 : GUniverse G U) :
    (∀ n g, ∀ u ∈ topSequence U n, 𝒰.act g u ∈ topSequence U n) ∧ Monotone (topSequence U) ∧
      topSequence U 0 = ⊥ ∧ (∀ u : U, ∃ n, u ∈ topSequence U n) ∧
      ¬ ∃ s : 𝒰.IndexingSequence, s.space = topSequence U := by
  refine ⟨fun n g u hu => ?_, monotone_nat_of_le_succ fun n => ?_, if_pos rfl,
    fun u => ⟨1, by rw [topSequence, if_neg one_ne_zero]; exact Submodule.mem_top⟩,
    fun ⟨s, hs⟩ => IndexingSequence.space_ne_top s 1
      (by rw [hs, topSequence, if_neg one_ne_zero])⟩
  · by_cases hn : n = 0
    · rw [topSequence, if_pos hn] at hu ⊢
      rw [(Submodule.mem_bot ℝ).1 hu, map_zero]
      exact zero_mem _
    · rw [topSequence, if_neg hn]
      exact Submodule.mem_top
  · rw [topSequence, topSequence, if_neg (Nat.succ_ne_zero n)]
    exact le_top

/-- No universe of the trivial group has an indexing sequence whose term `A₁` is the whole
universe (fails if the terms need only be closed invariant subspaces). -/
theorem not_exists_indexingSequence_space_one_eq_top :
    ¬ ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse Unit U)
      (s : 𝒰.IndexingSequence), s.space 1 = ⊤ := fun ⟨_, _, _, _, s, hs⟩ =>
  IndexingSequence.space_ne_top s 1 hs

/-- No universe of the trivial group has the constant sequence `0, 0, …` as an indexing
sequence: a universe has a vector other than `0` (a definition requiring only some vector of the
universe to lie in a term fails here). -/
theorem not_exists_indexingSequence_space_eq_bot :
    ¬ ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse Unit U)
      (s : 𝒰.IndexingSequence), ∀ n, s.space n = ⊥ := fun ⟨_, _, _, 𝒰, s, hs⟩ => by
  obtain ⟨u, hu, -⟩ := 𝒰.exists_fixed
  obtain ⟨n, hn⟩ := s.exists_mem u
  rw [hs n] at hn
  exact hu ((Submodule.mem_bot ℝ).1 hn)

/-- The indexing sequences of a coordinate-free universe are the indexing sequences
`Topology.GUniverse.IndexingSequence` of the universe with the same action: a sequence of
subspaces is the sequence of terms of one exactly when it is that of the other. -/
theorem IndexingSequence.exists_iff_exists_topology (𝒰 : GUniverse G U)
    (A : ℕ → Submodule ℝ U) :
    (∃ s : 𝒰.IndexingSequence, s.space = A) ↔
      ∃ t : (Topology.GUniverse.ofCoordinateFree 𝒰).IndexingSequence, t.toFun = A := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨⟨s.space, fun i => (s.space_mem i).1, fun i g v hv => (s.space_mem i).2 g v hv,
      fun i => s.monotone_space (Nat.le_succ i), s.space_zero,
      Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 (s.exists_mem u)⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨t.toFun, fun n => ⟨t.finiteDimensional n, fun g v hv => t.act_mem n g v hv⟩,
      monotone_nat_of_le_succ t.le_succ, t.zero_eq,
      fun u => Set.mem_iUnion.1 (t.iUnion_eq ▸ Set.mem_univ u)⟩, rfl⟩

end CoordinateFree.LMSUniverseSanity
