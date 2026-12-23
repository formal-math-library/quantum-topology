import Canon.AlgebraicGeometry.Perverse.Semismall.Classical
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Analysis.Complex.Basic
import Canon.AlgebraicGeometry.Perverse.SingularSupport.AllSheaves.Sanity

namespace AlgebraicGeometry_Perverse_Semismall_Classical_Sanity

open CategoryTheory AlgebraicGeometry Polynomial

variable {T : Type*} [TopologicalSpace T]

lemma dim_ne_bot [h : Nonempty T] : topologicalKrullDim T ≠ ⊥ := by
  obtain ⟨x⟩ := h
  have : Nonempty (TopologicalSpace.IrreducibleCloseds T) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact fun h =>
    not_isEmpty_of_nonempty (TopologicalSpace.IrreducibleCloseds T) (Order.krullDim_eq_bot_iff.mp h)

lemma dim_eq_zero [Subsingleton T] [Nonempty T] : topologicalKrullDim T = 0 :=
  le_antisymm (topologicalKrullDim_zero_of_discreteTopology T) <| by
    have := dim_ne_bot (T := T)
    revert this
    induction topologicalKrullDim T using WithBot.recBotCoe with
    | bot => exact fun h => (h rfl).elim
    | coe n => exact fun _ => by exact_mod_cast (zero_le : (0 : ℕ∞) ≤ n)

/-- `dim 𝔸²_ℂ = 2`. -/
lemma dim_plane : topologicalKrullDim (Spec (.of ℂ[X][X])) = ((2 : ℕ) : WithBot ℕ∞) := by
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℂ[X][X]).trans ?_
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  rfl

/-- The complex points of `Spec ℂ` over the identity: one point. -/
lemma subsingleton_complexPoints_spec :
    Subsingleton (Scheme.ComplexPoints (Spec (.of ℂ)) (𝟙 (Spec (.of ℂ)))) :=
  ⟨fun p q => Subtype.ext (by rw [← Category.comp_id p.1, p.2, ← Category.comp_id q.1, q.2])⟩

/-- Over a one-point base every map is a topologically locally trivial fibration. -/
theorem isTopLocallyTrivial_of_subsingleton {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    [Subsingleton B] (π : Z → B) : Scheme.IsTopLocallyTrivial π := fun _ =>
  ⟨Set.univ, isOpen_univ, trivial, π ⁻¹' Set.univ, inferInstance,
    { toFun := fun z => (⟨π z, trivial⟩, z)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun :=
        (continuous_of_const fun _ _ => Subsingleton.elim _ _).prodMk continuous_id
      continuous_invFun := continuous_snd },
    fun _ => Subsingleton.elim _ _⟩

end AlgebraicGeometry_Perverse_Semismall_Classical_Sanity

namespace RT.Witnesses.AlgebraicGeometry.Perverse.Semismall.Classical

open CategoryTheory _root_.AlgebraicGeometry Polynomial

/-- `Spec ℂ` is a nonsingular subset of itself. -/
theorem isNonsingularSubset_univ_spec :
    Scheme.IsNonsingularSubset (𝟙 (Spec (.of ℂ))) Set.univ :=
  ⟨Spec (.of ℂ), 𝟙 _, inferInstance, Set.range_eq_univ.2 fun x => ⟨x, rfl⟩, inferInstance⟩

/-- The one-stratum stratification for the structure map `sX : X ⟶ Spec ℂ`: the point, over which
`X(ℂ) → pt` is the trivial fibration with fibre `X(ℂ)`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (p. 55).
Catalogue: rt-def-relevant-stratum. -/
noncomputable def toPoint {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) :
    Scheme.Hom.StratificationFor (sY := 𝟙 (Spec (.of ℂ))) sX (Category.comp_id sX) where
  ι := Unit
  finite := inferInstance
  stratum := fun _ => Set.univ
  isLocallyClosed := fun _ => isClosed_univ.isLocallyClosed
  pairwise_disjoint := fun i j h => (h (Subsingleton.elim i j)).elim
  iUnion_eq := Set.iUnion_const _
  nonsingular := fun _ => isNonsingularSubset_univ_spec
  locallyTrivial := fun _ =>
    haveI := AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.subsingleton_complexPoints_spec
    AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.isTopLocallyTrivial_of_subsingleton _

/-- The one-stratum stratification for `𝔸²_ℂ → Spec ℂ` (fibre `ℂ²`).
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (p. 55).
Catalogue: rt-def-relevant-stratum. -/
noncomputable def planeToPoint :
    Scheme.Hom.StratificationFor (sY := 𝟙 (Spec (.of ℂ)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X][X]))) (Category.comp_id _) :=
  toPoint _

end RT.Witnesses.AlgebraicGeometry.Perverse.Semismall.Classical

namespace AlgebraicGeometry.Scheme

open CategoryTheory Polynomial

/-- `f(ℂ)` of the identity is the identity. Catches a map of points not given by composition.
Catalogue: rt-def-relevant-stratum. -/
theorem complexPointsMap_id {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) :
    complexPointsMap (𝟙 X) (Category.id_comp sX) = id :=
  funext fun p => Subtype.ext (Category.comp_id p.1)

/-- `f(ℂ)` as a morphism of spaces has the map `f(ℂ)` as underlying function.
Catalogue: rt-def-relevant-stratum. -/
theorem complexPointsHom_apply {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)} (f : X ⟶ Y) (hf : f ≫ sY = sX) (p : ComplexPoints X sX) :
    complexPointsHom f hf p = complexPointsMap f hf p :=
  rfl

/-- `stratumMap` is `f(ℂ)` on points. Catalogue: rt-def-relevant-stratum. -/
theorem stratumMap_coe {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (S : Set Y) (p) :
    (stratumMap f hf S p : ComplexPoints Y sY) = complexPointsMap f hf p.1 :=
  rfl

/-- A product projection `B × F → B` is locally trivial. Catalogue: rt-def-relevant-stratum. -/
theorem isTopLocallyTrivial_fst (B F : Type) [TopologicalSpace B] [TopologicalSpace F] :
    IsTopLocallyTrivial (Prod.fst : B × F → B) := fun _ =>
  ⟨Set.univ, isOpen_univ, trivial, F, inferInstance,
    { toFun := fun z => (⟨z.1.1, trivial⟩, z.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop },
    fun _ => rfl⟩

/-- The empty subset is nonsingular (the empty scheme is smooth). Catches a definition asking for
a nonempty subset. Catalogue: rt-def-relevant-stratum. -/
theorem isNonsingularSubset_empty {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) :
    IsNonsingularSubset sY ∅ :=
  ⟨∅, Scheme.emptyTo Y, inferInstance, Set.range_eq_empty _, inferInstance⟩

namespace Hom.StratificationFor

/-- `𝔸²_ℂ → Spec ℂ`: the point is relevant for no `d`. Its fibre is `𝔸²`, so `d = 2`, and then
`dim S + 2 d = 4 ≠ 2`. The bare equation `0 + 2 d = 2` would take `d = 1`. Catches a relevance
condition with `d` not tied to the fibres. Under `DCMRegime`, `𝔸² → pt` is not proper, so this
statement holds by the regime alone, not catching a dropped fibre-dimension tie.
Catalogue: rt-def-relevant-stratum. -/
theorem not_isRelevant_univ_plane :
    ∀ (𝒮 : Scheme.Hom.StratificationFor (sY := 𝟙 (Spec (.of ℂ)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X][X]))) (Category.comp_id _)) (d : ℕ),
      ¬ 𝒮.IsRelevant Set.univ d := by
  rintro 𝒮 d ⟨-, -, -, hd, hS⟩
  obtain ⟨y⟩ : Nonempty ↥(Spec (.of ℂ)) := inferInstance
  have hfib := hd y trivial
  have huniv : (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X][X]))) ⁻¹' {y} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [huniv, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph,
    AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.dim_plane] at hfib
  rw [AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.dim_plane,
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph,
    AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.dim_eq_zero, zero_add] at hS
  have h1 : 2 = d := by exact_mod_cast hfib
  have h2 : 2 * d = 2 := by exact_mod_cast hS
  omega

/-- The identity of `Spec ℂ`: the point is a relevant stratum of its one-stratum stratification,
with `d = 0`. Catches unsatisfiable relevance. Catalogue: rt-def-relevant-stratum. -/
theorem isRelevant_univ_spec :
    (RT.Witnesses.AlgebraicGeometry.Perverse.Semismall.Classical.toPoint
      (𝟙 (Spec (.of ℂ)))).IsRelevant Set.univ 0 := by
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, ⟨(), rfl⟩,
    Set.univ_nonempty, fun y _ => ?_, ?_⟩
  · have : Nonempty ↥((𝟙 (Spec (.of ℂ)) : Spec (.of ℂ) ⟶ _) ⁻¹' {y}) := ⟨⟨y, rfl⟩⟩
    simpa only [id_base, TopCat.hom_id, ContinuousMap.coe_id, Set.preimage_id_eq, id_eq,
      CharP.cast_eq_zero] using AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.dim_eq_zero
  · simp only [AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.dim_eq_zero, mul_zero,
      CharP.cast_eq_zero, add_zero]

end Hom.StratificationFor

end AlgebraicGeometry.Scheme

namespace TopCat

open CategoryTheory AlgebraicGeometry

/-- The local system of a relevant stratum is the free-`d` helper `relevantStratumLocalSystem`
of `f(ℂ)` on `S(ℂ)`, at the `d` tied to `f` and `S`.
Catalogue: rt-con-monodromy-local-system-relevant-stratum. -/
theorem relevantLocalSystem_eq (k : Type) [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {f : X ⟶ Y} {hf : f ≫ sY = sX}
    (𝒮 : Scheme.Hom.StratificationFor f hf) (S : Set Y) (d : ℕ) (h : 𝒮.IsRelevant S d) :
    relevantLocalSystem k 𝒮 S d h =
      relevantStratumLocalSystem k (Scheme.complexPointsHom f hf) (Scheme.analyticPreimage sY S)
        d :=
  rfl

end TopCat

namespace LieAlgebra

/-- The restricted `ℚ`-action is the `ℂ`-action of the rational scalar. Catches another
`ℚ`-structure. Catalogue: rt-con-monodromy-representation-adjoint-quotient-fibration. -/
theorem ratLieAlgebraOfComplex_smul (L : Type) [LieRing L] [LieAlgebra ℂ L] (q : ℚ) (x : L) :
    (ratLieAlgebraOfComplex L).toSMul.smul q x = (q : ℂ) • x :=
  rfl

/-- The adjoint group of an abelian Lie algebra is trivial, for any `ℚ`-structure. -/
theorem AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.adjointGroup_eq_bot (L : Type)
    [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℚ L] [IsLieAbelian L] : adjointGroup L = ⊥ := by
  rw [adjointGroup, Subgroup.closure_eq_bot_iff]
  rintro e ⟨x, h, rfl⟩
  have hD : (LieDerivation.ad ℂ L x).toLinearMap = 0 := by
    ext z
    rw [LinearMap.zero_apply, LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply]
    exact trivial_lie_zero L L x z
  ext z
  change IsNilpotent.exp (LieDerivation.ad ℂ L x).toLinearMap z = z
  rw [hD, IsNilpotent.exp_zero, Module.End.one_apply]

/-- For an abelian Lie algebra the adjoint-quotient fibration is injective (its fibre `G / T` is a
point). Catches a quotient by a relation coarser than adjoint conjugacy.
Catalogue: rt-con-monodromy-representation-adjoint-quotient-fibration. -/
theorem adjointQuotientFibration_injective (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℂ L]
    [T2Space L] [IsLieAbelian L] : Function.Injective (adjointQuotientFibration L) := by
  let _ : LieAlgebra ℚ L := ratLieAlgebraOfComplex L
  intro x y hxy
  have := Quot.eqvGen_exact hxy
  clear hxy
  induction this with
  | rel a b h =>
    obtain ⟨g, hg, hab⟩ := h
    rw [AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.adjointGroup_eq_bot,
      Subgroup.mem_bot] at hg
    subst hg
    exact Subtype.ext hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A nonzero complex vector space with the discrete topology has no continuous scalar action:
the binders of `adjointQuotientFibration` exclude the discrete `sl₂(ℂ)`. -/
theorem AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.not_continuousSMul_of_discrete
    (L : Type) [AddCommGroup L] [Module ℂ L] [TopologicalSpace L] [DiscreteTopology L]
    [Nontrivial L] : ¬ ContinuousSMul ℂ L := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hc : Continuous fun c : ℂ => c • x := continuous_id.smul continuous_const
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp only [zero_smul, one_smul] at this
  exact hx this.symm

/-- Two topologies on a finite-dimensional complex vector space that both satisfy the binders of
`adjointQuotientFibration` are equal. -/
theorem AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.topology_unique (L : Type)
    [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L] (t₁ t₂ : TopologicalSpace L)
    (h₁ : @IsTopologicalAddGroup L t₁ _) (h₁' : @ContinuousSMul ℂ L _ _ t₁) (h₁'' : @T2Space L t₁)
    (h₂ : @IsTopologicalAddGroup L t₂ _) (h₂' : @ContinuousSMul ℂ L _ _ t₂)
    (h₂'' : @T2Space L t₂) : t₁ = t₂ := by
  have key : ∀ (s₁ s₂ : TopologicalSpace L), @IsTopologicalAddGroup L s₁ _ →
      @ContinuousSMul ℂ L _ _ s₁ → @T2Space L s₁ → @IsTopologicalAddGroup L s₂ _ →
      @ContinuousSMul ℂ L _ _ s₂ → s₁ ≤ s₂ := by
    intro s₁ s₂ a₁ a₂ a₃ b₁ b₂
    rw [← continuous_id_iff_le]
    exact @LinearMap.continuous_of_finiteDimensional ℂ _ L _ _ s₁ a₁ a₂ L _ _ s₂ b₁ b₂ _ a₃ _
      (LinearMap.id : L →ₗ[ℂ] L)
  exact le_antisymm (key t₁ t₂ h₁ h₁' h₁'' h₂ h₂') (key t₂ t₁ h₂ h₂' h₂'' h₁ h₁')

/-- The monodromy of the identity loop is the identity. Catalogue:
rt-con-monodromy-representation-adjoint-quotient-fibration. -/
theorem adjointQuotientFibrationMonodromy_one (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [Module.Finite ℂ L] [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℂ L]
    [T2Space L] [LieAlgebra.IsSemisimple ℂ L] (k : Type) [Field k] (j : ℕ)
    (T : (TopCat.fiberCohomology k (adjointQuotientFibration L) j).Transport) (b) :
    adjointQuotientFibrationMonodromy L k j T b 1 = 1 :=
  map_one _

/-- In `FundamentalGroup`, `γ * δ` is the loop `δ` followed by `γ` (the product convention of
`adjointQuotientFibrationMonodromy`). -/
theorem AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.fundamentalGroup_mul (X : Type)
    [TopologicalSpace X] (x : X) (γ δ : FundamentalGroup X x) :
    γ * δ = Path.Homotopic.Quotient.trans δ γ :=
  rfl

end LieAlgebra

namespace AlgebraicGeometry_Perverse_Semismall_Classical_Sanity

open CategoryTheory AlgebraicGeometry Polynomial SingularSupportAllSheavesSanity
open scoped Topology

/-- `z ↦ z²` on `𝔸¹_ℂ`. -/
noncomputable abbrev sqMap : affineLine ⟶ affineLine :=
  Spec.map (CommRingCat.ofHom (expand ℂ 2).toRingHom)

theorem sqMap_comp : sqMap ≫ affineLineMap = affineLineMap := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun a => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      expand_C]

theorem affinePt_injective : Function.Injective affinePt := fun a b h => by
  rw [← eval_affinePt_X a, ← eval_affinePt_X b]
  congr 1

theorem complexPointsMap_affinePt (c : ℂ) :
    Scheme.complexPointsMap sqMap sqMap_comp (affinePt c) = affinePt (c ^ 2) := by
  apply Subtype.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine Polynomial.ringHom_ext (fun a => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, coe_evalRingHom, RingHom.coe_coe,
      Function.comp_apply, expand_C, eval_C]) (by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, coe_evalRingHom, RingHom.coe_coe,
      Function.comp_apply, expand_X, Polynomial.eval_pow, eval_X])

/-- `z ↦ z²` is not locally trivial over `𝔸¹(ℂ)`: one point over `0`, two over `c² ≠ 0`. -/
theorem not_isTopLocallyTrivial_sq :
    ¬ Scheme.IsTopLocallyTrivial (Scheme.stratumMap sqMap sqMap_comp Set.univ) := by
  intro h
  have hS : ∀ p, p ∈ Scheme.analyticPreimage affineLineMap (Set.univ : Set affineLine) :=
    fun _ _ => Set.mem_univ _
  let g : ℂ → Scheme.analyticPreimage affineLineMap (Set.univ : Set affineLine) :=
    fun c => ⟨affinePt c, hS _⟩
  have hg : Continuous g := continuous_affinePt.subtype_mk _
  obtain ⟨U, hU, h0U, F, _, φ, hφ⟩ := h (g 0)
  let z : ℂ → (Scheme.complexPointsMap sqMap sqMap_comp ⁻¹'
      Scheme.analyticPreimage affineLineMap (Set.univ : Set affineLine)) :=
    fun c => ⟨affinePt c, hS _⟩
  have hz : ∀ c, Scheme.stratumMap sqMap sqMap_comp Set.univ (z c) = g (c ^ 2) := fun c =>
    Subtype.ext (complexPointsMap_affinePt c)
  have hnb : ∀ᶠ c in 𝓝 (0 : ℂ), g (c ^ 2) ∈ U := by
    have h1 : Continuous fun c : ℂ => g (c ^ 2) := hg.comp (continuous_pow 2)
    exact h1.continuousAt (x := 0) (hU.mem_nhds (by simpa using h0U))
  obtain ⟨c₁, hc₁, hc₁0⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (s := ({0}ᶜ : Set ℂ)) hnb).and
      self_mem_nhdsWithin).exists
  have hw : ∀ c, g (c ^ 2) ∈ U → z c ∈ Scheme.stratumMap sqMap sqMap_comp Set.univ ⁻¹' U :=
    fun c hc => by rw [Set.mem_preimage, hz]; exact hc
  have hF : ∀ f₁ f₂ : F, f₁ = f₂ := by
    have key : ∀ f : F, (φ.symm (⟨g 0, h0U⟩, f)).1 = z 0 := by
      intro f
      have hq : Scheme.stratumMap sqMap sqMap_comp Set.univ (φ.symm (⟨g 0, h0U⟩, f)).1 = g 0 := by
        rw [← hφ, φ.apply_symm_apply]
      obtain ⟨a, ha⟩ := affinePt_surjective (φ.symm (⟨g 0, h0U⟩, f)).1.1
      have hqa : (φ.symm (⟨g 0, h0U⟩, f)).1 = z a := Subtype.ext ha.symm
      rw [hqa, hz] at hq
      have h2 : a ^ 2 = 0 := by
        have := affinePt_injective (congrArg Subtype.val hq)
        simpa using this
      rw [hqa, pow_eq_zero_iff two_ne_zero |>.1 h2]
    intro f₁ f₂
    have e : φ.symm (⟨g 0, h0U⟩, f₁) = φ.symm (⟨g 0, h0U⟩, f₂) :=
      Subtype.ext ((key f₁).trans (key f₂).symm)
    exact congrArg Prod.snd (φ.symm.injective e)
  have heq : φ ⟨z c₁, hw c₁ hc₁⟩ = φ ⟨z (-c₁), hw (-c₁) (by rw [neg_sq]; exact hc₁)⟩ := by
    refine Prod.ext (Subtype.ext ?_) (hF _ _)
    rw [hφ, hφ]
    change Scheme.stratumMap sqMap sqMap_comp Set.univ (z c₁) =
      Scheme.stratumMap sqMap sqMap_comp Set.univ (z (-c₁))
    rw [hz, hz, neg_sq]
  have := affinePt_injective (congrArg (fun w => w.1.1) (φ.injective heq))
  exact hc₁0 (show c₁ = 0 by linear_combination this / 2)

end AlgebraicGeometry_Perverse_Semismall_Classical_Sanity

namespace AlgebraicGeometry.Scheme.Hom.StratificationFor

open CategoryTheory Polynomial

/-- `z ↦ z²` on `𝔸¹_ℂ` with `S = 𝔸¹`: `S` is relevant for no stratification for the map and no
`d` (the map is branched at `0`, so it is not locally trivial over `S`), although `S` is locally
closed, every fibre is finite, and `1 + 0 = 1`. Catches relevance without a stratification.
Catalogue: rt-def-relevant-stratum. -/
theorem not_isRelevant_univ_sq :
    ∀ (hf : Spec.map (CommRingCat.ofHom (expand ℂ 2).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (C : ℂ →+* ℂ[X])) = Spec.map (CommRingCat.ofHom C))
      (𝒮 : Scheme.Hom.StratificationFor _ hf) (d : ℕ), ¬ 𝒮.IsRelevant Set.univ d := by
  rintro hf 𝒮 d ⟨-, ⟨i, hi⟩, -⟩
  have := 𝒮.locallyTrivial i
  rw [hi] at this
  exact AlgebraicGeometry_Perverse_Semismall_Classical_Sanity.not_isTopLocallyTrivial_sq this

end AlgebraicGeometry.Scheme.Hom.StratificationFor

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Polynomial

/-- The identity of `Spec ℂ` is in the standing regime: it is proper and surjective, and the point
is connected and smooth over `ℂ`. Catches an unsatisfiable regime.
Catalogue: rt-def-relevant-stratum. -/
theorem dcmRegime_id_spec : DCMRegime (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℂ))) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- A relevant stratum asks that `f` be proper (the source's standing hypothesis, which the
stalk of the local system of a relevant stratum needs for proper base change).
Catalogue: rt-def-relevant-stratum. -/
theorem StratificationFor.isProper_of_isRelevant {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)} {f : X ⟶ Y} {hf : f ≫ sY = sX} (𝒮 : StratificationFor f hf)
    (S : Set Y) (d : ℕ) (h : 𝒮.IsRelevant S d) : IsProper f :=
  h.1.isProper

/-- `pt ⊔ pt → pt`, written `Spec (Fin 2 → ℂ) → Spec ℂ`: the point is relevant for no
stratification for the map and no `d`, since the source is not connected; yet the point is a
stratum, the fibre (all of the source) has dimension `0`, `0 + 2 · 0 = 0 = dim X`, and the map is
finite, surjective and étale. Catches relevance without a connected source.
Catalogue: rt-def-relevant-stratum. -/
theorem StratificationFor.not_isRelevant_univ_twoPoints :
    ∀ (𝒮 : Scheme.Hom.StratificationFor (sY := 𝟙 (Spec (.of ℂ)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Fin 2 → ℂ)))) (Category.comp_id _)) (d : ℕ),
      ¬ 𝒮.IsRelevant Set.univ d := by
  rintro 𝒮 d ⟨h, -⟩
  have hc : ConnectedSpace (PrimeSpectrum (Fin 2 → ℂ)) := h.connected
  let e : Fin 2 → ℂ := Pi.single 0 1
  have he : IsIdempotentElem e := by
    funext i
    fin_cases i <;> simp [e]
  rcases isClopen_iff.1 (PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩).isClopen with h | h
  · have h' : PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩ = ⊥ :=
      TopologicalSpace.Clopens.ext h
    have h'' := congrArg PrimeSpectrum.isIdempotentElemEquivClopens.symm h'
    rw [PrimeSpectrum.isIdempotentElemEquivClopens.symm_apply_apply,
      PrimeSpectrum.isIdempotentElemEquivClopens_symm_bot] at h''
    have := congrFun (congrArg Subtype.val h'') 0
    simp [e] at this
  · have h' : PrimeSpectrum.isIdempotentElemEquivClopens ⟨e, he⟩ = ⊤ :=
      TopologicalSpace.Clopens.ext h
    have h'' := congrArg PrimeSpectrum.isIdempotentElemEquivClopens.symm h'
    rw [PrimeSpectrum.isIdempotentElemEquivClopens.symm_apply_apply,
      PrimeSpectrum.isIdempotentElemEquivClopens_symm_top] at h''
    have := congrFun (congrArg Subtype.val h'') 1
    simp [e] at this

/-- `Spec ℂ[ε] → pt`, with `ℂ[ε] = ℂ[X] ⧸ (X²)`: the point is relevant for no stratification for
the map and no `d`, since `ℂ[ε]` is not smooth over `ℂ` (a lift of `ε ↦ t` along
`ℂ[t] ⧸ (t³) → ℂ[t] ⧸ (t²)` would square to `t² ≠ 0`); yet the point is a stratum, the fibre (one
point) has dimension `0`, `0 + 2 · 0 = 0 = dim X`, and the map is finite and surjective with a
connected source. Catches relevance without a nonsingular source.
Catalogue: rt-def-relevant-stratum. -/
theorem StratificationFor.not_isRelevant_univ_dualNumbers :
    ∀ (𝒮 : Scheme.Hom.StratificationFor (sY := 𝟙 (Spec (.of ℂ)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (AdjoinRoot (X ^ 2 : ℂ[X])))))
        (Category.comp_id _)) (d : ℕ),
      ¬ 𝒮.IsRelevant Set.univ d := by
  rintro 𝒮 d ⟨h, -⟩
  have hs := h.smooth
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap] at hs
  have ht3 : (AdjoinRoot.root (X ^ 3 : ℂ[X])) ^ 3 = 0 := by
    have h := AdjoinRoot.mk_self (f := (X ^ 3 : ℂ[X]))
    rwa [map_pow, AdjoinRoot.mk_X] at h
  have ht2 : (AdjoinRoot.root (X ^ 3 : ℂ[X])) ^ 2 ≠ 0 := by
    intro h
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero] at h
    have := Polynomial.natDegree_le_of_dvd h (pow_ne_zero 2 X_ne_zero)
    simp at this
  have hr2 : (AdjoinRoot.root (X ^ 2 : ℂ[X])) ^ 2 = 0 := by
    have h := AdjoinRoot.mk_self (f := (X ^ 2 : ℂ[X]))
    rwa [map_pow, AdjoinRoot.mk_X] at h
  set t := AdjoinRoot.root (X ^ 3 : ℂ[X])
  let I : Ideal (AdjoinRoot (X ^ 3 : ℂ[X])) := Ideal.span {t ^ 2}
  have hI : IsNilpotent I := by
    refine ⟨2, ?_⟩
    rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    rw [show t ^ (2 * 2) = t ^ 3 * t by ring, ht3, zero_mul]
  have hmem : (Ideal.Quotient.mk I t) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let g : AdjoinRoot (X ^ 2 : ℂ[X]) →ₐ[ℂ] AdjoinRoot (X ^ 3 : ℂ[X]) ⧸ I :=
    AdjoinRoot.liftAlgHom (X ^ 2 : ℂ[X]) (Algebra.ofId ℂ _) (Ideal.Quotient.mk I t)
      (by simpa using hmem)
  let φ := Algebra.FormallySmooth.lift I hI g
  have h1 : Ideal.Quotient.mk I (φ (AdjoinRoot.root _)) = Ideal.Quotient.mk I t := by
    rw [Algebra.FormallySmooth.mk_lift]
    simp [g]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : φ (AdjoinRoot.root (X ^ 2 : ℂ[X])) ^ 2 = 0 := by
    rw [← map_pow, hr2, map_zero]
  have h3 : φ (AdjoinRoot.root (X ^ 2 : ℂ[X])) = t + t ^ 2 * c := by
    rw [← hc]
    ring
  rw [h3] at h2
  apply ht2
  calc t ^ 2 = (t + t ^ 2 * c) ^ 2 - t ^ 3 * (2 * c + t * c ^ 2) := by ring
    _ = 0 := by rw [h2, ht3]; ring

end AlgebraicGeometry.Scheme.Hom
