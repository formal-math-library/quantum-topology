import Canon.FiniteGauge.GaugeTransformation
import Canon.FiniteGauge.PrincipalBundle.Sanity
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Tests for `FiniteGauge.PrincipalBundleB.IsGaugeTransformation`

* The gauge transformations of `P` are the maps underlying the morphisms from `P` to itself in
  the category of principal bundles. The identity is one, they are closed under composition,
  each is a homeomorphism of the total space and its inverse is a gauge transformation: they
  are the automorphisms of `P`.
* A gauge transformation moves each point within its fibre, by a unique element of the group.
  Over a connected base it is determined by its value at one point.
* Between manifolds it is smooth, as the source requires; for a discrete group these are the
  gauge transformations `PrincipalBundle.GaugeTransformation` of a smooth principal bundle.
* Examples on the product bundle `X × Γ`: left multiplication by an element of `Γ` on the
  second factor is a gauge transformation; right multiplication by `g` is one exactly when `g`
  is central.
* Non-examples: right multiplication by a transposition on the product bundle with the
  symmetric group on three letters, a deck transformation of the covering that does not commute
  with the group; the exchange of the two points of a two-point base, which commutes with the
  group and does not cover the identity; a map over the real line that multiplies by `-1`
  exactly over the positive half-line, which is not continuous.
-/

namespace FiniteGauge.PrincipalBundleB.IsGaugeTransformation

open CategoryTheory MulOpposite Topology

universe u v

section General

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {P : PrincipalBundleB Γ X}
  {φ ψ : P.TotalSpace → P.TotalSpace}

/-- The gauge transformations of `P` are the maps of the total space underlying the morphisms
from `P` to itself. -/
theorem iff_exists_hom : P.IsGaugeTransformation φ ↔ ∃ f : P ⟶ P, Hom.toFun f = φ :=
  ⟨fun h => ⟨⟨φ, h.1, h.2.1, h.2.2⟩, rfl⟩,
    fun ⟨f, hf⟩ => hf ▸ ⟨f.continuous_toFun, f.map_smul', f.proj_toFun⟩⟩

/-- The identity is a gauge transformation. -/
theorem id : P.IsGaugeTransformation id :=
  ⟨continuous_id, fun _ _ => rfl, fun _ => rfl⟩

/-- The composite of two gauge transformations is a gauge transformation. -/
theorem comp (hφ : P.IsGaugeTransformation φ) (hψ : P.IsGaugeTransformation ψ) :
    P.IsGaugeTransformation (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, fun g p => by simp only [Function.comp_apply, hφ.2.1, hψ.2.1],
    fun p => by simp only [Function.comp_apply, hψ.2.2, hφ.2.2]⟩

/-- A gauge transformation is a homeomorphism of the total space. -/
theorem isHomeomorph (h : P.IsGaugeTransformation φ) : IsHomeomorph φ :=
  hom_isHomeomorph (P := P) (Q := P) ⟨φ, h.1, h.2.1, h.2.2⟩

/-- A gauge transformation is an automorphism: it has an inverse, which is a gauge
transformation. -/
theorem exists_inverse (h : P.IsGaugeTransformation φ) :
    ∃ ψ : P.TotalSpace → P.TotalSpace, P.IsGaugeTransformation ψ ∧ ψ ∘ φ = _root_.id ∧
      φ ∘ ψ = _root_.id := by
  let f : P ⟶ P := ⟨φ, h.1, h.2.1, h.2.2⟩
  have := hom_isIso f
  refine ⟨Hom.toFun (inv f), iff_exists_hom.2 ⟨inv f, rfl⟩, ?_, ?_⟩
  · exact congrArg Hom.toFun (IsIso.hom_inv_id f)
  · exact congrArg Hom.toFun (IsIso.inv_hom_id f)

/-- A gauge transformation moves each point within its fibre: by a unique element of the
group. -/
theorem existsUnique_smul_eq (h : P.IsGaugeTransformation φ) (p : P.TotalSpace) :
    ∃! g : Γᵐᵒᵖ, g • p = φ p :=
  PrincipalBundleB.existsUnique_smul_eq P (h.2.2 p).symm

/-- Over a connected base a gauge transformation is determined by its value at one point. -/
theorem eq_of_apply_eq [PreconnectedSpace X] (hφ : P.IsGaugeTransformation φ)
    (hψ : P.IsGaugeTransformation ψ) (p : P.TotalSpace) (h : φ p = ψ p) : φ = ψ :=
  congrArg Hom.toFun (hom_eq_of_apply_eq (P := P) (Q := P) ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩
    ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩ p h)

end General

section Smooth

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (n : WithTop ℕ∞) {Γ : Type v} [Group Γ]

/-- The source's gauge transformations are smooth maps. Over a manifold `X`, when the total
space is a manifold and the projection a local diffeomorphism, a map of the total space that
commutes with the group and covers the identity is a gauge transformation exactly when it is
smooth. -/
theorem iff_contMDiff {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    {P : PrincipalBundleB Γ X} [ChartedSpace H P.TotalSpace]
    (hP : IsLocalDiffeomorph I I n P.proj) (φ : P.TotalSpace → P.TotalSpace)
    (hsmul : ∀ (g : Γᵐᵒᵖ) (p : P.TotalSpace), φ (g • p) = g • φ p)
    (hproj : ∀ p : P.TotalSpace, P.proj (φ p) = P.proj p) :
    P.IsGaugeTransformation φ ↔ ContMDiff I I n φ :=
  iff_exists_hom.trans (exists_hom_toFun_eq_iff_contMDiff I n hP hP φ hsmul hproj)

end Smooth

section Manifolds

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  {X : Type u} [TopologicalSpace X]

/-- For a discrete group, a principal bundle in the sense of `PrincipalBundle` is the quotient
covering map of a `FiniteGauge.PrincipalBundleB`. -/
theorem isQuotientCoveringMap_proj (P : PrincipalBundle.{max u v} Γ X) :
    IsQuotientCoveringMap P.proj Γᵐᵒᵖ := by
  refine IsPrincipalBundle.isQuotientCoveringMap fun b => ?_
  obtain ⟨e, hb, he⟩ := P.exists_trivialization b
  let c : Γ ≃ₜ Γᵐᵒᵖ :=
    { toFun := fun x => op x⁻¹
      invFun := fun y => y.unop⁻¹
      left_inv := fun x => inv_inv x
      right_inv := fun y => by simp
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine ⟨e.transFiberHomeomorph c, hb, fun p (hp : p ∈ e.source) g => ?_⟩
  have hg : g • p ∈ e.source := by
    rw [e.mem_source, P.proj_smul]; exact e.mem_source.1 hp
  refine ⟨hg, ?_⟩
  rw [Bundle.Trivialization.transFiberHomeomorph_apply,
    Bundle.Trivialization.transFiberHomeomorph_apply]
  have h2 : (e (g • p)).2 = (e p).2 * g.unop := he p hp g.unop
  refine Prod.ext ?_ ?_
  · show (e (g • p)).1 = (e p).1
    rw [e.coe_fst hg, e.coe_fst hp, P.proj_smul]
  · show op (e (g • p)).2⁻¹ = op (e p).2⁻¹ * g⁻¹
    rw [h2, mul_inv_rev]
    rfl

/-- The gauge transformations of a smooth principal bundle, in the sense of
`PrincipalBundle.GaugeTransformation`, are for a discrete group exactly the gauge transformations
of the same bundle in this sense: when the projection is a local diffeomorphism, a map of the
total space is one exactly when it underlies one of those. -/
theorem iff_exists_gaugeTransformation [ChartedSpace H X] (P : PrincipalBundle.{max u v} Γ X)
    [ChartedSpace H P.E] (hP : IsLocalDiffeomorph I I ∞ P.proj) (φ : P.E → P.E) :
    (PrincipalBundleB.mk P.E P.proj (isQuotientCoveringMap_proj P)).IsGaugeTransformation φ ↔
      ∃ ψ : P.GaugeTransformation I, ⇑ψ.toDiffeomorph = φ := by
  let Q : PrincipalBundleB Γ X := ⟨P.E, P.proj, isQuotientCoveringMap_proj P⟩
  let : ChartedSpace H Q.TotalSpace := ‹ChartedSpace H P.E›
  constructor
  · intro h
    obtain ⟨χ, hχ, h1, h2⟩ := exists_inverse h
    exact ⟨⟨⟨⟨φ, χ, congrFun h1, congrFun h2⟩,
      (iff_contMDiff I ∞ (P := Q) hP φ h.2.1 h.2.2).1 h,
      (iff_contMDiff I ∞ (P := Q) hP χ hχ.2.1 hχ.2.2).1 hχ⟩,
      h.2.2, fun g p => h.2.1 (op g) p⟩, rfl⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ.toDiffeomorph.continuous, fun g p => ψ.map_smul g.unop p, ψ.proj_apply⟩

end Manifolds

section Product

/-- The product bundle `X × Γ` over `X`, with `Γ` discrete, acting by right multiplication on
the second factor, and with the first projection: the trivial principal `Γ`-bundle. -/
abbrev productBundle (Γ : Type v) [Group Γ] (X : Type u) [TopologicalSpace X] :
    PrincipalBundleB Γ X :=
  @PrincipalBundleB.mk Γ _ X _ (X × Γ) (@instTopologicalSpaceProd X Γ _ ⊥)
    (IsQuotientCoveringMap.prodRightMulAction X Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X Γ)

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- Example: left multiplication by an element of `Γ` on the second factor is a gauge
transformation of the product bundle. -/
theorem isGaugeTransformation_mulLeft (γ : Γ) :
    (productBundle Γ X).IsGaugeTransformation fun p : X × Γ => ((p.1, γ * p.2) : X × Γ) :=
  iff_exists_hom.2 ⟨trivialLeftMul γ, rfl⟩

/-- Right multiplication by `g` on the second factor, the action of `g` itself, is a gauge
transformation of the product bundle over a non-empty base exactly when `g` is central. -/
theorem isGaugeTransformation_mulRight_iff [Nonempty X] (g : Γ) :
    (productBundle Γ X).IsGaugeTransformation (fun p : X × Γ => ((p.1, p.2 * g) : X × Γ)) ↔
      g ∈ Subgroup.center Γ := by
  rw [iff_exists_hom, ← exists_hom_eq_smul_iff (X := X) g]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, fun p => congrFun hf p⟩, fun ⟨f, hf⟩ => ⟨f, funext hf⟩⟩

/-- Non-example: on the product bundle over a point with group the symmetric group on three
letters, right multiplication by a transposition is a deck transformation of the covering,
and not a gauge transformation: it does not commute with the group. -/
theorem not_isGaugeTransformation_mulRight_swap :
    ¬ (productBundle (Equiv.Perm (Fin 3)) Unit).IsGaugeTransformation
      fun p : Unit × Equiv.Perm (Fin 3) => ((p.1, p.2 * Equiv.swap 0 1) : Unit × _) := by
  rw [isGaugeTransformation_mulRight_iff, Subgroup.mem_center_iff]
  intro h
  have h1 := DFunLike.congr_fun (h (Equiv.swap 1 2)) 0
  revert h1
  decide

/-- Non-example: exchanging the two points of a two-point base commutes with the group and is
continuous, and it is not a gauge transformation: it does not cover the identity. -/
theorem not_isGaugeTransformation_not :
    ¬ (productBundle (Equiv.Perm (Fin 3)) Bool).IsGaugeTransformation
      fun p : Bool × Equiv.Perm (Fin 3) => ((!p.1, p.2) : Bool × _) := fun h =>
  Bool.false_ne_true (h.2.2 ((true, 1) : Bool × Equiv.Perm (Fin 3)))

/-- Non-example: over the real line, the map of the product bundle with group `{1, -1}` that
multiplies the second factor by `-1` over the positive half-line only commutes with the group
and covers the identity, and it is not a gauge transformation: it is not continuous. -/
theorem not_isGaugeTransformation_jump :
    ¬ (productBundle ℤˣ ℝ).IsGaugeTransformation
      fun p : ℝ × ℤˣ => ((p.1, if p.1 ≤ 0 then p.2 else -p.2) : ℝ × ℤˣ) := by
  intro h
  have h0 := eq_of_apply_eq h id ((0, 1) : ℝ × ℤˣ) (by simp)
  have h1 := congrArg Prod.snd (congrFun h0 ((1, 1) : ℝ × ℤˣ))
  revert h1
  norm_num

end Product

end FiniteGauge.PrincipalBundleB.IsGaugeTransformation
