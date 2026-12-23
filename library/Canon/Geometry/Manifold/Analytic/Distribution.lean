import Canon.Geometry.Manifold.Analytic.Subanalytic
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Topology.Algebra.Module.Star

universe u

open scoped Manifold Topology ContDiff Distributions CompactConvergenceCLM
open TopologicalSpace CategoryTheory Opposite Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ω M]

set_option linter.overlappingInstances false in
/-- The local predicate of complex-valued real analytic functions. This is Mathlib's
`(contDiffWithinAt_localInvariantProp ω).localPredicate M ℂ`, restated so that `M` may live in any
universe (Mathlib's version needs `ℂ` in the universe of `M`).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def realAnalyticLocalPredicate [FiniteDimensional ℝ E] :
    TopCat.LocalPredicate (fun _ : TopCat.of M => ℂ) where
  pred {_} f := ChartedSpace.LiftProp (ContDiffWithinAtProp I 𝓘(ℝ, ℂ) ω) f
  res {U V} i f h x := by
    have hUV : U ≤ V := leOfHom i
    change ChartedSpace.LiftPropAt _ (f ∘ Opens.inclusion hUV) x
    rw [← (contDiffWithinAt_localInvariantProp ω).liftPropAt_iff_comp_inclusion hUV]
    exact h _
  locality {V} f h x := by
    obtain ⟨U, hxU, i, hU⟩ := h x
    have hG := contDiffWithinAt_localInvariantProp (I := I) (I' := 𝓘(ℝ, ℂ)) ω
    have := (hG.liftPropAt_iff_comp_inclusion (leOfHom i) (f := f) (x := ⟨x, hxU⟩)).2 (hU ⟨x, hxU⟩)
    convert! this

/-- The sheaf `𝒜_M` of complex-valued real analytic functions on `M`, a sheaf of types; for
`M : Type` it is Mathlib's `(contDiffWithinAt_localInvariantProp ω).sheaf M ℂ` (definitionally).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def realAnalyticSheaf : TopCat.Sheaf (Type u) (TopCat.of M) :=
  TopCat.subsheafToTypes (realAnalyticLocalPredicate I M)

/-- The `ℂ`-algebra `𝒜_M(U)` of complex-valued real analytic functions on an open `U ⊆ M`; its
elements are the sections of `realAnalyticSheaf I M` over `U`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def realAnalyticSubalgebra (U : Opens M) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | (realAnalyticLocalPredicate I M).pred f}
  mul_mem' {f g} hf hg := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    ((show ContMDiff I 𝓘(ℝ, ℂ) ω f from hf).prodMk_space (show ContMDiff I 𝓘(ℝ, ℂ) ω g from hg))
  add_mem' {f g} hf hg := (contDiff_add (𝕜 := ℝ) (F := ℂ)).contMDiff.comp
    ((show ContMDiff I 𝓘(ℝ, ℂ) ω f from hf).prodMk_space (show ContMDiff I 𝓘(ℝ, ℂ) ω g from hg))
  algebraMap_mem' c := (contMDiff_const : ContMDiff I 𝓘(ℝ, ℂ) ω fun _ : U => c)

variable {I M} in
/-- Restriction `𝒜_M(U) → 𝒜_M(V)` along `V ≤ U`, a morphism of `ℂ`-algebras.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def realAnalyticRestrict {U V : Opens M} (h : V ≤ U) :
    realAnalyticSubalgebra I M U →ₐ[ℂ] realAnalyticSubalgebra I M V where
  toFun f := ⟨fun x => f.1 ⟨x.1, h x.2⟩, (realAnalyticLocalPredicate I M).res (homOfLE h) f.1 f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- `𝒜_M(U)` is a commutative ring (a shortcut for `Subalgebra.toCommRing`, so that downstream
ring and module instances on `𝒜_M(U)` elaborate).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
instance instCommRingRealAnalyticSubalgebra (U : Opens M) :
    CommRing (realAnalyticSubalgebra I M U) :=
  Subalgebra.toCommRing _

/-- The sections of `𝒜_M` over `U` form a commutative ring.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
instance (U : (Opens (TopCat.of M))ᵒᵖ) : CommRing ((realAnalyticSheaf I M).presheaf.obj U) :=
  inferInstanceAs (CommRing (realAnalyticSubalgebra I M U.unop))

/-- The sections of `𝒜_M` over `U` form a `ℂ`-algebra.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
instance (U : (Opens (TopCat.of M))ᵒᵖ) : Algebra ℂ ((realAnalyticSheaf I M).presheaf.obj U) :=
  inferInstanceAs (Algebra ℂ (realAnalyticSubalgebra I M U.unop))

/-- `𝒜_M` as a presheaf of commutative rings, restriction being restriction of functions.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def realAnalyticPresheafCommRing : TopCat.Presheaf CommRingCat.{u} (TopCat.of M) where
  obj U := CommRingCat.of ((realAnalyticSheaf I M).presheaf.obj U)
  map i := CommRingCat.ofHom (realAnalyticRestrict (I := I) (leOfHom i.unop)).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf `𝒜_M` of complex-valued real analytic functions as a sheaf of commutative rings.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def realAnalyticSheafCommRing : TopCat.Sheaf CommRingCat.{u} (TopCat.of M) where
  obj := realAnalyticPresheafCommRing I M
  property := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _
      (CategoryTheory.forget CommRingCat)]
    exact (realAnalyticSheaf I M).property

set_option linter.overlappingInstances false in
/-- The local predicate of densities with real analytic coefficients: `s y` is the coefficient at
`y` in the chart at `y`; near each `x`, `s y · |det D(φ_y ∘ φ_x⁻¹)(φ_x y)|` (the coefficient in
the chart at `x`) is a real analytic function of `φ_x y`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-sheaf-densities. -/
def densityLocalPredicate [FiniteDimensional ℝ E] :
    TopCat.LocalPredicate (fun _ : TopCat.of M => ℂ) where
  pred {U} s := ∀ x : U, ∃ g : E → ℂ, AnalyticAt ℝ g (extChartAt I x.1 x.1) ∧
    ∀ᶠ y in 𝓝 x.1, ∀ hy : y ∈ U,
      s ⟨y, hy⟩ * ((|(tangentCoordChange I x.1 y y).det| : ℝ) : ℂ) = g (extChartAt I x.1 y)
  res {_ _} i s hs x := by
    obtain ⟨g, hg, h⟩ := hs ⟨x.1, leOfHom i x.2⟩
    exact ⟨g, hg, h.mono fun _ h hy => h (leOfHom i hy)⟩
  locality {_} s hs x := by
    obtain ⟨V, hxV, i, hV⟩ := hs x
    obtain ⟨g, hg, h⟩ := hV ⟨x, hxV⟩
    exact ⟨g, hg, by filter_upwards [h, V.isOpen.mem_nhds hxV] with y h hyV _ using h hyV⟩

/-- The sheaf `ν_M` of densities with real analytic coefficients (in the source, a tensor product
with `ω_M`); a sheaf of types, its sections over `U` being the `𝒜_M(U)`-module
`densitySections I M U`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-sheaf-densities. -/
def densitySheaf : TopCat.Sheaf (Type u) (TopCat.of M) :=
  TopCat.subsheafToTypes (densityLocalPredicate I M)

/-- The densities over `U` as an `𝒜_M(U)`-module (pointwise multiplication of the coefficients),
hence also a `ℂ`-vector space.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-sheaf-densities. -/
def densitySections (U : Opens M) : Submodule (realAnalyticSubalgebra I M U) (U → ℂ) where
  carrier := {s | (densityLocalPredicate I M).pred s}
  add_mem' {s t} hs ht x := by
    obtain ⟨g, hg, h⟩ := hs x
    obtain ⟨g', hg', h'⟩ := ht x
    refine ⟨fun z => g z + g' z, hg.add hg', ?_⟩
    filter_upwards [h, h'] with y h h' hy
    simp only [Pi.add_apply, add_mul, h hy, h' hy]
  zero_mem' x := ⟨fun _ => 0, analyticAt_const,
    Filter.Eventually.of_forall fun _ _ => by simp only [Pi.zero_apply, zero_mul]⟩
  smul_mem' a s hs x := by
    obtain ⟨g, hg, h⟩ := hs x
    classical
    let a' : M → ℂ := fun y => if hy : y ∈ U then a.1 ⟨y, hy⟩ else 0
    have ea : (fun y : U => a' y) = a.1 := funext fun y => dif_pos y.2
    have ha : ContMDiffAt I 𝓘(ℝ, ℂ) ω a' x.1 :=
      contMDiffAt_subtype_iff.1 (ea ▸ (a.2 x : ContMDiffAt I 𝓘(ℝ, ℂ) ω a.1 x))
    obtain ⟨b, -, hb, hba⟩ := (contMDiffWithinAt_iff_contDiffWithinAt.1
      (contMDiffAt_iff_source.1 ha)).analyticWithinAt.exists_analyticAt
    refine ⟨fun z => b z * g z, hba.mul hg, ?_⟩
    filter_upwards [h, extChartAt_source_mem_nhds (I := I) x.1] with y h hys hyU
    have hab : a.1 ⟨y, hyU⟩ = b (extChartAt I x.1 y) := by
      rw [← hb (mem_insert_of_mem _ (extChartAt_target_subset_range x.1
        ((extChartAt I x.1).map_source hys))), Function.comp_apply,
        (extChartAt I x.1).left_inv hys]
      exact (congrFun ea ⟨y, hyU⟩).symm
    simp only [Subalgebra.smul_def, smul_eq_mul, Pi.mul_apply, mul_assoc, h hyU, hab]

/-- The sections of `ν_M` over `U` form an additive group.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-sheaf-densities. -/
instance (U : (Opens (TopCat.of M))ᵒᵖ) : AddCommGroup ((densitySheaf I M).presheaf.obj U) :=
  inferInstanceAs (AddCommGroup (densitySections I M U.unop))

/-- The sections of `ν_M` over `U` form a `ℂ`-vector space.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-sheaf-densities. -/
instance (U : (Opens (TopCat.of M))ᵒᵖ) : Module ℂ ((densitySheaf I M).presheaf.obj U) :=
  inferInstanceAs (Module ℂ (densitySections I M U.unop))

/-- The sections of `ν_M` over `U` form a module over the sections of `𝒜_M` over `U`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-sheaf-densities. -/
instance (U : (Opens (TopCat.of M))ᵒᵖ) :
    Module ((realAnalyticSheaf I M).presheaf.obj U) ((densitySheaf I M).presheaf.obj U) :=
  inferInstanceAs (Module (realAnalyticSubalgebra I M U.unop) (densitySections I M U.unop))

set_option linter.overlappingInstances false in
/-- The local predicate of densities with `C^∞` coefficients: as `densityLocalPredicate`, the
coefficient in the chart at `x` being a `C^∞` function of `φ_x y` near every `x`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-sheaf-densities. -/
def smoothDensityLocalPredicate [FiniteDimensional ℝ E] :
    TopCat.LocalPredicate (fun _ : TopCat.of M => ℂ) where
  pred {U} s := ∀ x : U, ∃ g : E → ℂ, ContDiffAt ℝ ∞ g (extChartAt I x.1 x.1) ∧
    ∀ᶠ y in 𝓝 x.1, ∀ hy : y ∈ U,
      s ⟨y, hy⟩ * ((|(tangentCoordChange I x.1 y y).det| : ℝ) : ℂ) = g (extChartAt I x.1 y)
  res {_ _} i s hs x := by
    obtain ⟨g, hg, h⟩ := hs ⟨x.1, leOfHom i x.2⟩
    exact ⟨g, hg, h.mono fun _ h hy => h (leOfHom i hy)⟩
  locality {_} s hs x := by
    obtain ⟨V, hxV, i, hV⟩ := hs x
    obtain ⟨g, hg, h⟩ := hV ⟨x, hxV⟩
    exact ⟨g, hg, by filter_upwards [h, V.isOpen.mem_nhds hxV] with y h hyV _ using h hyV⟩

/-- The sheaf `ν_M ⊗_{𝒜_M} 𝒞^∞_M` of densities with `C^∞` coefficients; a sheaf of types.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §4.1, unnumbered (p. 342).
Catalogue: rt-def-sheaf-densities. -/
def smoothDensitySheaf : TopCat.Sheaf (Type u) (TopCat.of M) :=
  TopCat.subsheafToTypes (smoothDensityLocalPredicate I M)

variable [I.Boundaryless]

/-- The natural `ℂ`-linear endomorphisms of `𝒜_M|_U`: families `P_V : 𝒜_M(V) → 𝒜_M(V)`, `V ≤ U`,
commuting with restriction; a `ℂ`-algebra under composition.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def analyticEndomorphisms (U : Opens M) : Subalgebra ℂ
    ((V : {V : Opens M // V ≤ U}) → Module.End ℂ (realAnalyticSubalgebra I M V.1)) where
  carrier := {P | ∀ (V W : {V : Opens M // V ≤ U}) (h : W.1 ≤ V.1)
    (f : realAnalyticSubalgebra I M V.1), P W (realAnalyticRestrict h f) =
      realAnalyticRestrict h (P V f)}
  mul_mem' {P Q} hP hQ V W h f := by
    rw [Pi.mul_apply, Pi.mul_apply, Module.End.mul_apply, Module.End.mul_apply, hQ, hP]
  add_mem' {P Q} hP hQ V W h f := by
    rw [Pi.add_apply, Pi.add_apply, LinearMap.add_apply, LinearMap.add_apply, hP, hQ, map_add]
  algebraMap_mem' c V W h f := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]

/-- The natural endomorphisms of `𝒜_M|_U` form a ring (a shortcut for `Subalgebra.toRing`).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
instance instRingAnalyticEndomorphisms (U : Opens M) : Ring (analyticEndomorphisms I M U) :=
  Subalgebra.toRing _

variable {I M} in
/-- Restriction of natural endomorphisms of `𝒜_M|_U` to `V ≤ U`, a morphism of `ℂ`-algebras.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def analyticEndomorphismsRestrict {U V : Opens M} (h : V ≤ U) :
    analyticEndomorphisms I M U →ₐ[ℂ] analyticEndomorphisms I M V where
  toFun P := ⟨fun W => P.1 ⟨W.1, W.2.trans h⟩, fun W W' hW f =>
    P.2 ⟨W.1, W.2.trans h⟩ ⟨W'.1, W'.2.trans h⟩ hW f⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The generators of `𝒟_M` over `U`: multiplication by a real analytic function `a` on `U`, and
the `ℂ`-derivations of `𝒜_M|_U` (natural endomorphisms satisfying the Leibniz rule).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def differentialOperatorGenerators (U : Opens M) : Set (analyticEndomorphisms I M U) :=
  {P | (∃ a : realAnalyticSubalgebra I M U, ∀ V f, P.1 V f = realAnalyticRestrict V.2 a * f) ∨
    ∀ V f g, P.1 V (f * g) = f * P.1 V g + P.1 V f * g}

/-- The ring `𝒟_M(U)` of differential operators on `U`, realised as a `ℂ`-subalgebra of the
analytic endomorphisms over `U`: natural endomorphisms of `𝒜_M|_U` which near every point
`x ∈ U`, on every smaller open set, lie in the `ℂ`-subalgebra generated by multiplications by
real analytic functions and derivations (in a chart: the operators `∑ a_α ∂^α`).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def differentialOperatorSections (U : Opens M) : Subalgebra ℂ (analyticEndomorphisms I M U) where
  carrier := {P | ∀ x ∈ U, ∃ W : Opens M, x ∈ W ∧ ∀ (W' : Opens M) (h : W' ≤ W) (hU : W' ≤ U),
    analyticEndomorphismsRestrict hU P ∈
      Algebra.adjoin ℂ (differentialOperatorGenerators I M W')}
  mul_mem' {P Q} hP hQ x hx := by
    obtain ⟨W₁, hx₁, h₁⟩ := hP x hx
    obtain ⟨W₂, hx₂, h₂⟩ := hQ x hx
    refine ⟨W₁ ⊓ W₂, ⟨hx₁, hx₂⟩, fun W' h hU => ?_⟩
    exact mul_mem (h₁ W' (h.trans inf_le_left) hU) (h₂ W' (h.trans inf_le_right) hU)
  add_mem' {P Q} hP hQ x hx := by
    obtain ⟨W₁, hx₁, h₁⟩ := hP x hx
    obtain ⟨W₂, hx₂, h₂⟩ := hQ x hx
    refine ⟨W₁ ⊓ W₂, ⟨hx₁, hx₂⟩, fun W' h hU => ?_⟩
    exact add_mem (h₁ W' (h.trans inf_le_left) hU) (h₂ W' (h.trans inf_le_right) hU)
  algebraMap_mem' c x hx := ⟨U, hx, fun W' _ hU => by
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c⟩

/-- `𝒟_M(U)` is a ring (a shortcut for `Subalgebra.toRing`, so that `RingCat.of` and the presheaf
of rings `differentialOperatorPresheaf` elaborate).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
instance instRingDifferentialOperatorSections (U : Opens M) :
    Ring (differentialOperatorSections I M U) :=
  Subalgebra.toRing _

/-- The action of `𝒟_M(U)` on `𝒜_M(U)`: `P • f = P_U f`, the smul of the `Module` instance below.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
instance instSMulDifferentialOperatorSections (U : Opens M) :
    SMul (differentialOperatorSections I M U) (realAnalyticSubalgebra I M U) :=
  ⟨fun P f => P.1.1 ⟨U, le_rfl⟩ f⟩

/-- `𝒟_M(U)` acts on `𝒜_M(U)` multiplicatively: `(P * Q) • f = P • Q • f`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
instance instMulActionDifferentialOperatorSections (U : Opens M) :
    MulAction (differentialOperatorSections I M U) (realAnalyticSubalgebra I M U) where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `𝒟_M(U)` acts on `𝒜_M(U)`: `P • f = P_U f`, a module structure.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
instance (U : Opens M) :
    Module (differentialOperatorSections I M U) (realAnalyticSubalgebra I M U) where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero P := map_zero (P.1.1 ⟨U, le_rfl⟩)
  smul_add P := map_add (P.1.1 ⟨U, le_rfl⟩)
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

variable {I M} in
/-- Restriction `𝒟_M(U) → 𝒟_M(V)` along `V ≤ U`, a morphism of `ℂ`-algebras (the restriction maps
of the presheaf of rings `𝒟_M`; identity and composition laws hold definitionally).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def differentialOperatorRestrict {U V : Opens M} (hVU : V ≤ U) :
    differentialOperatorSections I M U →ₐ[ℂ] differentialOperatorSections I M V :=
  ((analyticEndomorphismsRestrict hVU).comp (differentialOperatorSections I M U).val).codRestrict
    (differentialOperatorSections I M V) fun P => by
      intro x hx
      obtain ⟨W, hxW, hW⟩ := P.2 x (hVU hx)
      exact ⟨W ⊓ V, ⟨hxW, hx⟩, fun W' h hV => hW W' (h.trans inf_le_left) (hV.trans hVU)⟩

variable {I M} in
/-- `differentialOperatorRestrict` as a morphism in `RingCat` (stated over `Opens M`, so that the
presheaf below does not unify ring instances through `Opens (TopCat.of M)`).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def differentialOperatorRestrictHom {U V : Opens M} (hVU : V ≤ U) :
    RingCat.of (differentialOperatorSections I M U) ⟶
      RingCat.of (differentialOperatorSections I M V) :=
  RingCat.ofHom (differentialOperatorRestrict hVU).toRingHom

/-- `𝒟_M` as a presheaf of rings: `U ↦ 𝒟_M(U)`, restriction being `differentialOperatorRestrict`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def differentialOperatorPresheaf : TopCat.Presheaf RingCat.{u} (TopCat.of M) where
  obj U := RingCat.of (differentialOperatorSections I M U.unop)
  map {U V} i := differentialOperatorRestrictHom (I := I) (U := U.unop) (V := V.unop)
    (leOfHom i.unop)
  map_id _ := RingCat.hom_ext (RingHom.ext fun _ => rfl)
  map_comp _ _ := RingCat.hom_ext (RingHom.ext fun _ => rfl)

set_option linter.overlappingInstances false in
/-- The open set `φ_x(U ∩ dom φ_x) ⊆ E`, domain of the chart-`x` representative on `U`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def distributionChartDomain [FiniteDimensional ℝ E] (x : M) (U : Opens M) : Opens E :=
  ⟨(extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U,
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) U.isOpen⟩

/-- The distributions on an open `U ⊆ M`: families `u_x ∈ 𝓓'(φ_x(U), ℂ)` such that
`u_y(χ) = u_x(ψ)` whenever `χ`, `ψ` are supported in the overlap and `ψ = |det Dτ| · (χ ∘ τ)`
there, `τ = φ_y ∘ φ_x⁻¹` (the transformation law of generalised functions, pairing with densities).
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def distributionSections (U : Opens M) :
    Submodule ℂ ((x : M) → 𝓓'(distributionChartDomain I M x U, ℂ)) where
  carrier := {u | ∀ (x y : M) (χ : 𝓓(distributionChartDomain I M y U, ℝ))
    (ψ : 𝓓(distributionChartDomain I M x U, ℝ)),
    tsupport χ ⊆ (extChartAt I y).symm ⁻¹' (chartAt H x).source →
    tsupport ψ ⊆ (extChartAt I x).symm ⁻¹' (chartAt H y).source →
    (∀ z ∈ distributionChartDomain I M x U, (extChartAt I x).symm z ∈ (chartAt H y).source →
      ψ z = |(tangentCoordChange I x y ((extChartAt I x).symm z)).det| *
        χ (extChartAt I y ((extChartAt I x).symm z))) → u y χ = u x ψ}
  add_mem' hu hv x y χ ψ h₁ h₂ h₃ := by
    simp only [Pi.add_apply, add_apply, hu x y χ ψ h₁ h₂ h₃,
      hv x y χ ψ h₁ h₂ h₃]
  zero_mem' _ _ _ _ _ _ _ := by simp only [Pi.zero_apply, zero_apply]
  smul_mem' c u hu x y χ ψ h₁ h₂ h₃ := by
    simp only [Pi.smul_apply, smul_apply, hu x y χ ψ h₁ h₂ h₃]

variable {I M} in
/-- Restriction to an open `V ⊆ U`: in each chart, restriction of Schwartz distributions; a
`ℂ`-linear map.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def distributionRestrict {U V : Opens M} (hVU : V ≤ U) :
    distributionSections I M U →ₗ[ℂ] distributionSections I M V where
  toFun u := ⟨fun x => (TestFunction.monoCLM ℝ : 𝓓(distributionChartDomain I M x V, ℝ) →L[ℝ]
      𝓓(distributionChartDomain I M x U, ℝ)).precompCompactConvergenceCLM ℂ (u.1 x), by
    have hle : ∀ x, distributionChartDomain I M x V ≤ distributionChartDomain I M x U :=
      fun x z hz => ⟨hz.1, hVU hz.2⟩
    intro x y χ ψ h₁ h₂ h₃
    refine u.2 x y (TestFunction.monoCLM ℝ χ) (TestFunction.monoCLM ℝ ψ)
      (by simp only [TestFunction.monoCLM_apply, hle, le_refl, and_self, if_true]; exact h₁)
      (by simp only [TestFunction.monoCLM_apply, hle, le_refl, and_self, if_true]; exact h₂)
      fun z hz hzy => ?_
    simp only [TestFunction.monoCLM_apply, hle, le_refl, and_self, if_true]
    by_cases hzV : z ∈ distributionChartDomain I M x V
    · exact h₃ z hzV hzy
    have hτ : extChartAt I y ((extChartAt I x).symm z) ∉ distributionChartDomain I M y V := by
      rintro ⟨-, h⟩
      rw [mem_preimage, (extChartAt I y).left_inv (by rwa [extChartAt_source])] at h
      exact hzV ⟨hz.1, h⟩
    rw [image_eq_zero_of_notMem_tsupport fun h => hzV (ψ.tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h => hτ (χ.tsupport_subset h), mul_zero]⟩
  map_add' u v := Subtype.ext <| funext fun x => map_add _ (u.1 x) (v.1 x)
  map_smul' c u := Subtype.ext <| funext fun x => DFunLike.ext _ _ fun _ => rfl

/-- The presheaf `U ↦ Γ(U; 𝒟𝑏_M)` of `ℂ`-vector spaces, restriction being `distributionRestrict`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §3.1, unnumbered (p. 332).
Catalogue: rt-not-standard-sheaves-real-analytic-manifold-functions-differenti. -/
def distributionPresheaf : (TopCat.of M).Presheaf (ModuleCat ℂ) where
  obj U := ModuleCat.of ℂ (distributionSections I M U.unop)
  map i := ModuleCat.ofHom (distributionRestrict (leOfHom i.unop))
  map_id U := by
    refine ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext <| funext fun x =>
      DFunLike.ext _ _ fun χ => ?_)
    change u.1 x (TestFunction.monoCLM ℝ χ) = u.1 x χ
    congr 1
    ext z
    simp only [TestFunction.monoCLM_apply, le_refl, and_self, if_true]
  map_comp {U V W} i j := by
    refine ModuleCat.hom_ext (LinearMap.ext fun u => Subtype.ext <| funext fun x =>
      DFunLike.ext _ _ fun χ => ?_)
    change u.1 x (TestFunction.monoCLM ℝ χ) =
      u.1 x (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ (n₂ := ⊤)
        (Ω₂ := distributionChartDomain I M x V.unop) χ))
    have hWV : distributionChartDomain I M x W.unop ≤ distributionChartDomain I M x V.unop :=
      fun z hz => ⟨hz.1, leOfHom j.unop hz.2⟩
    have hVU : distributionChartDomain I M x V.unop ≤ distributionChartDomain I M x U.unop :=
      fun z hz => ⟨hz.1, leOfHom i.unop hz.2⟩
    congr 1
    ext z
    simp only [TestFunction.monoCLM_apply, le_refl, true_and, hWV, hVU, hWV.trans hVU, if_true]

variable {I M}

/-- A distribution `u` on an open `U ⊆ M` is tempered at `p ∈ M` if on some open neighbourhood
`W` of `p` there is a distribution `v` with `u = v` on `U ∩ W`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 3.1 (p. 332).
Catalogue: rt-def-tempered-distribution. -/
def IsTemperedDistributionAt {U : Opens M} (u : distributionSections I M U) (p : M) : Prop :=
  ∃ (W : Opens M) (_ : p ∈ W) (v : distributionSections I M W),
    distributionRestrict (inf_le_left : U ⊓ W ≤ U) u =
      distributionRestrict (inf_le_right : U ⊓ W ≤ W) v

/-- A distribution on an open `U ⊆ M` is tempered if it is tempered at every point of `M`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, Definition 3.1 (p. 332).
Catalogue: rt-def-tempered-distribution. -/
def IsTemperedDistribution {U : Opens M} (u : distributionSections I M U) : Prop :=
  ∀ p : M, IsTemperedDistributionAt u p

section Conjugate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [StarAddMonoid F]
  [StarModule ℂ F] [ContinuousStar F] (X : Type u) [TopologicalSpace X] [ChartedSpace F X]

/-- The complex conjugate manifold `X̄` of `X`: the space `X`, its charts composed with `star`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered (p. 353).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
def ConjugateManifold : Type u := X

/-- The topology of `X̄` is that of `X`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered (p. 353).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
instance : TopologicalSpace (ConjugateManifold X) := inferInstanceAs (TopologicalSpace X)

/-- The charts of `X̄`: `star ∘ e` for the charts `e` of `X`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered (p. 353).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
instance : ChartedSpace F (ConjugateManifold X) where
  atlas := {e | ∃ f ∈ atlas F X,
    e = f.trans (starL ℂ : F ≃L⋆[ℂ] F).toHomeomorph.toOpenPartialHomeomorph}
  chartAt x :=
    (chartAt (M := X) F x).trans (starL ℂ : F ≃L⋆[ℂ] F).toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source (M := X) F x, mem_univ _⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas (M := X) F x, rfl⟩

/-- The diagonal `X_ℝ → X × X̄`, `x ↦ (x, x)`, making `X × X̄` a complexification of `X_ℝ`.
See more: Kashiwara, The Riemann–Hilbert problem for holonomic systems, §6.1, unnumbered (p. 353).
Catalogue: rt-con-complexification-real-analytic-manifold. -/
def ConjugateManifold.diagonal (x : X) : X × ConjugateManifold X := (x, x)

end Conjugate
