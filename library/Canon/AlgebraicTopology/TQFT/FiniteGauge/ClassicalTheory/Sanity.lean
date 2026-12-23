/-
Tests for the lines and maps of classical Dijkgraaf–Witten theory.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.ClassicalTheory
import Canon.Lemmas.Bordism.CollarReparam
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.PointFundamentalCycle
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.FiniteGauge.MetrizedLine
import Canon.Lemmas.FiniteGauge.UniversalBundle
import Canon.Lemmas.GroupCohomology.TuplePrism
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Tests for classical Dijkgraaf–Witten theory

* Existence: every finite group has a universal bundle, every homomorphism to `ℂˣ` gives a
  cocycle of degree one on its base, and every line has dimension one.
* The same notion: for a cocycle with values in the circle the line is the space of the metrized
  line of `FiniteGauge.metrizedLine`.
* Values: a coboundary changes nothing but the names of the elements, in the lines, the maps of
  isomorphisms and the maps of bordisms; the trivial cocycle gives constants; the line of the
  empty manifold is `ℂ` and a bundle over a closed manifold acts by its characteristic number.
* Over the positive point the translation by a central `g` acts by `(χ g)⁻¹`, so automorphisms
  act by scalars other than one.
-/

namespace DijkgraafWitten.ClassicalTheorySanity

open AlgebraicTopology BordismB CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB
  MulOpposite Simplicial
open scoped Manifold ContDiff

noncomputable section


variable {Γ : Type*} [Group Γ] {B : Type} [TopologicalSpace B] {d : ℕ}
  {E : PrincipalBundleB Γ B} [ContractibleSpace E.TotalSpace]
  {α : singularCochain B (Additive ℂˣ) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) α = 0}
  {Y Y₀ Y₁ : ClosedOrientedManifold d}

/-- Example. Every finite group has a universal bundle, and for every cocycle of its base every
bundle over a closed oriented manifold has a line of dimension one. -/
theorem exists_finrank_classicalLine (G : Type) [Group G] [Finite G] :
    ∃ (C : Type) (_ : TopologicalSpace C) (U : PrincipalBundleB G C)
      (_ : ContractibleSpace U.TotalSpace),
      ∀ (n : ℕ) (β : singularCochain C (Additive ℂˣ) (n + 1))
        (hβ : singularCoboundary ℤ C (Additive ℂˣ) (n + 1) β = 0)
        (X : ClosedOrientedManifold n) (Q : PrincipalBundleB G X.carrier),
        Module.finrank ℂ (classicalLine U β hβ Q) = 1 := by
  obtain ⟨C, _, U, hU⟩ := exists_contractibleSpace_totalSpace G
  exact ⟨C, _, U, hU, fun n β hβ X Q => classicalLine.finrank_eq_one⟩

/-- Property. A cocycle with values in the circle gives the space of the metrized line. -/
theorem classicalLine_mapCoeff_eq_classifyingLine
    (a : singularCochain B (Additive Circle) (d + 1))
    (ha : singularCoboundary ℤ B (Additive Circle) (d + 1) a = 0)
    (ha' : singularCoboundary ℤ B (Additive ℂˣ) (d + 1) (mapCoeff Circle.toUnits a) = 0)
    (Q : PrincipalBundleB Γ Y.carrier) :
    classicalLine E (mapCoeff Circle.toUnits a) ha' Q = classifyingLine E a Q := by
  have e : ∀ {X : Type} [TopologicalSpace X] (g : C(X, B)) (z : singularChain X (d + 1)),
      Units.val (chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) g
        (mapCoeff Circle.toUnits a)) z) =
        (chainPhase (singularCochainMap ℤ (Additive Circle) (d + 1) g a) z : ℂ) := by
    intro X _ g z
    rw [chainValue_singularCochainMap, chainValue_mapCoeff, ← chainValue_singularCochainMap]
    rfl
  have hle : classifyingLine E a Q ≤ classicalLine E (mapCoeff Circle.toUnits a) ha' Q :=
    fun l hl f f' h y y' c => by rw [e]; exact hl.2 f f' h y y' c
  refine le_antisymm (fun ψ hψ => ?_) hle
  obtain ⟨f⟩ := ClassifyingMap.nonempty E Q
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  obtain ⟨l, hl⟩ := metrizedLine.exists_apply_eq_of (E := E) (α := a) (hα := ha) (Q := Q) f y
    (ψ f y)
  have h : (⟨l.1, hle l.2⟩ : classicalLine E (mapCoeff Circle.toUnits a) ha' Q) = ⟨ψ, hψ⟩ :=
    (classicalLine.bijective_eval f y).1 hl
  have h' : l.1 = ψ := congrArg Subtype.val h
  exact h' ▸ l.2

/-- Property. If `ψ` is an element of the line of `α` then `ψ` times `⟨f̄^*β, y⟩` is an element
of the line of `α + δβ`: another representing cocycle gives an isomorphic theory. -/
theorem mul_coboundary_mem {Q : PrincipalBundleB Γ Y.carrier}
    (β : singularCochain B (Additive ℂˣ) d)
    (hβ : singularCoboundary ℤ B (Additive ℂˣ) (d + 1)
      (α + singularCoboundary ℤ B (Additive ℂˣ) d β) = 0)
    (ψ : classicalLine E α hα Q) :
    (fun f y => ψ.1 f y * Units.val (chainValue β (singularChainPush d f.base y.chain))) ∈
      classicalLine E (α + singularCoboundary ℤ B (Additive ℂˣ) d β) hβ Q := by
  intro f f' h y y' c
  have e0 : h.base.comp ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
      (ContinuousMap.id Y.carrier)) = f.base := ContinuousMap.ext fun p => h.base_zero p
  have e1 : h.base.comp ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
      (ContinuousMap.id Y.carrier)) = f'.base := ContinuousMap.ext fun p => h.base_one p
  have hb : singularChainBoundary B (d + 1) (singularChainPush (d + 1) h.base c.chain) =
      singularChainPush d f'.base y'.chain - singularChainPush d f.base y.chain := by
    rw [singularChainBoundary_singularChainPush]
    change singularChainPush d h.base (singularChainBoundary _ (d + 1) c.chain) = _
    rw [c.boundary_eq]
    change singularChainPush d h.base (singularChainPush d _ y'.chain -
      singularChainPush d _ y.chain) = _
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp, e0, e1]
  have hadd : chainValue (α + singularCoboundary ℤ B (Additive ℂˣ) d β)
      (singularChainPush (d + 1) h.base c.chain) =
      chainValue α (singularChainPush (d + 1) h.base c.chain) *
        (chainValue β (singularChainPush d f'.base y'.chain) /
          chainValue β (singularChainPush d f.base y.chain)) := by
    rw [← chainValue_sub, ← hb, ← chainValue_singularCoboundary]
    simp only [chainValue, Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib, toMul_add]
  have hψ := ψ.2 f f' h y y' c
  rw [chainValue_singularCochainMap] at hψ
  change ψ.1 f' y' * _ = _ * (ψ.1 f y * _)
  rw [chainValue_singularCochainMap, hadd, hψ, Units.val_mul, Units.val_div_eq_div_val]
  field_simp

/-- Property. The defining formula of the map of a bundle over a bordism holds for every
classifying map and all cycles and chains. -/
theorem classicalAmplitude_apply (W : BordismB Y₀ Y₁) (P : PrincipalBundleB Γ W.carrier)
    (ψ : classicalLine E α hα (P.pullback W.inEnd)) (f : ClassifyingMap E P)
    {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁} (x : W.FundamentalChain y₀ y₁) :
    (classicalAmplitude E α hα W P ψ).1 (f.restrict W.outEnd) y₁ =
      Units.val (chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) f.base α) x.chain) *
        ψ.1 (f.restrict W.inEnd) y₀ := by
  unfold classicalAmplitude
  dsimp only
  set f' : ClassifyingMap E P := Classical.choice (ClassifyingMap.nonempty E P)
  set y₀' : FundamentalCycle Y₀ := Classical.choice (FundamentalCycle.nonempty Y₀)
  set y₁' : FundamentalCycle Y₁ := Classical.choice (FundamentalCycle.nonempty Y₁)
  set hx := W.exists_isFundamentalCycle_boundary_eq y₀'.isFundamentalCycle y₁'.isFundamentalCycle
  let x' : W.FundamentalChain y₀' y₁' :=
    { chain := hx.choose
      boundary_eq := hx.choose_spec.2
      isFundamentalCycle := hx.choose_spec.1 }
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe]
  set ψ₁ := (classicalLine.evalEquiv (α := α) (hα := hα) (f'.restrict W.outEnd) y₁').symm
    ((Units.val (chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) f'.base α) x'.chain)) •
      classicalLine.evalEquiv (f'.restrict W.inEnd) y₀' ψ) with hψ₁
  have h₁ : ψ₁.1 (f'.restrict W.outEnd) y₁' =
      Units.val (chainValue (singularCochainMap ℤ (Additive ℂˣ) (d + 1) f'.base α) x'.chain) *
        ψ.1 (f'.restrict W.inEnd) y₀' :=
    (classicalLine.evalEquiv (α := α) (hα := hα) (f'.restrict W.outEnd) y₁').apply_symm_apply _
  change ψ₁.1 (f.restrict W.outEnd) y₁ = _
  obtain ⟨H⟩ := ClassifyingHomotopy.nonempty f' f
  obtain ⟨c₀⟩ := nonempty_chainBetween_cylinder Y₀ y₀' y₀
  obtain ⟨c₁⟩ := nonempty_chainBetween_cylinder Y₁ y₁' y₁
  rw [ψ₁.2 _ _ (H.restrict W.outEnd) _ _ c₁, ψ.2 _ _ (H.restrict W.inEnd) _ _ c₀, h₁,
    ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul]
  congr 2
  rw [mul_comm]
  refine (chainValue_fundamentalChain_mul hα H x' x c₀ c₁).trans ?_
  rw [mul_comm]

/-- Property. The map of a bordism commutes with the change of the representing cocycle by a
coboundary. -/
theorem classicalAmplitude_mul_coboundary (W : BordismB Y₀ Y₁)
    (P : PrincipalBundleB Γ W.carrier) (β : singularCochain B (Additive ℂˣ) d)
    (hβ : singularCoboundary ℤ B (Additive ℂˣ) (d + 1)
      (α + singularCoboundary ℤ B (Additive ℂˣ) d β) = 0)
    (ψ : classicalLine E α hα (P.pullback W.inEnd))
    (φ : classicalLine E (α + singularCoboundary ℤ B (Additive ℂˣ) d β) hβ (P.pullback W.inEnd))
    (h : ∀ f y, φ.1 f y =
      ψ.1 f y * Units.val (chainValue β (singularChainPush d f.base y.chain)))
    (g : ClassifyingMap E (P.pullback W.outEnd)) (y : FundamentalCycle Y₁) :
    (classicalAmplitude E _ hβ W P φ).1 g y =
      (classicalAmplitude E α hα W P ψ).1 g y *
        Units.val (chainValue β (singularChainPush d g.base y.chain)) := by
  obtain ⟨f⟩ := ClassifyingMap.nonempty E P
  obtain ⟨y₀⟩ := FundamentalCycle.nonempty Y₀
  obtain ⟨y₁⟩ := FundamentalCycle.nonempty Y₁
  obtain ⟨z, hz, hb⟩ :=
    W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle y₁.isFundamentalCycle
  let x : W.FundamentalChain y₀ y₁ := ⟨⟨z, hb⟩, hz⟩
  let ψ' : classicalLine E _ hβ (P.pullback W.outEnd) :=
    ⟨_, mul_coboundary_mem β hβ (classicalAmplitude E α hα W P ψ)⟩
  suffices classicalAmplitude E _ hβ W P φ = ψ' from congrFun (congrFun (congrArg Subtype.val this) g) y
  refine (classicalLine.bijective_eval (f.restrict W.outEnd) y₁).1 ?_
  change (classicalAmplitude E _ hβ W P φ).1 _ _ = (classicalAmplitude E α hα W P ψ).1 _ _ * _
  rw [classicalAmplitude_apply W P φ f x, classicalAmplitude_apply W P ψ f x, h]
  have hb' : singularChainBoundary B (d + 1) (singularChainPush (d + 1) f.base x.chain) =
      singularChainPush d (f.restrict W.outEnd).base y₁.chain -
        singularChainPush d (f.restrict W.inEnd).base y₀.chain := by
    rw [singularChainBoundary_singularChainPush]
    change singularChainPush d f.base (singularChainBoundary _ (d + 1) x.chain) = _
    rw [x.boundary_eq]
    change singularChainPush d f.base (singularChainPush d _ y₁.chain -
      singularChainPush d _ y₀.chain) = _
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
    rfl
  have hadd : chainValue (α + singularCoboundary ℤ B (Additive ℂˣ) d β)
      (singularChainPush (d + 1) f.base x.chain) =
      chainValue α (singularChainPush (d + 1) f.base x.chain) *
        (chainValue β (singularChainPush d (f.restrict W.outEnd).base y₁.chain) /
          chainValue β (singularChainPush d (f.restrict W.inEnd).base y₀.chain)) := by
    rw [← chainValue_sub, ← hb', ← chainValue_singularCoboundary]
    simp only [chainValue, Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib, toMul_add]
  rw [chainValue_singularCochainMap, chainValue_singularCochainMap, hadd, Units.val_mul,
    Units.val_div_eq_div_val]
  field_simp

variable {Q : PrincipalBundleB Γ Y.carrier}

/-- Example. For the trivial cocycle the elements of the line are the constant functions. -/
theorem classicalLine_zero_apply
    (ψ : classicalLine E (0 : singularCochain B (Additive ℂˣ) (d + 1)) (map_zero _) Q)
    (f f' : ClassifyingMap E Q) (y y' : FundamentalCycle Y) : ψ.1 f' y' = ψ.1 f y := by
  obtain ⟨h⟩ := ClassifyingHomotopy.nonempty f f'
  obtain ⟨c⟩ := nonempty_chainBetween_cylinder Y y y'
  rw [ψ.2 f f' h y y' c, chainValue_singularCochainMap]
  simp [chainValue]

/-- Example. The line of the empty manifold is `ℂ`: its elements are the constant functions. -/
theorem classicalLine_apply_eq_of_isEmpty [IsEmpty Y.carrier] (ψ : classicalLine E α hα Q)
    (f f' : ClassifyingMap E Q) (y y' : FundamentalCycle Y) : ψ.1 f' y' = ψ.1 f y := by
  obtain ⟨h⟩ := ClassifyingHomotopy.nonempty f f'
  obtain ⟨c⟩ := nonempty_chainBetween_cylinder Y y y'
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of (unitInterval × Y.carrier))) _⦋d + 1⦌) :=
    ⟨fun s => isEmptyElim (SingularSimplex.toMap s (stdSimplex.vertex 0)).2⟩
  rw [ψ.2 f f' h y y' c, Subsingleton.elim c.chain 0]
  simp [chainValue]

/-- Property. A bundle over a closed manifold, that is a bordism between empty manifolds, acts by
its characteristic number: the value of the pulled back cocycle on a fundamental cycle. -/
theorem classicalAmplitude_closed (W : BordismB Y₀ Y₁) [IsEmpty Y₀.carrier] [IsEmpty Y₁.carrier]
    (P : PrincipalBundleB Γ W.carrier) (f : ClassifyingMap E P) {z : singularChain W.carrier (d + 1)}
    (hz : Manifold.IsFundamentalCycle W.orientation z)
    (ψ : classicalLine E α hα (P.pullback W.inEnd))
    (g₀ : ClassifyingMap E (P.pullback W.inEnd)) (y₀ : FundamentalCycle Y₀)
    (g₁ : ClassifyingMap E (P.pullback W.outEnd)) (y₁ : FundamentalCycle Y₁) :
    (classicalAmplitude E α hα W P ψ).1 g₁ y₁ =
      Units.val (chainValue α (singularChainPush (d + 1) f.base z)) * ψ.1 g₀ y₀ := by
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of Y₀.carrier)) _⦋d⦌) :=
    ⟨fun s => isEmptyElim (SingularSimplex.toMap s (stdSimplex.vertex 0))⟩
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of Y₁.carrier)) _⦋d⦌) :=
    ⟨fun s => isEmptyElim (SingularSimplex.toMap s (stdSimplex.vertex 0))⟩
  have hbd : (𝓡∂ (d + 1)).boundary W.carrier = ∅ := by
    rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
    simp [Set.range_eq_empty]
  have hz0 : singularChainBoundary W.carrier (d + 1) z = 0 :=
    eq_zero_of_mem_singularChainsIn_empty hbd hz.2.1
  let x : W.FundamentalChain y₀ y₁ := ⟨⟨z, by
    rw [hz0]
    change (0 : singularChain W.carrier d) =
      singularChainPush d W.outEnd y₁.chain - singularChainPush d W.inEnd y₀.chain
    rw [Subsingleton.elim y₁.chain 0, Subsingleton.elim y₀.chain 0, map_zero, map_zero,
      sub_zero]⟩, hz⟩
  rw [classicalLine_apply_eq_of_isEmpty _ (f.restrict W.outEnd) g₁ y₁ y₁,
    classicalLine_apply_eq_of_isEmpty ψ (f.restrict W.inEnd) g₀ y₀ y₀,
    classicalAmplitude_apply W P ψ f x, chainValue_singularCochainMap]

/-- Property. The formula of the map of an isomorphism: precompose the classifying map and push
the cycle back. -/
theorem classicalLineMap_apply {Q₁ : PrincipalBundleB Γ Y₁.carrier}
    (φb : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hφb : Y.orientation.Preserves Y₁.orientation φb)
    (φ : ContinuousBundleMap Q Q₁) (hcov : ∀ q, Q₁.proj (φ.toFun q) = φb (Q.proj q))
    (ψ : classicalLine E α hα Q) (f : ClassifyingMap E Q₁) (y : FundamentalCycle Y₁)
    (f' : ClassifyingMap E Q) (y' : FundamentalCycle Y)
    (hf : ∀ q, f'.toMap q = f.toMap (φ.toFun q))
    (hy : y'.chain = singularChainPush d ⟨φb.symm, φb.symm.continuous⟩ y.chain) :
    (classicalLineMap E α hα φb hφb φ hcov ψ).1 f y = ψ.1 f' y' := by
  obtain ⟨z, hz⟩ := y'
  subst hy
  obtain rfl : f' = ⟨(f.toMap.comp ⟨φ.toFun, φ.continuous_toFun⟩,
      f.base.comp ⟨φb, φb.continuous⟩),
      fun g q => (congrArg f.toMap (φ.map_smul' g q)).trans (f.map_smul g _),
      fun q => (f.proj_toMap _).trans (congrArg f.base (hcov q))⟩ :=
    ClassifyingMap.ext_toMap hf
  rfl

/-- Property. The map of an isomorphism of bundles is bijective. -/
theorem classicalLineMap_bijective {Q₁ : PrincipalBundleB Γ Y₁.carrier}
    (φb : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hφb : Y.orientation.Preserves Y₁.orientation φb)
    (φ : ContinuousBundleMap Q Q₁) (hcov : ∀ q, Q₁.proj (φ.toFun q) = φb (Q.proj q)) :
    Function.Bijective (classicalLineMap E α hα φb hφb φ hcov) := by
  obtain ⟨f⟩ := ClassifyingMap.nonempty E Q₁
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y₁
  refine ((classicalLine.bijective_eval (α := α) (hα := hα) f y).of_comp_iff' _).1 ?_
  exact classicalLine.bijective_eval (α := α) (hα := hα) _ _

/-- Property. The identity acts as the identity. -/
theorem classicalLineMap_id (ψ : classicalLine E α hα Q) :
    classicalLineMap E α hα (Diffeomorph.refl (𝓡 d) Y.carrier ∞) (preserves_refl Y)
      ⟨id, continuous_id, fun _ _ => rfl⟩ (fun _ => rfl) ψ = ψ := by
  refine Subtype.ext (funext fun f => funext fun y => ?_)
  exact classicalLineMap_apply _ _ _ _ ψ f y f y (fun _ => rfl)
    (singularChainPush_id' d y.chain).symm

/-- Property. A composite acts as the composite. -/
theorem classicalLineMap_comp {Q₀ : PrincipalBundleB Γ Y₀.carrier}
    {Q₁ : PrincipalBundleB Γ Y₁.carrier} (a : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₀.carrier)
    (ha : Y.orientation.Preserves Y₀.orientation a) (φ : ContinuousBundleMap Q Q₀)
    (hφ : ∀ q, Q₀.proj (φ.toFun q) = a (Q.proj q))
    (b : Y₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y₁.carrier)
    (hb : Y₀.orientation.Preserves Y₁.orientation b) (φ' : ContinuousBundleMap Q₀ Q₁)
    (hφ' : ∀ q, Q₁.proj (φ'.toFun q) = b (Q₀.proj q)) (ψ : classicalLine E α hα Q) :
    classicalLineMap E α hα (a.trans b) (preserves_trans ha hb)
        ⟨φ'.toFun ∘ φ.toFun, φ'.continuous_toFun.comp φ.continuous_toFun,
          fun g q => (congrArg φ'.toFun (φ.map_smul' g q)).trans (φ'.map_smul' g _)⟩
        (fun q => (hφ' _).trans (congrArg b (hφ q))) ψ =
      classicalLineMap E α hα b hb φ' hφ' (classicalLineMap E α hα a ha φ hφ ψ) := by
  refine Subtype.ext (funext fun f => funext fun y => ?_)
  refine classicalLineMap_apply _ _ _ _ ψ f y _ _ (fun _ => rfl) ?_
  exact (singularChainPush_comp d _ _ y.chain).symm

section Point

variable {G : Type} [Group G] {U : PrincipalBundleB G B} [ContractibleSpace U.TotalSpace]
  {R : PrincipalBundleB G point.carrier}

omit [ContractibleSpace U.TotalSpace] in
/-- On the total space of a universal bundle the cocycle of a homomorphism `χ` is the coboundary
of a function of the points, which a translation by `g` divides by `χ g`. -/
theorem exists_primitive_transportCochain (S : ∀ b, U.proj ⁻¹' {b}) (χ : G →* ℂˣ) :
    ∃ b₁ : U.TotalSpace → ℂˣ, (∀ g e, b₁ (op g • e) = (χ g)⁻¹ * b₁ e) ∧
      singularCochainMap ℤ (Additive ℂˣ) (0 + 1)
          (⟨U.proj, U.isQuotientCoveringMap.continuous⟩ : C(U.TotalSpace, B))
          (U.transportCochain S fun g : Fin 1 → G => χ (g 0)) =
        singularCoboundary ℤ U.TotalSpace (Additive ℂˣ) 0
          (fun s => Additive.ofMul (b₁ (SingularSimplex.toMap s (stdSimplex.vertex 0)))) := by
  let hU := U.isQuotientCoveringMap
  let k : U.TotalSpace → G := fun e => unop (hU.fiberEquivGroup ⟨e, rfl⟩ (S (U.proj e)))
  have hk : ∀ e, op (k e) • e = S (U.proj e) := fun e =>
    hU.fiberEquivGroup_smul_self ⟨e, rfl⟩
  refine ⟨fun e => χ (k e), fun g e => ?_, ?_⟩
  · have h : op (k (op g • e)) • op g • e = op (k e) • e := by
      rw [hk, hk, hU.map_smul]
    rw [smul_smul, ← op_mul] at h
    change χ (k (op g • e)) = (χ g)⁻¹ * χ (k e)
    rw [← op_injective (hU.isCancelSMul.right_cancel' _ _ _ h), map_mul, inv_mul_cancel_left]
  · let Uc := U.pullback (⟨U.proj, hU.continuous⟩ : C(U.TotalSpace, B))
    let Sd : ∀ e, Uc.proj ⁻¹' {e} := fun e => ⟨⟨(e, e), rfl⟩, rfl⟩
    have hc : Continuous fun e => (Sd e : Uc.TotalSpace) :=
      (continuous_id.prodMk continuous_id).subtype_mk _
    rw [← transportCochain_eq_singularCochainMap U Uc (⟨U.proj, hU.continuous⟩ : C(U.TotalSpace, B))
      (F := fun q => q.1.2) (continuous_snd.comp continuous_subtype_val) (fun _ _ => rfl)
      (fun q => q.2.symm) S (fun e => ⟨op (k e) • (Sd e : Uc.TotalSpace),
        (Uc.isQuotientCoveringMap.map_smul _).trans (Sd e).2⟩) (fun e => hk e)]
    funext s
    rw [Uc.transportCochain_smul_of_continuous Sd hc k, singularCoboundary_zero_apply]
    simp only [map_mul, map_inv, SingularSimplex.toMap_δ_vertex]
    exact congrArg Additive.ofMul (mul_comm _ _)

/-- Example. Over the positive point, for the cocycle of a homomorphism `χ : Γ → ℂˣ` on the base
of a universal bundle, the translation by a central element `g` acts on the line by `(χ g)⁻¹`:
the maps of automorphisms are multiplications by scalars that differ from one. -/
theorem classicalLineMap_translation (S : ∀ b, U.proj ⁻¹' {b}) (χ : G →* ℂˣ)
    (hχ : singularCoboundary ℤ B (Additive ℂˣ) (0 + 1)
      (U.transportCochain S fun g : Fin 1 → G => χ (g 0)) = 0)
    (g : G) (hg : ∀ a, g * a = a * g)
    (ψ : classicalLine U (U.transportCochain S fun g : Fin 1 → G => χ (g 0)) hχ R) :
    classicalLineMap U _ hχ (Diffeomorph.refl (𝓡 0) point.carrier ∞) (preserves_refl point)
        ⟨fun q => op g • q, R.isQuotientCoveringMap.continuous_const_smul _, fun a q => by
          rw [smul_smul, smul_smul]
          congr 1
          exact unop_injective (hg _).symm⟩
        (fun q => R.isQuotientCoveringMap.map_smul _) ψ =
      (Units.val (χ g)⁻¹) • ψ := by
  have : Subsingleton point.carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨b₁, hb₁, hαb⟩ := exists_primitive_transportCochain S χ
  refine Subtype.ext (funext fun f => funext fun y => ?_)
  obtain ⟨q⟩ : Nonempty R.TotalSpace :=
    ⟨(R.isQuotientCoveringMap.surjective (0 : EuclideanSpace ℝ (Fin 0))).choose⟩
  let f' : ClassifyingMap U R :=
    ⟨(⟨fun r => f.toMap (op g • r),
        f.toMap.continuous.comp (R.isQuotientCoveringMap.continuous_const_smul _)⟩, f.base),
      fun a r => by
        change f.toMap (op g • a • r) = a • f.toMap (op g • r)
        rw [← f.map_smul, smul_smul, smul_smul]
        congr 2
        exact unop_injective (hg _).symm,
      fun r => (f.proj_toMap _).trans (congrArg f.base (R.isQuotientCoveringMap.map_smul _))⟩
  obtain ⟨h⟩ := ClassifyingHomotopy.nonempty f f'
  obtain ⟨c⟩ := nonempty_chainBetween_cylinder point y y
  refine (classicalLineMap_apply (Diffeomorph.refl (𝓡 0) point.carrier ∞) (preserves_refl point)
    _ _ ψ f y f' y (fun _ => rfl) (singularChainPush_id' 0 y.chain).symm).trans ?_
  refine (ψ.2 f f' h y y c).trans ?_
  change _ = Units.val (χ g)⁻¹ * ψ.1 f y
  congr 2
  let L : C(unitInterval × point.carrier, U.TotalSpace) :=
    h.toMap.comp ((ContinuousMap.fst).prodMk (ContinuousMap.const _ q))
  have hL : h.base = (⟨U.proj, U.isQuotientCoveringMap.continuous⟩ : C(U.TotalSpace, B)).comp L :=
    ContinuousMap.ext fun p => by
      change h.base p = U.proj (h.toMap (p.1, q))
      rw [h.proj_toMap]
      exact congrArg (fun x => h.base (p.1, x)) (Subsingleton.elim _ _)
  have hpt : ∀ (e : C(point.carrier, U.TotalSpace)),
      chainValue (fun s => Additive.ofMul (b₁ (SingularSimplex.toMap s (stdSimplex.vertex 0))))
          (singularChainPush 0 e y.chain) =
        b₁ (e (0 : EuclideanSpace ℝ (Fin 0))) := by
    intro e
    rw [← chainValue_singularCochainMap]
    have hc : singularCochainMap ℤ (Additive ℂˣ) 0 e
        (fun s => Additive.ofMul (b₁ (SingularSimplex.toMap s (stdSimplex.vertex 0)))) =
        fun _ => Additive.ofMul (b₁ (e (0 : EuclideanSpace ℝ (Fin 0)))) := funext fun s =>
      congrArg (fun x => Additive.ofMul (b₁ (e x))) (Subsingleton.elim _ _)
    rw [hc]
    have h1 := linearCombination_one_of_isFundamentalCycle_point y.isFundamentalCycle
    simp only [chainValue, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
      mul_one] at h1 ⊢
    rw [← Finset.sum_smul, h1, one_smul]
    rfl
  have hcb : singularChainBoundary U.TotalSpace (0 + 1) (singularChainPush (0 + 1) L c.chain) =
      singularChainPush 0 (L.comp ((ContinuousMap.const _ (1 : unitInterval)).prodMk
          (ContinuousMap.id _))) y.chain -
        singularChainPush 0 (L.comp ((ContinuousMap.const _ (0 : unitInterval)).prodMk
          (ContinuousMap.id _))) y.chain := by
    rw [singularChainBoundary_singularChainPush]
    change singularChainPush 0 L (singularChainBoundary _ (0 + 1) c.chain) = _
    rw [c.boundary_eq]
    change singularChainPush 0 L (singularChainPush 0 _ y.chain -
      singularChainPush 0 _ y.chain) = _
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
  rw [chainValue_singularCochainMap, hL, singularChainPush_comp, ← chainValue_singularCochainMap,
    hαb, chainValue_singularCoboundary, hcb, chainValue_sub, hpt, hpt]
  change b₁ (h.toMap (1, q)) / b₁ (h.toMap (0, q)) = _
  rw [h.map_one, h.map_zero]
  change b₁ (f.toMap (op g • q)) / b₁ (f.toMap q) = _
  rw [f.map_smul, hb₁, mul_div_assoc, div_self', mul_one]

/-- Non-example. With `χ g ≠ 1` the constant function `1` is no element of the line. -/
theorem one_not_mem_classicalLine (S : ∀ b, U.proj ⁻¹' {b}) (χ : G →* ℂˣ)
    (hχ : singularCoboundary ℤ B (Additive ℂˣ) (0 + 1)
      (U.transportCochain S fun g : Fin 1 → G => χ (g 0)) = 0)
    (g : G) (hg : ∀ a, g * a = a * g) (hne : χ g ≠ 1) :
    (fun (_ : ClassifyingMap U R) (_ : FundamentalCycle point) => (1 : ℂ)) ∉
      classicalLine U (U.transportCochain S fun g : Fin 1 → G => χ (g 0)) hχ R := by
  intro h
  obtain ⟨f⟩ := ClassifyingMap.nonempty U R
  obtain ⟨y⟩ := FundamentalCycle.nonempty point
  have e := congrFun (congrFun (congrArg Subtype.val
    (classicalLineMap_translation S χ hχ g hg ⟨_, h⟩)) f) y
  change (1 : ℂ) = Units.val (χ g)⁻¹ * 1 at e
  rw [mul_one, ← Units.val_one, Units.val_inj] at e
  exact hne (inv_eq_one.1 e.symm)

end Point

/-- Example. The cocycle of the translation test exists: a homomorphism gives a cocycle of degree
one. -/
theorem singularCoboundary_transportCochain_hom (S : ∀ b, E.proj ⁻¹' {b}) (χ : Γ →* ℂˣ) :
    singularCoboundary ℤ B (Additive ℂˣ) (0 + 1)
      (E.transportCochain S fun g : Fin 1 → Γ => χ (g 0)) = 0 :=
  mem_singularCocycles_iff.1 (E.transportCochain_mem_singularCocycles S
    ((groupCohomology.isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul))

/-- Example. For the group of order two there are a universal bundle, a cocycle, a bundle over
the point and an automorphism of it which moves a non-zero element of the line. -/
theorem exists_classicalLineMap_ne :
    ∃ (C : Type) (_ : TopologicalSpace C) (U : FiniteGauge.PrincipalBundleB ℤˣ C)
      (_ : ContractibleSpace U.TotalSpace) (a : singularCochain C (Additive ℂˣ) (0 + 1))
      (ha : singularCoboundary ℤ C (Additive ℂˣ) (0 + 1) a = 0)
      (R : FiniteGauge.PrincipalBundleB ℤˣ point.carrier) (φ : ContinuousBundleMap R R)
      (hφ : ∀ q, R.proj (φ.toFun q) = R.proj q) (ψ : classicalLine U a ha R),
      classicalLineMap U a ha (Diffeomorph.refl (𝓡 0) point.carrier ∞) (preserves_refl point) φ
        hφ ψ ≠ ψ := by
  obtain ⟨C, _, U, hU⟩ := exists_contractibleSpace_totalSpace ℤˣ
  obtain ⟨S⟩ : Nonempty (∀ b, U.proj ⁻¹' {b}) :=
    ⟨fun b => ⟨(U.isQuotientCoveringMap.surjective b).choose,
      (U.isQuotientCoveringMap.surjective b).choose_spec⟩⟩
  obtain ⟨R⟩ := (inferInstance : Nonempty (FiniteGauge.PrincipalBundleB ℤˣ point.carrier))
  let χ : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom
  have hχ := singularCoboundary_transportCochain_hom (E := U) S χ
  obtain ⟨f⟩ := ClassifyingMap.nonempty U R
  obtain ⟨y⟩ := FundamentalCycle.nonempty point
  obtain ⟨ψ, hψ⟩ := (classicalLine.bijective_eval (hα := hχ) f y).2 1
  refine ⟨C, _, U, hU, _, hχ, R,
    ⟨fun q => op (-1 : ℤˣ) • q, R.isQuotientCoveringMap.continuous_const_smul _,
      fun a q => by rw [smul_smul, smul_smul, mul_comm]⟩,
    fun q => R.isQuotientCoveringMap.map_smul _, ψ, fun h => ?_⟩
  rw [classicalLineMap_translation S χ hχ (-1) (fun a => mul_comm _ a) ψ] at h
  have e := congrFun (congrFun (congrArg Subtype.val h) f) y
  have hψ' : ψ.1 f y = 1 := hψ
  change Units.val (χ (-1))⁻¹ * ψ.1 f y = ψ.1 f y at e
  rw [hψ', mul_one] at e
  norm_num [χ] at e

end

end DijkgraafWitten.ClassicalTheorySanity
