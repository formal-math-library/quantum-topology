/-
Maps of supermanifolds to a manifold, from the pullback of its global functions.
-/
import Canon.Lemmas.Checks.Supergeometry.SheafMaps
import Canon.Lemmas.Supergeometry.FunctionsTopology.LocalValues
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Maps of the odd line and of ordinary manifolds, from global functions

A map `S × ℝ^{0|1} → X` to a manifold is determined by the pullback of the global smooth functions,
and every even homomorphism from these to the functions `a + θ b` comes from such a map.  The maps
to `X` of an open subset of `ℝ^p`, as a supermanifold, are the smooth maps.

## Main results

* `Checks.GlobalFunctions.existsUnique_oddPath`: maps of the odd line as homomorphisms.
* `Checks.GlobalFunctions.exists_equiv_contMDiffMap`: maps of open subsets of `ℝ^p`.
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Checks.GlobalFunctions

open Supermanifold Manifold.SuperPoint

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- A map into a manifold is continuous if its composites with all smooth functions are. -/
theorem continuous_of_forall_comp {N : Type*} [TopologicalSpace N] {g : N → X}
    (h : ∀ f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, Continuous fun p => f (g p)) : Continuous g := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) I
  refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
    hU.isClosed_compl (isClosed_singleton (x := g p)) (disjoint_singleton_right.2 fun h => h hp)
  refine mem_of_superset (((h f).isOpen_preimage _ isOpen_ne).mem_nhds
    (show f (g p) ≠ 0 from (h1 rfl).trans_ne one_ne_zero)) fun q hq => ?_
  by_contra hqU
  exact hq (h0 hqU)

/-- A map into a manifold is smooth if its composites with all smooth functions are. -/
theorem contMDiff_of_forall_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
    [ChartedSpace G N] {g : N → X}
    (h : ∀ f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, ContMDiff J 𝓘(ℝ) ∞ fun p => f (g p)) : ContMDiff J I ∞ g := by
  have hc : Continuous g := continuous_of_forall_comp fun f => (h f).continuous
  refine fun x => contMDiffAt_iff_target.2 ⟨hc.continuousAt, ?_⟩
  let L := (Module.finBasis ℝ E).equivFunL
  have hL : ContMDiffAt J 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
      (fun p => L (extChartAt I (g x) (g p))) x := contMDiffAt_pi_space.2 fun i => by
    obtain ⟨k, hk⟩ := exists_contMDiffMap_eventuallyEq (I := I) (y := g x)
      (f := fun y => L (extChartAt I (g x) y) i) (by
        filter_upwards [chart_source_mem_nhds H (g x)] with y hy
        exact contMDiffAt_pi_space.1 (L.toContinuousLinearMap.contMDiff.contMDiffAt.comp y
          (contMDiffAt_extChartAt' hy)) i)
    exact (h k).contMDiffAt.congr_of_eventuallyEq
      ((hc.continuousAt.eventually hk).mono fun _ e => e.symm)
  exact (L.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hL).congr_of_eventuallyEq
    (Eventually.of_forall fun p => (L.symm_apply_apply _).symm)

end Manifolds

section Supermanifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {S : Supermanifold.{u}}

/-- A smooth function on an open set agrees near each point with one on the manifold. -/
theorem exists_eq_global {V : Opens X} (f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) {y : X} (hy : y ∈ V) :
    ∃ (W : Opens X) (hW : W ≤ V) (G : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯), y ∈ W ∧
      ∀ x (hx : x ∈ W), f ⟨x, hW hx⟩ = G x := by
  obtain ⟨G, hG⟩ := exists_contMDiffMap_eventuallyEq_of_opens f ⟨y, hy⟩
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 hG
  refine ⟨⟨Subtype.val '' W, V.2.isOpenMap_subtype_val _ hWo⟩, ?_, G, ⟨_, hyW, rfl⟩, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · rintro _ ⟨z, hz, rfl⟩
    exact hW z hz

open SuperCommAlgebra

/-- Functions `a + θ b` are determined by their restrictions near the points. -/
theorem adjoinOdd_ext {U : Opens S.space} {a b : (S.functions U).adjoinOdd}
    (h : ∀ q ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), q ∈ W ∧
      (S.restrict hW).adjoinOdd a = (S.restrict hW).adjoinOdd b) : a = b := by
  refine ThetaPair.ext ?_ ?_ <;> refine S.ext_chartEval fun x₀ q hq hqU => ?_ <;>
    obtain ⟨W, hW, hqW, e⟩ := h q hqU
  · rw [← S.chartEval_restrict x₀ hW hq hqW, ← S.chartEval_restrict x₀ hW hq hqW]
    exact congrArg (S.chartEval x₀ hq hqW) (congrArg ThetaPair.const e)
  · rw [← S.chartEval_restrict x₀ hW hq hqW, ← S.chartEval_restrict x₀ hW hq hqW]
    exact congrArg (S.chartEval x₀ hq hqW) (congrArg ThetaPair.coeff e)

/-- Functions `a + θ b` that agree on intersections glue. -/
theorem exists_adjoinOdd_glue {U : Opens S.space} {ι : Type u} (W : ι → Opens S.space)
    (hW : ∀ i, W i ≤ U) (hU : U ≤ iSup W) (s : ∀ i, (S.functions (W i)).adjoinOdd)
    (hs : ∀ i j, (S.restrict (inf_le_left : W i ⊓ W j ≤ W i)).adjoinOdd (s i) =
      (S.restrict (inf_le_right : W i ⊓ W j ≤ W j)).adjoinOdd (s j)) :
    ∃ a : (S.functions U).adjoinOdd, ∀ i, (S.restrict (hW i)).adjoinOdd a = s i := by
  obtain ⟨a, ha, -⟩ := S.glue W (fun i => ThetaPair.const (s i))
    fun i j => congrArg ThetaPair.const (hs i j)
  obtain ⟨b, hb, -⟩ := S.glue W (fun i => ThetaPair.coeff (s i))
    fun i j => congrArg ThetaPair.coeff (hs i j)
  exact ⟨ThetaPair.mk (S.restrict hU a) (S.restrict hU b), fun i => ThetaPair.ext
    ((S.restrict_restrict _ _ _).trans (ha i)) ((S.restrict_restrict _ _ _).trans (hb i))⟩

/-- Restricting functions `a + θ b` twice. -/
theorem restrict_adjoinOdd_restrict {U V W : Opens S.space} (h : U ≤ V) (h' : V ≤ W)
    (a : (S.functions W).adjoinOdd) :
    (S.restrict h).adjoinOdd ((S.restrict h').adjoinOdd a) =
      (S.restrict (h.trans h')).adjoinOdd a :=
  ThetaPair.ext (S.restrict_restrict _ _ _) (S.restrict_restrict _ _ _)

/-- The pullbacks of functions that agree on an open set agree on its preimage. -/
theorem restrict_adjoinOdd_eq {u : C(S.space, X)}
    {ψ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] (S.functions ⊤).adjoinOdd}
    (hψ : ∀ f, (S.functions ⊤).adjoinOdd.parity (ψ f) = ψ f)
    (hu : ∀ p f, body (ThetaPair.const (ψ f)) p = f (u p)) {W : Opens X}
    {F G : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯} (h : ∀ x ∈ W, F x = G x) :
    (S.restrict (le_top : Opens.comap u W ≤ ⊤)).adjoinOdd (ψ F) =
      (S.restrict (le_top : Opens.comap u W ≤ ⊤)).adjoinOdd (ψ G) := by
  have hx : ∀ {x₀ q} (hq : q ∈ S.chartDomain x₀) f, ExteriorAlgebra.algebraMapInv
      (((S.chartEval x₀ hq (Opens.mem_top q)).comp ((OddPath.constHom _).comp ψ)) f) = f (u q) :=
    fun hq f => (S.algebraMapInv_chartEval _ _ hq _).trans (hu _ f)
  refine ThetaPair.ext ?_ ?_ <;> refine S.ext_chartEval fun x₀ q hq hqW => ?_ <;>
    have hq' : ⇑F =ᶠ[𝓝 (u q)] ⇑G := Filter.eventually_of_mem (W.2.mem_nhds hqW) h
  · refine (S.chartEval_restrict _ _ hq _ _).trans
      (Eq.trans ?_ (S.chartEval_restrict _ _ hq _ _).symm)
    exact map_eq_of_eventuallyEq OddPath.ker_augmentation_pow (hx hq) hq'
  · refine (S.chartEval_restrict _ _ hq _ _).trans
      (Eq.trans ?_ (S.chartEval_restrict _ _ hq _ _).symm)
    refine derivation_eq_of_eventuallyEq OddPath.ker_augmentation_pow (hx hq)
      (D := (S.chartEval x₀ hq (Opens.mem_top q)).toLinearMap.comp
        ((OddPath.coeffLinear _).comp ψ.toLinearMap)) (fun f g => ?_) hq'
    show S.chartEval x₀ hq _ (ThetaPair.coeff (ψ (f * g))) =
      S.chartEval x₀ hq _ _ * S.chartEval x₀ hq _ _ + S.chartEval x₀ hq _ _ * S.chartEval x₀ hq _ _
    rw [← map_mul, ← map_mul, ← map_add]
    refine congrArg _ ((congrArg ThetaPair.coeff (map_mul ψ f g)).trans ?_)
    exact congrArg (fun a => _ + a * _) (congrArg ThetaPair.const (hψ f))

/-- The pullback of functions on an open set, from that of global functions. -/
theorem exists_pullback {u : C(S.space, X)}
    {ψ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] (S.functions ⊤).adjoinOdd}
    (hψ : ∀ f, (S.functions ⊤).adjoinOdd.parity (ψ f) = ψ f)
    (hu : ∀ p f, body (ThetaPair.const (ψ f)) p = f (u p)) (V : Opens X) :
    ∃ p : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] (S.functions (Opens.comap u V)).adjoinOdd,
      ∀ {W : Opens X} (hW : W ≤ V) {f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯} {G : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯},
        (∀ x (hx : x ∈ W), f ⟨x, hW hx⟩ = G x) →
          (S.restrict (OrderHomClass.mono (Opens.comap u) hW)).adjoinOdd (p f) =
            (S.restrict (le_top : Opens.comap u W ≤ ⊤)).adjoinOdd (ψ G) := by
  have hglue : ∀ f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯, ∃ a : (S.functions (Opens.comap u V)).adjoinOdd,
      ∀ {W : Opens X} (hW : W ≤ V) {G : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯},
        (∀ x (hx : x ∈ W), f ⟨x, hW hx⟩ = G x) →
          (S.restrict (OrderHomClass.mono (Opens.comap u) hW)).adjoinOdd a =
            (S.restrict (le_top : Opens.comap u W ≤ ⊤)).adjoinOdd (ψ G) := fun f => by
    choose W hWV G hyW hG using fun y : V => exists_eq_global f y.2
    obtain ⟨a, ha⟩ := exists_adjoinOdd_glue (fun y => Opens.comap u (W y))
      (fun y => OrderHomClass.mono (Opens.comap u) (hWV y))
      (fun q hq => Opens.mem_iSup.2 ⟨⟨u q, hq⟩, hyW ⟨u q, hq⟩⟩)
      (fun y => (S.restrict le_top).adjoinOdd (ψ (G y))) fun y y' => by
        rw [restrict_adjoinOdd_restrict, restrict_adjoinOdd_restrict]
        exact restrict_adjoinOdd_eq hψ hu (W := W y ⊓ W y') fun x hx =>
          (hG y x hx.1).symm.trans (hG y' x hx.2)
    refine ⟨a, fun {W₀} hW₀ G₀ h₀ => adjoinOdd_ext fun q hq => ?_⟩
    have hqV : u q ∈ V := hW₀ hq
    refine ⟨Opens.comap u (W₀ ⊓ W ⟨u q, hqV⟩), OrderHomClass.mono _ inf_le_left,
      ⟨hq, hyW ⟨u q, hqV⟩⟩, ?_⟩
    rw [restrict_adjoinOdd_restrict, restrict_adjoinOdd_restrict]
    refine Eq.trans ?_ (restrict_adjoinOdd_eq hψ hu (W := W₀ ⊓ W ⟨u q, hqV⟩) fun x hx =>
      (hG ⟨u q, hqV⟩ x hx.2).symm.trans (h₀ x hx.1))
    have e := congrArg (S.restrict (OrderHomClass.mono (Opens.comap u)
      (inf_le_right : W₀ ⊓ W ⟨u q, hqV⟩ ≤ _))).adjoinOdd (ha ⟨u q, hqV⟩)
    rwa [restrict_adjoinOdd_restrict, restrict_adjoinOdd_restrict] at e
  choose p hp using hglue
  have key : ∀ {f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯} {a : (S.functions (Opens.comap u V)).adjoinOdd},
      (∀ q, u q ∈ V → ∃ (W : Opens X) (hW : W ≤ V) (G : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯), u q ∈ W ∧
        (∀ x (hx : x ∈ W), f ⟨x, hW hx⟩ = G x) ∧
          (S.restrict (OrderHomClass.mono (Opens.comap u) hW)).adjoinOdd a =
            (S.restrict (le_top : Opens.comap u W ≤ ⊤)).adjoinOdd (ψ G)) → p f = a :=
    fun h => adjoinOdd_ext fun q hq => by
      obtain ⟨W, hW, G, hqW, hG, e⟩ := h q hq
      exact ⟨_, OrderHomClass.mono (Opens.comap u) hW, hqW, (hp _ hW hG).trans e.symm⟩
  have two : ∀ (f g : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) q, u q ∈ V →
      ∃ (W : Opens X) (hW : W ≤ V) (F G : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯), u q ∈ W ∧
        (∀ x (hx : x ∈ W), f ⟨x, hW hx⟩ = F x) ∧ ∀ x (hx : x ∈ W), g ⟨x, hW hx⟩ = G x :=
    fun f g q hq => by
      obtain ⟨W, hW, F, hqW, hF⟩ := exists_eq_global f hq
      obtain ⟨W', hW', G, hqW', hG⟩ := exists_eq_global g hq
      exact ⟨W ⊓ W', inf_le_left.trans hW, F, G, ⟨hqW, hqW'⟩, fun x hx => hF x hx.1,
        fun x hx => hG x hx.2⟩
  refine ⟨{ toFun := p
            map_one' := key fun q hq => ⟨V, le_rfl, 1, hq, fun _ _ => rfl, ?_⟩
            map_mul' := fun f g => key fun q hq => ?_
            map_zero' := key fun q hq => ⟨V, le_rfl, 0, hq, fun _ _ => rfl, ?_⟩
            map_add' := fun f g => key fun q hq => ?_
            commutes' := fun r => key fun q hq =>
              ⟨V, le_rfl, algebraMap ℝ _ r, hq, fun _ _ => rfl, ?_⟩ }, fun hW => hp _ hW⟩
  · rw [map_one ψ]
    exact (map_one (S.restrict _).adjoinOdd.toAlgHom).trans
      (map_one (S.restrict _).adjoinOdd.toAlgHom).symm
  · obtain ⟨W, hW, F, G, hqW, hF, hG⟩ := two f g q hq
    refine ⟨W, hW, F * G, hqW, fun x hx => congrArg₂ (· * ·) (hF x hx) (hG x hx), ?_⟩
    exact (map_mul (S.restrict _).adjoinOdd.toAlgHom _ _).trans
      ((congrArg₂ (· * ·) (hp f hW hF) (hp g hW hG)).trans
        ((map_mul (S.restrict _).adjoinOdd.toAlgHom _ _).symm.trans
          (congrArg _ (map_mul ψ F G).symm)))
  · rw [map_zero ψ]
    exact (map_zero (S.restrict _).adjoinOdd.toAlgHom).trans
      (map_zero (S.restrict _).adjoinOdd.toAlgHom).symm
  · obtain ⟨W, hW, F, G, hqW, hF, hG⟩ := two f g q hq
    refine ⟨W, hW, F + G, hqW, fun x hx => congrArg₂ (· + ·) (hF x hx) (hG x hx), ?_⟩
    exact (map_add (S.restrict _).adjoinOdd.toAlgHom _ _).trans
      ((congrArg₂ (· + ·) (hp f hW hF) (hp g hW hG)).trans
        ((map_add (S.restrict _).adjoinOdd.toAlgHom _ _).symm.trans
          (congrArg _ (map_add ψ F G).symm)))
  · rw [AlgHom.commutes ψ]
    exact (AlgHom.commutes (S.restrict _).adjoinOdd.toAlgHom r).trans
      (AlgHom.commutes (S.restrict _).adjoinOdd.toAlgHom r).symm

/-- **Maps to a manifold are given by global functions**: an even homomorphism from the smooth
functions on `X` to the functions `a + θ b` on `S × ℝ^{0|1}` is the pullback of global functions
along exactly one map of that product to `X`. -/
theorem existsUnique_oddPath [I.Boundaryless] [SecondCountableTopology X]
    (ψ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] (S.functions ⊤).adjoinOdd)
    (hψ : ∀ f, (S.functions ⊤).adjoinOdd.parity (ψ f) = ψ f) :
    ∃! P : OddPath I X S, ∀ f, P.onGlobal f = ψ f := by
  obtain ⟨u, hu⟩ := SheafMap.exists_forall_body_eq (S := S)
    ⟨(OddPath.constHom _).comp ψ, fun f => congrArg ThetaPair.const (hψ f)⟩
  choose p hp using exists_pullback hψ hu
  have hparity : ∀ V f, (S.functions _).adjoinOdd.parity (p V f) = p V f := fun V f =>
    adjoinOdd_ext fun q hq => by
      obtain ⟨W, hW, G, hqW, hG⟩ := exists_eq_global f hq
      refine ⟨Opens.comap u W, OrderHomClass.mono _ hW, hqW, ?_⟩
      rw [(S.restrict _).adjoinOdd.map_parity, hp V hW hG, ← (S.restrict _).adjoinOdd.map_parity,
        hψ]
  have hrestrict : ∀ {U V : Opens X} (h : U ≤ V) f, p U (restrictFunction I h f) =
      (S.restrict (OrderHomClass.mono (Opens.comap u) h)).adjoinOdd (p V f) := fun {U V} h f =>
    adjoinOdd_ext fun q hq => by
      obtain ⟨W, hW, G, hqW, hG⟩ := exists_eq_global f (h hq)
      refine ⟨Opens.comap u (W ⊓ U), OrderHomClass.mono _ inf_le_right, ⟨hqW, hq⟩, ?_⟩
      rw [restrict_adjoinOdd_restrict]
      exact (hp U inf_le_right (G := G) fun x hx => hG x hx.1).trans
        (hp V (inf_le_left.trans hW) fun x hx => hG x hx.1).symm
  refine ⟨⟨u, p, hparity, hrestrict⟩, fun f => ?_, fun Q hQ => ?_⟩
  · have e := congrArg (S.restrict (TopHomClass.map_top (Opens.comap u)).ge).adjoinOdd
      (hp ⊤ le_rfl (f := OddPath.toTop f) (G := f) fun _ _ => rfl)
    rw [restrict_adjoinOdd_restrict, restrict_adjoinOdd_restrict] at e
    exact e.trans (ThetaPair.ext (S.restrict_refl _ _) (S.restrict_refl _ _))
  · have hv : Q.toContinuousMap = u := ContinuousMap.ext fun x => eq_of_forall_apply_eq fun f => by
      rw [← Q.algebraMapInv_pointHom (S.mem_chartDomain x) f, ← hu x f]
      exact congrArg (fun a => body (ThetaPair.const a) x) (hQ f)
    obtain ⟨v, p', hp', hr'⟩ := Q
    obtain rfl : v = u := hv
    congr 1
    funext V
    refine AlgHom.ext fun f => adjoinOdd_ext fun q hq => ?_
    obtain ⟨W, hW, G, hqW, hG⟩ := exists_eq_global f hq
    refine ⟨Opens.comap v W, OrderHomClass.mono _ hW, hqW, ?_⟩
    rw [hp V hW hG, ← hr' hW f, ← hQ G]
    have e : restrictFunction I hW f = restrictFunction I (le_top : W ≤ ⊤) (OddPath.toTop G) :=
      ContMDiffMap.ext fun x => hG x.1 x.2
    rw [e, hr']
    exact (restrict_adjoinOdd_restrict _ _ _).symm

end Supermanifolds

section Domains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {p q : ℕ}

/-- **Maps of ordinary manifolds**: the maps to `X` of an open set `W` of `ℝ^p`, as a supermanifold
with at most one odd coordinate, are the smooth maps `W → X`. -/
theorem exists_equiv_contMDiffMap (hq : q ≤ 1) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    ∃ e : MapToManifold I X (superDomain p q W) ≃ C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; I, X⟯,
      ∀ (φ : MapToManifold I X (superDomain p q W)) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (x : W),
        (φ.pullback f).1 ⟨x.1, x, trivial, rfl⟩ = algebraMap ℝ _ (f (e φ x)) := by
  let ev : W → (superDomain p q W).functions ⊤ →ₐ[ℝ] ExteriorAlgebra ℝ (Fin q → ℝ) := fun x =>
    (Pi.evalAlgHom ℝ (fun _ : openImage (⊤ : Opens W) => ExteriorAlgebra ℝ (Fin q → ℝ))
      ⟨x.1, x, trivial, rfl⟩).comp (Subalgebra.val _)
  have h1 : ∀ φ : MapToManifold I X (superDomain p q W),
      ∃! g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; I, X⟯,
        ∀ (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (x : W), ev x (φ.pullback f) = algebraMap ℝ _ (f (g x)) :=
    fun φ => by
    have := Manifold.locallyCompact_of_finiteDimensional (M := X) I
    choose u hu using fun x => exists_forall_eq_apply
      (ExteriorAlgebra.algebraMapInv.comp ((ev x).comp φ.pullback))
    have hWt : W ≤ openImage (⊤ : Opens W) := fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩
    refine ⟨⟨u, contMDiff_of_forall_comp fun f => ?_⟩, fun f x => ?_, fun g hg =>
      ContMDiffMap.ext fun x => eq_of_forall_apply_eq (I := I) fun f => ?_⟩
    · exact ((contMDiff_algebraMapInv (φ.pullback f)).comp (contMDiff_inclusion hWt)).congr
        fun x => (hu x f).symm
    · refine (LineWitness.eq_algebraMap_of_even hq ?_).trans (congrArg _ (hu x f))
      exact congrFun (congrArg Subtype.val (φ.parity_pullback f)) ⟨x.1, x, trivial, rfl⟩
    · exact ((congrArg ExteriorAlgebra.algebraMapInv (hg f x)).trans
        (ExteriorAlgebra.algebraMap_leftInverse _ _)).symm.trans (hu x f)
  have h2 : ∀ g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; I, X⟯,
      ∃! φ : MapToManifold I X (superDomain p q W),
        ∀ (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (x : W), ev x (φ.pullback f) = algebraMap ℝ _ (f (g x)) :=
    fun g => by
    have hWt : openImage (⊤ : Opens W) ≤ W := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    let g' : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), openImage (⊤ : Opens W); I, X⟯ :=
      ⟨fun y => g (Opens.inclusion hWt y), g.contMDiff.comp (contMDiff_inclusion hWt)⟩
    refine ⟨⟨(scalarFunctions p q (openImage (⊤ : Opens W))).comp
      { toFun := fun f => f.comp g'
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }, fun f => Subtype.ext (funext fun y =>
          AlgHom.commutes CliffordAlgebra.involute _)⟩, fun f x => rfl, fun φ hφ => ?_⟩
    refine MapToManifold.ext (AlgHom.ext fun f => Subtype.ext (funext fun y => ?_))
    obtain ⟨_, x, -, rfl⟩ := y
    exact hφ f x
  choose G hG hG' using h1
  choose P hP hP' using h2
  exact ⟨⟨G, P, fun φ => (hP' _ φ (hG φ)).symm, fun g => (hG' _ g (hP g)).symm⟩, hG⟩

end Domains

end Checks.GlobalFunctions
