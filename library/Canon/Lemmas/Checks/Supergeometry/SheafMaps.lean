/-
Maps of a supermanifold to a manifold as morphisms of ringed spaces.
-/
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Lemmas.Supergeometry.LinePointPath
import Canon.Supergeometry.EuclideanFieldTheory.SheafMap
import Canon.Supergeometry.EuclideanLine.Map

/-!
# Morphisms of ringed spaces to a manifold

A morphism of ringed spaces from a supermanifold `S` to a manifold `X` is a continuous map of the
spaces together with pullbacks of the smooth functions on the open sets of `X`.  It is determined
by the pullback of the global functions, and every homomorphism of algebras from these to the even
functions on `S` comes from a morphism: composed with the value at a point of `S` it is a character
of `C^∞(X)`, and such a character is the value at a point of `X`.

## Main results

* `Checks.exists_forall_eq_apply`: the characters of the algebra of smooth functions.
* `Supermanifold.SheafMap.toGlobal_bijective`: morphisms of ringed spaces and homomorphisms.
-/

open TopologicalSpace Set Filter Supermanifold Manifold.SuperPoint
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]

/-- **A character of the algebra of smooth functions is the value at a point.** -/
theorem exists_forall_eq_apply [SigmaCompactSpace X] (χ : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] ℝ) :
    ∃ x, ∀ f, χ f = f x := by
  by_contra! hne
  choose f hf using hne
  obtain ⟨h, hh, hK⟩ := Manifold.exists_contMDiff_isCompact_preimage_Iic I X
  let sq : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ → C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := fun k => (k - algebraMap ℝ _ (χ k)) ^ 2
  have hχ : ∀ k, χ (sq k) = 0 := fun k => by simp [sq]
  let h' : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := ⟨h, hh⟩
  obtain ⟨t, -, ht⟩ := (hK (χ h')).elim_nhds_subcover (fun x => {y | sq (f x) y ≠ 0}) fun x _ =>
    (isOpen_ne_fun (sq (f x)).contMDiff.continuous continuous_const).mem_nhds
      (pow_ne_zero 2 (sub_ne_zero.2 (hf x).symm))
  let k : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := sq h' + ∑ x ∈ t, sq (f x)
  have hk : ∀ y, k y ≠ 0 := fun y => by
    have e : k y = (h y - χ h') ^ 2 + ∑ x ∈ t, (f x y - χ (f x)) ^ 2 := by
      have e' := congrFun (map_sum (ContMDiffMap.coeFnAlgHom (n := ∞) (I := I) (N := X) (𝕜 := ℝ)
        (A := ℝ)) (fun x => sq (f x)) t) y
      rw [Finset.sum_apply] at e'
      exact congrArg (sq h' y + ·) e'
    have h0 : 0 ≤ ∑ x ∈ t, (f x y - χ (f x)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [e]
    by_cases hy : h y = χ h'
    · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy.le)
      have h1 : 0 < ∑ x ∈ t, (f x y - χ (f x)) ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, hx, (sq_nonneg _).lt_of_ne' hxy⟩
      exact (add_pos_of_nonneg_of_pos (sq_nonneg _) h1).ne'
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 hy)) h0).ne'
  have hu : IsUnit k := IsUnit.of_mul_eq_one (⟨fun y => (k y)⁻¹, k.contMDiff.inv₀ hk⟩ :
    C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (ContMDiffMap.ext fun y => mul_inv_cancel₀ (hk y))
  refine (hu.map χ).ne_zero ?_
  rw [map_add, hχ, zero_add, map_sum]
  exact Finset.sum_eq_zero fun x _ => hχ _

/-- Smooth functions separate the points. -/
theorem eq_of_forall_apply_eq {x y : X}
    (h : ∀ f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯, f x = f y) : x = y := by
  by_contra hne
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (isOpen_ne.mem_nhds hne)
  have h1 : b x = b y := h ⟨b, b.contMDiff⟩
  rw [b.eq_one, image_eq_zero_of_notMem_tsupport fun hy => hb hy rfl] at h1
  exact one_ne_zero h1

end Checks

namespace Supermanifold.SheafMap

open Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {S : Supermanifold.{u}}

/-- The pullback of global functions. -/
def toGlobal [I.Boundaryless] [SecondCountableTopology X] (P : SheafMap I X S) :
    MapToManifold I X S where
  pullback := (S.restrict (TopHomClass.map_top (Opens.comap P.toContinuousMap)).ge).toAlgHom.comp
    ((P.pullback ⊤).comp OddPath.toTop)
  parity_pullback _ := ((S.restrict _).map_parity _).symm.trans
    (congrArg _ (P.parity_pullback ⊤ _))

/-- The inclusion `a ↦ a + θ 0`. -/
def inclHom (A : SuperCommAlgebra.{u}) : A →ₐ[ℝ] A.adjoinOdd where
  toFun a := SuperCommAlgebra.ThetaPair.mk a 0
  map_one' := rfl
  map_mul' a b := SuperCommAlgebra.ThetaPair.ext rfl
    ((congrArg₂ (· + ·) (zero_mul b) (mul_zero (A.parity a))).trans (zero_add 0)).symm
  map_zero' := rfl
  map_add' _ _ := SuperCommAlgebra.ThetaPair.ext rfl (zero_add 0).symm
  commutes' _ := rfl

/-- The morphism as a family of maps of the odd line that are constant along it. -/
def constOddPath (P : SheafMap I X S) : OddPath I X S where
  toContinuousMap := P.toContinuousMap
  pullback V := (inclHom _).comp (P.pullback V)
  parity_pullback V f := SuperCommAlgebra.ThetaPair.ext (P.parity_pullback V f)
    (neg_eq_zero.2 (map_zero _))
  pullback_restrict h f := SuperCommAlgebra.ThetaPair.ext (P.pullback_restrict h f)
    (map_zero (S.restrict _).toAlgHom).symm

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The value at a point of the pullback of a function on an open set is that of the pullback of a
global function with the same germ. -/
theorem chartEval_pullback (P : SheafMap I X S) {x₀ p : S.space} (hp : p ∈ S.chartDomain x₀)
    {V : Opens X} (hV : P.toContinuousMap p ∈ V) {f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯}
    {F : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯} (h : ∀ᶠ z in 𝓝 (⟨P.toContinuousMap p, hV⟩ : V), f z = F z.1) :
    S.chartEval x₀ hp (show p ∈ Opens.comap P.toContinuousMap V from hV) (P.pullback V f) =
      P.constOddPath.pointHom hp F := by
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.1 h
  exact (P.constOddPath.chartEval_pullback hp hV f F
    (W := ⟨Subtype.val '' W, V.2.isOpenMap_subtype_val _ hWo⟩) ⟨_, hpW, rfl⟩
    (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by rintro ⟨_, z, hz, rfl⟩; exact hW z hz)).1

variable [I.Boundaryless] [SecondCountableTopology X]

/-- A morphism is determined by the pullback of the global functions. -/
theorem toGlobal_injective :
    Function.Injective (toGlobal : SheafMap I X S → MapToManifold I X S) := by
  intro P Q h
  have hPQ : ∀ (x₀ p : S.space) (hp : p ∈ S.chartDomain x₀) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      P.constOddPath.pointHom hp f = Q.constOddPath.pointHom hp f := fun x₀ p hp f =>
    congrArg (S.chartEval x₀ hp (Opens.mem_top p)) (DFunLike.congr_fun (congrArg (·.pullback) h) f)
  have hc : P.toContinuousMap = Q.toContinuousMap := ContinuousMap.ext fun p =>
    eq_of_forall_apply_eq (I := I) fun f => by
      have hP := P.constOddPath.algebraMapInv_pointHom (S.mem_chartDomain p) f
      rw [hPQ, Q.constOddPath.algebraMapInv_pointHom] at hP
      exact hP.symm
  obtain ⟨c, P', hP₁, hP₂⟩ := P
  obtain ⟨c', Q', hQ₁, hQ₂⟩ := Q
  obtain rfl : c = c' := hc
  obtain rfl : P' = Q' := funext fun V => AlgHom.ext fun f => S.ext_chartEval fun x₀ p hp hpV => by
    obtain ⟨F, hF⟩ := exists_contMDiffMap_eventuallyEq_of_opens f ⟨c p, hpV⟩
    exact (chartEval_pullback ⟨c, P', hP₁, hP₂⟩ hp hpV hF).trans ((hPQ x₀ p hp F).trans
      (chartEval_pullback ⟨c, Q', hQ₁, hQ₂⟩ hp hpV hF).symm)
  rfl

/-- The point of the manifold under a point of the supermanifold. -/
theorem exists_forall_body_eq (ψ : MapToManifold I X S) :
    ∃ c : C(S.space, X), ∀ p f, body (ψ.pullback f) p = f (c p) := by
  have hσ : SigmaCompactSpace X := by
    have := Manifold.locallyCompact_of_finiteDimensional (M := X) I
    infer_instance
  choose c hc using fun p => exists_forall_eq_apply ((ExteriorAlgebra.algebraMapInv.comp
    (S.chartEval p (S.mem_chartDomain p) (V := ⊤) trivial)).comp ψ.pullback)
  refine ⟨⟨c, continuous_iff_continuousAt.2 fun p U hU => ?_⟩, hc⟩
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (c p)).mem_iff.1 hU
  have hbc : Continuous fun q => b (c q) :=
    (continuous_body (ψ.pullback ⟨b, b.contMDiff⟩)).congr fun q => hc q ⟨b, b.contMDiff⟩
  refine mem_map.2 (mem_of_superset (hbc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds
    (show b (c p) ≠ 0 by rw [b.eq_one]; exact one_ne_zero))) fun q hq => hb ?_)
  exact by_contra fun h => hq (image_eq_zero_of_notMem_tsupport h)

/-- The pullback of a function on an open set of the manifold: near each point that of a global
function with the same germ. -/
theorem existsUnique_germPullback (ψ : MapToManifold I X S) {c : C(S.space, X)}
    (hc : ∀ p f, body (ψ.pullback f) p = f (c p)) {V : Opens X} (f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) :
    ∃! b : S.functions (Opens.comap c V), ∀ x₀ q (hq : q ∈ S.chartDomain x₀)
      (hqV : q ∈ Opens.comap c V) (G : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      (∀ᶠ z in 𝓝 (⟨c q, hqV⟩ : V), f z = G z.1) →
        S.chartEval x₀ hq hqV b = S.chartEval x₀ hq (Opens.mem_top q) (ψ.pullback G) := by
  have indep : ∀ x₀ q (hq : q ∈ S.chartDomain x₀) (F G : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯),
      ⇑F =ᶠ[𝓝 (c q)] ⇑G → S.chartEval x₀ hq (Opens.mem_top q) (ψ.pullback F) =
        S.chartEval x₀ hq (Opens.mem_top q) (ψ.pullback G) := fun x₀ q hq F G h =>
    map_eq_of_eventuallyEq (φ := (S.chartEval x₀ hq (Opens.mem_top q)).comp ψ.pullback)
      OddPath.ker_augmentation_pow
      (fun f => (S.algebraMapInv_chartEval (ψ.pullback f) x₀ hq _).trans (hc q f)) h
  choose F hF using fun y : V => exists_contMDiffMap_eventuallyEq_of_opens f y
  have germ : ∀ (y : V) (G G' : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯), (∀ᶠ z in 𝓝 y, f z = G z.1) →
      (∀ᶠ z in 𝓝 y, f z = G' z.1) → ⇑G =ᶠ[𝓝 y.1] ⇑G' := fun y G G' h h' => by
    rw [EventuallyEq, ← V.isOpenEmbedding'.map_nhds_eq y, eventually_map]
    filter_upwards [h, h'] with z h₁ h₂ using h₁.symm.trans h₂
  obtain ⟨b, hb, huniq⟩ := S.existsUnique_chartEval (Opens.comap c V)
    (fun x₀ q hq hqV => S.chartEval x₀ hq (Opens.mem_top q) (ψ.pullback (F ⟨c q, hqV⟩)))
    fun q hqV => by
      obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1 (hF ⟨c q, hqV⟩)
      let W' : Opens X := ⟨Subtype.val '' W, V.2.isOpenMap_subtype_val _ hWo⟩
      have hW' : W' ≤ V := by rintro _ ⟨z, -, rfl⟩; exact z.2
      refine ⟨Opens.comap c W', OrderHomClass.mono _ hW', S.restrict le_top
        (ψ.pullback (F ⟨c q, hqV⟩)), ⟨_, hqW, rfl⟩, fun x₀ r hr hrW => ?_⟩
      rw [chartEval_restrict]
      obtain ⟨z, hz, hzr⟩ := hrW
      have hz' : (⟨c r, hW' ⟨z, hz, hzr⟩⟩ : V) ∈ W := by
        rwa [show (⟨c r, hW' ⟨z, hz, hzr⟩⟩ : V) = z from Subtype.ext hzr.symm]
      exact indep x₀ r hr _ _ (germ _ _ _ (eventually_of_mem (hWo.mem_nhds hz') hW) (hF _))
  exact ⟨b, fun x₀ q hq hqV G hG =>
      (hb x₀ q hq hqV).trans (indep x₀ q hq _ _ (germ _ _ _ (hF _) hG)),
    fun b' hb' => huniq b' fun x₀ q hq hqV => hb' x₀ q hq hqV _ (hF _)⟩

/-- Every homomorphism to the even functions comes from a morphism. -/
theorem toGlobal_surjective :
    Function.Surjective (toGlobal : SheafMap I X S → MapToManifold I X S) := by
  intro ψ
  obtain ⟨c, hc⟩ := exists_forall_body_eq ψ
  choose φ hφ _ using fun V : Opens X => existsUnique_germPullback ψ hc (V := V)
  choose F hF using fun (V : Opens X) (f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) (y : V) =>
    exists_contMDiffMap_eventuallyEq_of_opens f y
  have hv : ∀ (V : Opens X) f x₀ q (hq : q ∈ S.chartDomain x₀) (hqV : q ∈ Opens.comap c V),
      S.chartEval x₀ hq hqV (φ V f) =
        S.chartEval x₀ hq (Opens.mem_top q) (ψ.pullback (F V f ⟨c q, hqV⟩)) :=
    fun V f x₀ q hq hqV => hφ V f x₀ q hq hqV _ (hF V f _)
  refine ⟨⟨c, fun V =>
    { toFun := φ V
      map_one' := S.ext_chartEval fun x₀ q hq hqV => by
        rw [hφ V 1 x₀ q hq hqV 1 (Eventually.of_forall fun _ => rfl), map_one, map_one, map_one]
      map_mul' := fun f g => S.ext_chartEval fun x₀ q hq hqV => by
        rw [hφ V (f * g) x₀ q hq hqV (F V f ⟨c q, hqV⟩ * F V g ⟨c q, hqV⟩)
          (((hF V f _).and (hF V g _)).mono fun z h => congrArg₂ (· * ·) h.1 h.2), map_mul,
          map_mul, map_mul, hv, hv]
      map_zero' := S.ext_chartEval fun x₀ q hq hqV => by
        rw [hφ V 0 x₀ q hq hqV 0 (Eventually.of_forall fun _ => rfl), map_zero, map_zero, map_zero]
      map_add' := fun f g => S.ext_chartEval fun x₀ q hq hqV => by
        rw [hφ V (f + g) x₀ q hq hqV (F V f ⟨c q, hqV⟩ + F V g ⟨c q, hqV⟩)
          (((hF V f _).and (hF V g _)).mono fun z h => congrArg₂ (· + ·) h.1 h.2), map_add,
          map_add, map_add, hv, hv]
      commutes' := fun r => S.ext_chartEval fun x₀ q hq hqV => by
        rw [hφ V _ x₀ q hq hqV (algebraMap ℝ _ r) (Eventually.of_forall fun _ => rfl),
          AlgHom.commutes, AlgHom.commutes, AlgHom.commutes] },
    fun V f => S.ext_chartEval fun x₀ q hq hqV => ?_,
    fun {U V} h f => S.ext_chartEval fun x₀ q hq hqU => ?_⟩,
    MapToManifold.ext (AlgHom.ext fun f => S.ext_chartEval fun x₀ q hq _ => ?_)⟩
  · show S.chartEval x₀ hq hqV ((S.functions _).parity (φ V f)) = S.chartEval x₀ hq hqV (φ V f)
    rw [chartEval_parity, hv, ← chartEval_parity, ψ.parity_pullback]
  · show S.chartEval x₀ hq hqU (φ U (restrictFunction I h f)) =
      S.chartEval x₀ hq hqU (S.restrict _ (φ V f))
    rw [chartEval_restrict, hv V f x₀ q hq (h hqU)]
    exact hφ U _ x₀ q hq hqU _
      (((continuous_inclusion h).tendsto (⟨c q, hqU⟩ : U)).eventually (hF V f _))
  · exact (S.chartEval_restrict x₀ _ hq _ _).trans
      (hφ ⊤ (OddPath.toTop f) x₀ q hq trivial f (Eventually.of_forall fun _ => rfl))

/-- **Morphisms of ringed spaces to a manifold are the homomorphisms of the global functions.** -/
theorem toGlobal_bijective :
    Function.Bijective (toGlobal : SheafMap I X S → MapToManifold I X S) :=
  ⟨toGlobal_injective, toGlobal_surjective⟩

end Supermanifold.SheafMap
