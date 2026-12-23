/-
Tests for families of topological vector spaces over supermanifolds with complex functions.
-/
import Canon.FurtherTheory.StolzTeichner.ModuleSheaf
import Canon.Lemmas.FurtherTheory.StolzTeichner.DomainMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.MapFamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointTensor
import Canon.Lemmas.FurtherTheory.StolzTeichner.Summand
import Canon.Lemmas.FurtherTheory.StolzTeichner.SuperLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for families of topological vector spaces

Functions on a superdomain converge if all their derivatives do, uniformly on compact sets.  The
functions on a supermanifold are a family over it, its maps to other families are their even
sections, and with the opposite grading it is a family with an odd generator.  The functions on any
supermanifold are an infinite dimensional family over the point, and a family need not be locally
trivial.  The maps over a morphism are the maps out of the direct image, and over the map to a point
the functions are mapped by distributions.  Pullbacks are unique and compose, and the pullback of
the functions along any morphism are the functions.  Tensor products are unique and symmetric, with
the functions as unit, the product of column and row vectors are the matrices, and the square of the
odd line is the even line.  Over the point they are the completed projective tensor products of
topological vector spaces.
-/

noncomputable section

section Tests

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

universe u

namespace FurtherTheory.CSManifold.FunctionsTopology.Sanity

open Supermanifold (openImage)

/-- On a superdomain functions converge if all partial derivatives of all coefficients converge
uniformly on compact sets. -/
theorem tendsto_superDomain_iff {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {U : Opens W}
    {X : Type*} {l : Filter X} {F : X → grassmannFunctions p q (openImage U)}
    {a : grassmannFunctions p q (openImage U)} :
    Tendsto (fun x => (F x : (superDomain p q W).functions U)) l
      (@nhds _ ((superDomain p q W).functionsTopology U) a) ↔
        ∀ s (w : List (Fin p)), TendstoLocallyUniformly
          (fun x => (derivative w (coeffFunction s (F x))).1) (derivative w (coeffFunction s a)).1
            l := by
  have : LocallyCompactSpace (openImage U) := (openImage U).2.locallyCompactSpace
  refine Iff.trans ?_ (forall₂_congr fun s w =>
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly
      (F := fun x => toContinuousMap (derivative w (coeffFunction s (F x))))
      (f := toContinuousMap (derivative w (coeffFunction s a))))
  refine ⟨fun h => tendsto_functions_iff.1 h (domainTrivialization p q W), fun h => ?_⟩
  let U' : Opens (superDomain p q W).space := U
  let a' : (superDomain p q W).functions U' := a
  exact tendsto_pullback_of_le (.id _) (domainTrivialization p q W) (U := U') le_top (a := a') h

theorem coeffFunction_ofSmooth {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
    (f : smoothFunctions V) : coeffFunction ∅ (ofSmooth 0 f) = f := by
  have hb : grassmannBasis 0 ∅ = 1 := by
    rw [grassmannBasis, ExteriorAlgebra.basis_apply_ofCard _ Finset.card_empty,
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply]
  refine Subtype.ext (funext fun z => ?_)
  change (grassmannBasis 0).repr (algebraMap ℂ _ (f.1 z)) ∅ = f.1 z
  rw [Algebra.algebraMap_eq_smul_one, ← hb, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The topology sees derivatives: the functions `sin ((n + 1)² x) / (n + 1)` on the line are
uniformly small but do not tend to zero. -/
theorem exists_small_not_tendsto : ∃ f : ℕ → (superDomain 1 0 ⊤).functions ⊤,
    (∀ n x c, (superDomain 1 0 ⊤).HasValue (f n) x c → ‖c‖ ≤ 1 / (n + 1)) ∧
      ¬ Tendsto f atTop (@nhds _ ((superDomain 1 0 ⊤).functionsTopology ⊤) 0) := by
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let g : ℕ → EuclideanSpace ℝ (Fin 1) → ℂ := fun n v =>
    (Real.sin ((n + 1 : ℝ) ^ 2 * π v) / (n + 1 : ℝ) : ℝ)
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n => Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_sin.comp (contDiff_const.mul π.contDiff)).div_const _)
  let f : ℕ → smoothFunctions (openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) :=
    fun n => ⟨fun y => g n y.1, (hg n).contMDiff.comp contMDiff_subtype_val⟩
  refine ⟨fun n => ofSmooth 0 (f n), fun n x c hc => ?_, fun h => ?_⟩
  · rw [← (hasValue_superDomain_iff (V := ⊤) trivial).1 hc]
    change ‖ExteriorAlgebra.algebraMapInv (algebraMap ℂ _ (g n x.1))‖ ≤ _
    rw [AlgHom.commutes]
    change ‖((Real.sin ((n + 1 : ℝ) ^ 2 * π x.1) / (n + 1 : ℝ) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  · let y : openImage (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨0, ⟨0, trivial⟩, trivial, rfl⟩
    have h₁ := (TendstoLocallyUniformly.tendstoLocallyUniformlyOn
      (tendsto_superDomain_iff.1 h ∅ [0])).tendsto_at (mem_univ y)
    have h₂ : ∀ n, (derivative [0] (coeffFunction ∅ (ofSmooth 0 (f n)))).1 y = (n + 1 : ℝ) :=
      fun n => by
      rw [coeffFunction_ofSmooth, derivative_singleton]
      change fderiv ℝ (extendZero fun y => g n y.1) 0 _ = _
      rw [(extendZero_eventuallyEq (g n) y).fderiv_eq]
      have hd : HasDerivAt (fun t : ℝ => Real.sin ((n + 1 : ℝ) ^ 2 * t) / (n + 1 : ℝ)) (n + 1 : ℝ)
          (π 0) := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul ((n + 1 : ℝ) ^ 2)).sin).div_const (n + 1 : ℝ)
        simp only [id_eq, mul_zero, Real.cos_zero, one_mul, mul_one] at this
        have e : (n + 1 : ℝ) ^ 2 / (n + 1 : ℝ) = n + 1 := by field_simp
        rw [e] at this
        rwa [map_zero]
      have := (Complex.ofRealCLM.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 1))
        (hd.comp_hasFDerivAt _ π.hasFDerivAt)).fderiv
      refine (DFunLike.congr_fun this _).trans ?_
      simp [π]
    have h₃ := (Complex.continuous_re.tendsto _).comp (h₁.congr h₂)
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) _ h₃

variable {S T : CSManifold.{u}}

/-- The functions on an open set are a Hausdorff topological ring. -/
theorem isTopologicalRing (U : Opens S.space) :
    @T2Space (S.functions U) (S.functionsTopology U) ∧
      @IsTopologicalRing (S.functions U) (S.functionsTopology U) _ := by
  let := S.functionsTopology U
  have := isTopologicalAddGroup_functions U
  exact ⟨t2Space_functions U, { continuous_mul := continuous_mul_functions U }⟩

/-- The multiples `a / (n + 1)` of a function tend to zero. -/
theorem tendsto_div_nat (U : Opens S.space) (a : S.functions U) :
    Tendsto (fun n : ℕ => (1 / (n + 1) : ℂ) • a) atTop (@nhds _ (S.functionsTopology U) 0) := by
  let := S.functionsTopology U
  have := continuousSMul_functions U
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const a

/-- Pullback of functions is continuous. -/
theorem continuous_pullback (f : Hom T S) (U : Opens S.space) :
    Continuous[S.functionsTopology U, T.functionsTopology (Opens.comap f.toContinuousMap U)]
      (f.pullback U) :=
  CSManifold.continuous_pullback f U

end FurtherTheory.CSManifold.FunctionsTopology.Sanity

namespace FurtherTheory.ModuleSheaf.Sanity

open CSManifold

variable {S T : CSManifold.{u}}

/-- The functions on a supermanifold are a family, acted on by multiplication, with their own
parity, restrictions and topology. -/
theorem exists_functions_family (S : CSManifold.{u}) :
    ∃ (V : ModuleSheaf S) (e : ∀ U, V.sections U ≃ S.functions U),
      (∀ U (a : S.functions U) x, e U (a • x) = a * e U x) ∧
      (∀ U x, e U (V.parity U x) = (S.functions U).parity (e U x)) ∧
      (∀ {U U' : Opens S.space} (h : U ≤ U') x, e U (V.restrict h x) = S.restrict h (e U' x)) ∧
      ∀ U, @IsHomeomorph _ _ _ (S.functionsTopology U) (e U) :=
  ⟨functionsSheaf S, fun U => Equiv.refl (S.functions U), fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun U => by
      let := S.functionsTopology U
      exact (Homeomorph.refl (S.functions U)).isHomeomorph⟩

/-- A complete locally convex space with a continuous involution is a family over the point. -/
theorem exists_family_over_point (E : Type) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [CompleteSpace E] [T2Space E]
    [LocallyConvexSpace ℝ E] (P : E →L[ℂ] E) (hP : ∀ x, P (P x) = x) :
    ∃ (V : ModuleSheaf (superDomain 0 0 ⊤)) (e : V.sections ⊤ ≃L[ℂ] E),
      ∀ x, e (V.parity ⊤ x) = P (e x) := by
  have h : ExteriorAlgebra.algebraMapInv.comp CliffordAlgebra.involute =
      (ExteriorAlgebra.algebraMapInv : ExteriorAlgebra ℂ (Fin 0 → ℂ) →ₐ[ℂ] ℂ) :=
    ExteriorAlgebra.hom_ext (Subsingleton.elim _ _)
  let : Unique (⊤ : Opens (superDomain 0 0 ⊤).space) :=
    { default := ⟨⟨0, trivial⟩, trivial⟩
      uniq := fun x => Subtype.ext (Subtype.ext (Subsingleton.elim _ _)) }
  exact ⟨mapFamily (p := 0) (q := 0) ⊤
    ((Algebra.ofId ℂ (Module.End ℂ E)).comp ExteriorAlgebra.algebraMapInv)
    (fun v => continuous_const_smul (ExteriorAlgebra.algebraMapInv v)) P hP fun v x =>
      (map_smul P _ _).trans (congrArg (fun f => f v • P x) h.symm),
    ContinuousLinearEquiv.funUnique (⊤ : Opens (superDomain 0 0 ⊤).space) ℂ E, fun x => rfl⟩

/-- A family on the superdomain that is not locally trivial: one copy of the complex numbers at the
point `x`, and zero elsewhere. -/
theorem exists_skyscraper {p q : ℕ} (x : (superDomain p q ⊤).space) :
    ∃ V : ModuleSheaf (superDomain p q ⊤), ∀ U,
      (x ∈ U → Module.finrank ℂ (V.sections U) = 1) ∧ (x ∉ U → Subsingleton (V.sections U)) := by
  obtain ⟨V, e, -⟩ := exists_family_over_point ℂ (.id ℂ ℂ) fun _ => rfl
  let f : CSManifold.Hom (superDomain 0 0 ⊤) (superDomain p q ⊤) :=
    domainMap 0 (.const _ x) (contMDiff_const (c := x.1))
  refine ⟨directImage f V, fun U => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h : Opens.comap f.toContinuousMap U = ⊤ := top_unique fun _ _ => hx
    change Module.finrank ℂ (V.sections (Opens.comap f.toContinuousMap U)) = 1
    rw [h, e.toLinearEquiv.finrank_eq, Module.finrank_self]
  · exact ⟨V.eq_of_isEmpty fun _ h => hx h⟩

/-- The multiples `x / (n + 1)` of a section tend to zero. -/
theorem tendsto_div_nat (V : ModuleSheaf S) {U : Opens S.space} (x : V.sections U) :
    Tendsto (fun n : ℕ => (1 / (n + 1) : ℂ) • x) atTop (𝓝 0) := by
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const x

/-- Sections that agree on a cover are equal. -/
theorem ext_restrict (V : ModuleSheaf S) {ι : Type u} {U : ι → Opens S.space}
    {y y' : V.sections (iSup U)}
    (h : ∀ i, V.restrict (le_iSup U i) y = V.restrict (le_iSup U i) y') : y = y' :=
  V.ext_restrict h

/-- A family has only one section on the empty set. -/
theorem subsingleton_bot (V : ModuleSheaf S) : Subsingleton (V.sections ⊥) := by
  have h : iSup (PEmpty.elim : PEmpty.{u + 1} → Opens S.space) = ⊥ := iSup_of_empty _
  rw [← h]
  exact ⟨fun y y' => V.ext_restrict fun i => i.elim⟩

/-- Sections on disjoint open sets can be chosen independently. -/
theorem existsUnique_sup (V : ModuleSheaf S) {U U' : Opens S.space} (h : Disjoint U U')
    (x : V.sections U) (x' : V.sections U') : ∃! y : V.sections (U ⊔ U'),
      V.restrict le_sup_left y = x ∧ V.restrict le_sup_right y = x' := by
  let W : ULift.{u} Bool → Opens S.space := fun i => cond i.down U U'
  have hW : iSup W = U ⊔ U' := le_antisymm
    (iSup_le fun i => by rcases i with ⟨_ | _⟩; exacts [le_sup_right, le_sup_left])
    (sup_le (le_iSup W ⟨true⟩) (le_iSup W ⟨false⟩))
  have hs : ∀ {O : Opens S.space}, O = ⊥ → Subsingleton (V.sections O) := fun hO => by
    rw [hO]
    exact subsingleton_bot V
  obtain ⟨y, hy, hu⟩ := V.glue W (fun i => match i with | ⟨true⟩ => x | ⟨false⟩ => x') fun i j => by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    · rfl
    · exact (hs (h.symm.eq_bot)).elim _ _
    · exact (hs h.eq_bot).elim _ _
    · rfl
  refine ⟨V.restrict hW.ge y, ⟨?_, ?_⟩, fun z hz => ?_⟩
  · exact (V.restrict_restrict _ _ _).trans (hy ⟨true⟩)
  · exact (V.restrict_restrict _ _ _).trans (hy ⟨false⟩)
  · rw [← hu (V.restrict hW.le z) fun i => ?_, V.restrict_restrict, V.restrict_refl]
    rcases i with ⟨_ | _⟩
    · exact (V.restrict_restrict _ _ _).trans hz.2
    · exact (V.restrict_restrict _ _ _).trans hz.1

/-- Restrictions of sections are continuous. -/
theorem continuous_restrict (V : ModuleSheaf S) {U U' : Opens S.space} (h : U ≤ U') :
    Continuous (V.restrict h) :=
  V.continuous_restrict h

/-- Where the grading is trivial odd functions act by zero. -/
theorem smul_eq_zero_of_trivial_parity (V : ModuleSheaf S) {U : Opens S.space}
    (h : ∀ x, V.parity U x = x) {a : S.functions U} (ha : (S.functions U).parity a = -a)
    (x : V.sections U) : a • x = 0 := by
  have := IsAddTorsionFree.of_isTorsionFree ℂ (V.sections U)
  have h' := V.parity_smul U a x
  rwa [h, h, ha, neg_smul, self_eq_neg] at h'

/-- A family with an odd generator `e`: the multiples of `e` are all sections, and odd multiples are
even. -/
theorem exists_odd_generator (S : CSManifold.{u}) : ∃ (V : ModuleSheaf S) (e : V.sections ⊤),
    V.parity ⊤ e = -e ∧ (Function.Bijective fun a : S.functions ⊤ => a • e) ∧
      ∀ a : S.functions ⊤, (S.functions ⊤).parity a = -a → V.parity ⊤ (a • e) = a • e := by
  let e : (functionsSheaf S).reversed.sections ⊤ := (1 : S.functions ⊤)
  have he : (functionsSheaf S).reversed.parity ⊤ e = -e :=
    congrArg Neg.neg (map_one (S.functions ⊤).parity)
  refine ⟨(functionsSheaf S).reversed, e, he, ?_, fun a ha => ?_⟩
  · exact (funext fun a => (mul_one a).symm : id = fun a : S.functions ⊤ => a * 1) ▸
      Function.bijective_id
  · rw [ModuleSheaf.parity_smul, ha, he, neg_smul_neg]

/-- The maps from the functions to a family are its even global sections. -/
theorem existsUnique_hom (V : ModuleSheaf S) (v : V.sections ⊤) (hv : V.parity ⊤ v = v) :
    ∃! L : Hom (.id S) (functionsSheaf S) V, L.app ⊤ (1 : S.functions ⊤) = v :=
  ⟨smulHom V v hv, smulHom_one V v hv, fun _ hL => hom_ext (hL.trans (smulHom_one V v hv).symm)⟩

/-- Maps of families keep the grading: the image of one is even. -/
theorem parity_hom_one (V : ModuleSheaf S) (L : Hom (.id S) (functionsSheaf S) V) :
    V.parity ⊤ (L.app ⊤ (1 : S.functions ⊤)) = L.app ⊤ (1 : S.functions ⊤) :=
  (L.app_parity ⊤ (1 : S.functions ⊤)).symm.trans
    (congrArg (L.app ⊤) (map_one (S.functions ⊤).parity))

/-- Maps of families that agree on a dense set of sections are equal. -/
theorem hom_ext_of_dense {f : CSManifold.Hom S T} {V : ModuleSheaf S} {W : ModuleSheaf T}
    (L L' : Hom f V W) {U : Opens T.space} {D : Set (V.sections (Opens.comap f.toContinuousMap U))}
    (hD : Dense D) (h : ∀ x ∈ D, L.app U x = L'.app U x) : L.app U = L'.app U :=
  DFunLike.coe_injective ((L.continuous U).ext_on hD (L'.continuous U) h)

/-- Maps of families are complex linear. -/
theorem hom_smul {f : CSManifold.Hom S T} {V : ModuleSheaf S} {W : ModuleSheaf T} (L : Hom f V W)
    {U : Opens T.space} (c : ℂ) (x : V.sections (Opens.comap f.toContinuousMap U)) :
    L.app U (c • x) = c • L.app U x := by
  have h := L.app_smul U (algebraMap ℂ _ c) x
  rwa [AlgHom.commutes, algebraMap_smul, algebraMap_smul] at h

/-- There is only the zero map from an even family to an odd one. -/
theorem hom_eq_zero_of_parity {f : CSManifold.Hom S T} {V : ModuleSheaf S} {W : ModuleSheaf T}
    (hV : ∀ U x, V.parity U x = x) (hW : ∀ U y, W.parity U y = -y) (L : Hom f V W)
    (U : Opens T.space) : L.app U = 0 :=
  AddMonoidHom.ext fun x => by
    have := IsAddTorsionFree.of_isTorsionFree ℂ (W.sections U)
    have h := L.app_parity U x
    rwa [hV, hW, self_eq_neg] at h

/-- The parity is no map of families where there are odd functions: it is not linear. -/
theorem parity_not_hom {a : S.functions ⊤} (ha : (S.functions ⊤).parity a = -a) (h : a ≠ 0) :
    ¬ ∃ L : Hom (.id S) (functionsSheaf S) (functionsSheaf S),
      ∀ b : S.functions ⊤, L.app ⊤ b = (S.functions ⊤).parity b := by
  rintro ⟨L, hL⟩
  have := IsAddTorsionFree.of_isTorsionFree ℂ (S.functions ⊤)
  have h' : (S.functions ⊤).parity (a * 1) = a * (S.functions ⊤).parity 1 :=
    ((hL (a * 1)).symm.trans (L.app_smul ⊤ a (1 : S.functions ⊤))).trans
      (congrArg (a * ·) (hL 1))
  rw [map_one, mul_one, ha, neg_eq_self] at h'
  exact h h'

/-- The maps from a family `V` over a morphism `f` are the maps from its direct image, the family
with the sections of `V` on the preimages of open sets. -/
theorem exists_directImage_hom (f : CSManifold.Hom S T) (V : ModuleSheaf S) :
    ∃ (V' : ModuleSheaf T) (ε : Hom f V V'), (∀ U, IsHomeomorph (ε.app U)) ∧
      ∀ (W : ModuleSheaf T) (L : Hom f V W), ∃! M : Hom (.id T) V' W, ∀ U x,
        M.app U (ε.app U x) = L.app U x :=
  ⟨directImage f V, ⟨fun _ => .id _, fun _ => continuous_id, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl⟩, fun _ => (Homeomorph.refl _).isHomeomorph, fun _ L =>
      ⟨⟨L.app, L.continuous, L.natural, L.app_smul, L.app_parity⟩, fun _ _ => rfl,
        fun _ hM => Hom.ext (funext fun U => AddMonoidHom.ext (hM U))⟩⟩

/-- The maps of families over one supermanifold are its base changes along the identity. -/
theorem exists_equiv_baseChange_id (V W : ModuleSheaf S) :
    ∃ e : Hom (.id S) V W ≃ BaseChange (.id S) V W, ∀ L U x, (e L).app U x = L.app U x :=
  ⟨{ toFun := fun L => ⟨L.app, L.continuous, L.natural, L.app_smul, L.app_parity⟩
     invFun := fun φ => ⟨φ.app, φ.continuous, φ.natural, φ.app_smul, φ.app_parity⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ _ => rfl⟩

/-- Maps over two morphisms compose to a map over the composite. -/
theorem exists_comp {R : CSManifold.{u}} {f : CSManifold.Hom S T} {g : CSManifold.Hom T R}
    {V : ModuleSheaf S} {W : ModuleSheaf T} {X : ModuleSheaf R} (L : Hom f V W) (M : Hom g W X) :
    ∃ N : Hom (g.comp f) V X, ∀ U x, N.app U x = M.app U (L.app _ x) :=
  ⟨{
    app := fun U => (M.app U).comp (L.app (Opens.comap g.toContinuousMap U))
    continuous := fun U => (M.continuous U).comp (L.continuous _)
    natural := fun h x => (congrArg (M.app _) (L.natural _ x)).trans (M.natural h _)
    app_smul := fun U a x => (congrArg (M.app U) (L.app_smul _ (g.pullback U a) x)).trans
      (M.app_smul U a _)
    app_parity := fun U x => (congrArg (M.app U) (L.app_parity _ x)).trans (M.app_parity U _) },
    fun _ _ => rfl⟩

/-- The functions on `S` are mapped to those on `T` by restriction to a section `g` of `f : S → T`,
for example, if `T` is a point, by their values at a point of `S`. -/
theorem exists_hom_section (f : CSManifold.Hom S T) (g : CSManifold.Hom T S)
    (h : f.comp g = .id T) : ∃ L : Hom f (functionsSheaf S) (functionsSheaf T),
      ∀ a : S.functions ⊤, L.app ⊤ a = g.onGlobal a := by
  have hU : ∀ U, U ≤ Opens.comap g.toContinuousMap (Opens.comap f.toContinuousMap U) :=
    fun U t ht => (congrArg (fun e : CSManifold.Hom T T => e t ∈ U) h).mpr ht
  have key : ∀ e : CSManifold.Hom T T, e = .id T → ∀ U (k : U ≤ Opens.comap e.toContinuousMap U) a,
      T.restrict k (e.pullback U a) = a := by
    rintro _ rfl U k a
    exact T.restrict_refl U a
  exact ⟨{
    app := fun U => ((T.restrict (hU U)).comp (g.pullback _)).toAlgHom.toAddMonoidHom
    continuous := fun U => by
      let := T.functionsTopology
      exact ((functionsSheaf T).continuous_restrict (hU U)).comp (continuous_pullback g _)
    natural := fun k x => (congrArg (T.restrict _) (g.pullback_restrict _ x)).trans
      ((T.restrict_restrict _ _ _).trans (T.restrict_restrict _ _ _).symm)
    app_smul := fun U a x => (map_mul ((T.restrict (hU U)).comp (g.pullback _)).toAlgHom _ _).trans
      (congrArg (· * _) (key _ h U (hU U) a))
    app_parity := fun U x => ((T.restrict (hU U)).comp (g.pullback _)).map_parity x }, fun _ => rfl⟩

/-- The maps from the functions on `S` to those on a point, over the map of `S` to the point, are
the continuous linear functionals that vanish on odd functions, such as integrals over compact
sets. -/
theorem existsUnique_hom_functional {S : CSManifold.{0}} (f : CSManifold.Hom S (superDomain 0 0 ⊤))
    (l : S.functions ⊤ →ₗ[ℂ] ℂ) (hc : Continuous[S.functionsTopology ⊤, _] l)
    (hl : ∀ a, l ((S.functions ⊤).parity a) = l a) :
    ∃! L : Hom f (functionsSheaf S) (functionsSheaf (superDomain 0 0 ⊤)),
      ∀ a : S.functions ⊤, L.app ⊤ a = algebraMap ℂ ((superDomain 0 0 ⊤).functions ⊤) (l a) := by
  classical
  let P : CSManifold.{0} := superDomain 0 0 ⊤
  have hs : Subsingleton P.space :=
    inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  have hP : ∀ U : Opens P.space, U ≠ ⊤ → ∀ a b : P.functions U, a = b := fun U hU =>
    (functionsSheaf P).eq_of_isEmpty fun x hx =>
      hU (top_unique fun y _ => Subsingleton.elim x y ▸ hx)
  have hr : ∀ r : P.functions ⊤, ∃ c, r = algebraMap ℂ _ c := fun r => by
    obtain ⟨c, hc⟩ := exists_hasValue (M := P) (U := ⊤) (x := ⟨0, trivial⟩) trivial r
    exact ⟨c, eq_algebraMap_of_hasValue fun x => Subsingleton.elim ⟨0, trivial⟩ x ▸ hc⟩
  have hS : ∀ U : Opens P.space, U = ⊤ → ⊤ ≤ Opens.comap f.toContinuousMap U := by
    rintro _ rfl
    exact le_rfl
  let app : ∀ U : Opens P.space, S.functions (Opens.comap f.toContinuousMap U) →+ P.functions U :=
    fun U => if h : U = ⊤ then (algebraMap ℂ (P.functions U)).toAddMonoidHom.comp
      (l.toAddMonoidHom.comp (S.restrict (hS U h)).toAlgHom.toAddMonoidHom) else 0
  have happ : ∀ a : S.functions ⊤, app ⊤ a = algebraMap ℂ (P.functions ⊤) (l a) := fun a =>
    (DFunLike.congr_fun (dif_pos rfl) a).trans
      (congrArg (fun a => algebraMap ℂ (P.functions ⊤) (l a)) (S.restrict_refl ⊤ a))
  refine ⟨⟨app, fun U => ?_, fun {U U'} h x => ?_, fun U a x => ?_, fun U x => ?_⟩, happ,
    fun L hL => Hom.ext (funext fun U => AddMonoidHom.ext fun x => ?_)⟩
  · by_cases hU : U = ⊤
    · subst hU
      let := S.functionsTopology
      let := P.functionsTopology
      have := continuousSMul_functions (S := P) ⊤
      refine (((continuous_id.smul (continuous_const (y := (1 : P.functions ⊤)))).comp hc).congr
        fun a => ?_)
      exact (Algebra.algebraMap_eq_smul_one (l a)).symm.trans (happ a).symm
    · exact continuous_of_const fun _ _ => hP U hU _ _
  · by_cases hU : U = ⊤
    · subst hU
      obtain rfl := top_unique h
      exact (congrArg (app ⊤) (S.restrict_refl _ x)).trans (P.restrict_refl ⊤ _).symm
    · exact hP U hU _ _
  · by_cases hU : U = ⊤
    · subst hU
      obtain ⟨c, rfl⟩ := hr a
      have e : ∀ x : S.functions (Opens.comap f.toContinuousMap ⊤),
          f.pullback ⊤ (algebraMap ℂ (P.functions ⊤) c) * x = c • x :=
        fun x => (congrArg (· * x) ((f.pullback ⊤).toAlgHom.commutes c)).trans
          (Algebra.smul_def c x).symm
      exact (congrArg (app ⊤) (e x)).trans ((happ _).trans ((congrArg _ (map_smul l c x)).trans
        ((map_mul (algebraMap ℂ (P.functions ⊤)) c _).trans
          (congrArg (algebraMap ℂ (P.functions ⊤) c * ·) (happ x).symm))))
    · exact hP U hU _ _
  · by_cases hU : U = ⊤
    · subst hU
      exact (happ _).trans ((congrArg _ (hl x)).trans
        (((P.functions ⊤).parity_algebraMap _).symm.trans
          (congrArg (P.functions ⊤).parity (happ x).symm)))
    · exact hP U hU _ _
  · by_cases hU : U = ⊤
    · subst hU
      exact (hL x).trans (happ x).symm
    · exact hP U hU _ _

/-- Maps over a morphism that agree on a dense set of sections are equal. -/
theorem baseChange_ext_of_dense {f : CSManifold.Hom T S} {V : ModuleSheaf S} {W : ModuleSheaf T}
    (φ φ' : BaseChange f V W) {U : Opens S.space} {D : Set (V.sections U)} (hD : Dense D)
    (h : ∀ x ∈ D, φ.app U x = φ'.app U x) : φ.app U = φ'.app U :=
  DFunLike.coe_injective ((φ.continuous U).ext_on hD (φ'.continuous U) h)

/-- Maps over a morphism are complex linear. -/
theorem baseChange_smul {f : CSManifold.Hom T S} {V : ModuleSheaf S} {W : ModuleSheaf T}
    (φ : BaseChange f V W) {U : Opens S.space} (c : ℂ) (x : V.sections U) :
    φ.app U (c • x) = c • φ.app U x := by
  have h := φ.app_smul U (algebraMap ℂ _ c) x
  rwa [AlgHom.commutes, algebraMap_smul, algebraMap_smul] at h

/-- A map over the flip is linear up to the sign of odd functions: the identity is none. -/
theorem id_not_over_flip {a : S.functions ⊤} (ha : (S.functions ⊤).parity a = -a) (h : a ≠ 0) :
    ¬ ∃ φ : BaseChange (flip S) (functionsSheaf S) (functionsSheaf S),
      ∀ b : S.functions ⊤, φ.app ⊤ b = b := by
  rintro ⟨φ, hφ⟩
  have := IsAddTorsionFree.of_isTorsionFree ℂ (S.functions ⊤)
  have h' : a * 1 = (S.functions ⊤).parity a * 1 :=
    ((hφ (a * 1)).symm.trans (φ.app_smul ⊤ a (1 : S.functions ⊤))).trans
      (congrArg ((S.functions ⊤).parity a * ·) (hφ 1))
  rw [mul_one, mul_one, ha, self_eq_neg] at h'
  exact h h'

/-- The functions on the source of a morphism are the pullback of the functions on its target, for
example of the functions on a supermanifold to a point of it. -/
theorem exists_isPullback_functions (f : CSManifold.Hom T S) :
    ∃ φ : BaseChange f (functionsSheaf S) (functionsSheaf T),
      (∀ U (a : S.functions U), φ.app U a = f.pullback U a) ∧ φ.IsPullback :=
  ⟨pullbackMap f, fun _ _ => rfl, isPullback_pullbackMap f⟩

/-- The maps over a morphism `f` to a family `W` are the maps to its direct image, the family with
the sections of `W` on the preimages of open sets. -/
theorem exists_directImage (f : CSManifold.Hom T S) (W : ModuleSheaf T) :
    ∃ (W' : ModuleSheaf S) (ε : BaseChange f W' W), (∀ U, IsHomeomorph (ε.app U)) ∧
      ∀ (V : ModuleSheaf S) (φ : BaseChange f V W), ∃! L : Hom (.id S) V W', ∀ U x,
        ε.app U (L.app U x) = φ.app U x :=
  ⟨directImage f W, ⟨fun _ => .id _, fun _ => continuous_id, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl⟩, fun _ => (Homeomorph.refl _).isHomeomorph, fun _ φ =>
      ⟨⟨φ.app, φ.continuous, φ.natural, φ.app_smul, φ.app_parity⟩, fun _ _ => rfl,
        fun _ hL => Hom.ext_app hL⟩⟩

/-- The grading involution of a family is a map over the flip of the parameters, and it makes the
family its own pullback along the flip. -/
theorem exists_isPullback_parity (V : ModuleSheaf S) : ∃ φ : BaseChange (flip S) V V,
    (∀ U x, φ.app U x = V.parity U x) ∧ φ.IsPullback := by
  refine ⟨⟨fun U => (V.parity U).toAddMonoidHom, V.continuous_parity,
    fun h x => (V.restrict_parity h x).symm, V.parity_smul, fun _ _ => rfl⟩, fun _ _ => rfl,
      fun W ψ => ⟨.ofLinear
        (fun U =>
          { toFun := fun x => ψ.app U (V.parity U x)
            map_add' := fun x y => (congrArg (ψ.app U) (map_add (V.parity U) x y)).trans
              (map_add (ψ.app U) _ _)
            map_smul' := fun a x => ?_ })
        (fun U => (ψ.continuous U).comp (V.continuous_parity U)) (fun h x => ?_)
        fun U x => ψ.app_parity U _, fun U x => ?_, fun L hL => ?_⟩⟩
  · rw [V.parity_smul, ψ.app_smul]
    exact congrArg (· • ψ.app _ _) ((S.functions _).parity_parity a)
  · exact (congrArg (ψ.app _) (V.restrict_parity h x).symm).trans (ψ.natural h _)
  · exact congrArg (ψ.app U) (V.parity_parity U x)
  · exact Hom.ext_app fun U x => (congrArg (L.app U) (V.parity_parity U x)).symm.trans (hL U _)

/-- Two pullbacks of a family are isomorphic. -/
theorem isPullback_unique {f : CSManifold.Hom T S} {V : ModuleSheaf S} {W W' : ModuleSheaf T}
    {φ : BaseChange f V W} {φ' : BaseChange f V W'} (h : φ.IsPullback) (h' : φ'.IsPullback) :
    ∃ (L : Hom (.id T) W W') (L' : Hom (.id T) W' W), (∀ U x, L.app _ (φ.app U x) = φ'.app U x) ∧
      (∀ U x, L'.app U (L.app U x) = x) ∧ ∀ U x, L.app U (L'.app U x) = x := by
  obtain ⟨L, L', h₁, h₂, h₃⟩ := h.exists_inverse h'
  exact ⟨L, L', h₁, fun U x => congrArg (fun f : Hom (.id T) W W => f.app U x) h₂,
    fun U x => congrArg (fun f : Hom (.id T) W' W' => f.app U x) h₃⟩

/-- The zero map of families. -/
def zeroHom (V W : ModuleSheaf S) : Hom (.id S) V W where
  app _ := 0
  continuous _ := continuous_const
  natural _ _ := (map_zero _).symm
  app_smul _ _ _ := (smul_zero _).symm
  app_parity _ _ := (map_zero _).symm

/-- The zero map to a family with a section other than zero is no pullback. -/
theorem eq_zero_of_isPullback {f : CSManifold.Hom T S} {V : ModuleSheaf S} {W : ModuleSheaf T}
    {φ : BaseChange f V W} (hφ : ∀ U x, φ.app U x = 0) (h : φ.IsPullback) {U : Opens T.space}
    (x : W.sections U) : x = 0 := by
  have := (h W φ).unique (y₁ := Hom.id W) (y₂ := zeroHom W W) (fun _ _ => rfl)
    fun U x => (hφ U x).symm
  exact congrArg (fun L : Hom (.id T) W W => L.app U x) this

/-- Pullbacks along two morphisms compose to a pullback along the composite. -/
theorem isPullback_comp {R : CSManifold.{u}} {f : CSManifold.Hom T S} {g : CSManifold.Hom R T}
    {V : ModuleSheaf S} {W : ModuleSheaf T} {W' : ModuleSheaf R} {φ : BaseChange f V W}
    {ψ : BaseChange g W W'} {χ : BaseChange (f.comp g) V W'} (hφ : φ.IsPullback)
    (hψ : ψ.IsPullback) (hχ : ∀ U x, χ.app U x = ψ.app _ (φ.app U x)) : χ.IsPullback := by
  intro X κ
  obtain ⟨L, hL, hL'⟩ := hφ (directImage g X)
    ⟨κ.app, κ.continuous, κ.natural, κ.app_smul, κ.app_parity⟩
  obtain ⟨M, hM, hM'⟩ := hψ X ⟨L.app, L.continuous, L.natural, L.app_smul, L.app_parity⟩
  refine ⟨M, fun U x => ?_, fun N hN => hM' N fun U x => ?_⟩
  · rw [hχ]
    exact (hM _ _).trans (hL U x)
  · let K : Hom (.id T) W (directImage g X) :=
      { app := fun U => (N.app _).comp (ψ.app U)
        continuous := fun U => (N.continuous _).comp (ψ.continuous U)
        natural := fun h y => (congrArg (N.app _) (ψ.natural h y)).trans (N.natural _ _)
        app_smul := fun U a y => (congrArg (N.app _) (ψ.app_smul U a y)).trans (N.app_smul _ _ _)
        app_parity := fun U y => (congrArg (N.app _) (ψ.app_parity U y)).trans (N.app_parity _ _) }
    have := hL' K fun U x => (congrArg (N.app _) (hχ U x)).symm.trans (hN U x)
    exact congrArg (fun K : Hom (.id T) W (directImage g X) => K.app U x) this

/-- An odd section passes an odd function at the cost of a sign. -/
theorem bilinear_smul_right {V V' W : ModuleSheaf S} (b : Bilinear V V' W) {U : Opens S.space}
    {a : S.functions U} (ha : (S.functions U).parity a = -a) {x : V.sections U}
    (hx : V.parity U x = -x) (y : V'.sections U) : b.app U x (a • y) = -(a • b.app U x y) := by
  rw [b.app_smul_right_odd U a x y ha, hx, map_neg, LinearMap.neg_apply, smul_neg]

/-- Bilinear maps that agree on dense sets of sections are equal. -/
theorem bilinear_ext_of_dense {V V' W : ModuleSheaf S} (b b' : Bilinear V V' W) {U : Opens S.space}
    {D : Set (V.sections U)} {D' : Set (V'.sections U)} (hD : Dense D) (hD' : Dense D')
    (h : ∀ x ∈ D, ∀ y ∈ D', b.app U x y = b'.app U x y) : b.app U = b'.app U :=
  LinearMap.ext₂ fun x y => congrFun ((b.continuous U).ext_on (hD.prod hD') (b'.continuous U)
    fun p hp => h p.1 hp.1 p.2 hp.2) (x, y)

/-- Multiplication without a sign is not bilinear for an odd generator. -/
theorem mul_not_bilinear {a : S.functions ⊤} (ha : (S.functions ⊤).parity a = -a) (h : a ≠ 0) :
    ¬ ∃ b : Bilinear (functionsSheaf S).reversed (functionsSheaf S) (functionsSheaf S).reversed,
      ∀ x y : S.functions ⊤, b.app ⊤ x y = x * y := by
  rintro ⟨b, hb⟩
  have := IsAddTorsionFree.of_isTorsionFree ℂ (S.functions ⊤)
  let e : (functionsSheaf S).reversed.sections ⊤ := (1 : S.functions ⊤)
  have he : (functionsSheaf S).reversed.parity ⊤ e = -e :=
    congrArg Neg.neg (map_one (S.functions ⊤).parity)
  have h' : 1 * (a * 1) = -(a * (1 * 1)) :=
    (hb 1 (a * 1)).symm.trans ((bilinear_smul_right b ha he (1 : S.functions ⊤)).trans
      (congrArg (fun z : S.functions ⊤ => -(a * z)) (hb 1 1)))
  rw [one_mul, mul_one, one_mul, mul_one, self_eq_neg] at h'
  exact h h'

/-- The functions are their own tensor square, by multiplication. -/
theorem exists_isTensor_mul (S : CSManifold.{u}) :
    ∃ m : Bilinear (functionsSheaf S) (functionsSheaf S) (functionsSheaf S),
      (∀ U (a b : S.functions U), m.app U a b = a * b) ∧ m.IsTensor :=
  ⟨mulBilinear S, fun _ _ _ => rfl, isTensor_mulBilinear S⟩

/-- The functions are a unit for the tensor product. -/
theorem exists_isTensor_smul (V : ModuleSheaf S) : ∃ m : Bilinear (functionsSheaf S) V V,
    (∀ U (a : S.functions U) x, m.app U a x = a • x) ∧ m.IsTensor :=
  ⟨smulBilinear V, fun _ _ _ => rfl, isTensor_smulBilinear V⟩

/-- The tensor product of the families of column vectors and row vectors is the family of
matrices. -/
theorem exists_isTensor_matrix (S : CSManifold.{u}) (m n : ℕ) :
    ∃ b : Bilinear ((functionsSheaf S).power (Fin m)) ((functionsSheaf S).power (Fin n))
      ((functionsSheaf S).power (Fin m × Fin n)),
      (∀ U (x : Fin m → S.functions U) (y : Fin n → S.functions U) i j,
        b.app U x y (i, j) = x i * y j) ∧ b.IsTensor :=
  ⟨outer, fun _ _ _ _ _ => rfl, isTensor_outer⟩

/-- Over the point the tensor product is the completed projective tensor product of topological
vector spaces. -/
theorem exists_isTensor_point (V V' : ModuleSheaf (superDomain 0 0 ⊤)) :
    ∃ (W : ModuleSheaf (superDomain 0 0 ⊤)) (m : Bilinear V V' W)
      (e : W.sections ⊤ ≃L[ℂ] CompletedProjectiveTensorProduct ℂ (V.sections ⊤) (V'.sections ⊤)),
      m.IsTensor ∧ ∀ x y, e (m.app ⊤ x y) = .tmul x y := by
  have : ContinuousSMul ℂ
      (CompletedProjectiveTensorProduct ℂ (V.sections ⊤) (V'.sections ⊤)) :=
    CompletedProjectiveTensorProduct.continuousSMul
  have : LocallyConvexSpace ℝ
      (CompletedProjectiveTensorProduct ℂ (V.sections ⊤) (V'.sections ⊤)) :=
    CompletedProjectiveTensorProduct.withSeminorms.toLocallyConvexSpace
  let P (V : ModuleSheaf (superDomain 0 0 ⊤)) : V.sections ⊤ →L[ℂ] V.sections ⊤ :=
    ⟨V.parity ⊤, V.continuous_parity ⊤⟩
  let Q := CompletedProjectiveTensorProduct.mapCLM (P V) (P V')
  have hQ (x y) : Q (.tmul x y) = .tmul (V.parity ⊤ x) (V'.parity ⊤ y) :=
    CompletedProjectiveTensorProduct.mapCLM_tmul (P V) (P V') x y
  have hQQ : Q.comp Q = .id ℂ _ := CompletedProjectiveTensorProduct.ext_tmul fun x y =>
    (congrArg Q (hQ x y)).trans ((hQ _ _).trans
      (congrArg₂ _ (V.parity_parity ⊤ x) (V'.parity_parity ⊤ y)))
  have hQ' : ∀ x, Q (Q x) = x := DFunLike.congr_fun hQQ
  have hW := exists_family_over_point
    (CompletedProjectiveTensorProduct ℂ (V.sections ⊤) (V'.sections ⊤)) Q hQ'
  obtain ⟨W, e, he⟩ := hW
  have he' x y : W.parity ⊤ (e.symm (.tmul x y)) =
      e.symm (.tmul (V.parity ⊤ x) (V'.parity ⊤ y)) := by
    have h := (he (e.symm (.tmul x y))).trans (congrArg Q (e.apply_symm_apply (.tmul x y)))
    exact e.injective ((h.trans (hQ x y)).trans (e.apply_symm_apply _).symm)
  have : Subsingleton (superDomain 0 0 ⊤).space :=
    inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  have h₀ (U : Opens (superDomain 0 0 ⊤).space) : U = ⊤ ∨ ∀ x, x ∉ U :=
    or_iff_not_imp_right.2 fun h => by
      push Not at h
      exact top_unique fun y _ => Subsingleton.elim h.choose y ▸ h.choose_spec
  have h₁ (a : (superDomain 0 0 ⊤).functions ⊤) : ∃ c, a = algebraMap ℂ _ c := by
    obtain ⟨c, hc⟩ :=
      exists_hasValue (M := superDomain 0 0 ⊤) (U := ⊤) (x := ⟨0, trivial⟩) trivial a
    exact ⟨c, eq_algebraMap_of_hasValue fun x => Subsingleton.elim ⟨0, trivial⟩ x ▸ hc⟩
  have h := exists_isTensor_of_constant (V := V) (V' := V') (W := W) h₀ h₁ e he'
  exact h.elim fun m hm => ⟨W, m, e, hm⟩

/-- Two tensor products are isomorphic. -/
theorem isTensor_unique {V V' W W' : ModuleSheaf S} {m : Bilinear V V' W} {m' : Bilinear V V' W'}
    (h : m.IsTensor) (h' : m'.IsTensor) : ∃ (L : Hom (.id S) W W') (L' : Hom (.id S) W' W),
      (∀ U x y, L.app U (m.app U x y) = m'.app U x y) ∧ (∀ U z, L'.app U (L.app U z) = z) ∧
        ∀ U z, L.app U (L'.app U z) = z := by
  obtain ⟨L, L', h₁, h₂, h₃⟩ := h.exists_inverse h'
  exact ⟨L, L', h₁, fun U z => congrArg (fun f : Hom (.id S) W W => f.app U z) h₂,
    fun U z => congrArg (fun f : Hom (.id S) W' W' => f.app U z) h₃⟩

/-- The tensor product is symmetric, and two odd arguments that pass each other change the sign. -/
theorem exists_isTensor_swap {V V' W : ModuleSheaf S} {m : Bilinear V V' W} (h : m.IsTensor) :
    ∃ m' : Bilinear V' V W, m'.IsTensor ∧
      (∀ U x y, V.parity U x = x → m'.app U y x = m.app U x y) ∧
        ∀ U x y, V.parity U x = -x → V'.parity U y = -y → m'.app U y x = -m.app U x y :=
  ⟨m.swap, h.swap, fun _ _ y hx => m.swapApp_of_even hx y, fun U x y hx hy =>
    (m.swapApp_of_odd hx y).trans ((congrArg (m.app U x) hy).trans (map_neg _ _))⟩

/-- The zero map to a family with a section other than zero is no tensor product. -/
theorem eq_zero_of_isTensor {V V' W : ModuleSheaf S} {m : Bilinear V V' W}
    (hm : ∀ U x y, m.app U x y = 0) (h : m.IsTensor) {U : Opens S.space} (z : W.sections U) :
    z = 0 := by
  have := (h W m).unique (y₁ := Hom.id W) (y₂ := zeroHom W W) (fun _ _ _ => rfl)
    fun U x y => (hm U x y).symm
  exact congrArg (fun L : Hom (.id S) W W => L.app U z) this

/-- The product of two odd lines. -/
def oddProduct (S : CSManifold.{u}) :
    Bilinear (functionsSheaf S).reversed (functionsSheaf S).reversed (functionsSheaf S) where
  app U := (LinearMap.mul ℂ (S.functions U)).compl₂ ((flip S).pullback U).toLinearMap
  continuous U := by
    let := S.functionsTopology U
    have : Continuous (S.functions U).parity := continuous_pullback (flip S) U
    exact (continuous_mul_functions U).comp (continuous_fst.prodMk (this.comp continuous_snd))
  natural {U U'} h x y := by
    suffices ∀ x y : S.functions U', S.restrict h x * (S.functions U).parity (S.restrict h y) =
      S.restrict h (x * (S.functions U').parity y) from this x y
    intro x y
    rw [map_mul, (S.restrict h).map_parity]
  app_smul_left U a x y := mul_assoc a _ _
  app_smul_right_even U a x y h := by
    suffices ∀ x y : S.functions U, x * (S.functions U).parity (a * y) =
      a * (x * (S.functions U).parity y) from this x y
    intro x y
    rw [map_mul, h, ← mul_assoc, ← mul_assoc, (S.functions U).even_comm a _ h]
  app_smul_right_odd U a x y h := by
    suffices ∀ x y : S.functions U, x * (S.functions U).parity (a * y) =
      a * (-(S.functions U).parity x * (S.functions U).parity y) from this x y
    intro x y
    rw [map_mul, h, ← mul_assoc, ← mul_assoc, mul_neg, mul_neg, (S.functions U).odd_comm a _ h,
      (S.functions U).parity_parity]
  app_parity U x y := by
    suffices ∀ x y : S.functions U, (S.functions U).parity (x * (S.functions U).parity y) =
      -(S.functions U).parity x * (S.functions U).parity (-(S.functions U).parity y) from this x y
    intro x y
    rw [map_mul, map_neg, neg_mul_neg]

/-- An odd function changes the sign when it passes the generator of the odd line. -/
theorem exists_bilinear_neg (S : CSManifold.{u}) : ∃ (V W : ModuleSheaf S) (b : Bilinear V V W)
    (e : V.sections ⊤), (∀ a : S.functions ⊤, (S.functions ⊤).parity a = -a →
      b.app ⊤ e (a • e) = -(a • b.app ⊤ e e)) ∧
        Function.Injective fun a : S.functions ⊤ => a • b.app ⊤ e e := by
  let e : (functionsSheaf S).reversed.sections ⊤ := (1 : S.functions ⊤)
  have he : (functionsSheaf S).reversed.parity ⊤ e = -e :=
    congrArg Neg.neg (map_one (S.functions ⊤).parity)
  refine ⟨_, _, oddProduct S, e, fun a ha => bilinear_smul_right _ ha he e, ?_⟩
  have h : (oddProduct S).app ⊤ e e = (1 : S.functions ⊤) :=
    (congrArg ((1 : S.functions ⊤) * ·) (map_one (S.functions ⊤).parity)).trans (mul_one _)
  rw [h]
  exact fun a b hab => (mul_one a).symm.trans (hab.trans (mul_one b))

/-- The tensor square of the odd line is the even line. -/
theorem isTensor_oddProduct (S : CSManifold.{u}) : (oddProduct S).IsTensor := by
  intro W b
  let e : ∀ U, (functionsSheaf S).reversed.sections U := fun U => (1 : S.functions U)
  have he : ∀ U, (functionsSheaf S).reversed.parity U (e U) = -e U := fun U =>
    congrArg Neg.neg (map_one (S.functions U).parity)
  have hr : ∀ U, (functionsSheaf S).reversed.restrict le_top (e ⊤) = e U := fun U =>
    map_one (S.restrict le_top).toAlgHom
  have hs : ∀ U (a : S.functions U), a • e U = a := fun U a => mul_one a
  have hc : W.parity ⊤ (b.app ⊤ (e ⊤) (e ⊤)) = b.app ⊤ (e ⊤) (e ⊤) := by
    rw [b.app_parity, he, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have key : ∀ U (x y : S.functions U), b.app U x y =
      (x * (S.functions U).parity y) • W.restrict le_top (b.app ⊤ (e ⊤) (e ⊤)) := fun U x y => by
    have hy : b.app U (e U) y = (S.functions U).parity y • b.app U (e U) (e U) := by
      obtain ⟨c, d, hc, hd, rfl⟩ := exists_even_add_odd _ y
      have h₀ : b.app U (e U) c = c • b.app U (e U) (e U) :=
        (congrArg (b.app U _) (hs U c).symm).trans (b.app_smul_right_even U c _ _ hc)
      have h₁ : b.app U (e U) d = -d • b.app U (e U) (e U) := by
        refine (congrArg (b.app U _) (hs U d).symm).trans ?_
        rw [b.app_smul_right_odd U d _ _ hd, he, map_neg, LinearMap.neg_apply, smul_neg, neg_smul]
      rw [map_add, hc, hd, add_smul, ← h₀, ← h₁]
      exact map_add (b.app U _) c d
    rw [← b.natural, hr, mul_smul, ← hy]
    exact (congrArg (fun z => b.app U z y) (hs U x).symm).trans (b.app_smul_left U x _ _)
  refine ⟨smulHom W _ hc, fun U x y => (key U x y).symm, fun L hL => hom_ext ?_⟩
  have h₁ : (oddProduct S).app ⊤ (e ⊤) (e ⊤) = (1 : S.functions ⊤) :=
    (congrArg ((1 : S.functions ⊤) * ·) (map_one (S.functions ⊤).parity)).trans (mul_one _)
  exact ((congrArg (L.app ⊤) h₁).symm.trans (hL ⊤ _ _)).trans (smulHom_one W _ hc).symm

end FurtherTheory.ModuleSheaf.Sanity

end Tests

end
