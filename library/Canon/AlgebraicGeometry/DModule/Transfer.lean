import Canon.Geometry.Manifold.Analytic.Distribution
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic


universe u

open scoped Manifold Topology ContDiff TensorProduct
open TopologicalSpace CategoryTheory Set

noncomputable section

section RelativeDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') (N : Type*) [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ω N]

def relativeDensityLocalPredicate (f : M → N) :
    TopCat.LocalPredicate (fun _ : TopCat.of M => ℂ) where
  pred {U} s := ∀ x : U, ∃ g : E → ℂ, AnalyticAt ℝ g (extChartAt I x.1 x.1) ∧
    ∀ᶠ y in 𝓝 x.1, ∀ hy : y ∈ U, s ⟨y, hy⟩ * (((|(tangentCoordChange I x.1 y y).det| /
      |(tangentCoordChange J (f x.1) (f y) (f y)).det| : ℝ) : ℂ)) = g (extChartAt I x.1 y)
  res {_ _} i s hs x := by
    obtain ⟨g, hg, h⟩ := hs ⟨x.1, leOfHom i x.2⟩
    exact ⟨g, hg, h.mono fun _ h hy => h (leOfHom i hy)⟩
  locality {_} s hs x := by
    obtain ⟨V, hxV, i, hV⟩ := hs x
    obtain ⟨g, hg, h⟩ := hV ⟨x, hxV⟩
    exact ⟨g, hg, by filter_upwards [h, V.isOpen.mem_nhds hxV] with y h hyV _ using h hyV⟩

def relativeDensitySheaf (f : M → N) : TopCat.Sheaf (Type u) (TopCat.of M) :=
  TopCat.subsheafToTypes (relativeDensityLocalPredicate I M J N f)

def relativeDensitySections (f : M → N) (U : Opens M) :
    Submodule (realAnalyticSubalgebra I M U) (U → ℂ) where
  carrier := {s | (relativeDensityLocalPredicate I M J N f).pred s}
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

end RelativeDensity

namespace Algebra

variable {k A B C : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A]
  [Algebra k B] [Algebra k C]

def diffOpCommutator (φ : B →ₐ[k] A) (P : B →ₗ[k] A) (b : B) : B →ₗ[k] A :=
  P ∘ₗ LinearMap.mulLeft k b - LinearMap.mulLeft k (φ b) ∘ₗ P

def diffOpOrderLT (φ : B →ₐ[k] A) : ℕ → Submodule A (B →ₗ[k] A)
  | 0 => ⊥
  | n + 1 =>
    { carrier := {P | ∀ b, diffOpCommutator φ P b ∈ diffOpOrderLT φ n}
      add_mem' {P Q} hP hQ b := by
        convert add_mem (hP b) (hQ b) using 1
        exact LinearMap.ext fun x => by
          simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply, mul_add]
          abel
      zero_mem' b := by
        convert zero_mem (diffOpOrderLT φ n)
        ext
        simp only [diffOpCommutator, LinearMap.zero_comp, LinearMap.comp_zero, sub_self,
          LinearMap.zero_apply]
      smul_mem' a P hP b := by
        convert Submodule.smul_mem _ a (hP b) using 1
        exact LinearMap.ext fun x => by
          simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
            LinearMap.coe_smul, Function.comp_apply, LinearMap.mulLeft_apply, Pi.smul_apply,
            smul_eq_mul, LinearMap.smul_apply]
          ring }

@[simp] theorem diffOpOrderLT_zero (φ : B →ₐ[k] A) : diffOpOrderLT φ 0 = ⊥ := rfl

@[simp] theorem mem_diffOpOrderLT_succ (φ : B →ₐ[k] A) (n : ℕ) (P : B →ₗ[k] A) :
    P ∈ diffOpOrderLT φ (n + 1) ↔ ∀ b, diffOpCommutator φ P b ∈ diffOpOrderLT φ n := Iff.rfl

def diffOpAlong (φ : B →ₐ[k] A) : Submodule A (B →ₗ[k] A) := ⨆ n, diffOpOrderLT φ n

def diffOpAlongComp {φ : B →ₐ[k] A} {ψ : C →ₐ[k] B} {χ : C →ₐ[k] A} (h : ∀ c, χ c = φ (ψ c))
    (P : diffOpAlong φ) (Q : diffOpAlong ψ) : diffOpAlong χ :=
  ⟨P.1 ∘ₗ Q.1, by
    have hc (P : B →ₗ[k] A) (Q : C →ₗ[k] B) (c : C) : diffOpCommutator χ (P ∘ₗ Q) c =
        P ∘ₗ diffOpCommutator ψ Q c + diffOpCommutator φ P (ψ c) ∘ₗ Q :=
      LinearMap.ext fun x => by
        simp only [diffOpCommutator, h, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulLeft_apply, LinearMap.add_apply, LinearMap.neg_apply,
          sub_eq_add_neg, map_add, map_neg, add_assoc, neg_add_cancel_left]
    have key (m : ℕ) : ∀ (n : ℕ) (P : B →ₗ[k] A) (Q : C →ₗ[k] B), P ∈ diffOpOrderLT φ (m + 1) →
        Q ∈ diffOpOrderLT ψ (n + 1) → P ∘ₗ Q ∈ diffOpOrderLT χ (m + n + 1) := by
      induction m with
      | zero =>
        intro n
        induction n with
        | zero =>
          intro P Q hP hQ
          simp only [mem_diffOpOrderLT_succ, diffOpOrderLT_zero, Submodule.mem_bot] at hP hQ ⊢
          intro c
          rw [hc, hQ, hP, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
        | succ n ihn =>
          intro P Q hP hQ c
          rw [mem_diffOpOrderLT_succ, diffOpOrderLT_zero] at hP
          rw [hc, (Submodule.mem_bot _).1 (hP (ψ c)), LinearMap.zero_comp, add_zero]
          exact ihn P _ hP ((mem_diffOpOrderLT_succ _ _ _).1 hQ c)
      | succ m ihm =>
        intro n
        induction n with
        | zero =>
          intro P Q hP hQ c
          rw [mem_diffOpOrderLT_succ, diffOpOrderLT_zero] at hQ
          rw [hc, (Submodule.mem_bot _).1 (hQ c), LinearMap.comp_zero, zero_add]
          exact ihm 0 _ Q ((mem_diffOpOrderLT_succ _ _ _).1 hP (ψ c)) hQ
        | succ n ihn =>
          intro P Q hP hQ c
          have h2 := ihm (n + 1) _ Q ((mem_diffOpOrderLT_succ _ _ _).1 hP (ψ c)) hQ
          rw [show m + (n + 1) + 1 = m + 1 + (n + 1) by omega] at h2
          rw [hc]
          exact add_mem (ihn P _ hP ((mem_diffOpOrderLT_succ _ _ _).1 hQ c)) h2
    refine Submodule.iSup_induction _ (motive := fun P' => P' ∘ₗ Q.1 ∈ diffOpAlong χ) P.2
      (fun m P' hP' => ?_) (by rw [LinearMap.zero_comp]; exact zero_mem _)
      (fun P₁ P₂ h₁ h₂ => by rw [LinearMap.add_comp]; exact add_mem h₁ h₂)
    refine Submodule.iSup_induction _ (motive := fun Q' => P' ∘ₗ Q' ∈ diffOpAlong χ) Q.2
      (fun n Q' hQ' => ?_) (by rw [LinearMap.comp_zero]; exact zero_mem _)
      (fun Q₁ Q₂ h₁ h₂ => by rw [LinearMap.comp_add]; exact add_mem h₁ h₂)
    rcases m with _ | m
    · rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP'
      rw [hP', LinearMap.zero_comp]; exact zero_mem _
    rcases n with _ | n
    · rw [diffOpOrderLT_zero, Submodule.mem_bot] at hQ'
      rw [hQ', LinearMap.comp_zero]; exact zero_mem _
    exact Submodule.mem_iSup_of_mem _ (key m n P' Q' hP' hQ')⟩

variable (k A) in
def diffOp : Subalgebra k (Module.End k A) where
  carrier := diffOpAlong (AlgHom.id k A)
  mul_mem' {P Q} hP hQ := (diffOpAlongComp (fun _ => rfl) ⟨P, hP⟩ ⟨Q, hQ⟩).2
  add_mem' := add_mem
  algebraMap_mem' c := Submodule.mem_iSup_of_mem 1 <| (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, Module.algebraMap_end_apply, map_smul, sub_self,
      LinearMap.zero_apply]

instance instSMulDiffOpDiffOpAlong (φ : B →ₐ[k] A) : SMul (diffOp k A) (diffOpAlong φ) :=
  ⟨fun Q P => diffOpAlongComp (φ := AlgHom.id k A) (ψ := φ) (χ := φ) (fun _ => rfl)
    (⟨Q.1, Q.2⟩ : diffOpAlong (AlgHom.id k A)) P⟩

instance instSMulMulOppositeDiffOpDiffOpAlong (φ : B →ₐ[k] A) :
    SMul (diffOp k B)ᵐᵒᵖ (diffOpAlong φ) :=
  ⟨fun R P => diffOpAlongComp (φ := φ) (ψ := AlgHom.id k B) (χ := φ) (fun _ => rfl) P
    (⟨R.unop.1, R.unop.2⟩ : diffOpAlong (AlgHom.id k B))⟩

instance (φ : B →ₐ[k] A) : Module (diffOp k A) (diffOpAlong φ) where
  one_smul P := Subtype.ext (LinearMap.id_comp P.1)
  mul_smul _ _ _ := rfl
  smul_zero _ := Subtype.ext (LinearMap.comp_zero _)
  smul_add _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  add_smul _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)
  zero_smul _ := Subtype.ext (LinearMap.zero_comp _)

instance (φ : B →ₐ[k] A) : Module (diffOp k B)ᵐᵒᵖ (diffOpAlong φ) where
  one_smul P := Subtype.ext (LinearMap.comp_id P.1)
  mul_smul _ _ _ := rfl
  smul_zero _ := Subtype.ext (LinearMap.zero_comp _)
  smul_add _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)
  add_smul _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  zero_smul _ := Subtype.ext (LinearMap.comp_zero _)

instance (φ : B →ₐ[k] A) : SMulCommClass (diffOp k A) (diffOp k B)ᵐᵒᵖ (diffOpAlong φ) :=
  ⟨fun _ _ _ => rfl⟩

end Algebra

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ω N]

def realAnalyticPullback {f : M → N} (hf : ContMDiff I J ω f) {U : Opens M} {V : Opens N}
    (h : MapsTo f U V) : realAnalyticSubalgebra J N V →ₐ[ℂ] realAnalyticSubalgebra I M U where
  toFun a := ⟨fun x => a.1 ⟨f x, h x.2⟩, by
    classical
    let a' : N → ℂ := fun p => if hp : p ∈ V then a.1 ⟨p, hp⟩ else 0
    have ea : (fun q : V => a' q) = a.1 := funext fun q => dif_pos q.2
    have e : (fun x : U => a' (f x)) = fun x : U => a.1 ⟨f x, h x.2⟩ :=
      funext fun x => dif_pos (h x.2)
    show ContMDiff I 𝓘(ℝ, ℂ) ω _
    rw [← e]
    intro x
    have ha : ContMDiffAt J 𝓘(ℝ, ℂ) ω a' (f x) := contMDiffAt_subtype_iff.1
      (ea ▸ (a.2 ⟨f x, h x.2⟩ : ContMDiffAt J 𝓘(ℝ, ℂ) ω a.1 ⟨f x, h x.2⟩))
    exact contMDiffAt_subtype_iff.2 (ha.comp x.1 (hf x.1))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

abbrev transferBimodule {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N)
    (h : MapsTo f U V) :
    Submodule (realAnalyticSubalgebra I M U)
      (realAnalyticSubalgebra J N V →ₗ[ℂ] realAnalyticSubalgebra I M U) :=
  Algebra.diffOpAlong (realAnalyticPullback hf h)

instance instAddCommGroupDiffOpAlongRealAnalyticPullback {f : M → N} (hf : ContMDiff I J ω f)
    (U : Opens M) (V : Opens N) (h : MapsTo f U V) :
    AddCommGroup (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  Submodule.addCommGroup _

instance instModuleDiffOpAlongRealAnalyticPullback {f : M → N} (hf : ContMDiff I J ω f)
    (U : Opens M) (V : Opens N) (h : MapsTo f U V) :
    Module (realAnalyticSubalgebra I M U)
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  Submodule.module _

instance instDistribMulActionDiffOpAlongRealAnalyticPullback {f : M → N}
    (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N) (h : MapsTo f U V) :
    DistribMulAction (realAnalyticSubalgebra I M U)
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  (instModuleDiffOpAlongRealAnalyticPullback hf U V h).toDistribMulAction

instance instSMulDiffOpAlongRealAnalyticPullback {f : M → N} (hf : ContMDiff I J ω f)
    (U : Opens M) (V : Opens N) (h : MapsTo f U V) :
    SMul (realAnalyticSubalgebra I M U)
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  (instModuleDiffOpAlongRealAnalyticPullback hf U V h).toDistribMulAction.toMulAction.toSMul

def differentialOperatorToDiffOp [I.Boundaryless] {U : Opens M} (hU : IsConnected (U : Set M)) :
    differentialOperatorSections I M U →ₐ[ℂ] Algebra.diffOp ℂ (realAnalyticSubalgebra I M U) :=
  AlgHom.codRestrict (((Pi.evalAlgHom ℂ (fun V : {V : Opens M // V ≤ U} =>
      Module.End ℂ (realAnalyticSubalgebra I M V.1)) ⟨U, le_rfl⟩).comp
      ((analyticEndomorphisms I M U).val.comp (differentialOperatorSections I M U).val) :
      differentialOperatorSections I M U →ₐ[ℂ] Module.End ℂ (realAnalyticSubalgebra I M U)))
    (Algebra.diffOp ℂ (realAnalyticSubalgebra I M U)) fun Q => by
    show Q.1.1 (⟨U, le_rfl⟩ : {V : Opens M // V ≤ U}) ∈
      Algebra.diffOpAlong (AlgHom.id ℂ (realAnalyticSubalgebra I M U))
    have hid {W : Opens M} (hWU : W ≤ U) {x : M} (hx : x ∈ W) (g : realAnalyticSubalgebra I M U)
        (hg : realAnalyticRestrict hWU g = 0) : g = 0 := by
      classical
      let a' : M → ℂ := fun y => if hy : y ∈ U then g.1 ⟨y, hy⟩ else 0
      have ea : (fun y : U => a' y) = g.1 := funext fun y => dif_pos y.2
      let u : Set M := {y | ∀ᶠ z in 𝓝 y, a' z = 0}
      have hsub : (U : Set M) ⊆ u := by
        refine hU.isPreconnected.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
          ⟨x, hWU hx, ?_⟩ ?_
        · filter_upwards [W.isOpen.mem_nhds hx] with z hz
          show (if h : z ∈ U then g.1 ⟨z, h⟩ else 0) = 0
          rw [dif_pos (hWU hz)]
          exact congrArg (fun s => s.1 ⟨z, hz⟩) hg
        rintro y ⟨hyc, hyU⟩
        have ha : ContMDiffAt I 𝓘(ℝ, ℂ) ω a' y :=
          contMDiffAt_subtype_iff.1 (ea ▸ (g.2 ⟨y, hyU⟩ : ContMDiffAt I 𝓘(ℝ, ℂ) ω g.1 ⟨y, hyU⟩))
        have hF : AnalyticAt ℝ (a' ∘ (extChartAt I y).symm) (extChartAt I y y) := by
          have := (contMDiffWithinAt_iff_contDiffWithinAt.1
            (contMDiffAt_iff_source.1 ha)).analyticWithinAt
          rwa [ModelWithCorners.Boundaryless.range_eq_univ, analyticWithinAt_univ] at this
        obtain ⟨r, hr, hFr⟩ := hF.exists_ball_analyticOnNhd
        have hN : (extChartAt I y).source ∩ extChartAt I y ⁻¹' Metric.ball (extChartAt I y y) r ∈
            𝓝 y := Filter.inter_mem (extChartAt_source_mem_nhds y)
          (continuousAt_extChartAt y (Metric.ball_mem_nhds _ hr))
        obtain ⟨y', ⟨hy's, hy'B⟩, hy'u⟩ := mem_closure_iff_nhds.1 hyc _ hN
        have hev : a' ∘ (extChartAt I y).symm =ᶠ[𝓝 (extChartAt I y y')] 0 := by
          have hc := (continuousAt_extChartAt_symm'' ((extChartAt I y).map_source hy's)).tendsto
          rw [(extChartAt I y).left_inv hy's] at hc
          exact hc.eventually hy'u
        have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hFr
          (convex_ball _ _).isPreconnected hy'B hev
        filter_upwards [hN] with z ⟨hzs, hzB⟩
        have := hz hzB
        rwa [Function.comp_apply, (extChartAt I y).left_inv hzs] at this
      exact Subtype.ext (funext fun y => (ea ▸ (hsub y.2).self_of_nhds : g.1 y = 0))
    have hmono (A : Type u) [CommRing A] [Algebra ℂ A] :
        Monotone (Algebra.diffOpOrderLT (AlgHom.id ℂ A)) := by
      refine monotone_nat_of_le_succ fun n => ?_
      induction n with
      | zero =>
        intro P hP
        rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
        rw [hP]
        exact zero_mem _
      | succ n ih => exact fun P hP b => ih (hP b)
    have hprop {W : Opens M} (hWU : W ≤ U) {x : M} (hx : x ∈ W) (n : ℕ) :
        ∀ (P : Module.End ℂ (realAnalyticSubalgebra I M U))
          (P' : Module.End ℂ (realAnalyticSubalgebra I M W)),
          (∀ g, realAnalyticRestrict hWU (P g) = P' (realAnalyticRestrict hWU g)) →
          P' ∈ Algebra.diffOpOrderLT (AlgHom.id ℂ _) n →
          P ∈ Algebra.diffOpOrderLT (AlgHom.id ℂ _) n := by
      induction n with
      | zero =>
        intro P P' hPP' hP'
        rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP' ⊢
        exact LinearMap.ext fun g => hid hWU hx _ (by rw [hPP', hP', LinearMap.zero_apply])
      | succ n ih =>
        intro P P' hPP' hP' b
        refine ih _ (Algebra.diffOpCommutator (AlgHom.id ℂ _) P' (realAnalyticRestrict hWU b))
          (fun g => ?_) (hP' _)
        simp only [Algebra.diffOpCommutator, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulLeft_apply, LinearMap.add_apply, LinearMap.neg_apply,
          AlgHom.coe_id, id_eq, sub_eq_add_neg, map_add, map_neg, map_mul, hPP']
    have hgen (W : Opens M) : Algebra.adjoin ℂ (differentialOperatorGenerators I M W) ≤
        (Algebra.diffOp ℂ (realAnalyticSubalgebra I M W)).comap
          ((Pi.evalAlgHom ℂ _ ⟨W, le_rfl⟩).comp (analyticEndomorphisms I M W).val) := by
      refine Algebra.adjoin_le fun P hP => ?_
      show P.1 ⟨W, le_rfl⟩ ∈ Algebra.diffOpAlong (AlgHom.id ℂ _)
      rcases hP with ⟨a, ha⟩ | hP
      · refine Submodule.mem_iSup_of_mem 1 fun b => ?_
        rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
        refine LinearMap.ext fun c => ?_
        simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, ha,
          LinearMap.zero_apply]
        ring
      · refine Submodule.mem_iSup_of_mem 2 fun b c => ?_
        rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
        refine LinearMap.ext fun d => ?_
        simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, hP,
          LinearMap.zero_apply]
        ring
    obtain ⟨x, hx⟩ := hU.nonempty
    obtain ⟨W, hxW, hW⟩ := Q.2 x hx
    have hQ := hgen _ (hW (W ⊓ U) inf_le_left inf_le_right)
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (hmono _).directed_le).1 hQ
    exact Submodule.mem_iSup_of_mem n (hprop inf_le_right ⟨hxW, hx⟩ n _ _
      (fun g => (Q.1.2 ⟨U, le_rfl⟩ ⟨W ⊓ U, inf_le_right⟩ inf_le_right g).symm) hn)

instance instModuleDifferentialOperatorSectionsDiffOpAlong [I.Boundaryless] {f : M → N}
    (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N) (h : MapsTo f U V)
    [Fact (IsConnected (U : Set M))] :
    Module (differentialOperatorSections I M U)
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  Module.compHom (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h))
    ((differentialOperatorToDiffOp (I := I) (U := U) Fact.out).toRingHom :
      differentialOperatorSections I M U →+* Algebra.diffOp ℂ (realAnalyticSubalgebra I M U))

instance instDistribMulActionDifferentialOperatorSectionsDiffOpAlong [I.Boundaryless]
    {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N) (h : MapsTo f U V)
    [Fact (IsConnected (U : Set M))] :
    DistribMulAction (differentialOperatorSections I M U)
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  (instModuleDifferentialOperatorSectionsDiffOpAlong hf U V h).toDistribMulAction

instance instSMulDifferentialOperatorSectionsDiffOpAlong [I.Boundaryless] {f : M → N}
    (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N) (h : MapsTo f U V)
    [Fact (IsConnected (U : Set M))] :
    SMul (differentialOperatorSections I M U)
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  (instModuleDifferentialOperatorSectionsDiffOpAlong hf U V h).toDistribMulAction
    |>.toMulAction.toSMul

instance instModuleMulOppositeDifferentialOperatorSectionsDiffOpAlong [J.Boundaryless]
    {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N) (h : MapsTo f U V)
    [Fact (IsConnected (V : Set N))] :
    Module (differentialOperatorSections J N V)ᵐᵒᵖ
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  Module.compHom (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h))
    (RingHom.op (differentialOperatorToDiffOp (I := J) (U := V) Fact.out).toRingHom :
      (differentialOperatorSections J N V)ᵐᵒᵖ →+*
        (Algebra.diffOp ℂ (realAnalyticSubalgebra J N V))ᵐᵒᵖ)

instance instDistribMulActionMulOppositeDifferentialOperatorSectionsDiffOpAlong [J.Boundaryless]
    {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N) (h : MapsTo f U V)
    [Fact (IsConnected (V : Set N))] :
    DistribMulAction (differentialOperatorSections J N V)ᵐᵒᵖ
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  (instModuleMulOppositeDifferentialOperatorSectionsDiffOpAlong hf U V h).toDistribMulAction

instance instSMulMulOppositeDifferentialOperatorSectionsDiffOpAlong [J.Boundaryless]
    {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M) (V : Opens N) (h : MapsTo f U V)
    [Fact (IsConnected (V : Set N))] :
    SMul (differentialOperatorSections J N V)ᵐᵒᵖ
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  (instModuleMulOppositeDifferentialOperatorSectionsDiffOpAlong hf U V h).toDistribMulAction
    |>.toMulAction.toSMul

instance [I.Boundaryless] [J.Boundaryless] {f : M → N} (hf : ContMDiff I J ω f) (U : Opens M)
    (V : Opens N) (h : MapsTo f U V) [Fact (IsConnected (U : Set M))]
    [Fact (IsConnected (V : Set N))] :
    SMulCommClass (differentialOperatorSections I M U) (differentialOperatorSections J N V)ᵐᵒᵖ
      (Algebra.diffOpAlong (realAnalyticPullback (U := U) (V := V) hf h)) :=
  ⟨fun _ _ _ => rfl⟩

end Transfer

namespace SpencerComplex

variable {R : Type*} [Ring R] {l : ℕ}

def sign (j : Fin l) (T : Finset (Fin l)) : ℤ := (-1) ^ (T.filter (· < j)).card

def differential (D : Fin l → R) (c : Finset (Fin l) → R) (T : Finset (Fin l)) : R :=
  ∑ j ∈ T, (sign j T : R) * (D j * c (T.erase j))

def augmentation (D : Fin l → R) : R →ₗ[Rᵐᵒᵖ] R ⧸ Submodule.span Rᵐᵒᵖ (range D) :=
  Submodule.mkQ _

end SpencerComplex
