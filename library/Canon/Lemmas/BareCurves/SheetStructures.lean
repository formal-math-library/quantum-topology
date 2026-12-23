/-
Almost complex structures that depend on the sheet, as structures of the target.
-/
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.Path.CayleyField
import Canon.Lemmas.BareCurves.Path.CayleyNear
import Canon.Lemmas.Manifold.CompactCutoff

/-!
# Structures on the sheets of a curve

Almost complex structures may differ on the sheets of a curve.  If sheets that meet have the same
structure, and if all these structures are joined with a given tamed one, for example if they are
near it, then they are the values of one smooth family of almost complex structures of the target
near the curve.

## Main definition

* `BareCurves.IsJoined`: complex structures that are joined through tamed ones.

## Main results

* `BareCurves.eventually_isJoined`: this is an open condition.
* `BareCurves.exists_isSmoothFamily_eq_of_isJoined`: the structures of the target.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {A B : P → EndoField E X} {e₀ : P} {x₀ : X}

variable (σ) in
/-- The endomorphism `B` is tamed and **joined** with `A` by Cayley's path, through tamed ones. -/
def IsJoined (x : X) (A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  (∀ v, v ≠ 0 → 0 < σ.toFun x ![v, B v]) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, v ≠ 0 → 0 < σ.toFun x ![v, cayleyPath (E := E) A B t v]

/-- The family `A` of endomorphisms is smooth at the parameter and the point `q`. -/
private abbrev IsSmoothAt (A : P → EndoField E X) (q : P × X) : Prop :=
  ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun q : P × X => TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (A q.1 q.2)) q

omit [FiniteDimensional ℝ E] in
/-- Smoothness is a local property. -/
private theorem IsSmoothAt.congr {q : P × X} (hA : IsSmoothAt A q)
    (h : ∀ᶠ r in 𝓝 q, B r.1 r.2 = A r.1 r.2) : IsSmoothAt B q :=
  ContMDiffAt.congr_of_eventuallyEq hA (h.mono fun r hr => congrArg (TotalSpace.mk' (E →L[ℝ] E)
    (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) r.2) hr)

variable (σ A) in
/-- At `q` the complex structure `B` is joined with `A` by Cayley's path, through tamed ones. -/
private structure IsJoinedAt (B : P → EndoField E X) (q : P × X) : Prop where
  isSmoothAt : IsSmoothAt B q
  apply_apply (v) : B q.1 q.2 (B q.1 q.2 v) = -v
  isUnit_add : IsUnit (A q.1 q.2 + B q.1 q.2)
  isUnit_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 - t • (Ring.inverse (A q.1 q.2 + B q.1 q.2) * (B q.1 q.2 - A q.1 q.2)))
  pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v} (hv : v ≠ 0) :
    0 < σ.toFun q.2 ![v, cayleyPath (E := E) (A q.1 q.2) (B q.1 q.2) t v]

/-- This is an open condition. -/
private theorem eventually_isJoinedAt (hA : IsSmoothAt A (e₀, x₀)) (hB : IsSmoothFamily B e₀)
    (hA0 : ∀ v, v ≠ 0 → 0 < σ.toFun x₀ ![v, A e₀ x₀ v]) (h : IsJoined σ x₀ (A e₀ x₀) (B e₀ x₀)) :
    ∀ᶠ q : P × X in 𝓝 (e₀, x₀), IsJoinedAt σ A B q := by
  obtain ⟨hB0, h⟩ := h
  obtain ⟨O, hO, h1, h2⟩ := hB
  have h3 {e} (he : O ∈ 𝓝 e) (x : X) : IsSmoothAt B (e, x) :=
    h2.contMDiffAt (prod_mem_nhds he univ_mem)
  have h4 : ∀ᶠ q : P × X in 𝓝 (e₀, x₀), ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, v ≠ 0 →
      0 < σ.toFun q.2 ![v, cayleyPath (E := E) (A q.1 q.2) (B q.1 q.2) t v] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h5 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)).prod 𝓘(ℝ, E)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞
        (fun q : (ℝ × P) × X => (q.1.2, q.2)) ((t, e₀), x₀) :=
      (contMDiffAt_snd.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    have h6 := contMDiffAt_cayleyPath (E := E) (g := Prod.snd) (q₀ := ((t, e₀), x₀))
      (A := fun q : (ℝ × P) × X => A q.1.2 q.2) (B := fun q => B q.1.2 q.2) (θ := fun q => q.1.1)
      (isUnit_add_of_pos (E := E) (f := σ.toFun x₀) hA0 hB0)
      (isUnit_of_cayleyPath_pos (E := E) (f := σ.toFun x₀) (h t ht))
      (ContMDiffAt.comp ((t, e₀), x₀) hA h5) (ContMDiffAt.comp ((t, e₀), x₀) (h3 hO x₀) h5)
      (contMDiffAt_fst.comp _ contMDiffAt_fst)
    have h7 : Continuous fun z : (P × X) × ℝ => (((z.2, z.1.1), z.1.2) : (ℝ × P) × X) := by
      fun_prop
    exact (h7.tendsto ((e₀, x₀), t)).eventually (eventually_forall_pos (σ := σ)
      (L := fun (q : ℝ × P) x => cayleyPath (E := E) (A q.2 x) (B q.2 x) q.1) h6.continuousAt
      (h t ht))
  filter_upwards [h4, eventually_forall_pos hA.continuousAt hA0,
    eventually_forall_pos (h3 hO x₀).continuousAt hB0,
    (continuous_fst.tendsto (e₀, x₀)).eventually (eventually_mem_nhds_iff.2 hO)] with q hq hA hB hO
  exact ⟨h3 hO q.2, fun v => congrArg (· v) ((h1 q.1 (mem_of_mem_nhds hO)).comp_self q.2),
    isUnit_add_of_pos (E := E) (f := σ.toFun q.2) hA hB, fun ht =>
    isUnit_of_cayleyPath_pos (E := E) (f := σ.toFun q.2) (hq _ ht), fun ht v => hq _ ht v⟩

variable {S : Type} [TopologicalSpace S] [CompactSpace S] {J' : P → S → EndoField E X} {u : S → X}

/-- The structures of the sheets are joined with `A` near the curve. -/
private theorem eventually_isJoinedAt_sheets (hA : IsSmoothFamily A e₀) (hσ : σ.IsTamed (A e₀))
    (hu : Continuous u) (hJ' : IsSheetFamily J' e₀ u)
    (h : ∀ p, IsJoined σ (u p) (A e₀ (u p)) (J' e₀ p (u p))) :
    ∀ᶠ z : P × S × X in 𝓝 e₀ ×ˢ 𝓝ˢ (range fun p => (p, u p)),
      IsJoinedAt σ A (J' · z.2.1) (z.1, z.2.2) := by
  obtain ⟨O, hO, -, hA⟩ := hA
  have hΓ : IsCompact (range fun p => (p, u p)) := isCompact_range (continuous_id.prodMk hu)
  rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq hΓ, eventually_nhdsSet_iff_forall]
  rintro ⟨e, _⟩ ⟨he, p, rfl⟩
  obtain rfl : e = e₀ := he
  have h2 : Continuous fun z : P × S × X => (z.1, z.2.2) := by fun_prop
  filter_upwards [(hJ'.2 p).eventually_nhds, (h2.tendsto (e, p, u p)).eventually
    (eventually_isJoinedAt (hA.contMDiffAt (prod_mem_nhds hO univ_mem)) (hJ'.1 p) (hσ _) (h p))]
    with z h3 h4
  have h5 : J' z.1 z.2.1 z.2.2 = J' z.1 p z.2.2 := h3.self_of_nhds
  have h6 : Continuous fun q : P × X => (q.1, z.2.1, q.2) := by fun_prop
  refine ⟨h4.isSmoothAt.congr ((h6.tendsto (z.1, z.2.2)).eventually h3), ?_, ?_, ?_, ?_⟩ <;>
    rw [h5]
  exacts [h4.apply_apply, h4.isUnit_add, h4.isUnit_sub, h4.pos]

/-- **Joined structures** on the sheets of a curve are joined for nearby curves, too. -/
theorem eventually_isJoined (hA : IsSmoothFamily A e₀) (hσ : σ.IsTamed (A e₀)) (hu : Continuous u)
    (hJ' : IsSheetFamily J' e₀ u) (h : ∀ p, IsJoined σ (u p) (A e₀ (u p)) (J' e₀ p (u p))) :
    ∀ᶠ z : P × S × X in 𝓝 e₀ ×ˢ 𝓝ˢ (range fun p => (p, u p)),
      IsJoined σ z.2.2 (A z.1 z.2.2) (J' z.1 z.2.1 z.2.2) := by
  obtain ⟨O, hO, hAO, -⟩ := id hA
  filter_upwards [eventually_isJoinedAt_sheets hA hσ hu hJ' h, tendsto_fst.eventually hO]
    with z hz hzO
  have h1 := cayleyPath_one_of_isUnit (E := E)
    (fun v => congrArg (· v) ((hAO _ hzO).comp_self z.2.2)) hz.apply_apply hz.isUnit_add
    (hz.isUnit_sub (by simp))
  refine ⟨fun v hv => ?_, fun t ht v => hz.pos ht⟩
  have h2 := hz.pos (t := 1) (by simp) hv
  rwa [h1] at h2

variable [T2Space X]

omit [FiniteDimensional ℝ E] in
/-- Near the curve the structures of the sheets do not depend on the sheet. -/
private theorem exists_isOpen_sheets (hu : Continuous u) (hJ' : IsSheetFamily J' e₀ u)
    (huu : ∀ p q, u p = u q → ∀ᶠ x in 𝓝 (e₀, u p), J' x.1 p x.2 = J' x.1 q x.2)
    (h1 : ∀ᶠ z : P × S × X in 𝓝 e₀ ×ˢ 𝓝ˢ (range fun p => (p, u p)),
      IsJoinedAt σ A (J' · z.2.1) (z.1, z.2.2)) :
    ∃ O ∈ 𝓝 e₀, ∃ W : Set (S × X), IsOpen W ∧ (∀ p, (p, u p) ∈ W) ∧ ∀ e ∈ O, ∀ p x, (p, x) ∈ W →
      IsJoinedAt σ A (J' · p) (e, x) ∧ ∀ q, (q, x) ∈ W → J' e p x = J' e q x := by
  set Γ := range fun p => (p, u p)
  have hΓ : IsCompact Γ := isCompact_range (continuous_id.prodMk hu)
  have h2 : ∀ᶠ z : P × (S × X) × S × X in 𝓝 e₀ ×ˢ 𝓝ˢ Γ ×ˢ 𝓝ˢ Γ, z.2.1.2 = z.2.2.2 →
      J' z.1 z.2.1.1 z.2.1.2 = J' z.1 z.2.2.1 z.2.1.2 := by
    rw [← hΓ.nhdsSet_prod_eq hΓ, ← nhdsSet_singleton,
      ← isCompact_singleton.nhdsSet_prod_eq (hΓ.prod hΓ), eventually_nhdsSet_iff_forall]
    rintro ⟨e, _, _⟩ ⟨he, ⟨p, rfl⟩, q, rfl⟩
    obtain rfl : e = e₀ := he
    by_cases h : u p = u q
    · have h2 : Continuous fun z : P × (S × X) × S × X => (z.1, z.2.1) := by fun_prop
      have h3 : Continuous fun z : P × (S × X) × S × X => (z.1, z.2.2) := by fun_prop
      have h4 : Continuous fun z : P × (S × X) × S × X => (z.1, z.2.1.2) := by fun_prop
      filter_upwards [(h2.tendsto _).eventually (hJ'.2 p), (h3.tendsto _).eventually (hJ'.2 q),
        (h4.tendsto _).eventually (huu p q h)] with ⟨e, ⟨p', x⟩, q', x'⟩ h5 h6 h7
      intro h8
      obtain rfl : x = x' := h8
      exact h5.trans (h7.trans h6.symm)
    · filter_upwards [(isClosed_eq (f := fun z : P × (S × X) × S × X => z.2.1.2)
        (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).isOpen_compl.mem_nhds h] with z hz hz'
      exact absurd hz' hz
  obtain ⟨O₁, hO₁, W₁, hW₁, h1⟩ := mem_prod_iff.1 h1
  obtain ⟨O₂, hO₂, N, hN, h2⟩ := mem_prod_iff.1 h2
  obtain ⟨W₂, hW₂, W₃, hW₃, h3⟩ := mem_prod_iff.1 hN
  obtain ⟨W, hWo, hΓW, hW⟩ := mem_nhdsSet_iff_exists.1 (inter_mem (inter_mem hW₁ hW₂) hW₃)
  exact ⟨O₁ ∩ O₂, inter_mem hO₁ hO₂, W, hWo, fun p => hΓW ⟨p, rfl⟩, fun e he p x hx =>
    ⟨h1 (mk_mem_prod he.1 (hW hx).1.1), fun q hq =>
      h2 (mk_mem_prod he.2 (h3 (mk_mem_prod (hW hx).1.2 (hW hq).2))) rfl⟩⟩

/-- **Structures that depend on the sheet** are structures of the target near a curve, if sheets
that meet have the same structure and all these structures are joined with a tamed one. -/
theorem exists_isSmoothFamily_eq_of_isJoined (hA : IsSmoothFamily A e₀) (hσ : σ.IsTamed (A e₀))
    (hu : Continuous u) (hJ' : IsSheetFamily J' e₀ u)
    (huu : ∀ p q, u p = u q → ∀ᶠ x in 𝓝 (e₀, u p), J' x.1 p x.2 = J' x.1 q x.2)
    (huA : ∀ p, IsJoined σ (u p) (A e₀ (u p)) (J' e₀ p (u p))) :
    ∃ J'' : P → EndoField E X, IsSmoothFamily J'' e₀ ∧ σ.IsTamed (J'' e₀) ∧
      (∀ᶠ x in 𝓝 e₀ ×ˢ 𝓝ˢ (range fun p => (p, u p)), J'' x.1 x.2.2 = J' x.1 x.2.1 x.2.2) ∧
      (∃ N, IsCompact N ∧ ∀ e, ∀ x ∉ N, J'' e x = A e x) ∧
      ∀ e x, (∀ p, J' e p x = A e x) → J'' e x = A e x := by
  classical
  obtain ⟨O, hO, W, hWo, hW, h⟩ :=
    exists_isOpen_sheets hu hJ' huu (eventually_isJoinedAt_sheets hA hσ hu hJ' huA)
  obtain ⟨OA, hOA, hAO, hAs⟩ := hA
  replace hAs {e} (he : OA ∈ 𝓝 e) (x : X) : IsSmoothAt A (e, x) :=
    hAs.contMDiffAt (prod_mem_nhds he univ_mem)
  have hAA {e} (he : e ∈ OA) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : A e x (A e x v) = -v :=
    congrArg (· v) ((hAO e he).comp_self x)
  obtain ⟨θ, hθ, hθc, hθW, hθ1, hθI⟩ := exists_contMDiff_eq_one_nhdsSet 𝓘(ℝ, E)
    (isCompact_range hu) (isOpenMap_snd W hWo) (by
      rintro _ ⟨p, rfl⟩
      exact ⟨(p, u p), hW p, rfl⟩)
  -- the structures of the target
  let B : P → EndoField E X := fun e x => if h : ∃ p, (p, x) ∈ W then J' e h.choose x else A e x
  let J'' : P → EndoField E X := fun e x => cayleyPath (E := E) (A e x) (B e x) (θ x)
  have h0 {e x} (hx : θ x = 0) : J'' e x = A e x :=
    (congrArg (cayleyPath (E := E) (A e x) (B e x)) hx).trans (cayleyPath_zero (E := E) _ _)
  have h1 {e p x} (he : e ∈ O) (hx : (p, x) ∈ W) :
      J'' e x = cayleyPath (E := E) (A e x) (J' e p x) (θ x) := by
    have h2 : ∃ p, (p, x) ∈ W := ⟨p, hx⟩
    exact congrArg (fun C : E →L[ℝ] E => cayleyPath (E := E) (A e x) C (θ x))
      ((dif_pos h2).trans ((h e he _ x h2.choose_spec).2 p hx))
  have h2 {x} (hx : x ∈ tsupport θ) : ∃ p, (p, x) ∈ W := by
    obtain ⟨⟨p, _⟩, hp, rfl⟩ := hθW hx
    exact ⟨p, hp⟩
  have h3 {x} (hx : x ∉ tsupport θ) : θ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h4 {e} (heO : O ∈ 𝓝 e) (heA : OA ∈ 𝓝 e) (x : X) : IsSmoothAt J'' (e, x) := by
    by_cases hx : x ∈ tsupport θ
    · obtain ⟨p, hp⟩ := h2 hx
      obtain ⟨h5, -⟩ := h e (mem_of_mem_nhds heO) p x hp
      have h6 : IsSmoothAt (fun e x => cayleyPath (E := E) (A e x) (J' e p x) (θ x)) (e, x) :=
        contMDiffAt_cayleyPath (E := E) (g := Prod.snd) (q₀ := (e, x))
          (A := fun q : P × X => A q.1 q.2) (B := fun q => J' q.1 p q.2) (θ := fun q => θ q.2)
          h5.isUnit_add (h5.isUnit_sub (hθI x)) (hAs heA x) h5.isSmoothAt
          (hθ.contMDiffAt.comp _ contMDiffAt_snd)
      refine h6.congr ?_
      filter_upwards [(continuous_fst.tendsto (e, x)).eventually heO,
        (hWo.preimage (f := fun q : P × X => (p, q.2)) (by fun_prop)).mem_nhds hp] with q hq hq'
      exact h1 hq hq'
    · refine (hAs heA x).congr ?_
      filter_upwards [((isClosed_tsupport θ).isOpen_compl.preimage continuous_snd).mem_nhds hx]
        with q hq
      exact h0 (h3 hq)
  have hJ'' : IsSmoothFamily J'' e₀ := by
    refine ⟨{e | O ∈ 𝓝 e} ∩ {e | OA ∈ 𝓝 e}, inter_mem (eventually_mem_nhds_iff.2 hO)
      (eventually_mem_nhds_iff.2 hOA), fun e he => ⟨fun x => ContinuousLinearMap.ext fun v => ?_,
        fun x => ?_⟩, fun q hq => (h4 hq.1.1 hq.1.2 q.2).contMDiffWithinAt⟩
    · by_cases hx : x ∈ tsupport θ
      · obtain ⟨p, hp⟩ := h2 hx
        rw [h1 (mem_of_mem_nhds he.1) hp]
        exact cayleyPath_apply_apply (E := E) (hAA (mem_of_mem_nhds he.2) x)
          ((h e (mem_of_mem_nhds he.1) p x hp).1.isUnit_sub (hθI x)) v
      · rw [h0 (h3 hx)]
        exact hAA (mem_of_mem_nhds he.2) x v
    · exact (h4 he.1 he.2 x).comp x (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  refine ⟨J'', hJ'', ⟨hJ''.isAlmostComplexStructure, fun x v hv => ?_⟩, ?_,
    ⟨tsupport θ, hθc, fun e x hx => h0 (h3 hx)⟩, fun e x hx => ?_⟩
  · by_cases hx : x ∈ tsupport θ
    · obtain ⟨p, hp⟩ := h2 hx
      rw [h1 (mem_of_mem_nhds hO) hp]
      exact (h _ (mem_of_mem_nhds hO) p x hp).1.pos (hθI x) hv
    · rw [h0 (h3 hx)]
      exact hσ x v hv
  · have h5 : ∀ᶠ z : S × X in 𝓝ˢ (range fun p => (p, u p)), θ z.2 = 1 :=
      (continuous_snd.tendsto_nhdsSet (by
        rintro _ ⟨p, rfl⟩
        exact ⟨p, rfl⟩)).eventually hθ1
    have h6 : W ∈ 𝓝ˢ (range fun p => (p, u p)) := hWo.mem_nhdsSet.2 (by
      rintro _ ⟨p, rfl⟩
      exact hW p)
    filter_upwards [prod_mem_prod (inter_mem hO hOA) (inter_mem h5 h6)] with z ⟨⟨hz, hz'⟩, hz1, hzW⟩
    have h7 := (h z.1 hz z.2.1 z.2.2 hzW).1
    refine (h1 hz hzW).trans ((congrArg (cayleyPath (E := E) (A z.1 z.2.2) _) hz1).trans ?_)
    exact cayleyPath_one_of_isUnit (E := E) (hAA hz' _) h7.apply_apply h7.isUnit_add
      (h7.isUnit_sub (by simp))
  · have h5 : B e x = A e x := by
      by_cases h5 : ∃ p, (p, x) ∈ W
      · exact (dif_pos h5).trans (hx _)
      · exact dif_neg h5
    refine (congrArg (fun C : E →L[ℝ] E => cayleyPath (E := E) (A e x) C (θ x)) h5).trans ?_
    exact cayleyPath_self (E := E) _ _

end BareCurves
