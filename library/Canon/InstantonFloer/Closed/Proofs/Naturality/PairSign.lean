/-
The sign by which a rotation of the frame changes the orientations of a pair of critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.PointFraming
import Canon.InstantonFloer.Closed.Proofs.Naturality.SignCocycle

/-!
# Signs of pairs in two frames

A path between two irreducible critical points has a sign in each of two rotated frames, both for
one framing of its operator and the framings that orientation data give at its ends.  The product
does not depend on the framing and, by the switch theory, neither on the path.  It multiplies
along composites and is invariant under gauge transformations.

## Main definitions

* `FarTopology.InstantonClosed.IsRotation.IsPairSign`: the product along a path.
* `FarTopology.InstantonClosed.IsRotation.pairSign`: the sign of a pair of points.

## Main results

* `FarTopology.InstantonClosed.IsRotation.eq_pairSign`: independence of the path.
* `FarTopology.InstantonClosed.IsRotation.isSignCocycle_pairSign`: the two laws.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}

namespace IsRotation

variable (h : IsRotation e e') {π : P.Element}
include h

/-- **The linearised operators along a path and along its rotation correspond.** -/
theorem pathOperator_turn {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) {u : PairPath M}
    (hu : u ∈ (orientationSubmodule e : Set (PairPath M))) :
    pathOperator (fun t => hessian (h.rotatedFamily P) (h.rotatedElement π)
        (matForm (e.transition e') (A t))) (fun _ => 0) (h.turnBorderEquiv.unknown u) =
      h.turnBorderEquiv.rhs (pathOperator (fun t => hessian P π (A t)) (fun _ => 0) u) := by
  obtain ⟨hs, hre⟩ := orientationSubmodule_le_smoothPaths hu
  rw [pathOperator_hessian_zero, pathOperator_hessian_zero, (h.turnBorderEquiv_apply u).1,
    (h.turnBorderEquiv_apply _).2]
  exact h.linearizedOperator_rotated π hA hs fun t =>
    ⟨contMDiff_slice hs.1 t, fun x => (hre t x).1,
      fun a => ⟨contMDiff_slice (hs.2 a) t, fun x => (hre t x).2 a⟩⟩

/-- A rotation carries framings of linearised operators. -/
theorem isPathFraming_turn {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    {bA : Border (PairPath M) (PairPath M)}
    (hb : IsPathFraming e (fun t => hessian P π (A t)) bA) :
    IsPathFraming e' (fun t => hessian (h.rotatedFamily P) (h.rotatedElement π)
        (matForm (e.transition e') (A t))) (h.turnBorderEquiv.push bA) :=
  ⟨(h.turnBorderEquiv.push_levels bA).1 ▸ hb.1,
    (h.turnBorderEquiv.isFraming_push_on (fun _ hu => h.pathOperator_turn hA hu) bA).2 hb.2⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A rotation carries glued borders to glued borders. -/
theorem push_gluedBorder (x y : Border (PairPath M) (PairPath M)) (p : ℝ × ℝ) :
    h.turnBorderEquiv.push (gluedBorder x y p) =
      gluedBorder (h.turnBorderEquiv.push x) (h.turnBorderEquiv.push y) p := by
  have key : ∀ c w, shift c (h.turnBorderEquiv.rhs w) = h.turnBorderEquiv.rhs (shift c w) ∧
      shift c (h.turnBorderEquiv.unknown w) = h.turnBorderEquiv.unknown (shift c w) :=
    fun c w => ⟨rfl, rfl⟩
  simp only [gluedBorder,
    h.turnBorderEquiv.transport_push (k := shift p.1) (k' := shift p.1) (l := shift (-p.1))
      (l' := shift (-p.1)) (fun w => (key _ w).1) (fun u => (key _ u).2),
    h.turnBorderEquiv.transport_push (k := shift p.2) (k' := shift p.2) (l := shift (-p.2))
      (l' := shift (-p.2)) (fun w => (key _ w).1) (fun u => (key _ u).2),
    h.turnBorderEquiv.push_append]

variable (d : OrientationData P π)
  (d' : OrientationData (h.rotatedFamily P) (h.rotatedElement π))

/-- The integer `s` is the product of the signs in the two frames of one framing of the path `A`
from `α` to `β`. -/
def IsPairSign (α β : Form M) (A : ℝ → Form M) (s : ℤˣ) : Prop :=
  ∃ bA σ σ', IsPathFraming e (fun t => hessian P π (A t)) bA ∧
    IsPathSign e (fun t => hessian P π (A t)) bA (pointFraming d α) (pointFraming d β) σ ∧
    IsPathSign e' (fun t => hessian (h.rotatedFamily P) (h.rotatedElement π)
        (matForm (e.transition e') (A t))) (h.turnBorderEquiv.push bA)
      (pointFraming d' (matForm (e.transition e') α))
      (pointFraming d' (matForm (e.transition e') β)) σ' ∧
    σ * σ' = s

open Classical in
/-- The sign of a pair of points: that of some path between them, `1` where there is none. -/
def pairSign (α β : Form M) : ℤˣ :=
  if hs : ∃ A s, IsEndPath e α β A ∧ h.IsPairSign d d' α β A s then hs.choose_spec.choose else 1

variable {d d'} {α β γ : Form M} {A B : ℝ → Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)

include hα in
/-- The framing of a rotated point. -/
theorem isEndFraming_turn :
    IsEndFraming (h.rotatedFamily P) (h.rotatedElement π) (matForm (e.transition e') α)
      (pointFraming d' (matForm (e.transition e') α)) :=
  isEndFraming_pointFraming d' ((h.mem_criticalSet_rotated_iff π α).2 hα.1)
    ((h.isIrreducible_matForm α).2 hα.2)

variable (hS : HasSwitchTheory P π)
  (hS' : HasSwitchTheory (h.rotatedFamily P) (h.rotatedElement π))
include hα hβ hS hS'

/-- The squares of a path and of its rotation are switchable. -/
theorem isSwitchable_both (hA : IsEndPath e α β A) :
    IsSwitchable e (fun t => hessian P π (A t)) (pointFraming d α) (pointFraming d β) ∧
      IsSwitchable e' (fun t => hessian (h.rotatedFamily P) (h.rotatedElement π)
        (matForm (e.transition e') (A t))) (pointFraming d' (matForm (e.transition e') α))
        (pointFraming d' (matForm (e.transition e') β)) :=
  ⟨hS.switchable α β A _ _ (isEndFraming_pointFraming d hα.1 hα.2)
      (isEndFraming_pointFraming d hβ.1 hβ.2) hA,
    hS'.switchable _ _ _ _ _ (h.isEndFraming_turn hα) (h.isEndFraming_turn hβ)
      (hA.rotate hα.1.1 hβ.1.1 e')⟩

/-- Every path has such a product. -/
theorem exists_isPairSign (hA : IsEndPath e α β A) : ∃ s, h.IsPairSign d d' α β A s := by
  obtain ⟨h₁, h₂⟩ := h.isSwitchable_both (d := d) (d' := d') hα hβ hS hS' hA
  obtain ⟨bA, hb⟩ := h₁.exists_framing
  obtain ⟨σ, hσu, hσ⟩ := h₁.exists_isPathSign hb
  obtain ⟨σ', hσu', hσ'⟩ := h₂.exists_isPathSign (h.isPathFraming_turn hA.1 hb)
  exact ⟨(hσu.mul hσu').unit, bA, σ, σ', hb, hσ, hσ', rfl⟩

/-- A path has one such product. -/
theorem isPairSign_unique (hA : IsEndPath e α β A) {s t : ℤˣ}
    (hs : h.IsPairSign d d' α β A s) (ht : h.IsPairSign d d' α β A t) : t = s := by
  obtain ⟨h₁, h₂⟩ := h.isSwitchable_both (d := d) (d' := d') hα hβ hS hS' hA
  obtain ⟨b, σ, σ', hb, hσ, hσ', hst⟩ := hs
  obtain ⟨b₂, τ, τ', hb₂, hτ, hτ', htt⟩ := ht
  have e₁ := h₁.eq_relSign_mul hb hb₂ hσ hτ
  have e₂ := h₂.eq_relSign_mul (h.isPathFraming_turn hA.1 hb) (h.isPathFraming_turn hA.1 hb₂)
    hσ' hτ'
  rw [h.turnBorderEquiv.relSign_push_on (fun w hw w' hw' => Submodule.sub_mem _ hw hw')
    (Submodule.zero_mem _) fun _ hu => h.pathOperator_turn hA.1 hu] at e₂
  have hu : IsUnit τ := h₁.isUnit_of_isPathSign hb₂ hτ
  rw [e₁] at hu
  have hρ := Int.isUnit_mul_self (isUnit_of_mul_isUnit_left hu)
  refine Units.ext ?_
  rw [← htt, ← hst, e₁, e₂, mul_mul_mul_comm, hρ, one_mul]

/-- **The product does not depend on the path.** -/
theorem isPairSign_of_isPairSign (hA : IsEndPath e α β A) (hB : IsEndPath e α β B) {s : ℤˣ}
    (hs : h.IsPairSign d d' α β A s) : h.IsPairSign d d' α β B s := by
  set C : ℝ → ℝ → Form M := fun σ t => (1 - σ) • A t + σ • B t
  have hC : ∀ σ, IsEndPath e α β (C σ) := hA.segment hB hα.1.1 hβ.1.1
  have hlin : ∀ σ t, (1 - σ) • matForm (e.transition e') (A t) +
      σ • matForm (e.transition e') (B t) = matForm (e.transition e') (C σ t) := fun σ t => by
    simp only [C, matForm_add, matForm_smul]
  choose f hf using fun σ : Icc (0 : ℝ) 1 =>
    h.exists_isPairSign (d := d) (d' := d') hα hβ hS hS' (hC σ)
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun σ₀ => by
    obtain ⟨b, σ, σ', hb, hσ, hσ', hst⟩ := hf σ₀
    have ev₁ := (hS.family α β A B _ _ (isEndFraming_pointFraming d hα.1 hα.2)
      (isEndFraming_pointFraming d hβ.1 hβ.2) hA hB).eventually_isPathSign σ₀.2 hb hσ
    have hfam := hS'.family _ _ _ _ _ _ (h.isEndFraming_turn (d' := d') hα)
      (h.isEndFraming_turn (d' := d') hβ) (hA.rotate hα.1.1 hβ.1.1 e')
      (hB.rotate hα.1.1 hβ.1.1 e')
    simp only [hlin] at hfam
    have ev₂ := hfam.eventually_isPathSign σ₀.2 (h.isPathFraming_turn (hC σ₀).1 hb) hσ'
    rw [nhds_subtype_eq_comap_nhdsWithin]
    filter_upwards [(ev₁.and ev₂).comap _] with τ hτ
    exact h.isPairSign_unique hα hβ hS hS' (hC τ) ⟨b, σ, σ', hτ.1.1, hτ.1.2, hτ.2.2, hst⟩ (hf τ)
  have h01 := hloc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  have h0 : h.IsPairSign d d' α β A (f ⟨0, left_mem_Icc.2 zero_le_one⟩) := by
    simpa [C] using hf ⟨0, left_mem_Icc.2 zero_le_one⟩
  have h1 : h.IsPairSign d d' α β B (f ⟨1, right_mem_Icc.2 zero_le_one⟩) := by
    simpa [C] using hf ⟨1, right_mem_Icc.2 zero_le_one⟩
  rwa [← h01, h.isPairSign_unique hα hβ hS hS' hA hs h0] at h1

/-- **The sign of the pair is that of any of its paths.** -/
theorem eq_pairSign (hA : IsEndPath e α β A) {s : ℤˣ} (hs : h.IsPairSign d d' α β A s) :
    s = h.pairSign d d' α β := by
  have hex : ∃ A s, IsEndPath e α β A ∧ h.IsPairSign d d' α β A s := ⟨A, s, hA, hs⟩
  obtain ⟨hB, hB'⟩ := hex.choose_spec.choose_spec
  exact (h.isPairSign_unique hα hβ hS hS' hB hB'
    (h.isPairSign_of_isPairSign hα hβ hS hS' hA hB hs)).trans
      (by rw [pairSign, dif_pos hex])

/-- The sign of the pair is one of each of its paths. -/
theorem isPairSign_pairSign (hA : IsEndPath e α β A) :
    h.IsPairSign d d' α β A (h.pairSign d d' α β) := by
  obtain ⟨s, hs⟩ := h.exists_isPairSign (d := d) (d' := d') hα hβ hS hS' hA
  rwa [← h.eq_pairSign hα hβ hS hS' hA hs]

/-- **The sign of a composite is the product.** -/
theorem pairSign_comp (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ) :
    h.pairSign d d' α β * h.pairSign d d' β γ = h.pairSign d d' α γ := by
  obtain ⟨A, hA⟩ := exists_isEndPath (e := e) hα.1.1 hβ.1.1
  obtain ⟨B, hB⟩ := exists_isEndPath (e := e) hβ.1.1 hγ.1.1
  obtain ⟨b₁, σ, σ', hb₁, hσ, hσ', hst⟩ :=
    h.isPairSign_pairSign (d := d) (d' := d') hα hβ hS hS' hA
  obtain ⟨b₂, τ, τ', hb₂, hτ, hτ', htt⟩ :=
    h.isPairSign_pairSign (d := d) (d' := d') hβ hγ hS hS' hB
  obtain ⟨hA₁, hA₂⟩ := h.isSwitchable_both (d := d) (d' := d') hα hβ hS hS' hA
  obtain ⟨hB₁, hB₂⟩ := h.isSwitchable_both (d := d) (d' := d') hβ hγ hS hS' hB
  have ev₁ := (hS.spliced α β γ A B _ _ _ (isEndFraming_pointFraming d hα.1 hα.2)
    (isEndFraming_pointFraming d hβ.1 hβ.2) (isEndFraming_pointFraming d hγ.1 hγ.2) hA
    hB).eventually_isPathSign hb₁ hb₂ hσ hτ (hA₁.isUnit_of_isPathSign hb₁ hσ)
    (hB₁.isUnit_of_isPathSign hb₂ hτ)
  have hb₁' := h.isPathFraming_turn hA.1 hb₁
  have hb₂' := h.isPathFraming_turn hB.1 hb₂
  have hpre : ∀ T t, preglue (matForm (e.transition e') β)
      (fun t => matForm (e.transition e') (A t)) (fun t => matForm (e.transition e') (B t)) T t =
        matForm (e.transition e') (preglue β A B T t) := fun T t => by
    simp only [preglue, matForm_add, matForm_smul, matForm_sub]
  have hspl := hS'.spliced _ _ _ _ _ _ _ _ (h.isEndFraming_turn (d' := d') hα)
    (h.isEndFraming_turn (d' := d') hβ) (h.isEndFraming_turn (d' := d') hγ)
    (hA.rotate hα.1.1 hβ.1.1 e') (hB.rotate hβ.1.1 hγ.1.1 e')
  simp only [hpre] at hspl
  have ev₂ := hspl.eventually_isPathSign hb₁' hb₂' hσ' hτ' (hA₂.isUnit_of_isPathSign hb₁' hσ')
    (hB₂.isUnit_of_isPathSign hb₂' hτ')
  obtain ⟨T, ⟨hT₁, hT₂⟩, -, hT₄⟩ := (ev₁.and ev₂).exists
  rw [← h.push_gluedBorder] at hT₄
  refine h.eq_pairSign hα hγ hS hS'
    (isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2 T)
    ⟨_, _, _, hT₁, hT₂, hT₄, ?_⟩
  rw [Units.val_mul, ← hst, ← htt]
  ring

/-- **Gauge transformations keep the sign.** -/
theorem pairSign_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    h.pairSign d d' (gaugeTransform e g α) (gaugeTransform e g β) = h.pairSign d d' α β := by
  obtain ⟨A, hA⟩ := exists_isEndPath (e := e) hα.1.1 hβ.1.1
  obtain ⟨b, σ, σ', hb, hσ, hσ', hst⟩ :=
    h.isPairSign_pairSign (d := d) (d' := d') hα hβ hS hS' hA
  symm
  refine h.eq_pairSign ⟨gaugeTransform_mem_criticalSet P π hg hα.1,
      isIrreducible_gaugeTransform hα.2 hg⟩
    ⟨gaugeTransform_mem_criticalSet P π hg hβ.1, isIrreducible_gaugeTransform hβ.2 hg⟩ hS hS'
    (hA.gaugeTransform hα.1.1 hβ.1.1 hg)
    ⟨(gaugeBorderEquiv e hg).push b, σ, σ', hb.gaugeTransform hg hA.1, ?_, ?_, hst⟩
  · rw [pointFraming_gaugeTransform d hα.1 hα.2 hg, pointFraming_gaugeTransform d hβ.1 hβ.2 hg,
      ← push_gaugeBorderEquiv (e := e) hg, ← push_gaugeBorderEquiv (e := e) hg]
    exact hσ.gaugeTransform hg hA.1
  · have hk := h.turnBorderEquiv.transport_push (k := gaugeConj g) (k' := gaugeConj g)
      (l := gaugeConj g⁻¹) (l' := gaugeConj g⁻¹) ?_ ?_ b
    · have key := hσ'.gaugeTransform hg fun t => isConnection_matForm e e' (hA.1 t)
      simp only [gaugeTransform_matForm e e', push_gaugeBorderEquiv, hk] at key
      rw [← push_gaugeBorderEquiv (e := e) hg b] at key
      rw [← gaugeTransform_matForm e e', ← gaugeTransform_matForm e e',
        pointFraming_gaugeTransform d' ((h.mem_criticalSet_rotated_iff π α).2 hα.1)
          ((h.isIrreducible_matForm α).2 hα.2) hg,
        pointFraming_gaugeTransform d' ((h.mem_criticalSet_rotated_iff π β).2 hβ.1)
          ((h.isIrreducible_matForm β).2 hβ.2) hg]
      exact key
    all_goals
      intro u
      funext t
      refine Prod.ext rfl (funext fun a => funext fun x => ?_)
      simp [(h.turnBorderEquiv_apply _).1, (h.turnBorderEquiv_apply _).2, gaugeConj, turnPair,
        matForm, Finset.mul_sum, Finset.sum_mul]

omit hα hβ

/-- **The sign of a pair is a cocycle.** -/
theorem isSignCocycle_pairSign : IsSignCocycle P π (h.pairSign d d') where
  comp _α hα hαi _β hβ hβi _γ hγ hγi :=
    h.pairSign_comp ⟨hα, hαi⟩ ⟨hβ, hβi⟩ hS hS' ⟨hγ, hγi⟩
  gauge _α hα hαi _β hβ hβi _g hg := h.pairSign_gaugeTransform ⟨hα, hαi⟩ ⟨hβ, hβi⟩ hS hS' hg

end IsRotation

end FarTopology.InstantonClosed

end
