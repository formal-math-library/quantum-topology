/-
Borders of operators that are switched to other complex linear operators have signs.
-/
import Canon.Lemmas.ComplementaryLemmas.MonopoleFloer.Reference.Operators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SignedBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TermDegrees

/-!
# Signs of borders for other reference operators

Let operators `A` join the extended operators of the points of a path to other operators.  After a
small exponential weight the switched operators are realised over the cylinder by operators of order
zero, and so their borders have signs.

## Main definitions

* `ComplementaryLemmas.MonopoleReference.switched A γ a b`: the operators, which depend on two times.
* `ComplementaryLemmas.MonopoleReference.AreTerms hT A γ K N k B`: their terms.

## Main results

* `ComplementaryLemmas.MonopoleReference.AreTerms.eventually_exists_isSigned`: borders have signs.
* `ComplementaryLemmas.MonopoleReference.AreTerms.eventually_glues_iff`: borders are glued with the product
  of their signs.
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border TransportSign)
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace ComplementaryLemmas.MonopoleReference

section Paths

variable {Y : Type*} (A : ℝ → BlownUp Y → Extended Y → Extended Y) (γ : EReal → BlownUp Y)

/-- The operator that runs along `γ` from the time `b` on and is switched from the time `a` on. -/
def switched (a b : EReal) : ExtendedPath Y → ExtendedPath Y :=
  operatorAlong A (fun t => γ (t + b)) fun t => switchTime (t + a)

variable {A γ}

theorem switched_top_zero :
    switched A γ ⊤ 0 = operatorAlong A (fun t : ℝ => γ t) fun _ => 0 := by
  simp only [switched, add_zero, EReal.coe_add_top]
  rfl

theorem switched_bot_zero :
    switched A γ ⊥ 0 = operatorAlong A (fun t : ℝ => γ t) fun _ => 1 := by
  simp only [switched, add_zero, EReal.add_bot]
  rfl

theorem switched_zero_bot : switched A γ 0 ⊥ = operatorAt A (γ ⊥) := by
  simp only [switched, add_zero, EReal.add_bot]
  rfl

theorem switched_zero_top : switched A γ 0 ⊤ = operatorAt A (γ ⊤) := by
  simp only [switched, add_zero, EReal.coe_add_top]
  rfl

theorem switched_coe (a b : ℝ) : switched A γ a b =
    operatorAlong A (fun t => γ (t + b : ℝ)) fun t => Real.smoothTransition (-(t + a)) := by
  simp only [switched, ← EReal.coe_add]
  rfl

/-- What holds for small numbers holds for all smaller ones. -/
private theorem eventually_forall_le {p : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ δ' > 0, δ' ≤ δ → p δ' := by
  obtain ⟨u, hu, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hu] with δ hδ δ' h2 h3 using h1 ⟨h2, h3.trans_lt hδ.2⟩

/-- **Operators along moved paths.** -/
theorem operatorAlong_shift (γ : ℝ → BlownUp Y) (s : ℝ → ℝ) (c : ℝ) (v : ExtendedPath Y) :
    operatorAlong A γ s (shift c v) =
      shift c (operatorAlong A (fun t => γ (t + c)) (fun t => s (t + c)) v) := by
  have h (t : ℝ) : extendedTimeDeriv (shift c v) t = extendedTimeDeriv v (t - c) := by
    refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun i => ?_)
      (funext fun y => ?_))
    · exact deriv_comp_sub_const (f := fun s => (v s).1 y) c t
    · exact deriv_comp_sub_const (f := fun s => (v s).2.1 y i) c t
    · exact deriv_comp_sub_const (f := fun s => (v s).2.2 y) c t
  refine funext fun t => ?_
  simp only [operatorAlong, shift, sub_add_cancel]
  exact congrArg (· + _) (h t)

end Paths

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {A : ℝ → BlownUp D.Slice → Extended D.Slice → Extended D.Slice} {γ : EReal → BlownUp D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, D.TripleTerm)}

/-- The operators `A` of the points `γ a` are `K a - T` for the parameter zero and `N a - T` for the
parameter one, with the free operator `T`.  The terms that switch between the two have the bounded
extensions `B`, and the adjoints extend `k`. -/
structure AreTerms (hT : SolvableOperator (freeOperator hn))
    (A : ℝ → BlownUp D.Slice → Extended D.Slice → Extended D.Slice) (γ : EReal → BlownUp D.Slice)
    (K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair))
    (k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair))
    (B : C(EReal × EReal, D.TripleTerm)) : Prop where
  apply_eq (s : ℝ) (a : EReal) (v : FrameFields D.isLocalFrameOn SpinorPair) :
    extendedSection (A s (γ a) (extendedSection.symm ⇑v)) =
      ⇑((K a + s • (N a - K a)) v - freeOperator hn v)
  isSquareTerm : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B
  adjoint_apply (a b : EReal) (v : FrameFields D.isLocalFrameOn SpinorPair) :
    ContinuousLinearMap.adjoint (B (a, b)) v = k a b v

namespace AreTerms

variable (h : AreTerms hT A γ K N k B)

include h

/-- **The equation of a switched operator** on smooth paths in the sections. -/
theorem switched_eq_iff_smooth (a b : EReal) :
    (IsLinearMap ℝ fun v : smoothExtendedPaths D.Slice => switched A γ a b v) ∧
    ∀ v w : smoothExtendedPaths D.Slice, switched A γ a b v = w ↔ SolvesPath (freeOperator hn)
      (fun t => K (t + b) + switchTime (t + a) • (N (t + b) - K (t + b)))
        (smoothSections D.isLocalFrameOn w) (smoothSections D.isLocalFrameOn v) :=
  ⟨isLinearMap_operatorAlong D.contMDiff_field D.field_ne_zero fun _ => h.apply_eq _ _,
    operatorAlong_eq_iff D.contMDiff_field D.field_ne_zero fun _ => h.apply_eq _ _⟩

/-- The equation on slow paths. -/
theorem switched_eq_iff {δ : ℝ} (a b : EReal) :
    (IsLinearMap ℝ fun v : slowPaths D.Slice δ => switched A γ a b v) ∧
    ∀ v w : slowPaths D.Slice δ, switched A γ a b v = w ↔ SolvesPath (freeOperator hn)
      (fun t => K (t + b) + switchTime (t + a) • (N (t + b) - K (t + b)))
        (slowSections D.isLocalFrameOn δ w) (slowSections D.isLocalFrameOn δ v) := by
  obtain ⟨h1, h2⟩ := h.switched_eq_iff_smooth a b
  let i := Submodule.inclusion (slowPaths_le_smooth (Y := D.Slice) δ)
  exact ⟨⟨fun v w => h1.map_add (i v) (i w), fun c v => h1.map_smul c (i v)⟩,
    fun v w => h2 (i v) (i w)⟩

/-- **Switched operators** are realised over the cylinder by Fredholm operators after each small
exponential weight. -/
theorem eventually_realises : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (a b : EReal),
    (D.cylinderOperator B δ a b).IsFredholm ∧ (D.slowSpaces hδ (hasRates_mul δ)).Realises
      (switched A γ a b) (D.cylinderOperator B δ a b) := by
  filter_upwards [SliceDatum.eventually_realises h.isSquareTerm h.adjoint_apply] with δ h2 hδ a b
  rw [cylinderOperator_eq]
  obtain ⟨h3, h4⟩ := h2 hδ a b
  have h5 := h.switched_eq_iff (δ := δ) a b
  exact ⟨h3, h4 _ h5.1 h5.2⟩

/-- **Solutions of switched operators gain decay** up to each small rate. -/
theorem eventually_gains : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a b : EReal,
    Gains (slowPaths D.Slice 0) (slowPaths D.Slice δ) (switched A γ a b) := by
  filter_upwards [SliceDatum.eventually_gains h.isSquareTerm h.adjoint_apply] with δ h2 a b
  exact h2 a b _ fun v w => ((h.switched_eq_iff (δ := 0) a b).2 v w).1

/-- **Framings for a small rate** are framings on all slow paths. -/
theorem eventually_isFraming_zero : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (a b : EReal)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)},
    f.IsFraming (switched A γ a b) (slowPaths D.Slice δ) (slowPaths D.Slice δ)
      (evalForms D.Slice) →
    f.IsFraming (switched A γ a b) (slowPaths D.Slice 0) (slowPaths D.Slice 0)
      (evalForms D.Slice) := by
  filter_upwards [self_mem_nhdsWithin, eventually_forall_le
    (h.eventually_realises.and h.eventually_gains)] with δ hδ h2 a b f hf
  have h3 {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) : f.IsFraming (switched A γ a b)
      (slowPaths D.Slice δ') (slowPaths D.Slice δ') (evalForms D.Slice) := by
    obtain ⟨h4, h5⟩ := (h2 δ' hδ' hle).1 hδ' a b
    exact h5.isFraming_of_le h4 (fun v hv => (h2 δ hδ le_rfl).2 a b v (slowPaths_le hδ'.le hv))
      (slowPaths_le hle) (denseRange_value hδ' _ hδ _)
        (fun l hl => ⟨fun v w => (isLinearMap_of_mem_evalForms hl).map_add v w,
          fun c v => (isLinearMap_of_mem_evalForms hl).map_smul c v⟩) hf
  refine ⟨fun j => slowPaths_le hδ.le (hf.1 j), hf.2.1, fun u _ v _ => funext fun i =>
    (isLinearMap_of_mem_evalForms (hf.2.1 i)).map_add u v, fun c u _ => funext fun i =>
      (isLinearMap_of_mem_evalForms (hf.2.1 i)).map_smul c u, fun g hg y => ?_⟩
  obtain ⟨δ', h4, h5⟩ := ((eventually_mem_slowPaths hg).and (Ioc_mem_nhdsGT hδ)).exists
  obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := (h3 h5.1 h5.2).2.2.2.2 g h4 y
  refine ⟨x, ⟨slowPaths_le h5.1.le hx, hx'⟩, fun z hz => hu z ⟨?_, hz.2⟩⟩
  refine (h2 δ' h5.1 h5.2).2 a b _ hz.1 ?_
  rw [eq_sub_of_add_eq (congrArg Prod.fst hz.2 : _ + ∑ j, z.2 j • f.ψ j = g)]
  exact sub_mem h4 (sum_mem fun j _ => Submodule.smul_mem _ _ ((h3 h5.1 h5.2).1 j))

/-- **Framings exist.** -/
theorem exists_isFraming (a b : EReal) : ∃ f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice),
    f.IsFraming (switched A γ a b) (slowPaths D.Slice 0) (slowPaths D.Slice 0)
      (evalForms D.Slice) := by
  obtain ⟨δ, ⟨h2, h3⟩, hδ⟩ := ((h.eventually_realises.and
    h.eventually_isFraming_zero).and self_mem_nhdsWithin).exists
  obtain ⟨h4, h5⟩ := h2 hδ a b
  have hQ (l) (hl : l ∈ evalForms D.Slice) : IsLinearMap ℝ fun v : slowPaths D.Slice δ => l v :=
    ⟨fun v w => (isLinearMap_of_mem_evalForms hl).map_add v w,
      fun c v => (isLinearMap_of_mem_evalForms hl).map_smul c v⟩
  obtain ⟨f, hf⟩ := h5.exists_isFraming h4 hQ fun v _ hv => eq_zero_of_evalForms hv
  exact ⟨f, h3 _ _ hf⟩

/-- **Borders have signs** after each small exponential weight. -/
theorem eventually_exists_isSigned (a b : EReal)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (switched A γ a b) (slowPaths D.Slice 0) (slowPaths D.Slice 0)
      (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ,
      ∃ s, IsSigned hδ (D.cylinderOperator B δ a b) σ f s := by
  filter_upwards [h.eventually_realises, h.eventually_gains,
    eventually_all.2 fun j => eventually_mem_slowPaths (hf.1 j)] with δ h2 h3 h4 hδ σ
  obtain ⟨h5, h6⟩ := h2 hδ a b
  obtain ⟨s, hs⟩ := h6.exists_hasSign h5 ((h3 a b).isFraming (slowPaths_le hδ.le) hf h4) σ
  exact ⟨s, hf.2.1, hs⟩

omit h in
/-- Transport after a change of time. -/
private theorem transportSign_movedSwitch_iff {δ T : ℝ}
    {b c f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ} :
    TransportSign (movedSwitch A (fun t : ℝ => γ t) T) (slowPaths D.Slice δ) (slowPaths D.Slice δ)
        (evalForms D.Slice)
        ((b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
        ((c.transport (shift (-T)) (shift T)).append (g.transport (shift T) (shift (-T)))) s ↔
      TransportSign (fun x => switched A γ ((2 * T * (1 - x) : ℝ) : EReal)
          ((2 * T * x : ℝ) : EReal)) (slowPaths D.Slice δ) (slowPaths D.Slice δ)
        (evalForms D.Slice)
        ((b.transport (shift 0) (shift (-0))).append
          (f.transport (shift (-(2 * T))) (shift (2 * T))))
        ((c.transport (shift (-(2 * T))) (shift (2 * T))).append
          (g.transport (shift 0) (shift (-0)))) s := by
  refine isTimeShift_shift.transportSign_iff (fun c v hv => ?_)
    (fun _ hl c => comp_shift_mem_evalForms hl c) fun x v => ?_
  · obtain ⟨w, hw, -⟩ :=
      (arePaths_slowSections (he := D.isLocalFrameOn)).exists_move c (⟨v, hv⟩ : slowPaths _ δ)
    exact hw ▸ w.2
  · rw [switched_coe, operatorAlong_shift]
    simp only [movedSwitch]
    congr 4 <;> exact funext fun t => by ring_nf

/-- **The sign with which borders are glued** is the product of their signs. -/
theorem eventually_glues_iff
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*} {β : 𝓛 → D.ZeroTerm}
      {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)},
      D.AreSigns β σ → ∀ {x x' y y' : 𝓛}, β x = D.sliceTerms B δ (⊤, ⊥) →
      β x' = D.sliceTerms B δ (⊥, ⊥) → β y = D.sliceTerms B δ (⊤, ⊤) →
      β y' = D.sliceTerms B δ (⊥, ⊤) →
      ∀ {b c f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {sb sc sf sg : ℤ},
        IsSigned hδ (D.cylinderOperator B δ ⊤ 0) (σ y x) b sb →
        IsSigned hδ (D.cylinderOperator B δ ⊥ 0) (σ y' x') c sc →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊥) (σ x x') f sf →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊤) (σ y y') g sg →
        Even c.m → Even c.n → ∀ s, Glues A (fun t : ℝ => γ t) b c f g s ↔
            s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg)) := by
  have h0 (δ : ℝ) (a b : EReal) := h.switched_eq_iff (δ := δ) a b
  filter_upwards [eventually_isSwitched h.isSquareTerm h.adjoint_apply,
    eventually_transportSign_zero h.isSquareTerm h.adjoint_apply hgap (fun a b => (h0 0 a b).1)
      fun a b => (h0 0 a b).2]
    with δ h1 h2 hδ 𝓛 β σ hσ x x' y y' hx hx' hy hy' b c f g sb sc sf sg hb hc hf hg hcm hcn s
  have hfar (w : slowPaths D.Slice δ) : Tendsto (fun t => Real.exp (δ * t) *
      D.largestSize (pathsCongr D.sectionEquiv (slowSections D.isLocalFrameOn δ) w t))
        (Bornology.cobounded ℝ) (𝓝 0) :=
    (tendsto_exp_mul_largestValue hδ w).congr fun t => congrArg
      (Real.exp (δ * t) * largestValue D.isLocalFrameOn SpinorPair ·)
        (D.sectionEquiv.symm_apply_apply _).symm
  have h3 := hσ.eventually_transportSign_iff (τ := shift)
    (Q₀ := evalForms D.Slice) (b := b) (c := c) (f := f) (g := g) (sb := sb) (sc := sc) (sf := sf)
    (sg := sg) (h1 hδ _ (fun a b => (h0 δ a b).1) fun a b => (h0 δ a b).2) rfl
    (arePaths_slowSections.congr D.sectionEquiv)
    (areLocalForms_evalForms.congr D.sectionEquiv) (fun l hl c => comp_shift_mem_evalForms hl c)
    (fun v _ hv => eq_zero_of_evalForms hv) hfar hx hx' hy hy'
  obtain ⟨h4, h5⟩ := h3 hb.hasSign hc.hasSign hf.hasSign hg.hasSign
    hb.mem_evalForms hc.mem_evalForms hf.mem_evalForms hg.mem_evalForms
  rw [pow_add, pow_add, (hcm.mul_right _).neg_one_pow, ((hcm.add hcn).mul_right _).neg_one_pow,
    mul_one, mul_one] at h5
  have h6 : ∀ᶠ T : ℝ in atTop, TransportSign (movedSwitch A (fun t : ℝ => γ t) T)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)
        ((b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
        ((c.transport (shift (-T)) (shift T)).append (g.transport (shift T) (shift (-T))))
          ((-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg))) := by
    filter_upwards [h5] with T hT
    have h6 := (hT _).2 rfl
    obtain ⟨h7, h8⟩ := h6.isFraming (mul_ne_zero (by simp) h4)
    exact transportSign_movedSwitch_iff.2 (h2 (p := fun x => 2 * T * (1 - x))
      (q := fun x => 2 * T * x) (by fun_prop) (by fun_prop) h7 h8 h6)
  constructor
  · rintro ⟨T₀, hT₀⟩
    obtain ⟨T, hT, hT'⟩ := (h6.and (eventually_ge_atTop T₀)).exists
    exact (hT₀ T hT').eq_sign hT
  · rintro rfl
    exact eventually_atTop.1 h6

end AreTerms

end ComplementaryLemmas.MonopoleReference
