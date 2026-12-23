/-
The maps of two pieces glued on a neck, and their linearised equation on the fields of a section.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeData
import Canon.InstantonFloer.Closed.Proofs.Gluing.PieceMaps
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalKernel

/-!
# Glued maps of pieces

The maps of a piece are constant where its data rest, and data which are translates of two pieces on
either side of the middle have as maps the glued maps of the pieces.  The fields of a section in
the kernel of the linearised operator with the bracket of a function solve the linearised equation
of the maps at the fields of the form and the function.

* `FarTopology.InstantonClosed.IsPieceMaps.eq_of_rest`: the maps at rest.
* `FarTopology.InstantonClosed.IsPieceMaps.glue`: the glued maps.
* `FarTopology.InstantonClosed.IsPieceMaps.exists_isWeakPath_of_kernel`: the equation of a kernel.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- Maps continuous in the time and equal on an open set of times are equal on its closure. -/
theorem eq_of_eqOn_times {Y Z : Type*} [TopologicalSpace Z] [T2Space Z] {Φ : ℝ → Y → Z} {I : Set ℝ}
    {a t : ℝ} (hc : ∀ y, Continuous fun s => Φ s y) (ha : ∀ s ∈ I, Φ s = Φ a) (ht : t ∈ closure I) :
    Φ t = Φ a :=
  funext fun y => closure_minimal (s := I) (t := {s | Φ s y = Φ a y})
    (fun s hs => congrFun (ha s hs) y) (isClosed_eq (hc y) continuous_const) ht

/-- Glued paths which agree where they meet are continuous. -/
theorem continuous_gluedField_path {W : Type*} [TopologicalSpace W] {f g : ℝ → W} {w : W} {T : ℝ}
    (hf : ∀ s, 1 ≤ s → f s = w) (hg : ∀ s, s ≤ -1 → g s = w) (hfc : Continuous f)
    (hgc : Continuous g) (hT : 1 ≤ T) : Continuous (gluedField f g T) := by
  have h := (continuous_uncurry_gluedField (T := T) (F := fun s (_ : Unit) => f s)
    (F' := fun s (_ : Unit) => g s) (F₀ := fun _ => w) (fun s hs => funext fun _ => hf s hs)
    (fun s hs => funext fun _ => hg s hs) (hfc.comp continuous_fst) (hgc.comp continuous_fst)
    hT).comp (continuous_id.prodMk (continuous_const (y := ())))
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, Function.uncurry, id, gluedField]
  split <;> rfl

/-- Glued families which agree where they meet have continuous derivatives when both have. -/
theorem continuous_fderiv_gluedField {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : ℝ → Y → Y} {f₀ : Y → Y} {T : ℝ} (hf : ∀ s, 1 ≤ s → f s = f₀)
    (hg : ∀ s, s ≤ -1 → g s = f₀) (hfc : Continuous (Function.uncurry fun s => fderiv ℝ (f s)))
    (hgc : Continuous (Function.uncurry fun s => fderiv ℝ (g s))) (hT : 1 ≤ T) :
    Continuous (Function.uncurry fun t => fderiv ℝ (gluedField f g T t)) := by
  have h : (fun t => fderiv ℝ (gluedField f g T t)) =
      gluedField (fun s => fderiv ℝ (f s)) (fun s => fderiv ℝ (g s)) T := funext fun t => by
    unfold gluedField
    split <;> rfl
  rw [h]
  exact continuous_uncurry_gluedField (fun s hs => by rw [hf s hs]) (fun s hs => by rw [hg s hs])
    hfc hgc hT

/-- Glued families are Lipschitz on balls as the families are. -/
theorem exists_lipschitz_gluedField {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : ℝ → Y → Y} {l m l' m' : ℝ → Y →L[ℝ] Y →L[ℝ] Y} {r : ℝ}
    (h : ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖f t x - f t y‖ ≤ k * ‖x - y‖ ∧
      ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ k * ‖x - y‖ ∧
        ‖(l t + m t) x - (l t + m t) y‖ ≤ k * ‖x - y‖)
    (h' : ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g t x - g t y‖ ≤ k * ‖x - y‖ ∧
      ‖fderiv ℝ (g t) x - fderiv ℝ (g t) y‖ ≤ k * ‖x - y‖ ∧
        ‖(l' t + m' t) x - (l' t + m' t) y‖ ≤ k * ‖x - y‖) (T : ℝ) :
    ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖gluedField f g T t x - gluedField f g T t y‖ ≤ k * ‖x - y‖ ∧
      ‖fderiv ℝ (gluedField f g T t) x - fderiv ℝ (gluedField f g T t) y‖ ≤ k * ‖x - y‖ ∧
        ‖(gluedField l l' T t + gluedField m m' T t) x -
          (gluedField l l' T t + gluedField m m' T t) y‖ ≤ k * ‖x - y‖ := by
  obtain ⟨k, hk, hk'⟩ := h
  obtain ⟨k₂, hk₂, hk₂'⟩ := h'
  refine ⟨k + k₂, add_nonneg hk hk₂, fun t x y hx hy => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := k) hk₂) (norm_nonneg (x - y))
  have h2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (a := k₂) hk) (norm_nonneg (x - y))
  by_cases ht : t ≤ 0 <;> simp only [gluedField, if_pos, if_neg, ht, not_false_eq_true]
  · obtain ⟨a, b, c⟩ := hk' (t + T) x y hx hy
    exact ⟨a.trans h1, b.trans h1, c.trans h1⟩
  · obtain ⟨a, b, c⟩ := hk₂' (t - T) x y hx hy
    exact ⟨a.trans h2, b.trans h2, c.trans h2⟩

/-- Two completions of a derivative by bilinear maps, summed. -/
theorem add_eq_of_completions {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D D' : Y →L[ℝ] Y} {l z : Y →L[ℝ] Y →L[ℝ] Y} {x p k c b : Y} (hz : D k + z x k = D' k + b)
    (hl : l x k = l p k) (hp : D' k + l p k = c) : D k + (l + z) x k = c + b := by
  simp only [add_apply, hl]
  rw [← hp, add_right_comm, ← hz]
  abel

/-- A path paired with a fixed vector moves by its velocity. -/
theorem hasDerivAt_inner_left {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {v : ℝ → Y} {v' c : Y} {t r : ℝ} (hv : HasDerivAt v v' t) (hr : ⟪v', c⟫ = r) :
    HasDerivAt (fun s => ⟪v s, c⟫) r t :=
  (hv.inner ℝ (hasDerivAt_const t c)).congr_deriv (by rw [inner_zero_right, zero_add, hr])

/-- Less the commutator of two smooth maps to an algebra is smooth. -/
theorem contMDiff_neg_commutator {E H X A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [NormedRing A] [NormedAlgebra ℝ A] {g g' : X → A} (hg : ContMDiff I 𝓘(ℝ, A) ∞ g)
    (hg' : ContMDiff I 𝓘(ℝ, A) ∞ g') :
    ContMDiff I 𝓘(ℝ, A) ∞ fun x => -(g x * g' x - g' x * g x) :=
  (((contDiff_fst.mul contDiff_snd).sub (contDiff_snd.mul contDiff_fst)).neg).comp_contMDiff
    (hg.prodMk_space hg')

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable {F F₁ F₂ : ℝ → OrientedFrame o} {G G₁ G₂ : ℝ → Form M → Form M}
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {hG : ∀ t b, IsConnection b → IsConnection (G t b)}
  {hF₁ : ∀ a b, IsSmoothFamily fun t x => e.transition (F₁ t) x a b}
  {hG₁ : ∀ t b, IsConnection b → IsConnection (G₁ t b)}
  {hF₂ : ∀ a b, IsSmoothFamily fun t x => e.transition (F₂ t) x a b}
  {hG₂ : ∀ t b, IsConnection b → IsConnection (G₂ t b)} {n : ℕ}
  {Φ Φ₁ Φ₂ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
  {Λ Z Λ₁ Z₁ Λ₂ Z₂ : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The brackets of the function of one field with another field, as a field. -/
theorem exists_bracketPair {f : OrientedFrame o} (W k : PairFields f) :
    ∃ q : PairFields f, toPair q = (fun x => -⁅(toPair W).1 x, (toPair k).1 x⁆,
      fun a x => -⁅(toPair W).1 x, (toPair k).2 a x⁆) := by
  have hbr := (isSmoothPair_toPair W).1
  obtain ⟨hk₁, -, hk₂⟩ := isSmoothPair_toPair k
  have hm : ∀ {g g' : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g' → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => -⁅g x, g' x⁆ :=
    fun hg hg' => contMDiff_neg_commutator hg hg'
  have hp : IsSmoothPair (M := M) (fun x => -⁅(toPair W).1 x, (toPair k).1 x⁆,
      fun a x => -⁅(toPair W).1 x, (toPair k).2 a x⁆) :=
    ⟨hm hbr hk₁, fun x => by simp [Ring.lie_def]; ring,
      fun a => ⟨hm hbr (hk₂ a).1, fun x => by simp [Ring.lie_def]; ring⟩⟩
  exact ⟨ofPair f _ hp, toPair_ofPair _ hp⟩

namespace IsPieceMaps

/-- Translated data have translated maps. -/
theorem congr_add (h : IsPieceMaps F G hF hG n Φ Λ Z)
    (h₁ : IsPieceMaps F₁ G₁ hF₁ hG₁ n Φ₁ Λ₁ Z₁) {t c : ℝ}
    (hf : ∀ᶠ s in 𝓝 t, F s = F₁ (s + c)) (hg : G t = G₁ (t + c)) :
    Φ t = Φ₁ (t + c) ∧ Λ t = Λ₁ (t + c) ∧ Z t = Z₁ (t + c) :=
  h.congr h₁ (driftTerm_comp_add hf) hf.self_of_nhds hg

/-- **The maps at rest**: on a closed interval of times with one frame and one gradient inside,
the maps are one. -/
theorem eq_of_rest (h : IsPieceMaps F G hF hG n Φ Λ Z) {I : Set ℝ} (hI : IsOpen I) {a : ℝ}
    (ha : a ∈ closure I) (hf : ∀ s ∈ I, ∀ t ∈ I, F s = F t)
    (hg : ∀ s ∈ I, ∀ t ∈ I, G s = G t) {t : ℝ} (ht : t ∈ closure I) :
    Φ t = Φ a ∧ Λ t = Λ a ∧ Z t = Z a := by
  obtain ⟨b, hb⟩ : I.Nonempty := closure_nonempty_iff.1 ⟨a, ha⟩
  have key : ∀ s ∈ I, Φ s = Φ b ∧ Λ s = Λ b ∧ Z s = Z b := fun s hs => by
    have h1 := h.congr_add h (t := s) (c := b - s)
      (Filter.eventually_of_mem ((hI.inter (hI.preimage (continuous_add_const (b - s)))).mem_nhds
        ⟨hs, by simpa using hb⟩) fun r hr => hf r hr.1 _ hr.2)
      (hg s hs _ (by simpa using hb))
    simpa using h1
  have hΛc : ∀ y, Continuous fun s => Λ s y := fun y => h.continuous_brackets.clm_apply
    continuous_const
  have hZc : ∀ y, Continuous fun s => Z s y := fun y => h.continuous_functions.clm_apply
    continuous_const
  have hcl : ∀ s ∈ closure I, Φ s = Φ b ∧ Λ s = Λ b ∧ Z s = Z b := fun s hs =>
    ⟨eq_of_eqOn_times (fun y => h.continuous.comp (continuous_id.prodMk continuous_const))
      (fun r hr => (key r hr).1) hs,
    ContinuousLinearMap.coeFn_injective (eq_of_eqOn_times (Φ := fun r y => Λ r y) hΛc
      (fun r hr => funext fun y => by rw [(key r hr).2.1]) hs),
    ContinuousLinearMap.coeFn_injective (eq_of_eqOn_times (Φ := fun r y => Z r y) hZc
      (fun r hr => funext fun y => by rw [(key r hr).2.2]) hs)⟩
  obtain ⟨h1, h2, h3⟩ := hcl t ht
  obtain ⟨a1, a2, a3⟩ := hcl a ha
  exact ⟨h1.trans a1.symm, h2.trans a2.symm, h3.trans a3.symm⟩

/-- The maps at a time with translated data have the values of maps of a piece. -/
theorem values_add (h₁ : IsPieceMaps F₁ G₁ hF₁ hG₁ n Φ₁ Λ₁ Z₁) {t c : ℝ}
    (hf : ∀ᶠ s in 𝓝 t, F s = F₁ (s + c)) (hg : G t = G₁ (t + c))
    {φ : Completion (PairFields e) → Completion (PairFields e)}
    {l z : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hφ : φ = Φ₁ (t + c)) (hl : l = Λ₁ (t + c)) (hz : z = Z₁ (t + c)) :
    (∀ u, φ ((trivialScale e).embed n u) =
      (trivialScale e).embed n (movingTerm e F hF hG t u)) ∧
    (∀ u v, l ((trivialScale e).embed n u) ((trivialScale e).embed n v) = (trivialScale e).embed n
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap u v - formPart (bracketMap u v)))) ∧
    (∀ u v, z ((trivialScale e).embed n u) ((trivialScale e).embed n v) = (trivialScale e).embed n
      (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
        (bracketMap (mulField (fun _ => functionSlot) contMDiff_const u)
          (mulField (fun _ => functionSlot) contMDiff_const v)))) ∧
    ∀ (A : Form M) (hA : IsConnection A) (w : PairFields (F t)), ∃ X : PairFields e,
      fderiv ℝ φ ((trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA)))
            ((trivialScale e).embed n (frameFields e (F t) w)) +
          l ((trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA)))
            ((trivialScale e).embed n (frameFields e (F t) w)) =
        (trivialScale e).embed n X ∧
      toPair (frameHessian e (F t) (frameFields e (F t) w) + X) =
        ((fun x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).1 x +
            rootDensity e (F t) x • (pathOperatorAt e F G t A (toPair w)).1 x),
          fun a x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).2 a x +
            rootDensity e (F t) x • (pathOperatorAt e F G t A (toPair w)).2 a x) := by
  subst hφ hl hz
  have hinv : inverseRoot e F t = inverseRoot e F₁ (t + c) := funext fun x => by
    simp only [inverseRoot, hf.self_of_nhds]
  refine ⟨fun u => by rw [h₁.value, ← movingTerm_comp_add hf hF hF₁ hG hG₁ hg],
    fun u v => ?_, fun u v => ?_, fun A hA w => ?_⟩
  · rw [h₁.brackets]
    simp only [hinv]
  · rw [h₁.functions]
    simp only [hinv]
  have hd : ∀ x, deriv (fun s => rootDensity e (F s) x) t =
      deriv (fun s => rootDensity e (F₁ s) x) (t + c) := fun x => by
    rw [← deriv_comp_add_const (fun s => rootDensity e (F₁ s) x) c t]
    exact EventuallyEq.deriv_eq (hf.mono fun s hs => by simp [hs])
  simp only [pathOperatorAt_comp_add hf hg, hd]
  have key : ∀ (f : OrientedFrame o), f = F₁ (t + c) → ∀ w : PairFields f, ∃ X : PairFields e,
      fderiv ℝ (Φ₁ (t + c)) ((trivialScale e).embed n (frameFields e f (formField f A hA)))
            ((trivialScale e).embed n (frameFields e f w)) +
          Λ₁ (t + c) ((trivialScale e).embed n (frameFields e f (formField f A hA)))
            ((trivialScale e).embed n (frameFields e f w)) =
        (trivialScale e).embed n X ∧
      toPair (frameHessian e f (frameFields e f w) + X) =
        ((fun x => deriv (fun s => rootDensity e (F₁ s) x) (t + c) • (toPair w).1 x +
            rootDensity e f x • (pathOperatorAt e F₁ G₁ (t + c) A (toPair w)).1 x),
          fun a x => deriv (fun s => rootDensity e (F₁ s) x) (t + c) • (toPair w).2 a x +
            rootDensity e f x • (pathOperatorAt e F₁ G₁ (t + c) A (toPair w)).2 a x) := by
    rintro f rfl w
    exact h₁.linearised (t + c) A hA w
  exact key _ hf.self_of_nhds w

/-- **The glued maps of pieces.**  Data which are translates of two pieces on either side of the
middle, the first at rest after `1` and the second before `-1` with one map there, have as maps the
glued maps. -/
theorem glue (h₁ : IsPieceMaps F₁ G₁ hF₁ hG₁ n Φ₁ Λ₁ Z₁)
    (h₂ : IsPieceMaps F₂ G₂ hF₂ hG₂ n Φ₂ Λ₂ Z₂)
    (hr : ∀ s, 1 ≤ s → Φ₁ s = Φ₁ 1 ∧ Λ₁ s = Λ₁ 1 ∧ Z₁ s = Z₁ 1)
    (hl : ∀ s, s ≤ -1 → Φ₂ s = Φ₁ 1 ∧ Λ₂ s = Λ₁ 1 ∧ Z₂ s = Z₁ 1) {T : ℝ} (hT : 1 ≤ T)
    (hf₁ : ∀ t, t ≤ 0 → ∀ᶠ s in 𝓝 t, F s = F₁ (s + T))
    (hf₂ : ∀ t, 0 ≤ t → ∀ᶠ s in 𝓝 t, F s = F₂ (s + -T))
    (hg₁ : ∀ t, t ≤ 0 → G t = G₁ (t + T)) (hg₂ : ∀ t, 0 < t → G t = G₂ (t + -T)) :
    IsPieceMaps F G hF hG n (gluedField Φ₁ Φ₂ T) (gluedField Λ₁ Λ₂ T) (gluedField Z₁ Z₂ T) := by
  have hpt := fun t => if ht : t ≤ 0 then
      h₁.values_add (hF := hF) (hG := hG) (hf₁ t ht) (hg₁ t ht)
        (φ := gluedField Φ₁ Φ₂ T t) (l := gluedField Λ₁ Λ₂ T t) (z := gluedField Z₁ Z₂ T t)
        (if_pos ht) (if_pos ht) (if_pos ht)
    else
      h₂.values_add (hF := hF) (hG := hG) (hf₂ t (not_le.1 ht).le) (hg₂ t (not_le.1 ht))
        (by simp [gluedField, ht, sub_eq_add_neg]) (by simp [gluedField, ht, sub_eq_add_neg])
        (by simp [gluedField, ht, sub_eq_add_neg])
  refine ⟨fun t => ?_, ?_, ?_,
    continuous_gluedField_path (fun s hs => (hr s hs).2.1) (fun s hs => (hl s hs).2.1)
      h₁.continuous_brackets h₂.continuous_brackets hT,
    continuous_gluedField_path (fun s hs => (hr s hs).2.2) (fun s hs => (hl s hs).2.2)
      h₁.continuous_functions h₂.continuous_functions hT,
    fun r => exists_lipschitz_gluedField (h₁.lipschitz r) (h₂.lipschitz r) T,
    fun t => (hpt t).1, fun t => (hpt t).2.1, fun t => (hpt t).2.2.1, fun t => (hpt t).2.2.2⟩
  · unfold gluedField
    split
    exacts [h₁.differentiable _, h₂.differentiable _]
  · exact continuous_uncurry_gluedField (fun s hs => (hr s hs).1) (fun s hs => (hl s hs).1)
      h₁.continuous h₂.continuous hT
  · exact continuous_fderiv_gluedField (fun s hs => (hr s hs).1) (fun s hs => (hl s hs).1)
      h₁.continuous_fderiv h₂.continuous_fderiv hT

/-- The brackets of the gauge fixing at a field are those at its form part. -/
theorem brackets_formPart (h : IsPieceMaps F G hF hG n Φ Λ Z) (t : ℝ) (u v : PairFields e) :
    Λ t ((trivialScale e).embed n u) ((trivialScale e).embed n v) =
      Λ t ((trivialScale e).embed n (formPart u)) ((trivialScale e).embed n v) := by
  rw [h.brackets, h.brackets, bracketMap_sub_formPart u v]

/-- The linearised equation at the fields of a pair. -/
theorem exists_linearised_pair (h : IsPieceMaps F G hF hG n Φ Λ Z) {t : ℝ} (W k : PairFields (F t))
    {B : Form M} (hB : IsConnection B) {γ : M → ℍ[ℝ]} (hW : toPair W = (γ, B)) :
    ∃ Y : PairFields e,
      fderiv ℝ (Φ t) ((trivialScale e).embed n (frameFields e (F t) W))
            ((trivialScale e).embed n (frameFields e (F t) k)) +
          (Λ t + Z t) ((trivialScale e).embed n (frameFields e (F t) W))
            ((trivialScale e).embed n (frameFields e (F t) k)) =
        (trivialScale e).embed n Y ∧
      toPair (frameHessian e (F t) (frameFields e (F t) k) + Y) =
        ((fun x => deriv (fun s => rootDensity e (F s) x) t • (toPair k).1 x +
            rootDensity e (F t) x •
              ((pathOperatorAt e F G t B (toPair k)).1 x - ⁅γ x, (toPair k).1 x⁆)),
          fun a x => deriv (fun s => rootDensity e (F s) x) t • (toPair k).2 a x +
            rootDensity e (F t) x •
              ((pathOperatorAt e F G t B (toPair k)).2 a x - ⁅γ x, (toPair k).2 a x⁆)) := by
  obtain ⟨qb, hqb⟩ := exists_bracketPair W k
  obtain ⟨X, hX, hXp⟩ := h.linearised t B hB k
  have hform : formPart (frameFields e (F t) W) = frameFields e (F t) (formField (F t) B hB) :=
    toPair_injective <| by
      rw [toPair_formPart, toPair_frameFields, toPair_frameFields, toPair_formField, hW]
      exact Prod.ext (funext fun x => by simp) rfl
  refine ⟨X + frameFields e (F t) qb, ?_, ?_⟩
  · have hz := fderiv_movingTerm_add_eq F hF hG _ (h.differentiable t) (h.value t) hqb
    rw [← h.functions, hform] at hz
    have hl := h.brackets_formPart t (frameFields e (F t) W) (frameFields e (F t) k)
    rw [hform] at hl
    rw [map_add]
    exact add_eq_of_completions hz hl hX
  · rw [← add_assoc, map_add, hXp, toPair_frameFields, hqb, hW]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_sub, smul_neg] <;> abel

end IsPieceMaps

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- Fields which move by the moving Hessian and a lift of the term solve the equation weakly. -/
theorem isWeakPath_embed_of_deriv {p q : ℝ → PairFields e}
    (hd : ∀ t, HasDerivAt (fun s => (trivialScale e).embed n (p s))
      ((trivialScale e).embed n (q t)) t)
    {u : ℝ → Completion (PairFields e)} (hu : ∀ t, u t = (trivialScale e).embed n (p t))
    {B : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hY : ∀ t, ∃ Y : PairFields e, B t ((trivialScale e).embed n (p t)) =
      -(trivialScale e).embed n Y ∧ q t = frameHessian e (F t) (p t) + Y) :
    IsWeakPath toCompletion (movingOrderHessian e F n) B 0 u := fun φ t => by
  obtain ⟨Y, hY, hq⟩ := hY t
  have hhess : ⟪(trivialScale e).embed n (p t), movingOrderHessian e F n t φ⟫ =
      -⟪(trivialScale e).embed n (frameHessian e (F t) (p t)), toCompletion φ⟫ := by
    rw [movingOrderHessian, orderOperator_apply, SolvableOperator.embed_apply,
      SolvableOperator.embed_apply, toCompletion_apply, Completion.inner_coe, Completion.inner_coe,
      (trivialScale e).inner_shiftEquiv_pow, (trivialScale e).inner_shiftEquiv_pow,
      LinearEquiv.apply_symm_apply, LinearMap.neg_apply, inner_neg_right, inner_frameHessian]
  rw [funext hu]
  refine hasDerivAt_inner_left (hd t) ?_
  rw [hhess, hY, Pi.zero_apply, inner_zero_left, hq, map_add, inner_add_left, inner_neg_left]
  ring

omit [ConnectedSpace M] [T2Space M] in
include hF in
/-- The velocity of the fields of a section in a kernel. -/
theorem timeDeriv_pathPairFields_of_kernel (w : smoothPaths M) {B : ℝ → Form M}
    {γ : ℝ → M → ℍ[ℝ]}
    (hker : pathLinearization e F G B (w : PairPath M) + timeBracket γ (w : PairPath M) = 0)
    (t : ℝ) :
    timeDeriv (fun s => toPair (pathPairFields e F w s)) t =
      ((fun x => deriv (fun s => rootDensity e (F s) x) t • ((w : PairPath M) t).1 x +
          rootDensity e (F t) x • ((pathOperatorAt e F G t (B t) ((w : PairPath M) t)).1 x -
            ⁅γ t x, ((w : PairPath M) t).1 x⁆)),
        fun a x => deriv (fun s => rootDensity e (F s) x) t • ((w : PairPath M) t).2 a x +
          rootDensity e (F t) x • ((pathOperatorAt e F G t (B t) ((w : PairPath M) t)).2 a x -
            ⁅γ t x, ((w : PairPath M) t).2 a x⁆)) := by
  have hdt : timeDeriv (w : PairPath M) t =
      pathOperatorAt e F G t (B t) ((w : PairPath M) t) - timeBracket γ (w : PairPath M) t := by
    have h0 := congrFun hker t
    simp only [pathLinearization, Pi.add_apply, Pi.zero_apply] at h0
    exact eq_sub_of_add_eq (sub_eq_zero.1 (by rw [← h0]; abel))
  have hsm : IsSmoothFamily fun s x => rootDensity e (F s) x := isSmoothFamily_rootDensity F hF
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show deriv (fun s => rootDensity e (F s) x • (toPair (smoothField (F s) w s)).1 x) t = _
    simp only [toPair_smoothField]
    rw [deriv_fun_smul ((contDiff_time hsm x).differentiable (by simp) t)
      ((contDiff_time (F := fun s => ((w : PairPath M) s).1) w.2.1.1 x).differentiable
        (by simp) t)]
    have h1 := congrFun (congrArg Prod.fst hdt) x
    simp only [timeDeriv, Prod.fst_sub, Pi.sub_apply, timeBracket] at h1
    rw [h1, add_comm]
  · show deriv (fun s => rootDensity e (F s) x • (toPair (smoothField (F s) w s)).2 a x) t = _
    simp only [toPair_smoothField]
    rw [deriv_fun_smul ((contDiff_time hsm x).differentiable (by simp) t)
      ((contDiff_time (F := fun s => ((w : PairPath M) s).2 a) (w.2.1.2 a) x).differentiable
        (by simp) t)]
    have h1 := congrFun (congrFun (congrArg Prod.snd hdt) a) x
    simp only [timeDeriv, Prod.snd_sub, Pi.sub_apply, timeBracket] at h1
    rw [h1, add_comm]

include hF in
/-- The fields of a section in an order form a bounded path with a velocity. -/
theorem exists_velocity_pathPairFields {a : ℝ} (hFl : ∀ t, t ≤ -a → F t = F (-a))
    (hFr : ∀ t, a ≤ t → F t = F a) {w : smoothPaths M} (hw : (w : PairPath M) ∈ sections e)
    (n : ℕ) :
    ∃ (u : ℝ →ᵇ Completion (PairFields e)) (q : ℝ → PairFields e),
      (∀ t, u t = (trivialScale e).embed n (pathPairFields e F w t)) ∧
      (∀ t, HasDerivAt (fun s => (trivialScale e).embed n (pathPairFields e F w s))
        ((trivialScale e).embed n (q t)) t) ∧
      ∀ t, timeDeriv (fun s => toPair (pathPairFields e F w s)) t = toPair (q t) := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 hw
  have hb0 := (isBddPairPath_iff_pathPairFields hF hFl hFr (weightExponent 0 0) w).1
    (isBddPairPath_exp_smul_of_le (neg_nonpos.2 hδ.le) hδ.le hb)
  simp only [weightExponent, zero_mul, add_zero, Real.exp_zero, one_smul] at hb0
  obtain ⟨q, -, hqd, hqt⟩ := hb0.exists_deriv _ (exists_jetNorm_le_extendedHessian _)
  obtain ⟨C, hC⟩ := (hb0 n 0).exists_bound
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => (trivialScale e).embed n (pathPairFields e F w t))
    (continuous_iff_continuousAt.2 fun t => (hqd n t).continuousAt) C hC, q, fun t => rfl,
    hqd n, hqt⟩

/-- **The equation of a kernel.**  The fields of a section in the kernel of the linearised operator
at `B` with the bracket of `γ` solve the linearised equation of the maps at the fields of `γ` and
`B`. -/
theorem IsPieceMaps.exists_isWeakPath_of_kernel (h : IsPieceMaps F G hF hG n Φ Λ Z) {a : ℝ}
    (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
    {w : smoothPaths M} (hw : (w : PairPath M) ∈ sections e) {B : ℝ → Form M}
    (hB : ∀ t, IsConnection (B t)) {γ : ℝ → M → ℍ[ℝ]} (W : ∀ t, PairFields (F t))
    (hW : ∀ t, toPair (W t) = (γ t, B t))
    (hker : pathLinearization e F G B (w : PairPath M) + timeBracket γ (w : PairPath M) = 0) :
    ∃ u : ℝ →ᵇ Completion (PairFields e),
      (∀ t, u t = (trivialScale e).embed n (pathPairFields e F w t)) ∧
      IsWeakPath toCompletion (movingOrderHessian e F n)
        (fun t => -(fderiv ℝ (Φ t) ((trivialScale e).embed n (frameFields e (F t) (W t))) +
          (Λ t + Z t) ((trivialScale e).embed n (frameFields e (F t) (W t))))) 0 u := by
  refine (exists_velocity_pathPairFields (hF := hF) hFl hFr hw n).elim fun u hu =>
    hu.elim fun q hq => ?_
  refine ⟨u, hq.1, isWeakPath_embed_of_deriv hq.2.1 hq.1 fun t => ?_⟩
  have hk : toPair (smoothField (F t) w t) = (w : PairPath M) t := toPair_smoothField _ t
  refine (h.exists_linearised_pair (W t) (smoothField (F t) w t) (hB t) (hW t)).elim fun Y hY => ?_
  refine ⟨Y, (neg_apply _ _).trans (congrArg Neg.neg ((add_apply _ _ _).trans hY.1)),
    toPair_injective ((hq.2.2 t).symm.trans ?_)⟩
  exact (timeDeriv_pathPairFields_of_kernel (hF := hF) w hker t).trans (hk ▸ hY.2.symm)


end FarTopology.InstantonClosed

end
