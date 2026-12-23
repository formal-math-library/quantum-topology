/-
The half turn of the strip on representatives of classes of discs and on their operators.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.ISO.DualPath
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedSections
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Conjugation
import Canon.Lemmas.FloerAnalysis.Orientation.OrbitShift
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.HeegaardFloer.Conjugation.StripReflection

/-!
# Turned representatives

The half turn `(s, t) ↦ (1 - s, -t)` of the strip exchanges the edges and the ends.  It carries a
representative over a class to one over the turned class, for the two subsets in the other order;
the term of order zero changes its sign and the operator for the reversed path is the turned
operator with the opposite sign.

## Main definitions

* `FarFloer.Signs.turnRep`: the turned representative.
* `FarFloer.Signs.turnChange`: the change of sections by the turn.

## Main results

* `FarFloer.Signs.operator_turnRep`: the turned operator.
* `FarFloer.Signs.isOver_turnRep`: the turned class.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.StripTurn (turn turn_turn turn_apply turn_mem_strip_iff contDiff_turn
  hasFDerivAt_turn)

noncomputable section

namespace FarFloer.Signs

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {l : ℝ → F}
  {σ : ℤˣ}

/-- The first coordinate of a turned point. -/
@[simp]
theorem turn_fst (p : ℝ × ℝ) : (turn p).1 = 1 - p.1 := by rw [turn_apply]

/-- The time of a turned point. -/
@[simp]
theorem turn_snd (p : ℝ × ℝ) : (turn p).2 = -p.2 := by rw [turn_apply]

/-- The half turn is the reflection of the strip at the end turned round. -/
theorem turn_eq_reflectStrip (p : ℝ × ℝ) :
    turn p = Conjugation.reflectStrip (Transverse.endMap (-1) p) :=
  Prod.ext (by simp [Transverse.endMap_apply]) (by simp [Transverse.endMap_apply])

/-- The half turn keeps the norms of all derivatives. -/
theorem norm_iteratedFDerivWithin_turn (f : ℝ × ℝ → F) (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) :
    ‖iteratedFDerivWithin ℝ n (f ∘ turn) HeegaardFloer.strip p‖ =
      ‖iteratedFDerivWithin ℝ n f HeegaardFloer.strip (turn p)‖ := by
  rw [show f ∘ turn = (f ∘ Conjugation.reflectStrip) ∘ Transverse.endMap (-1) from
      funext fun q => congrArg f (turn_eq_reflectStrip q),
    Transverse.norm_iteratedFDerivWithin_endMap _ _ n hp,
    Conjugation.norm_iteratedFDerivWithin_reflectStrip f n (Transverse.endMap_mem_strip _ hp),
    ← turn_eq_reflectStrip]

/-- The derivative of a turned function, smooth or not. -/
theorem fderivWithin_turn_apply {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (v : ℝ × ℝ) :
    fderivWithin ℝ (f ∘ turn) HeegaardFloer.strip p v =
      -fderivWithin ℝ f HeegaardFloer.strip (turn p) v := by
  by_cases hf : DifferentiableWithinAt ℝ f HeegaardFloer.strip (turn p)
  · rw [(hf.hasFDerivWithinAt.comp p (hasFDerivAt_turn p).hasFDerivWithinAt
      fun _ hq => turn_mem_strip_iff.2 hq).fderivWithin (Orientation.uniqueDiffOn_strip p hp)]
    simp
  have h : ¬ DifferentiableWithinAt ℝ (f ∘ turn) HeegaardFloer.strip p := fun h => hf <| by
    have := (show DifferentiableWithinAt ℝ (f ∘ turn) HeegaardFloer.strip (turn (turn p)) by
      rwa [turn_turn]).comp (turn p) (hasFDerivAt_turn
        (turn p)).differentiableAt.differentiableWithinAt
      fun _ hq => turn_mem_strip_iff.2 hq
    simpa [Function.comp_def, turn_turn] using this
  simp [fderivWithin_zero_of_not_differentiableWithinAt hf,
    fderivWithin_zero_of_not_differentiableWithinAt h]

/-- A converging function converges at the other end after the turn. -/
theorem convergesAtEnd_turn (h : ConvergesAtEnd f l σ) :
    ConvergesAtEnd (fun p => f (turn p)) (fun s => l (1 - s)) (-σ) := fun n => by
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  refine ⟨δ, hδ, C, R, fun p hp hR => ?_⟩
  have he : (fun q => f (turn q) - l (1 - q.1)) = (fun q => f q - l q.1) ∘ turn :=
    funext fun q => by simp
  rw [he, norm_iteratedFDerivWithin_turn _ n hp]
  refine (hC _ (turn_mem_strip_iff.2 hp) ?_).trans_eq (by simp)
  simpa using hR

/-- A limit may be changed off the interval. -/
theorem convergesAtEnd_congr_limit (h : ConvergesAtEnd f l σ) {m : ℝ → F}
    (hm : EqOn m l (Icc 0 1)) : ConvergesAtEnd f m σ := fun n => by
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  refine ⟨δ, hδ, C, R, fun p hp hR => ?_⟩
  rw [iteratedFDerivWithin_congr (f₁ := fun q => f q - m q.1) (f := fun q => f q - l q.1)
    (fun q hq => by simp only [hm hq.1]) hp n]
  exact hC p hp hR

/-- The derivative of a reversed function of `s`. -/
theorem derivWithin_comp_one_sub (hl : ContDiffOn ℝ ∞ l (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : derivWithin (fun u => l (1 - u)) (Icc 0 1) s =
      -derivWithin l (Icc 0 1) (1 - s) := by
  have hmap : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h := ((hl (1 - s) (hmap hs)).differentiableWithinAt (by simp)).hasDerivWithinAt.scomp s
    ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt hmap
  simpa [Function.comp_def] using h.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)

/-- The half turn of the strip is that of the disc. -/
theorem stripPoint_turn {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    stripPoint (turn p) = -stripPoint p := by
  rw [Orientation.stripPoint_eq_stripMap, Orientation.stripPoint_eq_stripMap,
    ← StripDisc.stripMap_one_sub (exp_pi_I_mul_add_I_ne_zero (w := p.1 + p.2 * Complex.I)
      (by simpa using hp.1.1) (by simpa using hp.1.2))]
  congr 1
  simp only [turn_fst, turn_snd]
  push_cast
  ring

end Calculus

variable {d : ℕ}

/-- The turn of right-hand sides, with the opposite sign. -/
def turnOut (d : ℕ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun f p := -f (turn p)
  map_add' f g := funext fun p => neg_add (f (turn p)) (g (turn p))
  map_smul' c f := funext fun p => (smul_neg c (f (turn p))).symm

/-- The turn of unknowns. -/
def turnBack (d : ℕ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun f p := f (turn p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a turned right-hand side. -/
@[simp]
theorem turnOut_apply (f : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : turnOut d f p = -f (turn p) := rfl

/-- The value of a turned unknown. -/
@[simp]
theorem turnBack_apply (f : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : turnBack d f p = f (turn p) := rfl

/-- A right-hand side turned twice. -/
theorem turnOut_turnOut (f : ℝ × ℝ → Fin d → ℂ) : turnOut d (turnOut d f) = f := by
  funext p
  simp [turn_turn]

/-- An unknown turned twice. -/
theorem turnBack_turnBack (f : ℝ × ℝ → Fin d → ℂ) : turnBack d (turnBack d f) = f := by
  funext p
  simp [turn_turn]

/-- The turn keeps the decaying sections. -/
theorem turnBack_mem_stripTargets {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) :
    turnBack d f ∈ stripTargets d := by
  refine ⟨fun p hp => hf.1 _ (mt turn_mem_strip_iff.1 hp),
    hf.2.1.comp contDiff_turn.contDiffOn fun _ hp => turn_mem_strip_iff.2 hp, fun n => ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 n
  refine ⟨δ, hδ, C, fun p hp => ?_⟩
  rw [show (turnBack d f : ℝ × ℝ → Fin d → ℂ) = f ∘ turn from rfl,
    norm_iteratedFDerivWithin_turn f n hp]
  simpa using hC _ (turn_mem_strip_iff.2 hp)

/-- The turn with the opposite sign keeps the decaying sections. -/
theorem turnOut_mem_stripTargets {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) :
    turnOut d f ∈ stripTargets d :=
  (Orientation.targetSubmodule d).neg_mem (turnBack_mem_stripTargets hf)

/-- The turn keeps the sections that are real on the edges. -/
theorem turnBack_mem_stripSections {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripSections d) :
    turnBack d f ∈ stripSections d := by
  refine ⟨turnBack_mem_stripTargets hf.1, fun t => ⟨?_, ?_⟩⟩
  · rw [turnBack_apply, show turn (0, t) = (1, -t) by simp [turn_apply]]
    exact (hf.2 (-t)).2
  · rw [turnBack_apply, show turn (1, t) = (0, -t) by simp [turn_apply]]
    exact (hf.2 (-t)).1

variable (d) in
/-- The change of sections by the half turn. -/
def turnChange : Orientation.SectionChange (Orientation.sectionSubmodule d)
    (Orientation.targetSubmodule d) (stripForms d) (Orientation.sectionSubmodule d)
    (Orientation.targetSubmodule d) (stripForms d) where
  out := turnOut d
  back := turnBack d
  bijOn_out := ⟨fun _ hf => turnOut_mem_stripTargets hf,
    (Function.Involutive.injective turnOut_turnOut).injOn,
    fun f hf => ⟨turnOut d f, turnOut_mem_stripTargets hf, turnOut_turnOut f⟩⟩
  bijOn_back := ⟨fun _ hf => turnBack_mem_stripSections hf,
    (Function.Involutive.injective turnBack_turnBack).injOn,
    fun f hf => ⟨turnBack d f, turnBack_mem_stripSections hf, turnBack_turnBack f⟩⟩
  form_mem := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨turn p, ℓ, turn_mem_strip_iff.2 hp, rfl⟩
  exists_form := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨_, ⟨turn p, ℓ, turn_mem_strip_iff.2 hp, rfl⟩, fun u _ => by simp [turn_turn]⟩

/-- A turned border. -/
abbrev turnBorder (b : StripBorder d) : StripBorder d :=
  b.transport (turnOut d) (turnBack d)

/-- A border turned twice. -/
theorem turnBorder_turnBorder (b : StripBorder d) : turnBorder (turnBorder b) = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [turnBorder, SingularInstanton.Border.transport, turnOut_turnOut, turnBack_turnBack]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The turned representative. -/
def turnRep (r : StripRep d X) : StripRep d X :=
  (fun p => r.map (turn p), fun p => r.frame (turn p), fun p => r.coframe (turn p),
    fun p => -r.potential (turn p))

/-- The reversed path. -/
abbrev revPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  Duality.reversePath 𝓘(ℝ, Fin d → ℂ) J

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The map of a turned representative. -/
@[simp]
theorem map_turnRep (r : StripRep d X) (p : ℝ × ℝ) : (turnRep r).map p = r.map (turn p) := rfl

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The frame of a turned representative. -/
@[simp]
theorem frame_turnRep (r : StripRep d X) (p : ℝ × ℝ) : (turnRep r).frame p = r.frame (turn p) :=
  rfl

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The inverse frame of a turned representative. -/
@[simp]
theorem coframe_turnRep (r : StripRep d X) (p : ℝ × ℝ) :
    (turnRep r).coframe p = r.coframe (turn p) := rfl

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The potential of a turned representative. -/
@[simp]
theorem potential_turnRep (r : StripRep d X) (p : ℝ × ℝ) :
    (turnRep r).potential p = -r.potential (turn p) := rfl

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- A representative turned twice. -/
theorem turnRep_turnRep (r : StripRep d X) : turnRep (turnRep r) = r := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext p <;>
    simp [turnRep, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential, turn_turn]

/-- The turned operator for the reversed path is the operator turned, with the opposite sign. -/
theorem operator_turnRep (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : ℝ × ℝ → Fin d → ℂ) :
    (turnRep r).operator (revPath J) ξ = turnOut d (r.operator J (turnBack d ξ)) := by
  funext p
  by_cases hp : p ∈ HeegaardFloer.strip
  · have hq := turn_mem_strip_iff.2 hp
    have hd : ∀ v, fderivWithin ℝ (turnBack d ξ) HeegaardFloer.strip (turn p) v =
        -fderivWithin ℝ ξ HeegaardFloer.strip p v := fun v => by
      rw [show (turnBack d ξ : ℝ × ℝ → Fin d → ℂ) = ξ ∘ turn from rfl,
        fderivWithin_turn_apply hq, turn_turn]
    simp only [StripRep.operator, turnOut_apply, if_pos hp, if_pos hq, hd, turnBack_apply,
      turn_turn, map_turnRep, frame_turnRep, coframe_turnRep, potential_turnRep, neg_apply,
      turn_fst, map_neg]
    erw [map_neg, map_neg]
    simp only [revPath, Duality.reversePath]
    rw [neg_add, neg_add, neg_neg, neg_neg]
    rfl
  · simp [StripRep.operator, hp, mt turn_mem_strip_iff.1 hp]

/-- The turn intertwines the operators. -/
theorem intertwines_turnRep (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hm : MapsTo (r.operator J) (stripSections d) (stripTargets d)) :
    (turnChange d).Intertwines (r.operator J) ((turnRep r).operator (revPath J)) where
  isLinearMap := Orientation.isLinearMap_operator r J
  mapsTo _ hu := hm hu
  eq _ _ := operator_turnRep r J _

/-- The turned operator carries sections to right-hand sides where the operator does. -/
theorem mapsTo_turnRep {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hm : MapsTo (r.operator J) (stripSections d) (stripTargets d)) :
    MapsTo ((turnRep r).operator (revPath J)) (stripSections d) (stripTargets d) := fun ξ hξ => by
  rw [operator_turnRep r J ξ]
  exact turnOut_mem_stripTargets (hm (turnBack_mem_stripSections hξ))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The frame of a turned representative read in a chart. -/
theorem frameInChart_turnRep (r : StripRep d X) (x : X) (p : ℝ × ℝ) :
    (turnRep r).frameInChart x p = r.frameInChart x (turn p) := rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- An end turns into the other end. -/
theorem hasEnd_turnRep {r : StripRep d X} {x : X} {σ : ℤˣ} (h : r.HasEnd x σ) :
    (turnRep r).HasEnd x (-σ) := by
  obtain ⟨l, l', hinv, hl, ⟨R, hR⟩, hmap, hfr, hpot⟩ := h
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => l (1 - s), fun s => l' (1 - s), fun s hs => hinv _ (hmem s hs),
    hl.comp (contDiff_const.sub contDiff_id).contDiffOn hmem,
    ⟨R, fun p hp hpR => hR _ (turn_mem_strip_iff.2 hp) (by simpa using hpR)⟩,
    ?_, ?_, ?_⟩
  · show ConvergesAtEnd (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map (turn p)))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) (-σ)
    exact convergesAtEnd_turn (f := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map q))
      (l := fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) hmap
  · rw [show (turnRep r).frameInChart x = fun p => r.frameInChart x (turn p) from
      funext (frameInChart_turnRep r x)]
    exact convergesAtEnd_turn hfr
  rw [show (turnRep r).potential = fun p => -r.potential (turn p) from
    funext (potential_turnRep r)]
  refine convergesAtEnd_congr_limit (Conjugation.convergesAtEnd_neg (convergesAtEnd_turn hpot))
    fun s hs => ?_
  simp only [derivWithin_comp_one_sub hl hs, ContinuousLinearMap.comp_neg]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Beyond a time at which it is constant the turned representative is constant. -/
theorem isStaticBeyond_turnRep {r : StripRep d X} {R : ℝ} (h : r.IsStaticBeyond R) :
    (turnRep r).IsStaticBeyond R := fun s t t' htt ht ht' => by
  obtain ⟨h1, h2, h3⟩ := h (1 - s) (-t) (-t') (by simpa using htt) (by simpa using ht)
    (by simpa using ht')
  simp [turn_apply, h1, h2, h3]

variable {Tα Tβ : Set X} {x y : X}

/-- **The turned class**: a turned representative lies over the turned class. -/
theorem isOver_turnRep {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y} (hr : r.IsOver φ) :
    (turnRep r).IsOver (Duality.classEquiv φ) := by
  obtain ⟨⟨u, hu, hφ, hmap⟩, hinv, hsm, hpot, hedge, hx, hy⟩ := hr
  refine ⟨⟨Duality.halfTurn u, Duality.isWhitneyDisk_halfTurn hu, hφ ▸ rfl, fun p hp => ?_⟩,
    fun p hp => hinv _ (turn_mem_strip_iff.2 hp), ?_, ?_, fun t => ?_, hasEnd_turnRep hy,
    ?_⟩
  · rw [map_turnRep, hmap _ (turn_mem_strip_iff.2 hp), stripPoint_turn hp,
      Duality.diskExtension_halfTurn]
  · exact hsm.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (turn a.1, a.2))
      ((contDiff_turn.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun a ha => ⟨turn_mem_strip_iff.2 ha.1, ha.2⟩
  · exact (hpot.comp contDiff_turn.contDiffOn fun _ hp => turn_mem_strip_iff.2 hp).neg
  · simp only [map_turnRep, frame_turnRep, turn_apply, sub_self, sub_zero]
    exact (hedge (-t)).symm
  · simpa using hasEnd_turnRep hx

/-- The class turned twice. -/
theorem classEquiv_classEquiv (φ : WhitneyClass Tα Tβ x y) :
    Duality.classEquiv (Duality.classEquiv φ) = φ :=
  Duality.classMap_classMap φ

/-- A turned representative with smooth limits of the frame has them. -/
theorem isSmoothlyOver_turnRep {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y}
    (hr : r.IsSmoothlyOver φ) : (turnRep r).IsSmoothlyOver (Duality.classEquiv φ) := by
  refine ⟨isOver_turnRep hr.1, fun z σ hz => ?_⟩
  have h := hasEnd_turnRep hz
  rw [turnRep_turnRep] at h
  obtain ⟨l, hl, hc⟩ := hr.2 z (-σ) h
  refine ⟨fun s => l (1 - s), hl.comp (contDiff_const.sub contDiff_id).contDiffOn
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  rw [show (turnRep r).frameInChart z = fun p => r.frameInChart z (turn p) from
    funext (frameInChart_turnRep r z), ← neg_neg σ]
  exact convergesAtEnd_turn hc

end FarFloer.Signs

end
