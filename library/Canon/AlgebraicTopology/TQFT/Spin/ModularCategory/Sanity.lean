import Canon.AlgebraicTopology.TQFT.PushPull.Sanity
import Canon.AlgebraicTopology.TQFT.Spin.ModularCategory
import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Sum
import Canon.Lemmas.ComplementaryLemmas.SpinGluingEmpty
import Canon.QT.Witnesses.AlgebraicTopology.TQFT.Spin.ModularCategory

/-!
# Tests for spin structures and for the gluing of spin bordisms

* Every spin structure has two points over each positive frame. The point has one; in dimension two
  and above no function separates the two sheets at a point.
* Example: the interval with its spin structure is glued from two copies of itself.
* A spin bordism can be glued to an empty one, and the result is the bordism itself.
* Every result of this gluing is equivalent to the bordism: a circle keeps its spin structure.
-/

namespace SpinCobordism

open Set ClosedOrientedManifold
open scoped Manifold

variable {n : ℕ} {Y₀ Y₁ : SpinClosedManifold.{0} n}

/-- Example: a spin bordism is glued from itself and an empty one. -/
theorem isGluing_of_isEmpty (W : SpinCobordism Y₀ Y₁) {E : SpinCobordism Y₁ Y₁}
    (hE : IsEmpty E.toCobordism.W) : W.IsGluing E W := by
  have hY : IsEmpty Y₁.toClosedOrientedManifold := ⟨fun y => hE.false (E.toCobordism.inclIn y)⟩
  have hP : IsEmpty E.spin.toSpinStructure.P :=
    ⟨fun q => hE.false (E.spin.toSpinStructure.proj q).1.1⟩
  refine ⟨id, isEmptyElim, id, isEmptyElim, ⟨contMDiff_id, .id, fun x => ?_, isEmptyElim,
    .of_continuous_injective_isClosedMap (continuous_of_const isEmptyElim) isEmptyElim ?_,
    isEmptyElim, SmoothCob.SumOrientation.isPreservedBy_id _, isEmptyElim, ?_, ?_,
    funext isEmptyElim, rfl, funext isEmptyElim⟩, ⟨continuous_id, fun q q' => ⟨?_, fun _ h => h⟩⟩,
    ⟨continuous_of_const isEmptyElim, isEmptyElim⟩, fun x _ => ?_, ?_, ?_⟩
  · rw [mfderiv_id]
    exact Function.injective_id
  · intro s _
    rw [s.eq_empty_of_isEmpty, image_empty]
    exact isClosed_empty
  · rw [range_id, univ_union]
  · rw [range_eq_empty (isEmptyElim : E.toCobordism.W → W.toCobordism.W), inter_empty,
      range_eq_empty]
  · rw [tangentMap_id]
    rfl
  · rw [tangentMap_id]
    rfl
  · exact fun x _ => (hY.false (Y₁.spin.proj x.1).1.1).elim
  · exact fun q => (hY.false (Y₁.spin.proj q).1.1).elim

/-- Gluing to an empty bordism changes nothing: in particular the spin structure of a closed bordism
stays the same. -/
theorem equiv_of_isGluing_isEmpty {W₁ W : SpinCobordism Y₀ Y₁} {W₂ : SpinCobordism Y₁ Y₁}
    (h : W₁.IsGluing W₂ W) (h₂ : IsEmpty W₂.toCobordism.W) : W₁.Equiv W := by
  obtain ⟨j₁, j₂, F₁, F₂, ⟨hs, hc, hd, -, -, -, -, -, hr, -, -, hin, -⟩, hF, -, hFin, -⟩ := h
  exact ComplementaryLemmas.SpinGluing.equiv_of_isEmpty h₂ hs hc hd hr hin hF hFin

end SpinCobordism

namespace ComplementaryLemmas.SpinSanity

open Set Module Manifold ClosedOrientedManifold IntervalOverPoint
open QT.Witnesses.AlgebraicTopology.TQFT.Spin.ModularCategory (trivialSpin)
open scoped Manifold ContDiff

/-- Every spin structure of the point has two points over each positive frame. -/
theorem natCard_preimage (o : TangentOrientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0)
    (σ : o.SpinStructure.{0}) (f : o.frames) : Nat.card (σ.proj ⁻¹' {f}) = 2 :=
  σ.isDoubleCover.card_fiber f

/-- The point has a spin structure. -/
theorem nonempty_spinStructure (o : TangentOrientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0) :
    Nonempty o.SpinStructure.{0} :=
  ⟨trivialSpin o Nat.two_pos⟩

/-- In dimension at least two a continuous function with two values on the spin frames at a point is
constant: the two frames over one frame are joined by turning it once around. -/
theorem apply_eq_of_two_le {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] {m : ℕ} {o : TangentOrientation I M m} (σ : o.SpinStructure) (hm : 2 ≤ m)
    {g : σ.P → Bool} (hg : Continuous g) {q q' : σ.P} (h : (σ.proj q).1.1 = (σ.proj q').1.1) :
    g q = g q' :=
  (σ.isConnected_fiber hm _).isPreconnected.constant hg.continuousOn h rfl

/-- The carrier of the interval: the product of a point and the numbers from `0` to `1`. -/
abbrev Strip : Type := EuclideanSpace ℝ (Fin 0) × Icc (0 : ℝ) 1

/-- The tangent bundle of the interval. -/
abbrev Vector : Type := TangentBundle ((𝓡 0).prod (𝓡∂ 1)) Strip

/-- A tangent vector of the interval along which the height increases is a positive frame. -/
theorem mem_frames {x : Strip} {w : Vector} (hw : w.proj = x)
    (h : 0 < chartSign x.2 * WithLp.ofLp w.2.2 0) :
    (x, fun _ => w) ∈ Cobordism.interval.orientation.frames := by
  subst hw
  have h0 : WithLp.ofLp w.2.2 0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact h.false
  obtain ⟨c, hc⟩ := exists_basis_coord h0
  have hcw : ∀ i, c i = w.2 := fun i => by
    have := subsingleton_euclidean_zero
    refine Prod.ext (Subsingleton.elim _ _) (PiLp.ext fun j => ?_)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact hc
  exact ⟨c, (orientation_eq_stdOrientation_iff w.proj c).2 (hc.symm ▸ h :), fun i => ⟨rfl, hcw i⟩⟩

/-- The spin structure of the point: two points over its frame. -/
noncomputable abbrev pointSpin : ptPlus.orientation.SpinStructure.{0} := trivialSpin _ Nat.two_pos

/-- The spin structure of the interval: two points over each positive frame. -/
noncomputable abbrev intervalSpin : Cobordism.interval.orientation.SpinStructure.{0} :=
  trivialSpin _ Nat.one_lt_two

/-- The upward unit vector is a positive frame. -/
theorem frame_mem_frames (x : Strip) :
    (x, fun _ => IntervalOverPoint.frame x) ∈ Cobordism.interval.orientation.frames :=
  mem_frames rfl (by
    change 0 < chartSign x.2 *
      (chartSign x.2 * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)
    rw [PiLp.single_eq_same, mul_one, chartSign_mul_self]
    exact one_pos)

open scoped Classical in
/-- At an end of the interval the frames of the point are completed by a normal vector. -/
noncomputable def endLift (t : Icc (0 : ℝ) 1) (x : pointSpin.P × Vector) :
    intervalSpin.P :=
  (if h : ((x.1.1.1.1, t), fun _ => x.2) ∈ Cobordism.interval.orientation.frames then ⟨_, h⟩
    else ⟨_, frame_mem_frames (0, ⊥)⟩, x.1.2)

/-- The normal vectors at the end `t` that count are positive frames. -/
theorem mem_frames_of_isNormal {t : Icc (0 : ℝ) 1} {y : EuclideanSpace ℝ (Fin 0)}
    {w : Vector} (h : Cobordism.IsNormal (fun y => ((y, t) : Strip)) (chartSign t) y w) :
    ((y, t), fun _ => w) ∈ Cobordism.interval.orientation.frames :=
  mem_frames h.1 h.2

theorem endLift_of_mem {t : Icc (0 : ℝ) 1} {x : pointSpin.P × Vector}
    (h : ((x.1.1.1.1, t), fun _ => x.2) ∈ Cobordism.interval.orientation.frames) :
    endLift t x = (⟨_, h⟩, x.1.2) :=
  Prod.ext (dif_pos h) rfl

theorem isEndLift_endLift (t : Icc (0 : ℝ) 1) :
    Cobordism.interval.IsEndLift (fun y => (y, t)) (chartSign t) pointSpin intervalSpin
      (endLift t) := by
  refine ⟨?_, fun x x' hx => ⟨?_, fun h hw hF => ?_⟩⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h : Continuous fun x : {x : pointSpin.P × Vector | Cobordism.IsNormal
        (fun y => ((y, t) : Strip)) (chartSign t) x.1.1.1.1 x.2} =>
        ((⟨_, mem_frames_of_isNormal x.2⟩, x.1.1.2) : intervalSpin.P) := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_ <;> fun_prop
    exact h.congr fun x => (endLift_of_mem (mem_frames_of_isNormal x.2)).symm
  · rw [endLift_of_mem (mem_frames_of_isNormal hx)]
    rfl
  · have hb : x.1.2 = x'.1.2 := (congrArg (fun q : intervalSpin.P => q.2) hF :)
    exact Prod.ext (Prod.ext h hb) hw

/-- The spin structure of the interval as a bordism from the point to itself. -/
noncomputable def intervalCobSpin : Cobordism.interval.SpinStructure pointSpin pointSpin where
  toSpinStructure := intervalSpin
  liftIn := endLift ⊥
  liftOut := endLift ⊤
  isEndLift_in := by
    have h := isEndLift_endLift ⊥
    rwa [chartSign_bot] at h
  isEndLift_out := by
    have h := isEndLift_endLift ⊤
    rwa [chartSign_top] at h

/-- The point with its spin structure. -/
noncomputable abbrev spinPoint : SpinClosedManifold.{0} 0 := ⟨ptPlus, pointSpin⟩

/-- The interval with its spin structure. -/
noncomputable abbrev spinInterval : SpinCobordism spinPoint spinPoint :=
  ⟨Cobordism.interval, intervalCobSpin⟩

section Frames

/-! Gluing maps and frames. -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I 1 M'] {m : ℕ} {o : TangentOrientation I M m} {o' : TangentOrientation I M' m}
  {j : M → M'}

/-- A gluing map carries positive frames to positive frames. -/
theorem map_mem_frames (h : o.IsPreservedBy o' j) (hd : ∀ x, Function.Injective (mfderiv I I j x))
    {f : M × (Fin m → TangentBundle I M)} (hf : f ∈ o.frames) :
    (j f.1, tangentMap I I j ∘ f.2) ∈ o'.frames := by
  obtain ⟨x, f⟩ := f
  obtain ⟨b, hb, hf⟩ := hf
  obtain ⟨A, hA⟩ := OrientationPullback.exists_equiv_eq_mfderiv (I := I) hd x
  refine ⟨b.map A, (h x b (b.map A) fun i => hA (b i)).1 hb, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := hf i
  change (j (f i).proj = j x) ∧ A (b i) = mfderiv I I j (f i).proj (f i).2
  change (f i).proj = x at h1
  change b i = (f i).2 at h2
  generalize f i = w at h1 h2 ⊢
  obtain ⟨p, v⟩ := w
  obtain rfl : p = x := h1
  exact ⟨rfl, (hA (b i)).trans (congrArg (mfderiv I I j p) h2)⟩

/-- A gluing map lifts to the products of the frames with two points. -/
noncomputable def push (h : o.IsPreservedBy o' j) (hd : ∀ x, Function.Injective (mfderiv I I j x))
    (q : o.frames × Bool) : o'.frames × Bool :=
  (⟨_, map_mem_frames h hd q.1.2⟩, q.2)

theorem map_mem_frames_const (h : o.IsPreservedBy o' j)
    (hd : ∀ x, Function.Injective (mfderiv I I j x)) {x : M} {x' : M'} {w : TangentBundle I M}
    (hj : j x = x') (hf : (x, fun _ => w) ∈ o.frames) :
    (x', fun _ => tangentMap I I j w) ∈ o'.frames := by
  subst hj
  exact map_mem_frames h hd hf

theorem push_const (h : o.IsPreservedBy o' j) (hd : ∀ x, Function.Injective (mfderiv I I j x))
    {x : M} {x' : M'} {w : TangentBundle I M} (hj : j x = x') (hf : (x, fun _ => w) ∈ o.frames)
    (b : Bool) : push h hd (⟨_, hf⟩, b) = (⟨_, map_mem_frames_const h hd hj hf⟩, b) := by
  subst hj
  rfl

theorem continuous_push (h : o.IsPreservedBy o' j)
    (hd : ∀ x, Function.Injective (mfderiv I I j x)) (hj : ContMDiff I I ∞ j) :
    Continuous (push h hd) := by
  have ht := hj.continuous_tangentMap (by simp)
  have := hj.continuous
  refine Continuous.prodMk
    (Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi fun i => ?_)) _) ?_
  · fun_prop
  · exact ht.comp (by fun_prop)
  · fun_prop

end Frames

/-- A gluing map that takes one end of the interval to another respects the lifts of these ends. -/
theorem push_endLift {j : Strip → Strip}
    (h : Cobordism.interval.orientation.IsPreservedBy Cobordism.interval.orientation j)
    (hd : ∀ x, Function.Injective (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) j x))
    {t t' : Icc (0 : ℝ) 1}
    (hj : ∀ y, j (y, t) = (y, t')) {x : pointSpin.P × Vector}
    (hx : ((x.1.1.1.1, t), fun _ => x.2) ∈ Cobordism.interval.orientation.frames) :
    push h hd (endLift t x) =
      endLift t' (x.1, tangentMap ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) j x.2) :=
  (congrArg (push h hd) (endLift_of_mem hx)).trans ((push_const h hd (hj _) hx _).trans
    (endLift_of_mem (x := (x.1, tangentMap ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) j x.2))
      (map_mem_frames_const h hd (hj _) hx)).symm)

/-- **Example.** The interval with its spin structure is glued from two copies of itself. -/
theorem isGluing_spinInterval : spinInterval.IsGluing spinInterval spinInterval := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := PushPullSanity.interval_isGluedVia
  have hbot {y : EuclideanSpace ℝ (Fin 0)} {w : Vector}
      (h : Cobordism.IsNormal (fun y => ((y, ⊥) : Strip)) 1 y w) :
      ((y, ⊥), fun _ => w) ∈ Cobordism.interval.orientation.frames :=
    mem_frames h.1 (by rw [chartSign_bot]; exact h.2)
  have htop {y : EuclideanSpace ℝ (Fin 0)} {w : Vector}
      (h : Cobordism.IsNormal (fun y => ((y, ⊤) : Strip)) (-1) y w) :
      ((y, ⊤), fun _ => w) ∈ Cobordism.interval.orientation.frames :=
    mem_frames h.1 (by rw [chartSign_top]; exact h.2)
  refine ⟨lowerHalf, upperHalf, push h7 h3, push h8 h6, PushPullSanity.interval_isGluedVia,
    ⟨continuous_push h7 h3 h1, fun q q' => ⟨rfl, fun h h' =>
      Prod.ext h (congrArg (fun q : intervalSpin.P => q.2) h' :)⟩⟩,
    ⟨continuous_push h8 h6 h4, fun q q' => ⟨rfl, fun h h' =>
      Prod.ext h (congrArg (fun q : intervalSpin.P => q.2) h' :)⟩⟩,
    fun x hx => push_endLift h7 h3 lowerHalf_bot (hbot hx),
    fun x hx => push_endLift h8 h6 upperHalf_top (htop hx), fun q w w' hw hw' hww' => ?_⟩
  refine (congrArg (push h7 h3) (endLift_of_mem (x := (q, w)) (htop hw))).trans (Eq.trans ?_
    (congrArg (push h8 h6) (endLift_of_mem (x := (q, w')) (hbot hw'))).symm)
  exact Prod.ext (Subtype.ext (Prod.ext (lowerHalf_top _) (funext fun _ => hww'))) rfl

end ComplementaryLemmas.SpinSanity
