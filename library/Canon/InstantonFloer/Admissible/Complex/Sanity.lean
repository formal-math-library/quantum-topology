/-
Tests for the instanton homology of admissible bundles.
-/
import Mathlib.Tactic
import Canon.InstantonFloer.Admissible.Complex
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.InstantonFloer.Admissible.FlowLines
import Canon.Lemmas.InstantonFloer.Admissible.ReversedOrientation
import Canon.Lemmas.FurtherNotions.InstantonFloer.PerturbedTorus
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectorySigns
import Canon.Lemmas.Supplements.InstantonFloer.EvenClass

/-!
# Tests for the complex of an admissible bundle

The signed count up to translation is computed for the flow lines of a vector field on the line:
there is one from the source to the sink and none back, and two that run in opposite directions
cancel.

On each closed three-manifold the numbers of trajectories are finite sums of signs, which depend on
the orientations of the generators, the differential squares to zero, and the homology is the same
for all data.  It has dimension two for the three-torus, where all classes are odd; without
perturbation the differential is zero, and with some perturbation it is not.

The algebra is tested on small complexes: one arrow is acyclic, a third generator gives a class, and
a chain map induces the map that sends a class to the class of its value.
-/

noncomputable section

namespace InstantonFloer.Admissible

open scoped Manifold ContDiff
open Set Filter Module InstantonWeb

namespace ComplexSanity

open FlowLine (between IsVelocitySign)
open OrientationData (translationOrbit signedCount)

/-! ### Signed counts of flow lines -/

/-- Where each orbit has exactly one sign, the signed count is the sum of the signs. -/
theorem signedCount_eq {X : Type*} {T : Set (ℝ → X)} {s : (ℝ → X) → ℤ → Prop}
    {f : Set (ℝ → X) → ℤ}
    (h : ∀ u ∈ T, ∀ σ, (∀ v ∈ translationOrbit u, s v σ) ↔ σ = f (translationOrbit u)) :
    signedCount T s = ∑ᶠ O ∈ translationOrbit '' T, f O := by
  refine finsum_mem_congr rfl ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [dif_pos ⟨_, (h u hu _).2 rfl, fun τ hτ => (h u hu τ).1 hτ⟩]
  generalize_proofs h1
  exact (h u hu _).1 h1.choose_spec.1

/-- Opposite signs have the opposite sum. -/
theorem signedSum_neg {α : Type*} (S : Set α) (R : α → ℤ → Prop) :
    Closed.signedSum S (fun x σ => R x (-σ)) = -Closed.signedSum S R := by
  rw [Closed.signedSum, Closed.signedSum, ← finsum_neg_distrib]
  refine finsum_congr fun x => ?_
  rw [← finsum_neg_distrib]
  refine finsum_congr fun _ => ?_
  by_cases h : ∃! σ, R x σ
  · have h' : ∃! σ, R x (-σ) := (Equiv.neg ℤ).existsUnique_congr_left.1 (by simpa using h)
    rw [dif_pos h, dif_pos h', ← neg_eq_iff_eq_neg]
    exact h.unique h'.choose_spec.1 h.choose_spec.1
  · rw [dif_neg h, dif_neg, neg_zero]
    exact fun h' => h (by simpa using (Equiv.neg ℤ).existsUnique_congr_left.1 h')

theorem translationOrbit_of_mem {u : ℝ → ℝ} (hu : u ∈ between 0 1) :
    translationOrbit u = between 0 1 :=
  FlowLine.range_translate hu

/-- The flow lines from the source to the sink are one orbit. -/
theorem image_between : translationOrbit '' between 0 1 = {between 0 1} := by
  rw [image_congr fun u hu => translationOrbit_of_mem hu,
    Nonempty.image_const ⟨_, FlowLine.sigmoid_mem⟩]

theorem forall_isVelocitySign_iff (σ : ℤ) : (∀ u ∈ between 0 1, IsVelocitySign u σ) ↔ σ = 1 :=
  ⟨fun h => (FlowLine.isVelocitySign_iff FlowLine.sigmoid_mem).1 (h _ FlowLine.sigmoid_mem),
    fun h _ hu => (FlowLine.isVelocitySign_iff hu).2 h⟩

/-- Value. From the source to the sink there is one flow line up to translation. -/
theorem signedCount_between : signedCount (between 0 1) IsVelocitySign = 1 := by
  rw [signedCount_eq (f := fun _ => 1) fun u hu σ => by
    rw [translationOrbit_of_mem hu, forall_isVelocitySign_iff], image_between,
    finsum_mem_singleton]

/-- Value. There is none back. -/
theorem signedCount_between_back : signedCount (between 1 0) IsVelocitySign = 0 := by
  rw [signedCount, Closed.signedSum, FlowLine.between_one_zero, image_empty, finsum_mem_empty]

/-- Value. The flow lines from the source to the sink and their reflections run in opposite
directions and cancel. -/
theorem signedCount_reflected :
    signedCount (between 0 1 ∪ Neg.neg '' between 0 1) IsVelocitySign = 0 := by
  classical
  have hr {u : ℝ → ℝ} (hu : u ∈ between 0 1) : translationOrbit (-u) = Neg.neg '' between 0 1 :=
    (range_comp Neg.neg fun c : ℝ => fun t => u (t + c)).trans
      (congrArg _ (translationOrbit_of_mem hu))
  rw [signedCount_eq (f := fun O => if O = between 0 1 then 1 else -1), image_union,
    image_between, image_image, image_congr fun u hu => hr hu,
    Nonempty.image_const ⟨_, FlowLine.sigmoid_mem⟩, singleton_union,
    finsum_mem_pair FlowLine.between_ne_neg, if_pos rfl, if_neg FlowLine.between_ne_neg.symm,
    add_neg_cancel]
  rintro u (hu | ⟨u, hu, rfl⟩) σ
  · rw [translationOrbit_of_mem hu, if_pos rfl, forall_isVelocitySign_iff]
  · rw [hr hu, if_neg FlowLine.between_ne_neg.symm, forall_mem_image, ← neg_eq_iff_eq_neg,
      ← forall_isVelocitySign_iff]
    exact forall₂_congr fun v _ => FlowLine.isVelocitySign_neg

/-! ### The differential -/

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} (d : OrientationData a)

/-- A single trajectory with the sign `σ` counts `σ`. -/
theorem count_eq_of_singleton (x y : a.CriticalClass) (B : ℝ → FrameOneForm a.atlas) (σ : ℤ)
    (hO : translationOrbit '' d.trajectories x y 1 = {translationOrbit B})
    (hσ : ∀ τ, (∀ B' ∈ translationOrbit B, d.IsTrajectorySign x y B' τ) ↔ τ = σ) :
    d.count x y = σ := by
  rw [OrientationData.count, signedCount_eq (f := fun _ => σ) fun u hu τ => ?_, hO,
    finsum_mem_singleton]
  rw [show translationOrbit u = translationOrbit B from hO.le (mem_image_of_mem _ hu)]
  exact hσ τ

/-- The coefficient of `y` in the boundary of `x` is `n(x, y)`. -/
theorem differential_single_apply (R : Type) [CommRing R] {x : a.CriticalClass}
    (hx : {y | d.count x y ≠ 0}.Finite) (y : a.CriticalClass) :
    d.differential R (Finsupp.single x 1) y = d.count x y := by
  classical
  have hs : (Function.support fun y => Finsupp.single y (d.count x y : R)) ⊆ hx.toFinset :=
    fun y hy => by
      rw [Finite.coe_toFinset]
      exact fun h => hy (by simp [h])
  rw [OrientationData.differential, operatorOfMatrix, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_support_subset _ hs, Finsupp.finsetSum_apply]
  by_cases hy : d.count x y = 0 <;> simp [Finsupp.single_apply, hy]

/-- The complex over `R` is Floer's complex over `ℤ` with coefficients in `R`. -/
theorem differential_mapRange (R : Type) [CommRing R] (h : ∀ x, {y | d.count x y ≠ 0}.Finite)
    (v : a.CriticalClass →₀ ℤ) :
    d.differential R (v.mapRange Int.cast Int.cast_zero) =
      (d.differential ℤ v).mapRange (Int.cast : ℤ → R) Int.cast_zero := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [Finsupp.mapRange_add fun m n => Int.cast_add m n, map_add, hv, hw, map_add,
      Finsupp.mapRange_add fun m n => Int.cast_add m n]
  | single x m =>
    ext y
    rw [Finsupp.mapRange_single, ← mul_one (m : R), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      Finsupp.smul_apply, differential_single_apply d R (h x), Finsupp.mapRange_apply,
      ← mul_one m, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
      differential_single_apply d ℤ (h x)]
    simp

/-- Generators whose trajectories count are joined by trajectories. -/
theorem nonempty_of_count_ne_zero {x y : a.CriticalClass} (h : d.count x y ≠ 0) :
    (d.trajectories x y 1).Nonempty :=
  nonempty_iff_ne_empty.2 fun h0 => h (by
    rw [OrientationData.count, signedCount, h0, image_empty]
    exact finsum_mem_empty)

/-- A trajectory between two generators has infinitely many translates. -/
theorem infinite_range_translate {x y : a.CriticalClass} (hxy : x ≠ y) {k : ℤ}
    {B : ℝ → FrameOneForm a.atlas} (hB : B ∈ d.trajectories x y k) :
    (range fun (c t : ℝ) => B (t + c)).Infinite := by
  refine infinite_range_of_injective fun c c' e => by_contra fun hc => hxy ?_
  obtain ⟨τ, β, ⟨hβ, hτ⟩, h, -⟩ := hB
  -- a periodic path rests at its limits
  have hp : Function.Periodic B |c' - c| := by
    have hp : Function.Periodic B (c' - c) := fun t => by
      simpa [sub_add_eq_add_sub, add_sub_assoc] using (congrFun e (t - c)).symm
    rcases abs_choice (c' - c) with h | h <;> rw [h]
    exacts [hp, hp.neg]
  have h0 : 0 < |c' - c| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hc))
  have key {γ : FrameOneForm a.atlas} {u : ℕ → ℝ} (hu : ∀ n, B (u n) = B 0) {i} {p : Coord 3} {μ}
      (hl : Tendsto (fun n => (B (u n) - γ) i p μ) atTop (nhds 0)) : B 0 i p μ = γ i p μ :=
    sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun n =>
      congrArg (fun b : FrameOneForm a.atlas => (b - γ) i p μ) (hu n).symm) hl)
  have hu (n : ℕ) : B (n * |c' - c|) = B 0 := by simpa using hp.nat_mul n 0
  have hu' (n : ℕ) : B (-(n * |c' - c|)) = B 0 := by simpa using (hp.nat_mul n).neg 0
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * |c' - c|) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h0
  obtain rfl : (d.rep x).form = β := by
    funext i p
    by_cases hpi : p ∈ a.atlas.domain i
    · funext μ
      exact (key hu' ((GaugeAnalysis.tendsto_of_isExpSmall h.2.2.2.1 (Iic_mem_atBot 0)
        tendsto_abs_atBot_atTop hpi μ).comp (tendsto_neg_atTop_atBot.comp hn))).symm.trans
          (key hu ((GaugeAnalysis.tendsto_of_isExpSmall h.2.2.2.2 (Ici_mem_atTop 0)
            tendsto_abs_atTop_atTop hpi μ).comp hn))
    · rw [(d.rep x).isConnection.2.1 i p hpi, hβ.2.1 i p hpi]
  exact (d.representative x).2.symm.trans ((Quot.sound ⟨τ, hτ⟩).symm.trans (d.representative y).2)

end General

/-! ### Closed three-manifolds

A closed oriented three-manifold has an oriented frame by Stiefel's theorem.  Here one is given. -/

section Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : Closed.OrientedFrame o)
  {w : Set M} {a b : FloerData o w} (d : OrientationData a) (d' : OrientationData b)

include e

/-- There are finitely many trajectories of index one up to translation. -/
theorem finite_orbits (x y : a.CriticalClass) :
    (translationOrbit '' d.trajectories x y 1).Finite :=
  d.finite_orbits x y e

/-- Each of them has exactly one sign, which it shares with its translates. -/
theorem existsUnique_sign (x y : a.CriticalClass) :
    ∀ O ∈ translationOrbit '' d.trajectories x y 1, ∃! σ : ℤ, ∀ B ∈ O, d.IsTrajectorySign x y B σ :=
  fun _ hO => d.existsUnique_sign x y e hO

/-- The number `n(x, y)` is the sum of these signs. -/
theorem count_eq_sum (x y : a.CriticalClass) {σ : Set (ℝ → FrameOneForm a.atlas) → ℤ}
    (hσ : ∀ B ∈ d.trajectories x y 1, ∀ C ∈ translationOrbit B,
      d.IsTrajectorySign x y C (σ (translationOrbit B))) :
    d.count x y = ∑ᶠ O ∈ translationOrbit '' d.trajectories x y 1, σ O :=
  signedCount_eq fun B hB _ => ⟨fun h =>
    (d.existsUnique_sign x y e (mem_image_of_mem _ hB)).unique h (hσ B hB), fun h => h ▸ hσ B hB⟩

/-- The differential squares to zero over every ring. -/
theorem differential_comp_differential (R : Type) [CommRing R] :
    d.differential R ∘ₗ d.differential R = 0 := by
  have := a.finite_criticalClass
  have h (x) : {y | d.count x y ≠ 0}.Finite := toFinite _
  have hZ (v : a.CriticalClass →₀ ℤ) : d.differential ℤ (d.differential ℤ v) = 0 := by
    refine Finsupp.mapRange_injective (Int.cast : ℤ → ℂ) Int.cast_zero Int.cast_injective ?_
    rw [← differential_mapRange d ℂ h, ← differential_mapRange d ℂ h, Finsupp.mapRange_zero]
    exact LinearMap.congr_fun (d.differential_comp_differential e) _
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have := congrArg (Finsupp.mapRange (Int.cast : ℤ → R) Int.cast_zero) (hZ (Finsupp.single x 1))
  rw [← differential_mapRange d R h, ← differential_mapRange d R h] at this
  simpa using this

omit e in
/-- **The orientation of a generator** changes the signs of the numbers of trajectories to it. -/
theorem exists_reversed_count (y : a.CriticalClass) : ∃ d' : OrientationData a,
    d'.field = d.field ∧ d'.representative = d.representative ∧
      ∀ x ≠ y, d'.count x y = -d.count x y := by
  obtain ⟨d', h, h', hd⟩ := d.exists_reversed y
  refine ⟨d', h, h', fun x hx => ?_⟩
  rw [OrientationData.count, OrientationData.count, signedCount, signedCount, ← signedSum_neg,
    (hd x hx).1]
  simp only [(hd x hx).2]

omit e in
/-- The complex is graded by the integers modulo eight. -/
theorem exists_degree : ∃ δ : a.CriticalClass → ZMod 8, ∀ x y, d.count x y ≠ 0 → δ y = δ x - 1 := by
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub a.isAdmissible.choose_spec.1
  refine ⟨δ, fun x y h => (hδ x y 1 (nonempty_iff_ne_empty.2 fun h1 => h ?_)).trans (by simp)⟩
  rw [OrientationData.count, OrientationData.signedCount, h1, image_empty]
  exact finsum_mem_empty

/-- For another metric, another perturbation and other orientations the homology is isomorphic, with
the same even and odd part. -/
theorem exists_equiv_homology : ∃ L : d.homology ≃ₗ[ℂ] d'.homology,
    ∀ p x, L x ∈ d'.parityPart p ↔ x ∈ d.parityPart p :=
  d.exists_equiv_homology d' e

omit e in
/-- The homology is the sum of its even and its odd part. -/
theorem isCompl_parityPart : IsCompl (d.parityPart 0) (d.parityPart 1) :=
  d.isCompl_even_odd

end Closed

/-! ### The three-torus -/

section Torus

open TorusModel
open GaugeAnalysis.TwistedTorus (dualCircle)

/-- Value. Without perturbation no trajectories of the flat three-torus count. -/
theorem count_torus (d : OrientationData (data isGood)) (x y : (data isGood).CriticalClass) :
    d.count x y = 0 :=
  FurtherNotions.InstantonFloer.count_torus_eq_zero d x y

/-- Its differential is zero. -/
theorem differential_torus (d : OrientationData (data isGood)) : d.differential = 0 :=
  FurtherNotions.InstantonFloer.differential_torus_eq_zero d

/-- With some perturbation there are trajectories of index one, which run from one generator to
another and not back, and their signs do not cancel. -/
theorem exists_count_ne_zero :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), d.count x y ≠ 0 ∧ d.trajectories y x 1 = ∅ :=
  FurtherNotions.InstantonFloer.exists_count_ne_zero

/-- There are infinitely many such trajectories, and each has one sign: the number is that of their
classes up to translation. -/
theorem exists_infinite_trajectories :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), d.count x y ≠ 0 ∧ (d.trajectories x y 1).Infinite ∧
        ∀ B ∈ d.trajectories x y 1, ∃! σ, d.IsTrajectorySign x y B σ := by
  obtain ⟨a, d, x, y, h, h0⟩ := exists_count_ne_zero
  obtain ⟨B, hB⟩ := nonempty_of_count_ne_zero d h
  have hxy : x ≠ y := by
    rintro rfl
    exact (h0.le hB).elim
  refine ⟨a, d, x, y, h, (infinite_range_translate d hxy hB).mono ?_, fun C hC => ?_⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨τ, β, hτ, h1, hk⟩ := hB
    exact ⟨τ, β, hτ, GaugeAnalysis.isFlowLine_comp_add (d.rep x).isConnection hτ.1 h1 c,
      GaugeAnalysis.hasIndex_comp_add _ _ _ hk c⟩
  · obtain ⟨σ, hσ, -⟩ := existsUnique_sign Closed.torusModel d x y _ (mem_image_of_mem _ hC)
    have h1 := hσ C ⟨0, funext fun t => congrArg C (add_zero t)⟩
    exact ⟨σ, h1, fun τ hτ => FurtherProofs.InstantonKnot.Official.eq_of_isFrameSign hτ.2 h1.2⟩

/-- All trajectories between these generators have the index one modulo eight. -/
theorem exists_count_index :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), d.count x y ≠ 0 ∧
        ∀ k : ℤ, (d.trajectories x y k).Nonempty → (k : ZMod 8) = 1 := by
  obtain ⟨a, d, x, y, h, -⟩ := exists_count_ne_zero
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub a.isAdmissible.choose_spec.1
  refine ⟨a, d, x, y, h, fun k hk => ?_⟩
  simpa using (hδ x y k hk).symm.trans (hδ x y 1 (nonempty_of_count_ne_zero d h))

/-- For some orientations the number is negative. -/
theorem exists_count_neg :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), d.count x y < 0 := by
  obtain ⟨a, d, x, y, h, h0⟩ := exists_count_ne_zero
  rcases h.lt_or_gt with h1 | h1
  · exact ⟨a, d, x, y, h1⟩
  · obtain ⟨d', -, -, hd⟩ := exists_reversed_count d y
    refine ⟨a, d', x, y, (hd x ?_).trans_lt (neg_neg_of_pos h1)⟩
    rintro rfl
    exact (nonempty_of_count_ne_zero d h).ne_empty h0

/-- **The direction of the differential**: the boundary of a generator has a coefficient at another
one, from which no trajectories run back. -/
theorem exists_differential_ne_zero :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), x ≠ y ∧ d.differential ℂ (Finsupp.single x 1) y ≠ 0 ∧
        d.trajectories y x 1 = ∅ := by
  obtain ⟨a, d, x, y, h, h0⟩ := exists_count_ne_zero
  have := a.finite_criticalClass
  refine ⟨a, d, x, y, ?_, ?_, h0⟩
  · rintro rfl
    exact (nonempty_of_count_ne_zero d h).ne_empty h0
  · rw [differential_single_apply d ℂ (toFinite _)]
    exact Int.cast_ne_zero.2 h

/-- The boundary of a generator has no coefficient at the generator itself. -/
theorem exists_differential_self_eq_zero :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a)
      (x y : a.CriticalClass), d.differential ℂ (Finsupp.single x 1) y ≠ 0 ∧
        d.differential ℂ (Finsupp.single x 1) x = 0 ∧ d.trajectories x x 1 = ∅ := by
  obtain ⟨a, d, x, y, -, h, -⟩ := exists_differential_ne_zero
  have := a.finite_criticalClass
  have := a.t2Space
  have := a.compactSpace
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub a.isAdmissible.choose_spec.1
  have h0 : d.trajectories x x 1 = ∅ := not_nonempty_iff_eq_empty.1 fun h1 =>
    absurd (sub_eq_self.1 (hδ x x 1 h1).symm) (by decide)
  refine ⟨a, d, x, y, h, ?_, h0⟩
  rw [differential_single_apply d ℂ (toFinite _), Int.cast_eq_zero]
  exact of_not_not fun h1 => (nonempty_of_count_ne_zero d h1).ne_empty h0

/-- The homology can be smaller than the complex. -/
theorem exists_finrank_homology_lt :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a),
      finrank ℂ d.homology < Nat.card a.CriticalClass := by
  obtain ⟨a, d, x, y, -, h, -⟩ := exists_differential_ne_zero
  have := a.finite_criticalClass
  have := Fintype.ofFinite a.CriticalClass
  refine ⟨a, d, (Submodule.finrank_quotient_le _).trans_lt ?_⟩
  rw [Nat.card_eq_fintype_card, ← finrank_finsupp_self ℂ]
  refine Submodule.finrank_lt fun h1 => h ?_
  rw [LinearMap.ker_eq_top.1 h1]
  rfl

variable {a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle} (d : OrientationData a)

/-- Value. For all data the homology of the three-torus has dimension two. -/
theorem finrank_homology_torus : finrank ℂ d.homology = 2 :=
  FurtherNotions.InstantonFloer.finrank_homology_threeTorus d

/-- The homology of the three-torus is not zero. -/
theorem exists_nontrivial_homology :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a),
      Nontrivial d.homology := by
  obtain ⟨a, d, -⟩ := exists_count_ne_zero
  exact ⟨a, d, nontrivial_of_finrank_pos ((finrank_homology_torus d).symm ▸ two_pos)⟩

/-- Without perturbation the differential is zero, so every generator gives a class. -/
theorem exists_nontrivial_homology_of_differential_eq_zero :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a),
      d.differential ℂ = 0 ∧ Nontrivial d.homology := by
  obtain ⟨d, -⟩ := FurtherProofs.InstantonKnot.exists_orientationData (data isGood)
    GaugeAnalysis.TorusParity.axisField
  exact ⟨_, d, differential_torus d,
    nontrivial_of_finrank_pos ((finrank_homology_torus d).symm ▸ two_pos)⟩

/-- Value. Its even part is zero. -/
theorem parityPart_zero_torus : d.parityPart 0 = ⊥ :=
  FurtherNotions.InstantonFloer.parityPart_threeTorus_eq_bot d

/-- Value. All its classes are odd. -/
theorem parityPart_one_torus : d.parityPart 1 = ⊤ := by
  simpa [parityPart_zero_torus] using (isCompl_parityPart d).sup_eq_top

/-- Value. Without perturbation all generators of the flat three-torus are odd, and so is its
homology, which is not zero. -/
theorem exists_parityPart_eq_bot :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a),
      (∀ ε, GaugeAnalysis.IsCanonicalParity d ε ↔ ε = fun _ => 1) ∧ Nontrivial d.homology ∧
        d.parityPart 0 = ⊥ ∧ d.parityPart 1 = ⊤ := by
  obtain ⟨d, -⟩ := FurtherProofs.InstantonKnot.exists_orientationData (data isGood)
    GaugeAnalysis.TorusParity.axisField
  exact ⟨_, d, fun _ => isCanonicalParity_iff d,
    nontrivial_of_finrank_pos ((finrank_homology_torus d).symm ▸ two_pos), parityPart_zero_torus d,
    parityPart_one_torus d⟩

end Torus

/-! ### The algebra -/

/-- One arrow of weight two carries the first generator to twice the second. -/
theorem operatorOfMatrix_arrow :
    (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)
        (Finsupp.single 0 1) = Finsupp.single 1 2 := by
  simp [operatorOfMatrix, finsum_eq_sum_of_fintype, Fin.sum_univ_three]

/-- It carries the second generator to zero. -/
theorem operatorOfMatrix_arrow_end :
    (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)
        (Finsupp.single 1 1) = 0 := by
  simp [operatorOfMatrix, finsum_eq_sum_of_fintype]

/-- A sum with infinitely many terms is zero. -/
theorem operatorOfMatrix_infinite :
    operatorOfMatrix (fun _ _ : ℕ => (1 : ℂ)) (Finsupp.single 0 1) = 0 := by
  simp only [operatorOfMatrix, Finsupp.linearCombination_single, one_smul]
  refine finsum_of_infinite_support (infinite_univ.mono fun y _ => ?_)
  simp

/-- In a complex the boundaries are the whole image of the differential. -/
theorem map_boundariesIn :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (D : V →ₗ[ℂ] V), D ∘ₗ D = 0 →
      (boundariesIn D).map (LinearMap.ker D).subtype = LinearMap.range D := by
  intro V _ _ D hD
  rw [Submodule.map_comap_subtype, inf_eq_right]
  exact LinearMap.range_le_ker_iff.2 hD

/-- Without differential nothing is a boundary. -/
theorem boundariesIn_zero {V : Type*} [AddCommGroup V] [Module ℂ V] :
    boundariesIn (0 : V →ₗ[ℂ] V) = ⊥ := by
  simp [boundariesIn, LinearMap.range_zero, Submodule.ker_subtype]

/-- The target of one arrow is a boundary. -/
theorem mem_boundariesIn_arrow (h : Finsupp.single (1 : Fin 3) (1 : ℂ) ∈
      LinearMap.ker (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)) :
    (⟨_, h⟩ : LinearMap.ker
        (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)) ∈
      boundariesIn (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0) :=
  ⟨Finsupp.single 0 (1 / 2), Finsupp.ext fun i => by
    show _ = Finsupp.single (1 : Fin 3) (1 : ℂ) i
    fin_cases i <;> simp [operatorOfMatrix, finsum_eq_sum_of_fintype, Fin.sum_univ_three]⟩

/-- A generator off the arrow is none. -/
theorem notMem_boundariesIn_arrow (h : Finsupp.single (2 : Fin 3) (1 : ℂ) ∈
      LinearMap.ker (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)) :
    (⟨_, h⟩ : LinearMap.ker
        (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)) ∉
      boundariesIn (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0) := by
  rintro ⟨v, hv⟩
  change
    (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0) v =
      Finsupp.single 2 1 at hv
  have := congrArg (fun v : Fin 3 →₀ ℂ => v 2) hv
  simp [operatorOfMatrix, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
    finsum_eq_sum_of_fintype, Fin.sum_univ_three] at this

/-- One arrow between two generators is acyclic. -/
theorem subsingleton_arrow_two :
    Subsingleton (CyclesModBoundaries
    (operatorOfMatrix fun x y : Fin 2 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun z _ => ?_)
  obtain ⟨z, hz⟩ := z
  have h0 : z 0 = 0 := by
    have := congrArg (fun v : Fin 2 →₀ ℂ => v 1) (LinearMap.mem_ker.1 hz)
    simpa [operatorOfMatrix, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      finsum_eq_sum_of_fintype] using this
  refine ⟨Finsupp.single 0 (z 1 / 2), Finsupp.ext fun i => ?_⟩
  show _ = z i
  fin_cases i <;>
    simp [operatorOfMatrix, finsum_eq_sum_of_fintype, h0]

/-- A third generator gives a class that is not zero. -/
theorem class_third_ne_zero : ∃ h : Finsupp.single (2 : Fin 3) (1 : ℂ) ∈
      LinearMap.ker (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0),
    (Submodule.Quotient.mk ⟨_, h⟩ : CyclesModBoundaries
        (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)) ≠ 0 := by
  refine ⟨by simp [operatorOfMatrix, finsum_eq_sum_of_fintype], fun h => ?_⟩
  obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  change
      (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)
      v = Finsupp.single 2 1 at hv
  have := congrArg (fun v : Fin 3 →₀ ℂ => v 2) hv
  simp [operatorOfMatrix, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
    finsum_eq_sum_of_fintype, Fin.sum_univ_three] at this

/-- A chain map sends the class of a cycle to the class of its value. -/
theorem inducedEndomorphism_mk {V : Type*} [AddCommGroup V] [Module ℂ V] (D T : V →ₗ[ℂ] V)
    (hT : T ∘ₗ D = D ∘ₗ T) (z : V) (hz : D z = 0) (hTz : D (T z) = 0) :
    inducedEndomorphism D T (Submodule.Quotient.mk ⟨z, hz⟩) =
      Submodule.Quotient.mk ⟨T z, hTz⟩ := by
  have hc : ∀ u, T (D u) = D (T u) := fun u => LinearMap.congr_fun hT u
  have h : ∃ hT : ∀ u ∈ LinearMap.ker D, T u ∈ LinearMap.ker D,
      (LinearMap.range D).comap (LinearMap.ker D).subtype ≤
        ((LinearMap.range D).comap (LinearMap.ker D).subtype).comap (T.restrict hT) :=
    ⟨fun u hu => by rw [LinearMap.mem_ker, ← hc, LinearMap.mem_ker.1 hu, map_zero],
      fun u ⟨v, hv⟩ => ⟨T v, (hc v).symm.trans (congrArg T hv)⟩⟩
  rw [inducedEndomorphism, dif_pos h]
  rfl

/-- A map that moves a cycle out of the cycles induces the default zero. -/
theorem inducedEndomorphism_not_chain :
    inducedEndomorphism (operatorOfMatrix fun x y : Fin 3 => if x = 0 ∧ y = 1 then (2 : ℂ) else 0)
    (operatorOfMatrix fun x y : Fin 3 => if x = 2 ∧ y = 0 then (1 : ℂ) else 0) = 0 := by
  rw [inducedEndomorphism, dif_neg]
  rintro ⟨hT, -⟩
  have h := hT (Finsupp.single 2 1)
    (by simp [operatorOfMatrix, finsum_eq_sum_of_fintype])
  simp [operatorOfMatrix, finsum_eq_sum_of_fintype, Fin.sum_univ_three] at h

/-- Without differential the classes on a generator are the multiples of it. -/
theorem classesIn_supported :
    ∀ (x : Fin 2 →₀ ℂ) (hx : (0 : (Fin 2 →₀ ℂ) →ₗ[ℂ] Fin 2 →₀ ℂ) x = 0),
    (Submodule.Quotient.mk ⟨x, hx⟩ : CyclesModBoundaries 0) ∈
      classesIn (0 : (Fin 2 →₀ ℂ) →ₗ[ℂ] Fin 2 →₀ ℂ) (Finsupp.supported ℂ ℂ {0}) ↔ x 1 = 0 := by
  intro x hx
  constructor
  · rintro ⟨z, hz, e⟩
    have : z.1 = x := by
      have := (Submodule.Quotient.eq _).1 e
      simpa [Subtype.ext_iff, sub_eq_zero] using this
    rw [← this]
    exact Finsupp.notMem_support_iff.1 fun h => by simpa using hz h
  · intro h
    refine ⟨⟨x, hx⟩, fun i hi => ?_, rfl⟩
    fin_cases i
    · simp
    · exact absurd h (Finsupp.mem_support_iff.1 hi)

end ComplexSanity

end InstantonFloer.Admissible

namespace Supplements.InstantonHomology

open scoped Manifold ContDiff
open Module InstantonFloer Admissible ComplexSanity
open GaugeAnalysis.TwistedTorus (dualCircle)

/-! ### The dimension of the homology -/

/-- The dimension of the homology is that of the cycles minus that of the boundaries. -/
theorem finrank_homology_add_finrank_range {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : Closed.OrientedFrame o) {w : Set M} {a : FloerData o w}
    (d : OrientationData a) :
    finrank ℂ d.homology + finrank ℂ (LinearMap.range d.differential) =
      finrank ℂ (LinearMap.ker d.differential) := by
  have := a.finite_criticalClass
  rw [← (boundariesIn d.differential).finrank_quotient_add_finrank,
    (Submodule.comapSubtypeEquivOfLe
      (LinearMap.range_le_ker_iff.2 (differential_comp_differential e d ℂ))).finrank_eq]

/-- The homology can be smaller than the space of cycles, some of which are boundaries. -/
theorem exists_finrank_homology_lt_ker :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a),
      finrank ℂ d.homology < finrank ℂ (LinearMap.ker d.differential) := by
  obtain ⟨a, d, x, y, -, h, -⟩ := exists_differential_ne_zero
  have := a.finite_criticalClass
  refine ⟨a, d, finrank_homology_add_finrank_range Closed.torusModel d ▸
    Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero fun h0 => h ?_)⟩
  rw [LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)]
  rfl

/-- It can be smaller than the space of chains modulo boundaries, as not all chains are cycles. -/
theorem exists_finrank_homology_lt_coker :
    ∃ (a : FloerData (Manifold.FlatTorus.orientation 3) dualCircle) (d : OrientationData a),
      finrank ℂ d.homology <
        finrank ℂ ((a.CriticalClass →₀ ℂ) ⧸ LinearMap.range d.differential) := by
  obtain ⟨a, d, h⟩ := exists_finrank_homology_lt_ker
  have := a.finite_criticalClass
  refine ⟨a, d, h.trans_eq ?_⟩
  rw [← Nat.add_right_inj, d.differential.finrank_range_add_finrank_ker, Nat.add_comm,
    (LinearMap.range d.differential).finrank_quotient_add_finrank]

/-! ### The even and the odd part -/

/-- **Duality.**  The part of degree `p` is as large as the part of degree `b + 1 - p` for the other
orientation, where `b` is the first Betti number. -/
theorem finrank_parityPart_neg {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : Closed.OrientedFrame o) {w : Set M} {a : FloerData o w}
    {a' : FloerData (-o) w} (d : OrientationData a) (d' : OrientationData a') (p : ZMod 2) :
    finrank ℂ (d.parityPart p) =
      finrank ℂ (d'.parityPart (finrank ℤ (SingularHomology.integralH1 M) + 1 - p)) :=
  Supplements.finrank_parityPart_neg ⟨e⟩ d d' p

/-- The instanton homology of some closed three-manifold has a class of even degree. -/
theorem exists_parityPart_zero_ne_bot :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (a : FloerData o w)
      (d : OrientationData a), d.parityPart 0 ≠ ⊥ :=
  Supplements.exists_parityPart_zero_ne_bot

end Supplements.InstantonHomology

end
