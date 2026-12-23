import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# Splitting the loops of a wedge of two spectra after one suspension

Let a spectrum `W` be the wedge of `U` and `V`: there are inclusions `i`, `j` and projections `p`,
`q`, and every level of `W` has the quotient topology of the two summands. A loop in `W`, suspended
once, is homotopic to the concatenation, in the new coordinate, of its two projections: squeeze
the new coordinate of each summand into its own half of the interval. The squeezing and the
homotopy are natural enough that the projections carry one homotopy onto the other, which is what
is needed for the loop spaces of the colimit to be the product, with no connectivity argument.

## Main definitions

* `CobordismProgram.SphereGamma.IsWedge`: the hypotheses on `W`, `U`, `V`.
* `CobordismProgram.SphereGamma.loopMap`: the map of loops induced by a map of spectra.
* `CobordismProgram.SphereGamma.reparamLoop`: suspension of loops read at a moving time.
* `CobordismProgram.SphereGamma.IsWedge.squeeze`, `IsWedge.join`: the homotopy and the inverse.
-/

open CategoryTheory
open scoped unitInterval Topology

namespace CobordismProgram.SphereGamma

open SequentialSpectrum

/-- The coordinate of the suspension read at the left half: at time `0` the identity, at time `1`
the map `t ↦ min 1 (2 t)`. -/
noncomputable def leftTime : C(I × I, I) :=
  ⟨fun r => Set.projIcc 0 1 zero_le_one ((1 - (r.1 : ℝ)) * r.2 + r.1 * min 1 (2 * (r.2 : ℝ))),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The coordinate of the suspension read at the right half: at time `0` the identity, at time `1`
the map `t ↦ max 0 (2 t - 1)`. -/
noncomputable def rightTime : C(I × I, I) :=
  ⟨fun r => Set.projIcc 0 1 zero_le_one ((1 - (r.1 : ℝ)) * r.2 + r.1 * max 0 (2 * (r.2 : ℝ) - 1)),
    continuous_projIcc.comp (by fun_prop)⟩

/-- At the start the left time is the time. -/
theorem leftTime_zero (t : I) : leftTime (0, t) = t := by simp [leftTime]

/-- At the start the right time is the time. -/
theorem rightTime_zero (t : I) : rightTime (0, t) = t := by simp [rightTime]

/-- The left time starts at zero. -/
theorem leftTime_start (s : I) : leftTime (s, 0) = 0 := by simp [leftTime]

/-- The left time ends at one. -/
theorem leftTime_end (s : I) : leftTime (s, 1) = 1 := by simp [leftTime]

/-- The right time starts at zero. -/
theorem rightTime_start (s : I) : rightTime (s, 0) = 0 := by simp [rightTime]

/-- The right time ends at one. -/
theorem rightTime_end (s : I) : rightTime (s, 1) = 1 := by
  refine Set.projIcc_of_right_le zero_le_one ?_
  norm_num

/-- At the end the left time is one from the middle on. -/
theorem leftTime_one_of_half_le {t : I} (h : (1 : ℝ) / 2 ≤ t) : leftTime (1, t) = 1 := by
  simp [leftTime, min_eq_left (show (1 : ℝ) ≤ 2 * t by linarith)]

/-- At the end the right time is zero up to the middle. -/
theorem rightTime_one_of_le_half {t : I} (h : (t : ℝ) ≤ 1 / 2) : rightTime (1, t) = 0 := by
  simp [rightTime, max_eq_left (show 2 * (t : ℝ) - 1 ≤ 0 by linarith)]

variable {U V W : SequentialSpectrum.{0}}

/-- A map of spectra commutes with a structure map applied at any time. -/
theorem app_structMap_apply (f : U ⟶ V) (n : ℕ) (t : I) (x : U.space n) :
    Hom.app f (n + 1) (U.structMap n (t, x)) = V.structMap n (t, Hom.app f n x) :=
  f.app_structMap n t x

/-- The map of loop spaces induced by a map of spectra. -/
def loopMap (f : U ⟶ V) (k n : ℕ) :
    C(GenLoop (Fin k) (U.space n) (U.base n), GenLoop (Fin k) (V.space n) (V.base n)) :=
  ⟨fun γ => ⟨(Hom.app f n).comp γ.1,
      fun y hy => (congrArg (Hom.app f n) (γ.2 y hy)).trans (f.app_base n)⟩,
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _⟩

/-- The map of loops composes with the map of spectra. -/
@[simp]
theorem loopMap_apply (f : U ⟶ V) (k n : ℕ) (γ : GenLoop (Fin k) (U.space n) (U.base n))
    (y : Fin k → I) : loopMap f k n γ y = Hom.app f n (γ y) :=
  rfl

/-- A family of suspensions: a continuous family, in a parameter and a loop, of maps of the cube
one dimension higher, given by a continuous operation on the new coordinate and the value. -/
def suspendWith {T : Type} [TopologicalSpace T] (U V : SequentialSpectrum.{0}) {k n m : ℕ}
    (Φ : C((T × I) × U.space n, V.space m))
    (h₀ : ∀ s x, Φ ((s, 0), x) = V.base m) (h₁ : ∀ s x, Φ ((s, 1), x) = V.base m)
    (hb : ∀ s t, Φ ((s, t), U.base n) = V.base m) :
    C(T × GenLoop (Fin k) (U.space n) (U.base n),
      GenLoop (Fin (k + 1)) (V.space m) (V.base m)) :=
  ⟨fun r => ⟨⟨fun y => Φ ((r.1, y 0), r.2 fun i => y i.succ),
      Φ.continuous.comp ((continuous_const.prodMk (continuous_apply 0)).prodMk
        (r.2.1.continuous.comp (continuous_pi fun i => continuous_apply i.succ)))⟩,
    fun y ⟨i, hi⟩ => by
      change Φ ((r.1, y 0), r.2 fun i => y i.succ) = V.base m
      induction i using Fin.cases with
      | zero =>
        rcases hi with h | h <;> rw [h]
        exacts [h₀ _ _, h₁ _ _]
      | succ j =>
        rw [show r.2 (fun i => y i.succ) = U.base n from r.2.2 _ ⟨j, hi⟩]
        exact hb _ _⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ (by
      refine Φ.continuous.comp (((continuous_fst.comp continuous_fst).prodMk
        ((continuous_apply 0).comp continuous_snd)).prodMk ?_)
      exact continuous_eval.comp
        (((continuous_snd.comp continuous_fst)).prodMk
          (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)))).subtype_mk _⟩

/-- The values of a family of suspensions. -/
@[simp]
theorem suspendWith_apply {T : Type} [TopologicalSpace T] {k n m : ℕ}
    (Φ : C((T × I) × U.space n, V.space m)) (h₀ h₁ hb)
    (s : T) (γ : GenLoop (Fin k) (U.space n) (U.base n)) (y : Fin (k + 1) → I) :
    suspendWith U V Φ h₀ h₁ hb (s, γ) y = Φ ((s, y 0), γ fun i => y i.succ) :=
  rfl

/-- Suspension of loops read at a moving time. -/
def reparamLoop (U : SequentialSpectrum.{0}) (τ : C(I × I, I)) (h₀ : ∀ s, τ (s, 0) = 0)
    (h₁ : ∀ s, τ (s, 1) = 1) (k n : ℕ) :
    C(I × GenLoop (Fin k) (U.space n) (U.base n),
      GenLoop (Fin (k + 1)) (U.space (n + 1)) (U.base (n + 1))) :=
  suspendWith U U ((U.structMap n).comp (τ.prodMap (ContinuousMap.id _)))
    (fun s x => by simp [h₀, U.structMap_zero]) (fun s x => by simp [h₁, U.structMap_one])
    (fun s t => by simp [U.structMap_base])

/-- The values of the suspension read at a moving time. -/
@[simp]
theorem reparamLoop_apply (τ : C(I × I, I)) (h₀ h₁) (k n : ℕ) (s : I)
    (γ : GenLoop (Fin k) (U.space n) (U.base n)) (y : Fin (k + 1) → I) :
    reparamLoop U τ h₀ h₁ k n (s, γ) y = U.structMap n (τ (s, y 0), γ fun i => y i.succ) :=
  rfl

/-- At a time where the coordinate is not moved the family is the suspension. -/
theorem reparamLoop_eq_suspendLoop (τ : C(I × I, I)) (h₀ h₁) {k n : ℕ} {s : I}
    (hs : ∀ t, τ (s, t) = t) (γ : GenLoop (Fin k) (U.space n) (U.base n)) :
    reparamLoop U τ h₀ h₁ k n (s, γ) = U.suspendLoop n k γ :=
  GenLoop.ext _ _ fun y => by simp [hs]

variable (U V W)

/-- `W` is the wedge of `U` and `V`: inclusions and projections that compose to identities and to
base points, and each level of `W` a quotient of the two summands. -/
structure IsWedge (i : U ⟶ W) (j : V ⟶ W) (p : W ⟶ U) (q : W ⟶ V) : Prop where
  /-- The first projection splits the first inclusion. -/
  fst_inl : ∀ n x, Hom.app p n (Hom.app i n x) = x
  /-- The second projection splits the second inclusion. -/
  snd_inr : ∀ n x, Hom.app q n (Hom.app j n x) = x
  /-- The first projection kills the second summand. -/
  fst_inr : ∀ n x, Hom.app p n (Hom.app j n x) = U.base n
  /-- The second projection kills the first summand. -/
  snd_inl : ∀ n x, Hom.app q n (Hom.app i n x) = V.base n
  /-- The two summands give the topology of the wedge. -/
  isQuotientMap : ∀ n, Topology.IsQuotientMap (Sum.elim (Hom.app i n) (Hom.app j n))

variable {U V W} {i : U ⟶ W} {j : V ⟶ W} {p : W ⟶ U} {q : W ⟶ V} (h : IsWedge U V W i j p q)

namespace IsWedge

include h

/-- Points of the two summands which agree are base points. -/
theorem eq_base {n : ℕ} {x : U.space n} {y : V.space n} (e : Hom.app i n x = Hom.app j n y) :
    x = U.base n ∧ y = V.base n :=
  ⟨by rw [← h.fst_inl n x, e, h.fst_inr], by rw [← h.snd_inr n y, ← e, h.snd_inl]⟩

/-- The inclusions are injective. -/
theorem sumElim_eq {n : ℕ} {T : Type*} (F : U.space n → T) (G : V.space n → T)
    (hFG : F (U.base n) = G (V.base n)) {a b : U.space n ⊕ V.space n}
    (e : Sum.elim (Hom.app i n) (Hom.app j n) a = Sum.elim (Hom.app i n) (Hom.app j n) b) :
    Sum.elim F G a = Sum.elim F G b := by
  rcases a with x | y <;> rcases b with x' | y'
  · exact congrArg F (by rw [← h.fst_inl n x, ← h.fst_inl n x']; exact congrArg _ e)
  · obtain ⟨rfl, rfl⟩ := h.eq_base e
    exact hFG
  · obtain ⟨rfl, rfl⟩ := h.eq_base e.symm
    exact hFG.symm
  · exact congrArg G (by rw [← h.snd_inr n y, ← h.snd_inr n y']; exact congrArg _ e)

/-- The new coordinate squeezed, on each summand into its own half. -/
noncomputable def squeezeValue (n : ℕ) : C((I × I) × W.space n, W.space (n + 1)) :=
  let F (r : I × I) : U.space n ⊕ V.space n → W.space (n + 1) :=
    Sum.elim (fun x => Hom.app i (n + 1) (U.structMap n (leftTime r, x)))
      fun y => Hom.app j (n + 1) (V.structMap n (rightTime r, y))
  ⟨fun r => F r.1 (Function.surjInv (h.isQuotientMap n).surjective r.2),
    (h.isQuotientMap n).continuous_lift_prod_right (by
      have hc : Continuous fun r : (I × I) × (U.space n ⊕ V.space n) => F r.1 r.2 :=
        (Homeomorph.prodSumDistrib).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2
          ⟨by
            change Continuous fun r : (I × I) × U.space n =>
              Hom.app i (n + 1) (U.structMap n (leftTime r.1, r.2))
            fun_prop, by
            change Continuous fun r : (I × I) × V.space n =>
              Hom.app j (n + 1) (V.structMap n (rightTime r.1, r.2))
            fun_prop⟩)
      refine hc.congr fun r => ?_
      exact h.sumElim_eq _ _ (by simp [U.structMap_base, V.structMap_base, i.app_base, j.app_base])
        (Function.surjInv_eq (h.isQuotientMap n).surjective _).symm)⟩

/-- The squeeze on a point of the left summand. -/
theorem squeezeValue_inl (n : ℕ) (r : I × I) (x : U.space n) :
    h.squeezeValue n (r, Hom.app i n x) = Hom.app i (n + 1) (U.structMap n (leftTime r, x)) :=
  h.sumElim_eq (b := Sum.inl x) _ _
    (by simp [U.structMap_base, V.structMap_base, i.app_base, j.app_base])
    (Function.surjInv_eq (h.isQuotientMap n).surjective _)

/-- The squeeze on a point of the right summand. -/
theorem squeezeValue_inr (n : ℕ) (r : I × I) (y : V.space n) :
    h.squeezeValue n (r, Hom.app j n y) = Hom.app j (n + 1) (V.structMap n (rightTime r, y)) :=
  h.sumElim_eq (b := Sum.inr y) _ _
    (by simp [U.structMap_base, V.structMap_base, i.app_base, j.app_base])
    (Function.surjInv_eq (h.isQuotientMap n).surjective _)

/-- Every point of the wedge comes from one of the summands. -/
theorem exists_eq (n : ℕ) (w : W.space n) :
    (∃ x, Hom.app i n x = w) ∨ ∃ y, Hom.app j n y = w := by
  obtain ⟨x | y, rfl⟩ := (h.isQuotientMap n).surjective w
  exacts [.inl ⟨x, rfl⟩, .inr ⟨y, rfl⟩]

/-- The homotopy from the suspension of loops in the wedge to the concatenation of the suspensions
of their projections. -/
noncomputable def squeeze (k n : ℕ) :
    C(I × GenLoop (Fin k) (W.space n) (W.base n),
      GenLoop (Fin (k + 1)) (W.space (n + 1)) (W.base (n + 1))) :=
  suspendWith W W (h.squeezeValue n)
    (fun s w => by
      rcases h.exists_eq n w with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [squeezeValue_inl, leftTime_start, U.structMap_zero, i.app_base]
      · rw [squeezeValue_inr, rightTime_start, V.structMap_zero, j.app_base])
    (fun s w => by
      rcases h.exists_eq n w with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [squeezeValue_inl, leftTime_end, U.structMap_one, i.app_base]
      · rw [squeezeValue_inr, rightTime_end, V.structMap_one, j.app_base])
    (fun s t => by rw [← i.app_base n, squeezeValue_inl, U.structMap_base, i.app_base])

/-- The values of the squeezed loops. -/
@[simp]
theorem squeeze_apply (k n : ℕ) (s : I) (γ : GenLoop (Fin k) (W.space n) (W.base n))
    (y : Fin (k + 1) → I) :
    h.squeeze k n (s, γ) y = h.squeezeValue n ((s, y 0), γ fun i => y i.succ) :=
  rfl

/-- The squeezing starts at the suspension. -/
theorem squeeze_zero (k n : ℕ) (γ : GenLoop (Fin k) (W.space n) (W.base n)) :
    h.squeeze k n (0, γ) = W.suspendLoop n k γ := by
  refine GenLoop.ext _ _ fun y => ?_
  rw [squeeze_apply, suspendLoop_apply]
  rcases h.exists_eq n (γ fun i => y i.succ) with ⟨x, e⟩ | ⟨z, e⟩ <;> rw [← e]
  · rw [squeezeValue_inl, leftTime_zero, app_structMap_apply]
  · rw [squeezeValue_inr, rightTime_zero, app_structMap_apply]

/-- The first projection carries the squeezing to the moving suspension. -/
theorem loopMap_fst_squeeze (k n : ℕ) (r : I × GenLoop (Fin k) (W.space n) (W.base n)) :
    loopMap p (k + 1) (n + 1) (h.squeeze k n r) =
      reparamLoop U leftTime leftTime_start leftTime_end k n (r.1, loopMap p k n r.2) := by
  refine GenLoop.ext _ _ fun y => ?_
  obtain ⟨s, γ⟩ := r
  simp only [loopMap_apply, squeeze_apply, reparamLoop_apply]
  rcases h.exists_eq n (γ fun i => y i.succ) with ⟨x, e⟩ | ⟨z, e⟩ <;> rw [← e]
  · rw [squeezeValue_inl, h.fst_inl, h.fst_inl]
  · rw [squeezeValue_inr, h.fst_inr, h.fst_inr, U.structMap_base]

/-- The second projection carries the squeezing to the moving suspension. -/
theorem loopMap_snd_squeeze (k n : ℕ) (r : I × GenLoop (Fin k) (W.space n) (W.base n)) :
    loopMap q (k + 1) (n + 1) (h.squeeze k n r) =
      reparamLoop V rightTime rightTime_start rightTime_end k n (r.1, loopMap q k n r.2) := by
  refine GenLoop.ext _ _ fun y => ?_
  obtain ⟨s, γ⟩ := r
  simp only [loopMap_apply, squeeze_apply, reparamLoop_apply]
  rcases h.exists_eq n (γ fun i => y i.succ) with ⟨x, e⟩ | ⟨z, e⟩ <;> rw [← e]
  · rw [squeezeValue_inl, h.snd_inl, h.snd_inl, V.structMap_base]
  · rw [squeezeValue_inr, h.snd_inr, h.snd_inr]

/-- The value of the concatenation of two suspended loops at a point of the longer cube. -/
noncomputable def joinValue (i : U ⟶ W) (j : V ⟶ W) (n : ℕ) (t : I) (x : U.space n)
    (y : V.space n) : W.space (n + 1) :=
  if (t : ℝ) ≤ 1 / 2 then Hom.app i (n + 1) (U.structMap n (leftTime (1, t), x))
  else Hom.app j (n + 1) (V.structMap n (rightTime (1, t), y))

omit h in
/-- Joining is continuous. -/
theorem continuous_joinValue (i : U ⟶ W) (j : V ⟶ W) (n : ℕ) :
    Continuous fun r : I × (U.space n × V.space n) => joinValue i j n r.1 r.2.1 r.2.2 := by
  refine Continuous.if_le
    (f' := fun r : I × (U.space n × V.space n) =>
      Hom.app i (n + 1) (U.structMap n (leftTime (1, r.1), r.2.1)))
    (g' := fun r : I × (U.space n × V.space n) =>
      Hom.app j (n + 1) (V.structMap n (rightTime (1, r.1), r.2.2)))
    (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun r hr => ?_
  rw [leftTime_one_of_half_le hr.ge, rightTime_one_of_le_half hr.le, U.structMap_one,
    V.structMap_zero, i.app_base, j.app_base]

/-- The inverse after one suspension: the concatenation, in the new coordinate, of the suspensions
of a loop in each summand. -/
noncomputable def join (i : U ⟶ W) (j : V ⟶ W) (k n : ℕ) :
    C(GenLoop (Fin k) (U.space n) (U.base n) × GenLoop (Fin k) (V.space n) (V.base n),
      GenLoop (Fin (k + 1)) (W.space (n + 1)) (W.base (n + 1))) :=
  ⟨fun r => ⟨⟨fun y => joinValue i j n (y 0) (r.1 fun l => y l.succ) (r.2 fun l => y l.succ),
      (continuous_joinValue i j n).comp
        (f := fun y : Fin (k + 1) → I => (y 0, r.1 fun l => y l.succ, r.2 fun l => y l.succ))
        ((continuous_apply 0).prodMk
          ((r.1.1.continuous.comp (continuous_pi fun l => continuous_apply l.succ)).prodMk
            (r.2.1.continuous.comp (continuous_pi fun l => continuous_apply l.succ))))⟩,
    fun y ⟨l, hl⟩ => by
      change joinValue i j n (y 0) _ _ = W.base (n + 1)
      induction l using Fin.cases with
      | zero =>
        rcases hl with h | h <;> rw [h] <;> simp only [joinValue]
        · rw [if_pos (by norm_num), leftTime_start, U.structMap_zero, i.app_base]
        · rw [if_neg (by norm_num), rightTime_end, V.structMap_one, j.app_base]
      | succ l =>
        rw [show r.1 (fun l => y l.succ) = U.base n from r.1.2 _ ⟨l, hl⟩,
          show r.2 (fun l => y l.succ) = V.base n from r.2.2 _ ⟨l, hl⟩, joinValue,
          U.structMap_base, V.structMap_base, i.app_base, j.app_base, ite_self]⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ (by
      refine (continuous_joinValue i j n).comp
        (f := fun r : (GenLoop (Fin k) (U.space n) (U.base n) ×
            GenLoop (Fin k) (V.space n) (V.base n)) × (Fin (k + 1) → I) =>
          (r.2 0, r.1.1 fun l => r.2 l.succ, r.1.2 fun l => r.2 l.succ)) ?_
      exact ((continuous_apply 0).comp continuous_snd).prodMk
        ((continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_pi fun l => (continuous_apply l.succ).comp continuous_snd))).prodMk
          (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
            (continuous_pi fun l => (continuous_apply l.succ).comp continuous_snd)))))).subtype_mk
      _⟩

omit h in
/-- The values of the joined loops. -/
@[simp]
theorem join_apply (i : U ⟶ W) (j : V ⟶ W) (k n : ℕ)
    (r : GenLoop (Fin k) (U.space n) (U.base n) × GenLoop (Fin k) (V.space n) (V.base n))
    (y : Fin (k + 1) → I) :
    join i j k n r y = joinValue i j n (y 0) (r.1 fun l => y l.succ) (r.2 fun l => y l.succ) :=
  rfl

/-- The squeezing ends at the concatenation of the suspended projections. -/
theorem squeeze_one (k n : ℕ) (γ : GenLoop (Fin k) (W.space n) (W.base n)) :
    h.squeeze k n (1, γ) = join i j k n (loopMap p k n γ, loopMap q k n γ) := by
  refine GenLoop.ext _ _ fun y => ?_
  simp only [squeeze_apply, join_apply, loopMap_apply, joinValue]
  rcases h.exists_eq n (γ fun l => y l.succ) with ⟨x, e⟩ | ⟨z, e⟩ <;> rw [← e]
  · rw [squeezeValue_inl, h.fst_inl, h.snd_inl, V.structMap_base, j.app_base]
    split_ifs with ht
    · rfl
    · rw [leftTime_one_of_half_le (not_le.1 ht).le, U.structMap_one, i.app_base]
  · rw [squeezeValue_inr, h.fst_inr, h.snd_inr, U.structMap_base, i.app_base]
    split_ifs with ht
    · rw [rightTime_one_of_le_half ht, V.structMap_zero, j.app_base]
    · rfl

/-- The first projection of a concatenation is the squeezed first loop. -/
theorem loopMap_fst_join (k n : ℕ)
    (r : GenLoop (Fin k) (U.space n) (U.base n) × GenLoop (Fin k) (V.space n) (V.base n)) :
    loopMap p (k + 1) (n + 1) (join i j k n r) =
      reparamLoop U leftTime leftTime_start leftTime_end k n (1, r.1) := by
  refine GenLoop.ext _ _ fun y => ?_
  simp only [loopMap_apply, join_apply, reparamLoop_apply, joinValue]
  split_ifs with ht
  · rw [h.fst_inl]
  · rw [h.fst_inr, leftTime_one_of_half_le (not_le.1 ht).le, U.structMap_one]

/-- The second projection of a concatenation is the squeezed second loop. -/
theorem loopMap_snd_join (k n : ℕ)
    (r : GenLoop (Fin k) (U.space n) (U.base n) × GenLoop (Fin k) (V.space n) (V.base n)) :
    loopMap q (k + 1) (n + 1) (join i j k n r) =
      reparamLoop V rightTime rightTime_start rightTime_end k n (1, r.2) := by
  refine GenLoop.ext _ _ fun y => ?_
  simp only [loopMap_apply, join_apply, reparamLoop_apply, joinValue]
  split_ifs with ht
  · rw [h.snd_inl, rightTime_one_of_le_half ht, V.structMap_zero]
  · rw [h.snd_inr]

end IsWedge

end CobordismProgram.SphereGamma
