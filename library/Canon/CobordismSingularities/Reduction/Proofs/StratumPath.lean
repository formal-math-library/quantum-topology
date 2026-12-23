import Canon.CobordismSingularities.Reduction.Proofs.ConeCoord
import Canon.CobordismSingularities.Reduction.Proofs.StratumMove
import Canon.CobordismSingularities.Reduction.Proofs.StratumPart

/-!
# Strata moved along the shift of enumerated coordinates

The path to the shift along an enumeration of coordinates that misses the corner coordinates moves
a stratum to a stratum.  So it does when the enumeration starts with the first corner coordinate
and the stratum avoids its hyperplane; at the end of the path this coordinate is constant and can
be forgotten, which leaves a stratum with one corner coordinate fewer.

## Main results

* `CobordismSingularities.Reduction.isBundleStratum_path`: the path away from the corner
  coordinates.
* `CobordismSingularities.Reduction.isBundleStratum_pathPos`: the path through a positive
  coordinate.
* `CobordismSingularities.Reduction.isBundleStratum_down`: the end of the path with it forgotten.
-/

open Bundle HigherBord
open CobordismProgram.Retract (weightTime contDiff_weightTime weightTime_mem_Icc)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Reduction

variable {n j c m r l : ℕ} {B : Type} {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {K : Fin n → ℕ} {e : ℕ → ℕ}
  {I : ∀ i : Fin n, IntSimplex (K i) l}
  {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- A family symmetric in a coordinate, read in `ℝ^∞`. -/
theorem exists_negated {M : Set (Total r n l)} {x : Total r n l} (hx : x ∈ M) {p : ℕ}
    (h : ∀ hp : p < r, (Function.update x.1 ⟨p, hp⟩ (-(x.1 ⟨p, hp⟩)), x.2) ∈ M) :
    ∃ x' ∈ M, x'.2 = x.2 ∧ extendZero r x'.1 =
      Function.update (extendZero r x.1) p (-(extendZero r x.1 p)) := by
  by_cases hp : p < r
  · exact ⟨_, h hp, rfl, extendZero_update_neg x.1 ⟨p, hp⟩⟩
  · have h0 : extendZero r x.1 p = 0 := by simp [extendZero, hp]
    exact ⟨x, hx, rfl, by rw [h0, neg_zero, ← h0, Function.update_eq_self]⟩

/-- The orthant in `ℝ^r` is that of the sequences. -/
theorem forall_nonneg_extendZero_iff (v : Fin r → ℝ) (c : ℕ) :
    (∀ p < c, 0 ≤ extendZero r v p) ↔ ∀ p : Fin r, (p : ℕ) < c → 0 ≤ v p := by
  constructor
  · exact fun h p hp => by simpa [extendZero] using h p hp
  · intro h p hp
    by_cases hr : p < r
    · simpa [extendZero, hr] using h ⟨p, hr⟩ hp
    · simp [extendZero, hr]

/-- The path keeps families bounded. -/
theorem isBounded_enumPath {N : ℕ} (he : StrictMono e) (σ : PBordSimplex r N n K l)
    (T : (Fin (l + 1) → ℝ) → ℝ) (hT : ∀ s : ExtSimplex l, 0 ≤ T s.1 ∧ T s.1 ≤ 1) (c₁ : ℝ) :
    Bornology.IsBounded ((fun x : Total r n l =>
      enumCLM e he.injective r (enumDim e r) (T x.2.2.1) x.1 +
        enumOffset e (enumDim e r) (T x.2.2.1) c₁) '' σ.M) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨max (max C 0) |c₁|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hv : ∀ q, |extendZero r x.1 q| ≤ max (max C 0) |c₁| := fun q => by
    unfold extendZero
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hC _ ⟨_, hx, rfl⟩)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · simp
  refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg c₁) (le_max_right _ _))).2 fun i => ?_
  have h := congrFun (extendZero_enumCLM_add he (r := r) le_rfl (T x.2.2.1) c₁ x.1) i
  simp only [extendZero, i.2, ↓reduceDIte, Fin.eta] at h
  rw [Real.norm_eq_abs]
  exact (congrArg (|·|) h).trans_le
    (abs_enumPath_le he.injective (hT x.2.2).1 (hT x.2.2).2 (le_max_right _ _) hv i)

/-- The common part of moving a stratum along the path: the moved families. -/
theorem exists_path_family (he : StrictMono e) (w : Fin (l + 1) → ℝ) (c₁ : ℝ)
    (σ : Fin m → PBordSimplex r (n - j) n K l) (hI : ∀ β, (σ β).I = I)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) {c' : ℕ} (S : ℕ → Prop)
    (hsym : ∀ β, ∀ x ∈ (σ β).M, ∀ p, S p → ∃ x' ∈ (σ β).M, x'.2 = x.2 ∧
      enumPath e (ExtSimplex.stepTime w x.2.2) c₁ (extendZero r x'.1) =
        Function.update (enumPath e (ExtSimplex.stepTime w x.2.2) c₁ (extendZero r x.1)) p
          (-(enumPath e (ExtSimplex.stepTime w x.2.2) c₁ (extendZero r x.1) p)))
    (hcorner : ∀ β, ∀ x ∈ (σ β).M,
      (∀ p < c', 0 ≤ enumPath e (ExtSimplex.stepTime w x.2.2) c₁ (extendZero r x.1) p) ↔
        ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) :
    ∃ (N : ℕ) (τ : Fin m → PBordSimplex N (n - j) n K l),
      Pairwise (Function.onFun Disjoint fun β => (τ β).M) ∧
      ∀ β, (τ β).I = I ∧
        (∀ y ∈ (τ β).M, ∀ p : Fin N, S p → (Function.update y.1 p (-(y.1 p)), y.2) ∈ (τ β).M) ∧
        (∀ y ∈ (τ β).M, ∃ x ∈ (σ β).M, y.2 = x.2 ∧ extendZero N y.1 =
          enumPath e (ExtSimplex.stepTime w x.2.2) c₁ (extendZero r x.1)) ∧
        ∀ H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l), IsBundleGraph (σ β) c H →
          IsBundleGraph (τ β) c' (enumTriple e w c₁ '' H) := by
  have hT : ContDiff ℝ ∞ (weightTime w) := contDiff_weightTime w
  have hstep : ∀ s : ExtSimplex l, weightTime w s.1 = ExtSimplex.stepTime w s := fun s => rfl
  exact ⟨_, exists_moved_family (c := c) (c' := c') S σ hI hdisj
    (P := fun s => enumPath e (ExtSimplex.stepTime w s) c₁)
    (P₀ := fun s => enumPath e (ExtSimplex.stepTime w s) 0)
    ((contDiff_enumCLM he.injective r _).comp hT) ((contDiff_enumOffset e _ c₁).comp hT)
    (fun q => enumCLM_injective he le_rfl _)
    (fun s v => extendZero_enumCLM_add he le_rfl (weightTime w s.1) c₁ v)
    (fun s v => extendZero_enumCLM he le_rfl (weightTime w s.1) v)
    (fun β => isBounded_enumPath he (σ β) _ (fun s => weightTime_mem_Icc w s.1) c₁) hsym hcorner⟩

/-- **The path away from the corner coordinates moves a stratum to a stratum.** -/
theorem isBundleStratum_path (h : IsBundleStratum c I G) (he : StrictMono e) (hec : ∀ i, c ≤ e i)
    (w : Fin (l + 1) → ℝ) (c₁ : ℝ) : IsBundleStratum c I fun β => enumTriple e w c₁ '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  have hne : ∀ p < c, ∀ i, e i ≠ p := fun p hp i => by have := hec i; omega
  refine Exists.elim (exists_path_family (E := E) he w c₁ σ (fun β => (hσ β).1) hdisj
    (c := c) (c' := c) (· < c) (fun β x hx p hp => ?sym) fun β x _ => ?corner) fun N h => ?main
  case main =>
    obtain ⟨τ, hτd, hτ⟩ := h
    exact ⟨N, τ, hτd, fun β => ⟨(hτ β).1, (hτ β).2.1, (hτ β).2.2.2 _ (hσ β).2.2⟩⟩
  case sym =>
    obtain ⟨x', hx', h2, he'⟩ := exists_negated hx fun hpr => (hσ β).2.1 x hx ⟨p, hpr⟩ hp
    refine ⟨x', hx', h2, ?_⟩
    rw [he', enumPath_update he.injective (hne p hp), enumPath_apply_of_notMem (hne p hp)]
  case corner =>
    refine (forall_congr' fun p => ?_).trans (forall_nonneg_extendZero_iff x.1 c)
    exact imp_congr_right fun hp => by rw [enumPath_apply_of_notMem (hne p hp)]

/-- **The path through a positive first coordinate moves a stratum that avoids its hyperplane to
one.** -/
theorem isBundleStratum_pathPos (h : IsBundleStratum c I G) (hc : 0 < c)
    (hG : ∀ β, ∀ z ∈ G β, z.1.1.1 0 ≠ 0) (he : StrictMono e) (he0 : e 0 = 0)
    (hec : ∀ i, c ≤ e (i + 1)) (w : Fin (l + 1) → ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    IsBundleStratum c I fun β => enumTriple e w c₁ '' G β := by
  refine IsHalfStratum.isBundleStratum (a := 0) ?_ hc
  obtain ⟨r, σ, hdisj, hσ⟩ := isHalfStratum_of_isBundleStratum h hc hG
  have hne : ∀ p < c, p ≠ 0 → ∀ i, e i ≠ p := fun p hp hp0 i => by
    cases i with
    | zero => omega
    | succ i => have := hec i; omega
  have hpos : ∀ β, ∀ x ∈ (σ β).M,
      0 < enumPath e (ExtSimplex.stepTime w x.2.2) c₁ (extendZero r x.1) 0 := fun β x hx => by
    have h := enumPath_apply_zero_pos he.injective (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _) (t := ExtSimplex.stepTime w x.2.2) hc₁
      (v := extendZero r x.1) (by rw [he0]; exact (hσ β).2.1 x hx)
    rwa [he0] at h
  -- the symmetry in the first coordinate is restored by the double
  refine Exists.elim (exists_path_family (E := E) he w c₁ σ (fun β => (hσ β).1) hdisj
    (c := c) (c' := c) (fun p => p < c ∧ p ≠ 0) (fun β x hx p hp => ?sym) fun β x hx =>
        ?corner) fun N h => ?main
  case main =>
    obtain ⟨τ, hτd, hτ⟩ := h
    exact ⟨N, τ, hτd, fun β => ⟨(hτ β).1, fun y hy => by
      obtain ⟨x, hx, -, he'⟩ := (hτ β).2.2.1 y hy
      rw [he']
      exact hpos β x hx, fun y hy p hp hp0 => (hτ β).2.1 y hy p ⟨hp, hp0⟩,
      (hτ β).2.2.2 _ (hσ β).2.2.2⟩⟩
  case sym =>
    obtain ⟨x', hx', h2, he'⟩ :=
      exists_negated hx fun hpr => (hσ β).2.2.1 x hx ⟨p, hpr⟩ hp.1 hp.2
    refine ⟨x', hx', h2, ?_⟩
    rw [he', enumPath_update he.injective (hne p hp.1 hp.2),
      enumPath_apply_of_notMem (hne p hp.1 hp.2)]
  case corner =>
    refine (forall_congr' fun p => imp_congr_right fun hp => ?_).trans
      (forall_nonneg_extendZero_iff x.1 c)
    by_cases hp0 : p = 0
    · subst hp0
      exact iff_of_true (hpos β x hx).le ((hσ β).2.1 x hx).le
    · rw [enumPath_apply_of_notMem (hne p hp hp0)]

/-- The shift along the enumeration with the first coordinate forgotten, on graphs. -/
def downTriple {X : Type} {F : Type} {E : X → Type} {d : ℕ} (e : ℕ → ℕ) (c₁ : ℝ)
    (z : GraphInf F E d l) : GraphInf F E d l :=
  (((fun i => enumShift e c₁ z.1.1.1 (i + 1), z.1.1.2),
    (fun i => enumShift e 0 z.1.2.1 (i + 1), z.1.2.2)), z.2)

/-- **A stratum that avoids the hyperplane of the first corner coordinate is one with a corner
coordinate fewer, at the end of the path.** -/
theorem isBundleStratum_down (h : IsBundleStratum (c + 1) I G) (hG : ∀ β, ∀ z ∈ G β, z.1.1.1 0 ≠ 0)
    (he : StrictMono e) (he0 : e 0 = 0) (hec : ∀ i, c + 1 ≤ e (i + 1)) (c₁ : ℝ) :
    IsBundleStratum c I fun β => downTriple e c₁ '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := isHalfStratum_of_isBundleStratum h c.succ_pos hG
  have hne : ∀ p < c, ∀ i, e i ≠ p + 1 := fun p hp i => by
    cases i with
    | zero => omega
    | succ i => have := hec i; omega
  have hv : ∀ (v : ℕ → ℝ) (a : ℝ), (∀ q, r ≤ q → v q = 0) →
      ∀ q, enumDim e r ≤ q → enumShift e a v (q + 1) = 0 := fun v a hv q hq => by
    rw [← enumPath_one]
    exact enumPath_apply_of_le he le_rfl 1 a hv (hq.trans q.le_succ)
  let A : (Fin r → ℝ) →L[ℝ] Fin (enumDim e r) → ℝ := ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (enumDim e r + 1) => ℝ) i.succ).comp
      (enumCLM e he.injective r (enumDim e r + 1) 1)
  have hA : ∀ (v : Fin r → ℝ) (i : Fin (enumDim e r)),
      A v i = enumShift e 0 (extendZero r v) ((i : ℕ) + 1) := fun v i => by
    show enumPath e 1 0 (extendZero r v) _ = _
    rw [enumPath_one]
    rfl
  have hAi : Function.Injective A := fun v v' hvv => by
    refine extendZero_injective r (enumPath_injective he.injective 1 0 (funext fun q => ?_))
    rw [enumPath_one, enumPath_one]
    cases q with
    | zero => rw [← he0, enumShift_apply_zero he.injective, enumShift_apply_zero he.injective]
    | succ q =>
      by_cases hq : q < enumDim e r
      · rw [← hA v ⟨q, hq⟩, ← hA v' ⟨q, hq⟩, hvv]
      · rw [hv _ 0 (fun _ => extendZero_apply_of_le v) q (not_lt.1 hq),
          hv _ 0 (fun _ => extendZero_apply_of_le v') q (not_lt.1 hq)]
  have hadd : ∀ v : ℕ → ℝ, ∀ q, enumShift e c₁ v q = enumShift e 0 v q + enumShift e c₁ 0 q :=
    fun v q => by
      conv_lhs => rw [← zero_add v, enumShift_add he.injective]
      exact add_comm _ _
  have hP₀ : ∀ v : Fin r → ℝ, extendZero (enumDim e r) (A v) =
      fun i => enumShift e 0 (extendZero r v) (i + 1) := fun v => by
    rw [show A v = fun i : Fin (enumDim e r) => enumShift e 0 (extendZero r v) ((i : ℕ) + 1) from
      funext (hA v)]
    exact extendZero_restrict (v := fun i => enumShift e 0 (extendZero r v) (i + 1))
      (hv _ 0 fun _ => extendZero_apply_of_le v)
  have hP : ∀ v : Fin r → ℝ,
      extendZero (enumDim e r) (A v + fun i : Fin (enumDim e r) => enumShift e c₁ 0 ((i : ℕ) + 1)) =
        fun i => enumShift e c₁ (extendZero r v) (i + 1) := fun v => by
    rw [show (A v + fun i : Fin (enumDim e r) => enumShift e c₁ 0 ((i : ℕ) + 1)) =
      fun i : Fin (enumDim e r) => enumShift e c₁ (extendZero r v) ((i : ℕ) + 1) from
        funext fun i => by rw [Pi.add_apply, hA, ← hadd]]
    exact extendZero_restrict (v := fun i => enumShift e c₁ (extendZero r v) (i + 1))
      (hv _ c₁ fun _ => extendZero_apply_of_le v)
  refine Exists.elim (exists_moved_family (E := E) (c := c + 1) (c' := c) (· < c) σ
    (fun β => (hσ β).1) hdisj
    (P := fun _ v i => enumShift e c₁ v (i + 1)) (P₀ := fun _ v i => enumShift e 0 v (i + 1))
    (A := fun _ => A) (b := fun _ i => enumShift e c₁ 0 ((i : ℕ) + 1))
    contDiff_const contDiff_const (fun _ => hAi) (fun _ v => hP v) (fun _ v => hP₀ v)
    (fun β => ((A.lipschitz.isBounded_image (σ β).isBounded).add
      Bornology.isBounded_singleton (t := {fun i : Fin (enumDim e r) =>
        enumShift e c₁ 0 ((i : ℕ) + 1)})).subset (by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, rfl, rfl⟩))
    (fun β x hx p hp => ?sym) fun β x hx => ?corner) fun τ h => ?main
  case main =>
    obtain ⟨hτd, hτ⟩ := h
    exact ⟨_, τ, hτd, fun β => ⟨(hτ β).1, (hτ β).2.1, (hτ β).2.2.2 _ (hσ β).2.2.2⟩⟩
  case sym =>
    obtain ⟨x', hx', h2, he'⟩ := exists_negated (p := p + 1) hx fun hpr =>
      (hσ β).2.2.1 x hx ⟨p + 1, hpr⟩ (Nat.succ_lt_succ hp) p.succ_ne_zero
    refine ⟨x', hx', h2, funext fun i => ?_⟩
    rw [he', enumShift_update he.injective (hne p hp)]
    by_cases hi : i = p
    · subst hi
      rw [Function.update_self, Function.update_self, enumShift_apply_of_notMem (hne i hp)]
    · rw [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (Nat.succ_injective h))]
  case corner =>
    refine Iff.trans ?_ (forall_nonneg_extendZero_iff x.1 (c + 1))
    constructor
    · intro hh p hp
      cases p with
      | zero => exact ((hσ β).2.1 x hx).le
      | succ p =>
        have h := hh p (Nat.lt_of_succ_lt_succ hp)
        rwa [enumShift_apply_of_notMem (hne p (Nat.lt_of_succ_lt_succ hp))] at h
    · intro hh p hp
      rw [enumShift_apply_of_notMem (hne p hp)]
      exact hh (p + 1) (Nat.succ_lt_succ hp)

end CobordismSingularities.Reduction
