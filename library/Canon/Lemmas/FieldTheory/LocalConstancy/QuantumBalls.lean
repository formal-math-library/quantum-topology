/-
Quantum observables of a topological theory on nested balls.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.Homogeneous
import Canon.Lemmas.FieldTheory.LocalConstancy.QuantumAction

/-!
# Quantum observables on nested balls

When the linear functionals are constant on balls, an element of the larger of two balls whose
differential comes from the smaller is the sum of one from the smaller and a differential: the
coefficients are corrected one rank after another, and such corrections stabilise in each
coefficient.

## Main results

* `BVTheory.Quantisation.exists_extend_add_d_eq`: the correction.
* `BVTheory.Quantisation.isLocallyConstantOnBalls_of_linear`: the quantum observables are as
  constant on balls as the linear functionals.
* `BVTheory.Quantisation.isLocallyConstantOnBalls`: the quantum observables of a topological
  theory are locally constant on balls.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory TopologicalSpace Set Function PrefactorizationAlgebra

noncomputable section

namespace BVTheory.Quantisation

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  (I : Quantisation G)
  {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}

/-- **An element whose differential is already shrunk.** -/
theorem exists_extend_add_d_eq (hF : I.IsObservablesAlgebra F e mul d)
    (h : IsConstantOnBalls T.differential)
    (hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K)
    (hsmall : ∀ W : Set (Fin 2 → EuclideanSpace ℝ (Fin n)), IsDiagonalNhd W →
      ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hlift : ∀ (a : ℕ × ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (p : ℤ), IsOpen U →
      ∀ g ∈ observableTerms T.bundle a.2 U p, ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧
        (∀ b, seriesRank b < seriesRank a → O b = 0) ∧ ∀ Φ, O a Φ = g)
    (hconst : ∀ (a : ℕ × ℕ) (p : ℤ) (O : QuantumSeries G), I.IsObservable univ p O.family →
      (∀ b, seriesRank b < seriesRank a → O b = 0) → ∀ Φ Ψ, O a Φ = O a Ψ)
    (hlimit : ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (p : ℤ), IsOpen U →
      ∀ (O : QuantumSeries G) (Os : ℕ → QuantumSeries G), (∀ N, I.IsObservable U p (Os N).family) →
        (∀ a N, seriesRank a < N → O a = Os N a) → I.IsObservable U p O.family)
    {B B' : Opens (EuclideanSpace ℝ (Fin n))} {c c' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ}
    (hB : (B : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball c r)
    (hB' : (B' : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball c' r') (hr : 0 < r) (hr' : 0 < r')
    (hle : B ≤ B') (p : ℤ) (x : (F.obj B).X (p + 1 + 1)) (y : (F.obj B').X (p + 1))
    (hxy : (F.obj B').d (p + 1) (p + 1 + 1) y = (F.extend hle).f (p + 1 + 1) x) :
    ∃ (P : (F.obj B').X p) (L : (F.obj B).X (p + 1)),
      (F.extend hle).f (p + 1) L + (F.obj B').d p (p + 1) P = y := by
  classical
  obtain ⟨Φ₁, -⟩ := hsmall univ ⟨isOpen_univ, fun _ => trivial⟩
  have hmem := fun U q a => I.isObservable_elements hF U q a
  have hsubc : ∀ U q (u v : (F.obj U).X q) b, e U q (u - v) b = e U q u b - e U q v b :=
    fun U q u v b => by rw [map_sub]; rfl
  have haddc : ∀ U q (u v : (F.obj U).X q) b, e U q (u + v) b = e U q u b + e U q v b :=
    fun U q u v b => by rw [map_add]; rfl
  have hextc : ∀ q (u : (F.obj B).X q) b, e B' q ((F.extend hle).f q u) b = e B q u b :=
    fun q u b => by rw [hF.map_extend]
  have hterm : ∀ U q (u : (F.obj U).X q) a, (∀ b, seriesRank b < seriesRank a → e U q u b = 0) →
      e U q u a Φ₁ ∈ observableTerms T.bundle a.2 U q := fun U q u a hu =>
    I.coeff_mem_observableTerms_of_forall_eq (hmem U q u)
      (hconst a q _ ((hmem U q u).mono isOpen_univ (subset_univ _)) hu) Φ₁
  have hlead : ∀ U q (u : (F.obj U).X q) a, (∀ b, seriesRank b < seriesRank a → e U q u b = 0) →
      ∀ Φ, e U (q + 1) ((F.obj U).d q (q + 1) u) a Φ =
        opDerivationSmooth T.differential (e U q u a Φ) := fun U q u a hu =>
    I.differential_leading (hmem U q u) (hmem U (q + 1) _)
      (I.isObservableDifferential_elements hF U q u) hu
  have hkeep : ∀ U q (u : (F.obj U).X q) N, (∀ b, seriesRank b < N → e U q u b = 0) →
      ∀ b, seriesRank b < N → e U (q + 1) ((F.obj U).d q (q + 1) u) b = 0 := fun U q u N hu b hb =>
    I.differential_eq_zero (hmem U q u) (hmem U (q + 1) _)
      (I.isObservableDifferential_elements hF U q u) hu hb
  let R : (F.obj B').X p → (F.obj B).X (p + 1) → (F.obj B').X (p + 1) := fun P L =>
    y - (F.obj B').d p (p + 1) P - (F.extend hle).f (p + 1) L
  let Inv : ℕ → (F.obj B').X p → (F.obj B).X (p + 1) → Prop := fun N P L =>
    ∀ b, seriesRank b < N → e B' (p + 1) (R P L) b = 0
  have hzero : Inv 0 0 0 := fun b hb => absurd hb (by omega)
  have hstep : ∀ N P L, Inv N P L → ∃ P' L', Inv (N + 1) P' L' ∧
      ∀ b, seriesRank b < N → e B' p P' b = e B' p P b ∧ e B (p + 1) L' b = e B (p + 1) L b := by
    intro N P L hinv
    by_cases hN : ∃ a, seriesRank a = N
    swap
    · exact ⟨P, L, fun b hb => hinv b (lt_of_le_of_ne (Nat.lt_succ_iff.1 hb)
        fun hb' => hN ⟨b, hb'⟩), fun b _ => ⟨rfl, rfl⟩⟩
    obtain ⟨a, rfl⟩ := hN
    -- the differential of the remainder comes from the smaller ball
    have hdR : (F.obj B').d (p + 1) (p + 1 + 1) (R P L) =
        (F.extend hle).f (p + 1 + 1) (x - (F.obj B).d (p + 1) (p + 1 + 1) L) := by
      rw [map_sub, map_sub, map_sub, hxy, CochainComplex.f_d_apply,
        ← CategoryTheory.ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
      exact congrArg₂ (· - ·) (sub_zero _) rfl
    set u := x - (F.obj B).d (p + 1) (p + 1 + 1) L
    have hu : ∀ b, e B (p + 1 + 1) u b =
        e B' (p + 1 + 1) ((F.obj B').d (p + 1) (p + 1 + 1) (R P L)) b := fun b => by
      rw [hdR, hextc]
    have hQ : opDerivationSmooth T.differential (e B' (p + 1) (R P L) a Φ₁) ∈
        observableTerms T.bundle a.2 (Metric.ball c r) (p + 1 + 1) := by
      rw [← hlead B' (p + 1) (R P L) a hinv, ← hu, ← hB]
      exact hterm B (p + 1 + 1) u a fun b hb => by
        rw [hu]
        exact hkeep B' (p + 1) (R P L) _ hinv b hb
    have hsub : Metric.ball c r ⊆ Metric.ball c' r' := hB ▸ hB' ▸ hle
    obtain ⟨g, hg, hge⟩ := h.exists_sub_mem_observableTerms T.isEllipticComplex.isFieldOperator
      T.isEllipticComplex.apply_apply hr hr' hsub rfl (hB' ▸ hterm B' (p + 1) (R P L) a hinv) hQ
    rw [← hB'] at hg
    rw [← hB] at hge
    obtain ⟨OP, hOP, hP0, hP1⟩ := hlift a B' p B'.isOpen g hg
    obtain ⟨OL, hOL, hL0, hL1⟩ := hlift a B (p + 1) B.isOpen _ hge
    obtain ⟨P₁, rfl⟩ := (hF.range_eq B' p).superset hOP
    obtain ⟨L₁, rfl⟩ := (hF.range_eq B (p + 1)).superset hOL
    refine ⟨P + P₁, L + L₁, fun b hb => ?_, fun b hb =>
      ⟨by rw [haddc, hP0 b hb, add_zero], by rw [haddc, hL0 b hb, add_zero]⟩⟩
    have hR : R (P + P₁) (L + L₁) =
        R P L - (F.obj B').d p (p + 1) P₁ - (F.extend hle).f (p + 1) L₁ := by
      simp only [R, map_add]
      abel
    rw [hR, hsubc, hsubc, hextc]
    rcases (Nat.lt_succ_iff.1 hb).lt_or_eq with hb | hb
    · rw [hinv b hb, hkeep B' p P₁ _ hP0 b hb, hL0 b hb, sub_zero, sub_zero]
    · obtain rfl := seriesRank_injective hb
      funext Φ
      show e B' (p + 1) (R P L) b Φ - e B' (p + 1) ((F.obj B').d p (p + 1) P₁) b Φ -
        e B (p + 1) L₁ b Φ = 0
      rw [hlead B' p P₁ b hP0, hP1, hL1,
        hconst b (p + 1) _ ((hmem B' _ _).mono isOpen_univ (subset_univ _)) hinv Φ Φ₁]
      exact sub_self _
  choose nP nL hnext hold using hstep
  let seq : (N : ℕ) → {P : (F.obj B').X p × (F.obj B).X (p + 1) // Inv N P.1 P.2} := fun N =>
    Nat.rec ⟨(0, 0), hzero⟩
      (fun N P => ⟨(nP N P.1.1 P.1.2 P.2, nL N P.1.1 P.1.2 P.2), hnext N P.1.1 P.1.2 P.2⟩) N
  have hseq : ∀ b N, seriesRank b < N →
      e B' p (seq (seriesRank b + 1)).1.1 b = e B' p (seq N).1.1 b ∧
        e B (p + 1) (seq (seriesRank b + 1)).1.2 b = e B (p + 1) (seq N).1.2 b := fun b N hb => by
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
      · obtain ⟨h1, h2⟩ := hold N (seq N).1.1 (seq N).1.2 (seq N).2 b hb
        exact ⟨(ih hb).1.trans h1.symm, (ih hb).2.trans h2.symm⟩
      · exact ⟨rfl, rfl⟩
  -- the limits
  obtain ⟨P, hP⟩ := (hF.range_eq B' p).superset
    (hlimit B' p B'.isOpen (fun b => e B' p (seq (seriesRank b + 1)).1.1 b)
      (fun N => e B' p (seq N).1.1) (fun N => hmem B' p _) fun b N hb => (hseq b N hb).1)
  obtain ⟨L, hL⟩ := (hF.range_eq B (p + 1)).superset
    (hlimit B (p + 1) B.isOpen (fun b => e B (p + 1) (seq (seriesRank b + 1)).1.2 b)
      (fun N => e B (p + 1) (seq N).1.2) (fun N => hmem B (p + 1) _) fun b N hb => (hseq b N hb).2)
  refine ⟨P, L, ?_⟩
  have hR : R P L = 0 := hF.injective B' (p + 1) <| funext fun b => by
    have hPN : ∀ b', seriesRank b' < seriesRank b + 1 →
        e B' p (P - (seq (seriesRank b + 1)).1.1) b' = 0 := fun b' hb' => by
      rw [hsubc, congrFun hP b']
      exact sub_eq_zero.2 (hseq b' _ hb').1
    have hLN : e B (p + 1) (L - (seq (seriesRank b + 1)).1.2) b = 0 := by
      rw [hsubc, congrFun hL b]
      exact sub_self _
    have hR' : R P L = R (seq (seriesRank b + 1)).1.1 (seq (seriesRank b + 1)).1.2 -
        (F.obj B').d p (p + 1) (P - (seq (seriesRank b + 1)).1.1) -
        (F.extend hle).f (p + 1) (L - (seq (seriesRank b + 1)).1.2) := by
      simp only [R, map_sub]
      abel
    rw [hR', hsubc, hsubc, hextc, (seq (seriesRank b + 1)).2 b (Nat.lt_succ_self _),
      hkeep B' p _ _ hPN b (Nat.lt_succ_self _), hLN, map_zero]
    simp only [sub_zero]
    rfl
  rw [← sub_eq_zero]
  have hfin : (F.extend hle).f (p + 1) L + (F.obj B').d p (p + 1) P - y = -R P L := by
    simp only [R]
    abel
  exact hfin.trans (by rw [hR, neg_zero])

variable (hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K)
  (hsmall : ∀ W : Set (Fin 2 → EuclideanSpace ℝ (Fin n)), IsDiagonalNhd W →
    ∃ Φ : Parametrix G, Φ.IsWithin W)
  (hlift : ∀ (a : ℕ × ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (p : ℤ), IsOpen U →
    ∀ g ∈ observableTerms T.bundle a.2 U p, ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧
      (∀ b, seriesRank b < seriesRank a → O b = 0) ∧ ∀ Φ, O a Φ = g)
  (hconst : ∀ (a : ℕ × ℕ) (p : ℤ) (O : QuantumSeries G), I.IsObservable univ p O.family →
    (∀ b, seriesRank b < seriesRank a → O b = 0) → ∀ Φ Ψ, O a Φ = O a Ψ)
  (hlimit : ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (p : ℤ), IsOpen U →
    ∀ (O : QuantumSeries G) (Os : ℕ → QuantumSeries G), (∀ N, I.IsObservable U p (Os N).family) →
      (∀ a N, seriesRank a < N → O a = Os N a) → I.IsObservable U p O.family)
include hK hsmall hlift hconst hlimit

/-- **The quantum observables are locally constant on balls when the linear functionals are**, given
the regularised kernels, parametrices near the diagonal, observables with a prescribed first
coefficient, its independence of the scale and limits of observables that stabilise in each
coefficient. -/
theorem isLocallyConstantOnBalls_of_linear (hF : I.IsObservablesAlgebra F e mul d)
    (hA : IsConstantOnBalls T.differential) : F.IsLocallyConstantOnBalls := by
  intro c c' r r' hr hr' hle
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro k m l o hkm hml hlo x y hx hxy
  subst hkm hml hlo
  obtain ⟨P, L, hPL⟩ := I.exists_extend_add_d_eq hF hA hK hsmall hlift hconst hlimit rfl rfl hr hr'
    hle k (-x) y (by rw [map_neg]; exact eq_neg_of_add_eq_zero_right hxy)
  refine ⟨L, P, ?_, hPL⟩
  have hinj : ∀ a b, (F.extend hle).f (k + 1 + 1) a = (F.extend hle).f (k + 1 + 1) b → a = b :=
    fun a b hab => hF.injective _ _ (by rw [← hF.map_extend hle, hab, hF.map_extend])
  refine hinj _ _ ?_
  rw [← CochainComplex.f_d_apply, map_neg, eq_sub_of_add_eq hPL, map_sub,
    ← CategoryTheory.ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
  exact (sub_zero _).trans (eq_neg_of_add_eq_zero_right hxy)

/-- **Quantum observables of a topological theory are locally constant on balls**, given the
same. -/
theorem isLocallyConstantOnBalls (hF : I.IsObservablesAlgebra F e mul d)
    {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction probe) (H : τ.TrivialisingHomotopy)
    (hprobe : ∀ (p : ℤ) (q : ObservableProbe G ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)),
      (fun a => q.eval (e ⊤ p a)) ∈ probe ⊤ p)
    (htr : ∀ (k : ℕ) x U V (h : translateOpens x U = V) p a,
      (∀ i j, 2 * i + j < k → e U p a (i, j) = 0) →
        ∀ i j, 2 * i + j < k → e V p ((τ.translate h).f p a) (i, j) = 0)
    (hη : ∀ (k : ℕ) l U p q (h : p + -1 = q) a,
      (∀ i j, 2 * i + j < k → e U p a (i, j) = 0) →
        ∀ i j, 2 * i + j < k → e U q ((H.η l).app U h a) (i, j) = 0) :
    F.IsLocallyConstantOnBalls := by
  obtain ⟨A, η, hA⟩ := I.exists_isTrivialisedAction hF τ H hprobe htr hη hK hsmall hlift hconst
  exact I.isLocallyConstantOnBalls_of_linear hK hsmall hlift hconst hlimit hF
    (hA.isConstantOnBalls T.isEllipticComplex.apply_apply)

end BVTheory.Quantisation
