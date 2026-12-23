import Canon.HigherCat.ExtendedSingular
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscReaches
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscs.Reading
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Scaling the tilts of round discs

A continuous pair near a smooth one turns to a smooth one in its planes.  So the tilts of a family
of round discs may be scaled smoothly, and scaling them to zero deforms the round discs onto those
without tilt.

## Main definitions

* `CobordismProgram.RoundDiscs.flatDiscs E`: the round discs without tilt.
* `CobordismProgram.RoundDiscs.flatten E`: the retraction onto them.

## Main results

* `CobordismProgram.RoundDiscs.isWeakEquivalence_flatDiscs_le`: their inclusion is a weak
  equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Bundle
open HigherBord HigherCat
open scoped Matrix ContDiff

noncomputable section

namespace CobordismProgram.RoundDiscs

variable {l N : ℕ}

/-- The part of a vector along the plane of an orthonormal pair. -/
def planePart (y : Fin N → ℝ) (V : Fin 2 → Fin N → ℝ) : Fin N → ℝ :=
  (y ⬝ᵥ V 0) • V 0 + (y ⬝ᵥ V 1) • V 1

/-- Padding by zeros as a continuous linear map. -/
def pad (r N : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i => if h : (i : ℕ) < r then ContinuousLinearMap.proj ⟨i, h⟩ else 0

/-- A padded vector is the same vector of `ℝ^∞`. -/
theorem extendZero_pad {r : ℕ} (hN : r ≤ N) (u : Fin r → ℝ) :
    extendZero N (pad r N u) = extendZero r u := by
  funext i
  by_cases hi : i < r
  · simp [extendZero, pad, hi, lt_of_lt_of_le hi hN]
  · by_cases hi' : i < N <;> simp [extendZero, pad, hi, hi']

/-- Products with a padded vector. -/
theorem dot_pad {r : ℕ} (hN : r ≤ N) (y : Fin N → ℝ) (u : Fin r → ℝ) :
    y ⬝ᵥ pad r N u = (fun i => y (Fin.castLE hN i)) ⬝ᵥ u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  simp [dotProduct, Fin.sum_univ_add, pad]
  rfl

/-- **A continuous pair turns to a smooth one in its planes**, where it is orthonormal. -/
theorem exists_turn {W : ExtSimplex l → Fin 2 → Fin N → ℝ} (hW : Continuous W)
    {S : Set (ExtSimplex l)} (hS : ∀ s ∈ S, IsOrthPair (W s)) :
    ∃ (T : ExtSimplex l → Fin 2 → Fin 2 → ℝ) (a : ExtSimplex l → Fin 2 → Fin N → ℝ),
      Continuous T ∧ (∀ s, IsOrthPair (T s)) ∧ ExtSimplex.IsSmooth a ∧ ∀ s ∈ S,
        IsStraightenable (fun j => planePart (a s j) (W s)) ∧
          turn (T s) (W s) = straighten fun j => planePart (a s j) (W s) := by
  have hε : (0 : ℝ) < 1 / (4 * (N + 1)) := by positivity
  obtain ⟨a, ha, hd⟩ := exists_isSmooth_dist_lt hW hε
  let M : ExtSimplex l → Fin 2 → Fin 2 → ℝ := fun s j i => a s j ⬝ᵥ W s i
  let M' : ExtSimplex l → Fin 2 → Fin 2 → ℝ := fun s j i =>
    max ((if j = i then 1 else 0) - 1 / 4) (min ((if j = i then 1 else 0) + 1 / 4) (M s j i))
  have hM' : ∀ s j i, |M' s j i - if j = i then 1 else 0| ≤ 1 / 4 := fun s j i => by
    have hlo := le_max_left ((if j = i then (1 : ℝ) else 0) - 1 / 4)
      (min ((if j = i then 1 else 0) + 1 / 4) (M s j i))
    have hhi : M' s j i ≤ (if j = i then (1 : ℝ) else 0) + 1 / 4 :=
      max_le (by linarith) (min_le_left _ _)
    rw [abs_le]
    constructor <;> linarith
  have hT : ∀ s, IsStraightenable (M' s) := fun s => isStraightenable_of_near (hM' s)
  have hMc : Continuous M := by
    have := continuous_of_isSmooth ha
    unfold M dotProduct
    fun_prop
  have hTc : Continuous fun s => straighten (M' s) := by
    have hM'c : Continuous M' := by
      unfold M'
      fun_prop
    exact continuous_iff_continuousAt.2 fun s =>
      (contDiffAt_straighten (hT s)).continuousAt.comp hM'c.continuousAt
  refine ⟨fun s => straighten (M' s), a, hTc, fun s => isOrthPair_straighten (hT s), ha,
    fun s hs => ?_⟩
  have e : M' s = M s := funext fun j => funext fun i => by
    have h : |M s j i - if j = i then 1 else 0| ≤ 1 / 4 := by
      have h1 : M s j i - (if j = i then 1 else 0) = (a s j - W s j) ⬝ᵥ W s i := by
        rw [sub_dotProduct, hS s hs j i]
      rw [h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ => (1 / (4 * (N + 1)) : ℝ)) fun r _ => ?_).trans ?_)
      · rw [abs_mul, ← mul_one (1 / (4 * ((N : ℝ) + 1)))]
        refine mul_le_mul ?_ ((hS s hs).abs_le_one i r) (abs_nonneg _) hε.le
        exact ((norm_le_pi_norm ((a s - W s) j) r).trans (norm_le_pi_norm (a s - W s) j)).trans
          ((dist_eq_norm _ _).symm.le.trans (hd s).le)
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
    obtain ⟨h1, h2⟩ := abs_le.1 h
    show max _ (min _ _) = _
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨show IsStraightenable (turn (M s) (W s)) from ?_, ?_⟩
  · rw [← e]
    exact (hT s).turn (hS s hs)
  show turn (straighten (M' s)) (W s) = straighten (turn (M s) (W s))
  rw [e, straighten_turn (hS s hs)]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {k : Fin 2 → ℕ} {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}

/-- Turned continuous frames are continuous. -/
theorem continuous_turn_frame {g : C(ExtSimplex l, X)} {b : ∀ s, Fin 2 → E (g s)}
    (hb : ∀ i, Continuous fun s => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g s) (b s i))
    {T : ExtSimplex l → Fin 2 → Fin 2 → ℝ} (hT : Continuous T) (j : Fin 2) :
    Continuous fun s => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g s) (turn (T s) (b s) j) := by
  have := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin 2)) (E := E)
    (Finset.univ : Finset (Fin 2)) (f := g) g.continuous (c := fun i s => T s j i)
    (v := fun i s => b s i)
    (fun i _ => (continuous_apply i).comp ((continuous_apply j).comp hT)) (fun i _ => hb i)
  exact this.congr fun s => congrArg (TotalSpace.mk (g s)) (Fin.sum_univ_two _)

/-- **Orthonormal frames exist along a map of an extended simplex.** -/
theorem exists_frames [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (g : C(ExtSimplex l, X)) :
    ∃ b : ∀ s, Fin 2 → E (g s), (∀ s, Orthonormal ℝ (b s)) ∧
      ∀ i, Continuous fun s => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g s) (b s i) := by
  obtain ⟨β, hβ⟩ := CobordismLow.exists_extSimplex_lift (fun x =>
    let ⟨e, he, _⟩ := OrthonormalFrameB.isPrincipalBundle_proj (n := 2) (E := E) x
    ⟨e, he⟩) g
  obtain rfl : (⟨fun s => (β s).proj, OrthonormalFrameB.continuous_proj.comp β.continuous⟩ :
      C(ExtSimplex l, X)) = g := ContinuousMap.ext hβ
  exact ⟨fun s i => (β s).basis i, fun s => (β s).basis.orthonormal,
    fun i => (OrthonormalFrameB.continuous_basis_apply i).comp β.continuous⟩

/-- **Continuous vectors and tilts with smooth planes along frames**, in all large spaces. -/
theorem exists_reading (hp : IsRoundDiscFamily E p.1.1 (p.1.2 0)) :
    ∃ r, ∀ N, r ≤ N → ∀ (g : C(ExtSimplex l, X)),
      (∀ s v c x (b : Fin 2 → E x), IsDiscAt (p.1.2 0) s v c x b → g s = x) →
      ∀ b : ∀ s, Fin 2 → E (g s), (∀ s, Orthonormal ℝ (b s)) →
      (∀ i, Continuous fun s => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g s) (b s i)) →
      ∃ (V : ExtSimplex l → Fin 2 → Fin N → ℝ) (C : ExtSimplex l → Fin 2 → ℝ),
        (∀ s, IsOrthPair (V s)) ∧ Continuous V ∧ Continuous C ∧
        (∀ s, IsDiscAt (p.1.2 0) s (fun i => extendZero N (V s i)) (C s) (g s) (b s)) ∧
        (∀ y, ExtSimplex.IsSmooth y → ExtSimplex.IsSmooth fun s => planePart (y s) (V s)) ∧
        ExtSimplex.IsSmooth fun s => C s 0 • V s 0 + C s 1 • V s 1 := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, -, hG⟩ := hr 0
  refine ⟨r, fun N hN g hg b hb hbc => ?_⟩
  have hd : ∀ s, ∃ (V : Fin 2 → Fin r → ℝ) (c : Fin 2 → ℝ), IsOrthPair V ∧
      IsDiscAt σ.graphInf s (fun i => extendZero r (V i)) c (g s) (b s) := fun s => by
    obtain ⟨v, c, x, b', hd⟩ : ∃ v c x, ∃ b : Fin 2 → E x, IsDiscAt σ.graphInf s v c x b :=
      hG ▸ hp.2 s
    obtain rfl : g s = x := hg s v c x b' (hG ▸ hd)
    obtain ⟨T, -, -, hd'⟩ := hd.exists_change (hb s)
    obtain ⟨V, hV, e⟩ := exists_pair σ hd'
    exact ⟨V, _, hV, e ▸ hd'⟩
  choose V C hV hd using hd
  obtain ⟨hVc, hCc⟩ := continuous_pair g hbc hd
  obtain ⟨hP, hu⟩ := isSmooth_plane (σ := σ) hV fun s w hw => (exists_vertical (hd s) hw 0).1
  have hpad : ∀ s, IsOrthPair fun i => pad r N (V s i) := fun s =>
    isOrthPair_of_isOrthonormalPair (by simpa only [extendZero_pad hN] using (hd s).1)
  refine ⟨fun s i => pad r N (V s i), C, hpad,
    continuous_pi fun i => (pad r N).continuous.comp ((continuous_apply i).comp hVc), hCc,
    fun s => ?_, fun y hy => ?_, ?_⟩
  · simpa only [extendZero_pad hN, hG] using hd s
  · obtain ⟨Y, hY, hYy⟩ := hy
    obtain ⟨P, hP, hPV⟩ := hP
    refine ⟨fun x => pad r N (∑ i : Fin r, Y x (Fin.castLE hN i) • P x i),
      (pad r N).contDiff.comp (ContDiff.sum fun i _ =>
        ((contDiff_apply ℝ ℝ _).comp hY).smul ((contDiff_apply ℝ _ i).comp hP)), fun s => ?_⟩
    simp only [planePart, dot_pad hN, ← map_smul, ← map_add]
    refine congrArg _ ?_
    simp only [hYy, hPV, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
      dotProduct]
  · refine ⟨fun x => pad r N (hu.choose x), (pad r N).contDiff.comp hu.choose_spec.1, fun s => ?_⟩
    simp [hu.choose_spec.2 s]

/-- Turning respects scaling. -/
theorem turn_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (T : Fin 2 → Fin 2 → ℝ) (t : ℝ)
    (v : Fin 2 → M) : turn T (t • v) = t • turn T v := by
  funext i
  simp [turn, smul_add, smul_smul, mul_comm]

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- **Tilts scale** smoothly. -/
theorem exists_scaled (hp : IsRoundDiscFamily E p.1.1 (p.1.2 0)) (hk : ∀ i, 1 ≤ k i)
    {ψ : ExtSimplex l → ℝ} (hψ : ExtSimplex.IsSmooth ψ) (h01 : ∀ s, ψ s ∈ Icc (0 : ℝ) 1) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l,
      IsRoundDiscFamily E q.1.1 (q.1.2 0) ∧ ∀ s v c x (b : Fin 2 → E x),
        IsDiscAt (p.1.2 0) s v c x b → IsDiscAt (q.1.2 0) s v (ψ s • c) x b := by
  obtain ⟨g, hg⟩ := exists_basePoints hp
  obtain ⟨b, hb, hbc⟩ := exists_frames (E := E) g
  obtain ⟨r, hr⟩ := exists_reading hp
  obtain ⟨V, C, hV, hVc, -, hd, hP, hu⟩ := hr r le_rfl g hg b hb hbc
  obtain ⟨T, a, hTc, hT, ha, hTa⟩ := exists_turn hVc (S := univ) fun s _ => hV s
  have hUs : ExtSimplex.IsSmooth fun s => turn (T s) (V s) := by
    have e : (fun s => turn (T s) (V s)) = fun s => straighten fun j => planePart (a s j) (V s) :=
      funext fun s => (hTa s trivial).2
    rw [e]
    refine isSmooth_comp ?_ fun s => contDiffAt_straighten (hTa s trivial).1
    obtain ⟨A, hA, hAa⟩ := ha
    exact isSmooth_of_contDiff_coordInv (contDiff_pi.2 fun j => contDiff_coordInv
      (hP (fun s => a s j) ⟨fun x => A x j, (contDiff_apply ℝ _ j).comp hA,
        fun s => congrFun (hAa s) j⟩))
  let D : ExtSimplex l → Fin 2 → ℝ := fun s => ψ s • turn (T s) (C s)
  have hDs : ExtSimplex.IsSmooth D := by
    have h : ExtSimplex.IsSmooth fun s => ψ s • fun i =>
        (C s 0 • V s 0 + C s 1 • V s 1) ⬝ᵥ turn (T s) (V s) i := hψ.smul (isSmooth_comp
      (φ := fun x : (Fin r → ℝ) × (Fin 2 → Fin r → ℝ) => fun i => x.1 ⬝ᵥ x.2 i)
      (isSmooth_prod hu hUs) fun s => ContDiff.contDiffAt (by unfold dotProduct; fun_prop))
    refine (congrArg ExtSimplex.IsSmooth (funext fun s => ?_)).mp h
    refine congrArg (ψ s • ·) (funext fun i => ?_)
    refine ((hV s).dot_combination (C s) (T s i)).trans ?_
    simp [turn, dotProduct, Fin.sum_univ_two, mul_comm]
  have hDb : ∀ s, D s 0 ^ 2 + D s 1 ^ 2 ≤ 1 := fun s => by
    refine le_trans (le_of_eq (?_ : _ = ψ s ^ 2 *
      (turn (T s) (C s) 0 ^ 2 + turn (T s) (C s) 1 ^ 2))) ?_
    · simp [D]
      ring
    · exact mul_le_one₀ (pow_le_one₀ (h01 s).1 (h01 s).2) (by positivity) ((hd s).turn (hT s)).2.1
  obtain ⟨q, hq, hqd⟩ := exists_disc (fun s => (hV s).turn (hT s)) hUs hDs hDb hk g
    (fun s => turn (T s) (b s)) (fun s => orthonormal_turn (hb s) (hT s))
    (continuous_turn_frame hbc hTc)
  refine ⟨q, hq, fun s v c x b' hdb => ?_⟩
  have h0 : IsDiscAt (q.1.2 0) s (fun i => extendZero r (V s i)) (ψ s • C s) (g s) (b s) := by
    have := (hqd s).turn (hT s).transpose
    simpa only [← turn_extendZero, turn_smul, turn_transpose_turn (hT s), D] using this
  obtain rfl : g s = x := hg s v c x b' hdb
  obtain ⟨T', hT', he, hd'⟩ := (hd s).exists_change hdb.2.2.1
  obtain ⟨rfl, rfl⟩ := hdb.unique hd'
  rw [← turn_smul, ← he]
  exact h0.turn hT'

variable (E)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The round discs without tilt. -/
def flatDiscs : ((Functor.uncurry.obj (ncPart E)).obj cellTop).Subcomplex where
  obj L := {p | p ∈ (roundDiscs E).obj L ∧
    ∀ s, ∃ v x, ∃ b : Fin 2 → E x, IsDiscAt (p.1.1.2 (0 : Fin 1)) s v 0 x b}
  map {_ _} f _ hp := ⟨(roundDiscs E).map f hp.1, fun _ =>
    let ⟨v, x, b, hd⟩ := hp.2 _
    ⟨v, x, b, (isDiscAt_preimage _).2 hd⟩⟩

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The discs without tilt are round discs. -/
theorem flatDiscs_le : flatDiscs E ≤ roundDiscs E := fun _ _ hp => hp.1

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The intervals of the discs are two in both directions. -/
theorem one_le_len (i : Fin 2) : 1 ≤ (cellTop.2.unop i).len := by
  revert i
  exact Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩

variable {E} {L : SimplexCategoryᵒᵖ}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- A simplex of round discs is determined by its data. -/
theorem roundDiscs_ext {p q : (roundDiscs E : SSet.{0}).obj L}
    (h : ∀ s, ∃ v c x, ∃ b : Fin 2 → E x,
      IsDiscAt (p.1.1.1.2 (0 : Fin 1)) s v c x b ∧ IsDiscAt (q.1.1.1.2 (0 : Fin 1)) s v c x b) :
    p = q :=
  Subtype.ext (Subtype.ext (eq_of_isDiscAt p.2 q.2 h))

/-- The factor of the tilts along a simplex of the interval. -/
def factor (τ : (Δ[1] : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) : ℝ :=
  1 - Real.smoothTransition ((ExtSimplex.map (SSet.stdSimplex.objEquiv τ).toOrderHom s).1 1)

/-- A simplex of round discs with tilts scaled along a simplex of the interval. -/
theorem exists_flattened (p : (roundDiscs E : SSet.{0}).obj L) (τ : (Δ[1] : SSet.{0}).obj L) :
    ∃ q : (roundDiscs E : SSet.{0}).obj L, ∀ s v c x (b : Fin 2 → E x),
      IsDiscAt (p.1.1.1.2 (0 : Fin 1)) s v c x b →
        IsDiscAt (q.1.1.1.2 (0 : Fin 1)) s v (factor τ s • c) x b := by
  obtain ⟨q, hq, hd⟩ := exists_scaled (p := p.1.1) p.2 one_le_len (ψ := factor τ)
    ((ExtSimplex.isSmooth_const 1).sub (((ExtSimplex.isSmooth_coord 1).comp_map _).comp_contDiff
      Real.smoothTransition.contDiff))
    (fun s => ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩)
  exact ⟨⟨⟨q, isNoncompactTuple_of_isRoundDiscFamily hq⟩, hq⟩, hd⟩

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- The scaled simplex is unique. -/
theorem flattened_unique {p q q' : (roundDiscs E : SSet.{0}).obj L}
    {ψ : ExtSimplex L.unop.len → ℝ}
    (h : ∀ s v c x (b : Fin 2 → E x),
      IsDiscAt (p.1.1.1.2 (0 : Fin 1)) s v c x b →
        IsDiscAt (q.1.1.1.2 (0 : Fin 1)) s v (ψ s • c) x b)
    (h' : ∀ s v c x (b : Fin 2 → E x),
      IsDiscAt (p.1.1.1.2 (0 : Fin 1)) s v c x b →
        IsDiscAt (q'.1.1.1.2 (0 : Fin 1)) s v (ψ s • c) x b) :
    q = q' :=
  roundDiscs_ext fun s =>
    let ⟨v, c, x, b, hd⟩ := p.2.2 s
    ⟨v, _, x, b, h s v c x b hd, h' s v c x b hd⟩

variable (E) in
/-- **The tilts shrink along the interval.** -/
def flatHomotopy : (roundDiscs E : SSet.{0}) ⊗ Δ[1] ⟶ (roundDiscs E : SSet.{0}) where
  app _ := ↾fun z => (exists_flattened z.1 z.2).choose
  naturality L L' f := by
    ext z
    refine flattened_unique (exists_flattened _ _).choose_spec fun s v c x b hd => ?_
    refine (isDiscAt_preimage f.unop.toOrderHom).2 ?_
    have hd' := (exists_flattened z.1 z.2).choose_spec _ v c x b
      ((isDiscAt_preimage f.unop.toOrderHom).1 hd)
    refine (congrArg (fun t : ℝ => IsDiscAt _ _ v (t • c) x b) ?_).mp hd'
    show 1 - Real.smoothTransition _ = 1 - Real.smoothTransition _
    rw [← ExtSimplex.map_comp]
    rfl

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- At an end of the interval the factor is one or zero. -/
theorem factor_eq {τ : (Δ[1] : SSet.{0}).obj L} (e : Fin 2)
    (hτ : ∀ i, (SSet.stdSimplex.objEquiv τ).toOrderHom i = e) (s : ExtSimplex L.unop.len) :
    factor τ s = if e = 0 then 1 else 0 := by
  rw [factor, ExtSimplex.map_val, ExtSimplex.pushforward_apply]
  rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with rfl | rfl
  · rw [Finset.sum_eq_zero fun i hi =>
      absurd ((hτ i).symm.trans (Finset.mem_filter.1 hi).2) zero_ne_one]
    simp
  · rw [Finset.filter_true_of_mem fun i _ => hτ i, s.sum_eq_one]
    simp

/-- At the start nothing changes. -/
theorem flatHomotopy_zero :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ flatHomotopy E = 𝟙 _ := by
  ext L p
  refine flattened_unique (exists_flattened _ _).choose_spec fun s v c x b hd => ?_
  suffices h : factor _ s = 1 by rw [h, one_smul]; exact hd
  exact (factor_eq 0 (fun _ => rfl) s).trans (if_pos rfl)

/-- At the end there is no tilt. -/
theorem flatHomotopy_one_mem (p : (roundDiscs E : SSet.{0}).obj L) :
    ((lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ flatHomotopy E).app L p).1 ∈
      (flatDiscs E).obj L := by
  set τ := (SSet.const (X := (roundDiscs E : SSet.{0})) (SSet.stdSimplex.obj₀Equiv.symm 1 :
    (Δ[1] : SSet.{0}) _⦋0⦌)).app L p
  refine ⟨(exists_flattened p τ).choose.2, fun s => ?_⟩
  obtain ⟨v, c, x, b, hd⟩ := p.2.2 s
  have h := (exists_flattened p τ).choose_spec s v c x b hd
  rw [show factor τ s = 0 from (factor_eq 1 (fun _ => rfl) s).trans (if_neg one_ne_zero),
    zero_smul] at h
  exact ⟨v, x, b, h⟩

variable (E) in
/-- **The round discs retract to those without tilt.** -/
def flatten : (roundDiscs E : SSet.{0}) ⟶ (flatDiscs E : SSet.{0}) :=
  SSet.Subcomplex.lift (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
    flatHomotopy E ≫ (roundDiscs E).ι) (by
      rintro L _ ⟨p, rfl⟩
      exact flatHomotopy_one_mem p)

/-- The discs without tilt stay fixed. -/
theorem flatDiscs_le_flatten : SSet.Subcomplex.homOfLE (flatDiscs_le E) ≫ flatten E = 𝟙 _ := by
  ext L p
  refine Subtype.ext (congrArg Subtype.val (flattened_unique (p := ⟨p.1, p.2.1⟩)
    (q' := (⟨p.1, p.2.1⟩ : (roundDiscs E : SSet.{0}).obj L))
    (exists_flattened _ _).choose_spec fun s v c x b hd => ?_) :)
  obtain ⟨v', x', b', hd'⟩ := p.2.2 s
  obtain rfl : x = x' := hd.point_eq hd'
  obtain ⟨T, -, -, hT⟩ := hd'.exists_change hd.2.2.1
  obtain rfl : c = 0 := by
    rw [(hd.unique hT).2]
    funext i
    simp [turn]
  simpa using hd

/-- **The inclusion of the discs without tilt is a weak equivalence.** -/
theorem isWeakEquivalence_flatDiscs_le :
    HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE (flatDiscs_le E)) :=
  isWeakEquivalence_of_homotopyInverse _ (flatten E)
    (congrArg HomotopyClass.mk flatDiscs_le_flatten)
    (HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds (flatHomotopy E) flatHomotopy_zero
      (show lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ flatHomotopy E =
        flatten E ≫ SSet.Subcomplex.homOfLE (flatDiscs_le E) from rfl))).symm

end CobordismProgram.RoundDiscs

end
