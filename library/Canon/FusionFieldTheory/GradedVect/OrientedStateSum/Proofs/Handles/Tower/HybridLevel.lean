/-
The level of the lower end of a step pushed to that of the upper end off its slab.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutPoints

/-!
# The hybrid level of a step

Between the two levels of the step of a slab the height has no critical point off the slab.  So
the lower level moves, along the levels of the height less a multiple of a weight of the first
coordinate which is one off the slab and zero inside, to a surface which is the upper level off
the slab and the lower one inside.  Cut at the ends of the slab this surface has the outer parts
and the slices of the upper level, and the motion is a path of cut planar surfaces from the cut
lower level, given by the frames of normal vectors.

## Main definitions

* `FusionFieldTheory.Handles.Tower.slabWeight`: the weight.
* `FusionFieldTheory.Handles.Tower.LevelChains.hybridLevel`: the functions of the motion.

## Main results

* `FusionFieldTheory.Handles.Tower.LevelChains.exists_hybridCut`: **the hybrid level.**
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The weight of the first coordinate at the slab `i`: one from the inner ends of the windows of
radius `r` round the ends of the slab on, zero further inside than the margin `η`. -/
def slabWeight (g : ℕ) (i : Fin g) (r η : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((x - centre g i) ^ 2 - max (halfWidth g - η) 0 ^ 2) /
    ((halfWidth g - r) ^ 2 - max (halfWidth g - η) 0 ^ 2))

section Weight

variable {g : ℕ} {i : Fin g} {r η : ℝ}

/-- The weight is smooth. -/
theorem contDiff_slabWeight : ContDiff ℝ ∞ (slabWeight g i r η) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _)

/-- The weight lies between zero and one. -/
theorem slabWeight_mem_Icc (x : ℝ) : slabWeight g i r η x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weight is one off the slab and its windows. -/
theorem slabWeight_eq_one (hr : r < η) (hr' : r < halfWidth g) {x : ℝ}
    (hx : halfWidth g - r ≤ |x - centre g i|) : slabWeight g i r η x = 1 := by
  have h₀ : max (halfWidth g - η) 0 < halfWidth g - r := max_lt (by linarith) (by linarith)
  have h₁ : 0 ≤ max (halfWidth g - η) 0 := le_max_right _ _
  have h₂ : (halfWidth g - r) ^ 2 ≤ (x - centre g i) ^ 2 := by
    rw [← sq_abs (x - centre g i)]
    exact pow_le_pow_left₀ (by linarith) hx 2
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (sub_pos.2 (pow_lt_pow_left₀ h₀ h₁ two_ne_zero)), one_mul]
  linarith

/-- The weight is zero inside the margin. -/
theorem slabWeight_eq_zero (hr : r < η) (hr' : r < halfWidth g) {x : ℝ}
    (hx : |x - centre g i| ≤ halfWidth g - η) : slabWeight g i r η x = 0 := by
  have h₀ : max (halfWidth g - η) 0 < halfWidth g - r := max_lt (by linarith) (by linarith)
  have h₂ : (x - centre g i) ^ 2 ≤ max (halfWidth g - η) 0 ^ 2 := by
    rw [← sq_abs (x - centre g i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans (le_max_left _ _)) 2
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (sub_nonneg.2 (pow_le_pow_left₀ (le_max_right _ _) h₀.le 2)))

end Weight

section Graph

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E'} {l : ℕ}

namespace NormalFrames

variable (N : NormalFrames φ φ' Φ f)

/-- Families of functions with the same values and differentials in the boxes have the same planar
graph. -/
theorem planeGraph_congr {T T' : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ} {K : Fin 2 → ℕ}
    (I : ∀ j, IntSimplex (K j) l)
    (h : ∀ s q, ((planeCoords q).2, s) ∈ boxFamily I →
      T s q = T' s q ∧ fderiv ℝ (T s) q = fderiv ℝ (T' s) q) :
    N.planeGraph T I = N.planeGraph T' I := by
  have key : ∀ {T T' : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ},
      (∀ s q, ((planeCoords q).2, s) ∈ boxFamily I →
        T s q = T' s q ∧ fderiv ℝ (T s) q = fderiv ℝ (T' s) q) →
      N.planeGraph T I ⊆ N.planeGraph T' I := by
    rintro T T' h _ ⟨s, q, a, hw, hT, hb, ha, rfl⟩
    obtain ⟨hv, hd⟩ := h s q hb
    have hg : ∇ (T' s) q = ∇ (T s) q := by rw [gradient, gradient, hd]
    refine ⟨s, q, a, hg ▸ hw, hv ▸ hT, hb, hd ▸ ha, ?_⟩
    rw [show (⟨∇ (T' s) q, hg ▸ hw⟩ : NormalVector) = ⟨∇ (T s) q, hw⟩ from Subtype.ext hg]
  exact Subset.antisymm (key h) (key fun s q hb => ⟨(h s q hb).1.symm, (h s q hb).2.symm⟩)

/-- The part of a planar graph in smaller boxes is the graph in these boxes. -/
theorem planeGraph_inter {T : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ} {K K' : Fin 2 → ℕ}
    (I : ∀ j, IntSimplex (K j) l) (J : ∀ j, IntSimplex (K' j) l)
    (h : boxFamily J ⊆ boxFamily I) :
    N.planeGraph T I ∩ {z | z.1.1.2 ∈ boxFamily J} = N.planeGraph T J := by
  ext z
  constructor
  · rintro ⟨⟨s, q, a, hw, hT, -, ha, rfl⟩, hb⟩
    exact ⟨s, q, a, hw, hT, hb, ha, rfl⟩
  · rintro ⟨s, q, a, hw, hT, hb, ha, rfl⟩
    exact ⟨⟨s, q, a, hw, hT, h hb, ha, rfl⟩, hb⟩

end NormalFrames

end Graph

namespace LevelChains

open Stabilise CosliceTwo

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ}
  {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins σ lam c η}

/-- The height less the value which goes with `t` from the lower level of the step of the slab `i`
to the upper one off the slab and stays inside. -/
def hybridLevel (T : LevelChains φ φ' hΦ M) (i : Fin g) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    ℝ :=
  height g lam q - (T.ts (σ i).castSucc.succ +
    slabWeight g i T.ε η (q 0) * (t * (T.ts (σ i).succ.succ - T.ts (σ i).castSucc.succ)))

variable (T : LevelChains φ φ' hΦ M) (i : Fin g)

/-- The upper level of a step is above the lower one. -/
theorem step_le : T.ts (σ i).castSucc.succ ≤ T.ts (σ i).succ.succ :=
  T.mono (Fin.succ_le_succ_iff.2 (σ i).castSucc_le_succ)

/-- Along the motion the height is between the two levels of the step. -/
theorem height_mem_of_hybrid {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : T.hybridLevel i t q = 0) :
    height g lam q ∈ Icc (c (σ i).castSucc) (c (σ i).succ) := by
  obtain ⟨h₀, h₁⟩ := slabWeight_mem_Icc (g := g) (i := i) (r := T.ε) (η := η) (q 0)
  have hle := T.step_le i
  rw [hybridLevel, sub_eq_zero] at hq
  rw [← T.succ_eq, ← T.succ_eq, hq]
  constructor
  · nlinarith [mul_nonneg h₀ (mul_nonneg ht.1 (sub_nonneg.2 hle))]
  · nlinarith [mul_le_mul h₁ (mul_le_of_le_one_left (sub_nonneg.2 hle) ht.2)
      (mul_nonneg ht.1 (sub_nonneg.2 hle)) zero_le_one]

/-- The points of the motion lie over the plane of the handlebody, far from the outer intervals. -/
theorem mem_of_hybrid {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : T.hybridLevel i t q = 0) :
    height g lam q ≤ η ∧ (|q 0| < 2 ∧ |q 1| < 2) ∧ (⟨q 0, q 1⟩ : ℂ) ∈ planarDomain g := by
  have h := (T.height_mem_of_hybrid i ht hq).2.trans
    ((M.strictMono.monotone (Fin.le_last _)).trans M.last.le)
  exact ⟨h.trans M.eta_pos.le, M.region q (h.trans M.eta_pos.le),
    (handleShadow g ⟨q, (height_le_zero_iff (fun j => (M.lam_pos j).le) q).1 h⟩).2⟩

/-- The functions of the motion are smooth in all variables. -/
theorem contDiff_hybridLevel :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => T.hybridLevel i p.1 p.2 :=
  ((contDiff_height fun j => (M.lam_pos j).le).comp contDiff_snd).sub (contDiff_const.add
    ((contDiff_slabWeight.comp ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd)).mul
        (contDiff_fst.mul contDiff_const)))

/-- The differential of the motion. -/
theorem fderiv_hybridLevel (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (T.hybridLevel i t) q = fderiv ℝ (height g lam) q -
      (t * (T.ts (σ i).succ.succ - T.ts (σ i).castSucc.succ)) •
        (fderiv ℝ (slabWeight g i T.ε η) (q 0)).comp
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
  let π₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have h₁ : HasFDerivAt (fun q => slabWeight g i T.ε η (π₀ q))
      ((fderiv ℝ (slabWeight g i T.ε η) (π₀ q)).comp π₀) q :=
    ((contDiff_slabWeight.differentiable (by simp)) _).hasFDerivAt.comp q π₀.hasFDerivAt
  have h : HasFDerivAt (T.hybridLevel i t) _ q :=
    (((contDiff_height fun j => (M.lam_pos j).le).differentiable (by simp)) q).hasFDerivAt.sub
      ((h₁.mul_const (t * (T.ts (σ i).succ.succ - T.ts (σ i).castSucc.succ))).const_add
        (T.ts (σ i).castSucc.succ))
  exact h.fderiv

/-- Along the slices the functions of the motion vary as the height. -/
theorem fderiv_hybridLevel_slice (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) {k : Fin 3} (hk : k ≠ 0) :
    fderiv ℝ (T.hybridLevel i t) q (EuclideanSpace.single k 1) =
      fderiv ℝ (height g lam) q (EuclideanSpace.single k 1) := by
  simp [T.fderiv_hybridLevel i t q, hk.symm]

/-- Where the weight is one or zero the motion has the differential of the height. -/
theorem fderiv_hybridLevel_of_weight (t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (h : slabWeight g i T.ε η (q 0) = 1 ∨ slabWeight g i T.ε η (q 0) = 0) :
    fderiv ℝ (T.hybridLevel i t) q = fderiv ℝ (height g lam) q := by
  have h0 : fderiv ℝ (slabWeight g i T.ε η) (q 0) = 0 := by
    rcases h with h | h
    · exact IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun x =>
        (slabWeight_mem_Icc x).2.trans h.ge)
    · exact IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun x =>
        h.le.trans (slabWeight_mem_Icc x).1)
  rw [T.fderiv_hybridLevel i t q, h0, ContinuousLinearMap.zero_comp, smul_zero, sub_zero]

variable (hεη : T.ε < η) (hε : T.ε < halfWidth g)
include hεη hε

/-- Off the slab and its windows the motion is that of the levels of the height. -/
theorem hybridLevel_off (t : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : halfWidth g - T.ε ≤ |q 0 - centre g i|) :
    T.hybridLevel i t q = height g lam q - (T.ts (σ i).castSucc.succ +
        t * (T.ts (σ i).succ.succ - T.ts (σ i).castSucc.succ)) ∧
      fderiv ℝ (T.hybridLevel i t) q = fderiv ℝ (height g lam) q :=
  ⟨by rw [hybridLevel, slabWeight_eq_one hεη hε hq, one_mul],
    T.fderiv_hybridLevel_of_weight i t (Or.inl (slabWeight_eq_one hεη hε hq))⟩

omit hεη hε in
/-- Round the ends of the slab the motion varies along the slices. -/
theorem hybridLevel_vary {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : T.hybridLevel i t q = 0) (hx : |(|q 0 - centre g i|) - halfWidth g| ≤ η) :
    fderiv ℝ (T.hybridLevel i t) q (EuclideanSpace.single 1 1) ≠ 0 ∨
      fderiv ℝ (T.hybridLevel i t) q (EuclideanSpace.single 2 1) ≠ 0 := by
  rw [T.fderiv_hybridLevel_slice i t q (by decide), T.fderiv_hybridLevel_slice i t q (by decide)]
  exact M.slice i q hx
    ⟨by linarith [(T.height_mem_of_hybrid i ht hq).1, M.eta_pos,
      M.strictMono.monotone (Fin.zero_le (σ i).castSucc)], (T.mem_of_hybrid i ht hq).1⟩

/-- The motion is regular. -/
theorem hybridLevel_regular {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : T.hybridLevel i t q = 0) : fderiv ℝ (T.hybridLevel i t) q ≠ 0 := by
  by_cases hx : |(|q 0 - centre g i|) - halfWidth g| ≤ η
  · rcases T.hybridLevel_vary i ht hq hx with h | h <;>
      exact fun h0 => h (by rw [h0]; rfl)
  obtain ⟨hlo, hhi⟩ := T.height_mem_of_hybrid i ht hq
  rcases lt_abs.1 (not_le.1 hx) with h | h
  · rw [(T.hybridLevel_off i hεη hε t (by linarith [T.pos])).2]
    exact M.outer i q ⟨by linarith [M.eta_pos], by linarith [M.eta_pos]⟩
      (by linarith [M.eta_pos])
  · have h' : |q 0 - centre g i| < halfWidth g - η := by linarith
    rw [T.fderiv_hybridLevel_of_weight i t (Or.inr (slabWeight_eq_zero hεη hε h'.le))]
    rw [hybridLevel, slabWeight_eq_zero hεη hε h'.le, zero_mul, add_zero, T.succ_eq,
      sub_eq_zero] at hq
    exact M.regular _ q (T.mem_of_hybrid i ht (by
      rw [hybridLevel, slabWeight_eq_zero hεη hε h'.le, zero_mul, add_zero, T.succ_eq, hq,
        sub_self])).1 (by rw [hq, sub_self, abs_zero]; exact M.eta_pos.le)

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q]

omit [TopologicalSpace Q] in
/-- **The hybrid level.** For radii less than the margin and the half width the cut lower level
of the step of a slab is joined by a path of cut planar surfaces, given by the motion with the
frames of normal vectors, to a cut surface, over the plane of the handlebody like all of the
path, whose parts off the slab and whose slices are those of the cut upper level. -/
theorem exists_hybridCut {qA qB : (lengthCells (planar E) ⦋3⦌) _⦋0⦌}
    (hA : IsSlabCut i T.ε (T.p (σ i).succ) qA) (hB : IsSlabCut i T.ε (T.p (σ i).castSucc) qB) :
    ∃ (P : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (qH : (lengthCells (planar E) ⦋3⦌) _⦋0⦌) (κ : (lengthCells (planar E) ⦋3⦌) _⦋1⦌),
      IsSlabCut i T.ε P qH ∧ closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) P ∧
      AvoidsIntervals (k := 1) (m := 1) κ ∧
      StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) κ = qB ∧
      StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) κ = qH ∧
      κ.1.1 = (fun k => (qB.1.1 k).spatial fun _ : Fin 2 => (0 : Fin 1)) ∧
      κ.1.2 0 = T.normal.planeGraph
        (fun s => T.hybridLevel i (Real.smoothTransition (s.1 1))) κ.1.1 ∧
      (∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (κ.1.2 0),
        (⟨y.2.1 1, y.2.1 0⟩ : ℂ) ∈ planarDomain g) ∧
      ∀ {e : SimplexCategory} (d : e ⟶ ⦋3⦌),
        d.toOrderHom (Fin.last _) ≤ 1 ∨ 2 ≤ d.toOrderHom 0 →
        (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌) qH =
          (((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom d)).op).app (op ⦋0⦌)
            qA := by
  obtain ⟨_, hab, hA₀, hA₁, hAI⟩ := hA.intervals
  obtain ⟨_, _, hB₀, hB₁, hBI⟩ := hB.intervals
  have hAB : (T.p (σ i).succ).1.1 = (T.p (σ i).castSucc).1.1 := funext fun k => by
    fin_cases k
    exacts [(eq_of_heq (T.p_intervals (σ i).succ 0)).trans
        (eq_of_heq (T.p_intervals (σ i).castSucc 0)).symm,
      (eq_of_heq (T.p_intervals (σ i).succ 1)).trans
        (eq_of_heq (T.p_intervals (σ i).castSucc 1)).symm]
  let G : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ := fun v =>
    T.hybridLevel i (Real.smoothTransition (v 1))
  have ht : ∀ s : Fin 2 → ℝ, Real.smoothTransition (s 1) ∈ Icc (0 : ℝ) 1 := fun _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hG : ContDiff ℝ ∞ fun p : (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin 3) => G p.1 p.2 :=
    (T.contDiff_hybridLevel i).comp ((Real.smoothTransition.contDiff.comp
      ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst)).prodMk contDiff_snd)
  obtain ⟨R, hR⟩ :=
    (isCompact_height_le (fun j => (M.lam_pos j).le) η).isBounded.exists_norm_le
  let I : ∀ k : Fin 2, IntSimplex (loopIndex 2 (n := 0) (zeroIndex 0) k).len 1 := fun k =>
    ((T.p (σ i).castSucc).1.1 k).spatial fun _ : Fin 2 => (0 : Fin 1)
  have hI : ∀ k s, ((I k).a 0 s = -4 - T.ε ∧ (I k).b 0 s = -4 + T.ε) ∧
      (I k).a (Fin.last _) s = 4 - T.ε ∧ (I k).b (Fin.last _) s = 4 + T.ε := fun k s => by
    fin_cases k <;> simp only [I]
    · have h := eq_of_heq (T.p_intervals (σ i).castSucc 0)
      exact h ▸ ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · have h := eq_of_heq (T.p_intervals (σ i).castSucc 1)
      exact h ▸ ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have hend : ∀ (s : ExtSimplex 1) (q : EuclideanSpace ℝ (Fin 3)), G s.1 q = 0 → ∀ k j,
      ¬((I k).a j s ≤ (planeCoords q).2 k ∧ (planeCoords q).2 k ≤ (I k).b j s) := by
    rintro s q hq k j ⟨h₁, h₂⟩
    obtain ⟨⟨hx, hy⟩, -⟩ := (T.mem_of_hybrid i (ht _) hq).2
    have hk : |(planeCoords q).2 k| < 2 := by fin_cases k <;> simpa [planeCoords]
    obtain ⟨hl, hu⟩ := abs_lt.1 hk
    obtain ⟨⟨-, hb⟩, ha, -⟩ := hI k s
    rcases (show (j : ℕ) = 0 ∨ j = Fin.last _ from (Nat.eq_zero_or_pos _).imp id fun hj =>
      Fin.ext (le_antisymm (Fin.le_last j) (by
        have : (loopIndex 2 (n := 0) (zeroIndex 0) k).len = 1 := by fin_cases k <;> rfl
        simp [Fin.val_last, this]; omega))) with hj | rfl
    · obtain rfl : j = 0 := Fin.ext hj
      linarith [T.le_one]
    · linarith [T.le_one]
  obtain ⟨S, hSI, hSG⟩ := T.normal.exists_planeSimplex hG I (R := R)
    (fun s q _ hq => le_trans ((PiLp.norm_apply_le q 2)) (hR q (T.mem_of_hybrid i (ht _) hq).1))
    (fun s q _ hq => T.hybridLevel_regular i hεη hε (ht _) hq)
    (fun s q _ hq k j h₁ h₂ => absurd ⟨h₁, h₂⟩ (hend s q hq k j))
  let W : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋1⦌ :=
    ⟨(I, fun _ => S.graphInf), ⟨1, fun _ => ⟨S, hSI, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  have hW : W.1.2 0 = T.normal.planeGraph (fun s => G s.1) I := hSG
  have hWav : AvoidsIntervals (k := 2) (m := 0) W := by
    intro y hy k _ j
    rw [hW] at hy
    obtain ⟨_, ⟨s, q, a, -, hq, -, -, rfl⟩, rfl⟩ := hy
    exact (not_and_or.1 (hend s q hq k j)).imp
      (fun h => (not_le.1 h).le) fun h => (not_le.1 h).le
  have hWdom : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (W.1.2 0),
      (⟨y.2.1 1, y.2.1 0⟩ : ℂ) ∈ planarDomain g := by
    intro y hy
    rw [hW] at hy
    obtain ⟨_, ⟨s, q, a, -, hq, -, -, rfl⟩, rfl⟩ := hy
    simpa [planeCoords, Total.toInf] using (T.mem_of_hybrid i (ht _) hq).2.2
  obtain ⟨κ, hκI, hκG, hκlong⟩ := exists_cutRefinement (K := zeroIndex 0) W T.pos hab
    (fun s => hB₀ _) (fun s => hB₁ _) fun y hy hnear v => by
      change y ∈ GraphInf.support _ E (W.1.2 0) at hy
      rw [hW] at hy
      obtain ⟨_, ⟨s, q, a, hw, hq, hb, -, rfl⟩, rfl⟩ := hy
      have hx : |(|q 0 - centre g i|) - halfWidth g| ≤ η := by
        have hw₀ : 0 ≤ halfWidth g := (halfWidth_pos i).le
        simp [planeCoords, Total.toInf] at hnear
        refine le_trans ?_ hεη.le
        rcases hnear with h | h
        · refine le_trans ?_ h
          have h2 := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (-halfWidth g)
          rw [abs_neg, abs_of_nonneg hw₀] at h2
          exact h2.trans (le_of_eq (congrArg abs (by ring)))
        · refine le_trans ?_ h
          have h2 := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (halfWidth g)
          rw [abs_of_nonneg hw₀] at h2
          exact h2.trans (le_of_eq (congrArg abs (by ring)))
      obtain ⟨k, hk, hk0⟩ : ∃ k : Fin 3,
          fderiv ℝ (G s.1) q (EuclideanSpace.single k 1) ≠ 0 ∧ k ≠ 0 := by
        rcases T.hybridLevel_vary i (ht _) hq hx with h | h
        exacts [⟨1, h, by decide⟩, ⟨2, h, by decide⟩]
      let b : EuclideanSpace ℝ (Fin 3) := v 1 • (EuclideanSpace.single 0 1 -
        (fderiv ℝ (G s.1) q (EuclideanSpace.single 0 1) /
          fderiv ℝ (G s.1) q (EuclideanSpace.single k 1)) • EuclideanSpace.single k 1)
      refine ⟨_, hW.ge ⟨s, q, b, hw, hq, hb, by simp [b, div_mul_cancel₀ _ hk], rfl⟩, rfl,
        fun j hj => ?_⟩
      obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
      simp [b, extendZeroProd, planeCoords, hk0.symm]
  have hκG' : κ.1.2 0 = T.normal.planeGraph (fun s => G s.1) κ.1.1 := by
    rw [hκG, hW, hκI]
    exact (T.normal.planeGraph_inter I _ (boxFamily_cutIntervals _ _ _ _).le).symm.trans
      (inter_eq_left.2 fun z ⟨s, q, a, _, _, hb, _, hz⟩ => by
        subst hz
        exact (boxFamily_cutIntervals _ _ _ _).ge hb)
      |>.symm
  have hκav : AvoidsIntervals (k := 1) (m := 1) κ :=
    avoidsIntervals_cutRefinement hWav (congrFun hκI 0) hκG
  have hspI : ∀ v : Fin 2, (fun k => (I k).spatial fun _ : Fin 1 => v) =
      (T.p (σ i).castSucc).1.1 := fun v => funext fun k =>
    IntSimplex.ext (funext₂ fun j s => congrArg (((T.p (σ i).castSucc).1.1 k).a j)
        (Subsingleton.elim _ s))
      (funext₂ fun j s => congrArg (((T.p (σ i).castSucc).1.1 k).b j) (Subsingleton.elim _ s))
  have hspG : ∀ v : Fin 2,
      (StableStrTuple.spatial (fun _ : Fin 1 => v) W).1.2 0 =
        T.normal.planeGraph (fun _ => T.hybridLevel i (v : ℕ)) (T.p (σ i).castSucc).1.1 :=
    fun v => by
    refine (congrArg (GraphInf.map (fun _ : Fin 1 => v) ⁻¹' ·) hW).trans
      ((T.normal.preimage_planeGraph _ _ _).trans ?_)
    rw [hspI]
    refine T.normal.planeGraph_congr _ fun s q _ => ?_
    have hv : Real.smoothTransition ((ExtSimplex.map (fun _ : Fin 1 => v) s).1 1) = (v : ℕ) := by
      rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
      fin_cases v <;>
        simp [ExtSimplex.vertex, Real.smoothTransition.zero, Real.smoothTransition.one]
    simp [G, hv]
  let P := StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) W
  let qH : (lengthCells (planar E) ⦋3⦌) _⦋0⦌ :=
    StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) κ
  have hP0 : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) W = T.p (σ i).castSucc := by
    refine Subtype.ext (Prod.ext (hspI 0) (funext fun β => ?_))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hspG 0, T.p_graph]
    have h0 : T.hybridLevel i 0 =
        fun q => height g lam q - T.ts (σ i).castSucc.succ := funext fun q => by simp [hybridLevel]
    exact T.normal.planeGraph_congr _ fun s q _ => by simp [h0]
  have hqH : qH.1.1 = cutIntervals P.1.1 T.pos hab (fun _ => hB₀ _) (fun _ => hB₁ _) :=
    (congrArg (fun J k => (J k).spatial fun _ : Fin 1 => (1 : Fin 2)) hκI).trans
      (spatial_cutIntervals _ _ _ _ _)
  have hqG : qH.1.2 = P.1.2 :=
    congrArg (fun Gs β => GraphInf.map (fun _ : Fin 1 => (1 : Fin 2)) ⁻¹' Gs β) hκG
  have hPav : AvoidsIntervals (k := 2) (m := 0) P := by
    rintro _ ⟨z, hz, rfl⟩ k hk j
    exact hWav _ ⟨_, hz, rfl⟩ k hk j
  refine ⟨P, qH, κ, ⟨T.pos, ⟨T.pos, hab, _, _, hqH⟩, hqG, ?_,
    avoidsIntervals_cutRefinement hPav (congrFun hqH 0) hqG, ?_, ?_⟩,
    hasUnitFaces_of_avoids hPav, hκav, ?_, rfl, ?_, hκG', ?_, fun {e} d hd => ?_⟩
  · exact (StableStrTuple.spatial_reindex (fun _ : Fin 1 => (1 : Fin 2)) _ κ).symm.trans
      (congrArg _ hκlong)
  · rintro _ ⟨z, hz, rfl⟩
    exact hWdom _ ⟨_, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, q, b, -, hq, -, -, rfl⟩ := (hspG 1).le hz
    obtain ⟨hl, hu⟩ := abs_lt.1 (show |(planeCoords q).2 1| < 2 by
      simpa [planeCoords] using (T.mem_of_hybrid i (t := ((1 : ℕ) : ℝ)) (by simp) hq).2.1.1)
    obtain ⟨⟨-, hb⟩, ha, -⟩ := hI 1 (ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s)
    change (I 1).b 0 (ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s) ≤ (planeCoords q).2 1 ∧
      (planeCoords q).2 1 ≤ (I 1).a (Fin.last _) (ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s)
    rw [hb, ha]
    exact ⟨by linarith [T.le_one], by linarith [T.le_one]⟩
  · exact spatial_cutRefinement T.pos hab _ _ _ hκI (hBI.trans (cutIntervals_congr
      (hspI 0).symm T.pos hab _ _ _ _)) ((hB.long).trans (hP0.symm.trans
        (congrArg _ hκlong.symm)))
  · rw [hκI, hBI]
    exact (spatial_cutIntervals T.pos hab hB₀ hB₁ _).symm
  · intro y hy
    exact hWdom y (hκG ▸ hy)
  · have hIH : qH.1.1 = qA.1.1 :=
      hqH.trans ((cutIntervals_congr ((hspI 1).trans hAB.symm) T.pos hab _ _ _ _).trans hAI.symm)
    refine Subtype.ext (Prod.ext (congrArg (fun J k => (J k).reindex
      (loopIndexMap 1 (n := 1) (lineHom d) k).toOrderHom) hIH) (funext fun β => ?_))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    show qH.1.2 0 ∩ _ = qA.1.2 0 ∩ _
    rw [hqG, hA.graph, hspG 1, T.p_graph, hIH]
    have hbox : (boxFamily fun k => (qA.1.1 k).reindex
        (loopIndexMap 1 (n := 1) (lineHom d) k).toOrderHom) ⊆
        boxFamily (T.p (σ i).succ).1.1 :=
      (boxFamily_reindex_subset qA.1.1 _).trans (hAI ▸ (boxFamily_cutIntervals _ _ _ _).le)
    rw [T.normal.planeGraph_inter _ _ (hAB ▸ hbox)]
    refine (T.normal.planeGraph_congr _ fun s q hb => ?_).trans
      (T.normal.planeGraph_inter _ _ hbox).symm
    have hx : halfWidth g - T.ε ≤ |q 0 - centre g i| := by
      obtain ⟨hlo, hhi⟩ := hb (1 : Fin 2)
      rw [hAI] at hlo hhi
      rcases hd with hd | hd
      · have := hhi.le.trans (((cutIntervals _ T.pos hab hA₀ hA₁) 1).b_mono _ _ hd s)
        change (planeCoords q).2 1 ≤ centre g i - halfWidth g + T.ε at this
        simp [planeCoords] at this
        exact le_trans (by linarith) (neg_le_abs _)
      · have := (((cutIntervals _ T.pos hab hA₀ hA₁) 1).a_mono _ _ hd s).trans hlo.le
        change centre g i + halfWidth g - T.ε ≤ (planeCoords q).2 1 at this
        simp [planeCoords] at this
        exact le_trans (by linarith) (le_abs_self _)
    obtain ⟨h₁, h₂⟩ := T.hybridLevel_off i hεη hε ((1 : ℕ) : ℝ) hx
    exact ⟨h₁.trans (by simp), h₂.trans (fderiv_sub_const _).symm⟩

end LevelChains

end FusionFieldTheory.Handles.Tower
