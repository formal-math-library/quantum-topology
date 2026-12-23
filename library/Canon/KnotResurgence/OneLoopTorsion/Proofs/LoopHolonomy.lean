/-
The holonomy of a loop on a cusp of a developed triangulation.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.KnotResurgence.OneLoopTorsion.Proofs.TetPaths
import Canon.Lemmas.SpineCalculus.OneLoop.EdgeChains
import Canon.Lemmas.SpineCalculus.OneLoop.VertexLift

/-!
# The holonomy of a cusp loop

Let the vertices of a developed triangulation lift to vectors of `ℂ²`.  Along a path that realises
a cusp loop, crossing a face carries the vector at the vertex of one step to that of the next up to
sign, and the positions of the corners of the truncation triangles add up to the sides that the
loop goes along.  So the loop has parabolic holonomy, fixing the vertex of its first step, with
half the translation of the loop as parameter.

## Main definitions

* `SpineCalculus.OneLoop.parabolic`: the parabolics fixing a vector of `ℂ²`.

## Main results

* `SpineCalculus.OneLoop.map_realization_eq_parabolic`: the holonomy of a cusp loop.
-/

noncomputable section

open Finset Matrix TuraevViro TuraevViro.GluedTetrahedra Path.Homotopic
open scoped MatrixGroups unitInterval

namespace SpineCalculus.OneLoop

/-- The parabolic with parameter `a` fixing the vector `v`: it moves `u` by `a * brk v u` times
`v`. -/
def parabolic (v : Fin 2 → ℂ) (a : ℂ) : SL(2, ℂ) :=
  ⟨1 + a • !![nullVec v 1, nullVec v 0; nullVec v 2, -nullVec v 1], by
    simp [det_fin_two, nullVec]
    ring⟩

/-- A parabolic moves a vector along the vector that it fixes. -/
theorem parabolic_mulVec (v : Fin 2 → ℂ) (a : ℂ) (u : Fin 2 → ℂ) :
    (parabolic v a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u = u + (a * brk v u) • v := by
  ext i
  fin_cases i <;> simp [parabolic, nullVec, brk, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The parameter zero gives the identity. -/
theorem parabolic_zero (v : Fin 2 → ℂ) : parabolic v 0 = 1 :=
  Subtype.ext (by simp [parabolic])

/-- A parabolic with non-zero parameter is not the identity of `PSL(2, ℂ)`. -/
theorem parabolic_eq_one_iff {v : Fin 2 → ℂ} (hv : v ≠ 0) {a : ℂ} :
    (parabolic v a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = 1 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, parabolic_zero, QuotientGroup.mk_one]⟩
  obtain ⟨r, hr, hg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
      ((QuotientGroup.eq_one_iff _).1 h)
  have h' : ∀ i j, (parabolic v a : Matrix (Fin 2) (Fin 2) ℂ) i j = if i = j then r else 0 :=
    fun i j => by
      rw [← hg]
      simp [Matrix.diagonal_apply]
  have h01 := h' 0 1
  have h10 := h' 1 0
  simp [parabolic, nullVec] at h01 h10
  by_contra ha
  exact hv (funext (Fin.forall_fin_two.2
    ⟨h01.resolve_left ha, h10.resolve_left ha⟩))

/-- A linear map that fixes `v` up to the sign `ε` and shears one independent vector is `ε` times
the parabolic. -/
theorem mulVec_eq_smul_parabolic {v : Fin 2 → ℂ} {G : SL(2, ℂ)} {ε τ : ℂ} (hε : ε * ε = 1)
    (hv : (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = ε • v) {u : Fin 2 → ℂ} (hu : brk v u ≠ 0)
    (h : 2 * sideVec v ((G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) u = τ) :
    (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u =
      ε • ((parabolic v (τ / 2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) := by
  set p := (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u with hp
  have h1 : brk v p = ε * brk v u := by
    have e := brk_mulVec v u G
    rw [hv, ← hp] at e
    simp only [brk, Pi.smul_apply, smul_eq_mul] at e ⊢
    linear_combination ε * e - (v 0 * p 1 - v 1 * p 0) * hε
  have h2 : brk p u = τ / 2 * ε * brk v u ^ 2 := by
    rw [← h, sideVec, h1]
    have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
    field_simp
  rw [parabolic_mulVec]
  refine funext fun i => mul_left_cancel₀ hu ?_
  simp only [brk] at h1 h2 ⊢
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  · linear_combination v 0 * h2 + u 0 * h1
  · linear_combination v 1 * h2 + u 1 * h1

/-- A vector with non-zero bracket keeps it. -/
theorem brk_mulVec_ne_zero {v v' r : Fin 2 → ℂ} {G : SL(2, ℂ)} {ε : ℂ}
    (hv : (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = ε • v') (hr : brk v r ≠ 0) :
    brk v' ((G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r) ≠ 0 := by
  intro h0
  refine hr ?_
  have e := brk_mulVec v r G
  rw [hv] at e
  simp only [brk, Pi.smul_apply, smul_eq_mul] at h0 e ⊢
  linear_combination ε * h0 - e

/-- A linear map that fixes `v` up to the sign `ε` and shears every independent vector by `τ` is
`ε` times the parabolic. -/
theorem mulVec_eq_smul_parabolic_of_shear {v : Fin 2 → ℂ} {G : SL(2, ℂ)} {ε τ : ℂ}
    (hε : ε * ε = 1) (hv : (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = ε • v) {r : Fin 2 → ℂ}
    (hr : brk v r ≠ 0)
    (h : ∀ u, brk v u ≠ 0 → 2 * sideVec v ((G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) u = τ)
    (u : Fin 2 → ℂ) :
    (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u =
      ε • ((parabolic v (τ / 2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) := by
  by_cases hu : brk v u = 0
  · have hur : brk v (u + r) ≠ 0 := by
      refine fun e => hr (Eq.trans ?_ e)
      simp only [brk, Pi.add_apply] at hu ⊢
      linear_combination -hu
    have := mulVec_eq_smul_parabolic hε hv hur (h _ hur)
    rw [mulVec_add, mulVec_add, smul_add, mulVec_eq_smul_parabolic hε hv hr (h r hr)] at this
    exact add_right_cancel this
  · exact mulVec_eq_smul_parabolic hε hv hu (h u hu)

/-- Matrices that agree up to a sign give one element of `PSL(2, ℂ)`. -/
theorem coe_eq_of_forall_mulVec_eq_smul {G P : SL(2, ℂ)} {ε : ℂ} (hε : ε * ε = 1)
    (h : ∀ u, (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u = ε • ((P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u)) :
    (G : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = P := by
  have e : ∀ i j, G i j = ε * P i j := fun i j => by
    simpa [mulVec_single_one] using congrFun (h (Pi.single j 1)) i
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · exact congrArg _ (Matrix.SpecialLinearGroup.ext _ _ fun i j => (e i j).trans (one_mul _))
  · rw [show P = -G from Matrix.SpecialLinearGroup.ext _ _ fun i j => by simp [e i j],
      QuotientGroup.eq, mul_neg, inv_mul_cancel]
    exact Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨-1, by simp, by ext i j; fin_cases i <;>
      fin_cases j <;> simp⟩

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)} {V : VertexLift T}

/-- **Crossing a face**: the loop between glued points of the two sides of a face is sent to the
matrix of the side. -/
theorem map_loopBetween_glue
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    {t : T.Tet} {b : Fin 4} {p : truncatedTetrahedron (T.ideal t)} (hp : (p : Fin 4 → ℝ) b = 0)
    {t' : T.Tet} (e : t' = (T.neighbourSide t b).1) (q : truncatedTetrahedron (T.ideal t'))
    (hq : (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.gluingPerm t b).symm)
    (h : tetMap T t p = tetMap T t' q) :
    ρ (loopBetween (toPoint T γ t p) (toPoint T γ t' q) h) =
      (V.sideMat t b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  subst e
  obtain rfl : q = glueImage T t b p hp := Subtype.ext hq
  rw [← loopBetween_trans_tetSeg_glue T γ t b p (sideCentre T t b) hp (sideCentre_apply_self T t b)]
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · refine (congrArg ρ (loopBetween_toPoint_congr T γ _
      (congrArg Prod.fst (T.neighbourSide_side_false f)) _ (sideCentre T _ (T.side (f, true)).2)
      (by rw [glueImage_sideCentre, T.neighbourSide_side_false]) _
      (T.towardsSideMap_one f))).trans ?_
    rw [V.sideMat_side_false, hρ]
    exact congrArg ρ (loopBetween_glue_eq_crossingLoop T γ f)
  · refine (congrArg ρ (loopBetween_toPoint_congr T γ _
      (congrArg Prod.fst (T.neighbourSide_side_true f)) _ (sideCentre T _ (T.side (f, false)).2)
      (by rw [glueImage_sideCentre, T.neighbourSide_side_true]) _
      (T.towardsSideMap_one f).symm)).trans ?_
    rw [V.sideMat_side_true, QuotientGroup.mk_inv, hρ, ← map_inv]
    exact congrArg ρ ((loopBetween_symm _ _ (T.towardsSideMap_one f)).trans
      (congrArg _ (loopBetween_glue_eq_crossingLoop T γ f)))

/-- The point of a step at an end of its segment. -/
def stepPoint (L : T.CuspLoop) (i : Fin (L.n + 1)) (s : I) :
    truncatedTetrahedron (T.ideal (L.step i).1) :=
  ⟨CuspLoop.segmentPoint (L.step i).2 s, CuspLoop.segmentPoint_mem _ _ _⟩

/-- A segment ends on the side through which the loop leaves. -/
theorem stepPoint_one_apply (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    (stepPoint L i 1 : Fin 4 → ℝ) ((L.step i).2 3) = 0 := by
  simp [stepPoint, CuspLoop.segmentPoint]

/-- The two corners at the side through which a step is entered are those at the side through
which the one before is left. -/
theorem gluingPerm_step_cases (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 1 ∧
        T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 2) = (L.step (i + 1)).2 3 ∨
      T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) = (L.step (i + 1)).2 3 ∧
        T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 2) = (L.step (i + 1)).2 1 := by
  have key : ∀ p q : Equiv.Perm (Fin 4), q 0 = p 0 → q 2 = p 3 →
      p 1 = q 1 ∧ p 2 = q 3 ∨ p 1 = q 3 ∧ p 2 = q 1 := by decide +kernel
  exact key (T.gluingPerm _ _ * (L.step i).2) _ (L.vertex_step_succ i)
    ((Prod.ext_iff.1 (L.tet_step_succ i)).2.trans (T.gluingPerm_apply_self _ _).symm)

/-- Consecutive segments meet at glued points. -/
theorem coe_stepPoint_succ (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    (stepPoint L (i + 1) 0 : Fin 4 → ℝ) = (stepPoint L i 1 : Fin 4 → ℝ) ∘
      (T.gluingPerm (L.step i).1 ((L.step i).2 3)).symm := by
  funext c
  obtain ⟨a, rfl⟩ := (T.gluingPerm (L.step i).1 ((L.step i).2 3)).surjective c
  obtain ⟨j, rfl⟩ := (L.step i).2.surjective a
  simp only [stepPoint, CuspLoop.segmentPoint, Function.comp_apply, Equiv.symm_apply_apply]
  have h0 := L.vertex_step_succ i
  have h2 : (L.step (i + 1)).2 2 = _ :=
    (Prod.ext_iff.1 (L.tet_step_succ i)).2.trans (T.gluingPerm_apply_self _ _).symm
  rcases gluingPerm_step_cases L i with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> fin_cases j <;>
    simp [← h0, h1, h3, ← h2]

/-- A realising path starts at the first point of the first step. -/
theorem source_eq_tetMap {L : T.CuspLoop} {x : M} {ζ : Path x x} (hL : L.IsRealization ζ) :
    x = tetMap T (L.step 0).1 (stepPoint L 0 0) := by
  have h := hL 0 0
  simp only [Fin.val_zero, Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_div,
    Path.extend_zero] at h
  exact h

/-- The vector at the vertex `a` of a step. -/
def stepVec (V : VertexLift T) (L : T.CuspLoop) (i : Fin (L.n + 1)) (a : Fin 4) : Fin 2 → ℂ :=
  V.vec (L.step i).1 ((L.step i).2 a)

/-- The position of the image of `r` at the two corners of the segment of a step. -/
def cornerPos (V : VertexLift T) (L : T.CuspLoop) (i : Fin (L.n + 1)) (G : SL(2, ℂ))
    (r : Fin 2 → ℂ) : ℂ :=
  sideVec (stepVec V L i 0) ((G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r) (stepVec V L i 1) +
    sideVec (stepVec V L i 0) ((G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r) (stepVec V L i 3)

/-- Crossing the side by which a step is left carries the vector at its vertex to that of the next
step, up to sign. -/
theorem sideMat_stepVec (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    ∃ η : ℂ, η * η = 1 ∧
      (V.sideMat (L.step i).1 ((L.step i).2 3) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ stepVec V L i 0 =
        η • stepVec V L (i + 1) 0 := by
  simp only [stepVec]
  rw [(Prod.ext_iff.1 (L.tet_step_succ i)).1, L.vertex_step_succ i]
  rcases V.sideMat_vec (t := (L.step i).1)
      ((L.step i).2.injective.ne (by decide : (0 : Fin 4) ≠ 3)) with e | e <;> rw [e]
  · exact ⟨1, one_mul 1, (one_smul _ _).symm⟩
  · exact ⟨-1, by norm_num, by rw [smul_neg, neg_one_smul, neg_neg]⟩

/-- Crossing a side moves the position by the side of the truncation triangle along which the loop
goes. -/
theorem cornerPos_succ (L : T.CuspLoop) (i : Fin (L.n + 1)) {G : SL(2, ℂ)} {v r : Fin 2 → ℂ}
    {ε : ℂ} (hv : (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = ε • stepVec V L i 0) (hr : brk v r ≠ 0) :
    cornerPos V L (i + 1) (V.sideMat (L.step i).1 ((L.step i).2 3) * G) r =
      cornerPos V L i G r +
        sideVec (stepVec V L i 0) (stepVec V L i 3) (stepVec V L i 2) := by
  set D := V.sideMat (L.step i).1 ((L.step i).2 3)
  set g := T.gluingPerm (L.step i).1 ((L.step i).2 3) with hg
  set p := (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r
  have hp : brk (stepVec V L i 0) p ≠ 0 := brk_mulVec_ne_zero hv hr
  have hb (c : Fin 4) (hc : (0 : Fin 4) ≠ c) : brk (stepVec V L i 0) (stepVec V L i c) ≠ 0 :=
    V.brk_ne_zero _ _ _ ((L.step i).2.injective.ne hc)
  have d : ∀ c : Fin 4, c ≠ 3 → (L.step i).2 c ≠ (L.step i).2 3 :=
    fun c hc => (L.step i).2.injective.ne hc
  -- positions at the glued vertices
  have hmove : ∀ c : Fin 4, c ≠ 3 →
      sideVec (V.vec (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 (g ((L.step i).2 0)))
          (((D * G : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r)
          (V.vec (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 (g ((L.step i).2 c))) =
        sideVec (stepVec V L i 0) p (stepVec V L i c) := fun c hc => by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
    rcases V.sideMat_vec (t := (L.step i).1) (d 0 (by decide)) with e | e <;>
      rcases V.sideMat_vec (t := (L.step i).1) (d c hc) with e' | e' <;>
      simp only [hg, e, e', sideVec, brk_neg_left, brk_neg_right, brk_mulVec, stepVec, p, D] <;>
      ring
  have hpair : cornerPos V L (i + 1) (D * G) r =
      sideVec (stepVec V L i 0) p (stepVec V L i 1) +
        sideVec (stepVec V L i 0) p (stepVec V L i 2) := by
    rw [← hmove 1 (by decide), ← hmove 2 (by decide)]
    have htet : (L.step (i + 1)).1 = (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 :=
      (Prod.ext_iff.1 (L.tet_step_succ i)).1
    simp only [cornerPos, stepVec, htet]
    rw [L.vertex_step_succ i, hg]
    rcases gluingPerm_step_cases L i with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2]
      exact add_comm _ _
  rw [hpair, cornerPos, ← sideVec_add hp (hb 3 (by decide)) (hb 2 (by decide))]
  ring

/-- The segment of a step as a path in its truncated tetrahedron. -/
def stepSegment (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    Path (stepPoint L i 0) (stepPoint L i 1) where
  toFun := stepPoint L i
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
    simp only [CuspLoop.segmentPoint, Function.comp_apply]
    generalize (L.step i).2.symm c = d
    fin_cases d <;> simp <;> fun_prop
  source' := rfl
  target' := rfl

open Fin.NatCast in
/-- **The holonomy of a cusp loop**: the loop that runs out to the first point, along the realising
path and back is sent to the parabolic that fixes the first vertex, with half the translation as
parameter. -/
theorem map_realization_eq_parabolic
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    {L : T.CuspLoop} {x : M} {ζ : Path x x} (hL : L.IsRealization ζ)
    (δ : Path.Homotopic.Quotient x₀ x)
    (hδ : δ = (toPoint T γ (L.step 0).1 (stepPoint L 0 0)).cast rfl (source_eq_tetMap hL)) :
    ρ (loopBetween (δ.trans (.mk ζ)) δ rfl) =
      (parabolic (V.vec (L.step 0).1 ((L.step 0).2 0)) (V.translation L / 2) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  classical
  let N : ℝ := L.n + 1
  have hN : (0 : ℝ) < N := by positivity
  let τ (k : ℕ) : I := Set.projIcc 0 1 zero_le_one (k / N)
  let t (k : ℕ) : T.Tet := (L.step k).1
  let π (k : ℕ) : Equiv.Perm (Fin 4) := (L.step k).2
  have hval : ∀ k ≤ L.n + 1, (τ k : ℝ) = k / N := fun k hk => by
    refine congrArg Subtype.val (Set.projIcc_of_mem _ ⟨by positivity, (div_le_one hN).2 ?_⟩)
    simp only [N]
    exact_mod_cast hk
  have hτ0 : τ 0 = 0 := Subtype.ext ((hval 0 (Nat.zero_le _)).trans (by simp))
  have hτN : τ (L.n + 1) = 1 := Subtype.ext ((hval _ le_rfl).trans (by simp [N, hN.ne']))
  have hcast : ∀ k < L.n + 1, ((k : Fin (L.n + 1)) : ℕ) = k := fun k hk => by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]
  -- the path on the interval of a step
  have hseg : ∀ k < L.n + 1, ∀ s : I,
      ζ.subpath (τ k) (τ (k + 1)) s = tetMap T (t k) (stepPoint L k s) := by
    intro k hk s
    rw [show ζ.subpath (τ k) (τ (k + 1)) s = ζ.extend (((k : ℕ) + (s : ℝ)) / N) from ?_]
    · have h := hL k s
      rw [hcast k hk] at h
      exact h
    show ζ (Set.Icc.convexComb (τ k) (τ (k + 1)) s) = _
    rw [← Path.extend_apply ζ]
    congr 1
    rw [Set.Icc.coe_convexComb, hval k hk.le, hval (k + 1) hk]
    simp only [Nat.cast_succ]
    field_simp
    ring
  let δ₀ : Path.Homotopic.Quotient x₀ (ζ (τ 0)) := δ.cast rfl (by rw [hτ0, ζ.source])
  let A (k : ℕ) : Path.Homotopic.Quotient x₀ (ζ (τ k)) :=
    δ₀.trans (.mk (ζ.subpath (τ 0) (τ k)))
  let v₀ := stepVec V L 0 0
  let term (k : ℕ) := sideVec (stepVec V L k 0) (stepVec V L k 3) (stepVec V L k 2)
  -- the matrix that develops the first `k` steps
  have main : ∀ k ≤ L.n + 1, ∃ h : ζ (τ k) = tetMap T (t k) (stepPoint L k 0), ∃ G : SL(2, ℂ),
      ρ (loopBetween (A k) (toPoint T γ (t k) (stepPoint L k 0)) h) =
          (G : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∧
        (∃ ε : ℂ, ε * ε = 1 ∧ (G : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀ = ε • stepVec V L k 0) ∧
        ∀ r, brk v₀ r ≠ 0 →
          cornerPos V L k G r = cornerPos V L 0 1 r + ∑ j ∈ range k, term j := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, 1, ?_, ⟨1, one_mul 1, by simp [v₀]⟩, fun r _ => by simp⟩
      · rw [hτ0, ζ.source]
        exact source_eq_tetMap hL
      · rw [QuotientGroup.mk_one]
        refine (congrArg ρ ?_).trans (map_one ρ)
        simp only [A, δ₀, hδ, Path.subpath_self, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.cast_cast]
        exact loopBetween_cast _ _
    | succ k ih =>
      obtain ⟨h, G, hG, ⟨ε, hε, hεv⟩, hpos⟩ := ih (Nat.le_of_succ_le hk)
      have hk' : k < L.n + 1 := hk
      set g := T.gluingPerm (t k) (π k 3) with hg
      have hsucc : L.step ((k + 1 : ℕ) : Fin (L.n + 1)) = L.step ((k : Fin (L.n + 1)) + 1) := by
        rw [Nat.cast_succ]
      have htet : t (k + 1) = (T.neighbourSide (t k) (π k 3)).1 := by
        simp only [t, π, hsucc]
        exact (Prod.ext_iff.1 (L.tet_step_succ _)).1
      have hout : ζ (τ (k + 1)) = tetMap T (t k) (stepPoint L k 1) := by
        rw [← (ζ.subpath (τ k) (τ (k + 1))).target]
        exact hseg k hk' 1
      have hglue : (stepPoint L ((k + 1 : ℕ) : Fin (L.n + 1)) 0 : Fin 4 → ℝ) =
          (stepPoint L k 1 : Fin 4 → ℝ) ∘ g.symm := by
        rw [Nat.cast_succ]
        exact coe_stepPoint_succ L k
      have hmeet : tetMap T (t k) (stepPoint L k 1) =
          tetMap T (t (k + 1)) (stepPoint L (k + 1 : ℕ) 0) :=
        tetMap_eq_of_glued T htet _ (stepPoint_one_apply L k) _ hglue
      refine ⟨hout.trans hmeet, V.sideMat (t k) (π k 3) * G, ?_, ?_, fun r hr => ?_⟩
      · rw [← loopBetween_mul (A (k + 1)) (toPoint T γ (t k) (stepPoint L k 1)) _ hout hmeet,
          map_mul, map_loopBetween_glue hρ (stepPoint_one_apply L k) htet _ hglue,
          QuotientGroup.mk_mul, ← hG]
        congr 2
        have hA : A (k + 1) = (A k).trans (.mk (ζ.subpath (τ k) (τ (k + 1)))) := by
          simp only [A, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
          rw [Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath ζ _ _ _⟩]
        rw [hA, ← toPoint_trans_tetSeg T γ (t k) (stepPoint L k 0) (stepPoint L k 1)]
        refine loopBetween_trans_trans _ _ h hout _ _ ?_
        rw [← map_eq_tetSeg T (stepSegment L k)]
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hseg k hk' s))
      · obtain ⟨η, hη, e⟩ := sideMat_stepVec (V := V) L k
        refine ⟨ε * η, by rw [mul_mul_mul_comm, hε, hη, one_mul], ?_⟩
        rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hεv, mulVec_smul, Nat.cast_succ, e,
          smul_smul]
      · rw [Nat.cast_succ, cornerPos_succ L k hεv hr, hpos r hr, sum_range_succ, add_assoc]
  obtain ⟨hend, G, hG, ⟨ε, hε, hεv⟩, hpos⟩ := main (L.n + 1) le_rfl
  have h0 : ((L.n + 1 : ℕ) : Fin (L.n + 1)) = ((0 : ℕ) : Fin (L.n + 1)) := by simp
  have ht0 : t (L.n + 1) = t 0 := by simp only [t, h0]
  have hsum : ∑ j ∈ range (L.n + 1), term j = V.translation L := by
    rw [VertexLift.translation, ← Fin.sum_univ_eq_sum_range term]
    exact sum_congr rfl fun i _ => by simp only [term, stepVec, Fin.cast_val_eq_self]
  rw [h0, Nat.cast_zero] at hεv
  have hb (i : Fin 4) (hi : (0 : Fin 4) ≠ i) : brk v₀ (stepVec V L 0 i) ≠ 0 :=
    V.brk_ne_zero _ _ _ ((L.step 0).2.injective.ne hi)
  -- the matrix is the parabolic up to sign
  have hmat := mulVec_eq_smul_parabolic_of_shear (τ := V.translation L) hε hεv (hb 1 (by decide))
    fun u hu => by
      have h := hpos u hu
      rw [hsum, h0, Nat.cast_zero] at h
      simp only [cornerPos, Matrix.SpecialLinearGroup.coe_one, one_mulVec] at h
      have hp := brk_mulVec_ne_zero hεv hu
      rw [show stepVec V L 0 0 = v₀ from rfl, ← sideVec_add hp hu (hb 1 (by decide)),
        ← sideVec_add hp hu (hb 3 (by decide))] at h
      linear_combination h
  -- the loop
  have hloop : ρ (loopBetween (δ.trans (.mk ζ)) δ rfl) =
      (G : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
    rw [← hG]
    congr 1
    rw [loopBetween_toPoint_congr T γ (A (L.n + 1)) ht0 _ (stepPoint L ((0 : ℕ) : Fin (L.n + 1)) 0)
      (congrArg (fun i => (stepPoint L i 0 : Fin 4 → ℝ)) h0) hend
          (by rw [hτN, ζ.target]; exact source_eq_tetMap hL)]
    simp only [A, δ₀, hδ]
    have hsub : ∀ {a b : I} (ha : a = 0) (hb : b = 1), Path.Homotopic.Quotient.mk (ζ.subpath a b) =
        (Path.Homotopic.Quotient.mk ζ).cast (ha ▸ ζ.source) (hb ▸ ζ.target) := by
      rintro a b rfl rfl
      rw [Path.subpath_zero_one]
      rfl
    rw [hsub hτ0 hτN]
    exact loopBetween_cast_cast _ _ _ _ _ _ _
  rw [hloop, coe_eq_of_forall_mulVec_eq_smul hε hmat]
  rfl

end SpineCalculus.OneLoop

end
