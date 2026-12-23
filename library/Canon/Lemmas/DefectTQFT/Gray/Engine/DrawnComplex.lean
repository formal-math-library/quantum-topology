/-
Isomorphisms of complexes onto pictures.
-/
import Canon.DefectTQFT.Gray.Picture
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Bord.Union
import Canon.Lemmas.DefectTQFT.Gray.Engine.Chart

/-!
# Complexes drawn in space

An isomorphism onto a picture is an isomorphism of complexes followed by the straight drawing of the
second one. So it is piecewise linear in both directions, keeps strata and decorations, and inside
every frame of a stratum it carries a smaller one to a frame with the sign of the picture.

## Main results

* `DefectTQFT.Mark.orientValue_linearChange`: the values of a mark change by determinants.
* `DefectTQFT.StratifiedComplex.PictureIso.labelAt_eq`, `isPL`, `isPL_symm`.
* `DefectTQFT.StratifiedComplex.PictureIso.comp`: the isomorphism after one of complexes.
* `DefectTQFT.StratifiedComplex.PictureIso.exists_frame`: orientations are preserved.
* `DefectTQFT.StratifiedComplex.PictureIso.exists_point`: the same for isomorphisms that are linear
  on simplices.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u}

/-- A linear change of the first vectors of a frame multiplies the value of a mark by its
determinant. -/
theorem Mark.orientValue_linearChange (μ : Mark L) {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → Fin 3 → ℝ) (tl : List (Fin 3 → ℝ)) :
    μ.orientValue (List.ofFn (fun i => ∑ j, W i j • v j) ++ tl) =
      W.det * μ.orientValue (List.ofFn v ++ tl) := by
  rcases k with _ | _ | _ | _ | k
  · simp
  · rcases tl with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩ <;> cases μ <;>
      simp [Mark.orientValue, List.ofFn_succ, Matrix.det_fin_three] <;> ring
  · rcases tl with _ | ⟨a, _ | ⟨b, tl⟩⟩ <;> cases μ <;>
      simp [Mark.orientValue, List.ofFn_succ, Matrix.det_fin_three, Matrix.det_fin_two,
        Fin.sum_univ_two] <;>
      ring
  · rcases tl with _ | ⟨a, tl⟩ <;> cases μ <;>
      simp [Mark.orientValue, List.ofFn_succ, Matrix.det_fin_three, Fin.sum_univ_three]
    ring
  · cases μ <;> simp [Mark.orientValue, List.ofFn_succ]

/-- Differences of means are means of differences. -/
theorem sum_smul_differences {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hW : ∀ i, ∑ j, W i j = 1) (q : Fin (k + 1) → V)
    (a : Fin k) :
    (∑ j, W a.succ j • q j) - ∑ j, W 0 j • q j =
      ∑ j : Fin k, (W a.succ j.succ - W 0 j.succ) • (q j.succ - q 0) := by
  simp only [sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => W 0 j • q j)]
  have h := hW a.succ
  have h' := hW 0
  rw [Fin.sum_univ_succ] at h h'
  rw [show ∑ j : Fin k, W a.succ j.succ = 1 - W a.succ 0 by linarith,
    show ∑ j : Fin k, W 0 j.succ = 1 - W 0 0 by linarith]
  module

/-- Replacing the points of a frame by means of themselves multiplies the value of a mark by the
determinant of the weights. -/
theorem Mark.orientValue_means (μ : Mark L) {k : ℕ} (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hW : ∀ i, ∑ j, W i j = 1) (q : Fin (k + 1) → Fin 3 → ℝ) (tl : List (Fin 3 → ℝ)) :
    μ.orientValue
        ((List.ofFn fun a : Fin k => (∑ j, W a.succ j • q j) - ∑ j, W 0 j • q j) ++ tl) =
      W.det * μ.orientValue ((List.ofFn fun a : Fin k => q a.succ - q 0) ++ tl) := by
  simp only [sum_smul_differences W hW, det_eq_det_differences W hW]
  exact orientValue_linearChange μ (Matrix.of fun a j : Fin k => W a.succ j.succ - W 0 j.succ)
    (fun j => q j.succ - q 0) tl

namespace StratifiedComplex

variable {c : ℕ} {K P : StratifiedComplex L c}

/-- Means of points of one simplex lie in the realisation. -/
theorem mean_mem_points {s : Finset ℕ} (hs : s ∈ P.faces) {k : ℕ} (p : Fin k → P.Space)
    (hps : ∀ a, P.support (p a).1 ⊆ s) {w : Fin k → ℝ} (hw : w ∈ stdSimplex ℝ (Fin k)) :
    ∑ a, w a • (p a).1 ∈ P.points := by
  refine mem_points_of_mem_faces hs (fun v => ?_) (fun v hv => ?_) ?_
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hw.1 a) ((p a).2.1 v)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun a _ => by
      rw [eq_zero_of_support_subset (p a) (hps a) hv, mul_zero]
  · have h1 : ∀ a, ∑ v ∈ s, (p a).1 v = 1 := fun a =>
      sum_eq_one P _ (subset_vertexFinset hs) (hps a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1, mul_one, hw.2]

/-- The vertices of a simplex are a frame of determinant one. -/
theorem exists_vertexFrame {s : Finset ℕ} {k : ℕ} (hs : s.card = k) (hsf : s ∈ P.faces) :
    ∃ p : Fin k → P.Space, (∀ a, P.support (p a).1 ⊆ s) ∧ frameDet s hs (fun a => (p a).1) = 1 := by
  refine ⟨fun a => ⟨_, single_mem_points (mem_vertices_of_mem hsf (s.orderEmbOfFin_mem hs a))⟩,
    fun a v hv => ?_, ?_⟩
  · by_contra hvs
    exact (Finset.mem_filter.1 hv).2 (Pi.single_eq_of_ne
      (ne_of_mem_of_not_mem (s.orderEmbOfFin_mem hs a) hvs).symm _)
  · refine (congrArg Matrix.det ?_).trans Matrix.det_one
    ext i j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- In a straight drawing of a simplex a frame in it has the value of the edges times its
determinant. -/
theorem orientValue_evalAt (m : Mark L) {s : Finset ℕ} {k : ℕ} (hs : s.card = k + 1)
    (hsf : s ∈ P.faces) (q : Fin (k + 1) → P.Space) (hqs : ∀ i, P.support (q i).1 ⊆ s)
    (g : ℕ → Fin 3 → ℝ) (tl : List (Fin 3 → ℝ)) :
    m.orientValue ((List.ofFn fun a : Fin k => evalAt P g (q a.succ) - evalAt P g (q 0)) ++ tl) =
      frameDet s hs (fun i => (q i).1) * m.orientValue ((List.ofFn fun a : Fin k =>
        g (s.orderEmbOfFin hs a.succ) - g (s.orderEmbOfFin hs 0)) ++ tl) := by
  have hsum : ∀ {M : Type} [AddCommMonoid M] (F : ℕ → M),
      ∑ v ∈ s, F v = ∑ j, F (s.orderEmbOfFin hs j) := fun F => by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    rfl
  simp only [fun i => (evalAt_eq_sum P g (q i) (subset_vertexFinset hsf) (hqs i)).trans (hsum _)]
  exact m.orientValue_means (Matrix.of fun i j => (q i).1 (s.orderEmbOfFin hs j))
    (fun i => (hsum _).symm.trans (sum_eq_one P _ (subset_vertexFinset hsf) (hqs i)))
    (fun j => g (s.orderEmbOfFin hs j)) tl

namespace PictureIso

variable {S : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark L} {ν : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- An isomorphism onto a picture keeps strata and decorations. -/
theorem labelAt_eq (φ : P.PictureIso S μ ν) (x : P.Space) :
    P.labelAt x = some (μ (φ.toHomeomorph x).1).stratum := by
  obtain ⟨Q, g, e, hQ, h⟩ := φ.exists_iso
  exact (e.labelAt_eq x).symm.trans (hQ _ _ (h x)).1

/-- An isomorphism onto a picture is piecewise linear. -/
theorem isPL (φ : P.PictureIso S μ ν) (x : P.Space) :
    PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ φ.toHomeomorph) x := by
  obtain ⟨Q, g, e, -, h⟩ := φ.exists_iso
  let a : (ℕ → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    ∑ v ∈ Q.vertexFinset, (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (g v)
  exact ((PL.isAffineSelectionAt_of_eventually_eq_affine (f := fun y : Q.Space => a y.1)
    a.toAffineMap (.of_forall fun _ => rfl)).comp (e.isPL x)
      e.toHomeomorph.continuous.continuousAt).congr_of_eventuallyEq
        (.of_forall fun y => by simp [h, a])

/-- The inverse of an isomorphism onto a picture is piecewise linear. -/
theorem isPL_symm (φ : P.PictureIso S μ ν) (y : S) :
    PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ φ.toHomeomorph.symm) y := by
  classical
  obtain ⟨Q, g, e, -, h⟩ := φ.exists_iso
  let d : S ≃ₜ Q.Space := φ.toHomeomorph.symm.trans e.toHomeomorph
  have hd : ∀ z, evalAt Q g (d z) = z.1 := fun z =>
    (h _).symm.trans (congrArg Subtype.val (φ.toHomeomorph.apply_symm_apply z))
  have hg : Function.Injective (evalAt Q g) := fun x x' hx => by
    obtain ⟨z, rfl⟩ := d.surjective x
    obtain ⟨z', rfl⟩ := d.surjective x'
    exact congrArg d (Subtype.ext ((hd z).symm.trans (hx.trans (hd z'))))
  choose a ha using fun t : Q.faces => exists_affine_inverse hg t.2
  have : Fintype Q.faces := Q.finite_faces.fintype
  have hd' : PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ d) y :=
    ⟨univ, univ_mem, Finset.univ.image a, fun z _ => ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ ⟨_, (d z).2.2.2.1⟩), by
        rw [← hd z]
        exact (ha ⟨_, (d z).2.2.2.1⟩ (d z) subset_rfl).symm⟩⟩
  exact ((e.isPL_symm _).comp hd' d.continuous.continuousAt).congr_of_eventuallyEq
    (.of_forall fun z => congrArg Subtype.val (e.toHomeomorph.symm_apply_apply _).symm)

/-- An isomorphism onto a picture after an isomorphism of complexes. -/
def comp (φ : P.PictureIso S μ ν) (e : Iso K P) : K.PictureIso S μ ν where
  toHomeomorph := e.toHomeomorph.trans φ.toHomeomorph
  exists_iso := by
    obtain ⟨Q, g, e', hQ, h⟩ := φ.exists_iso
    exact ⟨Q, g, e.trans e', hQ, fun x => h (e.toHomeomorph x)⟩

/-- **Orientations are preserved.** Inside every frame of a stratum there is a smaller one that is
carried affinely to a frame with the sign of the picture, read at any point of it. -/
theorem exists_frame (φ : P.PictureIso S μ ν) {s : Finset ℕ} {k : ℕ} (hs : s.card = k + 1)
    (hsT : P.IsTop s) (p : Fin (k + 1) → P.Space) (hps : ∀ a, P.support (p a).1 ⊆ s)
    (h0 : frameDet s hs (fun a => (p a).1) ≠ 0) :
    ∃ (W : Fin (k + 1) → stdSimplex ℝ (Fin (k + 1))) (q : Fin (k + 1) → P.Space),
      (∀ i a, 0 < (W i).1 a) ∧ (Matrix.of fun i j => (W i).1 j).det ≠ 0 ∧
      (∀ i, (q i).1 = ∑ a, (W i).1 a • (p a).1) ∧
      ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∃ x : P.Space, x.1 = ∑ i, w i • (q i).1 ∧
        (φ.toHomeomorph x).1 = ∑ i, w i • (φ.toHomeomorph (q i)).1 ∧
        0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun i => (q i).1) *
          (μ (φ.toHomeomorph x).1).orientValue ((List.ofFn fun a : Fin k =>
            (φ.toHomeomorph (q a.succ)).1 - (φ.toHomeomorph (q 0)).1) ++
              ν (φ.toHomeomorph x).1) := by
  obtain ⟨Q, g, e, hQ, hg⟩ := φ.exists_iso
  let ψ : stdSimplex ℝ (Fin (k + 1)) → P.Space := fun w =>
    ⟨_, mean_mem_points hsT.mem_faces p hps w.2⟩
  let a : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℕ → ℝ := Fintype.linearCombination ℝ fun i => (p i).1
  have ha : ∀ w : stdSimplex ℝ (Fin (k + 1)), (ψ w).1 = a w.1 := fun w => by
    rw [Fintype.linearCombination_apply]
  have hψ : Continuous ψ := continuous_induced_rng.2 (continuous_pi fun v =>
    ((((LinearMap.proj v).comp a).continuous_of_finiteDimensional.comp
      continuous_subtype_val).congr fun w => (congrFun (ha w) v).symm))
  -- a smaller tuple that goes affinely into one simplex
  obtain ⟨W, u, hD, hr⟩ := exists_affine_piece k.succ_pos (fun w => (e.toHomeomorph (ψ w)).1)
    Q.vertexFinset (fun w v hv => (e.toHomeomorph (ψ w)).2.2.1 v hv)
    (continuous_subtype_val.comp (e.toHomeomorph.continuous.comp hψ)) fun w =>
      (e.isPL _).comp (PL.isAffineSelectionAt_of_eventually_eq_affine a.toAffineMap
        (Eventually.of_forall ha)) hψ.continuousAt
  set q : Fin (k + 1) → P.Space := fun i => ψ (W i)
  have mean : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∃ x : P.Space, x.1 = ∑ i, w i • (q i).1 ∧
      (e.toHomeomorph x).1 = ∑ i, w i • (e.toHomeomorph (q i)).1 ∧
        Q.support (e.toHomeomorph x).1 = u := fun w hw => by
    obtain ⟨m, -, hm, hme, hmu⟩ := hr w hw
    refine ⟨ψ m, ?_, hme, Finset.ext fun v => (ne_zero_iff_mem_support _ v).symm.trans (hmu v)⟩
    simp only [q, ha, hm, map_sum, map_smul]
  have hWpos : ∀ i l, 0 < (W i).1 l := fun i => by
    obtain ⟨m, hm0, hm, -⟩ := hr _ (single_mem_stdSimplex ℝ i)
    rwa [hm, show ∑ c, (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) c • (W c).1 = (W i).1 by
      simp [Pi.single_apply, ite_smul]] at hm0
  have hqs : ∀ i, P.support (q i).1 = s :=
    fun i => support_eq_of_pos hps h0 (hWpos i) rfl
  have hqu : ∀ i, Q.support (e.toHomeomorph (q i)).1 = u := fun i => by
    obtain ⟨x, hx, -, hxu⟩ := mean _ (single_mem_stdSimplex ℝ i)
    obtain rfl : x = q i := Subtype.ext (hx.trans (by simp [Pi.single_apply, ite_smul]))
    exact hxu
  have hdq : frameDet s hs (fun i => (q i).1) =
      (Matrix.of fun i j => (W i).1 j).det * frameDet s hs (fun i => (p i).1) :=
    frameDet_sum_smul s hs _ _
  have hq0 : frameDet s hs (fun i => (q i).1) ≠ 0 := hdq ▸ mul_ne_zero hD h0
  -- the simplex is top in its stratum
  obtain ⟨σ, hσ, hσc⟩ := id hsT
  have hlab : Q.label u = some σ := by
    have h := e.labelAt_eq (q 0)
    simp only [labelAt, hqu, hqs, hσ] at h
    exact h
  have hli : LinearIndependent ℝ fun i => (e.toHomeomorph (q i)).1 := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    refine Fintype.linearIndependent_iff.1 (linearIndependent_of_frameDet_ne_zero hq0) b
      (sum_smul_eq_zero_of_affine k.succ_pos _ _ (fun w hw w' hw' h => ?_) hb)
    obtain ⟨x, hx1, hx2, -⟩ := mean w hw
    obtain ⟨x', hx1', hx2', -⟩ := mean w' hw'
    rw [← hx1, ← hx1', e.toHomeomorph.injective (Subtype.ext (hx2.trans (h.trans hx2'.symm)))]
  have husub : ∀ i, ∀ v ∉ u, (e.toHomeomorph (q i)).1 v = 0 :=
    fun i v hv => eq_zero_of_support_subset _ (hqu i).le hv
  have hu : u.card = k + 1 :=
    le_antisymm (by have := Q.card_le hlab; omega) (card_le_of_linearIndependent husub hli)
  have h1 := e.orientation_eq s u (k + 1) hs hu q hsT ⟨σ, hlab, by omega⟩ (fun i => (hqs i).le)
    (fun i => (hqu i).le) (fun w hw => let ⟨x, hx1, hx2, _⟩ := mean w hw; ⟨x, hx1, hx2⟩) hq0
    (frameDet_ne_zero hu husub hli)
  -- the drawing is linear on it
  refine ⟨W, q, hWpos, hD, fun i => rfl, fun w hw => ?_⟩
  obtain ⟨x, hx, hxe, hxu⟩ := mean w hw
  refine ⟨x, hx, ?_, ?_⟩
  · simp only [hg, hxe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
      Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  · have key : ∀ t, Q.support (e.toHomeomorph x).1 = t → ∀ ht : t.card = k + 1, Q.IsTop t →
        0 < ((Q.orient t : ℤ) : ℝ) * (μ (φ.toHomeomorph x).1).orientValue
          ((List.ofFn fun a : Fin k => g (t.orderEmbOfFin ht a.succ) - g (t.orderEmbOfFin ht 0)) ++
            ν (φ.toHomeomorph x).1) := by
      rintro _ rfl ht hT
      exact (hQ _ _ (hg x)).2 k ht hT
    have h2 := key u hxu hu ⟨σ, hlab, by omega⟩
    have h3 := orientValue_evalAt (μ (φ.toHomeomorph x).1) hu (mem_faces.2 (by rw [hlab]; rfl))
      (fun i => e.toHomeomorph (q i)) (fun i => (hqu i).le) g (ν (φ.toHomeomorph x).1)
    simp only [evalAt, ← hg] at h3
    rw [h3]
    refine pos_of_mul_pos_right (a := ((Q.orient u : ℤ) : ℝ) ^ 2) ?_ (sq_nonneg _)
    refine (mul_pos h1 h2).trans_eq ?_
    ring

/-- For an isomorphism that is linear on simplices, every frame in a top simplex has an inner point
at which the edges of the simplex have the sign of the picture. -/
theorem exists_point (φ : P.PictureIso S μ ν) {g : ℕ → Fin 3 → ℝ}
    (hg : ∀ x, (φ.toHomeomorph x).1 = evalAt P g x) {s : Finset ℕ} {k : ℕ} (hs : s.card = k + 1)
    (hsT : P.IsTop s) (p : Fin (k + 1) → P.Space) (hps : ∀ a, P.support (p a).1 ⊆ s)
    (h0 : frameDet s hs (fun a => (p a).1) ≠ 0) :
    ∃ (w : stdSimplex ℝ (Fin (k + 1))) (x : P.Space), (∀ a, 0 < w.1 a) ∧
      x.1 = ∑ a, w.1 a • (p a).1 ∧ P.support x.1 = s ∧
      0 < ((P.orient s : ℤ) : ℝ) * (μ (φ.toHomeomorph x).1).orientValue ((List.ofFn fun a : Fin k =>
        g (s.orderEmbOfFin hs a.succ) - g (s.orderEmbOfFin hs 0)) ++ ν (φ.toHomeomorph x).1) := by
  obtain ⟨W, q, hW, hD, hq, h⟩ := φ.exists_frame hs hsT p hps h0
  obtain ⟨x, hx, -, hpos⟩ := h _ (single_mem_stdSimplex ℝ 0)
  obtain rfl : x = q 0 := Subtype.ext (hx.trans (by simp [Pi.single_apply, ite_smul]))
  have hqs : ∀ i, P.support (q i).1 = s := fun i => support_eq_of_pos hps h0 (hW i) (hq i)
  refine ⟨W 0, q 0, hW 0, hq 0, hqs 0, ?_⟩
  simp only [hg] at hpos ⊢
  rw [orientValue_evalAt _ hs hsT.mem_faces q (fun i => (hqs i).le)] at hpos
  refine pos_of_mul_pos_right (a := frameDet s hs (fun i => (q i).1) ^ 2) ?_ (sq_nonneg _)
  refine hpos.trans_eq ?_
  ring

/-- For an isomorphism that is linear on simplices, every top simplex has an inner point at which
its edges have the sign of the picture. -/
theorem exists_point_of_isTop (φ : P.PictureIso S μ ν) {g : ℕ → Fin 3 → ℝ}
    (hg : ∀ x, (φ.toHomeomorph x).1 = evalAt P g x) {s : Finset ℕ} {k : ℕ} (hs : s.card = k + 1)
    (hsT : P.IsTop s) :
    ∃ x : P.Space, P.support x.1 = s ∧ 0 < ((P.orient s : ℤ) : ℝ) *
      (μ (φ.toHomeomorph x).1).orientValue ((List.ofFn fun a : Fin k =>
        g (s.orderEmbOfFin hs a.succ) - g (s.orderEmbOfFin hs 0)) ++ ν (φ.toHomeomorph x).1) := by
  obtain ⟨p, hps, hp⟩ := exists_vertexFrame hs hsT.mem_faces
  obtain ⟨-, x, -, -, hx, h⟩ := φ.exists_point hg hs hsT p hps (hp ▸ one_ne_zero)
  exact ⟨x, hx, h⟩

end PictureIso

end StratifiedComplex

end DefectTQFT

end
