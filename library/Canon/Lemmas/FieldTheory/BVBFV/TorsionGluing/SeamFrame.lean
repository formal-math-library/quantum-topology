/-
The frame of the seam made of classes adapted to the sequence of the gluing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Blocks
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Differential
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.FrameBases

/-!
# The adapted frame of a gluing

For bases adapted to the sequence of a gluing, with dual classes, the vectors which are not
cycles are those of `H(M₁, ∂₁M₁)` with a connecting class and the duals of these classes.  The
frame they give is, up to a map of determinant `±1` in every degree, the basis of the residual
fields of the two pieces made of the adapted bases (`BVBFV.exists_seamFrame`).

## Main definitions

* `BVBFV.dualSign n p`: the sign of the BV pairing in degree `p`.
* `BVBFV.frameIndex n r`, `BVBFV.frameDegree`: the vectors which are not cycles and their degrees.
* `BVBFV.frameVector`, `BVBFV.boundaryVector`, `BVBFV.testVector`: the vectors which are not
  cycles, their boundaries, and vectors pairing with these to the unit matrix.
* `BVBFV.seamMap`: a map of the residual fields of the two pieces given by blocks.

## Main results

* `BVBFV.exists_seamFrame`
-/

open scoped Manifold ContDiff
open Module AlgebraicTopology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The sign of the BV pairing on classes of degree `p` of `H(M, ∂₁M)`. -/
def dualSign (n p : ℕ) : ℝ :=
  (-1) ^ (1 + n * (1 + p))

theorem dualSign_mul_self (n p : ℕ) : dualSign n p * dualSign n p = 1 := by
  rw [dualSign, ← mul_pow]
  norm_num

/-- Two labels for each connecting class. -/
abbrev frameIndex (n : ℕ) (r : ℕ → ℕ) : Type :=
  (Σ j : Fin (n + 1), Fin (r (j + 1))) ⊕ Σ j : Fin (n + 1), Fin (r (j + 1))

/-- The degrees of the vectors with these labels. -/
def frameDegree (n : ℕ) (r : ℕ → ℕ) : frameIndex n r → ℤ :=
  Sum.elim (fun x => 1 - ((x.1 : ℕ) : ℤ)) fun x => (n : ℤ) - 1 - (n + 1 - (x.1 + 1) : ℕ)

/-- A product of maps on a set with at most one member, at a vector with one entry. -/
theorem piMap_single {κ : Type*} [Subsingleton κ] [DecidableEq κ] {M N : κ → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, Module ℝ (M k)] [∀ k, AddCommGroup (N k)]
    [∀ k, Module ℝ (N k)] (f : ∀ k, M k →ₗ[ℝ] N k) (k : κ) (x : M k) :
    LinearMap.piMap f (Pi.single k x) = Pi.single k (f k x) := by
  funext j
  obtain rfl := Subsingleton.elim k j
  simp

theorem abs_det_piMap_eq_one {κ : Type*} [Subsingleton κ] {M : κ → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, Module ℝ (M k)] (f : ∀ k, M k →ₗ[ℝ] M k)
    (hf : ∀ k, |LinearMap.det (f k)| = 1) : |LinearMap.det (LinearMap.piMap f)| = 1 := by
  rw [det_piMap_of_subsingleton]
  exact finprod_induction (fun x : ℝ => |x| = 1) abs_one
    (fun x y hx hy => by rw [abs_mul, hx, hy, one_mul]) hf

variable {n : ℕ}

/-- Dual families are bases, with coordinates given by the pairing. -/
theorem exists_dualBasis {P : PolarisedManifold n} {p : ℕ} (hp : p ≤ n + 1) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : Basis ι ℝ (P.cohomologyA p))
    {y : ι → P.cohomologyB (n + 1 - p)}
    (hy : ∀ i l, classPairing P p (n + 1 - p) (y i) (a l) = if i = l then dualSign n p else 0) :
    ∃ β : Basis ι ℝ (P.cohomologyB (n + 1 - p)), ⇑β = y ∧
      ∀ v i, β.repr v i = dualSign n p * classPairing P p (n + 1 - p) v (a i) := by
  obtain ⟨β, hβ⟩ := exists_basis_of_dual
    (((-1 : ℝ) ^ (1 + n * (1 + p))) • classPairing P p (n + 1 - p)) a (v := y)
    (fun i l => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hy, mul_ite, mul_zero]
      exact if_congr Iff.rfl (dualSign_mul_self n p) rfl)
    (eq_zero_of_smul_classPairing_right P hp)
  exact ⟨β, hβ, repr_eq_mul_of_dual _ a β (dualSign_mul_self n p) (by rw [hβ]; exact hy)⟩

variable {P₁ P₂ P : PolarisedManifold n}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {G : BoundaryGluing P₁ P₂ P}
  {a : ∀ q, relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q}
  {b' : ∀ q, relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q}
  {δ : ∀ q, relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q →ₗ[ℤ]
    relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) (q + 1)}
  {aR : ∀ q, P₂.cohomologyA q →ₗ[ℝ] P.cohomologyA q}
  {bR : ∀ q, P.cohomologyA q →ₗ[ℝ] P₁.cohomologyA q}
  {δR : ∀ q, P₁.cohomologyA q →ₗ[ℝ] P₂.cohomologyA (q + 1)}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  {r s t : ℕ → ℕ} {bA : ∀ q, Basis (Fin (r q) ⊕ Fin (s q)) ℝ (P₂.cohomologyA q)}
  {bB : ∀ q, Basis (Fin (s q) ⊕ Fin (t q)) ℝ (P.cohomologyA q)}
  {bC : ∀ q, Basis (Fin (t q) ⊕ Fin (r (q + 1))) ℝ (P₁.cohomologyA q)}
  {yA : ∀ p, Fin (r p) ⊕ Fin (s p) → P₂.cohomologyB (n + 1 - p)}
  {yB : ∀ p, Fin (s p) ⊕ Fin (t p) → P.cohomologyB (n + 1 - p)}
  {yC : ∀ p, Fin (t p) ⊕ Fin (r (p + 1)) → P₁.cohomologyB (n + 1 - p)}
  (hG : IsGluingSequence G a b' δ aR bR δR)
  (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
  (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
  (hDQ : ∀ g h v w, pairForm b₁ b₂ (g - 1) h (D g (g - 1) v) w = G.seamBilin g h v w)
  (ha₀ : ∀ q i, aR q (bA q (.inl i)) = 0) (ha : ∀ q i, aR q (bA q (.inr i)) = bB q (.inl i))
  (hb₀ : ∀ q i, bR q (bB q (.inl i)) = 0) (hbR : ∀ q i, bR q (bB q (.inr i)) = bC q (.inl i))
  (hd₀ : ∀ q i, δR q (bC q (.inl i)) = 0)
  (hd : ∀ q i, δR q (bC q (.inr i)) = bA (q + 1) (.inl i))
  (hyA : ∀ p ≤ n + 1, ∀ i l,
    classPairing P₂ p (n + 1 - p) (yA p i) (bA p l) = if i = l then dualSign n p else 0)
  (hyB : ∀ p ≤ n + 1, ∀ i l,
    classPairing P p (n + 1 - p) (yB p i) (bB p l) = if i = l then dualSign n p else 0)
  (hyC : ∀ p ≤ n + 1, ∀ i l,
    classPairing P₁ p (n + 1 - p) (yC p i) (bC p l) = if i = l then dualSign n p else 0)

include hG hΦ ha₀ ha hyA hyB in
/-- The `b₂` of the classes dual to extended ones and to the others. -/
theorem componentB_identification_dual {p : ℕ} (hp : p ≤ n + 1) :
    (∀ i, componentB P₂ (n + 1 - p)
      (Φ _ (residualB P (n + 1 - p) (yB p (.inl i)))).2 = yA p (.inr i)) ∧
    ∀ i, componentB P₂ (n + 1 - p) (Φ _ (residualB P (n + 1 - p) (yB p (.inr i)))).2 = 0 := by
  obtain ⟨β, hβ, hrepr⟩ := exists_dualBasis hp (bA p) (hyA p hp)
  constructor <;> intro i <;> refine β.repr.injective (Finsupp.ext fun l => ?_) <;>
    rw [hrepr, hG.classPairing_componentB_identification hΦ (by omega)]
  · rw [← hβ, Basis.repr_self]
    rcases l with l | l
    · simp [ha₀]
    · rw [ha, hyB p hp]
      rcases eq_or_ne i l with rfl | hil <;> simp [*, dualSign_mul_self]
  · rw [map_zero]
    rcases l with l | l
    · simp [ha₀]
    · rw [ha, hyB p hp]
      simp

include hG hb₁ hb₂ hb hΦ ha₀ ha hb₀ hbR in
/-- The maps carrying the adapted bases of `H(M₁, ∂₁M₁)` and `H(M₂, ∂₁M₂)` to the frame. -/
theorem exists_blocksA (p : ℕ) (c : ℝ) (hc : |c| = 1) :
    ∃ (M₁ : P₁.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p)
      (T : P₁.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
      (M₂ : P₂.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p),
      |LinearMap.det M₁| = 1 ∧ |LinearMap.det M₂| = 1 ∧
      (∀ i, ((residualA P₁ p (M₁ (bC p (.inl i))), residualA P₂ p (T (bC p (.inl i)))) :
          PairResidual P₁ P₂ (1 - p)) = Φ _ (residualA P p (bB p (.inr i)))) ∧
      (∀ i, M₁ (bC p (.inr i)) = c • bC p (.inr i) ∧ T (bC p (.inr i)) = 0) ∧
      (∀ i, M₂ (bA p (.inl i)) = bA p (.inl i)) ∧
      ∀ i, ((0, residualA P₂ p (M₂ (bA p (.inr i)))) : PairResidual P₁ P₂ (1 - p)) =
        Φ _ (residualA P p (bB p (.inl i))) := by
  set τ := fun x => componentA P₂ p (Φ _ (residualA P p x)).2
  set M₁ := (bC p).constr ℝ (Sum.elim (fun i => bC p (.inl i)) fun i => c • bC p (.inr i))
  set T := (bC p).constr ℝ (Sum.elim (fun i => τ (bB p (.inr i))) fun _ => 0)
  set M₂ := (bA p).constr ℝ (Sum.elim (fun i => bA p (.inl i)) fun i => τ (bB p (.inl i)))
  have hdet₂ : |LinearMap.det M₂| = 1 := by
    by_cases hp : p ≤ n + 1
    · refine abs_det_eq_one_of_blocks (bA p) M₂ (fun _ => 1) (fun _ => 1) (fun _ => abs_one)
        (fun _ => abs_one) (fun i => by simp [M₂]) fun l l' => ?_
      have h := hG.extension_componentA_identification hb₁ hb₂ hb hΦ hp (bA p (.inr l))
      rw [ha] at h
      have h' : (bA p).repr (τ (bB p (.inl l))) (.inr l') = (bB p).repr
          (aR p (τ (bB p (.inl l)))) (.inl l') := by
        refine (LinearMap.congr_fun ((bA p).ext (f₁ := (bB p).coord (.inl l') ∘ₗ aR p)
          (f₂ := (bA p).coord (.inr l')) fun z => ?_) (τ (bB p (.inl l)))).symm
        rcases z with i | i
        · simp [ha₀]
        · rcases eq_or_ne i l' with rfl | hi <;> simp [*]
      rw [show M₂ (bA p (.inr l)) = τ (bB p (.inl l)) by simp [M₂], h', h, Basis.repr_self]
      rcases eq_or_ne l l' with rfl | hl <;> simp [*]
    · have := subsingleton_cohomologyA P₂ (not_le.1 hp)
      rw [LinearMap.det_eq_one_of_subsingleton, abs_one]
  refine ⟨M₁, T, M₂, abs_det_eq_one_of_blocks (bC p) M₁ (fun _ => 1) (fun _ => c) (fun _ => abs_one)
    (fun _ => hc) (fun i => by simp [M₁]) (fun l l' => ?_), hdet₂, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_⟩
  · rcases eq_or_ne l l' with rfl | hl <;> simp [M₁, *]
  · rw [hG.identification_residualA hΦ, hbR]
    simp [M₁, T, τ]
  · simp [M₁, T]
  · simp [M₂]
  · rw [hG.identification_residualA hΦ, hb₀, map_zero]
    simp [M₂, τ]

include hG hb₁ hb₂ hb hΦ ha₀ ha hbR hyA hyB hyC in
/-- The maps carrying the dual classes to the frame. -/
theorem exists_blocksB {p : ℕ} (hp : p ≤ n + 1) (c : ℝ) (hc : |c| = 1) :
    ∃ (M₁ : P₁.cohomologyB (n + 1 - p) →ₗ[ℝ] P₁.cohomologyB (n + 1 - p))
      (T : P₂.cohomologyB (n + 1 - p) →ₗ[ℝ] P₁.cohomologyB (n + 1 - p))
      (M₂ : P₂.cohomologyB (n + 1 - p) →ₗ[ℝ] P₂.cohomologyB (n + 1 - p)),
      |LinearMap.det M₁| = 1 ∧ |LinearMap.det M₂| = 1 ∧
      (∀ i, ((residualB P₁ (n + 1 - p) (M₁ (yC p (.inl i))), 0) : PairResidual P₁ P₂ _) =
        Φ _ (residualB P (n + 1 - p) (yB p (.inr i)))) ∧
      (∀ i, M₁ (yC p (.inr i)) = yC p (.inr i)) ∧
      (∀ i, M₂ (yA p (.inl i)) = c • yA p (.inl i) ∧ T (yA p (.inl i)) = 0) ∧
      ∀ i, ((residualB P₁ (n + 1 - p) (T (yA p (.inr i))),
          residualB P₂ (n + 1 - p) (M₂ (yA p (.inr i)))) : PairResidual P₁ P₂ _) =
        Φ _ (residualB P (n + 1 - p) (yB p (.inl i))) := by
  obtain ⟨hρ, hρ₀⟩ := componentB_identification_dual hG hΦ ha₀ ha hyA hyB hp
  obtain ⟨βA, hβA, -⟩ := exists_dualBasis hp (bA p) (hyA p hp)
  obtain ⟨βC, hβC, hrC⟩ := exists_dualBasis hp (bC p) (hyC p hp)
  set σ := fun x => componentB P₁ (n + 1 - p) (Φ _ (residualB P (n + 1 - p) x)).1
  set M₁ := βC.constr ℝ (Sum.elim (fun i => σ (yB p (.inr i))) fun i => yC p (.inr i))
  set T := βA.constr ℝ (Sum.elim (fun _ => 0) fun i => σ (yB p (.inl i)))
  set M₂ := βA.constr ℝ (Sum.elim (fun i => c • yA p (.inl i)) fun i => yA p (.inr i))
  have hM₁ : ∀ x, M₁ (yC p x) =
      Sum.elim (fun i => σ (yB p (.inr i))) (fun i => yC p (.inr i)) x := fun x => by
    rw [← congrFun hβC x, Basis.constr_basis]
  have hM₂ : ∀ x, M₂ (yA p x) =
      Sum.elim (fun i => c • yA p (.inl i)) (fun i => yA p (.inr i)) x := fun x => by
    rw [← congrFun hβA x, Basis.constr_basis]
  have hT : ∀ x, T (yA p x) = Sum.elim (fun _ => 0) (fun i => σ (yB p (.inl i))) x := fun x => by
    rw [← congrFun hβA x, Basis.constr_basis]
  refine ⟨M₁, T, M₂, ?_, abs_det_eq_one_of_blocks βA M₂ (fun _ => c) (fun _ => 1) (fun _ => hc)
    (fun _ => abs_one) (fun i => by rw [hβA, hM₂]; rfl) (fun l l' => ?_), fun i => ?_,
    fun i => hM₁ _, fun i => ⟨hM₂ _, hT _⟩, fun i => ?_⟩
  · refine abs_det_eq_one_of_blocks (βC.reindex (Equiv.sumComm _ _)) M₁ (fun _ => 1) (fun _ => 1)
      (fun _ => abs_one) (fun _ => abs_one) (fun i => by simp [hβC, hM₁]) fun l l' => ?_
    rw [Basis.repr_reindex_apply, Basis.reindex_apply, hβC]
    simp only [Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inr, hM₁, Sum.elim_inl]
    rw [hrC]
    have h := hG.classPairing_identification_add hb₁ hb₂ hb hΦ (bB p (.inr l'))
      (yB p (.inr l))
    rw [hρ₀, map_zero, LinearMap.zero_apply, add_zero, hbR, hyB p hp] at h
    rw [h]
    rcases eq_or_ne l l' with rfl | hl <;> simp [*, dualSign_mul_self]
  · rw [hβA, hM₂, Sum.elim_inr, ← hβA, Basis.repr_self]
    rcases eq_or_ne l l' with rfl | hl <;> simp [*]
  · rw [IsGluingSequence.identification_residualB hΦ, hρ₀, map_zero, hM₁]
    rfl
  · rw [IsGluingSequence.identification_residualB hΦ, hρ, hT, hM₂]
    rfl

/-- The vectors which are not cycles, scaled so that the differential maps them to classes. -/
def frameVector (bC : ∀ q, Basis (Fin (t q) ⊕ Fin (r (q + 1))) ℝ (P₁.cohomologyA q))
    (yA : ∀ p, Fin (r p) ⊕ Fin (s p) → P₂.cohomologyB (n + 1 - p)) (cA cB : ℕ → ℝ) :
    ∀ x : frameIndex n r, PairResidual P₁ P₂ (frameDegree n r x)
  | .inl ⟨j, i⟩ => ((cA j • residualA P₁ j (bC j (.inr i)), 0) :
      PairResidual P₁ P₂ (1 - ((j : ℕ) : ℤ)))
  | .inr ⟨j, i⟩ => ((0, cB j • residualB P₂ (n + 1 - (j + 1)) (yA (j + 1) (.inl i))) :
      PairResidual P₁ P₂ ((n : ℤ) - 1 - (n + 1 - ((j : ℕ) + 1) : ℕ)))

/-- The image under the differential of a vector which is not a cycle. -/
def boundaryVector (bA : ∀ q, Basis (Fin (r q) ⊕ Fin (s q)) ℝ (P₂.cohomologyA q))
    (yC : ∀ p, Fin (t p) ⊕ Fin (r (p + 1)) → P₁.cohomologyB (n + 1 - p)) :
    frameIndex n r → Σ g, PairResidual P₁ P₂ g
  | .inl ⟨j, i⟩ => ⟨1 - ((j : ℕ) + 1 : ℕ), (0, residualA P₂ (j + 1) (bA (j + 1) (.inl i)))⟩
  | .inr ⟨j, i⟩ => ⟨(n : ℤ) - 1 - (n + 1 - (j : ℕ) : ℕ),
      (residualB P₁ (n + 1 - j) (yC j (.inr i)), 0)⟩

/-- Vectors which pair with the boundaries of the frame vectors to the unit matrix. -/
def testVector (bC : ∀ q, Basis (Fin (t q) ⊕ Fin (r (q + 1))) ℝ (P₁.cohomologyA q))
    (yA : ∀ p, Fin (r p) ⊕ Fin (s p) → P₂.cohomologyB (n + 1 - p)) :
    frameIndex n r → Σ g, PairResidual P₁ P₂ g
  | .inl ⟨j, i⟩ => ⟨(n : ℤ) - 1 - (n + 1 - ((j : ℕ) + 1) : ℕ),
      (0, residualB P₂ (n + 1 - (j + 1)) (yA (j + 1) (.inl i)))⟩
  | .inr ⟨j, i⟩ => ⟨1 - ((j : ℕ) : ℤ), (residualA P₁ j (bC j (.inr i)), 0)⟩

include hb₁ hb₂ hyA hyC in
theorem pairForm_boundaryVector_testVector [DecidableEq (frameIndex n r)] (x z : frameIndex n r) :
    pairForm b₁ b₂ (boundaryVector bA yC x).1 (testVector bC yA z).1
      (boundaryVector bA yC x).2 (testVector bC yA z).2 = if x = z then 1 else 0 := by
  rcases x with ⟨j, i⟩ | ⟨j, i⟩ <;> rcases z with ⟨j', i'⟩ | ⟨j', i'⟩
  · show b₁ (1 - ((j : ℕ) + 1 : ℕ)) ((n : ℤ) - 1 - (n + 1 - ((j' : ℕ) + 1) : ℕ)) 0 0 +
      b₂ _ _ (residualA P₂ ((j : ℕ) + 1) (bA (j + 1) (.inl i)))
        (residualB P₂ (n + 1 - ((j' : ℕ) + 1)) (yA (j' + 1) (.inl i'))) = _
    rw [map_zero, zero_add, hb₂.apply_classes_symm]
    by_cases hj : j = j'
    · subst hj
      rw [hyA _ (by omega)]
      rcases eq_or_ne i' i with rfl | hi
      · rw [if_pos rfl, if_pos rfl]
        exact dualSign_mul_self n _
      · simp [hi, Ne.symm hi]
    · rw [classPairing_eq_zero P₂ (by omega)]
      simp [hj]
  · show b₁ (1 - ((j : ℕ) + 1 : ℕ)) (1 - ((j' : ℕ) : ℤ)) 0
        (residualA P₁ (j' : ℕ) (bC j' (.inr i'))) +
      b₂ _ _ (residualA P₂ ((j : ℕ) + 1) (bA (j + 1) (.inl i))) 0 = _
    simp
  · show b₁ ((n : ℤ) - 1 - (n + 1 - (j : ℕ) : ℕ)) ((n : ℤ) - 1 - (n + 1 - ((j' : ℕ) + 1) : ℕ))
        (residualB P₁ (n + 1 - (j : ℕ)) (yC j (.inr i))) 0 +
      b₂ _ _ 0 (residualB P₂ (n + 1 - ((j' : ℕ) + 1)) (yA (j' + 1) (.inl i'))) = _
    simp
  · show b₁ ((n : ℤ) - 1 - (n + 1 - (j : ℕ) : ℕ)) (1 - ((j' : ℕ) : ℤ))
        (residualB P₁ (n + 1 - (j : ℕ)) (yC j (.inr i))) (residualA P₁ (j' : ℕ) (bC j' (.inr i'))) +
      b₂ _ _ 0 0 = _
    rw [map_zero, add_zero, hb₁.apply_classes]
    by_cases hj : j = j'
    · subst hj
      rw [hyC _ (by omega)]
      rcases eq_or_ne i i' with rfl | hi
      · rw [if_pos rfl, if_pos rfl]
        exact dualSign_mul_self n _
      · simp [hi]
    · rw [classPairing_eq_zero P₁ (by omega)]
      simp [hj]

include hb₁ hb₂ hyA hyC in
/-- Vectors whose boundaries are the classes of `boundaryVector` are independent modulo cycles. -/
theorem eq_zero_of_differential_sum {vec : ∀ x, PairResidual P₁ P₂ (frameDegree n r x)}
    (hvec : ∀ x, (⟨frameDegree n r x - 1, D (frameDegree n r x) (frameDegree n r x - 1) (vec x)⟩ :
      Σ g, PairResidual P₁ P₂ g) = boundaryVector bA yC x)
    (g : ℤ) (c : {x // frameDegree n r x = g} → ℝ)
    (hc : D g (g - 1) (∑ x, c x • degreeFamily vec g x) = 0) : c = 0 := by
  classical
  funext z
  have h := congrArg (fun v => pairForm b₁ b₂ (g - 1) (testVector bC yA z.1).1 v
    (testVector bC yA z.1).2) hc
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
    LinearMap.zero_apply] at h
  have hxz : ∀ x : {x // frameDegree n r x = g}, pairForm b₁ b₂ (g - 1) (testVector bC yA z.1).1
      (D g (g - 1) (degreeFamily vec g x)) (testVector bC yA z.1).2 =
        if x.1 = z.1 then 1 else 0 := by
    intro x
    rw [← pairForm_boundaryVector_testVector hb₁ hb₂ hyA hyC x.1 z.1, ← hvec x.1]
    obtain ⟨x, rfl⟩ := x
    rfl
  simp only [hxz, smul_eq_mul, mul_ite, mul_one, mul_zero, ← Subtype.ext_iff] at h
  simpa using h

include hG hb₁ hb₂ hDQ hd₀ hd hyA hyC in
/-- Scalars with which the differential maps the frame vectors to classes. -/
theorem exists_frameScalars : ∃ cA cB : ℕ → ℝ, (∀ j, |cA j| = 1) ∧ (∀ j, |cB j| = 1) ∧
    ∀ x, (⟨frameDegree n r x - 1, D (frameDegree n r x) (frameDegree n r x - 1)
      (frameVector bC yA cA cB x)⟩ : Σ g, PairResidual P₁ P₂ g) = boundaryVector bA yC x := by
  have target : ∀ (g k : ℤ) (v : PairResidual P₁ P₂ g), k = g - 1 →
      (⟨g - 1, D g (g - 1) v⟩ : Σ g, PairResidual P₁ P₂ g) = ⟨k, D g k v⟩ := by
    rintro g k v rfl
    rfl
  have hA : ∀ j, ∃ c : ℝ, |c| = 1 ∧ (j ≤ n → ∀ i,
      D (1 - j) (1 - (j + 1 : ℕ)) (c • residualA P₁ j (bC j (.inr i)), 0) =
        ((0, residualA P₂ (j + 1) (bA (j + 1) (.inl i))) :
          PairResidual P₁ P₂ (1 - (j + 1 : ℕ)))) := fun j => by
    by_cases hj : j ≤ n
    · obtain ⟨c, hc, h⟩ := hG.exists_differential_residualA hb₁ hb₂ hDQ hj
      refine ⟨c⁻¹, by rw [abs_inv, hc, inv_one], fun _ i => ?_⟩
      rw [show ((c⁻¹ • residualA P₁ j (bC j (.inr i)), 0) : PairResidual P₁ P₂ (1 - (j : ℤ))) =
        c⁻¹ • (residualA P₁ j (bC j (.inr i)), 0) from Prod.ext rfl (smul_zero _).symm, map_smul,
        h, smul_smul, inv_mul_cancel₀ (by intro h0; simp [h0] at hc), one_smul, hd]
    · exact ⟨1, abs_one, fun h => absurd h hj⟩
  have hB : ∀ j, ∃ c : ℝ, |c| = 1 ∧ (j ≤ n → ∀ i,
      D ((n : ℤ) - 1 - (n + 1 - (j + 1) : ℕ)) ((n : ℤ) - 1 - (n + 1 - j : ℕ))
        (0, c • residualB P₂ (n + 1 - (j + 1)) (yA (j + 1) (.inl i))) =
      ((residualB P₁ (n + 1 - j) (yC j (.inr i)), 0) :
        PairResidual P₁ P₂ ((n : ℤ) - 1 - (n + 1 - j : ℕ)))) := fun j => by
    by_cases hj : j ≤ n
    · obtain ⟨c, hc, h⟩ := hG.exists_differential_residualB hb₁ hb₂ hDQ (j := j)
        (q := n + 1 - (j + 1)) (q' := n + 1 - j) (by omega) (by omega)
      set l := dualSign n (j + 1) * dualSign n j
      have hl : l * l = 1 := by
        rw [show l * l = dualSign n (j + 1) * dualSign n (j + 1) * (dualSign n j * dualSign n j) by
          ring, dualSign_mul_self, dualSign_mul_self, one_mul]
      have hne : c * l ≠ 0 := mul_ne_zero (by intro h0; simp [h0] at hc)
        (by intro h0; simp [h0] at hl)
      refine ⟨(c * l)⁻¹, ?_, fun _ i => ?_⟩
      · have : |l| = 1 := by simp [l, dualSign]
        rw [abs_inv, abs_mul, hc, this, one_mul, inv_one]
      rw [show ((0, (c * l)⁻¹ • residualB P₂ (n + 1 - (j + 1)) (yA (j + 1) (.inl i))) :
          PairResidual P₁ P₂ ((n : ℤ) - 1 - (n + 1 - (j + 1) : ℕ))) =
        (c * l)⁻¹ • (0, residualB P₂ (n + 1 - (j + 1)) (yA (j + 1) (.inl i))) from
          Prod.ext (smul_zero _).symm rfl, map_smul,
        h (yA (j + 1) (.inl i)) (l • yC j (.inr i)) fun x => ?_, map_smul, smul_smul]
      · rw [show ((l • residualB P₁ (n + 1 - j) (yC j (.inr i)), 0) :
            PairResidual P₁ P₂ ((n : ℤ) - 1 - (n + 1 - j : ℕ))) =
          l • (residualB P₁ (n + 1 - j) (yC j (.inr i)), 0) from Prod.ext rfl (smul_zero _).symm,
          smul_smul, mul_assoc, inv_mul_cancel₀ hne, one_smul]
      · refine LinearMap.congr_fun ((bC j).ext (f₁ := classPairing P₁ j (n + 1 - j)
          (l • yC j (.inr i))) (f₂ := (classPairing P₂ (j + 1) (n + 1 - (j + 1))
            (yA (j + 1) (.inl i))).comp (δR j)) fun z => ?_) x
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hyC j (by omega), LinearMap.comp_apply]
        rcases z with z | z
        · simp [hd₀]
        · rw [hd, hyA (j + 1) (by omega)]
          rcases eq_or_ne i z with rfl | hiz
          · simp [l, mul_assoc, dualSign_mul_self]
          · simp [hiz]
    · exact ⟨1, abs_one, fun h => absurd h hj⟩
  choose cA hcA hA' using hA
  choose cB hcB hB' using hB
  refine ⟨cA, cB, hcA, hcB, fun x => ?_⟩
  rcases x with ⟨j, i⟩ | ⟨j, i⟩
  · exact (target _ (1 - ((j : ℕ) + 1 : ℕ)) _ (by
      simp [frameDegree])).trans (congrArg (Sigma.mk _) (hA' j (by omega) i))
  · exact (target _ ((n : ℤ) - 1 - (n + 1 - (j : ℕ) : ℕ)) _ (by
      simp only [frameDegree, Sum.elim_inr]; omega)).trans
        (congrArg (Sigma.mk _) (hB' j (by omega) i))

section seamMap

variable (M₁ : ∀ p, P₁.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p)
  (T : ∀ p, P₁.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
  (M₂ : ∀ p, P₂.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
  (N₁ : ∀ q, P₁.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q)
  (S : ∀ q, P₂.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q)
  (N₂ : ∀ q, P₂.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q)

/-- The map of the residual fields of the two pieces with these blocks in each degree. -/
def seamMap (g : ℤ) : PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ g where
  toFun v :=
    ((LinearMap.piMap (fun j : {j : ℕ // (j : ℤ) = 1 - g} => M₁ j.1) v.1.1,
      LinearMap.piMap (fun j : {j : ℕ // (j : ℤ) = (n : ℤ) - 1 - g} => N₁ j.1) v.1.2 +
        LinearMap.piMap (fun j : {j : ℕ // (j : ℤ) = (n : ℤ) - 1 - g} => S j.1) v.2.2),
    (LinearMap.piMap (fun j : {j : ℕ // (j : ℤ) = 1 - g} => T j.1) v.1.1 +
        LinearMap.piMap (fun j : {j : ℕ // (j : ℤ) = 1 - g} => M₂ j.1) v.2.1,
      LinearMap.piMap (fun j : {j : ℕ // (j : ℤ) = (n : ℤ) - 1 - g} => N₂ j.1) v.2.2))
  map_add' _ _ := Prod.ext
    (Prod.ext (map_add _ _ _)
      ((congrArg₂ (· + ·) (map_add _ _ _) (map_add _ _ _)).trans (add_add_add_comm _ _ _ _)))
    (Prod.ext ((congrArg₂ (· + ·) (map_add _ _ _) (map_add _ _ _)).trans
      (add_add_add_comm _ _ _ _)) (map_add _ _ _))
  map_smul' _ _ := Prod.ext
    (Prod.ext (map_smul _ _ _)
      ((congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)).trans (smul_add _ _ _).symm))
    (Prod.ext ((congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)).trans
      (smul_add _ _ _).symm) (map_smul _ _ _))

theorem seamMap_residualA (p : ℕ) (x : P₁.cohomologyA p) (x' : P₂.cohomologyA p) :
    seamMap M₁ T M₂ N₁ S N₂ (1 - p) (residualA P₁ p x, residualA P₂ p x') =
      (residualA P₁ p (M₁ p x), residualA P₂ p (T p x + M₂ p x')) := by
  let κ := {j : ℕ // (j : ℤ) = 1 - (1 - (p : ℤ))}
  exact Prod.ext
    (Prod.ext (piMap_single (fun j : κ => M₁ j.1) ⟨p, by ring⟩ x)
      ((congrArg₂ (· + ·) (map_zero _) (map_zero _)).trans (add_zero _)))
    (Prod.ext ((congrArg₂ (· + ·) (piMap_single (fun j : κ => T j.1) ⟨p, by ring⟩ x)
      (piMap_single (fun j : κ => M₂ j.1) ⟨p, by ring⟩ x')).trans
        (Pi.single_add _ _ _).symm) (map_zero _))

theorem seamMap_residualB (q : ℕ) (y : P₁.cohomologyB q) (y' : P₂.cohomologyB q) :
    seamMap M₁ T M₂ N₁ S N₂ _ (residualB P₁ q y, residualB P₂ q y') =
      ((residualB P₁ q (N₁ q y + S q y'), residualB P₂ q (N₂ q y')) :
        PairResidual P₁ P₂ ((n : ℤ) - 1 - q)) := by
  let κ := {j : ℕ // (j : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - (q : ℤ))}
  exact Prod.ext
    (Prod.ext (map_zero _) ((congrArg₂ (· + ·) (piMap_single (fun j : κ => N₁ j.1) ⟨q, by ring⟩ y)
      (piMap_single (fun j : κ => S j.1) ⟨q, by ring⟩ y')).trans (Pi.single_add _ _ _).symm))
    (Prod.ext ((congrArg₂ (· + ·) (map_zero _) (map_zero _)).trans (add_zero _))
      (piMap_single (fun j : κ => N₂ j.1) ⟨q, by ring⟩ y'))

theorem abs_det_seamMap (hM₁ : ∀ p, |LinearMap.det (M₁ p)| = 1)
    (hM₂ : ∀ p, |LinearMap.det (M₂ p)| = 1) (hN₁ : ∀ q, |LinearMap.det (N₁ q)| = 1)
    (hN₂ : ∀ q, |LinearMap.det (N₂ q)| = 1) (g : ℤ) :
    |LinearMap.det (seamMap M₁ T M₂ N₁ S N₂ g)| = 1 := by
  have := fun p => P₁.finiteDimensional_cohomologyA p
  have := fun q => P₁.finiteDimensional_cohomologyB q
  have := fun p => P₂.finiteDimensional_cohomologyA p
  have := fun q => P₂.finiteDimensional_cohomologyB q
  let A₁ := (j : {j : ℕ // (j : ℤ) = 1 - g}) → P₁.cohomologyA j.1
  let B₁ := (j : {j : ℕ // (j : ℤ) = (n : ℤ) - 1 - g}) → P₁.cohomologyB j.1
  let A₂ := (j : {j : ℕ // (j : ℤ) = 1 - g}) → P₂.cohomologyA j.1
  let B₂ := (j : {j : ℕ // (j : ℤ) = (n : ℤ) - 1 - g}) → P₂.cohomologyB j.1
  let e : PairResidual P₁ P₂ g ≃ₗ[ℝ] (A₁ × B₂) × (B₁ × A₂) :=
    { toFun := fun v => ((v.1.1, v.2.2), (v.1.2, v.2.1))
      invFun := fun v => ((v.1.1, v.2.1), (v.2.2, v.1.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let m₁ : A₁ →ₗ[ℝ] A₁ := LinearMap.piMap fun j => M₁ j.1
  let n₂ : B₂ →ₗ[ℝ] B₂ := LinearMap.piMap fun j => N₂ j.1
  let n₁ : B₁ →ₗ[ℝ] B₁ := LinearMap.piMap fun j => N₁ j.1
  let m₂ : A₂ →ₗ[ℝ] A₂ := LinearMap.piMap fun j => M₂ j.1
  let s' : B₂ →ₗ[ℝ] B₁ := LinearMap.piMap fun j => S j.1
  let t' : A₁ →ₗ[ℝ] A₂ := LinearMap.piMap fun j => T j.1
  have hdet : LinearMap.det (seamMap M₁ T M₂ N₁ S N₂ g) =
      LinearMap.det (m₁.prodMap n₂) * LinearMap.det (n₁.prodMap m₂) := by
    rw [← LinearMap.det_conj (seamMap M₁ T M₂ N₁ S N₂ g) e]
    refine det_triangular _ ((s' ∘ₗ LinearMap.snd ℝ A₁ B₂).prod (t' ∘ₗ LinearMap.fst ℝ A₁ B₂)) _ _
      fun v => ?_
    obtain ⟨⟨x, y⟩, z, w⟩ := v
    exact Prod.ext rfl (Prod.ext (add_comm _ _) rfl)
  rw [hdet, LinearMap.det_prodMap, LinearMap.det_prodMap, abs_mul, abs_mul, abs_mul,
    abs_det_piMap_eq_one _ fun j => hM₁ j.1, abs_det_piMap_eq_one _ fun j => hN₂ j.1,
    abs_det_piMap_eq_one _ fun j => hN₁ j.1, abs_det_piMap_eq_one _ fun j => hM₂ j.1]
  norm_num

end seamMap

variable (hker : ∀ g, LinearMap.ker (D g (g - 1)) =
    LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g))
  (hdisj : ∀ g, Disjoint (LinearMap.range (Φ g)) (LinearMap.range (D (g + 1) g)))
  (hΦi : ∀ g, Function.Injective (Φ g))
  {k₁ k₂ k : ℕ → ℕ} {eC : ∀ q, Fin (t q) ⊕ Fin (r (q + 1)) ≃ Fin (k₁ q)}
  {eA : ∀ q, Fin (r q) ⊕ Fin (s q) ≃ Fin (k₂ q)} {eB : ∀ q, Fin (s q) ⊕ Fin (t q) ≃ Fin (k q)}
  {e₁ : GradedBasis (ResidualFields P₁)} {e₂ : GradedBasis (ResidualFields P₂)}
  {u : GradedBasis (ResidualFields P)}
  (he₁ : IsMadeOf (fun p i => bC p ((eC p).symm i)) (fun p i => yC p ((eC p).symm i)) e₁)
  (he₂ : IsMadeOf (fun p i => bA p ((eA p).symm i)) (fun p i => yA p ((eA p).symm i)) e₂)
  (hu : IsMadeOf (fun p i => bB p ((eB p).symm i)) (fun p i => yB p ((eB p).symm i)) u)

include hG hb₁ hb₂ hb hΦ ha₀ ha hb₀ hbR hyA hyB hyC he₁ he₂ hu in
/-- A map of determinant `±1` carrying the adapted bases of the pieces into a family which has
the lifts of the glued basis, the frame vectors and their boundaries. -/
theorem exists_seamMap {cA cB : ℕ → ℝ} (hcA : ∀ j, |cA j| = 1) (hcB : ∀ j, |cB j| = 1)
    {F : ∀ g, Set (PairResidual P₁ P₂ g)}
    (hΦS : ∀ g x, x ∈ Set.range (u g) → Φ g x ∈ F g)
    (hvS : ∀ x, frameVector bC yA cA cB x ∈ F (frameDegree n r x))
    (hμS : ∀ x, (boundaryVector bA yC x).2 ∈ F (boundaryVector bA yC x).1) :
    ∃ L : ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ g,
      (∀ g, |LinearMap.det (L g)| = 1) ∧
      (∀ g i, L g (e₁ g i, 0) ∈ F g) ∧ ∀ g i, L g (0, e₂ g i) ∈ F g := by
  classical
  -- the block maps
  choose M₁ T M₂ hM₁ hM₂ hA₁ hA₁' hA₂ hA₂' using fun p =>
    exists_blocksA hG hb₁ hb₂ hb hΦ ha₀ ha hb₀ hbR p (cA p) (hcA p)
  choose N₁ S N₂ hN₁ hN₂ hB₁ hB₁' hB₂ hB₂' using fun p (hp : p ≤ n + 1) =>
    exists_blocksB hG hb₁ hb₂ hb hΦ ha₀ ha hbR hyA hyB hyC hp (cB (p - 1)) (hcB _)
  obtain ⟨N₁', hN₁', hN₁''⟩ := exists_extend_compl (n := n)
    (C := fun q => P₁.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q) N₁ fun _ _ => LinearMap.id
  obtain ⟨S', hS', -⟩ := exists_extend_compl (n := n)
    (C := fun q => P₂.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q) S fun _ _ => 0
  obtain ⟨N₂', hN₂', hN₂''⟩ := exists_extend_compl (n := n)
    (C := fun q => P₂.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q) N₂ fun _ _ => LinearMap.id
  have hdN₁ : ∀ q, |LinearMap.det (N₁' q)| = 1 := fun q => by
    by_cases hq : q ≤ n + 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
      rw [hN₁' p hp]
      exact hN₁ p hp
    · simp [hN₁'' q (by omega)]
  have hdN₂ : ∀ q, |LinearMap.det (N₂' q)| = 1 := fun q => by
    by_cases hq : q ≤ n + 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
      rw [hN₂' p hp]
      exact hN₂ p hp
    · simp [hN₂'' q (by omega)]
  set L := seamMap M₁ T M₂ N₁' S' N₂'
  have hdetL : ∀ g, |LinearMap.det (L g)| = 1 := abs_det_seamMap _ _ _ _ _ _ hM₁ hM₂ hdN₁ hdN₂
  -- the map on classes
  have hLA₁ : ∀ (p : ℕ) x, L (1 - p) (residualA P₁ p x, 0) =
      (residualA P₁ p (M₁ p x), residualA P₂ p (T p x)) := fun p x => by
    rw [← map_zero (residualA P₂ p), seamMap_residualA]
    simp only [map_zero, add_zero]
  have hLA₂ : ∀ (p : ℕ) x, L (1 - p) (0, residualA P₂ p x) = (0, residualA P₂ p (M₂ p x)) :=
    fun p x => by
    rw [← map_zero (residualA P₁ p), seamMap_residualA]
    simp only [map_zero, zero_add]
  have hLB₁ : ∀ p (hp : p ≤ n + 1) y, L _ (residualB P₁ (n + 1 - p) y, 0) =
      ((residualB P₁ (n + 1 - p) (N₁ p hp y), 0) :
        PairResidual P₁ P₂ ((n : ℤ) - 1 - (n + 1 - p : ℕ))) := fun p hp y => by
    rw [← hN₁' p hp, ← map_zero (residualB P₂ (n + 1 - p)), seamMap_residualB]
    simp only [map_zero, add_zero]
  have hLB₂ : ∀ p (hp : p ≤ n + 1) y, L _ (0, residualB P₂ (n + 1 - p) y) =
      ((residualB P₁ (n + 1 - p) (S p hp y), residualB P₂ (n + 1 - p) (N₂ p hp y)) :
        PairResidual P₁ P₂ ((n : ℤ) - 1 - (n + 1 - p : ℕ))) := fun p hp y => by
    rw [← hN₂' p hp, ← hS' p hp, ← map_zero (residualB P₁ (n + 1 - p)), seamMap_residualB]
    simp only [map_zero, zero_add]
  refine ⟨L, hdetL, fun g i₁ => ?_, fun g i₂ => ?_⟩
  · rcases (he₁ g _).1 ⟨i₁, rfl⟩ with ⟨p, hp, l, hl⟩ | ⟨p, hp, l, hl⟩
    · obtain rfl : g = 1 - (p : ℤ) := congrArg Sigma.fst hl
      simp only [eq_of_heq (Sigma.mk.inj hl).2]
      rw [hLA₁]
      generalize (eC p).symm l = m
      rcases m with m | m
      · rw [hA₁ p m]
        exact hΦS _ _ ((hu _ _).2 (.inl ⟨p, hp, eB p (.inr m), by
          dsimp only
          rw [Equiv.symm_apply_apply]⟩))
      · have hpn : p ≤ n := Nat.le_of_not_lt fun hlt =>
          (bA (p + 1)).ne_zero (.inl m)
            (@Subsingleton.elim _ (subsingleton_cohomologyA P₂ (by omega)) _ _)
        rw [(hA₁' p m).1, (hA₁' p m).2, map_smul, map_zero]
        exact hvS (.inl ⟨⟨p, by omega⟩, m⟩)
    · obtain rfl : g = (n : ℤ) - 1 - ((n + 1 - p : ℕ) : ℤ) := congrArg Sigma.fst hl
      simp only [eq_of_heq (Sigma.mk.inj hl).2]
      rw [hLB₁ p hp]
      generalize (eC p).symm l = m
      rcases m with m | m
      · rw [hB₁ p hp m]
        exact hΦS _ _ ((hu _ _).2 (.inr ⟨p, hp, eB p (.inr m), by
          dsimp only
          rw [Equiv.symm_apply_apply]⟩))
      · have hpn : p ≤ n := Nat.le_of_not_lt fun hlt =>
          (bA (p + 1)).ne_zero (.inl m)
            (@Subsingleton.elim _ (subsingleton_cohomologyA P₂ (by omega)) _ _)
        rw [hB₁' p hp m]
        exact hμS (.inr ⟨⟨p, by omega⟩, m⟩)
  · rcases (he₂ g _).1 ⟨i₂, rfl⟩ with ⟨p, hp, l, hl⟩ | ⟨p, hp, l, hl⟩
    · obtain rfl : g = 1 - (p : ℤ) := congrArg Sigma.fst hl
      simp only [eq_of_heq (Sigma.mk.inj hl).2]
      rw [hLA₂]
      generalize (eA p).symm l = m
      rcases m with m | m
      · obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
          subst h0
          exact (bA 0).ne_zero (.inl m) (hG.injective_real (by rw [ha₀, map_zero]))
        rw [hA₂]
        exact hμS (.inl ⟨⟨j, by omega⟩, m⟩)
      · rw [hA₂' p m]
        exact hΦS _ _ ((hu _ _).2 (.inl ⟨p, hp, eB p (.inl m), by
          dsimp only
          rw [Equiv.symm_apply_apply]⟩))
    · obtain rfl : g = (n : ℤ) - 1 - ((n + 1 - p : ℕ) : ℤ) := congrArg Sigma.fst hl
      simp only [eq_of_heq (Sigma.mk.inj hl).2]
      rw [hLB₂ p hp]
      generalize (eA p).symm l = m
      rcases m with m | m
      · obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
          subst h0
          exact (bA 0).ne_zero (.inl m) (hG.injective_real (by rw [ha₀, map_zero]))
        rw [(hB₂ (j + 1) hp m).1, (hB₂ (j + 1) hp m).2, map_zero, map_smul]
        exact hvS (.inr ⟨⟨j, by omega⟩, m⟩)
      · rw [hB₂' p hp m]
        exact hΦS _ _ ((hu _ _).2 (.inr ⟨p, hp, eB p (.inl m), by
          dsimp only
          rw [Equiv.symm_apply_apply]⟩))

include hG hb₁ hb₂ hb hΦ hDQ ha₀ ha hb₀ hbR hd₀ hd hyA hyB hyC hker hdisj hΦi he₁ he₂ hu in
/-- **The adapted frame.** -/
theorem exists_seamFrame {e₁₂ : GradedBasis (PairResidual P₁ P₂)}
    (he₁₂ : ∀ g, Set.range (e₁₂ g) =
      Set.range (fun i => ((e₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
        Set.range (fun i => ((0, e₂ g i) : PairResidual P₁ P₂ g))) :
    ∃ vec : ∀ x, PairResidual P₁ P₂ (frameDegree n r x),
      (∀ g (c : {x // frameDegree n r x = g} → ℝ),
        D g (g - 1) (∑ x, c x • degreeFamily vec g x) = 0 → c = 0) ∧
      (∀ g, ⊤ ≤ LinearMap.ker (D g (g - 1)) ⊔
        Submodule.span ℝ (Set.range (degreeFamily vec g))) ∧
      ∃ w : GradedBasis (PairResidual P₁ P₂),
        (∀ g, Set.range (w g) = Set.range (frameFamily Φ D u (degreeFamily vec) g)) ∧
        |berezinian e₁₂ w| = 1 := by
  classical
  obtain ⟨cA, cB, hcA, hcB, hμ⟩ :=
    exists_frameScalars hG hb₁ hb₂ hDQ hd₀ hd hyA hyC (bC := bC) (yA := yA)
  set vec := frameVector bC yA cA cB
  refine ⟨vec, ?_⟩
  set E := degreeFamily vec
  have hDE : ∀ g x, (⟨g - 1, D g (g - 1) (E g x)⟩ : Σ g, PairResidual P₁ P₂ g) =
      boundaryVector bA yC x.1 := by
    intro g x
    obtain ⟨x, rfl⟩ := x
    exact hμ x
  have hind : ∀ g (c : {x // frameDegree n r x = g} → ℝ),
      D g (g - 1) (∑ x, c x • E g x) = 0 → c = 0 :=
    eq_zero_of_differential_sum hb₁ hb₂ hyA hyC (bC := bC) hμ
  -- membership in the frame
  have hΦmem : ∀ g x, x ∈ Set.range (u g) → Φ g x ∈ Set.range (frameFamily Φ D u E g) := by
    rintro g _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩
  have hEmem : ∀ x, vec x ∈ Set.range (frameFamily Φ D u E (frameDegree n r x)) := fun x =>
    ⟨.inr (.inl ⟨x, rfl⟩), rfl⟩
  have hμmem : ∀ x, (boundaryVector bA yC x).2 ∈
      Set.range (frameFamily Φ D u E (boundaryVector bA yC x).1) := by
    intro x
    have h1 : frameDegree n r x - 1 = (boundaryVector bA yC x).1 := congrArg Sigma.fst (hμ x)
    refine ⟨.inr (.inr ⟨x, by omega⟩), ?_⟩
    have key : ∀ g (z : {z // frameDegree n r z = g}) (h : g - 1 = (boundaryVector bA yC x).1),
        z.1 = x → D g (boundaryVector bA yC x).1 (E g z) = (boundaryVector bA yC x).2 := by
      rintro g z h rfl
      have h2 := hDE g z
      revert h2
      generalize boundaryVector bA yC z.1 = m at h ⊢
      obtain ⟨m, v⟩ := m
      subst h
      exact fun h2 => eq_of_heq (Sigma.mk.inj h2).2
    exact key _ _ (by ring) rfl
  obtain ⟨L, hdetL, hL₁, hL₂⟩ := exists_seamMap hG hb₁ hb₂ hb hΦ ha₀ ha hb₀ hbR hyA hyB hyC
    he₁ he₂ hu hcA hcB hΦmem hEmem hμmem
  have hmem : ∀ g i, L g (e₁₂ g i) ∈ Set.range (frameFamily Φ D u E g) := fun g i => by
    rcases (he₁₂ g).subset ⟨i, rfl⟩ with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [← hj]
    exacts [hL₁ g j, hL₂ g j]
  have hne : ∀ g, LinearMap.det (L g) ≠ 0 := fun g h0 => by simpa [h0] using hdetL g
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  let w : GradedBasis (PairResidual P₁ P₂) := fun g =>
    have := hS.1 g
    (e₁₂ g).map ((L g).equivOfDetNeZero (hne g))
  have hwv : ∀ g i, w g i = L g (e₁₂ g i) := fun g i => rfl
  have hsub : ∀ g, Set.range (w g) ⊆ Set.range (frameFamily Φ D u E g) := by
    rintro g _ ⟨i, rfl⟩
    exact hwv g i ▸ hmem g i
  have hspan := top_le_ker_sup_span hker u (E := E) hsub
  refine ⟨hind, hspan, w, fun g => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := exists_frame_basis hker hdisj hΦi u hind hspan g
    refine Set.eq_of_subset_of_ncard_le (hsub g) ?_
    rw [← hF, Set.ncard_range_of_injective F.injective,
      Set.ncard_range_of_injective (w g).injective, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ← finrank_eq_card_basis F, ← finrank_eq_card_basis (w g)]
  · rw [berezinian_eq_prod e₁₂ w (s := hS.2.1.toFinset) fun g hg => hS.2.1.mem_toFinset.2 hg,
      Finset.abs_prod]
    refine Finset.prod_eq_one fun g _ => ?_
    have he : ⇑(w g) = L g ∘ e₁₂ g := funext (hwv g)
    rw [he, Basis.det_comp, Basis.det_self, mul_one, abs_zpow, hdetL g, one_zpow]

end BVBFV
