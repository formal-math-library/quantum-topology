import Canon.Bridge.Proofs.StableHomotopy.LevelLift
import Canon.Bridge.Proofs.StableHomotopy.ThomCone
import Canon.Lemmas.StableHomotopy.CoordinateMoves
import Canon.Lemmas.StableHomotopy.FiberExact
import Canon.Lemmas.StableHomotopy.ShellHomotopy

/-!
# The universal family of spheres is the fibre of enlarging the group

The collapse of the universal family of spheres, followed by adding a fixed vector to the frames,
becomes null-homotopic on enlarging the group, so it lifts to the homotopy fibre of that map. Seen
in the loops of the Thom spectrum of the trivial bundle the lift is the loop of the shell, which
deforms to the suspension in the new coordinate; so the lift is a weak equivalence.

## Main definitions

* `StiefelThom.sphereLift`: the lift of the collapse to the homotopy fibre.

## Main statements

* `StiefelThom.weakEquivalences_sphereLift`: it is a weak equivalence.
-/

open Matrix CategoryTheory
open scoped unitInterval

noncomputable section

namespace StiefelThom

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n : ℕ} {P P' : Type}
  {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ}
  [MulAction Γ P] [MulAction Γ' P'] [TopologicalSpace P] [TopologicalSpace P']
  (H : IsSphereQuotient ι ρ ρ') {f : P ≃ₜ P'} (hf : ∀ γ p, f (γ • p) = ι γ • f p)
  [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P']
  (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))

include hf in
omit [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P'] in
/-- The inverse of the equivariant homeomorphism is equivariant. -/
theorem symm_smul_map (γ : Γ) (p : P') : f.symm (ι γ • p) = γ • f.symm p :=
  f.injective (by rw [f.apply_symm_apply, hf, f.apply_symm_apply])

/-- The collapse followed by adding a fixed vector to the frames. -/
def sphereStab :
    spectrum ρ' P' false n ⟶ spectrum (ρ'.comp ι) P true (n + 1) :=
  sphereSpectrumMap H (symm_smul_map hf) hρ' f.symm.continuous ≫
    spectrumStab (φ := MonoidHom.id Γ) (ρ' := ρ'.comp ι) H.map_eq (f := (id : P → P))
      (fun _ _ => rfl) continuous_id true

/-- The null-homotopy of the collapse after enlarging the group. -/
def sphereNull :
    SequentialSpectrum.Homotopy
      (sphereStab H hf hρ' ≫ quotientMap (ρ₁ := ρ'.comp ι) (fun _ => rfl) hf) 0 :=
  let N := (turnMapHomotopy H (f := (id : P' → P')) (fun _ _ => rfl) hρ' continuous_id
      (symm_smul_map hf) f.symm.continuous hf f.continuous
        fun p => (f.apply_symm_apply p).symm).trans
    (sinkMapHomotopy ρ' (f := (id : P' → P')) (fun _ _ => rfl) continuous_id)
  { hom := N.hom
    eval_zero := N.eval_zero.trans (SequentialSpectrum.hom_ext fun q z => by
      change Space.stab (φ := ι) H.map_eq hf (sphereFun H (symm_smul_map hf) z) =
        Space.map (φ := ι) (fun _ => rfl) hf (Space.stab (φ := MonoidHom.id Γ)
          (ρ' := ρ'.comp ι) H.map_eq (f := (id : P → P)) (fun _ _ => rfl)
            (sphereFun H (symm_smul_map hf) z))
      generalize sphereFun H (symm_smul_map hf) z = w
      induction w using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl)
    eval_one := N.eval_one }

/-- The lift of the collapse to the homotopy fibre of enlarging the group. -/
def sphereLift :
    spectrum ρ' P' false n ⟶
      SequentialSpectrum.fiber (quotientMap (ρ₁ := ρ'.comp ι) (fun _ => rfl) hf) :=
  SequentialSpectrum.fiberLift _ (sphereStab H hf hρ') (sphereNull H hf hρ')

/-- The path of the lift, at an aligned point, on its two halves. -/
theorem sphereLift_path {q : ℕ} {x : Disc P' false q n (n + 1)} (hx : Disc.IsAligned x) (v : I) :
    (SequentialSpectrum.Hom.app (sphereLift H hf hρ') q (Space.mk ρ' x)).1.2 v =
      if h : (v : ℝ) ≤ 1 / 2 then
        Space.mk ρ' (Disc.turn (id : P' → P') (Real.cos (2 * v * (Real.pi / 2)))
          (Real.sin (2 * v * (Real.pi / 2))) (Real.cos_sq_add_sin_sq _) ⟨x, hx⟩)
      else Space.mk ρ' (Disc.sink (id : P' → P') ⟨2 * v - 1, by
        constructor <;> linarith [v.2.2]⟩ x) := by
  refine (ContinuousMap.Homotopy.trans_apply _ _ (v, _)).trans ?_
  split_ifs with h
  · exact turnHomotopy_mk H (fun _ _ => rfl) hρ' continuous_id q hx _
  · rfl

omit [TopologicalSpace P'] in
/-- A shell point whose vector lies in the disc is not clipped. -/
theorem Disc.shell_eq_of_vec {q : ℕ} (C : ShellCoeff) (x : Disc P' false q n (n + 1))
    (y : Disc P' false q (n + 1) (n + 1)) (hp : y.1.1 = x.1.1)
    (hB : y.1.2.1 = turnFrame (Real.cos (C.1 * (Real.pi / 2))) (Real.sin (C.1 * (Real.pi / 2)))
      x.1.2.1) (hv : y.1.2.2 = Disc.shellVec C x) : Disc.shell id C x = y := by
  refine Subtype.ext (Prod.ext hp.symm (Prod.ext hB.symm ?_))
  change (max 1 √(shellVec C x ⬝ᵥ shellVec C x))⁻¹ • shellVec C x = y.1.2.2
  have hle : y.1.2.2 ⬝ᵥ y.1.2.2 ≤ 1 := y.2.2.2
  rw [← hv, max_eq_left (Real.sqrt_le_one.2 hle), inv_one, one_smul]

/-- The loop of the lift in the Thom spectrum of the trivial bundle is the first deformation of
the shell at its start. -/
theorem loopTrack_sphereLift (q : ℕ) (u : I) (z : Space ρ' P' false n q) :
    SequentialSpectrum.loopTrack
      (sphereLift H hf hρ' ≫ fiberConeLoop H (fun _ => rfl) hf) q (u, z) =
      shellMap H (f := (id : P' → P')) (fun _ _ => rfl) shellFirst_spec hρ' continuous_id
        (z, (0, u)) := by
  rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
  · refine (SequentialSpectrum.loopTrack_collar
      (sphereLift H hf hρ' ≫ fiberConeLoop H (fun _ => rfl) hf) q (u, _)
        (Or.inr (Or.inr rfl))).trans
        ?_
    rfl
  rw [shellMap_mk H (fun _ _ => rfl) shellFirst_spec hρ' continuous_id hx]
  set a := Disc.coef x 0 with ha
  set z := √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) with hz
  change (SequentialSpectrum.Hom.app (fiberConeLoop H (fun _ => rfl) hf) q
    (SequentialSpectrum.Hom.app (sphereLift H hf hρ') q (Space.mk ρ' x)) :
      Path ((spectrum ρ' P' false (n + 1)).base q) ((spectrum ρ' P' false (n + 1)).base q)) u = _
  have hs0 : shellScale 0 = 1 := by simp [shellScale]
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · let v : I := ⟨1 - 2 * u, by constructor <;> linarith [u.2.1]⟩
    rw [fiberConeLoop_apply_left H (fun _ => rfl) hf q _ u v hu rfl, sphereLift_path H hf hρ' hx]
    have ht : shellTime (2 * (u : ℝ) - 1) = 0 := shellTime_of_nonpos (by linarith)
    split_ifs with hv
    · have hv' : 1 / 4 ≤ (u : ℝ) := by
        change 1 - 2 * (u : ℝ) ≤ 1 / 2 at hv
        linarith
      have hr : shellAngle u = 2 * (v : ℝ) := by
        rw [shellAngle, shellTime, min_eq_right (by linarith), max_eq_right (by linarith)]
        change 2 - 4 * (u : ℝ) = 2 * (1 - 2 * u)
        ring
      have ht' : shellTime (1 - 4 * (u : ℝ)) = 0 := shellTime_of_nonpos (by linarith)
      refine congrArg (Space.mk ρ') (Disc.shell_eq_of_vec _ x _ rfl ?_ ?_).symm
      · simp [shellFirst, hr, Disc.turn]
      · simp only [Disc.shellVec, shellFirst, shellX, shellY, Set.Icc.coe_zero, hs0, hr, ht, ht']
        change turnVec _ _ _ _ a z = _
        unfold turnVec
        congr 1
        · funext i
          ring
        · ring
    · have hv' : (u : ℝ) < 1 / 4 := by
        change ¬1 - 2 * (u : ℝ) ≤ 1 / 2 at hv
        linarith
      have hr : shellAngle u = 1 := shellTime_of_one_le (by linarith)
      have ht' : shellTime (1 - 4 * (u : ℝ)) = 1 - 4 * u := by
        rw [shellTime, min_eq_right (by linarith [u.2.1]), max_eq_right (by linarith)]
      refine congrArg (Space.mk ρ') (Disc.shell_eq_of_vec _ x _ rfl ?_ ?_).symm
      · simp [shellFirst, hr, Disc.sink, turnFrame_zero_one]
      · have hc : Disc.coef x ⬝ᵥ Disc.coef x = a * a := by
          rw [dotProduct, Fin.sum_univ_succ]
          simp [hx.2, ha]
        have hperp : ∀ i, perp x.1.2.1 x.1.2.2 i = x.1.2.2 i - a * x.1.2.1 i 0 := fun i => by
          change x.1.2.2 i - ∑ k, x.1.2.1 i k * Disc.coef x k = _
          rw [Fin.sum_univ_succ]
          simp [hx.2, ha, mul_comm]
        simp only [Disc.shellVec, shellFirst, shellX, shellY, Set.Icc.coe_zero, hs0, hr, ht, ht']
        change cons (perp x.1.2.1 x.1.2.2) (Disc.height _ x) = _
        congr 1
        · funext i
          rw [hperp]
          simp [Real.cos_pi_div_two, ha]
        · unfold Disc.height
          rw [hc, Real.sqrt_mul_self hx.1, ← hz, show a * a + (1 - x.1.2.2 ⬝ᵥ x.1.2.2) =
            a ^ 2 + z ^ 2 by rw [hz, Real.sq_sqrt (sub_nonneg.2 x.2.2.2)]; ring]
          simp [v, Real.sin_pi_div_two]
          ring
  · rw [not_le] at hu
    let v : I := ⟨2 * u - 1, by constructor <;> linarith [u.2.2]⟩
    rw [fiberConeLoop_apply_right H (fun _ => rfl) hf q _ u v hu rfl]
    change coneVec H (fun _ => rfl) hf (v, Space.stab (φ := MonoidHom.id Γ) (ρ' := ρ'.comp ι)
      H.map_eq (f := (id : P → P)) (fun _ _ => rfl) (sphereFun H (symm_smul_map hf)
        (Space.mk ρ' x))) = _
    rw [sphereFun_mk H (symm_smul_map hf) hx]
    have hr : shellAngle u = 0 := shellTime_of_nonpos (by linarith)
    have ht : shellTime (2 * (u : ℝ) - 1) = 2 * u - 1 := by
      rw [shellTime, min_eq_right (by linarith [u.2.2]), max_eq_right (by linarith)]
    have ht' : shellTime (1 - 4 * (u : ℝ)) = 0 := shellTime_of_nonpos (by linarith)
    refine congrArg (Space.mk ρ') (Disc.shell_eq_of_vec _ x
      (Disc.lift f v (Disc.stab (id : P → P) (Disc.collapse f.symm ⟨x, hx⟩)))
      (f.apply_symm_apply _) ?_ ?_).symm
    · simp [shellFirst, hr, turnFrame_one_zero, Disc.lift, Disc.stab, Disc.collapse]
    · simp only [Disc.shellVec, shellFirst, shellX, shellY, Set.Icc.coe_zero, hs0, hr, ht, ht',
        zero_mul, Real.cos_zero, Real.sin_zero]
      funext i
      change cons (collapseVec x.1.2.1 x.1.2.2) 0 i + (v : ℝ) *
        √(1 - cons (collapseVec x.1.2.1 x.1.2.2) 0 ⬝ᵥ cons (collapseVec x.1.2.1 x.1.2.2) 0) *
          consFrame (tailFrame x.1.2.1) i 0 = _
      rw [cons_dotProduct, collapseVec_dotProduct x.2.1 x.2.2.2,
        show 1 - (1 - 2 * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * (x.1.2.1ᵀ *ᵥ x.1.2.2) 0 + 0 * 0) =
          2 * a * z by rw [hz, ha, Disc.coef]; ring]
      rcases i with i | j
      · simp [collapseVec, ← hz, ha, v]
        ring
      · induction j using Fin.cases with
        | zero => simp [v]
        | succ j => simp [collapseVec, ← hz, ha, v]; ring

/-- The second deformation of the shell ends at the suspension in the new coordinate. -/
theorem shellSecond_one {q : ℕ} {x : Disc P' false q n (n + 1)} (hx : Disc.IsAligned x) (u : I) :
    shellMap H (f := (id : P' → P')) (fun _ _ => rfl) shellSecond_spec hρ' continuous_id
        (Space.mk ρ' x, (1, u)) =
      Space.mk ρ' (⟨(x.1.1, consRow x.1.2.1 0,
        cons (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (u : ℝ) - 1)), by
          refine ⟨?_, fun h => absurd h Bool.false_ne_true, ?_⟩
          · dsimp only
            rw [transpose_consRow_mul_consRow, x.2.1]
            simp
          · have ht : 0 ≤ 1 - (2 * (u : ℝ) - 1) ^ 2 := by nlinarith [u.2.1, u.2.2]
            dsimp only
            rw [cons_dotProduct]
            have e : (fun i => √(1 - (2 * (u : ℝ) - 1) ^ 2) * x.1.2.2 i) =
                √(1 - (2 * (u : ℝ) - 1) ^ 2) • x.1.2.2 := rfl
            rw [e, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
              Real.mul_self_sqrt ht]
            nlinarith [x.2.2.2]⟩ : Disc P' false q (n + 1) (n + 1)) := by
  rw [shellMap_mk H (fun _ _ => rfl) shellSecond_spec hρ' continuous_id hx]
  refine congrArg (Space.mk ρ') (Disc.shell_eq_of_vec _ x _ rfl ?_ ?_)
  · simp [shellSecond, turnFrame_zero_one]
  · simp only [Disc.shellVec, shellSecond, shellScale, Set.Icc.coe_one]
    congr 1
    · funext i
      ring
    · ring

/-- The stage `l` of the deformation of a family of coefficients of the shell, as a map of the
cylinder. -/
def shellStage {F : (I × I) × ℝ × ℝ → ShellCoeff} (hF : IsShellFamily F) (l : I) (q : ℕ) :
    C(I × Space ρ' P' false n q, Space ρ' P' false (n + 1) q) :=
  (shellMap H (f := (id : P' → P')) (fun _ _ => rfl) hF hρ' continuous_id).comp
    ⟨fun p => (p.2, (l, p.1)), by fun_prop⟩

/-- Every stage takes the collapsed part of the cylinder to the base point. -/
theorem shellStage_collar {F : (I × I) × ℝ × ℝ → ShellCoeff} (hF : IsShellFamily F) (l : I)
    (q : ℕ) : ∀ p ∈ GenLoop.collar (Space.base ρ' : Space ρ' P' false n q),
      shellStage H hρ' hF l q p = Space.base ρ' := fun p hp =>
  shellMap_fix H (f := (id : P' → P')) (fun _ _ => rfl) hF hρ' continuous_id p.2 l p.1 hp

/-- The stages of one family are homotopic relative to the collapsed part. -/
theorem shellStage_homotopicRel {F : (I × I) × ℝ × ℝ → ShellCoeff} (hF : IsShellFamily F)
    (q : ℕ) : (shellStage (P' := P') H hρ' hF 0 q).HomotopicRel (shellStage H hρ' hF 1 q)
      (GenLoop.collar (Space.base ρ')) :=
  ⟨{ toFun := fun p => shellStage H hρ' hF p.1 q p.2
     continuous_toFun := (shellMap H (f := (id : P' → P')) (fun _ _ => rfl) hF hρ'
        continuous_id).continuous.comp ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl
     prop' := fun s p hp => (shellStage_collar H hρ' hF s q p hp).trans
        (shellStage_collar H hρ' hF 0 q p hp).symm }⟩

/-- The loop of the lift is homotopic, relative to the collapsed part, to the end of the second
deformation. -/
theorem loopTrack_homotopicRel (q : ℕ) :
    (SequentialSpectrum.loopTrack
      (sphereLift H hf hρ' ≫ fiberConeLoop H (fun _ => rfl) hf) q).HomotopicRel
      (shellStage H hρ' shellSecond_spec 1 q) (GenLoop.collar (Space.base ρ')) := by
  have e0 : shellStage H hρ' shellFirst_spec 0 q = SequentialSpectrum.loopTrack
      (sphereLift H hf hρ' ≫ fiberConeLoop H (fun _ => rfl) hf) q :=
    ContinuousMap.ext fun p => (loopTrack_sphereLift H hf hρ' q p.1 p.2).symm
  have e1 : shellStage (P' := P') H hρ' shellFirst_spec 1 q =
      shellStage H hρ' shellSecond_spec 0 q := by
    refine ContinuousMap.ext fun p => ?_
    obtain ⟨t, z⟩ := p
    rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
    · rfl
    · refine (shellMap_mk H (f := (id : P' → P')) (fun _ _ => rfl) shellFirst_spec hρ'
        continuous_id hx _).trans (Eq.trans ?_ (shellMap_mk H (f := (id : P' → P'))
          (fun _ _ => rfl) shellSecond_spec hρ' continuous_id hx _).symm)
      refine congrArg (fun C => Space.mk ρ' (Disc.shell id C x)) ?_
      simp only [shellFirst, shellSecond, Set.Icc.coe_one, Set.Icc.coe_zero, shellScale]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · ring
      · ring
      · rcases le_total (shellX t (Disc.coef x 0) √(1 - x.1.2.2 ⬝ᵥ x.1.2.2)) 0 with hX | hX
        · rw [max_eq_left (neg_nonneg.2 hX), max_eq_right hX]; ring
        · rw [max_eq_right (neg_nonpos.2 hX), max_eq_left hX]; ring
      · ring
  have h1 := shellStage_homotopicRel (P' := P') H hρ' shellFirst_spec q
  rw [e0, e1] at h1
  exact h1.trans (shellStage_homotopicRel H hρ' shellSecond_spec q)

omit [TopologicalSpace P'] [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P'] in
include H in
/-- Every point of the Thom space of the trivial bundle in `ℝ^{q+(n+1)}` is the base point or has
a representative that is aligned after the renaming of the coordinates. -/
theorem exists_isAligned_push (q : ℕ) (z : Space ρ' P' false (n + 1) q) :
    z = Space.base ρ' ∨ ∃ y : Disc P' false q (n + 1) (n + 1),
      Disc.IsAligned (Disc.push (moveMatrix q n) (transpose_moveMatrix_mul q n) y) ∧
        Space.mk ρ' y = z := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · obtain ⟨g, hg⟩ := H.exists_isAligned
        (Disc.push (moveMatrix q n) (transpose_moveMatrix_mul q n) x)
      refine Or.inr ⟨Disc.smul ρ' g x, ?_, Space.mk_smul g x⟩
      rw [Disc.push_smul]
      exact hg
    · exact Or.inl rfl

omit [Group Γ] [Group Γ'] [MulAction Γ P] [MulAction Γ' P'] [TopologicalSpace P]
  [TopologicalSpace P'] [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P'] in
/-- A vector in `ℝ^{q+(n+1)}` is one in `ℝ^{q+n}` with a new first of the last coordinates. -/
theorem exists_cons_eq {q : ℕ} (v : Fin q ⊕ Fin (n + 1) → ℝ) : ∃ g a, v = cons g a := by
  refine ⟨fun i => v (Sum.map id Fin.succ i), v (Sum.inr 0), funext fun i => ?_⟩
  rcases i with i | j
  · rfl
  · induction j using Fin.cases <;> simp

/-- The end of the deformation at a renamed point is the suspension moved by the exchange of the
two new coordinates. -/
theorem shellStage_push (q : ℕ) (t : I) (z : Space ρ' P' false (n + 1) q) :
    shellStage H hρ' shellSecond_spec 1 (q + 1)
      (t, Space.pushFamily ρ' (ContinuousMap.const Unit (moveMatrix q n))
        (fun _ => transpose_moveMatrix_mul q n) (z, ())) =
      Space.pushFamily ρ' ⟨fun r : I => exchangeMatrix q n (1 - r),
        (continuous_exchangeMatrix q n).comp (by fun_prop)⟩
        (fun _ => transpose_exchangeMatrix_mul q n _) (Space.structFun ρ' (t, z), 0) := by
  rcases exists_isAligned_push H q z with rfl | ⟨y, hy, rfl⟩
  · exact shellStage_collar H hρ' shellSecond_spec 1 (q + 1) (t, _) (Or.inr (Or.inr rfl))
  refine (shellSecond_one H hρ' hy t).trans
    (congrArg (Space.mk ρ') (Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))))
  · ext i k
    change consRow (moveMatrix q n * y.1.2.1) 0 i k =
      (exchangeMatrix q n (1 - ((0 : I) : ℝ)) * snocRow y.1.2.1) i k
    rw [show consRow (moveMatrix q n * y.1.2.1) 0 i k =
      cons (fun i => (moveMatrix q n * y.1.2.1) i k) 0 i by
        rcases i with i | j
        · rfl
        · induction j using Fin.cases <;> simp]
    rw [show (fun i => (moveMatrix q n * y.1.2.1) i k) = (fun l => y.1.2.1 l k) ∘ moveLast q n from
      (funext fun i => mul_apply_eq_mulVec _ _ _ _).trans (moveMatrix_mulVec _),
      mul_apply_eq_mulVec, show (fun l => snocRow y.1.2.1 l k) = snoc (fun l => y.1.2.1 l k) 0 from
        funext fun l => by
          rcases l with l | l
          · induction l using Fin.lastCases <;> simp
          · simp]
    rw [Set.Icc.coe_zero, sub_zero]
    obtain ⟨g, a, hga⟩ : ∃ g a, (fun l => y.1.2.1 l k) = cons g a :=
      exists_cons_eq _
    rw [hga, exchangeMatrix_one, cons_comp_moveLast, cons_snoc]
  · change cons (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * (moveMatrix q n *ᵥ y.1.2.2) i)
      (2 * (t : ℝ) - 1) = exchangeMatrix q n (1 - ((0 : I) : ℝ)) *ᵥ
        snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * y.1.2.2 i) (2 * (t : ℝ) - 1)
    rw [Set.Icc.coe_zero, sub_zero, moveMatrix_mulVec]
    obtain ⟨g, a, hga⟩ : ∃ g a,
        (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * y.1.2.2 i) = cons g a := exists_cons_eq _
    rw [show (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * (y.1.2.2 ∘ moveLast q n) i) =
        (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * y.1.2.2 i) ∘ moveLast q n from rfl,
      hga, exchangeMatrix_one, cons_comp_moveLast, cons_snoc]

omit [MulAction Γ' P'] [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P'] in
/-- The suspension with the time reversed is the suspension moved by the reversal of the new
coordinate. -/
theorem push_exchangeMatrix_zero (q : ℕ) [MulAction Γ' P'] (t : I)
    (z : Space ρ' P' false (n + 1) q) :
    Space.pushFamily ρ' ⟨fun r : I => exchangeMatrix q n (1 - r),
        (continuous_exchangeMatrix q n).comp (by fun_prop)⟩
        (fun _ => transpose_exchangeMatrix_mul q n _) (Space.structFun ρ' (t, z), 1) =
      Space.structFun ρ' (σ t, z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with y | u
    · refine congrArg (Space.mk ρ') (Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)))
      · ext i k
        change (exchangeMatrix q n (1 - ((1 : I) : ℝ)) * snocRow y.1.2.1) i k = snocRow y.1.2.1 i k
        rw [mul_apply_eq_mulVec, show (fun l => snocRow y.1.2.1 l k) =
          snoc (fun l => y.1.2.1 l k) 0 from funext fun l => by
            rcases l with l | l
            · induction l using Fin.lastCases <;> simp
            · simp, Set.Icc.coe_one, sub_self, exchangeMatrix_zero, neg_zero]
        rcases i with i | j
        · induction i using Fin.lastCases <;> simp
        · simp
      · change exchangeMatrix q n (1 - ((1 : I) : ℝ)) *ᵥ
          snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * y.1.2.2 i) (2 * (t : ℝ) - 1) =
            snoc (fun i => √(1 - (2 * ((σ t : I) : ℝ) - 1) ^ 2) * y.1.2.2 i)
              (2 * ((σ t : I) : ℝ) - 1)
        rw [Set.Icc.coe_one, sub_self, exchangeMatrix_zero, unitInterval.coe_symm_eq,
          show (2 * (1 - (t : ℝ)) - 1) = -(2 * (t : ℝ) - 1) by ring, neg_sq]
    · rfl

/-- The lift of the collapse is a weak equivalence. -/
theorem weakEquivalences_sphereLift :
    SequentialSpectrum.weakEquivalences (sphereLift H hf hρ') := by
  have hΨ := weakEquivalences_fiberConeLoop (ρ₁ := ρ'.comp ι) H (fun _ => rfl) hf hρ'
  refine MorphismProperty.of_postcomp _ _ (fiberConeLoop H (fun _ => rfl) hf) hΨ ?_
  let L : ∀ q, C(Space ρ' P' false (n + 1) q, Space ρ' P' false n (q + 1)) := fun q =>
    (Space.pushFamily ρ' (ContinuousMap.const Unit (moveMatrix q n)) fun _ =>
      transpose_moveMatrix_mul q n).comp ⟨fun z => (z, ()), by fun_prop⟩
  refine SequentialSpectrum.weakEquivalences_of_levelLift L (fun _ => rfl) (fun q => ?_)
    fun q => ?_
  · refine (ContinuousMap.HomotopicRel.comp_continuousMap (loopTrack_homotopicRel H hf hρ' q)
      (L q)).trans ?_
    refine Eq.subst (motive := fun g => ContinuousMap.HomotopicRel g _ _)
      (ContinuousMap.ext fun p => ?_).symm (ContinuousMap.HomotopicRel.refl _)
    obtain ⟨t, z⟩ := p
    rcases Space.exists_isAligned H z with rfl | ⟨x, hx, rfl⟩
    · exact (congrArg (L q) (shellMap_fix H (f := (id : P' → P')) (fun _ _ => rfl) shellSecond_spec
        hρ' continuous_id _ 1 t
        (Or.inr (Or.inr rfl)))).trans ((spectrum ρ' P' false n).structMap_base q t).symm
    · refine (congrArg (L q) (shellSecond_one H hρ' hx t)).trans
        (congrArg (Space.mk ρ') (Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))))
      · ext i k
        change (moveMatrix q n * consRow x.1.2.1 0) i k = snocRow x.1.2.1 i k
        rw [mul_apply_eq_mulVec, moveMatrix_mulVec]
        exact congrFun (congrFun (cons_comp_moveLast (fun i => x.1.2.1 i) 0) i) k
      · exact (moveMatrix_mulVec (q := q) (n := n) _).trans (cons_comp_moveLast
          (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1))
  · obtain ⟨K⟩ := loopTrack_homotopicRel H hf hρ' (q + 1)
    have hL : ∀ p : I × Space ρ' P' false (n + 1) q, p ∈ GenLoop.collar (Space.base ρ') →
        (p.1, L q p.2) ∈ GenLoop.collar (Space.base ρ' : Space ρ' P' false n (q + 1)) :=
      fun p hp => hp.imp id (Or.imp id fun h => by
        show L q p.2 = Space.base ρ'
        rw [h]
        rfl)
    refine ContinuousMap.HomotopicRel.trans
      (g := (shellStage H hρ' shellSecond_spec 1 (q + 1)).comp
        ((ContinuousMap.id I).prodMap (L q))) ⟨{
      toFun := fun p => K.toFun (p.1, (p.2.1, L q p.2.2))
      continuous_toFun := K.continuous_toFun.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((L q).continuous.comp (continuous_snd.comp continuous_snd))))
      map_zero_left := fun p => ContinuousMap.HomotopyWith.apply_zero K _
      map_one_left := fun p => ContinuousMap.HomotopyWith.apply_one K _
      prop' := fun s p hp => K.prop' s _ (hL p hp) }⟩ ?_
    refine ⟨{
      toFun := fun p => Space.pushFamily ρ' ⟨fun r : I => exchangeMatrix q n (1 - r),
        (continuous_exchangeMatrix q n).comp (by fun_prop)⟩
        (fun _ => transpose_exchangeMatrix_mul q n _) (Space.structFun ρ' p.2, p.1)
      continuous_toFun := (map_continuous _).comp
        ((Space.continuous_structFun.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun p => (shellStage_push H hρ' q p.1 p.2).symm
      map_one_left := fun p => push_exchangeMatrix_zero q p.1 p.2
      prop' := ?_ }⟩
    intro s p hp
    have e : Space.structFun ρ' p = Space.base ρ' :=
      (spectrum ρ' P' false (n + 1)).structMap_collar q p hp
    refine Eq.trans ?_ (shellStage_collar H hρ' shellSecond_spec 1 (q + 1) _ (hL p hp)).symm
    show Space.pushFamily ρ' _ (fun r : I => transpose_exchangeMatrix_mul q n (1 - (r : ℝ)))
      (Space.structFun ρ' p, s) = _
    rw [e]
    rfl

end StiefelThom
