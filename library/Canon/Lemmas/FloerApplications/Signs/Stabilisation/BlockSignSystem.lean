/-
A system of signs of the normal forms restricted to the forms with one crossing added.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockField
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystemNormal
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty

/-!
# Restricting sign systems along a stabilisation

A stabilisation adds a last component with the crossing angle `-π/2` at both ends.  Restricted
to these normal forms, a normalised system of signs in dimension `d + 1` is one in dimension `d`,
as translations, turns, gluings and insertions of zeros respect the blocks.

## Main definitions

* `FarFloer.Signs.lastSplitting`: the last component split off.
* `FarFloer.Signs.restrictSigns`: the restricted system.
* `FarFloer.Signs.orientationOfSigns`: the coherent orientation of a normalised system.

## Main results

* `FarFloer.Signs.isSignSystem_restrictSigns`, `FarFloer.Signs.isNormalised_restrictSigns`: it is
  a normalised system.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d n m : ℕ}

/-- The last component split off. -/
def lastSplitting (d : ℕ) : FibreSplitting d 1 (d + 1) where
  equiv := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => Fin.snoc z.1 (z.2 0)
      invFun := fun z => (Fin.init z, fun _ => z (Fin.last d))
      map_add' := fun z z' => funext fun k => by
        refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
      map_smul' := fun c z => funext fun k => by
        refine Fin.lastCases ?_ (fun i => ?_) k <;> simp
      left_inv := fun z => Prod.ext (by simp) (funext fun i => by simp [Subsingleton.elim i 0])
      right_inv := fun z => by simp }
  mem_realVectors_iff v w := by
    show (∀ k, (Fin.snoc (α := fun _ => ℂ) v (w 0) k).im = 0) ↔ _
    rw [Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact and_congr Iff.rfl ⟨fun h k => by rwa [Subsingleton.elim k 0], fun h => h 0⟩

/-- The angle of the new crossing. -/
def crossAngle : Fin 1 → ℝ := fun _ => -(Real.pi / 2)

/-- The angles with that of the new crossing last. -/
def withCrossing (a : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.snoc a (crossAngle 0)

/-- The new crossing is generic. -/
theorem isGeneric_crossAngle : IsGeneric crossAngle := fun _ k h => by
  have h1 : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = 0 := by
    push_cast
    simp only [crossAngle] at h
    linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd (Int.cast_eq_zero.1 h2) (by omega)
  · exact Real.pi_ne_zero h2

/-- Generic angles stay generic. -/
theorem IsGeneric.withCrossing {a : Fin d → ℝ} (ha : IsGeneric a) :
    IsGeneric (FarFloer.Signs.withCrossing a) := fun k => by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simpa [FarFloer.Signs.withCrossing] using isGeneric_crossAngle 0
  · simpa [FarFloer.Signs.withCrossing] using ha i

/-- Turning the first component commutes with adding the crossing. -/
theorem shiftEnd_withCrossing (hd : 0 < d) (k : ℤ) (a : Fin d → ℝ) :
    shiftEnd k (withCrossing a) = withCrossing (shiftEnd k a) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [withCrossing, shiftEnd, hd.ne']
  · simp [withCrossing, shiftEnd]

/-- The diagonal terms split. -/
theorem diagI_withCrossing (a : Fin d → ℝ) :
    diagI (withCrossing a) = blockMap (lastSplitting d) (diagI a) (diagI crossAngle) := by
  ext z k
  refine Fin.lastCases ?_ (fun i => ?_) k <;>
    simp [blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
      FibreSplitting.snd, diagI, CR.diagTerm_apply, withCrossing, Fin.init]

/-- A rotation that leaves the new component splits. -/
theorem endRotation_snoc (θ : Fin d → ℝ) (s : ℝ) :
    TR.endRotation (Fin.snoc θ 0) s = blockMap (lastSplitting d) (TR.endRotation θ s) 1 := by
  ext z k
  refine Fin.lastCases ?_ (fun i => ?_) k <;>
    simp [blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
      FibreSplitting.snd, TR.endRotation_apply, Fin.init]

/-- The turns leave the new component. -/
theorem shiftEnd_zero_succ (hd : 0 < d) (k : ℤ) :
    shiftEnd k (0 : Fin (d + 1) → ℝ) = Fin.snoc (shiftEnd k (0 : Fin d → ℝ)) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [shiftEnd, hd.ne']
  · simp [shiftEnd]

/-- A turn of the first component splits. -/
theorem endRotation_shiftEnd_succ (hd : 0 < d) (k : ℤ) (s : ℝ) :
    TR.endRotation (shiftEnd k (0 : Fin (d + 1) → ℝ)) s =
      blockMap (lastSplitting d) (TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s) 1 := by
  rw [shiftEnd_zero_succ hd, endRotation_snoc]

/-- Its speed splits. -/
theorem diagI_shiftEnd_succ (hd : 0 < d) (k : ℤ) :
    diagI (shiftEnd k (0 : Fin (d + 1) → ℝ)) =
      blockMap (lastSplitting d) (diagI (shiftEnd k (0 : Fin d → ℝ))) 0 := by
  ext z i
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    simp [blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr, FibreSplitting.fst,
      FibreSplitting.snd, diagI, CR.diagTerm_apply, shiftEnd_zero_succ hd, Fin.init]

section Fields

variable (e : FibreSplitting d n m)

/-- Blockwise sums. -/
theorem blockMap_add (A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (c c' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    blockMap e A c + blockMap e A' c' = blockMap e (A + A') (c + c') := by
  ext z : 1
  simp [blockMap]
  abel

/-- Block maps depend smoothly on the first block. -/
theorem contDiff_blockMap (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    ContDiff ℝ ∞ fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => blockMap e A c :=
  (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)).add contDiff_const

/-- A linear map keeps uniform continuity of families of first blocks. -/
theorem isSupContinuous_blockMap {P : Type*} [TopologicalSpace P]
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set P} (h : IsSupContinuous S K)
    (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    IsSupContinuous (fun τ p => blockMap e (S τ p) c) K := by
  intro τ₀ hτ₀ ε hε
  filter_upwards [h τ₀ hτ₀ (ε / ((‖e.inl‖ + 1) * (‖e.fst‖ + 1))) (by positivity)] with τ hτ p hp
  calc ‖blockMap e (S τ p) c - blockMap e (S τ₀ p) c‖
      = ‖e.inl.comp ((S τ p - S τ₀ p).comp e.fst)‖ := by
        simp only [blockMap, add_sub_add_right_eq_sub, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.sub_comp]
    _ ≤ ‖e.inl‖ * (‖S τ p - S τ₀ p‖ * ‖e.fst‖) := (e.inl.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (‖e.inl‖ + 1) * (ε / ((‖e.inl‖ + 1) * (‖e.fst‖ + 1)) * (‖e.fst‖ + 1)) := by
        gcongr
        · linarith
        · exact hτ p hp
        · linarith
    _ = ε := by field_simp

/-- Carried borders are carried along intertwined maps. -/
theorem liftBorder_transport {o b : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {o' b' : (ℝ × ℝ → Fin m → ℂ) → ℝ × ℝ → Fin m → ℂ}
    (ho : ∀ u, inclSection e (o u) = o' (inclSection e u))
    (hb : ∀ u, projSection e (b' u) = b (projSection e u)) (f : StripBorder d) :
    liftBorder e (f.transport o b) = (liftBorder e f).transport o' b' := by
  obtain ⟨k, l, ψ, Q, M⟩ := f
  show (⟨k, l, fun j => inclSection e (o (ψ j)), fun u => Q (b (projSection e u)), M⟩ :
      StripBorder m) =
    ⟨k, l, fun j => o' (inclSection e (ψ j)), fun u => Q (projSection e (b' u)), M⟩
  simp only [ho, hb]

/-- Carried borders are carried along concatenations. -/
theorem liftBorder_append (f g : StripBorder d) :
    liftBorder e (f.append g) = (liftBorder e f).append (liftBorder e g) := by
  obtain ⟨k, l, ψ, Q, M⟩ := f
  obtain ⟨k', l', φ, P, N⟩ := g
  have h : (fun j => inclSection e (Fin.append ψ φ j)) =
      Fin.append (fun j => inclSection e (ψ j)) fun j => inclSection e (φ j) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
  show (⟨k + k', l + l', fun j => inclSection e (Fin.append ψ φ j), _, _⟩ : StripBorder m) = _
  rw [h]
  rfl

/-- A glued border of carried borders is carried. -/
theorem liftBorder_gluedBorder (f g : StripBorder d) (T : ℝ) :
    liftBorder e (gluedBorder f g T) = gluedBorder (liftBorder e f) (liftBorder e g) T := by
  rw [gluedBorder, liftBorder_append,
    liftBorder_transport e (o := stripShift (-T)) (b := stripShift T) (o' := stripShift (-T))
      (b' := stripShift T) (fun _ => rfl) (fun _ => rfl),
    liftBorder_transport e (o := stripShift T) (b := stripShift (-T)) (o' := stripShift T)
      (b' := stripShift (-T)) (fun _ => rfl) (fun _ => rfl), gluedBorder]

/-- A border with spheres of a carried border is carried. -/
theorem liftBorder_sphereSumBorder {N : ℕ} (f : StripBorder d)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ) (p : Fin N → ℝ × ℝ)
    (v : Fin N → (Fin d → ℂ) →L[ℝ] ℂ) :
    liftBorder e (StripRep.sphereSumBorder f M Q p v) =
      StripRep.sphereSumBorder (liftBorder e f) (fun q => blockMap e (M q) c)
        (fun u => Q (projSection e u)) p (fun k => (v k).comp e.fst) := by
  obtain ⟨k, l, ψ, P, Mx⟩ := f
  unfold StripRep.sphereSumBorder
  refine (liftBorder_append e _ _).trans (congrArg₂ Border.append ?_ ?_)
  · show (⟨k, l, fun j q => e.inl (M q (ψ j q)), fun u => Q (projSection e u), Mx⟩ :
        StripBorder m) =
      ⟨k, l, fun j q => blockMap e (M q) c (e.inl (ψ j q)), fun u => Q (projSection e u), Mx⟩
    simp only [blockMap_inl]
  · simp only [liftBorder, carryBorder, Border.ofComplex]
    congr
    funext j
    exact Fin.elim0 (j.cast (by simp))

end Fields

/-- A potential with the crossing added. -/
def blockPotential (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  blockMap (lastSplitting d) (S p) (diagI crossAngle)

/-- The signs of the lifted borders of the normal forms with the crossing added. -/
def restrictSigns (sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
      (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ)
    (a b : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) : ℤ :=
  sgn (withCrossing a) (withCrossing b) (blockPotential S) (liftBorder (lastSplitting d) f)

/-- The normalisation of a system of signs: insertions of zeros keep the orientations. -/
def IsNormalised (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop :=
  ∀ a b, IsGeneric a → IsGeneric b →
    ∀ (n : ℕ) (S S' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
      (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ), IsInsertion a b S S' M p v →
      IsInsertionSign (sgn a b) (sgn a (shiftEnd n b)) S S' M p v 1

variable {a b : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}

/-- A potential with the crossing added is a potential. -/
theorem IsPotential.block (hS : IsPotential a b S) :
    IsPotential (withCrossing a) (withCrossing b) (blockPotential S) :=
  isPotential_of_endLimits ((contDiff_blockMap _ _).comp_contDiffOn hS.contDiffOn)
    ((hS.endLimit_left.comp_contDiff (contDiff_blockMap _ _)).congr_limit fun _ _ =>
      diagI_withCrossing a)
    ((hS.endLimit_right.comp_contDiff (contDiff_blockMap _ _)).congr_limit fun _ _ =>
      diagI_withCrossing b)

/-- The complex structure splits. -/
theorem mulI_eq_block (_p : ℝ × ℝ) : Gauge.mulI (d + 1) =
    blockMap (lastSplitting d) (Gauge.mulI d) (Gauge.mulI 1) :=
  (blockMap_mulI _).symm

/-- A lifted framing frames the normal form with the crossing added. -/
theorem isModelFraming_liftBorder (hf : IsModelFraming f S) :
    IsModelFraming (liftBorder (lastSplitting d) f) (blockPotential S) :=
  isFraming_liftBorder _ isGeneric_crossAngle (fun p _ => mulI_eq_block p) (fun _ _ => rfl) hf

/-- A turn commutes with adding the crossing. -/
theorem blockPotential_turnPotential (hd : 0 < d) (k : ℤ) :
    blockPotential (turnPotential k S) = turnPotential k (blockPotential S) := by
  funext q
  simp only [blockPotential, turnPotential, ← ContinuousLinearMap.mul_def,
    endRotation_shiftEnd_succ hd, blockMap_mul,
    diagI_shiftEnd_succ hd, blockMap_add, one_mul, mul_one, add_zero]

/-- Sections turn blockwise. -/
theorem inclSection_turnSection (hd : 0 < d) (k : ℤ) (u : ℝ × ℝ → Fin d → ℂ) :
    inclSection (lastSplitting d) (turnSection k u) =
      turnSection k (inclSection (lastSplitting d) u) := funext fun q => by
  show (lastSplitting d).inl _ = TR.endRotation _ q.1 ((lastSplitting d).inl (u q))
  rw [endRotation_shiftEnd_succ hd, blockMap_inl]
  rfl

/-- Sections turn blockwise, read through the projection. -/
theorem projSection_turnSection (hd : 0 < d) (k : ℤ) (u : ℝ × ℝ → Fin (d + 1) → ℂ) :
    projSection (lastSplitting d) (turnSection k u) =
      turnSection k (projSection (lastSplitting d) u) := funext fun q => by
  show (lastSplitting d).fst (TR.endRotation _ q.1 (u q)) = _
  rw [endRotation_shiftEnd_succ hd, fst_blockMap]
  rfl

variable {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
  (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ}

/-- The restricted signs orient the normal forms. -/
theorem isModelSign_restrictSigns (hs : IsModelSigns sgn) (ha : IsGeneric a) (hb : IsGeneric b) :
    IsModelSign a b (restrictSigns sgn a b) := by
  have h := hs _ _ (IsGeneric.withCrossing ha) (IsGeneric.withCrossing hb)
  refine ⟨fun S f hS hf => h.eq_one_or _ _ (IsPotential.block hS) (isModelFraming_liftBorder hf),
    fun S f g hS hf hg => ?_, fun S f g σ hS hc hf hg hσ => ?_⟩
  · refine (h.mul_relSign _ _ _ (IsPotential.block hS) (isModelFraming_liftBorder hf)
      (isModelFraming_liftBorder hg)).trans (congrArg _ ?_)
    exact relSign_liftBorder _ isGeneric_crossAngle (fun p _ => mulI_eq_block p) (fun _ _ => rfl)
      hf hg
  · exact h.transport (fun τ => blockPotential (S τ)) _ _ σ
      (fun τ hτ => IsPotential.block (hS τ hτ)) (isSupContinuous_blockMap _ hc _)
      (isModelFraming_liftBorder hf) (isModelFraming_liftBorder hg)
      (transportSign_liftBorder _ isGeneric_crossAngle (A := fun _ _ => Gauge.mulI d) (B := S)
        (A' := fun _ _ => Gauge.mulI (d + 1)) (B' := fun τ => blockPotential (S τ))
        (fun _ _ p _ => mulI_eq_block p) (fun _ _ _ _ => rfl) hf hg hσ)

/-- **The restricted signs form a system.** -/
theorem isSignSystem_restrictSigns (hd : 0 < d) (hs : IsSignSystem sgn) :
    IsSignSystem (restrictSigns sgn) where
  isModelSign _ _ ha hb := isModelSign_restrictSigns hs.isModelSign ha hb
  translate a b ha hb S f t hS hf := by
    have h := hs.translate _ _ (IsGeneric.withCrossing ha) (IsGeneric.withCrossing hb) _ _ t
      (IsPotential.block hS) (isModelFraming_liftBorder hf)
    rw [← liftBorder_transport (o := stripShift t) (b := stripShift (-t)) (o' := stripShift t)
      (b' := stripShift (-t)) (lastSplitting d) (fun _ => rfl) fun _ => rfl] at h
    exact h
  turn a b ha hb S f k hS hf := by
    have h := hs.turn _ _ (IsGeneric.withCrossing ha) (IsGeneric.withCrossing hb) _ _ k
      (IsPotential.block hS) (isModelFraming_liftBorder hf)
    rw [shiftEnd_withCrossing hd, shiftEnd_withCrossing hd, ← blockPotential_turnPotential hd,
      ← liftBorder_transport (o := turnSection k) (b := turnSection (-k)) (lastSplitting d)
        (inclSection_turnSection hd k) (projSection_turnSection hd (-k))] at h
    exact h
  glue a b c ha hb hc R S S' f f' hS hR hS' hR' hf hf' := by
    have hstat : ∀ {a b : Fin d → ℝ} {S}, IsStatic a b R S →
        IsStatic (withCrossing a) (withCrossing b) R (blockPotential S) := fun {a b S} h s t =>
      ⟨fun ht => by rw [blockPotential, (h s t).1 ht, diagI_withCrossing],
        fun ht => by rw [blockPotential, (h s t).2 ht, diagI_withCrossing]⟩
    obtain ⟨T₀, hT⟩ := hs.glue _ _ _ (IsGeneric.withCrossing ha) (IsGeneric.withCrossing hb)
      (IsGeneric.withCrossing hc) R _ _ _ _ (IsPotential.block hS) (hstat hR)
      (IsPotential.block hS') (hstat hR') (isModelFraming_liftBorder hf)
      (isModelFraming_liftBorder hf')
    obtain ⟨T₁, hT₁⟩ := (exists_isSignSystem d).choose_spec.glue a b c ha hb hc R S S' f f' hS hR
      hS' hR' hf hf'
    refine ⟨max T₀ T₁, fun T hT' => ⟨(hT₁ T ((le_max_right _ _).trans hT')).1, ?_⟩⟩
    have e : glueField (blockPotential S) (blockPotential S') T =
        blockPotential (glueField S S' T) := funext fun q => by
      simp only [glueField, blockPotential]
      split_ifs <;> rfl
    have h := (hT T ((le_max_left _ _).trans hT')).2
    rw [e, ← liftBorder_gluedBorder] at h
    exact h

/-- **The restricted system is normalised.** -/
theorem isNormalised_restrictSigns (hd : 0 < d) (hs : IsNormalised sgn) :
    IsNormalised (restrictSigns sgn) := by
  intro a b ha hb n S S' M p v h f Q hf hQ
  set e := lastSplitting d
  set M' := fun q => blockMap e (M q) 1 with hM'
  have hM'c : ContDiffOn ℝ ∞ M' strip := (contDiff_blockMap e 1).comp_contDiffOn h.contDiffOn
  have hI : IsInsertion (withCrossing a) (withCrossing b) (blockPotential S) (blockPotential S') M'
      p fun k => (v k).comp e.fst := by
    refine
      { potential := IsPotential.block h.potential
        potential' := shiftEnd_withCrossing hd (n : ℤ) b ▸ IsPotential.block h.potential'
        contDiffOn := hM'c
        map_smul_I := fun q hq w => ?_
        edges := fun t => ?_
        left := ((h.endLimit_left.comp_contDiff (contDiff_blockMap e 1)).congr_limit
          fun s _ => ?_).convergesAtEnd
        right := ((h.endLimit_right.comp_contDiff (contDiff_blockMap e 1)).congr_limit
          fun s _ => ?_).convergesAtEnd
        injective := h.injective
        interior := h.interior
        bijective := fun q hq hqp => ?_
        surjective := fun k z => ?_
        eq_zero_iff := fun k w => ?_
        simpleZero := fun k => ?_
        apply_smul_I := fun k w => ?_
        operator_comp := fun ξ hξ => ?_ }
    · simp only [hM', blockMap, add_apply, ContinuousLinearMap.comp_apply]
      rw [smul_add, show e.fst (Complex.I • w) = Complex.I • e.fst w from
          map_smul ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin 1 → ℂ)).comp
            e.equiv.symm.toContinuousLinearMap) Complex.I w,
        show e.snd (Complex.I • w) = Complex.I • e.snd w from
          map_smul ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin 1 → ℂ)).comp
            e.equiv.symm.toContinuousLinearMap) Complex.I w,
        h.map_smul_I q hq, e.inl_smul_I]
      simp [e.inr_smul_I]
    · simp only [hM', (h.edges t).1, (h.edges t).2]
      exact ⟨blockMap_one e, blockMap_one e⟩
    · rw [zeroRotation_zero]
      exact (blockMap_one e).symm
    · exact endRotation_shiftEnd_succ hd _ s
    · obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq hqp)
      refine ContinuousLinearMap.isUnit_iff_bijective.1
        ⟨⟨M' q, blockMap e ↑u⁻¹ 1, ?_, ?_⟩, rfl⟩ <;>
        simp [hM', ← hu, blockMap_mul, blockMap_one]
    · obtain ⟨w, hw⟩ := h.surjective k z
      exact ⟨e.inl w, by simpa using hw⟩
    · constructor
      · intro hw
        obtain ⟨z, hz⟩ := (h.eq_zero_iff k _).1 (show v k (e.fst w) = 0 from hw)
        exact ⟨e.inl z + e.inr (e.snd w), by simp [hM', hz]⟩
      · rintro ⟨z, rfl⟩
        exact (h.eq_zero_iff k _).2 ⟨e.fst z, by simp [hM']⟩
    · obtain ⟨w, hw0, hw1, hw2⟩ := h.simpleZero k
      have hp : p k ∈ strip := ⟨Ioo_subset_Icc_self (h.interior k).1, mem_univ _⟩
      have hd' : ∀ r, (v k).comp e.fst (fderivWithin ℝ M' strip (p k) r (e.inl w)) =
          v k (fderivWithin ℝ M strip (p k) r w) := fun r => by
        have h1 := (h.contDiffOn _ hp).differentiableWithinAt (by simp)
        have h2 := (((hasFDerivWithinAt_const e.inl (p k) strip).clm_comp
          (h1.hasFDerivWithinAt.clm_comp (hasFDerivWithinAt_const e.fst (p k) strip))).add_const
            (e.inr.comp ((1 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp e.snd))).fderivWithin
          (uniqueDiffOn_strip _ hp)
        rw [show fderivWithin ℝ M' strip (p k) = _ from h2]
        simp
      exact ⟨e.inl w, by simp [hM', hw0], by rwa [hd'], by rw [hd', hd', hw2]⟩
    · show v k (e.fst (Complex.I • w)) = _
      rw [show e.fst (Complex.I • w) = Complex.I • e.fst w from
          map_smul ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin 1 → ℂ)).comp
            e.equiv.symm.toContinuousLinearMap) Complex.I w, h.apply_smul_I]
      rfl
    · have hη : ContDiffOn ℝ ∞ (fun q => M' q (ξ q)) strip := hM'c.clm_apply hξ.1.2.1
      have h1 : (fun q => e.fst (modelOperator (blockPotential S') (fun q => M' q (ξ q)) q)) =
          fun q => M q (e.fst (modelOperator (blockPotential S) ξ q)) := by
        rw [← fieldOperator_comp e.fst (A := fun _ => Gauge.mulI (d + 1)) (B := blockPotential S')
          (A' := fun _ => Gauge.mulI d) (B' := S')
          (fun q _ z => by rw [mulI_eq_block q, fst_blockMap])
          (fun q _ z => fst_blockMap _ _ _ _) hη]
        rw [show (fun q => e.fst (M' q (ξ q))) = fun q => M q (e.fst (ξ q)) from
          funext fun q => fst_blockMap _ _ _ _]
        refine (h.operator_comp _ (comp_mem_stripSections e.fst
          (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hξ)).trans ?_
        have h3 := fieldOperator_comp e.fst (A := fun _ => Gauge.mulI (d + 1))
          (B := blockPotential S) (A' := fun _ => Gauge.mulI d) (B' := S)
          (fun q _ z => by rw [mulI_eq_block q, fst_blockMap])
          (fun q _ z => fst_blockMap _ _ _ _) hξ.1.2.1
        exact funext fun q => congrArg (M q) (congrFun h3 q)
      have h2 : (fun q => e.snd (modelOperator (blockPotential S') (fun q => M' q (ξ q)) q)) =
          fun q => e.snd (modelOperator (blockPotential S) ξ q) := by
        rw [← fieldOperator_comp e.snd (A := fun _ => Gauge.mulI (d + 1)) (B := blockPotential S')
          (A' := fun _ => Gauge.mulI 1)
          (B' := fun _ => diagI crossAngle) (fun q _ z => by rw [mulI_eq_block q, snd_blockMap])
          (fun q _ z => snd_blockMap _ _ _ _) hη,
          ← fieldOperator_comp e.snd (A := fun _ => Gauge.mulI (d + 1)) (B := blockPotential S)
          (A' := fun _ => Gauge.mulI 1)
          (B' := fun _ => diagI crossAngle) (fun q _ z => by rw [mulI_eq_block q, snd_blockMap])
          (fun q _ z => snd_blockMap _ _ _ _) hξ.1.2.1]
        congr 1
        exact funext fun q => by simp [hM']
      funext q
      rw [← e.inl_add_inr (modelOperator (blockPotential S') (fun q => M' q (ξ q)) q),
        show e.fst _ = _ from congrFun h1 q, show e.snd _ = _ from congrFun h2 q]
      simp [hM', blockMap]
  have hlift : IsLift M' (liftBorder e f) (fun u => Q (projSection e u)) :=
    ⟨fun i => proj_mem_stripForms e (hQ.mem i), fun ξ hξ => by
      show Q (projSection e fun q => M' q (ξ q)) = f.Q (projSection e ξ)
      refine (congrArg Q (funext fun q => fst_blockMap _ _ _ _)).trans (hQ.eq _ ?_)
      exact comp_mem_stripSections e.fst (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hξ⟩
  have key := hs _ _ (IsGeneric.withCrossing ha) (IsGeneric.withCrossing hb) _ _ _ _ _ _ hI
    (liftBorder e f) (fun u => Q (projSection e u)) (isModelFraming_liftBorder hf) hlift
  rw [shiftEnd_withCrossing hd, ← liftBorder_sphereSumBorder e f M 1 Q p v] at key
  exact key

section Orientation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {σ : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- The coherent orientation of a normalised system of signs. -/
def orientationOfSigns (hsys : IsSignSystem σ) (hins : IsNormalised σ) (hF : F.ExtendsLocally)
    (hT : ∀ J ∈ P, IsTamedPath Tα Tβ J) : CoherentOrientation P Tα Tβ where
  sign := fun x y _ J r b => orientationSign σ F (x : X) y J r b
  sign_eq_one_or := fun _ _ _ J _ _ hJ hr hb =>
    orientationSign_eq_one_or (hT J hJ) hF hr hsys.isModelSign hb
  sign_mul_relSign := fun _ _ _ J _ _ _ hJ hr hb hb' =>
    orientationSign_mul_relSign (hT J hJ) hF hr hsys.isModelSign hb hb'
  sign_transport := fun _ _ _ _ _ _ _ _ hJr hJc hc hb hb' hσ =>
    orientationSign_transport hF hsys.isModelSign (fun τ hτ => ⟨hT _ (hJr τ hτ).1, (hJr τ hτ).2⟩)
      hJc hc (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs =>
        gaugeSign_transport (hT _ (hJr 0 (left_mem_Icc.2 zero_le_one)).1).complex hF
          hsys.isModelSign (fun τ hτ => (hJr τ hτ).2) hc h₀ h₁ hf hg hs) hb hb' hσ
  sign_reframe := fun _ _ _ J _ _ _ hJ hr hq hmap hop hb =>
    orientationSign_reframe (hT J hJ) hF hr hq hmap hop hsys.isModelSign hsys.translate hb
  sign_glue := fun _ _ _ _ _ J _ _ _ _ _ hJ hr hr' hst hst' hseam hb hb' =>
    exists_orientationSign_glue (hT J hJ) hF hsys hr hr' hst hst' hseam hb hb'
  sign_sphereSum := fun _ _ _ _ J _ _ _ _ _ _ _ _ hJ hr hr' hsum hQ hb hb' =>
    orientationSign_sphereSum (hT J hJ) hr hr' hsum hF hsys.isModelSign
      (fun a b ha hb => hins a b ha hb _) hQ hb hb'

end Orientation

end FarFloer.Signs

end
