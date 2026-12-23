/-
A term of the integral along a seam with one field of a piece taken out.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.CrossIntegrable
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.SlotSeries
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Existence

/-!
# A field on the seam that meets a form alone

If one of `k + 1` fields `𝔹` on a seam is only integrated against a form, then in a term of the
Gaussian integral it can be integrated out: what remains is the term with `k` fields, the form being
a field `𝔸` among the outer variables of the other piece.

## Main definitions

* `BVBFV.IsSingleExpansion`: functions of fields given by integrals with regular factors.
* `BVBFV.seamField`: a field `𝔸` on the seam as a variable.

## Main results

* `BVBFV.IsSeamTerm.slot`: the field is integrated out.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {k : ℕ}
  {ι ρ ρ₁ ρ₂ : Type} {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

theorem filterMap_ofFn {α β : Type*} {f : α → Option β} {g : Fin k → α} {h : Fin k → β}
    (hf : ∀ r, f (g r) = some (h r)) : (List.ofFn g).filterMap f = List.ofFn h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.filterMap_cons_some (hf 0), ih fun r => hf r.succ]

section Borrow

variable {P : PolarisedManifold n} {gf : GaugeFixing P} {c : ResidualBases gf}

/-- A boundary field as a variable for other residual fields. -/
def otherResidual (deg : ρ → ℕ) :
    (c.gaugeData.variables ι).Point → Option (compositeSpace n P.N ι ρ P.aPart deg).Point
  | ⟨Sum.inl _, _⟩ => none
  | ⟨Sum.inr j, β⟩ => some ⟨Sum.inr j, β⟩

theorem listDegree_filterMap_otherResidual {l : List (c.gaugeData.variables ι).Point}
    (hl : l.all (·.1.isRight)) : (compositeSpace n P.N ι ρ P.aPart deg).listDegree
      (l.filterMap (otherResidual deg)) = (c.gaugeData.variables ι).listDegree l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨j | j, β⟩ := x
    · simp at hl
    · rw [List.filterMap_cons_some (show otherResidual deg _ = some _ from rfl), listDegree_cons,
        listDegree_cons, ih (by simpa using hl)]
      rfl

/-- Functionals of variables with other residual fields move entries by the Koszul sign. -/
theorem movesToFront_otherResidual
    {f : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing} (hf : MovesToFront f)
    (a : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    MovesToFront fun l : List (c.gaugeData.variables ι).Point =>
      if l.all (·.1.isRight) then f (l.filterMap (otherResidual deg) ++ a) else 0 := by
  intro pre post x K e
  dsimp only
  by_cases h : (pre ++ x :: post).all (·.1.isRight)
  · have h' : (x :: (pre ++ post)).all (·.1.isRight) := by
      simp only [List.all_append, List.all_cons, Bool.and_eq_true] at h ⊢
      tauto
    rw [if_pos h, if_pos h']
    simp only [List.all_append, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨j | j, β⟩ := x
    · simp at h
    rw [List.filterMap_append,
      List.filterMap_cons_some (show otherResidual deg _ = some _ from rfl),
      List.filterMap_cons_some (show otherResidual deg _ = some _ from rfl), List.append_assoc,
      List.cons_append, hf, listDegree_filterMap_otherResidual h.1, List.filterMap_append,
      List.cons_append, List.append_assoc]
    rfl
  · rw [if_neg h, if_neg fun h' => h ?_]
    · simp
    · simp only [List.all_append, List.all_cons, Bool.and_eq_true] at h' ⊢
      tauto

end Borrow

/-- A term only depends on the parity of the variables between the fields. -/
theorem IsSeamTerm.congr_degree {v₂ : ∀ q : Fin k → Fin (n + 1), FieldFunction M₂ false q}
    {v₁ : ∀ q : Fin k → Fin (n + 1), FieldFunction M₁ true q} {d d' : ℤ} {t : ℂ}
    (h : IsSeamTerm G v₂ v₁ d t) (hd : Even (d - d')) : IsSeamTerm G v₂ v₁ d' t := by
  obtain ⟨κ₂, κ₁, h₂, h₁, -⟩ := id h
  exact ⟨κ₂, κ₁, h₂, h₁, h.eq_integral h₂ h₁ (fun _ _ _ => rfl) (fun _ _ _ => rfl) hd⟩

/-- The functions `c` of `k` fields on `A`, one for each power of `ħ`, are a finite sum of integrals
of the fields with regular factors at one number of points. -/
def IsSingleExpansion {P : PolarisedManifold n} {inA : Bool} (gd : GaugeData n P.M P.N)
    (A : Set P.N) (c : ℤ → ∀ q : Fin k → Fin (n + 1), FieldFunction P inA q) : Prop :=
  ∃ K val, HasSeamExpansion P gd inA A K val ∧ ∀ e q β (hβ : ∀ r, ∀ z ∉ A, (β r).1 z = 0),
    c e q β = val (fun r => (q r : ℕ)) (fun r => ⟨(β r).1, (β r).2.1, hβ r⟩) e

variable (G) in
/-- A field `𝔸` on the seam as a variable of `M₁`. -/
def seamField (deg₁ : ρ₁ → ℕ) (i : ι) {p : ℕ} (α : formsOn M₁ (range G.seam₂) p) :
    (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point :=
  ⟨Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, p),
    (⟨α.1, α.2.1, fun y hy => α.2.2 y fun h => hy (G.seam₂_spec.2.2.2.2 h)⟩ :
      sideForms n M₁.N M₁.aPart p)⟩

/-- **A field on the seam that meets a form alone is integrated out**: the form becomes a field of
the other piece. -/
theorem IsSeamTerm.slot (hn : n ≠ 0) {gd₂ : GaugeData n M₂.M M₂.N} {gd₁ : GaugeData n M₁.M M₁.N}
    (hincl₂ : gd₂.incl = M₂.incl) (heta₂ : IsSmoothOnTwoPoints M₂ gd₂.eta)
    (hincl₁ : gd₁.incl = M₁.incl) (heta₁ : IsSmoothOnTwoPoints M₁ gd₁.eta)
    {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point} (hmove : MovesToFront Ψ₁)
    {p : ℕ} (hp : p ≤ n) (α : formsOn M₁ (range G.seam₂) p) (r : Fin (k + 1))
    (i : Fin (k + 1) → ι) {K₂ K₁ : ℕ} {e₂ e₁ d : ℤ} {t : ℂ}
    (h₂ : IsSingleExpansion gd₂ (range G.seam₁)
      (fieldCoeff (fieldSeries false Ψ₂ a) (fun j => i (r.succAbove j)) K₂))
    (h₁ : IsSingleExpansion gd₁ (range G.seam₂) (fieldCoeff (fieldSeries true Ψ₁ c) i K₁))
    (h₁' : IsSingleExpansion gd₁ (range G.seam₂) (fieldCoeff
      (fieldSeries true Ψ₁ (seamField G deg₁ (i r) α :: c)) (fun j => i (r.succAbove j)) K₁))
    (ht : IsSeamTerm G (fieldCoeff (fieldSeries false Ψ₂ a) (fun j => i (r.succAbove j)) K₂ e₂)
      (fieldCoeff (fieldSeries true Ψ₁ (seamField G deg₁ (i r) α :: c))
        (fun j => i (r.succAbove j)) K₁ e₁) d t) :
    IsSeamTerm G (slotFunction r (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1)
        (fieldCoeff (fieldSeries false Ψ₂ a) (fun j => i (r.succAbove j)) K₂ e₂))
      (fieldCoeff (fieldSeries true Ψ₁ c) i K₁ e₁) (1 - p + d)
      (-(signParity ((1 - p) * d) * Complex.I * t)) := by
  classical
  obtain ⟨gf₂⟩ := nonempty_gaugeFixing M₂
  obtain ⟨c₂⟩ := nonempty_residualBases gf₂
  obtain ⟨gf₁⟩ := nonempty_gaugeFixing M₁
  obtain ⟨c₁⟩ := nonempty_residualBases gf₁
  -- a variable of the parity of `d`
  let m : ℕ := ((compositeDegree n false 1 - d) % 2).toNat
  let z : (c₂.gaugeData.variables ι).Point :=
    ⟨Sum.inr (false, ⟨[i r], List.cons_ne_nil _ _⟩, m), (0 : sideForms n M₂.N M₂.aPartᶜ m)⟩
  have hz : Even ((c₂.gaugeData.variables ι).listDegree [z] - d) := by
    have h0 : (c₂.gaugeData.variables ι).listDegree [z] = compositeDegree n false 1 - m := by
      show compositeDegree n false 1 - (m : ℤ) + 0 = _
      ring
    rw [h0, Int.even_iff]
    omega
  let f₂ : List (c₂.gaugeData.variables ι).Point → StateRing := fun l =>
    Ψ₂ (l.dropLast.filterMap (otherResidual deg₂) ++ a)
  let f₁ : List (c₁.gaugeData.variables ι).Point → StateRing := fun l =>
    if l.all (·.1.isRight) then Ψ₁ (l.filterMap (otherResidual deg₁) ++ c) else 0
  have hf₁ : MovesToFront f₁ := movesToFront_otherResidual hmove c
  have hle : ∀ {k : ℕ} (q : Fin k → Fin (n + 1)) s, (q s : ℕ) ≤ n := fun q s =>
    Nat.le_of_lt_succ (q s).2
  -- whole forms of the dependences
  obtain ⟨_, val₂, hexp₂, hv₂⟩ := h₂
  obtain ⟨A, hA, hAv⟩ := exists_fullForms (isSeamMap_seam₁ G) hincl₂ heta₂ hexp₂ e₂
  obtain ⟨_, val₁, hexp₁, hv₁⟩ := h₁
  obtain ⟨F, hF, hFv⟩ := exists_fullForms (isSeamMap_seam₂ G) hincl₁ heta₁ hexp₁ e₁
  obtain ⟨_, val₁', hexp₁', hv₁'⟩ := h₁'
  obtain ⟨F', -, hFv'⟩ := exists_fullForms (isSeamMap_seam₂ G) hincl₁ heta₁ hexp₁' e₁
  have hf₂ : ∀ (q : Fin k → Fin (n + 1)) (β : ∀ s, formsOn M₂ (range G.seam₁) (q s : ℕ)),
      f₂ ((List.ofFn fun j => seamVariableB G (i (r.succAbove j)) (β j)) ++ [z]) =
        fieldSeries false Ψ₂ a k (fun j => i (r.succAbove j)) q fun s => ⟨(β s).1, (β s).2.1,
          fun y hy => (β s).2.2 y fun h => hy (G.seam₁_spec.2.2.2.2 h)⟩ := fun q β =>
    congrArg (fun l => Ψ₂ (l ++ a)) ((congrArg _ (List.dropLast_concat ..)).trans
      (filterMap_ofFn fun s => rfl))
  have hA' : ∀ q, IsSeamKernelB G f₂ [z] (fun j => i (r.succAbove j)) q K₂ e₂
      (fullKernelB G A q) := fun q => ⟨isBlockHomogeneous_blockKernel _ _, fun β => by
    obtain ⟨h3, h4⟩ := hAv (fun s => (q s : ℕ)) (fun s => n - (q s : ℕ))
      (fun s => Nat.add_sub_cancel' (hle q s)) β
    refine ⟨h3, Eq.trans ?_ h4⟩
    exact (congrArg (fun x => (PowerSeries.coeff K₂ x).coeff e₂) (hf₂ q β)).trans
      (hv₂ e₂ q _ fun s => (β s).2.2)⟩
  have hside : ∀ {k : ℕ} (i : Fin k → ι) (u : Fin k → ℕ)
      (β : ∀ s, formsOn M₁ (range G.seam₂) (u s)) (b : List (c₁.gaugeData.variables ι).Point),
      b.all (·.1.isRight) → f₁ ((List.ofFn fun s => seamVariableA G (i s) (β s)) ++ b) =
        Ψ₁ ((List.ofFn fun s => seamField G deg₁ (i s) (β s)) ++
          (b.filterMap (otherResidual deg₁) ++ c)) := by
    intro k i u β b hb
    have h0 : ((List.ofFn fun s => seamVariableA G (i s) (β s)) ++ b).all (·.1.isRight) := by
      rw [List.all_append, hb, Bool.and_true, List.all_eq_true]
      intro x hx
      obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hx
      rfl
    refine (if_pos h0).trans (congrArg Ψ₁ ?_)
    rw [List.filterMap_append, List.append_assoc]
    exact congrArg (· ++ _) (filterMap_ofFn fun s => rfl)
  have hM : ∀ q, IsSeamKernelA G f₁ [] i q K₁ e₁ (fullKernelA G F q) := fun q =>
    ⟨isBlockHomogeneous_blockKernel _ _, fun β => by
      obtain ⟨h3, h4⟩ := hFv (fun s => n - (q s : ℕ)) (fun s => (q s : ℕ))
        (fun s => Nat.sub_add_cancel (hle q s)) β
      refine ⟨h3, Eq.trans ?_ h4⟩
      exact (congrArg (fun x => (PowerSeries.coeff K₁ x).coeff e₁) (hside i _ β [] rfl)).trans
        (hv₁ e₁ (fun s => ⟨n - (q s : ℕ), by omega⟩) (fun s => ⟨(β s).1, (β s).2.1,
          fun y hy => (β s).2.2 y fun h => hy (G.seam₂_spec.2.2.2.2 h)⟩) fun s => (β s).2.2)⟩
  have hM' : ∀ q, IsSeamKernelA G f₁ [seamVariableA G (i r) α] (fun j => i (r.succAbove j)) q K₁ e₁
      (fullKernelA G F' q) := fun q =>
    ⟨isBlockHomogeneous_blockKernel _ _, fun β => by
      obtain ⟨h3, h4⟩ := hFv' (fun s => n - (q s : ℕ)) (fun s => (q s : ℕ))
        (fun s => Nat.sub_add_cancel (hle q s)) β
      refine ⟨h3, Eq.trans ?_ h4⟩
      exact (congrArg (fun x => (PowerSeries.coeff K₁ x).coeff e₁)
        (hside (fun j => i (r.succAbove j)) _ β [seamVariableA G (i r) α] rfl)).trans
        (hv₁' e₁ (fun s => ⟨n - (q s : ℕ), by omega⟩) (fun s => ⟨(β s).1, (β s).2.1,
          fun y hy => (β s).2.2 y fun h => hy (G.seam₂_spec.2.2.2.2 h)⟩) fun s => (β s).2.2)⟩
  obtain ⟨w, κc, hhom, hval, hint, hV⟩ := exists_slotTerm_left hn hf₁ hp α r i A hA' F hM
    fun u v D D' => isConfigurationIntegrable_slotPieceFibre (isSeamMap_seam₁ G) (isSeamMap_seam₂ G)
      hincl₂ heta₂ hincl₁ heta₁ hA hF (α.2.1.pullback G.seam₂_spec.1) r u v D D'
  -- the two terms by these kernels
  have hrev : ∀ {k : ℕ} (E : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
      (q : Fin k → Fin (n + 1)), fullKernelA G E (fun s => (q s).rev) =
        blockKernel G E (realSign (pairExponent n true fun s => (q s : ℕ)))
          fun s => n - (q s : ℕ) := fun E q => by
    have e1 : (fun s => n - ((q s).rev : ℕ)) = fun s => (q s : ℕ) :=
      funext fun s => by rw [Fin.val_rev]; have := hle q s; omega
    have e2 : (fun s => ((q s).rev : ℕ)) = fun s => n - (q s : ℕ) :=
      funext fun s => by rw [Fin.val_rev]; omega
    rw [fullKernelA, e1, e2]
  choose κs hκs hfs hprod using fun q => exists_kernel_sum (G := G) (Finset.univ : Finset Unit)
    (fun _ => w q) (fun _ => κc q) fun _ _ => hhom q
  simp only [Finset.univ_unique, Finset.sum_singleton] at hfs hprod
  have hneg : ∀ {k : ℕ} (κ μ : (Fin k → Fin (n + 1)) → SeamKernel G k) (d : ℤ),
      configurationIntegral M.orientation (-G.seamOrientation) (contractionIntegrand G
        (fun q => ofKernel (κ q)) (fun q => ofKernel (μ fun s => (q s).rev)) d) =
      (-1) ^ k * (((-1) ^ n) ^ k * configurationIntegral M.orientation G.seamOrientation
        (signedKernelSum G d κ μ)) := fun κ μ d => by
    rw [configurationIntegral_neg, contractionIntegrand_ofKernel, configurationIntegral_mul_left]
  have hright : ∀ q, IsFieldKernel G G.seam₂ true (fieldCoeff (fieldSeries true Ψ₁ c) i K₁ e₁ q)
      (ofKernel (fullKernelA G F fun s => (q s).rev)) := fun q => by
    rw [hrev]
    refine isFieldKernel_ofKernel (isBlockHomogeneous_blockKernel _ _) fun β hβ => ?_
    rw [hv₁ e₁ q β hβ]
    exact hFv (fun s => (q s : ℕ)) (fun s => n - (q s : ℕ)) (fun s => Nat.add_sub_cancel' (hle q s))
      fun s => ⟨(β s).1, (β s).2.1, hβ s⟩
  have hright' : ∀ q, IsFieldKernel G G.seam₂ true (fieldCoeff (fieldSeries true Ψ₁
      (seamField G deg₁ (i r) α :: c)) (fun j => i (r.succAbove j)) K₁ e₁ q)
      (ofKernel (fullKernelA G F' fun s => (q s).rev)) := fun q => by
    rw [hrev]
    refine isFieldKernel_ofKernel (isBlockHomogeneous_blockKernel _ _) fun β hβ => ?_
    rw [hv₁' e₁ q β hβ]
    exact hFv' (fun s => (q s : ℕ)) (fun s => n - (q s : ℕ))
      (fun s => Nat.add_sub_cancel' (hle q s)) fun s => ⟨(β s).1, (β s).2.1, hβ s⟩
  have hleft : ∀ q, IsFieldKernel G G.seam₁ false (fieldCoeff (fieldSeries false Ψ₂ a)
      (fun j => i (r.succAbove j)) K₂ e₂ q) (ofKernel (fullKernelB G A q)) := fun q => by
    refine isFieldKernel_ofKernel (isBlockHomogeneous_blockKernel _ _) fun β hβ => ?_
    rw [hv₂ e₂ q β hβ]
    exact hAv (fun s => (q s : ℕ)) (fun s => n - (q s : ℕ)) (fun s => Nat.add_sub_cancel' (hle q s))
      fun s => ⟨(β s).1, (β s).2.1, hβ s⟩
  have hslot : ∀ q, IsFieldKernel G G.seam₁ false (slotFunction r
      (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1) (fieldCoeff (fieldSeries false Ψ₂ a)
        (fun j => i (r.succAbove j)) K₂ e₂) q) (ofKernel (κs q)) := fun q => by
    refine isFieldKernel_ofKernel (hκs q) fun β hβ => ?_
    obtain ⟨h3, h4⟩ := hval q fun s => ⟨(β s).1, (β s).2.1, hβ s⟩
    rw [hfs]
    refine ⟨h3.mul_left _, ?_⟩
    rw [configurationIntegral_mul_left]
    exact (congrArg (slotNumber r _ q β * ·) (congrArg (fun x => (PowerSeries.coeff K₂ x).coeff e₂)
      (hf₂ (fun j => q (r.succAbove j)) fun j => ⟨(β (r.succAbove j)).1, (β (r.succAbove j)).2.1,
        hβ (r.succAbove j)⟩).symm)).trans h4.symm
  have hsum : signedKernelSum G (1 - (p : ℤ) + (c₂.gaugeData.variables ι).listDegree [z]) κs
      (fullKernelA G F) = fun x y v => ∑ q, contractionSign n q
        (1 - (p : ℤ) + (c₂.gaugeData.variables ι).listDegree [z]) * interleavingSign n q * w q *
          kernelProduct G (κc q) (fullKernelA G F q) x y v := by
    funext x y v
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [(hprod q _ x y v).1]
    ring
  have ht' := (ht.eq_integral hleft hright' (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (d' := (c₂.gaugeData.variables ι).listDegree [z]) (by rwa [← even_neg, neg_sub])).2
  refine IsSeamTerm.congr_degree (d := 1 - (p : ℤ) + (c₂.gaugeData.variables ι).listDegree [z])
    ⟨_, _, hslot, hright, ?_, ?_⟩ (by rwa [add_sub_add_left_eq_sub])
  · refine isConfigurationIntegrable_neg.2 ?_
    rw [contractionIntegrand_ofKernel, hsum]
    exact hint.mul_left _
  · have hs : signParity (n + (1 - (p : ℤ)) * (c₂.gaugeData.variables ι).listDegree [z]) =
        (-1) ^ n * signParity ((1 - p) * d) := by
      rw [signParity_add, signParity_natCast, signParity, signParity, (Int.negOnePow_eq_iff _ _).2
        (show Even (_ * _ - _ * d) by rw [← mul_sub]; exact hz.mul_left _)]
    have hn2 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [hneg, hsum, hV, seamTerm_eq hA' hM', ht', hneg, hs]
    generalize configurationIntegral M.orientation G.seamOrientation _ = X
    linear_combination signParity ((1 - p) * d) * Complex.I * (-1) ^ k * ((-1) ^ n) ^ k * X * hn2

end BVBFV
