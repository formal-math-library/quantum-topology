/-
Geometric braids as strands in the box of a ball, after Habiro, Claspers and finite type
invariants of links, §5.3.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Clasper.BraidBallBox
import Canon.Lemmas.Braid.Geometric
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeTransitivity

/-!
# Geometric braids as strands in the box of a ball

A family of paths of points of the plane, one for each slot, is lifted to strands in the box of
`Canon.BraidWord` by the height and the change `Clasper.BraidBall.widen` of the first coordinate.
The half turns of `Braid.strand` and the slides of `Canon.BraidWord.strand` are joined by straight
segments, along which the strands stay apart.

## Main definitions and results

* `Clasper.BraidBall.lift`: the strands of paths in the plane.
* `Clasper.BraidBall.blend`: between the slides and the half turns of a word.
* `Clasper.BraidBall.isIsotopic_relinkLink_of_family`: strands that move give isotopic links.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.BraidBall

open Canon.BraidWord (strandX strandY IsStrands SeesBraidIn)

variable {n : ℕ}

/-- The strand at height `z` over the point `f p z` of the plane, in the coordinates of the box of
`Canon.BraidWord`. -/
def lift (f : Fin n → ℝ → ℂ) (p : Fin n) (z : ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  !₂[widen n (f p z).re, (f p z).im, z]

/-- The lifted strands keep their height. -/
@[simp] theorem lift_two (f : Fin n → ℝ → ℂ) (p : Fin n) (z : ℝ) : lift f p z 2 = z := rfl

/-- A path that rests in its slot lifts to a straight strand. -/
theorem lift_eq_straight {f : Fin n → ℝ → ℂ} {p : Fin n} {z : ℝ} (h : f p z = (p.val : ℂ)) :
    lift f p z = Canon.BraidWord.strand ([] : Canon.BraidWord n) p z := by
  simp [lift, h, Canon.BraidWord.strand_nil, widen_natCast]

/-- The lift of a family of smooth paths is smooth. -/
theorem contDiff_lift_family {F : ℝ → Fin n → ℝ → ℂ} {p : Fin n}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 p x.2) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => lift (F x.1) p x.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [lift]
  · exact (contDiff_widen n).comp (Complex.reCLM.contDiff.comp hF)
  · exact Complex.imCLM.contDiff.comp hF
  · exact contDiff_snd

/-- Paths in the open rectangle that rest in their slots beyond the ends and never meet lift to
strands. -/
theorem isStrands_lift {f : Fin n → ℝ → ℂ} (hf : ∀ p, ContDiff ℝ ∞ (f p))
    (hst : ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, f p z = (p.val : ℂ))
    (hbox : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1,
      -1 / 2 < (f p z).re ∧ (f p z).re < n - 1 / 2 ∧ |(f p z).im| < 1)
    (hinj : ∀ z ∈ Icc (0 : ℝ) 1, Injective fun p => f p z) : IsStrands (lift f) where
  contDiff p := by
    exact (contDiff_lift_family (F := fun _ => f) ((hf p).comp contDiff_snd)).comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  height p z := lift_two f p z
  straight p z hz := lift_eq_straight (hst p z hz)
  mem p z hz := by
    obtain ⟨h₀, h₁, h₂⟩ := hbox p z hz
    have hn : n ≠ 0 := fun h => absurd p.isLt (by omega)
    obtain ⟨h3, h4⟩ := (widen_mem_Icc_iff hn).2 ⟨h₀.le, h₁.le⟩
    rw [abs_lt] at h₂
    simp [Canon.BraidWord.box, lift]
    exact ⟨⟨h3, h4⟩, ⟨h₂.1.le, h₂.2.le⟩, hz⟩
  injective p q z hz h := by
    have h₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
    have h₁ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h
    simp [lift] at h₀ h₁
    exact hinj z hz (Complex.ext ((strictMono_widen n).injective h₀) h₁)

/-! ### Between slides and half turns -/

/-- The point of the plane at depth `t` on the segment from the sliding to the turning strand
`p` of the word `w`, in the weight `u`. -/
def blend (w : List (Fin (n - 1) × Bool)) (u : ℝ) (p : Fin n) (t : ℝ) : ℂ :=
  (((1 - u) * (strandX w p t - 1) + u * (Braid.strand w p t).re : ℝ) : ℂ) +
    (((1 - u) * strandY w p t + u * (Braid.strand w p t).im : ℝ) : ℂ) * Complex.I

/-- The blend has the coordinates of `Braid.ClosedBraid.blendPoint`. -/
theorem blend_re_im (w : List (Fin (n - 1) × Bool)) (u : ℝ) (p : Fin n) (t : ℝ) :
    (blend w u p t).re = (Braid.ClosedBraid.blendPoint w u p t).1 - 1 ∧
      (blend w u p t).im = -(Braid.ClosedBraid.blendPoint w u p t).2 := by
  simp [blend, Braid.ClosedBraid.blendPoint]
  constructor <;> ring

/-- In the weight one the blend is the turning strand. -/
theorem blend_one (w : List (Fin (n - 1) × Bool)) (p : Fin n) (t : ℝ) :
    blend w 1 p t = Braid.strand w p t := by
  simp [blend]

/-- The blend is smooth in the weight and the depth. -/
theorem contDiff_blend (w : List (Fin (n - 1) × Bool)) (p : Fin n) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => blend w x.1 p x.2 := by
  have hb := Braid.ClosedBraid.contDiff_blendPoint w p
  have h : (fun x : ℝ × ℝ => blend w x.1 p x.2) = fun x =>
      (((Braid.ClosedBraid.blendPoint w x.1 p x.2).1 - 1 : ℝ) : ℂ) +
        ((-(Braid.ClosedBraid.blendPoint w x.1 p x.2).2 : ℝ) : ℂ) * Complex.I := funext fun x => by
    obtain ⟨h₀, h₁⟩ := blend_re_im w x.1 p x.2
    rw [← h₀, ← h₁, Complex.re_add_im]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp hb).sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp hb).neg).mul contDiff_const)

/-- Beyond the ends of a pure word the blend rests in the slots. -/
theorem blend_of_outside {w : List (Fin (n - 1) × Bool)} (hw : Braid.strandPerm w = 1) (u : ℝ)
    (p : Fin n) {t : ℝ} (ht : t ≤ 0 ∨ (w.length : ℝ) ≤ t) : blend w u p t = (p.val : ℂ) := by
  obtain ⟨h₀, h₁⟩ := blend_re_im w u p t
  have h : Braid.ClosedBraid.blendPoint w u p t = Canon.StrandSystem.base p := by
    rcases ht with ht | ht
    · exact Braid.ClosedBraid.blendPoint_before w u p ht
    · rw [Braid.ClosedBraid.blendPoint_after w u p ht, hw, Equiv.Perm.coe_one, id]
  rw [h] at h₀ h₁
  apply Complex.ext <;> simp_all [Canon.StrandSystem.base]

/-- The blends stay in the open rectangle. -/
theorem blend_mem (w : List (Fin (n - 1) × Bool)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : Fin n)
    (t : ℝ) : -1 / 2 < (blend w u p t).re ∧ (blend w u p t).re < n - 1 / 2 ∧
      |(blend w u p t).im| < 1 := by
  obtain ⟨⟨a₀, a₁⟩, a₂⟩ := Canon.BraidWord.strand_mem_box w p t
  obtain ⟨b₀, b₁⟩ := Braid.strand_re_mem w p t
  have b₂ := Braid.strand_abs_im_le w p t
  rw [abs_le] at a₂ b₂
  obtain ⟨u₀, u₁⟩ := hu
  have u₁' : 0 ≤ 1 - u := by linarith
  simp [blend]
  rw [abs_lt]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Distinct blends are at distinct points. -/
theorem blend_injective (w : List (Fin (n - 1) × Bool)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : Injective fun p : Fin n => blend w u p t := fun p q h => by
  simp only at h
  obtain ⟨p₀, p₁⟩ := blend_re_im w u p t
  obtain ⟨q₀, q₁⟩ := blend_re_im w u q t
  rw [h] at p₀ p₁
  exact Braid.ClosedBraid.blendPoint_injective w hu.1 hu.2 t
    (Prod.ext (by linarith) (by linarith))

/-- In the weight zero the lift of the blend is the strand of `Canon.BraidWord`. -/
theorem lift_blend_zero (w : List (Fin (n - 1) × Bool)) :
    lift (fun p z => blend w 0 p ((w.length : ℝ) * (1 - z))) = Canon.BraidWord.strand w := by
  funext p z
  obtain ⟨⟨a₀, a₁⟩, -⟩ := Canon.BraidWord.strand_mem_box w p ((w.length : ℝ) * (1 - z))
  simp [lift, blend, Canon.BraidWord.strand]
  rw [widen_of_mem (by linarith) (by linarith)]
  ring

/-! ### Purity and the terms of the lower central series -/

/-- A braid is in a term of the lower central series of the pure braid group exactly when the
braid of the other presentation is. -/
theorem mem_lowerCentralSeries_iff {b : Braid.BraidGroup n} {j : ℕ}
    {x : Canon.BraidGroup.pureBraidGroup n} (h : Bridge.Braid.groupEquiv n b = x.val) :
    b ∈ (Braid.PureBraidGroup n).lowerCentralSeries j ↔
      x ∈ (⊤ : Subgroup (Canon.BraidGroup.pureBraidGroup n)).lowerCentralSeries j := by
  rw [Braid.mem_lowerCentralSeries_pure_iff, h, ← Subgroup.top_subtype_lowerCentralSeries]
  exact Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)

/-! ### Moving strands -/

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

/-- A family of lifted paths moves a link with straight strands in the box by an isotopy. -/
theorem isIsotopic_relinkLink_of_family {e : (EuclideanSpace ℝ (Fin 3)) → M} {L : Canon.ProperLink
    J M c a}
    (h : SeesBraidIn e ([] : Canon.BraidWord n) L) {F : ℝ → Fin n → ℝ → ℂ}
    (hF : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 p x.2)
    (hst : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, F s p z = (p.val : ℂ))
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ∀ z ∈ Icc (0 : ℝ) 1,
      -1 / 2 < (F s p z).re ∧ (F s p z).re < n - 1 / 2 ∧ |(F s p z).im| < 1)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, Injective fun p => F s p z)
    {P Q : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3))} (hP : IsStrands P) (hQ : IsStrands Q) (eP : lift
        (F 0) = P)
    (eQ : lift (F 1) = Q) : (h.relinkLink hP).IsIsotopic (h.relinkLink hQ) := by
  subst eP eQ
  exact h.isIsotopic_relinkLink (P := fun s => lift (F s)) (fun p => contDiff_lift_family (hF p))
    (fun s hs => isStrands_lift (fun p => (hF p).comp (contDiff_const.prodMk contDiff_id))
      (hst s) (hbox s hs) (hinj s hs))
    fun s p z hz => lift_eq_straight (hst s p z hz)

end Clasper.BraidBall
