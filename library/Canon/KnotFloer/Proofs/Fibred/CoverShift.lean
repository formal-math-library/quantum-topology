/-
The cyclic cover moved along a motion of the open side.
-/
import Canon.KnotFloer.Proofs.Fibred.CoverBox
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldOver

/-!
# Moving the cyclic cover

A motion of the open side moves the map `ψ` within its homotopy class, so its end lifts to the
cyclic cover by a continuous shift of the angle.  Cocycles are pulled back along maps that are
continuous on the set only.

## Main results

* `FarFloer.FibredDetection.exists_coverShift`
* `FarFloer.FibredDetection.exists_comap_of_continuousOn`
-/

noncomputable section

open Set Filter Topology Real
open VanKampen (IsCocycleOn)
open scoped unitInterval

namespace FarFloer.FibredDetection

/-- Maps into the open side that start at the identity move the angle by a continuous shift. -/
theorem exists_coverShift {N : Type} [TopologicalSpace N] {h : N → ℝ} {ψ : N → ℂ}
    (hψ : ContinuousOn ψ {x | 0 < h x}) (hn : ∀ x, 0 < h x → ‖ψ x‖ = 1) {e : ℝ → N → N}
    (hec : Continuous fun p : ℝ × N => e p.1 p.2) (he0 : ∀ x, e 0 x = x)
    (hpos : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, 0 < h x → 0 < h (e r x)) :
    ∃ l : N → ℝ, ContinuousOn l {x | 0 < h x} ∧
      ∀ q ∈ sideCover h ψ, (e 1 q.1, q.2 + l q.1) ∈ sideCover h ψ := by
  classical
  let g : N → Circle := fun x =>
    if hx : ‖ψ x‖ = 1 then ⟨ψ x, mem_sphere_zero_iff_norm.2 hx⟩ else 1
  have hg : ∀ x, 0 < h x → (g x : ℂ) = ψ x := fun x hx => by simp [g, hn x hx]
  have hgc : ContinuousOn g {x | 0 < h x} := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : Continuous fun x : {x | 0 < h x} =>
        (⟨ψ x, mem_sphere_zero_iff_norm.2 (hn x x.2)⟩ : Circle) :=
      (continuousOn_iff_continuous_domRestrict.1 hψ).subtype_mk _
    exact this.congr fun x => Subtype.ext (hg x x.2).symm
  obtain ⟨θ, hθ, hθe⟩ := Canon.Sutured.hasLiftOn_div_of_homotopy hgc (S := {x | 0 < h x})
    hec.continuousOn (fun p hp => hpos _ hp.1 _ hp.2) fun x _ => he0 x
  refine ⟨fun x => θ x / (2 * π), hθ.div_const _, fun q hq => ?_⟩
  have h1 := hpos 1 (right_mem_Icc.2 zero_le_one) q.1 hq.1
  refine ⟨h1, ?_⟩
  have h2 := congrArg (fun z : Circle => (z : ℂ)) (hθe q.1 hq.1)
  simp only [Circle.coe_exp, Circle.coe_div, hg _ hq.1, hg _ h1] at h2
  have h3 : ψ q.1 ≠ 0 := fun e0 => by simpa [e0] using hn q.1 hq.1
  have h4 : 2 * π * (q.2 + θ q.1 / (2 * π)) = 2 * π * q.2 + θ q.1 := by field_simp
  rw [h4, Complex.ofReal_add, add_mul, Complex.exp_add, ← hq.2, h2, mul_div_cancel₀ _ h3]

/-- A cocycle pulls back along a map that is continuous on the set. -/
theorem exists_comap_of_continuousOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {L : Type*} [Group L] {s : Set X} {t : Set Y} {Φ : ∀ a b : X, Path a b → L}
    (hΦ : IsCocycleOn s Φ) {g : Y → X} (hg : ContinuousOn g t) (hgt : MapsTo g t s) :
    ∃ Ψ : ∀ a b : Y, Path a b → L, IsCocycleOn t Ψ ∧
      ∀ (a b : Y) (p : Path a b), (∀ u, p u ∈ t) →
        ∃ q : Path (g a) (g b), (∀ u, q u = g (p u)) ∧ Ψ a b p = Φ _ _ q := by
  classical
  have hgc : Continuous fun y : t => g y := continuousOn_iff_continuous_domRestrict.1 hg
  refine ⟨fun a b p => if hp : ∀ u, p u ∈ t then Φ _ _ ((p.subtypeMk hp).map hgc) else 1,
    ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩,
    fun a b p hp => ⟨(p.subtypeMk hp).map hgc, fun _ => rfl, dif_pos hp⟩⟩
  · have hpq := Path.trans_mem hp hq
    beta_reduce
    rw [dif_pos hp, dif_pos hq, dif_pos hpq, Path.subtypeMk_trans p q hp hq hpq, Path.map_trans]
    exact hΦ.1 _ _ (fun u => hgt (hp u)) fun u => hgt (hq u)
  · beta_reduce
    rw [dif_pos hp, dif_pos hq]
    refine hΦ.2 _ _ (fun u => hgt (hp u)) (fun u => hgt (hq u)) ?_
    exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
      (hpq.map ⟨fun y : t => (⟨g y, hgt y.2⟩ : s), hgc.subtype_mk _⟩)

end FarFloer.FibredDetection
