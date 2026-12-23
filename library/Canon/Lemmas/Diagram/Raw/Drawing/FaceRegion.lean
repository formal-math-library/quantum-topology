/-
The region of the plane on the right of the walk around a face of a drawn code.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Corner
import Canon.Lemmas.Diagram.Raw.Drawing.Planar

/-!
# The region beside a face

The points just to the right of the arc of a dart lie in one component of the complement of the
curves, and this component is the same for the next dart of the walk around the face: the two
arcs bound a corner.  So the points to the right of all the arcs of a face lie in one component.

## Main definitions and results

* `Diagram.RawPD.ComplexDrawing.IsRightOf`: a set contains the points just right of an arc.
* `Diagram.RawPD.ComplexDrawing.exists_isRightOf_of_sameCycle`: two darts of one face have their
  right sides in one connected set off the curves.
-/

open Set ComplexCurve Filter

open scoped Topology

namespace Diagram

namespace RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- The set `C` contains the points next to the arc of `d` on the right of the walk from `d`. -/
def IsRightOf (C : Set ℂ) (d : P.Dart) : Prop :=
  ∀ θ ∈ Ioo 0 (A.len d), ∀ w : ℂ,
    cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0 →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve (A.comp d) (A.par d + o.sgn d * θ) + ε * w ∈ C

/-- A component that shares a point with a connected set off the curves contains this set. -/
theorem subset_component_of_mem {q y : ℂ} {T : Set ℂ} (hT : IsPreconnected T)
    (hTs : T ⊆ A.supportᶜ) (hyT : y ∈ T) (hy : y ∈ connectedComponentIn A.supportᶜ q) :
    T ⊆ connectedComponentIn A.supportᶜ q := by
  rw [connectedComponentIn_eq hy]
  exact hT.subset_connectedComponentIn hyT hTs

/-- The right side of every arc lies in one component of the complement of the curves. -/
theorem exists_isRightOf (d : P.Dart) :
    ∃ q, A.IsRightOf (connectedComponentIn A.supportᶜ q) d := by
  set v : ℝ → ℂ := fun θ => o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ) with hv
  have hvc : Continuous v :=
    continuous_const.mul ((A.continuous_velocity _).comp (by fun_prop))
  have hsgn : (o.sgn d : ℂ) ≠ 0 := by
    rcases o.sgn_eq_or d with h | h <;> simp [h]
  have hv0 : ∀ θ, v θ ≠ 0 := fun θ => mul_ne_zero hsgn (A.velocity_ne_zero _ _)
  let Good : Set ℂ → ℝ × ℂ → Prop := fun C x => ∀ᶠ ε : ℝ in 𝓝[>] 0,
    A.curve (A.comp d) (A.par d + o.sgn d * x.1) + ε * (v x.1 * x.2) ∈ C
  set S : Set (ℝ × ℂ) := Ioo 0 (A.len d) ×ˢ {a : ℂ | a.im < 0}
  have hS : IsPreconnected S :=
    isPreconnected_Ioo.prod (convex_halfSpace_lt Complex.imLm.isLinear 0).isPreconnected
  -- near a point of the domain the component does not change
  have hloc : ∀ x ∈ S, ∃ q, ∀ᶠ y in 𝓝 x, Good (connectedComponentIn A.supportᶜ q) y := by
    intro x hx
    obtain ⟨η, hη, R, hR, T, hTc, hTs, hT⟩ := A.exists_thin_region (A.isSimple_arc d hx.1)
      (w₁ := v x.1 * x.2) (by
        intro h0
        have h1 : cross (v x.1) (v x.1 * x.2) = 0 := by
          show cross (o.sgn d * A.velocity _ _) _ = 0
          rw [cross_real_mul_left, h0, mul_zero]
        rw [cross_mul_self_left] at h1
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact hv0 _ (Complex.normSq_eq_zero.1 h2)
        · exact ne_of_lt (show x.2.im < 0 from hx.2) h2)
    have hbase := hT (A.par d + o.sgn d * x.1) (by rw [sub_self, abs_zero]; exact hη) (v x.1 * x.2)
      (by rw [sub_self, norm_zero]; exact hη) (R / 2) ⟨half_pos hR, half_lt_self hR⟩
    obtain ⟨q, hq⟩ : ∃ q, q ∈ T := ⟨_, hbase⟩
    have h1 : ∀ᶠ y : ℝ × ℂ in 𝓝 x,
        |A.par d + o.sgn d * y.1 - (A.par d + o.sgn d * x.1)| < η := by
      refine ((Continuous.abs (by fun_prop)).continuousAt.eventually (gt_mem_nhds ?_))
      simpa using hη
    have h2 : ∀ᶠ y : ℝ × ℂ in 𝓝 x, ‖v y.1 * y.2 - v x.1 * x.2‖ < η := by
      refine (Continuous.norm (((hvc.comp continuous_fst).mul continuous_snd).sub
        continuous_const)).continuousAt.eventually (gt_mem_nhds ?_)
      simpa using hη
    refine ⟨q, (h1.and h2).mono fun y hy => ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact hTc.subset_connectedComponentIn hq hTs (hT _ hy.1 _ hy.2 ε hε)
  -- hence it is the same on the whole domain
  have heq : ∀ {x q q'}, Good (connectedComponentIn A.supportᶜ q) x →
      Good (connectedComponentIn A.supportᶜ q') x →
      connectedComponentIn A.supportᶜ q = connectedComponentIn A.supportᶜ q' := fun h h' => by
    obtain ⟨ε, h1, h2⟩ := (h.and h').exists
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  have hall : ∀ x ∈ S, ∀ y ∈ S, ∀ q, Good (connectedComponentIn A.supportᶜ q) x ↔
      Good (connectedComponentIn A.supportᶜ q) y := fun x hx y hy =>
    hS.induction₂ (fun x y => ∀ q, Good (connectedComponentIn A.supportᶜ q) x ↔
      Good (connectedComponentIn A.supportᶜ q) y) (fun x hx => by
        obtain ⟨q, hq⟩ := hloc x hx
        filter_upwards [nhdsWithin_le_nhds hq] with y hy q'
        exact ⟨fun h => heq hq.self_of_nhds h ▸ hy, fun h => heq hy h ▸ hq.self_of_nhds⟩)
      (fun _ _ _ _ _ _ h h' q => (h q).trans (h' q)) (fun _ _ _ _ h q => (h q).symm) hx hy
  have hx₀ : (A.len d / 2, -Complex.I) ∈ S :=
    ⟨⟨half_pos (A.len_pos d), half_lt_self (A.len_pos d)⟩, by
      show (-Complex.I).im < 0
      simp⟩
  obtain ⟨q, hq⟩ := hloc _ hx₀
  refine ⟨q, fun θ hθ w hw => ?_⟩
  have hw' : (θ, w / v θ) ∈ S := ⟨hθ, by
    show (w / v θ).im < 0
    have h1 : cross (v θ) (v θ * (w / v θ)) < 0 := by
      rw [mul_div_cancel₀ _ (hv0 θ)]
      exact hw
    rw [cross_mul_self_left] at h1
    exact neg_of_mul_neg_right h1 (Complex.normSq_nonneg _)⟩
  have h := (hall _ hx₀ _ hw' q).1 hq.self_of_nhds
  simp only [Good, mul_div_cancel₀ _ (hv0 θ)] at h
  exact h

variable {A}

/-- **The next arc of the face has the same right side.** -/
theorem IsRightOf.next {q : ℂ} {d : P.Dart}
    (hd : A.IsRightOf (connectedComponentIn A.supportᶜ q) d) :
    A.IsRightOf (connectedComponentIn A.supportᶜ q) (P.rot (P.edge d)) := by
  set f := P.edge d with hf
  set g := P.rot f with hg
  obtain ⟨q', hq'⟩ := A.exists_isRightOf g
  obtain ⟨Z, hZ, hZs, η, hη, hcor⟩ := A.exists_corner_region f
  have hΔ := A.cross_dir_pos f
  have hf1 : ∀ᶠ τ : ℝ in 𝓝 0,
      0 < cross (o.sgn f * A.velocity (A.comp f) (A.par f + o.sgn f * τ)) (A.dir g) := by
    refine (Continuous.continuousAt ?_).eventually (lt_mem_nhds ?_)
    · have := A.continuous_velocity (A.comp f)
      simp only [cross]
      fun_prop
    · rw [mul_zero, add_zero]
      exact hΔ
  have hg1 : ∀ᶠ τ : ℝ in 𝓝 0,
      cross (o.sgn g * A.velocity (A.comp g) (A.par g + o.sgn g * τ)) (A.dir f) < 0 := by
    refine (Continuous.continuousAt ?_).eventually (gt_mem_nhds ?_)
    · have := A.continuous_velocity (A.comp g)
      simp only [cross]
      fun_prop
    · rw [mul_zero, add_zero]
      show cross (A.dir g) (A.dir f) < 0
      rw [cross_swap]
      exact neg_lt_zero.2 hΔ
  obtain ⟨τ, ⟨⟨hτ1, hτ2⟩, hτ0, hτ⟩⟩ :=
    (((hf1.and hg1).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      (Ioo_mem_nhdsGT (lt_min hη (lt_min (A.len_pos d) (A.len_pos g))))).exists
  simp only [lt_min_iff] at hτ
  obtain ⟨hτη, hτd, hτg⟩ := hτ
  -- the branch of `f` is the end of the arc of `d`
  have hsame := A.sameParam_arc d (A.len d - τ)
  rw [sub_sub_cancel] at hsame
  have hright := hd (A.len d - τ) ⟨by linarith, by linarith⟩ (A.dir g) (by
    rw [A.velocity_eq_of_sameParam hsame, show o.sgn d = -o.sgn f by rw [hf, o.sgn_edge, neg_neg],
      Complex.ofReal_neg, neg_mul, cross_neg_left]
    exact neg_lt_zero.2 hτ1)
  rw [A.curve_eq_of_sameParam hsame] at hright
  obtain ⟨ε, hε, hε0, hετ⟩ := (hright.and (Ioo_mem_nhdsGT hτ0)).exists
  have hZC := A.subset_component_of_mem hZ hZs (hcor τ ε hε0 hετ hτη).1 hε
  obtain ⟨ε', hε', hε0', hετ'⟩ :=
    ((hq' τ ⟨hτ0, hτg⟩ (A.dir f) hτ2).and (Ioo_mem_nhdsGT hτ0)).exists
  rw [connectedComponentIn_eq (hZC (hcor τ ε' hε0' hετ' hτη).2), ← connectedComponentIn_eq hε']
  exact hq'

variable (A)

/-- **The right sides of the arcs of a face lie in one connected set off the curves.** -/
theorem exists_isRightOf_of_sameCycle {d d' : P.Dart}
    (h : (P.rotPerm * P.edgePerm).SameCycle d d') :
    ∃ C : Set ℂ, IsPreconnected C ∧ C ⊆ A.supportᶜ ∧ A.IsRightOf C d ∧ A.IsRightOf C d' := by
  obtain ⟨q, hq⟩ := A.exists_isRightOf d
  obtain ⟨i, hi⟩ := h.exists_pow_eq'
  refine ⟨_, isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _, hq, ?_⟩
  rw [← hi.2]
  clear hi
  induction i with
  | zero => exact hq
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.next

end ComplexDrawing

end RawPD

end Diagram
