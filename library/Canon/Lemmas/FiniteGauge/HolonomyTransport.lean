/-
A path transport with a given holonomy, on any space.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.TransportCochain

/-!
# Every homomorphism of the fundamental group is a holonomy

On any space, a homomorphism `γ` from the fundamental group at a point `x` to a group `G` is the
holonomy at `x` of a path transport: it sends the class of every loop at `x` to the inverse of
the transport of the loop.  The path component of `x` carries the path transport of the
homomorphism and the other path components the trivial one.

## Main results

* `PathTransport.ofMonoidHomOfPoint`: the path transport of an anti-homomorphism of the
  fundamental group at a point.
* `FiniteGauge.exists_pathTransport_holonomy`: every homomorphism is a holonomy.
-/

noncomputable section

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

namespace PathTransport

open Classical in
/-- The path transport of an anti-homomorphism `β` from the fundamental group at `x₀`, on any
space.  A path from `x` to `y` in the path component of `x₀` is closed up to a loop at `x₀` by
chosen paths from `x₀` to `x` and to `y`; a path outside the path component of `x₀` has the
transport `1`. -/
def ofMonoidHomOfPoint {x₀ : X} (β : FundamentalGroup X x₀ →* Gᵐᵒᵖ) :
    PathTransport X G where
  toFun {x y} γ :=
    if h : Joined x₀ x then
      loopValue β ((Path.Homotopic.Quotient.mk h.somePath).trans
        ((Path.Homotopic.Quotient.mk γ).trans
          (Path.Homotopic.Quotient.mk (h.trans ⟨γ⟩).somePath).symm))
    else 1
  map_trans {x y z} γ γ' := by
    by_cases h : Joined x₀ x
    · have hy : Joined x₀ y := h.trans ⟨γ⟩
      rw [dif_pos h, dif_pos h, dif_pos hy, ← loopValue_trans,
        Path.Homotopic.Quotient.mk_trans]
      congr 1
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc
        (Path.Homotopic.Quotient.mk hy.somePath).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    · have hy : ¬Joined x₀ y := fun hy => h (hy.trans ⟨γ.symm⟩)
      rw [dif_neg h, dif_neg h, dif_neg hy, one_mul]
  map_homotopic {x y γ γ'} hγ := by
    by_cases h : Joined x₀ x
    · rw [dif_pos h, dif_pos h, Path.Homotopic.Quotient.eq.mpr hγ]
    · rw [dif_neg h, dif_neg h]

/-- The transport of a loop at the base point under the path transport of an
anti-homomorphism: the loop is conjugated by the chosen loop at the base point. -/
theorem ofMonoidHomOfPoint_toFun_loop {x₀ : X} (β : FundamentalGroup X x₀ →* Gᵐᵒᵖ)
    (p : Path x₀ x₀) :
    (ofMonoidHomOfPoint β).toFun p =
      loopValue β ((Path.Homotopic.Quotient.mk (Joined.refl x₀).somePath).trans
        ((Path.Homotopic.Quotient.mk p).trans
          (Path.Homotopic.Quotient.mk (Joined.refl x₀).somePath).symm)) :=
  dif_pos (Joined.refl x₀)

end PathTransport

namespace FiniteGauge

open PathTransport

/-- **Every homomorphism is a holonomy**, on any space: for a homomorphism `γ` from the
fundamental group at `x` to `G` there is a path transport whose holonomy at `x` is `γ`, so that
`γ` sends the class of every loop at `x` to the inverse of the transport of the loop. -/
theorem exists_pathTransport_holonomy (x : X) (γ : FundamentalGroup X x →* G) :
    ∃ τ : PathTransport X G, ∀ p : Path x x,
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (τ.toFun p)⁻¹ := by
  let β : FundamentalGroup X x →* Gᵐᵒᵖ := (MulEquiv.inv' G).toMonoidHom.comp γ
  let s : Path.Homotopic.Quotient x x :=
    Path.Homotopic.Quotient.mk (Joined.refl x).somePath
  let c : G := loopValue β s
  refine ⟨(ofMonoidHomOfPoint β).gauge fun _ => c, fun p => ?_⟩
  rw [gauge_toFun, ofMonoidHomOfPoint_toFun_loop]
  change _ =
    (c⁻¹ * loopValue β (s.trans ((Path.Homotopic.Quotient.mk p).trans s.symm)) * c)⁻¹
  rw [loopValue_trans, loopValue_trans, loopValue_symm]
  have hp : loopValue β (Path.Homotopic.Quotient.mk p) =
      (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))⁻¹ := rfl
  have hc : loopValue β s = c := rfl
  rw [hp, hc]
  group

end FiniteGauge
