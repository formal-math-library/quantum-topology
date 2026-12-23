/-
Path transports with conjugate holonomies.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.GaugeGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Path transports with conjugate holonomies

The transports of the loops at a point form a homomorphism from the opposite of the fundamental
group.  Two path transports whose holonomies are conjugate at one point of every path component
differ by a gauge transformation, and the values at a point of the gauge transformations fixing a
path transport form the centraliser of its holonomy there.

## Main definitions and results

* `PathTransport.loopHom`: the holonomy of a path transport at a point.
* `PathTransport.exists_gauge_eq_of_conj`: conjugate holonomies give a gauge transformation.
* `PathTransport.exists_gauge_self_apply_eq`: a centralising element extends to a gauge
  transformation that fixes the transport.
-/

open MulOpposite

universe u v

noncomputable section

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The holonomy of a path transport at `x`: the transport of the loops, a homomorphism from the
opposite of the fundamental group, whose product runs the right factor first. -/
def loopHom (τ : PathTransport X G) (x : X) : (FundamentalGroup X x)ᵐᵒᵖ →* G where
  toFun γ := Quotient.lift (fun p : Path x x => τ.toFun p) (fun _ _ h => τ.map_homotopic h)
    (FundamentalGroup.toPath γ.unop)
  map_one' := τ.map_refl x
  map_mul' a b := by
    obtain ⟨α, hα⟩ := Path.Homotopic.Quotient.mk_surjective a.unop
    obtain ⟨β, hβ⟩ := Path.Homotopic.Quotient.mk_surjective b.unop
    rw [unop_mul, ← hα, ← hβ]
    exact τ.map_trans α β

/-- The holonomy on the class of a loop is the transport of the loop. -/
@[simp]
theorem loopHom_apply (τ : PathTransport X G) {x : X} (p : Path x x) :
    τ.loopHom x (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) = τ.toFun p :=
  rfl

/-- The transports of loops are the values of the holonomy. -/
theorem mem_range_loopHom {τ : PathTransport X G} {x : X} {g : G} :
    g ∈ Set.range (τ.loopHom x) ↔ ∃ p : Path x x, τ.toFun p = g := by
  refine ⟨fun ⟨γ, hγ⟩ => ?_, fun ⟨p, hp⟩ => ⟨_, (τ.loopHom_apply p).trans hp⟩⟩
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective γ.unop
  exact ⟨p, by rw [← hγ, ← op_unop γ, ← hp]; rfl⟩

/-- Path transports whose holonomies are conjugate at a point of each path component differ by a
gauge transformation. -/
theorem exists_gauge_eq_of_conj (τ τ' : PathTransport X G)
    (h : ∀ x, ∃ b, Joined b x ∧ ∃ k, ∀ p : Path b b, k⁻¹ * τ.toFun p * k = τ'.toFun p) :
    ∃ φ : X → G, τ.gauge φ = τ' := by
  classical
  choose β hβ κ hκ using fun c : ZerothHomotopy X => h c.out
  let c : X → ZerothHomotopy X := fun x => Quotient.mk (pathSetoid X) x
  have hj : ∀ x, Joined (β (c x)) x := fun x =>
    (hβ (c x)).trans (Quotient.mk_out (s := pathSetoid X) x)
  let r : ∀ x, Path (β (c x)) x := fun x => (hj x).somePath
  refine ⟨fun x => (τ.toFun (r x))⁻¹ * κ (c x) * τ'.toFun (r x), ext' fun {x y} γ => ?_⟩
  have hc : c y = c x := Quotient.sound (s := pathSetoid X) ⟨γ.symm⟩
  have key : ∀ (d : ZerothHomotopy X) (P : Path (β d) x) (Q : Path (β d) y),
      ((τ.toFun P)⁻¹ * κ d * τ'.toFun P)⁻¹ * τ.toFun γ *
        ((τ.toFun Q)⁻¹ * κ d * τ'.toFun Q) = τ'.toFun γ := fun d P Q => by
    have e := hκ d ((P.trans γ).trans Q.symm)
    simp only [map_trans, toFun_symm] at e
    calc _ = (τ'.toFun P)⁻¹ *
          ((κ d)⁻¹ * (τ.toFun P * τ.toFun γ * (τ.toFun Q)⁻¹) * κ d) * τ'.toFun Q := by group
      _ = _ := by rw [e]; group
  rw [gauge_toFun]
  have : ∀ d, d = c x → ∀ Q : Path (β d) y,
      ((τ.toFun (r x))⁻¹ * κ (c x) * τ'.toFun (r x))⁻¹ * τ.toFun γ *
        ((τ.toFun Q)⁻¹ * κ d * τ'.toFun Q) = τ'.toFun γ := by
    rintro d rfl Q
    exact key _ (r x) Q
  exact this (c y) hc (r y)

/-- An element that centralises the holonomy at `x` is the value at `x` of a gauge
transformation that fixes the path transport. -/
theorem exists_gauge_self_apply_eq (τ : PathTransport X G) {x : X} {k : G}
    (hk : k ∈ Subgroup.centralizer (Set.range (τ.loopHom x))) :
    ∃ φ : X → G, τ.gauge φ = τ ∧ φ x = k := by
  classical
  refine ⟨fun y => if h : Joined x y then (τ.toFun h.somePath)⁻¹ * k * τ.toFun h.somePath else 1,
    ext' fun {a b} γ => ?_, ?_⟩
  · rw [gauge_toFun]
    by_cases ha : Joined x a
    · have hb : Joined x b := ha.trans ⟨γ⟩
      rw [dif_pos ha, dif_pos hb]
      have e := Subgroup.mem_centralizer_iff.1 hk _
        (mem_range_loopHom.2 ⟨(ha.somePath.trans γ).trans hb.somePath.symm, rfl⟩)
      simp only [map_trans, toFun_symm] at e
      calc _ = (τ.toFun ha.somePath)⁻¹ * (k⁻¹ *
            (τ.toFun ha.somePath * τ.toFun γ * (τ.toFun hb.somePath)⁻¹ * k)) *
              τ.toFun hb.somePath := by group
        _ = _ := by rw [e]; group
    · have hb : ¬Joined x b := fun hb => ha (hb.trans ⟨γ.symm⟩)
      rw [dif_neg ha, dif_neg hb]
      group
  · beta_reduce
    rw [dif_pos (Joined.refl x)]
    have e := Subgroup.mem_centralizer_iff.1 hk _
      (mem_range_loopHom.2 ⟨(Joined.refl x).somePath, rfl⟩)
    rw [mul_assoc, ← e, ← mul_assoc, inv_mul_cancel, one_mul]

/-- A central gauge transformation that fixes a path transport is constant along paths. -/
theorem apply_eq_of_gauge_eq {τ : PathTransport X G} {φ : X → G} (hφ : τ.gauge φ = τ) {a b : X}
    (hc : φ a ∈ Subgroup.center G) (γ : Path a b) : φ a = φ b := by
  have e : (φ a)⁻¹ * τ.toFun γ * φ b = τ.toFun γ := congrArg (fun σ => σ.toFun γ) hφ
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, ← Subgroup.mem_center_iff.1 hc, mul_left_cancel_iff] at e
  exact e.symm

end PathTransport
