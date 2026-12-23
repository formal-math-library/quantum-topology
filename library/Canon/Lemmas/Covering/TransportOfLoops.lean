/-
Families of path transports with prescribed values on the loops at base points.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Path transports with prescribed loops

With one base point in each path component, a path transport is determined by its values on the
loops at the base points and by a choice of paths from the base points.  So a family of
homomorphisms on the fundamental groups, whose value at one parameter is given by the transport
`τ₀`, extends to a family of transports through `τ₀`.

## Main results

* `PathTransport.exists_family_of_loops`: the family of transports.
-/

open MulOpposite

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] {C : Type*} {x : C → X}

/-- A family `ρ` of homomorphisms on the fundamental groups at base points that meet every path
component once, equal at `v₀` to the values of `τ₀` on loops, is given by a family of transports
through `τ₀`.  The value of these on a path is a translate of a value of `ρ`, by elements that do
not depend on the parameter. -/
theorem exists_family_of_loops (τ₀ : PathTransport X G) (hx : ∀ y, ∃! c, Joined (x c) y)
    {V : Type*} (ρ : V → ∀ c, (FundamentalGroup X (x c))ᵐᵒᵖ →* G) (v₀ : V)
    (hρ : ∀ c (p : Path (x c) (x c)),
      ρ v₀ c (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) = τ₀.toFun p) :
    ∃ τ : V → PathTransport X G, τ v₀ = τ₀ ∧
      (∀ v c (p : Path (x c) (x c)),
        (τ v).toFun p = ρ v c (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))) ∧
      ∀ a b (p : Path a b), ∃ c g l r, ∀ v, (τ v).toFun p = l * ρ v c g * r := by
  classical
  have hR : ∀ y c, Joined (x c) y → ∃ r : Path (x c) y, y = x c → ∀ t, r t = y := fun y c h => by
    by_cases e : y = x c
    · subst e
      exact ⟨Path.refl _, fun _ _ => rfl⟩
    · exact ⟨h.somePath, fun e' => absurd e' e⟩
  choose R hR' using hR
  choose cp hcp huniq using hx
  let F : ∀ (_ : V) (c : C) {a b : X}, Path a b → Joined (x c) a → Joined (x c) b → G :=
    fun v c a b p ha hb => (τ₀.toFun (R a c ha))⁻¹ *
      ρ v c (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((R a c ha).trans p).trans (R b c hb).symm)))) * τ₀.toFun (R b c hb)
  have hF : ∀ v c {a b} (p : Path a b) (ha : Joined (x c) a) (hb : Joined (x c) b),
      F v (cp a) p (hcp a) ((hcp a).trans ⟨p⟩) = F v c p ha hb := by
    intro v c a b p ha hb
    obtain rfl := huniq a c ha
    rfl
  let τ : V → PathTransport X G := fun v =>
    { toFun := fun {a b} p => F v (cp a) p (hcp a) ((hcp a).trans ⟨p⟩)
      map_trans := fun {a b d} p q => by
        rw [hF v (cp a) q ((hcp a).trans ⟨p⟩) ((hcp a).trans ⟨p.trans q⟩)]
        simp only [F]
        set ra := R a (cp a) (hcp a)
        set rb := R b (cp a) ((hcp a).trans ⟨p⟩)
        set rd := R d (cp a) ((hcp a).trans ⟨p.trans q⟩)
        have e : FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((ra.trans (p.trans q)).trans rd.symm)) =
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((rb.trans q).trans rd.symm)) *
              FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk ((ra.trans p).trans rb.symm)) := by
          rw [FundamentalGroup.mul_def]
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.trans_assoc]
          rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _)
            (Path.Homotopic.Quotient.mk rb), Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans]
        rw [e, op_mul, map_mul]
        group
      map_homotopic := fun {a b p p'} h => by
        simp only [F]
        rw [Path.Homotopic.Quotient.eq.2
          (((Path.Homotopic.refl (R a (cp a) (hcp a))).hcomp h).hcomp
            (Path.Homotopic.refl (R b (cp a) ((hcp a).trans ⟨p⟩)).symm))] }
  refine ⟨τ, ext' fun {a b} p => ?_, fun v c p => ?_, fun a b p => ⟨cp a, _, _, _, fun v => rfl⟩⟩
  · show F v₀ _ p _ _ = _
    simp only [F]
    rw [hρ, τ₀.map_trans, τ₀.map_trans, toFun_symm]
    group
  · show F v _ p _ _ = _
    rw [hF v c p (Joined.refl _) (Joined.refl _)]
    have e : R (x c) c (Joined.refl _) = Path.refl (x c) :=
      Path.ext (funext fun t => hR' _ _ _ rfl t)
    simp only [F, e, τ₀.map_refl, inv_one, one_mul, mul_one, Path.refl_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

end PathTransport
