import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Prelude
import Mathlib.Algebra.Category.Ring.FilteredColimits

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A] {P : HuberPair A}

open Spa

/-- The germ of a restricted section is the germ of the section. -/
theorem germ_restrict {V W : Opens (TopCat.of (Spa P))} (i : V ≤ W) (x : Spa P) (hx : x ∈ V)
    (f : structureSections P W) :
    germ V x hx (structureSections.restrict P (show (V : Set (Spa P)) ⊆ W from i) f) =
      germ W x (i hx) f :=
  TopCat.Presheaf.germ_res_apply (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat)
    (homOfLE i) x hx f

/-- `germ` sends sums to sums. -/
theorem germ_add (W : Opens (TopCat.of (Spa P))) (x : Spa P) (hx : x ∈ W)
    (f g : structureSections P W) : germ W x hx (f + g) = germ W x hx f + germ W x hx g :=
  map_add (TopCat.Presheaf.germ (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat)
    W x hx).hom f g

/-- `germ` sends products to products. -/
theorem germ_mul (W : Opens (TopCat.of (Spa P))) (x : Spa P) (hx : x ∈ W)
    (f g : structureSections P W) : germ W x hx (f * g) = germ W x hx f * germ W x hx g :=
  map_mul (TopCat.Presheaf.germ (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat)
    W x hx).hom f g

/-- `germ` sends `1` to `1`. -/
theorem germ_one (W : Opens (TopCat.of (Spa P))) (x : Spa P) (hx : x ∈ W) :
    germ W x hx 1 = 1 :=
  map_one (TopCat.Presheaf.germ (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat)
    W x hx).hom

/-- `germ` sends `0` to `0`. -/
theorem germ_zero (W : Opens (TopCat.of (Spa P))) (x : Spa P) (hx : x ∈ W) :
    germ W x hx 0 = 0 :=
  map_zero (TopCat.Presheaf.germ (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat)
    W x hx).hom

/-- COMMON REPRESENTATIVES: three germs at `x` are germs of sections on one open `W`, with a
rational chart `x ∈ U(p) ⊆ W` (H6). A `Prop`. -/
theorem exists_common (hB : H_basis P) (x : Spa P) (a b c : Stalk x) :
    ∃ (W : Opens (TopCat.of (Spa P))) (hx : x ∈ W) (f g h : structureSections P W)
      (p : RationalPresentation A) (_ : rationalOpen P p.T p.s ⊆ W),
      x ∈ rationalOpen P p.T p.s ∧ germ W x hx f = a ∧ germ W x hx g = b ∧ germ W x hx h = c := by
  obtain ⟨U₁, h₁, f₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) a
  obtain ⟨U₂, h₂, f₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) b
  obtain ⟨U₃, h₃, f₃, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) c
  have hx : x ∈ U₁ ⊓ U₂ ⊓ U₃ := ⟨⟨h₁, h₂⟩, h₃⟩
  have i₁ : U₁ ⊓ U₂ ⊓ U₃ ≤ U₁ := inf_le_left.trans inf_le_left
  have i₂ : U₁ ⊓ U₂ ⊓ U₃ ≤ U₂ := inf_le_left.trans inf_le_right
  have i₃ : U₁ ⊓ U₂ ⊓ U₃ ≤ U₃ := inf_le_right
  obtain ⟨p, hxp, hpW⟩ := hB _ (U₁ ⊓ U₂ ⊓ U₃).isOpen x hx
  exact ⟨U₁ ⊓ U₂ ⊓ U₃, hx, structureSections.restrict P i₁ f₁,
    structureSections.restrict P i₂ f₂, structureSections.restrict P i₃ f₃, p, hpW, hxp,
    germ_restrict i₁ x hx f₁, germ_restrict i₂ x hx f₂, germ_restrict i₃ x hx f₃⟩

/-- `f ↦ ψ̂_p(f_p)`: the component of `f` at the chart `p`, read in `K_x`; a ring map. -/
def ev (x : Spa P) {W : Opens (TopCat.of (Spa P))} (p : RationalPresentation A)
    (hpW : rationalOpen P p.T p.s ⊆ W) (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs)) :
    structureSections P W →+* K x :=
  (psiHat x p hs hψ).comp ((Pi.evalRingHom (fun q : {q : RationalPresentation A //
    rationalOpen P q.T q.s ⊆ W} => q.1.CompletedRing) ⟨p, hpW⟩).comp
      (structureSections P W).subtype)

/-- `|f(x)|` at the chart `p ∋ x`, the proofs of H8 and H9 filled in. -/
def vAt (hs : ∀ (x : Spa P) p, H_isUnit_s x p) (hψ : ∀ (x : Spa P) p, H_psi_continuous x p)
    {x : Spa P} {W : Opens (TopCat.of (Spa P))} (p : RationalPresentation A)
    (hpW : rationalOpen P p.T p.s ⊆ W) (hxp : x ∈ rationalOpen P p.T p.s)
    (f : structureSections P W) :=
  vK x (ev x p hpW (hs x p hxp) (hψ x p hxp (hs x p hxp)) f)

/-- `stalkRel` on common representatives, read at a chart (`stalkRel_iff`). -/
theorem rel_iff (hs : ∀ (x : Spa P) p, H_isUnit_s x p)
    (hψ : ∀ (x : Spa P) p, H_psi_continuous x p) (hiff : ∀ x : Spa P, H_stalkRel_iff x)
    {x : Spa P} {W : Opens (TopCat.of (Spa P))} (hx : x ∈ W) (f g : structureSections P W)
    (p : RationalPresentation A) (hpW : rationalOpen P p.T p.s ⊆ W)
    (hxp : x ∈ rationalOpen P p.T p.s) :
    stalkRel x (germ W x hx f) (germ W x hx g) ↔ vAt hs hψ p hpW hxp f ≤ vAt hs hψ p hpW hxp g :=
  hiff x W hx f g p hpW hxp (hs x p hxp) (hψ x p hxp (hs x p hxp))

section Fields

variable (hB : H_basis P) (hs : ∀ (x : Spa P) p, H_isUnit_s x p)
  (hψ : ∀ (x : Spa P) p, H_psi_continuous x p) (hiff : ∀ x : Spa P, H_stalkRel_iff x)
  (x : Spa P)

include hB hs hψ hiff

/-- Totality. -/
theorem stalkRel_total (a b : Stalk x) : stalkRel x a b ∨ stalkRel x b a := by
  obtain ⟨W, hx, f, g, -, p, hpW, hxp, rfl, rfl, -⟩ := exists_common hB x a b a
  rcases le_total (vAt hs hψ p hpW hxp f) (vAt hs hψ p hpW hxp g) with h | h
  · exact Or.inl ((rel_iff hs hψ hiff hx f g p hpW hxp).2 h)
  · exact Or.inr ((rel_iff hs hψ hiff hx g f p hpW hxp).2 h)

/-- Reflexivity. -/
theorem stalkRel_refl (a : Stalk x) : stalkRel x a a :=
  (stalkRel_total hB hs hψ hiff x a a).elim id id

/-- Transitivity. -/
theorem stalkRel_trans {a b c : Stalk x} (h₁ : stalkRel x a b) (h₂ : stalkRel x b c) :
    stalkRel x a c := by
  obtain ⟨W, hx, f, g, h, p, hpW, hxp, rfl, rfl, rfl⟩ := exists_common hB x a b c
  exact (rel_iff hs hψ hiff hx f h p hpW hxp).2
    (((rel_iff hs hψ hiff hx f g p hpW hxp).1 h₁).trans
      ((rel_iff hs hψ hiff hx g h p hpW hxp).1 h₂))

/-- The ultrametric inequality. -/
theorem stalkRel_add {a b c : Stalk x} (h₁ : stalkRel x a c) (h₂ : stalkRel x b c) :
    stalkRel x (a + b) c := by
  obtain ⟨W, hx, f, g, h, p, hpW, hxp, rfl, rfl, rfl⟩ := exists_common hB x a b c
  rw [← germ_add]
  refine (rel_iff hs hψ hiff hx (f + g) h p hpW hxp).2 ?_
  change vK x (ev x p hpW _ _ (f + g)) ≤ _
  rw [map_add]
  exact Valuation.map_add_le _ ((rel_iff hs hψ hiff hx f h p hpW hxp).1 h₁)
    ((rel_iff hs hψ hiff hx g h p hpW hxp).1 h₂)

/-- Multiplicativity. -/
theorem stalkRel_mul_left {a b : Stalk x} (h₁ : stalkRel x a b) (c : Stalk x) :
    stalkRel x (a * c) (b * c) := by
  obtain ⟨W, hx, f, g, h, p, hpW, hxp, rfl, rfl, rfl⟩ := exists_common hB x a b c
  rw [← germ_mul, ← germ_mul]
  refine (rel_iff hs hψ hiff hx (f * h) (g * h) p hpW hxp).2 ?_
  change vK x (ev x p hpW _ _ (f * h)) ≤ vK x (ev x p hpW _ _ (g * h))
  rw [map_mul, map_mul, map_mul, map_mul]
  exact mul_le_mul_left ((rel_iff hs hψ hiff hx f g p hpW hxp).1 h₁) _

/-- Cancellation by `c` with `|c(x)| ≠ 0`. -/
theorem stalkRel_mul_cancel {a b c : Stalk x} (h₀ : ¬ stalkRel x c 0)
    (h₁ : stalkRel x (a * c) (b * c)) : stalkRel x a b := by
  obtain ⟨W, hx, f, g, h, p, hpW, hxp, rfl, rfl, rfl⟩ := exists_common hB x a b c
  rw [← germ_zero W x hx] at h₀
  rw [← germ_mul, ← germ_mul] at h₁
  have hc := mt (rel_iff hs hψ hiff hx h 0 p hpW hxp).2 h₀
  have hm := (rel_iff hs hψ hiff hx (f * h) (g * h) p hpW hxp).1 h₁
  change ¬ vK x (ev x p hpW _ _ h) ≤ vK x (ev x p hpW _ _ 0) at hc
  change vK x (ev x p hpW _ _ (f * h)) ≤ vK x (ev x p hpW _ _ (g * h)) at hm
  rw [map_zero, map_zero] at hc
  rw [map_mul, map_mul, map_mul, map_mul] at hm
  exact (rel_iff hs hψ hiff hx f g p hpW hxp).2 (le_of_mul_le_mul_right hm (lt_of_not_ge hc))

/-- `|1| > |0|`. -/
theorem stalkRel_not_one_zero : ¬ stalkRel x 1 0 := by
  obtain ⟨W, hx, -, -, -, p, hpW, hxp, -, -, -⟩ := exists_common hB x 0 0 0
  rw [← germ_one W x hx, ← germ_zero W x hx, rel_iff hs hψ hiff hx 1 0 p hpW hxp]
  change ¬ vK x (ev x p hpW _ _ 1) ≤ vK x (ev x p hpW _ _ 0)
  rw [map_one, map_zero, map_one, map_zero]
  exact not_le.2 zero_lt_one

/-- Commutativity of the comparison of products. -/
theorem stalkRel_mul_comm {a b : Stalk x} : stalkRel x (a * b) (b * a) := by
  rw [mul_comm a b]
  exact stalkRel_refl hB hs hψ hiff x (b * a)

end Fields

/-- (L4a) H12_step holds: the seven fields, on common representatives. -/
theorem H12_step_holds (P : HuberPair A) : H12_step P := fun hB hs hψ hiff x =>
  { total := stalkRel_total hB hs hψ hiff x
    trans := stalkRel_trans hB hs hψ hiff x
    add := stalkRel_add hB hs hψ hiff x
    mul_left := stalkRel_mul_left hB hs hψ hiff x
    mul_cancel := stalkRel_mul_cancel hB hs hψ hiff x
    not_one_zero := stalkRel_not_one_zero hB hs hψ hiff x
    mul_comm := stalkRel_mul_comm hB hs hψ hiff x }

/-- `f ↦ ψ̂_p(f_p)` is continuous on `𝒪_X(W)` (projection, then the completed extension). -/
theorem ev_continuous (x : Spa P) {W : Opens (TopCat.of (Spa P))} (p : RationalPresentation A)
    (hpW : rationalOpen P p.T p.s ⊆ W) (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs)) :
    Continuous (fun f : (Spa.structurePresheaf P).obj (op W) => ev x p hpW hs hψ f) :=
  UniformSpace.Completion.continuous_extension.comp
    ((continuous_apply (⟨p, hpW⟩ : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W})).comp
      (continuous_subtype_val (p := (· ∈ structureSections P W))))

/-- The ball `{y | |y| < |c|}` of `K_x` is open. -/
theorem isOpen_vK_lt (x : Spa P) (c : K x) : IsOpen {y : K x | vK x y < vK x c} := by
  have ho := Valued.isOpen_ball (R := K x) (Valued.v.restrict c)
  have he : {y : K x | Valued.v.restrict y < Valued.v.restrict c} = {y | vK x y < vK x c} :=
    Set.ext fun _ => Valuation.restrict_lt_iff _
  exact he ▸ ho

/-- (L4b) H13_step holds: `{a | ¬ |b(x)| ≤ |a(x)|}` is the preimage of an open ball of `K_x`
under `a ↦ ψ̂_p(a_p)` at a chart `x ∈ U(p) ⊆ U` (H6). -/
theorem H13_step_holds (P : HuberPair A) : H13_step P := by
  intro hB hs hψ hiff h x U hx b
  obtain ⟨p, hxp, hpU⟩ := hB U U.isOpen x hx
  have hS : {a : (Spa.structurePresheaf P).obj (op U) |
      ¬ (stalkValuation x (h x)).vle (germ U x hx b) (germ U x hx a)} =
      (fun a : (Spa.structurePresheaf P).obj (op U) =>
        ev x p hpU (hs x p hxp) (hψ x p hxp (hs x p hxp)) a) ⁻¹'
        {y : K x | vK x y < vAt hs hψ p hpU hxp b} :=
    Set.ext fun a => ((rel_iff hs hψ hiff hx b a p hpU hxp).not).trans not_le
  rw [hS]
  exact (isOpen_vK_lt x _).preimage (ev_continuous x p hpU _ _)

end StalkValuation
