import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Topology Filter Set
open OnePoint

universe u

namespace stdSimplex

/-- The positive root `u = (s + √(s² + 4))/2` of `u² - s u - 1`, i.e. `u - 1/u = s`.
See more: Schwede, Symmetric spectra, Introduction, eq. (0.1).
Catalogue: ht-con-preferred-homeomorphism-between-the-simplicial-and-topologic. -/
private noncomputable def quadRoot (s : ℝ) : {u : ℝ // 0 < u ∧ u * u - 1 = s * u} :=
  ⟨(s + √(s ^ 2 + 4)) / 2,
    by nlinarith [Real.sqrt_nonneg (s ^ 2 + 4), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s ^ 2 + 4)],
    by linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s ^ 2 + 4)⟩

/-- The open 1-simplex `{(x, y) : x, y > 0, x + y = 1}`, with `x = p 0` and `y = p 1` the
barycentric coordinates of `p : stdSimplex ℝ (Fin 2)`, is homeomorphic to `ℝ` by
`(x, y) ↦ x/y - y/x`, with inverse `s ↦ (u/(1 + u), 1/(1 + u))`, `u = quadRoot s`.
See more: Schwede, Symmetric spectra, Introduction, eq. (0.1).
Catalogue: ht-con-preferred-homeomorphism-between-the-simplicial-and-topologic. -/
noncomputable def openHomeomorphReal :
    {p : stdSimplex ℝ (Fin 2) // 0 < p.1 0 ∧ 0 < p.1 1} ≃ₜ ℝ where
  toFun q := q.1.1 0 / q.1.1 1 - q.1.1 1 / q.1.1 0
  invFun s := ⟨⟨![(quadRoot s).1 / (1 + (quadRoot s).1), 1 / (1 + (quadRoot s).1)],
      Fin.forall_fin_two.2 ⟨(div_pos (quadRoot s).2.1 (by linarith [(quadRoot s).2.1])).le,
        (div_pos one_pos (by linarith [(quadRoot s).2.1])).le⟩, by
      rw [Fin.sum_univ_two]
      show (quadRoot s).1 / (1 + (quadRoot s).1) + 1 / (1 + (quadRoot s).1) = 1
      rw [← add_div, div_eq_one_iff_eq (by linarith [(quadRoot s).2.1]), add_comm]⟩,
    div_pos (quadRoot s).2.1 (by linarith [(quadRoot s).2.1]),
    div_pos one_pos (by linarith [(quadRoot s).2.1])⟩
  left_inv q := by
    obtain ⟨⟨v, hv0, hv1⟩, hx, hy⟩ := q
    have hx' : 0 < v 0 := hx
    have hy' : 0 < v 1 := hy
    have hxy : v 0 + v 1 = 1 := by simpa only [Fin.sum_univ_two] using hv1
    have hab : v 0 / v 1 * (v 1 / v 0) = 1 := by
      rw [div_mul_div_comm, mul_comm (v 0), div_self (mul_pos hy' hx').ne']
    have hr : (quadRoot (v 0 / v 1 - v 1 / v 0)).1 = v 0 / v 1 := by
      show (_ + √((v 0 / v 1 - v 1 / v 0) ^ 2 + 4)) / 2 = _
      rw [show (v 0 / v 1 - v 1 / v 0) ^ 2 + 4 = (v 0 / v 1 + v 1 / v 0) ^ 2 by
        linear_combination (-4 : ℝ) * hab,
        Real.sqrt_sq (add_pos (div_pos hx' hy') (div_pos hy' hx')).le]
      ring
    have h1a : 1 + v 0 / v 1 = 1 / v 1 := by
      rw [eq_div_iff hy'.ne', add_mul, div_mul_cancel₀ _ hy'.ne']; linarith
    refine Subtype.ext (Subtype.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    · show (quadRoot _).1 / (1 + (quadRoot _).1) = v 0
      rw [hr, h1a, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hy'.ne']
    · show 1 / (1 + (quadRoot _).1) = v 1
      rw [hr, h1a, one_div_one_div]
  right_inv s := by
    have hu := (quadRoot s).2
    show (quadRoot s).1 / (1 + (quadRoot s).1) / (1 / (1 + (quadRoot s).1)) -
      1 / (1 + (quadRoot s).1) / ((quadRoot s).1 / (1 + (quadRoot s).1)) = s
    rw [div_div_div_cancel_right₀ (by linarith [hu.1]), div_div_div_cancel_right₀
      (by linarith [hu.1]), div_one, show 1 / (quadRoot s).1 = (quadRoot s).1 - s by
      rw [div_eq_iff hu.1.ne']; linear_combination (-1 : ℝ) * hu.2]
    ring
  continuous_toFun := by
    have h0 : Continuous fun q : {p : stdSimplex ℝ (Fin 2) // 0 < p.1 0 ∧ 0 < p.1 1} => q.1.1 0 :=
      (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
    have h1 : Continuous fun q : {p : stdSimplex ℝ (Fin 2) // 0 < p.1 0 ∧ 0 < p.1 1} => q.1.1 1 :=
      (continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (h0.div h1 fun q => q.2.2.ne').sub (h1.div h0 fun q => q.2.1.ne')
  continuous_invFun := by
    have hq : Continuous fun s => (quadRoot s).1 := by
      show Continuous fun s : ℝ => (s + √(s ^ 2 + 4)) / 2
      exact (continuous_id.add ((continuous_id.pow 2).add continuous_const).sqrt).div_const 2
    have hd : ∀ s, 1 + (quadRoot s).1 ≠ 0 := fun s => by linarith [(quadRoot s).2.1]
    refine ((continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).subtype_mk _).subtype_mk _
    exacts [hq.div (continuous_const.add hq) hd, continuous_const.div (continuous_const.add hq) hd]

end stdSimplex

namespace Setoid

/-- The relation on `Z` identifying all points of `B` with each other and nothing else; its
quotient is `Z/B`. For `B = ∅` it is equality and the quotient is `Z` itself: no basepoint
is added, so this is not the pointed convention `Z/∅ = Z₊`.
See more: Schwede, Symmetric spectra, Introduction, eq. (0.1).
Catalogue: ht-con-preferred-homeomorphism-between-the-simplicial-and-topologic. -/
def collapse {Z : Type*} (B : Set Z) : Setoid Z where
  r p q := p = q ∨ p ∈ B ∧ q ∈ B
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, fun h₁ h₂ => by
    rcases h₁ with rfl | ⟨hx, hy⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨-, hz⟩
      exacts [Or.inr ⟨hx, hy⟩, Or.inr ⟨hx, hz⟩]⟩

end Setoid

namespace OnePoint

/-- If the open part `{z | P z}` of a compact Hausdorff `Z` is homeomorphic by `E` to a
locally compact Hausdorff `W`, and `P` fails at some `z₀`, then `Z/{¬P} ≃ₜ W⁺` (one-point
compactification): `[z] ↦ E z` on `P`, and the collapsed class `↦ ∞`. The point `z₀` only
witnesses that the collapsed class exists; the map does not depend on it.
See more: Schwede, Symmetric spectra, Introduction, eq. (0.1).
Catalogue: ht-con-preferred-homeomorphism-between-the-simplicial-and-topologic. -/
noncomputable def collapseHomeomorph {Z W : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] [TopologicalSpace W] [LocallyCompactSpace W] [T2Space W] (P : Z → Prop)
    [DecidablePred P] (hP : IsOpen {z | P z}) (z₀ : Z) (hz₀ : ¬P z₀) (E : {z // P z} ≃ₜ W) :
    Quotient (Setoid.collapse {z | ¬P z}) ≃ₜ OnePoint W :=
  let f : Z → OnePoint W := fun z => if h : P z then (E ⟨z, h⟩ : OnePoint W) else ∞
  have hf : ∀ p q, f p = f q ↔ p = q ∨ ¬P p ∧ ¬P q := fun p q => by
    by_cases hp : P p <;> by_cases hq : P q
    · simp only [f, dif_pos hp, dif_pos hq, coe_eq_coe, E.injective.eq_iff, Subtype.mk.injEq, hp,
        not_true_eq_false, false_and, or_false]
    · simp only [f, dif_pos hp, dif_neg hq, coe_ne_infty, false_iff]
      rintro (rfl | h)
      exacts [hq hp, h.1 hp]
    · simp only [f, dif_neg hp, dif_pos hq, infty_ne_coe, false_iff]
      rintro (rfl | h)
      exacts [hp hq, h.2 hq]
    · simp only [f, dif_neg hp, dif_neg hq, true_iff]
      exact Or.inr ⟨hp, hq⟩
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : P z
    · exact (hP.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, hz⟩)).1
        ((continuous_coe.comp E.continuous).continuousAt.congr
          (Eventually.of_forall fun x => (dif_pos x.2 (t := fun h => (E ⟨x.1, h⟩ : OnePoint W))
            (e := fun _ => ∞)).symm))
    · have hfz : f z = ∞ := dif_neg hz
      rw [ContinuousAt, hfz]
      refine hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
      have hC : IsClosed ((fun w => (E.symm w).1) '' s) :=
        (hs.2.image (continuous_subtype_val.comp E.symm.continuous)).isClosed
      filter_upwards [hC.isOpen_compl.mem_nhds fun ⟨w, _, hw⟩ => hz (hw ▸ (E.symm w).2)] with q hq
      by_cases hq' : P q
      · exact Or.inl ⟨E ⟨q, hq'⟩,
          fun hs' => hq ⟨E ⟨q, hq'⟩, hs', by simp only [Homeomorph.symm_apply_apply]⟩,
          (dif_pos hq' (t := fun h => (E ⟨q, h⟩ : OnePoint W)) (e := fun _ => ∞)).symm⟩
      · exact Or.inr (dif_neg hq')
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (Quotient.lift f fun p q h =>
    (hf p q).2 h) ⟨fun a b => Quotient.inductionOn₂ a b fun p q h =>
      Quotient.sound ((hf p q).1 h), fun w => by
        induction w using OnePoint.rec with
        | infty => exact ⟨Quotient.mk _ z₀, dif_neg hz₀⟩
        | coe w => exact ⟨Quotient.mk _ (E.symm w).1, (dif_pos (E.symm w).2).trans
            (by simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply])⟩⟩)
    (hcont.quotient_lift _)

/-- The preferred homeomorphism `t : Δ[1]/∂Δ[1] ≅ S¹`, on the source's own model of the
domain: the topological 1-simplex `stdSimplex ℝ (Fin 2)` with its two endpoints identified.
On the open simplex `(x, y) ↦ x/y - y/x ∈ ℝ` with `x = p 0`, `y = p 1`, and the identified
endpoints `↦ ∞`.
Not claimed: the identification of this quotient with Mathlib's realization `SSet.toTop` of
the simplicial quotient `Δ[1]/∂Δ[1]`, which the source calls canonical.
See more: Schwede, Symmetric spectra, Introduction, eq. (0.1).
Catalogue: ht-con-preferred-homeomorphism-between-the-simplicial-and-topologic. -/
noncomputable def circleHomeomorph :
    Quotient (Setoid.collapse {p : stdSimplex ℝ (Fin 2) | ¬(0 < p.1 0 ∧ 0 < p.1 1)}) ≃ₜ
      sphere 1 :=
  collapseHomeomorph (fun p : stdSimplex ℝ (Fin 2) => 0 < p.1 0 ∧ 0 < p.1 1)
    ((isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val)))
    (stdSimplex.vertex 0) (by simp only [Fin.isValue, Pi.single_eq_same, zero_lt_one, ne_eq,
      one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, lt_self_iff_false, and_false])
    (stdSimplex.openHomeomorphReal.trans (Homeomorph.funUnique (Fin 1) ℝ).symm)

/-- The composite `Δ¹ → Δ[1]/∂Δ[1] ≅ S¹` of the quotient map with `circleHomeomorph`.
See more: Schwede, Symmetric spectra, Introduction, eq. (0.1).
Catalogue: ht-con-preferred-homeomorphism-between-the-simplicial-and-topologic. -/
noncomputable def circleToSphere (p : stdSimplex ℝ (Fin 2)) : sphere 1 :=
  circleHomeomorph (Quotient.mk _ p)

/-- The comparison `|Sᵐ⁺¹| ≅ Sᵐ⁺¹` of (3.3), stated on the cube model `(Δ¹)ᵐ⁺¹/∂` of
`|S¹| ∧ ⋯ ∧ |S¹|`: a point of the open cube goes to `(x₁/y₁ - y₁/x₁, …)`, the collapsed
boundary to `∞`. This is the source's `h^(m+1)` followed by `S¹ ∧ ⋯ ∧ S¹ ≅ Sᵐ⁺¹`, with the
coordinates kept in order.
Not claimed: the identification `r⁻¹` of the cube model with Mathlib's realization
`SSet.toTop` of the simplicial sphere; the case of `S⁰`, where both sides have two points
and (3.3) is the identity (the cube `(Δ¹)⁰` has empty boundary and `Setoid.collapse ∅` adds
no basepoint); and the `Σₘ₊₁`-equivariance, which is not part of the type and is proved in
the sanity module (`SSet.SymmetricSpectrum.Sanity.sphereComparison_equivariant`).
See more: Schwede, Symmetric spectra, §3.1, formula (3.3).
Catalogue: ht-con-comparison-homeomorphism-between-the-realization-of-the-simp. -/
noncomputable def sphereComparison (m : ℕ) : Quotient (Setoid.collapse
    {p : Fin (m + 1) → stdSimplex ℝ (Fin 2) | ¬∀ i, 0 < (p i).1 0 ∧ 0 < (p i).1 1}) ≃ₜ
      sphere (m + 1) :=
  collapseHomeomorph
    (fun p : Fin (m + 1) → stdSimplex ℝ (Fin 2) => ∀ i, 0 < (p i).1 0 ∧ 0 < (p i).1 1)
    (by
      rw [show {p : Fin (m + 1) → stdSimplex ℝ (Fin 2) | ∀ i, 0 < (p i).1 0 ∧ 0 < (p i).1 1} =
        ⋂ i, (fun p => p i) ⁻¹' {x | 0 < x.1 0 ∧ 0 < x.1 1} from
        Set.ext fun _ => by simp only [mem_ofPred_eq, mem_iInter, mem_preimage]]
      exact isOpen_iInter_of_finite fun i => ((isOpen_lt continuous_const ((continuous_apply 0).comp
        continuous_subtype_val)).inter (isOpen_lt continuous_const ((continuous_apply 1).comp
          continuous_subtype_val))).preimage (continuous_apply i))
    (fun _ => stdSimplex.vertex 0) (fun h => by
      simpa only [Fin.isValue, Pi.single_eq_same, zero_lt_one, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, lt_self_iff_false, and_false] using h 0)
    { toFun := fun q i => stdSimplex.openHomeomorphReal ⟨q.1 i, q.2 i⟩
      invFun := fun v => ⟨fun i => (stdSimplex.openHomeomorphReal.symm (v i)).1,
        fun i => (stdSimplex.openHomeomorphReal.symm (v i)).2⟩
      left_inv := fun q => Subtype.ext (funext fun i =>
        congrArg Subtype.val (stdSimplex.openHomeomorphReal.symm_apply_apply ⟨q.1 i, q.2 i⟩))
      right_inv := fun v => funext fun i => stdSimplex.openHomeomorphReal.apply_symm_apply (v i)
      continuous_toFun := continuous_pi fun i => stdSimplex.openHomeomorphReal.continuous.comp
        (((continuous_apply i).comp continuous_subtype_val).subtype_mk fun q : {p : Fin (m + 1) →
          stdSimplex ℝ (Fin 2) // ∀ i, 0 < (p i).1 0 ∧ 0 < (p i).1 1} => q.2 i)
      continuous_invFun := (continuous_pi fun i => continuous_subtype_val.comp
        (stdSimplex.openHomeomorphReal.symm.continuous.comp (continuous_apply i))).subtype_mk
          fun v i => (stdSimplex.openHomeomorphReal.symm (v i)).2 }

end OnePoint

namespace SSet

/-- The iterated structure map `σᵐ : Xₙ ∧ Sᵐ → Xₙ₊ₘ` of `σ : Xₖ ∧ S¹ → Xₖ₊₁` on `k`-simplices,
read on `Δ[1]ᵐ → Sᵐ`: `σ⁰(x) = x`, `σᵐ⁺¹(x, v) = σ(σᵐ(x, v₁, …, vₘ), vₘ₊₁)`. This is
Schwede's right-handed composite; Hovey–Shipley–Smith's `σᵖ : Sᵖ ∧ Xₙ → Xₙ₊ₚ` absorbs the
circle factors from the other side.
Not claimed: a morphism of simplicial sets `Xₙ ⊗ Δ[1]ᵐ ⟶ Xₙ₊ₘ` (this is the family of its
components; naturality in `k` is not part of the declaration), nor its factorisation
through `Xₙ ∧ Sᵐ`.
See more: Schwede, Symmetric spectra, Definition 3.1.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.2.
Catalogue: ht-def-symmetric-spectrum-of-simplicial-sets. -/
def SymmetricSpectrum.iterStructureMap {X : ℕ → SSet.{u}}
    (σ : ∀ n, X n ⊗ stdSimplex.obj (SimplexCategory.mk 1) ⟶ X (n + 1)) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : ∀ m, (X n).obj k →
      (Fin m → (stdSimplex.{u}.obj (SimplexCategory.mk 1)).obj k) → (X (n + m)).obj k
  | 0, x, _ => x
  | m + 1, x, v => (σ (n + m)).app k ⟨iterStructureMap σ n k m x (Fin.init v), v (Fin.last m)⟩

open Simplicial

/-- A symmetric spectrum of simplicial sets: pointed simplicial sets `Xₙ` with based `Σn`-actions
and based `σₙ : Xₙ ∧ S¹ → Xₙ₊₁` (`S¹ = Δ[1]/∂Δ[1]`), every `σᵐ : Xₙ ∧ Sᵐ → Xₙ₊ₘ` being
`Σn × Σm`-equivariant (`Σm` permutes the smash factors of `Sᵐ`; `Σn × Σm ≤ Σₙ₊ₘ` by block sum).
A based map out of `Xₙ ∧ S¹` is a map out of `Xₙ ⊗ Δ[1]` killing `* ⊗ Δ[1]` and
`Xₙ ⊗ ∂Δ[1]`; the equivariance is stated on `k`-simplices of `Xₙ ⊗ Δ[1]ᵐ`
(`iterStructureMap`), where it is equivalent.
This is Schwede's right-handed form. Hovey–Shipley–Smith's Definition 1.2.2 is left-handed
(`σ : S¹ ∧ Xₙ → Xₙ₊₁`, `σᵖ` being `Σp × Σn`-equivariant). Not claimed: the translation
between the two forms.
See more: Schwede, Symmetric spectra, Definition 3.1.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.2.
Catalogue: ht-def-symmetric-spectrum-of-simplicial-sets. -/
structure SymmetricSpectrum where
  X : ℕ → SSet.{u}
  base : ∀ n, 𝟙_ SSet.{u} ⟶ X n
  act : ∀ n, Equiv.Perm (Fin n) →* Aut (X n)
  act_base : ∀ n γ, base n ≫ (act n γ).hom = base n
  σ : ∀ n, X n ⊗ Δ[1] ⟶ X (n + 1)
  σ_base : ∀ n, (base n ▷ Δ[1]) ≫ σ n = toUnit _ ≫ base (n + 1)
  σ_boundary : ∀ n, (X n ◁ (∂Δ[1]).ι) ≫ σ n = toUnit _ ≫ base (n + 1)
  equivariant : ∀ n m (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) k x v,
    SymmetricSpectrum.iterStructureMap σ n k m ((act n γ).hom.app k x) (fun i => v (τ.symm i)) =
      (act (n + m) (Equiv.Perm.blockSum n m (γ, τ))).hom.app k
        (SymmetricSpectrum.iterStructureMap σ n k m x v)

/-- A morphism of symmetric spectra of simplicial sets (a morphism in the category `Sp_sS`):
levelwise maps preserving basepoints and commuting with the `Σn`-actions and the structure maps.
See more: Schwede, Symmetric spectra, Definition 3.1.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.2.
Catalogue: ht-def-symmetric-spectrum-of-simplicial-sets. -/
@[ext]
structure SymmetricSpectrum.Hom (E F : SSet.SymmetricSpectrum.{u}) where
  app : ∀ n, E.X n ⟶ F.X n
  base : ∀ n, E.base n ≫ app n = F.base n
  act : ∀ n γ, (E.act n γ).hom ≫ app n = app n ≫ (F.act n γ).hom
  σ : ∀ n, E.σ n ≫ app (n + 1) = (app n ▷ Δ[1]) ≫ F.σ n

/-- The category `Sp_sS` of symmetric spectra of simplicial sets, with levelwise identities and
composition (notation plumbing: only the `Hom` structure above carries content).
See more: Schwede, Symmetric spectra, Definition 3.1.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.2.
Catalogue: ht-def-symmetric-spectrum-of-simplicial-sets. -/
instance SymmetricSpectrum.instCategory : Category SSet.SymmetricSpectrum.{u} where
  Hom := SymmetricSpectrum.Hom
  id E :=
    { app := fun _ => 𝟙 _
      base := fun _ => Category.comp_id _
      act := fun _ _ => by rw [Category.comp_id, Category.id_comp]
      σ := fun _ => by rw [Category.comp_id, id_whiskerRight, Category.id_comp] }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      base := fun n => by rw [← Category.assoc, f.base, g.base]
      act := fun n γ => by rw [← Category.assoc, f.act, Category.assoc, g.act, Category.assoc]
      σ := fun n => by
        rw [← Category.assoc, f.σ, Category.assoc, g.σ, ← Category.assoc, comp_whiskerRight] }

/-- A symmetric ring spectrum of simplicial sets: Definition 1.3 with simplicial sets. Pointed
`Rₙ` with based `Σn`-actions, `Σn × Σm`-equivariant based `μₙ,ₘ : Rₙ ∧ Rₘ → Rₙ₊ₘ` (indexed by
`k = n + m`), units `ι₀ : S⁰ → R₀` (the vertex hit by the non-base point) and
`ι₁ : S¹ = Δ[1]/∂Δ[1] → R₁`; associative, unital, and central: `χₙ,₁ ∘ μₙ,₁ ∘ (R ∧ ι₁) =
μ₁,ₙ ∘ (ι₁ ∧ R) ∘ twist`.
Not declared here: morphisms, and a further notion, both of which the text of Definition 1.3
also defines.
See more: Schwede, Symmetric spectra, §3.1, prose.
Catalogue: ht-def-symmetric-ring-spectrum-3. -/
structure SymmetricRingSpectrum where
  R : ℕ → SSet.{u}
  base : ∀ n, 𝟙_ SSet.{u} ⟶ R n
  act : ∀ n, Equiv.Perm (Fin n) →* Aut (R n)
  act_base : ∀ n γ, base n ≫ (act n γ).hom = base n
  μ : ∀ n m k, n + m = k → (R n ⊗ R m ⟶ R k)
  μ_base_left : ∀ n m k h, (base n ▷ R m) ≫ μ n m k h = toUnit _ ≫ base k
  μ_base_right : ∀ n m k h, (R n ◁ base m) ≫ μ n m k h = toUnit _ ≫ base k
  μ_equivariant : ∀ n m k (h : n + m = k) γ τ, ((act n γ).hom ⊗ₘ (act m τ).hom) ≫ μ n m k h =
    μ n m k h ≫ (act k ((finCongr h).permCongr (Equiv.Perm.blockSum n m (γ, τ)))).hom
  ι₀ : 𝟙_ SSet.{u} ⟶ R 0
  ι₁ : Δ[1] ⟶ R 1
  ι₁_boundary : (∂Δ[1]).ι ≫ ι₁ = toUnit _ ≫ base 1
  μ_assoc : ∀ n m p, (μ n m (n + m) rfl ▷ R p) ≫ μ (n + m) p (n + m + p) rfl =
    (α_ _ _ _).hom ≫ (R n ◁ μ m p (m + p) rfl) ≫ μ n (m + p) (n + m + p) (Nat.add_assoc n m p).symm
  μ_unit_left : ∀ n, (ι₀ ▷ R n) ≫ μ 0 n n (Nat.zero_add n) = (λ_ (R n)).hom
  μ_unit_right : ∀ n, (R n ◁ ι₀) ≫ μ n 0 n rfl = (ρ_ (R n)).hom
  μ_central : ∀ n,
    (R n ◁ ι₁) ≫ μ n 1 (n + 1) rfl ≫ (act (n + 1) (Equiv.Perm.blockShuffle n 1)).hom =
    lift (snd _ _) (fst _ _) ≫ (ι₁ ▷ R n) ≫ μ 1 n (n + 1) (Nat.add_comm 1 n)

end SSet

namespace SymmetricSpectrum

open Simplicial

/-- The circle coordinate `t(|t|(p)) ∈ S¹` of a point `p` of the topological `k`-simplex
in the `k`-simplex `t` of `Δ[1]`, through the preferred homeomorphism `t`.
See more: Schwede, Symmetric spectra, §3.1, prose after (3.3).
Catalogue: ht-con-geometric-realization-and-singular-complex-adjunction. -/
private noncomputable def circleCoord {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k)
    (p : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) : sphere 1 :=
  circleToSphere (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom t) p)

open Classical in
/-- The point of `Sᵐ` with circle coordinates `w` (`∞` if one of them is `∞`), i.e. the
image of `(w₁, …, wₘ)` under `S¹ ∧ ⋯ ∧ S¹ ≅ Sᵐ`.
See more: Schwede, Symmetric spectra, Introduction, unnumbered (conventions, p. 6).
Catalogue: ht-con-geometric-realization-and-singular-complex-adjunction. -/
private noncomputable def smashPoint (m : ℕ) (w : Fin m → sphere 1) : sphere m :=
  if ∀ i, w i ≠ ∞ then ((fun i => (w i).elim 0 (· 0) : Fin m → ℝ) : sphere m) else ∞

/-- Homeomorphisms of `Y` as automorphisms of `TopCat.of Y`.
See more: Schwede, Symmetric spectra, §3.1, prose after (3.3).
Catalogue: ht-con-geometric-realization-and-singular-complex-adjunction. -/
private def homeoAut (Y : Type u) [TopologicalSpace Y] : (Y ≃ₜ Y) →* Aut (TopCat.of Y) where
  toFun h := TopCat.isoOfHomeo h
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The structure map `S(Xₙ) ∧ S¹ → S(Xₙ₊₁)` of the singular spectrum, the composite of
`Id ∧ ĥ`, `r̂` and `S(σₙ)`: on `k`-simplices `(f, t) ↦ (p ↦ σₙ(f p, t(|t|(p))))`.
See more: Schwede, Symmetric spectra, §3.1, prose after (3.3).
Catalogue: ht-con-geometric-realization-and-singular-complex-adjunction. -/
private noncomputable def singσ (X : _root_.SymmetricSpectrum.{u}) (n : ℕ) :
    TopCat.toSSet.obj (TopCat.of (X.X n)) ⊗ Δ[1] ⟶
      TopCat.toSSet.obj (TopCat.of (X.X (n + 1))) where
  app k := TypeCat.ofHom fun xt => (TopCat.toSSetObjEquiv _ k).symm
    ⟨fun p => X.σ n (TopCat.toSSetObjEquiv _ k xt.1 p) (circleCoord xt.2 p), by
      have continuous_circleCoord : Continuous (circleCoord xt.2) :=
        circleHomeomorph.continuous.comp
          (continuous_quotient_mk'.comp (_root_.stdSimplex.continuous_map _))
      have continuous_σ_comp : ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
          (f : C(Z, X.X n)) (c : C(Z, sphere 1)), Continuous fun z => X.σ n (f z) (c z) :=
        fun f c => (X.kcont_σ n (i := CompHaus.of (ULift.{u} _))
          ⟨fun z => (f z.down, c z.down), by fun_prop⟩).comp continuous_uliftUp
      exact continuous_σ_comp _ ⟨_, continuous_circleCoord⟩⟩
  naturality k k' θ := by
    have circleCoord_map : ∀ (t : (Δ[1] : SSet.{u}).obj k) p,
        circleCoord ((Δ[1] : SSet.{u}).map θ t) p =
          circleCoord t (_root_.stdSimplex.map θ.unop p) := by
      intro t p
      simp only [circleCoord, _root_.stdSimplex.map_comp_apply]
      rfl
    ext ⟨x, t⟩
    apply (TopCat.toSSetObjEquiv _ k').injective
    ext p
    change X.σ n _ (circleCoord ((Δ[1] : SSet.{u}).map θ t) p) = X.σ n _ (circleCoord t _)
    rw [circleCoord_map]
    rfl

/-- The singular symmetric spectrum `S(X)` of a symmetric spectrum of spaces, on objects:
`S(X)ₙ = S(Xₙ)` (Mathlib's `TopCat.toSSet`), based at the constant simplices at the basepoint,
with `Σn` acting through `S`, and structure map given on `k`-simplices by
`(f, t) ↦ (p ↦ σₙ(f p, h(|t|(p))))`, `h` the preferred homeomorphism (`circleToSphere`).
This is the source's composite `S(Xₙ) ∧ S¹ → S(Xₙ) ∧ S(S¹) → S(Xₙ ∧ S¹) → S(Xₙ₊₁)` of
`Id ∧ ĥ`, `r̂` and `S(σₙ)`, written out on simplices.
Not claimed: that the formula is that composite for Mathlib's `sSetTopAdj` and the product
comparison of `TopCat.toSSet` (no such lemma is stated); the action of `S` on maps of
symmetric spectra; the realization `|Y|`; the adjunction; the lax symmetric monoidal
structures and what they give for ring spectra.
See more: Schwede, Symmetric spectra, §3.1, prose after (3.3).
Catalogue: ht-con-geometric-realization-and-singular-complex-adjunction. -/
noncomputable def sing (X : _root_.SymmetricSpectrum.{u}) : SSet.SymmetricSpectrum.{u} where
  X n := TopCat.toSSet.obj (TopCat.of (X.X n))
  base n := { app k := TypeCat.ofHom fun _ =>
    (TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ (X.base n)) }
  act n := (Functor.mapAut _ TopCat.toSSet).comp ((homeoAut (X.X n)).comp (X.act n))
  act_base n γ := by
    ext k u
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    exact X.act_base n γ
  σ := singσ X
  σ_base n := by
    ext k ⟨u, t⟩
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    exact X.σ_base n _
  σ_boundary n := by
    have circleCoord_of_mem : ∀ {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k),
        t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k → ∀ p, circleCoord t p = ∞ := by
      intro k t ht p
      obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range (SSet.stdSimplex.asOrderHom t) := by
        have ht' : ¬Function.Surjective (SSet.stdSimplex.asOrderHom t) := ht
        simpa only [Function.Surjective, not_forall, Set.mem_range] using ht'
      refine dif_neg fun h => ?_
      have hz : (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom t) p).1 j = 0 := by
        classical
        change FunOnFinite.linearMap ℝ ℝ (SSet.stdSimplex.asOrderHom t) p j = 0
        rw [FunOnFinite.linearMap_apply_apply]
        exact Finset.sum_eq_zero fun i hi => (hj ⟨i, (Finset.mem_filter.1 hi).2⟩).elim
      fin_cases j
      · exact h.1.ne' hz
      · exact h.2.ne' hz
    ext k ⟨x, t⟩
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    change X.σ n _ (circleCoord t.1 p) = _
    rw [circleCoord_of_mem t.1 t.2]
    exact X.σ_infty n _
  equivariant n m γ τ k x v := by
    have smashPoint_succ : ∀ (j : ℕ) (w : Fin (j + 1) → sphere 1),
        smashPoint (j + 1) w = sphereSmash j 1 (smashPoint j (Fin.init w), w (Fin.last j)) := by
      intro j w
      by_cases h : ∀ i, w i ≠ ∞
      · have hi : ∀ i, Fin.init w i ≠ ∞ := fun i => h _
        obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 (h (Fin.last j))
        rw [smashPoint, smashPoint, if_pos h, if_pos hi, ← hb]
        refine congrArg OnePoint.some (funext fun i => ?_)
        refine Fin.lastCases ?_ (fun l => ?_) i
        · show _ = Fin.append _ b (Fin.natAdd j 0)
          rw [Fin.append_right, ← hb]
          rfl
        · show _ = Fin.append _ b (Fin.castAdd 1 l)
          rw [Fin.append_left]
          rfl
      · rw [smashPoint, if_neg h]
        obtain ⟨i, hi⟩ := not_forall_not.1 h
        refine Fin.lastCases (motive := fun i => w i = ∞ → _) (fun hl => ?_) (fun l hl => ?_) i hi
        · rw [hl]
          cases smashPoint j (Fin.init w) <;> rfl
        · rw [smashPoint, if_neg fun h' => h' l hl]
          rfl
    have smashPoint_perm : ∀ (j : ℕ) (ρ : Equiv.Perm (Fin j)) (w : Fin j → sphere 1),
        smashPoint j (fun i => w (ρ.symm i)) = sphereAct j ρ (smashPoint j w) := by
      intro j ρ w
      by_cases h : ∀ i, w i ≠ ∞
      · rw [smashPoint, smashPoint, if_pos h, if_pos fun i => h _]
        rfl
      · rw [smashPoint, smashPoint, if_neg h, if_neg fun h' => h fun i => by
          simpa only [Equiv.symm_apply_apply] using h' (ρ i)]
        rfl
    have iterStructureMap_infty : ∀ (j : ℕ) (y : X.X n),
        iterStructureMap X.base X.σ n j y ∞ = X.base (n + j) := by
      intro j y
      cases j <;> rfl
    have iterStructureMap_succ_smash : ∀ (j : ℕ) (y : X.X n) (a : sphere j) (b : sphere 1),
        iterStructureMap X.base X.σ n (j + 1) y (sphereSmash j 1 (a, b)) =
          X.σ (n + j) (iterStructureMap X.base X.σ n j y a) b := by
      intro j y a b
      induction a using OnePoint.rec with
      | infty => rw [iterStructureMap_infty, X.σ_base]; rfl
      | coe a => induction b using OnePoint.rec with
        | infty => rw [X.σ_infty]; rfl
        | coe b =>
          show X.σ (n + j) (iterStructureMap X.base X.σ n j y
              ((Fin.init (Fin.append a b) : Fin j → ℝ) : sphere j))
              ((fun _ => Fin.append a b (Fin.last j) : Fin 1 → ℝ) : sphere 1) = _
          congr 2
          · exact congrArg _ (funext fun i => Fin.append_left a b i)
          · exact funext fun i => by rw [Fin.fin_one_eq_zero i]; exact Fin.append_right a b 0
    have toSSetObjEquiv_iterStructureMap_singσ : ∀ j y w p,
        TopCat.toSSetObjEquiv _ k (SSet.SymmetricSpectrum.iterStructureMap (singσ X) n k j y w) p =
          iterStructureMap X.base X.σ n j (TopCat.toSSetObjEquiv _ k y p)
            (smashPoint j fun i => circleCoord (w i) p) := by
      intro j
      induction j with
      | zero =>
        intro y w p
        rw [smashPoint, if_pos fun i => i.elim0]
        rfl
      | succ j ih =>
        intro y w p
        rw [smashPoint_succ, iterStructureMap_succ_smash]
        change X.σ (n + j) (TopCat.toSSetObjEquiv _ k
          (SSet.SymmetricSpectrum.iterStructureMap (singσ X) n k j y (Fin.init w)) p) _ = _
        rw [ih]
        rfl
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    rw [toSSetObjEquiv_iterStructureMap_singσ]
    change _ = X.act (n + m) _ (TopCat.toSSetObjEquiv _ k
      (SSet.SymmetricSpectrum.iterStructureMap (singσ X) n k m x v) p)
    rw [toSSetObjEquiv_iterStructureMap_singσ, ← X.equivariant, ← smashPoint_perm]
    rfl

end SymmetricSpectrum
