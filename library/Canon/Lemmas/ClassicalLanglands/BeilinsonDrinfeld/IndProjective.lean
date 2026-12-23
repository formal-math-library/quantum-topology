import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.BoundedPresentation
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.BandClosed
import Canon.ClassicalLanglands.BeilinsonDrinfeld

/-!
# The Beilinson–Drinfeld Grassmannian is ind-projective

With a family of charts that covers `X^I`, the points that are bounded by `m` are determined by
their image in `X^I` and their twist coordinates, and they form closed parts that exhaust `Gr_I`.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.isIndProjectiveOnAlgebras_proj`
-/

noncomputable section

universe u

open CategoryTheory Limits
open Grassmannian (extendSubmodule)

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Finite I] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {𝒲 : ChartFamily X}
  (h𝒲 : ∀ z : (power X I).left, ∃ (R₀ : CommAlgCat.{u} k)
    (x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I),
    IsOpenImmersion x₀.left ∧ z ∈ Set.range x₀.left ∧ Nonempty (Chart 𝒲 x₀))

include h𝒲 in
/-- **With charts that cover `X^I` and twist functions, `Gr_I` is ind-projective over `X^I`.** -/
theorem isIndProjectiveOnAlgebras_proj (𝔐 : HopfAlgebra.MatrixModel k H)
    (htwist : ∀ L, ∃ (M : ℕ) (s : ∀ h, Fin M → 𝒲.A h), 𝒲.IsTwist L s) :
    IsIndProjectiveOnAlgebras (proj X ((Spec (.of H)).asOver (Spec (.of k))) I) := by
  choose M s hs using fun m : ℕ => htwist (2 * m * Nat.card I)
  let P : ∀ (m : ℕ) (A : CommAlgCat.{u} k),
      (grassmannian X ((Spec (.of H)).asOver (Spec (.of k))) I).obj A →
      Submodule A (ULift.{u} (Fin (M m)) × Fin 𝔐.n → A) → Prop := fun m A a N =>
    Module.Projective A ((ULift.{u} (Fin (M m)) × Fin 𝔐.n → A) ⧸ N) ∧
      IsBandCoords (R := A) (x := a.x) 𝔐 (s m) m a.cls N
  refine isIndProjective_of_coordinates _ (fun m => ULift.{u} (Fin (M m)) × Fin 𝔐.n) P
    (fun m A B f a N h => ?_) (fun m A a N h => h.1) (fun m A y N hN => ?_)
    (fun m A a a' N h h' hp => ?_) (fun m A a N N' h h' => ?_)
    (fun m m' A a N hle h => ?_) fun A a => ?_
  · let _ : Algebra A B := f.hom.toRingHom.toAlgebra
    have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.hom.commutes c).symm
    have := h.1
    exact ⟨Grassmannian.projective_quotient_extendSubmodule N B, h.2.baseChange B⟩
  · have : Module.Projective A ((ULift.{u} (Fin (M m)) × Fin 𝔐.n → A) ⧸ N) := hN
    obtain ⟨J, hJ⟩ := exists_ideal_isBandCoords (𝔐 := 𝔐) (R := A) h𝒲 (hs m) le_rfl y N
    refine ⟨J, fun B f => ?_⟩
    let _ : Algebra A B := f.hom.toRingHom.toAlgebra
    have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.hom.commutes c).symm
    refine Iff.trans ⟨?_, ?_⟩ (hJ B)
    · rintro ⟨⟨x', cls⟩, hx, hP⟩
      obtain rfl : x' = basePoint (R := A) B y := hx
      exact ⟨cls, hP.2⟩
    · rintro ⟨cls, h⟩
      exact ⟨⟨_, cls⟩, rfl, Grassmannian.projective_quotient_extendSubmodule N B, h⟩
  · exact h.2.point_unique h𝒲 (hs m) le_rfl (congrArg ULift.down hp) h'.2
  · exact h.2.coords_unique h𝒲 h'.2
  · exact h.2.exists_of_le h𝒲 (hs m') le_rfl hle
  · obtain ⟨m, n, g, hg, hC⟩ := exists_inBand_away (𝔐 := 𝔐) (R := A) (pt := a) h𝒲
    choose C hb using hC
    exact ⟨m, exists_isBandCoords (hs m) le_rfl hg C hb⟩

end AlgebraicGeometry.BeilinsonDrinfeld
