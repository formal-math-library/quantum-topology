import Canon.CategoryTheory.Enriched.FunctorCategory.Widening.CoendCofork
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

universe w u u₁ u₂

open CategoryTheory
open Opposite MonoidalCategory

namespace CategoryTheory

section UnderlyingUniversalIso

open scoped MonoidalClosed

variable {𝒱 : Type u} [Category.{w} 𝒱]
variable [MonoidalCategory 𝒱] [BraidedCategory 𝒱] [MonoidalClosed 𝒱]
variable {𝒟 : Type u₂} [EnrichedCategory 𝒱 𝒟]
variable {ℳ : Type u₁} [EnrichedCategory 𝒱 ℳ]
variable {K : EnrichedFunctor 𝒱 𝒟ᵒᵖ 𝒱} {L : EnrichedFunctor 𝒱 𝒟 ℳ}

/-- A universal `𝒱`-cowedge is unique up to a unique isomorphism, even when universality is only
tested in the underlying category `ℳ₀` of `ℳ`. Given two such cowedges `c` and `t`, exactly one
isomorphism `φ : c.pt ≅ t.pt` of `ℳ₀` respects the legs: postcomposing each leg
`Kd → ℳ(Ld, c.pt)` of `c` with the point `𝟙 → ℳ(c.pt, t.pt)` named by `φ` gives the leg of `t`
at `d`.
Original citation: Riehl, Categorical Homotopy Theory, §7.6.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 11.1; Loregian, Coend calculus, arXiv:1501.02503; Lentner, Mierach, Schweigert,
Sommerhäuser, Hochschild Cohomology, Modular Tensor Categories, and Mapping Class Groups I,
arXiv:2003.06527.
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem EnrichedCowedge.IsUnderlyingUniversal.existsUnique_iso
    {c t : EnrichedCowedge K L}
    (hs : c.IsUnderlyingUniversal)
    (ht : t.IsUnderlyingUniversal) :
    ∃! φ : ForgetEnrichment.of 𝒱 c.pt ≅ ForgetEnrichment.of 𝒱 t.pt, ∀ d : 𝒟,
      c.ι d ≫ (ρ_ _).inv ≫ _ ◁ ForgetEnrichment.homTo 𝒱 φ.hom ≫
        eComp 𝒱 (L.obj d) c.pt t.pt = t.ι d := by
  -- Acting by a composite of two points amounts to acting by one and then the other.
  have act_comp : ∀ (A : ℳ) {X Y Z : ℳ} (m : 𝟙_ 𝒱 ⟶ (X ⟶[𝒱] Y)) (n : 𝟙_ 𝒱 ⟶ (Y ⟶[𝒱] Z)),
      (ρ_ _).inv ≫ _ ◁ ((λ_ _).inv ≫ (m ⊗ₘ n) ≫ eComp 𝒱 X Y Z) ≫ eComp 𝒱 A X Z =
        ((ρ_ _).inv ≫ _ ◁ m ≫ eComp 𝒱 A X Y) ≫ (ρ_ _).inv ≫ _ ◁ n ≫ eComp 𝒱 A Y Z := by
    intro A X Y Z m n
    have whisker := eHomWhiskerLeft_comp 𝒱 (ForgetEnrichment.of 𝒱 A)
      (ForgetEnrichment.homOf 𝒱 m) (ForgetEnrichment.homOf 𝒱 n)
    rw [← ForgetEnrichment.homOf_comp] at whisker
    exact whisker
  -- Comparison points in opposite directions cancel at a universal cowedge.
  have cancel : ∀ {a b : EnrichedCowedge K L}, a.IsUnderlyingUniversal →
      ∀ (m : 𝟙_ 𝒱 ⟶ (a.pt ⟶[𝒱] b.pt)) (n : 𝟙_ 𝒱 ⟶ (b.pt ⟶[𝒱] a.pt)),
      (∀ d, a.ι d ≫ (ρ_ _).inv ≫ _ ◁ m ≫ eComp 𝒱 (L.obj d) a.pt b.pt = b.ι d) →
      (∀ d, b.ι d ≫ (ρ_ _).inv ≫ _ ◁ n ≫ eComp 𝒱 (L.obj d) b.pt a.pt = a.ι d) →
      ForgetEnrichment.homOf 𝒱 m ≫ ForgetEnrichment.homOf 𝒱 n =
        𝟙 (ForgetEnrichment.of 𝒱 a.pt) := by
    intro a b univ m n hm hn
    have fixes : ∀ d, a.ι d ≫ (ρ_ _).inv ≫
        _ ◁ ((λ_ _).inv ≫ (m ⊗ₘ n) ≫ eComp 𝒱 a.pt b.pt a.pt) ≫
          eComp 𝒱 (L.obj d) a.pt a.pt = a.ι d := by
      intro d
      rw [act_comp, ← Category.assoc, hm d, hn d]
    have trivial_loop :
        (λ_ _).inv ≫ (m ⊗ₘ n) ≫ eComp 𝒱 a.pt b.pt a.pt = eId 𝒱 a.pt := by
      refine (univ a).unique fixes fun d => ?_
      rw [e_comp_id, Category.comp_id]
    rw [← ForgetEnrichment.homOf_comp, trivial_loop, ForgetEnrichment.homOf_eId]
  obtain ⟨m, hm, m_uniq⟩ := hs t
  obtain ⟨n, hn, -⟩ := ht c
  refine ⟨⟨ForgetEnrichment.homOf 𝒱 m, ForgetEnrichment.homOf 𝒱 n,
    cancel hs m n hm hn, cancel ht n m hn hm⟩, hm, ?_⟩
  intro θ hθ
  exact Iso.ext (m_uniq _ hθ)

end UnderlyingUniversalIso

end CategoryTheory
