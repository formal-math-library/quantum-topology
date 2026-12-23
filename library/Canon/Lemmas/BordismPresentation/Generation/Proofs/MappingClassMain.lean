/-
All diffeomorphisms of a connected standard closed surface are realised once Humphries' twists are.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Realised
import Canon.Lemmas.BordismPresentation.Generation.Proofs.ClosedMappingClass

/-!
# Realisation of mapping classes of connected closed surfaces

Let a closed sentence have a connected value of genus `g`.  If, in positive genus, for each curve
of a Humphries system some diffeomorphism in the class of its Dehn twist is realised by paragraphs,
then every diffeomorphism of the value is realised.

## Main results

* `BordismPresentation.Generation.isRealised_of_humphries`: the reduction to the twists.
-/

universe u

open CategoryTheory Bicategory BordismB Set

noncomputable section

namespace BordismPresentation.Generation

open TwoBordism (Class)

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}

/-- The mapping class of the inverse isomorphism is the inverse mapping class. -/
theorem mk_toMember_symm {n : ℕ} {M N : ClosedOrientedManifold n} [IsEmpty M.carrier]
    [IsEmpty N.carrier] {S : BordismB M N} (q : CollarDiffeo S S) :
    (QuotientGroup.mk (toMember q.symm) : Surface.Mod S.orientation (∅ : Set S.carrier)) =
      (QuotientGroup.mk (toMember q))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← QuotientGroup.mk_mul, ← toMember_trans, q.trans_symm, toMember_refl, QuotientGroup.mk_one]

variable {a b : FreeMonoidalCategory G₀} [IsEmpty ((BordismBicat 1).evalWord o a).as.carrier]
  [IsEmpty ((BordismBicat 1).evalWord o b).as.carrier] {k : BinarySentence G₁ a b}

/-- If the value of the closed sentence `k` is connected of genus `g` and, for `g ≥ 1`, some
isomorphism in the class of each Dehn twist about the curves of a Humphries system is realised,
every isomorphism of the value is realised.  Nothing is assumed for the sphere. -/
theorem isRealised_of_humphries {g : ℕ}
    (hS : Surface.IsOfType (valueBordism o m k).carrier g 0 0)
    {c : ℕ → Set (valueBordism o m k).carrier}
    {τ : ℕ → Surface.Mod (valueBordism o m k).orientation
      (∅ : Set (valueBordism o m k).carrier)}
    (hc : 1 ≤ g → Surface.IsHumphriesSystem g c)
    (hτ : 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g,
      Surface.IsDehnTwist (valueBordism o m k).orientation ∅ (c i) (τ i))
    (hgen : 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ q,
      (QuotientGroup.mk (toMember q) : Surface.Mod (valueBordism o m k).orientation
        (∅ : Set (valueBordism o m k).carrier)) = τ i ∧
      IsRealised o m t k k q)
    (p : CollarDiffeo (valueBordism o m k) (valueBordism o m k)) :
    IsRealised o m t k k p := by
  obtain ⟨q, hq, he⟩ := ofDiffeo_induction hS hc hτ
    (K := fun x => ∃ q : CollarDiffeo _ _, IsRealised o m t k k q ∧ Class.ofDiffeo q = x)
    ⟨_, IsRealised.refl k, Class.ofDiffeo_refl _⟩
    (fun x y ⟨q, hq, hx⟩ ⟨q', hq', hy⟩ =>
      ⟨q.trans q', hq.trans hq',
        (Class.vcomp_ofDiffeo q q').symm.trans (congrArg₂ Class.vcomp hx hy)⟩)
    (fun hg i hi r hr => by
      obtain ⟨q, hqτ, hq⟩ := hgen hg i hi
      rcases hr with hr | hr
      · exact ⟨q, hq, ofDiffeo_eq_of_mk_eq (hqτ.trans hr.symm)⟩
      · exact ⟨q.symm, hq.symm, ofDiffeo_eq_of_mk_eq
          (((mk_toMember_symm q).trans (congrArg (·⁻¹) hqτ)).trans hr.symm)⟩)
    p
  exact hq.of_class_eq he.symm

end BordismPresentation.Generation
