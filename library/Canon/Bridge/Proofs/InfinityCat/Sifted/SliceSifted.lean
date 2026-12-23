import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CoconesOverValues
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnitPrism
import Canon.Bridge.Proofs.InfinityCat.RightFibrationConservative
import Canon.Bridge.Proofs.InfinityCat.Sifted.ProductPresheaf
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Slices along maps preserving finite coproducts are sifted

Over a quasicategory the slice over a vertex is equivalent to the fat slice, so the comma object
`C ×_D D_{/d}` of a map `f : C ⟶ D` has the colimits of `C` that `f` preserves.  If `C` has
finite coproducts and `f` preserves them, it is therefore sifted.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.15 (proof).

## Main results

* `SSet.IsRightFibration_o.areNaturallyEquivalent_of_over`
* `InfinityCat.hasColimitsOfShape_comma`
* `InfinityCat.isSifted_comma`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.DiscreteDiagram (sset)
open InfinityCat.KanExtensions (comma commaProj)

noncomputable section

namespace SSet

variable {A X B : SSet.{u}}

/-- Maps into a right fibration that are homotopic over the base are naturally equivalent. -/
theorem IsRightFibration_o.areNaturallyEquivalent_of_over [Quasicategory X] [Quasicategory B]
    {q : X ⟶ B} (hq : IsRightFibration_o q) {f g : A ⟶ X} (H : A ⊗ Δ[1] ⟶ X) (H₀ : ι₀ ≫ H = f)
    (H₁ : ι₁ ≫ H = g) (hH : H ≫ q = fst _ _ ≫ f ≫ q) :
    InfinityCat.AreNaturallyEquivalent f g := by
  refine ⟨H, H₀, H₁, fun k ↦ (Export.Higher.isInvertibleEdge_iff _).2
    (hq.isEquivalenceEdge_of_map _ ?_)⟩
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (B.σ 0 ((f ≫ q).app _ k))) ?_
    (isEquivalenceEdge_σ _)
  show B.σ 0 ((f ≫ q).app _ k) = q.app _ (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H))
  rw [← yonedaEquiv_comp, Category.assoc, hH, InfinityCat.component_fst_comp]

end SSet

namespace InfinityCat

variable {C D K : SSet.{u}} [Quasicategory C] [Quasicategory D]

open CartesianMonoidalCategory (whiskerRight_fst) in
omit [Quasicategory D] in
/-- Right fibrations over `D` which are equivalent by homotopies over `D` have equivalent base
changes along a map to `D`. -/
theorem exists_isEquivalence_baseChange {S S' R R' : SSet.{u}} {f : C ⟶ D} {α : S ⟶ D}
    {α' : S' ⟶ D} {a : R ⟶ C} {b : R ⟶ S} {a' : R' ⟶ C} {b' : R' ⟶ S'}
    (hR : IsPullback a b f α) (hR' : IsPullback a' b' f α') (hα : IsRightFibration_o α)
    (hα' : IsRightFibration_o α') (φ : S ⟶ S') (hφ : φ ≫ α' = α) (ψ : S' ⟶ S) (hψ : ψ ≫ α = α')
    {e : S' ⟶ S'} (H₀ : S ⊗ Δ[1] ⟶ S) (h₀₀ : ι₀ ≫ H₀ = φ ≫ ψ) (h₀₁ : ι₁ ≫ H₀ = 𝟙 S)
    (hH₀ : H₀ ≫ α = fst _ _ ≫ α) (H₁ : S' ⊗ Δ[1] ⟶ S') (h₁₀ : ι₀ ≫ H₁ = ψ ≫ φ)
    (h₁₁ : ι₁ ≫ H₁ = e) (hH₁ : H₁ ≫ α' = fst _ _ ≫ α') (H₂ : S' ⊗ Δ[1] ⟶ S')
    (h₂₀ : ι₀ ≫ H₂ = 𝟙 S') (h₂₁ : ι₁ ≫ H₂ = e) (hH₂ : H₂ ≫ α' = fst _ _ ≫ α') :
    ∃ (φ' : R ⟶ R') (ψ' : R' ⟶ R), IsEquivalence ψ' ∧ AreNaturallyEquivalent (φ' ≫ ψ') (𝟙 R) := by
  have hp : IsRightFibration_o a := hα.of_isPullback hR.flip
  have hp' : IsRightFibration_o a' := hα'.of_isPullback hR'.flip
  have := hp.innerFibration
  have := hp'.innerFibration
  have : Quasicategory R := quasicategory_of_innerFibration a
  have : Quasicategory R' := quasicategory_of_innerFibration a'
  let φ' : R ⟶ R' := hR'.lift a (b ≫ φ) (by rw [Category.assoc, hφ, hR.w])
  let ψ' : R' ⟶ R := hR.lift a' (b' ≫ ψ) (by rw [Category.assoc, hψ, hR'.w])
  let K₀ : R ⊗ Δ[1] ⟶ R := hR.lift (fst _ _ ≫ a) (b ▷ Δ[1] ≫ H₀) (by
    rw [Category.assoc, Category.assoc, hH₀, ← Category.assoc (b ▷ Δ[1]), whiskerRight_fst,
      Category.assoc, hR.w])
  let K₁ : R' ⊗ Δ[1] ⟶ R' := hR'.lift (fst _ _ ≫ a') (b' ▷ Δ[1] ≫ H₁) (by
    rw [Category.assoc, Category.assoc, hH₁, ← Category.assoc (b' ▷ Δ[1]), whiskerRight_fst,
      Category.assoc, hR'.w])
  let K₂ : R' ⊗ Δ[1] ⟶ R' := hR'.lift (fst _ _ ≫ a') (b' ▷ Δ[1] ≫ H₂) (by
    rw [Category.assoc, Category.assoc, hH₂, ← Category.assoc (b' ▷ Δ[1]), whiskerRight_fst,
      Category.assoc, hR'.w])
  have e₀ : AreNaturallyEquivalent (φ' ≫ ψ') (𝟙 _) := by
    refine hp.areNaturallyEquivalent_of_over K₀ (hR.hom_ext ?_ ?_) (hR.hom_ext ?_ ?_) ?_
    · simp [K₀, φ', ψ']
    · simp [K₀, φ', ψ', h₀₀, SSet.ι₀_comp_assoc]
    · simp [K₀]
    · simp [K₀, h₀₁, SSet.ι₁_comp_assoc]
    · simp [K₀, φ', ψ']
  have e₁ : AreNaturallyEquivalent (ψ' ≫ φ') (ι₁ ≫ K₁) := by
    refine hp'.areNaturallyEquivalent_of_over K₁ (hR'.hom_ext ?_ ?_) rfl ?_
    · simp [K₁, φ', ψ']
    · simp [K₁, φ', ψ', h₁₀, SSet.ι₀_comp_assoc]
    · simp [K₁, φ', ψ']
  have e₂ : AreNaturallyEquivalent (𝟙 R') (ι₁ ≫ K₁) := by
    refine hp'.areNaturallyEquivalent_of_over K₂ (hR'.hom_ext ?_ ?_) (hR'.hom_ext ?_ ?_) ?_
    · simp [K₂]
    · simp [K₂, h₂₀, SSet.ι₀_comp_assoc]
    · simp [K₁, K₂]
    · simp [K₁, K₂, h₁₁, h₂₁, SSet.ι₁_comp_assoc]
    · simp [K₂]
  exact ⟨φ', ψ', ⟨inferInstance, inferInstance, φ', e₂.trans e₁.symm, e₀⟩, e₀⟩

/-- The slice of a map over a vertex has the colimits of the source that the map preserves. -/
theorem hasColimitsOfShape_comma (f : C ⟶ D) (d : D _⦋0⦌) (hC : HasColimitsOfShape K C)
    (hf : PreservesColimitsOfShape K f) : HasColimitsOfShape K (comma f d) := by
  have hR' := IsPullback.of_hasPullback f
    (altSliceOver.forget (SSet.yonedaEquiv.symm d : Δ[0] ⟶ D))
  obtain ⟨ψ, e, hψ, ⟨H₀, h₀₀, h₀₁, hH₀⟩, ⟨H₁, h₁₀, h₁₁, hH₁⟩, ⟨H₂, h₂₀, h₂₁, hH₂⟩⟩ :=
    altSliceOver.exists_inverse_ofSlim d
  obtain ⟨φ', ψ', hψ', e₀⟩ := exists_isEquivalence_baseChange
    (baseChange.isPullback f (overVertex.forget d)) hR' (isRightFibration_overVertex_forget d)
    (isRightFibration_altSliceOver_forget d) (altSliceOver.ofSlim d)
    (altSliceOver.ofSlim_forget d) ψ hψ H₀ h₀₀ h₀₁
    (by rw [hH₀, Category.assoc (altSliceOver.ofSlim d), hψ, altSliceOver.ofSlim_forget])
    H₁ h₁₀ h₁₁ (by rw [hH₁, Category.assoc ψ, altSliceOver.ofSlim_forget, hψ])
    H₂ h₂₀ h₂₁ (by rw [hH₂, Category.id_comp])
  have := hψ'.1
  have := hψ'.2.1
  intro p
  obtain ⟨h, x, h₀, hh⟩ := hasColimitsOfShape_of_isPullback hR' hC hf (p ≫ φ')
  obtain ⟨h', x', h₀', hh', -⟩ := ((hψ'.isColimitCocone_comp_iff hh.choose).2
    hh).exists_of_areNaturallyEquivalent (p' := p) (by
      rw [reassoc_of% h₀]
      simpa using e₀.comp_left p)
  exact ⟨h', x', h₀', hh'⟩

/-- The slice over a vertex of a map which preserves finite coproducts, out of a quasicategory
with finite coproducts, is sifted. -/
theorem isSifted_comma (f : C ⟶ D) (hC : HasFiniteCoproducts C)
    (hf : PreservesFiniteCoproducts f) (d : D _⦋0⦌) : IsSifted (comma f d) := by
  have := ((isRightFibration_overVertex_forget d).of_isPullback
    (baseChange.isPullback f (overVertex.forget d)).flip).innerFibration
  have : Quasicategory (comma f d) := quasicategory_of_innerFibration (commaProj f d)
  obtain ⟨_, _⟩ := finite_sset (PEmpty.{u + 1})
  obtain ⟨_, _⟩ := finite_sset (ULift.{u} Bool)
  obtain ⟨-, e, -, -⟩ := hasColimitsOfShape_comma f d (hC.hasColimitsOfShape _)
    (hf.preservesColimitsOfShape _) (DiscreteDiagram.hom (PEmpty.elim : PEmpty.{u + 1} → _))
  exact isSifted_of_hasColimitsOfShape_pair ⟨e⟩
    (hasColimitsOfShape_comma f d (hC.hasColimitsOfShape _) (hf.preservesColimitsOfShape _))

end InfinityCat

end
