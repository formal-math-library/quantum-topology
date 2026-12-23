/-
The mapping cylinder of a map of a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.UniqueBraid
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.BentTurns
import Canon.Lemmas.FurtherTheory.RTDefect.RegionProductUnique

/-!
# The mapping cylinder of a map of a decorated sphere

A map of a decorated sphere has several ribbon braids.  They all have the same mapping cylinder on
the states of the sphere.

## Main results

* `DefectTQFT.RTDefect.HasRibbonBraid.cylinderMap_eq`
-/

open CategoryTheory MonoidalCategory TensorCat
open Braid (BraidGroup)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

open MappingCylinder

section Push

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  [RightRigidCategory B] {θ : 𝟭 B ≅ 𝟭 B}

/-- Two braids that act alike on a sphere act alike on its states, after the turns. -/
theorem IsPush.comp_rowTurns_braidMor (hθ : IsRibbon θ) {n : ℕ} {β β' : BraidGroup n}
    {e : Fin n → ℤ} (he : IsPush (β'⁻¹ * β) e) (V : Fin n → B)
    (hβ : ∀ i, V (BraidGroup.toPerm n β i) = V i) (hβ' : ∀ i, V (BraidGroup.toPerm n β' i) = V i)
    (u : 𝟙_ B ⟶ Anyon.chargeObj V) :
    (u ≫ rowTurns θ V (-e)) ≫ Anyon.braidMor β V V hβ = u ≫ Anyon.braidMor β' V V hβ' := by
  have hδ (i) : V (BraidGroup.toPerm n (β'⁻¹ * β) i) = V i := by rw [he.1, Equiv.Perm.one_apply]
  rw [Anyon.braidMor_congr (mul_inv_cancel_left β' β).symm V V,
    Anyon.braidMor_mul β' (β'⁻¹ * β) V V V hδ hβ', ← Category.assoc, he.comp_braidMor hθ V hδ,
    Category.assoc u, ← rowTurns_add, neg_add_cancel, rowTurns_zero, Category.comp_id]

end Push

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- **The mapping cylinder of a map** of a decorated sphere does not depend on the ribbon braid. -/
theorem HasRibbonBraid.cylinderMap_eq (hθ : IsRibbon (regionProduct E d.regions).twist)
    {f : d.sphere.Space ≃ₜ d.sphere.Space} {β β' : BraidGroup (size d.marks)}
    {π π' : Equiv.Perm (Puncture d.marks)} {r r' : Puncture d.marks → ℤ}
    (H : HasRibbonBraid h f β π r) (H' : HasRibbonBraid h f β' π' r')
    {ρ ρ' : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj}
    (hρ : ∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i))
    (hρ' : ∀ b i, (d.strand b i).IsTurn (r' ⟨b, i⟩) (ρ' b i))
    (hβ : ∀ i, ends d (BraidGroup.toPerm _ β i) = ends d i)
    (hβ' : ∀ i, ends d (BraidGroup.toPerm _ β' i) = ends d i) :
    cylinderMap hβ ρ = cylinderMap hβ' ρ' := by
  obtain ⟨e, he, hr⟩ := H.exists_isPush H'
  let τ := (regionProduct E d.regions).twist
  have hρe (b i) : ρ b i = ρ' b i ≪≫
      fullTurns τ (if b then -e (place ⟨b, i⟩) else e (place ⟨b, i⟩)) _ :=
    (hρ b i).eq_trans_fullTurns (hρ' b i) fun hw => by
      have hl := (d.isPuncture b i).label_ends.length_eq
      rw [← hl]
      exact hr ⟨b, i⟩ fun h₀ => hw (List.length_eq_zero_iff.1 (hl ▸ List.length_eq_zero_iff.2 h₀))
  have h₀ : orderedTensorHom (fun i => (ρ false i).inv) =
      orderedTensorHom (fun i => (fullTurns τ (-e (place ⟨false, i⟩)) _).hom) ≫
        orderedTensorHom fun i => (ρ' false i).inv := by
    rw [← FurtherTheory.RTDefect.orderedTensorHom_comp]
    refine congrArg orderedTensorHom (funext fun i => ?_)
    rw [hρe, fullTurns_neg]
    rfl
  have h₁ : orderedTensorHom (fun i => (ρ true i).hom) =
      orderedTensorHom (fun i => (ρ' true i).hom) ≫
        orderedTensorHom fun i => (fullTurns τ (-e (place ⟨true, i⟩)) _).hom := by
    rw [← FurtherTheory.RTDefect.orderedTensorHom_comp]
    exact congrArg orderedTensorHom (funext fun i => congrArg Iso.hom (hρe true i))
  refine funext fun u => congrArg (equatorEquiv d).symm ?_
  have h₂ := equatorEquiv_fullTurns hθ (-e) (orderedTensorHom (fun i => (ρ' false i).inv) ≫ u ≫
    orderedTensorHom fun i => (ρ' true i).hom)
  refine Eq.trans ?_ (he.comp_rowTurns_braidMor hθ (fun i => endObj StrandLabel.obj (ends d i))
    (fun i => congrArg _ (hβ i)) (fun i => congrArg _ (hβ' i)) _)
  rw [← h₂, h₀, h₁]
  simp only [Category.assoc]
  rfl

end DefectTQFT.RTDefect

end
