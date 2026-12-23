/-
The row of segments and the product of their pipes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.Crossing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.Product

/-!
# The strands at the slots and the product of the pipes in `C_A`

The projections of products in `C_A` make the forgetful functor lax monoidal, so the strands at
the slots map to the product of their pipes.  At two neighbouring slots the four flips of
crossing pipes become the crossing of the two slots in `C_A`.

## Main definitions

* `FieldTheoryResults.Orbifold.slotsProj`, `slotsIncl`: the product at the slots as a part of the objects.

## Main results

* `FieldTheoryResults.Orbifold.slotsProj_natural`, `slotsIncl_proj`: naturality, a section.
* `FieldTheoryResults.Orbifold.slotsMap_slotsProj_slotCross`: exchanges become crossings in `C_A`.
* `FieldTheoryResults.Orbifold.stripCross_slotsProj`: so do the four flips of two pipes.
-/

open CategoryTheory MonoidalCategory MonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open Braid.BraidGroup (adjSwap)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.laxForget

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} [IsIdempotentComplete C]

/-- **The projection of the objects at the slots onto their product in `C_A`.** -/
def slotsProj {n : ℕ} (P : Fin n → D.CrossingObject) :
    slotsObj (fun s => (P s).X) ⟶ (slotsObj P).X :=
  slotsμ (CrossingObject.forget D) P

/-- **It is natural.** -/
theorem slotsProj_natural {n : ℕ} {P Q : Fin n → D.CrossingObject} (f : ∀ s, P s ⟶ Q s) :
    slotsMap (fun s => (f s).1) ≫ slotsProj Q = slotsProj P ≫ (slotsMap f).1 :=
  slotsμ_natural (CrossingObject.forget D) f

/-- The projection of one more slot. -/
theorem slotsProj_succ {n : ℕ} (P : Fin (n + 1) → D.CrossingObject) :
    slotsProj P = (P 0).X ◁ slotsProj (fun s => P s.succ) ≫ pairProj _ _ :=
  rfl

/-- The inclusion of the product in the objects at the slots. -/
def slotsIncl : ∀ {n : ℕ} (P : Fin (n + 1) → D.CrossingObject),
    (slotsObj P).X ⟶ slotsObj (fun s => (P s).X)
  | 0, P => (ρ_ (P 0)).hom.1 ≫ (ρ_ (P 0).X).inv
  | _ + 1, P => pairIncl (P 0) _ ≫ (P 0).X ◁ slotsIncl fun s => P s.succ

/-- **It is a section of the projection.** -/
theorem slotsIncl_proj : ∀ {n : ℕ} (P : Fin (n + 1) → D.CrossingObject),
    slotsIncl P ≫ slotsProj P = 𝟙 _
  | 0, P => by
    have e : (ρ_ (P 0).X).inv ≫ (P 0).X ◁ η[D.A] ≫ pairProj (P 0) D.unitObject =
        (ρ_ (P 0)).inv.1 := by
      have h : ((ρ_ (P 0).X).inv ≫ (P 0).X ◁ η[D.A] ≫ pairProj (P 0) D.unitObject) ≫
          (ρ_ (P 0)).hom.1 = 𝟙 _ :=
        (Category.assoc ..).trans ((congrArg ((ρ_ (P 0).X).inv ≫ ·) ((Category.assoc ..).trans
          ((congrArg ((P 0).X ◁ η[D.A] ≫ ·) (pairProj_rightUnitor (P 0))).trans
            (P 0).bimodule.actRight_one))).trans (ρ_ (P 0).X).inv_hom_id)
      calc
        _ = ((ρ_ (P 0).X).inv ≫ (P 0).X ◁ η[D.A] ≫ pairProj (P 0) D.unitObject) ≫
            ((ρ_ (P 0)).hom ≫ (ρ_ (P 0)).inv).1 := by
          rw [Iso.hom_inv_id]; exact (Category.comp_id _).symm
        _ = _ := by
          rw [comp_fst, ← Category.assoc, h]; exact Category.id_comp _
    change ((ρ_ (P 0)).hom.1 ≫ (ρ_ (P 0).X).inv) ≫
      (P 0).X ◁ η[D.A] ≫ pairProj (P 0) D.unitObject = 𝟙 _
    rw [Category.assoc, e]
    exact congrArg Subtype.val (ρ_ (P 0)).hom_inv_id
  | _ + 1, P => by
    refine (Category.assoc ..).trans ?_
    rw [slotsProj_succ, ← MonoidalCategory.whiskerLeft_comp_assoc, slotsIncl_proj,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact pairIncl_proj _ _

/-- **An exchange of strands that becomes the braiding of two objects becomes their crossing at
the slots of `C_A`.** -/
theorem slotsMap_slotsProj_slotCross {n : ℕ} (i : Fin (n - 1)) (e : Bool)
    {P : Fin n → D.CrossingObject} {M : Fin n → C} (π ρ : ∀ s, M s ⟶ (P s).X)
    (hr : ∀ s : Fin n, (s : ℕ) ≠ i → (s : ℕ) ≠ i + 1 → ρ s = π s)
    (g : M ⟨i + 1, by omega⟩ ⊗ M ⟨i, by omega⟩ ⟶ M ⟨i, by omega⟩ ⊗ M ⟨i + 1, by omega⟩)
    (hg : (ρ _ ⊗ₘ ρ _) ≫ pairProj (P ⟨i + 1, by omega⟩) (P ⟨i, by omega⟩) ≫
      (cross e (P ⟨i + 1, by omega⟩) (P ⟨i, by omega⟩)).1 =
        g ≫ (π _ ⊗ₘ π _) ≫ pairProj _ _) :
    slotsMap (fun s => ρ (adjSwap n i s)) ≫ slotsProj (fun s => P (adjSwap n i s)) ≫
        (slotCross i e (a := P) fun _ => rfl).1 =
      slotExchange i g (b := fun s => M (adjSwap n i s)) (fun _ => rfl) ≫ slotsMap π ≫
        slotsProj P :=
  slotsMap_slotsμ_slotCross (CrossingObject.forget D) i e (fun _ => rfl) (fun _ => rfl) π ρ
    (fun s => ρ (adjSwap n i s)) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) hr
    g hg

/-- **The four flips of two neighbouring pipes are their crossing at the slots**, the left one in
front. -/
theorem stripCross_slotsProj {n : ℕ} (i : Fin (n - 1)) (S : Fin n → C)
    (π ρ : ∀ s, pipeStrands D (S s) ⟶ (pipeObject D (S s)).X)
    (hr : ∀ s : Fin n, (s : ℕ) ≠ i → (s : ℕ) ≠ i + 1 → ρ s = π s)
    (hρ₁ : ρ ⟨i + 1, by omega⟩ = outerProj D _) (hρ₀ : ρ ⟨i, by omega⟩ = pipeProj D _)
    (hπ₀ : π ⟨i, by omega⟩ = pipeProj D _) (hπ₁ : π ⟨i + 1, by omega⟩ = outerProj D _) :
    slotsMap (fun s => ρ (adjSwap n i s)) ≫
        slotsProj (fun s => pipeObject D (S (adjSwap n i s))) ≫
          (slotCross i true (a := fun s => pipeObject D (S s)) fun _ => rfl).1 =
      slotExchange i (stripCross D (S ⟨i + 1, by omega⟩) (S ⟨i, by omega⟩))
          (b := fun s => pipeStrands D (S (adjSwap n i s))) (fun _ => rfl) ≫
        slotsMap π ≫ slotsProj (fun s => pipeObject D (S s)) := by
  refine slotsMap_slotsProj_slotCross i true (P := fun s => pipeObject D (S s)) π ρ hr _ ?_
  rw [hρ₁, hρ₀, hπ₀, hπ₁]
  exact (stripCross_pairProj_pairBraiding D _ _).trans (Category.assoc ..)

end FieldTheoryResults.Orbifold

end
