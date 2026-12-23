/-
Disjoint union of open–closed surfaces as a symmetric monoidal structure on chains.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Strict
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedDifferential

/-!
# Disjoint union of open–closed surfaces

Disjoint union makes the category of chains on the moduli spaces of surfaces with open and closed
boundaries symmetric monoidal.

## Main definitions

* `FurtherNotions.OpenClosedModuli.OpenClosedChains.disjointUnion`: the symmetric monoidal structure.
-/

open CategoryTheory ChainFactorization ChainDGCategory DGSymmetricMonoidalCategory
open StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenClosedChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The isomorphism that an identification of boundaries gives: its strips and annuli. -/
abbrev thinIso {X Y : OpenClosedChains K d L} (e : BoundaryIso X.boundary Y.boundary) : X ≅ Y where
  hom := thin K d e
  inv := thin K d e.symm
  hom_inv_id := comp_thin_symm e
  inv_hom_id := comp_thin_symm e.symm

theorem chain_thinIso {X Y : OpenClosedChains K d L} (e : BoundaryIso X.boundary Y.boundary) :
    chain (thinIso e).hom = thin K d e := by
  dsimp only [thinIso]
  rfl

/-- The fields of disjoint union that concern unions, rebracketing and exchange. -/
@[implicit_reducible]
def unionStructure : DGSymmetricMonoidalCategory K (OpenClosedChains K d L) where
  tensorObj X Y := ⟨X.boundary.union Y.boundary⟩
  tensorHom {X X' Y Y'} :=
    OpenClosedModuli.union K d X.boundary X'.boundary Y.boundary Y'.boundary
  tensorHom_mem := union_mem
  d_tensorHom g hf := boundary_union (K := K) (d := d) hf g
  tensorHom_id X Y := union_thin_refl K d X.boundary Y.boundary
  tensorHom_comp f' g _ hf hg' := comp_union (K := K) (d := d) f' g hf hg'
  associator X Y Z := thinIso (.assoc X.boundary Y.boundary Z.boundary)
  associator_mem _ _ _ := ⟨thin_mem _, boundary_thin _⟩
  associator_naturality f g h := by
    dsimp only [thinIso]
    exact comp_union_assoc (K := K) (d := d) f g h
  braiding X Y := thinIso (.swap X.boundary Y.boundary)
  braiding_mem _ _ := ⟨thin_mem _, boundary_thin _⟩
  braiding_naturality hf hg := by
    dsimp only [thinIso]
    exact comp_union_swap (K := K) (d := d) hf hg
  pentagon W X Y Z := by
    dsimp only [thinIso]
    exact comp_thin_assoc K d W.boundary X.boundary Y.boundary Z.boundary
  hexagon X Y Z := by
    dsimp only [thinIso]
    exact comp_thin_assoc_swap K d X.boundary Y.boundary Z.boundary
  symmetry X Y := by
    dsimp only [thinIso]
    exact comp_thin_swap K d X.boundary Y.boundary

/-- Strips and annuli that keep every position are the identity. -/
theorem thinIso_eq_eqToHom {X Y : OpenClosedChains K d L}
    (e : BoundaryIso X.boundary Y.boundary) (hc : ∀ c, (e.closed c).val = c.val)
    (ho : ∀ o, (e.intervals o).val = o.val) : ∃ h : X = Y, (thinIso e).hom = eqToHom h := by
  obtain ⟨α⟩ := X
  obtain ⟨β⟩ := Y
  obtain rfl : α = β := OpenClosed.boundary_eq e hc ho
  refine ⟨rfl, ?_⟩
  obtain rfl : e = BoundaryIso.refl α := BoundaryIso.ext_apply hc ho
  rfl

section Strict

attribute [local instance] unionStructure

theorem associator_eq_eqToHom (X Y Z : OpenClosedChains K d L) :
    ∃ h : tensorObj (R := K) (tensorObj (R := K) X Y) Z =
        tensorObj (R := K) X (tensorObj (R := K) Y Z),
      (associator (R := K) X Y Z).hom = eqToHom h :=
  thinIso_eq_eqToHom (X := tensorObj (R := K) (tensorObj (R := K) X Y) Z)
    (Y := tensorObj (R := K) X (tensorObj (R := K) Y Z))
    (BoundaryIso.assoc X.boundary Y.boundary Z.boundary) (fun _ => rfl) fun _ => rfl

theorem unitLeft_eq_eqToHom (X : OpenClosedChains K d L) :
    ∃ h : tensorObj (R := K) ⟨(OpenBoundary.empty L).1⟩ X = X,
      (thinIso (X := tensorObj (R := K) ⟨(OpenBoundary.empty L).1⟩ X) (Y := X)
        (emptyUnion X.boundary)).hom = eqToHom h :=
  thinIso_eq_eqToHom _ (fun _ => rfl) fun _ => rfl

theorem braiding_empty_eq_eqToHom (X : OpenClosedChains K d L) :
    ∃ h : tensorObj (R := K) X ⟨(OpenBoundary.empty L).1⟩ =
        tensorObj (R := K) ⟨(OpenBoundary.empty L).1⟩ X,
      (braiding (R := K) X ⟨(OpenBoundary.empty L).1⟩).hom = eqToHom h :=
  thinIso_eq_eqToHom (X := tensorObj (R := K) X ⟨(OpenBoundary.empty L).1⟩)
    (Y := tensorObj (R := K) ⟨(OpenBoundary.empty L).1⟩ X)
    (BoundaryIso.swap X.boundary (OpenBoundary.empty L).1)
    (OpenClosed.swap_empty_val (K := K) (d := d) ⟨X.boundary⟩).1
    (OpenClosed.swap_empty_val (K := K) (d := d) ⟨X.boundary⟩).2

/-- The union of the empty surface with a surface is that surface. -/
theorem tensorHom_empty_left {X Y : OpenClosedChains K d L} (f : X ⟶ Y) :
    tensorHom (R := K) (𝟙 (⟨(OpenBoundary.empty L).1⟩ : OpenClosedChains K d L)) f ≫
        eqToHom (unitLeft_eq_eqToHom Y).fst = eqToHom (unitLeft_eq_eqToHom X).fst ≫ f := by
  rw [← (unitLeft_eq_eqToHom Y).snd, ← (unitLeft_eq_eqToHom X).snd]
  dsimp only [thinIso]
  exact comp_union_empty f

/-- The union of a surface with the empty surface is that surface. -/
theorem tensorHom_empty_right {X Y : OpenClosedChains K d L} (f : X ⟶ Y) :
    tensorHom (R := K) f (𝟙 (⟨(OpenBoundary.empty L).1⟩ : OpenClosedChains K d L)) ≫
        eqToHom ((braiding_empty_eq_eqToHom Y).fst.trans (unitLeft_eq_eqToHom Y).fst) =
      eqToHom ((braiding_empty_eq_eqToHom X).fst.trans (unitLeft_eq_eqToHom X).fst) ≫ f := by
  induction f using DirectSum.Decomposition.inductionOn
      (ChainDGCategory.homDeg (R := K) X Y) with
  | zero => simp
  | @homogeneous p f =>
    have h := braiding_naturality (R := K) f.2
      (ChainDGCategory.id_mem (R := K) (⟨(OpenBoundary.empty L).1⟩ : OpenClosedChains K d L))
    rw [mul_zero, Int.negOnePow_zero, one_smul, (braiding_empty_eq_eqToHom X).snd,
      (braiding_empty_eq_eqToHom Y).snd] at h
    rw [← eqToHom_trans (braiding_empty_eq_eqToHom Y).fst (unitLeft_eq_eqToHom Y).fst,
      ← Category.assoc, h, Category.assoc, tensorHom_empty_left, ← Category.assoc, eqToHom_trans]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp,
      Preadditive.comp_add, hf, hg]

end Strict

/-- The category of chains is symmetric monoidal under disjoint union of boundary types and of
surfaces, strictly so, with the empty boundary type as unit. With it the category is
quasi-isomorphic to the cellular category of open–closed surfaces, as a differential graded
symmetric monoidal category, by theorem
`FurtherNotions.OpenClosedModuli.quasiIsomorphic_openClosedChains`.

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.19
Convention: the orientation of a union has the outgoing circles and determinant lines in the order of `category`, so the second surface comes first in the determinant lines of the source. -/
instance disjointUnion : StrictUnitalDGSymmetricMonoidalCategory K (OpenClosedChains K d L) where
  toDGSymmetricMonoidalCategory := unionStructure
  tensor_assoc X Y Z := (associator_eq_eqToHom X Y Z).fst
  associator_eq X Y Z := (associator_eq_eqToHom X Y Z).snd
  unit := ⟨(OpenBoundary.empty L).1⟩
  unit_tensor X := (unitLeft_eq_eqToHom X).fst
  tensor_unit X := (braiding_empty_eq_eqToHom X).fst.trans (unitLeft_eq_eqToHom X).fst
  unit_tensorHom f := tensorHom_empty_left f
  tensorHom_unit f := tensorHom_empty_right f
  braiding_unit X := (braiding_empty_eq_eqToHom X).snd

theorem chain_tensorHom {X X' Y Y' : OpenClosedChains K d L} (f : X ⟶ X') (g : Y ⟶ Y') :
    chain (tensorHom (R := K) f g) = OpenClosedModuli.union K d _ _ _ _ (chain f) (chain g) := rfl

theorem chain_associator (X Y Z : OpenClosedChains K d L) :
    chain (associator (R := K) X Y Z).hom = thin K d (.assoc X.boundary Y.boundary Z.boundary) :=
  chain_thinIso _

theorem chain_braiding (X Y : OpenClosedChains K d L) :
    chain (braiding (R := K) X Y).hom = thin K d (.swap X.boundary Y.boundary) :=
  chain_thinIso _

end FurtherNotions.OpenClosedModuli.OpenClosedChains

end
