import Canon.BarNatan.FourTubeRelation
import Canon.BarNatan.Cob3.Sanity
import Canon.Lemmas.BarNatan.FreeSpan

/-!
# Tests for the relation `4Tu`

The relation `4Tu` relates the sum of the cobordisms with a tube on the disks `0, 1` and on the
disks `2, 3` to the sum of those with a tube on the disks `0, 2` and on the disks `1, 3`.  For
two disks with two holes each this is the neck cutting relation: a handle on the first disk
plus a handle on the second is related to twice the tube between them; the same holds between
two curtains over the arcs of a smoothing with boundary points.  For a tube and two surfaces of
genus one, three components that carry the four disks, twice two tori is related to three tori
plus a surface of genus two beside a sphere.  Related combinations have the same sum of
coefficients; hence no cobordism is related to zero and the torus is not related to twice the
empty cobordism, so the relations `S` and `T` do not follow from `4Tu`.  The relation is an
equivalence relation compatible with sums and with cobordisms placed atop, it is contained in
the local relations that define `Cob3l k`, where related combinations become equal, and
Khovanov's matrices do not tell related combinations apart.
-/

namespace BarNatan

namespace FourTubeRelationSanity

open CategoryTheory Cob3Sanity

variable {k : ℕ} {O O' P' : Smoothing k}

/-- The relation `4Tu`: tubes on the disks `0, 1` and on the disks `2, 3` add up to tubes on
the disks `0, 2` and on the disks `1, 3`. -/
theorem fourTubeRel_tube (D : Cobordism (O.addLoops 4) O') :
    fourTubeRel
      (Cob3.freeMk ((Cobordism.tube O 0 1).comp D) + Cob3.freeMk ((Cobordism.tube O 2 3).comp D))
      (Cob3.freeMk ((Cobordism.tube O 0 2).comp D) +
        Cob3.freeMk ((Cobordism.tube O 1 3).comp D)) :=
  AddSubgroup.subset_closure ⟨D, rfl⟩

/-- The relation `4Tu` is an equivalence relation. -/
theorem fourTubeRel_equivalence : Equivalence (fourTubeRel (O := O) (O' := O')) where
  refl f := by
    unfold fourTubeRel
    rw [sub_self]
    exact zero_mem _
  symm h := by
    have h1 := neg_mem h
    rwa [neg_sub] at h1
  trans h h' := by
    have h1 := add_mem h h'
    rwa [sub_add_sub_cancel] at h1

/-- The relation `4Tu` is compatible with sums. -/
theorem fourTubeRel_add {f₁ f₂ g₁ g₂ : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hf : fourTubeRel f₁ f₂)
    (hg : fourTubeRel g₁ g₂) : fourTubeRel (f₁ + g₁) (f₂ + g₂) := by
  have h := add_mem hf hg
  rwa [sub_add_sub_comm] at h

/-- The relation `4Tu` is compatible with cobordisms placed atop: the four disks of a cobordism
are four disks of the cobordism with another one placed atop. -/
theorem fourTubeRel_comp_right (b : Cob3.freeOf O' ⟶ Cob3.freeOf P')
    {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'} (h : fourTubeRel f g) :
    fourTubeRel (f ≫ b) (g ≫ b) := by
  unfold fourTubeRel at h ⊢
  rw [← Preadditive.sub_comp]
  refine Cob3.comp_right_mem_closure ?_ b h
  rintro B y ⟨D, rfl⟩
  have hc : ∀ a b : Fin 4, Cob3.freeMk ((Cobordism.tube O a b).comp D) ≫ Cob3.freeMk B =
      Cob3.freeMk ((Cobordism.tube O a b).comp (D.comp B)) := fun a b =>
    ((Free.embedding ℤ (Cob3 k)).map_comp _ _).symm.trans
      (congrArg Cob3.freeMk (Cobordism.comp_assoc _ D B))
  refine AddSubgroup.subset_closure ⟨D.comp B, ?_⟩
  rw [Preadditive.sub_comp, Preadditive.add_comp, Preadditive.add_comp, hc, hc, hc, hc]

/-- The combination that the relation `4Tu` sets to zero is one of the combinations listed in
`localGen`, with the four terms and the signs of `fourTuTerms`. -/
theorem relator_mem_localGen (D : Cobordism (O.addLoops 4) O') :
    Cob3.freeMk ((Cobordism.tube O 0 1).comp D) + Cob3.freeMk ((Cobordism.tube O 2 3).comp D) -
      (Cob3.freeMk ((Cobordism.tube O 0 2).comp D) + Cob3.freeMk ((Cobordism.tube O 1 3).comp D))
      ∈ localGen O O' := by
  refine Or.inr (Or.inr ⟨D, ?_⟩)
  have h : (fourTuTerms.map fun t =>
      t.1 • Cob3.freeMk ((Cobordism.tube O t.2.1 t.2.2).comp D)).sum =
      (1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 0 1).comp D) +
        ((1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 2 3).comp D) +
          ((-1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 0 2).comp D) +
            ((-1 : ℤ) • Cob3.freeMk ((Cobordism.tube O 1 3).comp D) + 0))) := rfl
  rw [h, one_smul, one_smul, neg_smul, neg_smul, one_smul, one_smul, add_zero]
  abel

/-- The relation `4Tu` is one of the local relations by which `Cob3l k` is the quotient. -/
theorem localRel_of_fourTubeRel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'} (h : fourTubeRel f g) :
    localRel k f g := by
  refine AddSubgroup.closure_mono ?_ h
  rintro x ⟨D, rfl⟩
  refine ⟨O, O', 𝟙 _, _, 𝟙 _, relator_mem_localGen D, ?_⟩
  rw [Category.comp_id, Category.id_comp]

/-- Formal combinations related by `4Tu` become equal in `Cob3l k`. -/
theorem quotient_map_eq_of_fourTubeRel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : fourTubeRel f g) : (Cob3l.quotient k).map f = (Cob3l.quotient k).map g :=
  CategoryTheory.Quotient.sound (localRel k) (localRel_of_fourTubeRel h)

/-- Khovanov's topological field theory satisfies the relation `4Tu`: formal combinations
related by `4Tu` have the same matrix. -/
theorem khovanov_eq_of_fourTubeRel {O O' : Smoothing 0} {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : fourTubeRel f g) : khovanov O O' f = khovanov O O' g :=
  khovanov_eq_of_localRel f g (localRel_of_fourTubeRel h)

/-- Related combinations have the same sum of coefficients: the relation has as many cobordisms
on one side as on the other. -/
theorem weightSum_one_eq_of_fourTubeRel {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'}
    (h : fourTubeRel f g) :
    Cob3.weightSum (fun _ => (1 : ℤ)) f = Cob3.weightSum (fun _ => (1 : ℤ)) g := by
  rw [← sub_eq_zero, ← map_sub]
  refine Cob3.weightSum_eq_zero_of_mem_closure _ ?_ h
  rintro y ⟨D, rfl⟩
  rw [map_sub, map_add, map_add, Cob3.weightSum_freeMk, Cob3.weightSum_freeMk,
    Cob3.weightSum_freeMk, Cob3.weightSum_freeMk, sub_self]

/-- The relation `4Tu` sets no cobordism to zero; in particular the relation `S` does not follow
from it. -/
theorem not_fourTubeRel_freeMk_zero (C : Cobordism O O') : ¬ fourTubeRel (Cob3.freeMk C) 0 := by
  intro h
  have h1 := weightSum_one_eq_of_fourTubeRel h
  rw [Cob3.weightSum_freeMk, map_zero] at h1
  exact one_ne_zero h1

/-- The relation `T` does not follow from `4Tu`: a closed torus is not related to twice the
empty cobordism. -/
theorem not_fourTubeRel_torus_two :
    ¬ fourTubeRel (Cob3.freeMk (closedSurface 1)) (2 • 𝟙 (Cob3.freeOf (loops 0))) := by
  intro h
  have h1 := weightSum_one_eq_of_fourTubeRel h
  have h2 : Cob3.weightSum (fun _ => (1 : ℤ)) (𝟙 (Cob3.freeOf (loops 0))) = 1 :=
    Cob3.weightSum_freeMk _ (Cobordism.id (loops 0))
  rw [map_nsmul, h2, Cob3.weightSum_freeMk] at h1
  exact absurd h1 (by decide)

/-- Neck cutting, the relation `4Tu` for two disks with two holes each: a handle on the first
disk plus a handle on the second is related to twice the tube between the two loops. -/
theorem fourTubeRel_neck_cutting :
    fourTubeRel (Cob3.freeMk (twoDisks 1 0) + Cob3.freeMk (twoDisks 0 1))
      (2 • Cob3.freeMk (annulus 0)) := by
  have h := fourTubeRel_tube (twoPants 0)
  have h01 : (Cobordism.tube (loops 0) 0 1).comp (twoPants 0) = twoDisks 1 0 := by decide
  have h23 : (Cobordism.tube (loops 0) 2 3).comp (twoPants 0) = twoDisks 0 1 := by decide
  have h02 : (Cobordism.tube (loops 0) 0 2).comp (twoPants 0) = annulus 0 := by decide
  have h13 : (Cobordism.tube (loops 0) 1 3).comp (twoPants 0) = annulus 0 := by decide
  rw [h01, h23, h02, h13] at h
  rw [two_nsmul]
  exact h

/-- Neck cutting between two curtains over the arcs of a smoothing with four boundary points:
a handle on the first curtain plus a handle on the second is related to twice the two curtains
joined by a tube. -/
theorem fourTubeRel_neck_cutting_curtains :
    fourTubeRel (Cob3.freeMk (curtains 1 0) + Cob3.freeMk (curtains 0 1))
      (2 • Cob3.freeMk (connected sideways sideways 0)) := by
  have h := fourTubeRel_tube holedCurtains
  have h01 : (Cobordism.tube sideways 0 1).comp holedCurtains = curtains 1 0 := by decide
  have h23 : (Cobordism.tube sideways 2 3).comp holedCurtains = curtains 0 1 := by decide
  have h02 : (Cobordism.tube sideways 0 2).comp holedCurtains = connected sideways sideways 0 := by
    decide
  have h13 : (Cobordism.tube sideways 1 3).comp holedCurtains = connected sideways sideways 0 := by
    decide
  rw [h01, h23, h02, h13] at h
  rw [two_nsmul]
  exact h

/-- A tube bounded by the new loops `0` and `2`, and two surfaces of genus one bounded by the new
loops `1` and `3`: a closed surface with four disks removed, on three components. -/
def pieces : Cobordism ((loops 0).addLoops 4) (loops 0) :=
  ofLoops (fun x => Sum.elim (fun i => i.elim0)
    (Sum.elim (Sum.elim (fun l => l.elim0) fun j => j.val % 2 * j.val) fun l => l.elim0) x)
    fun c => if c = 0 then 0 else 1

/-- The relation `4Tu` for four disks on three components, a sphere and two tori: twice two tori
is related to three tori plus a surface of genus two beside a sphere. -/
theorem fourTubeRel_pieces :
    fourTubeRel (2 • Cob3.freeMk ((closedSurface 1).addClosed 1))
      (Cob3.freeMk (((closedSurface 1).addClosed 1).addClosed 1) +
        Cob3.freeMk ((closedSurface 2).addClosed 0)) := by
  have h := fourTubeRel_tube pieces
  have h01 : (Cobordism.tube (loops 0) 0 1).comp pieces = (closedSurface 1).addClosed 1 := by
    decide
  have h23 : (Cobordism.tube (loops 0) 2 3).comp pieces = (closedSurface 1).addClosed 1 := by
    decide
  have h02 : (Cobordism.tube (loops 0) 0 2).comp pieces =
      ((closedSurface 1).addClosed 1).addClosed 1 := by decide
  have h13 : (Cobordism.tube (loops 0) 1 3).comp pieces = (closedSurface 2).addClosed 0 := by
    decide
  rw [h01, h23, h02, h13] at h
  rw [two_nsmul]
  exact h

end FourTubeRelationSanity

end BarNatan
