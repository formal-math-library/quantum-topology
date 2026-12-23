/-
The smooth 3-sphere with a spherical wall as a defect cobordism.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWall
import Canon.Lemmas.DefectTQFT.RTDefect.OrderingSwap
import Canon.Lemmas.DefectTQFT.RTDefect.SuspensionSphere
import Canon.Lemmas.Bordism.ClosedBordism

/-!
# The smooth sphere with a spherical wall

The round 3-sphere, triangulated by the radial image of the suspension of a tetrahedral 2-sphere,
realises the sphere with a wall and the one without, so both are defect cobordisms of every
weight; the wall is the equator.

## Main definitions

* `DefectTQFT.RTDefect.wallCobordism hx n`, `DefectTQFT.RTDefect.plainCobordism x r n`.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The simplices of the suspension, by the names of their vertices. -/
theorem suspension_faces : ∀ s : Finset (Fin 6),
    (s.Nonempty ∧ ¬ ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ s ∧ ¬ ({4, 5} : Finset (Fin 6)) ⊆ s) ↔
      (s.image fun a : Fin 6 => 2 * (a : ℕ)).Nonempty ∧
      (s.image fun a : Fin 6 => 2 * (a : ℕ)) ⊆ ({0, 2, 4, 6, 8, 10} : Finset ℕ) ∧
      ¬ ({0, 2, 4, 6} : Finset ℕ) ⊆ (s.image fun a : Fin 6 => 2 * (a : ℕ)) ∧
      ¬ ({8, 10} : Finset ℕ) ⊆ (s.image fun a : Fin 6 => 2 * (a : ℕ)) := by
  decide +kernel

/-- The signs of its tetrahedra. -/
theorem suspension_signs : ∀ a : Fin 4 → Fin 6,
    (a 0).val < (a 1).val → (a 1).val < (a 2).val → (a 2).val < (a 3).val →
    univ.image a ∈ SuspensionSphere.complex.faces →
      (univ.image fun j => 2 * (a j : ℕ)).card = 4 ∧
      ((0 < SuspensionSphere.coordDet a ∧ shadeSign (univ.image fun j => 2 * (a j : ℕ)) = 1) ∨
        (0 < SuspensionSphere.coordDet (a ∘ Equiv.swap 2 3) ∧
          shadeSign (univ.image fun j => 2 * (a j : ℕ)) = -1)) := by
  simp only [SuspensionSphere.coordDet, shadeSign, SuspensionSphere.complex, Set.mem_ofPred_eq]
  decide +kernel

/-- The names of a listed simplex. -/
theorem suspension_image (a : Fin 4 → Fin 6) (h : univ.image a ∈ SuspensionSphere.complex.faces) :
    (univ.image fun j => 2 * (a j : ℕ)).Nonempty ∧
      (univ.image fun j => 2 * (a j : ℕ)) ⊆ ({0, 2, 4, 6, 8, 10} : Finset ℕ) ∧
      ¬ ({0, 2, 4, 6} : Finset ℕ) ⊆ (univ.image fun j => 2 * (a j : ℕ)) ∧
      ¬ ({8, 10} : Finset ℕ) ⊆ (univ.image fun j => 2 * (a j : ℕ)) := by
  have h' := (suspension_faces (univ.image a)).1 h
  rwa [image_image] at h'

/-- The simplices of the shaded sphere. -/
theorem mem_faces_shadedSphere {divided : Bool} {s : Finset ℕ} :
    s ∈ (shadedSphere divided).faces ↔ s.Nonempty ∧ s ⊆ ({0, 2, 4, 6, 8, 10} : Finset ℕ) ∧
      ¬ ({0, 2, 4, 6} : Finset ℕ) ⊆ s ∧ ¬ ({8, 10} : Finset ℕ) ⊆ s := by
  rw [mem_faces]
  change (shadeOf divided s).isSome = true ↔ _
  simp only [shadeOf]
  split_ifs with h <;> simp [h]

/-- The radial triangulation, on the carrier of the sphere as a bordism. -/
abbrev sphereTriangulationB : TriangulationB (BordismB.sphere 2).carrier :=
  SuspensionSphere.triangulation

/-- The radial triangulation of the sphere realises the shaded sphere. -/
theorem isRealisation_shadedSphere {D : DefectData.{u} 3} (divided : Bool)
    (f : ∀ i, Shade i → D.Label i) :
    IsRealisation ((shadedSphere divided).mapLabel f) sphereTriangulationB
      (fun a => 2 * (a : ℕ)) (BordismB.sphere 2).orientation 3 := by
  refine ⟨SuspensionSphere.isRadial.isOfClass_triangulation, fun a b h => Fin.ext ?_, fun s => ?_,
    fun t ht => ?_, fun a ha hs => ?_⟩
  · exact Nat.eq_of_mul_eq_mul_left two_pos h
  · rw [faces_mapLabel, mem_faces_shadedSphere]
    exact suspension_faces s
  · rw [faces_mapLabel, mem_faces_shadedSphere] at ht
    intro w hw
    have h6 := ht.2.1 (mem_coe.1 hw)
    simp only [mem_insert, mem_singleton] at h6
    exact ⟨⟨w / 2, show w / 2 < 6 by omega⟩, by show 2 * (w / 2) = w; omega⟩
  · have hlt : ∀ i j : Fin 4, i < j → (a i).val < (a j).val := fun i j h =>
      Nat.lt_of_mul_lt_mul_left (ha h)
    obtain ⟨hcard, hsign⟩ := suspension_signs a (hlt 0 1 (by decide))
      (hlt 1 2 (by decide)) (hlt 2 3 (by decide)) hs
    have hinj : Function.Injective a := fun i j h => ha.injective (congrArg (fun z => 2 * z.val) h)
    have hf : (univ.image fun j => 2 * (a j : ℕ)) ∈ (shadedSphere divided).faces :=
      mem_faces_shadedSphere.2 (suspension_image a hs)
    have htop : (shadedSphere divided).IsTop (univ.image fun j => 2 * (a j : ℕ)) := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
      refine ⟨x, hx, ?_⟩
      exact le_antisymm ((shadedSphere divided).card_le hx)
        ((Nat.succ_le_of_lt x.1.isLt).trans (Nat.le_of_eq hcard.symm))
    have horient : ((shadedSphere divided).mapLabel f).orient
        (univ.image fun j => 2 * (a j : ℕ)) = shadeSign (univ.image fun j => 2 * (a j : ℕ)) :=
      ((hasSigns_shadedSphere divided).mapLabel f) _ ((isTop_mapLabel f).2 htop)
    have hpos : ∀ {s : Fin 4 → Fin 6}, Function.Injective s →
        univ.image s ∈ SuspensionSphere.complex.faces → 0 < SuspensionSphere.coordDet s →
        sphereTriangulationB.IsPositiveOrdering (BordismB.sphere 2).orientation s :=
      fun hs hf hd => SuspensionSphere.isRadial.isPositiveOrdering hs hf
        (by rw [SuspensionSphere.det_vertex_comp]; exact_mod_cast hd)
    change HasSimplexSign _ _ a (((shadedSphere divided).mapLabel f).orient
      (univ.image fun j => 2 * (a j : ℕ)))
    rw [horient]
    unfold HasSimplexSign
    rcases hsign with ⟨hd, he⟩ | ⟨hd, he⟩
    · rw [show shadeSign _ = (1 : ℤˣ) from he, if_pos rfl]
      exact hpos hinj hs hd
    · rw [show shadeSign _ = (-1 : ℤˣ) from he, if_neg (by decide)]
      refine isPositiveOrdering_neg_of_comp_swap (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
        (hpos (hinj.comp (Equiv.injective _)) ?_ hd)
      have e : univ.image (a ∘ Equiv.swap 2 3) = univ.image a := by
        rw [← image_image, image_univ_equiv]
      exact e ▸ hs

variable {D : DefectData.{u} 3}

/-- The smooth sphere with a decorated sphere, as a defect cobordism of weight `n`. -/
def shadedCobordism (divided : Bool) (f : ∀ i, Shade i → D.Label i)
    (P : DefectBordism (emptyDefectObj D) (emptyDefectObj D))
    (hP : P.complex = (shadedSphere divided).mapLabel f) (n : ℤ) :
    DefectCobordism (emptyDefectSurface D) (emptyDefectSurface D) where
  toExtendedBordismB := ⟨BordismB.sphere 2, n⟩
  shape := P
  triangulation := sphereTriangulationB
  vertex a := 2 * (a : ℕ)
  isRealisation := by
    rw [show P.complex = _ from hP]
    exact isRealisation_shadedSphere divided f
  in_compat y := (BordismB.ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim
  out_compat y := (BordismB.ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim

/-- The 3-sphere with the wall `x`, as a defect cobordism of weight `n`. -/
def wallCobordism {x : D.Label 2} {a b : D.Label 3}
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) (n : ℤ) :
    DefectCobordism (emptyDefectSurface D) (emptyDefectSurface D) :=
  shadedCobordism true (shadeMap x a b) (wallBordism hx) rfl n

/-- The 3-sphere in the region `r`, as a defect cobordism of weight `n`. -/
def plainCobordism (x : D.Label 2) (r : D.Label 3) (n : ℤ) :
    DefectCobordism (emptyDefectSurface D) (emptyDefectSurface D) :=
  shadedCobordism false (shadeMap x r r) (plainBordism x r) rfl n

end DefectTQFT.RTDefect

end
