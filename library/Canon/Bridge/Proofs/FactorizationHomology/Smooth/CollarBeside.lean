/-
The planes of a family beside the disc of a collar.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarJoining
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothModel
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# Planes beside the disc of a collar

Embedded planes of a surface, with one plane more, map to the family of the surface and a disc:
the first plane to the disc, the others by themselves. Forgetting the disc gives the planes,
forgetting the surface keeps the first plane, and attaching the disc along a collar gives the
attached plane with the pushed planes.

## Main definitions

* `FactorizationHomology.Bridge.besideDisc`: the morphism, continuous in the tame planes.

## Main results

* `besideDisc_fst`, `besideDisc_snd`: what it keeps of either.
* `besideDisc_attach`: attaching gives the joined planes.
-/

open CategoryTheory Topology InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op Mfld2Op

variable {M : Surface.{u} false} {r : ℕ}

/-- The member to which a plane goes. -/
def discBesideIndex : Fin (r + 1) → Fin 2 :=
  Fin.cons 1 fun _ => 0

/-- Where each plane goes: the first to the disc by the identity. -/
def discBesideComponent (g : PlanesInto M r) :
    ∀ i : Fin (r + 1), Surface.plane.{u} false ⟶ (withDisk M).2 (discBesideIndex i) :=
  Fin.cases (𝟙 _) g.1

theorem discBesideComponent_ne (g : PlanesInto M r) (i i' : Fin (r + 1)) (h : i < i')
    (x x' : (Surface.forget.{u} false).obj (Surface.plane.{u} false)) :
    (⟨discBesideIndex i, (Surface.forget false).map (discBesideComponent g i) x⟩ :
      Σ j, (Surface.forget false).obj ((withDisk M).2 j)) ≠
        ⟨discBesideIndex i', (Surface.forget false).map (discBesideComponent g i') x'⟩ := by
  induction i' using Fin.cases with
  | zero => exact absurd h (Fin.not_lt_zero i)
  | succ j' =>
    induction i using Fin.cases with
    | zero => exact Fam.sigma_mk_ne_of_fst (show (1 : Fin 2) ≠ 0 by decide) _ _
    | succ j =>
      exact Fam.sigma_mk_ne ((g.2 (Fin.succ_lt_succ_iff.1 h).ne).ne_of_mem
        (Set.mem_range_self x) (Set.mem_range_self x'))

/-- The planes with one more, to the surface and a disc. -/
def PlanesInto.besideHom (g : PlanesInto M r) : planes.{u} (r + 1) ⟶ withDisk M :=
  Fam.Hom.ofIndexed discBesideIndex (discBesideComponent g)
    (fun _ => Surface.injective_forget_false_map _) (discBesideComponent_ne g)

theorem PlanesInto.continuous_besideHom :
    Continuous fun g : PlanesInto M r => g.besideHom :=
  Fam.Hom.continuous_ofIndexed (X := planes.{u} (r + 1)) (Y := withDisk M) discBesideIndex
    (fun g : PlanesInto M r => discBesideComponent g)
    (fun _ _ => Surface.injective_forget_false_map _) discBesideComponent_ne
    fun i => Fin.cases (motive := fun i => Continuous fun g : PlanesInto M r =>
      discBesideComponent g i) continuous_const
      (fun i => (continuous_apply i).comp continuous_subtype_val) i

variable (M) in
/-- The planes with one more beside the disc, continuously in the tame planes. -/
def besideDisc (r : ℕ) : C(TamePlanes M r, planes.{u} (r + 1) ⟶ withDisk M) :=
  ⟨fun g => g.planes.besideHom,
    PlanesInto.continuous_besideHom.comp TamePlanes.continuous_planes⟩

/-- Forgetting the disc gives the planes. -/
theorem besideDisc_fst (g : TamePlanes M r) :
    besideDisc M r g ≫ Fam.memberHom (withDisk M) 0 = pick Fin.succ ≫ g.planes.toHom := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans (Eq.trans ?_ (Fam.comp_apply _ _ i).symm)
  induction i using Fin.cases with
  | zero =>
    refine (Fam.compComponent_inr_of_eq_inl _
      (Fam.memberHom_apply_of_ne (withDisk M) (show (1 : Fin 2) ≠ 0 by decide))).trans ?_
    show _ = Fam.compComponent (pickComponent Fin.succ 0) _
    rw [pickComponent_eq_inl fun j => Fin.succ_ne_zero j]
    rfl
  | succ j =>
    refine (Fam.compComponent_inr_of_eq_inr _ (Fam.memberHom_apply_self (withDisk M) 0)).trans ?_
    show _ = Fam.compComponent (pickComponent Fin.succ j.succ) _
    rw [pickComponent_apply (Fin.succ_injective r)]
    refine Eq.trans ?_ (Fam.compComponent_inr_of_eq_inr _ (g.planes.toHom_apply j)).symm
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- Forgetting the surface keeps the first plane. -/
theorem besideDisc_snd (g : TamePlanes M r) :
    besideDisc M r g ≫ Fam.memberHom (withDisk M) 1 = planeProj 0 := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans ?_
  induction i using Fin.cases with
  | zero =>
    refine (Fam.compComponent_inr_of_eq_inr _ (Fam.memberHom_apply_self (withDisk M) 1)).trans ?_
    refine Eq.trans ?_ (pickComponent_apply (σ := fun _ : Fin 1 => (0 : Fin (r + 1)))
      (Function.injective_of_subsingleton _) 0).symm
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.id_comp _)))
  | succ j =>
    refine (Fam.compComponent_inr_of_eq_inl _
      (Fam.memberHom_apply_of_ne (withDisk M) (show (0 : Fin 2) ≠ 1 by decide))).trans ?_
    exact (pickComponent_eq_inl fun _ => (Fin.succ_ne_zero j).symm).symm

/-- Attaching the disc gives the attached plane beside the pushed planes. -/
theorem besideDisc_attach (c : Surface.plane.{u} false ⟶ M) (hc : Surface.IsProperAtEnd c)
    (g : TamePlanes M r) :
    besideDisc M r g ≫ attachHom c hc = (TamePlanes.attach c hc r g).planes.toHom := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans ?_
  refine (Fam.compComponent_inr_of_eq_inr _ (g := pushComponent₂ c hc IncreasingMap.squeeze
    IncreasingMap.fixesNonpos_squeeze IncreasingMap.beyond (discBesideIndex i)) rfl).trans ?_
  induction i using Fin.cases with
  | zero =>
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.id_comp _)))
  | succ j => rfl

end FactorizationHomology.Bridge

end
