/-
The groupoid of families of oriented bordisms over the unit box.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.ConstantFamily
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Proofs.UnitBox
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Reindex
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# The ends of a bordism

The families of oriented bordisms over the unit box form a simplicial groupoid, in which every
family over a simplex is isomorphic to a constant one.  The two ends of a bordism over one interval
are bordisms over a box, scaled to the unit box.

## Main definitions

* `HigherBord.orientedEnds n`: the two ends of a bordism.

## Main results

* `HigherBord.unitKind.exists_hom_const`: every family over the unit box is isomorphic to a constant
  one.
-/

open CategoryTheory Opposite Simplicial Set Topology
open MonoidalCategory CartesianMonoidalCategory

attribute [local instance 10] catToReflQuiver

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The signs of the frames of a family of oriented bordisms do not change along the family. -/
theorem eventually_eq_of_mem_orientedKind {σ : PBordSimplex r n d k l}
    {f : verticalTuples (Fin n) σ.M → SignType} (hf : (orientedKind n k).Mem σ f)
    (q : verticalTuples (Fin n) σ.M) (hq : LinearIndependent ℝ q.1.2) :
    ∀ᶠ q' in 𝓝 q, f q' = f q := by
  refine (hf.2 (f q) ?_).mem_nhds rfl
  have hq' : LinearIndependent ℝ fun i => (⟨q.1.2 i, q.2.2 i⟩ : verticalSpace σ.M q.1.1) :=
    LinearIndependent.of_comp (verticalSpace σ.M q.1.1).subtype hq
  have hb := (hf.1 ⟨q.1.1, q.2.1⟩).apply_basis_ne_zero
    (basisOfLinearIndependentOfCardEqFinrank' _ hq'
      ((Fintype.card_fin n).trans (σ.finrank_verticalSpace q.2.1).symm))
  rwa [coe_basisOfLinearIndependentOfCardEqFinrank'] at hb

/-- Tuples that are not linearly independent have no sign. -/
theorem eq_zero_of_mem_orientedKind {σ : PBordSimplex r n d k l}
    {f : verticalTuples (Fin n) σ.M → SignType} (hf : (orientedKind n k).Mem σ f)
    (q : verticalTuples (Fin n) σ.M) (hq : ¬ LinearIndependent ℝ q.1.2) : f q = 0 := by
  by_contra h
  exact hq (((hf.1 ⟨q.1.1, q.2.1⟩).linearIndependent
    (v := fun i => ⟨q.1.2 i, q.2.2 i⟩) h).map' _ (Submodule.ker_subtype _))

namespace unitKind

/-- **Every family over the unit box is isomorphic to a constant one.** -/
theorem exists_hom_const (p : (unitKind n d).Families l) : ∃ o : (unitKind n d).Families 0,
    Nonempty (p ⟶ (FamilyKind.Families.pullback (unitKind n d) fun _ => 0).obj o) := by
  obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := id p.2
  obtain ⟨ψ, ψ', hψ, hψG, -⟩ := σ.exists_chainGraph_const (fun i j s s' => by rw [hf.2]; rfl)
    (fun i j s s' => by rw [hf.2]; rfl) (eventually_eq_of_mem_orientedKind hf.1)
    (fun q q' hq hq' => (eq_zero_of_mem_orientedKind hf.1 q hq).trans
      (eq_zero_of_mem_orientedKind hf.1 q' hq').symm) hφ 0
  have key : ∀ i, (fun z : ChainPoint (Fin n) SignType d 1 l =>
      (((fun _ => z.1.1 i, z.1.2), z.2) : ChainPoint (Fin n) SignType d 0 l)) ''
        chainGraph ![φ 0, ψ 0] ![φ' 0, ψ' 0] f = chainGraph (fun _ => ![φ 0, ψ 0] i)
          (fun _ => ![φ' 0, ψ' 0] i) f := fun i => (range_comp _ _).symm
  refine ⟨p.spatial fun _ => 0, ⟨⟨⟨(p.1.1, chainGraph ![φ 0, ψ 0] ![φ' 0, ψ' 0] f), r, σ, f, _, _,
    hf, Fin.forall_fin_two.2 ⟨hφ 0, hψ 0⟩, hI, rfl⟩, Subtype.ext (Prod.ext rfl ?_), ?_⟩⟩⟩
  · refine (key 0).trans (Eq.trans ?_ hG)
    exact congrArg₂ (chainGraph · · f) (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
      (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
  · refine Eq.trans (Subtype.ext (Prod.ext ?_ ?_)) (p.spatial_comp (fun _ => 0) fun _ => 0)
    · change p.1.1 = fun i => (p.1.1 i).spatial _
      rw [intervals_eq]
      rfl
    · refine (key 1).trans (Eq.trans ?_ (hψG.trans ?_))
      · exact congrArg₂ (chainGraph · · f) (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
          (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
      · rw [hG]
        rfl

/-- The scaling to the unit box, on the groupoid of families. -/
def scaleFamilies (n d l : ℕ) :
    (orientedKind n fun _ : Fin d => 0).Families l ⥤ (unitKind n d).Families l where
  obj := scaleChain
  map {p q} c := ⟨scaleChain c.1, by
    obtain ⟨c, rfl, rfl⟩ := c
    exact ⟨scaleChain_pull c _, scaleChain_pull c _⟩⟩
  map_id p := Subtype.ext (scaleChain_pull p _).symm
  map_comp := by
    rintro _ _ _ ⟨c, rfl, rfl⟩ ⟨c', h, rfl⟩
    obtain ⟨q, rfl, rfl⟩ := FamilyKind.Chain.exists_pair c c' h.symm
    have h₁ := (scaleChain q).compGraph_pull 0 1 2
    rw [scaleChain_pull, scaleChain_pull, scaleChain_pull] at h₁
    exact Subtype.ext (Subtype.ext (Prod.ext rfl
      ((congrArg (fun c => (scaleChain c).1.2) (q.comp_pull 0 1 2 h.symm)).trans h₁.symm)))

/-- The scaling to the unit box, on the simplicial groupoids of families. -/
def scaleGroupoid (n d : ℕ) :
    (orientedGroupoid n d).obj (op fun _ => ⦋0⦌) ⟶ (unitKind n d).groupoid where
  app l := (scaleFamilies n d l.unop.len).toCatHom
  naturality _ _ _ := congrArg Functor.toCatHom (FamilyKind.Families.functor_ext fun _ => rfl)

end unitKind

/-- **The two ends** of a bordism over one interval, scaled to the unit box. -/
def orientedEnds (n : ℕ) : (orientedGroupoid n 1).obj (op fun _ => ⦋1⦌) ⟶
    (unitKind n 1).groupoid ⊗ (unitKind n 1).groupoid :=
  lift
    ((orientedGroupoid n 1).map (Y := op fun _ => ⦋0⦌)
      (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ unitKind.scaleGroupoid n 1)
    ((orientedGroupoid n 1).map (Y := op fun _ => ⦋0⦌)
      (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ unitKind.scaleGroupoid n 1)

end HigherBord
