/-
Families of manifolds with structures whose members are joined by equivalences.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Lemmas.Checks.CollarAlgebra.Equivalence
import Canon.Lemmas.Checks.CollarAlgebra.Proofs.Cones

/-!
# Families of manifolds with structures whose members are joined by equivalences

Two maps from the families of subsets to the families of `B`-manifolds are equivalent if their
values on single subsets are the ends of a cylinder of equivalences.  Each of them is joined to the
map whose members are the values on single subsets.

## Main results

* `Checks.CollarAlgebra.comp_theMember_eq`: the members of the values on single subsets.
* `Checks.CollarAlgebra.areNaturallyEquivalentOver_of_cylinder`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set BManifold
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace Checks.CollarAlgebra

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop} {J : Set ℝ}
  {a a' : MemberDiagram (Fam.index.{0} J)} {T T' : nerve (Fam.{0} J) ⟶ mfldTensor B P}
  {v v' : nerve (Element (Fam.index.{0} J)) ⟶ mfldOn B P}

/-- The singular manifold of the only member is that of the family. -/
theorem theMember_comp_forgetOn : theMember (forgetOn B P) ≫ forgetOn B P = underlyingMember B P :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => theMember_comp (forgetOn B P) x

/-- The member of the value on a single subset. -/
theorem comp_theMember_eq (h : a.IsMembers T v)
    (k : nerve (Disc.{0} J) ⟶ (underlying (mfldTensor.proj B P) : SSet.{1}))
    (hk : k ≫ (underlying (mfldTensor.proj B P)).ι = nerveMap (Disc.single J) ≫ T) :
    k ≫ theMember (forgetOn B P) = nerveMap (alone J) ≫ v := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun c => ?_
  have key : ∀ (y : (mfldTensor B P).obj n) (hy : SnglrFam.IsOverPt 1 y.base)
      (_ : y = T.app n ((nerveMap (Disc.single J)).app n c)),
      y.lift (𝟙 n) (SnglrFam.markAt hy 0)
        ((SnglrFam.forget_markAt _ _).trans y.map_id_base.symm) =
          v.app n ((nerveMap (alone J)).app n c) := by
    rintro _ hy rfl
    refine h.lift_eq ((nerveMap (Disc.single J)).app n c) (𝟙 n) _ _ ((nerveMap (alone J)).app n c)
      (Functor.map_id_apply (nerve (Fam.{0} J)) n ((nerveMap (Disc.single J)).app n c)).symm ?_
    obtain ⟨i, hi, -⟩ := SnglrFam.existsUnique_markAt hy _ ((MemberDiagram.forget_mark_app h.base
      ((nerveMap (alone J)).app n c)).trans (Members.map_id_base _))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hi.symm
  exact key _ (isOverPt_base (forgetOn B P) (k.app n c).2)
    (ConcreteCategory.congr_hom (congr_app hk n) c :)

/-- Functors to singular manifolds are determined in the coherent nerve. -/
theorem eq_of_comp_ofNerve_eq {D : Type 1} [Category.{0} D] {F G : D ⥤ SnglrInfty}
    (h : nerveMap F ≫ CoherentNerve.ofNerve SnglrInfty =
      nerveMap G ≫ CoherentNerve.ofNerve SnglrInfty) : F = G := by
  refine eq_of_nerveMap_eq (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun c => ?_)
  exact CoherentNerve.ofNerve_app_injective SnglrInfty n
    (ConcreteCategory.congr_hom (congr_app h n) c)

/-- Two maps to families whose members on single subsets are joined by a cylinder of equivalences
are equivalent. -/
theorem areNaturallyEquivalentOver_of_cylinder [IsManifoldProperty P]
    (h : a.IsMembers T v) (h' : a'.IsMembers T' v') {b : Fin 2 × Disc.{0} J ⥤ SnglrInfty}
    (hb : ∀ {X X' Y : Fin 2 × Disc.{0} J} (f : X ⟶ Y) (f' : X' ⟶ Y),
      Disjoint X.2.down.1 X'.2.down.1 → Disjoint (range fun x => (b.map f).1 (0, x))
        (range fun x => (b.map f').1 (0, x)))
    (hsurj : ∀ (U : Disc.{0} J) (f : ((0, U) : Fin 2 × Disc.{0} J) ⟶ (1, U)),
      Function.Surjective fun x => (b.map f).1 (0, x))
    {u : nerve (Disc.{0} J) ⊗ Δ[1] ⟶ mfldOn B P}
    (hu : toCylinder _ ≫ u ≫ forgetOn B P = nerveMap b ≫ CoherentNerve.ofNerve SnglrInfty)
    (hu₀ : ι₀ ≫ u = nerveMap (alone J) ≫ v) (hu₁ : ι₁ ≫ u = nerveMap (alone J) ≫ v') :
    AreNaturallyEquivalentOver (mfldTensor.proj B P) T T' := by
  have hproj : InnerFibration (mfldTensor.proj B P) := innerFibration_mfldTensor_proj B P
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory (mfldTensor B P) := quasicategory_of_innerFibration (mfldTensor.proj B P)
  obtain ⟨X, hX, rfl⟩ := MemberDiagram.exists_parts h
  obtain ⟨X', hX', rfl⟩ := MemberDiagram.exists_parts h'
  have key : ∀ (ε : Fin 2) {a : MemberDiagram (Fam.index.{0} J)}
      {v : nerve (Element (Fam.index.{0} J)) ⟶ mfldOn B P}
      (_ : v ≫ forgetOn B P = nerveMap a.functor ≫ CoherentNerve.ofNerve SnglrInfty)
      (_ : nerveMap (CategoryTheory.Prod.sectR ε (Disc.{0} J)) ≫ toCylinder _ ≫ u =
        nerveMap (alone J) ≫ v),
      CategoryTheory.Prod.sectR ε (Disc.{0} J) ⋙ b = alone J ⋙ a.functor := fun ε a v hv hε => by
    refine eq_of_comp_ofNerve_eq ?_
    have e := congrArg (nerveMap (CategoryTheory.Prod.sectR ε (Disc.{0} J)) ≫ ·) hu.symm
    refine e.trans ((congrArg (· ≫ forgetOn B P) hε).trans ?_)
    exact congrArg (nerveMap (alone J) ≫ ·) hv
  have e₀ := key 0 (MemberDiagram.IsMembers.over h) hu₀
  have e₁ := key 1 (MemberDiagram.IsMembers.over h') hu₁
  obtain ⟨Y, hY⟩ := (MemberDiagram.ofSets b hb).exists_isMembers (f := forgetOn B P)
    (nerveMap (cylinderSet J) ≫ toCylinder _ ≫ u)
    ((by simp only [Category.assoc] : _ = _).trans (congrArg (nerveMap (cylinderSet J) ≫ ·) hu))
  have h₀ := hY.end_eq hX 0 e₀ hu₀
  have h₁ := hY.end_eq hX' 1 e₁ hu₁
  have E := (congrArg₂ (AreNaturallyEquivalentOver (mfldTensor.proj B P)) h₀ h₁).mp
    (areNaturallyEquivalentOver_of_surjective hY.base fun X i =>
      hsurj (ULift.up (X.down.2 i)) _)
  exact (areNaturallyEquivalentOver_of_surjective hX.base
    a.surjective_parts).symm_of_nerve.trans_of_nerve (E.trans_of_nerve
      (areNaturallyEquivalentOver_of_surjective hX'.base a'.surjective_parts))

end Checks.CollarAlgebra
