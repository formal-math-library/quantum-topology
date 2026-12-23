import Canon.InfinityCat.Conservative
import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# Restriction of scalars is conservative

An edge of modules is invertible as soon as composition with it is bijective on the classes of
maps out of the shifts of the algebra.  Transport along a map of semifree algebras carries these
shifts to those of the new algebra, so its right adjoint, restriction of scalars, is conservative.

## Main results

* `DerivedGeometry.isInvertibleEdge_of_bijective_unitShifts`: the criterion.
* `DerivedGeometry.isConservative_of_adjunction_transport`: conservativity.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

open DGModule (homCycleOfHom)

variable {k : Type u} [Field k] [CharZero k]

/-- An edge of modules is invertible if composition with it is bijective on the classes of maps
out of the shifts of the algebra. -/
theorem isInvertibleEdge_of_bijective_unitShifts {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {a b : (moduleCategory R) _⦋0⦌} (e : Edge a b)
    (h : ∀ n : ℤ, Function.Bijective fun ψ : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (moduleCategory R))
        (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) ⟶
          Truncated.HomotopyCategory.mk a =>
      ψ ≫ Truncated.HomotopyCategory.homMk e.toTruncated) : IsInvertibleEdge e := by
  have := quasicategory_moduleCategory R
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject a
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject b
  obtain ⟨c, rfl⟩ := exists_chainMapEdge_eq e
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c
  have hq : DGModule.quasiIsomorphisms R.1.obj g := fun n =>
    homology_bijective_of_unitShift g (fun b => by
      obtain ⟨ψ, hψ⟩ := (h n).2 (Truncated.HomotopyCategory.homMk b.toTruncated)
      obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq ψ
      exact ⟨a, hψ⟩)
      fun _ _ hh => (h n).1 hh
  have hinv := invertsEdge_of_moduleQuasiIsos (R := R)
    (f := moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g)
    ((moduleQuasiIsos_moduleHom_iff g).2 hq)
  exact InfinityCat.isInvertibleEdge_of_edge_eq
    (show ((SSet.Edge.mk' _).map (toModuleCategory R)).edge = _ from toModuleCategory_edge g)
    (InfinityCat.IsInvertibleEdge.map hinv (toModuleCategory R))

/-- **The right adjoints of transports of modules are conservative.** -/
theorem isConservative_of_adjunction_transport {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t)
    {hs : Quasicategory (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1})}
    {ht : Quasicategory (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1})}
    {F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩} {G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F.hom) (adj : InfinityCat.Adjunction F G) :
    IsConservative G.hom := by
  have := quasicategory_dgAlgebra k
  have := hs
  have := ht
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  obtain ⟨S, rfl⟩ := exists_algebraVertex_eq t
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq f
  obtain rfl : algebraEdge φ = f := Edge.ext hφ
  intro a b e he
  have := quasicategory_moduleCategory S
  let α := Truncated.HomotopyCategory.homMk e.toTruncated
  -- composition with `e` is bijective on maps out of transports
  have hb : ∀ x, Function.Bijective fun ψ : Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj (InfinityCat.fibre (moduleOneProj k) (algebraVertex S) :
        SSet.{u + 1})) (F.hom.app _ x) ⟶ Truncated.HomotopyCategory.mk a => ψ ≫ α := by
    intro x
    let A := adj.homotopyCategoryAdjunction
    have : IsIso ((HoCat.functor G).map α) := (isInvertibleEdge_iff_isIso_class _).1 he
    have key : ∀ ψ : (HoCat.functor F).obj (Truncated.HomotopyCategory.mk x) ⟶
        Truncated.HomotopyCategory.mk a,
        A.homEquiv _ _ (ψ ≫ α) = A.homEquiv _ _ ψ ≫ (HoCat.functor G).map α :=
      fun ψ => A.homEquiv_naturality_right ψ α
    refine ⟨fun ψ ψ' h => (A.homEquiv (Truncated.HomotopyCategory.mk x) _).injective
      ((cancel_mono ((HoCat.functor G).map α)).1
        ((key ψ).symm.trans ((congrArg (A.homEquiv _ _) h).trans (key ψ')))), fun ψ' => ?_⟩
    refine ⟨(A.homEquiv (Truncated.HomotopyCategory.mk x) _).symm
      (A.homEquiv _ _ ψ' ≫ inv ((HoCat.functor G).map α)), ?_⟩
    refine (A.homEquiv (Truncated.HomotopyCategory.mk x) _).injective ((key _).trans ?_)
    rw [Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let eS := moduleFibreIso (algebraVertex S)
  let Φ := Truncated.mapHomotopyCategory ((truncation 2).map eS.hom)
  have hΦ : Φ.FullyFaithful := (Cat.equivOfIso (hoFunctor.mapIso eS)).fullyFaithfulFunctor
  have hinv : IsInvertibleEdge (e.map eS.hom) := by
    refine isInvertibleEdge_of_bijective_unitShifts (e.map eS.hom) fun n => ?_
    obtain ⟨i⟩ := nonempty_hoObj_iso_transport (φ := φ) rfl hF
      (fibreObject ((SemifreeModule.unit R.1.obj).shift n))
    rw [fibreModule_fibreObject, SemifreeModule.baseChange_shift_unit] at i
    have e₀ : eS.hom.app _ (fibreObject ((SemifreeModule.unit S.1.obj).shift n)) =
        moduleObject S ((SemifreeModule.unit S.1.obj).shift n) :=
      Iso.inv_hom_id_app_apply _ _ _
    have e₁ : Φ.obj (Truncated.HomotopyCategory.mk
          (fibreObject ((SemifreeModule.unit S.1.obj).shift n))) =
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj (moduleCategory S))
          (moduleObject S ((SemifreeModule.unit S.1.obj).shift n)) :=
      congrArg (fun z => Truncated.HomotopyCategory.mk (V := (truncation 2).obj (moduleCategory S)) z) e₀
    let j := (Φ.mapIso i) ≪≫ eqToIso e₁
    have hbij := hb (fibreObject ((SemifreeModule.unit R.1.obj).shift n))
    refine ⟨fun ψ ψ' h => ?_, fun ψ => ?_⟩
    · obtain ⟨p, hp⟩ := (hΦ.map_bijective _ (Truncated.HomotopyCategory.mk a)).2 (j.hom ≫ ψ)
      obtain ⟨p', hp'⟩ := (hΦ.map_bijective _ (Truncated.HomotopyCategory.mk a)).2 (j.hom ≫ ψ')
      have : p ≫ α = p' ≫ α := hΦ.map_injective (by
        rw [Φ.map_comp, Φ.map_comp, hp, hp']
        exact (Category.assoc _ _ _).trans
          ((congrArg (j.hom ≫ ·) h).trans (Category.assoc _ _ _).symm))
      rw [hbij.1 this, hp'] at hp
      exact (cancel_epi j.hom).1 hp.symm
    · obtain ⟨p, hp⟩ := (hΦ.map_bijective _ (Truncated.HomotopyCategory.mk b)).2 (j.hom ≫ ψ)
      obtain ⟨q, hq⟩ := hbij.2 p
      refine ⟨j.inv ≫ Φ.map q, ?_⟩
      have : Φ.map q ≫ Truncated.HomotopyCategory.homMk (e.map eS.hom).toTruncated =
          j.hom ≫ ψ := (Φ.map_comp q α).symm.trans ((congrArg Φ.map hq).trans hp)
      exact (Category.assoc _ _ _).trans ((congrArg (j.inv ≫ ·) this).trans
        (j.inv_hom_id_assoc ψ))
  exact isInvertibleEdge_of_edge_eq (f := (e.map eS.hom).map eS.inv)
    (Iso.hom_inv_id_app_apply eS _ _) (hinv.map eS.inv)

end DerivedGeometry
