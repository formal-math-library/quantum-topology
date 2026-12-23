/-
The cell datum of a Borel subgroup with a maximal torus.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Radical
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Basic
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic

/-!
# Root datum and big cell of `(G, B, T)`

A connected reductive group over an algebraically closed field of characteristic zero, with a
Borel subgroup, a maximal torus in it and the unipotent radical, has a cell datum for that torus
whose root datum is paired by evaluation with the cocharacters, and a base with the positive roots
of the Borel subgroup.

## Main results

* `HopfAlgebra.BorelTorus.exists_cellDatum`: the cell datum, with its root decomposition.
-/

noncomputable section

open RootPairing

universe u

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A connected reductive group with a Borel subgroup and a maximal torus has a cell datum for
that torus: its root subgroups are the exponentials of a root decomposition, and for a base the
Borel subgroup and its radical are those of the positive roots. -/
theorem exists_cellDatum (P : BorelTorus k H X) (hH : IsReductive k H) :
    ∃ (ι : Type u) (_ : Finite ι) (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
      (F : RootDecomposition P.torus D.P),
      D.torus = P.torus ∧ D.root = F.rootCurve ∧ Function.Surjective D.torus ∧ D.P.IsReduced ∧
      (∀ x l, D.P.toLinearMap x l = l x) ∧ (∀ i, i ∈ D.lpos ↔ b.IsPos i) ∧
      P.borel = F.borelIdeal b ∧ P.radical = F.radicalIdeal b ∧
      P.HasBasedRootDatum D.P b ∧ P.positiveRoots = D.P.root '' {i | b.IsPos i} := by
  classical
  have := hH.1
  obtain ⟨ι, _, R, hR, hred, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  let g : Module.Dual ℤ X ≃ₗ[ℤ] (X →+ ℤ) := (addMonoidHomLequivInt ℤ).symm
  let R' : RootDatum ι X (X →+ ℤ) := R.map (Equiv.refl ι) (LinearEquiv.refl ℤ X) g
  have hev : ∀ x l, R'.toLinearMap x l = l x := fun x l ↦ by
    change R.toLinearMap x (g.symm l) = l x
    rw [hR]
    rfl
  have : R'.IsReduced := by
    refine ⟨fun i j hij ↦ ?_⟩
    exact hred.eq_or_eq_neg i j hij
  let F' : RootDecomposition P.torus R' :=
    { rootVec := F.rootVec
      surjective := F.surjective
      rootVec_ne_zero := F.rootVec_ne_zero
      lie_torus := F.lie_torus
      lie_neg := fun i ↦ by
        have h : corootMap k R' i = corootMap k R i := by
          refine AddMonoidHom.ext fun x ↦ ?_
          rw [corootMap_apply, corootMap_apply]
          refine congrArg (fun z : ℤ ↦ (z : k)) ?_
          change R.toLinearMap x (g.symm (g (R.coroot i))) = R.toLinearMap x (R.coroot i)
          rw [LinearEquiv.symm_apply_apply]
        rw [h]
        exact F.lie_neg i
      span_eq_top := F.span_eq_top }
  obtain ⟨b, hb⟩ := F'.exists_base_borel_eq (P := P)
  have hrad : P.radical = F'.radicalIdeal b := P.isUnipotentRadical.unique (by
    rw [hb]
    exact F'.isUnipotentRadical b)
  have := Fintype.ofFinite ι
  refine ⟨ι, inferInstance,
    { P := R'
      torus := P.torus
      root := F'.rootCurve
      lneg := (Finset.univ.filter fun i ↦ ¬ b.IsPos i).toList
      lpos := (Finset.univ.filter b.IsPos).toList
      isRootHom := F'.isRootHom_rootCurve
      relation := F'.rootCurve_relation
      lneg_nodup := Finset.nodup_toList _
      lpos_nodup := Finset.nodup_toList _
      mem_lneg_iff := fun i ↦ by simp
      cell := F'.isDenseBasicOpenImmersion_bigCellMap b _ _ (Finset.nodup_toList _)
        (Finset.nodup_toList _) (fun i ↦ by simp) fun i ↦ by simp },
    b, F', rfl, rfl, P.torus_surjective, inferInstance, hev, fun i ↦ by simp, hb, hrad,
    F'.hasBasedRootDatum hb, F'.positiveRoots_eq hb⟩

end HopfAlgebra.BorelTorus
