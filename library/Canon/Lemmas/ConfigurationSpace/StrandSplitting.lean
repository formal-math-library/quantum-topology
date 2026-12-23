import Canon.Braid.ErasingStrand
import Canon.Lemmas.ConfigurationSpace.SplitSequence
import Canon.Lemmas.GroupTheory.SplitTower
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# The split extension of erasing the last strand

Erasing the last strand of a pure braid is split by adjoining a straight one, and its kernel is
the free group of the loops of the last point. Hence the pure braid groups are iterated
semidirect products of free groups, and their elements factor through the strands in one way.

## Main results

* `Braid.ConfigPureBraidGroup.ker_eraseStrand`, `Braid.ConfigPureBraidGroup.fibreHom_injective`.
* `Braid.ConfigPureBraidGroup.exists_semidirect`: one step of combing.
* `Braid.ConfigPureBraidGroup.isIteratedFreeSemidirect`, `existsUnique_strand_factors`.
-/

open Function MulOpposite
open scoped unitInterval

noncomputable section

namespace Braid.ConfigPureBraidGroup

/-- Adjoining a strand and erasing it. -/
theorem eraseStrand_adjoinStrand (m : ℕ) (x : ConfigPureBraidGroup m) :
    eraseStrand m (adjoinStrand m x) = x := by
  obtain ⟨p, rfl⟩ := op_surjective x
  refine unop_injective ?_
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    refine (congrArg _ (FundamentalGroup.mapOfEq_apply _ _ _)).trans
      ((FundamentalGroup.mapOfEq_apply _ _ _).trans ?_)
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => Subtype.ext (Fin.init_snoc (α := fun _ => ℂ) _ _)))

/-- The fibre over `1, …, m` is the punctured plane. -/
def puncturedPlaneHomeomorph (m : ℕ) :
    PuncturedPlane m ≃ₜ ConfigurationSpace.Fibre (ConfigurationSpace.natTuple m) where
  toFun w := ⟨w.1, fun k h => w.2 k h.symm⟩
  invFun w := ⟨w.1, fun k h => w.2 k h.symm⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The loops of the last point, read in the fibre. -/
theorem unop_fibreHom (m : ℕ) (x : (FundamentalGroup (PuncturedPlane m) (fibreBase m))ᵐᵒᵖ) :
    (fibreHom m x).unop = ConfigurationSpace.fibreLoops m (FundamentalGroup.mapOfEq
      (puncturedPlaneHomeomorph m :
        C(PuncturedPlane m, ConfigurationSpace.Fibre (ConfigurationSpace.natTuple m)))
      (rfl : puncturedPlaneHomeomorph m (fibreBase m) = ConfigurationSpace.lastPoint m)
      x.unop) := by
  obtain ⟨p, rfl⟩ := op_surjective x
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    refine (FundamentalGroup.mapOfEq_apply _ _ _).trans (Eq.trans ?_
      ((congrArg (ConfigurationSpace.fibreLoops m) (FundamentalGroup.mapOfEq_apply _ _ _)).trans
        (FundamentalGroup.mapOfEq_apply _ _ _)).symm)
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- The loops of the last point inject into the pure braids. -/
theorem fibreHom_injective (m : ℕ) : Injective (fibreHom m) := fun x y h => by
  have := congrArg unop h
  rw [unop_fibreHom, unop_fibreHom] at this
  exact unop_injective (((puncturedPlaneHomeomorph m).bijective_mapOfEq _).1
    (ConfigurationSpace.fibreLoops_injective m this))

/-- The kernel of erasing the last strand consists of the loops of the last point. -/
theorem ker_eraseStrand (m : ℕ) : (eraseStrand m).ker = (fibreHom m).range := by
  ext x
  have key : x ∈ (eraseStrand m).ker ↔ x.unop ∈ (ConfigurationSpace.eraseLast m).ker := by
    exact (MonoidHom.mem_ker).trans ((unop_eq_one_iff _).symm.trans Iff.rfl)
  rw [key, ConfigurationSpace.ker_eraseLast]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨q, rfl⟩ := ((puncturedPlaneHomeomorph m).bijective_mapOfEq
      (rfl : puncturedPlaneHomeomorph m (fibreBase m) = ConfigurationSpace.lastPoint m)).2 p
    exact ⟨op q, unop_injective ((unop_fibreHom m (op q)).trans hp)⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, (unop_fibreHom m q).symm⟩

/-- The kernel of erasing the last strand is free of rank `m`. -/
theorem nonempty_freeGroup_mulEquiv_ker (m : ℕ) :
    Nonempty (FreeGroup (Fin m) ≃* (eraseStrand m).ker) := by
  obtain ⟨e⟩ := ConfigurationSpace.exists_fibre_mulEquiv_freeGroup m
  exact ⟨(((MulEquiv.ofBijective _ ((puncturedPlaneHomeomorph m).bijective_mapOfEq
    (rfl : puncturedPlaneHomeomorph m (fibreBase m) = ConfigurationSpace.lastPoint m))).trans
      e).symm.trans ((MulEquiv.inv' _).trans
        (MonoidHom.ofInjective (fibreHom_injective m)))).trans
          (MulEquiv.subgroupCongr (ker_eraseStrand m).symm)⟩

/-- One step of combing: `P_{m+1}` is the semidirect product of a free group by `P_m`, which acts
by conjugation through adjoining a strand. -/
theorem exists_semidirect (m : ℕ) :
    ∃ (φ : ConfigPureBraidGroup m →* MulAut (FreeGroup (Fin m)))
      (ψ : FreeGroup (Fin m) →* ConfigPureBraidGroup (m + 1)),
      Injective ψ ∧ ψ.range = (eraseStrand m).ker ∧
        (∀ y x, ψ (φ y x) = adjoinStrand m y * ψ x * (adjoinStrand m y)⁻¹) ∧
          ∃ e : FreeGroup (Fin m) ⋊[φ] ConfigPureBraidGroup m ≃* ConfigPureBraidGroup (m + 1),
            ∀ x y, e ⟨x, y⟩ = ψ x * adjoinStrand m y := by
  obtain ⟨g⟩ := nonempty_freeGroup_mulEquiv_ker m
  obtain ⟨φ₀, e₀, hφ₀, he₀⟩ := MonoidHom.exists_semidirectProduct_mulEquiv (eraseStrand m)
    (adjoinStrand m) (eraseStrand_adjoinStrand m)
  let φ : ConfigPureBraidGroup m →* MulAut (FreeGroup (Fin m)) :=
    ((MulAut.congr g.symm).toMonoidHom).comp φ₀
  have hφ : ∀ y x, g (φ y x) = φ₀ y (g x) := fun y x => by simp [φ, MulAut.congr]
  refine ⟨φ, (eraseStrand m).ker.subtype.comp g.toMonoidHom,
    Subtype.val_injective.comp g.injective, ?_, fun y x => ?_,
    (SemidirectProduct.congr g (MulEquiv.refl _) fun y => MulEquiv.ext (hφ y)).trans e₀,
    fun x y => he₀ _⟩
  · rw [MonoidHom.range_comp,
      MonoidHom.range_eq_top.2 g.surjective, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · exact (congrArg Subtype.val (hφ y x)).trans (hφ₀ y (g x))

/-- There is one pure braid on no strands. -/
instance subsingleton_zero : Subsingleton (ConfigPureBraidGroup 0) := by
  have h : ∀ p : FundamentalGroup (TopCat.configurationSpace (Fin 0) ℂ) (orderedBase 0),
      p = 1 := by
    intro p
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      exact (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
        Subtype.ext (funext fun k => k.elim0)))).trans (Path.Homotopic.Quotient.mk_refl _)
  exact ⟨fun a b => unop_injective ((h _).trans (h _).symm)⟩

/-- The pure braid on one strand is trivial. -/
theorem subsingleton_one : Subsingleton (ConfigPureBraidGroup 1) := by
  obtain ⟨g⟩ := nonempty_freeGroup_mulEquiv_ker 0
  refine ⟨fun a b => ?_⟩
  have := g.symm.injective (Subsingleton.elim (g.symm ⟨a, Subsingleton.elim _ _⟩)
    (g.symm ⟨b, Subsingleton.elim _ _⟩))
  exact congrArg Subtype.val this

/-- The pure braid groups are iterated semidirect products of free groups. -/
theorem isIteratedFreeSemidirect :
    ∀ n, Group.IsIteratedFreeSemidirect n (ConfigPureBraidGroup n)
  | 0 => subsingleton_zero
  | 1 => subsingleton_one
  | n + 2 => by
    obtain ⟨φ, ψ, -, -, -, e, -⟩ := exists_semidirect (n + 1)
    exact ⟨_, inferInstance, φ, isIteratedFreeSemidirect (n + 1), ⟨e.symm⟩⟩

/-- Every pure braid is in one way a product of braids of single strands, the last strand
first. -/
theorem existsUnique_strand_factors (n : ℕ) (x : ConfigPureBraidGroup n) :
    ∃! b : Fin n → ConfigPureBraidGroup n,
      (∀ k, b k ∈ strandSubgroup n k) ∧ ((List.ofFn b).reverse).prod = x := by
  have h := MonoidHom.existsUnique_prod_of_split eraseStrand adjoinStrand
    eraseStrand_adjoinStrand strandSubgroup
    (fun m => by rw [strandSubgroup, Fin.lastCases_last, ker_eraseStrand])
    (fun m j => by rw [strandSubgroup, Fin.lastCases_castSucc]) n x
  simpa only [List.ofFn_eq_map, ← List.map_reverse] using h

end Braid.ConfigPureBraidGroup
