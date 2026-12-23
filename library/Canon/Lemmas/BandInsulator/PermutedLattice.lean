import Canon.Lemmas.BandInsulator.SymbolUnique
import Mathlib.GroupTheory.SemidirectProduct

/-!
# A point group that moves sites

The cubic lattice with the cyclic permutation `rot` of the three axes is a lattice symmetry on
which `rot` and `rot⁻¹` act differently on momenta.  The motion of lattice functions by `rot` has
the constant symbol `1` over `rot` and no symbol over `rot⁻¹`.

## Main definitions

* `AltlandZirnbauer.PermutedLattice.symmetry`: the lattice symmetry.
* `AltlandZirnbauer.PermutedLattice.rot`: the permutation of the axes.

## Main results

* `AltlandZirnbauer.PermutedLattice.momentumAct_rot_ne_inv`: the two actions differ.
* `AltlandZirnbauer.PermutedLattice.exists_symbol_rot`: the symbol over `rot`.
* `AltlandZirnbauer.PermutedLattice.not_exists_symbol_rot_inv`: none over `rot⁻¹`.
-/

noncomputable section

namespace AltlandZirnbauer.PermutedLattice

/-- The cyclic permutations of the coordinates. -/
def shift : Multiplicative (Fin 3) →* MulAut (Multiplicative (Fin 3 → ℤ)) where
  toFun a :=
    { toFun := fun n => Multiplicative.ofAdd fun i => n.toAdd (i - a.toAdd)
      invFun := fun n => Multiplicative.ofAdd fun i => n.toAdd (i + a.toAdd)
      left_inv := fun n => Multiplicative.toAdd.injective (funext fun i => by simp)
      right_inv := fun n => Multiplicative.toAdd.injective (funext fun i => by simp)
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun n => Multiplicative.toAdd.injective (funext fun i => by simp)
  map_mul' a b := MulEquiv.ext fun n => Multiplicative.toAdd.injective (funext fun i => by
    show n.toAdd (i - (a.toAdd + b.toAdd)) = n.toAdd (i - a.toAdd - b.toAdd)
    rw [sub_sub])

/-- The symmetry group: translations of the cubic lattice and permutations of the axes. -/
abbrev Sym : Type := Multiplicative (Fin 3 → ℤ) ⋊[shift] Multiplicative (Fin 3)

/-- The extension of the group by the circle as a direct product. -/
def extension : TwistedExtension (1 : Sym →* ℤˣ) where
  carrier := Circle × Sym
  ext :=
    { inl := MonoidHom.inl Circle Sym
      rightHom := MonoidHom.snd Circle Sym
      inl_injective := fun z w h => congrArg Prod.fst h
      range_inl_eq_ker_rightHom := by
        ext x
        refine ⟨?_, fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩⟩
        rintro ⟨z, rfl⟩
        rfl
      rightHom_surjective := fun g => ⟨(1, g), rfl⟩ }
  conj_inl e z := by
    refine Prod.ext ?_ ?_
    · show e.1 * z * e.1⁻¹ = signAct 1 z
      simp [signAct, mul_comm e.1 z]
    · show e.2 * 1 * e.2⁻¹ = (1 : Sym)
      simp

/-- The lattice symmetry, all signs trivial. -/
@[reducible] def symmetry : LatticeSymmetry 3 where
  sym := Sym
  antiunitary := 1
  hamiltonian := 1
  translations := (SemidirectProduct.inl : Multiplicative (Fin 3 → ℤ) →* Sym).range
  normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  finiteIndex := by
    refine ⟨?_⟩
    rw [SemidirectProduct.range_inl_eq_ker_rightHom, Subgroup.index_ker]
    exact Nat.card_pos.ne'
  basis := MonoidHom.ofInjective SemidirectProduct.inl_injective
  antiunitary_translation _ _ := rfl
  hamiltonian_translation _ _ := rfl
  extension := extension
  splitting := (MonoidHom.inr Circle Sym).comp (Subgroup.subtype _)
  rightHom_splitting _ := rfl
  conj_splitting e n := Prod.ext (by show e.1 * (1 : Circle) * e.1⁻¹ = 1; simp) rfl

/-- The permutation of the axes. -/
def rot : symmetry.sym := SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- The translation along the first axis. -/
def axis : symmetry.translations := symmetry.basis (Multiplicative.ofAdd (Pi.single 0 1))

/-- The two conjugates of the first axis differ. -/
theorem conjTranslation_rot_ne_inv :
    symmetry.conjTranslation rot axis ≠ symmetry.conjTranslation rot⁻¹ axis := by
  have hc : ∀ a : Multiplicative (Fin 3),
      ((symmetry.conjTranslation (SemidirectProduct.inr a : Sym) axis :
          symmetry.translations) : Sym) =
        SemidirectProduct.inl (shift a (Multiplicative.ofAdd (Pi.single 0 1))) := fun a => by
    show (SemidirectProduct.inr a : Sym) * SemidirectProduct.inl _ *
      (SemidirectProduct.inr a)⁻¹ = _
    rw [← map_inv, ← SemidirectProduct.inl_aut]
  intro h
  have h' := congrArg Subtype.val h
  rw [rot, ← map_inv, hc, hc] at h'
  have h'' := congrFun (congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective h')) 1
  revert h''
  simp [shift, Pi.single_apply]

/-- `rot` and `rot⁻¹` act differently on momenta. -/
theorem momentumAct_rot_ne_inv : symmetry.momentumAct rot ≠ symmetry.momentumAct rot⁻¹ := by
  intro h
  refine conjTranslation_rot_ne_inv.symm ?_
  have hinj : Function.Injective symmetry.charFun := fun a b hab => by
    have e := congrArg symmetry.coefficients hab
    rw [symmetry.coefficients_charFun, symmetry.coefficients_charFun] at e
    by_contra hne
    have e' := congrArg (fun f : symmetry.ScalarSpace => (f : symmetry.translations → ℂ) a) e
    simp [hne] at e'
  refine hinj (ContinuousMap.ext fun χ => ?_)
  have e := DFunLike.congr_fun (DFunLike.congr_fun h χ) axis
  rw [symmetry.momentumAct_apply, symmetry.momentumAct_apply, inv_inv] at e
  simpa [LatticeSymmetry.charFun_apply, signAct] using congrArg (fun z : Circle => (z : ℂ)) e

/-- The motion by `rot` has the constant symbol `1` over `rot`. -/
theorem exists_symbol_rot : symmetry.HasBlochSymbol rot
    (symmetry.twistOp rot : symmetry.LatticeSpace 1 → symmetry.LatticeSpace 1) fun _ v => v := by
  have h := symmetry.hasBlochSymbol_symbolOp rot (m := 1) (m' := 1) (ContinuousMap.const _ 1)
  have hop : symmetry.symbolOp rot (m := 1) (ContinuousMap.const _ 1) = symmetry.twistOp rot :=
    funext fun f => by
      rw [LatticeSymmetry.symbolOp, symmetry.mulOp_one _ fun _ => rfl]
      rfl
  have hU : (fun χ v => LatticeSymmetry.symbolMap ((ContinuousMap.const symmetry.Torus
      (1 : Matrix (Fin 1) (Fin 1) ℂ)) χ) (symmetry.anti rot) v) =
        fun (_ : symmetry.Torus) (v : EuclideanSpace ℂ (Fin 1)) => v := by
    funext χ v
    simp [LatticeSymmetry.symbolMap, LatticeSymmetry.anti, FreeFermion.cjVec]
  rwa [hop, hU] at h

/-- It has no symbol over `rot⁻¹`. -/
theorem not_exists_symbol_rot_inv : ¬ ∃ U, symmetry.HasBlochSymbol rot⁻¹
    (symmetry.twistOp rot : symmetry.LatticeSpace 1 → symmetry.LatticeSpace 1) U := by
  rintro ⟨U, hU⟩
  have hv : ∀ (g : symmetry.sym) (v : EuclideanSpace ℂ (Fin 1)), symmetry.conjValue g v = v :=
    fun g v => by simp [LatticeSymmetry.conjValue, LatticeSymmetry.anti, FreeFermion.cjVec]
  have hV : symmetry.HasBlochSymbol rot⁻¹
      (symmetry.symbolOp rot⁻¹ (m := 1) (m' := 1) (ContinuousMap.const _ 1)) _ :=
    symmetry.hasBlochSymbol_symbolOp rot⁻¹ _
  have hone : ∀ g : symmetry.sym, symmetry.conjTranslation g 1 = 1 := fun g =>
    Subtype.ext (by simp [LatticeSymmetry.conjTranslation])
  have hop : ∀ f : symmetry.LatticeSpace 1,
      symmetry.symbolOp rot⁻¹ (ContinuousMap.const _ 1) f = symmetry.twistOp rot⁻¹ f := fun f => by
    rw [LatticeSymmetry.symbolOp, symmetry.mulOp_one _ fun _ => rfl]
    rfl
  have hUV := hU.eq_of_eq_point_one hV fun v => by
    rw [hop, symmetry.twistOp_point, symmetry.twistOp_point, hone, hone, hv, hv]
  let v : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  have hA : symmetry.twistOp rot (symmetry.point axis v) =
      symmetry.twistOp rot⁻¹ (symmetry.point axis v) := by
    refine lp.ext (funext fun l => ?_)
    rw [← hop, hU.2, hV.2, hUV]
  rw [symmetry.twistOp_point, symmetry.twistOp_point, hv, hv] at hA
  refine conjTranslation_rot_ne_inv ?_
  by_contra hne
  have e := congrArg (fun f : symmetry.LatticeSpace 1 =>
    (f : symmetry.translations → EuclideanSpace ℂ (Fin 1))
      (symmetry.conjTranslation rot axis)) hA
  simp [LatticeSymmetry.point, hne, v] at e

end AltlandZirnbauer.PermutedLattice

end
