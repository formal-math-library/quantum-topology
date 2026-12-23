import Canon.AlgebraicGeometry.Group.Reductive.LanglandsDual
import Canon.Algebra.Lie.LanglandsDual.Basic.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.Sanity

open HopfAlgebra ReductivePinningSanity ReductivePinningSanity.GL2

namespace LanglandsDualGroupSanity

section General

variable {k k' : Type*} [CommRing k] [CommRing k'] {H H' : Type*} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k' H'] {ι ι' X Y X' Y' : Type*} [Finite ι] [Finite ι']
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] [Module.Finite ℤ X'] [Module.Finite ℤ Y']

/-- Characterisation: Langlands duality of split reductive groups is symmetric. -/
theorem isLanglandsDual_comm (G : SplitReductiveGroup k H ι X Y)
    (Gv : SplitReductiveGroup k' H' ι' X' Y') : G.IsLanglandsDual Gv ↔ Gv.IsLanglandsDual G :=
  RootPairing.isLanglandsDual_comm _ _

/-- Characterisation: dual pinnings give dual groups. -/
theorem Pinning.IsLanglandsDual.isLanglandsDual {G : SplitReductiveGroup k H ι X Y}
    {Gv : SplitReductiveGroup k' H' ι' X' Y'} {p : G.Pinning} {pv : Gv.Pinning}
    (h : p.IsLanglandsDual pv) : G.IsLanglandsDual Gv :=
  let ⟨e, _⟩ := h
  ⟨e⟩

end General

/-- Non-instance: `GL₂` (one pair of roots) is not Langlands dual to the torus `𝔾_m` (no roots). -/
theorem not_isLanglandsDual_gl2_splitTorus (k : Type) [CommRing k] [IsDomain k] :
    ¬ (gl2Split (k := k)).IsLanglandsDual (splitTorus k) := by
  rintro ⟨e⟩
  exact isEmptyElim (e.indexEquiv.symm true)

/-- `χ ↦ (χ(1, 0), χ(0, 1))`, `X^*(T) ≅ ℤ²` for the diagonal torus of `GL₂`. -/
def evalBasis : Module.Dual ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ where
  toFun χ := (χ (1, 0), χ (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalBasis_apply (χ : Module.Dual ℤ (ℤ × ℤ)) :
    evalBasis χ = (χ (1, 0), χ (0, 1)) :=
  rfl

/-- `evalBasis` is bijective. -/
lemma bijective_evalBasis : Function.Bijective evalBasis := by
  refine ⟨fun χ ψ h => ?_, fun v => ⟨v.1 • LinearMap.fst ℤ ℤ ℤ + v.2 • LinearMap.snd ℤ ℤ ℤ, ?_⟩⟩
  · simp only [evalBasis_apply, Prod.mk.injEq] at h
    exact LinearMap.prod_ext (LinearMap.ext_ring h.1) (LinearMap.ext_ring h.2)
  · simp

/-- `χ(a, b) = a χ(1, 0) + b χ(0, 1)`. -/
lemma dual_apply_pair (χ : Module.Dual ℤ (ℤ × ℤ)) (a b : ℤ) :
    χ (a, b) = a * χ (1, 0) + b * χ (0, 1) := by
  have : ((a, b) : ℤ × ℤ) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The root datum of `GL₂` is isomorphic to its dual (`e₁ - e₂ ↦ (1, -1)`). -/
def gl2DatumEquivFlip : RootPairing.Equiv gl2Datum gl2Datum.flip where
  weightMap := evalBasis
  coweightMap := evalBasis
  indexEquiv := Equiv.refl Bool
  weight_coweight_transpose := by
    ext χ ψ
    simp only [RootPairing.flip, LinearMap.coe_comp, Function.comp_apply]
    simp
    rw [dual_apply_pair χ (ψ (1, 0)) (ψ (0, 1)), dual_apply_pair ψ (χ (1, 0)) (χ (0, 1))]
    ring
  root_weightMap := by
    ext b <;> cases b <;> simp [gl2Datum_root]
  coroot_coweightMap := by
    ext b <;> cases b <;> simp [gl2Datum_root]
  bijective_weightMap := bijective_evalBasis
  bijective_coweightMap := bijective_evalBasis

/-- `GL₂` is self-dual, with its pinning (the upper triangular Borel) dual to itself. -/
theorem gl2Pinning_isLanglandsDual (k : Type) [CommRing k] [IsDomain k] :
    (gl2Pinning (k := k)).IsLanglandsDual (gl2Pinning (k := k)) :=
  ⟨gl2DatumEquivFlip, fun _ => Iff.rfl⟩

end LanglandsDualGroupSanity
