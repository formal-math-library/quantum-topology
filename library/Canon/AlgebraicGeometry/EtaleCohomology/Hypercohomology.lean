import Canon.Algebra.Homology.DerivedCategory.Perfect
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Shift.ShiftedHom

universe w w' v v' u u'

open CategoryTheory Limits MonoidalCategory

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The *hypercohomology* `ℍ^r(O, K) = Hom_{D(C)}(O, K[r])` of an object `K` of the derived
category (a complex) with coefficients in `O` placed in degree `0`. For sheaves of abelian
groups on a site and `O = ℤ` this is `H^r(RΓ(X, K))`; for discrete `G`-modules and `O = ℤ` it
is `ℍ^r(G, K)`.
See more: Milne, Arithmetic Duality Theorems, Remark 0.13(b).
See more: de Cataldo–Migliorini, The decomposition theorem, §5.3, unnumbered (prose).
See more: de Cataldo–Migliorini, The decomposition theorem, §1.5, item 2, p. 10.
Catalogue: nt-def-hypercohomology. -/
abbrev Hypercohomology (O : C) (K : DerivedCategory C) (r : ℤ) : Type w :=
  ShiftedHom ((singleFunctor C 0).obj O) K r

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (J : C ⥤ D) [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J] (O : D)
  {F G : DerivedCategory C} {r s n : ℤ}

/-- The *pairing of hyper-Ext and hypercohomology* `Ext^r(F, G) × ℍ^s(O, J F) → ℍ^n(O, J G)`,
`r + s = n`, for an exact functor `J` (extension by zero `j_!`, so that `ℍ^s(X, j_! F)` is
`H^s_c(U, F)`): `b ↦ J(a)[s] ∘ b`. Milne's case: `G = 𝔾_m`, `s = 3 - r`, `n = 3`.
See more: Milne, Arithmetic Duality Theorems, §7, p. 209, prose, before Lemma 7.5.
Catalogue: nt-con-pairing-of-hyper-ext-and-hyper-cohomology-for-complexes-of-s. -/
noncomputable def hyperExtPairing (h : r + s = n) :
    ShiftedHom F G r →+ Hypercohomology O (J.mapDerivedCategory.obj F) s →+
      Hypercohomology O (J.mapDerivedCategory.obj G) n where
  toFun a :=
    { toFun := fun b => b.comp (a.map J.mapDerivedCategory) h
      map_zero' := ShiftedHom.zero_comp _ _ _ _
      map_add' := fun b b' => ShiftedHom.add_comp _ _ _ _ }
  map_zero' := AddMonoidHom.ext fun b => by
    simp only [ShiftedHom.map_zero, ShiftedHom.comp_zero, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.zero_apply]
  map_add' := fun a a' => AddMonoidHom.ext fun b => by
    simp only [ShiftedHom.map_add, ShiftedHom.comp_add, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.add_apply]

/-- The map `α^r(U, F) : Ext^r(F, G) → ℍ^s_c(U, F)^∨`, `a ↦ (b ↦ tr ⟨a, b⟩)`, induced by the
pairing `hyperExtPairing` and a trace `tr : ℍ^n_c(U, G) → T` (Milne: `T = ℚ/ℤ`, the dual
`(-)^∨ = Hom(-, ℚ/ℤ)`, `n = 3`).
See more: Milne, Arithmetic Duality Theorems, §7, p. 209, prose, before Lemma 7.5.
Catalogue: nt-con-pairing-of-hyper-ext-and-hyper-cohomology-for-complexes-of-s. -/
noncomputable def hyperExtDualityMap {T : Type*} [AddCommGroup T] (h : r + s = n)
    (tr : Hypercohomology O (J.mapDerivedCategory.obj G) n →+ T) :
    ShiftedHom F G r →+ Hypercohomology O (J.mapDerivedCategory.obj F) s →+ T :=
  (hyperExtPairing J O h).compr₂ tr

end DerivedCategory

namespace CategoryTheory.MonoidalCategory

/-- The integral tensor powers `I^{⊗i}`, `i ∈ ℤ`, of an object `I`: `I^{⊗0} ≅ 𝟙` and
`I^{⊗(i+1)} ≅ I^{⊗i} ⊗ I`. Their existence makes `I` (one-sidedly) invertible:
`I^{⊗(-1)} ⊗ I ≅ 𝟙`; an invertible ideal sheaf `I ⊂ O_T` has them.
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, Definition 6.2.
Catalogue: nt-def-the-eta-operator-d-calage-sheafy-ideal-sheaf-version. -/
structure IntTensorPowers {C : Type u} [Category.{v} C] [MonoidalCategory C] (I : C) where
  /-- The power `I^{⊗i}`. -/
  pow : ℤ → C
  /-- `I^{⊗0} ≅ 𝟙`. -/
  powZero : pow 0 ≅ 𝟙_ C
  /-- `I^{⊗(i+1)} ≅ I^{⊗i} ⊗ I`. -/
  powSucc : ∀ i, pow (i + 1) ≅ pow i ⊗ I

end CategoryTheory.MonoidalCategory

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasPullbacks C] {I : C}

/-- The décalage `η_I C` of an `I`-torsion-free complex `C` for an ideal `ι : I ⟶ 𝟙` with
integral tensor powers `P` (`I` invertible): `(η_I C)^i = I^{⊗i} ⊗ {x ∈ C^i : dx ∈ I·C^{i+1}}`,
the pullback of `I^{⊗i} ⊗ d` along `I^{⊗i} ⊗ (I ⊗ C^{i+1} → C^{i+1})`, with differential
`(w, v) ↦ (v, 0)`, `v ∈ I^{⊗i} ⊗ I ⊗ C^{i+1} ≅ I^{⊗(i+1)} ⊗ C^{i+1}`: the square with
`I^{⊗i} ⊗ d` and the inclusion `(η_I C)^{i+1} ⊆ I^{⊗(i+1)} ⊗ C^{i+1}` commutes.
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, Definition 6.2.
Catalogue: nt-def-the-eta-operator-d-calage-sheafy-ideal-sheaf-version. -/
noncomputable def etaIdeal (ι : I ⟶ 𝟙_ C) (P : IntTensorPowers I) (K : CochainComplex C ℤ)
    (hK : K.IsIdealTorsionFree ι) [∀ i, (tensorLeft (P.pow i)).PreservesMonomorphisms] :
    CochainComplex C ℤ :=
  of (fun i => pullback (P.pow i ◁ K.d i (i + 1)) (P.pow i ◁ idealMul ι K (i + 1)))
    (fun i => pullback.lift (pullback.snd (P.pow i ◁ K.d i (i + 1))
      (P.pow i ◁ idealMul ι K (i + 1)) ≫ (α_ _ _ _).inv ≫ (P.powSucc i).inv ▷ K.X (i + 1)) 0 (by
        have := hK (i + 1 + 1)
        have : Mono (P.pow i ◁ idealMul ι K (i + 1 + 1)) :=
          (tensorLeft (P.pow i)).map_mono (idealMul ι K (i + 1 + 1))
        have nat : I ◁ K.d (i + 1) (i + 1 + 1) ≫ idealMul ι K (i + 1 + 1) =
            idealMul ι K (i + 1) ≫ K.d (i + 1) (i + 1 + 1) := by
          simp only [idealMul, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
        have key : pullback.snd (P.pow i ◁ K.d i (i + 1)) (P.pow i ◁ idealMul ι K (i + 1)) ≫
            P.pow i ◁ I ◁ K.d (i + 1) (i + 1 + 1) = 0 := by
          rw [← cancel_mono (P.pow i ◁ idealMul ι K (i + 1 + 1)), Category.assoc,
            ← whiskerLeft_comp, nat, whiskerLeft_comp, ← Category.assoc, ← pullback.condition,
            Category.assoc, ← whiskerLeft_comp, K.d_comp_d, MonoidalPreadditive.whiskerLeft_zero,
            comp_zero, zero_comp]
        rw [zero_comp, Category.assoc, Category.assoc, ← whisker_exchange,
          ← associator_inv_naturality_right_assoc, reassoc_of% key, zero_comp]))
    fun i => by
      apply pullback.hom_ext
      · simp only [Category.assoc, zero_comp, pullback.lift_fst, pullback.lift_snd_assoc]
      · simp only [Category.assoc, zero_comp, pullback.lift_snd, comp_zero]

end CochainComplex
