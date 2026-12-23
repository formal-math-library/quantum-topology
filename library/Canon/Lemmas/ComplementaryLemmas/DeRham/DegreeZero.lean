import Canon.Lemmas.ComplementaryLemmas.DeRham.Unique
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# De Rham cohomology in degree zero

A scheme `X` that is étale over a field `E` has no differential forms of positive degree, so its de
Rham cohomology in degree zero is the space of global functions.

## Main results

* `ComplementaryLemmas.DeRham.hodgeFiltration_eq_bot`: the step `F^p` of the Hodge filtration of `H^m_dR`
  is zero for `p > m`.
* `ComplementaryLemmas.DeRham.nonempty_cohomology_zero_equiv`: the cohomology of étale schemes in degree
  zero.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

universe u w

namespace ComplementaryLemmas.DeRham

variable {E : Type u} [Field E] {X : Scheme.{u}} {s : X ⟶ Spec (.of E)}

section Filtration

variable [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))]

open ZeroObject in
/-- The step `F^p` of the Hodge filtration of `H^m_dR` is zero for `p > m`. -/
theorem hodgeFiltration_eq_bot (K : Scheme.DeRhamComplex s) {p m : ℕ} (h : m < p) :
    K.hodgeFiltration p m = ⊥ := by
  have : (K.truncGE p).IsStrictlyGE p := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => by
    change IsZero (if (p : ℤ) ≤ i then K.complex.X i else 0)
    rw [if_neg (by omega)]
    exact isZero_zero _
  have : ((DerivedCategory.Q.obj (K.truncGE p))⟦(m : ℤ)⟧).IsGE (p - m) :=
    DerivedCategory.TStructure.t.isGE_shift _ p m (p - m) (by omega)
  refine eq_bot_iff.2 ?_
  rintro _ ⟨c, rfl⟩
  obtain rfl : c = 0 := DerivedCategory.TStructure.t.zero c 0 (p - m) (by omega)
  exact map_zero _

end Filtration

/-- A sheaf without sections on affine open subsets is zero. -/
theorem isZero_of_subsingleton (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))
    (h : ∀ U : X.affineOpens, Subsingleton (F.obj.obj (op U.1))) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  refine Sheaf.hom_ext (TopCat.Sheaf.hom_ext (F := F.obj) (F' := F) (isBasis_range_affineOpens X)
    fun U => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  have := h U
  exact Subsingleton.elim _ _

/-- Étale schemes have no differential forms of positive degree. -/
theorem isZero_X_succ [Etale s] (K : Scheme.DeRhamComplex s) (p : ℕ) :
    IsZero (K.complex.X ((p + 1 : ℕ) : ℤ)) := by
  refine isZero_of_subsingleton _ fun U => ?_
  let := Scheme.sectionsAlgebraOverSpec s U.1
  have h : (algebraMap E Γ(X, U.1)).Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of E)).inv))
    (HasRingHomProperty.appLE @Etale s inferInstance ⟨⊤, isAffineOpen_top _⟩ U le_top)
  have : Algebra.Etale E Γ(X, U.1) := h.toAlgebra
  have h1 : (⊤ : Submodule Γ(X, U.1) (⋀[Γ(X, U.1)]^(p + 1) Ω[Γ(X, U.1)⁄E])) ≤ ⊥ := by
    rw [← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [Subsingleton.elim f 0, AlternatingMap.map_zero]
    exact Submodule.zero_mem _
  have : Subsingleton (⋀[Γ(X, U.1)]^(p + 1) Ω[Γ(X, U.1)⁄E]) :=
    (Submodule.subsingleton_iff _).1 (subsingleton_of_bot_eq_top (top_le_iff.1 h1))
  exact (K.sectionsEquiv U (p + 1)).toEquiv.subsingleton

/-- The de Rham complex of an étale scheme is the sheaf of functions in degree zero. -/
theorem nonempty_iso_single [Etale s] (K : Scheme.DeRhamComplex s) :
    Nonempty (K.complex ≅ (CochainComplex.singleFunctor _ 0).obj (K.complex.X 0)) := by
  have : K.complex.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => K.isZero_X_of_neg i hi
  have : K.complex.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => by
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = (p + 1 : ℕ) := ⟨(i - 1).toNat, by omega⟩
    exact isZero_X_succ K p
  obtain ⟨M, ⟨e⟩⟩ := K.complex.exists_iso_single 0
  exact ⟨e ≪≫ (HomologicalComplex.single _ _ 0).mapIso
    ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).symm ≪≫
      HomologicalComplex.Hom.isoApp e.symm 0)⟩

/-- Maps from the constant sheaf `E` to `F` are global sections of `F`. -/
def constantHomEquiv (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)) :
    ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)).obj (ModuleCat.of E E) ⟶
      F) ≃ₗ[E] F.obj.obj (op ⊤) :=
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} E)
    (isTerminalTop (α := X.Opens))
  let e := (adj.homEquiv (ModuleCat.of E E) F).trans
    (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf E E _).toEquiv)
  { e with
    map_add' f g := by
      change (adj.homEquiv _ _ (f + g)).hom (1 : E) =
        (adj.homEquiv _ _ f).hom (1 : E) + (adj.homEquiv _ _ g).hom (1 : E)
      rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.homEquiv_unit]
      rfl
    map_smul' c f := by
      change (adj.homEquiv _ _ (c • f)).hom (1 : E) = c • (adj.homEquiv _ _ f).hom (1 : E)
      rw [adj.homEquiv_unit, adj.homEquiv_unit]
      rfl }

variable [HasDerivedCategory.{w} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E))]

/-- **De Rham cohomology in degree zero.** For a scheme `X` that is étale over `E` it is the space
of global sections of the sheaf of functions. -/
theorem nonempty_degreeZeroEquiv [Etale s] (K : Scheme.DeRhamComplex s) :
    Nonempty (K.cohomology 0 ≃ₗ[E] (K.complex.X 0).obj.obj (op ⊤)) := by
  obtain ⟨e⟩ := nonempty_iso_single K
  let θ : (DerivedCategory.Q.obj K.complex)⟦((0 : ℕ) : ℤ)⟧ ≅
      (DerivedCategory.singleFunctor _ 0).obj (K.complex.X 0) :=
    (shiftFunctorZero' _ _ Nat.cast_zero).app _ ≪≫ DerivedCategory.Q.mapIso e
  let S := DerivedCategory.singleFunctor (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E)) 0
  exact ⟨(Linear.homCongr E (Iso.refl _) θ).trans
    ((LinearEquiv.ofBijective (S.mapLinearMap E) ⟨S.map_injective, S.map_surjective⟩).symm.trans
      (constantHomEquiv _))⟩

/-- For an affine scheme that is étale over `E`, the de Rham cohomology in degree zero is the ring of
functions. -/
theorem nonempty_cohomology_zero_equiv [Etale s] [IsAffine X] (K : Scheme.DeRhamComplex s) :
    letI := Scheme.sectionsAlgebraOverSpec s ⊤
    Nonempty (K.cohomology 0 ≃ₗ[E] Γ(X, ⊤)) := by
  let := Scheme.sectionsAlgebraOverSpec s ⊤
  obtain ⟨e⟩ := nonempty_degreeZeroEquiv K
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  exact ⟨e.trans
    { (K.sectionsEquiv U 0).trans (exteriorPower.zeroEquiv _ _).toAddEquiv with
      map_smul' c x := by
        change exteriorPower.zeroEquiv _ _ (K.sectionsEquiv U 0 (c • x)) =
          c • exteriorPower.zeroEquiv _ _ (K.sectionsEquiv U 0 x)
        rw [K.sectionsEquiv_smul, map_smul, smul_eq_mul, Algebra.smul_def] }⟩

/-- A nonempty affine étale scheme has nonzero de Rham cohomology in degree zero. -/
theorem nontrivial_cohomology_zero [Etale s] [IsAffine X] [Nonempty X]
    (K : Scheme.DeRhamComplex s) : Nontrivial (K.cohomology 0) := by
  let := Scheme.sectionsAlgebraOverSpec s ⊤
  obtain ⟨e⟩ := nonempty_cohomology_zero_equiv K
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have := Scheme.component_nontrivial X ⊤
  exact e.toEquiv.nontrivial

end ComplementaryLemmas.DeRham
