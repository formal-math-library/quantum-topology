import Canon.ClassicalLanglands.DModule.CharacteristicVariety
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.HolonomicDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.ModuleLocalization

/-!
# Direct images of holonomic D-modules in charts

Let `U` be an affine open with coordinates and `V ≤ U` a quasi-compact open. If each point of `V`
lies in a basic open of `U` inside `V` on which the sections of a `D_X`-module have characteristic
variety of dimension at most `n`, then so have its sections on `V` as a module over `D_X(U)`. Applied to `V = U ⊓ W` for a
quasi-compact open immersion `j : W → X` these are the sections of the direct image over the chart
`U`, which is hence holonomic.

## Main results

* `ClassicalLanglands.hasCharDimLE_dSections_of_le`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

omit [CharZero k] in
/-- Constants act on sections through the functions. -/
theorem mulOn_algebraMap (V : X.left.Opens) (a : k) :
    mulOn X V (algebraMap k Γ(X.left, V) a) = algebraMap k (differentialOperatorsOn X V) a := by
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
  change restrictSections X W.2 (algebraMap k Γ(X.left, V) a) * s = a • s
  rw [AlgHom.commutes, Algebra.smul_def]

/-- The frame of a chart is over `k`. -/
theorem differentialFrameOn_coeff_algebraMap {W : X.left.Opens} (hW : IsAffineOpen W)
    (d : CoordinateSystem k Γ(X.left, W) (Fin n)) (a : k) :
    (differentialFrameOn X hW d).coeff (algebraMap k Γ(X.left, W) a) =
      algebraMap k (differentialOperatorsOn X W) a :=
  (coe_differentialFrameOn_coeff X hW d _).trans (mulOn_algebraMap W a)

/-- Holonomic sections on a basic open have growth `n` over the operators of the chart. -/
theorem hasGrowth_dSections_basicOpen [Smooth X.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : Γ(X.left, U)) {σ : Type*} [Finite σ]
    {gen : σ → Γ(X.left, U)} (hgen : Algebra.adjoin k (Set.range gen) = ⊤)
    (h : (differentialFrameBasicOpen X hU g c).HasCharDimLE (dSections M (X.left.basicOpen g)) n) :
    letI := Module.compHom (dSections M (X.left.basicOpen g))
      (restrictOperators X (X.left.basicOpen_le g)).toRingHom
    letI := Module.compHom (dSections M (X.left.basicOpen g))
      (algebraMap k (differentialOperatorsOn X (X.left.basicOpen g)))
    (differentialFrameOn X hU c).HasGrowth k gen (dSections M (X.left.basicOpen g)) n := by
  let := Module.compHom (dSections M (X.left.basicOpen g))
    (restrictOperators X (X.left.basicOpen_le g)).toRingHom
  let := Module.compHom (dSections M (X.left.basicOpen g))
    (algebraMap k (differentialOperatorsOn X (X.left.basicOpen g)))
  have : IsScalarTower k (differentialOperatorsOn X (X.left.basicOpen g))
      (dSections M (X.left.basicOpen g)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (differentialOperatorsOn X U) (dSections M (X.left.basicOpen g)) :=
    IsScalarTower.of_algebraMap_smul fun a m =>
      congrArg (fun P : differentialOperatorsOn X (X.left.basicOpen g) => P • m)
        ((restrictOperators X (X.left.basicOpen_le g)).commutes a)
  have := smooth_sections (X := X) hU
  have := smooth_sections (X := X) (hU.basicOpen g)
  exact (DifferentialFrame.HasCharDimLE.restrict (restrictSections X (X.left.basicOpen_le g))
    (restrictOperators X (X.left.basicOpen_le g)).toRingHom
    (differentialFrameOn_coeff_algebraMap hU c)
    (differentialFrameOn_coeff_algebraMap (hU.basicOpen g) _) c.coord
    (fun a b => c.deriv_coord a b) (restrictOperators_coeff X hU g c)
    (restrictOperators_op X hU g c) (fun _ _ => rfl) h).hasGrowth
    (differentialFrameOn_coeff_algebraMap hU c) hgen

/-- The sections over a quasi-compact open of a chart of a module that is holonomic on the basic
opens inside it are holonomic over the operators of the chart. -/
theorem hasCharDimLE_dSections_of_le [Smooth X.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {V : X.left.Opens} (hVU : V ≤ U)
    (hV : IsCompact (V : Set X.left))
    (h : ∀ x ∈ V, ∃ g : Γ(X.left, U), X.left.basicOpen g ≤ V ∧ x ∈ X.left.basicOpen g ∧
      (differentialFrameBasicOpen X hU g c).HasCharDimLE (dSections M (X.left.basicOpen g)) n) :
    letI := Module.compHom (dSections M V) (restrictOperators X hVU).toRingHom
    (differentialFrameOn X hU c).HasCharDimLE (dSections M V) n := by
  classical
  let := Module.compHom (dSections M V) (restrictOperators X hVU).toRingHom
  choose g hgV hxg hg' using fun x : V => h x.1 x.2
  obtain ⟨S, hS⟩ := hV.elim_finite_subcover (fun x : V => (X.left.basicOpen (g x) : Set X.left))
    (fun x => (X.left.basicOpen (g x)).isOpen) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩
  -- every module here is a vector space over `k` through its operators
  let := Module.compHom (dSections M V) (algebraMap k (differentialOperatorsOn X U))
  have : IsScalarTower k (differentialOperatorsOn X U) (dSections M V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let inst (i : S) : Module (differentialOperatorsOn X U)
      (dSections M (X.left.basicOpen (g i.1))) :=
    Module.compHom _ (restrictOperators X (X.left.basicOpen_le (g i.1))).toRingHom
  let instk (i : S) : Module k (dSections M (X.left.basicOpen (g i.1))) :=
    Module.compHom _ (algebraMap k (differentialOperatorsOn X (X.left.basicOpen (g i.1))))
  have (i : S) : IsScalarTower k (differentialOperatorsOn X U)
      (dSections M (X.left.basicOpen (g i.1))) := IsScalarTower.of_algebraMap_smul fun a m =>
    congrArg (fun P : differentialOperatorsOn X (X.left.basicOpen (g i.1)) => P • m)
      ((restrictOperators X (X.left.basicOpen_le (g i.1))).commutes a)
  have := smooth_sections (X := X) hU
  obtain ⟨t, ht⟩ := (inferInstance : Algebra.FiniteType k Γ(X.left, U)).out
  have hg : Algebra.adjoin k (Set.range (Subtype.val : t → Γ(X.left, U))) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact ht
  have hgrowth (i : S) : (differentialFrameOn X hU c).HasGrowth k (Subtype.val : t → _)
      (dSections M (X.left.basicOpen (g i.1))) n :=
    hasGrowth_dSections_basicOpen hU c (g i.1) hg (hg' i.1)
  let e : dSections M V →ₗ[differentialOperatorsOn X U]
      ∀ i : S, dSections M (X.left.basicOpen (g i.1)) :=
    { toFun := fun s i => restrictModule X M (hgV i.1) s
      map_add' := fun s s' => funext fun i => map_add _ s s'
      map_smul' := fun P s => funext fun i => restrictModule_smul X M (hgV i.1) _ s }
  have he : Function.Injective e := fun s s' hss => by
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun i : S => X.left.basicOpen (g i.1)) V
      (fun i => homOfLE (hgV i.1)) (fun x hx => ?_) s s' fun i => congrFun hss i
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hS hx)
    exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, hxi⟩
  exact ((DifferentialFrame.HasGrowth.pi hgrowth).of_injective e he).hasCharDimLE
    (differentialFrameOn_coeff_algebraMap hU c) c.coord (fun a b => c.deriv_coord a b) hg

end ClassicalLanglands
