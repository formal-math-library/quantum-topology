/-
The weight of a decorated cobordism acts by a character on every graph functor.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Monoidal
import Canon.Bordism.SumDiffeomorph
import Canon.DGGPR.CobordismOperations
import Canon.DGGPR.DecoratedSurface
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.ComponentLagrangian
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.CylinderCobordism
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.CGP.GluingExists.CoreFigure
import Canon.Lemmas.CGP.GluingExists.Cover
import Canon.Lemmas.CGP.GluingExists.Drawing
import Canon.Lemmas.CGP.GluingExists.EndGerm
import Canon.Lemmas.CGP.GluingExists.Fibre
import Canon.Lemmas.CGP.GluingExists.Joint
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.CGP.PositiveLoop
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.CGP.Union.Figure
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnique
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.DGGPR.LawsHold.FigureSeam
import Canon.Lemmas.DGGPR.LawsHold.GluingAssoc
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.DGGPR.LawsHold.Natural
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.LawsHold.UnionCongr
import Canon.Lemmas.DGGPR.LawsHold.UnionCylinder
import Canon.Lemmas.DGGPR.LawsHold.UnionGluing
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.DGGPR.Operations.CoreFigure
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.DGGPR.Operations.Gluing.Chart
import Canon.Lemmas.DGGPR.Operations.Gluing.FaceGerms
import Canon.Lemmas.DGGPR.Operations.Gluing.Graph
import Canon.Lemmas.DGGPR.Operations.Gluing.Joint
import Canon.Lemmas.DGGPR.Operations.Gluing.Seams
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.DGGPR.Universal.Laws
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Composition
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.RibbonGraph.InManifold
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The character of the weight

In a symmetric monoidal functor on decorated cobordisms, raising the weight by `j` multiplies the
map by `c ^ j` for one unit `c` of the field, the value of the empty cobordism of weight one: a
cobordism of weight `n + j` is the disjoint union of itself with weight `n` and the empty one of
weight `j`.

## Main results

* `DefectTQFT.MappingCylinder.exists_weightFactor`: the character.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT.MappingCylinder

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An endomorphism of the space of the empty surface is a scalar. -/
theorem exists_scalar (ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty)
    (e : obj DecoratedSurface.empty ⟶ obj DecoratedSurface.empty) :
    ∃ c : k, e = c • 𝟙 (obj DecoratedSurface.empty) := by
  refine ⟨(ε.hom ≫ e ≫ ε.inv).hom (1 : k), ?_⟩
  have hs : ε.hom ≫ e ≫ ε.inv = (ε.hom ≫ e ≫ ε.inv).hom (1 : k) • 𝟙 (𝟙_ (ModuleCat.{w} k)) :=
    ModuleCat.hom_ext (LinearMap.ext_ring (by
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
      exact (mul_one _).symm))
  have h := congrArg (fun q => ε.inv ≫ q ≫ ε.hom) hs
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Linear.comp_smul, Linear.smul_comp, Category.id_comp] using h

variable (hZ : IsGraphFunctor obj map μ ε)
include hZ

/-- Raising the weight of a cobordism multiplies its map by the scalar of the empty cobordism of
that weight. -/
theorem map_reweight_add {I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (hI : I.IsMappingCylinder (Diffeomorph.refl _ _ _)) {j : ℤ} {c : k}
    (hc : map (reweight I j) = c • 𝟙 (obj DecoratedSurface.empty))
    {S T : DecoratedSurface C} (M : DecoratedCobordism S T) :
    map (reweight M (M.weight + j)) = c • map M := by
  obtain ⟨U, -, hU⟩ := DecoratedCobordism.exists_isDisjointUnion M I
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty T)
  obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.sumEmpty S)
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing U A
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing B M
  have hnat := (cobordismLaws C).empty_natural M I U A B X Y hI hU hA hB hX hY
  have hw : U.weight = M.weight := by
    obtain ⟨-, -, -, -, hwU⟩ := hU
    obtain ⟨-, -, -, hwI⟩ := hI
    rw [hwU, hwI, add_zero]
  have hU' : M.IsDisjointUnion (reweight I j) (reweight U (M.weight + j)) := by
    obtain ⟨ψ, hψ, hf₁, hf₂, -⟩ := hU
    exact ⟨ψ, hψ, hf₁, hf₂, rfl⟩
  have hX' : (reweight U (M.weight + j)).IsGluing A (reweight X (X.weight + j)) := by
    obtain ⟨j₁, j₂, hg, hsupp, hf₁, hf₂, β, hβ, hwX⟩ := hX
    refine ⟨j₁, j₂, hg, hsupp, hf₁, hf₂, β, hβ, ?_⟩
    show X.weight + j = M.weight + j + A.weight - _
    rw [hwX, hw]
    simp only [reweight]
    ring
  have hY' : B.IsGluing (reweight M (M.weight + j)) (reweight Y (Y.weight + j)) := by
    obtain ⟨j₁, j₂, hg, hsupp, hf₁, hf₂, β, hβ, hwY⟩ := hY
    refine ⟨j₁, j₂, hg, hsupp, hf₁, hf₂, β, hβ, ?_⟩
    show Y.weight + j = B.weight + (M.weight + j) - _
    rw [hwY]
    simp only [reweight]
    ring
  have hnat' : (reweight X (X.weight + j)).IsDiffeomorphic (reweight Y (Y.weight + j)) := by
    obtain ⟨ψ, hψ, hfig, hwt⟩ := hnat
    exact ⟨ψ, hψ, hfig, congrArg (· + j) hwt⟩
  have hμ := hZ.μ_natural M (reweight I j) (reweight U (M.weight + j)) hU'
  have h1 := hZ.map_congr _ _ hnat'
  rw [hZ.map_comp _ _ _ hX', hZ.map_comp _ _ _ hY'] at h1
  have hAr := hZ.right_unitality T A hA
  have hBr := hZ.right_unitality S B hB
  have hBe : map B = (μ S DecoratedSurface.empty).inv ≫ (obj S ◁ ε.inv) ≫ (ρ_ (obj S)).hom := by
    rw [hBr, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc]
  have hBi : IsIso (map B) := by
    rw [hBe]
    infer_instance
  rw [← cancel_epi (map B), ← h1, Linear.comp_smul]
  calc map (reweight U (M.weight + j)) ≫ map A
      = (μ S DecoratedSurface.empty).inv ≫ (map M ⊗ₘ map (reweight I j)) ≫
          (μ T DecoratedSurface.empty).hom ≫ map A := by
        rw [← Category.assoc (map M ⊗ₘ _), hμ, Category.assoc, Iso.inv_hom_id_assoc]
    _ = c • ((μ S DecoratedSurface.empty).inv ≫ (map M ▷ obj DecoratedSurface.empty) ≫
          (obj T ◁ ε.inv) ≫ (ρ_ (obj T)).hom) := by
        rw [hc, hAr, whiskerLeft_inv_hom_assoc, MonoidalCategory.tensorHom_def,
          MonoidalLinear.whiskerLeft_smul (R := k), MonoidalCategory.whiskerLeft_id]
        simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id]
    _ = c • (map B ≫ map M) := by
        rw [hBe, ← whisker_exchange_assoc, rightUnitor_naturality]
        simp only [Category.assoc]

/-- **The character of the weight**: for one unit `c`, raising the weight by `j` multiplies the
map by `c ^ j`. -/
theorem exists_weightFactor : ∃ c : kˣ, ∀ {S T : DecoratedSurface C}
    (M : DecoratedCobordism S T) (n : ℤ),
    map (reweight M n) = ((c ^ (n - M.weight) : kˣ) : k) • map M := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl
    (DecoratedSurface.empty : DecoratedSurface C)
  have hw : I.weight = 0 := by
    obtain ⟨-, -, -, hwI⟩ := hI
    exact hwI
  choose a ha using fun j : ℤ => exists_scalar ε (map (reweight I j))
  have hadd : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (j : ℤ),
      map (reweight M (M.weight + j)) = a j • map M := fun M j => map_reweight_add hZ hI (ha j) M
  have hid : map (reweight I 0) = 𝟙 (obj DecoratedSurface.empty) := by
    rw [show reweight I 0 = I from hw ▸ rfl]
    exact hZ.map_id _ I hI
  let one : k → (𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k)) := fun x => x • 𝟙 _
  have hinj : ∀ x y : k, x • 𝟙 (obj DecoratedSurface.empty) = y • 𝟙 _ → x = y := fun x y h => by
    have h' : one x = one y := by
      have := congrArg (fun q => ε.hom ≫ q ≫ ε.inv) h
      simpa [one] using this
    simpa [one] using congrArg (fun q : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ _ => q.hom (1 : k)) h'
  have hmul : ∀ i j : ℤ, a (i + j) = a i * a j := fun i j => hinj _ _ (by
    rw [← ha, mul_smul, ← ha, ← hadd (reweight I j) i, show (reweight I j).weight = j from rfl,
      add_comm i j]
    rfl)
  have h0 : a 0 = 1 := hinj _ _ (by rw [← ha, hid, one_smul])
  let c : kˣ := ⟨a 1, a (-1), by rw [← hmul, show (1 : ℤ) + -1 = 0 from rfl, h0],
    by rw [← hmul, show (-1 : ℤ) + 1 = 0 from rfl, h0]⟩
  have hpow : ∀ j : ℤ, ((c ^ j : kˣ) : k) = a j := by
    intro j
    induction j using Int.induction_on with
    | zero => simp [h0]
    | succ n ih => rw [zpow_add_one, Units.val_mul, ih, hmul]
    | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, hmul]; rfl
  refine ⟨c, fun M n => ?_⟩
  rw [hpow, ← hadd M (n - M.weight), add_sub_cancel]

end DefectTQFT.MappingCylinder

end
