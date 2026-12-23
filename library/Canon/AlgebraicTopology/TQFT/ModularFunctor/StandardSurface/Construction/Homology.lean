import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Loops and the first real homology of a space

Every class in the first real singular homology of a space is a combination of images of loops
on the circle.  No connectedness is needed: a path is closed up by chosen paths from a chosen
point of its path component, and in a cycle the chosen paths cancel.  Consequently the first
homology of a disjoint union is spanned by that of the two pieces, a loop lying in one of them.
Homotopic maps induce the same map on first homology.
-/

noncomputable section
open CategoryTheory Set Topology Hurewicz
open scoped Real

namespace StandardSurfaceConstruction

namespace Homology

/-- The loop that runs once around the circle at constant speed. -/
def turn : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * π * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- `turn` identifies the two ends of the interval and nothing else. -/
theorem turn_eq_turn {s t : unitInterval} (h : turn s = turn t) :
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * π * s) = Circle.exp (2 * π * t) from h)
  have hm' : (s : ℝ) = t + m := by
    have := Real.pi_pos
    apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    linarith
  have h₁ := s.2.1; have h₂ := s.2.2; have h₃ := t.2.1; have h₄ := t.2.2
  have hlo : -1 ≤ m := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ m)
  have hhi : m ≤ 1 := by exact_mod_cast (by linarith : (m : ℝ) ≤ 1)
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at hm'
    exact .inr ⟨.inl (Subtype.ext (show (s : ℝ) = 0 by linarith)),
      .inr (Subtype.ext (show (t : ℝ) = 1 by linarith))⟩
  · exact .inl (Subtype.ext (by simpa using hm'))
  · push_cast at hm'
    exact .inr ⟨.inr (Subtype.ext (show (s : ℝ) = 1 by linarith)),
      .inl (Subtype.ext (show (t : ℝ) = 0 by linarith))⟩

/-- Every loop factors through `turn`. -/
theorem exists_comp_turn {X : Type} [TopologicalSpace X] {b : X} (L : Path b b) :
    ∃ γ : C(Circle, X), ∀ t, γ (turn t) = L t := by
  have hsurj : Function.Surjective turn := fun z => by
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨⟨Int.fract (θ / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩
    simp only [Int.fract]
    push_cast
    field_simp
    ring
  have hq : IsQuotientMap turn.toContinuousMap :=
    turn.continuous.isClosedMap.isQuotientMap turn.continuous hsurj
  have hfac : Function.FactorsThrough L.toContinuousMap turn.toContinuousMap := fun s t h => by
    obtain rfl | ⟨rfl | rfl, rfl | rfl⟩ := turn_eq_turn h <;> simp
  exact ⟨hq.lift L.toContinuousMap hfac,
    fun t => DFunLike.congr_fun (hq.lift_comp L.toContinuousMap hfac) t⟩

/-- The chosen point of the path component of `x`. -/
def centre {X : Type} [TopologicalSpace X] (x : X) : X := (Quotient.mk (pathSetoid X) x).out

/-- A chosen path from the chosen point of the component of `x` to `x`. -/
def fromCentre {X : Type} [TopologicalSpace X] (x : X) : Path (centre x) x :=
  (Quotient.mk_out (s := pathSetoid X) x).somePath

/-- The ends of a path share their chosen point. -/
theorem centre_eq {X : Type} [TopologicalSpace X] {x y : X} (σ : Path x y) :
    centre x = centre y :=
  congrArg Quotient.out (Quotient.sound (s := pathSetoid X) ⟨σ⟩)

/-- The images of all maps from the circle span the first real homology. -/
theorem loopSpan : LoopSpan := by
  intro X _
  rw [eq_top_iff]
  rintro c -
  let A : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let φ : A ≃ₗ[ℝ] ℝ := LinearEquiv.refl ℝ ℝ
  let K := chains X A
  let S : Submodule ℝ (K.homology 1) := ⨆ γ : C(Circle, X), LinearMap.range (realH1Map γ)
  let T : Submodule ℝ (K.opcycles 1) := S.map (K.homologyι 1).hom
  -- A loop lies in the span, seen in chains modulo boundaries.
  have hloop : ∀ {b : X} (L : Path b b), (pathClass A L).hom (φ.symm 1) ∈ T := fun {b} L => by
    obtain ⟨γ, hγ⟩ := exists_comp_turn L
    refine ⟨realH1Map γ (loopClass φ (1 : Circle)
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk turn)))),
      Submodule.mem_iSup_of_mem γ (LinearMap.mem_range_self _ _), ?_⟩
    have hend : γ 1 = b := by simpa [turn] using hγ 0
    have himage : turn.map γ.continuous = L.cast hend hend := Path.ext (funext hγ)
    refine (congrArg (K.homologyι 1).hom (loopClass_map φ γ 1 _)).trans
      ((homologyι_loopClass_mk φ (turn.map γ.continuous)).trans ?_)
    rw [himage]
    rfl
  -- Modulo the span, the class of a one-simplex is the difference of the chosen paths to its ends.
  let V : K.X 0 ⟶ K.opcycles 1 :=
    (TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan A 0 |>.desc
      (Limits.Cofan.mk _ fun s => pathClass A (fromCentre (TopCat.toSSetObj₀Equiv s)))
  have hV : ∀ x : X, (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (TopCat.toSSetObj₀Equiv.symm x) ≫ V = pathClass A (fromCentre x) := fun x => by
    refine (((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan A 0).fac _ ⟨_⟩).trans ?_
    simp only [Limits.Cofan.mk_ι_app]
    exact congrArg (fun y : X => pathClass A (fromCentre y)) (Equiv.apply_symm_apply _ x)
  let q : K.opcycles 1 ⟶ ModuleCat.of ℝ (K.opcycles 1 ⧸ T) := ModuleCat.ofHom T.mkQ
  have hsimplex : K.pOpcycles 1 ≫ q = K.d 1 0 ≫ V ≫ q := by
    refine SSet.chainComplex_hom_ext (fun σ => gen_ext φ ?_)
    let p := simplexPath σ
    have hd : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ K.d 1 0 ≫ V =
        pathClass A (fromCentre (TopCat.toSSetObj₀Equiv
            ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ))) -
          pathClass A (fromCentre (TopCat.toSSetObj₀Equiv
            ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))) := by
      rw [← Category.assoc, ι_d_one, Preadditive.sub_comp, ← hV, ← hV,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hp : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ K.pOpcycles 1 = pathClass A p :=
      (pathClass_simplexPath A σ).symm
    rw [← Category.assoc, hp, ← Category.assoc (f := K.d 1 0), ← Category.assoc, hd]
    refine (Submodule.Quotient.eq T).2 ?_
    have := hloop (((fromCentre _).trans p).trans ((fromCentre _).symm.cast rfl (centre_eq p)))
    rw [pathClass_trans, pathClass_trans, pathClass_cast, pathClass_symm] at this
    show (pathClass A p - (pathClass A (fromCentre _) - pathClass A (fromCentre _))).hom
      (φ.symm 1) ∈ T
    convert this using 3
    abel
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (K.pOpcycles 1)).1 inferInstance
    ((K.homologyι 1).hom c)
  have hdy : (K.d 1 0).hom y = 0 := by
    rw [← K.p_fromOpcycles 1 0, ModuleCat.hom_comp, LinearMap.comp_apply, hy]
    exact congrArg (fun f => f.hom c) (K.homologyι_comp_fromOpcycles 1 0)
  have hc : T.mkQ ((K.homologyι 1).hom c) = 0 := by
    rw [← hy]
    exact (congrArg (fun f => f.hom y) hsimplex).trans
      (show q.hom (V.hom ((K.d 1 0).hom y)) = 0 by rw [hdy, map_zero, map_zero])
  obtain ⟨c', hc', he⟩ := (Submodule.Quotient.mk_eq_zero T).1 hc
  exact ((ModuleCat.mono_iff_injective (K.homologyι 1)).1 inferInstance he) ▸ hc'

end Homology

/-- Homotopic maps induce the same map on first real homology. -/
theorem h1Htpy : H1Htpy := fun _ _ _ _ f g ⟨H⟩ =>
  congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := TopCat.ofHom f)
      (g := TopCat.ofHom g) H (ModuleCat.of ℝ ℝ) 1)

/-- If loops span first homology, that of a disjoint union comes from the two pieces. -/
theorem h1Sum : LoopSpan → H1Sum := fun span => by
  intro X Y _ _
  rw [eq_top_iff, ← span (X ⊕ Y)]
  refine iSup_le fun γ => ?_
  have hclopen : IsClopen (γ ⁻¹' range Sum.inl) :=
    IsClopen.preimage ⟨isClosed_range_inl, isOpen_range_inl⟩ γ.continuous
  rcases isClopen_iff.1 hclopen with h | h
  · have hmem : ∀ w, γ w ∈ range (Sum.inr : Y → X ⊕ Y) := fun w => by
      rcases hw : γ w with x | y
      · exact absurd (h ▸ (show w ∈ γ ⁻¹' range Sum.inl from ⟨x, hw.symm⟩)) (notMem_empty w)
      · exact ⟨y, rfl⟩
    choose δ hδ using hmem
    have hc : Continuous δ :=
      IsEmbedding.inr.continuous_iff.2 (γ.continuous.congr fun w => (hδ w).symm)
    rw [show γ = (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp ⟨δ, hc⟩ from
      ContinuousMap.ext fun w => (hδ w).symm, realH1Map_comp]
    exact le_sup_of_le_right (LinearMap.range_comp_le_range _ _)
  · have hmem : ∀ w, γ w ∈ range (Sum.inl : X → X ⊕ Y) := fun w =>
      show w ∈ γ ⁻¹' range Sum.inl from h ▸ mem_univ w
    choose δ hδ using hmem
    have hc : Continuous δ :=
      IsEmbedding.inl.continuous_iff.2 (γ.continuous.congr fun w => (hδ w).symm)
    rw [show γ = (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp ⟨δ, hc⟩ from
      ContinuousMap.ext fun w => (hδ w).symm, realH1Map_comp]
    exact le_sup_of_le_left (LinearMap.range_comp_le_range _ _)

end StandardSurfaceConstruction
