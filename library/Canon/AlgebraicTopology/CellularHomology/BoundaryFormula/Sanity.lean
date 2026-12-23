import Canon.AlgebraicTopology.CellularHomology.BoundaryFormula
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

open CategoryTheory Limits Topology

noncomputable section

namespace Topology.IsCWMooreSpace.Sanity

instance instCWSpacePUnit : CWSpace PUnit.{1} := {}

instance instCWSpacePEmpty : CWSpace PEmpty.{1} := {}

instance instCWSpaceBool : CWSpace Bool := {}

theorem not_mono_of_two_summands {J : Type} {a b : J} (hab : a ≠ b)
    (g : (∐ fun _ : J => ModuleCat.of ℤ ℤ) ⟶ ModuleCat.of ℤ ℤ) : ¬ Mono g := by
  classical
  intro hg
  have hlin : ∀ (u : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (x : ℤ), u.hom x = x * u.hom 1 :=
    fun u x => by rw [← smul_eq_mul x (u.hom 1), ← map_smul, smul_eq_mul, mul_one]
  have comm : ∀ u v : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ, u ≫ v = v ≫ u := fun u v =>
    ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [hlin v (u.hom x), hlin u (v.hom x), hlin u x, hlin v x]
      ring)
  have key : (Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) b ≫ g) ≫
      Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a =
      (Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ g) ≫
        Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) b := by
    rw [← cancel_mono g]
    simpa only [Category.assoc] using
      comm (Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) b ≫ g)
        (Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ g)
  let p : J → ((∐ fun _ : J => ModuleCat.of ℤ ℤ) ⟶ ModuleCat.of ℤ ℤ) := fun c =>
    Sigma.desc fun j => if j = c then 𝟙 _ else 0
  have hιa : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ p a = 𝟙 _ := by simp [p]
  have hιab : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ p b = 0 := by simp [p, hab]
  have hιb : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) b ≫ p b = 𝟙 _ := by simp [p]
  have h1 : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a ≫ g = 0 := by
    have := congrArg (· ≫ p b) key
    simp only [Category.assoc, hιab, hιb, comp_zero, Category.comp_id] at this
    exact this.symm
  have h2 : Sigma.ι (fun _ : J => ModuleCat.of ℤ ℤ) a = 0 :=
    (cancel_mono g).1 (by rw [h1, zero_comp])
  have h3 : 𝟙 (ModuleCat.of ℤ ℤ) = 0 := by rw [← hιa, h2, zero_comp]
  have := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1) h3
  simp at this

theorem not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h => by
  have := ModuleCat.subsingleton_of_isZero h
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

theorem isZero_singularHomology_of_totallyDisconnected (X : Type) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] {i : ℕ} (hi : i ≠ 0) :
    IsZero ((TopCat.singularHomology ℤ i).obj (TopCat.of X)) :=
  have : TotallyDisconnectedSpace (TopCat.of X) := inferInstanceAs (TotallyDisconnectedSpace X)
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) i (ModuleCat.of ℤ ℤ) (TopCat.of X) hi

theorem not_simplyConnectedSpace_circle : ¬ SimplyConnectedSpace Circle := by
  intro _
  let γ : Path (1 : Circle) 1 :=
    { toFun := fun t => Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : (Path.refl (1 : Circle)).toContinuousMap.HomotopicRel γ.toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic _ _
  have key := IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel Circle.isCoveringMap_exp h 0
    (by simp) (by simp [γ])
  have hγ : (⟨fun t => 2 * Real.pi * t, by fun_prop⟩ : C(unitInterval, ℝ)) =
      IsCoveringMap.liftPath Circle.isCoveringMap_exp γ.toContinuousMap 0 (by simp [γ]) := by
    rw [IsCoveringMap.eq_liftPath_iff']
    exact ⟨funext fun _ => rfl, by simp⟩
  have hc : IsCoveringMap.liftPath Circle.isCoveringMap_exp
      (Path.refl (1 : Circle)).toContinuousMap 0 (by simp) = .const unitInterval 0 :=
    IsCoveringMap.liftPath_const Circle.isCoveringMap_exp (by simp)
  rw [← hγ, hc] at key
  simp [Real.pi_ne_zero] at key

theorem isCWMooreSpace_punit (n : ℕ) [NeZero n] : IsCWMooreSpace PUnit.{1} n PUnit.{1} where
  nonempty_iso_homology :=
    ⟨(isZero_singularHomology_of_totallyDisconnected PUnit (NeZero.ne n)).iso
      (ModuleCat.isZero_of_subsingleton _)⟩
  isZero_homology _ hi₀ _ := isZero_singularHomology_of_totallyDisconnected PUnit hi₀
  isIso_augmentation :=
    have : PathConnectedSpace (TopCat.of PUnit.{1}) := inferInstanceAs (PathConnectedSpace PUnit)
    inferInstance
  simplyConnectedSpace _ := inferInstance

theorem isCWMooreSpace_punit_one : IsCWMooreSpace PUnit.{1} 1 PUnit.{1} :=
  isCWMooreSpace_punit 1

theorem not_isCWMooreSpace_int_punit (n : ℕ) [NeZero n] : ¬ IsCWMooreSpace ℤ n PUnit.{1} := by
  rintro ⟨⟨e⟩, -, -, -⟩
  exact not_isZero_int
    ((isZero_singularHomology_of_totallyDisconnected PUnit (NeZero.ne n)).of_iso e.symm)

theorem not_isCWMooreSpace_pempty (G : Type) [AddCommGroup G] (n : ℕ) [NeZero n] :
    ¬ IsCWMooreSpace G n PEmpty.{1} := by
  rintro ⟨-, -, hε, -⟩
  have : IsEmpty (ZerothHomotopy (TopCat.of PEmpty.{1})) :=
    ⟨fun z => Quotient.inductionOn (motive := fun _ => False) z fun x => isEmptyElim x⟩
  have hZ : IsZero (∐ fun _ : ZerothHomotopy (TopCat.of PEmpty.{1}) => ModuleCat.of ℤ ℤ) :=
    (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun a => isEmptyElim a)
  exact not_isZero_int ((hZ.of_iso (TopCat.singularHomology₀Iso _ _)).of_iso
    (asIso (TopCat.singularHomology₀ε (TopCat.of PEmpty.{1}) (ModuleCat.of ℤ ℤ))).symm)

theorem not_isCWMooreSpace_bool (G : Type) [AddCommGroup G] (n : ℕ) [NeZero n] :
    ¬ IsCWMooreSpace G n Bool := by
  rintro ⟨-, -, hε, -⟩
  have hab : ZerothHomotopy.mk (X := TopCat.of Bool) true ≠ ZerothHomotopy.mk false := by
    intro h
    have γ := (Quotient.exact h : Joined (X := TopCat.of Bool) true false).somePath
    have hc := PreconnectedSpace.constant (Y := Bool) inferInstance γ.continuous
      (x := 0) (y := 1)
    simp only [Path.source, Path.target] at hc
    exact Bool.noConfusion hc
  exact not_mono_of_two_summands hab
    ((TopCat.singularHomology₀Iso (TopCat.of Bool) (ModuleCat.of ℤ ℤ)).inv ≫
      TopCat.singularHomology₀ε (TopCat.of Bool) (ModuleCat.of ℤ ℤ)) inferInstance

theorem isCWMooreSpace_one_iff (G : Type) [AddCommGroup G] (X : Type) [TopologicalSpace X]
    [CWSpace X] : IsCWMooreSpace G 1 X ↔
      (Nonempty ((TopCat.singularHomology ℤ 1).obj (TopCat.of X) ≅ ModuleCat.of ℤ G) ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 1 → IsZero ((TopCat.singularHomology ℤ i).obj (TopCat.of X))) ∧
      IsIso (TopCat.singularHomology₀ε (TopCat.of X) (ModuleCat.of ℤ ℤ))) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun ⟨a, b, c⟩ => ⟨a, b, c, fun h => absurd h (lt_irrefl 1)⟩⟩

theorem isCWMooreSpace_int_one_circle_of_homology [CWSpace Circle]
    (h₁ : Nonempty ((TopCat.singularHomology ℤ 1).obj (TopCat.of Circle) ≅ ModuleCat.of ℤ ℤ))
    (h₂ : ∀ i : ℕ, 2 ≤ i → IsZero ((TopCat.singularHomology ℤ i).obj (TopCat.of Circle))) :
    IsCWMooreSpace ℤ 1 Circle ∧ ¬ SimplyConnectedSpace Circle :=
  ⟨(isCWMooreSpace_one_iff ℤ Circle).2 ⟨h₁, fun i hi₀ hi₁ => h₂ i (by omega),
      have : PathConnectedSpace (TopCat.of Circle) := inferInstanceAs (PathConnectedSpace Circle)
      inferInstance⟩,
    not_simplyConnectedSpace_circle⟩

end Topology.IsCWMooreSpace.Sanity
