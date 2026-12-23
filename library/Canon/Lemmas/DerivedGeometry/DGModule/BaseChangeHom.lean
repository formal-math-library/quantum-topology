import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Base change of maps of semifree modules

Base change along a map of dg algebras is functorial in maps of semifree modules.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.map_extend`: a semilinear map applied to a combination.
* `DerivedGeometry.SemifreeModule.baseChangeHom`: the base change of a map.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B)

/-- A semilinear map applied to a combination is the combination of the images with the
coefficients pushed forward. -/
theorem map_extend (M : SemifreeModule A) {P : DGModule A} {Q : DGModule B}
    (F : P.carrier →+ Q.carrier) (hF : ∀ a x, F (a • x) = φ.toAlgHom a • F x)
    (v : M.basis → P.carrier) (x : M.basis →₀ A.carrier) :
    F (M.extend P v x) = Finsupp.linearCombination B.carrier (fun i => F (v i))
      (x.mapRange φ.toAlgHom (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, Finsupp.mapRange_add (map_add φ.toAlgHom), map_add]
  | single i a =>
    rw [Finsupp.linearCombination_single, hF, Finsupp.mapRange_single,
      Finsupp.linearCombination_single]

variable {M N P : SemifreeModule A}

/-- The image of a generator of the base change under `toBaseChange`. -/
theorem toBaseChange_gen (i : M.basis) :
    M.toBaseChange φ (Finsupp.single i 1) = ((M.baseChange φ).gen i).val := by
  refine (Finsupp.mapRange.addMonoidHom_apply _ _).trans
    ((Finsupp.mapRange_single (hf := map_zero φ.toAlgHom.toRingHom.toAddMonoidHom)).trans ?_)
  exact congrArg _ (map_one φ.toAlgHom)

/-- The base change of a map of semifree modules. -/
noncomputable def baseChangeHom (f : M.toDGModule ⟶ N.toDGModule) :
    (M.baseChange φ).toDGModule ⟶ (N.baseChange φ).toDGModule :=
  (M.baseChange φ).lift (fun i => N.toBaseChange φ (f.toLinearMap (M.gen i).val))
    (fun i => N.toBaseChange_mem φ (f.map_mem (M.gen_mem i)))
    (fun i => (N.toBaseChange_d φ _).symm.trans
      ((congrArg (N.toBaseChange φ) (M.d_apply_gen f i)).trans
        (M.map_extend φ (P := N.toDGModule) (Q := (N.baseChange φ).toDGModule)
          (N.toBaseChange φ) (N.toBaseChange_smul φ) _ _)))

theorem baseChangeHom_gen (f : M.toDGModule ⟶ N.toDGModule) (i : M.basis) :
    (baseChangeHom φ f).toLinearMap ((M.baseChange φ).gen i).val =
      N.toBaseChange φ (f.toLinearMap (M.gen i).val) :=
  (M.baseChange φ).lift_gen _ _ _ i

/-- The base change of a map commutes with `m ↦ 1 ⊗ m`. -/
theorem baseChangeHom_toBaseChange (f : M.toDGModule ⟶ N.toDGModule)
    (x : M.basis →₀ A.carrier) :
    (baseChangeHom φ f).toLinearMap (M.toBaseChange φ x) =
      N.toBaseChange φ (f.toLinearMap x) := by
  rw [M.apply_eq_extend f x]
  refine ((M.baseChange φ).apply_eq_extend (baseChangeHom φ f) _).trans ?_
  refine Eq.trans ?_ (M.map_extend φ (P := N.toDGModule) (Q := (N.baseChange φ).toDGModule)
    (N.toBaseChange φ) (N.toBaseChange_smul φ) _ x).symm
  exact congrArg (fun w => Finsupp.linearCombination B.carrier w (M.toBaseChange φ x))
    (funext (baseChangeHom_gen φ f))

theorem baseChangeHom_id : baseChangeHom φ (𝟙 M.toDGModule) = 𝟙 _ := by
  refine (M.baseChange φ).hom_ext fun i => ?_
  exact (baseChangeHom_gen φ (𝟙 M.toDGModule) i).trans (toBaseChange_gen φ i)

theorem baseChangeHom_comp (f : M.toDGModule ⟶ N.toDGModule) (g : N.toDGModule ⟶ P.toDGModule) :
    baseChangeHom φ (f ≫ g) = baseChangeHom φ f ≫ baseChangeHom φ g := by
  refine (M.baseChange φ).hom_ext fun i => ?_
  refine (baseChangeHom_gen φ (f ≫ g) i).trans ?_
  refine Eq.trans ?_ (congrArg (baseChangeHom φ g).toLinearMap (baseChangeHom_gen φ f i)).symm
  exact (baseChangeHom_toBaseChange φ g _).symm

theorem baseChangeHom_add (f g : M.toDGModule ⟶ N.toDGModule) :
    baseChangeHom φ (f + g) = baseChangeHom φ f + baseChangeHom φ g := by
  refine (M.baseChange φ).hom_ext fun i => ?_
  refine (baseChangeHom_gen φ (f + g) i).trans ((map_add (N.toBaseChange φ) _ _).trans ?_)
  exact congrArg₂ (· + ·) (baseChangeHom_gen φ f i).symm (baseChangeHom_gen φ g i).symm

end DerivedGeometry.SemifreeModule
