import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.ChainMaps
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.HorizontalUnary
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.HorizontalUniversal

/-!
# Horizontal maps are maps of complexes of D-modules

On smooth schemes over a field of characteristic zero a horizontal multilinear map factors through
a universal one by a map of complexes of D-modules, and maps of complexes that are horizontal in
one variable are linear over differential operators.

## Main results

* `DerivedGeometry.isHorizontalMultilinear_ofHom_iff`;
* `DerivedGeometry.isHorizontalMultilinear_iff_existsUnique_postcomp`.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap)
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] sectionsAlgebra

/-- Forgetting the action of differential operators is faithful. -/
instance forgetAction_faithful {R : Type u} [CommRing R] (X : Over (Spec (CommRingCat.of R))) :
    (forgetAction X).Faithful :=
  have : (forgetAction X ⋙ Scheme.Modules.toAbSheaf (X := X.left)).Faithful :=
    inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).Faithful
  Functor.Faithful.of_comp _ (Scheme.Modules.toAbSheaf (X := X.left))

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]

/-- A map of complexes that commutes with vector fields is one of complexes of D-modules. -/
theorem exists_forgetActionComplex_map_eq
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}
    (ψ : (forgetActionComplex Y).obj K ⟶ (forgetActionComplex Y).obj L)
    (h : ∀ (n : ℤ) (T : Y.left.Opens) (v : differentialOperatorsOn Y T), IsVectorField v →
      ∀ s : DSections (K.X n) T,
        (ψ.f n).app T (operatorSMul (K.X n) v s) = operatorSMul (L.X n) v ((ψ.f n).app T s)) :
    ∃ φ : K ⟶ L, (forgetActionComplex Y).map φ = ψ := by
  choose g hg using fun n => exists_forgetAction_map_eq (ψ.f n) (h n)
  refine ⟨{ f := g, comm' := fun i j _ => (forgetAction Y).map_injective ?_ },
    HomologicalComplex.hom_ext _ _ hg⟩
  rw [Functor.map_comp, Functor.map_comp, hg, hg]
  exact ψ.comm i j

/-- In one variable over the identity the horizontal maps are the maps of complexes of
D-modules. -/
theorem isHorizontalMultilinear_ofHom_iff
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}
    (ψ : (forgetActionComplex Y).obj K ⟶ (forgetActionComplex Y).obj L) :
    IsHorizontalMultilinear (f := 𝟙 Y) (K := fun _ : Fin 1 => K) (L := L)
        (ComplexMultilinearMap.ofHom (K := fun _ : Fin 1 => (forgetActionComplex Y).obj K) ψ) ↔
      ∃ φ : K ⟶ L, (forgetActionComplex Y).map φ = ψ := by
  refine ⟨fun h => exists_forgetActionComplex_map_eq ψ
    (commutes_vectorField_of_isHorizontal ψ h), ?_⟩
  rintro ⟨φ, rfl⟩
  exact isHorizontalMultilinear_ofHom (K := fun _ : Fin 1 => K) φ

variable {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {T L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}

omit [CharZero k] [Smooth Y.hom] in
/-- A horizontal map followed by a map of complexes of D-modules is horizontal. -/
theorem IsHorizontalMultilinear.postcomp
    {u : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Y).obj T)} (hu : IsHorizontalMultilinear u) (g : T ⟶ L) :
    IsHorizontalMultilinear (L := L) (u.postcomp ((forgetActionComplex Y).map g)) := by
  intro U x n r c m hx U' h v hv
  let a (W : Y.left.Opens) := (DModuleMap.ofHom (g.f n)).app W
  have key : ∀ (w : differentialOperatorsOn Y U') (z : DSections (T.X n) U'),
      a U' (operatorSMul (T.X n) w z) = operatorSMul (L.X n) w (a U' z) := fun w z =>
    ((g.f n).val.app (op U')).hom.map_smul
      (show (differentialOperatorSheaf Y).obj.obj (op U') from w) z
  have nat : ∀ z : DSections (T.X n) (f.left ⁻¹ᵁ U), a U' (restrictDSection (T.X n) h z) =
      restrictDSection (L.X n) h (a (f.left ⁻¹ᵁ U) z) :=
    fun z => PresheafOfModules.naturality_apply (g.f n).val (homOfLE h).op z
  refine (congrArg (operatorSMul (L.X n) v) (nat _)).symm.trans ((key v _).symm.trans ?_)
  refine (congrArg (a U') (hu U x n r c m hx U' h v hv)).trans ((map_sum _ _ _).trans ?_)
  exact Finset.sum_congr rfl fun b _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ =>
    (key _ _).trans (congrArg _ (nat _)))

/-- A multilinear map is horizontal exactly when it is a universal horizontal map followed by a map
of complexes of D-modules, which is then unique. -/
theorem isHorizontalMultilinear_iff_existsUnique_postcomp [Smooth X.hom]
    {u : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Y).obj T)} (hu : u.IsUniversal) (hu' : IsHorizontalMultilinear u)
    (φ : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Y).obj L)) :
    IsHorizontalMultilinear φ ↔
      ∃! g : T ⟶ L, u.postcomp ((forgetActionComplex Y).map g) = φ := by
  refine ⟨fun hφ => ?_, fun ⟨g, hg, _⟩ => hg ▸ hu'.postcomp g⟩
  let ψ := hu.homEquiv φ
  have hψ : u.postcomp ψ = φ := hu.homEquiv.symm_apply_apply φ
  have hval : ∀ n U (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U),
      (ψ.f n).app (f.left ⁻¹ᵁ U) (u.app U x n) = φ.app U x n := fun n U x =>
    hu.homEquiv_app φ U x n
  obtain ⟨g, hg⟩ := exists_forgetActionComplex_map_eq ψ fun n W v hv t =>
    map_operatorSMul_of_values hu (B := L.X n) (ψ.f n) (fun U hU d cs W' h v' hv' y => by
      have hm := fun a => representsDerivative_coordinate ((K a).X (y a).1) hU cs (y a).2
      refine Eq.trans ?_ (congrArg (fun t => operatorSMul (L.X n) v' (restrictDSection (L.X n) h t))
        (hval n U y)).symm
      refine ((congrArg ((ψ.f n).app W').hom (hu' U y n _ _ _ hm W' h v' hv')).trans ?_).trans
        (hφ U y n _ _ _ hm W' h v' hv').symm
      refine (map_sum ((ψ.f n).app W').hom _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
      refine (map_sum ((ψ.f n).app W').hom _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      refine ((ψ.f n).app_smul _ _).trans (congrArg (functionSMul (L.X n) _) ?_)
      exact (res_app (ψ.f n) h _).symm.trans (congrArg _ (hval n U _))) W hv t
  refine ⟨g, (congrArg u.postcomp hg).trans hψ, fun g' hg' => ?_⟩
  refine (forgetActionComplex Y).map_injective (hu.homEquiv.symm.injective ?_)
  exact hg'.trans (hψ.symm.trans (congrArg u.postcomp hg.symm))

end DerivedGeometry
