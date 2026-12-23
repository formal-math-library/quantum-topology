/-
The two-sided bar complex on derived categories.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Exact
import Canon.Lemmas.Algebra.Homology.BoundedTotal
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.Algebra.Homology.MapTotal
import Canon.Lemmas.Algebra.Homology.TotalisationDerived
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The two-sided bar complex on derived categories

Totalised, the bar complex extends to complexes of modules.  Over a field each bar degree is an
exact functor of the module and these degrees are bounded above, so the extension keeps
quasi-isomorphisms, also of unbounded complexes, and descends to derived categories.

## Main results

* `CategoryTheory.Linear.RightModule.quasiIso_of_valueAt`
* `CategoryTheory.Linear.RightModule.isInvertedBy_totalisation_bar`
-/

universe v

open CategoryTheory Limits ComplexShape

noncomputable section

namespace CategoryTheory.Linear.RightModule

section Ring

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

instance (J : Type) : HasColimitsOfShape (Discrete J) (RightModule k C) :=
  inferInstanceAs (HasColimitsOfShape (Discrete J) (IsLinearCopresheaf k C).FullSubcategory)

instance (J : Type) (A : C) : PreservesColimitsOfShape (Discrete J) (valueAt k A) :=
  have : PreservesColimitsOfShape (Discrete J) (IsLinearCopresheaf k C).ι := inferInstance
  comp_preservesColimitsOfShape _ _

instance (L : HomologicalComplex₂ (RightModule k C) (up ℤ) (up ℤ)) : L.HasTotal (up ℤ) :=
  fun _ => inferInstance

instance (L : HomologicalComplex₂ (ModuleCat.{v} k) (up ℤ) (up ℤ)) : L.HasTotal (up ℤ) :=
  fun _ => inferInstance

/-- Quasi-isomorphisms are tested on the values. -/
theorem quasiIso_of_valueAt {K L : CochainComplex (RightModule k C) ℤ} (f : K ⟶ L)
    (h : ∀ A, QuasiIso (((valueAt k A).mapHomologicalComplex (up ℤ)).map f)) : QuasiIso f := by
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  refine fun n => (HomologicalComplex.exactAt_iff _ n).2 (exact_of_evaluation fun A => ?_)
  have h₁ := (CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 (h A) n
  exact (HomologicalComplex.exactAt_iff _ n).1
    (h₁.of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso f (valueAt k A)).symm)

/-- The powers of the free cover as a functor. -/
def powerFunctor (n : ℕ) : RightModule k C ⥤ RightModule k C where
  obj M := AugmentedResolution.power (freeCover k C) M n
  map φ := powerMap φ n
  map_id M := powerMap_id M n
  map_comp φ ψ := powerMap_comp φ ψ n

theorem powerMap_add {M N : RightModule k C} (φ ψ : M ⟶ N) :
    ∀ n, powerMap (φ + ψ) n = powerMap φ n + powerMap ψ n
  | 0 => rfl
  | n + 1 => (congrArg (freeCover k C).map (powerMap_add φ ψ n)).trans (Functor.map_add _)

variable (K : PreBimodule k C D) [IsLinearBimodule K]

instance : (bar K).Additive where
  map_add {M N φ ψ} := HomologicalComplex.hom_ext _ _ fun
    | Int.negSucc n =>
      (congrArg (bimoduleSum K).map (powerMap_add φ ψ (n + 1))).trans (Functor.map_add _)
    | Int.ofNat 0 => (bimoduleSum K).map_add
    | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_src _ _

/-- The bar complex vanishes in positive degrees. -/
theorem isZero_bar_X (M : RightModule k C) {p : ℤ} (hp : 0 < p) : IsZero (((bar K).obj M).X p) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = Int.ofNat (n + 1) :=
    ⟨(p - 1).toNat, by simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]; omega⟩
  exact isZero_zero _

end Ring

section Field

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

instance (n : ℕ) : (powerFunctor (k := k) (C := C) n).Additive where
  map_add {M N φ ψ} := powerMap_add φ ψ n

/-- The powers of the free cover are exact. -/
theorem exact_map_powerFunctor {S : ShortComplex (RightModule k C)} (hS : S.Exact) :
    ∀ n, (S.map (powerFunctor (k := k) (C := C) n)).Exact
  | 0 => hS
  | n + 1 => exact_map_familySum (corep k) (exact_map_powerFunctor hS n)

variable (K : PreBimodule k C D) [IsLinearBimodule K]

/-- Every degree of the bar complex is exact in the module. -/
theorem exact_map_bar_eval {S : ShortComplex (RightModule k C)} (hS : S.Exact) (p : ℤ) :
    (S.map (bar K ⋙ HomologicalComplex.eval _ (up ℤ) p)).Exact :=
  match p with
  | Int.negSucc n => exact_map_familySum (fun A => K.obj (Opposite.op A))
      (exact_map_powerFunctor hS (n + 1))
  | Int.ofNat 0 => exact_map_familySum _ hS
  | Int.ofNat (_ + 1) => ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)

/-- The totalised bar complex keeps quasi-isomorphisms. -/
theorem quasiIso_totalisation_bar {M N : CochainComplex (RightModule k C) ℤ} (f : M ⟶ N)
    [QuasiIso f] : QuasiIso ((HomologicalComplex₂.totalisation (bar K)).map f) := by
  refine quasiIso_of_valueAt _ fun B => ?_
  let Φ := bar K ⋙ (valueAt k B).mapHomologicalComplex (up ℤ)
  refine (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk ((HomologicalComplex₂.totalisationMapIso (valueAt k B) (bar K)).app M)
      ((HomologicalComplex₂.totalisationMapIso (valueAt k B) (bar K)).app N)
      ((HomologicalComplex₂.totalisationMapIso (valueAt k B) (bar K)).hom.naturality f).symm)).1 ?_
  let φ := (Φ.mapHomologicalComplex (up ℤ)).map f
  show QuasiIso (HomologicalComplex₂.total.map φ (up ℤ))
  let ψ := (HomologicalComplex₂.flipFunctor _ _ _).map φ
  have hψ : QuasiIso (HomologicalComplex₂.total.map ψ (up ℤ)) := by
    have hzero (L : CochainComplex (RightModule k C) ℤ) (p : ℤ) (hp : 0 < p) :
        IsZero ((HomologicalComplex₂.flip ((Φ.mapHomologicalComplex (up ℤ)).obj L)).X p) := by
      rw [IsZero.iff_id_eq_zero]
      exact HomologicalComplex.hom_ext _ _ fun q =>
        ((valueAt k B).map_isZero (isZero_bar_X K (L.X q) hp)).eq_of_src _ _
    refine HomologicalComplex₂.quasiIso_totalMap_of_bounded ψ 0 (hzero M) (hzero N) fun p => ?_
    let G := Φ ⋙ HomologicalComplex.eval _ (up ℤ) p
    have : G.PreservesHomology := Functor.preservesHomology_of_map_exact _ fun S hS =>
      (exact_map_bar_eval K hS p).map (valueAt k B)
    exact inferInstanceAs (QuasiIso ((G.mapHomologicalComplex (up ℤ)).map f))
  refine (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (HomologicalComplex₂.totalFlipIso _ (up ℤ))
      (HomologicalComplex₂.totalFlipIso _ (up ℤ)) ?_)).1 hψ
  ext n : 1
  refine HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
  change (HomologicalComplex₂.flip ((Φ.mapHomologicalComplex (up ℤ)).obj M)).ιTotal (up ℤ) p q n h ≫
      (HomologicalComplex₂.totalFlipIso _ (up ℤ)).hom.f n ≫
        (HomologicalComplex₂.total.map φ (up ℤ)).f n =
    (HomologicalComplex₂.flip ((Φ.mapHomologicalComplex (up ℤ)).obj M)).ιTotal (up ℤ) p q n h ≫
      (HomologicalComplex₂.total.map ψ (up ℤ)).f n ≫
        (HomologicalComplex₂.totalFlipIso _ (up ℤ)).hom.f n
  erw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom_assoc, Linear.units_smul_comp,
    HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.ιTotal_map_assoc,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom, Linear.comp_units_smul]
  rfl

/-- The totalised bar complex inverts quasi-isomorphisms. -/
theorem isInvertedBy_totalisation_bar [HasDerivedCategory (RightModule k D)] :
    (HomologicalComplex.quasiIso (RightModule k C) (up ℤ)).IsInvertedBy
      (HomologicalComplex₂.totalisation (bar K) ⋙ DerivedCategory.Q) := fun M N f hf => by
  have : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff f).1 hf
  have := quasiIso_totalisation_bar K f
  exact inferInstanceAs
    (IsIso (DerivedCategory.Q.map ((HomologicalComplex₂.totalisation (bar K)).map f)))

end Field

end CategoryTheory.Linear.RightModule

end
