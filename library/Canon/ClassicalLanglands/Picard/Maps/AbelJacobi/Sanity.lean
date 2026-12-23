import Canon.ClassicalLanglands.Picard.AbelJacobi
import Canon.ClassicalLanglands.Picard.AbelJacobi.Sanity
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.Lemmas.ClassicalLanglands.Picard.AffineLine
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd
import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiMapExists
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration

/-!
# Tests of Abel–Jacobi maps

* A scheme has a map given by an inverse of the ideal sheaf of its diagonal exactly if that ideal
  sheaf is a line bundle, and the map is then unique up to isomorphism.
* On a smooth projective curve these maps are the morphisms isomorphic to `x ↦ O(x)`.
  The value of an Abel–Jacobi map at a point over `R` is inverse to the ideal sheaf of its graph and
  has degree one on the fibres, not minus one.
* The pointed form `y ↦ O(y - x)` has degree zero on the fibres and takes `x` to the trivial
  bundle.
* The projective line and the affine line have Abel–Jacobi maps, and a point has none.
-/

noncomputable section

namespace ClassicalLanglands.AbelJacobiMapTests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry LanglandsStatement Limits

section

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- A map given by an inverse of the ideal sheaf of the diagonal is a diagonal map. -/
private theorem isDiagonalMap_of_exists {a : (schemePrestack X).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory}
    (ha : ∃ L : (X ⊗ X).left.LineBundle,
      Nonempty (Scheme.Modules.tensorObj L.1
        (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
      Nonempty (a ≅ toPicardPrestack (pointOfBundle L))) :
    IsDiagonalMap a := by
  obtain ⟨L, ⟨e⟩, ⟨i⟩⟩ := ha
  first
    | exact ⟨L, ⟨e⟩, ⟨i⟩⟩
    | exact ⟨L, ⟨i⟩, ⟨e⟩⟩
    | exact ⟨L.1, L.2, ⟨e⟩, ⟨i⟩⟩
    | (unfold IsDiagonalMap; exact ⟨L, ⟨e⟩, ⟨i⟩⟩)

variable (X) in
/-- **Existence:** a scheme has a map given by an inverse of the ideal sheaf of its diagonal exactly
if that ideal sheaf is a line bundle. -/
theorem exists_isAbelJacobiMap_iff :
    (∃ a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      ∃ L : (X ⊗ X).left.LineBundle,
        Nonempty (Scheme.Modules.tensorObj L.1
          (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
        Nonempty (a ≅ toPicardPrestack (pointOfBundle L))) ↔
      (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left).IsInvertible := by
  refine ⟨fun ⟨_, ha⟩ => IsAbelJacobiMap.isInvertible (isDiagonalMap_of_exists ha), fun hI => ?_⟩
  refine ⟨toPicardPrestack (pointOfBundle ⟨_, hI.dual⟩), ⟨_, hI.dual⟩, ?_, ⟨Iso.refl _⟩⟩
  exact Scheme.LineClass.mk_eq_one_iff.1
    ((mul_comm _ _).trans (Scheme.LineClass.mk_mul_mk_dual hI))

/-- **Uniqueness:** two maps of one scheme that are given by inverses of the ideal sheaf of the
diagonal are isomorphic. -/
theorem nonempty_iso {a b : (schemePrestack X).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory}
    (ha : ∃ L : (X ⊗ X).left.LineBundle,
      Nonempty (Scheme.Modules.tensorObj L.1
        (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
      Nonempty (a ≅ toPicardPrestack (pointOfBundle L)))
    (hb : ∃ L : (X ⊗ X).left.LineBundle,
      Nonempty (Scheme.Modules.tensorObj L.1
        (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
      Nonempty (b ≅ toPicardPrestack (pointOfBundle L))) :
    Nonempty (a ≅ b) :=
  IsAbelJacobiMap.nonempty_iso (isDiagonalMap_of_exists ha) (isDiagonalMap_of_exists hb)

/-- **A point has no Abel–Jacobi map:** its diagonal is everything, so the ideal sheaf is zero. -/
theorem not_exists_isAbelJacobiMap_point [Nontrivial k] :
    ¬ ∃ a, HasPointValues (X := 𝟙_ (Over (Spec k))) a := by
  rintro ⟨a, ha⟩
  have key : ∀ (S : Over (Spec k)) (_ : S = 𝟙_ (Over (Spec k))) (x : S ⟶ 𝟙_ (Over (Spec k)))
      (L : (𝟙_ (Over (Spec k)) ⊗ S).left.LineBundle),
      Nonempty (Scheme.Modules.tensorObj L.1 (Scheme.Modules.idealModule (lift x (𝟙 S)).left) ≅
        SheafOfModules.unit _) →
      (Scheme.Modules.idealModule (lift (𝟙 (𝟙_ (Over (Spec k)))) (𝟙 _)).left).IsInvertible := by
    rintro _ rfl x L h
    obtain rfl : x = 𝟙 _ := toUnit_unique _ _
    exact (exists_isAbelJacobiMap_iff _).1
      ⟨toPicardPrestack (pointOfBundle L), L, h, ⟨Iso.refl _⟩⟩
  have hb : ∀ c : (picardPrestack (𝟙_ (Over (Spec k)))).obj, (bundleAt c).IsInvertible := by
    rintro ⟨R, ⟨⟨L, hL⟩⟩⟩
    exact hL
  let p : (schemePrestack (𝟙_ (Over (Spec k)))).obj :=
    ((Scheme.schemePoints k).obj (𝟙_ (Over (Spec k)))).elementsMk (CommAlgCat.of k k)
      (toUnit ((algSpec k).obj (op (CommAlgCat.of k k))))
  have hw : (picardPrestack (𝟙_ (Over (Spec k)))).p.obj (a.obj p) = CommAlgCat.of k k :=
    a.w_obj p
  have h1 : Over.mk (Spec.map (𝟙 k)) = Over.mk (𝟙 (Spec k)) := by rw [Spec.map_id]
  have hS : (algSpec k).obj (op ((picardPrestack (𝟙_ (Over (Spec k)))).p.obj (a.obj p))) =
      𝟙_ (Over (Spec k)) := by
    rw [hw]
    exact h1
  have hinv := key _ hS _ ⟨bundleAt (a.obj p), hb _⟩ (ha p)
  let i := lift (𝟙 (𝟙_ (Over (Spec k)))) (𝟙 _)
  have : IsIso i := ⟨snd _ _, lift_snd _ _, by
    apply CartesianMonoidalCategory.hom_ext <;> exact toUnit_unique _ _⟩
  have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
  have hI : IsZero (Scheme.Modules.idealModule i.left) := by
    rw [IsZero.iff_id_eq_zero]
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext s
    refine Scheme.Modules.idealModuleι_app_injective i.left U ?_
    have h := (Scheme.Modules.mem_range_idealModuleι_app i.left
      ((Scheme.Modules.idealModuleι i.left).app U s)).1 ⟨s, rfl⟩
    have hinj : Function.Injective (i.left.app U) :=
      (ConcreteCategory.bijective_of_isIso (i.left.app U)).1
    exact (hinj (h.trans (map_zero _).symm)).trans (map_zero _).symm
  let Y := (𝟙_ (Over (Spec k)) ⊗ 𝟙_ (Over (Spec k))).left
  obtain ⟨m, hm⟩ := Ideal.exists_maximal k
  obtain ⟨V, hV, e, he⟩ := hinv.exists_isGenerator
    (i.left.base (⟨m, hm.isPrime⟩ : PrimeSpectrum k))
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  have : Nontrivial Γ(Y, V) := Scheme.component_nontrivial Y V
  have h0 (s : Γ(Scheme.Modules.idealModule i.left, V)) : s = 0 :=
    congrArg (fun φ => (Scheme.Modules.Hom.app φ V).hom s) ((IsZero.iff_id_eq_zero _).1 hI)
  exact one_ne_zero ((he V le_rfl).1 ((h0 _).trans (h0 _).symm) : (1 : Γ(Y, V)) = 0)

/-- **The affine line** over any ring has an Abel–Jacobi map. -/
theorem exists_isAbelJacobiMap_affineLine (k : CommRingCat.{u}) :
    ∃ a, HasPointValues (X := AffineLine.line k) a := by
  first
    | exact ⟨_, AffineLine.isAbelJacobiMap_trivial k⟩
    | exact ⟨_, AffineLine.hasPointValues_trivial k⟩
    | exact ⟨_, IsAbelJacobiMap.hasPointValues (AffineLine.isAbelJacobiMap_trivial k)⟩
    | (obtain ⟨_, L, ⟨e⟩, _⟩ := (exists_isAbelJacobiMap_iff (AffineLine.line k)).2
        (IsAbelJacobiMap.isInvertible (AffineLine.isAbelJacobiMap_trivial k))
       exact ⟨_, hasPointValues_toPicardPrestack e⟩)

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **On a smooth projective curve the maps given by an inverse of the ideal sheaf of the diagonal
are the morphisms isomorphic to `x ↦ O(x)`.** -/
theorem isAbelJacobiMap_iff :
    (∃ L : (X ⊗ X).left.LineBundle,
      Nonempty (Scheme.Modules.tensorObj L.1
        (Scheme.Modules.idealModule (lift (𝟙 X) (𝟙 X)).left) ≅ SheafOfModules.unit _) ∧
      Nonempty (a ≅ toPicardPrestack (pointOfBundle L))) ↔
      Nonempty (a ≅ FurtherTheory.abelJacobi X) := by
  have hI := DetCohomology.isInvertible_idealModule_section (Autoduality.lift_left_snd (𝟙 X))
  have h := Scheme.LineClass.mk_eq_one_iff.1
    ((mul_comm _ _).trans (Scheme.LineClass.mk_mul_mk_dual hI))
  exact ⟨fun ha => nonempty_iso ha ⟨⟨_, hI.dual⟩, h, ⟨Iso.refl _⟩⟩,
    fun ⟨i⟩ => ⟨⟨_, hI.dual⟩, h, ⟨i⟩⟩⟩

/-- **Degree:** the value at a point over `R` has degree one on the fibres, not minus one. -/
theorem hasFibreDegree_one (ha : HasPointValues a) (p : (schemePrestack X).obj) :
    HasFibreDegree (bundleAt (a.obj p)) 1 := by
  have key : ∀ {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ X) (L : (X ⊗ S).left.LineBundle),
      Nonempty (Scheme.Modules.tensorObj L.1 (Scheme.Modules.idealModule (lift x (𝟙 S)).left) ≅
        SheafOfModules.unit _) → HasFibreDegree L.1 1 := by
    intro S x L e
    have hI : (Scheme.Modules.idealModule (lift x (𝟙 S)).left).IsInvertible :=
      DetCohomology.isInvertible_idealModule_section (Autoduality.lift_left_snd x)
    have h : Scheme.LineClass.mk L.1 L.2 * Scheme.LineClass.mk _ hI = 1 :=
      Scheme.LineClass.mk_eq_one_iff.2 e
    exact Autoduality.hasFibreDegree_one_of_mul_graphIdealClass_eq_one x L h
  have hb : ∀ c : (picardPrestack X).obj, (bundleAt c).IsInvertible := by
    rintro ⟨R, ⟨⟨L, hL⟩⟩⟩
    exact hL
  exact key _ ⟨bundleAt (a.obj p), hb _⟩ (ha p)

/-- **Values:** the value at a point `x` over `R` is `O(x)`, the inverse of the ideal sheaf of the
graph of `x`. -/
theorem nonempty_tensorObj_idealModule_iso (ha : HasPointValues a)
    {R : CommAlgCat.{u} (CommRingCat.of k)} (x : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X)
    (N : (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left.LineBundle)
    (h : a.obj (((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk R x) =
      (⟨R, ⟨⟨N.1, N.2⟩⟩⟩ : (picardPrestack X).obj)) :
    Nonempty (Scheme.Modules.tensorObj N.1 (Scheme.Modules.idealModule (lift x (𝟙 _)).left) ≅
      SheafOfModules.unit _) := by
  have key : ∀ {c : (picardPrestack X).obj}
      (_ : c = (⟨R, ⟨⟨N.1, N.2⟩⟩⟩ : (picardPrestack X).obj))
      (h : R = (picardPrestack X).p.obj c),
      Nonempty (Scheme.Modules.tensorObj (bundleAt c) (Scheme.Modules.idealModule (lift
        (show (algSpec (CommRingCat.of k)).obj (op ((picardPrestack X).p.obj c)) ⟶ X from
          ((Scheme.schemePoints (CommRingCat.of k)).obj X).map (eqToHom h) x) (𝟙 _)).left) ≅
        SheafOfModules.unit _) →
      Nonempty (Scheme.Modules.tensorObj N.1 (Scheme.Modules.idealModule (lift x (𝟙 _)).left) ≅
        SheafOfModules.unit _) := by
    rintro c rfl h ⟨i⟩
    refine ⟨eqToIso ?_ ≪≫ i⟩
    exact congrArg (fun z : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X =>
      Scheme.Modules.tensorObj N.1 (Scheme.Modules.idealModule (lift z (𝟙 _)).left))
      (Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj X) R x).symm
  exact key h _ (ha _)

/-- The ideal sheaf of the graph of a point has degree minus one on the fibres. -/
theorem hasFibreDegree_idealModule {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ X) :
    HasFibreDegree (Scheme.Modules.idealModule (lift x (𝟙 S)).left) (-1) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have hI := DetCohomology.isInvertible_idealModule_section (Autoduality.lift_left_snd x)
  have h := (mul_comm _ _).trans (Scheme.LineClass.mk_mul_mk_dual hI)
  exact HasFibreDegree.of_tensorObj_iso_unit C
    (Autoduality.hasFibreDegree_one_of_mul_graphIdealClass_eq_one x ⟨_, hI.dual⟩ h) hI.dual hI
    (Scheme.LineClass.mk_eq_one_iff.1 h).some

/-- **The pointed form** `y ↦ O(y - x)`, for a point `x` over `R`: its values have degree zero on
the fibres, and `x` itself goes to the trivial bundle. -/
theorem hasFibreDegree_zero (ha : HasPointValues a) {R : CommAlgCat.{u} (CommRingCat.of k)}
    (x y : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X)
    (N : (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left.LineBundle)
    (h : a.obj (((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk R y) =
      (⟨R, ⟨⟨N.1, N.2⟩⟩⟩ : (picardPrestack X).obj)) :
    HasFibreDegree (Scheme.Modules.tensorObj N.1
        (Scheme.Modules.idealModule (lift x (𝟙 _)).left)) 0 ∧
      (y = x → Nonempty (Scheme.Modules.tensorObj N.1
        (Scheme.Modules.idealModule (lift x (𝟙 _)).left) ≅ SheafOfModules.unit _)) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  refine ⟨?_, ?_⟩
  · have key : ∀ {c : (picardPrestack X).obj}
        (_ : c = (⟨R, ⟨⟨N.1, N.2⟩⟩⟩ : (picardPrestack X).obj)),
        HasFibreDegree (bundleAt c) 1 → HasFibreDegree N.1 1 := by
      rintro _ rfl h
      exact h
    exact (key h (hasFibreDegree_one ha _)).tensorObj C (hasFibreDegree_idealModule x) N.2
      (DetCohomology.isInvertible_idealModule_section (Autoduality.lift_left_snd x))
  · rintro rfl
    exact nonempty_tensorObj_idealModule_iso ha y N h

end

/-- **The projective line** over an algebraically closed field has an Abel–Jacobi map. -/
theorem exists_isAbelJacobiMap_projectiveLine (K : Type u) [Field K] [IsAlgClosed K] :
    ∃ a, HasPointValues (X := projectiveLine K) a := by
  have : IsSmoothProjectiveCurve (projectiveLine K).hom :=
    projectiveLine.isSmoothProjectiveCurve_hom K
  obtain ⟨a, ha⟩ := LanglandsStatement.exists_isAbelJacobiMap (projectiveLine K)
  exact ⟨a, IsAbelJacobiMap.hasPointValues ha⟩

end ClassicalLanglands.AbelJacobiMapTests

end
