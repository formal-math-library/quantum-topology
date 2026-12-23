import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.AlgebraicGeometry.ProperSpec
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineScheme
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Invariance
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Point
import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.AcyclicVertex
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.UnderlyingMaps

/-!
# Tests for underlying schemes and proper maps

* The scheme underlying `Spec A` is `Spec (π₀ A)` and no other, also for an animated algebra that is
  not discrete.  Every scheme underlies a prestack, equivalent prestacks have the same underlying
  schemes, and the prestack without points has none.
* A map of prestacks with underlying schemes has exactly one underlying map, and these compose.  A
  map of schemes underlies the map of prestacks that it gives.
* That map is proper exactly if the map of schemes is: the projective line is proper over a field,
  and `Spec A` is proper over the point exactly if `π₀ A` is a finite module.
-/

namespace DerivedGeometry.UnderlyingSchemeSanity

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry FurtherNotions.DerivedAlgebras

noncomputable section

variable {k : Type u} [CommRing k] {X₀ Y₀ Z₀ : Over (Spec (CommRingCat.of k))}

/-! ### Underlying schemes -/

/-- The spectrum of the components of an animated algebra. -/
abbrev componentsSpec (A : (animatedAlgebras k) _⦋0⦌) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)))

/-- **The scheme underlying `Spec A` is `Spec (π₀ A)`, and no other.** -/
theorem exists_isUnderlyingScheme_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    (∃ e, IsUnderlyingScheme (Prestack.Spec A).obj X₀ e) ↔ Nonempty (X₀ ≅ componentsSpec A) := by
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_spec A
  exact ⟨fun ⟨_, h⟩ => ⟨(h.exists_iso he).choose⟩, fun ⟨i⟩ => ⟨_, he.comp_iso i.symm⟩⟩

open DGExamples in
/-- Example: the point underlies the spectrum of an algebra over `ℚ` that is not discrete. -/
theorem exists_isUnderlyingScheme_closedOdd :
    Nontrivial (animatedAlgebras.homotopyGroup 1 closedOddVertex (0 : Fin 1)) ∧
      ∃ e, IsUnderlyingScheme (Prestack.Spec closedOddVertex).obj
        (Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))) e := by
  refine ⟨nontrivial_homotopyGroup_one, (exists_isUnderlyingScheme_spec_iff _).2 ?_⟩
  have : IsIso (CommRingCat.ofHom
      (algebraMap ℚ ((animatedAlgebras.piZeroChain closedOddVertex).obj (0 : Fin 1)))) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      FurtherTheory.HomotopyAlgebra.bijective_algebraMap_piZero_closedOdd
  have : IsIso (componentsSpec closedOddVertex).hom :=
    inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℚ _))))
  exact ⟨(Over.isoMk (asIso (componentsSpec closedOddVertex).hom) (Category.comp_id _)).symm⟩

/-- Every scheme underlies the prestack of its functor of points, and no other scheme does. -/
theorem exists_isUnderlyingScheme_functorPrestack_iff :
    (∃ e, IsUnderlyingScheme
      (functorPrestack ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)).obj Y₀ e) ↔
      Nonempty (X₀ ≅ Y₀) :=
  ⟨fun ⟨_, h⟩ => ⟨(isUnderlyingScheme_functorPrestack.exists_iso h).choose⟩,
    fun ⟨i⟩ => ⟨_, isUnderlyingScheme_functorPrestack.comp_iso i⟩⟩

/-- The prestack without points. -/
abbrev emptyPrestack (k : Type u) [CommRing k] : Over (animatedAlgebras k) :=
  Over.mk (⊥ : (animatedAlgebras k).Subcomplex).ι

/-- Non-example: no scheme underlies it, as each has a point over the zero algebra. -/
theorem not_isUnderlyingScheme_empty (e : (classicalPoints (emptyPrestack k)).left ⟶ _) :
    ¬ IsUnderlyingScheme (emptyPrestack k) X₀ e := fun ⟨_, _, _, G, _⟩ => by
  let S := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k PUnit.{u + 1}))
  have hS : IsEmpty S.left := inferInstanceAs (IsEmpty (PrimeSpectrum PUnit.{u + 1}))
  let x : S ⟶ X₀ := Over.homMk ((isInitialOfIsEmpty (X := S.left)).to X₀.left)
    ((isInitialOfIsEmpty (X := S.left)).hom_ext _ _)
  exact (G.app (op ⦋0⦌) (ComposableArrows.mk₀ (Functor.elementsMk
    ((Scheme.schemePoints (CommRingCat.of k)).obj X₀) _ x))).1.1.2

/-! ### Maps of underlying schemes -/

variable {X Y Z : Prestack k} {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  {e' : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
  {e'' : (classicalPoints Z.obj).left ⟶ schemePointsNerve Z₀}

/-- **Maps of prestacks with underlying schemes have exactly one underlying map, and those of a
composite compose.** -/
theorem existsUnique_isUnderlyingMap_comp (he : IsUnderlyingScheme X.obj X₀ e)
    (he' : IsUnderlyingScheme Y.obj Y₀ e') (he'' : IsUnderlyingScheme Z.obj Z₀ e'')
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    ∃! p : (X₀ ⟶ Y₀) × (Y₀ ⟶ Z₀), IsUnderlyingMap φ.hom e e' p.1 ∧
      IsUnderlyingMap ψ.hom e' e'' p.2 ∧ IsUnderlyingMap (φ ≫ ψ).hom e e'' (p.1 ≫ p.2) := by
  obtain ⟨f, hf, hf'⟩ := existsUnique_isUnderlyingMap φ he he'
  obtain ⟨g, hg, hg'⟩ := existsUnique_isUnderlyingMap ψ he' he''
  exact ⟨(f, g), ⟨hf, hg, isUnderlyingMap_comp hf hg⟩, fun p hp => Prod.ext (hf' _ hp.1) (hg' _ hp.2.1)⟩

/-- The affine line. -/
abbrev line (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Polynomial k)))

/-- Its point with coordinate `c`. -/
abbrev linePoint (c : k) : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ line k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Polynomial.aeval c)).op

/-- Example: the map of prestacks given by a point of the affine line has this point as underlying
map and no other. -/
theorem isUnderlyingMap_linePoint_iff (a b : k) :
    IsUnderlyingMap
      (functorPrestackMap ((Scheme.schemePoints (CommRingCat.of k)).map (linePoint a))).hom
      (classicalElements _) (classicalElements _) (linePoint b) ↔ a = b := by
  refine (isUnderlyingMap_functorPrestackMap_iff _ _).trans ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrArg (fun g => (algSpec.fullyFaithful.preimage g).unop.hom Polynomial.X) h
  simpa using h'.symm

/-! ### Proper maps -/

/-- The map of a scheme to the final one. -/
abbrev toBase (X₀ : Over (Spec (CommRingCat.of k))) : X₀ ⟶ Over.mk (𝟙 _) :=
  Over.mkIdTerminal.from X₀

/-- It is the structure map. -/
theorem toBase_left (X₀ : Over (Spec (CommRingCat.of k))) : (toBase X₀).left = X₀.hom :=
  (Category.comp_id _).symm.trans (Over.w (toBase X₀))

/-- Example: the projective line is proper over a field. -/
theorem isProperMap_projectiveLine (K : Type u) [Field K] : IsProperMap (functorPrestackMap
    ((Scheme.schemePoints (CommRingCat.of K)).map (toBase (projectiveLine K)))).hom := by
  rw [isProperMap_functorPrestackMap_iff, toBase_left]
  exact (projectiveLine.isSmoothProjectiveCurve_hom K).toIsProper

/-- Non-example: the affine line is not proper. -/
theorem not_isProperMap_line [Nontrivial k] : ¬ IsProperMap (functorPrestackMap
    ((Scheme.schemePoints (CommRingCat.of k)).map (toBase (line k)))).hom := by
  rw [isProperMap_functorPrestackMap_iff, toBase_left]
  exact fun h => Polynomial.not_finite
    (RingHom.finite_algebraMap.1 ((isProper_SpecMap_iff (CommRingCat.ofHom _)).1 h))

/-- **The spectrum of an animated algebra is proper over the point exactly if its components form a
finite module.** -/
theorem isProperMap_toPoint_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    IsProperMap (Prestack.toPoint (Prestack.Spec A)).hom ↔
      Module.Finite k ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)) := by
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_spec A
  obtain ⟨f, hf, -⟩ := existsUnique_isUnderlyingMap (Prestack.toPoint (Prestack.Spec A)) he
    (isUnderlyingScheme_point k)
  rw [isProperMap_iff he (isUnderlyingScheme_point k) hf, Over.mkIdTerminal.hom_ext f (toBase _),
    toBase_left]
  exact (isProper_SpecMap_iff (CommRingCat.ofHom _)).trans RingHom.finite_algebraMap

/-- For schemes almost of finite type a map is proper exactly if all maps of schemes that underlie
it are. -/
theorem isProperMap_iff_forall (hX : X.IsSchemeAlmostFiniteType) (hY : Y.IsSchemeAlmostFiniteType)
    (φ : X ⟶ Y) : IsProperMap φ.hom ↔
      ∀ (X₀ Y₀ : Over (Spec (CommRingCat.of k))) (e e') (f : X₀ ⟶ Y₀), IsUnderlyingScheme X.obj X₀ e →
        IsUnderlyingScheme Y.obj Y₀ e' → IsUnderlyingMap φ.hom e e' f → IsProper f.left := by
  obtain ⟨-, -, X₁, e₁, he₁, -⟩ := hX
  obtain ⟨-, -, Y₁, e₁', he₁', -⟩ := hY
  obtain ⟨f, hf, -⟩ := existsUnique_isUnderlyingMap φ he₁ he₁'
  exact ⟨fun h _ _ _ _ _ he he' hg => (isProperMap_iff he he' hg).1 h,
    fun h => (isProperMap_iff he₁ he₁' hf).2 (h _ _ _ _ f he₁ he₁' hf)⟩

end

end DerivedGeometry.UnderlyingSchemeSanity
