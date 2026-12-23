import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpReduction

/-!
# Nilpotency of a horizontal section at a point of the curve

An invariant polynomial takes on a section of the coadjoint bundle a value which is a function on
`X_R`, so on `R` when `X` is a smooth projective curve.  It vanishes when its restriction to
`{x} × Spec R` does, so the section is nilpotent exactly when its value at one point `x` is.

## Main results

* `ClassicalLanglands.LocalSystemPoint.isNilpotentSection_iff_at_point`.
-/

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace HopfAlgebra AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Value

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- The inclusion of `{x} × Spec R` in `X_R`. -/
def atPoint : (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra) ⟶
    X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra) :=
  lift (toUnit _ ≫ x) (𝟙 _)

/-- The restriction of the torsor to `{x} × Spec R`. -/
abbrev torsorAt : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    ((algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)) :=
  A.toBunPoint.torsor.pullback (A.atPoint x)

/-- The value at `x` of a global section of an associated bundle: a section of the bundle of the
restricted torsor. -/
def valueAt {V : FDComod.{u, u} k H} (s : A.bundleSections V) :
    equivariantSections _ (A.torsorAt x).proj.left (A.torsorAt x).schemeAct
      (A.torsorAt x).schemeAct_proj V ⊤ :=
  (bundleComparison (MapOver.ofPullback A.toBunPoint.torsor (A.atPoint x)) V).app ⊤ s

end Value

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

/-- **A horizontal section of the coadjoint bundle on a smooth projective curve is nilpotent exactly
when its value at one point of the curve is**, over every ring. -/
theorem isNilpotentSection_iff_at_point (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (s : A.horizontalSections (coadjointComodule k H)) :
    A.IsNilpotentSection s ↔ IsNilpotentCoadjoint (A.valueAt x s.1).1 := by
  let S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)
  let P := A.toBunPoint.torsor
  let Q := A.torsorAt x
  let m := MapOver.ofPullback P (A.atPoint x)
  let ψ := totalPullback (X ⊗ S).hom S.hom P.proj.left Q.proj.left (A.atPoint x).left (Over.w _)
    m.hom.left (congrArg CommaMorphism.left m.isPullback.w) ⊤
  refine ⟨fun h n hn p hp hinv => (lift_coadjointValue_rTensor ψ _ p).trans
    ((congrArg ψ (h n hn p hp hinv)).trans (map_zero ψ)), fun h => ?_⟩
  refine isNilpotentCoadjoint_of_pullback _ _ _ P.schemeAct_proj
    P.isTorsorAction.existsUnique_toTotal _ _ ψ (fun r hr => ?_) h
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A.toBunPoint.algebra)))
  have h0 : (A.atPoint x).left.appTop r = 0 :=
    SquareRoot.app_injective _ Q.proj.left Q.schemeAct Q.schemeAct_proj
      Q.isTorsorAction.existsUnique_toTotal ⊤
        ((totalPullback_app (X ⊗ S).hom S.hom P.proj.left Q.proj.left (A.atPoint x).left (Over.w _)
          m.hom.left (congrArg CommaMorphism.left m.isPullback.w) ⊤ r).symm.trans
            (hr.trans (map_zero _).symm))
  obtain ⟨r, rfl⟩ := (bijective_appTop_snd (IsPullback.of_hasPullback X.hom S.hom)
    (bijective_appTop_of_universallyClosed X.hom)).2 r
  have h1 : (snd X S).left.appTop ≫ (A.atPoint x).left.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, ← Over.comp_left, atPoint, lift_snd]
    rfl
  exact congrArg (snd X S).left.appTop ((ConcreteCategory.congr_hom h1 r).symm.trans h0) |>.trans
    (map_zero _)

end ClassicalLanglands.LocalSystemPoint
