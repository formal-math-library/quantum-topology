import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Code
import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The groupoids of bundles over algebras are essentially small

Families of torsors on two charts over an algebra are described up to isomorphism by generators
and relations, so the bundles on a curve over a fixed algebra form an essentially small groupoid.

## Main results

* `ClassicalLanglands.essentiallySmall_fiber_bunStack`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands

open BunG (TwoChartTorsor FamilyCode IsRealisation exists_isRealisation_family)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Two torsors over an algebra realised by isomorphic families are isomorphic points. -/
theorem BunPoint.exists_isIso_of_hom {C : TwoChartCover X.hom} {R : CommAlgCat.{u} k}
    {E E' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op R))}
    {T T' : TwoChartTorsor H C.toTwoChartCurve R} {q₀ : T.P₀.torsor.tot ⟶ E.tot}
    {q₁ : T.P₁.torsor.tot ⟶ E.tot} {q₀' : T'.P₀.torsor.tot ⟶ E'.tot}
    {q₁' : T'.P₁.torsor.tot ⟶ E'.tot} (h : IsRealisation (R := R) E T q₀ q₁)
    (h' : IsRealisation (R := R) E' T' q₀' q₁')
    (e : TwoChartTorsor.Hom (AlgHom.id k R) T T') :
    ∃ m : (⟨R, E⟩ : BunPoint X _) ⟶ ⟨R, E'⟩, IsIso m ∧ m.map = 𝟙 R := by
  obtain ⟨u, ⟨hu, -, -⟩, -⟩ := h.existsUnique_map h' e
  let m : (⟨R, E⟩ : BunPoint X _) ⟶ ⟨R, E'⟩ := ⟨𝟙 R, ⟨u, hu.isPullback, hu.act⟩⟩
  have := BunPoint.isStronglyCocartesian m
  have : IsIso ((BunPoint.toAlgebra X _).map m) := inferInstanceAs (IsIso (𝟙 R))
  exact ⟨m, Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X _)
    ((BunPoint.toAlgebra X _).map m) m, rfl⟩

/-- **The bundles over each algebra form an essentially small groupoid.** -/
theorem essentiallySmall_fiber_bunStack (R : CommAlgCat.{u} k) :
    EssentiallySmall.{u}
      ((bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.Fiber R) := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  show EssentiallySmall.{u} ((BunPoint.toAlgebra X G).Fiber R)
  have := CurveBridge.isIntegral X.hom
  obtain ⟨x, hx⟩ := CurveBridge.exists_isClosed_singleton X.hom
  obtain ⟨C, -⟩ := Picard.exists_twoChartCover_notMem X.hom ⟨x, hx⟩
  let F := (BunPoint.toAlgebra X G).Fiber R
  let Q : F → FamilyCode H C.toTwoChartCurve R → Prop := fun x d ↦
    ∃ (E : SchemeTorsor G (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)))
      (_ : x.1 = (⟨R, E⟩ : BunPoint X G)) (T : TwoChartTorsor H C.toTwoChartCurve R)
      (q₀ : T.P₀.torsor.tot ⟶ E.tot) (q₁ : T.P₁.torsor.tot ⟶ E.tot),
      IsRealisation (R := R) E T q₀ q₁ ∧ d.Presents T
  have hex : ∀ x : F, ∃ d, Q x d := by
    rintro ⟨a, ha⟩
    change BunPoint.algebra a = R at ha
    obtain ⟨A, E⟩ := a
    subst ha
    obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_family (R := A) C E
    obtain ⟨d, hd⟩ := FamilyCode.exists_presents T
    exact ⟨d, E, rfl, T, q₀, q₁, h, hd⟩
  have hiso : ∀ (x y : F) d, Q x d → Q y d → Nonempty (x ≅ y) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ d ⟨E, rfl, T, q₀, q₁, h, hd⟩ ⟨E', rfl, T', q₀', q₁', h', hd'⟩
    obtain ⟨e⟩ := FamilyCode.nonempty_hom hd hd'
    obtain ⟨m, _, hm⟩ := BunPoint.exists_isIso_of_hom h h' e
    have : (BunPoint.toAlgebra X G).IsHomLift (𝟙 R) m := by
      have := IsHomLift.map (BunPoint.toAlgebra X G) m
      rwa [show (BunPoint.toAlgebra X G).map m = 𝟙 R from hm] at this
    have : (BunPoint.toAlgebra X G).IsHomLift (𝟙 R) (inv m) :=
      @IsHomLift.lift_id_inv _ _ _ _ (BunPoint.toAlgebra X G) R _ _ (asIso m) this
    exact ⟨⟨⟨m, inferInstance⟩, ⟨inv m, inferInstance⟩, Functor.Fiber.hom_ext (IsIso.hom_inv_id m),
      Functor.Fiber.hom_ext (IsIso.inv_hom_id m)⟩⟩
  choose code hcode using hex
  have : Small.{u} (Skeleton F) :=
    small_of_injective (f := fun s ↦ code ((fromSkeleton F).obj s)) fun s t hst ↦ by
      obtain ⟨e⟩ := hiso _ _ _ (hcode ((fromSkeleton F).obj s))
        ((congrArg (Q _) hst).mpr (hcode ((fromSkeleton F).obj t)))
      exact skeleton_skeletal F ⟨(fromSkeleton F).preimageIso e⟩
  exact (essentiallySmall_iff _).2 ⟨this, inferInstance⟩

end ClassicalLanglands
