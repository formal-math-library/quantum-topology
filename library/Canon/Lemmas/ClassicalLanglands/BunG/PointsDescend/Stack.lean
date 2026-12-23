/-
Points of the stack of bundles on a curve descend to algebras of finite type.
-/
import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Family
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve

/-!
# The points of `Bun_G` on algebras descend

For a connected reductive group in characteristic zero and a smooth projective connected curve each
bundle over an algebra comes from a subalgebra of finite type.

## Main results

* `ClassicalLanglands.BunG.exists_descend_bunStack`: points descend.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

section Maps

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- Points realising two families receive a morphism from each map of the families. -/
theorem exists_point_hom {a b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {T : TwoChartTorsor H C.toTwoChartCurve a.algebra}
    {T' : TwoChartTorsor H C.toTwoChartCurve b.algebra} {q₀ : T.P₀.torsor.tot ⟶ a.torsor.tot}
    {q₁ : T.P₁.torsor.tot ⟶ a.torsor.tot} {q₀' : T'.P₀.torsor.tot ⟶ b.torsor.tot}
    {q₁' : T'.P₁.torsor.tot ⟶ b.torsor.tot} (h : IsRealisation a.torsor T q₀ q₁)
    (h' : IsRealisation b.torsor T' q₀' q₁') {f : a.algebra ⟶ b.algebra}
    (φ : TwoChartTorsor.Hom f.hom T T') : ∃ m : a ⟶ b, m.map = f := by
  obtain ⟨u, ⟨hu, -, -⟩, -⟩ := h.existsUnique_map h' φ
  have e : (algSpec (CommRingCat.of k)).map f.op = algHomEquivSpec f.hom :=
    Over.OverMorphism.ext rfl
  refine ⟨⟨f, ⟨u, ?_, hu.act⟩⟩, rfl⟩
  rw [e]
  exact hu.isPullback

end Maps

variable [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)

include hG

/-- **Every bundle over an algebra comes from a subalgebra of finite type.** -/
theorem exists_descend_bunStack
    (y : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj) :
    ∃ (a : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj) (φ : a ⟶ y),
      Algebra.FiniteType k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj a) ∧
        Function.Injective ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map φ) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨K⟩ := hG.nonempty_matrixModel
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨T, p₀, p₁, hT⟩ := exists_isRealisation_family C
    (show SchemeTorsor _ (X ⊗ (Spec (.of (BunPoint.algebra y))).asOver (Spec (.of k))) from
      BunPoint.torsor y)
  obtain ⟨S, T', hS, ⟨φ⟩⟩ :=
    T.exists_descend K.isComatrix K.isIntegral K.adjoin_eq_top
  obtain ⟨E, q₀, q₁, hE⟩ := exists_isRealisation_torsor T'
  obtain ⟨m, hm⟩ := exists_point_hom (a := ⟨CommAlgCat.of k S, E⟩) hE hT
    (f := CommAlgCat.ofHom S.val) φ
  refine ⟨_, m, (Subalgebra.fg_iff_finiteType _).mp hS, ?_⟩
  change Function.Injective m.map
  rw [hm]
  exact Subtype.val_injective

end ClassicalLanglands.BunG

end
