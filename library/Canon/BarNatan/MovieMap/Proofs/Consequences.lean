/-
Consequences of the functoriality of the Khovanov bracket up to sign.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.BarNatan.MovieCode
import Canon.BarNatan.MovieMap
import Canon.Bridge.Proofs.BarNatan.UpToSign
import Canon.Knot.CobordismCategory
import Canon.Lemmas.BarNatan.CrossinglessHomology
import Canon.Lemmas.BarNatan.DottedLocal

/-!
# Consequences of functoriality up to sign

If two chain maps between formal complexes of cobordisms agree up to homotopy and sign, so do
their images over dotted cobordisms, and the maps that they induce on Khovanov homology agree up
to one sign in all degrees.

## Main results

* `BarNatan.homology_map_eq_or_eq_neg`: on homology.
* `BarNatan.nonempty_homotopy_toDotted_or_neg`: over dotted cobordisms.
* `BarNatan.IsFunctorialUpToSign`: movies that present isotopic cobordisms have chain maps equal
  up to homotopy and sign, with its first consequences.
-/

open CategoryTheory

namespace Knot.LinkCobordism

variable {n₀ n₁ : ℕ}
  {L₀ : Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A link cobordism is isotopic to itself by the constant isotopy. -/
theorem IsotopicB.refl (S : LinkCobordism L₀ L₁) : S.IsotopicB S :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, Set.image_id _,
    fun _ _ h => h⟩

end Knot.LinkCobordism

namespace BarNatan

variable {K L : Kom (Mat_ (Cob3l 0))} {f g : K ⟶ L}

/-- Chain maps that agree up to homotopy and sign induce homomorphisms of Khovanov homology that
agree up to one sign in all degrees. -/
theorem homology_map_eq_or_eq_neg
    (h : (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic _)).map f) =
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic _)).map g)) :
    (∀ i : ℤ, (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((Quotient.functor (Kom.homotopic _)).map f) =
      (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((Quotient.functor (Kom.homotopic _)).map g)) ∨
    ∀ i : ℤ, (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((Quotient.functor (Kom.homotopic _)).map f) =
      -(homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((Quotient.functor (Kom.homotopic _)).map g) := by
  rcases (projectivization_quotient_map_eq_iff f g).1 h with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · exact .inl fun i => ((Mat_.lift _).mapHomotopy H).homologyMap_eq i
  · refine .inr fun i => (((Mat_.lift _).mapHomotopy H).homologyMap_eq i).trans ?_
    exact ((finiteLength (Mat_ (Cob3l 0))).ι ⋙
      (Mat_.lift (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) i).map_neg

/-- Chain maps that agree up to homotopy and sign have images over dotted cobordisms that are
homotopic up to sign. -/
theorem nonempty_homotopy_toDotted_or_neg (R : Type) [CommRing R]
    (h : (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic _)).map f) =
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic _)).map g)) :
    let Ψ := (Cob3l.toDotted R 0).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty (Homotopy (Ψ.map f.hom) (Ψ.map g.hom)) ∨
      Nonempty (Homotopy (Ψ.map f.hom) (-Ψ.map g.hom)) := by
  intro Ψ
  rcases (projectivization_quotient_map_eq_iff f g).1 h with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · exact .inl ⟨(Cob3l.toDotted R 0).mapMat_.mapHomotopy H⟩
  · exact .inr ⟨((Cob3l.toDotted R 0).mapMat_.mapHomotopy H).trans
      (Homotopy.ofEq Ψ.map_neg)⟩

/-- Movies that present link cobordisms isotopic relative to the boundary have chain maps that
agree in `Kob/±h(∅)`. -/
def IsFunctorialUpToSign
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) : Prop :=
  ∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
    (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
    (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
    S.IsotopicB S' → m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' →
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
          ((Quotient.functor (Kom.homotopic _)).map (m.map so)) =
        (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
          ((Quotient.functor (Kom.homotopic _)).map (m'.map so))

end BarNatan
