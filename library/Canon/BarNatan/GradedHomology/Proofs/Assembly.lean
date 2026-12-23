/-
Functoriality of Khovanov homology up to sign, from that of the bracket.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieMap.Proofs.Consequences
import Canon.BarNatan.Projectivization
import Canon.Lemmas.BarNatan.MovieMapDegree

/-!
# Functoriality of Khovanov homology up to sign, from that of the bracket

All clauses of the theorem on Khovanov homology follow from the clauses of the theorem on the
bracket on isotopic cobordisms, identities and composites (the existence of movies is not needed)
and from the fact that the Euler characteristics of the steps of a movie add up to that of the
cobordism.
-/

open CategoryTheory

namespace BarNatan

/-- Functoriality up to sign of the bracket (its clauses on isotopic cobordisms, identities and
composites), with the Euler characteristic of presented cobordisms, gives functoriality up to sign
of Khovanov homology. -/
theorem khovanovHomology_functorial_up_to_sign_of
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (hKh :
      let Kh := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) =>
        (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
          ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))
      (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
          (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
          (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        S.IsotopicB S' → m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' →
          Kh m = Kh m') ∧
      (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
          (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
          (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F J F S →
          Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩ → Kh m = 𝟙 _) ∧
      ∀ (X Y Z : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
          (F₂ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link)
          (S' : Knot.LinkCobordism F₁.link F₂.link) (S'' : Knot.LinkCobordism F₀.link F₂.link)
          (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
          (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₁ J' F₂ S' →
          m''.toKnot.Represents F₀ J'' F₂ S'' →
          Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
            ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S') →
          Kh m'' = Kh m ≫ Kh m')
    (hχ : ∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
      (S : Knot.LinkCobordism F₀.link F₁.link) (m : Movie X Y)
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S →
        m.eulerDegree = AlgebraicTopology.eulerCharacteristic S.surface) :
    let H := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ) =>
      (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))
    (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S : Knot.LinkCobordism F₀.link F₁.link),
      (∀ (m : Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S → ∀ i j : ℤ,
        (khovanovHomologyPart X Fin.instLinearOrder (so X) i j).map (H m i).hom ≤
          khovanovHomologyPart Y Fin.instLinearOrder (so Y) i
            (j + AlgebraicTopology.eulerCharacteristic S.surface)) ∧
      ∀ (m m' : Movie X Y) (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S →
        (∀ i : ℤ, H m i = H m' i) ∨ ∀ i : ℤ, H m i = -H m' i) ∧
    (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
        (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J F S →
        Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩ →
        (∀ i : ℤ, H m i = 𝟙 _) ∨ ∀ i : ℤ, H m i = -𝟙 _) ∧
    ∀ (X Y Z : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (F₂ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link)
        (S' : Knot.LinkCobordism F₁.link F₂.link) (S'' : Knot.LinkCobordism F₀.link F₂.link)
        (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
        (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₁ J' F₂ S' →
        m''.toKnot.Represents F₀ J'' F₂ S'' →
        Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
          ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S') →
        (∀ i : ℤ, H m'' i = H m i ≫ H m' i) ∨ ∀ i : ℤ, H m'' i = -(H m i ≫ H m' i) := by
  intro H
  obtain ⟨hiso, hid, hcomp⟩ := hKh
  refine ⟨fun X Y F₀ F₁ S => ⟨fun m J hm i j => ?_, fun m m' J J' hm hm' => ?_⟩,
    fun X F S m J hm hS => ?_, fun X Y Z F₀ F₁ F₂ S S' S'' m m' m'' J J' J'' hm hm' hm'' hS => ?_⟩
  · rw [← hχ X Y F₀ F₁ S m J hm]
    exact m.khovanovHomologyPart_map_le so i j
  · exact homology_map_eq_or_eq_neg
      (hiso X Y F₀ F₁ S S m m' J J' (Knot.LinkCobordism.IsotopicB.refl S) hm hm')
  · have key := homology_map_eq_or_eq_neg
      ((hid X F S m J hm hS).trans (((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))) ⋙
        Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map_id _).symm)
    refine key.imp (fun h i => (h i).trans ?_) fun h i => (h i).trans (congrArg Neg.neg ?_) <;>
      exact ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))) ⋙
        homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map_id _
  · have key := homology_map_eq_or_eq_neg
      ((hcomp X Y Z F₀ F₁ F₂ S S' S'' m m' m'' J J' J'' hm hm' hm'' hS).trans
        (((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))) ⋙
          Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map_comp (m.map so) (m'.map so)).symm)
    refine key.imp (fun h i => (h i).trans ?_) fun h i => (h i).trans (congrArg Neg.neg ?_) <;>
      exact ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))) ⋙
        homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map_comp _ _

end BarNatan
