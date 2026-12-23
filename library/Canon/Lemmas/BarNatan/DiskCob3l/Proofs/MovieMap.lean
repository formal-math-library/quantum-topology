/-
Functoriality of the Khovanov bracket with embedded cobordisms, up to sign.
-/
import Canon.BarNatan.MovieMap.Proofs.Theorem
import Canon.Lemmas.BarNatan.DiskCob3l.Proofs.TangleMovieMap
import Canon.Lemmas.BarNatan.Ends.MovieMap

/-!
# Functoriality of the Khovanov bracket with embedded cobordisms

A movie of link diagrams is a movie of tangle diagrams without ends, and so it has a chain map over
the cobordisms embedded in the cylinder.

## Main results

* `BarNatan.exists_diskMovieMap`: the chain maps of movies of link diagrams depend only on the
  isotopy class of the link cobordism that a movie presents, up to homotopy and sign, and respect
  identities and composition.
-/

open CategoryTheory

namespace BarNatan

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-- **Functoriality of the Khovanov bracket with embedded cobordisms, up to sign.**  Every movie `m`
from a link diagram `X`, drawn as `P`, to a link diagram `Y`, drawn as `P'`, has a chain map
`K P P' m` between the brackets of the drawings, complexes over the cobordisms embedded in the
cylinder, modulo the local relations.  It consists of the surfaces that one sees in the steps of the
movie, and it becomes the chain map `m.map so` when the embedding is forgotten.  Up to homotopy and
up to sign:

1. Two movies that present isotopic link cobordisms have the same chain map.
2. A movie that presents the product cobordism has the identity.
3. If `m`, `m'` and `m''` present `S`, `S'` and their composite, then the chain map of `m''` is the
   composite of those of `m` and `m'`. -/
theorem exists_diskMovieMap : ∃ K : ∀ {X Y : OrientedTangleDiagram []} (P : X.NumberedDrawing)
      (P' : Y.NumberedDrawing), TangleMovie X Y → (diskComplex so P ⟶ diskComplex so P'),
    IsDiskMovieMap so K ∧
    (∀ {X Y : OrientedTangleDiagram []} (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
      (m : Movie X Y), (mapKom (DiskCob3l.forget 0).mapMat_).map (K P P' m.toTangle) ≫
        (forgetBracketIso Y P' Fin.instLinearOrder (so Y)).hom =
          (forgetBracketIso X P Fin.instLinearOrder (so X)).hom ≫ m.map so) ∧
    (∀ (X Y : OrientedTangleDiagram []) (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
        (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
        (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      S.IsotopicB S' → m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' →
        (Kom.upToSign _).map (K P P' m.toTangle) = (Kom.upToSign _).map (K P P' m'.toTangle)) ∧
    (∀ (X : OrientedTangleDiagram []) (P : X.NumberedDrawing) (F : Knot.Frame X.toCode)
        (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J F S →
        Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩ →
          (Kom.upToSign _).map (K P P m.toTangle) = 𝟙 _) ∧
    ∀ (X Y Z : OrientedTangleDiagram []) (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
        (P'' : Z.NumberedDrawing) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (F₂ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link)
        (S' : Knot.LinkCobordism F₁.link F₂.link) (S'' : Knot.LinkCobordism F₀.link F₂.link)
        (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
        (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₁ J' F₂ S' →
        m''.toKnot.Represents F₀ J'' F₂ S'' →
        Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
          ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S') →
        (Kom.upToSign _).map (K P P'' m''.toTangle) =
          (Kom.upToSign _).map (K P P' m.toTangle) ≫
            (Kom.upToSign _).map (K P' P'' m'.toTangle) := by
  let F := mapKom (DiskCob3l.forget 0).mapMat_
  let Q := Kom.upToSign (Mat_ (Cob3l 0))
  let θ {X : OrientedTangleDiagram []} (P : X.NumberedDrawing) :
      F.obj (diskComplex so P) ≅ (toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)) :=
    forgetBracketIso X P Fin.instLinearOrder (so X)
  obtain ⟨-, h1, h2, h3⟩ := movie_map_eq_of_represents_proved so
  obtain ⟨K, hs, hK⟩ := exists_diskTangleMovieMap so
  have hF {X Y : OrientedTangleDiagram []} (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
      (m : Movie X Y) : F.map (K P P' m.toTangle) = (θ P).hom ≫ m.map so ≫ (θ P').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← m.map_toTangle]
    exact hK P P' m.toTangle
  have hQ {X Y : OrientedTangleDiagram []} (P : X.NumberedDrawing) (P' : Y.NumberedDrawing)
      (m : Movie X Y) : Q.map (F.map (K P P' m.toTangle)) =
        Q.map (θ P).hom ≫ Q.map (m.map so) ≫ Q.map (θ P').inv := by
    rw [hF, Q.map_comp, Q.map_comp]
  refine ⟨K, hs, fun P P' m => (hK P P' m.toTangle).trans (congrArg (_ ≫ ·) (m.map_toTangle so)),
    fun X Y P P' F₀ F₁ S S' m m' J J' h hm hm' => ?_, fun X P F₀ S m J hm h => ?_,
    fun X Y Z P P' P'' F₀ F₁ F₂ S S' S'' m m' m'' J J' J'' hm hm' hm'' h => ?_⟩
  · refine (upToSign_map_mapKom_eq_iff (DiskCob3l.forget 0).mapMat_).1 ?_
    rw [hQ, hQ]
    exact congrArg (_ ≫ · ≫ _) (h1 X Y F₀ F₁ S S' m m' J J' h hm hm')
  · refine Eq.trans ?_ ((Kom.upToSign _).map_id _)
    refine (upToSign_map_mapKom_eq_iff (DiskCob3l.forget 0).mapMat_).1 ?_
    rw [hQ, F.map_id, Q.map_id, show Q.map (m.map so) = 𝟙 _ from h2 X F₀ S m J hm h,
      Category.id_comp, ← Q.map_comp, Iso.hom_inv_id, Q.map_id]
  · refine Eq.trans ?_ ((Kom.upToSign _).map_comp _ _)
    refine (upToSign_map_mapKom_eq_iff (DiskCob3l.forget 0).mapMat_).1 ?_
    have e : F.map (K P P' m.toTangle ≫ K P' P'' m'.toTangle) =
        (θ P).hom ≫ (m.map so ≫ m'.map so) ≫ (θ P'').inv := by
      rw [F.map_comp, hF, hF]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hQ, e, Q.map_comp, Q.map_comp, Q.map_comp]
    exact congrArg (_ ≫ · ≫ _) (h3 X Y Z F₀ F₁ F₂ S S' S'' m m' m'' J J' J'' hm hm' hm'' h)

end BarNatan
