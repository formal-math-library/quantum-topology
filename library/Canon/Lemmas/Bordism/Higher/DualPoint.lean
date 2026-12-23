import Canon.Lemmas.Bordism.Higher.DualPoint.Ends
import Canon.Lemmas.AdditionalLemmas.Planar.Adjunction
import Canon.Lemmas.AdditionalLemmas.Planar.Contraction
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Cover
import Canon.Lemmas.HigherCat.AdjunctionReflection
import Canon.Lemmas.HigherCat.DeloopingSegal

/-!
# The `−` point is the dual of the `+` point

Freed and Teleman define the `−` point of the framed bordisms as the dual of the `+` point and say
that it has the opposite framing on one summand, which is how the library defines it. Here the two
are proved to be dual, in every dimension: their images under any map from the framed bordisms to a
symmetric monoidal Segal space are the left and the right adjoint of an adjunction of the delooping,
whose 1-morphisms are the objects, composed by the monoidal product. The unit and the counit are
half-circles, and a planar function with two hills gives both of them with the triangle identities.

## Main results

* `HigherBord.DualPoint.isAdjointPair_signedPoint`: the duality.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord NUpleSimplicialSpace AdditionalLemmas
open FurtherTheory.FusionLoops.HigherCat FurtherTheory.FusionLoops.HigherCat.Bridge

namespace HigherBord.DualPoint

variable {n : ℕ} {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- **The `−` point is dual to the `+` point.** For every map `F` from the framed bordisms of
dimension `n + 1` to a symmetric monoidal Segal space `P` with Kan levels and for both signs `ε`,
the image of the point of sign `-ε` is a left dual of the image of the point of sign `ε`: as
1-morphisms of the delooping of `P` they are the left and the right adjoint of an adjunction. -/
theorem isAdjointPair_signedPoint (hP : IsSymmetricMonoidal P)
    (kP : ∀ (m : SegalGamma) K, SSet.KanComplex ((P.obj m).obj K))
    (F : PBordFrGamma (n + 1) (n + 1) ⟶ P) (ε : ℤˣ) :
    AdmitsAdjoints.IsAdjointPair ((deloopingSpace P).cells 1)
      (deloopingArrow P (((F.app (1 : ℕ)).app _).app _ (PBordFrGamma.signedPoint (n + 1) (-ε))))
      (deloopingArrow P (((F.app (1 : ℕ)).app _).app _ (PBordFrGamma.signedPoint (n + 1) ε))) := by
  obtain ⟨ω, D, A, hD, hA, h₁, h₂, hω⟩ := exists_planar_adjunction
  obtain ⟨S, hS⟩ := exists_planar_section
  have hQ := hP.isNFoldSegal_deloopingSpace kP
  let J : (deloopingSpace (PBordFrGamma (n + 1) (n + 1))).cells 1 ⟶ (deloopingSpace P).cells 1 :=
    Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft (cellIndexFunctor 1 (n + 2)).op
      ((deloopingSpaceFunctor (n + 1)).map F)))
  let Θ : planarCells ⟶ (deloopingSpace (PBordFrGamma (n + 1) (n + 1))).cells 1 :=
    Functor.curry.map (Functor.whiskerLeft _ (planarCurves n ε))
  have hn : 1 < n + 2 := Nat.succ_lt_succ n.succ_pos
  have hcell := isAdjunctionCell_of_pinned (IsNUpleSegal.isSegalSpace_cells_row hQ.1 hn)
    (IsNUpleSegal.isSegalSpace_cells_column hQ.1 one_pos hn) hS (Θ ≫ J) hω
  have hJ : ∀ x : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)),
      ((J.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (deloopingArrow _ x) =
        deloopingArrow P (((F.app (1 : ℕ)).app _).app _ x) := fun x =>
    congrArg (fun t => t.app (op ⦋0⦌) x) ((F.app (1 : ℕ)).naturality
      (toZero fun i : Fin (n + 1) => (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) i.succ).op)
  have key : ∀ {a b : Fin 5} {Q : PlanarSimplex 1 0 0} {η : ℤˣ},
      SSet.π₀.mk (edgeOf planarCells ω a b) = SSet.π₀.mk (X := (planarCells _⦋1⦌) _⦋0⦌) Q →
      SSet.π₀.mk (((Θ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) Q) =
        SSet.π₀.mk (deloopingArrow _ (PBordFrGamma.signedPoint (n + 1) η)) →
      SSet.π₀.mk (edgeOf ((deloopingSpace P).cells 1)
        ((((Θ ≫ J).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) a b) = SSet.π₀.mk
          (deloopingArrow P (((F.app (1 : ℕ)).app _).app _ (PBordFrGamma.signedPoint (n + 1) η))) :=
    fun {a b Q η} e e' => (congrArg SSet.π₀.mk (edgeOf_map (Θ ≫ J) _ _ _)).trans <|
      (SSet.mapπ₀_mk (((Θ ≫ J).app _).app _) _).symm.trans <|
        (congrArg (SSet.mapπ₀ (((Θ ≫ J).app _).app _)) e).trans <|
          (SSet.mapπ₀_mk (((Θ ≫ J).app _).app _) _).trans <|
            (SSet.mapπ₀_mk ((J.app _).app _) _).symm.trans <|
              (congrArg (SSet.mapπ₀ ((J.app _).app _)) e').trans <|
                (SSet.mapπ₀_mk ((J.app _).app _) _).trans (congrArg SSet.π₀.mk (hJ _))
  refine HigherCat.Bridge.isAdjointPair_of_π₀_eq (fun _ => kP _ _) (key h₁ ?_) (key h₂ ?_)
    ⟨_, hcell, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
      ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩
  · rw [← mul_neg_one ε]
    refine π₀_mk_planarCurves ε (-1) D fun s z hz => ⟨fun h => ?_, fun h => ?_, ?_⟩
    · have := hD.first s z hz h
      push_cast
      linarith
    · have := hD.last s z hz h
      push_cast
      linarith
    · have := hD.deriv_nonpos s z hz
      push_cast
      linarith
  · rw [← mul_one ε]
    refine π₀_mk_planarCurves ε 1 A fun s z hz => ⟨fun h => ?_, fun h => ?_, ?_⟩
    · have := hA.first s z hz h
      push_cast
      linarith
    · have := hA.last s z hz h
      push_cast
      linarith
    · have := hA.deriv_nonneg s z hz
      push_cast
      linarith

end HigherBord.DualPoint
