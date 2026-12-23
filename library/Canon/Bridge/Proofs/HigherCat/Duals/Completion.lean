import Canon.Bridge.Proofs.HigherCat.Duals.SegalConverse
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointDualizable

/-!
# Duals of completions of framed bordisms

A completion of the framed bordisms of the library `Canon.GammaSpace` has, through a pointed
injectively fibrant model, duals for objects and adjoints for cells up to paths, as a functor
from `Γ`. Every object of a symmetric monoidal such functor with Kan levels is fully dualizable,
the functor itself being the one with duals.

## Main results

* `HigherCat.Bridge.hasDualCells_of_images`
* `HigherCat.Bridge.hasDualCells_pBordFr`
* `HigherCat.Bridge.HasDualCells.isFullyDualizable`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (HasAdjointsAt)

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The induced functors from `Γ` of levelwise weakly equivalent diagrams with Kan levels have
duals up to paths together. -/
theorem hasDualCells_ofGammaSpace_iff {A A' : Canon.GammaSpace.{0} n} (j : A ⟶ A')
    (hA : ∀ p, SSet.KanComplex (A.obj p)) (hA' : ∀ p, SSet.KanComplex (A'.obj p))
    (hj : Canon.IsLevelwiseWeakEquivalence j) :
    HasDualCells (ofGammaSpace A) ↔ HasDualCells (ofGammaSpace A') :=
  hasDualCells_iff_of_isWeakEquivalence
    (Functor.whiskerLeft toCanonGamma (Functor.curry.map j)) (fun _ _ => hA _) (fun _ _ => hA' _)
    fun _ _ => (isWeakEquivalence_iff _).1 (hj _)

/-- A completion of a symmetric monoidal `(n + 1)`-fold Segal space has duals up to paths when
every object gives a 1-morphism with both adjoints in injectively fibrant deloopings, and every
`k`-morphism, `1 ≤ k ≤ n`, has both adjoints after mapping to an injectively fibrant space.
Route: the pointed injectively fibrant model of the proof of full dualizability
(`exists_pointed_model`), whose cells all have adjoints, by
`MultiSimplicialSpace.IsCompletion.hasAdjointsAt`. -/
theorem hasDualCells_of_images {A B : Canon.GammaSpace.{0} (n + 1)} {η : A ⟶ B}
    (hη : Canon.GammaSpace.IsCompletion η) (hA : A.IsSymmetricMonoidalNFoldSegalSpace)
    (hobj : ∀ (P : Canon.GammaSpace.{0} (n + 1)) (φ : A ⟶ P), Canon.IsInjectivelyFibrant P →
      Canon.IsInjectivelyFibrant P.deloop → ∀ x : A.Object,
        HasAdjointsAt 1 P.deloop (Canon.GammaSpace.mapObject φ x))
    (hcell : ∀ (R : Canon.MultiSimplicialSpace.{0} (n + 1)) (Φ : A.level 1 ⟶ R),
      Canon.IsInjectivelyFibrant R → ∀ k, 1 ≤ k → k < n + 1 →
        ∀ c, HasAdjointsAt k R ((Φ.app (op (Canon.MultiSimplex.cell k (n + 1)))).app _ c)) :
    HasDualCells (ofGammaSpace B) := by
  have hB := hη.isSymmetricMonoidalCompleteNFoldSegalSpace hA
  obtain ⟨P, j, hj, hP, hPs, h0⟩ := hB.exists_pointed_model
  let η₀ : A.level 1 ⟶ B.level 1 := (Functor.curry.map η).app (Canon.SegalGamma.mk 1)
  let j₁ : B.level 1 ⟶ P.level 1 := (Functor.curry.map j).app (Canon.SegalGamma.mk 1)
  let η₁ : A.level 1 ⟶ P.level 1 := (Functor.curry.map (η ≫ j)).app (Canon.SegalGamma.mk 1)
  have hP₁ := hP.gammaLevel (Canon.SegalGamma.mk 1)
  have hη₀ : Canon.MultiSimplicialSpace.IsCompletion η₀ := hη.level 1
  have hη₁ : Canon.MultiSimplicialSpace.IsCompletion η₁ := by
    have e : η₁ = η₀ ≫ j₁ := NatTrans.ext (funext fun v => rfl)
    rw [e]
    exact hη₀.comp_levelwise (r := j₁) (fun v => hj (Canon.SegalGamma.mk 1, v)) hP₁
  have hd := Canon.GammaSpace.isInjectivelyFibrant_deloop hP h0
  refine (hasDualCells_ofGammaSpace_iff j (fun p => (hB.isNFold p.1.card).isKan p.2)
    (fun p => (hPs.isNFold p.1.card).isKan p.2) hj).2 ⟨?_, fun k hk hkn => ?_⟩
  · refine (admitsAdjointCells_cells_iff 1 (deloopIso P).hom
      (fun _ => hd.kanComplex_obj _) (fun _ => hP.kanComplex_obj _)
      (fun _ => isWeakEquivalence_of_isIso _)).1 ?_
    refine admitsAdjointCells_of_forall one_pos (by omega) hd
      (fun i _ => isSegalSpace_direction_deloop hPs i) (fun h => absurd h (lt_irrefl 1))
      fun c => ?_
    obtain ⟨z, hz⟩ := hη₁.exists_object hP₁ c
    exact ⟨Canon.MultiSimplicialSpace.HoldsAt.congr hz (hobj P (η ≫ j) hP hd z).1,
      Canon.MultiSimplicialSpace.HoldsAt.congr hz (hobj P (η ≫ j) hP hd z).2⟩
  · refine admitsAdjointCells_of_forall hk hkn hP₁ (fun i _ => (hPs.isNFold 1).isSegal i)
      (fun _ => hPs.isNFold 1) fun c => ?_
    refine hη₁.hasAdjointsAt hP₁ (fun k x => ?_) k c
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨trivial, trivial⟩
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · exact hcell (P.level 1) η₁ hP₁ k hk hk' x
    · exact ⟨Canon.MultiSimplicialSpace.holdsAt_of_le hP₁ (hPs.isNFold 1) hk' _,
        Canon.MultiSimplicialSpace.holdsAt_of_le hP₁ (hPs.isNFold 1) hk' _⟩

/-- A completion of the framed bordisms has duals up to paths. -/
theorem hasDualCells_pBordFr {B : Canon.GammaSpace.{0} (n + 1)} {η : Canon.PBordFr (n + 1) ⟶ B}
    (hη : Canon.GammaSpace.IsCompletion η) : HasDualCells (ofGammaSpace B) :=
  hasDualCells_of_images hη (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr (n + 1))
    (fun _ φ _ hd x => Canon.Bordism.hasAdjointsAt_map_deloop_pBordFr hd
      (Functor.whiskerLeft _ (Functor.whiskerLeft _ (Functor.whiskerLeft _ φ))) x)
    (fun _ Φ hR _ hk hkn c => Canon.Bordism.hasAdjointsAt_map_pBordFr hk hkn hR Φ c)

/-- Every object is equivalent to itself, through its identity. -/
theorem isEquivalentObj_refl {m : ℕ} (X : NUpleSimplicialSpace.{u} m) (x : X.Obj) :
    IsEquivalentObj X x x := by
  cases m with
  | zero => exact rfl
  | succ m => exact
    ⟨Quot.mk _ (X.idHom x), Quot.mk _ (X.idHom x),
      ⟨X.idComp x, congrArg (Quot.mk _) (X.compFirst_idComp x),
        congrArg (Quot.mk _) (X.compSecond_idComp x),
        congrArg (Quot.mk _) (X.compComposite_idComp x)⟩,
      ⟨X.idComp x, congrArg (Quot.mk _) (X.compFirst_idComp x),
        congrArg (Quot.mk _) (X.compSecond_idComp x),
        congrArg (Quot.mk _) (X.compComposite_idComp x)⟩⟩

/-- In a symmetric monoidal functor from `Γ` with Kan levels and duals up to paths every object is
fully dualizable. -/
theorem HasDualCells.isFullyDualizable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (h : HasDualCells A) (hA : IsSymmetricMonoidal A)
    (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) (x : (A.obj (1 : ℕ)).Obj) :
    IsFullyDualizable A x :=
  ⟨A, 𝟙 A, x, hA, h.hasDuals kA, isEquivalentObj_refl _ x⟩

end HigherCat.Bridge
