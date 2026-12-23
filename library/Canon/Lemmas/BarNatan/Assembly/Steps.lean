/-
The steps of movies of tangle diagrams between records put together.
-/
import Canon.Lemmas.BarNatan.Assembly.Entries
import Canon.Lemmas.BarNatan.Assembly.Order
import Canon.Lemmas.BarNatan.Assembly.SameCurve
import Canon.Lemmas.BarNatan.Assembly.StepCurves
import Canon.Lemmas.BarNatan.Ends.Signs
import Canon.Lemmas.BarNatan.MovieChainMap

/-!
# Steps between records put together

The entries that an oriented planar arc diagram induces from those of a map between two diagrams in
its hole `0` are composed from these entries and from identities, with signs, in the other holes.
Relabellings of the records in the holes give a step of a movie between records put together, whose
entries are composed from those of the relabellings.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.signedUnit`: the entries of an identity with signs.
* `BarNatan.OrientedPlanarArcCode.tangleActEntry_eq_entries`: the induced entries.
* `BarNatan.OrientedPlanarArcCode.Assembly.exists_relabelStep`: the step of relabellings in the
  holes.
* `BarNatan.OrientedPlanarArcCode.exists_relabelStep`: a relabelling inside a larger diagram.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

/-- The entries of the identity with the sign `(-1)^(n * h)` at the states with `h` crossings with
their `1`-smoothing. -/
noncomputable def OrientedTangleDiagram.signedUnit {s : List Bool} (n : ℕ)
    (X : OrientedTangleDiagram s) : X.Entries X := fun a a' =>
  (-1 : ℤ) ^ (n * cubeHeight a) • cubeDelta (fun u => Cob3l.of (X.smoothing u)) a a'

namespace OrientedPlanarArcCode

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' : OrientedTangleDiagram s₀} (f : L.Entries L') (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The entries `f` in the hole `0`, and identities with signs in the other holes. -/
noncomputable def activeEntries (n : ℕ) :
    ∀ i, (withActive L T i).Entries (withActive L' T i) :=
  Fin.cases f fun j => (T j).signedUnit n

/-- The entries that `D` induces from those of a map between two diagrams in its hole `0`. -/
theorem tangleActEntry_eq_entries : D.tangleActEntry f T J ν hJ J' ν' hJ' =
    (D.compositeAssembly (withActive L T) J ν hJ).entries
      (D.compositeAssembly (withActive L' T) J' ν' hJ')
      (activeEntries f T (L.numNegative + L'.numNegative)) := by
  funext a a'
  let b := pieceState (withActive L T) a
  let b' := pieceState (withActive L' T) a'
  have h1 := congrArg Cob3l.homMk
    (Cobordism.ofMatching_eq_ofIso _ (D.sameClosedCurve_iff (withActive L T) J ν hJ a))
  have h2 := congrArg Cob3l.homMk (Cobordism.ofMatching_swap_eq_ofIso_symm _
    (D.sameClosedCurve_iff (withActive L' T) J' ν' hJ' a'))
  refine (congrArg₂ (fun x z => (-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
      ∑ j : Fin d, cubeHeight (b j.succ)) • (x ≫ D.toArcDiagram.smoothingHom
        D.toPlanarArcCode.planar (actFamily f T b b') ≫ z)) h1 h2).trans ?_
  let c : Fin (d + 1) → ℤ := Fin.cases 1 fun j =>
    (-1 : ℤ) ^ ((L.numNegative + L'.numNegative) * cubeHeight (b j.succ))
  have hc : ∏ i, c i = (-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
      ∑ j : Fin d, cubeHeight (b j.succ)) := by
    rw [Fin.prod_univ_succ, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    exact one_mul _
  have hf : (fun i => activeEntries f T (L.numNegative + L'.numNegative) i (b i) (b' i)) =
      fun i => c i • actFamily f T b b' i := by
    funext i
    refine Fin.cases (one_smul ℤ _).symm (fun j => rfl) i
  refine (congrArg (· • _) hc.symm).trans ?_
  refine ((Assembly.entry_zsmul (D.compositeAssembly (withActive L T) J ν hJ)
    (D.compositeAssembly (withActive L' T) J' ν' hJ') (Assembly.apply_cross _ a)
    (Assembly.apply_cross _ a') c _).symm).trans ?_
  exact congrArg _ hf.symm

end Act

namespace Assembly

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {D : OrientedPlanarArcCode ι ss s} {V V' : ∀ i, OrientedTangleDiagram (ss i)}
  {U U' : OrientedTangleDiagram s} (A : D.Assembly V U) (A' : D.Assembly V' U')

/-- **Records put together from relabelled records** are related by a step of a movie, whose entries
are composed from the product cobordisms in the holes. -/
theorem exists_relabelStep (R : ∀ i, (V i).Renaming (V' i)) :
    ∃ (e : Fin U.numCrossings ≃ Fin U'.numCrossings) (σ : TangleStep U U'),
      σ.interaction = none ∧ σ.Common = A.Share A' (fun i c c' => (R i).strand c = c') ∧
      (∀ x, e (A.cross x) = A'.cross ⟨x.1, (R x.1).cross x.2⟩) ∧
      ∀ a a', σ.entry a a' = cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a •
        A.entries A' (fun i => (R i).entry) a a' := by
  obtain ⟨S, hc, -, ho, hi⟩ := A.exists_renaming A' R
  obtain ⟨π, hS, hπ⟩ := S.exists_isRelabelling
  have hk : (TangleStep.relabel S.cross S.turn π hS).Common =
      A.Share A' (fun i c c' => (R i).strand c = c') :=
    TangleStep.common_eq fun u v => (TangleStep.keeps_relabel_iff S hS hπ u v).trans
      (A.share_renaming A' R ho hi _ _).symm
  exact ⟨S.cross, .relabel S.cross S.turn π hS, rfl, hk, hc, fun a a' =>
    (S.tangleRelabelEntry_eq hS hπ a a').trans (congrArg _
      (A.entry_renaming A' R S hc ho hi (A.apply_cross a) (A'.apply_cross a')))⟩

end Assembly

section Relabel

variable {d : ℕ} {s : List Bool} {ss : Fin d → List Bool} {s' : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s ss) s')
  {X Y : OrientedTangleDiagram s} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive X T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive X T))) ≃ D.SeamLoop (withActive X T))
  (hJ : D.IsRegionGluing (withActive X T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive Y T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive Y T))) ≃ D.SeamLoop (withActive Y T))
  (hJ' : D.IsRegionGluing (withActive Y T) J')

/-- A relabelling in the hole `0`, the records in the other holes being kept. -/
def activeRenaming (R : X.Renaming Y) : ∀ i, (withActive X T i).Renaming (withActive Y T i) :=
  Fin.cases R fun j => OrientedTangleDiagram.Renaming.refl (T j)

/-- **A relabelling inside a larger diagram** is a relabelling, with the induced entries. -/
theorem exists_relabelStep {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) :
    ∃ σ : TangleStep (D.composite (withActive X T) J ν hJ) (D.composite (withActive Y T) J' ν' hJ'),
      σ.interaction = none ∧
        σ.Common = (D.compositeAssembly (withActive X T) J ν hJ).Share
          (D.compositeAssembly (withActive Y T) J' ν' hJ')
          (Fin.cases (TangleStep.relabel e r π h).Common fun _ => Eq) ∧
        σ.entry = D.tangleActEntry (tangleRelabelEntry e r π) T J ν hJ J' ν' hJ' := by
  obtain ⟨R, rfl, rfl, hπ⟩ := h.exists_renaming
  obtain ⟨E, σ, hi, hk, hE, hσ⟩ := (D.compositeAssembly (withActive X T) J ν hJ).exists_relabelStep
    (D.compositeAssembly (withActive Y T) J' ν' hJ') (activeRenaming T R)
  have hK : (fun i c c' => (activeRenaming T R i).strand c = c') =
      Fin.cases (TangleStep.relabel R.cross R.turn π h).Common fun _ => Eq := funext fun i =>
    Fin.cases (TangleStep.common_eq (TangleStep.keeps_relabel_iff R h hπ)).symm (fun _ => rfl) i
  refine ⟨σ, hi, hk.trans (congrArg _ hK), (funext fun a => funext fun a' => ?_).trans
    (D.tangleActEntry_eq_entries _ T J ν hJ J' ν' hJ').symm⟩
  let b := pieceState (withActive X T) a
  let b' := pieceState (withActive Y T) a'
  let c : Fin (d + 1) → ℤ := Fin.cases (cubeInvSign inferInstance
    (LinearOrder.lift' R.cross R.cross.injective) (b 0)) fun _ => 1
  have h1 : (fun i => activeEntries (tangleRelabelEntry R.cross R.turn π) T
      (X.numNegative + Y.numNegative) i (b i) (b' i)) =
      fun i => c i • (activeRenaming T R i).entry (b i) (b' i) := by
    funext i
    refine Fin.cases (R.tangleRelabelEntry_eq h hπ _ _) (fun j => ?_) i
    refine (congrArg₂ (· • ·) (Even.neg_one_pow (Even.mul_right
      (h.card_sign.1 ▸ Even.add_self X.numNegative) _))
      (OrientedTangleDiagram.Renaming.refl_entry (T j) _ _).symm)
  have h3 : cubeInvSign inferInstance (LinearOrder.lift' E E.injective) a = ∏ i, c i := by
    rw [Fin.prod_univ_succ]
    refine Eq.trans ?_ ((mul_one _).symm.trans
      (congrArg (c 0 * ·) (Finset.prod_eq_one fun _ _ => rfl).symm))
    exact cubeInvSign_lift_eq_head (fun i => (activeRenaming T R i).cross)
      (fun _ _ _ h => h) E (fun i c => hE ⟨i, c⟩) a
  rw [hσ, h3]
  exact (Assembly.entry_zsmul _ _ _ _ c _).symm.trans (congrArg _ h1.symm)

end Relabel

end OrientedPlanarArcCode

end BarNatan
