import Canon.Lemmas.StableHomotopy.LevelBack
import Canon.Other.Proofs.Lemmas.StableHomotopy.StageLift

/-!
# Weak equivalences from maps back one level up

A map of spectra `f : X → Y` is a weak equivalence when suspension factors through it up to
homotopy one level up. Two forms are used: maps `I × Y_q → X_{q+1}` that restrict to the
structure maps of `X` and compose with `f` to those of `Y`, and, for a map to a loop spectrum
`X → ΩY`, maps `Y_q → X_{q+1}` under which the loops of the map become the suspension, in
either order.

## Main statements

* `SequentialSpectrum.weakEquivalences_of_levelBack`,
  `SequentialSpectrum.weakEquivalences_of_levelLift`: the two geometric forms.
-/

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

open GenLoop
open Canon.StableHomotopy (lastFirst permLoop flipLoop flipCoord homotopic_permLoop
  homotopic_reparam homotopic_of_eq permCoord_mapsTo)

variable {X Y : SequentialSpectrum.{0}} {f : X ⟶ Y}

section Loops

variable {G : X ⟶ Y.loop}

/-- The loops of a map to a loop spectrum as a map of the cylinder. -/
def loopTrack (G : X ⟶ Y.loop) (q : ℕ) : C(I × X.space q, Y.space q) :=
  ⟨fun p => (Hom.app G q p.2 : Path (Y.base q) (Y.base q)) p.1,
    continuous_eval.comp (((Hom.app G q).continuous.comp continuous_snd).prodMk continuous_fst)⟩

/-- The track of the loops takes the collapsed part of the cylinder to the base point. -/
theorem loopTrack_collar (G : X ⟶ Y.loop) (q : ℕ) :
    ∀ p ∈ collar (X.base q), loopTrack G q p = Y.base q := by
  rintro ⟨t, x⟩ (rfl | rfl | rfl)
  exacts [Path.source _, Path.target _,
    congrArg (fun l : Path (Y.base q) (Y.base q) => l t) (G.app_base q)]

/-- The time of the loops as a first coordinate, moved last. -/
theorem ofLoops_mapLoop_eq_permLoop (k m : ℕ) (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    GenLoop.ofLoops (G.mapLoop k γ) =
      permLoop (lastFirst m) (graphLoop (loopTrack G k) (loopTrack_collar G k) γ) :=
  GenLoop.ext _ _ fun y => by
    show (Hom.app G k (γ (Fin.init y)) : Path (Y.base k) (Y.base k)) (y (Fin.last m)) =
      graphLoop (loopTrack G k) (loopTrack_collar G k) γ (y ∘ lastFirst m)
    rw [Canon.StableHomotopy.comp_lastFirst]
    rfl

/-- A map to a loop spectrum with maps back one level up is a weak equivalence when its loops,
moved back, are the suspension and the loops of points moved back are the suspension with the
time reversed, up to homotopy. -/
theorem weakEquivalences_of_levelLift (L : ∀ q, C(Y.space q, X.space (q + 1)))
    (hL : ∀ q, L q (Y.base q) = X.base (q + 1))
    (h₁ : ∀ q, ((L q).comp (loopTrack G q)).HomotopicRel (X.structMap q) (collar (X.base q)))
    (h₂ : ∀ q, ((loopTrack G (q + 1)).comp ((ContinuousMap.id I).prodMap (L q))).HomotopicRel
      ((Y.structMap q).comp (ContinuousMap.prodMap ⟨σ, unitInterval.continuous_symm⟩
        (ContinuousMap.id _))) (collar (Y.base q))) :
    weakEquivalences G := by
  refine weakEquivalences_of_levelwise (fun k m _ x hx => ?_) fun k m _ y => ?_
  · induction x using Quotient.inductionOn with
    | _ γ =>
      have h : GenLoop.Homotopic (GenLoop.ofLoops (G.mapLoop k γ)) GenLoop.const :=
        (GenLoop.ofLoops_homotopic (Quotient.exact hx)).trans
          (homotopic_of_eq (GenLoop.ext _ _ fun _ => rfl))
      rw [ofLoops_mapLoop_eq_permLoop] at h
      let γ₁ := graphLoop (loopTrack G k) (loopTrack_collar G k) γ
      have e : γ₁ = permLoop (lastFirst m).symm (permLoop (lastFirst m) γ₁) :=
        GenLoop.ext _ _ fun y => congrArg γ₁ (funext fun i =>
          (congrArg y ((lastFirst m).symm_apply_apply i)).symm)
      have h' : GenLoop.Homotopic γ₁ GenLoop.const :=
        (homotopic_of_eq e).trans ((homotopic_reparam _ (permCoord_mapsTo _) h).trans
          (homotopic_of_eq (GenLoop.ext _ _ fun _ => rfl)))
      refine Quotient.sound (?_ : GenLoop.Homotopic (X.suspendLoop k m γ) GenLoop.const)
      refine (graphLoop_homotopicRel (fun p hp => (congrArg (L k) (loopTrack_collar G k p hp)).trans
        (hL k)) (X.structMap_collar k) (h₁ k) γ).symm.trans ?_
      have hm := ContinuousMap.HomotopicRel.comp_continuousMap h' (L k)
      rw [show (L k).comp (GenLoop.const : GenLoop (Fin (m + 1)) (Y.space k) (Y.base k)).1 =
        (GenLoop.const : GenLoop (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1))).1 from
          ContinuousMap.ext fun _ => hL k] at hm
      exact (homotopic_of_eq (GenLoop.ext _ _ fun _ => rfl)).trans (hm : GenLoop.Homotopic
        (⟨(L k).comp γ₁.1, fun y hy => (congrArg (L k) (γ₁.2 y hy)).trans (hL k)⟩ :
          GenLoop (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1))) GenLoop.const)
  · induction y using Quotient.inductionOn with
    | _ δ' =>
      let δ := GenLoop.ofLoops δ'
      let a : GenLoop (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1)) :=
        ⟨(L k).comp δ.1, fun y hy => (congrArg (L k) (δ.2 y hy)).trans (hL k)⟩
      let S := GenLoop.ofLoops (Y.loop.suspendLoop k m δ')
      let T := graphLoop (loopTrack G (k + 1)) (loopTrack_collar G (k + 1)) a
      have hT : GenLoop.Homotopic T (flipLoop 0 S) := by
        refine (homotopic_of_eq (GenLoop.ext _ _ fun _ => rfl)).trans
          ((graphLoop_homotopicRel (fun p hp => ?_) (fun p hp => ?_) (h₂ k) δ).trans
            (homotopic_of_eq (GenLoop.ext _ _ fun y => ?_)))
        · refine loopTrack_collar G (k + 1) _ ?_
          exact hp.imp id (Or.imp id fun h => (congrArg (L k) h).trans (hL k))
        · refine Y.structMap_collar k _ ?_
          obtain ⟨t, z⟩ := p
          rcases hp with h | h | h
          · exact Or.inr (Or.inl ((congrArg σ h).trans unitInterval.symm_zero))
          · exact Or.inl ((congrArg σ h).trans unitInterval.symm_one)
          · exact Or.inr (Or.inr h)
        · show Y.structMap k (σ (y 0), δ fun i => y i.succ) = S (flipCoord 0 y)
          simp only [flipCoord, S, ofLoops_suspendLoop, suspendLoop_apply, ContinuousMap.coe_mk,
            Function.update_self, δ]
          congr 3
      have hloops : GenLoop.ofLoops (G.mapLoop (k + 1) a) = permLoop (lastFirst (m + 1)) T :=
        ofLoops_mapLoop_eq_permLoop (k + 1) (m + 1) a
      have hperm := (homotopic_of_eq hloops).trans (homotopic_reparam _ (permCoord_mapsTo _) hT)
      let E : HomotopyGroup (Fin (m + 1)) (Y.loop.space (k + 1)) (Y.loop.base (k + 1)) ≃*
          HomotopyGroup (Fin (m + 1 + 1)) (Y.space (k + 1)) (Y.base (k + 1)) :=
        HomotopyGroup.loopsEquiv (m + 1)
      rcases homotopic_permLoop (x := Y.base (k + 1)) (0 : Fin (m + 1 + 1)) (lastFirst (m + 1))
        with h | h
      · let xa : HomotopyGroup (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1)) := Quotient.mk' a
        refine ⟨xa⁻¹, E.injective (((congrArg E (map_inv (G.mapHomotopyGroup (k + 1) (m + 1))
          xa)).trans (map_inv E _)).trans (inv_eq_iff_eq_inv.2 ?_))⟩
        refine (Quotient.sound (hperm.trans (h (flipLoop 0 S))) :
          (⟦GenLoop.ofLoops (G.mapLoop (k + 1) a)⟧ : HomotopyGroup _ _ _) =
            ⟦flipLoop 0 S⟧).trans ?_
        refine Eq.trans ?_ (HomotopyGroup.inv_spec (i := (0 : Fin (m + 1 + 1))) (p := S)).symm
        refine congrArg _ (GenLoop.ext _ _ fun y => congrArg S (funext fun j => ?_))
        rcases eq_or_ne j 0 with rfl | hj
        · simp [flipCoord]
        · simp [flipCoord, hj]
      · exact ⟨⟦a⟧, E.injective (Quotient.sound ((hperm.trans (h (flipLoop 0 S))).trans
          (homotopic_of_eq (Canon.StableHomotopy.flipLoop_flipLoop 0 S))))⟩

end Loops

end SequentialSpectrum
