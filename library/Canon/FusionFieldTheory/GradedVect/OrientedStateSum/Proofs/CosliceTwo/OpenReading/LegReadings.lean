/-
Readings of values with ends on units as edges with ends on a leg.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EndSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativeCylinders

/-!
# Readings on a leg

Values of length one whose ends are units are read as edges with ends on a leg: the edge is read
from the value, and at each end the path of a head joins it to the unit.  For a fibration of ends
this reading extends to the homotopy fibre product.  A homotopy of edges with ends on a leg which
starts with the paths of a head has one with the same edges and points of the leg which starts
with the paths of a head of the source, and one moved at both ends relative to a part keeps its
values there.

## Main results

* `HigherCat.exists_legReading`: **the reading.**
* `HigherCat.exists_homotopy_join`: homotopies with one end, fixed on a part, joined.
* `HigherCat.exists_movedStart`: **the start moved to the paths of the source.**
* `HigherCat.exists_legsHomotopy`: **homotopies of edges with ends on a leg.**
-/

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed Limits Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherCat

variable {A L E₁ E₀ F₁ F₀ V₁ V₀ U P W Y : SSet.{u}} (eA : A ⟶ F₀ ⊗ F₀) (lL : L ⟶ F₀)
  {dF : Fin 2 → (F₁ ⟶ F₀)} {h : (Δ[1] : SSet.{u}) ⊗ F₁ ⟶ F₀}
  (hh : ∀ v, pathSpace.incl F₁ v ≫ h = dF v)

/-- The ends of the path of a head. -/
theorem curry_head_ev {h : (Δ[1] : SSet.{u}) ⊗ F₁ ⟶ F₀}
    (hh : ∀ v, pathSpace.incl F₁ v ≫ h = dF v) (x : W ⟶ F₁) (v : Fin 2) :
    (x ≫ curry h) ≫ pathSpace.ev F₀ v = x ≫ dF v := by
  rw [Category.assoc, pathSpace.comp_ev, uncurry_curry, hh]

section Reading

variable {vE : V₁ ⟶ V₀ ⊗ V₀} {e : U ⟶ V₀} (evA : V₁ ⟶ A) (evF : Fin 2 → (V₁ ⟶ F₁)) (ev₀ : V₀ ⟶ F₀)
  (tL : U ⟶ L) (hA : evA ≫ eA = lift (evF 0 ≫ dF 0) (evF 1 ≫ dF 0))
  (hF₀ : evF 0 ≫ dF 1 = vE ≫ fst _ _ ≫ ev₀) (hF₁ : evF 1 ≫ dF 1 = vE ≫ snd _ _ ≫ ev₀)
  (he : e ≫ ev₀ = tL ≫ lL)

include hh hA hF₀ hF₁ he in
/-- **Values with ends on units, read on the leg.** -/
theorem exists_legReading [SSet.KanComplex V₁] [SSet.KanComplex U] [SSet.KanComplex (V₀ ⊗ V₀)]
    [SSet.KanComplex (U ⊗ U)] [Fibration vE] :
    ∃ Rd : hoPullback vE (e ⊗ₘ e) ⟶ hoPullback eA (lL ⊗ₘ lL),
      ∀ {W : SSet.{u}} (x : W ⟶ V₁) (b : W ⟶ U ⊗ U) (hx : x ≫ vE = b ≫ (e ⊗ₘ e)),
        hoPullback.lift hx ≫ Rd ≫ hoPullback.fst _ _ = x ≫ evA ∧
          hoPullback.lift hx ≫ Rd ≫ hoPullback.snd _ _ = b ≫ (tL ⊗ₘ tL) ∧
          hoPullback.lift hx ≫ Rd ≫ hoPullback.path _ _ =
            pairPaths fun v ↦ (x ≫ evF v) ≫ curry h := by
  obtain ⟨ρ, -, hρ, -, -, -⟩ := exists_strictRetraction (f := vE) (e ⊗ₘ e)
  let x₀ := pullback.fst vE (e ⊗ₘ e)
  let b₀ := pullback.snd vE (e ⊗ₘ e)
  have hc : x₀ ≫ vE = b₀ ≫ (e ⊗ₘ e) := pullback.condition
  let r : pullback vE (e ⊗ₘ e) ⟶ hoPullback eA (lL ⊗ₘ lL) :=
    hoPullback.mk (x₀ ≫ evA) (b₀ ≫ (tL ⊗ₘ tL)) (pairPaths fun v ↦ (x₀ ≫ evF v) ≫ curry h)
      (by
        rw [pairPaths_ev, curry_head_ev hh, curry_head_ev hh, Category.assoc, hA,
          CartesianMonoidalCategory.comp_lift, Category.assoc, Category.assoc])
      (by
        rw [pairPaths_ev, curry_head_ev hh, curry_head_ev hh]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp [hF₀, reassoc_of% hc, he]
        · simp [hF₁, reassoc_of% hc, he])
  refine ⟨ρ ≫ r, fun {W} x b hx ↦ ?_⟩
  have ht : hoPullback.lift hx ≫ ρ = pullback.lift x b hx := by
    have : hoPullback.lift hx = pullback.lift x b hx ≫
        hoPullback.lift (pullback.condition (f := vE) (g := e ⊗ₘ e)) :=
      ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ (pullback.lift_fst _ _ _)
        (pullback.lift_snd _ _ _))).symm
    rw [this, Category.assoc, hρ, Category.comp_id]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Category.assoc, reassoc_of% ht, r, hoPullback.mk_fst, x₀, pullback.lift_fst_assoc]
  · simp only [Category.assoc, reassoc_of% ht, r, hoPullback.mk_snd, b₀, pullback.lift_snd_assoc]
  · simp only [Category.assoc, reassoc_of% ht, r, hoPullback.mk_path]
    rw [comp_pairPaths]
    refine congrArg pairPaths (funext fun v ↦ ?_)
    simp only [x₀, pullback.lift_fst_assoc]

end Reading

/-- **Homotopies with one end, fixed on a part, joined**: their other ends are homotopic relative
to that part. -/
theorem exists_homotopy_join [SSet.KanComplex Y] (i : P ⟶ W) [Mono i] (D D' : W ⊗ Δ[1] ⟶ Y)
    (hend : SSet.ι₁ ≫ D = SSet.ι₁ ≫ D') (hD : i ▷ Δ[1] ≫ D = fst _ _ ≫ i ≫ SSet.ι₀ ≫ D)
    (hD' : i ▷ Δ[1] ≫ D' = fst _ _ ≫ i ≫ SSet.ι₀ ≫ D') :
    ∃ H : W ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ H = SSet.ι₀ ≫ D ∧ SSet.ι₁ ≫ H = SSet.ι₀ ≫ D' ∧
      i ▷ Δ[1] ≫ H = fst _ _ ≫ i ≫ SSet.ι₀ ≫ D := by
  have hi : ∀ {S : SSet.{u}} (f : S ⟶ Y), SSet.ι₀ ≫ fst _ (Δ[1] : SSet.{u}) ≫ f = f ∧
      SSet.ι₁ ≫ fst _ (Δ[1] : SSet.{u}) ≫ f = f := fun f ↦ ⟨by simp [SSet.ι₀], by simp [SSet.ι₁]⟩
  have hw : ∀ f : W ⟶ Y, i ▷ (Δ[1] : SSet.{u}) ≫ fst _ _ ≫ f = fst _ _ ≫ i ≫ f := fun f ↦ by
    simp
  -- each homotopy reversed
  have hrev : ∀ K : W ⊗ Δ[1] ⟶ Y, i ▷ Δ[1] ≫ K = fst _ _ ≫ i ≫ SSet.ι₀ ≫ K →
      ∃ K' : W ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ K' = SSet.ι₁ ≫ K ∧ SSet.ι₁ ≫ K' = SSet.ι₀ ≫ K ∧
        i ▷ Δ[1] ≫ K' = fst _ _ ≫ i ≫ SSet.ι₀ ≫ K := fun K hK ↦ by
    obtain ⟨K', h₀, h₁, hK'⟩ := exists_homotopy_conjugate i (fst _ _ ≫ SSet.ι₀ ≫ K)
      ![K, fst _ _ ≫ SSet.ι₀ ≫ K] (hi _).1.symm ((hi _).1.trans (hi _).2.symm) fun v ↦ by
        fin_cases v
        exacts [hK, (hw _).trans (congrArg (fun t ↦ fst _ _ ≫ i ≫ t) (hi _).1.symm)]
    exact ⟨K', h₀, h₁.trans (hi _).2, hK'.trans (hw _)⟩
  obtain ⟨R, hR₀, hR₁, hR⟩ := hrev D hD
  obtain ⟨R', hR'₀, hR'₁, hR'⟩ := hrev D' hD'
  have hc : i ≫ SSet.ι₁ ≫ D = i ≫ SSet.ι₀ ≫ D := by
    rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hD, ← Category.assoc]
    simp [SSet.ι₁]
  have hc' : i ≫ SSet.ι₁ ≫ D' = i ≫ SSet.ι₀ ≫ D' := by
    rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hD', ← Category.assoc]
    simp [SSet.ι₁]
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_conjugate i (fst _ _ ≫ SSet.ι₁ ≫ D) ![R, R']
    (hR₀.trans (hi _).1.symm) (hR'₀.trans (hend.symm.trans (hi _).2.symm)) fun v ↦ by
      fin_cases v
      exacts [hR.trans (congrArg (fst _ _ ≫ ·) (hc.symm.trans (congrArg (i ≫ ·) hR₀.symm))),
        hR'.trans (congrArg (fst _ _ ≫ ·) (hc'.symm.trans (congrArg (i ≫ ·) hR'₀.symm)))]
  exact ⟨H, h₀.trans hR₁, h₁.trans hR'₁, hH.trans ((hw _).trans (congrArg (fst _ _ ≫ ·) hc))⟩

variable [SSet.KanComplex A] [SSet.KanComplex L] [SSet.KanComplex F₀] {ψ₁ : E₁ ⟶ F₁}
  {M : (Δ[1] : SSet.{u}) ⊗ E₁ ⟶ pathSpace F₀} {p' : E₁ ⟶ pathSpace F₀}
  (hM₀ : pathSpace.incl E₁ 0 ≫ M = ψ₁ ≫ curry h) (hM₁ : pathSpace.incl E₁ 1 ≫ M = p')
  (hM : M ≫ pathEnds F₀ = snd _ _ ≫ ψ₁ ≫ lift (dF 0) (dF 1))

include hh hM₀ hM₁ hM in
omit [SSet.KanComplex A] [SSet.KanComplex L] in
/-- **The start moved to the paths of the source**, with the same edges and points of the leg, by
a homotopy which on the start is that of the paths and fixes the end. -/
theorem exists_movedStart (H : W ⊗ Δ[1] ⟶ hoPullback eA (lL ⊗ₘ lL))
    (y : Fin 2 → (W ⟶ E₁))
    (hpath : SSet.ι₀ ≫ H ≫ hoPullback.path _ _ = pairPaths fun v ↦ y v ≫ ψ₁ ≫ curry h)
    (a : W ⟶ hoPullback eA (lL ⊗ₘ lL))
    (hfst : a ≫ hoPullback.fst _ _ = SSet.ι₀ ≫ H ≫ hoPullback.fst _ _)
    (hsnd : a ≫ hoPullback.snd _ _ = SSet.ι₀ ≫ H ≫ hoPullback.snd _ _)
    (ha : a ≫ hoPullback.path _ _ = pairPaths fun v ↦ y v ≫ p') :
    ∃ H' : W ⊗ Δ[1] ⟶ hoPullback eA (lL ⊗ₘ lL), SSet.ι₀ ≫ H' = a ∧
      SSet.ι₁ ≫ H' = SSet.ι₁ ≫ H ∧ H' ≫ hoPullback.fst _ _ = H ≫ hoPullback.fst _ _ ∧
        H' ≫ hoPullback.snd _ _ = H ≫ hoPullback.snd _ _ ∧
          ∃ Θ : (W ⊗ Δ[1]) ⊗ Δ[1] ⟶ hoPullback eA (lL ⊗ₘ lL),
            SSet.ι₀ ≫ Θ = H ∧ SSet.ι₁ ≫ Θ = H' ∧
            Θ ≫ hoPullback.fst _ _ = fst _ _ ≫ H ≫ hoPullback.fst _ _ ∧
            Θ ≫ hoPullback.snd _ _ = fst _ _ ≫ H ≫ hoPullback.snd _ _ ∧
            SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ Θ ≫ hoPullback.path _ _ =
              (pairPaths fun v ↦ (β_ W (Δ[1] : SSet.{u})).hom ≫ (Δ[1] : SSet.{u}) ◁ y v ≫ M) ∧
            SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ Θ = fst _ _ ≫ SSet.ι₁ ≫ H := by
  let θ := (β_ (Δ[1] : SSet.{u}) W).hom ≫ H
  let π := lift (hoPullback.fst eA (lL ⊗ₘ lL)) (hoPullback.snd eA (lL ⊗ₘ lL))
  have := kanComplex_tensor F₀ F₀
  have : Fibration π := fibration_hoPullback_fst_snd _ _
  have hι₀ : pathSpace.incl W 0 ≫ θ = SSet.ι₀ ≫ H := by
    rw [← ι₀_comp_braiding, Category.assoc, SymmetricCategory.symmetry_assoc]
  have hι₁ : pathSpace.incl W 1 ≫ θ = SSet.ι₁ ≫ H := by
    rw [← ι₁_comp_braiding, Category.assoc, SymmetricCategory.symmetry_assoc]
  let p : W ⟶ hoPullback eA (lL ⊗ₘ lL) := SSet.ι₀ ≫ H
  have hev : ∀ v i, (((Δ[1] : SSet.{u}) ◁ y v ≫ M) ≫ pathSpace.ev F₀ i) =
      snd _ _ ≫ y v ≫ ψ₁ ≫ dF i := fun v i ↦ by
    fin_cases i
    · have := congrArg (fun t ↦ (Δ[1] : SSet.{u}) ◁ y v ≫ t ≫ fst _ _) hM
      simpa [pathEnds] using this
    · have := congrArg (fun t ↦ (Δ[1] : SSet.{u}) ◁ y v ≫ t ≫ snd _ _) hM
      simpa [pathEnds] using this
  have hp : ∀ i, p ≫ hoPullback.path _ _ ≫ pathSpace.ev _ i =
      lift (y 0 ≫ ψ₁ ≫ dF i) (y 1 ≫ ψ₁ ≫ dF i) := fun i ↦ by
    simp only [p, Category.assoc]
    rw [← Category.assoc H, ← Category.assoc SSet.ι₀, hpath, pairPaths_ev,
      ← Category.assoc (y 0), ← Category.assoc (y 1), curry_head_ev hh, curry_head_ev hh,
      Category.assoc, Category.assoc]
  let k : (Δ[1] : SSet.{u}) ⊗ W ⟶ hoPullback eA (lL ⊗ₘ lL) :=
    hoPullback.mk (snd _ _ ≫ p ≫ hoPullback.fst _ _) (snd _ _ ≫ p ≫ hoPullback.snd _ _)
      (pairPaths fun v ↦ (Δ[1] : SSet.{u}) ◁ y v ≫ M)
      (by
        rw [pairPaths_ev, hev, hev, Category.assoc, Category.assoc, hoPullback.condition₀, hp,
          CartesianMonoidalCategory.comp_lift])
      (by
        rw [pairPaths_ev, hev, hev, Category.assoc, Category.assoc, hoPullback.condition₁, hp,
          CartesianMonoidalCategory.comp_lift])
  have hy : ∀ (v i : Fin 2), pathSpace.incl W i ≫ (Δ[1] : SSet.{u}) ◁ y v ≫ M =
      y v ≫ pathSpace.incl E₁ i ≫ M := fun v i ↦ by
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ M) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl, SSet.comp_const]
  have hk₀ : pathSpace.incl W 0 ≫ k = p := hoPullback.hom_ext
    (by simp [k, pathSpace.incl]) (by simp [k, pathSpace.incl]) (by
      rw [Category.assoc, hoPullback.mk_path, comp_pairPaths]
      simp only [hy, hM₀]
      exact hpath.symm.trans (Category.assoc _ _ _).symm)
  have hk₁ : pathSpace.incl W 1 ≫ k = a := hoPullback.hom_ext
    (by rw [hfst]; simp [k, p, pathSpace.incl]) (by rw [hsnd]; simp [k, p, pathSpace.incl]) (by
      rw [Category.assoc, hoPullback.mk_path, comp_pairPaths]
      simp only [hy, hM₁]
      exact ha.symm)
  obtain ⟨θ', hθ, hθπ, G, hG, hG₀, hG₁, hGs⟩ := exists_replaced_sides (p := π) θ
    ![k, snd _ _ ≫ pathSpace.incl W 1 ≫ θ]
    (fun v ↦ by
      fin_cases v
      exacts [hk₀.trans hι₀.symm, by simp [pathSpace.incl]])
    fun v ↦ by
      fin_cases v
      · change k ≫ π = snd _ _ ≫ pathSpace.incl W 0 ≫ θ ≫ π
        rw [reassoc_of% hι₀]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [k, p, π]
      · simp
  refine ⟨(β_ W (Δ[1] : SSet.{u})).hom ≫ θ', ?_, ?_, ?_, ?_,
    (β_ W (Δ[1] : SSet.{u})).hom ▷ (Δ[1] : SSet.{u}) ≫ G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ι₀_comp_braiding, hθ 0]
    exact hk₁
  · rw [← Category.assoc, ι₁_comp_braiding, hθ 1]
    change pathSpace.incl W 1 ≫ snd _ _ ≫ pathSpace.incl W 1 ≫ θ = _
    have e : pathSpace.incl W 1 ≫ snd (Δ[1] : SSet.{u}) W = 𝟙 W :=
      CartesianMonoidalCategory.lift_snd _ _
    rw [reassoc_of% e, hι₁]
  · simpa [π, θ] using congrArg (fun t ↦ (β_ W (Δ[1] : SSet.{u})).hom ≫ t ≫ fst _ _) hθπ
  · simpa [π, θ] using congrArg (fun t ↦ (β_ W (Δ[1] : SSet.{u})).hom ≫ t ≫ snd _ _) hθπ
  · rw [SSet.ι₀_comp_assoc, hG₀]
    exact SymmetricCategory.symmetry_assoc _ _ _
  · rw [SSet.ι₁_comp_assoc, hG₁]
  · simpa [π, θ] using
      congrArg (fun t ↦ (β_ W (Δ[1] : SSet.{u})).hom ▷ (Δ[1] : SSet.{u}) ≫ t ≫ fst _ _) hG
  · simpa [π, θ] using
      congrArg (fun t ↦ (β_ W (Δ[1] : SSet.{u})).hom ▷ (Δ[1] : SSet.{u}) ≫ t ≫ snd _ _) hG
  · rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, ι₀_comp_braiding,
      reassoc_of% (hGs 0)]
    change (β_ W (Δ[1] : SSet.{u})).hom ≫ k ≫ hoPullback.path _ _ = _
    rw [hoPullback.mk_path, comp_pairPaths]
  · rw [← MonoidalCategory.comp_whiskerRight_assoc, ι₁_comp_braiding, hGs 1]
    change (β_ W (Δ[1] : SSet.{u})).hom ≫ snd _ _ ≫ pathSpace.incl W 1 ≫ θ = _
    simp [hι₁]

include hh hM₀ hM₁ hM in
/-- **Homotopies of edges with ends on a leg**: a homotopy read on the leg, moved at both ends
relative to a part and at its start to the paths of the source, has its edges and points of the
leg on that part and is homotopic to it there along the paths at the start. -/
theorem exists_legsHomotopy (i : P ⟶ W) [Mono i]
    (Q : W ⊗ Δ[1] ⟶ hoPullback eA (lL ⊗ₘ lL))
    (D : Fin 2 → (W ⊗ Δ[1] ⟶ hoPullback eA (lL ⊗ₘ lL)))
    (hD₀ : SSet.ι₀ ≫ D 0 = SSet.ι₀ ≫ Q) (hD₁ : SSet.ι₀ ≫ D 1 = SSet.ι₁ ≫ Q)
    (hDi : ∀ v, i ▷ Δ[1] ≫ D v = fst _ _ ≫ i ≫ SSet.ι₀ ≫ D v) (y : Fin 2 → (W ⟶ E₁))
    (hpath : SSet.ι₁ ≫ D 0 ≫ hoPullback.path _ _ = pairPaths fun v ↦ y v ≫ ψ₁ ≫ curry h)
    (a : W ⟶ hoPullback eA (lL ⊗ₘ lL))
    (hfst : a ≫ hoPullback.fst _ _ = SSet.ι₁ ≫ D 0 ≫ hoPullback.fst _ _)
    (hsnd : a ≫ hoPullback.snd _ _ = SSet.ι₁ ≫ D 0 ≫ hoPullback.snd _ _)
    (ha : a ≫ hoPullback.path _ _ = pairPaths fun v ↦ y v ≫ p') :
    ∃ H : W ⊗ Δ[1] ⟶ hoPullback eA (lL ⊗ₘ lL), SSet.ι₀ ≫ H = a ∧
      SSet.ι₁ ≫ H = SSet.ι₁ ≫ D 1 ∧
        ∃ Θ : (P ⊗ Δ[1]) ⊗ Δ[1] ⟶ hoPullback eA (lL ⊗ₘ lL),
          SSet.ι₀ ≫ Θ = i ▷ Δ[1] ≫ Q ∧ SSet.ι₁ ≫ Θ = i ▷ Δ[1] ≫ H ∧
          Θ ≫ hoPullback.fst _ _ = fst _ _ ≫ i ▷ Δ[1] ≫ Q ≫ hoPullback.fst _ _ ∧
          Θ ≫ hoPullback.snd _ _ = fst _ _ ≫ i ▷ Δ[1] ≫ Q ≫ hoPullback.snd _ _ ∧
          SSet.ι₀ ▷ (Δ[1] : SSet.{u}) ≫ Θ ≫ hoPullback.path _ _ =
            (pairPaths fun v ↦
              (β_ P (Δ[1] : SSet.{u})).hom ≫ (Δ[1] : SSet.{u}) ◁ (i ≫ y v) ≫ M) ∧
          SSet.ι₁ ▷ (Δ[1] : SSet.{u}) ≫ Θ = fst _ _ ≫ SSet.ι₁ ≫ i ▷ Δ[1] ≫ Q := by
  have := kanComplex_tensor F₀ F₀
  have := kanComplex_tensor L L
  have : SSet.KanComplex (hoPullback eA (lL ⊗ₘ lL)) := kanComplex_hoPullback _ _
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_conjugate i Q D hD₀ hD₁ hDi
  obtain ⟨H', h₀', h₁', -, -, Θ, t₀, t₁, tfst, tsnd, tpath, tend⟩ :=
    exists_movedStart eA lL hh hM₀ hM₁ hM H y (by rw [reassoc_of% h₀, hpath]) a
      (by rw [reassoc_of% h₀, hfst]) (by rw [reassoc_of% h₀, hsnd]) ha
  refine ⟨H', h₀', h₁'.trans h₁, i ▷ Δ[1] ▷ Δ[1] ≫ Θ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, t₀, hH]
  · rw [SSet.ι₁_comp_assoc, t₁]
  · rw [Category.assoc, tfst, CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% hH]
  · rw [Category.assoc, tsnd, CartesianMonoidalCategory.whiskerRight_fst_assoc, reassoc_of% hH]
  · rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, SSet.ι₀_comp,
      MonoidalCategory.comp_whiskerRight_assoc, tpath, comp_pairPaths]
    refine congrArg pairPaths (funext fun v ↦ ?_)
    rw [BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  · rw [← MonoidalCategory.comp_whiskerRight_assoc, SSet.ι₁_comp,
      MonoidalCategory.comp_whiskerRight_assoc, tend,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, ← hH, SSet.ι₁_comp_assoc]

end HigherCat
