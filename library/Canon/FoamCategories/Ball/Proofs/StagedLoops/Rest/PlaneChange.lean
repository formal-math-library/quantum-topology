/-
Drawings carried along by diffeomorphisms of the plane.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints

/-!
# Changes of the plane

A diffeomorphism of the plane that is isotopic to the identity, and a positive scale of the
heights, carry a drawn link to a drawn link.

## Main definitions and results

* `FloerLinks.Sweep.IsPlaneChange`: such maps of the plane.
* `FloerLinks.Sweep.IsPlaneChange.trans`: they compose.
* `FloerLinks.Sweep.IsPlaneChange.exists_changed`: the carried link and its drawing.
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot Set
open Diagram (SameParam vertProj)
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- A smooth regular homeomorphism of the plane at the end of an isotopy. -/
structure IsPlaneChange (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  /-- It is smooth. -/
  smooth : ContDiff ℝ ∞ g
  /-- Its differential is regular. -/
  regular : ∀ x, Function.Injective (fderiv ℝ g x)
  /-- It ends an isotopy. -/
  isotopy : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x

namespace IsPlaneChange

variable {g g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- One change after the other. -/
theorem trans (hg : IsPlaneChange g) (hg' : IsPlaneChange g') : IsPlaneChange (g.trans g') := by
  obtain ⟨ψ, hψ⟩ := hg.isotopy
  obtain ⟨χ, hχ⟩ := hg'.isotopy
  refine ⟨hg'.smooth.comp hg.smooth, fun x => ?_,
    ⟨fun s => (ψ.toFun s).trans (χ.toFun s), ?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [show ⇑(g.trans g') = g' ∘ g from rfl, fderiv_comp x
      ((hg'.smooth.differentiable (by simp)) _) ((hg.smooth.differentiable (by simp)) x)]
    exact (hg'.regular _).comp (hg.regular x)
  · exact χ.2.1.comp (continuous_fst.prodMk ψ.2.1)
  · show χ.toFun 0 (ψ.toFun 0 x) = x
    rw [show ψ.toFun 0 x = x from ψ.2.2 x]
    exact χ.2.2 x
  · show χ.toFun 1 (ψ.toFun 1 x) = g' (g x)
    rw [hψ, hχ]

/-- **The carried link**, with the carried drawing. -/
theorem exists_changed (hg : IsPlaneChange g) {D : DrawnDiagram} {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L h)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i θ, M i θ =
        !₂[(g (planeProj (L i θ))).1, (g (planeProj (L i θ))).2, κ * L i θ 2]) ∧
      Draws D M (h.trans g) := by
  classical
  obtain ⟨⟨ψ, hψ⟩, ⟨P, hP⟩, comp, u, hu, hn, hc, ho⟩ := hd
  set F : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i θ =>
    !₂[(g (planeProj (L i θ))).1, (g (planeProj (L i θ))).2, κ * L i θ 2] with hF
  have hcoord : ∀ i (l : Fin 3), ContDiff ℝ ∞ fun θ => L i θ l := fun i =>
    contDiff_euclidean.1 (L.contDiff i)
  have hproj : ∀ i, ContDiff ℝ ∞ fun θ => planeProj (L i θ) := fun i =>
    (hcoord i 0).prodMk (hcoord i 1)
  have hsm : ∀ i, ContDiff ℝ ∞ (F i) := fun i => by
    rw [contDiff_euclidean]
    intro l
    fin_cases l <;> simp [hF]
    · exact (hg.smooth.comp (hproj i)).fst
    · exact (hg.smooth.comp (hproj i)).snd
    · exact contDiff_const.mul (hcoord i 2)
  have hprojF : ∀ i θ, planeProj (F i θ) = g (planeProj (L i θ)) := fun i θ => by
    simp [hF, planeProj]
  have hFinj : ∀ i j s t, F i s = F j t → L i s = L j t := fun i j s t e => by
    have h₁ := g.injective ((hprojF i s).symm.trans ((congrArg planeProj e).trans (hprojF j t)))
    have h₂ : κ * L i s 2 = κ * L j t 2 := by
      simpa [hF] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
    ext l
    fin_cases l
    · exact congrArg Prod.fst h₁
    · exact congrArg Prod.snd h₁
    · exact mul_left_cancel₀ hκ.ne' h₂
  -- projections and velocities
  have hv : ∀ x, vertProj x = !₂[(planeProj x).1, (planeProj x).2] := fun x => by
    simp [vertProj, planeProj]
  have hsame : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, vertProj x = vertProj y ↔
      planeProj x = planeProj y := fun {x y} => by simp [vertProj, planeProj]
  have hdL : ∀ i θ, HasDerivAt (fun t => planeProj (L i t)) (planeProj (deriv (L i) θ)) θ :=
    fun i θ => by
    have hd := ((L.contDiff i).differentiable (by simp) θ).hasDerivAt
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ hd).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ hd)
  have hdF : ∀ i θ, planeProj (deriv (F i) θ) =
      fderiv ℝ g (planeProj (L i θ)) (planeProj (deriv (L i) θ)) := fun i θ => by
    have h₁ := (hg.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (hdL i θ)
    have hd := ((hsm i).differentiable (by simp) θ).hasDerivAt
    have h₂ : HasDerivAt (fun t => planeProj (F i t)) (planeProj (deriv (F i) θ)) θ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ hd).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ hd)
    simp only [hprojF] at h₂
    exact h₂.unique h₁
  have hzero : vertProj 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext l; fin_cases l <;> simp [vertProj]
  have himm : ∀ i θ, planeProj (deriv (L i) θ) ≠ 0 := fun i θ h0 => by
    refine P.deriv_ne_zero' i θ ?_
    rw [show (P i : ℝ → EuclideanSpace ℝ (Fin 2)) = fun t => vertProj (L i t) from funext (hP.1 i),
      Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) θ), hv, h0]
    ext l; fin_cases l <;> simp
  have himmF : ∀ i θ, vertProj (deriv (F i) θ) ≠ 0 := fun i θ h0 => by
    have h1 : planeProj (deriv (F i) θ) = planeProj 0 := hsame.1 (h0.trans hzero.symm)
    rw [hdF] at h1
    exact himm i θ (hg.regular _ (h1.trans (by simp [planeProj])))
  let M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := Knot.Link.ofContDiff F hsm
    (fun i θ => by simp [hF, L.periodic i θ])
    (fun i t h0 => himmF i t (by rw [h0, hzero]))
    (fun i j s t e => (L.injective (hFinj i j s t e)))
  have hM : ∀ i, (M i : ℝ → EuclideanSpace ℝ (Fin 3)) = F i := fun i => rfl
  have hback : ∀ i j s t, vertProj (M i s) = vertProj (M j t) → P i s = P j t := by
    intro i j s t e
    rw [hsame, hM, hM, hprojF, hprojF] at e
    rw [hP.1, hP.1, hsame]
    exact g.injective e
  have htrans : ∀ i j s t, vertProj (M i s) = vertProj (M j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (M i) s), vertProj (deriv (M j) t)] := by
    intro i j s t e hne
    have h0 := P.transversal' i j s t (hback i j s t e) hne
    rw [show (P i : ℝ → EuclideanSpace ℝ (Fin 2)) = fun t => vertProj (L i t) from funext (hP.1 i),
      show (P j : ℝ → EuclideanSpace ℝ (Fin 2)) = fun t => vertProj (L j t) from funext (hP.1 j),
      Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) s),
      Diagram.deriv_vertProj_comp ((L.contDiff j).differentiable (by simp) t)] at h0
    rw [LinearIndependent.pair_iff] at h0 ⊢
    intro x y hxy
    have hlin : ∀ a b : EuclideanSpace ℝ (Fin 3),
        vertProj (x • a + y • b) = x • vertProj a + y • vertProj b := fun a b => by
      ext l; fin_cases l <;> simp [vertProj]
    have hlin' : ∀ a b : EuclideanSpace ℝ (Fin 3),
        planeProj (x • a + y • b) = x • planeProj a + y • planeProj b := fun a b => by
      simp [planeProj]
    refine h0 x y ?_
    rw [← hlin, ← hzero] at hxy ⊢
    rw [hsame, hlin', hM, hM, hdF, hdF,
      show planeProj (L j t) = planeProj (L i s) by
        rw [← hsame, ← hP.1, ← hP.1]; exact (hback i j s t e).symm,
      ← map_smul, ← map_smul, ← map_add] at hxy
    rw [hsame, hlin', show planeProj (0 : EuclideanSpace ℝ (Fin 3)) = 0 by simp [planeProj]]
    exact hg.regular _ (hxy.trans (by simp [planeProj]))
  have htriple : ∀ i j l s t v, vertProj (M i s) = vertProj (M j t) →
      vertProj (M j t) = vertProj (M l v) →
      SameParam i j s t ∨ SameParam j l t v ∨ SameParam i l s v :=
    fun i j l s t v e e' => P.no_triple' i j l s t v (hback _ _ _ _ e) (hback _ _ _ _ e')
  have himmM : ∀ i t, vertProj (deriv (M i) t) ≠ 0 := himmF
  refine ⟨M, fun i θ => rfl, ⟨?_, ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLink M himmM htrans
    htriple⟩, comp, u, fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ?_⟩, fun e e' he => ?_,
    fun i θ => ?_, fun c s hs s' hs' he => ?_⟩⟩
  · obtain ⟨χ, hχ⟩ := hg.isotopy
    refine ⟨⟨fun s => (ψ.toFun s).trans (χ.toFun s), χ.2.1.comp (continuous_fst.prodMk ψ.2.1),
      fun x => ?_⟩, fun x => ?_⟩
    · show χ.toFun 0 (ψ.toFun 0 x) = x
      rw [show ψ.toFun 0 x = x from ψ.2.2 x]
      exact χ.2.2 x
    · show χ.toFun 1 (ψ.toFun 1 x) = g (h x)
      rw [hψ, hχ]
  · rw [hM, hprojF, (hu e).2.2 s hs]
    rfl
  · have e₀ := hn e e' he
    simp only [hM, hF, e₀]
  · obtain ⟨e, s, hs, he⟩ := hc i θ
    exact ⟨e, s, hs, by simp only [hM, hF, he]⟩
  · have h₁ := ho c s hs s' hs' he
    simpa [hM, hF] using mul_lt_mul_of_pos_left h₁ hκ

end IsPlaneChange

end FloerLinks.Sweep
