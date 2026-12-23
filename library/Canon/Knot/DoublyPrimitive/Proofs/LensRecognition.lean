/-
Recognition of lens spaces as unions of two solid tori.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusExponent
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.LensSpace.Filling
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.TorusExtension
import Canon.Lemmas.FurtherProofs.LensRecognition.TorusMaps

/-!
# Spaces made of two solid tori

Let `j` and `g` be two closed embeddings of the solid torus into a space `X` whose images cover
`X` and meet exactly in their boundary tori. If the meridian of `g` has class `(a, p)` on the
boundary torus of `j`, first around the disc and then along the core, and `p ≠ 0`, then `X` is
homeomorphic to the lens space `L(|p|, a)`, by a homeomorphism under which the exponent of a loop
of `j` is, up to one sign, its winding number along the core.

## Main results

* `FloerLinks.Greene.exists_linear_gluing`: after a change of coordinates of the second solid
  torus the gluing map is an integer matrix.
* `FloerLinks.Greene.exists_homeomorph_lensSpace`: the recognition, with the exponents.
-/

open Set Metric Topology

noncomputable section

namespace FloerLinks.Greene

open Manifold3 SolidTorusExtension

variable {X : Type*} [TopologicalSpace X] {j g : closedBall (0 : ℂ) 1 × Circle → X}

/-- Conjugating the second coordinate gives `L(n, -a) ≅ L(n, a)`, and keeps the piece
`‖w‖ ≤ ‖z‖`. -/
theorem exists_homeomorph_neg (n : ℕ) (a : ℤ) :
    ∃ f : LensSpace n (-a) ≃ₜ LensSpace n a,
      f '' (LensSpace.mk n (-a) ''
        {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) =
      LensSpace.mk n a ''
        {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} := by
  obtain ⟨f, hf⟩ : ∃ f : LensSpace n (-a) ≃ₜ LensSpace n a, ∀ x,
      f (LensSpace.mk n (-a) x) = LensSpace.mk n a (ComplexSphere.conjSnd x) :=
    ComplexSphere.exists_homeomorph_of_modEq_neg
    (f := LensSpace.mk n (-a)) (g := LensSpace.mk n a)
    isQuotientMap_quotient_mk' isQuotientMap_quotient_mk'
    (Circle.exp_two_pi_div_pow_self _) (LensSpace.mk_eq_mk_iff _ _) (LensSpace.mk_eq_mk_iff _ _)
    (by rw [neg_neg])
  refine ⟨f, ?_⟩
  simp only [image_image, hf]
  rw [← image_image (LensSpace.mk n a)]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨ComplexSphere.conjSnd x, by simpa using hx, ComplexSphere.conjSnd_conjSnd x⟩

/-- Two solid tori glued along their boundary tori are, after a change of coordinates of the
second one, glued by an integer matrix, which carries the meridian to a curve of the class of the
old meridian, up to sign. -/
theorem exists_linear_gluing (hj : IsClosedEmbedding j) (hg : IsClosedEmbedding g)
    (hint : range j ∩ range g = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    (γ : C(Circle, Circle × Circle))
    (hγ : ∀ u, g (solidTorusMeridian u) = j (torusToSolidTorus (γ u))) :
    ∃ (U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (g' : closedBall (0 : ℂ) 1 × Circle → X),
      IsClosedEmbedding g' ∧ range g' = range g ∧
      range j ∩ range g' = j '' {x | ‖(x.1 : ℂ)‖ = 1} ∧
      g' '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1} ∧
      (∀ p, g' (torusToSolidTorus p) = j (torusToSolidTorus (Torus.monomialMap U p))) ∧
      Torus.loopClass γ = (U : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1, 0] := by
  obtain ⟨a, ha⟩ := exists_homeomorph_of_range_eq_image
    (hg.isEmbedding.comp isEmbedding_torusToSolidTorus)
    (hj.isEmbedding.comp isEmbedding_torusToSolidTorus) (T := univ) (by
      rw [range_comp, range_torusToSolidTorus, hbd, image_univ, range_comp,
        range_torusToSolidTorus])
  set φ : Circle × Circle ≃ₜ Circle × Circle := a.trans (Homeomorph.Set.univ _)
  have hφ : ∀ p, j (torusToSolidTorus (φ p)) = g (torusToSolidTorus p) := fun p => ha p
  have hγφ : γ = (φ : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst :=
    ContinuousMap.ext fun u => isEmbedding_torusToSolidTorus.injective
      (hj.injective ((hγ u).symm.trans (hφ (u, 1)).symm))
  obtain ⟨A, hA⟩ := FurtherProofs.LensRecognition.exists_homotopic_monomialMap
    (φ : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB⟩ := FurtherProofs.LensRecognition.exists_homotopic_monomialMap
    (φ.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hA.comp hB
    rw [show (φ : C(Circle × Circle, Circle × Circle)).comp
      (φ.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ from
        ContinuousMap.ext φ.apply_symm_apply] at h
    exact h.symm)
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨A, B, hAB, mul_eq_one_comm.1 hAB⟩
  have hhom : ((φ.trans (Torus.monomialHomeo U).symm : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _) := by
    have h := (ContinuousMap.Homotopic.refl (Torus.monomialMap B)).comp hA
    rw [← Torus.monomialMap_mul, mul_eq_one_comm.1 hAB, Torus.monomialMap_one] at h
    exact h
  obtain ⟨τ, hτ⟩ := FurtherProofs.exists_solidTorusHomeomorph_of_degree_eq_zero
    (φ.trans (Torus.monomialHomeo U).symm) (by
      rw [Circle.degree_eq_of_homotopic
        ((ContinuousMap.Homotopic.refl _).comp (hhom.comp (.refl _))),
        show ContinuousMap.snd.comp ((ContinuousMap.id (Circle × Circle)).comp Torus.loopFst) =
          ContinuousMap.const Circle 1 from rfl, Circle.degree_const])
  have hr : range (g ∘ τ.symm) = range g := τ.symm.surjective.range_comp g
  have hglue : ∀ p, g (τ.symm (torusToSolidTorus p)) =
      j (torusToSolidTorus (Torus.monomialMap A p)) := fun p => by
    obtain ⟨q, rfl⟩ := (φ.trans (Torus.monomialHomeo U).symm).surjective p
    have h1 : τ.symm (torusToSolidTorus ((φ.trans (Torus.monomialHomeo U).symm) q)) =
        torusToSolidTorus q := τ.symm_apply_eq.2 (hτ q.1 q.2).symm
    rw [h1, ← hφ]
    exact congrArg (fun x => j (torusToSolidTorus x))
      ((Torus.monomialHomeo U).apply_symm_apply (φ q)).symm
  refine ⟨U, g ∘ τ.symm, hg.comp τ.symm.isClosedEmbedding, hr, by rw [hr, hint], ?_, hglue, ?_⟩
  · rw [← range_torusToSolidTorus, ← range_comp, ← range_comp]
    exact (congrArg range (funext fun p => hglue p)).trans
      ((Torus.monomialHomeo U).surjective.range_comp (j ∘ torusToSolidTorus))
  · rw [hγφ, Torus.loopClass_comp_of_homotopic hA, Torus.loopClass_loopFst]

/-- The solid torus filled along the curve `u ↦ (u ^ a, u ^ n)` of its boundary is `L(n, a)`,
the filled torus becoming the image of the piece `‖w‖ ≤ ‖z‖` of the sphere. -/
theorem exists_homeomorph_lensSpace_of_meridian (hj : IsClosedEmbedding j)
    (hg : IsClosedEmbedding g) (hcov : range j ∪ range g = univ)
    (hint : range j ∩ range g = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    {n : ℕ} {a : ℤ} (hn : n ≠ 0) (hco : IsCoprime (n : ℤ) a)
    (hmer : ∀ u : Circle, g (solidTorusMeridian u) = j (torusToSolidTorus (u ^ a, u ^ n))) :
    ∃ e : X ≃ₜ LensSpace n a, range (e ∘ j) = LensSpace.mk n a ''
      {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} := by
  obtain ⟨j', g', hj', hg', hcov', hint', hbd', hmer', hrj, -⟩ :=
    ComplexSphere.exists_filling_of_cyclic (f := LensSpace.mk n (-a))
      isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div n hn) hn hco.neg_right
      (LensSpace.mk_eq_mk_iff n (-a))
  have h1 : IsDehnFillingGluing j (fun _ : Unit => g) (fun _ => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => torusToSolidTorus (u ^ a, u ^ n)) :=
    ⟨hj, fun _ => hg, fun i k h => (h (Subsingleton.elim i k)).elim,
      by rw [iUnion_const, hcov], fun _ => hint, fun _ => hbd, fun _ => hmer⟩
  have h2 : IsDehnFillingGluing j' (fun _ : Unit => g') (fun _ => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => torusToSolidTorus (u ^ a, u ^ n)) :=
    ⟨hj', fun _ => hg', fun i k h => (h (Subsingleton.elim i k)).elim,
      by rw [iUnion_const, hcov'], fun _ => hint', fun _ => hbd', fun _ u => by
        refine (hmer' u).trans ?_
        rw [neg_neg]
        rfl⟩
  obtain ⟨e, he, -⟩ := h1.exists_homeomorph h2
  obtain ⟨f, hf⟩ := exists_homeomorph_neg n a
  refine ⟨e.trans f, ?_⟩
  rw [show (e.trans f : X → LensSpace n a) ∘ j = f ∘ j' from funext fun y => congrArg f (he y),
    range_comp, hrj, hf]

/-- **Two solid tori make a lens space.** If the meridian of the second solid torus has class
`c` on the first, with `c 1 ≠ 0`, the space is `L(|c 1|, c 0)`, and the exponent of a loop of the
first solid torus is its winding number up to one sign. -/
theorem exists_homeomorph_lensSpace (hj : IsClosedEmbedding j) (hg : IsClosedEmbedding g)
    (hcov : range j ∪ range g = univ)
    (hint : range j ∩ range g = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    (γ : C(Circle, Circle × Circle))
    (hγ : ∀ u, g (solidTorusMeridian u) = j (torusToSolidTorus (γ u)))
    (hp : Torus.loopClass γ 1 ≠ 0) :
    IsCoprime ((Torus.loopClass γ 1).natAbs : ℤ) (Torus.loopClass γ 0) ∧
    ∃ (e : X ≃ₜ LensSpace (Torus.loopClass γ 1).natAbs (Torus.loopClass γ 0)) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ ∀ δ : C(Circle, closedBall (0 : ℂ) 1 × Circle),
        HasExponent (LensSpace.mk (Torus.loopClass γ 1).natAbs (Torus.loopClass γ 0))
          (Torus.loopClass γ 1).natAbs (Torus.loopClass γ 0)
          (fun t => e (j (δ (Circle.exp t)))) (ε * winding δ) := by
  obtain ⟨U, g', hg', hr, hint', hbd', hglue, hU⟩ := exists_linear_gluing hj hg hint hbd γ hγ
  have h0 : Torus.loopClass γ 0 = (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    simp [hU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : Torus.loopClass γ 1 = (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    simp [hU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h1] at hp
  have hmer : ∀ u : Circle, g' (solidTorusMeridian u) =
      j (torusToSolidTorus (u ^ (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
        u ^ (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0)) := fun u => by
    rw [← torusToSolidTorus_one, hglue]
    simp [Torus.monomialMap_apply]
  obtain ⟨V, hV⟩ : ∃ V, V * (U : Matrix (Fin 2) (Fin 2) ℤ) = 1 := ⟨_, U.inv_mul⟩
  have hco : IsCoprime ((U : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
      ((U : Matrix (Fin 2) (Fin 2) ℤ) 0 0) :=
    ⟨V 0 1, V 0 0, by
      have h := congrFun (congrFun hV 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
      linarith⟩
  rw [h0, h1]
  generalize (U : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a at hmer hco ⊢
  generalize (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c at hmer hco hp ⊢
  have hcov' : range j ∪ range g' = univ := by rw [hr, hcov]
  -- it is enough to find a homeomorphism that carries the first torus onto the piece
  suffices IsCoprime (c.natAbs : ℤ) a ∧ ∃ e : X ≃ₜ LensSpace c.natAbs a,
      range (e ∘ j) = LensSpace.mk c.natAbs a ''
        {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} by
    obtain ⟨hco', e, he⟩ := this
    exact ⟨hco', e, exists_sign_hasExponent (Int.natAbs_pos.2 hp) hco'
      (e.isClosedEmbedding.comp hj) he⟩
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg c
  · subst hn
    rw [Int.natAbs_natCast]
    exact ⟨hco, exists_homeomorph_lensSpace_of_meridian hj hg' hcov' hint' hbd'
      (by simpa using hp) hco fun u => by rw [hmer, zpow_natCast]⟩
  · subst hn
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hco' : IsCoprime (n : ℤ) (-a) := by simpa using hco.neg_neg
    refine ⟨by simpa using hco'.neg_right, ?_⟩
    obtain ⟨σ, hσ⟩ := FurtherProofs.LensRecognition.exists_conj_solidTorus
    have hbdσ : (g' ∘ σ) '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1} := by
      rw [← hbd', ← range_torusToSolidTorus, ← range_comp, ← range_comp]
      refine (congrArg range (funext fun p : Circle × Circle => ?_)).trans
        (((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)).surjective.range_comp
          (g' ∘ torusToSolidTorus))
      exact congrArg g' ((hσ p.1 p.2).trans (by simp [torusToSolidTorus, circleToDisc]))
    obtain ⟨e, he⟩ := exists_homeomorph_lensSpace_of_meridian hj (hg'.comp σ.isClosedEmbedding)
      (by rw [σ.surjective.range_comp, hcov']) (by rw [σ.surjective.range_comp, hint']) hbdσ
      (n := n) (a := -a) (by simpa using hp) hco' fun u => by
        have h : σ (solidTorusMeridian u) = solidTorusMeridian u⁻¹ :=
          (hσ u 1).trans (by simp [solidTorusMeridian, circleToDisc])
        rw [Function.comp_apply, h, hmer, inv_zpow', inv_zpow', neg_neg, zpow_natCast]
    obtain ⟨f, hf⟩ := exists_homeomorph_neg n a
    exact ⟨e.trans f, by
      rw [show (e.trans f : X → LensSpace n a) ∘ j = f ∘ (e ∘ j) from rfl, range_comp, he, hf]⟩

end FloerLinks.Greene

end
