/-
The relators of the halves of the Kirby colour go to relators of cabled homology.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Cabled
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.BirthTargets
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CableStrands
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Index
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.RaiseFactor

/-!
# Cups into relators of cabled homology

In cabled homology the class of a cable does not depend on the target of its parallels.  So an
undotted cup becomes a bare annulus, whose class is zero, and a dotted one a dotted annulus, which
keeps the class: the relators of the halves of the Kirby colour go to relators of cabled homology.

## Main results

* `FoamCat.KirbyColour.cabledMk_targetMap_eq`: the class is the same through every target.
* `FoamCat.KirbyColour.pickedIncl_mem_span_cabledRelators`: relators go to relators.
-/

noncomputable section

open CategoryTheory Lasagna
open scoped DirectSum Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- A multiplicity with the halves of the parallels after a birth is that of the halves before it,
with a further pair. -/
theorem exists_raise_eq_of_halves_addPair {α : Fin n → ℤ} {K : Multiplicity α}
    (hK : K.1 = halves (addPair m i)) :
    ∃ K₀ : Multiplicity α, K₀.1 = halves m ∧ K₀.raise i = K := by
  rw [halves_addPair] at hK
  refine ⟨⟨halves m, fun l => ?_⟩, rfl, Subtype.ext hK.symm⟩
  have h := K.2 l
  simp only [hK, Lasagna.addPair, Pi.add_apply, Nat.cast_add] at h
  linarith

/-- Each of the two places of a birth is that of one parallel of the pair. -/
theorem exists_signedParallel_eq (hj : j ≤ m i) {a : Parallel (addPair m i)} (ha : a.1 = i)
    (hn : (a.2 : ℕ) = j ∨ (a.2 : ℕ) = j + 1) : ∃ b, signedParallel hj b = a := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then posNumber j else negNumber j) = (a.2 : ℕ) := by
    rcases posNumber_cases j with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hn with hn | hn
    exacts [⟨true, by simp [e, hn]⟩, ⟨false, by simp [e', hn]⟩, ⟨false, by simp [e', hn]⟩,
      ⟨true, by simp [e, hn]⟩]
  exact ⟨b, parallel_ext ha.symm hb⟩

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2} {α : Fin n → ℤ}
  (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)

omit [CharZero k] in
/-- **In cabled homology every target gives one class.** -/
theorem cabledMk_targetMap_eq {K : Multiplicity α} {f g : Parallel m ≃ Strand K.1}
    (hf : IsTarget f) (hg : IsTarget g) (v : ⨁ d, A.space (framedCable T m) d) :
    cabledMk (lev K (targetMap T hfac hg v)) =
      cabledMk (A := A) (T := T.toSphere) (α := α) (lev K (targetMap T hfac hf v)) := by
  obtain ⟨τ, hτ⟩ := Strand.exists_cablePerm (f.symm.trans g) fun a => by
    have h₀ := hf (f.symm a)
    rw [f.apply_symm_apply] at h₀
    exact ⟨(hg _).1.trans h₀.1.symm, (hg _).2.trans h₀.2.symm⟩
  have e := LinearMap.congr_fun (targetMap_trans (A := A) (T := T) hfac hf hg τ fun a => by
    simp [hτ]) v
  simp only [LinearEquiv.coe_coe, LinearMap.comp_apply] at e
  rw [e, cabledMk_permMap]

variable (hF : A.IgnoresSweptFields T.toSphere) (hU : HasUniqueGeneratorShells A T)

include hF hU in
omit [CharZero k] in
/-- **A birth has the class zero.** -/
theorem cabledMk_targetMap_birthMap {K : Multiplicity α} (hK : K.1 = halves (addPair m i))
    (hj : j ≤ m i) {g : Parallel (addPair m i) ≃ Strand K.1} (hg : IsTarget g)
    (v : ⨁ d, A.space (framedCable T m) d) :
    cabledMk (A := A) (T := T.toSphere) (α := α)
      (lev K (targetMap T hfac hg (birthMap A T hj rfl v))) = 0 := by
  obtain ⟨K₀, hK₀, rfl⟩ := exists_raise_eq_of_halves_addPair hK
  have hf := isTarget_levelTarget hK₀
  have hx := isExtendedTarget_extendTarget hj (levelTarget hK₀)
  rw [cabledMk_targetMap_eq hfac (hx.isTarget hf) hg, targetMap_birthMap hfac hF hU hj hf hx,
    cabledMk_bareMap]

variable {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
  (hD : DotsAtTargets A T hfac x)

include hF hU hx hD in
omit [CharZero k] in
/-- **A dotted birth keeps the class.** -/
theorem cabledMk_targetMap_parallelDot_birthMap {K K' : Multiplicity α} (hK : K.1 = halves m)
    (hK' : K'.1 = halves (addPair m i)) (hj : j ≤ m i) (a : Parallel (addPair m i)) (ha : a.1 = i)
    (hn : (a.2 : ℕ) = j ∨ (a.2 : ℕ) = j + 1)
    {g : Parallel (addPair m i) ≃ Strand K'.1} (hg : IsTarget g)
    (v : ⨁ d, A.space (framedCable T m) d) :
    cabledMk (A := A) (T := T.toSphere) (α := α)
        (lev K' (targetMap T hfac hg (parallelDot T A a x (birthMap A T hj rfl v)))) =
      cabledMk (lev K (targetMap T hfac (isTarget_levelTarget hK) v)) := by
  obtain rfl : K' = K.raise i := Subtype.ext (by
    rw [hK', halves_addPair, ← hK])
  obtain ⟨b, rfl⟩ := exists_signedParallel_eq hj ha hn
  have hf := isTarget_levelTarget hK
  have he := isExtendedTarget_extendTarget hj (levelTarget hK)
  have hb : extendTarget hj (levelTarget hK) (signedParallel hj b) = Strand.born K.1 i b := by
    rw [show signedParallel hj b = pairEquiv hj (.inr b) from rfl]
    simp [extendTarget]
    rfl
  rw [cabledMk_targetMap_eq hfac (he.isTarget hf) hg, hD, hb,
    targetMap_birthMap hfac hF hU hj hf he, ← LinearMap.comp_apply (A.strandDot _ _ _),
    ← Theory.bornMap_eq i b Even.zero x, cabledMk_bornMap hx]

variable {Φ : MultilinearFunctor k n} {p : ℤ × ℤ} {d : (Fin n → ZMod 2) → ℤ × ℤ} {q : ℤ × ℤ}

include hfac hF hU hx hD in
omit [CharZero k] in
/-- **The relators of the halves go to relators of cabled homology.** -/
theorem pickedIncl_mem_span_cabledRelators (hα : ∀ l, α l = 0 ∨ α l = 1)
    (η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k]
      A.space (framedCable T m) (KirbyColour.cableDegree t m p d))
    (hbirth : ∀ t m i j, ∀ hj : j ≤ m i, ∀ p y,
      birthMap A T hj rfl (DirectSum.of (fun q => A.space (framedCable T m) q) _ (η t m p y)) =
        DirectSum.of (fun q => A.space (framedCable T (addPair m i)) q) _
          (η t (addPair m i) p ((Φ.toFunctor.map (cupAt t m i j hj) p).hom y)))
    (hdot : ∀ t m, ∀ a : Parallel m, ∀ p y,
      parallelDot T A a x (DirectSum.of (fun q => A.space (framedCable T m) q) _ (η t m p y)) =
        DirectSum.of (fun q => A.space (framedCable T m) q) _
          (η (t - Pi.single a.1 2) m p ((Φ.toFunctor.map (dotAt t m a) p).hom y)))
    (e : ∀ r, ↥(cableValue Φ p (classWindings α) r) ≃ₗ[k] cableSummand A T.toSphere α q r)
    (he : ∀ r (t : Fin n → ℤ) (M : Fin n → ℕ)
      (ht : t = fun l => -((classWindings α l + 2 * r l : ℕ) : ℤ))
      (hM : M = fun l => classWindings α l + 2 * r l)
      (hc : (cableIndex α q r).1.1 = halves M) y,
      lev (cableIndex α q r).1 (targetMap T hfac (isTarget_levelTarget hc)
          (DirectSum.of (fun s => A.space (framedCable T M) s)
            (KirbyColour.cableDegree t M p d) (η t M p y))) =
        DirectSum.lof k _ (cableSpace A T.toSphere α) (cableIndex α q r)
          (e r ((Φ.toFunctor.map (eqToHom (show powers k t M =
            cablePowers k (classWindings α) r by rw [ht, hM])) p).hom y)))
    {y : CableValueSum Φ p (classWindings α)}
    (hy : y ∈ cableRelators Φ p (classWindings α)) :
    DirectSum.pickedIncl (V := cableSpace A T.toSphere α) e y ∈
      Submodule.span k (cabledRelators A T.toSphere α) := by
  rw [← Submodule.Quotient.mk_eq_zero]
  change cabledMk (A := A) (T := T.toSphere) (α := α) _ = 0
  rcases hy with ⟨r, m₀, l, j, hj, h, y, rfl⟩ | ⟨r, r', l, h, y, rfl⟩
  · have hc : (cableIndex α q r).1.1 = halves (addPair m₀ l) := by rw [h, halves_cableIndex hα]
    rw [cableClass, DirectSum.pickedIncl_lof, cupInto, Φ.toFunctor.map_comp]
    change cabledMk (DirectSum.lof k _ (cableSpace A T.toSphere α) (cableIndex α q r) (e r
      ((Φ.toFunctor.map (eqToHom _) p).hom ((Φ.toFunctor.map (cupAt _ m₀ l j hj) p).hom y)))) = 0
    rw [← he r _ _ rfl h hc, ← hbirth _ m₀ l j hj p y]
    exact cabledMk_targetMap_birthMap hfac hF hU hc hj _ _
  · subst h
    set M : Fin n → ℕ := fun i => classWindings α i + 2 * r i with hMdef
    set t : Fin n → ℤ := fun i => -((classWindings α i + 2 * r i : ℕ) : ℤ) with htdef
    have hM : addPair M l =
        fun i => classWindings α i + 2 * Function.update r l (r l + 1) i := by
      funext i
      rcases eq_or_ne i l with rfl | hi
      · simp [addPair, M, mul_add]
        omega
      · simp [addPair, M, hi]
    have hc : (cableIndex α q r).1.1 = halves M := halves_cableIndex hα q r
    have hc' : (cableIndex α q (Function.update r l (r l + 1))).1.1 = halves (addPair M l) := by
      rw [hM, halves_cableIndex hα]
    have ht : t - Pi.single l 2 =
        fun i => -((classWindings α i + 2 * Function.update r l (r l + 1) i : ℕ) : ℤ) := by
      funext i
      rcases eq_or_ne i l with rfl | hi
      · simp [t]
        ring
      · simp [t, hi]
    have h₀ := he r t M rfl rfl hc y
    rw [eqToHom_refl, Φ.toFunctor.map_id] at h₀
    rw [map_sub, map_sub, sub_eq_zero, cableClass, cableClass, DirectSum.pickedIncl_lof,
      DirectSum.pickedIncl_lof, raiseAt_eq_cupAt_dotAt, Φ.toFunctor.map_comp,
      Φ.toFunctor.map_comp]
    change cabledMk (DirectSum.lof k _ (cableSpace A T.toSphere α) _
      (e _ ((Φ.toFunctor.map (eqToHom _) p).hom ((Φ.toFunctor.map (dotAt _ _ _) p).hom
        ((Φ.toFunctor.map (cupAt t M l _ le_rfl) p).hom y))))) = cabledMk _
    rw [← he _ (t - Pi.single l 2) (addPair M l) ht hM hc']
    rw [← hdot t (addPair M l) ⟨l, _⟩ p, ← hbirth t M l _ le_rfl p y,
      cabledMk_targetMap_parallelDot_birthMap hfac hF hU hx hD hc hc' le_rfl _ rfl (Or.inr rfl)]
    exact congrArg cabledMk h₀

end FoamCat.KirbyColour

end
