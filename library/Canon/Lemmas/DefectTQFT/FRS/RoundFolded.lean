/-
Forgetting the sphere below closes the caps over two round spheres.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Extended
import Canon.Lemmas.DefectTQFT.FRS.RoundHandle

/-!
# The round pairs close

The two pairs of caps in the four spheres over two are closed by forgetting the sphere below:
the result is two spheres with one marked point at each pole.

## Main results

* `DefectTQFT.RoundSheets.isFolded_roundGlue`: the map closes the pairs.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory BordismB DGGPR Set DefectTQFT.RoundSphere DefectTQFT.FRS

noncomputable section

universe v u

namespace DefectTQFT.RoundSheets

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {l r : Bool × Bool → C}

theorem contMDiff_roundGlue : ContMDiff (𝓡 2) (𝓡 2) ∞ roundGlue :=
  contMDiff_id.sumElim contMDiff_id

theorem mfderiv_roundGlue (a : Bool) (t : S2 ⊕ S2) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) (𝓡 2) roundGlue (compSpheres a t) v : EuclideanSpace ℝ (Fin 2)) = v := by
  cases a
  · refine (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
      roundGlue t) v).symm.trans ?_
    rw [show roundGlue ∘ Sum.inr = (id : S2 ⊕ S2 → S2 ⊕ S2) from rfl, mfderiv_id]
    rfl
  · refine (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
      roundGlue t) v).symm.trans ?_
    rw [show roundGlue ∘ Sum.inl = (id : S2 ⊕ S2 → S2 ⊕ S2) from rfl, mfderiv_id]
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem preserves_roundGlue (l r : Bool × Bool → C) (l' r' : Bool → C) :
    (pairsSurface l r).surface.orientation.Preserves (doubleSurface l' r').surface.orientation
      roundGlue := by
  refine (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    exact Manifold.Orientation.Preserves.id _

theorem exists_layer (t : S2 ⊕ S2) :
    ∃ n p, p ∈ roundSphere ∧ layer n (ofSpace p) = t := by
  rcases t with x | x
  · exact ⟨0, _, spacePoint_mem_roundSphere x, congrArg Sum.inl (ofSpace_spacePoint x)⟩
  · exact ⟨1, _, spacePoint_mem_roundSphere x, congrArg Sum.inr (ofSpace_spacePoint x)⟩

theorem layer_injective {n n' : Fin 2} {p q : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere)
    (hq : q ∈ roundSphere) (h : layer n (ofSpace p) = layer n' (ofSpace q)) : n = n' ∧ p = q := by
  fin_cases n <;> fin_cases n' <;> simp [layer] at h ⊢ <;> exact ofSpace_injOn hp hq h

theorem pole_mem_roundSphere (b : Bool) : pole b ∈ roundSphere := by
  cases b <;> norm_num [pole, roundSphere]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem poleMark_congr {c c' : Bool → C} {b : Bool} (h : c b = c' b) :
    poleMark false c b = poleMark false c' b := by
  simp only [poleMark, h]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A marked point of the four spheres is one of a sphere over the sphere `a`, at a pole `b`. -/
theorem exists_compMark {m : MarkedPoint C (pairsSurface l r).surface}
    (hm : m ∈ (pairsSurface l r).marks) :
    ∃ a n b m₀, (a = !b → m₀ ∈ (doubleSurface (fun b => l (!b, b)) fun b => r (!b, b)).marks) ∧
      m₀.pt = layer n (polePt b) ∧ compMark a m₀ = m := by
  rcases hm with ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩ |
    ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨true, 0, b, _, fun h => Or.inl ⟨_, ⟨b, rfl⟩, congrArg MarkedPoint.inl
      (poleMark_congr (congrArg (fun a => l (a, b)) h.symm))⟩, rfl, rfl⟩
  · exact ⟨true, 1, b, _, fun h => Or.inr ⟨_, ⟨b, rfl⟩, congrArg MarkedPoint.inr
      (poleMark_congr (congrArg (fun a => r (a, b)) h.symm))⟩, rfl, rfl⟩
  · exact ⟨false, 0, b, _, fun h => Or.inl ⟨_, ⟨b, rfl⟩, congrArg MarkedPoint.inl
      (poleMark_congr (congrArg (fun a => l (a, b)) h.symm))⟩, rfl, rfl⟩
  · exact ⟨false, 1, b, _, fun h => Or.inr ⟨_, ⟨b, rfl⟩, congrArg MarkedPoint.inr
      (poleMark_congr (congrArg (fun a => r (a, b)) h.symm))⟩, rfl, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Every marked point of the two spheres is one of the four, on the side without caps. -/
theorem exists_preimage {m' : MarkedPoint C (doubleSurface (fun b => l (!b, b))
      fun b => r (!b, b)).surface}
    (hm : m' ∈ (doubleSurface (fun b => l (!b, b)) fun b => r (!b, b)).marks) :
    ∃ n b, m'.pt = layer n (polePt b) ∧ compMark (!b) m' ∈ (pairsSurface l r).marks := by
  rcases hm with ⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩
  · refine ⟨0, b, rfl, ?_⟩
    cases b
    · exact Or.inl ⟨_, Or.inl ⟨_, ⟨false, poleMark_congr rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inl ⟨_, ⟨true, poleMark_congr rfl⟩, rfl⟩, rfl⟩
  · refine ⟨1, b, rfl, ?_⟩
    cases b
    · exact Or.inl ⟨_, Or.inr ⟨_, ⟨false, poleMark_congr rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr ⟨_, ⟨true, poleMark_congr rfl⟩, rfl⟩, rfl⟩

variable (coupon : ∀ n, (handleColour l r n false)ᘁ ⟶ handleColour l r n true)

theorem mem_closedCaps_iff {a : Bool} {n : Fin 2} {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) :
    compSpheres a (layer n (ofSpace p)) ∈ (roundPairs coupon).closedCaps ↔
      0 ≤ side a * p.2.2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, h⟩ := mem_iUnion.1 h
    obtain ⟨b, q, hq, he⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl, rfl⟩ := roundCapMap_injective (n' := n) (b' := a) hq.1 hp he
    exact hq.2
  · exact (roundPairs coupon).cap_mem_closedCaps n (b := a) ⟨hp, h⟩

theorem mem_openCaps_imp {a : Bool} {n : Fin 2} {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere)
    (h : compSpheres a (layer n (ofSpace p)) ∈ (roundPairs coupon).openCaps) :
    0 < side a * p.2.2 := by
  obtain ⟨i, h⟩ := mem_iUnion.1 h
  obtain ⟨b, q, ⟨hq, hz⟩, he⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl, rfl⟩ := roundCapMap_injective (n' := n) (b' := a) hq.1 hp he
  refine lt_of_le_of_ne hq.2 fun e => hz ?_
  cases b <;> simp [side] at e <;> linarith

theorem pole_notMem_closedCaps {a : Bool} (n : Fin 2) {b : Bool} (h : b ≠ a) :
    compSpheres a (layer n (polePt b)) ∉ (roundPairs coupon).closedCaps := by
  rw [show polePt b = ofSpace (pole b) from polePt_eq_ofSpace b,
    mem_closedCaps_iff coupon (pole_mem_roundSphere b)]
  cases a <;> cases b <;> first | exact absurd rfl h | norm_num [side, pole]

/-- **Forgetting the sphere below closes the two pairs**: what is left are two spheres with the
points at the poles off the caps. -/
theorem isFolded_roundGlue :
    IsFolded (T := doubleSurface (fun b => l (!b, b)) fun b => r (!b, b)) (roundPairs coupon)
      roundGlue where
  smooth s _ := ⟨contMDiff_roundGlue s, preserves_roundGlue l r _ _ s⟩
  injOn := by
    intro s hs s' hs' h
    obtain ⟨a, t, rfl⟩ := exists_compSpheres s
    obtain ⟨a', t', rfl⟩ := exists_compSpheres s'
    obtain rfl : t = t' :=
      (roundGlue_compSpheres a t).symm.trans (h.trans (roundGlue_compSpheres a' t'))
    obtain ⟨n, p, hp, rfl⟩ := exists_layer t
    replace hs := not_le.1 (mt (mem_closedCaps_iff coupon hp).2 hs)
    replace hs' := not_le.1 (mt (mem_closedCaps_iff coupon hp).2 hs')
    cases a <;> cases a' <;> first | rfl | (simp only [side] at hs hs'; norm_num at hs hs'; linarith)
  exists_rim := by
    refine ⟨fun n p => layer n (ofSpace p), 1, one_pos, fun n => ⟨{p | 0 < sqLength p},
      isOpen_sqLength_pos, fun p hp => lt_of_lt_of_eq one_pos hp.1.symm,
      fun p hp => ContMDiffAt.contMDiffWithinAt ?_⟩, fun n p hp v w _ _ h => ?_,
      fun n n' p hp q hq h => layer_injective hp.1 hq.1 h, fun n p hp s hs h => ?_,
      fun n b p _ _ _ => roundGlue_compSpheres b _⟩
    · have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (layer n) := by
        fin_cases n
        · exact ContMDiff.inl
        · exact ContMDiff.inr
      exact (h1 _).comp p (contMDiffAt_ofSpace hp)
    · obtain ⟨hn, β, hβ, ho⟩ :=
        positive_basis_ofSpace (lt_of_lt_of_eq one_pos hp.1.symm) h
      have hd : ∀ u, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (fun p => layer n (ofSpace p)) p u :
          EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p u := by
        intro u
        fin_cases n
        · exact DFunLike.congr_fun (Manifold.mfderiv_inl_comp (M' := S2) ofSpace p) u
        · exact DFunLike.congr_fun (Manifold.mfderiv_inr_comp (M := S2) ofSpace p) u
      refine ⟨hn, β, fun i => (hβ i).trans ?_, ho.trans ?_⟩
      · exact congrArg (fun f => f (Fin.cast hn i)) (congrArg₂ (fun x y => ![x, y])
          (hd v).symm (hd w).symm)
      · fin_cases n <;> rfl
    · obtain ⟨a, t, rfl⟩ := exists_compSpheres s
      obtain rfl : t = layer n (ofSpace p) := (roundGlue_compSpheres a t).symm.trans h
      refine hs ((mem_closedCaps_iff coupon hp.1).2 ?_)
      rw [hp.2, mul_zero]
  surj t := by
    obtain ⟨n, p, hp, rfl⟩ := exists_layer t
    refine ⟨compSpheres (decide (p.2.2 ≤ 0)) (layer n (ofSpace p)), fun h => ?_,
      roundGlue_compSpheres _ _⟩
    have := mem_openCaps_imp coupon hp h
    by_cases hz : p.2.2 ≤ 0 <;> simp [side, hz] at this <;> linarith
  marks m hm hne := by
    obtain ⟨a, n, b, m₀, hm₀, hpt, rfl⟩ := exists_compMark hm
    obtain ⟨hp, hpo, hc, hv⟩ := compMark_spec a m₀
    obtain rfl | hab := eq_or_ne b a
    · exact absurd ⟨(n, b), (congrArg (fun z => compSpheres b (layer n z))
        (polePt_eq_ofSpace b).symm).trans (hp.trans (congrArg (compSpheres b) hpt)).symm⟩ hne
    refine ⟨?_, m₀, hm₀ (by cases a <;> cases b <;> first | rfl | exact absurd rfl hab),
      ((congrArg roundGlue hp).trans (roundGlue_compSpheres a m₀.pt)).symm, hpo.symm, hc.symm, ?_⟩
    · rw [hp.trans (congrArg (compSpheres a) hpt)]
      exact pole_notMem_closedCaps coupon n hab
    · cases a
      · exact mfderiv_roundGlue false m₀.pt m₀.vec
      · exact mfderiv_roundGlue true m₀.pt m₀.vec
  marks_surj m' hm' := by
    obtain ⟨n, b, hpt, hmem⟩ := exists_preimage hm'
    obtain ⟨hp, -, -, -⟩ := compMark_spec (!b) m'
    refine ⟨compMark (!b) m', hmem, ?_, (congrArg roundGlue hp).trans
      (roundGlue_compSpheres _ _)⟩
    rintro ⟨⟨i, c⟩, hc⟩
    refine pole_notMem_closedCaps coupon n (show b ≠ !b by cases b <;> decide) ?_
    rw [← hpt, ← hp, ← hc]
    exact (roundPairs coupon).cap_mem_closedCaps i ⟨pole_mem_roundSphere c, by
      cases c <;> norm_num [pole]⟩

end DefectTQFT.RoundSheets

end
