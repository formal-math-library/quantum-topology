/-
Meetings, their classes and their signs under other free generators of the handlebodies.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.StabilisedMeetings
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic

/-!
# Other free generators of the handlebodies

Automorphisms of the free groups of the two handlebodies give diffeomorphisms of their tuples.
They carry the meetings of one pair of word families to those of the other, and the local signs
and the sign of first homology change by the same factor, as in
`Canon.CassonHeegaard.HasIntersectionNumber.changeGenerators`.

## Main results

* `FarTopology.InstantonClosed.Casson.hasLocalSign_comp_wordMap`
* `FarTopology.InstantonClosed.Casson.exists_rep_of_wordChange`
-/

noncomputable section

open Set Function Matrix Canon Canon.CassonHeegaard Canon.CassonHeegaard.Transverse SU2Rep

namespace FarTopology.InstantonClosed.Casson

variable {G : ℕ} {f h : SUTwoTuple (Fin G) → SUTwoTuple (Fin G × Fin 2)}

/-- The map of an automorphism before a map of a handlebody to the surface is one. -/
theorem isSurfaceMap_comp_wordMap (hf : IsSurfaceMap f)
    (α : FreeGroup (Fin G) ≃* FreeGroup (Fin G)) :
    IsSurfaceMap (f ∘ wordMap fun i => α (FreeGroup.of i)) where
  smooth := (IsSmoothFamily.comp hf.smooth (isSmoothFamily_wordMap fun i => α (FreeGroup.of i)) :)
  map_conjugate k u := by simp only [Function.comp_apply, wordMap_conjugate, hf.map_conjugate]
  mem u hu := hf.mem _ ((isIrreducibleTuple_wordMap_iff α u).2 hu)

/-- A local sign read in other free generators of the two handlebodies is multiplied by the sign
of the determinants of their exponent sums. -/
theorem hasLocalSign_comp_wordMap (hf : IsSurfaceMap f) (hh : IsSurfaceMap h)
    (α β : FreeGroup (Fin G) ≃* FreeGroup (Fin G)) {u v : SUTwoTuple (Fin G)}
    (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v) {s : ℤ}
    (H : HasLocalSign f h (wordMap (fun i => α (FreeGroup.of i)) u)
      (wordMap (fun i => β (FreeGroup.of i)) v) s) :
    HasLocalSign (f ∘ wordMap fun i => α (FreeGroup.of i))
      (h ∘ wordMap fun i => β (FreeGroup.of i)) u v
      (((exponentMatrix fun i => α (FreeGroup.of i)).det *
        (exponentMatrix fun i => β (FreeGroup.of i)).det).sign * s) := by
  set a := fun i => α (FreeGroup.of i)
  set b := fun i => β (FreeGroup.of i)
  obtain ⟨he, -, hfs⟩ := H
  have hg : 2 ≤ G := by
    by_contra hg
    obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff _).1 hu
    exact hij (by rw [Fin.ext (show (i : ℕ) = j by omega)])
  refine ⟨he, ⟨((isSurfaceMap_comp_wordMap hf α).isSignDefinedAt hu).isTangentAt,
    ((isSurfaceMap_comp_wordMap hh β).isSignDefinedAt hv).isTangentAt⟩, ?_⟩
  have Df : differentialMatrix (f ∘ wordMap a) u =
      differentialMatrix f (wordMap a u) * differentialMatrix (wordMap a) u :=
    hf.smooth.differentialMatrix_comp (isSmoothFamily_wordMap a) 0 0 u
  have Dh : differentialMatrix (h ∘ wordMap b) v =
      differentialMatrix h (wordMap b v) * differentialMatrix (wordMap b) v :=
    hh.smooth.differentialMatrix_comp (isSmoothFamily_wordMap b) 0 0 v
  have hpa := det_differentialMatrix_mul_pos α u
  have hpb := det_differentialMatrix_mul_pos β v
  rw [Df, Dh, Function.comp_apply]
  refine hfs.changeFramings hg (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hpa.ne'))
    (isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hpb.ne')) (differentialMatrix_mul_orbitMatrix a u)
    (differentialMatrix_mul_orbitMatrix b v) (sign_cases ?_)
  have := mul_pos hpa hpb
  rw [mul_mul_mul_comm] at this
  simpa [a, b] using this

variable {N : ℕ} {wU wV : Fin G × Fin 2 → FreeGroup (Fin G)}

/-- Classes which are the meetings of a word of layers in changed free generators, with the
parity read by the signs, are those meetings in the old generators. -/
theorem exists_rep_of_wordChange (T : Fin N → TwistCurve G) (u : Fin N → ℝ)
    (hp : IsSplittingPair wU wV) (α β : FreeGroup (Fin G) ≃* FreeGroup (Fin G))
    {ι : Type*} (deg : ι → ZMod 8 → Prop)
    (rep : ι → SUTwoTuple (Fin G) × SUTwoTuple (Fin G))
    (hmeet : ∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
      layerWord T u (restriction (fun j => α (wU j)) (rep a).1) =
        restriction (fun j => β (wV j)) (rep a).2)
    (honly : ∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
      layerWord T u (restriction (fun j => α (wU j)) x) = restriction (fun j => β (wV j)) y →
        ∃! a, ∃ k, conjugate k x = (rep a).1 ∧ conjugate k y = (rep a).2)
    (hsign : ∀ a i, deg a i → ∀ x y k, conjugate k x = (rep a).1 →
      conjugate k y = (rep a).2 → ∀ t,
      HasLocalSign (layerWord T u ∘ restriction fun j => α (wU j))
          (restriction fun j => β (wV j)) x y t →
        (-1) ^ (i.val + 1) = (-1) ^ G *
          (homologyMatrix (fun j => α (wU j)) fun j => β (wV j)).det.sign * t) :
    ∃ rep' : ι → SUTwoTuple (Fin G) × SUTwoTuple (Fin G),
      (∀ a, IsIrreducibleTuple (rep' a).1 ∧ IsIrreducibleTuple (rep' a).2 ∧
        layerWord T u (restriction wU (rep' a).1) = restriction wV (rep' a).2) ∧
      (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
        layerWord T u (restriction wU x) = restriction wV y →
          ∃! a, ∃ k, conjugate k x = (rep' a).1 ∧ conjugate k y = (rep' a).2) ∧
      ∀ a i, deg a i → ∀ x y k, conjugate k x = (rep' a).1 →
        conjugate k y = (rep' a).2 → ∀ t,
        HasLocalSign (layerWord T u ∘ restriction wU) (restriction wV) x y t →
          (-1) ^ (i.val + 1) = (-1) ^ G * (homologyMatrix wU wV).det.sign * t := by
  let a := fun i => α (FreeGroup.of i)
  let b := fun i => β (FreeGroup.of i)
  let a' := fun i => α.symm (FreeGroup.of i)
  let b' := fun i => β.symm (FreeGroup.of i)
  have hlift : ∀ γ : FreeGroup (Fin G) ≃* FreeGroup (Fin G),
      FreeGroup.lift (fun i => γ (FreeGroup.of i)) = γ.toMonoidHom :=
    fun γ => FreeGroup.ext_hom _ _ fun i => by simp
  have hwU : (fun j => α (wU j)) = fun j => FreeGroup.lift a (wU j) := by simp [a, hlift]
  have hwV : (fun j => β (wV j)) = fun j => FreeGroup.lift b (wV j) := by simp [b, hlift]
  have ra : restriction (fun j => α (wU j)) = restriction wU ∘ wordMap a := by
    rw [restriction_eq_wordMap, hwU, wordMap_lift]; rfl
  have rb : restriction (fun j => β (wV j)) = restriction wV ∘ wordMap b := by
    rw [restriction_eq_wordMap, hwV, wordMap_lift]; rfl
  have haa : ∀ x, wordMap a' (wordMap a x) = x := congrFun (wordMap_symm_comp α)
  have haa' : ∀ x, wordMap a (wordMap a' x) = x := congrFun (wordMap_symm_comp α.symm)
  have hbb : ∀ x, wordMap b' (wordMap b x) = x := congrFun (wordMap_symm_comp β)
  have hbb' : ∀ x, wordMap b (wordMap b' x) = x := congrFun (wordMap_symm_comp β.symm)
  have hback : ∀ {x k p}, conjugate k x = wordMap a p → conjugate k (wordMap a' x) = p :=
    fun h => (conjugate_wordMap_eq a' h).trans (haa _)
  have hback' : ∀ {y k p}, conjugate k y = wordMap b p → conjugate k (wordMap b' y) = p :=
    fun h => (conjugate_wordMap_eq b' h).trans (hbb _)
  refine ⟨fun c => (wordMap a (rep c).1, wordMap b (rep c).2), fun c => ?_,
    fun x y hx hy he => ?_, fun c i hc x y k hkx hky t ht => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hmeet c
    rw [ra, rb] at h₃
    exact ⟨(isIrreducibleTuple_wordMap_iff α _).2 h₁, (isIrreducibleTuple_wordMap_iff β _).2 h₂,
      h₃⟩
  · obtain ⟨c, ⟨k, hkx, hky⟩, huniq⟩ := honly (wordMap a' x) (wordMap b' y)
      ((isIrreducibleTuple_wordMap_iff α.symm x).2 hx)
      ((isIrreducibleTuple_wordMap_iff β.symm y).2 hy) (by simp [ra, rb, haa', hbb', he])
    refine ⟨c, ⟨k, ?_, ?_⟩, fun d ⟨l, hlx, hly⟩ => huniq d ⟨l, hback hlx, hback' hly⟩⟩
    · simpa [haa'] using conjugate_wordMap_eq a hkx
    · simpa [hbb'] using conjugate_wordMap_eq b hky
  · obtain ⟨h₁, h₂, -⟩ := hmeet c
    have hinv : ∀ {z w : SUTwoTuple (Fin G)}, conjugate k z = w → IsIrreducibleTuple w →
        IsIrreducibleTuple z := fun {z w} h hw => by
      have hz : conjugate k⁻¹ w = z := by rw [← h]; funext i; simp [conjugate, mul_assoc]
      exact hz ▸ hw.conj k⁻¹
    have hx : IsIrreducibleTuple (wordMap a' x) := hinv (hback hkx) h₁
    have hy : IsIrreducibleTuple (wordMap b' y) := hinv (hback' hky) h₂
    have hsig := hasLocalSign_comp_wordMap
      (isSurfaceMap_layerWord T u (isSurfaceMap_restriction hp.closure_range_left hp.relator_left))
      (isSurfaceMap_restriction hp.closure_range_right hp.relator_right) α β hx hy
      (s := t) (by rw [haa', hbb']; exact ht)
    rw [comp_assoc, ← ra, ← rb] at hsig
    have hne : (exponentMatrix a).det * (exponentMatrix b).det ≠ 0 :=
      mul_ne_zero (isUnit_det_exponentMatrix α).ne_zero (isUnit_det_exponentMatrix β).ne_zero
    rw [hsign c i hc _ _ k (hback hkx) (hback' hky) _ hsig, hwU, hwV,
      det_homologyMatrix_changeGenerators, Int.sign_mul]
    have h1 : ((exponentMatrix a).det * (exponentMatrix b).det).sign *
        ((exponentMatrix a).det * (exponentMatrix b).det).sign = 1 := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; rfl
      · rw [Int.sign_eq_one_of_pos h]; rfl
    linear_combination ((-1) ^ G * (homologyMatrix wU wV).det.sign * t) * h1

end FarTopology.InstantonClosed.Casson
