/-
The deformed meetings and their signs in a stabilised pair of handlebodies.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerTransverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.StabiliseCurve
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Stabilisation

/-!
# Deformed meetings after a stabilisation

A word of old layers acts in the next genus on the old generators alone.  So the irreducible
meetings it leaves there are the old ones with the new generators at `1`; each sign changes by
`(-1) ^ (g + 1)` and the sign of the homology matrix by `(-1) ^ g`, so two stabilisations keep the
count.

## Main results

* `FarTopology.InstantonClosed.Casson.isSurfaceMap_layerWord`: a word after a handlebody's map.
* `FarTopology.InstantonClosed.Casson.exists_stabilised_meetings`: one stabilisation.
* `FarTopology.InstantonClosed.Casson.exists_stabilised_meetings_twice`: two of them.
-/

noncomputable section

open Function Matrix SU2Rep Canon.CassonHeegaard Canon.CassonHeegaard.Transverse
open scoped ContDiff

namespace FarTopology.InstantonClosed.Casson

variable {g N : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)} (T : Fin N → TwistCurve g)
  (u : Fin N → ℝ)

/-- A word of layers keeps tuples irreducible. -/
theorem isIrreducibleTuple_layerWord {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : IsIrreducibleTuple x) : IsIrreducibleTuple (layerWord T u x) := by
  by_contra hn
  obtain ⟨k, hk, hkx⟩ := exists_fixing_of_not_isIrreducibleTuple hn
  obtain ⟨i, j, hij⟩ := (Canon.CassonHeegaard.isIrreducibleTuple_iff _).1 hx
  exact hij (commute_of_conjugate_eq hk
    (injective_layerWord T u ((layerWord_conj T u k x).trans hkx)) i j)

/-- A word of layers after the map of a handlebody is a map to the surface. -/
theorem isSurfaceMap_layerWord {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : IsSurfaceMap (restriction w)) : IsSurfaceMap (layerWord T u ∘ restriction w) := by
  obtain ⟨G, hG, hGx⟩ := exists_layerWord_extension T
  obtain ⟨H, hH, hHu⟩ := isSmoothFamily_iff.1 hw.smooth
  refine ⟨isSmoothFamily_iff.2 ⟨fun t e => G (u, H t e),
      hG.comp (contDiff_const.prodMk hH), fun t x => ?_⟩,
    fun k x => ?_, fun x hx => ⟨?_, isIrreducibleTuple_layerWord T u (hw.mem x hx).2⟩⟩
  · simp only [hHu, hGx, Function.comp_apply]
  · simp only [Function.comp_apply, hw.map_conjugate]
    exact layerWord_conj T u k _
  · rw [Function.comp_apply, ← relator_eq_relatorValue, relator_layerWord,
      relator_eq_relatorValue]
    exact (hw.mem x hx).1

/-- Words of old layers act on stabilised maps through the old ones. -/
theorem layerWord_stabilise_comp (f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (l : Fin 2) :
    layerWord (fun i => (T i).stabilise) u ∘ stabiliseMap f l =
      stabiliseMap (layerWord T u ∘ f) l := by
  funext v
  refine (addHandle_comp_oldSlot _).symm.trans ?_
  obtain ⟨hold, hnew⟩ := layerWord_stabilise T u (stabiliseMap f l v)
  show addHandle _ _ = addHandle _ _
  congr 1
  · funext j
    refine (hold j).trans ?_
    simp [stabiliseMap]
  · funext i
    refine (hnew i).trans ?_
    simp [stabiliseMap]

variable {R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}
  {s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ}

/-- **The meetings in the next genus**: representatives with signs for a word of old layers give
those for the word in the stabilised pair, with the weighted sum negated. -/
theorem exists_stabilised_meetings (hp : IsSplittingPair wU wV)
    (hR : ∀ p ∈ R, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
      HasLocalSign (layerWord T u ∘ restriction wU) (restriction wV) p.1 p.2 (s p))
    (hall : ∀ a b, IsIrreducibleTuple a → IsIrreducibleTuple b →
      layerWord T u (restriction wU a) = restriction wV b →
        ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = a ∧ conjugate k p.2 = b) :
    ∃ (R' : Finset (SUTwoTuple (Fin (g + 1)) × SUTwoTuple (Fin (g + 1))))
      (s' : SUTwoTuple (Fin (g + 1)) × SUTwoTuple (Fin (g + 1)) → ℤ),
      (∀ p ∈ R', IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
        HasLocalSign (layerWord (fun i => (T i).stabilise) u ∘ restriction (stabiliseLeft wU))
          (restriction (stabiliseRight wV)) p.1 p.2 (s' p)) ∧
      (∀ a b, IsIrreducibleTuple a → IsIrreducibleTuple b →
        layerWord (fun i => (T i).stabilise) u (restriction (stabiliseLeft wU) a) =
            restriction (stabiliseRight wV) b →
          ∃! p, p ∈ R' ∧ ∃ k, conjugate k p.1 = a ∧ conjugate k p.2 = b) ∧
      (homologyMatrix (stabiliseLeft wU) (stabiliseRight wV)).det.sign * ∑ p ∈ R', s' p =
        -((homologyMatrix wU wV).det.sign * ∑ p ∈ R, s p) := by
  classical
  have hs := hp.stabilise
  let pad : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) →
      SUTwoTuple (Fin (g + 1)) × SUTwoTuple (Fin (g + 1)) := fun p =>
    (Fin.snoc (α := fun _ => SUTwoGroup) p.1 1, Fin.snoc (α := fun _ => SUTwoGroup) p.2 1)
  have hpad : ∀ p, (Fin.init (pad p).1, Fin.init (pad p).2) = p := fun p => by simp [pad]
  have hinj : Injective pad := fun p q e => by rw [← hpad p, ← hpad q, e]
  have hsurf := isSurfaceMap_restriction hs.closure_range_left hs.relator_left
  have hmap := isSurfaceMap_layerWord (fun i => (T i).stabilise) u hsurf
  have hmap' := isSurfaceMap_restriction hs.closure_range_right hs.relator_right
  refine ⟨R.image pad, fun q => (-1) ^ (g + 1) * s (Fin.init q.1, Fin.init q.2), fun q hq => ?_,
    fun a b ha hb e => ?_, ?_⟩
  · obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hu, hv, hsig⟩ := hR p hp'
    have hg : 0 < g := hsig.pos
    obtain ⟨he, -, hfr⟩ := hsig
    have hu' := (isIrreducibleTuple_snoc_one p.1).2 hu
    have hv' := (isIrreducibleTuple_snoc_one p.2).2 hv
    simp only [hpad p]
    refine ⟨hu', hv', ?_,
      ⟨(hmap.isSignDefinedAt hu').isTangentAt, (hmap'.isSignDefinedAt hv').isTangentAt⟩, ?_⟩
    · rw [restriction_stabiliseLeft, restriction_stabiliseRight, layerWord_stabilise_comp,
        stabiliseMap_snoc_one, stabiliseMap_snoc_one, he]
    · simp only [pad, restriction_stabiliseLeft, restriction_stabiliseRight,
        layerWord_stabilise_comp, differentialMatrix_stabiliseMap, stabiliseMap_snoc_one,
        orbitMatrix_snoc_one, orbitMatrix_addHandle_one]
      exact hfr.stabilise hg (relatorDifferential_addHandle_one _)
  · rw [restriction_stabiliseLeft, restriction_stabiliseRight, ← Function.comp_apply
      (f := layerWord (fun i => (T i).stabilise) u), layerWord_stabilise_comp] at e
    have ha₁ : a = Fin.snoc (α := fun _ => SUTwoGroup) (Fin.init a) 1 := by
      conv_lhs => rw [← Fin.snoc_init_self a]
      congr 1
      simpa [stabiliseMap] using congrFun e (Fin.last g, 0)
    have hb₁ : b = Fin.snoc (α := fun _ => SUTwoGroup) (Fin.init b) 1 := by
      conv_lhs => rw [← Fin.snoc_init_self b]
      congr 1
      simpa [stabiliseMap] using (congrFun e (Fin.last g, 1)).symm
    have e' : layerWord T u (restriction wU (Fin.init a)) = restriction wV (Fin.init b) :=
      funext fun j => by simpa [stabiliseMap, addHandle_oldSlot] using congrFun e (oldSlot j)
    rw [ha₁, isIrreducibleTuple_snoc_one] at ha
    rw [hb₁, isIrreducibleTuple_snoc_one] at hb
    obtain ⟨p, ⟨hp', k, hk⟩, huniq⟩ := hall _ _ ha hb e'
    refine ⟨pad p, ⟨Finset.mem_image_of_mem _ hp', k, ?_, ?_⟩, ?_⟩
    · rw [ha₁, conjugate_snoc_one, hk.1]
    · rw [hb₁, conjugate_snoc_one, hk.2]
    · rintro q ⟨hq, l, hl⟩
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hq
      refine congrArg pad (huniq p' ⟨hp', l, ?_, ?_⟩)
      · simpa [pad, conjugate_snoc_one] using congrArg Fin.init hl.1
      · simpa [pad, conjugate_snoc_one] using congrArg Fin.init hl.2
  · simp only [Finset.sum_image hinj.injOn, hpad, ← Finset.mul_sum, det_stabilise, Int.sign_mul]
    rcases neg_one_pow_eq_or ℤ g with hg | hg <;> simp [pow_succ, hg]

/-- **The meetings after two stabilisations**, with the same weighted sum. -/
theorem exists_stabilised_meetings_twice (hp : IsSplittingPair wU wV)
    (hR : ∀ p ∈ R, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
      HasLocalSign (layerWord T u ∘ restriction wU) (restriction wV) p.1 p.2 (s p))
    (hall : ∀ a b, IsIrreducibleTuple a → IsIrreducibleTuple b →
      layerWord T u (restriction wU a) = restriction wV b →
        ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = a ∧ conjugate k p.2 = b) :
    ∃ (R' : Finset (SUTwoTuple (Fin (g + 1 + 1)) × SUTwoTuple (Fin (g + 1 + 1))))
      (s' : SUTwoTuple (Fin (g + 1 + 1)) × SUTwoTuple (Fin (g + 1 + 1)) → ℤ),
      (∀ p ∈ R', IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
        HasLocalSign (layerWord (fun i => (T i).stabilise.stabilise) u ∘
            restriction (stabiliseLeft (stabiliseLeft wU)))
          (restriction (stabiliseRight (stabiliseRight wV))) p.1 p.2 (s' p)) ∧
      (∀ a b, IsIrreducibleTuple a → IsIrreducibleTuple b →
        layerWord (fun i => (T i).stabilise.stabilise) u
            (restriction (stabiliseLeft (stabiliseLeft wU)) a) =
            restriction (stabiliseRight (stabiliseRight wV)) b →
          ∃! p, p ∈ R' ∧ ∃ k, conjugate k p.1 = a ∧ conjugate k p.2 = b) ∧
      (homologyMatrix (stabiliseLeft (stabiliseLeft wU))
          (stabiliseRight (stabiliseRight wV))).det.sign * ∑ p ∈ R', s' p =
        (homologyMatrix wU wV).det.sign * ∑ p ∈ R, s p := by
  obtain ⟨R₁, s₁, hR₁, hall₁, h₁⟩ := exists_stabilised_meetings T u hp hR hall
  obtain ⟨R₂, s₂, hR₂, hall₂, h₂⟩ :=
    exists_stabilised_meetings (fun i => (T i).stabilise) u hp.stabilise hR₁ hall₁
  exact ⟨R₂, s₂, hR₂, hall₂, by rw [h₂, h₁, neg_neg]⟩

end FarTopology.InstantonClosed.Casson

end
