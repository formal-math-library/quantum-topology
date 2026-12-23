import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistPaths

/-!
# Shifts of the heights of a band

A continuous function of the height which fixes the heights outside the open unit interval moves
the points of a band along their lines, and this motion is a homotopy of the identity of the space.

## Main results

* `FiniteTypeFoundations.BandTwist.exists_homotopy_height`: the homotopy.
-/

open Set Topology Function unitInterval

noncomputable section

namespace FiniteTypeFoundations.BandTwist

variable {S : Type*} [TopologicalSpace S] {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ}

/-- **Shifting the heights.** -/
theorem exists_homotopy_height (hb : IsHeight b h) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hout : ∀ t ∉ Ioo (0 : ℝ) 1, φ t = t) (hin : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    ∃ F : C(I × S, S), (∀ x, F (0, x) = x) ∧
      ∀ s x, h (F (s, x)) = (1 - (s : ℝ)) * h x + s * φ (h x) := by
  let m : I → ℝ → ℝ := fun s t => (1 - (s : ℝ)) * t + s * φ t
  have hm : Continuous fun q : I × ℝ => m q.1 q.2 := by fun_prop
  let G : I × S → S := fun q =>
    extend b (fun p => b (p.1, projIcc 0 1 zero_le_one (m q.1 p.2))) id q.2
  have hGb : ∀ s p, G (s, b p) = b (p.1, projIcc 0 1 zero_le_one (m s p.2)) := fun s p =>
    hb.isEmbedding.injective.extend_apply _ _ p
  have hfix : ∀ s, ∀ t ∉ Ioo (0 : ℝ) 1, m s t = t := fun s t ht => by
    simp only [m, hout t ht]
    ring
  have hG : ∀ q : I × S, h q.2 ∉ Ioo (0 : ℝ) 1 → G q = q.2 := by
    rintro ⟨s, x⟩ hx
    by_cases hxb : x ∈ range b
    · obtain ⟨p, rfl⟩ := hxb
      simp only [hb.apply_band] at hx
      rw [hGb, hfix s _ hx, projIcc_val]
    · exact extend_apply' _ _ _ hxb
  have hclosed : IsClosed {q : I × S | h q.2 ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (hb.continuous.comp continuous_snd)
  have hopen : IsOpen {q : I × S | h q.2 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (hb.continuous.comp continuous_snd)
  have hcont : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set (I × S)) =
      {q | h q.2 ∈ Icc (0 : ℝ) 1} ∪ {q | h q.2 ∈ Ioo (0 : ℝ) 1}ᶜ from
        (eq_univ_of_forall fun (q : I × S) => (em (h q.2 ∈ Ioo (0 : ℝ) 1)).imp
          (fun hq => Ioo_subset_Icc_self hq) id).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_snd.congr fun q hq => hG q hq) hclosed
      hopen.isClosed_compl
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hmem : ∀ q : {q : I × S | h q.2 ∈ Icc (0 : ℝ) 1}, q.1.2 ∈ range b := fun q =>
      hb.mem_range _ q.2
    have hp : Continuous fun q : {q : I × S | h q.2 ∈ Icc (0 : ℝ) 1} =>
        hb.isEmbedding.toHomeomorph.symm ⟨q.1.2, hmem q⟩ :=
      hb.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine (hb.isEmbedding.continuous.comp (hp.fst.prodMk
      ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
      (hm.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp hp.snd)))))).congr fun q => ?_
    change _ = G (q.1.1, q.1.2)
    conv_rhs => rw [← show b (hb.isEmbedding.toHomeomorph.symm ⟨q.1.2, hmem q⟩) = q.1.2 from
      congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply _), hGb]
    rfl
  refine ⟨⟨G, hcont⟩, fun x => ?_, fun s x => ?_⟩
  · change G (0, x) = x
    by_cases hx : h x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨p, rfl⟩ := hb.mem_range x (Ioo_subset_Icc_self hx)
      simp [hGb, m]
    · exact hG (0, x) hx
  · change h (G (s, x)) = m s (h x)
    by_cases hx : h x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨p, rfl⟩ := hb.mem_range x (Ioo_subset_Icc_self hx)
      rw [hGb, hb.apply_band, hb.apply_band, projIcc_of_mem zero_le_one]
      exact convex_Icc (0 : ℝ) 1 p.2.2 (hin p.2.2) (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    · rw [hG (s, x) hx, hfix s _ hx]

end FiniteTypeFoundations.BandTwist
