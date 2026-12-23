/-
Periodic homeomorphisms descend to a disc times a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Joined
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusIsotopy

/-!
# Descending to a disc times a torus

Let `q` be the universal covering of a compact piecewise-linear manifold by a disc times a Euclidean
space, with the lattice as group of the covering.  The periodic piecewise-linear homeomorphisms give
homeomorphisms of the manifold, and their continuous paths give continuous paths.

## Main results

* `KirbySiebenmann.IsTorusCovering.exists_homeo`: the homeomorphism of the manifold.
* `KirbySiebenmann.IsTorusCovering.exists_path`: the path of homeomorphisms of the manifold.
-/

open Function Set Topology PLBlob unitInterval

noncomputable section

namespace KirbySiebenmann

variable {ι : Type*} [Fintype ι] {S : Set ι} {k : ℕ} {M : Manifold k} {q : strip S → M}
  {f : (ι → ℝ) ≃ₜ (ι → ℝ)}

namespace IsTorusCovering

/-- The map of the manifold that a periodic homeomorphism gives. -/
theorem exists_map (hq : IsTorusCovering q) (hf : f ∈ torusGroup S) :
    ∃ e : M → M, IsPL e ∧ ∀ x : strip S, e (q x) = q ⟨f x, apply_mem_strip hf x.2⟩ := by
  let F (x : strip S) : strip S := ⟨f x, apply_mem_strip hf x.2⟩
  have hFc : Continuous F := by fun_prop
  choose s hs using hq.surjective
  have hF (x : strip S) : q (F (s (q x))) = q (F x) := by
    obtain ⟨v, hv, h⟩ := (hq.apply_eq_iff _ _).1 (hs (q x))
    exact (hq.apply_eq_iff _ _).2 ⟨v, hv, (congrArg f h).trans (hf.2.1 v _ hv)⟩
  refine ⟨fun m => q (F (s m)), isPL_iff.2 ⟨?_, fun m => ?_⟩, hF⟩
  · refine (hq.isCoveringMap.isQuotientMap hq.surjective).continuous_iff.2 ?_
    exact (hq.isPL.continuous.comp hFc).congr fun x => (hF x).symm
  · obtain ⟨x, rfl⟩ := hq.surjective m
    obtain ⟨e, he, hqe⟩ := hq.isCoveringMap.isLocalHomeomorph x
    have hx : q x ∈ e.target := hqe ▸ e.map_source he
    have hqe' : ∀ᶠ m in 𝓝 (q x), q (e.symm m) = m := by
      filter_upwards [e.open_target.mem_nhds hx] with m hm
      rw [hqe, e.right_inv hm]
    have hc := e.continuousAt_symm hx
    have h1 : PL.IsAffineSelectionAt (Subtype.val : M → _) (fun m => (e.symm m : ι → ℝ)) (q x) :=
      isAffineSelectionAt_lift hq.isCoveringMap hq.isPL
        (PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ _)
          (hqe'.mono fun _ h => congrArg Subtype.val h)) hc
    refine (((isPL_iff.1 hq.isPL).2 _).comp (f' := F ∘ e.symm) ((hf.1 _).comp
      (f' := fun m => (e.symm m : ι → ℝ)) h1 (continuous_subtype_val.continuousAt.comp hc))
      (hFc.continuousAt.comp hc)).congr_of_eventuallyEq (hqe'.mono fun m hm => ?_)
    exact congrArg Subtype.val ((congrArg (fun m => q (F (s m))) hm.symm).trans (hF _))

/-- **The homeomorphism of the manifold** that a periodic homeomorphism gives. -/
theorem exists_homeo (hq : IsTorusCovering q) (hf : f ∈ torusGroup S) :
    ∃ e : M.Homeo M, ∀ x : strip S, e (q x) = q ⟨f x, apply_mem_strip hf x.2⟩ := by
  obtain ⟨e, he, h⟩ := hq.exists_map hf
  obtain ⟨e', he', h'⟩ := hq.exists_map (inv_mem hf)
  refine ⟨⟨⟨⟨e, e', fun m => ?_, fun m => ?_⟩, he.continuous, he'.continuous⟩, he, he'⟩, h⟩ <;>
    obtain ⟨x, rfl⟩ := hq.surjective m
  · rw [h, h']
    exact congrArg q (Subtype.ext (f.symm_apply_apply x))
  · rw [h', h]
    exact congrArg q (Subtype.ext (f.apply_symm_apply x))

/-- **The path of homeomorphisms of the manifold** that a path of periodic homeomorphisms gives. -/
theorem exists_path (hq : IsTorusCovering q) (hf : f ∈ torusGroup S) (h : IsJoined S f 1) :
    ∃ F : Icc (0 : ℝ) 1 → M.Homeo M, Continuous (fun z : Icc (0 : ℝ) 1 × M => F z.1 z.2) ∧
      (∀ x, F 0 x = x) ∧ (∀ t, ∀ x ∈ M.rim, F t x = x) ∧
        (IsIsotopicToId (F 1) → IsIsotopic S f 1) := by
  obtain ⟨γ, hγ, hγS, h0, h1⟩ := isJoined_iff.1 h.symm
  choose g hg hgγ using hγS
  choose F hF using fun t => hq.exists_homeo (hg t)
  refine ⟨F, ?_, fun m => ?_, fun t m hm => ?_, fun h => ?_⟩
  · have h2 : Continuous fun z : I × strip S => g z.1 z.2 :=
      (hγ.comp (continuous_id.prodMap continuous_subtype_val)).congr fun z => (hgγ z.1 z.2).symm
    refine (IsOpenQuotientMap.id.prodMap
      ⟨hq.surjective, hq.isPL.continuous, hq.isCoveringMap.isOpenMap⟩).continuous_comp_iff.1 ?_
    exact (hq.isPL.continuous.comp (h2.subtype_mk fun z => apply_mem_strip (hg z.1) z.2.2)).congr
      fun z => (hF z.1 z.2).symm
  · obtain ⟨x, rfl⟩ := hq.surjective m
    rw [hF]
    exact congrArg q (Subtype.ext ((hgγ 0 x).trans (h0 x)))
  · obtain ⟨x, rfl⟩ := hq.surjective m
    obtain ⟨i, hi, hx⟩ := (hq.mem_rim_iff x).1 hm
    rw [hF]
    exact congrArg q (Subtype.ext ((hg t).2.2 x i hi hx))
  · refine (isIsotopic_of_isIsotopicToId hq hf (fun x => (hF 1 x).trans ?_) h).symm
    exact congrArg q (Subtype.ext ((hgγ 1 x).trans (h1 x)))

end IsTorusCovering

end KirbySiebenmann

end
