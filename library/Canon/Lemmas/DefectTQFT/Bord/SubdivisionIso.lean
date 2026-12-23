/-
A subdivision of a stratified complex is isomorphic to it.
-/
import Canon.Lemmas.DefectTQFT.Bord.Refinement

/-!
# Subdivisions of stratified complexes

* `DefectTQFT.StratifiedComplex.exists_iso_of_subdivision`: the identity of the common realisation
  is an isomorphism between a complex and a subdivision with the induced labels and signs.
-/

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- **A subdivision is an isomorphic complex.**  Let the vertices of `Q` be placed at points `g` of
the realisation of `P`, so that the simplices of `Q` triangulate it.  If each simplex of `Q` has the
label of the simplex of `P` that carries it, and the simplices top in their strata have the signs
induced from `P`, then the identity of the common realisation is an isomorphism. -/
theorem exists_iso_of_subdivision {P Q : StratifiedComplex L c} {g : ℕ → ℕ → ℝ}
    (hg : Function.Injective (evalAt Q g)) (hr : Set.range (evalAt Q g) = P.points)
    (hlab : ∀ t ∈ Q.faces, Q.label t = P.label (t.biUnion fun v => P.support (g v)))
    (ho : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k), P.IsTop s → Q.IsTop t →
      (∀ v ∈ t, P.support (g v) ⊆ s) → 0 < ((P.orient s : ℤ) : ℝ) * ((Q.orient t : ℤ) : ℝ) *
        frameDet s hs fun i => g (t.orderEmbOfFin ht i)) :
    ∃ e : Iso P Q, ∀ x, evalAt Q g (e.toHomeomorph x) = x.1 := by
  let std : ℕ → ℕ → ℝ := fun k => Pi.single k 1
  have hstd : Function.Injective (evalAt P std) := fun x y hxy =>
    Subtype.ext ((evalAt_single x).symm.trans (hxy.trans (evalAt_single y)))
  have hmem : ∀ v ∈ Q.vertices, g v ∈ P.points := fun v hv => by
    rw [← hr]
    refine ⟨⟨Pi.single v 1, mem_points_of_mem_faces hv (fun i => ?_) (fun i hi => ?_) ?_⟩, ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> norm_num
    · exact Pi.single_eq_of_ne (Finset.mem_singleton.not.1 hi) _
    · simp
    · simp only [evalAt, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
      exact if_pos (mem_vertexFinset.2 hv)
  refine ⟨isoOfEmbeddings P Q std g hstd hg (hr ▸ Set.ext fun z =>
    ⟨fun ⟨x, hx⟩ => hx ▸ (evalAt_single x).symm ▸ x.2, fun hz => ⟨⟨z, hz⟩, evalAt_single _⟩⟩)
    (fun x y hxy => ?_) fun s t k hs ht M hsT htT hM _ hMs => ?_, fun x => ?_⟩
  · have hx : x.1 = ∑ v ∈ Q.support y.1, y.1 v • g v := by
      rw [← evalAt_single x, hxy]
      exact evalAt_eq_sum Q g y (Finset.filter_subset _ _) subset_rfl
    rw [labelAt, labelAt, hlab _ y.2.2.2.1, hx, support_sum_smul (S := P)
      (fun v hv => (y.2.1 v).lt_of_ne' (mem_support.1 hv).2)
      fun v hv => hmem v (mem_vertices_of_mem y.2.2.2.1 hv)]
  · have hval : ∀ i l, g (t.orderEmbOfFin ht i) l =
        ∑ j, M i j * (Pi.single (s.orderEmbOfFin hs j) 1 : ℕ → ℝ) l := fun i l => by
      rw [hMs, Finset.sum_apply]
      rfl
    have hdet : (frameDet s hs fun i => g (t.orderEmbOfFin ht i)) = M.det := by
      refine congrArg Matrix.det (Matrix.ext fun i j => (hval i _).trans ?_)
      simp [Pi.single_apply]
    rw [← hdet]
    refine ho s t k hs ht hsT htT fun v hv l hl => ?_
    obtain ⟨i, rfl⟩ : v ∈ Set.range (t.orderEmbOfFin ht) := by
      rwa [Finset.range_orderEmbOfFin]
    by_contra hls
    refine (mem_support.1 hl).2 ((hval i l).trans (Finset.sum_eq_zero fun j _ => ?_))
    rw [Pi.single_eq_of_ne, mul_zero]
    rintro rfl
    exact hls (Finset.orderEmbOfFin_mem s hs j)
  · exact (evalAt_isoOfEmbeddings P Q std g hstd hg _ _ _ x).trans (evalAt_single x)

end DefectTQFT.StratifiedComplex

end
