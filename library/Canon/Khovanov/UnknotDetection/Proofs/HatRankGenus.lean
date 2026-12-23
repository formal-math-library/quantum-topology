/-
Hat grid homology modulo two of a knot of positive genus has total rank at least two.
-/
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.GridConcordance.Mirror.SignedHatMirror
import Canon.Lemmas.Knot.GenusZero
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.KnotFloer.GenusDetection.Proofs.Genus
import Canon.Lemmas.Grid.PresentationExists

/-!
# Hat homology modulo two and the genus

Hat grid homology over two elements is non-zero in the Alexander grading of the genus, for a knot
and for its mirror image, whose gradings are opposite.  So for positive genus it has classes in
two gradings, and a knot whose total rank is at most one is the unknot.

## Main results

* `FarTopology.KH.finite_hatHomology_zmod_two`, `FarTopology.KH.two_le_finrank_hatHomology`.
* `FarTopology.KH.isotopicB_unknot_of_finrank_hatHomology_le_one`.
-/

open scoped Manifold DirectSum

namespace FarTopology.KH

variable {n : ℕ} {G : Grid.Diagram n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot and its mirror image have the same genus. -/
theorem genus_sphereMirror
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Knot.genus K.sphereMirror = Knot.genus K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Knot.genus_eq_of_diffeomorph (Manifold.sphereDiffeomorph (n := 3) Knot.sphereMirrorMap)
    le_top ?_
  simp only [Knot.Link.sphereMirror, Knot.Link.rotate, Knot.Link.carrier_map]
  rfl

/-- The total hat homology of a knot over two elements is finite-dimensional. -/
theorem finite_hatHomology_zmod_two (hG : G.Presents K) (c : Fin n) :
    Module.Finite (ZMod 2) (⨁ MA : ℤ × ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ)) := by
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  have h2 : (2 : ZMod 2) = 0 := by decide
  have : ∀ MA : ℤ × ℤ, Module.Finite (ZMod 2)
      (G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ)) :=
    fun MA => G.finite_gridHomology (ZMod 2) _ {c} _ _
  refine Grid.finite_directSum_of_finite_nontrivial (R := ZMod 2) _ ?_
  refine Set.Finite.subset (Set.finite_range fun x : Equiv.Perm (Fin n) =>
    ((G.maslov x, ⌊G.alexander x (G.comp c)⌋) : ℤ × ℤ)) fun MA hMA => ?_
  have : Nontrivial (G.gridHomology (ZMod 2) S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) := by
    rw [G.gridHomology_eq_of_two_eq_zero h2 S.sign fun _ => 1]
    exact hMA
  obtain ⟨x, hM, hA⟩ := GridConcordance.exists_maslov_eq_of_finrank_singleton_ne_zero (ZMod 2) G
    hG.comp_eq (S.isSignFunction (ZMod 2)) c MA.1 MA.2
    (haveI := G.finite_gridHomology (ZMod 2) S.sign {c} MA.1 fun _ => (MA.2 : ℚ)
     (Module.finrank_pos).ne')
  exact ⟨x, Prod.ext hM (by simp [hA])⟩

/-- **Positive genus gives rank at least two.** -/
theorem two_le_finrank_hatHomology (hG : G.Presents K) (hg : 0 < Knot.genus K) (c : Fin n) :
    2 ≤ Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ)) := by
  classical
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨S⟩ := Grid.nonempty_signAssignment (m + 2)
  have h2 : (2 : ZMod 2) = 0 := by decide
  set g : ℤ := (Knot.genus K : ℤ) with hgdef
  set M := fun MA : ℤ × ℤ =>
    (G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ) : Type) with hM
  have hfin : ∀ MA, Module.Finite (ZMod 2) (M MA) := fun MA =>
    G.finite_gridHomology (ZMod 2) _ {c} _ _
  obtain ⟨dp, hp⟩ := (DirectSum.nontrivial_iff_exists _).1
    (FloerAnalysis.Grid.nontrivial_gridHomology_genus K (m + 2) G hG c)
  obtain ⟨dq, hq⟩ := (DirectSum.nontrivial_iff_exists _).1
    (FloerAnalysis.Grid.nontrivial_gridHomology_genus K.sphereMirror _ _
      (GridConcordance.presents_reflectCols hG) c)
  have hpos : 0 < Module.finrank (ZMod 2) (M (dp, g)) := Module.finrank_pos_iff.2 hp
  have hneg : 0 < Module.finrank (ZMod 2) (M (-dq, -g)) := by
    set S' := GridConcordance.reflectSignAssignment S
    rw [← (GridConcordance.reflectCols G).gridHomology_eq_of_two_eq_zero h2 S'.sign] at hq
    have := (GridConcordance.reflectCols G).finite_gridHomology (ZMod 2) S'.sign {c} dq
      fun _ => (((Knot.genus K.sphereMirror : ℕ) : ℤ) : ℚ)
    have h := (Module.finrank_pos_iff (R := ZMod 2)).2 hq
    rw [GridConcordance.finrank_gridHomology_singleton_reflectCols (ZMod 2) G hG.comp_eq S S' c c,
      genus_sphereMirror, G.gridHomology_eq_of_two_eq_zero h2 S.sign fun _ => 1] at h
    exact h.trans_le (GridConcordance.finrank_gridHomology_congr _ _ _ rfl (by simp [hgdef])).le
  have hne : ((dp, g) : ℤ × ℤ) ≠ (-dq, -g) := fun h => by
    have := congrArg Prod.snd h
    simp only at this
    omega
  have := finite_hatHomology_zmod_two hG c
  let ι : M (dp, g) × M (-dq, -g) →ₗ[ZMod 2] ⨁ MA : ℤ × ℤ, M MA :=
    (DirectSum.lof (ZMod 2) _ M (dp, g)).coprod (DirectSum.lof (ZMod 2) _ M (-dq, -g))
  have hι : Function.Injective ι := fun u w h => by
    have h₁ := congrArg (fun z : ⨁ MA : ℤ × ℤ, M MA => z (dp, g)) h
    have h₂ := congrArg (fun z : ⨁ MA : ℤ × ℤ, M MA => z (-dq, -g)) h
    simp [ι, DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne,
      DirectSum.of_eq_of_ne _ _ _ hne.symm] at h₁ h₂
    exact Prod.ext h₁ h₂
  have h := ι.finrank_le_finrank_of_injective hι
  rw [Module.finrank_prod] at h
  exact le_trans (by omega) h

/-- **A knot of genus zero is the unknot.** -/
theorem isotopicB_unknot_of_genus_eq_zero (hg : Knot.genus K = 0) :
    K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨-, L, -, hL⟩ := hG
  have h0 : Knot.genus L = 0 := by
    rw [← Knot.genus_toSphere, Knot.genus_eq_of_isotopic_sphere hL, hg]
  exact hL.symm.trans
    (Knot.Link.isotopic_toSphere_iff.2 ((Knot.genus_eq_zero_iff_isotopic_unknot L).1 h0))

/-- **Rank at most one detects the unknot.**  A knot whose hat grid homology over two elements, in
one grid diagram of it or of its mirror image, has total rank at most one is the unknot. -/
theorem isotopicB_unknot_of_finrank_hatHomology_le_one
    (hG : G.Presents K ∨ G.Presents K.sphereMirror) (c : Fin n)
    (h : Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
      G.gridHomology (ZMod 2) (fun _ => 1) {c} MA.1 fun _ => (MA.2 : ℚ)) ≤ 1) :
    K.IsotopicB Knot.unknot.toSphere := by
  refine isotopicB_unknot_of_genus_eq_zero (Nat.eq_zero_of_not_pos fun hpos => ?_)
  rcases hG with hG | hG
  · have := two_le_finrank_hatHomology hG hpos c
    omega
  · have := two_le_finrank_hatHomology hG (by rwa [genus_sphereMirror]) c
    omega

end FarTopology.KH
