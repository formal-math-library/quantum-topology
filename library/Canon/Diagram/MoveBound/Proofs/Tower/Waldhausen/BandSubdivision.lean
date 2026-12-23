/-
A subdivision of a listed space adapted to hulls and functions.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCut
import Canon.Lemmas.LowDimensionalTopology.Tower.ModelList
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels

/-!
# Subdivisions adapted to hulls

The space of a list of tetrahedra is subdivided so that each tetrahedron lies in one of finitely
many given hulls or in the closure of what is outside all of them, and so that each of finitely
many given affine functions has one weak sign on each tetrahedron.

## Main results

* `LowDimensionalTopology.Tower.exists_adapted_subdivision`.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurfaces NormalSurfaces.Conjugacy NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A placed tetrahedron is the hull of its vertices. -/
theorem placeMap_image_stdSimplex {τ : Type} {N : ℕ} (V : τ → Fin 4 → Fin N) (t : τ) :
    placeMap V t '' stdSimplex ℝ (Fin 4) =
      convexHull ℝ (range fun b => (Pi.single (V t b) 1 : Fin N → ℝ)) := by
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp]
  congr 2
  funext b
  simp [placeMap, Pi.single_apply]

open scoped Classical in
/-- **The adapted subdivision.**  The space of a list `dY` is the linear image, one to one, of the
space of a list each of whose tetrahedra lies in one of the hulls `S j` or in the closure of the
outside of all of them, and on each of whose tetrahedra every `φ i` has one weak sign. -/
theorem exists_adapted_subdivision {dY : ℕ × List (List ℕ)} (hY : IsTetrahedronList dY)
    {J ι : Type*} [Fintype J] [Fintype ι] (S : J → Finset (Fin (dY.1 + 1) → ℝ))
    (hS : ∀ j, (S j).card ≤ 4) (φ : ι → (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ (d : ℕ × List (List ℕ)) (R : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ),
      let M := ((2 * (((tetraList dY).length + Fintype.card J) * (2 ^ 4 * (dY.1 + 2)) +
        Fintype.card ι) + 1) ^ (dY.1 + 1) + 1) ^ (dY.1 + 2)
      IsTetrahedronList d ∧ d.2.length ≤ M ∧ d.1 ≤ 4 * M ∧
      InjOn R (tetrahedraSpace d) ∧ R '' tetrahedraSpace d = tetrahedraSpace dY ∧
      ∀ m ∈ d.2, ((∃ j, R '' faceSet d.1 m ⊆ convexHull ℝ (S j : Set _)) ∨
          R '' faceSet d.1 m ⊆
            closure (tetrahedraSpace dY \ ⋃ j, convexHull ℝ (S j : Set _))) ∧
        ∀ i, (∀ x ∈ R '' faceSet d.1 m, 0 ≤ φ i x) ∨ ∀ x ∈ R '' faceSet d.1 m, φ i x ≤ 0 := by
  obtain ⟨V, -, hVinj, -, -, hspace⟩ := exists_memberLabels hY
  have hW : Module.finrank ℝ (Fin (dY.1 + 1) → ℝ) = dY.1 + 1 := by simp
  let C : Fin (tetraList dY).length → Finset (Fin (dY.1 + 1) → ℝ) := fun t =>
    Finset.univ.image fun b => Pi.single (V t b) 1
  have hC : ∀ t, convexHull ℝ (C t : Set (Fin (dY.1 + 1) → ℝ)) =
      placeMap V t '' stdSimplex ℝ (Fin 4) := fun t => by
    rw [placeMap_image_stdSimplex, Finset.coe_image, Finset.coe_univ, image_univ]
  have hCcard : ∀ t, (C t).card ≤ 4 := fun t =>
    Finset.card_image_le.trans (by simp)
  have hY' : tetrahedraSpace dY = ⋃ t, convexHull ℝ (C t : Set (Fin (dY.1 + 1) → ℝ)) := by
    ext x
    simp only [hspace, hC, mem_iUnion, mem_image]
    exact ⟨fun ⟨t, z, h⟩ => ⟨t, z, z.2, h⟩, fun ⟨t, z, hz, h⟩ => ⟨t, ⟨z, hz⟩, h⟩⟩
  choose ψ hψ using fun j => exists_hull_coords (hS j)
  let Φ : (J × Fin (2 ^ 4 * (Module.finrank ℝ (Fin (dY.1 + 1) → ℝ) + 1))) ⊕ ι →
      (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ := Sum.elim (fun q => ψ q.1 q.2) φ
  have hclosed : ∀ j, IsSignClosed Φ (convexHull ℝ (S j : Set (Fin (dY.1 + 1) → ℝ))) := fun j =>
    IsSignClosed.of_comp (e := fun q => Sum.inl (j, q)) (hψ j)
  obtain ⟨T, hcard, hT, hglue, hun, hsub, -⟩ := exists_complex_of_hulls C hCcard Φ
  rw [← hY'] at hun
  set G := T.filter fun s : Finset (Fin (dY.1 + 1) → ℝ) => s.card = 4
  have hGT : ∀ s ∈ G, s ∈ T := fun s hs => (Finset.mem_filter.1 hs).1
  have hcl : ∀ s : Finset (Fin (dY.1 + 1) → ℝ),
      IsClosed (convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ))) := fun s =>
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hG : tetrahedraSpace dY = ⋃ s ∈ G, convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ)) := by
    refine subset_antisymm (fun y hy => by_contra fun hyG => ?_) (hun.symm ▸
      iUnion₂_subset fun s hs => subset_iUnion₂_of_subset s (hGT s hs) subset_rfl)
    rw [hY', mem_iUnion] at hy
    obtain ⟨t, hyt⟩ := hy
    have hGcl : IsClosed (⋃ s ∈ G, convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ))) :=
      G.finite_toSet.isClosed_biUnion fun s _ => hcl s
    -- the tetrahedron as the affine image of a solid simplex of space
    let w : EuclideanSpace ℝ (Fin 3) → Fin 4 → ℝ := fun x => Fin.cons (1 - (x 0 + x 1 + x 2)) x
    have hw : Continuous w := continuous_pi fun b => by
      refine Fin.cases ?_ (fun i => ?_) b <;>
        (simp only [w, Fin.cons_zero, Fin.cons_succ]; fun_prop)
    let P : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ := fun x => placeMap V t (w x)
    have hP : Continuous P := (placeMap V t).continuous_of_finiteDimensional.comp hw
    have hPinj : Injective P := fun a b he => by
      have h := placeMap_injective hVinj t he
      ext i
      simpa [w] using congrFun h i.succ
    rw [hC] at hyt
    obtain ⟨z, hz, rfl⟩ := hyt
    have hwz : w (!₂[z 1, z 2, z 3]) = z := by
      have := hz.2
      rw [Fin.sum_univ_four] at this
      funext b
      fin_cases b <;> simp [w] <;> linarith
    set O := P ⁻¹' (⋃ s ∈ G, convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ)))ᶜ ∩ {x | ∀ b, 0 < w x b}
    have hO : IsOpen O := (hGcl.isOpen_compl.preimage hP).inter (by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun b =>
        isOpen_lt continuous_const ((continuous_apply b).comp hw))
    have hne : O.Nonempty := by
      -- towards the centre
      let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[z 1, z 2, z 3]
      let x₁ : EuclideanSpace ℝ (Fin 3) := !₂[(1 / 4 : ℝ), 1 / 4, 1 / 4]
      have hev : ∀ᶠ u : ℝ in nhdsWithin 0 (Ioi 0),
          P ((1 - u) • x₀ + u • x₁) ∈ (⋃ s ∈ G, convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ)))ᶜ := by
        refine ((hP.comp (by fun_prop)).continuousAt.eventually_mem
          (hGcl.isOpen_compl.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
        simpa [P, x₀, hwz] using hyG
      obtain ⟨u, ⟨hu, hu0⟩, hu1⟩ := ((hev.and self_mem_nhdsWithin).and
        (Ioo_mem_nhdsGT one_pos)).exists
      refine ⟨(1 - u) • x₀ + u • x₁, hu, fun b => ?_⟩
      have hzb := hz.1
      have h1 : 0 ≤ 1 - u := by linarith [hu1.2]
      have hsum := hz.2
      rw [Fin.sum_univ_four] at hsum
      have h4 : 0 < u * (1 / 4) := by have : (0 : ℝ) < u := hu0; positivity
      fin_cases b <;> simp [w, x₀, x₁] <;>
        nlinarith [mul_nonneg h1 (hzb 0), mul_nonneg h1 (hzb 1), mul_nonneg h1 (hzb 2),
          mul_nonneg h1 (hzb 3)]
    refine not_mapsTo_low_simplices hO hne hP.continuousOn hPinj.injOn
      (T.filter fun s : Finset (Fin (dY.1 + 1) → ℝ) => s.card ≤ 3)
      (fun s hs => (Finset.mem_filter.1 hs).2) fun x hx => ?_
    have hin : P x ∈ convexHull ℝ (C t : Set (Fin (dY.1 + 1) → ℝ)) := by
      rw [hC]
      refine ⟨w x, ⟨fun b => (hx.2 b).le, ?_⟩, rfl⟩
      simp [w, Fin.sum_univ_succ]
      ring
    obtain ⟨s, hs, hst, hxs⟩ := hsub t _ hin
    have h4 : s.card ≤ 4 := ((hT s hs).2.2.1.card_le_card_of_subset_affineSpan
      (((subset_convexHull ℝ _).trans hst).trans (convexHull_subset_affineSpan _))).trans
      (hCcard t)
    by_cases hs4 : s.card = 4
    · exact absurd (mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hs4⟩, hxs⟩) hx.1
    · exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, by omega⟩, hxs⟩
  obtain ⟨d, R, hlist, hd1, hd2, hinj, himg, hface, -⟩ := exists_tetrahedronList G
    (fun s hs => (Finset.mem_filter.1 hs).2) (fun s hs => (hT s (hGT s hs)).2.2.1)
    fun s hs u hu => hglue s (hGT s hs) u (hGT u hu)
  have hGcard : G.card ≤ ((2 * (((tetraList dY).length + Fintype.card J) * (2 ^ 4 * (dY.1 + 2)) +
      Fintype.card ι) + 1) ^ (dY.1 + 1) + 1) ^ (dY.1 + 2) := by
    refine (Finset.card_filter_le _ _).trans (hcard.trans ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hW]
    gcongr ((2 * ?_ + 1) ^ _ + 1) ^ _
    ring_nf
    omega
  refine ⟨d, R, hlist, hd2.le.trans hGcard, hd1.trans (Nat.mul_le_mul_left 4 hGcard), hinj,
    himg.trans hG.symm, fun m hm => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := hface m hm
  obtain ⟨-, -, -, -, a, ha, hsign⟩ := hT s (hGT s hs)
  rw [show R '' faceSet d.1 m = convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ)) from
    subset_antisymm (image_subset_iff.2 h1) h2]
  have hae : a ∈ convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ)) := subset_convexHull ℝ _ ha
  have hsY : convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ)) ⊆ tetrahedraSpace dY :=
    hG ▸ subset_iUnion₂_of_subset s hs subset_rfl
  refine ⟨?_, fun i => ?_⟩
  · by_cases hin : ∃ j, a ∈ convexHull ℝ (S j : Set (Fin (dY.1 + 1) → ℝ))
    · obtain ⟨j, hj⟩ := hin
      exact Or.inl ⟨j, fun x hx => hclosed j a hj x (hsign x hx).1⟩
    refine Or.inr fun x hx => mem_closure_of_tendsto (f := fun u : ℝ => AffineMap.lineMap a x u)
      (b := nhdsWithin 1 (Iio 1)) (x := x) ?_ ?_
    · have hc : Continuous fun u : ℝ => AffineMap.lineMap a x u := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu
    refine ⟨hsY ((convex_convexHull ℝ _).lineMap_mem
      hae hx ⟨hu.1.le, hu.2.le⟩), ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj
    refine hin ⟨j, hclosed j _ hj a ?_⟩
    rw [(hsign x hx).2 u hu.1.le hu.2]
    exact IsSignFace.refl _
  · have hsig : ∀ x ∈ convexHull ℝ (s : Set (Fin (dY.1 + 1) → ℝ)),
        SignType.sign (φ i x) = SignType.sign (φ i a) ∨ φ i x = 0 := fun x hx =>
      ((hsign x hx).1 (Sum.inr i)).imp id sign_eq_zero_iff.1
    rcases le_total 0 (φ i a) with h | h
    · refine Or.inl fun x hx => le_of_not_gt fun hlt => ?_
      rcases hsig x hx with e | e
      · rw [sign_neg hlt, eq_comm, sign_eq_neg_one_iff] at e
        linarith
      · linarith
    · refine Or.inr fun x hx => le_of_not_gt fun hlt => ?_
      rcases hsig x hx with e | e
      · rw [sign_pos hlt, eq_comm, sign_eq_one_iff] at e
        linarith
      · linarith

end LowDimensionalTopology.Tower
