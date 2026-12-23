/-
The curve graph of the torus, the once-punctured torus and the four-punctured sphere.
-/
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.FourPunctures
import Canon.FurtherTheorems.CurveGraphDiameter
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.SphereJoins

/-!
# The sporadic surfaces

On the torus and on the once-punctured torus curves of different classes have a common point, and
those that meet once join all classes.  On the sphere with four punctures the number is two.  In all
cases the curves have slopes, so the graph of the curves with the fewest common points has infinite
diameter.

## Main result

* `FurtherTheorems.CurveGraphDiameter.exists_lt_dist_sporadicCurveGraph`
-/

open Function Set Surface Topology
open Surface.BirmanHilden
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

variable {S Sbar X : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace X]
  {ι : S → Sbar} {g n k : ℕ}

/-- A punctured surface is the complement of as many points in every closed surface of its genus. -/
theorem exists_homeomorph_compl (hS : IsPuncturedSurface ι g n) (hX : IsOfType X g 0 0) :
    ∃ P : Set X, P.Finite ∧ P.ncard = n ∧ Nonempty (S ≃ₜ ↥Pᶜ) := by
  obtain ⟨hbar, hι, hfin, hcard⟩ := hS
  obtain ⟨e⟩ := hbar.nonempty_homeomorph_standard
  obtain ⟨f⟩ := hX.nonempty_homeomorph_standard
  let h : Sbar ≃ₜ X := e.trans f.symm
  refine ⟨h '' (range ι)ᶜ, hfin.image h, (ncard_image_of_injective _ h.injective).trans hcard,
    ⟨(h.isOpenEmbedding.comp hι).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩⟩
  rw [image_compl_eq h.bijective, compl_compl, range_comp]

/-- Curves of different classes on the sphere less the standard four points have two common
points. -/
theorem meetAtLeast_compl : MeetAtLeast (Compl 3) 2 := by
  let U : Set ℂ := (Braid.SphereMotion.natPoints 3)ᶜ
  let e : U ≃ₜ Compl 3 := (OnePoint.isOpenEmbedding_coe.isEmbedding.comp
    IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by
      ext x
      cases x with
      | infty => simp [branchSet]
      | coe z => simp [coe_mem_branchSet, U]))
  have hU : Uᶜ.encard = 3 := by
    have hi : Injective fun k : Fin 3 => (k.val : ℂ) := Nat.cast_injective.comp Fin.val_injective
    rw [compl_compl, Braid.SphereMotion.natPoints, ← image_univ, hi.encard_image, encard_univ]
    simp
  exact MeetAtLeast.congr (fun a b hab C hC D hD => two_le_encard_inter hU hab hC hD) e

/-- The sporadic surfaces have the three properties. -/
theorem properties_of_sporadic (hS : IsPuncturedSurface ι g n)
    (h : g = 1 ∧ n ≤ 1 ∧ k = 1 ∨ g = 0 ∧ n = 4 ∧ k = 2) :
    JoinsClasses S k ∧ HasSlopes S k ∧ MeetAtLeast S k := by
  have hcongr : ∀ {T : Type _} [TopologicalSpace T], S ≃ₜ T →
      JoinsClasses T k ∧ HasSlopes T k ∧ MeetAtLeast T k →
        JoinsClasses S k ∧ HasSlopes S k ∧ MeetAtLeast S k := fun e h =>
    ⟨h.1.congr e.symm, h.2.1.congr e.symm, h.2.2.congr e.symm⟩
  rcases h with ⟨rfl, hn, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨P, hP, hPn, ⟨e⟩⟩ := exists_homeomorph_compl hS isOfType_torus
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
    · rw [ncard_eq_zero hP] at hPn
      exact hcongr ((e.trans (Homeomorph.setCongr (by rw [hPn, compl_empty]))).trans
        (Homeomorph.Set.univ _)) slopes_torus
    · obtain ⟨p, rfl⟩ := ncard_eq_one.1 hPn
      exact hcongr (e.trans ((Homeomorph.mulRight p⁻¹).subtype fun x => by simp [mul_inv_eq_one]))
        slopes_puncturedTorus
  · have hM : IsOfType (standard 0) 0 0 0 := isOfType_standard_iff.2 rfl
    have := hM.compactSpace
    obtain ⟨P, hP, hPn, ⟨e⟩⟩ := exists_homeomorph_compl hS hM
    lift P to Finset (standard 0) using hP
    rw [ncard_coe_finset] at hPn
    let E₀ : standard 0 ≃ₜ OnePoint ℂ := (Homeomorph.setCongr standard_zero_eq_sphere).trans
      (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).symm
    obtain ⟨E, hE⟩ := exists_homeomorph_image_branchSet (B := E₀ '' (P : Set (standard 0))) (n := 3)
      (by rw [ncard_image_of_injective _ E₀.injective, ncard_coe_finset, hPn])
    have hE' : E₀.trans E '' P = branchSet 3 := by rw [← hE, image_image]; rfl
    have h := hasSlopes_sphereFour (standardOrientation 0) hM hPn hE'
    refine hcongr e ⟨joinsClasses_sphereFour (standardOrientation 0) hM hPn h, h,
      meetAtLeast_compl.congr ((E₀.trans E).subtype fun x => ?_).symm⟩
    rw [mem_compl_iff, mem_compl_iff, ← hE', (E₀.trans E).injective.mem_set_image]

/-- A copy of a member of a curve class under an isotopy with compact support is a member. -/
theorem mem_of_isotopicWithCompactSupport {a : EssentialCurveClass S} {C D : Set S} (hC : C ∈ a)
    (h : IsotopicWithCompactSupport C D) : D ∈ a := by
  obtain ⟨G, hG, h0, -, rfl⟩ := h
  exact EssentialCurveClass.mem_of_isotopicB hC (hC.1.image _) (isotopicB_image_of_family hG h0 C)

/-- The curve graph of a sporadic surface is connected and has infinite diameter. -/
theorem exists_lt_dist_sporadicCurveGraph (hS : IsPuncturedSurface ι g n)
    (h : g = 1 ∧ n ≤ 1 ∨ g = 0 ∧ n = 4) : (sporadicCurveGraph S).Connected ∧
      ∀ N : ℕ, ∃ a b : EssentialCurveClass S, N < (sporadicCurveGraph S).dist a b := by
  obtain ⟨k, hk, hk0⟩ : ∃ k : ℕ, (g = 1 ∧ n ≤ 1 ∧ k = 1 ∨ g = 0 ∧ n = 4 ∧ k = 2) ∧ k ≠ 0 := by
    rcases h with h | h
    · exact ⟨1, .inl ⟨h.1, h.2, rfl⟩, one_ne_zero⟩
    · exact ⟨2, .inr ⟨h.1, h.2, rfl⟩, two_ne_zero⟩
  obtain ⟨hj, hs, hm⟩ := properties_of_sporadic hS hk
  -- curves of intersection number `k` have copies with `k` common points
  have hcopy : ∀ {a b : EssentialCurveClass S} {C D : Set S}, C ∈ a → D ∈ b →
      Surface.geometricIntersection C D = k → ∃ C' ∈ a, ∃ D' ∈ b, (C' ∩ D').encard = k :=
    fun {_ _ C D} hC hD h => by
      obtain ⟨C', D', hC', hD', h'⟩ := exists_encard_inter_eq_geometricIntersection C D
      exact ⟨C', mem_of_isotopicWithCompactSupport hC hC', D',
        mem_of_isotopicWithCompactSupport hD hD', h'.trans h⟩
  have hconn : (sporadicCurveGraph S).Connected := hj _ fun a b hab C hC D hD h => by
    obtain ⟨C', hC', D', hD', h'⟩ := hcopy hC hD h
    exact ⟨hab, C', hC', D', hD', fun a' b' hab' C₁ hC₁ D₁ hD₁ => h' ▸ hm a' b' hab' C₁ hC₁ D₁ hD₁⟩
  refine ⟨hconn, hs.exists_lt_dist hk0 hconn fun a b ⟨hab, C, hC, D, hD, h⟩ =>
    ⟨C, hC, D, hD, (geometricIntersection_le_encard_inter_self C D).trans ?_⟩⟩
  -- some curves have intersection number `k`, because the graph without edges is not connected
  by_contra hlt
  refine hab (SimpleGraph.reachable_bot.1 ((hj ⊥ fun a' b' hab' C₁ hC₁ D₁ hD₁ h' => ?_).1 a b))
  obtain ⟨C', hC', D', hD', hk'⟩ := hcopy hC₁ hD₁ h'
  exact hlt ((h a' b' hab' C' hC' D' hD').trans_eq hk')

end FurtherTheorems.CurveGraphDiameter
