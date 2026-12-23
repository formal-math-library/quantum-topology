/-
Existence of pseudo-Anosov maps on punctured surfaces.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.Quotient
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.Pillowcase
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.SimpleBranching
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.Stretch

/-!
# Existence of pseudo-Anosov maps

A stretching map of the pillowcase fixes many points.  For `g ≥ 1` it lifts to the closed surface
of genus `g`, as the double covering of the sphere branched at `2 g + 2` of these points, among
them the cone points.  A power of the lift fixes all points over them and is pseudo-Anosov on the
surface less any of these points.  In genus zero the map itself is pseudo-Anosov on the sphere
less the cone points and any further fixed points.

## Main results

* `FurtherTheorems.CurveGraphDiameter.exists_isPseudoAnosovMap_standard`
-/

open Function Metric Set Surface Topology TopologicalSpace
open Surface.BirmanHilden

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

/-- **Lifts of stretching maps.**  Let a closed surface `M` cover the pillowcase with at most two
sheets, and let `f` be a homeomorphism of `M` over a stretching map that fixes the points of a
finite set `F`, among them the cone points and the branch values.  Then `f ∘ f` restricts to `M`
less any points over `F`, and its square is pseudo-Anosov there, provided that those points over
cone points which remain are branch points. -/
theorem exists_isPseudoAnosovMap_of_lift {M : Type*} [TopologicalSpace M] {g : ℕ}
    (hM : IsOfType M g 0 0) {π : ℂ → OnePoint ℂ} {C F : Set (OnePoint ℂ)}
    (hπ : IsHalfTranslationCover π C) (hF : F.Finite) (hCF : C ⊆ F) {ψ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hfix : ∀ y ∈ F, ψ y = y) {c : ℝ} (hc : 1 < c) {σ τ : ℤˣ}
    (hψ : ∀ z, ψ (π z) = π ⟨(σ : ℤ) * c * z.re, (τ : ℤ) * c⁻¹ * z.im⟩) {q : M → OnePoint ℂ}
    {B : Set M} (hq : IsSimplyBranched q B) (hBF : ∀ x ∈ B, q x ∈ F) {ι : M → M}
    (hι : ∀ x y, q x = q y → y = x ∨ y = ι x) {f : M ≃ₜ M} (hf : ∀ x, q (f x) = ψ (q x))
    {U : Opens M} (hUF : ∀ x ∉ U, q x ∈ F) (hCU : ∀ x ∈ U, q x ∈ C → x ∈ B) :
    IsPuncturedSurface (fun x : U => (x : M)) g (U : Set M)ᶜ.ncard ∧
      ∃ h : U ≃ₜ U, IsPseudoAnosovMap (fun x : U => (x : M)) (h.trans h) := by
  have hqF : (q ⁻¹' F).Finite := hF.preimage' fun y _ => by
    rcases (q ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact finite_empty
    · exact (toFinite {x, ι x}).subset fun z hz => hι x z (hx.trans hz.symm)
  -- the square fixes the points over the fixed points
  have hff : ∀ x, q x ∈ F → f (f x) = x := fun x hx => by
    have h1 : q x = q (f x) := by rw [hf, hfix _ hx]
    have h2 : q x = q (f (f x)) := by rw [hf, ← h1, hfix _ hx]
    rcases hι _ _ h1 with h | h
    · rw [h, h]
    · rcases hι _ _ h2 with h' | h'
      · exact h'
      · have h3 := f.injective (h'.trans h.symm)
        rw [h3, h3]
  have hff' : ∀ x, q (f (f x)) ∈ F → f (f x) = x := fun x hx =>
    f.injective (f.injective (hff _ hx))
  let h : U ≃ₜ U := (f.trans f).subtype fun x => by
    by_cases hx : q x ∈ F
    · rw [show f.trans f x = x from hff x hx]
    · exact ⟨fun _ => by_contra fun h' => hx (hff' x (hUF _ h') ▸ hUF _ h'),
        fun _ => by_contra fun h' => hx (hUF _ h')⟩
  have hσ : ∀ s : ℤˣ, ((s : ℤ) : ℝ) ^ 2 = 1 := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hr : range (fun x : U => (x : M)) = U := Subtype.range_coe
  have hU : IsPuncturedSurface (fun x : U => (x : M)) g (U : Set M)ᶜ.ncard :=
    ⟨hM, U.isOpenEmbedding', hr ▸ hqF.subset hUF, by rw [hr]⟩
  refine ⟨hU, h, hπ.isPseudoAnosovMap hq (hqF.subset hBF) (hqF.subset fun x hx => hCF hx) hU
    (fun x => hCU x x.2) (fun x => ?_) (one_lt_pow₀ hc four_ne_zero) (σ := 1) (τ := 1)
    fun z x hz => ?_⟩
  · have hZ : ∀ y ∈ B ∪ q ⁻¹' C, q y ∈ F := fun y hy => hy.elim (hBF y) fun h => hCF h
    show f (f (f (f x))) ∈ B ∪ q ⁻¹' C ↔ (x : M) ∈ B ∪ q ⁻¹' C
    by_cases hx : q x ∈ F
    · rw [hff x hx, hff x hx]
    · refine ⟨fun h => absurd (hZ _ h) fun h1 => ?_, fun h => absurd (hZ _ h) hx⟩
      have h2 := hff' _ h1
      rw [h2] at h1
      exact hx (hff' _ h1 ▸ h1)
  · show _ = q (f (f (f (f x))))
    rw [hf, hf, hf, hf, ← hz, hψ, hψ, hψ, hψ]
    congr 1
    apply Complex.ext
    · simp only [Units.val_one, Int.cast_one]
      linear_combination (-(c ^ 4 * z.re) * (((σ : ℤ) : ℝ) ^ 2 + 1)) * hσ σ
    · simp only [Units.val_one, Int.cast_one]
      linear_combination (-(c⁻¹ ^ 4 * z.im) * (((τ : ℤ) : ℝ) ^ 2 + 1)) * hσ τ

/-- The standard surface of genus `g` is a double covering of the sphere branched at `2 g + 2`
points. -/
theorem exists_isBranchedOver_standard (g : ℕ) :
    ∃ q : standard g → OnePoint ℂ, IsBranchedOver (2 * g + 1) q ∧
      ∀ x y, q x = q y ↔ y = x ∨ y = Hyperelliptic.standardRot g x :=
  exists_isBranchedOver (Hyperelliptic.standardClosedOriented g)
    (ι := ⟨_, diffeoGroup_le_homeoGroup _ (Hyperelliptic.standardRotDiffeo g).2⟩)
    ⟨Hyperelliptic.standardRot_standardRot g, Hyperelliptic.ncard_fixedPoints_standardRot g,
      (Hyperelliptic.standardClosedOriented g).isOfType⟩

/-- **Existence of pseudo-Anosov maps.**  For `3 g - 3 + n ≥ 2` the standard surface of genus `g`
less some `n` points has a homeomorphism whose square is pseudo-Anosov. -/
theorem exists_isPseudoAnosovMap_standard {g n : ℕ} (hgn : 5 ≤ 3 * g + n) :
    ∃ (U : Opens (standard g)) (h : U ≃ₜ U),
      IsPuncturedSurface (fun x : U => (x : standard g)) g n ∧
        IsPseudoAnosovMap (fun x : U => (x : standard g)) (h.trans h) := by
  obtain ⟨π, C, F, ψ, c, σ, τ, hπ, hc, hψ, hCF, hC4, hF, hK, hfix⟩ :=
    exists_pillowcase_stretch (2 * g + 2 + n)
  have hM := (Hyperelliptic.standardClosedOriented g).isOfType
  have := hM.t2Space
  rcases g.eq_zero_or_pos with rfl | hg
  · -- the sphere itself, less the cone points and some more
    obtain ⟨R, hCR, hRF, hRn⟩ := exists_subsuperset_card_eq hCF (hC4.trans (by omega : 4 ≤ n))
      ((by omega : n ≤ 2 * 0 + 2 + n).trans hK)
    obtain ⟨e₁⟩ := hM.nonempty_homeomorph_sphere
    obtain ⟨e₂, -⟩ := SphereMappingClass.exists_homeomorph_sphere_onePoint
    let e := e₁.trans e₂
    have hR : (e ⁻¹' R).Finite := (hF.subset hRF).preimage e.injective.injOn
    let U : Opens (standard 0) := ⟨(e ⁻¹' R)ᶜ, hR.isClosed.isOpen_compl⟩
    have hU : (U : Set (standard 0))ᶜ = e ⁻¹' R := compl_compl _
    obtain ⟨hUp, h, hh⟩ := exists_isPseudoAnosovMap_of_lift hM hπ hF hCF hfix hc hψ
      (isSimplyBranched_homeomorph e) (fun x hx => hx.elim) (ι := id)
      (fun x y h => Or.inl (e.injective h).symm) (f := e.trans (ψ.trans e.symm)) (fun x => by simp)
      (U := U) (fun x hx => hRF (not_not.1 hx)) fun x hx hxC => absurd (hCR hxC) hx
    have hn : (U : Set (standard 0))ᶜ.ncard = n := by
      rw [hU, ← hRn, ncard_preimage_of_injective_subset_range e.injective (by simp)]
    exact ⟨U, h, hn ▸ hUp, hh⟩
  · -- the double covering branched at the cone points and some more
    obtain ⟨B, hCB, hBF, hBn⟩ := exists_subsuperset_card_eq hCF
      (hC4.trans (by omega : 4 ≤ 2 * g + 1 + 1))
      ((by omega : 2 * g + 1 + 1 ≤ 2 * g + 2 + n).trans hK)
    obtain ⟨H, hH⟩ := exists_homeomorph_image_branchSet hBn
    obtain ⟨q, hq, hfib⟩ := exists_isBranchedOver_standard g
    have hp : Surjective (H.symm ∘ q) := H.symm.surjective.comp hq.surjective
    have hB : ∀ x, q x ∈ branchSet (2 * g + 1) ↔ H.symm (q x) ∈ B := fun x => by
      rw [← hH, H.image_eq_preimage_symm, mem_preimage]
    -- the map lifts, as it fixes the branch points
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (standard g)
    obtain ⟨a, ha⟩ := hq.surjective (basePoint (2 * g + 1))
    obtain ⟨a', ha'⟩ := hq.surjective (H.symm.trans (ψ.trans H) (q a))
    obtain ⟨f, hf, -⟩ := exists_lift (by omega) hq (g := H.symm.trans (ψ.trans H)) (by
      rw [← hH, ← image_comp]
      exact image_congr fun y hy => by simp [hfix y (hBF hy)]) ha ha'
    -- the punctures
    obtain ⟨R, hRF, hRn⟩ := exists_subset_card_eq ((by omega : n ≤ 2 * g + 2 + n).trans hK)
    have hs := injective_surjInv hp
    have hR : (surjInv hp '' R).Finite := (hF.subset hRF).image _
    let U : Opens (standard g) := ⟨(surjInv hp '' R)ᶜ, hR.isClosed.isOpen_compl⟩
    have hU : (U : Set (standard g))ᶜ = surjInv hp '' R := compl_compl _
    have hn : (U : Set (standard g))ᶜ.ncard = n := by
      rw [hU, ncard_image_of_injective _ hs, hRn]
    obtain ⟨hUp, h, hh⟩ := exists_isPseudoAnosovMap_of_lift hM hπ hF hCF hfix hc hψ
      ((isSimplyBranched_of_isBranchedOver hq).homeomorph_comp H.symm)
      (fun x hx => hBF ((hB x).1 hx)) (ι := Hyperelliptic.standardRot g)
      (fun x y h => (hfib x y).1 (H.symm.injective h)) (f := f) (fun x => by simp [hf]) (U := U)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := not_not.1 hx
        rw [surjInv_eq hp]
        exact hRF hy)
      fun x _ hx => (hB x).2 (hCB hx)
    exact ⟨U, h, hn ▸ hUp, hh⟩

end FurtherTheorems.CurveGraphDiameter

end
