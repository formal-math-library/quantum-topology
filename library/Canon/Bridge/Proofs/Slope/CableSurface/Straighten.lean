import Canon.Other.Proofs.Knot.SurfaceRatio
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.StraightPiece

/-!
# Straightening a surface that need not be connected

A two-sided surface, injective on fundamental groups and boundary π₁-injective, whose boundary
circles have slope `r`, is moved into the exterior of any other tube about the same knot so that
its boundary is a family of parallel graphs of slope `r` with vertical product neighbourhood. The
surface may have several components, and there are `r.den` times as many graphs as circles.

## Main results

* `Canon.CableSurface.exists_straightened_torus_trace`
* `Canon.CableSurface.exists_lineSurface`
-/

noncomputable section

open Set Topology
open scoped unitInterval Real
open Canon.TorusExamples (expPair continuous_expPair)
open Canon.ConnectedSumSurface

namespace Canon.CableSurface

/-- A two-sided surface whose boundary on a torus, the boundary of the space, consists of circles of
slope `r` has a number `n` such that for every reach below a half an isotopy of the torus
straightens its boundary to `n` graphs a turn. -/
theorem exists_straightened_torus_trace {M : Type*} [TopologicalSpace M] {T : Torus → M}
    (hT : IsEmbedding T) (hM : manifoldBoundary 3 M = range T) {S : Set M} {r : ℚ}
    (hSc : IsClosed S) (hS : IsTopologicalManifoldWithBoundary 2 S) (hne : (T ⁻¹' S).Nonempty)
    (hrep : ∀ x ∈ T ⁻¹' S,
      (Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy (connectedComponentIn (T ⁻¹' S) x))
    {c : S × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c)
    (hc₀ : ∀ x, c (x, ⟨0, by simp⟩) = x) {β : ℝ → ℝ} (hβ : Continuous β)
    (hβp : ∀ u, β (u + 2 * π) = β u + 2 * π * r) :
    ∃ n : ℕ, 0 < n ∧ n = r.den * Nat.card (ConnectedComponents (T ⁻¹' S)) ∧
      ∀ a : ℝ, 0 < a → a < 1 / 2 →
      ∃ (ψ : Torus ≃ₜ Torus) (sp : Torus → ℝ), AreIsotopic (Homeomorph.refl Torus) ψ ∧
        (∀ w, expPair w ∈ ψ '' (T ⁻¹' S) ↔ ∃ k : ℤ, w.2 = β w.1 + k * (2 * π / n)) ∧
        ContinuousOn sp (ψ '' (T ⁻¹' S)) ∧ (∀ z ∈ ψ '' (T ⁻¹' S), |sp z| = 2 * π / n) ∧
        ∀ (y : Torus) (hy : T y ∈ S) (t : Ioo (-1 : ℝ) 1), |(t : ℝ)| ≤ a →
          ∃ z, T z = c (⟨T y, hy⟩, t) ∧
            ψ z = ((ψ y).1, (ψ y).2 * Circle.exp (sp (ψ y) * t)) := by
  classical
  obtain ⟨e, he, he₀, heT⟩ := exists_torus_bicollar hT hM hc hc₀ hS
  have hBc : IsCompact (T ⁻¹' S) := (hSc.preimage hT.continuous).isCompact
  have key : ∀ a : ℝ, 0 < a → a < 1 / 2 → ∃ n : ℕ, 0 < n ∧
      n = r.den * Nat.card (ConnectedComponents (T ⁻¹' S)) ∧
      ∃ (ψ : Torus ≃ₜ Torus) (sp : Torus → ℝ), AreIsotopic (Homeomorph.refl Torus) ψ ∧
        (∀ w, expPair w ∈ ψ '' (T ⁻¹' S) ↔ ∃ k : ℤ, w.2 = β w.1 + k * (2 * π / n)) ∧
        ContinuousOn sp (ψ '' (T ⁻¹' S)) ∧ (∀ z ∈ ψ '' (T ⁻¹' S), |sp z| = 2 * π / n) ∧
        ∀ (y : Torus) (hy : T y ∈ S) (t : Ioo (-1 : ℝ) 1), |(t : ℝ)| ≤ a →
          ∃ z, T z = c (⟨_, hy⟩, t) ∧
            ψ z = ((ψ y).1, (ψ y).2 * Circle.exp (sp (ψ y) * t)) := by
    intro a ha ha'
    obtain ⟨n, hn, hrn, ε, hε, hε1, ψ, hψ, hψB, hψt⟩ := exists_torus_straightening hBc
      hne he he₀ hrep hβ hβp ha ha'
    have hZ : ψ '' (T ⁻¹' S) =
        {z | ∃ w : ℝ × ℝ, expPair w = z ∧ ∃ k : ℤ, w.2 = β w.1 + k * (2 * π / n)} := by
      rw [hψB]
      ext z
      constructor
      · rintro ⟨u, v, rfl, k, hk⟩
        exact ⟨(u, v), rfl, k, by linarith⟩
      · rintro ⟨⟨u, v⟩, rfl, k, hk⟩
        exact ⟨u, v, rfl, k, by simp only at hk; linarith⟩
    refine ⟨n, hn, ?_, ψ, fun z => if hz : ψ.symm z ∈ T ⁻¹' S then
      ε ⟨_, hz⟩ * (2 * π / n) else 0, hψ, fun w => ?_, ?_, ?_, fun y hy t ht => ?_⟩
    · rw [natCard_connectedComponents_congr (ψ.image _), hZ,
        natCard_connectedComponents_lineTrace hβ hβp hn hrn]
    · rw [hZ]
      constructor
      · rintro ⟨⟨u, v⟩, he', k, hk⟩
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst he')
        obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd he')
        obtain ⟨g, hg⟩ := hrn
        have hper : Function.Periodic (fun x => β x - r * x) (2 * π) := fun x => by
          simp only [hβp]; ring
        have hu : β u = β w.1 + m * (2 * π * r) := by
          have := hper.int_mul m w.1
          have hu' : u = w.1 + m * (2 * π) := hm
          rw [← hu'] at this
          linear_combination this + r * hu'
        refine ⟨k + m * r.num * g - l * n, ?_⟩
        have hrq : (r : ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        have hng : (n : ℝ) = r.den * g := by exact_mod_cast hg
        have hnum : ((m * r.num * g : ℤ) : ℝ) * (2 * π / n) = m * (2 * π * r) := by
          push_cast
          field_simp
          rw [hng, ← hrq]
          ring
        replace hl : v = w.2 + l * (2 * π) := hl
        replace hk : v = β u + k * (2 * π / n) := hk
        push_cast at hnum ⊢
        rw [sub_mul, add_mul, hnum, show (l : ℝ) * n * (2 * π / n) = l * (2 * π) by field_simp]
        linarith
      · rintro ⟨k, hk⟩
        exact ⟨w, rfl, k, hk⟩
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have hmem : ∀ z : (ψ '' (T ⁻¹' S)), ψ.symm z ∈ T ⁻¹' S := fun z => by
        obtain ⟨y, hy, hyz⟩ := z.2
        rwa [← hyz, ψ.symm_apply_apply]
      refine ((hε.continuous.comp ((ψ.symm.continuous.comp continuous_subtype_val).subtype_mk
        hmem)).mul (continuous_const (y := 2 * π / (n : ℝ)))).congr fun z => ?_
      rw [domRestrict_apply, dif_pos (hmem z)]
      rfl
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [dif_pos (show ψ.symm (ψ y) ∈ T ⁻¹' S by rwa [ψ.symm_apply_apply]), abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 * π / n by positivity)]
      rcases hε1 ⟨ψ.symm (ψ y), by rwa [ψ.symm_apply_apply]⟩ with h1 | h1 <;>
        rw [h1] <;> norm_num
    · refine ⟨e (⟨y, hy⟩, t), heT _ _, ?_⟩
      rw [hψt _ _ ht]
      dsimp only
      rw [dif_pos (show ψ.symm (ψ y) ∈ T ⁻¹' S by rwa [ψ.symm_apply_apply, mem_preimage])]
      simp only [ψ.symm_apply_apply]
  obtain ⟨n, hn, hcard, -⟩ := key (1 / 4) (by norm_num) (by norm_num)
  refine ⟨n, hn, hcard, fun a ha ha' => ?_⟩
  obtain ⟨n', -, hne', hrest⟩ := key a ha ha'
  obtain rfl : n' = n := hne'.trans hcard.symm
  exact hrest

variable {τ₀ τ : SolidTorus → SphereThree}

/-- A two-sided π₁-injective, boundary π₁-injective surface with boundary slope `r` gives, in the
exterior of any tube about the knot, homeomorphic surfaces with straight boundary lines of any reach
below a half, all with `r.den` times as many lines a turn as the surface has circles. -/
theorem exists_lineSurface (h₀ : IsTube τ₀) (hτ : IsTube τ)
    (ho₀ : IsOrientationPreservingTube τ₀) (ho : IsOrientationPreservingTube τ)
    (hf₀ : IsSeifertFramed τ₀) (hf : IsSeifertFramed τ)
    (hK : tubeCore τ = tubeCore τ₀) {S : Set (knotExterior τ₀)} {r : ℚ}
    (hS : IsProperlyEmbeddedSurface S) (h2 : IsTwoSided S) (hinj : IsPi1Injective S)
    (hb : IsBoundaryPi1Injective S) (hne : (h₀.isTubeFamily.boundaryTorus () ⁻¹' S).Nonempty)
    (hrep : ∀ x ∈ h₀.isTubeFamily.boundaryTorus () ⁻¹' S,
      (Slope.ofRat (r : OnePoint ℚ)).IsRepresentedBy
        (connectedComponentIn (h₀.isTubeFamily.boundaryTorus () ⁻¹' S) x))
    (β : C(ℝ, ℝ)) (hβp : ∀ u, β (u + 2 * π) = β u + 2 * π * r) :
    ∃ n : ℕ, 0 < n ∧ n = r.den * numBoundaryCircles h₀ S ∧ ∀ a : ℝ, 0 < a → a < 1 / 2 →
      ∃ P : LineSurface (knotExterior τ),
        (∀ z, P.torus z = hτ.isTubeFamily.boundaryTorus () z) ∧ P.shape = β ∧ P.slope = r ∧
          P.num = n ∧ a ≤ P.reach ∧
          (∀ z ∈ P.torus ⁻¹' P.carrier, |P.speed z| = 2 * π / n) ∧
          Nonempty (S ≃ₜ P.carrier) ∧
          IsTopologicalManifoldWithBoundary 2 P.carrier ∧ IsPi1Injective P.carrier ∧
          P.IsBoundaryInjective := by
  obtain ⟨e, ψ₀, hψ₀, he⟩ :=
    exists_homeomorph_knotExterior h₀ hτ ho₀ ho hf₀ hf hK
  have hpre₀ : hτ.isTubeFamily.boundaryTorus () ⁻¹' (e '' S) =
      ψ₀ '' (h₀.isTubeFamily.boundaryTorus () ⁻¹' S) := by
    ext u
    obtain ⟨t, rfl⟩ := ψ₀.surjective u
    rw [mem_preimage, he, e.injective.mem_set_image, ψ₀.injective.mem_set_image, mem_preimage]
  have hS' := hS.image e
  obtain ⟨c, hc, hc₀⟩ := h2.image e
  have hTe := StateSurface.isEmbedding_boundaryTorus hτ
  have hM := hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨n, hn, hcard, hstr⟩ := exists_straightened_torus_trace (r := r) hTe hM hS'.isClosed
    hS'.isSurface (hpre₀ ▸ hne.image _) (by
      rw [hpre₀]
      rintro _ ⟨t, ht, rfl⟩
      rw [← ψ₀.image_connectedComponentIn ht]
      exact hψ₀ _ _ (hrep t ht)) hc hc₀ β.continuous hβp
  refine ⟨n, hn, ?_, fun a ha ha' => ?_⟩
  · rw [hcard, numBoundaryCircles, hpre₀, ← natCard_connectedComponents_congr (ψ₀.image _)]
  obtain ⟨ψ, sp, hψ, hmem, hspc, hspn, hspt⟩ := hstr a ha ha'
  obtain ⟨H, hH⟩ := exists_exteriorHomeomorph_of_areIsotopic hτ hψ
  set T := hτ.isTubeFamily.boundaryTorus ()
  set C := H '' (e '' S) with hC
  have hpre : T ⁻¹' C = ψ '' (T ⁻¹' (e '' S)) := by
    ext z
    obtain ⟨y, rfl⟩ := ψ.surjective z
    rw [mem_preimage, ← hH, hC, H.injective.mem_set_image, ψ.injective.mem_set_image, mem_preimage]
  have hP := hS'.image H
  have hinv : ∀ x : C, H.symm (x : knotExterior τ) ∈ e '' S := fun x => by
    obtain ⟨y, hy, hyx⟩ := x.2
    rwa [← hyx, H.symm_apply_apply]
  let g : C × Ioo (-1 : ℝ) 1 → (e '' S : Set (knotExterior τ)) × Ioo (-1 : ℝ) 1 :=
    fun p => (⟨H.symm p.1, hinv p.1⟩, p.2)
  have hg : IsOpenEmbedding g :=
    (((H.image (e '' S)).symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding : _)
  refine ⟨{
    torus := ⟨T, hTe.continuous⟩
    isEmbedding_torus := hTe
    carrier := C
    isCompact_carrier :=
      have : CompactSpace (knotExterior τ) :=
        isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
      hP.isClosed.isCompact
    width := H ∘ c ∘ g
    isOpenEmbedding_width := H.isOpenEmbedding.comp (hc.comp hg)
    width_zero := fun x => by
      show H (c (⟨H.symm x, hinv x⟩, ⟨0, _⟩)) = x
      rw [hc₀]
      exact H.apply_symm_apply _
    shape := β
    slope := r
    shape_add := fun u => by rw [hβp]
    num := n
    num_pos := hn
    mem_iff := fun w => by
      show expPair w ∈ T ⁻¹' C ↔ _
      rw [hpre]
      exact hmem w
    speed := sp
    continuousOn_speed := by
      show ContinuousOn sp (T ⁻¹' C)
      rwa [hpre]
    speed_ne_zero := fun z hz h0 => by
      have := hspn z (hpre ▸ hz :)
      rw [h0, abs_zero] at this
      exact absurd this.symm (ne_of_gt (by positivity))
    reach := a
    reach_pos := ha
    width_torus := fun z hz t ht => by
      obtain ⟨y, hy, rfl⟩ : z ∈ ψ '' (T ⁻¹' (e '' S)) := hpre ▸ hz
      obtain ⟨u, hu, hu'⟩ := hspt y hy t ht.le
      show H (c (⟨H.symm (T (ψ y)), _⟩, t)) = T _
      simp only [← hH, H.symm_apply_apply]
      rw [← hu, hH, hu'] },
    fun _ => rfl, rfl, rfl, rfl, le_rfl, fun z hz => hspn z (hpre ▸ hz :),
    ⟨(e.image S).trans (H.image _)⟩, hP.isSurface, (hinj.image e).image H, ?_⟩
  intro p q α β' hβ' hαβ
  have hbd : ∀ x : C, (x : knotExterior τ) ∈ range T ↔ x ∈ manifoldBoundary 2 C := fun x => by
    rw [← hM]
    exact hP.isLocallyBicollared.mem_manifoldBoundary_iff hP.isSurface x
  obtain ⟨δ, hδ, hαδ⟩ := (hb.image e).image H p q ((hbd p).1 (β'.source ▸ hβ' 0))
    ((hbd q).1 (β'.target ▸ hβ' 1)) α ⟨β', fun t => hM ▸ hβ' t, hαβ⟩
  exact ⟨δ, fun t => (hbd (δ t)).2 (hδ t), hαδ⟩

end Canon.CableSurface

end
