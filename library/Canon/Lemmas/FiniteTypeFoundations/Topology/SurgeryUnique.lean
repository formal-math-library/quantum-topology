/-
The result of surgery rel boundary is unique up to compatible homeomorphism.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable

/-!
# Uniqueness of surgery rel boundary

Two regluings of a space along the same solid tori differ by a homeomorphism: on the images of
the complement of the cores it is forced, and the new solid tori follow, being open by invariance
of domain.  So two results of surgery on a cobordism along the framed link of a clasper are
equivalent cobordisms.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.exists_homeomorph`.
* `FiniteTypeFoundations.Cobordism.IsSurgeryAlong.equivalent`.
-/

open Set Topology Metric Clasper

noncomputable section

namespace FiniteTypeFoundations

variable {ι M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M'']
  {κ : ι → ℝ × ℂ → M} {φ : M → M'} {ν : ι → ℝ × ℂ → M'} {φ' : M → M''} {ν' : ι → ℝ × ℂ → M''}

namespace IsTopologicalRegluing

/-- A point has a preimage which decides its image under a comparison. -/
theorem exists_comparison
    (hκ : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ x (t, w) ∉ GraphClasper.tubeCores κ)
    (h : IsTopologicalRegluing κ φ ν) (h' : IsTopologicalRegluing κ φ' ν') :
    ∃ F : M' → M'', (∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, F (φ p) = φ' p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, F (ν x q) = ν' x q := by
  obtain ⟨hemb, ⟨-, hinj⟩, hcore, hcov, hglue⟩ := h
  obtain ⟨-, ⟨-, hinj'⟩, -, -, hglue'⟩ := h'
  have hφ : InjOn φ (GraphClasper.tubeCores κ)ᶜ := fun p hp p' hp' e =>
    congrArg Subtype.val (hemb.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨p', hp'⟩) e)
  have key : ∀ y : M', ∃ z : M'', (∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, φ p = y → z = φ' p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, ν x q = y → z = ν' x q := by
    intro y
    by_cases hy : ∃ p ∈ (GraphClasper.tubeCores κ)ᶜ, φ p = y
    · obtain ⟨p₀, hp₀, rfl⟩ := hy
      refine ⟨φ' p₀, fun p hp e => by rw [hφ hp hp₀ e], fun x q hq hqe => ?_⟩
      obtain ⟨s, w⟩ := q
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hq.2
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hcore x s ⟨p₀, hp₀, hqe.symm⟩
      have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
      have hp₁ : κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) ∈
          (GraphClasper.tubeCores κ)ᶜ := by
        refine hκ x _ _ ?_ (hn.trans_lt hw1)
        rw [← norm_pos_iff, hn]
        exact norm_pos_iff.2 hw0
      have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, hw1⟩
      have e1 := hglue x w.arg (-s) ‖w‖ hr
      have e2 := hglue' x w.arg (-s) ‖w‖ hr
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e1 e2
      rw [← e2, hφ hp₁ hp₀ (e1.trans hqe)]
    · rcases hcov.ge (mem_univ y) with ⟨p, hp, rfl⟩ | hy'
      · exact absurd ⟨p, hp, rfl⟩ hy
      · obtain ⟨x₀, q₀, hq₀, rfl⟩ := mem_iUnion.1 hy'
        refine ⟨ν' x₀ q₀, fun p hp e => absurd ⟨p, hp, e⟩ hy, fun x q hq hqe => ?_⟩
        obtain ⟨rfl, h2, h3⟩ := (hinj x x₀ q hq q₀ hq₀).1 hqe
        exact ((hinj' x x q hq q₀ hq₀).2 ⟨rfl, h2, h3⟩).symm
  choose F hF hF' using key
  exact ⟨F, fun p hp => hF (φ p) p hp rfl, fun x q hq => hF' (ν x q) x q hq rfl⟩

/-- The comparison is continuous. -/
theorem continuous_comparison (hM' : TopManifold.IsTopologicalManifold 3 M')
    (h : IsTopologicalRegluing κ φ ν) (h' : IsTopologicalRegluing κ φ' ν') {F : M' → M''}
    (hF : ∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, F (φ p) = φ' p)
    (hF' : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, F (ν x q) = ν' x q) : Continuous F := by
  obtain ⟨hemb, ⟨hc, hinj⟩, -, hcov, -⟩ := h
  obtain ⟨hemb', ⟨hc', -⟩, -, -, -⟩ := h'
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases hcov.ge (mem_univ y) with ⟨p, hp, rfl⟩ | hy
  · rw [ContinuousAt, ← show Filter.map ((GraphClasper.tubeCores κ)ᶜ.domRestrict φ) (𝓝 ⟨p, hp⟩) = 𝓝 (φ p)
      from hemb.map_nhds_eq ⟨p, hp⟩, Filter.tendsto_map'_iff, hF p hp]
    exact (hemb'.continuous.tendsto ⟨p, hp⟩).congr' (.of_forall fun a => (hF a.1 a.2).symm)
  · obtain ⟨x, ⟨t, w⟩, hq, rfl⟩ := mem_iUnion.1 hy
    let D : Set (ℝ × ℂ) := Ioo (t - Real.pi) (t + Real.pi) ×ˢ ball (0 : ℂ) 1
    have hD : IsOpen D := isOpen_Ioo.prod isOpen_ball
    have hsub : D ⊆ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun a ha => ⟨trivial, ha.2⟩
    have hνi : Function.Injective (D.domRestrict (ν x)) := by
      rintro ⟨⟨s, v⟩, hs, hv⟩ ⟨⟨s', v'⟩, hs', hv'⟩ e
      obtain ⟨-, h2, h3⟩ := (hinj x x (s, v) ⟨trivial, hv⟩ (s', v') ⟨trivial, hv'⟩).1 e
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
      have hk' : s - s' = k * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simp at this
        linarith
      have hlt : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rw [← hk', abs_lt]
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
      have hk0 : |k| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
        exact_mod_cast (mul_lt_iff_lt_one_left (by positivity)).1 hlt
      rw [Int.abs_lt_one_iff.1 hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk'
      exact Subtype.ext (Prod.ext hk' h2)
    have hchart : ∀ a : D, ∃ e : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 3)), a ∈ e.source :=
      fun a => by
      have : Nonempty D := ⟨a⟩
      exact ⟨(hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).transHomeomorph
        (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 3))
          (by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
            finrank_euclideanSpace_fin])).toHomeomorph,
        trivial⟩
    have hνo := (isOpenEmbedding_interior_of_injective hM' hchart
      ((hc x).1.mono hsub).domRestrict hνi).1
    have hmem : (t, w) ∈ D :=
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hq.2⟩
    rw [ContinuousAt, ← show Filter.map (D.domRestrict (ν x)) (𝓝 ⟨(t, w), hmem⟩) = 𝓝 (ν x (t, w))
      from hνo.map_nhds_eq ⟨(t, w), hmem⟩, Filter.tendsto_map'_iff, hF' x _ hq]
    exact ((((hc' x).1.mono hsub).domRestrict).tendsto ⟨(t, w), hmem⟩).congr'
      (.of_forall fun a => (hF' x a.1 (hsub a.2)).symm)

/-- **Two regluings along the same solid tori differ by a homeomorphism.** -/
theorem exists_homeomorph (hM' : TopManifold.IsTopologicalManifold 3 M')
    (hM'' : TopManifold.IsTopologicalManifold 3 M'')
    (hκ : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ x (t, w) ∉ GraphClasper.tubeCores κ)
    (h : IsTopologicalRegluing κ φ ν) (h' : IsTopologicalRegluing κ φ' ν') :
    ∃ F : M' ≃ₜ M'', ∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, F (φ p) = φ' p := by
  obtain ⟨F, hF, hFν⟩ := exists_comparison hκ h h'
  obtain ⟨G, hG, hGν⟩ := exists_comparison hκ h' h
  have hinv : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {α : M → A}
      {β : M → B} {μ : ι → ℝ × ℂ → A} {ρ : ι → ℝ × ℂ → B} (_ : IsTopologicalRegluing κ α μ)
      (u : A → B) (v : B → A), (∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, u (α p) = β p) →
      (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, u (μ x q) = ρ x q) →
      (∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, v (β p) = α p) →
      (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, v (ρ x q) = μ x q) → ∀ a, v (u a) = a := by
    intro A B _ _ α β μ ρ hα u v hu huν hv hvν a
    rcases hα.2.2.2.1.ge (mem_univ a) with ⟨p, hp, rfl⟩ | ha
    · rw [hu p hp, hv p hp]
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 ha
      rw [huν x q hq, hvν x q hq]
  exact ⟨{ toFun := F
           invFun := G
           left_inv := hinv h F G hF hFν hG hGν
           right_inv := hinv h' G F hG hGν hF hFν
           continuous_toFun := continuous_comparison hM' h h' hF hFν
           continuous_invFun := continuous_comparison hM'' h' h hG hGν }, hF⟩

end IsTopologicalRegluing

/-- **The result of surgery along framed solid tori is unique up to equivalence.** -/
theorem Cobordism.IsSurgeryAlong.equivalent_of_isFramedTubes {g f : ℕ} {M N N' : Cobordism g f}
    {P : M.InteriorPiece} {ι : Type} {κ : ι → ℝ × ℂ → P.space.carrier}
    (hκ : IsFramedTubes P.space.orientation κ)
    (h : M.IsSurgeryAlong P κ N) (h' : M.IsSurgeryAlong P κ N') : N.Equivalent N' := by
  obtain ⟨-, -, φ, ν, hφ, hm⟩ := h
  obtain ⟨-, -, φ', ν', hφ', hm'⟩ := h'
  have hP : Function.Injective P.map := P.isOrientedPiece.1.injective
  have hcores : GraphClasper.tubeCores (fun i => P.map ∘ κ i) = P.map '' GraphClasper.tubeCores κ :=
    GraphClasper.tubeCores_comp κ P.map
  obtain ⟨F, hF⟩ := hφ.exists_homeomorph N.isTopologicalManifold N'.isTopologicalManifold
    (fun x t w hw0 hw1 hmem => by
      rw [hcores] at hmem
      obtain ⟨y, s, he⟩ : ∃ y s, κ y (s, 0) = κ x (t, w) := by
        simpa [GraphClasper.tubeCores] using hP.mem_set_image.1 hmem
      exact hw0 (((hκ.2.2.2 y x _ ⟨trivial, by simp⟩ _
        ⟨trivial, mem_closedBall_zero_iff.2 hw1.le⟩).1 he).2.1).symm) hφ'
  refine Cobordism.equivalent_of_homeomorph F fun p => ?_
  have hp : M.param p ∈ (GraphClasper.tubeCores fun i => P.map ∘ κ i)ᶜ := fun hmem => by
    rw [hcores] at hmem
    obtain ⟨w, -, hw⟩ := hmem
    obtain ⟨-, h, -⟩ := P.isOrientedPiece.2 w
    have hb : M.param p ∈ TopManifold.manifoldBoundary 3 M.carrier :=
      M.range_param ▸ mem_range_self p
    exact h (hw ▸ hb)
  rw [← hm p, hF _ hp, hm' p]

/-- **The result of surgery along a clasper is unique up to equivalence.** -/
theorem Cobordism.IsSurgeryAlong.equivalent {g f : ℕ} {M N N' : Cobordism g f}
    {P : M.InteriorPiece} {γ : Set P.space.carrier}
    {G : GraphClasper P.space.orientation γ} {U : Set P.space.carrier}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} (hκ : G.IsSurgeryTube U κ)
    (h : M.IsSurgeryAlong P κ N) (h' : M.IsSurgeryAlong P κ N') : N.Equivalent N' :=
  h.equivalent_of_isFramedTubes hκ.isFramedTubes h'

end FiniteTypeFoundations
