import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration.Sanity

open MeasureTheory Topology MulOpposite
open scoped Manifold
namespace InstantonFloer.Sanity
open InstantonFloer
variable {Y : Type} [TopologicalSpace Y]

theorem IsNonIntegralSurface.odd_ncard_inter {K S : Set Y} {P : SingularBundleData Y K}
    (h : IsNonIntegralSurface P S) (hSK : (S ∩ K).Nonempty) : Odd (S ∩ K).ncard := by
  obtain ⟨F, hT, hF⟩ := h
  have hinter : S ∩ K = Subtype.val '' (F : Set S) := by
    obtain ⟨-, -, -, c, -, hc0, hcK⟩ := hT
    ext y
    constructor
    · rintro ⟨hyS, hyK⟩
      have : ((⟨y, hyS⟩ : S), (0 : ℝ)) ∈ c ⁻¹' K := by
        rw [Set.mem_preimage, hc0]; exact hyK
      rw [hcK] at this
      exact ⟨_, this.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, ?_⟩
      have : (x, (0 : ℝ)) ∈ c ⁻¹' K := hcK ▸ ⟨hx, trivial⟩
      rw [Set.mem_preimage, hc0] at this
      exact this
  rw [hinter] at hSK ⊢
  rcases hF with ⟨rfl, -⟩ | hodd
  · simp at hSK
  · rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

theorem isNonIntegralSurface_of_odd_ncard_inter {K S : Set Y} (P : SingularBundleData Y K)
    {F : Finset S} (hT : IsTransverseSurface K S F) (hodd : Odd (S ∩ K).ncard) :
    IsNonIntegralSurface P S := by
  have hinter : S ∩ K = Subtype.val '' (F : Set S) := by
    obtain ⟨-, -, -, c, -, hc0, hcK⟩ := hT
    ext y
    constructor
    · rintro ⟨hyS, hyK⟩
      have : ((⟨y, hyS⟩ : S), (0 : ℝ)) ∈ c ⁻¹' K := by
        rw [Set.mem_preimage, hc0]; exact hyK
      rw [hcK] at this
      exact ⟨_, this.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.2, ?_⟩
      have : (x, (0 : ℝ)) ∈ c ⁻¹' K := hcK ▸ ⟨hx, trivial⟩
      rw [Set.mem_preimage, hc0] at this
      exact this
  refine ⟨F, hT, Or.inr ?_⟩
  rwa [hinter, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset] at hodd

theorem isNonIntegralSurface_iff_of_connected {K S : Set Y} (P : SingularBundleData Y K)
    [ConnectedSpace S] :
    IsNonIntegralSurface P S ↔ ∃ F, IsTransverseSurface K S F ∧
      ((F = ∅ ∧ ¬ ∃ σ : S → P.bundle.E, Continuous σ ∧
          ∀ x, (P.bundle.proj (σ x)).proj = (x : Y)) ∨ Odd F.card) := by
  have hpar : ∀ (p : ConnectedComponents S → Prop) (c : ConnectedComponents S),
      Odd {d | p d}.ncard ↔ p c := by
    intro p c
    by_cases hc : p c
    · have hs : {d | p d} = {c} :=
        Set.eq_singleton_iff_unique_mem.2 ⟨hc, fun d _ => Subsingleton.elim d c⟩
      simp [hs, hc]
    · have hs : {d | p d} = ∅ :=
        Set.eq_empty_of_forall_notMem fun d hd => hc (Subsingleton.elim d c ▸ hd)
      simp [hs, hc]
  have hsec : ∀ c : ConnectedComponents S, (∃ σ : ConnectedComponents.mk ⁻¹' {c} → P.bundle.E,
      Continuous σ ∧ ∀ x, (P.bundle.proj (σ x)).proj = (x.1 : Y)) ↔
      ∃ σ : S → P.bundle.E, Continuous σ ∧ ∀ x, (P.bundle.proj (σ x)).proj = (x : Y) := by
    intro c
    have hmem : ∀ x : S, x ∈ ConnectedComponents.mk ⁻¹' {c} := fun x => Subsingleton.elim _ _
    constructor
    · rintro ⟨σ, hσ, hp⟩
      exact ⟨fun x => σ ⟨x, hmem x⟩, hσ.comp (continuous_id.subtype_mk _), fun x => hp _⟩
    · rintro ⟨σ, hσ, hp⟩
      exact ⟨fun x => σ x.1, hσ.comp continuous_subtype_val, fun x => hp _⟩
  obtain ⟨x0⟩ : Nonempty S := inferInstance
  refine exists_congr fun F => and_congr_right fun _ =>
    or_congr_left (and_congr_right fun _ => ?_)
  exact (hpar _ (ConnectedComponents.mk x0)).trans (not_congr (hsec _))

end InstantonFloer.Sanity
