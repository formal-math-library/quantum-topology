/-
Cutting a set at a level near which it is a product.
-/
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace

/-!
# Cutting at a level

Let a subset of `E × ℝ` be a product with an interval near a level.  Its Euler characteristic is the
sum of those of the parts above and below the level, minus the one of the part on the level.

## Main results

* `BarNatan.Underlying.exists_isHomologyFinite_cut`, `BarNatan.Underlying.eulerCharacteristic_cut`
-/

open Set AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set (E × ℝ)} {c ε : ℝ}
  (h : ∀ z t, |t - c| < ε → ((z, t) ∈ V ↔ (z, c) ∈ V))
include h

/-- The levels near the level `c` may be pushed onto it. -/
theorem nonempty_homotopyEquiv_of_levels {J J' : Set ℝ} {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hJ : J.OrdConnected) (hJJ : J' ⊆ J) (hρJ : MapsTo ρ J J') (hρ' : ∀ t ∈ J', ρ t = t)
    (hc : ∀ t ∈ J, ρ t = t ∨ |t - c| < ε ∧ ρ t = c) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(V ∩ Prod.snd ⁻¹' J) ↥(V ∩ Prod.snd ⁻¹' J')) := by
  refine Geometry.SimplicialComplex.nonempty_homotopyEquiv_of_segment
    (r := fun p => (p.1, ρ p.2)) (g := id) (by fun_prop) continuousOn_id
    (fun p hp => ⟨?_, hρJ hp.2⟩)
    (fun p hp => ⟨hp.1, hJJ hp.2⟩) (fun p hp q hq => ?_) fun p hp => Prod.ext rfl (hρ' _ hp.2)
  · rcases hc _ hp.2 with h' | ⟨h', h''⟩
    · exact mem_of_eq_of_mem (congrArg (Prod.mk p.1) h') hp.1
    · exact mem_of_eq_of_mem (congrArg (Prod.mk p.1) h'') ((h p.1 p.2 h').1 hp.1)
  · have hq1 : q.1 = p.1 ∧ q.2 ∈ segment ℝ p.2 (ρ p.2) := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
      exact ⟨by simp [← add_smul, hab], a, b, ha, hb, hab, rfl⟩
    rw [segment_eq_uIcc] at hq1
    refine ⟨?_, hJ.uIcc_subset hp.2 (hJJ (hρJ hp.2)) hq1.2⟩
    rcases hc _ hp.2 with h' | ⟨h', h''⟩
    · rw [h', uIcc_self] at hq1
      exact mem_of_eq_of_mem (Prod.ext hq1.1 hq1.2) hp.1
    · rw [h''] at hq1
      have h1 := abs_sub_right_of_mem_uIcc hq1.2
      refine mem_of_eq_of_mem (show q = (p.1, q.2) from Prod.ext hq1.1 rfl)
        ((h p.1 q.2 ?_).2 ((h p.1 p.2 h').1 hp.1))
      rw [abs_sub_comm]
      exact h1.trans_lt (by rwa [abs_sub_comm])

/-- **Cutting at a level.**  If the part above the level, the part below it and the part on it have
homology of finite type, so has the whole set, and its Euler characteristic is the sum of those of
the parts above and below, minus the one of the part on the level. -/
theorem exists_isHomologyFinite_cut (hε : 0 < ε)
    (h₁ : ∃ N, IsHomologyFinite ↥(V ∩ Prod.snd ⁻¹' Ici c) N)
    (h₂ : ∃ N, IsHomologyFinite ↥(V ∩ Prod.snd ⁻¹' Iic c) N)
    (h₃ : ∃ N, IsHomologyFinite ↥(V ∩ Prod.snd ⁻¹' {c}) N) :
    (∃ N, IsHomologyFinite V N) ∧
      eulerCharacteristic V = eulerCharacteristic ↥(V ∩ Prod.snd ⁻¹' Ici c) +
        eulerCharacteristic ↥(V ∩ Prod.snd ⁻¹' Iic c) -
          eulerCharacteristic ↥(V ∩ Prod.snd ⁻¹' {c}) := by
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_of_levels h (J := Ioi (c - ε)) (J' := Ici c) (ρ := max c)
    (by fun_prop) ordConnected_Ioi (fun t ht => lt_of_lt_of_le (sub_lt_self c hε) ht)
    (fun t _ => le_max_left c t) (fun t ht => max_eq_right ht) fun t ht => by
      rcases le_total c t with h' | h'
      · exact Or.inl (max_eq_right h')
      · exact Or.inr ⟨abs_lt.2 ⟨by linarith [mem_Ioi.1 ht], by linarith⟩, max_eq_left h'⟩
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_of_levels h (J := Iio (c + ε)) (J' := Iic c) (ρ := min c)
    (by fun_prop) ordConnected_Iio (fun t ht => lt_of_le_of_lt ht (lt_add_of_pos_right c hε))
    (fun t _ => min_le_left c t) (fun t ht => min_eq_right ht) fun t ht => by
      rcases le_total t c with h' | h'
      · exact Or.inl (min_eq_right h')
      · exact Or.inr ⟨abs_lt.2 ⟨by linarith, by linarith [mem_Iio.1 ht]⟩, min_eq_left h'⟩
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_of_levels h (J := Ioo (c - ε) (c + ε)) (J' := {c})
    (ρ := fun _ => c) (by fun_prop) ordConnected_Ioo
    (fun t ht => by rw [mem_singleton_iff.1 ht]; constructor <;> linarith)
    (fun t _ => rfl) (fun t ht => (mem_singleton_iff.1 ht).symm) fun t ht =>
      Or.inr ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have e : ∀ J : Set ℝ, Nonempty (↥((fun p : V => (p : E × ℝ).2) ⁻¹' J) ≃ₜ
      ↥(V ∩ Prod.snd ⁻¹' J)) := fun J =>
    ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (.setCongr (Subtype.image_preimage_coe V (Prod.snd ⁻¹' J)))⟩
  obtain ⟨f₁⟩ := e (Ioi (c - ε))
  obtain ⟨f₂⟩ := e (Iio (c + ε))
  obtain ⟨f₃⟩ := e (Ioo (c - ε) (c + ε))
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  obtain ⟨N₃, h₃⟩ := h₃
  set N := max N₁ (max N₂ N₃)
  have hcov := IsHomologyFinite.of_cover (N := N) ((fun p : V => (p : E × ℝ).2) ⁻¹' Ioi (c - ε))
    ((fun p : V => (p : E × ℝ).2) ⁻¹' Iio (c + ε)) ?_
    (((h₁.mono (le_max_left _ _)).of_homotopyEquiv e₁).of_homeomorph f₁.symm)
    (((h₂.mono ((le_max_left _ _).trans (le_max_right _ _))).of_homotopyEquiv e₂).of_homeomorph
      f₂.symm)
    (((h₃.mono ((le_max_right _ _).trans (le_max_right _ _))).of_homotopyEquiv e₃).of_homeomorph
      f₃.symm)
  · refine ⟨⟨_, hcov.1⟩, ?_⟩
    rw [hcov.2, eulerCharacteristic_eq_of_homeomorph f₁, eulerCharacteristic_eq_of_homeomorph f₂,
      eulerCharacteristic_eq_of_homotopyEquiv e₁, eulerCharacteristic_eq_of_homotopyEquiv e₂,
      ← eulerCharacteristic_eq_of_homotopyEquiv e₃, ← eulerCharacteristic_eq_of_homeomorph f₃]
    rfl
  · have hcont : Continuous fun p : V => (p : E × ℝ).2 := by fun_prop
    rw [(isOpen_Ioi.preimage hcont).interior_eq, (isOpen_Iio.preimage hcont).interior_eq]
    refine eq_univ_of_forall fun p => ?_
    rcases le_total c (p : E × ℝ).2 with h' | h'
    · exact Or.inl (lt_of_lt_of_le (sub_lt_self c hε) h')
    · exact Or.inr (lt_of_le_of_lt h' (lt_add_of_pos_right c hε))

/-- The Euler characteristic of a set that is cut at a level. -/
theorem eulerCharacteristic_cut (hε : 0 < ε)
    (h₁ : ∃ N, IsHomologyFinite ↥(V ∩ Prod.snd ⁻¹' Ici c) N)
    (h₂ : ∃ N, IsHomologyFinite ↥(V ∩ Prod.snd ⁻¹' Iic c) N)
    (h₃ : ∃ N, IsHomologyFinite ↥(V ∩ Prod.snd ⁻¹' {c}) N) :
    eulerCharacteristic V = eulerCharacteristic ↥(V ∩ Prod.snd ⁻¹' Ici c) +
      eulerCharacteristic ↥(V ∩ Prod.snd ⁻¹' Iic c) -
        eulerCharacteristic ↥(V ∩ Prod.snd ⁻¹' {c}) :=
  (exists_isHomologyFinite_cut h hε h₁ h₂ h₃).2

end BarNatan.Underlying

end
