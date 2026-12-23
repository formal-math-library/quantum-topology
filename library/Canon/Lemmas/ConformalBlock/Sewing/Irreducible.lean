/-
The contragredient of an irreducible highest weight module is irreducible.
-/
import Canon.Lemmas.ConformalBlock.Sewing.EnergyGrading

/-!
# Irreducible highest weight modules and their contragredients

Let smooth currents act irreducibly on a module with a vector `v` killed by the positive modes, an
eigenvector of an energy operator, in a finitely generated subspace stable under the zero modes.
Then the module is graded by the energy with finite-dimensional levels, the level `0` is simple
under the zero modes, every vector killed by the positive modes has level `0`, and the
contragredient is irreducible too.

## Main results

* `LieAlgebra.Currents.exists_irreducible_grading`.
* `LieAlgebra.Currents.Grading.contragredient_irreducible`.
-/

open Module Submodule

noncomputable section

namespace LieAlgebra.Currents

variable {k g M : Type*} [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]
  {κ : LinearMap.BilinForm k g} {ℓ : k} (J : Currents κ ℓ M)

/-- The vectors killed by all positive modes. -/
def singularVectors : Submodule k M :=
  ⨅ (m : ℤ) (_ : 0 < m) (x : g), LinearMap.ker (J.mode m x)

variable {J}

/-- Membership among the vectors killed by the positive modes. -/
theorem mem_singularVectors {w : M} :
    w ∈ J.singularVectors ↔ ∀ m, 0 < m → ∀ x, J.mode m x w = 0 := by
  simp [singularVectors, Submodule.mem_iInf]

/-- The zero modes keep the singular vectors. -/
theorem mode_zero_mem_singularVectors (x : g) {w : M} (hw : w ∈ J.singularVectors) :
    J.mode 0 x w ∈ J.singularVectors := by
  rw [mem_singularVectors] at hw ⊢
  intro m hm y
  rw [← Module.End.mul_apply, J.mode_mul, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.mul_apply, hw m hm y, map_zero, add_zero m, hw m hm ⁅y, x⁆,
    if_neg hm.ne']
  simp

/-- The zero modes keep the eigenspaces of an energy. -/
theorem mode_zero_mem_eigenspace {L : Module.End k M}
    (hL : ∀ m x, L * J.mode m x - J.mode m x * L = (-(m : k)) • J.mode m x) (x : g) {Δ : k} {w : M}
    (hw : w ∈ L.eigenspace Δ) : J.mode 0 x w ∈ L.eigenspace Δ := by
  rw [Module.End.mem_eigenspace_iff] at hw ⊢
  have h := LinearMap.congr_fun (hL 0 x) w
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hw, map_smul] at h
  simpa [sub_eq_zero] using h

/-- A subspace of singular vectors of one energy, stable under the zero modes, generates a
submodule inside the energies above it; for an irreducible module it is zero or its levels
span. -/
theorem iSup_energyLevel_of_irreducible
    (hirr : ∀ S : Submodule k M, (∀ m x, ∀ w ∈ S, J.mode m x w ∈ S) → S = ⊥ ∨ S = ⊤)
    {U : Submodule k M} (hU : U ≤ J.singularVectors) (hUz : ∀ x, ∀ w ∈ U, J.mode 0 x w ∈ U)
    (hne : U ≠ ⊥) : ⨆ d, J.energyLevel U d = ⊤ :=
  (hirr _ fun m x _ hw => mode_mem_iSup_energyLevel
    (fun m hm x _ hw => mem_singularVectors.1 (hU hw) m hm x) hUz m x hw).resolve_left
    fun hbot => hne <| eq_bot_iff.2 <| hbot ▸ (energyLevel_zero (J := J) (V := U)).ge.trans
      (le_iSup (fun d => J.energyLevel U d) 0)

/-- An eigenvector of an eigenvalue below all those of a spanning family of levels is zero. -/
theorem eq_zero_of_mem_eigenspace {L : Module.End k M} {U : Submodule k M} {Δ μ : k}
    (hL : ∀ m x, L * J.mode m x - J.mode m x * L = (-(m : k)) • J.mode m x)
    (hU : ∀ w ∈ U, L w = Δ • w) (htop : ⨆ d, J.energyLevel U d = ⊤)
    (hμ : ∀ d : ℕ, μ ≠ Δ + d) {w : M} (hw : w ∈ L.eigenspace μ) : w = 0 := by
  refine (mem_bot k).1 ?_
  rw [← ((Module.End.eigenspaces_iSupIndep L) μ).eq_bot]
  refine ⟨hw, (htop.ge.trans (iSup_le fun d => ?_)) mem_top⟩
  exact le_iSup₂_of_le (Δ + (d : k)) (hμ d).symm (energyLevel_le_eigenspace hL hU d)

variable [CharZero k]

/-- **An irreducible highest weight module is graded by its energy**: finite-dimensional levels,
the level `0` contains `v` and is simple under the zero modes, every singular vector has level
`0`, and higher levels are spanned by images of the negative modes. -/
theorem exists_irreducible_grading [Module.Finite k g] {L : Module.End k M} {Δ : k} {v : M}
    (hv : v ≠ 0) (hL : ∀ m x, L * J.mode m x - J.mode m x * L = (-(m : k)) • J.mode m x)
    (hLv : L v = Δ • v) (hkill : ∀ m, 0 < m → ∀ x, J.mode m x v = 0)
    (hstable : ∃ V : Submodule k M, V.FG ∧ v ∈ V ∧ ∀ x, ∀ w ∈ V, J.mode 0 x w ∈ V)
    (hirr : ∀ S : Submodule k M, (∀ m x, ∀ w ∈ S, J.mode m x w ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ G : J.Grading, v ∈ G.level 0 ∧ (∀ d, (G.level d).FG) ∧
      (∀ d, ∀ w ∈ G.level d, L w = (Δ + d) • w) ∧
      (G.level 0 = J.singularVectors) ∧
      (∀ U ≤ G.level 0, (∀ x, ∀ w ∈ U, J.mode 0 x w ∈ U) → U = ⊥ ∨ U = G.level 0) ∧
      ∀ d, 0 < d → G.level d ≤
        ⨆ (n : ℤ) (_ : 0 < n), Submodule.map₂ (J.mode (-n)) ⊤ (G.level (d - n)) := by
  obtain ⟨V₁, hV₁, hv₁, hV₁z⟩ := hstable
  set V := V₁ ⊓ J.singularVectors ⊓ L.eigenspace Δ
  have hvV : v ∈ V :=
    ⟨⟨hv₁, mem_singularVectors.2 hkill⟩, Module.End.mem_eigenspace_iff.2 hLv⟩
  have hVz : ∀ x, ∀ w ∈ V, J.mode 0 x w ∈ V := fun x w hw =>
    ⟨⟨hV₁z x w hw.1.1, mode_zero_mem_singularVectors x hw.1.2⟩,
      mode_zero_mem_eigenspace hL x hw.2⟩
  have hVE : ∀ w ∈ V, L w = Δ • w := fun w hw => Module.End.mem_eigenspace_iff.1 hw.2
  have hVfg : V.FG := by
    have : Module.Finite k V₁ := Module.Finite.iff_fg.2 hV₁
    exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le
      (inf_le_left.trans inf_le_left : V ≤ V₁))
  have hVne : V ≠ ⊥ := fun h => hv ((mem_bot k).1 (h ▸ hvV))
  obtain ⟨G, hlev, hG0, hfg, heig, hspan⟩ := exists_grading hL hVE hVfg
    (fun m hm x w hw => mem_singularVectors.1 hw.1.2 m hm x) hVz fun S hVS hS =>
      (hirr S hS).resolve_left fun hbot => hVne (eq_bot_iff.2 (hbot ▸ hVS))
  have hsimple : ∀ U ≤ G.level 0, (∀ x, ∀ w ∈ U, J.mode 0 x w ∈ U) → U = ⊥ ∨ U = G.level 0 := by
    intro U hU hUz
    rw [hG0] at hU ⊢
    rcases eq_or_ne U ⊥ with h | h
    · exact .inl h
    refine .inr (le_antisymm hU fun w hw => ?_)
    have htop := iSup_energyLevel_of_irreducible hirr (hU.trans (inf_le_left.trans inf_le_right))
      hUz h
    have hlev0 := eigenspace_eq_energyLevel hL (fun u hu => hVE u (hU hu)) htop 0
    rw [Nat.cast_zero, add_zero, energyLevel_zero] at hlev0
    exact hlev0 ▸ hw.2
  have hsing : ∀ d, 0 < d → ∀ w ∈ G.level d, w ∈ J.singularVectors → w = 0 := by
    intro d hd w hw hws
    by_contra hw0
    set U := J.singularVectors ⊓ L.eigenspace (Δ + (d : k))
    have hwU : w ∈ U := ⟨hws, Module.End.mem_eigenspace_iff.2 (heig d w hw)⟩
    have htop := iSup_energyLevel_of_irreducible hirr (inf_le_left : U ≤ _)
      (fun x u hu => ⟨mode_zero_mem_singularVectors x hu.1, mode_zero_mem_eigenspace hL x hu.2⟩)
      fun h => hw0 ((mem_bot k).1 (h ▸ hwU))
    refine hv (eq_zero_of_mem_eigenspace hL (fun u (hu : u ∈ U) => Module.End.mem_eigenspace_iff.1 hu.2)
      htop (fun e he => ?_) hvV.2)
    have h0 : ((d + e : ℤ) : k) = 0 := by push_cast; linear_combination -he
    have := Int.cast_eq_zero.1 h0
    omega
  refine ⟨G, hG0 ▸ hvV, hfg, heig, le_antisymm (hG0 ▸ inf_le_left.trans inf_le_right) ?_, hsimple,
    hspan⟩
  intro w hw
  have key : ∀ d, 0 < d → G.proj d w = 0 := fun d hd => by
    refine hsing d hd _ (G.proj_mem d w) (mem_singularVectors.2 fun m hm x => ?_)
    have h := LinearMap.congr_fun (G.mode_proj m x (d - m)) w
    rw [sub_add_cancel, Module.End.mul_apply, Module.End.mul_apply,
      mem_singularVectors.1 hw m hm x, map_zero] at h
    exact h
  suffices w = G.proj 0 w from this ▸ G.proj_mem 0 w
  have hz : ∀ d, d ≠ 0 → G.proj d w = 0 := fun d hd => by
    rcases lt_or_gt_of_ne hd with h | h
    · have := G.proj_mem d w
      rwa [G.level_neg d h, mem_bot] at this
    · exact key d h
  suffices ∀ u : M, (∀ d, G.proj d u = 0) → u = 0 by
    refine sub_eq_zero.1 (this (w - G.proj 0 w) fun d => ?_)
    rcases eq_or_ne d 0 with rfl | hd
    · rw [map_sub, G.proj_of_mem (G.proj_mem 0 w), sub_self]
    · rw [map_sub, hz d hd, G.proj_of_mem_ne (G.proj_mem 0 w) hd.symm, sub_self]
  intro u hu
  obtain ⟨f, hf, hsum⟩ := (mem_iSup_iff_exists_finsupp _ u).1 (G.iSup_level ▸ mem_top (x := u))
  rw [← hsum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have h := hu d
  rw [← hsum, map_finsuppSum, Finsupp.sum, Finset.sum_eq_single_of_mem d hd fun e _ he =>
    G.proj_of_mem_ne (hf e) he, G.proj_of_mem (hf d)] at h
  exact h

namespace Grading

variable (G : J.Grading)

omit [CharZero k] in
/-- **The contragredient is irreducible** when the levels are finite-dimensional, the level `0`
consists of the singular vectors and is simple under the zero modes, and the negative modes span
the higher levels. -/
theorem contragredient_irreducible (hfin : ∀ d, (G.level d).FG)
    (h0 : G.level 0 = J.singularVectors)
    (hsimple : ∀ U ≤ G.level 0, (∀ x, ∀ w ∈ U, J.mode 0 x w ∈ U) → U = ⊥ ∨ U = G.level 0)
    (hspan : ∀ d, 0 < d → G.level d ≤
      ⨆ (n : ℤ) (_ : 0 < n), Submodule.map₂ (J.mode (-n)) ⊤ (G.level (d - n)))
    {S : Submodule k G.boundedDual} (hstab : ∀ n x, ∀ φ ∈ S, G.dualMode n x φ ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  rcases eq_or_ne S ⊥ with h | h
  · exact .inl h
  refine .inr (G.mem_contragredient_generated hfin (fun d hd w hw hk => ?_) ?_ hstab)
  · have hw0 : w ∈ G.level 0 := h0 ▸ mem_singularVectors.2 hk
    exact (G.proj_of_mem hw).symm.trans (G.proj_of_mem_ne hw0 (by omega))
  have hex : ∀ (D : ℕ) (φ : G.boundedDual), φ ∈ S → φ ≠ 0 →
      (∀ d, (D : ℤ) ≤ d → ∀ w ∈ G.level d, (φ : Module.Dual k M) w = 0) →
      ∃ ψ ∈ S, ψ ≠ 0 ∧ (ψ : Module.Dual k M) ∈ G.dualLevel 0 := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
      intro φ hφ hne hD
      by_cases hk : ∀ n, 0 < n → ∀ x, G.dualMode n x φ = 0
      · exact ⟨φ, hφ, hne, G.contragredient_killed hspan hk⟩
      push Not at hk
      obtain ⟨n, hn, x, hnx⟩ := hk
      rcases Nat.eq_zero_or_pos D with rfl | hDpos
      · refine absurd (Subtype.ext (G.ext_level fun d w hw => ?_)) hne
        rcases lt_or_ge d 0 with hd | hd
        · rw [G.level_neg d hd, mem_bot] at hw
          simp [hw]
        · simpa using hD d (by simpa using hd) w hw
      refine ih (D - 1) (by omega) _ (hstab n x φ hφ) hnx fun d hd w hw => ?_
      rw [dualMode_apply, hD _ (by omega : (D : ℤ) ≤ d - -n) _ (G.mode_mem (-n) x d w hw),
        neg_zero]
  intro φ hφ
  obtain ⟨φ₀, hφ₀, hne⟩ := exists_mem_ne_zero_of_ne_bot h
  obtain ⟨D, hD⟩ := φ₀.2
  obtain ⟨ψ, hψS, hψ0, hψ⟩ := hex (D + 1).toNat φ₀ hφ₀ hne fun d hd => hD d (by omega)
  set R : Submodule k (Module.Dual k (G.level 0)) :=
    ((S.map G.boundedDual.subtype) ⊓ G.dualLevel 0).map (G.level 0).subtype.dualMap
  have : Module.Finite k (G.level 0) := Module.Finite.iff_fg.2 (hfin 0)
  have : FiniteDimensional k (Module.Dual k (G.level 0)) := inferInstance
  have : FiniteDimensional k R := FiniteDimensional.finiteDimensional_submodule R
  set U := R.dualCoannihilator.map (G.level 0).subtype
  have hUz : ∀ x, ∀ w ∈ U, J.mode 0 x w ∈ U := by
    rintro x _ ⟨w, hw, rfl⟩
    have hmem := G.mode_mem 0 x 0 w.1 w.2
    rw [sub_zero] at hmem
    refine ⟨⟨_, hmem⟩, (mem_dualCoannihilator _).2 ?_, rfl⟩
    rintro _ ⟨χ, ⟨⟨χ', hχ', rfl⟩, hχ⟩, rfl⟩
    have hlev : (G.dualMode 0 x χ' : Module.Dual k M) ∈ G.dualLevel 0 := by
      simpa using G.dualMode_mem_dualLevel 0 x hχ
    have hz := (mem_dualCoannihilator _).1 hw _ (mem_map_of_mem
      (f := (G.level 0).subtype.dualMap) ⟨⟨_, hstab 0 x χ' hχ', rfl⟩, hlev⟩)
    simpa [dualMode_apply] using hz
  have hUbot : U = ⊥ := by
    refine (hsimple U (map_subtype_le _ _) hUz).resolve_right fun htop => hψ0 ?_
    refine Subtype.ext (G.ext_level fun d w hw => ?_)
    rcases eq_or_ne d 0 with rfl | hd
    · obtain ⟨u, hu, hu'⟩ := htop.ge hw
      have hz := (mem_dualCoannihilator _).1 hu _ (mem_map_of_mem
        (f := (G.level 0).subtype.dualMap) ⟨⟨ψ, hψS, rfl⟩, hψ⟩)
      simp only [LinearMap.dualMap_apply] at hz
      rw [hu'] at hz
      simpa using hz
    · simpa using hψ d hd w hw
  have hR : R = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := R),
      map_injective_of_injective (G.level 0).injective_subtype (hUbot.trans (Submodule.map_bot _).symm),
      dualAnnihilator_bot]
  obtain ⟨_, ⟨⟨χ, hχS, rfl⟩, hχ⟩, hχw⟩ :=
    hR.ge (mem_top (x := (G.level 0).subtype.dualMap φ.1))
  suffices φ = χ from this ▸ hχS
  refine Subtype.ext (G.ext_level fun d w hw => ?_)
  rcases eq_or_ne d 0 with rfl | hd
  · exact (LinearMap.congr_fun hχw ⟨w, hw⟩).symm
  · exact (hφ d hd w hw).trans (hχ d hd w hw).symm

end Grading

end LieAlgebra.Currents
