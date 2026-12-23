import Canon.Lemmas.FiniteTypeFoundations.Regluing.Basic
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Transport

/-!
# A twist along a separating band fixes abelian loops

If the middle circle of the band bounds a side `B`, the band with `B` and the band with the other
side are two open sets meeting in the band; on each of them the twist is homotopic to the
inclusion, by undoing or completing the turn.  So a twist fixes the abelian loops of the surface.

## Main results

* `IsTwistBand.sameLoops`.
-/

open Set Topology unitInterval
open scoped Real

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M}
  {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} {k : ℤˣ} {τ : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂))}

omit [T2Space M] in
/-- A map which on the image of an embedded band is read through it is continuous there. -/
theorem continuousOn_band_move {X : Type*} [TopologicalSpace X] (hb : IsEmbedding b)
    (φ : X → ↥(H₁ ∩ H₂)) (hφ : Continuous φ)
    (R : X → Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1)
    (hR : Continuous fun q : X × (Circle × Icc (0 : ℝ) 1) => R q.1 q.2) (F : X → ↥(H₁ ∩ H₂))
    (hF : ∀ x p, b p = φ x → F x = b (R x p)) {S : Set X} (hS : MapsTo φ S (range b)) :
    ContinuousOn F S := by
  let g : S → Circle × Icc (0 : ℝ) 1 := fun x => hb.toHomeomorph.symm ⟨φ x, hS x.2⟩
  have hg : Continuous g := hb.toHomeomorph.symm.continuous.comp
    ((hφ.comp continuous_subtype_val).subtype_mk _)
  have hbg : ∀ x, b (g x) = φ x := fun x =>
    congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply ⟨φ x, hS x.2⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hb.continuous.comp (hR.comp (continuous_subtype_val.prodMk hg))).congr fun x =>
    (hF x (g x) (hbg x)).symm

/-- Where the band is left out at one end, a twist is homotopic to the inclusion: the angle `a`
vanishes off a closed part `K` of the heights which avoids that end, and is, up to whole turns,
the angle of the twist. -/
theorem IsTwistBand.homotopic_of_angle (hτ : IsTwistBand b k τ) {U : Set ↥(H₁ ∩ H₂)}
    (K : Set (Icc (0 : ℝ) 1)) (hK : IsClosed K)
    (hKU : ∀ z s, s ∈ K → b (z, s) ∈ U → (s : ℝ) ∈ Ioo (0 : ℝ) 1) (a : Icc (0 : ℝ) 1 → ℝ)
    (ha : Continuous a) (ha0 : ∀ s, s ∉ K → a s = 0)
    (hak : ∀ s : Icc (0 : ℝ) 1,
      ∃ m : ℤ, a s = ((k : ℤ) : ℝ) * Surface.AnnulusTwist.profile s + m) :
    (τ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, ↥(H₁ ∩ H₂)))).Homotopic
      ⟨Subtype.val, continuous_subtype_val⟩ := by
  classical
  let R : unitInterval → Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := fun r p =>
    (p.1 * Circle.exp (2 * π * ((1 - (r : ℝ)) * a p.2)), p.2)
  have hR : ∀ r p, p.2 ∉ K → R r p = p := fun r p hp => by simp [R, ha0 _ hp]
  have hb := hτ.isEmbedding
  obtain ⟨F, hFb, hFout⟩ : ∃ F : unitInterval × U → ↥(H₁ ∩ H₂),
      (∀ r (u : U) p, b p = u → F (r, u) = b (R r p)) ∧
        ∀ r (u : U), (¬ ∃ p, b p = u) → F (r, u) = u := by
    refine ⟨fun q => if h : ∃ p, b p = (q.2 : ↥(H₁ ∩ H₂)) then b (R q.1 h.choose) else q.2,
      fun r u p hp => ?_, fun r u h => dif_neg h⟩
    have h : ∃ p, b p = (u : ↥(H₁ ∩ H₂)) := ⟨p, hp⟩
    simp only [dif_pos h]
    rw [hb.injective (h.choose_spec.trans hp.symm)]
  have hoff : ∀ r (u : U), (u : ↥(H₁ ∩ H₂)) ∉ b '' (univ ×ˢ K) → F (r, u) = u := by
    intro r u hu
    by_cases h : ∃ p, b p = (u : ↥(H₁ ∩ H₂))
    · obtain ⟨p, hp⟩ := h
      rw [hFb r u p hp, hR r p fun hk => hu ⟨p, ⟨mem_univ _, hk⟩, hp⟩]
      exact hp
    · exact hFout r u h
  have hZ : IsClosed (b '' (univ ×ˢ K)) :=
    ((isClosed_univ.prod hK).isCompact.image hb.continuous).isClosed
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨r, u⟩
    by_cases hu : (u : ↥(H₁ ∩ H₂)) ∈ b '' (univ ×ˢ K)
    · obtain ⟨⟨z, s⟩, ⟨-, hs⟩, hp⟩ := hu
      have hband : (u : ↥(H₁ ∩ H₂)) ∈ b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} :=
        ⟨(z, s), hKU z s hs (hp ▸ u.2), hp⟩
      have hO : IsOpen {q : unitInterval × U |
          (q.2 : ↥(H₁ ∩ H₂)) ∈ b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}} :=
        hτ.isOpen_image.preimage (continuous_subtype_val.comp continuous_snd)
      refine ContinuousOn.continuousAt ?_ (hO.mem_nhds hband)
      refine continuousOn_band_move hb (fun q : unitInterval × U => (q.2 : ↥(H₁ ∩ H₂)))
        (continuous_subtype_val.comp continuous_snd) (fun q p => R q.1 p) ?_ F
        (fun q p hp => hFb q.1 q.2 p hp) fun q hq => image_subset_range _ _ hq
      exact (continuous_snd.fst.mul (Circle.exp.continuous.comp (continuous_const.mul
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst.fst)).mul
          (ha.comp continuous_snd.snd))))).prodMk continuous_snd.snd
    · have hO : IsOpen {q : unitInterval × U | (q.2 : ↥(H₁ ∩ H₂)) ∉ b '' (univ ×ˢ K)} :=
        hZ.isOpen_compl.preimage (continuous_subtype_val.comp continuous_snd)
      refine ((continuous_subtype_val.comp continuous_snd).continuousAt).congr ?_
      exact Filter.eventually_of_mem (hO.mem_nhds hu) fun q hq => (hoff q.1 q.2 hq).symm
  refine ⟨{ toFun := F, continuous_toFun := hF, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro u
    change F (0, u) = τ u
    by_cases h : ∃ p, b p = (u : ↥(H₁ ∩ H₂))
    · obtain ⟨p, hp⟩ := h
      rw [hFb 0 u p hp, ← hp, hτ.apply_band]
      obtain ⟨m, hm⟩ := hak p.2
      refine congrArg b (Prod.ext ?_ rfl)
      show p.1 * Circle.exp _ = p.1 * Circle.exp _
      refine congrArg (p.1 * ·) ?_
      simp only [Icc.coe_zero, sub_zero, one_mul, hm]
      rw [Circle.exp_eq_exp]
      exact ⟨m, by ring⟩
    · rw [hτ.apply_of_notMem _ fun ⟨p, hp⟩ => h ⟨p, hp⟩]
      exact hFout 0 u h
  · intro u
    change F (1, u) = u
    by_cases h : ∃ p, b p = (u : ↥(H₁ ∩ H₂))
    · obtain ⟨p, hp⟩ := h
      rw [hFb 1 u p hp, ← hp]
      simp [R]
    · exact hFout 1 u h

/-- A twist is homotopic to the inclusion away from the top end of its band. -/
theorem IsTwistBand.homotopic_of_top_notMem (hτ : IsTwistBand b k τ) {U : Set ↥(H₁ ∩ H₂)}
    (hU : ∀ z, b (z, 1) ∉ U) :
    (τ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, ↥(H₁ ∩ H₂)))).Homotopic
      ⟨Subtype.val, continuous_subtype_val⟩ := by
  refine hτ.homotopic_of_angle {s | 1 / 3 ≤ (s : ℝ)}
    (isClosed_le continuous_const continuous_subtype_val) (fun z s hs hz => ⟨?_, ?_⟩)
    (fun s => ((k : ℤ) : ℝ) * Surface.AnnulusTwist.profile s)
    (continuous_const.mul (Surface.AnnulusTwist.contDiff_profile.continuous.comp
      continuous_subtype_val)) (fun s hs => ?_) fun s => ⟨0, by simp⟩
  · linarith [show (1 : ℝ) / 3 ≤ s from hs]
  · exact lt_of_le_of_ne s.2.2 fun h1 => hU z ((Subtype.ext h1 : s = 1) ▸ hz)
  · have hs' : ¬ (1 : ℝ) / 3 ≤ s := hs
    simp [Surface.AnnulusTwist.profile_of_le (not_le.1 hs').le]

/-- A twist is homotopic to the inclusion away from the bottom end of its band. -/
theorem IsTwistBand.homotopic_of_bot_notMem (hτ : IsTwistBand b k τ) {U : Set ↥(H₁ ∩ H₂)}
    (hU : ∀ z, b (z, 0) ∉ U) :
    (τ.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, ↥(H₁ ∩ H₂)))).Homotopic
      ⟨Subtype.val, continuous_subtype_val⟩ := by
  refine hτ.homotopic_of_angle {s | (s : ℝ) ≤ 2 / 3}
    (isClosed_le continuous_subtype_val continuous_const) (fun z s hs hz => ⟨?_, ?_⟩)
    (fun s => ((k : ℤ) : ℝ) * (Surface.AnnulusTwist.profile s - 1))
    (continuous_const.mul ((Surface.AnnulusTwist.contDiff_profile.continuous.comp
      continuous_subtype_val).sub continuous_const)) (fun s hs => ?_)
    fun s => ⟨-(k : ℤ), by push_cast; ring⟩
  · exact lt_of_le_of_ne s.2.1 fun h0 => hU z ((Subtype.ext h0.symm : s = 0) ▸ hz)
  · linarith [show (s : ℝ) ≤ 2 / 3 from hs]
  · have hs' : ¬ (s : ℝ) ≤ 2 / 3 := hs
    simp [Surface.AnnulusTwist.profile_of_ge (not_le.1 hs').le]

/-- **A twist along a band whose middle circle bounds fixes abelian loops.** -/
theorem IsTwistBand.sameLoops (hτ : IsTwistBand b k τ) {B : Set ↥(H₁ ∩ H₂)} (hB : IsOpen B)
    (hfr : frontier B = bandCore b)
    (hside : (∀ p, b p ∈ B ↔ (p.2 : ℝ) < 1 / 2) ∨ (∀ p, b p ∈ B ↔ 1 / 2 < (p.2 : ℝ)))
    {G : Type} [CommGroup G] (ρ : PathTransport ↥(H₁ ∩ H₂) G) : SameLoops (ρ.comap τ) ρ := by
  have hb := hτ.isEmbedding
  set O := b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} with hO
  have hcore : bandCore b ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, by rw [mem_ofPred_eq, hp]; norm_num, rfl⟩
  have hend : ∀ z (s : Icc (0 : ℝ) 1), (s : ℝ) = 0 ∨ (s : ℝ) = 1 → b (z, s) ∉ O := by
    rintro z s hs ⟨p, hp, hpe⟩
    obtain rfl := hb.injective hpe
    obtain ⟨hp₀, hp₁⟩ := hp
    rcases hs with hs | hs <;> simp only [hs, lt_irrefl] at hp₀ hp₁
  have hU : IsOpen (B ∪ O) := hB.union hτ.isOpen_image
  have hV : IsOpen ((closure B)ᶜ ∪ O) := isClosed_closure.isOpen_compl.union hτ.isOpen_image
  have hcov : (B ∪ O) ∪ ((closure B)ᶜ ∪ O) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ closure B
    · rw [closure_eq_interior_union_frontier, hB.interior_eq, hfr] at hy
      exact Or.inl (hy.imp id fun h => hcore h)
    · exact Or.inr (Or.inl hy)
  have hmeet : (B ∪ O) ∩ ((closure B)ᶜ ∪ O) = O := by
    rw [← inter_union_distrib_right]
    refine union_eq_right.2 ?_
    rintro y ⟨h1, h2⟩
    exact absurd (subset_closure h1) h2
  have hOc : IsPathConnected O := by
    have hc : IsPathConnected (univ : Set Circle) := by
      rw [← Circle.exp_surjective.range_eq]
      exact isPathConnected_range Circle.exp.continuous
    have hI : IsPathConnected {s : Icc (0 : ℝ) 1 | (s : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
      have : Subtype.val '' {s : Icc (0 : ℝ) 1 | (s : ℝ) ∈ Ioo (0 : ℝ) 1} = Ioo (0 : ℝ) 1 := by
        ext x
        exact ⟨fun ⟨s, hs, h⟩ => h ▸ hs, fun hx => ⟨⟨x, Ioo_subset_Icc_self hx⟩, hx, rfl⟩⟩
      rw [this]
      exact (convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 one_pos)
    have h2 : {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} =
        univ ×ˢ {s : Icc (0 : ℝ) 1 | (s : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      ext p
      simp
    rw [hO, h2]
    exact (hc.prod hI).image hb.continuous
  have hom : ∀ {W : Set ↥(H₁ ∩ H₂)}, (∀ z, b (z, 1) ∉ W) ∨ (∀ z, b (z, 0) ∉ W) →
      SameLoops (restrict (ρ.comap τ) W) (restrict ρ W) := fun {W} hW x p => by
    have h := sameLoops_comap_of_homotopic ρ
      (hW.elim hτ.homotopic_of_top_notMem hτ.homotopic_of_bot_notMem) x p
    exact (ρ.toFun_congr _ _ fun _ => rfl).trans (h.trans (ρ.toFun_congr _ _ fun _ => rfl))
  have h0 : ((0 : Icc (0 : ℝ) 1) : ℝ) = 0 := rfl
  have h1 : ((1 : Icc (0 : ℝ) 1) : ℝ) = 1 := rfl
  refine sameLoops_of_cover hU hV hcov ?_ ?_ ?_
  · rw [hmeet]
    exact hOc
  · refine hom (hside.imp (fun h z => ?_) fun h z => ?_)
    · exact fun hz => hz.elim (fun hz => absurd ((h (z, 1)).1 hz) (by norm_num [h1]))
        (hend z 1 (Or.inr h1))
    · exact fun hz => hz.elim (fun hz => absurd ((h (z, 0)).1 hz) (by norm_num [h0]))
        (hend z 0 (Or.inl h0))
  · refine hom (hside.symm.imp (fun h z => ?_) fun h z => ?_)
    · exact fun hz => hz.elim
        (fun hz => hz (subset_closure ((h (z, 1)).2 (by norm_num))))
        (hend z 1 (Or.inr h1))
    · exact fun hz => hz.elim
        (fun hz => hz (subset_closure ((h (z, 0)).2 (by norm_num))))
        (hend z 0 (Or.inl h0))

end FiniteTypeFoundations.Regluing

end
