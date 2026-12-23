import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairExists

/-!
# Disjoint knots unlinked from a surgery presentation

Let a manifold be surgery on a link without linking and with framings `±1`. A finger of one of
several disjoint knots across a new core may be confined off the others, so finitely many fingers
carry all of them to curves in space that link none of the components.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_isotopy_winding_add_fixing`: the finger of one knot.
* `Canon.Link.IsSurgeryGluing.exists_isotopy_unlinked_family`: all knots at once.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real

namespace Canon.Link.IsSurgeryGluing

open GaussIntegral (sphereAngle)
open SphereThree (northPole)

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

private local instance nonempty_sphereThree : Nonempty SphereThree := ⟨northPole⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {L : Link} {T : Fin L.numComponents → ℝ × ℂ → V3} {σ : Fin L.numComponents → ℝ × ℂ → M}
  {f : Fin L.numComponents → ℤ}

/-- One of several curves off the new cores and the image of the added point, pushed across the
core of a new tube, has its winding round that component changed by the framing and the others
kept; the other curves stay in place. -/
theorem exists_isotopy_winding_add_fixing [T2Space M] [PreconnectedSpace M]
    (g : L.IsSurgeryGluing o T ψ σ) (hT : L.HasTubeFramings T f)
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) {d : ℕ}
    {τ : Fin d → ℝ × ℂ → M} (hτ : IsTubeSystem τ)
    (hoff : ∀ a s, τ a (s, 0) ∉ insert (ψ northPole) (tubeCores σ)) (k : Fin d)
    {v : Fin L.numComponents → ℤ}
    (hv : ∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (τ k (s, 0))) (v i))
    (j : Fin L.numComponents) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧ (∀ a, a ≠ k → ∀ s, h (τ a (s, 0)) = τ a (s, 0)) ∧
      (∀ s, h (τ k (s, 0)) ∉ insert (ψ northPole) (tubeCores σ)) ∧
      ∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (h (τ k (s, 0))))
        (v i + if i = j then e * f j else 0) := by
  have hσ := g.isSurgeryExchange.target_tubes
  set Z := insert (ψ northPole) (tubeCores σ)
  have hcurve : ∀ a, Continuous fun s => τ a (s, 0) := fun a =>
    (hτ.isLocalDiffeomorph a).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  -- the other curves, and thinner new tubes that miss them and the added point
  set R := ⋃ a : {a : Fin d // a ≠ k}, range fun s => τ a.1 (s, 0) with hRdef
  have hR : IsClosed R := (isCompact_iUnion fun a : {a : Fin d // a ≠ k} =>
    Periodic.compact_of_continuous (c := (1 : ℝ)) (fun s => hτ.periodic a.1 s 0) one_ne_zero
      (hcurve _)).isClosed
  have hkR : ∀ s, τ k (s, 0) ∉ R := fun s hs => by
    obtain ⟨a, u, hu⟩ := mem_iUnion.1 hs
    exact a.2 (hτ.eq_imp a.1 k _ _ hu).1
  obtain ⟨δ, hδ, hfar⟩ := hσ.exists_shrink_subset (U := ({ψ northPole} ∪ R)ᶜ)
    (isClosed_singleton.union hR).isOpen_compl fun y hy hm => hm.elim (fun e' => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      exact g.core_notMem i s ⟨northPole,
        fun ⟨x, _, hx⟩ => toSphereThree_ne_northPole x hx, (show σ i (s, 0) = _ from e').symm⟩)
      fun hm => by
        obtain ⟨a, u, rfl⟩ := mem_iUnion.1 hm
        exact hoff a.1 u (.inr hy)
  set σ' := fun i (p : ℝ × ℂ) => σ i (p.1, squeeze δ p.2)
  have g' : L.IsSurgeryGluing o (fun i p => T i (p.1, squeeze δ p.2)) ψ σ' :=
    g.shrink fun _ => hδ
  have hT' := hT.shrink fun _ : Fin L.numComponents => hδ
  have hσ' : IsTubeSystem σ' := hσ.shrink hδ
  have hcores : tubeCores σ' = tubeCores σ := tubeCores_squeeze _
  set Z' := Z ∪ R
  have hZ : IsClosed Z' := ((isClosed_singleton (x := ψ northPole)).union
    hσ.isCompact_tubeCores.isClosed).union hR
  have hcont : ∀ {X : Type} [TopologicalSpace X] {F : X → M}, Continuous F → (∀ x, F x ∉ Z) →
      Continuous fun x => invFunOn ψ L.sphereImageᶜ (F x) := fun {X} _ {F} hF hFZ =>
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := F)
      (g.isLocalDiffeomorphAt_invFunOn fun h => hFZ x (.inr h)).contMDiffAt.continuousAt
      hF.continuousAt
  have hioff : ∀ {y}, y ∉ Z → invFunOn ψ L.sphereImageᶜ y ∉ L.sphereImage := fun hy =>
    (g.invFunOn_spec fun h => hy (.inr h)).1
  -- a point of the curve is pushed into the tube
  have hq : σ' j (0, 1) ∉ Z' := fun h => h.elim
    (fun h => h.elim (fun h => hfar j (0, 1) (.inl h)) fun h =>
      one_ne_zero (hσ'.mem_tubeCores_iff.1 (hcores.symm ▸ h :)))
    fun h => hfar j (0, 1) (.inr h)
  have hU : IsPreconnected Z'ᶜ :=
    isPreconnected_compl_of_subset_curves (I := 𝓡 3)
      (ι := Option (Fin L.numComponents ⊕ Fin d)) (by simp)
      (γ := fun a t => a.elim (ψ northPole)
        (Sum.elim (fun i => σ i (t, 0)) fun a => τ a (t, 0))) (s := fun _ => univ)
      (by
        rintro (_ | a | a) t -
        · exact contMDiffAt_const
        · exact (((hσ.isLocalDiffeomorph a).contMDiff.of_le (by simp)) _).comp t
            (contMDiffAt_id.prodMk_space contMDiffAt_const)
        · exact (((hτ.isLocalDiffeomorph a).contMDiff.of_le (by simp)) _).comp t
            (contMDiffAt_id.prodMk_space contMDiffAt_const))
      hZ (union_subset (insert_subset (mem_iUnion.2 ⟨none, 0, trivial, rfl⟩)
        (iUnion_subset fun a => subset_iUnion_of_subset (some (.inl a)) (by simp)))
        (iUnion_subset fun a => subset_iUnion_of_subset (some (.inr a.1)) (by simp)))
  obtain ⟨p, hp, hpq⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) hZ.isOpen_compl hU
    (x := τ k (0, 0)) (not_or.2 ⟨hoff k 0, hkR 0⟩) hq
  have hpR : ∀ y ∈ R, p y = y := fun y hy => hp.apply_of_notMem (not_not.2 (.inr hy))
  have hpoff : ∀ s, p (τ k (s, 0)) ∉ Z := fun s h =>
    hp.mapsTo (show τ k (s, 0) ∈ Z'ᶜ from not_or.2 ⟨hoff k s, hkR s⟩) (.inl h)
  have hvp : ∀ i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (p (τ k (s, 0)))) (v i) := by
    obtain ⟨Φ, hΦ, -, hΦ0, rfl, K, hK, hKU, hΦK⟩ := id hp
    have hΦZ : ∀ u s, Φ u (τ k (s, 0)) ∉ Z := fun u s hm => hoff k s (by
      have := (Φ u).injective (hΦK u _ fun hx => hKU hx (.inl hm))
      rwa [← this])
    have hG : Continuous fun x : ℝ × ℝ => Φ x.1 (τ k (x.2, 0)) :=
      hΦ.continuous.comp (continuous_fst.prodMk ((hcurve k).comp continuous_snd))
    intro i
    exact HasWinding.of_homotopy (hcont hG fun x => hΦZ x.1 x.2)
      (fun u s => by simp only [hτ.periodic k s]) (fun x => hioff (hΦZ x.1 x.2)) (u₀ := 0)
      (by simpa only [hΦ0] using hv i) 1
  -- the finger
  obtain ⟨φ, hφ⟩ := hp.exists_diffeomorph
  have hτp : IsTubeSystem fun i => p ∘ τ i := hτ.comp (U := univ) (fun _ _ => mem_univ _)
    (fun x _ => hφ ▸ φ.isLocalDiffeomorph x) hp.bijective.injective.injOn
  obtain ⟨h, a, b, P, P', hh, hcore, hab, hba, hfix, hP, hP', hPa, hPb⟩ :=
    hσ'.exists_signed_finger hτp j k (fun s hm => hpoff s (.inr (hcores ▸ hm :)))
      ⟨0, (0, 1), hpq.symm⟩ (e := (e : ℝ)) (by rcases he with rfl | rfl <;> simp)
  have hfix' : ∀ y, y ∈ ({ψ northPole} : Set M) ∪ R → h y = y := fun y hy =>
    hh.apply_of_notMem fun ⟨x, hx⟩ => hfar j x (by rw [← hx] at hy; exact hy)
  have hhoff : ∀ s, h (p (τ k (s, 0))) ∉ Z := fun s hm => hm.elim
    (fun e' => hpoff s (.inl
      (hh.bijective.injective (e'.trans (hfix' _ (.inl rfl)).symm))))
    fun hm => hcore s (hcores.symm ▸ hm :)
  refine ⟨h ∘ p, (hh.mono (subset_univ _)).comp (hp.mono (subset_univ _)), fun b hb s => ?_, hhoff,
    fun i => ?_⟩
  · have hs : τ b (s, 0) ∈ R := mem_iUnion.2 ⟨⟨b, hb⟩, s, rfl⟩
    rw [comp_apply, hpR _ hs, hfix' _ (.inr hs)]
  obtain ⟨m, hm⟩ := L.exists_hasWinding i (hcont (hh.contMDiff.continuous.comp
    (hp.contMDiff.continuous.comp (hcurve k))) hhoff)
    (fun s => by simp only [comp_apply, hτ.periodic k s]) fun s => hioff (hhoff s)
  let T' : Fin L.numComponents → ℝ × ℂ → V3 := fun i p => T i (p.1, squeeze δ p.2)
  let G : ℝ × ℝ × ℝ → SphereThree := fun x =>
    toSphereThree (T' j (x.1, Real.exp x.2.1 * unitPoint x.2.2))
  have hG : Continuous G := continuous_toSphereThree.comp ((hT'.1.smooth j).continuous.comp
    (continuous_fst.prodMk ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_snd.fst)).mul
        (contDiff_unitPoint.continuous.comp continuous_snd.snd))))
  have hGoff : ∀ x, G x ∉ L.sphereImage := fun x ⟨y, hy, e⟩ => by
    obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hy
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Circle.coe_ne_zero _)
      (hT'.1.eq_imp j l _ _ ((toSphereThree_injective e).symm.trans (hT'.1.core l s).symm)).2.1
  have hread : ∀ (Q : C(ℝ, ℝ × ℝ × ℝ)) (y : ℝ → M),
      (∀ s ∈ Icc a b, σ' j ((Q s).2.2, Real.exp (Q s).2.1 * unitPoint (Q s).1) = y s) →
      ∀ s ∈ Icc a b, G (Q s) = invFunOn ψ L.sphereImageᶜ (y s) := fun Q y hQ s hs => by
    rw [← hQ s hs, g'.invFunOn_apply_solid j _ _ (Real.exp_pos _)]
  have hd : L.HasWinding i (fun u => G (u, 0, 0)) (if i = j then f j else 0) := by
    simpa [G, T', unitPoint] using hT'.hasWinding_longitude hlk i j
  have := HasWinding.eq_add hG hGoff
    (fun x => by simp [G, T', hT.1.periodic]) hd (hvp i) hm hab.le hba.le he
    (hread P _ hP) (hread P' _ hP') hPa hPb
    fun s hs => congrArg (invFunOn ψ L.sphereImageᶜ) (hfix s hs)
  rw [this, mul_ite, mul_zero] at hm
  exact hm

/-- An isotopy carries finitely many disjoint knots to knots in space without linking with the
components of a diagonal unit framed link presenting the manifold. -/
theorem exists_isotopy_unlinked_family [T2Space M] [PreconnectedSpace M]
    (g : L.IsSurgeryGluing o T ψ σ) (hT : L.HasTubeFramings T f) (hu : ∀ i, IsUnit (f i))
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) {d : ℕ}
    {τ : Fin d → ℝ × ℂ → M} (hτ : IsTubeSystem τ) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧
      (∀ a s, h (τ a (s, 0)) ∉ insert (ψ northPole) (tubeCores σ)) ∧
      ∀ a i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (h (τ a (s, 0)))) 0 := by
  have hσ := g.isSurgeryExchange.target_tubes
  set Z := insert (ψ northPole) (tubeCores σ)
  have hZ : IsClosed Z := (isClosed_singleton (x := ψ northPole)).union
    hσ.isCompact_tubeCores.isClosed
  have hsys : ∀ {h : M → M}, IsIsotopicToIdIn (𝓡 3) univ h →
      IsTubeSystem fun i => h ∘ τ i := fun hh => by
    obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
    exact hτ.comp (U := univ) (fun _ _ => mem_univ _)
      (fun x _ => hφ ▸ φ.isLocalDiffeomorph x) hh.bijective.injective.injOn
  suffices key : ∀ (N : ℕ) (h : M → M) (v : Fin d → Fin L.numComponents → ℤ),
      IsIsotopicToIdIn (𝓡 3) univ h → (∀ a s, h (τ a (s, 0)) ∉ Z) →
      (∀ a i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (h (τ a (s, 0)))) (v a i)) →
      ∑ a, ∑ i, (v a i).natAbs ≤ N → ∃ h, IsIsotopicToIdIn (𝓡 3) univ h ∧
        (∀ a s, h (τ a (s, 0)) ∉ Z) ∧
        ∀ a i, L.HasWinding i (fun s => invFunOn ψ L.sphereImageᶜ (h (τ a (s, 0)))) 0 by
    obtain ⟨h, hh, hd⟩ := exists_isIsotopicToIdIn_disjoint_curves
      (m := ∞)
      (k := fun (a : Option (Fin L.numComponents)) t => a.elim (ψ northPole) fun i => σ i (t, 0))
      (fun a => by
        rcases a with _ | i
        · exact contMDiff_const
        · exact (hσ.isLocalDiffeomorph i).contMDiff.comp
            (contMDiff_id.prodMk_space contMDiff_const))
      hZ (insert_subset (mem_iUnion.2 ⟨none, 0, rfl⟩)
        (iUnion_subset fun a => subset_iUnion_of_subset (some a) subset_rfl))
      (γ := fun i t => τ i (t, 0)) (S := fun _ => Icc (0 : ℝ) 1) (fun _ => isCompact_Icc)
      (fun _ => convex_Icc 0 1)
      (fun i => ((hτ.isLocalDiffeomorph i).contMDiff.comp
        (contMDiff_id.prodMk_space contMDiff_const)).contMDiffOn)
      (B := ∅) isCompact_empty (empty_disjoint _) isOpen_univ fun _ => subset_univ _
    have hoff : ∀ a s, h (τ a (s, 0)) ∉ Z := fun a s => by
      rw [← hτ.congr_apply (i := a) (j := a) (p := (Int.fract s, 0)) (q := (s, 0))
        ⟨rfl, rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩]
      exact disjoint_left.1 hd ⟨_, .inr (mem_iUnion.2 ⟨a, _,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩), rfl⟩
    have hc : ∀ a, Continuous fun s => invFunOn ψ L.sphereImageᶜ (h (τ a (s, 0))) := fun a =>
      continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (f := fun s => h (τ a (s, 0)))
        (g.isLocalDiffeomorphAt_invFunOn fun hm => hoff a s (.inr hm)).contMDiffAt.continuousAt
        (hh.contMDiff.continuous.comp ((hτ.isLocalDiffeomorph a).contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousAt
    choose v hv using fun a i => L.exists_hasWinding i (hc a)
      (fun s => by simp only [hτ.periodic a s])
      fun s => (g.invFunOn_spec fun hm => hoff a s (.inr hm)).1
    exact key _ h v hh hoff hv le_rfl
  intro N
  induction N with
  | zero =>
    intro h v hh hoff hv hN
    refine ⟨h, hh, hoff, fun a i => ?_⟩
    have : v a i = 0 := Int.natAbs_eq_zero.1 ((Finset.sum_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hN)) a (Finset.mem_univ a))) i (Finset.mem_univ i))
    exact this ▸ hv a i
  | succ N ih =>
    intro h v hh hoff hv hN
    by_cases h0 : ∀ a i, v a i = 0
    · exact ⟨h, hh, hoff, fun a i => h0 a i ▸ hv a i⟩
    push Not at h0
    obtain ⟨k, j, hj⟩ := h0
    -- the direction that lowers the winding round the component `j`
    obtain ⟨e, he, hej⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        (v k j + e * f j).natAbs < (v k j).natAbs := by
      rcases lt_or_gt_of_ne hj with hneg | hpos <;>
        rcases Int.isUnit_iff.1 (hu j) with hf | hf <;> rw [hf]
      · exact ⟨1, .inl rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
      · exact ⟨1, .inl rfl, by omega⟩
    obtain ⟨h', hh', hfix, hoff', hv'⟩ :=
      g.exists_isotopy_winding_add_fixing hT hlk (hsys hh) hoff k (hv k) j he
    let v' := Function.update v k fun i => v k i + if i = j then e * f j else 0
    have hh'' : ∀ a, a ≠ k → ∀ s, (h' ∘ h) (τ a (s, 0)) = h (τ a (s, 0)) := hfix
    refine ih (h' ∘ h) v' (hh'.comp hh) (fun a s => ?_) (fun a i => ?_)
      (Nat.lt_succ_iff.1 (lt_of_lt_of_le ?_ hN))
    · rcases eq_or_ne a k with rfl | ha
      · exact hoff' s
      · rw [hh'' a ha]; exact hoff a s
    · rcases eq_or_ne a k with rfl | ha
      · simpa [v'] using hv' i
      · simp only [v', Function.update_of_ne ha, hh'' a ha]
        exact hv a i
    refine Finset.sum_lt_sum (fun a _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · rcases eq_or_ne a k with rfl | ha
      · refine Finset.sum_le_sum fun i _ => ?_
        rcases eq_or_ne i j with rfl | hij
        · simpa [v'] using hej.le
        · simp [v', hij]
      · simp [v', Function.update_of_ne ha]
    · refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, by simpa [v'] using hej⟩
      rcases eq_or_ne i j with rfl | hij
      · simpa [v'] using hej.le
      · simp [v', hij]

end Canon.Link.IsSurgeryGluing

end
