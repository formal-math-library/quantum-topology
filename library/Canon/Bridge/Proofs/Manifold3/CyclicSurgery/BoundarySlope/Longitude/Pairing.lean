/-
The band homomorphism of the split along a pushed tubed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.BandHom
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StrandPairing
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeSplitPieces

/-!
# The pairing for a tube between two copies

The surface of a doubled split is two copies of one surface, and tubed along an annulus of the
first piece it is connected.  Compressed, it pairs the circles left; read in the split along the
pushed tubed surface, whose surface is connected, the pairing gives a homomorphism of the capped
surface with one letter for each pair to the group of the first piece, and a map to the circle
that counts the crossings of the copies shows that the pairs are the strands of that piece.

## Main results

* `CyclicSurgery.Split.injective_even_of_steps`: equal steps separate the even circles.
* `CyclicSurgery.Split.exists_tubeSplit_bandHom`: the homomorphism.
-/

open Set Function Topology Real FundamentalGroup
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

/-- When the lift steps by one amount over each annulus of the second piece it takes different
values at the even circles of the plane. -/
theorem injective_even_of_steps {M : Type*} [TopologicalSpace M] (S : Split M)
    (θ : C(M, Circle)) {f : ℝ → ℝ} (hf : Continuous f)
    (hfθ : ∀ t, θ (S.plane (0, t)) = Circle.exp (f t)) {c : Circle}
    (hc : ∀ p : ℤ, θ (S.plane (0, p)) = c) (hpiece : ∀ z ∈ S.pieceOne, θ z ≠ 1) {e : ℝ}
    (he : e ≠ 0) (heven : ∀ j : ℤ, f ((2 * j + 1 : ℤ) : ℝ) = f ((2 * j : ℤ) : ℝ) + e) :
    ∀ j k : ℤ, f ((2 * j : ℤ) : ℝ) = f ((2 * k : ℤ) : ℝ) → j = k := by
  have hstep : ∀ j : ℤ, f ((2 * (j + 1) : ℤ) : ℝ) = f ((2 * j : ℤ) : ℝ) + e := fun j => by
    rw [← heven, ← S.step_odd_eq_zero θ hf hfθ hc hpiece j]
    congr 2
    ring
  have hval : ∀ r : ℤ, f ((2 * r : ℤ) : ℝ) = f 0 + r * e := by
    intro r
    induction r using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [hstep, ih]
      push_cast
      ring
    | pred n ih =>
      have := hstep (-(n : ℤ) - 1)
      rw [show (2 : ℤ) * (-n - 1 + 1) = 2 * -n by ring, ih] at this
      push_cast at this ⊢
      linarith
  intro j k h
  rwa [hval, hval, add_right_inj, mul_eq_mul_right_iff, or_iff_left he, Int.cast_inj] at h

/-- The turned angle of an integer is an integer of the parity of `u + l - 1`. -/
theorem exists_mergeAngle_eq {m : ℕ} (hm : 0 < m) (l : ℕ) (u : ℤ) :
    ∃ z : ℤ, mergeAngle m l u = ((u + l - 1 + 2 * z : ℤ) : ℝ) := by
  set P : ℤ := 2 * (m : ℤ)
  have hP : 0 < P := by omega
  have hs0 := Int.emod_nonneg u hP.ne'
  have hs1 := Int.emod_lt_of_pos u hP
  have hu : (u : ℝ) = ((u % P : ℤ) : ℝ) + ((u / P : ℤ) : ℝ) * (2 * (m : ℝ)) := by
    have h := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv u P)
    push_cast [P] at h ⊢
    linarith
  rw [hu, mergeAngle_add_int_mul hm]
  rcases eq_or_lt_of_le hs0 with h | h
  · refine ⟨u / P, ?_⟩
    rw [← h, mergeAngle_of_le_one hm l (by simp) (by simp)]
    push_cast
    rw [← h] at hu
    push_cast at hu
    linarith
  · refine ⟨u / P + 1, ?_⟩
    rw [mergeAngle_of_one_le hm l (by exact_mod_cast h) (by
      have : ((u % P : ℤ) : ℝ) ≤ ((P : ℤ) : ℝ) := by exact_mod_cast hs1.le
      simpa [P] using this)]
    push_cast
    linarith

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  {τ : Circle × Circle → M} (hτ : IsEmbedding τ) {Ψ : Circle × Circle ≃ₜ Circle × Circle}
  (hP : ∀ q, S.torus q = τ (Ψ q)) {a b : ℤ}
  (hΨ : ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
    ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
      ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
  (hmin : ∀ G' : Set M, Canon.IsSmoothTwoSidedSurface G' → IsConnected G' →
    (G' ∩ range τ).Nonempty → HasSlope τ a b G' → Manifold3.IsPi1Injective G' →
    IsCompressedWithin τ a b G' S.pieceOne (2 * S.num) →
    Nat.card (ConnectedComponents (τ ⁻¹' G')) < 2 * S.num →
      Manifold3.IsBoundaryParallel G')
  (hess : ¬ (S.circle 0).Nullhomotopic)
  (hi : ∀ z : S.pieceOne, Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.pieceOne, M)) z))
  (θ : C(M, Circle)) {f : ℝ → ℝ} (hf : Continuous f)
  (hfθ : ∀ t, θ (S.plane (0, t)) = Circle.exp (f t)) {c : Circle}
  (hc : ∀ p : ℤ, θ (S.plane (0, p)) = c) (hpiece : ∀ z ∈ S.pieceOne, θ z ≠ 1)
  (hcross : ∀ j k : ℤ, f ((2 * j : ℤ) : ℝ) = f ((2 * k : ℤ) : ℝ) → j = k)

include hor hbd hflat hτ hP hΨ hmin hess hi hf hfθ hc hpiece hcross in
/-- **The band homomorphism of the split along a pushed tubed surface.**  `h` is the surface in
the first piece modulo all circles, sends the letters into their image, each circle to a
conjugate of its letter or the inverse, and has the range of the surface, in which all strands of
the piece lie; the two ends of each strand have one letter and different strands different
letters. -/
theorem exists_tubeSplit_bandHom {l : ℕ} (hl : Odd l) (hn : 2 ≤ S.num)
    (htube : IsPathConnected (S.tubedAt l)) [PathConnectedSpace (S.tubeSplit hl hn).surface]
    (x₀ : (S.tubeSplit hl hn).surface)
    (hmal : ∀ h, h * (S.tubeSplit hl hn).periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈
        ((S.tubeSplit hl hn).periodHom x₀).range →
      h ∈ ((S.tubeSplit hl hn).periodHom x₀).range) :
    let T := S.tubeSplit hl hn
    let K := T.circleKernel x₀ univ
    ∃ (U : Type) (_ : Finite U) (idx : ↥(univ : Set ℕ) → U)
      (h : Monoid.Coprod (FundamentalGroup T.surface x₀ ⧸ K) (FreeGroup U) →*
        FundamentalGroup T.pieceOne (Set.inclusion inter_subset_left x₀)),
      Surjective idx ∧
      (∀ k k' : (univ : Set ℕ), (k : ℕ) ≡ k' [MOD 2 * T.num] → idx k = idx k') ∧
      (∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * T.num]) ∧
      (∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → (k' : ℕ) ≡ k + 1 [MOD 2 * T.num] →
        idx k' = idx k) ∧
      (∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → Odd (k' : ℕ) → idx k = idx k' →
        (k : ℕ) ≡ k' [MOD 2 * T.num]) ∧
      (∀ g, ∃ k ∈ K, h (.inl (QuotientGroup.mk g)) = T.surfaceHomOne x₀ (g * k)) ∧
      (∀ u, h (.inr (FreeGroup.of u)) ∈ K.map (T.surfaceHomOne x₀)) ∧
      h.range = (T.surfaceHomOne x₀).range ∧ (∀ j, T.strandOne x₀ j ∈ h.range) ∧
      ∀ (k : (univ : Set ℕ)) (f : C(Circle, T.surface)), (∀ u, (f u : M) = T.circle k u) →
        ∀ y, RepresentsLoop y f → ∃ d ∈ (T.surfaceHomOne x₀).range,
          T.surfaceHomOne x₀ y = d * h (.inr (.of (idx k))) * d⁻¹ ∨
            T.surfaceHomOne x₀ y = d * (h (.inr (.of (idx k))))⁻¹ * d⁻¹ := by
  intro T K
  obtain ⟨E₀, H, hH0, hH1, hHp, hfix⟩ := S.exists_tubedAt_homeomorph_pushedTube hl
  let E : S.tubedAt l ≃ₜ T.surface :=
    E₀.trans (Homeomorph.setCongr (S.tubeSplit_surface hl hn).symm)
  obtain ⟨x, rfl⟩ := E.surjective x₀
  have := isPathConnected_iff_pathConnectedSpace.1 htube
  obtain ⟨U, hU, idx₀, h₀, hidx, hmod₀, hpair₀, hpair₀', hdef₀, hlet₀, hrange₀, hcirc₀⟩ :=
    S.exists_pairingHom hor hbd hflat hτ hP hΨ hmin hess hl htube x (hi _)
  -- the group of the tubed surface in that of the piece, pushed
  set κ₀ := FundamentalGroup.map (⟨Set.inclusion (union_subset inter_subset_left
    (S.annulus_subset_pieceOne hl)), continuous_inclusion _⟩ : C(S.tubedAt l, S.pieceOne)) x
  let ιT : C(T.surface, T.pieceOne) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let F : C(S.tubedAt l, S.pieceOne) := ((S.pushedIncl l).comp ιT).comp (E : C(S.tubedAt l, T.surface))
  let Hh : (⟨Set.inclusion (union_subset inter_subset_left (S.annulus_subset_pieceOne hl)),
      continuous_inclusion _⟩ : C(S.tubedAt l, S.pieceOne)).Homotopy F :=
    { toFun := fun p => ⟨H p, hHp p⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun y => Subtype.ext (hH0 y)
      map_one_left := fun y => Subtype.ext (hH1 y) }
  let push : FundamentalGroup T.pieceOne (ιT (E x)) ≃* FundamentalGroup S.pieceOne (F x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (S.pushedIncl l) (ιT (E x)))
      (S.bijective_map_pushedIncl hl _)
  let Φ : FundamentalGroup S.pieceOne (Set.inclusion (union_subset inter_subset_left
      (S.annulus_subset_pieceOne hl)) x) ≃* FundamentalGroup T.pieceOne (ιT (E x)) :=
    (fundamentalGroupMulEquivOfPath (Hh.evalAt x)).trans push.symm
  let eE : FundamentalGroup (S.tubedAt l) x ≃* FundamentalGroup T.surface (E x) :=
    MulEquiv.ofBijective (FundamentalGroup.map (E : C(S.tubedAt l, T.surface)) x)
      (FundamentalGroup.map_homeomorph_bijective E x)
  have hκ : ∀ g, T.surfaceHomOne (E x) (eE g) = Φ (κ₀ g) := fun g => by
    apply push.injective
    show _ = push (push.symm _)
    rw [push.apply_symm_apply]
    refine Eq.trans ?_ (map_eq_mulEquivOfPath_evalAt Hh x g)
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    rfl
  -- the numbers of the circles
  have hm : 0 < S.num - 1 := by omega
  have hTnum : T.num = S.num - 1 := rfl
  let rep : ℕ → ℕ := fun k =>
    if k % (2 * (S.num - 1)) = 0 then 2 * (S.num - 1) else k % (2 * (S.num - 1))
  have hrep : ∀ k, 1 ≤ rep k ∧ rep k ≤ 2 * (S.num - 1) ∧
      rep k ≡ k [MOD 2 * (S.num - 1)] := fun k => by
    have := Nat.mod_lt k (show 0 < 2 * (S.num - 1) by omega)
    simp only [rep]
    split_ifs with h
    · exact ⟨by omega, le_rfl, by rw [Nat.ModEq, Nat.mod_self, h]⟩
    · exact ⟨by omega, this.le, Nat.mod_modEq _ _⟩
  have hrepeq : ∀ {k k'}, k ≡ k' [MOD 2 * (S.num - 1)] → rep k = rep k' := fun {k k'} h => by
    simp only [rep, show k % (2 * (S.num - 1)) = k' % (2 * (S.num - 1)) from h]
  have hsep : ∀ {r s : ℕ}, r < s + 2 * S.num → s < r + 2 * S.num →
      r ≡ s [MOD 2 * S.num] → r = s := fun {r s} h1 h2 h => by
    obtain ⟨d, hd⟩ := Nat.modEq_iff_dvd.1 h
    push_cast at hd
    rcases lt_trichotomy d 0 with h0 | rfl | h0
    · nlinarith
    · omega
    · nlinarith
  let ψ : ℕ → S.otherCircles l := fun k => ⟨rep k + l + 1, fun h => by
      have := hsep (by have := hrep k; omega) (by omega) h
      omega, fun h => by
      have := hsep (by have := hrep k; omega) (by omega) h
      have := hrep k
      omega⟩
  have hψcirc : ∀ k, S.circle (ψ k) = T.circle k := fun k => by
    rw [← T.circle_eq_of_modEq (k := rep k) (l := k) (hrep k).2.2,
      S.tubeSplit_circle hl hn (hrep k).1 (hrep k).2.1]
  have hψonto : ∀ i : S.otherCircles l, ∃ k, (i : ℕ) ≡ ψ k [MOD 2 * S.num] := fun i => by
    set r : ℤ := ((i : ℤ) - l - 1) % (2 * S.num) with hr
    have h0 := Int.emod_nonneg ((i : ℤ) - l - 1) (show (2 * S.num : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos ((i : ℤ) - l - 1) (show (0 : ℤ) < 2 * S.num by omega)
    have hd : (2 * S.num : ℤ) ∣ r - ((i : ℤ) - l - 1) := (Int.dvd_sub_self_of_emod_eq rfl)
    have hne0 : r ≠ 0 := fun h => i.2.2 (Nat.modEq_iff_dvd.2 (by
      push_cast
      rw [h] at hd
      convert hd using 1
      ring))
    have hne1 : r ≠ 2 * S.num - 1 := fun h => i.2.1 (Nat.modEq_iff_dvd.2 (by
      push_cast
      rw [h] at hd
      have h2 := Int.dvd_sub hd (dvd_refl (2 * S.num : ℤ))
      rw [show (l : ℤ) - i = (2 * S.num - 1 - ((i : ℤ) - l - 1)) - 2 * S.num by ring]
      exact h2))
    refine ⟨r.toNat, Nat.modEq_iff_dvd.2 ?_⟩
    have hk : rep r.toNat = r.toNat := by
      have := hrep r.toNat
      simp only [rep]
      rcases Nat.lt_or_ge r.toNat (2 * (S.num - 1)) with h | h
      · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
      · rw [show r.toNat = 2 * (S.num - 1) by omega, Nat.mod_self, if_pos rfl]
    show ((2 * S.num : ℕ) : ℤ) ∣ ((rep r.toNat + l + 1 : ℕ) : ℤ) - (i : ℤ)
    rw [hk]
    push_cast
    rw [show ((r.toNat : ℕ) : ℤ) = r from Int.toNat_of_nonneg h0]
    convert hd using 1
    ring
  have hψinj : ∀ {k k'}, (ψ k : ℕ) ≡ ψ k' [MOD 2 * S.num] → k ≡ k' [MOD 2 * T.num] :=
    fun {k k'} h => by
      have := hsep (r := rep k + l + 1) (s := rep k' + l + 1) (by have := hrep k; omega)
        (by have := hrep k'; omega) h
      have e : rep k = rep k' := by omega
      exact (hrep k).2.2.symm.trans (e ▸ (hrep k').2.2)
  have hE : ∀ (k : ℕ) u (z : S.tubedAt l), (z : M) = T.circle k u → (E z : M) = T.circle k u :=
    fun k u z hz => by
      rw [← hψcirc] at hz ⊢
      exact (hH1 z).symm.trans (hfix u _ (S.rimAngle_notMem_band (ψ k).2) 1 z hz)
  have hEsymm : ∀ (k : ℕ) u (y : T.surface), (y : M) = T.circle k u →
      (E.symm y : M) = T.circle k u := fun k u y hy => by
    have hz : T.circle k u ∈ S.tubedAt l :=
      hψcirc k ▸ Or.inl (S.circle_mem_surface _ u)
    rw [show y = E ⟨_, hz⟩ from Subtype.ext (hy.trans (hE k u ⟨_, hz⟩ rfl).symm),
      E.symm_apply_apply]
  -- the kernels
  let K₀ := S.circleKernel x (S.otherCircles l)
  have hKK : K₀.map eE.toMonoidHom = K := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.2 ?_) ?_
    · refine le_of_le_of_eq (S.circleKernel_le_of_representsLoop
        ((QuotientGroup.mk' K).comp eE.toMonoidHom) fun i hi' g hg => ?_) ?_
      · obtain ⟨k, hk⟩ := hψonto ⟨i, hi'⟩
        obtain ⟨y, hy⟩ := exists_representsLoop x g
        refine ⟨y, hy, (QuotientGroup.eq_one_iff _).2
          (T.mem_circleKernel_of_representsLoop (mem_univ k) _ (fun u => ?_)
            (hy.map (E : C(S.tubedAt l, T.surface))))⟩
        refine hE k u _ ?_
        rw [hg, ← hψcirc, S.circle_eq_of_modEq hk]
      · rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    · have : (K₀.map eE.toMonoidHom).Normal :=
        Subgroup.Normal.map inferInstance _ eE.surjective
      refine le_of_le_of_eq (T.circleKernel_le_of_representsLoop
        (QuotientGroup.mk' (K₀.map eE.toMonoidHom)) fun k _ g hg => ?_) (QuotientGroup.ker_mk' _)
      let g₀ : C(Circle, S.tubedAt l) := (E.symm : C(T.surface, S.tubedAt l)).comp g
      obtain ⟨y, hy⟩ := exists_representsLoop x g₀
      refine ⟨eE y, ?_, (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_map_of_mem _
        (S.mem_circleKernel_of_representsLoop (ψ k).2 g₀ (fun u =>
          (hEsymm k u (g u) (hg u)).trans (by rw [hψcirc])) hy))⟩
      have h := hy.map (E : C(S.tubedAt l, T.surface))
      rwa [show (E : C(S.tubedAt l, T.surface)).comp g₀ = g from
        ContinuousMap.ext fun u => E.apply_symm_apply (g u)] at h
  let q := QuotientGroup.congr K₀ K eE hKK
  let A : Monoid.Coprod (FundamentalGroup T.surface (E x) ⧸ K) (FreeGroup U) →*
      Monoid.Coprod (FundamentalGroup (S.tubedAt l) x ⧸ K₀) (FreeGroup U) :=
    Monoid.Coprod.lift (Monoid.Coprod.inl.comp q.symm.toMonoidHom) Monoid.Coprod.inr
  let h := Φ.toMonoidHom.comp (h₀.comp A)
  have hinl : ∀ g, h (.inl (QuotientGroup.mk (eE g))) = Φ (h₀ (.inl (QuotientGroup.mk g))) :=
    fun g => by
      simp only [h, A, MonoidHom.comp_apply, Monoid.Coprod.lift_apply_inl]
      show Φ (h₀ (.inl (q.symm _))) = _
      congr 3
      exact q.symm_apply_eq.2 rfl
  have hinr : ∀ w, h (.inr w) = Φ (h₀ (.inr w)) := fun w => by
    simp [h, A]
  let idx : ↥(univ : Set ℕ) → U := fun k => idx₀ (ψ k)
  have hmod : ∀ k k' : (univ : Set ℕ), (k : ℕ) ≡ k' [MOD 2 * T.num] → idx k = idx k' :=
    fun k k' hkk => congrArg idx₀ (Subtype.ext (by
      show rep (k : ℕ) + l + 1 = rep (k' : ℕ) + l + 1
      rw [hrepeq hkk]))
  have hpair : ∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * T.num] := fun k => by
    obtain ⟨i, hi', hne⟩ := hpair₀ (ψ k)
    obtain ⟨k', hk'⟩ := hψonto i
    refine ⟨⟨k', mem_univ _⟩, (hmod₀ _ _ hk').symm.trans hi', fun hkk => hne (hk'.trans ?_)⟩
    show rep k' + l + 1 ≡ rep (k : ℕ) + l + 1 [MOD 2 * S.num]
    rw [hrepeq hkk]
  have hcirc : ∀ (k : (univ : Set ℕ)) (g : C(Circle, T.surface)),
      (∀ u, (g u : M) = T.circle k u) → ∀ y, RepresentsLoop y g →
        ∃ d ∈ (T.surfaceHomOne (E x)).range,
          T.surfaceHomOne (E x) y = d * h (.inr (.of (idx k))) * d⁻¹ ∨
            T.surfaceHomOne (E x) y = d * (h (.inr (.of (idx k))))⁻¹ * d⁻¹ := by
    intro k g hg y hy
    let g₀ : C(Circle, S.tubedAt l) := (E.symm : C(T.surface, S.tubedAt l)).comp g
    obtain ⟨y₀, hy₀⟩ := exists_representsLoop x g₀
    have h' := hy₀.map (E : C(S.tubedAt l, T.surface))
    rw [show (E : C(S.tubedAt l, T.surface)).comp g₀ = g from
      ContinuousMap.ext fun u => E.apply_symm_apply (g u)] at h'
    obtain ⟨d, rfl⟩ := isConj_iff.1 (h'.isConj hy)
    obtain ⟨_, ⟨d₀, rfl⟩, hd₀⟩ := hcirc₀ (ψ k) g₀
      (fun u => (hEsymm k u (g u) (hg u)).trans (by rw [hψcirc])) y₀ hy₀
    refine ⟨T.surfaceHomOne (E x) (d * eE d₀), ⟨_, rfl⟩, ?_⟩
    have key : ∀ z, κ₀ y₀ = κ₀ d₀ * z * (κ₀ d₀)⁻¹ → T.surfaceHomOne (E x) (d * eE y₀ * d⁻¹) =
        T.surfaceHomOne (E x) (d * eE d₀) * Φ z * (T.surfaceHomOne (E x) (d * eE d₀))⁻¹ :=
      fun z hz => by
        rw [map_mul, map_mul, map_mul, map_inv, hκ y₀, hκ d₀, hz, map_mul, map_mul, map_inv]
        group
    rw [hinr]
    rcases hd₀ with hd₀ | hd₀
    · exact Or.inl (key _ hd₀)
    · refine Or.inr ?_
      rw [← map_inv Φ]
      exact key _ hd₀
  have hrange : h.range = (T.surfaceHomOne (E x)).range := by
    have hA : A.range = ⊤ := by
      rw [Monoid.Coprod.range_eq, eq_top_iff, ← Monoid.Coprod.range_inl_sup_range_inr]
      refine sup_le_sup ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨q z, show A (.inl (q z)) = _ by simp [A]⟩
      · simp [A]
    rw [MonoidHom.range_comp, MonoidHom.range_comp, hA, ← MonoidHom.range_eq_map, hrange₀]
    ext z
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨eE g, hκ g⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨g, rfl⟩ := eE.surjective g
      exact ⟨κ₀ g, ⟨g, rfl⟩, (hκ g).symm⟩
  -- the crossings in the turned angle
  have hplane : ∀ t, T.plane (0, t) = S.plane (0, mergeAngle (S.num - 1) l t) := fun t => by
    show T.torus (_, unitAngle (S.num - 1) t) = _
    rw [S.tubeSplit_torus hl hn, S.tubeTurn_unitAngle]
    rfl
  have hcT : ∀ p : ℤ, θ (T.plane (0, p)) = c := fun p => by
    obtain ⟨z, hz⟩ := exists_mergeAngle_eq hm l p
    rw [hplane, hz, hc]
  have hcrossT : ∀ j k : ℤ, f (mergeAngle (S.num - 1) l ((2 * j : ℤ) : ℝ)) =
      f (mergeAngle (S.num - 1) l ((2 * k : ℤ) : ℝ)) → j = k := fun j k hjk => by
    obtain ⟨z, hz⟩ := exists_mergeAngle_eq hm l (2 * j)
    obtain ⟨z', hz'⟩ := exists_mergeAngle_eq hm l (2 * k)
    obtain ⟨i, hi'⟩ := hl
    have e : (2 * j + l - 1 + 2 * z : ℤ) = 2 * (j + i + z) := by omega
    have e' : (2 * k + l - 1 + 2 * z' : ℤ) = 2 * (k + i + z') := by omega
    rw [e] at hz
    rw [e'] at hz'
    rw [hz, hz'] at hjk
    rw [← hcross _ _ hjk] at hz'
    have h := (strictMono_mergeAngle hm l).injective (hz.trans hz'.symm)
    have : (2 * j : ℤ) = 2 * k := by exact_mod_cast h
    omega
  have hiT : Injective (T.pieceHomOne (E x)) := by
    intro g g' hgg
    refine push.injective (hi _ ?_)
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨p', rfl⟩ := Path.Homotopic.Quotient.mk_surjective g'
    exact hgg
  obtain ⟨hadj, hstrand⟩ := T.idx_and_strand_of_pairing θ
    (hf.comp (continuous_mergeAngle hm l)) (fun t => by rw [hplane, hfθ]; rfl) hcT
    (fun z hz => hpiece z hz.1) (E x) hcrossT hmal hiT hmod hpair
    (fun u => h (.inr (.of u))) hcirc
  have hodd : ∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → Odd (k' : ℕ) → idx k = idx k' →
      (k : ℕ) ≡ k' [MOD 2 * T.num] := fun k k' hk hk' hkk => by
    rcases hpair₀' (ψ k) (ψ k') (ψ ((k : ℕ) + 1)) hkk.symm
      (hadj k ⟨(k : ℕ) + 1, mem_univ _⟩ hk (Nat.ModEq.refl _)) with h1 | h1 | h1
    · exact (hψinj h1).symm
    · have h2 := (hψinj h1).of_mul_right T.num
      rw [Nat.ModEq, Nat.succ_mod_two_eq_zero_iff.2 (Nat.odd_iff.1 hk), Nat.odd_iff.1 hk] at h2
      omega
    · have h2 := (hψinj h1).of_mul_right T.num
      rw [Nat.ModEq, Nat.succ_mod_two_eq_zero_iff.2 (Nat.odd_iff.1 hk), Nat.odd_iff.1 hk'] at h2
      omega
  refine ⟨U, hU, idx, h, fun u => ?_, hmod, hpair, hadj, hodd, fun g => ?_, fun u => ?_, hrange,
    fun j => hrange.symm ▸ hstrand j, hcirc⟩
  · obtain ⟨i, rfl⟩ := hidx u
    obtain ⟨k, hk⟩ := hψonto i
    exact ⟨⟨k, mem_univ _⟩, (hmod₀ _ _ hk).symm⟩
  · obtain ⟨g, rfl⟩ := eE.surjective g
    obtain ⟨k, hk, hg⟩ := hdef₀ g
    exact ⟨eE k, hKK ▸ Subgroup.mem_map_of_mem _ hk, by rw [hinl, hg, ← hκ, map_mul]⟩
  · obtain ⟨k, hk, hku⟩ := hlet₀ u
    exact ⟨eE k, hKK ▸ Subgroup.mem_map_of_mem _ hk, by rw [hκ, hku, hinr]⟩

end CyclicSurgery.Split

end
