/-
Straightening an embedding of a half space near a point of its plane.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Embeddings of a half space that agree on the plane

Two embeddings of a piece of the half space `0 ≤ s` into a Hausdorff space which agree on the
plane `s = 0` agree near a point of the plane after a small isotopy relative to the image of the
plane.  With `Θ` the comparison map, extended by the identity below the plane, and `P` a small
shift downwards, the commutator `P⁻¹ Θ P Θ⁻¹` is the identity below the plane and is `Θ⁻¹` near
the point.

Route: the commutator with a shift; neither uniqueness of collars nor isotopy extension is used.

## Main results

* `DefectTQFT.exists_halfSpace_commutator`: the isotopy of space.
* `DefectTQFT.exists_isotopic_straightening`: two embeddings made equal near a point.
-/

open Set Filter Function Topology Metric
open scoped unitInterval

noncomputable section

namespace DefectTQFT

/-- The shift downwards by the part `τ` of half the distance to the outside of the ball of radius
`r`. -/
def downShift (r τ : ℝ) (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) :=
  (p.1, p.2.1, p.2.2 - τ * (max 0 (r - ‖p‖) / 2))

theorem downShift_of_le {r τ : ℝ} {p : ℝ × ℝ × ℝ} (hp : r ≤ ‖p‖) : downShift r τ p = p := by
  simp [downShift, max_eq_left (sub_nonpos.2 hp)]

theorem continuous_downShift (r : ℝ) :
    Continuous fun q : I × (ℝ × ℝ × ℝ) => downShift r q.1 q.2 := by
  unfold downShift
  fun_prop

/-- The shift is bounded below in both of its arguments. -/
theorem norm_sub_le_downShift {r : ℝ} (hr : 0 ≤ r) {τ τ' : I} (p q : ℝ × ℝ × ℝ) :
    ‖p - q‖ ≤ 2 * ‖downShift r τ p - downShift r τ' q‖ + r * |(τ : ℝ) - τ'| := by
  set φ : (ℝ × ℝ × ℝ) → ℝ := fun z => max 0 (r - ‖z‖) / 2 with hφ
  have h1 : |φ p - φ q| ≤ ‖p - q‖ / 2 := by
    have := abs_max_sub_max_le_abs (r - ‖p‖) (r - ‖q‖) 0
    have h := abs_norm_sub_norm_le p q
    simp only [hφ, ← sub_div, abs_div, abs_two]
    rw [max_comm 0, max_comm 0]
    rw [sub_sub_sub_cancel_left, abs_sub_comm ‖q‖] at this
    linarith
  have h2 : |φ q| ≤ r / 2 := by
    rw [abs_of_nonneg (by positivity)]
    have : max 0 (r - ‖q‖) ≤ r := max_le hr (by linarith [norm_nonneg q])
    simp only [hφ]
    linarith
  have h3 : |(τ : ℝ) * φ p - τ' * φ q| ≤ ‖p - q‖ / 2 + r / 2 * |(τ : ℝ) - τ'| := by
    rw [show (τ : ℝ) * φ p - τ' * φ q = τ * (φ p - φ q) + ((τ : ℝ) - τ') * φ q by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg τ.2.1]
      exact (mul_le_mul τ.2.2 h1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h4 : p - q = (downShift r τ p - downShift r τ' q) +
      ((0 : ℝ), (0 : ℝ), (τ : ℝ) * φ p - τ' * φ q) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [downShift, hφ]
    ring
  have h5 : ‖((0 : ℝ), (0 : ℝ), (τ : ℝ) * φ p - τ' * φ q)‖ = |(τ : ℝ) * φ p - τ' * φ q| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have h6 := norm_add_le (downShift r τ p - downShift r τ' q)
    ((0 : ℝ), (0 : ℝ), (τ : ℝ) * φ p - τ' * φ q)
  rw [← h4, h5] at h6
  linarith

theorem surjective_downShift {r : ℝ} (hr : 0 ≤ r) (τ : I) : Surjective (downShift r τ) := by
  intro y
  set g : ℝ → ℝ := fun s => (downShift r τ (y.1, y.2.1, s)).2.2 with hg
  have hle : ∀ s, g s ≤ s ∧ s - r / 2 ≤ g s := fun s => by
    have h0 : (0 : ℝ) ≤ max 0 (r - ‖(y.1, y.2.1, s)‖) := le_max_left _ _
    have h1 : max 0 (r - ‖(y.1, y.2.1, s)‖) ≤ r :=
      max_le hr (by linarith [norm_nonneg (y.1, y.2.1, s)])
    simp only [hg, downShift]
    constructor <;> nlinarith [τ.2.1, τ.2.2]
  have hgc : Continuous g := by
    simp only [hg, downShift]
    fun_prop
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show y.2.2 ≤ y.2.2 + r / 2 by linarith)
    hgc.continuousOn (show y.2.2 ∈ Icc (g y.2.2) (g (y.2.2 + r / 2)) from
      ⟨(hle _).1, by linarith [(hle (y.2.2 + r / 2)).2]⟩)
  exact ⟨(y.1, y.2.1, s), Prod.ext rfl (Prod.ext rfl hs)⟩

/-- The shifts of all amounts as a homeomorphism of the cylinder on space. -/
theorem exists_shift_homeomorph {r : ℝ} (hr : 0 ≤ r) :
    ∃ G : I × (ℝ × ℝ × ℝ) ≃ₜ I × (ℝ × ℝ × ℝ), ∀ q, G q = (q.1, downShift r q.1 q.2) := by
  set F : I × (ℝ × ℝ × ℝ) → I × (ℝ × ℝ × ℝ) := fun q => (q.1, downShift r q.1 q.2)
  have hanti : AntilipschitzWith (2 + r.toNNReal) F :=
      AntilipschitzWith.of_le_mul_dist fun a b => by
    have h := norm_sub_le_downShift hr (τ := a.1) (τ' := b.1) a.2 b.2
    have h1 : dist a.1 b.1 ≤ dist (F a) (F b) := by
      rw [Prod.dist_eq (x := F a)]
      exact le_max_left _ _
    have h2 : dist (downShift r a.1 a.2) (downShift r b.1 b.2) ≤ dist (F a) (F b) := by
      rw [Prod.dist_eq (x := F a)]
      exact le_max_right _ _
    have h1' : |(a.1 : ℝ) - b.1| = dist a.1 b.1 := rfl
    rw [dist_eq_norm] at h2
    have h0 : 0 ≤ dist (F a) (F b) := dist_nonneg
    push_cast [Real.coe_toNNReal r hr]
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · nlinarith
    · rw [dist_eq_norm]
      nlinarith
  have hsurj : Surjective F := fun q => by
    obtain ⟨p, hp⟩ := surjective_downShift hr q.1 q.2
    exact ⟨(q.1, p), Prod.ext rfl hp⟩
  have hc : Continuous F := continuous_fst.prodMk (continuous_downShift r)
  set e := Equiv.ofBijective F ⟨hanti.injective, hsurj⟩
  exact ⟨⟨e, hc, (hanti.to_rightInverse e.right_inv).continuous⟩, fun q => rfl⟩

/-- **The commutator with a shift.**  A continuous injection `Θ` of a neighbourhood of `0` in
space which is the identity below the plane is undone near `0` by an isotopy of space with small
support that fixes the points below the plane. -/
theorem exists_halfSpace_commutator {Θ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U)
    (h0 : (0 : ℝ × ℝ × ℝ) ∈ U) (hΘ : ContinuousOn Θ U) (hinj : InjOn Θ U)
    (hid : ∀ p ∈ U, p.2.2 ≤ 0 → Θ p = p) {N : Set (ℝ × ℝ × ℝ)} (hN : N ∈ 𝓝 0) :
    ∃ (Ψ : I × (ℝ × ℝ × ℝ) ≃ₜ I × (ℝ × ℝ × ℝ)) (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ N ∧
      (∀ q, (Ψ q).1 = q.1) ∧
      (∀ p, Ψ (0, p) = (0, p)) ∧ (∀ τ p, p ∉ K → Ψ (τ, p) = (τ, p)) ∧
      (∀ τ p, p.2.2 ≤ 0 → Ψ (τ, p) = (τ, p)) ∧ ∀ᶠ p in 𝓝 0, (Ψ (1, Θ p)).2 = p := by
  have hΘ0 : Θ 0 = 0 := hid 0 h0 le_rfl
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), p ∈ U ∧ p ∈ N ∧ Θ p ∈ U ∧ Θ p ∈ N := by
    have hc := (hΘ.continuousAt (hU.mem_nhds h0))
    filter_upwards [hU.mem_nhds h0, hN, hc.preimage_mem_nhds (hΘ0.symm ▸ hU.mem_nhds h0),
      hc.preimage_mem_nhds (hΘ0.symm ▸ hN)] with p h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 hev
  obtain ⟨G, hG⟩ := exists_shift_homeomorph hr.le
  set B := closedBall (0 : ℝ × ℝ × ℝ) r with hB
  have hGout : ∀ τ p, p ∉ B → G (τ, p) = (τ, p) := fun τ p hp => by
    rw [hG, downShift_of_le (le_of_lt (not_le.1 fun h => hp (mem_closedBall_zero_iff.2 h)))]
  have hG0 : ∀ p, G (0, p) = (0, p) := fun p => by
    rw [hG]
    simp [downShift]
  have hGlow : ∀ τ p, p.2.2 ≤ 0 → (downShift r (τ : I) p).2.2 ≤ 0 := fun τ p hp => by
    have : 0 ≤ (τ : ℝ) * (max 0 (r - ‖p‖) / 2) := mul_nonneg τ.2.1 (by positivity)
    simp only [downShift]
    linarith
  have hGB : ∀ τ p, p ∈ B → (G (τ, p)).2 ∈ B := fun τ p hp => by
    by_contra h
    have e := hGout (G (τ, p)).1 (G (τ, p)).2 h
    rw [Prod.mk.eta] at e
    exact h (by rw [G.injective e]; exact hp)
  have hGU : ∀ q : I × (ℝ × ℝ × ℝ), q.2 ∈ U ↔ (G q).2 ∈ U := fun ⟨τ, p⟩ => by
    by_cases hp : p ∈ B
    · exact iff_of_true (hball hp).1 (hball (hGB τ p hp)).1
    · rw [hGout τ p hp]
  let e : I × U ≃ₜ {q : I × (ℝ × ℝ × ℝ) // q.2 ∈ U} :=
    { toFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      invFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let R : I × U ≃ₜ I × U := (e.trans (G.subtype hGU)).trans e.symm
  have hR : ∀ (τ : I) (p : U), ((R (τ, p)).1, ((R (τ, p)).2 : (ℝ × ℝ × ℝ))) =
      G (τ, (p : ℝ × ℝ × ℝ)) :=
    fun τ p => rfl
  have hj : IsOpenEmbedding fun p : U => Θ p := by
    refine .of_continuous_injective_isOpenMap hΘ.domRestrict
      (fun p q h => Subtype.ext (hinj p.2 q.2 h)) fun V hV => ?_
    rw [show (fun p : U => Θ p) '' V = Θ '' (Subtype.val '' V) by rw [image_image]]
    exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hU.isOpenMap_subtype_val V hV)
      (hΘ.mono (Subtype.coe_image_subset U V)) (hinj.mono (Subtype.coe_image_subset U V))
  set B' : Set U := {p | (p : ℝ × ℝ × ℝ) ∈ B} with hB'
  have hB'c : IsCompact B' := hU.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
    (isCompact_closedBall _ _) fun p hp => ⟨⟨p, (hball hp).1⟩, rfl⟩
  obtain ⟨T, hTj, hTout⟩ := Canon.exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hj) R
    (isCompact_univ.prod hB'c) fun q hq => by
      have h := (hR q.1 q.2).trans (hGout _ _ fun h => hq ⟨trivial, h⟩)
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext h₁ (Subtype.ext h₂)
  set Ψ := T.trans G.symm with hΨ
  have hout : ∀ (τ : I) p, p ∉ Θ '' B → T (τ, p) = (τ, p) := fun τ p hp => hTout _ (by
    rintro ⟨⟨τ', u⟩, ⟨-, hu⟩, h⟩
    exact hp ⟨u, hu, congrArg Prod.snd h⟩)
  have hin : ∀ (τ : I) p, p ∈ U → T (τ, Θ p) = (τ, Θ (downShift r τ p)) := fun τ p hp => by
    refine (hTj (τ, ⟨p, hp⟩)).trans ?_
    have h := hR τ ⟨p, hp⟩
    rw [hG] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (congrArg Θ h₂)
  refine ⟨Ψ, B ∪ Θ '' B, (isCompact_closedBall _ _).union
    ((isCompact_closedBall _ _).image_of_continuousOn (hΘ.mono fun p hp => (hball hp).1)),
    union_subset (fun p hp => (hball hp).2.1) (image_subset_iff.2 fun p hp => (hball hp).2.2.2),
    fun q => ?_, fun p => ?_, fun τ p hp => ?_, fun τ p hp => ?_, ?_⟩
  · obtain ⟨τ, p⟩ := q
    have hT1 : (T (τ, p)).1 = τ := by
      by_cases hp : p ∈ Θ '' B
      · obtain ⟨u, hu, rfl⟩ := hp
        rw [hin τ u (hball hu).1]
      · rw [hout τ p hp]
    show (G.symm (T (τ, p))).1 = τ
    refine Eq.trans ?_ hT1
    conv_rhs => rw [← G.apply_symm_apply (T (τ, p)), hG]
  · refine G.symm_apply_eq.2 ?_
    rw [hG0]
    show T (0, p) = (0, p)
    by_cases hp : p ∈ Θ '' B
    · obtain ⟨u, hu, rfl⟩ := hp
      rw [hin 0 u (hball hu).1]
      simp [downShift]
    · exact hout 0 p hp
  · refine G.symm_apply_eq.2 ?_
    show T (τ, p) = G (τ, p)
    rw [hout τ p fun h => hp (Or.inr h), hGout τ p fun h => hp (Or.inl h)]
  · refine G.symm_apply_eq.2 ?_
    show T (τ, p) = G (τ, p)
    by_cases hpB : p ∈ Θ '' B
    · obtain ⟨u, hu, rfl⟩ := hpB
      have hu0 : u.2.2 ≤ 0 := by
        by_contra hu0
        have := hid _ (hball hu).2.2.1 hp
        rw [hinj (hball hu).2.2.1 (hball hu).1 this] at hp
        exact hu0 hp
      have hd : downShift r τ u ∈ U := by
        have := (hball (hGB τ u hu)).1
        rwa [hG] at this
      rw [hid u (hball hu).1 hu0, hG]
      refine (congrArg T (Prod.ext rfl (hid u (hball hu).1 hu0).symm :
        ((τ, u) : I × (ℝ × ℝ × ℝ)) = (τ, Θ u))).trans ?_
      rw [hin τ u (hball hu).1, hid _ hd (hGlow τ u hu0)]
    · rw [hout τ p hpB, hGout τ p]
      intro h
      exact hpB ⟨p, h, hid p (hball h).1 hp⟩
  · have hlt : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), (downShift r 1 p).2.2 < 0 ∧ p ∈ B := by
      refine Eventually.and ((isOpen_lt (by unfold downShift; fun_prop)
        continuous_const).mem_nhds ?_)
        (closedBall_mem_nhds _ hr)
      simp [downShift, hr.le, hr]
    filter_upwards [hlt] with p hp
    have hd : downShift r 1 p ∈ U := by
      have := (hball (hGB 1 p hp.2)).1
      rwa [hG] at this
    rw [hΨ, Homeomorph.trans_apply, hin 1 p (hball hp.2).1]
    rw [show ((1 : I) : ℝ) = 1 from rfl, hid _ hd hp.1.le]
    have e : G (1, p) = (1, downShift r 1 p) := by rw [hG]; rfl
    rw [← e, G.symm_apply_apply]

/-- **Two embeddings of a half space made equal.**  Continuous injections `j` and `e` of pieces
of the half space `0 ≤ s`, the first open, which agree on the plane, agree near `0` after an
isotopy with small support that fixes the image of the plane. -/
theorem exists_isotopic_straightening {M : Type*} [TopologicalSpace M] [T2Space M]
    {j e : (ℝ × ℝ × ℝ) → M} {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hN0 : (0 : ℝ × ℝ × ℝ) ∈ N)
    (hj : IsOpenEmbedding fun p : {p : (ℝ × ℝ × ℝ) // p ∈ N ∧ 0 ≤ p.2.2} => j p)
    {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hU0 : (0 : ℝ × ℝ × ℝ) ∈ U) (he : ContinuousOn e (U ∩ {p | 0 ≤ p.2.2}))
    (heinj : InjOn e (U ∩ {p | 0 ≤ p.2.2})) (hagree : ∀ p ∈ U, p.2.2 = 0 → e p = j p)
    {O : Set M} (hO : O ∈ 𝓝 (j 0)) :
    ∃ h : M ≃ₜ M, Canon.IsIsotopicToIdRel (Oᶜ ∪ j '' (N ∩ {p | p.2.2 = 0})) h ∧
      ∀ᶠ p in 𝓝[{p | 0 ≤ p.2.2}] (0 : ℝ × ℝ × ℝ), h (e p) = j p := by
  classical
  set H : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.2.2} with hH
  let X := {p : (ℝ × ℝ × ℝ) // p ∈ N ∧ 0 ≤ p.2.2}
  let z : X := ⟨0, hN0, le_rfl⟩
  set jX : X → M := fun p => j p with hjX
  have : Nonempty X := ⟨z⟩
  let φ := IsOpenEmbedding.toOpenPartialHomeomorph jX hj
  -- a neighbourhood of zero that `e` carries into the image
  have hat : e 0 = j 0 := hagree 0 hU0 rfl
  have hev : ∀ᶠ p in 𝓝[H] (0 : ℝ × ℝ × ℝ), p ∈ U ∧ e p ∈ range jX :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hU0))
      (((he 0 ⟨hU0, show (0 : ℝ × ℝ × ℝ) ∈ H by simp [hH]⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hU0))
          self_mem_nhdsWithin)).preimage_mem_nhdsWithin
          (hat ▸ hj.isOpen_range.mem_nhds ⟨z, rfl⟩))
  obtain ⟨V, hV, hV0, hVH⟩ := mem_nhdsWithin.1 hev
  set θ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun p => ((φ.symm (e p) : X) : (ℝ × ℝ × ℝ)) with hθ
  have hjθ : ∀ p ∈ V ∩ H, j (θ p) = e p ∧ 0 ≤ (θ p).2.2 := fun p hp =>
    ⟨hj.toOpenPartialHomeomorph_right_inv jX (hVH hp).2, (φ.symm (e p)).2.2⟩
  have hθcont : ContinuousOn θ (V ∩ H) := continuous_subtype_val.comp_continuousOn
    (φ.continuousOn_symm.comp (he.mono fun p hp => ⟨(hVH hp).1, hp.2⟩) fun p hp => by
      simpa [φ] using (hVH hp).2)
  have hplane : ∀ p ∈ V, p.2.2 = 0 → p ∈ N → θ p = p := fun p hp h0 hpN => by
    have h := hagree p (hVH ⟨hp, h0.ge⟩).1 h0
    show ((φ.symm (e p) : X) : (ℝ × ℝ × ℝ)) = p
    rw [h]
    exact congrArg Subtype.val (hj.toOpenPartialHomeomorph_left_inv jX (x := ⟨p, hpN, h0.ge⟩))
  set Θ : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun p => if p.2.2 ≤ 0 then p else θ p with hΘdef
  have hΘeq : ∀ p ∈ V ∩ N, p ∈ H → Θ p = θ p := fun p hp hpH => by
    by_cases h : p.2.2 ≤ 0
    · rw [hΘdef]
      simp only [if_pos h]
      exact (hplane p hp.1 (le_antisymm h hpH) hp.2).symm
    · exact if_neg h
  have hs3 : Continuous fun p : (ℝ × ℝ × ℝ) => p.2.2 := by fun_prop
  have hΘ : ContinuousOn Θ (V ∩ N) := by
    refine ContinuousOn.if (fun p hp => ?_) continuousOn_id (hθcont.mono fun p hp => ⟨hp.1.1, ?_⟩)
    · exact (hplane p hp.1.1 (frontier_le_subset_eq hs3 continuous_const hp.2) hp.1.2).symm
    · exact closure_minimal (fun q hq => (not_le.1 hq).le) (isClosed_le continuous_const hs3) hp.2
  have hmix : ∀ p ∈ V ∩ N, ∀ q ∈ V ∩ N, p.2.2 ≤ 0 → 0 < q.2.2 → p ≠ θ q :=
      fun p hp q hq h h' he' => by
    have hp0 : p.2.2 = 0 := le_antisymm h (he' ▸ (hjθ q ⟨hq.1, h'.le⟩).2)
    have : e p = e q := by
      rw [hagree p (hVH ⟨hp.1, hp0.ge⟩).1 hp0, he', (hjθ q ⟨hq.1, h'.le⟩).1]
    have := heinj ⟨(hVH ⟨hp.1, hp0.ge⟩).1, hp0.ge⟩ ⟨(hVH ⟨hq.1, h'.le⟩).1, h'.le⟩ this
    rw [this] at hp0
    exact h'.ne' hp0
  have hinj : InjOn Θ (V ∩ N) := fun p hp q hq h => by
    simp only [hΘdef] at h
    split_ifs at h with h₁ h₂ h₂
    · exact h
    · exact absurd h (hmix p hp q hq h₁ (not_le.1 h₂))
    · exact absurd h.symm (hmix q hq p hp h₂ (not_le.1 h₁))
    · have hp' : p ∈ V ∩ H := ⟨hp.1, (not_le.1 h₁).le⟩
      have hq' : q ∈ V ∩ H := ⟨hq.1, (not_le.1 h₂).le⟩
      exact heinj ⟨(hVH hp').1, hp'.2⟩ ⟨(hVH hq').1, hq'.2⟩
        (by rw [← (hjθ p hp').1, h, (hjθ q hq').1])
  obtain ⟨P, hP, hPO⟩ := (mem_nhds_subtype _ z _).1
    (hj.continuous.continuousAt.preimage_mem_nhds (show O ∈ 𝓝 (jX z) from hO))
  obtain ⟨Ψ, K, hK, hKN, hfst, h0', hout, hlow, hlast⟩ := exists_halfSpace_commutator
    (hV.inter hN) ⟨hV0, hN0⟩ hΘ hinj (fun p _ h => if_pos h)
    (inter_mem (hN.mem_nhds hN0) hP)
  -- the isotopy in the piece of the half space
  have hiff : ∀ q : I × (ℝ × ℝ × ℝ), (q.2 ∈ N ∧ 0 ≤ q.2.2.2) ↔ ((Ψ q).2 ∈ N ∧ 0 ≤ (Ψ q).2.2.2) := by
    rintro ⟨τ, p⟩
    by_cases hfix : Ψ (τ, p) = (τ, p)
    · rw [hfix]
    have hmv : ∀ w : (ℝ × ℝ × ℝ), (Ψ (τ, p)).2 = w → Ψ (τ, w) ≠ (τ, w) := fun w hw h => hfix (by
      have e : Ψ (τ, p) = (τ, w) := Prod.ext (hfst _) hw
      rw [e, ← Ψ.injective (e.trans h.symm)])
    refine iff_of_true ⟨(hKN (by_contra fun h => hfix (hout τ p h))).1, ?_⟩
      ⟨(hKN (by_contra fun h => hmv _ rfl (hout τ _ h))).1, ?_⟩
    · exact (le_of_not_ge fun h => hfix (hlow τ p h))
    · exact (le_of_not_ge fun h => hmv _ rfl (hlow τ _ h))
  let c : I × X ≃ₜ {q : I × (ℝ × ℝ × ℝ) // q.2 ∈ N ∧ 0 ≤ q.2.2.2} :=
    { toFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      invFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  let F : I × X ≃ₜ I × X := (c.trans (Ψ.subtype hiff)).trans c.symm
  have hF : ∀ q, (F q).1 = q.1 := fun q => hfst _
  have hF2 : ∀ (τ : I) (x : X), (F (τ, x)).2.1 = (Ψ (τ, x.1)).2 := fun _ _ => rfl
  have hFs : ∀ q, (F.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← F.apply_symm_apply q, hF]
  let f : X ≃ₜ X :=
    { toFun := fun x => (F (1, x)).2
      invFun := fun x => (F.symm (1, x)).2
      left_inv := fun x => by
        show (F.symm (1, (F (1, x)).2)).2 = x
        rw [show ((1 : I), (F (1, x)).2) = F (1, x) from Prod.ext (hF (1, x)).symm rfl,
          F.symm_apply_apply]
      right_inv := fun x => by
        show (F (1, (F.symm (1, x)).2)).2 = x
        rw [show ((1 : I), (F.symm (1, x)).2) = F.symm (1, x) from Prod.ext (hFs (1, x)).symm rfl,
          F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set D : Set X := {x | x.1 ∈ K} with hD
  have hDc : IsCompact D := by
    have : D = Subtype.val ⁻¹' (K ∩ H) := ext fun x => ⟨fun h => ⟨h, x.2.2⟩, fun h => h.1⟩
    rw [this]
    exact IsInducing.subtypeVal.isCompact_preimage'
      (hK.inter_right (isClosed_le continuous_const hs3))
      fun p hp => ⟨⟨p, (hKN hp.1).1, hp.2⟩, rfl⟩
  have hiso : Canon.IsIsotopicToIdRel ({x : X | x.1.2.2 = 0} ∪ Dᶜ) f := by
    refine ⟨F, hF, fun x => Prod.ext (hF _) (Subtype.ext ?_), fun x => Prod.ext (hF _) rfl,
      fun τ x hx => Prod.ext (hF _) (Subtype.ext ?_)⟩
    · rw [hF2, h0']
    · rw [hF2]
      rcases hx with hx | hx
      · rw [hlow τ x (le_of_eq hx)]
      · rw [hout τ x hx]
  obtain ⟨h, hh, hhj, -⟩ := hiso.exists_extend hj hDc fun x hx => Or.inr hx
  refine ⟨h, hh.mono ?_, ?_⟩
  · refine union_subset_union (compl_subset_compl.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hPO (show x ∈ Subtype.val ⁻¹' P from (hKN hx).2)
    · rintro _ ⟨p, ⟨hpN, hp⟩, rfl⟩
      exact ⟨⟨p, hpN, hp.ge⟩, Or.inl hp, rfl⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((hV.inter hN).mem_nhds ⟨hV0, hN0⟩),
      mem_nhdsWithin_of_mem_nhds hlast, self_mem_nhdsWithin] with p hp hlast hpH
    rw [← (hjθ p ⟨hp.1, hpH⟩).1]
    show h (jX (φ.symm (e p))) = j p
    rw [hhj]
    have : (f (φ.symm (e p))).1 = p := by
      refine (hF2 1 _).trans ?_
      show (Ψ (1, θ p)).2 = p
      rw [← hΘeq p hp hpH]
      exact hlast
    exact congrArg j this

end DefectTQFT
