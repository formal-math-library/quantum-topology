/-
Collared one-dimensional bordisms are slabs of Moore bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedNormal
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedSlab
import Canon.Bridge.Proofs.Bord2.Geometry.Slab
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse

/-!
# Collared bordisms as Moore bordisms

Every collared oriented bordism of dimension one between two objects given as signed point sets is
the slab of a Moore bordism between them, by an orientation-preserving diffeomorphism which
respects the collars near the ends.

## Main results

* `Bridge.Bord2.exists_moore_of_agreeOn`: the construction, for any signs.
* `Bridge.Bord2.exists_moore`.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

section Oriented

variable {M N : ClosedOrientedManifold 0} {P Q : BordismPoints ℤˣ}

/-- The part of a map near a point of the incoming collar, where it is read by an increasing
time, preserves orientations into the cylinder on the source. -/
theorem exists_preservesAt_inCollar (W : BordismB M N)
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (heM : M.orientation.Preserves (Manifold.Orientation.ofOther P.toSubmanifold.orientation) eM)
    {F : W.carrier → ℝ × BordismAmbient} (hF : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × BordismAmbient) ∞ F)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t) {ε : ℝ}
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      F (W.inCollar p) = (h (collarProfile (p.1.1 0)), P.toSubmanifold.incl (eM p.2)))
    (p : EuclideanHalfSpace 1 × M.carrier) (hp : p.1.1 0 < ε) :
    ∃ g : W.carrier → P.toSubmanifold.cylinder.Space,
      P.toSubmanifold.cylinder.incl ∘ g =ᶠ[𝓝 (W.inCollar p)] F ∧
        MDifferentiableAt (𝓡∂ 1) (𝓡 1) g (W.inCollar p) ∧
        W.orientation.PreservesAt
          (Manifold.Orientation.ofOther P.toSubmanifold.cylinder.orientation) g (W.inCollar p) := by
  have hmem : F (W.inCollar p) ∈ P.toSubmanifold.cylinder.carrier := by
    rw [hin p hp]
    exact ⟨trivial, P.toSubmanifold.incl_mem _⟩
  set g : W.carrier → P.toSubmanifold.cylinder.Space := fun y =>
    P.toSubmanifold.cylinder.pointNear (P.toSubmanifold.cylinder.point _ hmem) (F y)
  have hO : IsOpen {z : EuclideanHalfSpace 1 × M.carrier | z.1.1 0 < ε} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hg : ∀ z : EuclideanHalfSpace 1 × M.carrier, z.1.1 0 < ε →
      P.toSubmanifold.cylinder.incl (g (W.inCollar z)) = F (W.inCollar z) := fun z hz =>
    P.toSubmanifold.cylinder.incl_pointNear _ (by
      rw [hin z hz]; exact ⟨trivial, P.toSubmanifold.incl_mem _⟩)
  have he : P.toSubmanifold.cylinder.incl ∘ g =ᶠ[𝓝 (W.inCollar p)] F := by
    rw [← W.isOpenEmbedding_inCollar.map_nhds_eq p]
    exact eventually_map.2 ((hO.eventually_mem hp).mono fun z hz => hg z hz)
  have hgd : MDifferentiableAt (𝓡∂ 1) (𝓡 1) g (W.inCollar p) :=
    (P.toSubmanifold.cylinder.contMDiffAt_of_incl
      (hF.contMDiffAt.congr_of_eventuallyEq he)).mdifferentiableAt (by simp)
  refine ⟨g, he, hgd, preservesAt_of_comp
    ((W.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp)) hgd
    (EventuallyEq.refl _ (g ∘ W.inCollar)) (W.preserves_inCollar p) ?_⟩
  have hc := hasMFDerivAt_time (f := h) p.1 (hh.differentiable (by simp) _).hasDerivAt
  refine SignedSubmanifold.preservesAt_prod_cylinder (g := eM)
    (hgd.comp p ((W.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp)))
    hc.mdifferentiableAt (eM.mdifferentiable (by simp) _)
    ((hO.eventually_mem hp).mono fun z hz => (hg z hz).trans (hin z hz))
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin _ (isPositiveFrame_halfLine _) ?_
    (heM p.2)
  rw [hc.mfderiv]
  show (0 : ℝ) < (deriv h (collarProfile (p.1.1 0)) * (1 / (1 + 2 * p.1.1 0) ^ 2)) *
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0
  have h0 : (0 : ℝ) < 1 + 2 * p.1.1 0 := by
    linarith [Manifold.halfLineCoord_nonneg p.1, show Manifold.halfLineCoord p.1 = p.1.1 0 from rfl]
  simpa using mul_pos (hd _) (inv_pos.2 (pow_pos h0 2))

/-- The part of a map near a point of the outgoing collar, where it is read by a decreasing time,
preserves orientations into the cylinder on the target. -/
theorem exists_preservesAt_outCollar (W : BordismB M N)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space)
    (heN : N.orientation.Preserves (Manifold.Orientation.ofOther Q.toSubmanifold.orientation) eN)
    {F : W.carrier → ℝ × BordismAmbient} (hF : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × BordismAmbient) ∞ F)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t) {ε : ℝ}
    (hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      F (W.outCollar p) = (h (1 - collarProfile (p.1.1 0)), Q.toSubmanifold.incl (eN p.2)))
    (p : EuclideanHalfSpace 1 × N.carrier) (hp : p.1.1 0 < ε) :
    ∃ g : W.carrier → Q.toSubmanifold.cylinder.Space,
      Q.toSubmanifold.cylinder.incl ∘ g =ᶠ[𝓝 (W.outCollar p)] F ∧
        MDifferentiableAt (𝓡∂ 1) (𝓡 1) g (W.outCollar p) ∧
        W.orientation.PreservesAt
          (Manifold.Orientation.ofOther Q.toSubmanifold.cylinder.orientation) g
          (W.outCollar p) := by
  have hmem : F (W.outCollar p) ∈ Q.toSubmanifold.cylinder.carrier := by
    rw [hout p hp]
    exact ⟨trivial, Q.toSubmanifold.incl_mem _⟩
  set g : W.carrier → Q.toSubmanifold.cylinder.Space := fun y =>
    Q.toSubmanifold.cylinder.pointNear (Q.toSubmanifold.cylinder.point _ hmem) (F y)
  have hO : IsOpen {z : EuclideanHalfSpace 1 × N.carrier | z.1.1 0 < ε} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hg : ∀ z : EuclideanHalfSpace 1 × N.carrier, z.1.1 0 < ε →
      Q.toSubmanifold.cylinder.incl (g (W.outCollar z)) = F (W.outCollar z) := fun z hz =>
    Q.toSubmanifold.cylinder.incl_pointNear _ (by
      rw [hout z hz]; exact ⟨trivial, Q.toSubmanifold.incl_mem _⟩)
  have he : Q.toSubmanifold.cylinder.incl ∘ g =ᶠ[𝓝 (W.outCollar p)] F := by
    rw [← W.isOpenEmbedding_outCollar.map_nhds_eq p]
    exact eventually_map.2 ((hO.eventually_mem hp).mono fun z hz => hg z hz)
  have hgd : MDifferentiableAt (𝓡∂ 1) (𝓡 1) g (W.outCollar p) :=
    (Q.toSubmanifold.cylinder.contMDiffAt_of_incl
      (hF.contMDiffAt.congr_of_eventuallyEq he)).mdifferentiableAt (by simp)
  have hpres : ((-halfLine).prod N.orientation).PreservesAt W.orientation W.outCollar p := by
    have h' := W.reverses_outCollar p
    rw [Manifold.Orientation.preservesAt_iff_other] at h' ⊢
    rw [Manifold.Orientation.neg_prod]
    exact (congrArg (PreservesOrientation _ _) (neg_neg (W.orientation.toFun (W.outCollar p)))).mp
      (preservesOrientation_neg_iff.2 h')
  refine ⟨g, he, hgd, preservesAt_of_comp
    ((W.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp)) hgd
    (EventuallyEq.refl _ (g ∘ W.outCollar)) hpres ?_⟩
  have hf : HasDerivAt (fun s => h (1 - s)) (-deriv h (1 - collarProfile (p.1.1 0)))
      (collarProfile (p.1.1 0)) := by
    have h' := ((hh.differentiable (by simp) (1 - collarProfile (p.1.1 0))).hasDerivAt).comp
      (collarProfile (p.1.1 0)) ((hasDerivAt_id' (collarProfile (p.1.1 0))).const_sub 1)
    exact h'.congr_deriv (by ring)
  have hc := hasMFDerivAt_time (f := fun s => h (1 - s)) p.1 hf
  refine SignedSubmanifold.preservesAt_prod_cylinder (g := eN)
    (hgd.comp p ((W.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp)))
    hc.mdifferentiableAt (eN.mdifferentiable (by simp) _)
    ((hO.eventually_mem hp).mono fun z hz => (hg z hz).trans (hout z hz))
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin _ (isPositiveFrame_neg_halfLine _) ?_
    (heN p.2)
  rw [hc.mfderiv]
  show (0 : ℝ) < ((-deriv h (1 - collarProfile (p.1.1 0))) * (1 / (1 + 2 * p.1.1 0) ^ 2)) *
    (-(EuclideanSpace.single 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) 0
  have h0 : (0 : ℝ) < 1 + 2 * p.1.1 0 := by
    linarith [Manifold.halfLineCoord_nonneg p.1, show Manifold.halfLineCoord p.1 = p.1.1 0 from rfl]
  simpa using mul_pos (hd _) (inv_pos.2 (pow_pos h0 2))

end Oriented

section Generic

variable {ε : Type} [InvolutiveNeg ε] {P Q : BordismPoints ε}
  {M N : Unoriented.BordismB.ClosedManifold 0}

/-- The points before `3 / 4` of an embedded bordism are those of the cylinder on its source. -/
theorem IsSlabMap.mem_cylinder_left {W : Unoriented.BordismB M N}
    {eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space} {eN : N.carrier → BordismAmbient}
    {F : W.carrier → ℝ × BordismAmbient} {h : ℝ → ℝ} {δ b : ℝ}
    (hs : IsSlabMap W (P.toSubmanifold.incl ∘ eM) eN F h δ b) {q : ℝ × BordismAmbient}
    (h0 : 0 ≤ q.1) (h1 : q.1 < 3 / 4) :
    q ∈ P.toSubmanifold.cylinder.carrier ↔ q ∈ range F := by
  constructor
  · intro hq
    obtain ⟨t, ht, htq⟩ := hs.exists_coord_low q.1 h0 h1
    obtain ⟨x, hx⟩ : ∃ x, eM x = P.toSubmanifold.point q.2 hq.2 := eM.surjective _
    exact ⟨W.inCollar (t, x), by rw [hs.apply_inCollar (t, x) ht, htq, comp_apply, hx]; rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hs.exists_inCollar x h1
    rw [hs.apply_inCollar p hp]
    exact ⟨trivial, P.toSubmanifold.incl_mem _⟩

/-- The late points of an embedded bordism are those of the cylinder on its target. -/
theorem IsSlabMap.mem_cylinder_right {W : Unoriented.BordismB M N}
    {eM : M.carrier → BordismAmbient} {eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space}
    {F : W.carrier → ℝ × BordismAmbient} {h : ℝ → ℝ} {δ b : ℝ}
    (hs : IsSlabMap W eM (Q.toSubmanifold.incl ∘ eN) F h δ b) {q : ℝ × BordismAmbient}
    (h0 : b < q.1) (h1 : q.1 ≤ 1) :
    q ∈ Q.toSubmanifold.cylinder.carrier ↔ q ∈ range F := by
  constructor
  · intro hq
    obtain ⟨t, ht, htq⟩ := hs.exists_coord_high q.1 h0 h1
    obtain ⟨x, hx⟩ : ∃ x, eN x = Q.toSubmanifold.point q.2 hq.2 := eN.surjective _
    exact ⟨W.outCollar (t, x), by rw [hs.apply_outCollar (t, x) ht, htq, comp_apply, hx]; rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hs.exists_outCollar x h0
    rw [hs.apply_outCollar p hp]
    exact ⟨trivial, Q.toSubmanifold.incl_mem _⟩

/-- A bordism embedded in the slab, together with a signed curve on its interior which agrees
with the cylinders on the ends, is the slab of a Moore bordism which agrees with these three. -/
theorem exists_moore_of_agreeOn {W : Unoriented.BordismB M N}
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space)
    {F : W.carrier → ℝ × BordismAmbient} {h : ℝ → ℝ} {δ b : ℝ}
    (hs : IsSlabMap W (P.toSubmanifold.incl ∘ eM) (Q.toSubmanifold.incl ∘ eN) F h δ b)
    {Pm : SignedSubmanifold ε 1 (ℝ × BordismAmbient)}
    (hPm : ∀ q : ℝ × BordismAmbient, q.1 ∈ Ioo 0 1 → (q ∈ Pm.carrier ↔ q ∈ range F))
    (hagP : SignedSubmanifold.AgreeOn
      ((Iio (3 / 4) ×ˢ univ) ∩ (Ioo (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient)))
      P.toSubmanifold.cylinder Pm)
    (hagQ : SignedSubmanifold.AgreeOn
      ((Ioi b ×ˢ univ) ∩ (Ioo (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient)))
      Q.toSubmanifold.cylinder Pm) :
    ∃ (Mo : MooreBordism P Q) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo),
      (∀ x, slabVal (ψ x) = F x) ∧
      SignedSubmanifold.AgreeOn (Iio (3 / 4) ×ˢ univ)
        (normalise Mo).toSubmanifold P.toSubmanifold.cylinder ∧
      SignedSubmanifold.AgreeOn (Ioi b ×ˢ univ)
        (normalise Mo).toSubmanifold Q.toSubmanifold.cylinder ∧
      SignedSubmanifold.AgreeOn (Ioo (0 : ℝ) 1 ×ˢ univ) (normalise Mo).toSubmanifold Pm ∧
      (∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
        ψ (W.inCollar p) = slabInCollar Mo (p.1, eM p.2)) ∧
      ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
        ψ (W.outCollar p) = slabOutCollar Mo (p.1, eN p.2) := by
  obtain ⟨hF, hFemb, hFd, hh, hhd, hδ, hb34, hb1, hin, hout, hh0, hh1, hlow, hlow', hhigh,
    hhigh', hI⟩ := id hs
  simp only [comp_apply] at hin hout
  -- the curve
  have hopen : ∀ s : Set ℝ, IsOpen s → IsOpen (s ×ˢ (univ : Set BordismAmbient)) := fun s hs =>
    hs.prod isOpen_univ
  set S₁ := SignedSubmanifold.glue P.toSubmanifold.cylinder Pm (hopen _ isOpen_Iio) (hopen _
      isOpen_Ioo) hagP
  have hS₁ : SignedSubmanifold.AgreeOn (Iio (3 / 4) ×ˢ univ) S₁ P.toSubmanifold.cylinder :=
    SignedSubmanifold.glue_agreeOn_left _ _ hagP
  have hS₁' : SignedSubmanifold.AgreeOn (Ioo (0 : ℝ) 1 ×ˢ univ) S₁ Pm :=
    SignedSubmanifold.glue_agreeOn_right _ _ hagP
  have hagS : SignedSubmanifold.AgreeOn
      ((Iio (1 : ℝ) ×ˢ (univ : Set BordismAmbient)) ∩ Ioi b ×ˢ univ) S₁ Q.toSubmanifold.cylinder :=
          by
    intro q hq
    have hq' : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient) :=
      ⟨⟨lt_trans (by linarith) (mem_Ioi.1 hq.2.1), hq.1.1⟩, trivial⟩
    exact ((hS₁'.mono (subset_refl _)) q hq').1.trans ((hagQ q ⟨hq.2, hq'⟩).1.symm) |> fun h1 =>
      ⟨h1, fun v a => ((hS₁' q hq').2 v a).trans ((hagQ q ⟨hq.2, hq'⟩).2 v a).symm⟩
  set S := SignedSubmanifold.glue S₁ Q.toSubmanifold.cylinder (hopen _ isOpen_Iio) (hopen _
      isOpen_Ioi) hagS
  have hSP : SignedSubmanifold.AgreeOn (Iio (3 / 4) ×ˢ univ) S P.toSubmanifold.cylinder :=
    ((SignedSubmanifold.glue_agreeOn_left _ _ hagS).mono fun q hq =>
      ⟨lt_trans (mem_Iio.1 hq.1) (by norm_num), trivial⟩).trans hS₁
  have hSQ : SignedSubmanifold.AgreeOn (Ioi b ×ˢ univ) S Q.toSubmanifold.cylinder :=
    SignedSubmanifold.glue_agreeOn_right _ _ hagS
  have hSm : SignedSubmanifold.AgreeOn (Ioo (0 : ℝ) 1 ×ˢ univ) S Pm :=
    ((SignedSubmanifold.glue_agreeOn_left _ _ hagS).mono fun q hq => ⟨hq.1.2, trivial⟩).trans hS₁'
  have hSmem : ∀ q, q ∈ S.carrier ∩ Icc 0 1 ×ˢ univ ↔ q ∈ range F := fun q => by
    by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
    · rw [mem_inter_iff, and_iff_left (show q ∈ Icc (0 : ℝ) 1 ×ˢ univ from ⟨hq, trivial⟩)]
      rcases lt_or_ge q.1 (3 / 4) with h' | h'
      · exact (hSP q ⟨h', trivial⟩).1.trans (hs.mem_cylinder_left hq.1 h')
      rcases lt_or_ge b q.1 with h'' | h''
      · exact (hSQ q ⟨h'', trivial⟩).1.trans (hs.mem_cylinder_right h'' hq.2)
      · exact (hSm q ⟨⟨by linarith, by linarith⟩, trivial⟩).1.trans
          (hPm q ⟨by linarith, by linarith⟩)
    · exact ⟨fun hS => absurd hS.2.1 hq, fun ⟨x, hx⟩ => absurd (hx ▸ (hI x).1) hq⟩
  have hScpt : IsCompact (S.carrier ∩ Icc 0 1 ×ˢ univ) := by
    rw [Set.ext hSmem]
    exact isCompact_range hF.continuous
  obtain ⟨Mo, hMo⟩ := exists_normalise_eq S hb1 hSP hSQ hScpt
  have hslab : ∀ q, q ∈ slabSet Mo ↔ q ∈ range F := fun q => by
    rw [slabSet, hMo]
    exact hSmem q
  set ψ₀ : W.carrier → Slab Mo := fun x => ⟨F x, (hslab _).2 ⟨x, rfl⟩⟩
  have hψs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ψ₀ := isSmoothDomain_slabVal.contMDiff_of_comp hF
  have hψb : Bijective ψ₀ := ⟨fun x y hxy => hFemb.injective (congrArg slabVal hxy), fun k => by
    obtain ⟨x, hx⟩ := (hslab _).1 (slabVal_mem k)
    exact ⟨x, isSmoothDomain_slabVal.injective hx⟩⟩
  set E := Equiv.ofBijective ψ₀ hψb
  -- collars
  obtain ⟨η, hη, hσ⟩ := (isCollarProfile_slab Mo).exists_eq
  obtain ⟨r₀, hr₀, hh0'⟩ := Metric.eventually_nhds_iff.1 hh0
  obtain ⟨r₁, hr₁, hh1'⟩ := Metric.eventually_nhds_iff.1 hh1
  set η' := min (min δ η) (min r₀ r₁)
  have hη' : 0 < η' := lt_min (lt_min hδ hη) (lt_min hr₀ hr₁)
  have hφ : ∀ t : EuclideanHalfSpace 1, t.1 0 < η' → t.1 0 < δ ∧
      slabProfile Mo (t.1 0) = collarProfile (t.1 0) ∧
      h (collarProfile (t.1 0)) = collarProfile (t.1 0) ∧
      h (1 - collarProfile (t.1 0)) = 1 - collarProfile (t.1 0) := fun t ht => by
    have h0 : 0 ≤ t.1 0 := Manifold.halfLineCoord_nonneg t
    have h1 := collarProfile_nonneg h0
    have h2 : collarProfile (t.1 0) ≤ t.1 0 := div_le_self h0 (by linarith)
    refine ⟨ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hσ _ h0
      (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))), hh0' ?_, hh1' ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
      linarith [(min_le_right (min δ η) (min r₀ r₁)).trans (min_le_left r₀ r₁)]
    · rw [Real.dist_eq, show (1 - collarProfile (t.1 0) - 1) = -collarProfile (t.1 0) by ring,
        abs_neg, abs_of_nonneg h1]
      linarith [(min_le_right (min δ η) (min r₀ r₁)).trans (min_le_right r₀ r₁)]
  have hcin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η' →
      ψ₀ (W.inCollar p) = slabInCollar Mo (p.1, eM p.2) := fun p hp => by
    obtain ⟨h1, h2, h3, -⟩ := hφ p.1 hp
    refine isSmoothDomain_slabVal.injective ?_
    show F (W.inCollar p) = (slabProfile Mo (Manifold.halfLineCoord p.1), P.toSubmanifold.incl (eM
        p.2))
    rw [hin p h1, h3, show Manifold.halfLineCoord p.1 = p.1.1 0 from rfl, h2]
  have hcout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η' →
      ψ₀ (W.outCollar p) = slabOutCollar Mo (p.1, eN p.2) := fun p hp => by
    obtain ⟨h1, h2, -, h4⟩ := hφ p.1 hp
    refine isSmoothDomain_slabVal.injective ?_
    show F (W.outCollar p) = (1 - slabProfile Mo (Manifold.halfLineCoord p.1), Q.toSubmanifold.incl
        (eN p.2))
    rw [hout p h1, h4, show Manifold.halfLineCoord p.1 = p.1.1 0 from rfl, h2]
  -- the inverse is smooth
  have hinv : ∀ x, ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ E.symm (ψ₀ x) := fun x => by
    rcases (𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · have hτ := (hI x).2 hx
      have hkint : (𝓡∂ 1).IsInteriorPoint (ψ₀ x) := by
        refine ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hk => ?_
        have hk' : ψ₀ x ∈ (𝓡∂ 1).boundary (Slab Mo) := hk
        rw [boundary_slab, image_slabInCollar_bottom, image_slabOutCollar_bottom] at hk'
        rcases hk' with hk' | hk'
        · exact hτ.1.ne' hk'
        · exact hτ.2.ne hk'
      have hinj : Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) ψ₀ x) := fun u v huv => hFd x (by
        have hd := mfderiv_comp x (isSmoothDomain_slabVal.contMDiff.mdifferentiableAt (by simp))
          (hψs.mdifferentiableAt (x := x) (by simp))
        exact (DFunLike.congr_fun hd u).trans ((congrArg _ huv).trans
          (DFunLike.congr_fun hd v).symm))
      have hbij : Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) ψ₀ x) := ⟨hinj,
        (LinearMap.injective_iff_surjective
          (f := (differential (𝓡∂ 1) (𝓡∂ 1) ψ₀ x).toLinearMap)).1 hinj⟩
      have hl := Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image hx hkint
        univ_mem hψs.contMDiffOn hbij
      exact contMDiffAt_of_comp hl contMDiffAt_id
        (Eventually.of_forall fun z => E.symm_apply_apply z)
    · have hx' : x ∈ (𝓡∂ 1).boundary W.carrier := hx
      rw [W.boundary_eq] at hx'
      rcases hx' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have hp0 : p.1.1 0 < η' := lt_of_eq_of_lt hp hη'
        rw [hcin p hp0]
        refine contMDiffAt_of_comp ((slabInCollar_spec Mo).1 _)
          (g := fun z => W.inCollar (z.1, eM.symm z.2))
          ((W.isLocalDiffeomorph_inCollar.contMDiff.comp
            (contMDiff_fst.prodMk (eM.symm.contMDiff.comp contMDiff_snd))).contMDiffAt) ?_
        have ho : ∀ᶠ z : EuclideanHalfSpace 1 × P.toSubmanifold.Space in 𝓝 (p.1, eM p.2), z.1.1 0 <
            η' :=
          (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
            continuous_const).eventually_mem hp0
        filter_upwards [ho] with z hz
        refine E.symm_apply_eq.2 ?_
        show _ = ψ₀ (W.inCollar (z.1, eM.symm z.2))
        rw [hcin _ hz, eM.apply_symm_apply]
      · have hp0 : p.1.1 0 < η' := lt_of_eq_of_lt hp hη'
        rw [hcout p hp0]
        refine contMDiffAt_of_comp ((slabOutCollar_spec Mo).1 _)
          (g := fun z => W.outCollar (z.1, eN.symm z.2))
          ((W.isLocalDiffeomorph_outCollar.contMDiff.comp
            (contMDiff_fst.prodMk (eN.symm.contMDiff.comp contMDiff_snd))).contMDiffAt) ?_
        have ho : ∀ᶠ z : EuclideanHalfSpace 1 × Q.toSubmanifold.Space in 𝓝 (p.1, eN p.2), z.1.1 0 <
            η' :=
          (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
            continuous_const).eventually_mem hp0
        filter_upwards [ho] with z hz
        refine E.symm_apply_eq.2 ?_
        show _ = ψ₀ (W.outCollar (z.1, eN.symm z.2))
        rw [hcout _ hz, eN.apply_symm_apply]
  let ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo :=
    ⟨E, hψs, fun k => by
      have := hinv (E.symm k)
      rwa [show ψ₀ (E.symm k) = k from E.apply_symm_apply k] at this⟩
  refine ⟨Mo, ψ, fun x => rfl, ?_, ?_, ?_, ⟨η', hη', hcin⟩, η', hη', hcout⟩ <;> rw [hMo]
  exacts [hSP, hSQ, hSm]

end Generic

variable {M N : ClosedOrientedManifold 0} {P Q : BordismPoints ℤˣ}

/-- Every collared oriented bordism of dimension one between embedded objects is the slab of a
Moore bordism. -/
theorem exists_moore (W : BordismB M N)
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (heM : M.orientation.Preserves (Manifold.Orientation.ofOther P.toSubmanifold.orientation) eM)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space)
    (heN : N.orientation.Preserves (Manifold.Orientation.ofOther Q.toSubmanifold.orientation) eN) :
    ∃ (Mo : MooreBordism P Q) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo),
      (∀ x, W.orientation.PreservesAt
        (Manifold.Orientation.ofOther (normalise Mo).toSubmanifold.orientation)
        (slabPoint ∘ ψ) x) ∧
      (∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
        ψ (W.inCollar p) = slabInCollar Mo (p.1, eM p.2)) ∧
      ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
        ψ (W.outCollar p) = slabOutCollar Mo (p.1, eN p.2) := by
  obtain ⟨F, h, ε, b, hs⟩ : ∃ (F : W.carrier → ℝ × BordismAmbient) (h : ℝ → ℝ) (ε b : ℝ),
      IsSlabMap W.forget (P.toSubmanifold.incl ∘ eM) (Q.toSubmanifold.incl ∘ eN) F h ε b :=
    exists_slab_map W.forget (eM := P.toSubmanifold.incl ∘ eM)
      (P.toSubmanifold.contMDiff_incl.comp eM.contMDiff)
      (P.toSubmanifold.incl_injective.comp eM.injective) (eN := Q.toSubmanifold.incl ∘ eN)
      (Q.toSubmanifold.contMDiff_incl.comp eN.contMDiff)
      (Q.toSubmanifold.incl_injective.comp eN.injective)
  have hF : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × BordismAmbient) ∞ F := hs.contMDiff
  have hFemb : IsClosedEmbedding F := hs.isClosedEmbedding
  have hFd : ∀ x : W.carrier, Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × BordismAmbient) F x) :=
    hs.injective_mfderiv
  have hh := hs.contDiff_time
  have hhd := hs.deriv_time_pos
  have hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      F (W.inCollar p) = (h (collarProfile (p.1.1 0)), P.toSubmanifold.incl (eM p.2)) :=
    hs.apply_inCollar
  have hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      F (W.outCollar p) = (h (1 - collarProfile (p.1.1 0)), Q.toSubmanifold.incl (eN p.2)) :=
    hs.apply_outCollar
  have hlow : ∀ x : W.carrier, (F x).1 < 3 / 4 → ∃ p : EuclideanHalfSpace 1 × M.carrier,
      p.1.1 0 < ε ∧ W.inCollar p = x := hs.exists_inCollar
  have hlow' := hs.exists_coord_low
  have hhigh : ∀ x : W.carrier, b < (F x).1 → ∃ p : EuclideanHalfSpace 1 × N.carrier,
      p.1.1 0 < ε ∧ W.outCollar p = x := hs.exists_outCollar
  have hhigh' := hs.exists_coord_high
  have hint : ∀ x : W.carrier, (F x).1 ∈ Ioo 0 1 → (𝓡∂ 1).IsInteriorPoint x := fun _ hx =>
    hs.isInteriorPoint hx
  let Wi : TopologicalSpace.Opens W.carrier :=
    ⟨(𝓡∂ 1).interior W.carrier, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩
  set oi := W.orientation.restrictOpens Wi
  have hFi : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × BordismAmbient) ∞ fun x : Wi => F x :=
    hF.comp contMDiff_subtype_val
  obtain ⟨Pm, hPm, e, he, heo⟩ := SignedSubmanifold.exists_of_isEmbedding
    finrank_euclideanSpace_fin oi.toOther hFi (hFemb.isEmbedding.comp IsEmbedding.subtypeVal)
    (fun x => by
      show Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × BordismAmbient) (F ∘ Subtype.val) x)
      rw [mfderiv_comp x (hF.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
        Manifold.mfderiv_opens_subtype_val]
      exact hFd _)
    (fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2)
  have hPm' : ∀ q, q ∈ Pm.carrier ↔ ∃ x, (𝓡∂ 1).IsInteriorPoint x ∧ F x = q := fun q => by
    rw [hPm]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, x.2, hx⟩, fun ⟨x, hx, hq⟩ => ⟨⟨x, hx⟩, hq⟩⟩
  have hval : ∀ x : Wi, oi.PreservesAt W.orientation (Subtype.val : Wi → W.carrier) x :=
    W.orientation.restrictOpens_preserves Wi
  have hvald : ∀ x : Wi, MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (Subtype.val : Wi → W.carrier) x :=
    fun x => contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hPm0 : ∀ q : ℝ × BordismAmbient, q.1 ∈ Ioo 0 1 → (q ∈ Pm.carrier ↔ q ∈ range F) :=
    fun q hq => (hPm' q).trans
      ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hint x (hx ▸ hq), hx⟩⟩
  -- the overlaps
  have hagP : SignedSubmanifold.AgreeOn
      ((Iio (3 / 4) ×ˢ univ) ∩ (Ioo (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient)))
      P.toSubmanifold.cylinder Pm := by
    refine SignedSubmanifold.AgreeOn.symm (SignedSubmanifold.agreeOn_of_preservesOrientationAt
      (X := Wi) (o := oi.toOther) ((isOpen_Iio.prod isOpen_univ).inter
        (isOpen_Ioo.prod isOpen_univ)) (fun q hq => ?_) fun q hq hqP => ?_)
    · exact (hPm0 q hq.2.1).trans (hs.mem_cylinder_left (W := W.forget) hq.2.1.1.le hq.1.1).symm
    · obtain ⟨x, rfl⟩ : ∃ x : Wi, F x = q := by rwa [hPm] at hqP
      obtain ⟨p, hp, hpx⟩ := hlow (x : W.carrier) hq.1.1
      obtain ⟨g, hge, hgd, hgo⟩ := exists_preservesAt_inCollar W eM heM hF hh hhd hin p hp
      rw [hpx] at hge hgd hgo
      refine ⟨x, e, g ∘ Subtype.val, he x, ?_, e.mdifferentiable (by simp) x,
        hgd.comp x (hvald x), heo x, ?_⟩
      · exact EventuallyEq.trans (Eventually.of_forall he : Pm.incl ∘ e =ᶠ[𝓝 x] fun y => F y)
          (hge.comp_tendsto continuous_subtype_val.continuousAt).symm
      · exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
          ((hgo.comp (hval x) hgd (hvald x)))
  have hagQ : SignedSubmanifold.AgreeOn
      ((Ioi b ×ˢ univ) ∩ (Ioo (0 : ℝ) 1 ×ˢ (univ : Set BordismAmbient))) Q.toSubmanifold.cylinder
          Pm := by
    refine SignedSubmanifold.AgreeOn.symm (SignedSubmanifold.agreeOn_of_preservesOrientationAt
      (X := Wi) (o := oi.toOther) ((isOpen_Ioi.prod isOpen_univ).inter
        (isOpen_Ioo.prod isOpen_univ)) (fun q hq => ?_) fun q hq hqP => ?_)
    · exact (hPm0 q hq.2.1).trans (hs.mem_cylinder_right (W := W.forget) hq.1.1 hq.2.1.2.le).symm
    · obtain ⟨x, rfl⟩ : ∃ x : Wi, F x = q := by rwa [hPm] at hqP
      obtain ⟨p, hp, hpx⟩ := hhigh (x : W.carrier) hq.1.1
      obtain ⟨g, hge, hgd, hgo⟩ := exists_preservesAt_outCollar W eN heN hF hh hhd hout p hp
      rw [hpx] at hge hgd hgo
      refine ⟨x, e, g ∘ Subtype.val, he x, ?_, e.mdifferentiable (by simp) x,
        hgd.comp x (hvald x), heo x, ?_⟩
      · exact EventuallyEq.trans (Eventually.of_forall he : Pm.incl ∘ e =ᶠ[𝓝 x] fun y => F y)
          (hge.comp_tendsto continuous_subtype_val.continuousAt).symm
      · exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
          ((hgo.comp (hval x) hgd (hvald x)))
  obtain ⟨Mo, ψ₁, hψ₁, hSP, hSQ, hSm, hcin₁, hcout₁⟩ := exists_moore_of_agreeOn (W := W.forget)
    (M := M.forget) (N := N.forget) eM eN (F := F) (h := h) (δ := ε) (b := b) hs
    (Pm := Pm) hPm0 hagP hagQ
  let ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo := ψ₁
  have hψ : ∀ x : W.carrier, slabVal (ψ x) = F x := hψ₁
  have hcin : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      ψ (W.inCollar p) = slabInCollar Mo (p.1, eM p.2) := hcin₁
  have hcout : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      ψ (W.outCollar p) = slabOutCollar Mo (p.1, eN p.2) := hcout₁
  refine ⟨Mo, ψ, fun x => ?_, hcin, hcout⟩
  have hgs : MDifferentiableAt (𝓡∂ 1) (𝓡 1) (slabPoint ∘ ψ) x :=
    ((normalise Mo).toSubmanifold.contMDiffAt_of_incl
      (g := slabPoint ∘ ψ) (hF.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall
          hψ))).mdifferentiableAt (by simp)
  show W.orientation.PreservesAt _ (slabPoint ∘ ψ) x
  rcases lt_or_ge (F x).1 (3 / 4) with h' | h'
  · obtain ⟨p, hp, rfl⟩ := hlow x h'
    obtain ⟨g, hge, hgd, hgo⟩ := exists_preservesAt_inCollar W eM heM hF hh hhd hin p hp
    refine SignedSubmanifold.preservesAt_of_agreeOn (g' := slabPoint ∘ ψ)
      finrank_euclideanSpace_fin (hSP.symm) ?_ (hge.trans (Eventually.of_forall fun y => (hψ
          y).symm)) hgd hgs
      hgo
    rw [show P.toSubmanifold.cylinder.incl (g (W.inCollar p)) = F (W.inCollar p) from
        hge.self_of_nhds]
    exact ⟨h', trivial⟩
  rcases lt_or_ge b (F x).1 with h'' | h''
  · obtain ⟨p, hp, rfl⟩ := hhigh x h''
    obtain ⟨g, hge, hgd, hgo⟩ := exists_preservesAt_outCollar W eN heN hF hh hhd hout p hp
    refine SignedSubmanifold.preservesAt_of_agreeOn (g' := slabPoint ∘ ψ)
      finrank_euclideanSpace_fin (hSQ.symm) ?_ (hge.trans (Eventually.of_forall fun y => (hψ
          y).symm)) hgd hgs
      hgo
    rw [show Q.toSubmanifold.cylinder.incl (g (W.outCollar p)) = F (W.outCollar p) from
        hge.self_of_nhds]
    exact ⟨h'', trivial⟩
  · have hx : (F x).1 ∈ Ioo 0 1 := ⟨by linarith, by linarith [hs.lt_one]⟩
    set x' : Wi := ⟨x, hint x hx⟩
    refine preservesAt_of_comp (f := (Subtype.val : Wi → W.carrier)) (p := x') (hvald x') hgs
      (EventuallyEq.refl _ _) (hval x') ?_
    refine SignedSubmanifold.preservesAt_of_agreeOn (P := Pm) (g := e)
      finrank_euclideanSpace_fin (hSm.symm) ?_ (Eventually.of_forall fun y => (he y).trans (hψ
          y).symm)
      (e.mdifferentiable (by simp) x') (hgs.comp x' (hvald x'))
      ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_)
    · rw [he x']
      exact ⟨hx, trivial⟩
    · exact heo x'

end Bridge.Bord2
