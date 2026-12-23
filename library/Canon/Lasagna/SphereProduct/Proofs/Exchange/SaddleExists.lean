/-
The saddle between two parallels of a component, as a cobordism and as a framed diagram.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.CoverField
import Canon.Lasagna.SphereProduct.Proofs.Exchange.CoverShell
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidDegree
import Canon.Lemmas.Lasagna.GlTwo.Reading.Mirror

/-!
# The saddle exists

Over every smooth double cover with a regular branch point there is a link cobordism that joins two
parallels of a component of a tube to one closed curve, the other parallels standing still.  Every
such cobordism is the surface of a diagram out of the cable, with its framing.

## Main results

* `Lasagna.exists_saddleCobordism`: the cobordism.
* `Lasagna.exists_saddleDiagram`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open FurtherProofs.LasagnaAlgebra (mirrorCobordism mem_mirrorCobordism mirrorMap_mirrorMap)

noncomputable section

namespace Lasagna

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n m m' : ℕ} {q : Fin n → ℕ} {i : Fin n} {G : ℝ × ℝ → ℂ} {s : ℝ → ℂ} {δ : ℝ}

/-- A smooth double cover with a regular branch point is at rest beyond the ends, after a change of
the time that does not change its levels. -/
theorem exists_isRestedCover (hG : Knot.IsBraidCover G s δ) (hGs : ContDiff ℝ ∞ G)
    (hreg : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ, G (t, θ) = 0 → Surjective (fderiv ℝ G (t, θ))) :
    ∃ G', IsRestedCover G' ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, G' (t, θ) = G (t, θ) := by
  set η := min δ (1 / 4)
  have hη : 0 < η := lt_min hG.margin_pos (by norm_num)
  have hηδ : η ≤ δ := min_le_left _ _
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hlow : ∀ t ∈ Icc 0 η, ∀ θ, G (t, θ) = 1 / 144 := fun t ht =>
    hG.eq_of_le t ⟨ht.1, ht.2.trans hηδ⟩
  have hhigh : ∀ t ∈ Icc (1 - η) 1, ∀ θ, G (t, θ) = s θ ^ 2 := fun t ht =>
    hG.eq_of_ge t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨τ, hτ, h0, h1, -, hmem, hcase⟩ := Knot.exists_restTime hη
  have hleft : ∀ t ≤ η, ∀ θ, G (τ t, θ) = 1 / 144 := fun t ht θ => by
    rcases hcase t with h | h | h
    · exact hlow _ ⟨(hmem t).1, h.symm ▸ ht⟩ θ
    · exact hlow _ ⟨(hmem t).1, h.2⟩ θ
    · linarith [h.1]
  have hright : ∀ t, 1 - η ≤ t → ∀ θ, G (τ t, θ) = s θ ^ 2 := fun t ht θ => by
    rcases hcase t with h | h | h
    · exact hhigh _ ⟨h.symm ▸ ht, (hmem t).2⟩ θ
    · linarith [h.1]
    · exact hhigh _ ⟨h.2, (hmem t).2⟩ θ
  have hmid : ∀ t, η < t → t < 1 - η → τ t = t := fun t h2 h3 => by
    rcases hcase t with h | h | h
    · exact h
    · linarith [h.1]
    · linarith [h.1]
  refine ⟨fun p => G (τ p.1, p.2), ⟨hGs.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd),
    fun t θ => hG.periodic _ θ, ?_, ⟨η, hη, fun t θ => ⟨fun h => hleft t h θ, fun h => ?_⟩⟩,
    fun θ => ?_⟩, fun t ht θ => ?_⟩
  · rintro ⟨t, θ⟩ h
    have h' : G (τ t, θ) = 0 := h
    have ht1 : η < t := by
      by_contra hn
      rw [hleft t (not_lt.1 hn)] at h'
      norm_num at h'
    have ht2 : t < 1 - η := by
      by_contra hn
      rw [hright t (not_lt.1 hn)] at h'
      exact hG.root_ne_zero θ (pow_eq_zero_iff two_ne_zero |>.1 h')
    have hev : (fun p : ℝ × ℝ => G (τ p.1, p.2)) =ᶠ[𝓝 (t, θ)] G := by
      filter_upwards [(continuous_fst.tendsto (t, θ)).eventually (Ioo_mem_nhds ht1 ht2)] with p hp
      rw [hmid p.1 hp.1 hp.2]
    rw [hev.fderiv_eq]
    exact hreg t ⟨by linarith, by linarith⟩ θ (hmid t ht1 ht2 ▸ h')
  · show G (τ t, θ) = G (τ 1, θ)
    rw [hright t h, hright 1 (by linarith)]
  · show G (τ 1, θ) ≠ 0
    rw [hright 1 (by linarith)]
    exact pow_ne_zero 2 (hG.root_ne_zero θ)
  · show G (τ t, θ) = G (t, θ)
    rcases le_or_gt t η with h | h
    · rw [hleft t h, hlow t ⟨ht.1, h⟩]
    rcases le_or_gt (1 - η) t with h' | h'
    · rw [hright t h', hhigh t ⟨h', ht.2⟩]
    · rw [hmid t h h']

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}

/-- The points of the saddle at one height are the zeros of its equations. -/
theorem stereoInv_mem_coverLevel_iff {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    Knot.stereoInv x ∈ coverLevel T.toSphere (q, 0) i G t ↔
      x ∈ T.zeroSet fun j p => coverMovie q i G j (t, p) := by
  constructor
  · rintro (⟨⟨j, a⟩, hj, θ, e⟩ | ⟨θ, z, hz, e⟩)
    · rcases a with a | a
      · exact ⟨j, (θ, copyRadius a), (if_neg hj).trans (placePolynomial_eq_zero.2 ⟨a, a.2, rfl⟩),
          (Knot.stereoInv_injective e).symm⟩
      · exact a.elim0
    · exact ⟨i, (θ, z), (if_pos rfl).trans (sub_eq_zero.2 hz), (Knot.stereoInv_injective e).symm⟩
  · rintro ⟨j, ⟨θ, z⟩, hz, rfl⟩
    by_cases hj : j = i
    · subst hj
      exact .inr ⟨θ, z, sub_eq_zero.1 ((if_pos rfl).symm.trans hz), rfl⟩
    · obtain ⟨a, ha, rfl⟩ := placePolynomial_eq_zero.1 ((if_neg hj).symm.trans hz)
      exact .inl ⟨⟨j, .inl ⟨a, ha⟩⟩, hj, θ, rfl⟩

/-- The velocity of a curve of space, seen in the sphere. -/
theorem velocity_stereoInv_comp {γ : ℝ → E3} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (a : ℝ) :
    (⟨Knot.stereoInv (γ t), a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => Knot.stereoInv (γ u)) t (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) (sphere (0 : E4) 1)) = spaceVec (γ t) (a • deriv γ t) := by
  have h := mfderiv_comp t (Knot.contMDiff_stereoInv.mdifferentiable (by simp) (γ t))
    hγ.mdifferentiableAt
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ γ) t (1 : ℝ) =
    mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (γ t) (a • deriv γ t)
  rw [h, mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
  exact (map_smul (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (γ t)) a _).symm

/-- A link of space with the directions of a cable of parallels along the components runs forwards
along them. -/
theorem exists_forwards (hX : (cable T.toSphere (q, 0)).tangents =
    {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨X.toSphere i t,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (X.toSphere i) t (1 : ℝ)⟩}) (k : Fin m) (u : ℝ) :
    ∃ j, ∃ x < q j, ∃ θ, ∃ v : ℝ × ℂ, T j (θ, (copyRadius x : ℂ)) = X k u ∧
      fderiv ℝ (T j) (θ, (copyRadius x : ℂ)) v = deriv (X k) u ∧ 0 < v.1 := by
  have hmem : (⟨X.toSphere k u, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (X.toSphere k) u (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) (sphere (0 : E4) 1)) ∈ (cable T.toSphere (q, 0)).tangents := by
    rw [hX]
    exact ⟨k, u, 1, one_pos, rfl⟩
  obtain ⟨⟨j, a⟩, t, c, hc, e⟩ := hmem
  rcases a with a | a
  · have hγ : HasDerivAt (fun t => T j (1 * t, ((copyRadius a : ℝ) : ℂ)))
        (fderiv ℝ (T j) (1 * t, ((copyRadius a : ℝ) : ℂ)) (1, 0)) t := by
      have h1 : HasDerivAt (fun t : ℝ => ((1 * t, ((copyRadius a : ℝ) : ℂ)) : ℝ × ℂ)) (1, 0) t := by
        have h := (hasDerivAt_id t).const_mul (1 : ℝ)
        rw [mul_one] at h
        exact h.prodMk (hasDerivAt_const t _)
      exact ((T.contDiff_apply j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1
    have e1 := velocity_stereoInv_comp ((X.contDiff k).differentiable (by simp) u) 1
    have e2 := velocity_stereoInv_comp hγ.differentiableAt c
    have e3 := spaceVec_injective (e1.symm.trans (e.trans e2))
    refine ⟨j, a, a.2, 1 * t, c • (1, 0), e3.1.symm, ?_, by simpa using hc⟩
    rw [map_smul, ← hγ.deriv, ← e3.2, one_smul]
  · exact a.elim0

/-- The strands of a cable of parallels along the components. -/
theorem strandCurve_along {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) n} (T : Knot.Tube L)
    (a : Strand ((q, 0) : (Fin n → ℕ) × (Fin n → ℕ))) (t : ℝ) :
    strandCurve T a t = T a.1 (t, a.point) := by
  obtain ⟨j, a | a⟩ := a
  · exact congrArg (fun u => T j (u, (copyRadius a : ℂ))) (one_mul t)
  · exact a.elim0

/-- At the beginning the saddle has the points of the cable. -/
theorem IsRestedCover.coverLevel_zero (hG : IsRestedCover G) (hq : q i = 2) :
    coverLevel T.toSphere (q, 0) i G 0 = (cable T.toSphere (q, 0)).carrier := by
  obtain ⟨δ, hδ, hrest⟩ := hG.rest
  ext p
  rw [mem_cable_carrier_iff]
  have hsq : ∀ z : ℂ, (z - 7 / 12) ^ 2 = 1 / 144 ↔ z = copyRadius 0 ∨ z = copyRadius 1 := by
    intro z
    have e : (z - 7 / 12) ^ 2 - 1 / 144 = (z - copyRadius 0) * (z - copyRadius 1) := by
      norm_num [copyRadius]
      ring
    rw [← sub_eq_zero, e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp only [strandCurve_along]
  constructor
  · rintro (⟨a, -, θ, rfl⟩ | ⟨θ, z, hz, rfl⟩)
    · exact ⟨a, θ, rfl⟩
    · rw [(hrest 0 θ).1 hδ.le, hsq] at hz
      rcases hz with rfl | rfl
      · exact ⟨⟨i, .inl ⟨0, by simp [hq]⟩⟩, θ, rfl⟩
      · exact ⟨⟨i, .inl ⟨1, by simp [hq]⟩⟩, θ, rfl⟩
  · rintro ⟨⟨j, a⟩, θ, rfl⟩
    by_cases hj : j = i
    · subst hj
      rcases a with ⟨a, ha⟩ | a
      · refine .inr ⟨θ, (copyRadius a : ℂ), ?_, rfl⟩
        rw [(hrest 0 θ).1 hδ.le, hsq]
        have ha' : a < 2 := hq ▸ ha
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · exact a.elim0
    · exact .inl ⟨_, hj, θ, rfl⟩

/-- **The saddle as a cobordism** between the mirror images of the cable and of a link that runs
forwards along the end of the double cover. -/
theorem exists_saddleCobordism (hq : q i = 2) (hG : Knot.IsBraidCover G s δ)
    (hGs : ContDiff ℝ ∞ G)
    (hreg : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ, G (t, θ) = 0 → Surjective (fderiv ℝ G (t, θ)))
    (hX : (cable T.toSphere (q, 0)).tangents = GlTwo.RoundLink.tangents ⟨m, X.mirror.toSphere⟩)
    (hY : ∀ x, x ∈ Y.mirror.carrier ↔ Knot.stereoInv x ∈ coverLevel T.toSphere (q, 0) i G 1)
    (hYd : ∀ k u, ∃ j p v, T j p = Y.mirror k u ∧ fderiv ℝ (T j) p v = deriv (Y.mirror k) u ∧
      0 < v.1) :
    ∃ S : Knot.LinkCobordism X Y, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔
      Knot.stereoInv (Knot.mirrorMap x) ∈ coverLevel T.toSphere (q, 0) i G t := by
  obtain ⟨G', hG', he⟩ := exists_isRestedCover hG hGs hreg
  have hlev : ∀ t ∈ Icc (0 : ℝ) 1, coverLevel T.toSphere (q, 0) i G' t =
      coverLevel T.toSphere (q, 0) i G t := fun t ht => by
    simp only [coverLevel, he t ht]
  have hX0 : X.mirror.carrier = T.zeroSet fun j p => coverMovie q i G' j (0, p) := by
    ext x
    rw [← stereoInv_mem_coverLevel_iff, hG'.coverLevel_zero hq, carrier_eq_of_tangents hX,
      Knot.stereoInv_injective.mem_set_image]
  have hY1 : Y.mirror.carrier = T.zeroSet fun j p => coverMovie q i G' j (1, p) := by
    ext x
    rw [← stereoInv_mem_coverLevel_iff, hY, hlev 1 (by simp)]
  obtain ⟨δ', hδ', hrest⟩ := hG'.rest
  obtain ⟨S, hS⟩ := (hG'.isTubeMovie q i).exists_linkCobordism T
    (hG'.isZeroLink (fun θ => by rw [(hrest 0 θ).1 hδ'.le]; norm_num) hX0 fun k u => by
      obtain ⟨j, x, -, θ, v, h⟩ := exists_forwards hX k u
      exact ⟨j, _, v, h⟩)
    (hG'.isZeroLink hG'.end_ne_zero hY1 hYd)
  have key : ∀ {A : Knot.Link (𝓡 3) E3 m} {B : Knot.Link (𝓡 3) E3 m'} (_ : A = X) (_ : B = Y)
      (S : Knot.LinkCobordism A B), ∃ S' : Knot.LinkCobordism X Y, S'.carrier = S.carrier := by
    rintro _ _ rfl rfl S
    exact ⟨S, rfl⟩
  obtain ⟨S', hS'⟩ := key (FurtherProofs.LasagnaAlgebra.mirror_mirror X)
    (FurtherProofs.LasagnaAlgebra.mirror_mirror Y) (mirrorCobordism S)
  refine ⟨S', fun x t ht => ?_⟩
  rw [hS', mem_mirrorCobordism, hS, ← stereoInv_mem_coverLevel_iff, hlev t ht]

/-- **The saddle as a diagram** out of the cable, with its framing, over every cobordism with the
points of the double cover. -/
theorem exists_saddleDiagram (hq : q i = 2) (hG : Knot.IsBraidCover G s δ) (hGs : ContDiff ℝ ∞ G)
    (hreg : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ, G (t, θ) = 0 → Surjective (fderiv ℝ G (t, θ)))
    (hX : (cable T.toSphere (q, 0)).tangents = GlTwo.RoundLink.tangents ⟨m, X.mirror.toSphere⟩)
    {S : Knot.LinkCobordism X Y} (hS : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔
      Knot.stereoInv (Knot.mirrorMap x) ∈ coverLevel T.toSphere (q, 0) i G t) :
    ∃ (K' : SphereLink) (E : Diagram (fun _ : Unit => cable T.toSphere (q, 0)) K'),
      K'.tangents = GlTwo.RoundLink.tangents ⟨m', Y.mirror.toSphere⟩ ∧ E.IsShellOf S ∧
        E.surface.carrier = coverShell T.toSphere (q, 0) i G := by
  obtain ⟨G', hG', he⟩ := exists_isRestedCover hG hGs hreg
  have hlev : ∀ t ∈ Icc (0 : ℝ) 1, coverLevel T.toSphere (q, 0) i G' t =
      coverLevel T.toSphere (q, 0) i G t := fun t ht => by
    simp only [coverLevel, he t ht]
  have hS' : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ (mirrorCobordism S).carrier ↔
      x ∈ T.zeroSet fun j p => coverMovie q i G' j (t, p) := fun x t ht => by
    rw [mem_mirrorCobordism, hS _ t ht, mirrorMap_mirrorMap, ← hlev t ht,
      stereoInv_mem_coverLevel_iff]
  obtain ⟨K', E, hK', hE⟩ := (hG'.isTubeMovie q i).exists_isShellOver_of_source hS'
    (N := coverField i G') hG'.contDiff_coverField hG'.periodic_coverField
    (fun j t _ p hp => hG'.fderiv_coverField_ne_zero j hp) hX
    (by
      rintro _ ⟨⟨j, a | a⟩, θ, rfl⟩
      · have hz : j = i → ((copyRadius a : ℝ) : ℂ) = copyRadius 0 ∨
            ((copyRadius a : ℝ) : ℂ) = copyRadius 1 := fun hj => by
          obtain ⟨a, ha⟩ := a
          have ha' : a < 2 := hq ▸ hj ▸ ha
          rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
        have hN := hG'.coverField_zero (i := i) j θ hz
        refine ⟨j, (θ, (copyRadius a : ℂ)), ?_, by rw [hN], ?_⟩
        · have hmem : Knot.stereoInv (T j (θ, (copyRadius a : ℂ))) ∈
              coverLevel T.toSphere (q, 0) i G' 0 := by
            rw [hG'.coverLevel_zero hq, mem_cable_carrier_iff]
            exact ⟨⟨j, .inl a⟩, θ, (strandCurve_along T.toSphere ⟨j, .inl a⟩ θ).symm⟩
          obtain ⟨j', p', h0, e⟩ := stereoInv_mem_coverLevel_iff.1 hmem
          obtain ⟨rfl, -⟩ := T.injective
            (show T j' (p'.1, p'.2) = T j (θ, (copyRadius a : ℂ)) from e)
          exact (T.apply_eq_of_apply_eq (f := fun p => coverMovie q i G' j' (0, p))
            ((hG'.isTubeMovie q i).periodic j' 0) e).symm.trans h0
        · rw [hN, ← Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
          exact tangentMap_comp_at (⟨(θ, (copyRadius a : ℂ)), ((0 : ℝ), Complex.I)⟩ :
              TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ))
            (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
            ((T.contMDiff j).mdifferentiableAt (by simp))
      · exact a.elim0)
    fun j p _ => hG'.coverField_fst j (.inr rfl)
  refine ⟨K', E, hK', ⟨hE.1, hE.2.trans (Set.ext fun y => ?_)⟩, hE.2.trans (Set.ext fun y => ?_)⟩
  · constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨(Knot.mirrorMap x, t), ⟨(mem_mirrorCobordism S _).1 hx, ht⟩, ?_⟩
      simp only [shellPoint, radialPoint, mirrorMap_mirrorMap]
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨(Knot.mirrorMap x, t), ⟨(mem_mirrorCobordism S _).2 ?_, ht⟩, rfl⟩
      rwa [mirrorMap_mirrorMap]
  · constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨t, ht, Knot.stereoInv x, ?_, rfl⟩
      rw [← hlev t ht, stereoInv_mem_coverLevel_iff]
      exact (hS' x t ht).1 hx
    · rintro ⟨t, ht, p, hp, rfl⟩
      obtain ⟨x, rfl⟩ : ∃ x, Knot.stereoInv x = p := by
        rcases hp with ⟨a, -, θ, rfl⟩ | ⟨θ, z, -, rfl⟩
        exacts [⟨T a.1 (θ, a.point), rfl⟩, ⟨T i (θ, z), rfl⟩]
      rw [← hlev t ht, stereoInv_mem_coverLevel_iff] at hp
      exact ⟨(x, t), ⟨(hS' x t ht).2 hp, ht⟩, rfl⟩

end Lasagna

end
