/-
Independence of horizontal composites of squares from the choice of seams.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.GlueHorizontal
import Canon.Bridge.Proofs.Bord2.Geometry.ProductCell
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Bordism.Unoriented.TwoClassCalculus

/-!
# Changes of seams

Two standard seams differ by a change of the time of the composite which moves only times at
which the composite is a cylinder.  Such a change is joined to the identity through changes of
the same kind, so its mapping cylinder has the class of the cylinder.  Hence the class of a
horizontal composite of 2-cells is the horizontal composite of their classes over every standard
seam.

## Main definitions

* `Bridge.Bord2.IsTimeChange K γ`: `γ` moves only times at which `K` is a cylinder.

## Main results

* `Bridge.Bord2.IsTimeChange.exists_collarDiffeo`: time changes have the class of the identity.
* `Bridge.Bord2.squareClass_hcomp`, `Bridge.Bord2.orientedSquareClass_hcomp`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB

variable {ε : Type} [InvolutiveNeg ε] {X Y Z : BordismPoints ε}

/-- A map of the line which near every time is a normaliser, and which fixes the early and the
late times, is a normaliser. -/
theorem isNormaliser_of_locally {γ : ℝ → ℝ}
    (h : ∀ x, ∃ c, IsNormaliser (-1) c ∧ γ =ᶠ[𝓝 x] c) {u v : ℝ} (hu : ∀ x ≤ u, γ x = x)
    (hv : ∀ x, v ≤ x → γ x = x) : IsNormaliser (-1) γ := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_,
    fun t ht => absurd (ht.1.trans ht.2) (by norm_num), ?_⟩
  · obtain ⟨c, hc, he⟩ := h x
    exact hc.contDiff.contDiffAt.congr_of_eventuallyEq he
  · obtain ⟨c, hc, he⟩ := h x
    rw [he.deriv_eq]
    exact hc.deriv_pos x
  · have hcont : Continuous γ := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, hc, he⟩ := h x
      exact hc.contDiff.continuous.continuousAt.congr he.symm
    exact exists_abs_sub_le hcont (a := u) (b := v) (c := 0) (d := 0)
      (fun t ht => by rw [add_zero, hu t ht]) fun t ht => by rw [add_zero, hv t ht]

/-- A translation of the line is a normaliser. -/
theorem isNormaliser_add (c : ℝ) : IsNormaliser (-1) fun t => t + c :=
  ⟨contDiff_id.add contDiff_const, fun t => by simp,
    fun t ht => absurd (ht.1.trans ht.2) (by norm_num), |c|, fun t => by simp⟩

/-- An increasing diffeomorphism of the line which fixes the times near `0` and `1` and beyond,
and every other time unless it lies in an interval with fixed ends on which the normalised `K` is a
cylinder. -/
structure IsTimeChange (K : MooreBordism X Y) (γ : ℝ → ℝ) : Prop where
  normaliser : IsNormaliser (-1) γ
  exists_fix : ∃ m > 0, ∀ x, x < m ∨ 1 - m < x → γ x = x
  exists_interval : ∀ x, γ =ᶠ[𝓝 x] id ∨ ∃ p q, ∃ P : BordismPoints ε, x ∈ Ioo p q ∧ γ p = p ∧
    γ q = q ∧ SignedSubmanifold.AgreeOn (Ioo p q ×ˢ univ) (normalise K).toSubmanifold
      P.toSubmanifold.cylinder

namespace IsTimeChange

variable {K : MooreBordism X Y} {γ : ℝ → ℝ} (h : IsTimeChange K γ)

include h

/-- A time change carries the normalised bordism to itself. -/
theorem transport_normalise :
    (normalise K).toSubmanifold.transport (h.normaliser.lineMap BordismAmbient)
      h.normaliser.contDiff_lineMap h.normaliser.contDiff_lineMap_symm =
        (normalise K).toSubmanifold := by
  have hn := h.normaliser
  refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
  rcases h.exists_interval q.1 with hid | ⟨p₁, q₁, P, hx, hp₁, hq₁, hag⟩
  · obtain ⟨O, hOγ, hO, hxO⟩ := eventually_nhds_iff.1 hid
    exact SignedSubmanifold.agreeOn_transport_self (e := hn.lineMap BordismAmbient)
      hn.contDiff_lineMap hn.contDiff_lineMap_symm _ (hO.prod isOpen_univ)
      (fun z hz => Prod.ext (hn.homeo.symm_apply_eq.2 (hOγ z.1 hz.1).symm) rfl) q ⟨hxO, trivial⟩
  · have hag' := hag.transport (hn.lineMap BordismAmbient) hn.contDiff_lineMap
      hn.contDiff_lineMap_symm
    rw [hn.transport_cylinder] at hag'
    refine ((hag'.mono inter_subset_left).trans (hag.mono inter_subset_right).symm) q
      ⟨⟨⟨?_, ?_⟩, trivial⟩, hx, trivial⟩
    · show p₁ < hn.homeo.symm q.1
      rw [← hn.strictMono.lt_iff_lt, hp₁, ← hn.homeo_apply (hn.homeo.symm _),
        Homeomorph.apply_symm_apply]
      exact hx.1
    · show hn.homeo.symm q.1 < q₁
      rw [← hn.strictMono.lt_iff_lt, hq₁, ← hn.homeo_apply (hn.homeo.symm _),
        Homeomorph.apply_symm_apply]
      exact hx.2

/-- A time change gives a map of the normalised bordism to itself. -/
theorem exists_isCurveIso : ∃ m, IsCurveIso K K m (h.normaliser.lineMap BordismAmbient)
    (h.normaliser.lineMap BordismAmbient).symm := by
  obtain ⟨m, hm, hfix⟩ := h.exists_fix
  have hn := h.normaliser
  set e := hn.lineMap BordismAmbient
  have hmap := SignedSubmanifold.isSignedMap_map
    (SignedSubmanifold.Retractable.ofHomeomorph e hn.contDiff_lineMap hn.contDiff_lineMap_symm)
    (M := (normalise K).toSubmanifold) (subset_univ _)
  have hinv := SignedSubmanifold.isSignedMap_map_inv
    (SignedSubmanifold.Retractable.ofHomeomorph e hn.contDiff_lineMap hn.contDiff_lineMap_symm)
    (M := (normalise K).toSubmanifold) (subset_univ _)
  change SignedSubmanifold.IsSignedMap e _
    ((normalise K).toSubmanifold.transport e _ _) at hmap
  change SignedSubmanifold.IsSignedMap e.symm
    ((normalise K).toSubmanifold.transport e _ _) _ at hinv
  rw [h.transport_normalise] at hmap hinv
  refine ⟨min m (slabWidth K), hmap, hinv, fun z _ => e.symm_apply_apply z,
    fun z _ => e.apply_symm_apply z, lt_min hm (slabWidth_pos K), min_le_right _ _,
    min_le_right _ _, fun z hz => Prod.ext (hfix z.1 ?_) rfl⟩
  rcases hz.2 with h' | h'
  · exact Or.inl (lt_of_lt_of_le h' (min_le_left _ _))
  · exact Or.inr (lt_of_le_of_lt (by linarith [min_le_left m (slabWidth K)]) h')

/-- A time change is switched on along the height: the cylinder on the normalised bordism is
carried to itself by a map which is the identity low down and near the sides and applies the time
change high up. -/
theorem exists_product : ∃ (m : ℝ) (f g : SurfaceAmbient → SurfaceAmbient), 0 < m ∧
    SignedSubmanifold.IsSignedMap f (normalise K).toSubmanifold.cylinder
      (normalise K).toSubmanifold.cylinder ∧
    SignedSubmanifold.IsSignedMap g (normalise K).toSubmanifold.cylinder
      (normalise K).toSubmanifold.cylinder ∧
    LeftInvOn g f (normalise K).toSubmanifold.cylinder.carrier ∧
    LeftInvOn f g (normalise K).toSubmanifold.cylinder.carrier ∧
    EqOn f id ((normalise K).toSubmanifold.cylinder.carrier ∩
      {q | q.1 < m ∨ q.2.1 < m ∨ 1 - m < q.2.1}) ∧
    EqOn f (Prod.map id (h.normaliser.lineMap BordismAmbient))
      ((normalise K).toSubmanifold.cylinder.carrier ∩ {q | 1 - m < q.1}) := by
  obtain ⟨m, hm, hfix⟩ := h.exists_fix
  obtain ⟨C, hC⟩ := h.normaliser.exists_bound
  set χ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 1) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ fun v : ℝ => 3 * v - 1 by fun_prop)
  have hχ0 : ∀ u, 0 ≤ χ u := fun u => Real.smoothTransition.nonneg _
  have hχ1 : ∀ u, χ u ≤ 1 := fun u => Real.smoothTransition.le_one _
  set α : ℝ × ℝ → ℝ := fun p => p.2 + p.1 * (γ p.2 - p.2) with hαdef
  have hα : ContDiff ℝ ∞ α :=
    contDiff_snd.add (contDiff_fst.mul ((h.normaliser.contDiff.comp contDiff_snd).sub contDiff_snd))
  have hbound : ∀ u x, |α (χ u, x) - x| ≤ C := fun u x => by
    show |x + χ u * (γ x - x) - x| ≤ C
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (hχ0 u)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 u)).trans (hC x)
  have hn : ∀ u, IsNormaliser (-1) fun x => α (χ u, x) := fun u => by
    refine ⟨hα.comp (contDiff_const.prodMk contDiff_id), fun x => ?_,
      fun t ht => absurd (ht.1.trans ht.2) (by norm_num), C, hbound u⟩
    have hd : HasDerivAt (fun x => x + χ u * (γ x - x)) (1 + χ u * (deriv γ x - 1)) x :=
      (hasDerivAt_id x).add ((((h.normaliser.contDiff.differentiable (by simp)) x).hasDerivAt.sub
        (hasDerivAt_id x)).const_mul (χ u))
    show 0 < deriv (fun x => x + χ u * (γ x - x)) x
    rw [hd.deriv]
    rcases (hχ1 u).lt_or_eq with hlt | heq
    · nlinarith [mul_nonneg (hχ0 u) (h.normaliser.deriv_pos x).le]
    · rw [heq]
      linarith [h.normaliser.deriv_pos x]
  obtain ⟨F, hF, hF', hFq, hFsheet⟩ := exists_curveMap hα hχ hn hbound ε
  have hsymm : ∀ z, F.symm z = (z.1, ((hn z.1).homeo.symm z.2.1, z.2.2)) := fun z => by
    rw [F.symm_apply_eq, hFq]
    exact Prod.ext rfl (Prod.ext ((hn z.1).homeo.apply_symm_apply z.2.1).symm rfl)
  have hαfix : ∀ {x}, γ x = x → ∀ u, α (χ u, x) = x := fun hx u => by simp [α, hx]
  have hT : (normalise K).toSubmanifold.cylinder.transport F hF hF' =
      (normalise K).toSubmanifold.cylinder := by
    refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
    rcases h.exists_interval q.2.1 with hid | ⟨p₁, q₁, P, hx, hp₁, hq₁, hag⟩
    · obtain ⟨O, hOγ, hO, hxO⟩ := eventually_nhds_iff.1 hid
      refine SignedSubmanifold.agreeOn_transport_self hF hF' _
        (isOpen_univ.prod (hO.prod isOpen_univ)) (fun z hz => ?_) q ⟨trivial, hxO, trivial⟩
      rw [hsymm]
      exact Prod.ext rfl
        (Prod.ext ((hn z.1).homeo.symm_apply_eq.2 (hαfix (hOγ z.2.1 hz.2.1) z.1).symm) rfl)
    · have hag₂ := hag.cylinder (isOpen_Ioo.prod isOpen_univ)
      have hag' := hag₂.transport F hF hF'
      rw [show P.toSubmanifold.cylinder.cylinder = P.sheet from rfl] at hag₂ hag'
      rw [hFsheet] at hag'
      refine ((hag'.mono inter_subset_left).trans (hag₂.mono inter_subset_right).symm) q
        ⟨?_, ⟨trivial, hx, trivial⟩⟩
      rw [mem_preimage, hsymm]
      refine ⟨trivial, ⟨?_, ?_⟩, trivial⟩
      · show p₁ < (hn q.1).homeo.symm q.2.1
        rw [← (hn q.1).strictMono.lt_iff_lt, hαfix hp₁,
          ← (hn q.1).homeo_apply ((hn q.1).homeo.symm _), Homeomorph.apply_symm_apply]
        exact hx.1
      · show (hn q.1).homeo.symm q.2.1 < q₁
        rw [← (hn q.1).strictMono.lt_iff_lt, hαfix hq₁,
          ← (hn q.1).homeo_apply ((hn q.1).homeo.symm _), Homeomorph.apply_symm_apply]
        exact hx.2
  have hmap := SignedSubmanifold.isSignedMap_map
    (SignedSubmanifold.Retractable.ofHomeomorph F hF hF')
    (M := (normalise K).toSubmanifold.cylinder) (subset_univ _)
  have hinv := SignedSubmanifold.isSignedMap_map_inv
    (SignedSubmanifold.Retractable.ofHomeomorph F hF hF')
    (M := (normalise K).toSubmanifold.cylinder) (subset_univ _)
  change SignedSubmanifold.IsSignedMap F _
    ((normalise K).toSubmanifold.cylinder.transport F _ _) at hmap
  change SignedSubmanifold.IsSignedMap F.symm
    ((normalise K).toSubmanifold.cylinder.transport F _ _) _ at hinv
  rw [hT] at hmap hinv
  have hm' : min m (1 / 3) ≤ m ∧ min m (1 / 3) ≤ (1 : ℝ) / 3 :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  refine ⟨min m (1 / 3), F, F.symm, lt_min hm (by norm_num), hmap, hinv,
    fun z _ => F.symm_apply_apply z, fun z _ => F.apply_symm_apply z, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [hFq]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    rcases hz.2 with h' | h' | h'
    · show α (χ z.1, z.2.1) = z.2.1
      simp [α, χ, Real.smoothTransition.zero_of_nonpos (show 3 * z.1 - 1 ≤ 0 by linarith)]
    · exact hαfix (hfix _ (Or.inl (by linarith))) _
    · exact hαfix (hfix _ (Or.inr (by linarith))) _
  · rw [hFq]
    have h' : 1 - min m (1 / 3) < z.1 := hz.2
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show α (χ z.1, z.2.1) = γ z.2.1
    simp [α, χ, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * z.1 - 1 by linarith)]

/-- A time change gives an isomorphism of the slab with the class of the identity. -/
theorem exists_collarDiffeo : ∃ ψ : Unoriented.BordismB.CollarDiffeo (slab K) (slab K),
    (∀ k : Slab K, slabVal (M := K) (ψ k) = (γ (slabVal k).1, (slabVal k).2)) ∧
      Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ =
        Unoriented.BordismB.TwoBordism.Class.id (slab K) := by
  obtain ⟨m, hiso⟩ := h.exists_isCurveIso
  obtain ⟨ψ, hψ⟩ := exists_slabDiffeo hiso
  obtain ⟨m', f, g, hm', hf, hg, hgf, hfg, hfix, htop⟩ := h.exists_product
  have hS : (normaliseSurface (Canon.TwoBordism.id K)).toSubmanifold =
      (normalise K).toSubmanifold.cylinder :=
    normaliseSurface_id_reshape (M := K) (N := K) rfl
  refine ⟨ψ, hψ, (squareClass_eq_ofDiffeo (S := Canon.TwoBordism.id K) (g := g) ψ hψ hm'
    (hS.symm ▸ hf) (hS.symm ▸ hg) hgf (hS.symm ▸ hfg) hfix htop).symm.trans (squareClass_id K)⟩

end IsTimeChange

/-- For signs in `ℤˣ` a time change gives an isomorphism of the oriented slab with the class of
the identity. -/
theorem IsTimeChange.exists_orientedCollarDiffeo {X Y : BordismPoints ℤˣ} {K : MooreBordism X Y}
    {γ : ℝ → ℝ} (h : IsTimeChange K γ) :
    ∃ ψ : BordismB.CollarDiffeo (orientedSlab K) (orientedSlab K),
      (∀ k : Slab K, slabVal (M := K) (ψ k) = (γ (slabVal k).1, (slabVal k).2)) ∧
        BordismB.TwoBordism.Class.ofDiffeo ψ = BordismB.TwoBordism.Class.id (orientedSlab K) := by
  obtain ⟨m, hiso⟩ := h.exists_isCurveIso
  obtain ⟨ψ, hψ⟩ := exists_orientedSlabDiffeo hiso
  obtain ⟨m', f, g, hm', hf, hg, hgf, hfg, hfix, htop⟩ := h.exists_product
  have hS : (normaliseSurface (Canon.TwoBordism.id K)).toSubmanifold =
      (normalise K).toSubmanifold.cylinder :=
    normaliseSurface_id_reshape (M := K) (N := K) rfl
  refine ⟨ψ, hψ, (orientedSquareClass_eq_ofDiffeo (S := Canon.TwoBordism.id K) (g := g) ψ hψ hm'
    (hS.symm ▸ hf) (hS.symm ▸ hg) hgf (hS.symm ▸ hfg) hfix htop).symm.trans
      (orientedSquareClass_id K)⟩

variable {M : MooreBordism X Y} {N : MooreBordism Y Z} {a b a' b' : ℝ → ℝ}

/-- Two standard seams differ by a time change of the composite. -/
theorem IsStandardSeam.exists_timeChange (h : IsStandardSeam M N a b)
    (h' : IsStandardSeam M N a' b') :
    ∃ γ, IsTimeChange (M.comp N) γ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ (a t) = a' t ∧ γ (b t) = b' t := by
  obtain ⟨r, η₀, w₀, E, hE, hp, hr, hη₀, hη₀', hK, hfix, hshift⟩ := h.exists_data
  obtain ⟨r', η₁, w₁, E', hE', hp', hr', hη₁, hη₁', hK', hfix', hshift'⟩ := h'.exists_data
  set L := M.length
  have hL : 0 ≤ L := M.length_nonneg
  have hL' : 0 ≤ N.length := N.length_nonneg
  -- a common width, for which both seams are cylinders
  obtain ⟨η, hη, hη', hη₀le, hη₁le, hband⟩ : ∃ η, 0 < η ∧ η ≤ 1 / 2 ∧ η₀ ≤ η ∧ η₁ ≤ η ∧
      SignedSubmanifold.AgreeOn (Ioo (L - η) (L + η) ×ˢ univ) (M.comp N).toSubmanifold
        Y.toSubmanifold.cylinder := by
    rcases le_total η₀ η₁ with hle | hle
    · exact ⟨η₁, hη₁, hη₁', hle, le_rfl, hK'⟩
    · exact ⟨η₀, hη₀, hη₀', le_rfl, hle, hK⟩
  obtain ⟨ha0, ha1, hb0, hb1⟩ := hp.apply_ends
  obtain ⟨ha0', ha1', hb0', hb1'⟩ := hp'.apply_ends
  have hEL : E L = Real.sigmoid L := hE.eq_sigmoid L ⟨by linarith, by linarith⟩
  have hEL' : E' L = Real.sigmoid L := hE'.eq_sigmoid L ⟨by linarith, by linarith⟩
  rw [hEL] at ha1 hb0
  rw [hEL'] at ha1' hb0'
  have hA := hp.left.symm
  have hB := hp.right.symm
  set w := min (min w₀ w₁) (min (1 - Real.sigmoid L) (Real.sigmoid (L - η / 2)))
  have hw : 0 < w := lt_min (lt_min hp.width_pos hp'.width_pos)
    (lt_min (sub_pos.2 (Real.sigmoid_lt_one _)) (Real.sigmoid_pos _))
  have hwle : w ≤ w₀ ∧ w ≤ w₁ ∧ w ≤ 1 - Real.sigmoid L ∧ w ≤ Real.sigmoid (L - η / 2) := by
    simp [w]
  set γ : ℝ → ℝ := fun x => if x ≤ Real.sigmoid L then a' (hp.left.homeo.symm x)
    else if x < 1 then b' (hp.right.homeo.symm x) else x with hγ
  -- fixed times
  have hlow : ∀ x ≤ Real.sigmoid (L - η / 2), γ x = x := fun x hx => by
    have hxL : x ≤ Real.sigmoid L := hx.trans (Real.sigmoid_le (by linarith))
    rw [hγ]
    simp only [if_pos hxL]
    rw [hp.left.homeo.symm_apply_eq.2 (hfix x (hx.trans (Real.sigmoid_le (by linarith)))).symm]
    exact hfix' x (hx.trans (Real.sigmoid_le (by linarith)))
  have hmid : ∀ s ∈ Icc (η / 2) (N.length + 1), γ (Real.sigmoid (s + L)) = Real.sigmoid (s + L) :=
    fun s hs => by
    have hsL : ¬Real.sigmoid (s + L) ≤ Real.sigmoid L :=
      not_le.2 (Real.sigmoid_strictMono (by linarith [hs.1]))
    have hb : hp.right.homeo.symm (Real.sigmoid (s + L)) = Real.sigmoid s :=
      hp.right.homeo.symm_apply_eq.2 (hshift s ⟨by linarith [hs.1], hs.2⟩).symm
    rw [hγ]
    simp only [if_neg hsL, if_pos (Real.sigmoid_lt_one (s + L))]
    rw [hb, hshift' s ⟨by linarith [hs.1], hs.2⟩]
  have hhigh : ∀ x, 1 - w ≤ x → γ x = x := fun x hx => by
    rw [hγ]
    rcases lt_or_ge x 1 with hx1 | hx1
    · simp only [if_pos hx1]
      split_ifs with hxL
      · -- then `x` is the image of the seam
        have hxe : x = Real.sigmoid L := by linarith
        rw [hxe, hp.left.homeo.symm_apply_eq.2 ha1.symm, ha1']
      · have ht : 1 - x ∈ Icc 0 w := ⟨by linarith, by linarith⟩
        have e := hp.right_fix _ ⟨ht.1, ht.2.trans hwle.1⟩
        have e' := hp'.right_fix _ ⟨ht.1, ht.2.trans hwle.2.1⟩
        rw [sub_sub_cancel] at e e'
        rw [hp.right.homeo.symm_apply_eq.2 e.symm]
        exact e'
    · have h1 : ¬x ≤ Real.sigmoid L := by linarith [Real.sigmoid_lt_one L]
      simp only [if_neg h1, if_neg hx1.not_gt]
  -- near the seam nothing moves
  have hseam : γ =ᶠ[𝓝 (Real.sigmoid L)] id := by
    have hy : ∀ {c : ℝ → ℝ} {v : ℝ} (hc : IsNormaliser (-1) c), c v = Real.sigmoid L → ∀ δ > 0,
        ∀ᶠ x in 𝓝 (Real.sigmoid L), hc.homeo.symm x ∈ Ioo (v - δ) (v + δ) := by
      intro c v hc hv δ hδ
      refine hc.homeo.symm.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_) <;>
        rw [hc.homeo.symm_apply_eq.2 hv.symm] <;> linarith
    obtain ⟨d, hd, hsmall⟩ : ∃ d > 0, ∀ t ∈ Icc 0 d,
        E (L - collarProfileInv t) = E' (L - collarProfileInv t) ∧
        E (L + collarProfileInv t) = E' (L + collarProfileInv t) := by
      have hcont : ContinuousAt collarProfileInv 0 := by
        unfold collarProfileInv
        fun_prop (disch := norm_num)
      have h0 : collarProfileInv 0 = 0 := by simp [collarProfileInv]
      obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 hcont 1 one_pos
      refine ⟨d / 2, half_pos hd, fun t ht => ?_⟩
      have h1 : |collarProfileInv t| < 1 := by
        have := hd' (x := t) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
        rwa [h0, Real.dist_eq, sub_zero] at this
      obtain ⟨h₁, h₂⟩ := abs_lt.1 h1
      exact ⟨by rw [hE.eq_sigmoid _ ⟨by linarith, by linarith⟩,
          hE'.eq_sigmoid _ ⟨by linarith, by linarith⟩],
        by rw [hE.eq_sigmoid _ ⟨by linarith, by linarith⟩,
          hE'.eq_sigmoid _ ⟨by linarith, by linarith⟩]⟩
    filter_upwards [hy hp.left ha1 (min w d) (lt_min hw hd),
      hy hp.right hb0 (min w d) (lt_min hw hd), eventually_lt_nhds (Real.sigmoid_lt_one L)]
      with x hxa hxb hx1
    have hd₁ := min_le_left w d
    have hd₂ := min_le_right w d
    rw [hγ]
    simp only [if_pos hx1, id]
    split_ifs with hxL
    · have hle : hp.left.homeo.symm x ≤ 1 := by
        rw [← hp.left.strictMono.le_iff_le, ha1, ← hp.left.homeo_apply (hp.left.homeo.symm _),
          Homeomorph.apply_symm_apply]
        exact hxL
      have ht : 1 - hp.left.homeo.symm x ∈ Icc 0 (min w d) :=
        ⟨by linarith, by linarith [hxa.1]⟩
      have e := hp.left_end _ ⟨ht.1, by linarith [ht.2]⟩
      have e' := hp'.left_end _ ⟨ht.1, by linarith [ht.2]⟩
      rw [sub_sub_cancel] at e e'
      rw [e', ← (hsmall _ ⟨ht.1, by linarith [ht.2]⟩).1, ← e]
      exact hp.left.homeo.apply_symm_apply x
    · have hle : 0 ≤ hp.right.homeo.symm x := by
        rw [← hp.right.strictMono.le_iff_le, hb0, ← hp.right.homeo_apply (hp.right.homeo.symm _),
          Homeomorph.apply_symm_apply]
        exact (not_le.1 hxL).le
      have ht : hp.right.homeo.symm x ∈ Icc 0 (min w d) := ⟨hle, by linarith [hxb.2]⟩
      rw [hp'.right_start _ ⟨ht.1, by linarith [ht.2]⟩,
        ← (hsmall _ ⟨ht.1, by linarith [ht.2]⟩).2,
        ← hp.right_start _ ⟨ht.1, by linarith [ht.2]⟩]
      exact hp.right.homeo.apply_symm_apply x
  have hσ : ∀ {x}, Real.sigmoid L < x → x < Real.sigmoid (L + N.length + 1) →
      ∃ s, x = Real.sigmoid (s + L) ∧ 0 < s ∧ s < N.length + 1 := fun {x} h₁ h₂ => by
    have e₁ := (hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 h₁
    have e₂ := (hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 h₂
    refine ⟨hE.homeo.symm x - L, ?_, by linarith, by linarith⟩
    rw [sub_add_cancel, ← hE.eq_sigmoid _ ⟨by linarith, by linarith⟩, ← hE.homeo_apply,
      Homeomorph.apply_symm_apply]
  have hnorm : IsNormaliser (-1) γ := by
    have hloc : ∀ x, ∃ c : ℝ → ℝ, IsNormaliser (-1) c ∧ γ =ᶠ[𝓝 x] c := fun x => by
      have hid : IsNormaliser (-1) id := by simpa [Function.id_def] using isNormaliser_add 0
      rcases lt_trichotomy x (Real.sigmoid L) with hlt | heq | hgt
      · exact ⟨_, hp'.left.comp hA, eventually_of_mem (Iio_mem_nhds hlt) fun z hz =>
          if_pos (le_of_lt hz)⟩
      · exact ⟨id, hid, heq ▸ hseam⟩
      rcases lt_or_ge x 1 with hx1 | hx1
      · exact ⟨_, hp'.right.comp hB, eventually_of_mem (Ioo_mem_nhds hgt hx1) fun z hz =>
          (if_neg hz.1.not_ge).trans (if_pos hz.2)⟩
      · exact ⟨id, hid, eventually_of_mem (Ioi_mem_nhds (show 1 - w < x by linarith)) fun z hz =>
          hhigh z (le_of_lt hz)⟩
    exact isNormaliser_of_locally hloc hlow fun x hx => hhigh x (show 1 - w ≤ x from hx)
  refine ⟨γ, ⟨hnorm, ⟨w, hw, fun x hx => ?_⟩, fun x => ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
  · rcases hx with hx | hx
    · exact hlow x (hx.le.trans hwle.2.2.2)
    · exact hhigh x hx.le
  · rcases lt_or_ge x (Real.sigmoid (L - η / 2)) with h₁ | h₁
    · exact Or.inl (eventually_of_mem (Iio_mem_nhds h₁) fun z hz => hlow z (le_of_lt hz))
    rcases lt_or_ge x (Real.sigmoid (L + η)) with h₂ | h₂
    · refine Or.inr ⟨Real.sigmoid (L - η), Real.sigmoid (L + η), Y,
        ⟨(Real.sigmoid_strictMono (by linarith)).trans_le h₁, h₂⟩,
        hlow _ (Real.sigmoid_le (by linarith)), ?_, ?_⟩
      · rw [add_comm L η]
        exact hmid η ⟨by linarith, by linarith⟩
      · rw [normalise_eq _ hE (show L + N.length + 1 ≤ r by linarith)]
        exact (hE.agreeOn_cylinder hband).mono fun q hq =>
          ⟨⟨(hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hq.1.1,
            (hE.symm_lt_iff ⟨by linarith, by linarith⟩).2 hq.1.2⟩, trivial⟩
    rcases lt_or_ge x (Real.sigmoid (L + N.length + 3 / 4)) with h₃ | h₃
    · refine Or.inl (eventually_of_mem (Ioo_mem_nhds
        (show Real.sigmoid (L + η / 2) < x from (Real.sigmoid_strictMono (by linarith)).trans_le h₂)
        (show x < Real.sigmoid (L + N.length + 1) from
          h₃.trans (Real.sigmoid_strictMono (by linarith)))) fun z hz => ?_)
      obtain ⟨s, rfl, hs₀, hs₁⟩ :=
        hσ ((Real.sigmoid_strictMono (by linarith)).trans hz.1) hz.2
      exact hmid s ⟨by linarith [Real.sigmoid_strictMono.lt_iff_lt.1 hz.1], hs₁.le⟩
    · obtain ⟨δ, hδ, -, hZ⟩ := (M.comp N).exists_collar
      refine Or.inr ⟨Real.sigmoid (L + N.length + 1 / 2), max x 1 + 1, Z,
        ⟨(Real.sigmoid_strictMono (by linarith)).trans_le h₃, by linarith [le_max_left x 1]⟩,
        ?_, hhigh _ (by linarith [le_max_right x 1]), ?_⟩
      · rw [show L + N.length + 1 / 2 = N.length + 1 / 2 + L by ring]
        exact hmid _ ⟨by linarith, by linarith⟩
      · rw [normalise_eq _ hE (show L + N.length + 1 ≤ r by linarith)]
        refine (hE.agreeOn_cylinder hZ).mono fun q hq => ⟨?_, trivial⟩
        show L + N.length - δ < hE.homeo.symm q.1
        exact lt_trans (show L + N.length - δ < L + N.length + 1 / 2 by linarith)
          ((hE.lt_symm_iff ⟨by linarith, by linarith⟩).2 hq.1.1)
  · have hle : a t ≤ Real.sigmoid L := ha1 ▸ hp.left.strictMono.monotone ht.2
    rw [hγ]
    simp only [if_pos hle]
    rw [← hp.left.homeo_apply t, Homeomorph.symm_apply_apply]
  · rw [hγ]
    rcases ht.1.lt_or_eq with h0 | h0
    · rcases ht.2.lt_or_eq with h1 | h1
      · have hlt : ¬b t ≤ Real.sigmoid L := not_le.2 (hb0 ▸ hp.right.strictMono h0)
        have hlt1 : b t < 1 := hb1 ▸ hp.right.strictMono h1
        simp only [if_neg hlt, if_pos hlt1]
        rw [← hp.right.homeo_apply t, Homeomorph.symm_apply_apply]
      · subst h1
        simp only [hb1, hb1', if_neg (Real.sigmoid_lt_one L).not_ge, if_neg (lt_irrefl (1 : ℝ))]
    · subst h0
      simp only [hb0, hb0', le_refl, if_true]
      rw [hp.left.homeo.symm_apply_eq.2 ha1.symm, ha1']

/-- The isomorphism between two standard presentations has the class of the identity. -/
theorem IsStandardSeam.exists_change (h : IsStandardSeam M N a b)
    (h' : IsStandardSeam M N a' b') :
    ∃ ψ : Unoriented.BordismB.CollarDiffeo (slab (M.comp N)) (slab (M.comp N)),
      (∀ z, ψ (h.left.map z) = h'.left.map z) ∧ (∀ z, ψ (h.right.map z) = h'.right.map z) ∧
        Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ =
          Unoriented.BordismB.TwoBordism.Class.id (slab (M.comp N)) := by
  obtain ⟨γ, hγ, hγab⟩ := h.exists_timeChange h'
  obtain ⟨ψ, hψ, hclass⟩ := hγ.exists_collarDiffeo
  refine ⟨ψ, fun z => isSmoothDomain_slabVal.injective ?_,
    fun z => isSmoothDomain_slabVal.injective ?_, hclass⟩
  · rw [hψ, h.left.slabVal_map, h'.left.slabVal_map, (hγab _ (slabVal_mem z).2.1).1]
  · rw [hψ, h.right.slabVal_map, h'.right.slabVal_map, (hγab _ (slabVal_mem z).2.1).2]

variable {M' : MooreBordism X Y} {N' : MooreBordism Y Z} {a₁ a₂ b₁ b₂ : ℝ → ℝ}

/-- The class of a horizontal composite of 2-cells is the horizontal composite of their classes,
over any standard seams. -/
theorem squareClass_hcomp (hA : IsStandardSeam M N a₁ a₂) (hB : IsStandardSeam M' N' b₁ b₂)
    (x : TwoCell M M') (y : TwoCell N N') :
    squareClass (x.hcomp y) = Unoriented.BordismB.TwoBordism.Class.hcomp hA.isGluing hB.isGluing
      (squareClass x) (squareClass y) := by
  obtain ⟨c₁, c₂, d₁, d₂, hC, hD, hxy⟩ := isHComp_squareClass x y
  obtain ⟨p, hp₁, hp₂, hpid⟩ := hC.exists_change hA
  obtain ⟨q, hq₁, hq₂, hqid⟩ := hD.exists_change hB
  have e := Unoriented.BordismB.TwoBordism.Class.hcomp_comm_ofDiffeo hC.isGluing hD.isGluing
    hA.isGluing hB.isGluing p hp₁ hp₂ q hq₁ hq₂ (squareClass x) (squareClass y)
  rw [hpid, hqid, Unoriented.BordismB.TwoBordism.Class.vcomp_id,
    Unoriented.BordismB.TwoBordism.Class.id_vcomp] at e
  exact (hxy.eq_hcomp hC.isGluing hD.isGluing).trans e

/-- For signs in `ℤˣ` the isomorphism between two standard presentations has the class of the
identity. -/
theorem IsStandardSeam.exists_orientedChange {X Y Z : BordismPoints ℤˣ} {M : MooreBordism X Y}
    {N : MooreBordism Y Z} {a b a' b' : ℝ → ℝ} (h : IsStandardSeam M N a b)
    (h' : IsStandardSeam M N a' b') :
    ∃ ψ : BordismB.CollarDiffeo (orientedSlab (M.comp N)) (orientedSlab (M.comp N)),
      (∀ z, ψ (h.left.map z) = h'.left.map z) ∧ (∀ z, ψ (h.right.map z) = h'.right.map z) ∧
        BordismB.TwoBordism.Class.ofDiffeo ψ =
          BordismB.TwoBordism.Class.id (orientedSlab (M.comp N)) := by
  obtain ⟨γ, hγ, hγab⟩ := h.exists_timeChange h'
  obtain ⟨ψ, hψ, hclass⟩ := hγ.exists_orientedCollarDiffeo
  refine ⟨ψ, fun z => isSmoothDomain_slabVal.injective ?_,
    fun z => isSmoothDomain_slabVal.injective ?_, hclass⟩
  · rw [hψ, h.left.slabVal_map, h'.left.slabVal_map, (hγab _ (slabVal_mem z).2.1).1]
  · rw [hψ, h.right.slabVal_map, h'.right.slabVal_map, (hγab _ (slabVal_mem z).2.1).2]

/-- The oriented class of a horizontal composite of 2-cells is the horizontal composite of their
classes, over any standard seams. -/
theorem orientedSquareClass_hcomp {X Y Z : BordismPoints ℤˣ} {M M' : MooreBordism X Y}
    {N N' : MooreBordism Y Z} {a₁ a₂ b₁ b₂ : ℝ → ℝ} (hA : IsStandardSeam M N a₁ a₂)
    (hB : IsStandardSeam M' N' b₁ b₂) (x : TwoCell M M') (y : TwoCell N N') :
    orientedSquareClass (x.hcomp y) = BordismB.TwoBordism.Class.hcomp
      (hA.left.isGluing_orientedSlab hA.right hA.isGluing)
      (hB.left.isGluing_orientedSlab hB.right hB.isGluing)
      (orientedSquareClass x) (orientedSquareClass y) := by
  obtain ⟨c₁, c₂, d₁, d₂, hC, hD, hxy⟩ := isHComp_orientedSquareClass x y
  obtain ⟨p, hp₁, hp₂, hpid⟩ := hC.exists_orientedChange hA
  obtain ⟨q, hq₁, hq₂, hqid⟩ := hD.exists_orientedChange hB
  have e := BordismB.TwoBordism.Class.hcomp_comm_ofDiffeo
    (hC.left.isGluing_orientedSlab hC.right hC.isGluing)
    (hD.left.isGluing_orientedSlab hD.right hD.isGluing)
    (hA.left.isGluing_orientedSlab hA.right hA.isGluing)
    (hB.left.isGluing_orientedSlab hB.right hB.isGluing) p hp₁ hp₂ q hq₁ hq₂
    (orientedSquareClass x) (orientedSquareClass y)
  rw [hpid, hqid, BordismB.TwoBordism.Class.vcomp_id, BordismB.TwoBordism.Class.id_vcomp] at e
  exact (hxy.eq_hcomp _ _).trans e

end Bridge.Bord2
