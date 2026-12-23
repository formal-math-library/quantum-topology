/-
Framed links of the first handlebody of a Heegaard splitting pushed into its collar.
-/
import Canon.Bridge.Proofs.BHMV.SplittingSide
import Canon.Lemmas.FurtherNotions.QuantumAction.ClosedSurface
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BandLift
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Lemmas.WRT.SplittingTransport

/-!
# Links of the handlebody in the collar

The first handlebody of a Heegaard splitting is the product of a planar region and an interval.  A
flow along the interval moves every compact subset towards the top, so into the collar of the
boundary.  Hence every framed link of the handlebody is isotopic to one in the collar, and the
operators of skeins of the surface carry the vector of the handlebody onto every vector.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_isotopic_collar`: a framed link of the handlebody is
  isotopic to one in the collar.
* `ComparisonTheorems.SkeinHermitianForm.exists_collarAction_eq`,
  `ComparisonTheorems.SkeinHermitianForm.exists_skeinOperator_ofLink_empty_eq`: so every skein of the
  handlebody comes from the collar, and the vector of the handlebody is cyclic.
-/

open Set Function Skein WRT
open Canon (openUnitInterval standardHandlebodyUnion)
open Canon.HandlebodyProfile (mem_handlebody profile_congr)
open Skein.OtherBridge (lineHeight unitHeight lineHeight_unitHeight unitHeight_lineHeight
  contMDiff_lineHeight contMDiff_unitHeight)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- The open standard handlebody has a flow along which a continuous function grows like the
time. -/
theorem exists_rise (g : ℕ) :
    ∃ (Φ : ℝ → standardHandlebodyUnion [g] → standardHandlebodyUnion [g])
      (h : standardHandlebodyUnion [g] → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × standardHandlebodyUnion [g] => Φ p.1 p.2) ∧
      Continuous h ∧ (∀ x, Φ 0 x = x) ∧ (∀ t x, Φ (-t) (Φ t x) = x) ∧
      ∀ t x, h (Φ t x) = h x + t := by
  let k : standardHandlebodyUnion [g] → openUnitInterval := fun p =>
    ⟨(p : EuclideanSpace ℝ (Fin 3)) 2, (mem_handlebody.1 p.2).2⟩
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_subtype_val)
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (lineHeight ∘ k) := contMDiff_lineHeight.comp hk
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hv : ∀ (p : standardHandlebodyUnion [g]) (c : ℝ),
      ((p : EuclideanSpace ℝ (Fin 3)) + (c - k p) • v) 2 = c := fun p c => by simp [v, k]
  let Φ : ℝ → standardHandlebodyUnion [g] → standardHandlebodyUnion [g] := fun t p =>
    ⟨p + ((unitHeight (lineHeight (k p) + t) : ℝ) - k p) • v, mem_handlebody.2 ⟨by
      rw [profile_congr (q' := p) (by simp [v]) (by simp [v])]
      exact (mem_handlebody.1 p.2).1, by
      rw [hv]
      exact (unitHeight (lineHeight (k p) + t)).2⟩⟩
  have hkΦ : ∀ t p, k (Φ t p) = unitHeight (lineHeight (k p) + t) := fun t p =>
    Subtype.ext (hv p _)
  refine ⟨Φ, lineHeight ∘ k, (ContMDiff.subtypeVal_comp_iff _ _).1 ?_, hh.continuous,
    fun x => Subtype.ext ?_, fun t x => Subtype.ext ?_, fun t x => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × standardHandlebodyUnion [g] => (unitHeight (lineHeight (k p.2) + p.1) : ℝ) :=
      contMDiff_subtype_val.comp
        (contMDiff_unitHeight.comp ((hh.comp contMDiff_snd).add contMDiff_fst))
    exact (contMDiff_subtype_val.comp contMDiff_snd).add
      ((h1.sub (contMDiff_subtype_val.comp (hk.comp contMDiff_snd))).smul contMDiff_const)
  · show (x : EuclideanSpace ℝ (Fin 3)) + _ = x
    rw [add_zero, unitHeight_lineHeight, sub_self, zero_smul, add_zero]
  · show (x : EuclideanSpace ℝ (Fin 3)) + _ + ((unitHeight (lineHeight (k (Φ t x)) + -t) : ℝ) -
      k (Φ t x)) • v = x
    rw [hkΦ, lineHeight_unitHeight, add_neg_cancel_right, unitHeight_lineHeight, add_assoc,
      ← add_smul, sub_add_sub_cancel', sub_self, zero_smul, add_zero]
  · rw [comp_apply, hkΦ, lineHeight_unitHeight, comp_apply]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- What the collar leaves of the first handlebody is compact. -/
theorem isCompact_compl_range_collar : IsCompact (range s.collar)ᶜ := by
  rw [Subtype.isCompact_iff]
  convert ((s.upper.isOpen.isClosed_compl).sdiff (s.isLocalDiffeomorph.isOpenMap _
    ((isOpen_univ (X := F)).prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))))).isCompact using 1
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨disjoint_left.1 s.isSplittingCollar.disjoint x.2, ?_⟩
    rintro ⟨⟨p, t⟩, ⟨-, ht⟩, he⟩
    obtain ⟨r, rfl⟩ := exists_lowerCollar_eq ht.1
      ((s.isSplittingCollar.mem_left_iff p t).1 (he ▸ x.2))
    exact hx ⟨(p, r), Subtype.ext he⟩
  · have hl : x ∈ s.lower := by_contra fun hl => by
      obtain ⟨⟨p, t⟩, ⟨-, rfl⟩, he⟩ : x ∈ s.bicollar '' (univ ×ˢ {0}) := by
        rw [s.image_zero]
        exact fun h => h.elim hl hx.1
      exact hx.2 ⟨(p, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, he⟩
    refine ⟨⟨x, hl⟩, ?_, rfl⟩
    rintro ⟨q, hq⟩
    exact hx.2 ⟨_, ⟨mem_univ _, neg_one_lt_lowerCollar q.2, (lowerCollar_neg q.2).trans one_pos⟩,
      congrArg Subtype.val hq⟩

/-- **Every framed link of the first handlebody is isotopic to one in the collar.** -/
theorem exists_isotopic_collar (L : FramedLink (𝓡 3) s.lower) :
    ∃ (L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (K : FramedLink (𝓡 3) s.lower),
      L.IsotopicB K ∧ (K : Set s.lower) = s.collar '' (L' : Set (F × ℝ)) := by
  obtain ⟨S, e, he⟩ := s.exists_closedOrientedManifold
  obtain ⟨t, hl, -⟩ := s.exists_splitting_of_diffeomorph e.symm he.diffeomorph_symm
  obtain ⟨ε⟩ : Nonempty (standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower) :=
    hl ▸ ⟨t.exists_sideDiffeomorph.choose⟩
  obtain ⟨Φ, h, hΦ, hh, h0, hneg, hadd⟩ := exists_rise g
  -- the time that carries the link into the collar
  have hc : Continuous fun x => h (ε.symm x) := hh.comp ε.symm.continuous
  obtain ⟨a, ha⟩ := ((isCompact_compl_range_collar s).image hc).bddAbove
  obtain ⟨b, hb⟩ := (L.isCompact_coe.image hc).bddBelow
  -- the flow on the handlebody
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × s.lower =>
      ε (Φ p.1 (ε.symm p.2)) :=
    ε.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (ε.symm.contMDiff.comp contMDiff_snd)))
  let G : ℝ → s.lower → s.lower := fun u x => ε (Φ (u * (a - b + 1)) (ε.symm x))
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × s.lower => G p.1 p.2 :=
    hs.comp ((contMDiff_fst.mul contMDiff_const).prodMk contMDiff_snd)
  have hGu : ∀ u, ContMDiff (𝓡 3) (𝓡 3) ∞ (G u) := fun u =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hGG : ∀ u x, G (-u) (G u x) = x := fun u x => by
    simp only [G, ε.symm_apply_apply, neg_mul, hneg, ε.apply_symm_apply]
  have hGG' : ∀ u x, G u (G (-u) x) = x := fun u x => by simpa using hGG (-u) x
  obtain ⟨K, hK⟩ : ∃ K : FramedLink (𝓡 3) s.lower, (K : Set s.lower) = G 1 '' (L : Set s.lower) :=
    ⟨⟨_, L.exists_bands_image (hGu 1) (LeftInverse.injective (hGG 1)).injOn
      (fun x _ => injective_mfderiv_of_leftInverse ((hGu 1).mdifferentiable (by simp) x)
        ((hGu (-1)).mdifferentiable (by simp) _) (hGG 1))
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩, rfl⟩
  have hiso : L.BandIsotopic K :=
    FramedLink.bandIsotopic_of_inverse_families (L := L) G (fun u => G (-u)) hG
      (fun u _ => hGu (-u)) (fun u _ => hGG u) (fun u _ => hGG' u)
      (by simp [G, h0, image_id']) hK
  have hcol : (K : Set s.lower) ⊆ range s.collar := by
    rw [hK]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    have h1 : h (ε.symm (G 1 x)) ≤ a := ha ⟨_, hn, rfl⟩
    have h2 : b ≤ h (ε.symm x) := hb ⟨x, hx, rfl⟩
    rw [ε.symm_apply_apply, hadd] at h1
    linarith
  -- the link in the collar
  have := s.compactSpace
  have := s.t2Space
  have : BoundarylessManifold J F := s.finrank_and_boundaryless.2
  have hj := s.isSplittingCollar.contMDiff_collar s.coe_collar
  have hi := s.isSplittingCollar.injective_collar s.coe_collar
  have ho : (thickenedOrientation oF).Preserves s.lowerOrientation s.collar :=
    s.isSplittingCollar.preserves_collar s.preserves_lower s.coe_collar
  obtain ⟨n, β, hβ, hKβ⟩ := K.exists_bands
  have hKβ : (K : Set s.lower) = bandSet β := hKβ
  obtain ⟨β', hβ', hββ⟩ := hβ.exists_lift hi
    (by rw [ModelWithCorners.interior_eq_univ]; exact isOpen_univ)
    (fun w hw => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hw
      (.of_forall fun y => hj y)
      ⟨injective_mfderiv_of_preservesAt (ho w), surjective_mfderiv_of_preservesAt (ho w)⟩)
    fun i u t ht => (hcol (hKβ.superset ⟨i, u, t, ht, rfl⟩)).imp fun q hq =>
      ⟨BoundarylessManifold.isInteriorPoint, hq⟩
  refine ⟨⟨bandSet β', n, β', hβ', rfl⟩, K, hiso.isotopic, ?_⟩
  rw [hKβ]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, u, t, ht, rfl⟩
    exact ⟨_, ⟨i, u, t, ht, rfl⟩, hββ i u t ht⟩
  · rintro _ ⟨_, ⟨i, u, t, ht, rfl⟩, rfl⟩
    exact ⟨i, u, t, ht, (hββ i u t ht).symm⟩

/-- Every skein of the first handlebody comes from its collar. -/
theorem exists_collarAction_eq {R : Type*} [CommRing R] {A : Rˣ}
    (u : SkeinModule s.lowerOrientation R A) :
    ∃ x, BHMVSpace.collarAction s R A x (SkeinModule.mk s.lowerOrientation R A ∅) = u := by
  suffices h : u ∈ LinearMap.range ((BHMVSpace.collarAction s R A).flip
    (SkeinModule.mk s.lowerOrientation R A ∅)) from h
  induction u using SkeinModule.induction_on with
  | hadd u v hu hv => exact add_mem hu hv
  | hsmul r u hu => exact Submodule.smul_mem _ r hu
  | hmk L =>
    obtain ⟨L', K, hLK, hK⟩ := exists_isotopic_collar s L
    refine ⟨SkeinModule.mk _ R A L', ?_⟩
    rw [SkeinModule.mk_eq_of_isotopic s.lowerOrientation R A hLK, LinearMap.flip_apply]
    refine s.isCollarAction_collarAction R A L' ∅ K ?_ ?_
    · rw [FramedLink.coe_empty]
      exact disjoint_empty _
    · rw [hK, FramedLink.coe_empty, union_empty]

/-- **The vector of the handlebody is cyclic**: the operators of skeins of the surface carry it
onto every vector of the space of the splitting. -/
theorem exists_skeinOperator_ofLink_empty_eq {R : Type*} [CommRing R] {A : Rˣ}
    (w : BHMVSpace s R A) : ∃ x, skeinOperator s R A x (BHMVSpace.ofLink s R A ∅) = w := by
  obtain ⟨u, rfl⟩ : ∃ u, BHMVSpace.mk s R A u = w := Submodule.mkQ_surjective _ w
  obtain ⟨x, rfl⟩ := exists_collarAction_eq s u
  exact ⟨x, s.skeinOperator_mk R A x _⟩

end ComparisonTheorems.SkeinHermitianForm
