/-
The squash of the connecting manifold of a cut sheet onto that of the sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Carried
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Folded
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.RegionSmooth
import Canon.Lemmas.DefectTQFT.FRS.Filling.Manifold
import Canon.Lemmas.DefectTQFT.FRS.FoldedData

/-!
# The squash of connecting manifolds

Read in `X × ℝ`, the squash of the region over a sheet cut along an interval gives a map of the
connecting manifold of the cut sheet onto that of the sheet.  It identifies exactly the points
of the two caps which the gluing identifies, it is the gluing map on the end off the open caps,
and inside it is a local diffeomorphism.

## Main results

* `DefectTQFT.FRS.IntervalCut.IsSquashData.exists_squashMap`: the map.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- Two numbers with one sign and one square are equal. -/
theorem eq_of_sign_eq_of_sq_eq {a b : ℝ} (hs : SignType.sign a = SignType.sign b)
    (hq : a ^ 2 = b ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hq with h | h
  · exact h
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [sign_neg hb, sign_eq_neg_one_iff] at hs
      linarith
    · rw [h, hb, neg_zero]
    · rw [sign_pos hb, sign_eq_one_iff] at hs
      linarith

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {r : ℝ}
  {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f r M N U U' ψ ψ'} {D : Double X} {D' : Double Y.sheet} {c : ℝ}
  {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ} {m : X.carrier → ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e : U ≅ U'ᘁ} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

namespace IntervalCut.IsSquashData

variable (hd : Y.IsSquashData D.height D'.height c S κ κ' m)

include hd

omit [RightRigidCategory C] in
/-- The lens point of a point of a hemisphere lies on the level. -/
theorem lensPoint_hemisphere {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) :
    p ∈ ballPart (capHeights r b) ∧
      lensPoint (Y.cap b ∘ flatCoord) (κ' b) p =
        (Y.cap b (p.1, p.2.2),
          Real.sign p.2.1 * Real.sqrt (D'.height (Y.cap b (p.1, p.2.2)))) := by
  have h1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
  have hmem : p ∈ ballPart (capHeights r b) :=
    ⟨h1.le, lt_of_lt_of_le (neg_lt_zero.2 hd.collar.width.1)
      (show 0 ≤ side b * p.2.2 from hp.2)⟩
  refine ⟨hmem, ?_⟩
  rw [(hd.cap b).lensPoint_sphere hmem h1]
  simp only [Function.comp_apply, flatCoord_flatPt (mem_disc_of_mem_ballPart hmem)]

/-- The caps of the double are the lens points of the hemispheres. -/
theorem incl_cap (hH : Y.IsFoldedData θ e D D' P glue) (i : Fin P.num) {b : Bool}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) :
    D'.incl (P.cap i b p) = lensPoint (Y.cap b ∘ flatCoord) (κ' b) p := by
  obtain ⟨hnum, hcap, -⟩ := hH
  obtain rfl : i = Fin.cast hnum.symm 0 :=
    Fin.ext (by have := i.isLt; simp only [Fin.val_cast, Fin.val_zero]; omega)
  rw [(hd.lensPoint_hemisphere hp).2, hcap b p hp]

/-- Over the rest off the closed caps the squash is the gluing map. -/
theorem squashRegion_incl_of_notMem_closedCaps (hH : Y.IsFoldedData θ e D D' P glue)
    {s : D'.surface.surface.carrier} (hs : s ∉ P.closedCaps) :
    Y.squashRegion S κ κ' m (D'.incl s) = D.incl (glue s) := by
  obtain ⟨hnum, -, -, -, hglue⟩ := id hH
  have hso : s ∉ P.openCaps := fun h => hs (by
    simp only [ArcPairs.openCaps, ArcPairs.closedCaps, mem_iUnion] at h ⊢
    obtain ⟨i, b, p, ⟨hp, -⟩, e⟩ := h
    exact ⟨i, b, p, hp, e⟩)
  have hlevel : (D'.incl s).2 ^ 2 = D'.height (D'.incl s).1 := D'.incl_level s
  have hlevelX : ∀ z, (D.incl z).2 ^ 2 = D.height (D.incl z).1 := D.incl_level
  rcases hd.exists_cases hlevel.le with ⟨b, q, hq, hqs⟩ | ⟨x, hx, hxs, hxw⟩
  · have hsph : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 1 :=
      ((hd.cap b).lensPoint_eq_iff hq).1 (hqs ▸ hlevel)
    have hneg : side b * q.2.2 < 0 := by
      by_contra! hnn
      refine hs (mem_iUnion.2 ⟨Fin.cast hnum.symm 0, mem_iUnion.2 ⟨b, q, ⟨hsph, hnn⟩, ?_⟩⟩)
      exact D'.injective_incl ((hd.incl_cap hH _ ⟨hsph, hnn⟩).trans hqs)
    rw [← hqs, hd.squashRegion_sphere b hsph hq.2 hneg.le]
    have hdisc : (q.1, q.2.2) ∈ FlatDisc.disc := mem_disc_of_mem_ballPart hq
    have habs : |q.2.2| < r := by
      have h1 : -r < side b * q.2.2 := hq.2
      rw [abs_lt]
      cases b <;> simp [side] at h1 hneg <;> constructor <;> linarith [hd.collar.width.1]
    have hxc : f (q.1, q.2.2) ∉ f '' chord := by
      rintro ⟨z, hz, hze⟩
      have : z = (q.1, q.2.2) := hd.collar.injOn (x₁ := z) (x₂ := (q.1, q.2.2))
        ⟨hz.1, by rw [hz.2, abs_zero]; exact hd.collar.width.1⟩ ⟨hdisc, habs⟩ hze
      have h0 : z.2 = 0 := hz.2
      rw [this] at h0
      rw [show q.2.2 = 0 from h0, mul_zero] at hneg
      exact lt_irrefl _ hneg
    have hrest : (D'.incl s).1 = Y.rest (f (q.1, q.2.2)) := by
      rw [← hqs, (Y.overlap _ hxc b (q.1, q.2.2) ⟨hdisc, hq.2⟩).2 ⟨hneg, rfl⟩]
      exact congrArg (Y.cap b) (flatCoord_flatPt hdisc)
    obtain ⟨g1, g2⟩ := hglue s hso _ hxc hrest
    have hqX : q ∈ ballPart (stripHeights r) := ⟨hsph.le, habs⟩
    have e1 : (lensPoint (f ∘ flatCoord) κ q).1 = f (q.1, q.2.2) :=
      congrArg f (flatCoord_flatPt hdisc)
    refine Prod.ext (e1.trans g1.symm) (eq_of_sign_eq_of_sq_eq ?_ ?_)
    · rw [g2, ← hqs]
      show SignType.sign (q.2.1 * Real.sqrt (κ (flatPt (q.1, q.2.2)))) =
        SignType.sign (q.2.1 * Real.sqrt (κ' b (flatPt (q.1, q.2.2))))
      rw [sign_mul, sign_mul,
        sign_pos (Real.sqrt_pos.2 (hd.strip.height _ (IsLensChart.flatPt_mem_heightPart hqX)).1),
        sign_pos (Real.sqrt_pos.2 ((hd.cap b).height _ (IsLensChart.flatPt_mem_heightPart hq)).1)]
    · rw [(hd.strip.lensPoint_eq_iff hqX).2 hsph, hlevelX, g1, e1]
  · obtain ⟨g1, g2⟩ := hglue s hso x hx hxw.symm
    rw [show D'.incl s = (Y.rest x, (D'.incl s).2) from Prod.ext hxw.symm rfl,
      Y.squashRegion_of_notMem hx hxs]
    obtain ⟨hm, hmh⟩ := hd.ratio x hx
    refine Prod.ext g1.symm (eq_of_sign_eq_of_sq_eq ?_ ?_)
    · rw [g2, sign_mul, sign_pos (Real.sqrt_pos.2 hm), _root_.mul_one]
    · show ((D'.incl s).2 * Real.sqrt (m x)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt hm.le, hlevelX, g1, hlevel, ← hxw, hmh, _root_.mul_comm]

/-- **On the end off the open caps the squash is the gluing map.** -/
theorem squashRegion_incl (hH : Y.IsFoldedData θ e D D' P glue) {s : D'.surface.surface.carrier}
    (hs : s ∉ P.openCaps) : Y.squashRegion S κ κ' m (D'.incl s) = D.incl (glue s) := by
  by_cases hsc : s ∈ P.closedCaps
  swap
  · exact hd.squashRegion_incl_of_notMem_closedCaps hH hsc
  have : Nonempty D'.surface.surface.carrier := ⟨s⟩
  simp only [ArcPairs.closedCaps, mem_iUnion] at hsc
  obtain ⟨i, b, p, hp, rfl⟩ := hsc
  have hz : p.2.2 = 0 := by
    by_contra hz
    exact hs (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨b, p, ⟨hp, hz⟩, rfl⟩⟩)
  have hsph : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
  rw [hd.incl_cap hH i hp]
  -- the sphere next to the rim
  set q : ℝ → ℝ × ℝ × ℝ := fun t =>
    (Real.sqrt (1 - t ^ 2) * p.1, Real.sqrt (1 - t ^ 2) * p.2.1, -(side b * t)) with hq
  have hq0 : q 0 = p := by
    simp only [hq]
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp [hz]))
  have hqc : Continuous q := by simp only [hq]; fun_prop
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ ballPart (capHeights r b) ∧
      (q t).1 ^ 2 + (q t).2.1 ^ 2 + (q t).2.2 ^ 2 = 1 ∧ side b * (q t).2.2 < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd.collar.width.1)] with t ht htr
    have hs2 : side b * side b = 1 := by rcases side_eq b with e | e <;> simp [e]
    have ht1 : t ^ 2 ≤ 1 := by
      have ht0 : 0 < t := ht
      have htr' : t < r := htr
      nlinarith [hd.collar.width.2]
    have hone : (q t).1 ^ 2 + (q t).2.1 ^ 2 + (q t).2.2 ^ 2 = 1 := by
      simp only [hq]
      rw [mul_pow, mul_pow, neg_sq, mul_pow, Real.sq_sqrt (by linarith), pow_two (side b), hs2]
      rw [hz] at hsph
      linear_combination (1 - t ^ 2) * hsph
    have hval : side b * (q t).2.2 = -t := by
      simp only [hq]
      rw [mul_neg, ← _root_.mul_assoc, hs2, _root_.one_mul]
    have ht0 : 0 < t := ht
    have htr' : t < r := htr
    exact ⟨⟨hone.le, show -r < side b * (q t).2.2 by rw [hval]; linarith⟩, hone,
      by rw [hval]; linarith⟩
  -- the points of the double over them
  set σ : ℝ → D'.surface.surface.carrier := fun t =>
    invFun D'.incl (lensPoint (Y.cap b ∘ flatCoord) (κ' b) (q t))
  have hσ : ∀ᶠ t in 𝓝[>] (0 : ℝ), D'.incl (σ t) = lensPoint (Y.cap b ∘ flatCoord) (κ' b) (q t) ∧
      σ t ∉ P.closedCaps := by
    filter_upwards [hev] with t ⟨ht, hone, hneg⟩
    have heq : D'.incl (σ t) = lensPoint (Y.cap b ∘ flatCoord) (κ' b) (q t) := invFun_eq
      (show lensPoint (Y.cap b ∘ flatCoord) (κ' b) (q t) ∈ range D'.incl from
        D'.range_incl ▸ ((hd.cap b).lensPoint_eq_iff ht).2 hone)
    refine ⟨heq, fun hmem => ?_⟩
    simp only [ArcPairs.closedCaps, mem_iUnion] at hmem
    obtain ⟨i', b', p', hp', e'⟩ := hmem
    obtain ⟨hp'm, -⟩ := hd.lensPoint_hemisphere hp'
    have he := congrArg Prod.fst ((hd.incl_cap hH i' hp').symm.trans
      ((congrArg D'.incl e').trans heq))
    simp only [lensPoint, Function.comp_apply, flatCoord_flatPt (mem_disc_of_mem_ballPart hp'm),
      flatCoord_flatPt (mem_disc_of_mem_ballPart ht)] at he
    obtain ⟨rfl, hpq⟩ := Y.cap_injective b' b _ _
      ⟨mem_disc_of_mem_ballPart hp'm, hp'm.2⟩ ⟨mem_disc_of_mem_ballPart ht, ht.2⟩ he
    have := congrArg Prod.snd hpq
    simp only at this
    rw [← this] at hneg
    exact absurd (show 0 ≤ side b' * p'.2.2 from hp'.2) (not_le.2 hneg)
  have hqt : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝[ballPart (capHeights r b)] p) :=
    tendsto_nhdsWithin_iff.2
      ⟨hq0 ▸ hqc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hev.mono fun t ht => ht.1⟩
  have hlp : Tendsto (fun t => D'.incl (σ t)) (𝓝[>] (0 : ℝ))
      (𝓝[{w | w.2 ^ 2 ≤ D'.height w.1}] lensPoint (Y.cap b ∘ flatCoord) (κ' b) p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(((hd.cap b).continuousOn_lensPoint p
      (hd.lensPoint_hemisphere hp).1).tendsto.comp hqt).congr' (hσ.mono fun t ht => ht.1.symm),
      Eventually.of_forall fun t => (D'.incl_level _).le⟩
  have hσt : Tendsto σ (𝓝[>] (0 : ℝ)) (𝓝[P.openCapsᶜ] (P.cap i b p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(D'.incl.continuous.isClosedEmbedding
      D'.injective_incl).isInducing.tendsto_nhds_iff.2 ?_, hσ.mono fun t ht h => ht.2 ?_⟩
    · rw [hd.incl_cap hH i hp]
      exact hlp.mono_right nhdsWithin_le_nhds
    · simp only [ArcPairs.openCaps, ArcPairs.closedCaps, mem_iUnion] at h ⊢
      obtain ⟨i', b', p', ⟨hp', -⟩, e'⟩ := h
      exact ⟨i', b', p', hp', e'⟩
  obtain ⟨-, -, -, hcont, -⟩ := id hH
  have h1 := ((hd.continuousOn_squashRegion _ ?_).tendsto.comp hlp).congr'
    (hσ.mono fun t ht => hd.squashRegion_incl_of_notMem_closedCaps hH ht.2)
  · exact tendsto_nhds_unique h1
      ((D.incl.continuous.tendsto _).comp ((hcont _ hs).tendsto.comp hσt))
  · exact ((hd.cap b).lensPoint_spec (hd.lensPoint_hemisphere hp).1).1.2

/-- **The squash of the connecting manifold of the cut sheet onto that of the sheet.** -/
theorem exists_squashMap (hH : Y.IsFoldedData θ e D D' P glue)
    {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
    {j : W.carrier → X.carrier × ℝ} (hW : D.IsConnectingManifold W j)
    {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
    {j' : W'.carrier → Y.sheet.carrier × ℝ} (hW' : D'.IsConnectingManifold W' j') :
    ∃ π : W'.carrier → W.carrier, Continuous π ∧ Surjective π ∧
      (∀ z, j (π z) = Y.squashRegion S κ κ' m (j' z)) ∧
      (∀ z z', π z = π z' ↔
        z = z' ∨ ∃ s s', z = W'.outEnd s ∧ z' = W'.outEnd s' ∧ P.Identified s s') ∧
      (∀ z, (𝓡∂ (2 + 1)).IsInteriorPoint z →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ π z) ∧
      ∀ s ∉ P.openCaps, π (W'.outEnd s) = W.outEnd (glue s) := by
  have hreg' : ∀ z, (j' z).2 ^ 2 ≤ D'.height (j' z).1 := fun z => by
    have := mem_range_self (f := j') z
    rwa [hW'.range_eq] at this
  choose π hπ using fun z => show ∃ u, j u = Y.squashRegion S κ κ' m (j' z) by
    have := hd.mapsTo_squashRegion (hreg' z)
    rwa [← hW.range_eq] at this
  have hrange' : ∀ {v}, v.2 ^ 2 ≤ D'.height v.1 → ∃ z, j' z = v := fun {v} hv => by
    have : v ∈ {p : Y.sheet.carrier × ℝ | p.2 ^ 2 ≤ D'.height p.1} := hv
    rwa [← hW'.range_eq] at this
  have hcont : Continuous π :=
    (hW.contMDiff.continuous.isClosedEmbedding hW.injective).isInducing.continuous_iff.2
      ((hd.continuousOn_squashRegion.comp_continuous hW'.contMDiff.continuous hreg').congr
        fun z => (hπ z).symm)
  refine ⟨π, hcont, fun u => ?_, hπ, fun z z' => ⟨fun e => ?_, ?_⟩, fun z hz => ?_,
    fun s hs => ?_⟩
  · have hu : (j u).2 ^ 2 ≤ D.height (j u).1 := by
      have := mem_range_self (f := j) u
      rwa [hW.range_eq] at this
    obtain ⟨v, hv, hvu⟩ := hd.surjOn_squashRegion hu
    obtain ⟨z, rfl⟩ := hrange' hv
    exact ⟨z, hW.injective ((hπ z).trans hvu)⟩
  · have e' := congrArg j e
    rw [hπ, hπ] at e'
    obtain ⟨hnum, -⟩ := id hH
    rcases (hd.squashRegion_eq_iff (hreg' z) (hreg' z')).1 e' with
      h | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl (hW'.injective h)
    all_goals
      have hflip : flipZ p ∈ hemisphere false := by
        obtain ⟨g1, g2⟩ := hp
        refine ⟨?_, by simpa [flipZ] using g2⟩
        show p.1 ^ 2 + p.2.1 ^ 2 + (-p.2.2) ^ 2 = 1
        rw [neg_sq]
        exact g1
    · refine Or.inr ⟨P.cap (Fin.cast hnum.symm 0) true p,
        P.cap (Fin.cast hnum.symm 0) false (flipZ p), hW'.injective (h1.trans ?_),
        hW'.injective (h2.trans ?_), _, p, hp, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hW'.outEnd, hd.incl_cap hH _ hp]
      · rw [hW'.outEnd, hd.incl_cap hH _ hflip]
    · refine Or.inr ⟨P.cap (Fin.cast hnum.symm 0) false (flipZ p),
        P.cap (Fin.cast hnum.symm 0) true p, hW'.injective (h2.trans ?_),
        hW'.injective (h1.trans ?_), _, p, hp, Or.inr ⟨rfl, rfl⟩⟩
      · rw [hW'.outEnd, hd.incl_cap hH _ hflip]
      · rw [hW'.outEnd, hd.incl_cap hH _ hp]
  · rintro (rfl | ⟨s, s', rfl, rfl, i, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    all_goals
      have hflip : flipZ p ∈ hemisphere false := by
        obtain ⟨g1, g2⟩ := hp
        refine ⟨?_, by simpa [flipZ] using g2⟩
        show p.1 ^ 2 + p.2.1 ^ 2 + (-p.2.2) ^ 2 = 1
        rw [neg_sq]
        exact g1
      refine hW.injective ?_
      rw [hπ, hπ, hW'.outEnd, hW'.outEnd, hd.incl_cap hH i hp, hd.incl_cap hH i hflip]
    exacts [hd.squashRegion_flipZ hp, (hd.squashRegion_flipZ hp).symm]
  · have hlt := (IsFitted.isInteriorPoint_iff_sq_lt hW').1 hz
    have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (π z) := (IsFitted.isInteriorPoint_iff_sq_lt hW).2
      (by rw [hπ]; exact hd.sq_lt_squashRegion hlt)
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hW.injective
      (IsFitted.isLocalDiffeomorphAt_of_interior hW hint) ?_
    rw [show j ∘ π = Y.squashRegion S κ κ' m ∘ j' from funext hπ]
    exact (IsFitted.isLocalDiffeomorphAt_of_interior hW' hz).comp _ _
      (hd.isLocalDiffeomorphAt_squashRegion hlt)
  · exact hW.injective (by rw [hπ, hW'.outEnd, hW.outEnd, hd.squashRegion_incl hH hs])

end IntervalCut.IsSquashData

end DefectTQFT.FRS

end
