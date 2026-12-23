/-
The double of a sheet cut along an interval has the caps of the cut.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Folded
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.IntervalCaps
import Canon.Lemmas.DefectTQFT.FRS.FoldedData
import Canon.Lemmas.DefectTQFT.FRS.SphereFrames

/-!
# The handle of an interval cut

On any double of a sheet cut along an interval, with the marks carried from a double of the sheet
and one at each new end, the half-discs lift to a pair of caps, and the map which forgets the cut
closes the pair.

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_isFoldedData_height`: the data of the handle exist, over the
  equation of any given double of the cut sheet.
-/

open CategoryTheory Set Filter DGGPR
open DefectTQFT.FlatDisc DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A}

/-- The real sign is the sign. -/
theorem realSign_eq_sign (x : ℝ) : Real.sign x = (SignType.sign x : ℝ) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Real.sign_of_neg h, h]
  · simp
  · simp [Real.sign_of_pos h, h]

/-- The points of space over an open part of the plane, read on the sphere, form an open set. -/
theorem isOpen_spaceOver {W : Set (ℝ × ℝ)} (hW : IsOpen W) :
    IsOpen ({p | 0 < sqLength p} ∩ (fun p => planeLin (spacePoint (ofSpace p))) ⁻¹' W) := by
  refine ContinuousOn.isOpen_inter_preimage (fun p hp => ?_) ?_ hW
  · exact ((planeLin.continuous.comp contMDiff_spacePoint.continuous).continuousAt.comp
      (contMDiffAt_ofSpace hp).continuousAt).continuousWithinAt
  · exact isOpen_lt continuous_const (by unfold sqLength; fun_prop)

/-- **The handle of an interval cut.**  On a double of the cut sheet with suitable marks there are
caps over the half-discs, and a map to the double of the sheet which closes them; its equation
is that of any given double of the cut sheet. -/
theorem IntervalCut.exists_isFoldedData_height {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}
    {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (hf : IsIntervalCollar X f r M N) (Y : IntervalCut X f r M N U U' ψ ψ') (θ : 𝟭 C ≅ 𝟭 C)
    (e : U ≅ U'ᘁ) (D : Double X) (E : Double Y.sheet) :
    ∃ (D' : Double Y.sheet) (P : ArcPairs D'.surface) (glue : _),
      Y.IsFoldedData θ e D D' P glue ∧ IsFolded (T := D.surface) P glue ∧
        D'.height = E.height := by
  classical
  choose c hc using Y.exists_capLift E
  obtain ⟨a, ha⟩ := hf.exists_bandLift D
  have : Nonempty X.carrier := ⟨f (0, 0)⟩
  have : Nonempty D.surface.surface.carrier := D.nonempty_surface (f (0, 0))
  have : Nonempty E.surface.surface.carrier := E.nonempty_surface (Y.rest (f (0, 0)))
  set V : Set X.carrier := (f '' chord)ᶜ with hV
  have hVo : IsOpen V := hf.isClosed_interval.isOpen_compl
  have hrest : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Y.rest x ∧
      X.orientation.PreservesAt Y.sheet.orientation Y.rest x := fun x hx =>
    ⟨Y.isLocalDiffeomorphAt_rest hf hx, (Y.rest_smooth x hx).2.1⟩
  obtain ⟨hRo, π, hπ, hπl⟩ := exists_inverse_on hVo hrest Y.rest_injOn
  obtain ⟨g, hg⟩ := D.isDoubling.exists_lift E.isDoubling hVo hrest
  obtain ⟨l, hl⟩ := E.isDoubling.exists_lift D.isDoubling hRo hπl
  have hsphere : ∀ {p : ℝ × ℝ × ℝ}, p ∈ roundSphere → spacePoint (ofSpace p) = p :=
    fun {p} hp => FlatDisc.spacePoint_ofSpace (show sqLength p = 1 from hp)
  have hequator : ∀ {p : ℝ × ℝ × ℝ}, p ∈ equator → ∀ b, p ∈ hemisphere b := fun {p} hp b =>
    ⟨hp.1, by rw [hp.2, mul_zero]⟩
  have hhemi : ∀ {b p}, p ∈ hemisphere b → planeLin (spacePoint (ofSpace p)) ∈ discCap r b :=
    fun hp => planeLin_mem_discCap hf.width.1 hp
  have hinj : ∀ {b b' p p'}, p ∈ hemisphere b → p' ∈ hemisphere b' →
      c b (ofSpace p) = c b' (ofSpace p') → b = b' ∧ p = p' := fun hp hp' h => by
    obtain ⟨h1, h2⟩ := IntervalCut.capLift_injective hc (hhemi hp) (hhemi hp') h
    exact ⟨h1, ofSpace_injOn hp.1 hp'.1 h2⟩
  have hpole : ∀ b, pole b ∈ hemisphere b := fun b => by
    refine ⟨show (pole b).1 ^ 2 + (pole b).2.1 ^ 2 + (pole b).2.2 ^ 2 = 1 from ?_, ?_⟩ <;>
      cases b <;> norm_num [pole]
  have hrestiff := IntervalCut.notMem_rest_iff hc hf
  have hoff : ∀ {b p}, p ∈ hemisphere b → (E.incl (c b (ofSpace p))).1 ∉ Y.rest '' V :=
    fun {b p} hp => (hrestiff _).2 ⟨b, p, hp, rfl⟩
  -- the marks
  let q : Bool → MarkedPoint C E.surface.surface := fun b =>
    { pt := c b (ofSpace (pole b))
      positive := false
      vec := mfderiv (𝓡 2) (𝓡 2) (c b) (ofSpace (pole b))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (pole b) (0, 1, 0))
      vec_ne_zero := fun h => by
        have h1 := (IntervalCut.capLift_pole hc hf b).2.2
        rw [h] at h1
        exact lt_irrefl (0 : ℝ) (lt_of_lt_of_eq h1 (map_zero _))
      colour := cond b U U' }
  have hcolour : ∀ b, cond b U U' = Y.sheet.bdryColour (Y.bdryEquiv (Sum.inr b)) := fun b => by
    cases b
    · exact Y.lower_field.1.symm
    · exact Y.upper_field.1.symm
  obtain ⟨marks, hmarks, hqM, hMq, hMD⟩ := exists_markFamily D E hVo hrest Y.rest_injOn
    (fun s hs => ⟨(hg s hs).1, (hg s hs).2.1⟩)
    (iB := Y.bulkEquiv)
    (fun b => ⟨hf.bulk_notMem b, (Y.bulk_old b).1, (Y.bulk_old b).2.1, (Y.bulk_old b).2.2.1,
      (Y.bulk_old b).2.2.2.1⟩)
    (iE := fun b => Y.bdryEquiv (Sum.inl b))
    (fun b => ⟨hf.bdry_notMem b, (Y.bdry_old b).1, (Y.bdry_old b).2.1, (Y.bdry_old b).2.2.1⟩)
    q (fun b b' h => (hinj (hpole b) (hpole b') h).1) (fun b => hoff (hpole b))
    (fun b => Or.inr ⟨Y.bdryEquiv (Sum.inr b), by
      rw [(Y.bdry_new b).1]
      exact (congrArg Prod.fst (IntervalCut.capLift_pole hc hf b).1).symm⟩)
    (fun b hb => absurd (Y.bulkEquiv.surjective b) hb)
    (fun b hb => by
      obtain ⟨b₀ | b₀, rfl⟩ := Y.bdryEquiv.surjective b
      · exact absurd ⟨b₀, rfl⟩ hb
      · obtain ⟨h1, h2, h3⟩ := IntervalCut.capLift_pole hc hf b₀
        exact ⟨b₀, h1.trans (by rw [(Y.bdry_new b₀).1]), rfl, hcolour b₀, h2, fun _ => h3,
          fun h => absurd (Y.bdry_new b₀).2 h⟩)
  let E' : Double Y.sheet := E.withMarks hmarks
  let P : ArcPairs E'.surface :=
    { num := 1
      cap := fun _ b p => c b (ofSpace p)
      colour := fun _ b => cond b U U'
      coupon := fun _ => (TensorCat.ribbonScalarDim k θ U)⁻¹ • e.inv
      contMDiffOn_cap := fun _ b => by
        refine ⟨{p | 0 < sqLength p} ∩ (fun p => planeLin (spacePoint (ofSpace p))) ⁻¹'
          {z | -r < side b * z.2}, ?_, fun p hp => ⟨?_, (hhemi hp).2⟩, fun p hp => ?_⟩
        · exact isOpen_spaceOver
            (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
        · exact lt_of_lt_of_eq one_pos hp.1.symm
        · exact ((hc b _ ⟨planeLin_mem _, hp.2⟩).2.2.1.comp p
            (contMDiffAt_ofSpace hp.1)).contMDiffWithinAt
      cap_injective := fun i j b b' p p' hp hp' h =>
        ⟨Subsingleton.elim i j, hinj hp hp' h⟩
      cap_positive := fun _ b p hp v w _ _ hdet =>
        isPositiveFrame_comp_ofSpace (lt_of_lt_of_eq one_pos hp.1.symm)
          (hc b _ (hhemi hp)).2.2.2 ((hc b _ (hhemi hp)).2.2.1.mdifferentiableAt (by simp)) hdet
      mark := fun _ b => ⟨q b, rfl, hqM ⟨b, rfl⟩, rfl, rfl, 1, one_pos, by
        rw [one_smul]
        exact (mfderiv_comp_apply (pole b) ((hc b _ (hhemi (hpole b))).2.2.1.mdifferentiableAt
          (by simp)) ((contMDiffAt_ofSpace (lt_of_lt_of_eq one_pos
            (hpole b).1.symm)).mdifferentiableAt (by simp)) _).symm⟩
      mark_unique := fun _ b p hp m hm h => by
        rcases hMq m hm with ⟨b', rfl⟩ | ⟨m₀, -, hm₀, hpt, -⟩
        · obtain ⟨rfl, h'⟩ := hinj (hpole b') hp h
          exact h'.symm
        · exact absurd ⟨_, hm₀, (hg _ hm₀).1.symm⟩
            (show (E.incl (g m₀.pt)).1 ∉ Y.rest '' V from hpt ▸ h ▸ hoff hp) }
  have hcaps : ∀ s, s ∈ P.closedCaps ↔ ∃ b, ∃ p ∈ hemisphere b, c b (ofSpace p) = s := fun s =>
    mem_iUnion.trans ⟨fun ⟨_, h⟩ => mem_iUnion.1 h,
      fun h => ⟨(0 : Fin 1), mem_iUnion.2 h⟩⟩
  have hclosed : ∀ s : E.surface.surface.carrier,
      s ∉ P.closedCaps ↔ (E.incl s).1 ∈ Y.rest '' V := fun s =>
    not_iff_comm.1 ((hrestiff s).trans (hcaps s).symm)
  have hopen : ∀ s, s ∈ P.openCaps ↔
      ∃ b, ∃ p ∈ hemisphere b, p.2.2 ≠ 0 ∧ c b (ofSpace p) = s := fun s =>
    mem_iUnion.trans ⟨fun ⟨_, h⟩ =>
      let ⟨b, p, ⟨hp, hz⟩, e⟩ := mem_iUnion.1 h
      ⟨b, p, hp, hz, e⟩, fun ⟨b, p, hp, hz, e⟩ =>
        ⟨(0 : Fin 1), mem_iUnion.2 ⟨b, p, ⟨hp, hz⟩, e⟩⟩⟩
  let G : E.surface.surface.carrier → D.surface.surface.carrier := fun s =>
    if h : ∃ p ∈ equator, ∃ b, c b (ofSpace p) = s then a (ofSpace (Classical.choose h)) else l s
  have hGl : ∀ s, (E.incl s).1 ∈ Y.rest '' V → G s = l s := fun s hs => by
    refine dif_neg fun ⟨p, hp, b, h⟩ => ?_
    exact absurd (h.symm ▸ hs) (hoff (hequator hp b))
  have hlx : ∀ s x, x ∈ V → (E.incl s).1 = Y.rest x → (D.incl (G s)).1 = x ∧
      SignType.sign (D.incl (G s)).2 = SignType.sign (E.incl s).2 := fun s x hx h => by
    have hs : (E.incl s).1 ∈ Y.rest '' V := ⟨x, hx, h.symm⟩
    rw [hGl s hs]
    exact ⟨(hl s hs).1.trans (by rw [h, hπ x hx]), (hl s hs).2.1⟩
  have hband : ∀ {p : ℝ × ℝ × ℝ}, p ∈ roundSphere → |p.2.2| < r →
      (D.incl (a (ofSpace p))).1 = f (p.1, p.2.2) ∧
        SignType.sign (D.incl (a (ofSpace p))).2 = SignType.sign p.2.1 := fun {p} hp hlt => by
    obtain ⟨h1, h2, -⟩ := ha (ofSpace p) (by rw [hsphere hp]; exact hlt)
    rw [flatSide, hsphere hp] at h2
    rw [hsphere hp] at h1
    exact ⟨h1, h2⟩
  have hrim : ∀ (b : Bool), ∀ p ∈ roundSphere, |p.2.2| < r → side b * p.2.2 ≤ 0 →
      G (c b (ofSpace p)) = a (ofSpace p) := fun b p hp hlt hle => by
    rcases eq_or_ne p.2.2 0 with h0 | h0
    · have hex : ∃ p' ∈ equator, ∃ b', c b' (ofSpace p') = c b (ofSpace p) :=
        ⟨p, ⟨hp, h0⟩, b, rfl⟩
      obtain ⟨hp', b', he⟩ := hex.choose_spec
      refine (dif_pos hex).trans ?_
      exact congrArg (fun z => a (ofSpace z)) (hinj (hequator hp' b') (hequator ⟨hp, h0⟩ b) he).2
    · have hneg : side b * p.2.2 < 0 := lt_of_le_of_ne hle
        (mul_ne_zero (by cases b <;> norm_num [side]) h0)
      have hmem : planeLin (spacePoint (ofSpace p)) ∈ discCap r b := by
        refine ⟨planeLin_mem _, ?_⟩
        rw [hsphere hp]
        have h1 : |side b * p.2.2| < r := by cases b <;> simpa [side] using hlt
        exact (abs_lt.1 h1).1
      obtain ⟨hc1, hc2, -⟩ := hc b _ hmem
      have hpl : planeLin (spacePoint (ofSpace p)) = (p.1, p.2.2) := by rw [hsphere hp]; rfl
      have hd : (p.1, p.2.2) ∈ discStrip r := ⟨hpl ▸ planeLin_mem _, hlt⟩
      have hx : f (p.1, p.2.2) ∈ V := by
        rintro ⟨z, hz, hze⟩
        have hz' : z ∈ discStrip r := ⟨hz.1, by rw [hz.2, abs_zero]; exact hf.width.1⟩
        exact h0 ((congrArg Prod.snd (hf.injOn hz' hd hze)).symm.trans hz.2)
      rw [hpl] at hc1
      rw [hpl] at hmem
      have hov := (Y.overlap _ hx b (p.1, p.2.2) hmem).2 ⟨hneg, rfl⟩
      obtain ⟨h1, h2⟩ := hlx _ _ hx (hc1.trans hov.symm)
      refine D.isDoubling.eq_of (h1.trans (hband hp hlt).1.symm) ?_
      rw [h2, hc2, (hband hp hlt).2, flatSide, hsphere hp]
      rfl
  have hgU : ∀ {s}, (D.incl s).1 ∈ V → (E.incl (g s)).1 ∈ Y.rest '' V :=
    fun {s} hs => ⟨_, hs, (hg s hs).1.symm⟩
  have hGg : ∀ s, (D.incl s).1 ∈ V → G (g s) = s := fun s hs => by
    obtain ⟨h1, h2⟩ := hlx (g s) _ hs (hg s hs).1
    exact D.isDoubling.eq_of h1 (h2.trans (hg s hs).2.1)
  have hsmooth : ∀ s ∉ P.closedCaps, ContMDiffAt (𝓡 2) (𝓡 2) ∞ G s ∧
      E.surface.surface.orientation.PreservesAt D.surface.surface.orientation G s := fun s hs => by
    have hs' := (hclosed s).1 hs
    have heq : l =ᶠ[𝓝 s] G :=
      ((hRo.preimage (continuous_fst.comp E.incl.continuous)).eventually_mem hs').mono
        fun y hy => (hGl y hy).symm
    obtain ⟨-, -, h1, h2⟩ := hl s hs'
    exact ⟨h1.congr_of_eventuallyEq heq.symm, h2.congr_of_eventuallyEq heq⟩
  have hzero : ∀ {s : E.surface.surface.carrier} {b p}, s ∉ P.openCaps → p ∈ hemisphere b →
      c b (ofSpace p) = s → p.2.2 = 0 := fun {s b p} hs hp h =>
    by_contra fun h0 => hs ((hopen s).2 ⟨b, p, hp, h0, h⟩)
  refine ⟨E', P, G, ⟨rfl, fun b p hp => ?_, rfl, fun s hs => ?_, ?_⟩,
    ⟨hsmooth, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · -- the position of the caps
    obtain ⟨h1, h2, -⟩ := hc b _ (hhemi hp)
    rw [flatSide, hsphere hp.1] at h2
    rw [hsphere hp.1] at h1
    refine Prod.ext h1 ?_
    show (E.incl (c b (ofSpace p))).2 =
      Real.sign p.2.1 * Real.sqrt (E.height (Y.cap b (p.1, p.2.2)))
    rw [← sign_mul_abs (E.incl (c b (ofSpace p))).2, h2, ← Real.sqrt_sq_eq_abs, E.incl_level, h1,
      realSign_eq_sign]
    rfl
  · -- continuity up to the rims
    by_cases hcl : s ∈ P.closedCaps
    swap
    · exact (hsmooth s hcl).1.continuousAt.continuousWithinAt
    obtain ⟨b, p, hp, rfl⟩ := (hrestiff s).1 (fun h => (hclosed s).2 h hcl)
    have h0 : p.2.2 = 0 := hzero hs hp rfl
    obtain ⟨-, -, hcs, hco⟩ := hc b _ (hhemi hp)
    have hev : ∀ᶠ u in 𝓝 (ofSpace p), planeLin (spacePoint u) ∈ discCap r b ∧
        |(planeLin (spacePoint u)).2| < r := by
      have hcont : Continuous fun u : S2 => (planeLin (spacePoint u)).2 :=
        continuous_snd.comp (planeLin.continuous.comp contMDiff_spacePoint.continuous)
      have h : |(planeLin (spacePoint (ofSpace p))).2| < r := by
        rw [hsphere hp.1, show (planeLin p).2 = p.2.2 from rfl, h0, abs_zero]
        exact hf.width.1
      filter_upwards [(isOpen_lt (continuous_abs.comp hcont) continuous_const).eventually_mem h]
        with u hu
      refine ⟨⟨planeLin_mem u, ?_⟩, hu⟩
      have h1 : |side b * (planeLin (spacePoint u)).2| < r := by
        cases b <;> simpa [side] using hu
      exact (abs_lt.1 h1).1
    obtain ⟨B, hB, -⟩ := hco
    have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (hev.mono fun u hu => (hc b u hu.1).2.2.1)
      ((funext hB : ⇑B = _) ▸ B.bijective)
    obtain ⟨Φ, hΦp, hΦ⟩ := hloc
    refine fun W hW => eventually_nhdsWithin_iff.2 ?_
    show ∀ᶠ (y : E.surface.surface.carrier) in 𝓝 (c b (ofSpace p)), y ∈ P.openCapsᶜ → G y ∈ W
    rw [hΦ hΦp]
    show ∀ᶠ (y : E.surface.surface.carrier) in 𝓝 (Φ.toOpenPartialHomeomorph (ofSpace p)),
      y ∈ P.openCapsᶜ → G y ∈ W
    rw [← Φ.toOpenPartialHomeomorph.map_nhds_eq hΦp, eventually_map]
    have hW' : W ∈ 𝓝 (a (ofSpace p)) := by
      rwa [← hrim b p hp.1 (by rw [h0, abs_zero]; exact hf.width.1) (by rw [h0, mul_zero])]
    have hat := (ha (ofSpace p) hev.self_of_nhds.2).2.2.1.continuousAt
    filter_upwards [hev, hat.eventually hW', Φ.open_source.mem_nhds hΦp] with u hu huW huΦ hy
    rw [show Φ.toOpenPartialHomeomorph u = c b u from (hΦ huΦ).symm] at hy ⊢
    have hu' : |(spacePoint u).2.2| < r := hu.2
    rcases le_or_gt (side b * (spacePoint u).2.2) 0 with hle | hgt
    · have h := hrim b (spacePoint u) (sqLength_spacePoint u) hu' hle
      rw [ofSpace_spacePoint] at h
      rw [h]
      exact huW
    · refine absurd ((hopen _).2 ⟨b, spacePoint u, ⟨sqLength_spacePoint u, hgt.le⟩, ?_, ?_⟩) hy
      · exact fun h => lt_irrefl (0 : ℝ) (by rw [h, mul_zero] at hgt; exact hgt)
      · rw [ofSpace_spacePoint]
  · -- the map keeps points and sheets
    exact fun s _ x hx h => hlx s x hx h
  · -- injective off the caps
    intro s hs t ht h
    obtain ⟨x, hx, hxs⟩ := (hclosed s).1 hs
    obtain ⟨y, hy, hyt⟩ := (hclosed t).1 ht
    obtain ⟨h1, h2⟩ := hlx s x hx hxs.symm
    obtain ⟨h1', h2'⟩ := hlx t y hy hyt.symm
    rw [h] at h1 h2
    refine E.isDoubling.eq_of ?_ (h2.symm.trans h2')
    rw [← hxs, ← hyt, h1.symm.trans h1']
  · -- the rims
    refine ⟨fun _ p => a (ofSpace p), r, hf.width.1, fun _ => ?_, fun _ p hp v w _ _ hdet => ?_,
      fun i j p hp p' hp' h => ⟨Subsingleton.elim i j, ?_⟩, fun _ p hp s hs h => ?_,
      fun _ b p hp hlt hle => hrim b p hp hlt hle⟩
    · refine ⟨{p | 0 < sqLength p} ∩ (fun p => planeLin (spacePoint (ofSpace p))) ⁻¹'
        {z | |z.2| < r}, ?_, fun p hp => ⟨?_, ?_⟩, fun p hp => ?_⟩
      · exact isOpen_spaceOver (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      · exact lt_of_lt_of_eq one_pos hp.1.symm
      · show |(planeLin (spacePoint (ofSpace p))).2| < r
        rw [hsphere hp.1, show (planeLin p).2 = p.2.2 from rfl, hp.2, abs_zero]
        exact hf.width.1
      · exact ((ha _ hp.2).2.2.1.comp p (contMDiffAt_ofSpace hp.1)).contMDiffWithinAt
    · have hb : |(planeLin (spacePoint (ofSpace p))).2| < r := by
        rw [hsphere hp.1, show (planeLin p).2 = p.2.2 from rfl, hp.2, abs_zero]
        exact hf.width.1
      exact isPositiveFrame_comp_ofSpace (lt_of_lt_of_eq one_pos hp.1.symm) (ha _ hb).2.2.2
        ((ha _ hb).2.2.1.mdifferentiableAt (by simp)) hdet
    · have hlt : ∀ {p : ℝ × ℝ × ℝ}, p ∈ equator → |p.2.2| < r := fun hp => by
        rw [hp.2, abs_zero]; exact hf.width.1
      obtain ⟨h1, h2⟩ := hband hp.1 (hlt hp)
      obtain ⟨h1', h2'⟩ := hband hp'.1 (hlt hp')
      have h' : a (ofSpace p) = a (ofSpace p') := h
      rw [h'] at h1 h2
      have hd : ∀ {p : ℝ × ℝ × ℝ}, p ∈ equator → (p.1, p.2.2) ∈ discStrip r := fun {p} hp =>
        ⟨by
          have := planeLin_mem (ofSpace p)
          rw [hsphere hp.1] at this
          exact this, hlt hp⟩
      have hxz := hf.injOn (hd hp) (hd hp') (h1.symm.trans h1')
      refine ofSpace_injOn hp.1 hp'.1 (isDoubling_flatIncl.eq_of ?_ ?_)
      · show flatProj (ofSpace p) = flatProj (ofSpace p')
        simp only [flatProj, hsphere hp.1, hsphere hp'.1]
        exact congrArg flatPt hxz
      · show SignType.sign (flatSide (ofSpace p)) = SignType.sign (flatSide (ofSpace p'))
        rw [flatSide, flatSide, hsphere hp.1, hsphere hp'.1]
        exact h2.symm.trans h2'
    · obtain ⟨x, hx, hxs⟩ := (hclosed s).1 hs
      refine hx ⟨(p.1, p.2.2), ⟨?_, hp.2⟩, ?_⟩
      · have := planeLin_mem (ofSpace p)
        rw [hsphere hp.1] at this
        exact this
      · rw [← (hband hp.1 (by rw [hp.2, abs_zero]; exact hf.width.1)).1,
          ← (hlx s x hx hxs.symm).1, h]
  · -- onto
    intro t
    by_cases ht : (D.incl t).1 ∈ V
    · refine ⟨g t, fun hcl => ?_, hGg t ht⟩
      obtain ⟨b, p, hp, -, hbp⟩ := (hopen _).1 hcl
      exact hoff hp (hbp.symm ▸ hgU ht)
    · obtain ⟨p₀, hp₀, he⟩ := not_not.1 ht
      have hp₀' : p₀ ∈ discStrip r := ⟨hp₀.1, by rw [hp₀.2, abs_zero]; exact hf.width.1⟩
      obtain ⟨u, hu1, hu2⟩ := isDoubling_flatIncl.exists_over (y := flatPt p₀)
        (σ := SignType.sign (D.incl t).2) (by
          rw [sign_eq_zero_iff, D.isDoubling.snd_eq_zero_iff, ← he, hf.boundary p₀ hp₀',
            FlatDisc.mem_boundary_iff, flatCoord_flatPt hp₀.1])
      have hplane : planeLin (spacePoint u) = p₀ :=
        ((flatCoord_flatProj u).symm.trans (congrArg flatCoord hu1)).trans (flatCoord_flatPt hp₀.1)
      have hz : (spacePoint u).2.2 = 0 := (congrArg Prod.snd hplane).trans hp₀.2
      have hu : spacePoint u ∈ equator := ⟨sqLength_spacePoint u, hz⟩
      refine ⟨c true (ofSpace (spacePoint u)), fun hcl => ?_, ?_⟩
      · obtain ⟨b, p, hp, hp0, hbp⟩ := (hopen _).1 hcl
        exact hp0 (((hinj hp (hequator hu true) hbp).2).symm ▸ hz)
      · have hlt : |(spacePoint u).2.2| < r := by rw [hz, abs_zero]; exact hf.width.1
        rw [hrim true _ hu.1 hlt (by rw [hz, mul_zero])]
        obtain ⟨h1, h2⟩ := hband hu.1 hlt
        exact D.isDoubling.eq_of (h1.trans ((congrArg f hplane).trans he)) (h2.trans hu2)
  · -- the marks are carried
    intro m hm hmc
    rcases hMq m hm with ⟨b, rfl⟩ | ⟨m₀, hm₀, hm₀V, hpt, hpos, hcol, hvec⟩
    · exact absurd ⟨(0, b), rfl⟩ hmc
    refine ⟨(hclosed _).2 (hpt ▸ hgU hm₀V), m₀, hm₀, ?_, hpos.symm, hcol.symm, ?_⟩
    · rw [hpt, hGg _ hm₀V]
    · have hid : G ∘ g =ᶠ[𝓝 m₀.pt] id :=
        ((hVo.preimage (continuous_fst.comp D.incl.continuous)).eventually_mem hm₀V).mono
          fun y hy => hGg y hy
      have h1 := mfderiv_comp_apply m₀.pt
        ((hsmooth _ ((hclosed _).2 (hgU hm₀V))).1.mdifferentiableAt (by simp))
        ((hg _ hm₀V).2.2.1.mdifferentiableAt (by simp)) m₀.vec
      rw [hid.mfderiv_eq, mfderiv_id] at h1
      have key : ∀ (x : E.surface.surface.carrier) (v : EuclideanSpace ℝ (Fin 2)), x = g m₀.pt →
          v = mfderiv (𝓡 2) (𝓡 2) g m₀.pt m₀.vec →
          (mfderiv (𝓡 2) (𝓡 2) G x v : EuclideanSpace ℝ (Fin 2)) = m₀.vec := by
        rintro _ _ rfl rfl
        exact h1.symm
      exact key _ _ hpt hvec
  · -- all marks are reached
    intro m hm
    obtain ⟨m', hm', hpt, hfst⟩ := hMD m hm
    refine ⟨m', hm', fun ⟨⟨i, b⟩, hib⟩ =>
      hoff (hpole b) ((congrArg (fun y => (E.incl y).1 ∈ Y.rest '' V) hib).mpr hfst), ?_⟩
    rw [hpt, hGg]
    rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact hb ▸ hf.bulk_notMem b
    · exact hb ▸ hf.bdry_notMem b

end DefectTQFT.FRS

end
