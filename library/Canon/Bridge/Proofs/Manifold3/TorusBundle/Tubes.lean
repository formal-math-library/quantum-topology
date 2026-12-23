import Canon.Bridge.Proofs.Manifold3.TorusBundle.Presentation
import Canon.Bridge.Proofs.Manifold3.TorusBundle.RingTubes
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelTubes

/-!
# Tubes about a necklace round an unknot

A framed link on the necklace and the first coordinate circle, with framing zero on the circle
and `- n k` on the ring of number `k`, is isotopic to one whose tubes are the standard tubes of
radii as small as wished.

## Main results

* `Canon.TorusNecklace.exists_isNecklaceTubes`.
-/

noncomputable section

open Set Metric Complex Function Topology
open scoped ComplexConjugate Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open Link Link.IsOpenTubeFamily

/-- A framed link on the cores of a system of tubes in space is isotopic to a framed link with
these cores as components and the same framing numbers. -/
theorem exists_isIsotopicUnoriented_coreLink (L : SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hsys : IsTubeSystem τ)
    (hc : ∀ i : Fin L.numComponents, range (hsys.coreLink.curve i) = range (L.curve i)) :
    ∃ (f : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hf : ∀ i, IsFraming (hsys.coreLink.curve i) (f i)),
      L.IsIsotopicUnoriented { toLink := hsys.coreLink, framing := f, isFraming := hf } ∧
        ∀ i, ({ toLink := hsys.coreLink, framing := f, isFraming := hf } :
          SpatialFramedLink).framingNumber i = L.framingNumber i := by
  choose rv g hg using fun i : Fin L.numComponents =>
    exists_circleReparam (hsys.coreLink.smooth i) (L.smooth i) (hsys.coreLink.periodic i)
      (L.periodic i) (hsys.coreLink.deriv_ne_zero i) (L.deriv_ne_zero i)
      (fun s t e => (hsys.coreLink.eq_imp i i s t e).2) (fun s t e => (L.eq_imp i i s t e).2)
      (hc i).subset
  let σ : Fin L.numComponents → ℝ → ℝ := fun i t => (g i).toFun (if rv i then -t else t)
  have hσ : ∀ i t, hsys.coreLink.curve i t = L.curve i (σ i t) := fun i t => by
    rw [← hg i]
    cases rv i <;> simp
  have hσs : ∀ i, ContDiff ℝ ∞ (σ i) := fun i => (g i).smooth.comp (by
    cases rv i <;> simp <;> fun_prop)
  have hσp : ∀ i t, ∃ j : ℤ, σ i (t + 1) = σ i t + j := fun i t => by
    simp only [σ]
    cases rv i
    · exact ⟨1, by simp [(g i).map_add_one]⟩
    · exact ⟨-1, by simpa [neg_add, add_comm] using (g i).map_add_int (-t) (-1)⟩
  have hper : ∀ i (j : ℤ) s, L.framing i (s + j) = L.framing i s := fun i j s => by
    simpa using (L.isFraming i).periodic.int_mul j s
  have hf : ∀ i, IsFraming (hsys.coreLink.curve i) fun t => L.framing i (σ i t) := fun i => by
    refine ⟨(L.isFraming i).smooth.comp (hσs i), fun t => ?_, fun t d e => ?_⟩
    · obtain ⟨j, hj⟩ := hσp i t
      exact (congrArg (L.framing i) hj).trans (hper i j _)
    · refine (L.isFraming i).ne_smul_deriv (σ i t) (d * deriv (σ i) t) (e.trans ?_)
      rw [mul_smul, funext (hσ i)]
      exact congrArg (d • ·) (((L.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
        ((hσs i).differentiable (by simp) t).hasDerivAt).deriv
  let L' : SpatialFramedLink := { toLink := hsys.coreLink, framing := _, isFraming := hf }
  refine ⟨_, hf, ?_⟩
  show L.IsIsotopicUnoriented L' ∧ _
  obtain ⟨rev, ⟨ψ, g', hψ, hK⟩, -⟩ := SpatialFramedLink.exists_isIsotopicVia_of_range_eq
    (F := L) (G := L') (Equiv.refl (Fin L.numComponents)) (fun i => (hc i).symm.subset)
    fun i s t e => by
      obtain ⟨j, hj⟩ := (L.eq_imp i i s (σ i t) (e.trans (hσ i t))).2
      refine ⟨1, one_pos, ?_⟩
      exact ((congrArg (L.framing i) hj).trans (hper i j s)).trans (one_smul ℝ _).symm
  exact ⟨⟨rev, Equiv.refl _, ψ, g', hψ, hK⟩, fun i =>
    (SpatialFramedLink.framingNumber_eq_of_isotopy (F := L.reverseComponents rev) (G := L')
      (Equiv.refl _)
      ψ g' hψ hK i).trans (L.framingNumber_reverseComponents rev i)⟩

namespace TorusNecklace

open SeifertHandle (liftTube)

variable {m : ℕ} {r c : ℝ}

/-- The untwisted tubes of the necklace and the circle, in space. -/
def necklaceSpace (m : ℕ) (r c : ℝ) :
    Option (Fin (2 * m)) → Circle × ℂ → EuclideanSpace ℝ (Fin 3)
  | none => fun q => UnknotTube.tube (q.1, centreDisc c q.2)
  | some k => ringSpace m (k : ℕ) r

/-- On the closed unit tube the tube of the circle is the standard one. -/
theorem toSphereThree_necklaceSpace_none (hc : 0 < c) (hc' : 2 * c ≤ 1) {q : Circle × ℂ}
    (hq : ‖q.2‖ ≤ 1) : toSphereThree (necklaceSpace m r c none q) = axisSource c q := by
  obtain ⟨h1, h2⟩ := toSphereThree_centreTube hc hc' q
  rw [discSqueeze_eq_self two_pos (by simpa using hq)] at h1 h2
  set a : ℂ := (√(1 - c ^ 2 * ‖q.2‖ ^ 2) : ℝ) * (q.1 : ℂ) with ha
  have hn : ‖a‖ = √(1 - c ^ 2 * ‖q.2‖ ^ 2) := by
    simp [ha, Circle.norm_coe]
  have ha1 : ‖a‖ ≤ 1 := by
    rw [hn, Real.sqrt_le_one]
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg ‖q.2‖)]
  have hfib : fibreHeight a = ‖(c : ℂ) * q.2 / I‖ := by
    have hle : c ^ 2 * ‖q.2‖ ^ 2 ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) (by nlinarith [norm_nonneg q.2])
    rw [fibreHeight, hn, Real.sq_sqrt (by linarith), sub_sub_cancel, ← mul_pow,
      Real.sqrt_sq (by positivity), norm_div, norm_mul, Complex.norm_I, div_one, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
  refine SphereThree.ext_coord ?_ ?_
  · exact h1.trans (firstCoord_exteriorPoint ha1).symm
  · refine h2.trans (Eq.symm ?_)
    rw [axisSource, secondCoord_exteriorPoint ha1, hfib, Circle.coe_exp, mul_left_comm,
      Complex.norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ I_ne_zero]

variable [NeZero m]

/-- The tubes of the circle and of different rings are disjoint and each is embedded. -/
theorem necklaceSpace_eq_imp (hr : 0 < r) (hr' : r ≤ 1 / 100) (hc : 0 < c) (hc' : c ≤ 1 / 8)
    {x y : Option (Fin (2 * m))} {p q : Circle × ℂ}
    (e : necklaceSpace m r c x p = necklaceSpace m r c y q) : x = y ∧ p = q := by
  have key : ∀ (k : Fin (2 * m)) (p q : Circle × ℂ),
      necklaceSpace m r c none p ≠ necklaceSpace m r c (some k) q := fun k p q e => by
    have h : ‖SphereThree.secondCoord (toSphereThree (necklaceSpace m r c none p))‖ =
        fibreHeight (shrinkPlane (liftTube m (k : ℕ) (q.1, (r : ℂ) * discSqueeze 2 q.2)).1) := by
      rw [e, necklaceSpace, toSphereThree_ringSpace _ hr (by linarith), secondCoord_spherePoint,
        norm_mul, norm_mul, Complex.norm_I, Circle.norm_coe, one_mul, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (fibreHeight_nonneg _)]
    rw [show necklaceSpace m r c none p = UnknotTube.tube (p.1, centreDisc c p.2) from rfl,
      (toSphereThree_centreTube hc (by linarith) p).2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le] at h
    set w : ℂ := (r : ℂ) * discSqueeze 2 q.2
    have hw : ‖w‖ ≤ 1 / 40 := (norm_radius_discSqueeze_lt hr q.2).le.trans (by linarith)
    have hu : ‖(liftTube m (k : ℕ) (q.1, w)).1‖ ≤ 21 / 20 := by
      have := SeifertHandle.norm_tube_fst_le (SeifertHandle.ringIndex ((k : ℕ) : ℤ)) (q.1, w)
      simp only at this
      show ‖(SeifertHandle.tube _ (q.1, w)).1‖ ≤ _
      linarith
    have hs : ‖shrinkPlane (liftTube m (k : ℕ) (q.1, w)).1‖ ≤ 1 / 2 := by
      rw [shrinkPlane_of_le (hu.trans (by norm_num)), norm_div, Complex.norm_ofNat]
      linarith
    have hlow : (1 / 2 : ℝ) ≤
        fibreHeight (shrinkPlane (liftTube m (k : ℕ) (q.1, w)).1) := by
      rw [fibreHeight]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [norm_nonneg (shrinkPlane (liftTube m (k : ℕ) (q.1, w)).1)]
    nlinarith [norm_discSqueeze_lt two_pos p.2 (ε := 2), norm_nonneg (discSqueeze 2 p.2)]
  cases x <;> cases y
  · have h' := UnknotTube.isOpenEmbedding_tube.injective e
    exact ⟨rfl, Prod.ext (congrArg Prod.fst h' :)
      (injective_centreDisc hc (by linarith) (congrArg Prod.snd h' :))⟩
  · exact absurd e (key _ p q)
  · exact absurd e.symm (key _ q p)
  · next k l =>
    obtain ⟨hpq, hkl⟩ := ringSpace_eq_imp hr (by linarith) e
    refine ⟨congrArg some (Fin.ext ?_), hpq⟩
    push_cast at hkl
    rw [ZMod.natCast_eq_natCast_iff'] at hkl
    rwa [Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt l.2] at hkl

/-- The tubes are local diffeomorphisms. -/
theorem isLocalDiffeomorph_necklaceSpace (hr : 0 < r) (hr' : r ≤ 1 / 100) (hc : 0 < c)
    (hc' : 2 * c ≤ 1) :
    ∀ x, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (necklaceSpace m r c x)
  | none => fun p => (SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (isLocalDiffeomorph_centreDisc hc hc' p.2)).comp _ _ (UnknotTube.isLocalDiffeomorph_tube _)
  | some _ => isLocalDiffeomorph_ringSpace _ hr hr'

/-- The cores of the tubes are the pieces of the necklace. -/
theorem range_necklaceSpace_zero (hr : 0 < r) (hr' : r ≤ 1 / 100) (hc : 0 < c) (hc' : 2 * c ≤ 1)
    (x : Option (Fin (2 * m))) :
    range (fun t : ℝ => necklaceSpace m r c x (tubeCover (t, 0))) = necklacePiece m x := by
  have key : ∀ (F : Circle → SphereThree),
      (∀ z : Circle, toSphereThree (necklaceSpace m r c x (z, 0)) = F z) →
      range (fun t : ℝ => necklaceSpace m r c x (tubeCover (t, 0))) =
        toSphereThree ⁻¹' range F := by
    intro F hF
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(tubeCover (t, 0)).1, (hF _).symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨(z : ℂ).arg / (2 * Real.pi), toSphereThree_injective ?_⟩
      rw [← hz, ← hF z]
      exact congrArg (toSphereThree ∘ necklaceSpace m r c x) (tubeCover_arg z 0)
  cases x with
  | none =>
    rw [necklacePiece, ← range_axisSource_zero c]
    exact key _ fun z => toSphereThree_necklaceSpace_none hc hc' (by simp)
  | some k =>
    exact key _ fun z => by
      rw [necklaceSpace, toSphereThree_ringSpace _ hr (by linarith)]
      simp [discSqueeze_zero]

/-- A framed link on the necklace and the circle with the framings of the standard tubes is
isotopic to one with these tubes. -/
theorem exists_isNecklaceTubes (m : ℕ) [NeZero m] :
    ∀ (n : ℤ → ℤ) (ε : ℝ), 0 < ε → ∃ r c : ℝ, 0 < r ∧ r < ε ∧ 0 < c ∧ c < ε ∧
      ∀ (L : SpatialFramedLink) (π : Option (Fin (2 * m)) ≃ Fin L.numComponents),
        (∀ x, range (L.curve (π x)) = necklacePiece m x) → L.framingNumber (π none) = 0 →
        (∀ k : Fin (2 * m), L.framingNumber (π (some k)) = -n (k : ℕ)) →
        ∃ (L' : SpatialFramedLink)
          (τ : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
          (π' : Option (Fin (2 * m)) ≃ Fin L'.numComponents),
          L.IsIsotopicUnoriented L' ∧ IsNecklaceTubes m r c n L' τ π' := by
  intro n ε hε
  set r := min ε (1 / 100) / 2 with hrdef
  set c := min ε (1 / 8) / 2 with hcdef
  have hr : 0 < r := by positivity
  have hc : 0 < c := by positivity
  have hr' : r ≤ 1 / 100 := by linarith [min_le_right ε (1 / 100), hr]
  have hc' : c ≤ 1 / 8 := by linarith [min_le_right ε (1 / 8), hc]
  refine ⟨r, c, hr, by linarith [min_le_left ε (1 / 100)], hc, by linarith [min_le_left ε (1 / 8)],
    fun L π hL h0 hn => ?_⟩
  have hc2 : 2 * c ≤ 1 := by linarith
  -- the tubes with positively oriented discs and the twisted tubes
  let B : Fin L.numComponents → Circle × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i => necklaceSpace m r c (π.symm i)
  let flip : Fin L.numComponents →
      (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    fun i => (π.symm i).elim (Diffeomorph.refl _ _ _) fun _ => discConj
  let tw : Fin L.numComponents → ℤ := fun i => (π.symm i).elim 0 fun k => n (k : ℕ)
  have hsys : ∀ G : Fin L.numComponents →
      (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ),
      IsTubeSystem fun i => (B i ∘ G i) ∘ tubeCover := fun G =>
    isTubeSystem_comp_tubeCover
      (fun i p => ((G i).isLocalDiffeomorph p).comp _ _
        (isLocalDiffeomorph_necklaceSpace hr hr' hc hc2 _ _))
      (fun i p q e => (G i).injective (necklaceSpace_eq_imp hr hr' hc hc' e).2) fun i j p q e =>
        π.symm.injective (necklaceSpace_eq_imp hr hr' hc hc' e).1
  have hflip : ∀ (i : Fin L.numComponents) (z : Circle), flip i (z, 0) = (z, 0) := fun i z => by
    simp only [flip]
    cases π.symm i
    · rfl
    · exact Prod.ext rfl (map_zero Complex.conjCLE)
  have hzero : ∀ t : ℝ, tubeCover (t, 0) = ((tubeCover (t, 0)).1, (0 : ℂ)) := fun t => rfl
  have hcore : ∀ i : Fin L.numComponents, range ((hsys flip).coreLink.curve i) =
      range (L.curve i) := fun i => by
    have h := (range_necklaceSpace_zero hr hr' hc hc2 (π.symm i)).trans (hL (π.symm i)).symm
    rw [π.apply_symm_apply] at h
    exact (congrArg range (funext fun t => congrArg (B i) ((congrArg (flip i) (hzero t)).trans
      ((hflip i _).trans (hzero t).symm)))).trans h
  obtain ⟨f, hf, hiso, hfr⟩ := exists_isIsotopicUnoriented_coreLink L (hsys flip) hcore
  set L' : SpatialFramedLink := { toLink := (hsys flip).coreLink, framing := f, isFraming := hf }
  let T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i => (B i ∘ discTwist (tw i)) ∘ tubeCover
  have hT₀ : L'.toLink.IsOpenTubeFamily fun i => (B i ∘ flip i) ∘ tubeCover :=
    (hsys flip).isOpenTubeFamily
  have hT : L'.toLink.IsOpenTubeFamily T :=
    { smooth := (hsys _).contDiff
      periodic := (hsys _).periodic
      deriv_bijective := (hsys _).bijective_fderiv
      eq_imp := (hsys _).eq_imp
      core := fun (i : Fin L.numComponents) t => congrArg (B i)
        ((show discTwist (tw i) (tubeCover (t, 0)) = tubeCover (t, 0) by
          simp [discTwist_apply, tubeCover]).trans ((hzero t).trans ((hflip i _).symm.trans
            (congrArg (flip i) (hzero t).symm)))) }
  have hsphere : ∀ (C : Fin L.numComponents → Circle × ℂ → EuclideanSpace ℝ (Fin 3)) i q,
      sphereTube (L := L'.toLink) (fun i => C i ∘ tubeCover) i q = toSphereThree (C i q) :=
    fun C i q => congrArg toSphereThree (congrArg (C i) (tubeCover_arg q.1 q.2))
  have hB : ∀ x, B (π x) = necklaceSpace m r c x := fun x =>
    congrArg (necklaceSpace m r c) (π.symm_apply_apply x)
  refine ⟨L', T, π, hiso, ⟨hT, fun i => ?_⟩, fun p hp => ?_, fun k p hp => ?_⟩
  · rw [hfr]
    obtain ⟨x, rfl⟩ := π.surjective i
    have hd : AreDisjointLoops (L'.curve (π x))
        fun t => ((B (π x) ∘ flip (π x)) ∘ tubeCover) (t, 1) := by
      simpa [unitPoint] using (hT₀.areDisjointLoops_turned (π x) (π x) 0).symm
    cases x with
    | none =>
      have e : (fun t => T (π none) (t, 1)) =
          fun t => ((B (π none) ∘ flip (π none)) ∘ tubeCover) (t, 1) := by
        funext t
        simp [T, tw, flip, discTwist_apply, tubeCover]
      rw [h0]
      simp only [e]
      refine ⟨hd, ?_⟩
      have e' : ∀ w : ℂ, (fun t => ((B (π none) ∘ flip (π none)) ∘ tubeCover) (t, w)) =
          fun t => UnknotTube.tube (tubeCover (t, centreDisc c w)) := fun w => by
        funext t
        simp [B, flip, necklaceSpace, tubeCover]
      have hcur : L'.curve (π none) = fun t => UnknotTube.tube (tubeCover (t, centreDisc c 0)) :=
        e' 0
      simp only [hcur, e'] at hd ⊢
      exact linkingNumber_centreTube hc hc2 hd
    | some k =>
      rw [hn]
      have hflipk : ∀ q : Circle × ℂ, flip (π (some k)) q = (q.1, conj q.2) := fun q => by
        simp [flip]; rfl
      have e : (fun t => T (π (some k)) (t, 1)) = fun t =>
          ((B (π (some k)) ∘ flip (π (some k))) ∘ tubeCover)
            (t, unitPoint (((-n (k : ℕ) : ℤ) : ℝ) * t)) := funext fun t => congrArg (B _) (by
        rw [hflipk, show tw (π (some k)) = n (k : ℕ) by simp [tw], discTwist_apply, tubeCover,
          tubeCover, mul_one]
        refine Prod.ext rfl ?_
        rw [unitPoint, ← Circle.exp_zsmul, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg,
          zsmul_eq_mul]
        congr 2
        push_cast
        ring_nf)
      have hl0 : Canon.linkingNumber hd = 0 := by
        have e' : ∀ w : ℂ, conj w = w →
            (fun t => ((B (π (some k)) ∘ flip (π (some k))) ∘ tubeCover) (t, w)) =
              fun t => ringSpace m (k : ℕ) r (tubeCover (t, w)) := fun w hw => by
          funext t
          simp only [comp_apply, hflipk, hB, necklaceSpace]
          exact congrArg (ringSpace m _ r) (Prod.ext rfl hw)
        have hcur : L'.curve (π (some k)) = fun t => ringSpace m (k : ℕ) r (tubeCover (t, 0)) :=
          e' 0 (map_zero _)
        simp only [hcur, e' 1 (map_one _)] at hd ⊢
        exact linkingNumber_ringSpace _ hr (by linarith) hd
      have ho : IsOrientedTube (ManifoldOrientation.sphere 3)
          (coreCircle (sphereTube (L := L'.toLink)
            (fun i => (B i ∘ flip i) ∘ tubeCover) (π (some k))))
          (sphereTube (L := L'.toLink) (fun i => (B i ∘ flip i) ∘ tubeCover) (π (some k))) := by
        rw [show sphereTube (L := L'.toLink) (fun i => (B i ∘ flip i) ∘ tubeCover) (π (some k)) =
            toSphereThree ∘ ringSpace m (k : ℕ) r ∘ discConj from funext fun q =>
          (hsphere (fun i => B i ∘ flip i) (π (some k)) q).trans (congrArg toSphereThree (by
            rw [comp_apply, hflipk, hB]
            rfl))]
        exact isOrientedTube_ringSpace _ hr hr'
      have hloop := hT₀.areDisjointLoops_turned (π (some k)) (π (some k)) (-n (k : ℕ))
      simp only [e]
      refine ⟨hloop.symm, ?_⟩
      rw [linkingNumber_comm hloop, hT₀.linkingNumber_turned _ ho _ _ hloop hd.symm,
        linkingNumber_comm hd, hl0]
      split_ifs with h
      · ring
      · exact absurd rfl h
  · refine (hsphere (fun i => B i ∘ discTwist (tw i)) (π none) p).trans ?_
    simp only [comp_apply, hB, show tw (π none) = 0 by simp [tw], discTwist_apply, zpow_zero,
      Circle.coe_one, one_mul]
    exact toSphereThree_necklaceSpace_none hc hc2 hp
  · refine (hsphere (fun i => B i ∘ discTwist (tw i)) (π (some k)) p).trans ?_
    simp only [comp_apply, hB, show tw (π (some k)) = n (k : ℕ) by simp [tw], discTwist_apply,
      necklaceSpace]
    rw [toSphereThree_ringSpace _ hr (by linarith), discSqueeze_eq_self two_pos
      (by simpa [Circle.norm_coe] using hp), mul_assoc]

end TorusNecklace

end Canon

end
