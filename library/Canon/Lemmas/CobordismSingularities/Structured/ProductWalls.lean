import Canon.Lemmas.CobordismSingularities.Structured.ProductStrata

/-!
# The walls of products with moved fibres

In coordinates that place a product, a stratum and an identification of a wall of a product are a
bordism plus a stratum and an identification of the moved fibres, in exactly one way.  Hence the
identifications inside the moved fibres give identifications of the walls of the product, which
are collared and nested as those are.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.IsSmoothing.isWallMap_productWall`: the
  identifications of the walls inside the fibres.
* `CobordismSingularities.StructuredSingularityDatum.IsSmoothing.exists_isCollared_productWall`:
  their collars.
* `CobordismSingularities.StructuredSingularityDatum.IsSmoothing.exists_isNested_productWall`:
  their corners.
-/

open CategoryTheory Bundle HigherBord Function Set
open scoped ContDiff

namespace CobordismSingularities

variable {n k K l : ℕ} {slot lift : ℕ → ℕ}

/-- Extending by zero is continuous. -/
theorem continuous_extend_zero (g : ℕ → ℕ) : Continuous fun v : ℕ → ℝ => extend g v 0 :=
  continuous_pi fun x => by
    by_cases h : ∃ q, g q = x
    · have e : (fun v : ℕ → ℝ => extend g v 0 x) = fun v => v (Classical.choose h) :=
        funext fun v => dif_pos h
      exact e ▸ continuous_apply (A := fun _ : ℕ => ℝ) _
    · have e : (fun v : ℕ → ℝ => extend g v 0 x) = fun _ => 0 :=
        funext fun v => dif_neg h
      exact e ▸ continuous_const

/-- A linear map after a continuous family of smooth maps, plus a continuous family of constants,
is a continuous family of smooth maps. -/
theorem IsSmoothFamily.const_add_comp {A : Type} [TopologicalSpace A] {r r' R : ℕ} {U : Set A}
    {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} (h : IsSmoothFamily U Ψ) {c : A → Fin R → ℝ}
    (hc : ContinuousOn c U) (P : (Fin r' → ℝ) →L[ℝ] (Fin R → ℝ)) :
    IsSmoothFamily U fun a e => c a + P (Ψ a e) := by
  refine ⟨fun a ha => contDiff_const.add (P.contDiff.comp (h.1 a ha)), fun q => ?_⟩
  have hcd : ∀ a ∈ U, ∀ e, iteratedFDeriv ℝ q (fun e => c a + P (Ψ a e)) e =
      iteratedFDeriv ℝ q (fun _ : Fin r → ℝ => c a) e +
        P.compContinuousMultilinearMap (iteratedFDeriv ℝ q (Ψ a) e) := fun a ha e => by
    have h1 : ContDiff ℝ q (Ψ a) := (h.1 a ha).of_le (WithTop.coe_le_coe.2 le_top)
    rw [← P.iteratedFDeriv_comp_left h1.contDiffAt le_rfl]
    exact iteratedFDeriv_add_apply contDiff_const.contDiffAt (P.contDiff.comp h1).contDiffAt
  refine ContinuousOn.congr ?_ fun p hp => hcd p.1 hp.1 p.2
  refine ContinuousOn.add ?_ ?_
  · cases q with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ (Fin r → ℝ)
        (Fin R → ℝ)).symm.continuous.comp_continuousOn (hc.comp continuousOn_fst fun p hp => hp.1)
    | succ q =>
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply]
      exact continuousOn_const
  · exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin q => Fin r → ℝ) (Fin r' → ℝ) (Fin R → ℝ) P).continuous.comp_continuousOn (h.2 q)

namespace StructuredSingularityDatum

variable {X : StructuredSingularityDatum n (k + 1)} {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l} {L : Type}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
    (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l)}
  {t : Fin n → ℝ}

/-- The identifications inside moved fibres vanish at the body slots. -/
theorem IsSmoothing.smoothedWalls_apply_bodySlot (hS : X.IsSmoothing β S) {i : Fin k}
    {j : Fin ((i : ℕ) + 1)} {w : WallGraph n l} (hw : w ∈ X.smoothedWalls β S i j) (c : ℕ) :
    (w.1.1.1.1 (bodySlot k c) = 0 ∧ w.1.1.2.1 (bodySlot k c) = 0) ∧
      w.2.1 (bodySlot k c) = 0 ∧ w.2.2 (bodySlot k c) = 0 := by
  obtain ⟨-, -, eS, e, hS', -, he⟩ := hw
  exact ⟨(hS.1 _).apply_bodySlot hS' c, (hS.1 _).apply_bodySlot he c⟩

/-- A vector of a product determines its summands. -/
theorem eq_of_productVector_eq (hP : IsProductPlacing k K slot lift) (h : k + 1 ≤ n)
    {q q' : FamilyVector (n - (k + 1) + 1) l} {p p' : PointVector}
    (hp : ∀ c, p.1 (bodySlot k c) = 0 ∧ p.2 (bodySlot k c) = 0)
    (hp' : ∀ c, p'.1 (bodySlot k c) = 0 ∧ p'.2 (bodySlot k c) = 0)
    (e : productVector (fun v => extend slot v 0) q (extend lift p.1 0, extend lift p.2 0) =
      productVector (fun v => extend slot v 0) q' (extend lift p'.1 0, extend lift p'.2 0)) :
    q = q' ∧ p = p' := by
  have hk : k + (n - (k + 1) + 1) = n := by omega
  obtain ⟨h1, h2⟩ := hP.eq_of_sum_eq (fun c => (hp c).1) (fun c => (hp' c).1)
    (congrArg (fun z => z.1.1) e :)
  obtain ⟨h3, h4⟩ := hP.eq_of_sum_eq (fun c => (hp c).2) (fun c => (hp' c).2)
    (congrArg (fun z => z.2.1) e :)
  exact ⟨Prod.ext (Prod.ext h1 (Prod.ext
      (lastTimes_injective hk _ (congrArg (fun z => z.1.2.1) e :))
      (congrArg (fun z => z.1.2.2) e :)))
    (Prod.ext h3 (lastTimes_injective hk _ (congrArg (fun z => z.2.2) e :))), Prod.ext h2 h4⟩

/-- A stratum of a product is a framed family plus the moved fibres, the vector of these having
the components of the framing in the last directions. -/
theorem mem_productStratum_iff (ht : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2)
    (htbox : ∀ s : ExtSimplex l,
      ((t, s) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily (linkIntervalsOver n k l))
    {j : Fin (k + 1)} {z : X.below.toStructuredShape.Graph j l} :
    z ∈ X.productStratum β S (fun v => extend slot v 0) (fun v => extend lift v 0) G j ↔
      ∃ zN ∈ G, ∃ p : PointVector,
        z.1 = productVector (fun v => extend slot v 0) zN.1
          (extend lift p.1 0, extend lift p.2 0) ∧
        ((((p.1, t, zN.1.1.2.2),
          (p.2, linkDirection n k (splitLast zN.2.snd).1 (splitLast zN.2.snd).2)), z.2) :
          X.below.toStructuredShape.Graph j l) ∈ X.smoothedCylinder β S j := by
  constructor
  · rintro ⟨zN, hzN, e, p, hp, h1, hv⟩
    exact ⟨zN, hzN, p, h1, htbox _, ht, e, hp, _, _, rfl, hv⟩
  · rintro ⟨zN, hzN, p, h1, -, -, e, hp, b, v, hbv, hv⟩
    obtain ⟨rfl, rfl⟩ := linkDirection_inj X.length_le hbv
    exact ⟨zN, hzN, e, p, hp, h1, hv⟩

/-- An identification of a wall of a product is a family plus one inside the moved fibres, whose
vectors may have any components in the last directions. -/
theorem mem_productWall_iff (ht : ∀ d : Fin n, (d : ℕ) < k → t d = 1 / 2)
    (htbox : ∀ s : ExtSimplex l,
      ((t, s) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily (linkIntervalsOver n k l))
    {H : Set (FamilyVector (n - (k + 1) + 1) l)} {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {w : WallGraph n l} :
    w ∈ X.productWall β S (fun v => extend slot v 0) (fun v => extend lift v 0) H i j ↔
      ∃ q ∈ H, ∃ pS p : PointVector,
        w.1.1 = productVector (fun v => extend slot v 0) q
          (extend lift pS.1 0, extend lift pS.2 0) ∧
        w.2 = (extend slot q.1.1 0 + extend lift p.1 0, extend slot q.2.1 0 + extend lift p.2 0) ∧
        (((((pS.1, t, q.1.2.2), (pS.2, lastTimes n k 0 q.2.2)), w.1.2), p) : WallGraph n l) ∈
          X.smoothedWalls β S i j := by
  constructor
  · rintro ⟨q, hq, eS, pS, e, p, h1, h2, h3, h4, h5⟩
    exact ⟨q, hq, pS, p, h4, h5, htbox _, fun d hd => ⟨ht d hd, lastTimes_of_lt _ _ hd⟩, eS, e,
      h1, h2, h3⟩
  · rintro ⟨q, hq, pS, p, h4, h5, -, -, eS, e, h1, h2, h3⟩
    exact ⟨q, hq, eS, pS, e, p, h1, h2, h3, h4, h5⟩

variable {i : Fin k} {j : Fin ((i : ℕ) + 1)}

/-- **The walls inside the fibres of a product.**  The identifications inside the moved fibres,
added to a family with finitely many coordinates, identify the walls of the product. -/
theorem IsSmoothing.isWallMap_productWall (hS : X.IsSmoothing β S)
    (hP : IsProductPlacing k K slot lift) (hfin : ∃ r, ∀ z ∈ G, ∀ q, r ≤ q → z.1.1.1 q = 0) :
    IsWallMap K i
      (X.below.toStructuredShape.wallDomain i j
        (X.productStratum β S (fun v => extend slot v 0) (fun v => extend lift v 0) G i.succ))
      (X.productWall β S (fun v => extend slot v 0) (fun v => extend lift v 0)
        ((fun z => z.1) '' G) i j) := by
  classical
  have hi : (i : ℕ) + 1 ≤ k := i.isLt
  have hk1 := X.length_le
  obtain ⟨t, ht, htbox⟩ := exists_time_linkIntervalsOver n k l
  obtain ⟨ι, hW, hιc, hιinj, hιproj, hιpt, hιlin, hιsm⟩ := hS.isTuple_cylinder.2.2.1 i j 0
  set D₀ := X.below.toStructuredShape.wallDomain i j (X.smoothedCylinder β S i.succ)
  change X.smoothedWalls β S i j = (fun p => (p, ι p)) '' D₀ at hW
  have hgraph : ∀ {p y}, (p, y) ∈ X.smoothedWalls β S i j → p ∈ D₀ ∧ ι p = y := fun {p y} h => by
    rw [hW] at h
    obtain ⟨p', hp', e⟩ := h
    obtain rfl : p' = p := congrArg Prod.fst e
    exact ⟨hp', congrArg Prod.snd e⟩
  have hmem : ∀ {p}, p ∈ D₀ → (p, ι p) ∈ X.smoothedWalls β S i j := fun {p} h =>
    hW ▸ ⟨p, h, rfl⟩
  -- the part of the fibres in a sum
  let strip : (ℕ → ℝ) → ℕ → ℝ := fun x b =>
    if ∀ c, bodySlot k c ≠ b then x (lift b) else 0
  have hstrip : ∀ (q p : ℕ → ℝ), (∀ c, p (bodySlot k c) = 0) →
      strip (extend slot q 0 + extend lift p 0) = p := fun q p hp => funext fun b => by
    by_cases hb : ∀ c, bodySlot k c ≠ b
    · simp only [strip, if_pos hb]
      exact hP.apply_lift q p hb
    · simp only [strip, if_neg hb]
      obtain ⟨c, rfl⟩ : ∃ c, bodySlot k c = b := by simpa using hb
      exact (hp c).symm
  have hstripc : Continuous strip := continuous_pi fun b => by
    by_cases hb : ∀ c, bodySlot k c ≠ b
    · simpa only [strip, if_pos hb] using continuous_apply (lift b)
    · simpa only [strip, if_neg hb] using continuous_const
  let stripL : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := strip
      map_add' := fun x y => funext fun b => by
        simp only [strip, Pi.add_apply]; split <;> simp
      map_smul' := fun a x => funext fun b => by
        simp only [strip, Pi.smul_apply, RingHom.id_apply]; split <;> simp }
  let pr : FamilyVector n l × PointVector → FamilyVector n l × PointVector :=
    fun p => (((strip p.1.1.1, t, p.1.1.2.2), (strip p.1.2.1, p.1.2.2)), p.2)
  let at' : (ℕ → ℝ) → (ℕ → ℝ) := fun x => extend slot (fun q => x (slot q)) 0
  let T : FamilyVector n l × PointVector → PointVector := fun p =>
    (at' p.1.1.1 + extend lift (ι (pr p)).1 0, at' p.1.2.1 + extend lift (ι (pr p)).2 0)
  set D := X.below.toStructuredShape.wallDomain i j
    (X.productStratum β S (fun v => extend slot v 0) (fun v => extend lift v 0) G i.succ) with hD
  -- points of the domain
  have htime : ∀ {zc : X.below.toStructuredShape.Graph i.succ l},
      zc ∈ X.smoothedCylinder β S i.succ → ∀ u : Fin n → ℝ,
        (∀ d : Fin n, (d : ℕ) < k → u d = 0) → ∀ zE ∈ X.below.link i j,
          zE.1.2.2.proj = zc.2.proj → (((zc.1.1, zc.1.2.1, u), zE.1.1)) ∈ D₀ := by
    intro zc hzc u hu zE hzE hpr
    obtain ⟨y, hy, hmem⟩ := hS.exists_mem_time_vector hzc hu
    exact ⟨_, hmem, zE, hzE, hpr.trans hy.symm, rfl⟩
  have hdec : ∀ p ∈ D, ∃ zN ∈ G, ∃ pS : PointVector,
      (∀ c, pS.1 (bodySlot k c) = 0 ∧ pS.2 (bodySlot k c) = 0) ∧
      p.1 = productVector (fun v => extend slot v 0) zN.1
        (extend lift pS.1 0, extend lift pS.2 0) ∧
      pr p = (((pS.1, t, zN.1.1.2.2), (pS.2, lastTimes n k 0 zN.1.2.2)), p.2) ∧ pr p ∈ D₀ := by
    rintro p ⟨zS, hzS, zE, hzE, hlab, rfl⟩
    obtain ⟨zN, hzN, pS, h1, hc⟩ := (mem_productStratum_iff ht htbox).1 hzS
    have h0 := hS.cylinder_apply_bodySlot hc
    have hpr : pr (zS.1, zE.1.1) =
        (((pS.1, t, zN.1.1.2.2), (pS.2, lastTimes n k 0 zN.1.2.2)), zE.1.1) := by
      simp only [pr, h1, productVector]
      rw [hstrip _ _ fun c => (h0 c).1, hstrip _ _ fun c => (h0 c).2]
    refine ⟨zN, hzN, pS, h0, h1, hpr, ?_⟩
    rw [hpr]
    exact htime hc _ (fun d hd => lastTimes_of_lt _ _ hd) zE hzE hlab
  have hzero : ∀ p ∈ D, ∀ c, (ι (pr p)).1 (bodySlot k c) = 0 ∧ (ι (pr p)).2 (bodySlot k c) = 0 :=
    fun p hp c => by
      obtain ⟨_, _, _, _, _, _, h⟩ := hdec p hp
      exact (hS.smoothedWalls_apply_bodySlot (hmem h) c).2
  have hT : ∀ p ∈ D, ∀ zN : GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))) (n - (k + 1) + 1) l,
      ∀ pS : PointVector, (∀ c, pS.1 (bodySlot k c) = 0 ∧ pS.2 (bodySlot k c) = 0) →
      p.1 = productVector (fun v => extend slot v 0) zN.1
        (extend lift pS.1 0, extend lift pS.2 0) →
      T p = (extend slot zN.1.1.1 0 + extend lift (ι (pr p)).1 0,
        extend slot zN.1.2.1 0 + extend lift (ι (pr p)).2 0) := by
    intro p _ zN pS h0 h1
    have e1 : (fun q => p.1.1.1 (slot q)) = zN.1.1.1 := funext fun q => by
      rw [h1]; exact hP.apply_slot _ (fun c => (h0 c).1) q
    have e2 : (fun q => p.1.2.1 (slot q)) = zN.1.2.1 := funext fun q => by
      rw [h1]; exact hP.apply_slot _ (fun c => (h0 c).2) q
    simp only [T, at', e1, e2]
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, fun s e => ?_, fun p₀ hp₀ => ?_⟩
  · ext w
    constructor
    · intro hw
      obtain ⟨_, ⟨zN, hzN, rfl⟩, pS, p, h1, h2, hw'⟩ := (mem_productWall_iff ht htbox).1 hw
      obtain ⟨⟨zc, hzc, zE, hzE, hpr, heq⟩, hι⟩ := hgraph hw'
      have hv1 : zc.1 = ((pS.1, t, zN.1.1.2.2), (pS.2, lastTimes n k 0 zN.1.2.2)) :=
        (congrArg Prod.fst heq).symm
      obtain ⟨y, hy, hc⟩ := hS.exists_mem_time_vector hzc
        (u := linkDirection n k (splitLast zN.2.snd).1 (splitLast zN.2.snd).2)
        fun d hd => by rw [linkDirection, dif_neg (by omega), if_neg (by omega)]
      rw [hv1] at hc
      have hD' : w.1 ∈ D := by
        refine ⟨(w.1.1, y), (mem_productStratum_iff ht htbox).2 ⟨zN, hzN, pS, h1, hc⟩, zE, hzE,
          hpr.trans hy.symm, Prod.ext rfl (congrArg Prod.snd heq :)⟩
      have h0 : ∀ c, pS.1 (bodySlot k c) = 0 ∧ pS.2 (bodySlot k c) = 0 := fun c =>
        (hS.smoothedWalls_apply_bodySlot hw' c).1
      obtain ⟨zN', -, pS', h0', h1', hpr, -⟩ := hdec _ hD'
      obtain ⟨e1, rfl⟩ := eq_of_productVector_eq hP hk1 h0' h0 (h1'.symm.trans h1)
      refine ⟨w.1, hD', Prod.ext rfl ?_⟩
      show T w.1 = w.2
      rw [hT _ hD' zN pS' h0 h1, h2, hpr, e1, hι]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨zN, hzN, pS, h0, h1, hpr, hp₀⟩ := hdec p hp
      refine (mem_productWall_iff ht htbox).2
        ⟨zN.1, ⟨zN, hzN, rfl⟩, pS, ι (pr p), h1, hT p hp zN pS h0 h1, ?_⟩
      have h := hmem hp₀
      rw [hpr] at h ⊢
      exact h
  · have hprc : Continuous pr := by
      refine Continuous.prodMk (Continuous.prodMk ?_ ?_) continuous_snd
      · exact (hstripc.comp continuous_fst.fst.fst).prodMk
          (continuous_const.prodMk continuous_fst.fst.snd.snd)
      · exact (hstripc.comp continuous_fst.snd.fst).prodMk continuous_fst.snd.snd
    have hat : Continuous at' :=
      (continuous_extend_zero slot).comp (continuous_pi fun q => continuous_apply (slot q) :
        Continuous fun (x : ℕ → ℝ) q => x (slot q))
    have hι' := hιc.comp hprc.continuousOn fun p hp => (hdec p hp).choose_spec.2.choose_spec.2.2.2
    exact ((hat.comp continuous_fst.fst.fst).continuousOn.add
      ((continuous_extend_zero lift).comp_continuousOn
        (continuous_fst.comp_continuousOn hι'))).prodMk
      ((hat.comp continuous_fst.snd.fst).continuousOn.add
      ((continuous_extend_zero lift).comp_continuousOn (continuous_snd.comp_continuousOn hι')))
  · intro p hp p' hp' he
    obtain ⟨zN, -, pS, h0, h1, hpr, hp₀⟩ := hdec p hp
    obtain ⟨zN', -, pS', h0', h1', hpr', hp₀'⟩ := hdec p' hp'
    have he1 : T p = T p' := congrArg Prod.fst he
    rw [hT p hp zN pS h0 h1, hT p' hp' zN' pS' h0' h1'] at he1
    obtain ⟨a1, b1⟩ := hP.eq_of_sum_eq (fun c => (hzero p hp c).1) (fun c => (hzero p' hp' c).1)
      (congrArg Prod.fst he1)
    obtain ⟨a2, b2⟩ := hP.eq_of_sum_eq (fun c => (hzero p hp c).2) (fun c => (hzero p' hp' c).2)
      (congrArg Prod.snd he1)
    have hs : p.1.1.2.2 = p'.1.1.2.2 := congrArg (fun x => x.2.1.2) he
    have hu : p.1.2.2 = p'.1.2.2 := congrArg (fun x => x.2.2) he
    have e := hιinj hp₀ hp₀' (show (ι (pr p), (pr p).1.1.2, (pr p).1.2.2) =
        (ι (pr p'), (pr p').1.1.2, (pr p').1.2.2) from
      Prod.ext (Prod.ext b1 b2) (Prod.ext (Prod.ext rfl hs) hu))
    rw [hpr, hpr'] at e
    have ep : pS = pS' :=
      Prod.ext (congrArg (fun x => x.1.1.1) e :) (congrArg (fun x => x.1.2.1) e :)
    refine Prod.ext (Prod.ext (Prod.ext ?_ (congrArg (fun x => x.2.1) he :))
      (Prod.ext ?_ hu)) (congrArg Prod.snd e :)
    · rw [h1, h1']
      simp only [productVector, a1, ep]
    · rw [h1, h1']
      simp only [productVector, a2, ep]
  · intro p hp
    obtain ⟨zN, -, pS, h0, h1, hpr, hp₀⟩ := hdec p hp
    obtain ⟨i1, i2, r1, r2⟩ := hιproj _ hp₀
    have v1 : (pr p).1.1.1 = pS.1 := by rw [hpr]
    have v2 : (pr p).1.2.1 = pS.2 := by rw [hpr]
    rw [hT p hp zN pS h0 h1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP.indicator_sum _ _ hi, i1, v1, h1]
      rfl
    · rw [hP.indicator_sum _ _ hi, i2, v2, h1]
      rfl
    · dsimp only
      rw [hP.apply_radialCoord _ _ i.isLt, r1]
    · dsimp only
      rw [hP.apply_radialCoord _ _ i.isLt, r2]
  · intro p hp p' hp' e1 e2
    obtain ⟨_, _, _, _, _, _, hp₀⟩ := hdec p hp
    obtain ⟨_, _, _, _, _, _, hp₀'⟩ := hdec p' hp'
    have := hιpt _ hp₀ _ hp₀' (by simp only [pr, e1]) e2
    simp only [T, e1, this]
  · obtain ⟨Lι, hLι⟩ := hιlin (strip s.1, t, s.2.2) e
    let extS : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := ExtendByZero.linearMap ℝ slot
    let extL : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := ExtendByZero.linearMap ℝ lift
    refine ⟨extS.comp ((LinearMap.funLeft ℝ ℝ slot).comp
        ((LinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ)).comp (LinearMap.fst ℝ _ (ℕ → ℝ)))) +
      extL.comp (Lι.comp (LinearMap.prodMap (stripL.prodMap LinearMap.id) LinearMap.id)),
      fun p hp hs he => ?_⟩
    obtain ⟨_, _, _, _, _, _, hp₀⟩ := hdec p hp
    show at' p.1.2.1 + extend lift (ι (pr p)).2 0 = _
    rw [hLι _ hp₀ (by simp only [pr, hs]) he]
    rfl
  · obtain ⟨r₀, hr₀⟩ := hfin
    obtain ⟨_, _, _, _, _, _, hp₀'⟩ := hdec p₀ hp₀
    obtain ⟨U, hU, hU₀, r, r', Ψ, hΨ, hr⟩ := hιsm _ hp₀'
    set R := (Finset.range r₀).sup slot + (Finset.range r').sup lift + 1 with hR
    have hslotR : ∀ q < r₀, slot q < R := fun q hq => by
      have := Finset.le_sup (f := slot) (Finset.mem_range.2 hq)
      omega
    have hliftR : ∀ q < r', lift q < R := fun q hq => by
      have := Finset.le_sup (f := lift) (Finset.mem_range.2 hq)
      omega
    let E₀ : (Fin r' → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := extendZero r'
        map_add' := fun u v => funext fun q => by
          by_cases hq : q < r' <;> simp [extendZero, hq]
        map_smul' := fun a v => funext fun q => by
          by_cases hq : q < r' <;> simp [extendZero, hq] }
    let P : (Fin r' → ℝ) →L[ℝ] (Fin R → ℝ) := LinearMap.toContinuousLinearMap
      ((LinearMap.funLeft ℝ ℝ fun q : Fin R => (q : ℕ)).comp
        ((ExtendByZero.linearMap ℝ lift).comp E₀))
    let cst : TotalInf n l → Fin R → ℝ := fun s q => at' s.1 q
    let pr₀ : TotalInf n l → TotalInf n l := fun s => (strip s.1, t, s.2.2)
    have hpr₀ : Continuous pr₀ := (hstripc.comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd.snd)
    have hcst : Continuous cst := continuous_pi fun q => (continuous_apply (q : ℕ)).comp
      (((continuous_extend_zero slot).comp
        (continuous_pi fun q => continuous_apply (slot q) :
          Continuous fun (x : ℕ → ℝ) q => x (slot q))).comp continuous_fst)
    have hΨ' : IsSmoothFamily (pr₀ ⁻¹' U) fun s => Ψ (pr₀ s) :=
      ⟨fun s hs => hΨ.1 _ hs, fun q => (hΨ.2 q).comp
        (f := fun p : TotalInf n l × (Fin r → ℝ) => (pr₀ p.1, p.2))
        ((hpr₀.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp⟩
    refine ⟨pr₀ ⁻¹' U, hU.preimage hpr₀, hU₀, r, R, fun s e => cst s + P (Ψ (pr₀ s) e),
      hΨ'.const_add_comp hcst.continuousOn P, fun p hp hpU hv0 => ?_⟩
    obtain ⟨zN, hzN, pS, h0, h1, hpr, hp₁⟩ := hdec p hp
    have hv0' : (pr p).1.2 = 0 := by
      have hstrip0 : strip 0 = 0 := funext fun b => by simp [strip]
      simp only [pr, hv0]
      exact Prod.ext hstrip0 rfl
    obtain ⟨e, u, heu, hι⟩ := hr _ hp₁ hpU hv0'
    refine ⟨e, u, heu, ?_⟩
    have hd : fderiv ℝ (fun e => cst p.1.1 + P (Ψ (pr₀ p.1.1) e)) e u =
        P (fderiv ℝ (Ψ (pr₀ p.1.1)) e u) :=
      congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) => L u)
        ((P.hasFDerivAt.comp e
          (((hΨ.1 _ hpU).differentiable (by simp)) e).hasFDerivAt).const_add (cst p.1.1)).fderiv
    have e1 : (fun q => p.1.1.1 (slot q)) = zN.1.1.1 := funext fun q => by
      rw [h1]; exact hP.apply_slot _ (fun c => (h0 c).1) q
    have hz1 : ∀ x, R ≤ x → at' p.1.1.1 x = 0 := fun x hx => by
      simp only [at', e1]
      by_cases hh : ∃ q, slot q = x
      · obtain ⟨q, rfl⟩ := hh
        rw [hP.slot_injective.extend_apply]
        exact hr₀ zN hzN q (not_lt.1 fun hq => absurd (hslotR q hq) (not_lt.2 hx))
      · exact extend_apply' _ _ _ hh
    have hz2 : ∀ (v : Fin r' → ℝ) x, R ≤ x → extend lift (extendZero r' v) 0 x = 0 :=
      fun v x hx => extend_extendZero_eq_zero hP.lift_injective hliftR v hx
    have hat0 : at' p.1.2.1 = 0 := by
      rw [show p.1.2.1 = 0 from congrArg Prod.fst hv0]
      funext x
      simp [at', extend_def]
    show (at' p.1.1.1 + extend lift (ι (pr p)).1 0, at' p.1.2.1 + extend lift (ι (pr p)).2 0) = _
    rw [hι, hd, hat0, zero_add]
    refine Prod.ext ?_ ?_
    · exact (extendZero_restrict fun x hx => by
        dsimp only
        rw [Pi.add_apply, hz1 x hx, hz2 _ x hx, add_zero]).symm.trans
          (congrArg (extendZero R) (funext fun q => rfl))
    · exact (extendZero_restrict (hz2 _)).symm

/-- A radial move of a moved fibre and back moves the sum likewise. -/
theorem extend_single_add_sub (hP : IsProductPlacing k K slot lift) (p : ℕ → ℝ) {i i' : ℕ}
    (hi : i < k) (hi' : i' < k) (a a' : ℝ) :
    extend lift (Pi.single (radialCoord k i') a' + p - Pi.single (radialCoord k i) a) 0 =
      Pi.single (radialCoord K i') a' + extend lift p 0 - Pi.single (radialCoord K i) a := by
  refine eq_sub_of_add_eq ?_
  rw [add_comm, ← hP.extend_single_add _ hi, add_sub_cancel, hP.extend_single_add _ hi']

/-- **The collars inside the fibres of a product.**  Near a wall inside the fibres a stratum of a
product is the product of the wall with the radial half-line. -/
theorem IsSmoothing.exists_isCollared_productWall (hS : X.IsSmoothing β S)
    (hP : IsProductPlacing k K slot lift) (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, Continuous ε ∧ (∀ q, 0 < ε q) ∧
      ∀ z : X.below.toStructuredShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
        z.1.1.1 (radialCoord K i) < ε z.1.1.2 →
        (z ∈ X.productStratum β S (fun v => extend slot v 0) (fun v => extend lift v 0) G
            (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
          ∃ zS ∈ X.productStratum β S (fun v => extend slot v 0) (fun v => extend lift v 0) G
            i.succ, ∃ zE ∈ X.below.link i j, ∃ p : PointVector,
            ((zS.1, zE.1.1), p) ∈ X.productWall β S (fun v => extend slot v 0)
              (fun v => extend lift v 0) ((fun z => z.1) '' G) i j ∧
            ∃ a b : ℝ, 0 ≤ a ∧ zE.1.2 = (b, zS.2) ∧
              z.1.1 = (Pi.single (radialCoord K i) a + p.1, zS.1.1.2) ∧
              z.1.2 = (Pi.single (radialCoord K i) b + p.2, zS.1.2.2) ∧ z.2 = zE.2) := by
  have hk1 := X.length_le
  obtain ⟨t, ht, htbox⟩ := exists_time_linkIntervalsOver n k l
  obtain ⟨ε, hεc, hε0, hcol⟩ := hS.isTuple_cylinder.2.2.2.1 i j 0
  refine ⟨fun q => ε (t, q.2), hεc.comp_continuous (continuous_const.prodMk continuous_snd)
    fun q => htbox _, fun q => hε0 _ (htbox _), fun z hz => ⟨fun hzp => ?_, ?_⟩⟩
  · obtain ⟨zN, hzN, p, h1, hc⟩ := (mem_productStratum_iff ht htbox).1 hzp
    have hlt : p.1 (radialCoord k i) < ε (t, zN.1.1.2.2) := by
      rw [h1] at hz
      simp only [productVector] at hz
      rwa [hP.apply_radialCoord _ _ i.isLt] at hz
    obtain ⟨zS, hzS, zE, hzE, p', hw, a, b, ha, hv, e1, e2, e3⟩ := (hcol _ hlt).1 hc
    have t1 : zS.1.1.2 = (t, zN.1.1.2.2) := (congrArg Prod.snd e1).symm
    have t2 : zS.1.2.2 = linkDirection n k (splitLast zN.2.snd).1 (splitLast zN.2.snd).2 :=
      (congrArg Prod.snd e2).symm
    have hS1 : zS.1 = ((zS.1.1.1, t, zN.1.1.2.2),
        (zS.1.2.1, linkDirection n k (splitLast zN.2.snd).1 (splitLast zN.2.snd).2)) :=
      Prod.ext (Prod.ext rfl t1) (Prod.ext rfl t2)
    rw [hS1] at hw
    refine ⟨(productVector (fun v => extend slot v 0) zN.1
        (extend lift zS.1.1.1 0, extend lift zS.1.2.1 0), zS.2),
      (mem_productStratum_iff ht htbox).2 ⟨zN, hzN, (zS.1.1.1, zS.1.2.1), rfl, ?_⟩, zE, hzE,
      (extend slot zN.1.1.1 0 + extend lift p'.1 0, extend slot zN.1.2.1 0 + extend lift p'.2 0),
      (mem_productWall_iff ht htbox).2 ⟨zN.1, ⟨zN, hzN, rfl⟩, (zS.1.1.1, zS.1.2.1), p', rfl, rfl,
        smoothedWalls_time hw fun d hd => lastTimes_of_lt _ _ hd⟩, a, b, ha, hv, ?_, ?_, e3⟩
    · rw [← hS1]
      exact hzS
    · rw [h1]
      refine Prod.ext ?_ rfl
      show extend slot zN.1.1.1 0 + extend lift p.1 0 = _
      rw [show p.1 = Pi.single (radialCoord k i) a + p'.1 from congrArg Prod.fst e1,
        hP.extend_single_add _ i.isLt]
      exact add_left_comm _ _ _
    · rw [h1]
      refine Prod.ext ?_ rfl
      show extend slot zN.1.2.1 0 + extend lift p.2 0 = _
      rw [show p.2 = Pi.single (radialCoord k i) b + p'.2 from congrArg Prod.fst e2,
        hP.extend_single_add _ i.isLt]
      exact add_left_comm _ _ _
  · rintro ⟨zS, hzS, zE, hzE, P, hw, a, b, ha, hv, e1, e2, e3⟩
    obtain ⟨zN, hzN, pS, h1, hc⟩ := (mem_productStratum_iff ht htbox).1 hzS
    obtain ⟨q, -, pS', p', h1', h2, hw'⟩ := (mem_productWall_iff ht htbox).1 hw
    change P = _ at h2
    obtain ⟨rfl, rfl⟩ := eq_of_productVector_eq hP hk1 (hS.cylinder_apply_bodySlot hc)
      (fun c => (hS.smoothedWalls_apply_bodySlot hw' c).1) (h1.symm.trans h1')
    have hp1 : z.1.1.1 =
        extend slot zN.1.1.1 0 + extend lift (Pi.single (radialCoord k i) a + p'.1) 0 := by
      rw [hP.extend_single_add _ i.isLt, e1, h2]
      exact add_left_comm _ _ _
    have hp2 : z.1.2.1 =
        extend slot zN.1.2.1 0 + extend lift (Pi.single (radialCoord k i) b + p'.2) 0 := by
      rw [hP.extend_single_add _ i.isLt, e2, h2]
      exact add_left_comm _ _ _
    refine (mem_productStratum_iff ht htbox).2
      ⟨zN, hzN, ((Pi.single (radialCoord k i) a + p'.1, Pi.single (radialCoord k i) b + p'.2) :
        PointVector), Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_), ?_⟩
    · exact hp1
    · rw [e1, h1]
      rfl
    · exact hp2
    · rw [e2, h1]
      rfl
    · refine (hcol _ ?_).2 ⟨_, hc, zE, hzE, p', smoothedWalls_time hw' fun d hd => by
        rw [linkDirection, dif_neg (by omega), if_neg (by omega)], a, b, ha, hv, rfl, rfl, e3⟩
      have hs : z.1.1.2.2 = zN.1.1.2.2 := by rw [e1, h1]; rfl
      rw [hp1, hP.apply_radialCoord _ _ i.isLt] at hz
      rw [← hs]
      exact hz

/-- **The corners inside the fibres of a product.**  The identifications inside the fibres of a
product agree at corners with those inside the links. -/
theorem IsSmoothing.exists_isNested_productWall (hS : X.IsSmoothing β S)
    (hP : IsProductPlacing k K slot lift) (i : Fin k) (i' : Fin (i : ℕ))
    (j : Fin ((i' : ℕ) + 1)) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, Continuous ε ∧ (∀ q, 0 < ε q) ∧
      ∀ zS ∈ X.productStratum β S (fun v => extend slot v 0) (fun v => extend lift v 0) G i.succ,
      ∀ eS ∈ X.below.link i i'.succ, ∀ y e' p p' : PointVector, ∀ a a' b b' : ℝ,
        0 ≤ a → a < ε zS.1.1.2 → 0 ≤ a' → a' < ε zS.1.1.2 → eS.1.2 = (b, zS.2) →
        ((zS.1, eS.1.1), y) ∈ X.productWall β S (fun v => extend slot v 0)
          (fun v => extend lift v 0) ((fun z => z.1) '' G) i i'.succ →
        ((((Pi.single (radialCoord K i) a + y.1, zS.1.1.2),
          (Pi.single (radialCoord K i) b + y.2, zS.1.2.2)), e'), p) ∈
            X.productWall β S (fun v => extend slot v 0) (fun v => extend lift v 0)
              ((fun z => z.1) '' G) (i'.castLE i.isLt.le) j →
        (((zS.2.proj, eS.1.1), e'), p') ∈ X.below.linkWall i i' j →
        ((zS.1, (Pi.single (radialCoord i i') a' + p'.1, Pi.single (radialCoord i i') b' + p'.2)),
          (Pi.single (radialCoord K i') a' + p.1 - Pi.single (radialCoord K i) a,
            Pi.single (radialCoord K i') b' + p.2 - Pi.single (radialCoord K i) b)) ∈
          X.productWall β S (fun v => extend slot v 0) (fun v => extend lift v 0)
            ((fun z => z.1) '' G) i (j.castLE (Nat.succ_le_succ i'.isLt.le)) := by
  have hk1 := X.length_le
  have hii : (i' : ℕ) < k := i'.isLt.trans i.isLt
  obtain ⟨t, ht, htbox⟩ := exists_time_linkIntervalsOver n k l
  obtain ⟨ε, hεc, hε0, hnest⟩ := hS.isTuple_cylinder.2.2.2.2.1 i i' j 0
  refine ⟨fun q => ε (t, q.2), hεc.comp_continuous (continuous_const.prodMk continuous_snd)
    fun q => htbox _, fun q => hε0 _ (htbox _), ?_⟩
  intro zS hzS eS heS y e' p p' a a' b b' ha haε ha' haε' hb hy hp hp'
  obtain ⟨zN, hzN, pS, h1, hc⟩ := (mem_productStratum_iff ht htbox).1 hzS
  obtain ⟨q, -, pS', y', h1', hy2, hy'⟩ := (mem_productWall_iff ht htbox).1 hy
  obtain ⟨rfl, rfl⟩ := eq_of_productVector_eq hP hk1 (hS.cylinder_apply_bodySlot hc)
    (fun c => (hS.smoothedWalls_apply_bodySlot hy' c).1) (h1.symm.trans h1')
  obtain ⟨q, -, pT, p₂, h3, hp2, hw⟩ := (mem_productWall_iff ht htbox).1 hp
  change y = _ at hy2
  change p = _ at hp2
  have hT0 : ∀ c, (Pi.single (radialCoord k i) a + y'.1 : ℕ → ℝ) (bodySlot k c) = 0 ∧
      (Pi.single (radialCoord k i) b + y'.2 : ℕ → ℝ) (bodySlot k c) = 0 := fun c => by
    refine ⟨?_, ?_⟩ <;>
      rw [Pi.add_apply, Pi.single_eq_of_ne (bodySlot_ne_radialCoord i.isLt c), zero_add]
    · exact (hS.smoothedWalls_apply_bodySlot hy' c).2.1
    · exact (hS.smoothedWalls_apply_bodySlot hy' c).2.2
  have h4 : (((Pi.single (radialCoord K i) a + y.1, zS.1.1.2),
      (Pi.single (radialCoord K i) b + y.2, zS.1.2.2)) : FamilyVector n l) =
      productVector (fun v => extend slot v 0) zN.1
        (extend lift (Pi.single (radialCoord k i) a + y'.1) 0,
          extend lift (Pi.single (radialCoord k i) b + y'.2) 0) := by
    rw [hy2, h1]
    simp only [productVector, hP.extend_single_add _ i.isLt]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> exact add_left_comm _ _ _
  obtain ⟨rfl, rfl⟩ := eq_of_productVector_eq hP hk1
    (p := (Pi.single (radialCoord k i) a + y'.1, Pi.single (radialCoord k i) b + y'.2)) hT0
    (fun c => (hS.smoothedWalls_apply_bodySlot hw c).1) (h4.symm.trans h3)
  have hs : zS.1.1.2.2 = zN.1.1.2.2 := by rw [h1]; rfl
  have hu : ∀ d : Fin n, (d : ℕ) < k →
      linkDirection n k (splitLast zN.2.snd).1 (splitLast zN.2.snd).2 d = 0 := fun d hd => by
    rw [linkDirection, dif_neg (by omega), if_neg (by omega)]
  have h5 := hnest _ hc eS heS y' e' p₂ p' a a' b b' ha (show a < ε (t, zN.1.1.2.2) by
    rw [← hs]; exact haε) ha' (show a' < ε (t, zN.1.1.2.2) by rw [← hs]; exact haε') hb
    (smoothedWalls_time hy' hu) (smoothedWalls_time hw hu) hp'
  refine (mem_productWall_iff ht htbox).2 ⟨zN.1, ⟨zN, hzN, rfl⟩, pS, _, h1, ?_,
    smoothedWalls_time h5 fun d hd => lastTimes_of_lt _ _ hd⟩
  rw [hp2]
  simp only [extend_single_add_sub hP _ i.isLt hii]
  refine Prod.ext ?_ ?_ <;> abel_nf

end StructuredSingularityDatum

end CobordismSingularities
