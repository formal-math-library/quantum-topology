/-
A filling with a model of its interior as a domain of space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.InteriorCollar
import Canon.Bridge.Proofs.BHMV.EmbeddedDomain
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPairFinite

/-!
# A filling as a domain of space

A filling whose interior is modelled on the standard handlebodies is, relative to its collar, the
domain below height one half of the collar that it gives, by a diffeomorphism that is the model
away from the upper heights.

## Main definitions

* `Canon.InteriorModel.exterior`: the exterior of the domain, read through the inversion;
* `Canon.InteriorModel.filling`: the domain as a filling of the surface.

## Main results

* `Canon.Manifold.CollaredDomain.outside_outside_carrier`: the outside of the outside;
* `Canon.InteriorModel.exists_diffeomorph_filling`: the diffeomorphism.
-/

noncomputable section

open Set Function Topology
open Canon.Manifold
open scoped Manifold ContDiff

namespace Canon

namespace Manifold.CollaredDomain

open Tie

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
  (D : CollaredDomain 2 T) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier)
  (h0' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range D.collarMap)

/-- The origin is in the outside. -/
theorem zero_mem_outside : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (D.outside h0 h0').carrier :=
  .inl rfl

/-- The origin is off the collar of the outside. -/
theorem zero_notMem_range_outside :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ range (D.outside h0 h0').collarMap := fun ⟨_, h⟩ =>
  inversion_ne_zero (fun e => h0' ⟨_, e⟩) h

/-- The outside of the outside has the collar of the domain. -/
theorem outside_outside_collarMap (h : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (D.outside h0 h0').carrier)
    (h' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range (D.outside h0 h0').collarMap) (q : T × ℝ) :
    ((D.outside h0 h0').outside h h').collarMap q = D.collarMap q := by
  show inversion (inversion (D.collarMap (q.1, - -q.2))) = _
  rw [inversion_inversion, neg_neg]

/-- The outside of the outside is the domain. -/
theorem outside_outside_carrier (h : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (D.outside h0 h0').carrier)
    (h' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range (D.outside h0 h0').collarMap) :
    ((D.outside h0 h0').outside h h').carrier = D.carrier := by
  ext q
  rcases eq_or_ne q 0 with rfl | hq
  · exact iff_of_true (.inl rfl) h0
  have hzero : inversion q ∈ (D.outside h0 h0').collarMap '' {p | p.2 = 0} ↔
      q ∈ D.collarMap '' {p | p.2 = 0} := by
    constructor
    · rintro ⟨⟨y, s⟩, hs, e⟩
      obtain rfl : s = 0 := hs
      have e' := congrArg inversion e
      rw [inversion_inversion] at e'
      refine ⟨(y, 0), rfl, e' ▸ ?_⟩
      show _ = inversion (inversion (D.collarMap (y, -0)))
      rw [neg_zero, inversion_inversion]
    · rintro ⟨⟨y, s⟩, hs, rfl⟩
      obtain rfl : s = 0 := hs
      refine ⟨(y, 0), rfl, ?_⟩
      show inversion (D.collarMap (y, -0)) = _
      rw [neg_zero]
  have hmem : inversion q ∈ (D.outside h0 h0').carrier ↔ q ∉ D.inside := by
    show inversion q = 0 ∨ inversion (inversion q) ∉ D.inside ↔ _
    rw [inversion_inversion]
    exact or_iff_right (inversion_ne_zero hq)
  show q = 0 ∨ inversion q ∉ (D.outside h0 h0').inside ↔ _
  rw [or_iff_right hq, inside, mem_sdiff, hmem, hzero, inside, mem_sdiff]
  refine ⟨fun hn => by_contra fun hc => hn ⟨fun hh => hc hh.1, fun hz => hc ?_⟩,
    fun hq' hn => hn.1 ⟨hq', hn.2⟩⟩
  obtain ⟨⟨y, s⟩, hs, rfl⟩ := hz
  exact (D.mem_carrier_iff _).2 (le_of_eq hs.symm)

end Manifold.CollaredDomain

namespace InteriorModel

variable {genera : List ℕ} {S : ClosedOrientedManifold 2}
  {X : Bordism (ClosedOrientedManifold.empty 2) S} [Nonempty (standardHandlebodyUnion genera)]
  {j : standardHandlebodyUnion genera → X.carrier} (hj : IsModel X j)
  {p₀ : standardHandlebodyUnion genera} (hp₀ : p₀ ∉ range (collar j))

/-- The exterior of the domain below height one half, read through the inversion. -/
def exterior : CollaredDomain 2 S.carrier :=
  (StandardPair.domain hj.isBoundaryCollar p₀).outside
    (StandardPair.zero_mem_carrier hj.isBoundaryCollar hp₀)
    (StandardPair.zero_notMem_range hj.isBoundaryCollar hp₀)

theorem zero_mem_exterior : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (exterior hj hp₀).carrier :=
  CollaredDomain.zero_mem_outside _ _ _

theorem zero_notMem_range_exterior :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ range (exterior hj hp₀).collarMap :=
  CollaredDomain.zero_notMem_range_outside _ _ _

/-- The collar of the exterior preserves orientation. -/
theorem isOrientationPreserving_exterior :
    IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) (standardOrientation 3)
      (exterior hj hp₀).collarMap := fun q => by
  have e : S.reverse.orientation.prod ManifoldOrientation.real =
      -(S.orientation.prod ManifoldOrientation.real) :=
    ManifoldOrientation.ext (funext fun _ => prodOrientation_neg_left _ _)
  have hD : IsOrientationPreserving (S.reverse.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) (StandardPair.domain hj.isBoundaryCollar p₀).collarMap :=
    fun q => by
      rw [e]
      have := preservesOrientationAt_neg_neg_iff.2
        (StandardPair.isOrientationReversing_spaceCollar hj.isBoundaryCollar p₀ q)
      rw [neg_neg] at this
      exact this
  have h : PreservesOrientationAt (S.reverse.orientation.prod ManifoldOrientation.real)
      (-standardOrientation 3) (exterior hj hp₀).collarMap q :=
    CollaredDomain.isOrientationReversing_outside_collarMap (S := S.reverse)
      (StandardPair.domain (S := S) hj.isBoundaryCollar p₀) hD
      (StandardPair.zero_mem_carrier hj.isBoundaryCollar hp₀)
      (StandardPair.zero_notMem_range hj.isBoundaryCollar hp₀) q
  rw [e] at h
  exact preservesOrientationAt_neg_neg_iff.1 h

/-- The domain below height one half as a filling of the surface. -/
def filling : Bordism (ClosedOrientedManifold.empty 2) S :=
  (exterior hj hp₀).filling (isOrientationPreserving_exterior hj hp₀)
    (zero_mem_exterior hj hp₀) (zero_notMem_range_exterior hj hp₀)

/-- The domain below height one half, as the outside of its exterior. -/
abbrev body : CollaredDomain 2 S.carrier :=
  (exterior hj hp₀).outside (zero_mem_exterior hj hp₀) (zero_notMem_range_exterior hj hp₀)

theorem body_collarMap (y : S.carrier) (s : ℝ) :
    (body hj hp₀).collarMap (y, s) =
      (collar j (y, StandardPair.height s) : EuclideanSpace ℝ (Fin 3)) - p₀ :=
  CollaredDomain.outside_outside_collarMap _ _ _ _ _ _

theorem body_carrier :
    (body hj hp₀).carrier = (StandardPair.domain hj.isBoundaryCollar p₀).carrier :=
  CollaredDomain.outside_outside_carrier _ _ _ _ _

/-- The point of the collar at a height and the point of the model over it. -/
theorem back_outCollar (y : S.carrier) {t : ℝ} (ht : 0 < t) :
    back j (X.outCollar (y, halfLineMk t)) = collar j (y, StandardPair.height (Real.log t)) := by
  show _ = back j (X.outCollar (y, halfLineMk (ratio (StandardPair.height (Real.log t)))))
  rw [ratio_height, Real.exp_log ht]

/-- A filling is, relative to its collar, the domain below height one half, by a diffeomorphism
that is the model away from the heights above that of coordinate three. -/
theorem exists_diffeomorph_filling :
    ∃ ψ : X.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (filling hj hp₀).carrier,
      IsOrientationPreserving X.orientation (filling hj hp₀).orientation ψ ∧
      (∀ y, ψ ∘ X.outCollar =ᶠ[𝓝 (y, 0)] (filling hj hp₀).outCollar) ∧
      ∀ x, x ∉ collar j '' (univ ×ˢ Ici (StandardPair.height (Real.log 3))) →
        (body hj hp₀).val (ψ (j x)) = (x : EuclideanSpace ℝ (Fin 3)) - p₀ := by
  classical
  -- the change of coordinate
  obtain ⟨Φ, hΦ, hΦ', hΦl, hΦr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    Real.contDiff_exp contDiff_id (fun t => by rw [Real.deriv_exp]; exact Real.exp_pos t)
    (fun t => by simp) (show (1 / 4 : ℝ) < 3 by norm_num)
    (show Real.exp (1 / 4) < id 3 from lt_of_le_of_lt
      (Real.exp_le_exp.2 (by norm_num : (1 / 4 : ℝ) ≤ 1))
      (Real.exp_one_lt_d9.trans (by norm_num)))
  have hΦm : StrictMono Φ := strictMono_of_deriv_pos hΦ'
  have hΦpos : ∀ t, 0 < Φ t := fun t => by
    rcases le_or_gt t (1 / 4) with h | h
    · rw [hΦl t h]; exact Real.exp_pos t
    · exact ((Real.exp_pos _).trans_eq (hΦl (1 / 4) le_rfl).symm).trans (hΦm h)
  let μ : ℝ → ℝ := fun t => Real.log (Φ t)
  have hμ : ContDiff ℝ ∞ μ := hΦ.log fun t => (hΦpos t).ne'
  have hμd : ∀ t, 0 < deriv μ t := fun t => by
    rw [deriv.log (hΦ.differentiable (by simp) t) (hΦpos t).ne']
    exact div_pos (hΦ' t) (hΦpos t)
  have hμm : StrictMono μ := strictMono_of_deriv_pos hμd
  have hμl : ∀ t ≤ (1 / 4 : ℝ), μ t = t := fun t ht => by simp [μ, hΦl t ht]
  have hμr : ∀ t, 3 ≤ t → μ t = Real.log t := fun t ht => by simp [μ, hΦr t ht]
  have hμo : IsOrientationPreserving ManifoldOrientation.real ManifoldOrientation.real μ :=
    fun t => preservesOrientationAt_line_of_deriv_pos (hμd t)
  have hμloc : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ μ :=
    isLocalDiffeomorph_of_bijective_mfderiv hμ.contMDiff fun t => (hμo t).bijective
  have hμ0 : μ 0 = 0 := hμl 0 (by norm_num)
  have hμnn : ∀ {t}, 0 ≤ t → 0 ≤ μ t := fun h => hμ0 ▸ hμm.monotone h
  -- the map
  set B := body hj hp₀ with hB
  have hBc : ∀ y s, B.collarMap (y, s) =
      (collar j (y, StandardPair.height s) : EuclideanSpace ℝ (Fin 3)) - p₀ :=
    body_collarMap hj hp₀
  have hc := hj.isBoundaryCollar
  have hX := X.isOpenEmbedding_outCollar
  let v : X.carrier → EuclideanSpace ℝ (Fin 3) := fun z =>
    if h : z ∈ range X.outCollar then B.collarMap (h.choose.1, μ (halfLineCoord h.choose.2))
    else (back j z : EuclideanSpace ℝ (Fin 3)) - p₀
  have hvc : ∀ p : S.Collar, v (X.outCollar p) = B.collarMap (p.1, μ (halfLineCoord p.2)) :=
    fun p => by
      have h : X.outCollar p ∈ range X.outCollar := mem_range_self p
      simp only [v, dif_pos h]
      rw [hX.injective h.choose_spec]
  have hint : ∀ z, z ∉ range X.outCollar → z ∈ (collarModel 2).interior X.carrier := fun z hz => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, X.boundary_eq]
    rintro (⟨p, -, -⟩ | ⟨p, -, rfl⟩)
    · exact isEmptyElim p
    · exact hz (mem_range_self p)
  have hvmem : ∀ z, v z ∈ B.carrier := fun z => by
    by_cases hz : z ∈ range X.outCollar
    · obtain ⟨p, rfl⟩ := hz
      rw [hvc]
      exact (B.mem_carrier_iff _).2 (hμnn (halfLineCoord_nonneg _))
    · simp only [v, dif_neg hz]
      rw [hB, body_carrier hj hp₀]
      refine ⟨back j z, ?_, rfl⟩
      rintro ⟨q, -, hq⟩
      exact hz ⟨collarPoint q, by rw [← hj.apply_collar, hq, hj.apply_back (hint z hz)]⟩
  let ψ : X.carrier → (filling hj hp₀).carrier := fun z => ⟨v z, hvmem z⟩
  have hψv : ∀ z, B.val (ψ z) = v z := fun _ => rfl
  -- away from the upper heights it is the model
  let low : X.carrier → Prop := fun z => z ∉ X.outCollar '' {p | halfLineCoord p.2 ≤ 3}
  have hlowint : ∀ z, low z → z ∈ (collarModel 2).interior X.carrier := fun z hz => by
    by_cases hr : z ∈ range X.outCollar
    · obtain ⟨⟨y, t⟩, rfl⟩ := hr
      refine (outCollar_mem_interior_iff X y t).2 ?_
      by_contra ht
      exact hz ⟨(y, t), (not_lt.1 ht).trans (by norm_num), rfl⟩
    · exact hint z hr
  have hlow : ∀ z, low z → v z = (back j z : EuclideanSpace ℝ (Fin 3)) - p₀ := fun z hz => by
    by_cases hr : z ∈ range X.outCollar
    · obtain ⟨⟨y, t⟩, rfl⟩ := hr
      have ht : 3 < halfLineCoord t := not_le.1 fun h => hz ⟨(y, t), h, rfl⟩
      rw [hvc, hBc, hμr _ ht.le, ← back_outCollar y (by linarith : (0 : ℝ) <
        halfLineCoord t), halfLineMk_coord]
    · simp only [v, dif_neg hr]
  have hlowopen : IsOpen {z | low z} := by
    refine IsCompact.isClosed ?_ |>.isOpen_compl
    exact IsCompact.image (((isCompact_univ (X := S.carrier)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 3)).image continuous_halfLineMk)).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const)
        fun p hp => ⟨mem_univ _, halfLineCoord p.2, ⟨halfLineCoord_nonneg _, hp⟩,
          halfLineMk_coord _⟩) hX.continuous
  -- the collar coordinates
  let κ : S.Collar → S.carrier × ℝ := Prod.map id μ ∘ Prod.map id halfLineCoord
  have hκ : ∀ p, (v ∘ X.outCollar) p = (B.collarMap ∘ κ) p := hvc
  have hκs : ∀ p, ContMDiffAt (collarModel 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ κ p := fun p =>
    contMDiffAt_fst.prodMk ((hμ.contMDiff.comp contMDiff_halfLineCoord).contMDiffAt.comp p
      contMDiffAt_snd)
  have hbackloc : ∀ z ∈ (collarModel 2).interior X.carrier,
      IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (back j) z := fun z hz => by
    rw [← hj.apply_back hz]
    exact (hj.isLocalDiffeomorph _).of_comp_right
      (((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph _).congr_of_eventuallyEq
        (.of_forall hj.back_apply))
  have hlowloc : ∀ z, low z → IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ v z := fun z hz => by
    refine (((hbackloc z (hlowint z hz)).comp _ _
      ((standardHandlebodyUnion genera).isLocalDiffeomorph_val _)).comp _ _
        (StandardPair.isLocalDiffeomorph_add_const (-(p₀ : EuclideanSpace ℝ (Fin 3))) _)
      ).congr_of_eventuallyEq ?_
    filter_upwards [hlowopen.mem_nhds hz] with w hw
    rw [hlow w hw, sub_eq_add_neg]
    rfl
  have hsmooth : ContMDiff (collarModel 2) (𝓡 3) ∞ v := fun z => by
    by_cases hz : z ∈ range X.outCollar
    · obtain ⟨p, rfl⟩ := hz
      refine (X.isLocalDiffeomorph_outCollar p).contMDiffAt_comp_iff_o.1 ?_
      exact (((B.isLocalDiffeomorph_collarMap _).contMDiffAt).comp p (hκs p)).congr_of_eventuallyEq
        (.of_forall hκ)
    · exact (hlowloc z fun ⟨p, _, h⟩ => hz ⟨p, h⟩).contMDiffAt
  have hψs : ContMDiff (collarModel 2) (collarModel 2) ∞ ψ := fun z =>
    B.contMDiffWithinAt_of_val (hsmooth z).contMDiffWithinAt
  have hgerm : ∀ p : S.Collar, halfLineCoord p.2 < 1 / 4 →
      ψ ∘ X.outCollar =ᶠ[𝓝 p] B.collar := fun p hp => by
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_snd)
      continuous_const).mem_nhds (show p ∈ {q : S.Collar | halfLineCoord q.2 < 1 / 4} from hp)]
      with q hq
    refine B.val_injective ?_
    show v (X.outCollar q) = B.collarMap (q.1, halfLineCoord q.2)
    rw [hvc, hμl (halfLineCoord q.2) (le_of_lt hq)]
  have hloc : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ ψ := fun z => by
    by_cases hz : z ∈ range X.outCollar
    · obtain ⟨p, rfl⟩ := hz
      by_cases hp : halfLineCoord p.2 < 1 / 4
      · exact (X.isLocalDiffeomorph_outCollar p).of_comp_right
          ((B.isLocalDiffeomorph_collar p).congr_of_eventuallyEq (hgerm p hp))
      · have hpos : 0 < halfLineCoord p.2 := lt_of_lt_of_le (by norm_num) (not_lt.1 hp)
        have hne : ψ (X.outCollar p) ∉ B.collar '' {q | q.2 = 0} := fun h => by
          obtain ⟨q, hq, e⟩ := h
          have e' : B.collarMap (q.1, halfLineCoord q.2) =
              B.collarMap (p.1, μ (halfLineCoord p.2)) :=
            (congrArg B.val e).trans (hvc p)
          have h2 := (Prod.mk.inj (B.injective_collarMap e')).2
          rw [halfLineCoord_eq_zero.2 hq] at h2
          exact (hμ0 ▸ hμm hpos).ne h2
        refine (B.isLocalDiffeomorphAt_val hne).of_comp
          hψs.continuous.continuousAt ?_
        refine (X.isLocalDiffeomorph_outCollar p).of_comp_right ?_
        exact ((((Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph p.1).prodMap
          ((isLocalDiffeomorphAt_halfLineCoord hpos).comp _ _ (hμloc _))).comp _ _
            (B.isLocalDiffeomorph_collarMap _)).congr_of_eventuallyEq (.of_forall hvc)
    · have hl : low z := fun ⟨p, _, h⟩ => hz ⟨p, h⟩
      have hne : ψ z ∉ B.collar '' {q | q.2 = 0} := fun h => by
        obtain ⟨⟨y, t⟩, ht, e⟩ := h
        have e' : B.collarMap (y, halfLineCoord t) = (back j z : EuclideanSpace ℝ (Fin 3)) - p₀ :=
          (congrArg B.val e).trans (hlow z hl)
        rw [hBc] at e'
        have hb := congrArg j (Subtype.ext (sub_left_injective e'))
        rw [hj.apply_collar, hj.apply_back (hint z hz)] at hb
        exact hz ⟨_, hb⟩
      exact (B.isLocalDiffeomorphAt_val hne).of_comp hψs.continuous.continuousAt (hlowloc z hl)
  have hbij : Bijective ψ := by
    refine ⟨fun z w h => ?_, fun u => ?_⟩
    · have h' : v z = v w := congrArg B.val h
      by_cases hz : z ∈ range X.outCollar <;> by_cases hw : w ∈ range X.outCollar
      · obtain ⟨p, rfl⟩ := hz
        obtain ⟨q, rfl⟩ := hw
        rw [hvc, hvc] at h'
        have e := Prod.mk.inj (B.injective_collarMap h')
        exact congrArg _ (Prod.ext e.1 (halfLineCoord_injective (hμm.injective e.2)))
      · obtain ⟨p, rfl⟩ := hz
        rw [hvc, hlow w fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩, hBc] at h'
        have hb := congrArg j (Subtype.ext (sub_left_injective h'))
        rw [hj.apply_collar, hj.apply_back (hint w hw)] at hb
        exact absurd ⟨_, hb⟩ hw
      · obtain ⟨q, rfl⟩ := hw
        rw [hvc, hlow z fun ⟨p, _, hp⟩ => hz ⟨p, hp⟩, hBc] at h'
        have hb := congrArg j (Subtype.ext (sub_left_injective h'.symm))
        rw [hj.apply_collar, hj.apply_back (hint z hz)] at hb
        exact absurd ⟨_, hb⟩ hz
      · rw [hlow z fun ⟨p, _, hp⟩ => hz ⟨p, hp⟩, hlow w fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩] at h'
        have hb := congrArg j (Subtype.ext (sub_left_injective h'))
        rwa [hj.apply_back (hint z hz), hj.apply_back (hint w hw)] at hb
    · have hu : B.val u ∈ (StandardPair.domain hc p₀).carrier :=
        body_carrier hj hp₀ ▸ B.val_mem u
      obtain ⟨x, hx, hxu⟩ := hu
      by_cases hr : j x ∈ range X.outCollar
      · obtain ⟨⟨y, t⟩, hyt⟩ := hr
        have ht : 0 < halfLineCoord t := (outCollar_mem_interior_iff X y t).1 (by
          rw [hyt, ← hj.range_eq]; exact mem_range_self x)
        have hxc : x = collar j (y, StandardPair.height (Real.log (halfLineCoord t))) := by
          rw [← back_outCollar y ht, halfLineMk_coord, hyt, hj.back_apply]
        have hs : 0 ≤ Real.log (halfLineCoord t) := not_lt.1 fun h => hx
          ⟨(y, StandardPair.height (Real.log (halfLineCoord t))),
            ⟨mem_univ _, StandardPair.height_lt_iff.2 h⟩, hxc.symm⟩
        set T := max 3 (halfLineCoord t) with hT
        obtain ⟨t', ht', he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ T from
          le_trans (by norm_num) (le_max_left _ _)) hμ.continuous.continuousOn
          (show Real.log (halfLineCoord t) ∈ Icc (μ 0) (μ T) by
            rw [hμ0, hμr T (le_max_left _ _)]
            exact ⟨hs, Real.log_le_log ht (le_max_right _ _)⟩)
        refine ⟨X.outCollar (y, halfLineMk t'), B.val_injective ?_⟩
        show v _ = _
        rw [hvc, halfLineCoord_mk, max_eq_left ht'.1, he, hBc, ← hxc]
        exact hxu
      · refine ⟨j x, B.val_injective ?_⟩
        show v _ = _
        rw [hlow _ fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩, hj.back_apply]
        exact hxu
  have hBo : IsOrientationReversing (S.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3) B.collarMap :=
    CollaredDomain.isOrientationReversing_outside_collarMap (exterior hj hp₀)
      (isOrientationPreserving_exterior hj hp₀) (zero_mem_exterior hj hp₀)
      (zero_notMem_range_exterior hj hp₀)
  have hκo : ∀ p, PreservesOrientationAt S.collarOrientation
      (S.orientation.prod ManifoldOrientation.real) κ p := fun p =>
    PreservesOrientationAt.comp (g := Prod.map (id : S.carrier → S.carrier) μ)
      (f := Prod.map (id : S.carrier → S.carrier) halfLineCoord)
      ((isOrientationPreserving_id S.orientation).prodMap hμo mdifferentiable_id
        (hμ.contMDiff.mdifferentiable (by simp)) _)
      (CollaredDomain.isOrientationPreserving_map_halfLineCoord p)
      (mdifferentiableAt_id.prodMap (hμ.contMDiff.mdifferentiableAt (by simp)))
      (mdifferentiableAt_id.prodMap
        ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero))
  have hor : IsOrientationPreserving X.orientation (filling hj hp₀).orientation ψ := fun z => by
    refine PreservesOrientationAt.of_comp_left (J := collarModel 2) (N := (filling hj hp₀).carrier)
      (g := B.val) (B.isOrientationPreserving_val _) ?_
      ((B.contMDiff_val _).mdifferentiableAt (by simp))
      ((hloc z).mdifferentiableAt (by simp))
    show PreservesOrientationAt X.orientation (standardOrientation 3) v z
    by_cases hz : z ∈ range X.outCollar
    · obtain ⟨p, rfl⟩ := hz
      refine preservesOrientationAt_neg_neg_iff.1 (PreservesOrientationAt.of_comp_right
        (o := S.collarOrientation) (f := X.outCollar) (g := v)
        (X.isOrientationReversing_outCollar p) ?_
        ((hsmooth _).mdifferentiableAt (by simp))
        ((X.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp)))
      exact (PreservesOrientationAt.comp (g := B.collarMap) (f := κ) (hBo _) (hκo p)
        ((B.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp))
        ((hκs p).mdifferentiableAt (by simp))).congr (.of_forall fun q => hκ q)
    · have hl : low z := fun ⟨p, _, h⟩ => hz ⟨p, h⟩
      have hb : PreservesOrientationAt X.orientation (standardHandlebodyOrientation genera)
          (back j) (j (back j z)) :=
        PreservesOrientationAt.of_comp_right (o := standardHandlebodyOrientation genera) (f := j)
          (hj.isOrientationPreserving _)
          (PreservesOrientationAt.congr (f := id) (isOrientationPreserving_id _ (back j z))
            (.of_forall fun x => hj.back_apply x))
          ((hbackloc _ (hj.range_eq ▸ mem_range_self _)).mdifferentiableAt (by simp))
          ((hj.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      rw [hj.apply_back (hint z hz)] at hb
      have h1 := PreservesOrientationAt.comp
        (isOrientationPreserving_standardHandlebodyOrientation genera (back j z)) hb
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        ((hbackloc z (hint z hz)).mdifferentiableAt (by simp))
      refine ((EmbeddedDomain.preservesOrientationAt_sub_const
        (p₀ : EuclideanSpace ℝ (Fin 3)) _).comp h1
        ((contDiff_id.sub contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((contMDiff_subtype_val.contMDiffAt (n := ∞)).comp z
          (hbackloc z (hint z hz)).contMDiffAt |>.mdifferentiableAt (by simp))).congr ?_
      filter_upwards [hlowopen.mem_nhds hl] with w hw
      exact hlow w hw
  refine ⟨hloc.diffeomorphOfBijective hbij, hor, fun y => hgerm (y, 0) (by
    show halfLineCoord (0 : EuclideanHalfSpace 1) < 1 / 4
    rw [halfLineCoord_eq_zero.2 rfl]; norm_num), fun x hx => ?_⟩
  show v (j x) = _
  rw [hlow _ ?_, hj.back_apply]
  rintro ⟨⟨y, t⟩, ht, e⟩
  have hpos : 0 < halfLineCoord t := (outCollar_mem_interior_iff X y t).1 (by
    rw [e, ← hj.range_eq]; exact mem_range_self x)
  refine hx ⟨(y, StandardPair.height (Real.log (halfLineCoord t))), ⟨mem_univ _,
    StandardPair.height_le_iff.2 (Real.log_le_log hpos ht)⟩, ?_⟩
  rw [← back_outCollar y hpos, halfLineMk_coord, e, hj.back_apply]

end InteriorModel

end Canon

end
