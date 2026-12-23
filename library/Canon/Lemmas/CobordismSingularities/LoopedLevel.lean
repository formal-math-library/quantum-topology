import Canon.Lemmas.CobordismSingularities.LevelCylinder
import Canon.Lemmas.CobordismSingularities.SphereCylinder

/-!
# Level sets at the middle of several looped directions

For a smooth map `G` from `ℝ^r` to `ℝ^c` with surjective derivatives on its bounded zero set, a
direction `i` of `n` and intervals that leave the time `1/2` of the directions before `i` free,
the zero set at those times, times the intervals of the other directions, is a bordism in
`ℝ^r × ℝ^n`.  When the zero set is symmetric in the first `w` coordinates, a continuous family of
linear maps, injective on the tangent spaces, frames its part in the orthant, and labels may
change from one component to another: this is a stratum with corners.  The links of codimension
`i + 1` are of this form; `levelCylinderSet` is the case `i = 1` with one label.

## Main definitions

* `CobordismSingularities.loopedLevelGraph i I G w a φ`: the framed and labelled graph.

## Main results

* `CobordismSingularities.isStratum_loopedLevelGraph`: it is a stratum with corners.
* `CobordismSingularities.loopedLevelGraph_translate`: it is a cylinder in the later directions.
-/

open scoped ContDiff Topology
open Bundle Module HigherBord

namespace CobordismSingularities

variable {r c n j w : ℕ} {k : Fin n → ℕ} {L : Type} (i : Fin n)

/-- The zero set of `G` at the times `1/2` of the directions before `i`, times the box of the
intervals `I` in the other directions. -/
def loopedLevelSet (I : ∀ d, IntSimplex (k d) 0) (G : (Fin r → ℝ) → Fin c → ℝ) :
    Set (Total r n 0) :=
  {x | x.2 ∈ boxFamily I ∧ G x.1 = 0 ∧ ∀ d : Fin n, d.val < i.val → x.2.1 d = 1 / 2}

/-- The equations in the ambient vector space: those of the level set, the extended `0`-simplex
and the times of the directions before `i`. -/
noncomputable def loopedLevelEquation (G : (Fin r → ℝ) → Fin c → ℝ) (e : Ambient r n 0) :
    Fin (c + (i.val + 1)) → ℝ :=
  Fin.append (G e.1)
    (Fin.cons (e.2.2 0 - 1) fun d : Fin i.val => e.2.1 (d.castLE i.isLt.le) - 1 / 2)

/-- The equations are smooth. -/
theorem contDiff_loopedLevelEquation {G : (Fin r → ℝ) → Fin c → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (loopedLevelEquation i G) := by
  rw [contDiff_pi]
  intro p
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  · simp only [loopedLevelEquation, Fin.append_left]
    exact (contDiff_pi.1 hG p).comp contDiff_fst
  · refine Fin.cases ?_ (fun d => ?_) p
    · simp only [loopedLevelEquation, Fin.append_right, Fin.cons_zero]
      unfold HigherBord.Ambient
      fun_prop
    · simp only [loopedLevelEquation, Fin.append_right, Fin.cons_succ]
      unfold HigherBord.Ambient
      fun_prop

/-- The derivative of the equations. -/
theorem fderiv_loopedLevelEquation {G : (Fin r → ℝ) → Fin c → ℝ} (hG : ContDiff ℝ ∞ G)
    (x e : Ambient r n 0) :
    fderiv ℝ (loopedLevelEquation i G) x e =
      Fin.append (fderiv ℝ G x.1 e.1)
        (Fin.cons (e.2.2 0) fun d : Fin i.val => e.2.1 (d.castLE i.isLt.le)) := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_loopedLevelEquation i hG).differentiable (by simp) x) fun p => ?_
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p
  · have h1 : HasDerivAt (fun s : ℝ => x.1 + s • e.1) e.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e.1).const_add x.1
    have h2 : HasFDerivAt G (fderiv ℝ G x.1) (x.1 + (0 : ℝ) • e.1) := by
      simpa using ((hG.differentiable (by simp)) x.1).hasFDerivAt
    simpa [loopedLevelEquation] using hasDerivAt_pi.1 (h2.comp_hasDerivAt 0 h1) p
  · refine Fin.cases ?_ (fun d => ?_) p
    · simpa [loopedLevelEquation] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)).sub_const 1
    · simpa [loopedLevelEquation] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 (d.castLE i.isLt.le))).const_add
          (x.2.1 (d.castLE i.isLt.le))).sub_const (1 / 2)

section Bordism

variable {I : ∀ d, IntSimplex (k d) 0} {G : (Fin r → ℝ) → Fin c → ℝ}

/-- The equations are a local equation of the bordism at each of its points. -/
theorem isLocalEquation_loopedLevel (hG : ContDiff ℝ ∞ G)
    (hd : ∀ v, G v = 0 → Function.Surjective (fderiv ℝ G v)) {x : Total r n 0}
    (hx : x ∈ loopedLevelSet i I G) :
    IsLocalEquation (Total.toAmbient '' loopedLevelSet i I G) x.toAmbient
      (loopedLevelEquation i G) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I
  refine ⟨contDiff_loopedLevelEquation i hG, fun y => ?_, W, hWo, (hW x).2 hx.1, ?_⟩
  · obtain ⟨u, hu⟩ := hd x.1 hx.2.1 fun p => y (Fin.castAdd _ p)
    refine ⟨(u, fun d => if h : d.val < i.val then y (Fin.natAdd c (Fin.succ ⟨d.val, h⟩)) else 0,
      fun _ => y (Fin.natAdd c 0)), ?_⟩
    rw [fderiv_loopedLevelEquation i hG]
    funext p
    refine Fin.addCases (fun p => ?_) (fun p => ?_) p
    · rw [Fin.append_left]
      exact congrFun hu p
    · rw [Fin.append_right]
      refine Fin.cases ?_ (fun d => ?_) p
      · rfl
      · simp only [Fin.cons_succ, Fin.val_castLE, d.isLt, dif_pos]
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, ⟨-, h1, h2⟩, rfl⟩, hU⟩
      refine ⟨funext fun p => ?_, hU⟩
      refine Fin.addCases (fun p => ?_) (fun p => ?_) p
      · simp only [loopedLevelEquation, Fin.append_left]
        exact congrFun h1 p
      · simp only [loopedLevelEquation, Fin.append_right]
        refine Fin.cases ?_ (fun d => ?_) p
        · have h3 := z.2.2.2
          rw [Fin.sum_univ_one] at h3
          show z.2.2.1 0 - 1 = 0
          linarith
        · show z.2.1 (d.castLE i.isLt.le) - 1 / 2 = 0
          rw [h2 (d.castLE i.isLt.le) d.isLt, sub_self]
    · rintro ⟨h, hU⟩
      have h0 : G e.1 = 0 := funext fun p =>
        (Fin.append_left _ _ p).symm.trans (congrFun h (Fin.castAdd _ p))
      have h1 : e.2.2 0 - 1 = 0 :=
        (Fin.append_right (G e.1) _ 0).symm.trans (congrFun h (Fin.natAdd c 0))
      have h2 : ∀ d : Fin i.val, e.2.1 (d.castLE i.isLt.le) - 1 / 2 = 0 := fun d =>
        (Fin.append_right (G e.1) _ d.succ).symm.trans (congrFun h (Fin.natAdd c d.succ))
      let z : Total r n 0 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩)
      exact ⟨⟨z, ⟨(hW z).1 hU, h0, fun d hd => sub_eq_zero.1 (h2 ⟨d.val, hd⟩)⟩, rfl⟩, hU⟩

/-- The vertical vectors are the tangent vectors of the level set with no component in the
directions before `i`. -/
theorem mem_verticalSpace_loopedLevel (hG : ContDiff ℝ ∞ G)
    (hd : ∀ v, G v = 0 → Function.Surjective (fderiv ℝ G v)) {x : Total r n 0}
    (hx : x ∈ loopedLevelSet i I G) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    u ∈ verticalSpace (loopedLevelSet i I G) x ↔
      fderiv ℝ G x.1 u.1 = 0 ∧ ∀ d : Fin n, d.val < i.val → u.2 d = 0 := by
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' loopedLevelSet i I G) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_loopedLevel i hG hd hx) ⟨x, hx, rfl⟩,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_loopedLevelEquation i hG]
  constructor
  · intro h
    exact ⟨funext fun p => (Fin.append_left _ _ p).symm.trans (congrFun h (Fin.castAdd _ p)),
      fun d hd => (Fin.append_right (fderiv ℝ G x.1 u.1) _ (Fin.succ ⟨d.val, hd⟩)).symm.trans
        (congrFun h (Fin.natAdd c (Fin.succ ⟨d.val, hd⟩)))⟩
  · intro h
    funext p
    refine Fin.addCases (fun p => ?_) (fun p => ?_) p
    · rw [Fin.append_left]
      exact congrFun h.1 p
    · rw [Fin.append_right]
      refine Fin.cases rfl (fun d => ?_) p
      exact h.2 _ d.isLt

/-- The cylinder on a bounded regular level set is a bordism. -/
theorem exists_loopedLevel (hG : ContDiff ℝ ∞ G)
    (hd : ∀ v, G v = 0 → Function.Surjective (fderiv ℝ G v))
    (hb : Bornology.IsBounded (G ⁻¹' {0})) (hI : HalfFreeBelow i I) {N : ℕ}
    (hN : N + c + i.val = r + n) :
    ∃ σ : PBordSimplex r N n k 0, σ.I = I ∧ σ.M = loopedLevelSet i I G := by
  have hbdd : Bornology.IsBounded (Prod.fst '' loopedLevelSet i I G) :=
    hb.subset (by rintro v ⟨x, hx, rfl⟩; exact hx.2.1)
  have hcl : ∀ x ∈ closure (loopedLevelSet i I G), x.2 ∈ boxFamily I →
      x ∈ loopedLevelSet i I G := fun x hx hbox => by
    have hc : IsClosed {y : Total r n 0 |
        G y.1 = 0 ∧ ∀ d : Fin n, d.val < i.val → y.2.1 d = 1 / 2} := by
      refine (isClosed_eq (hG.continuous.comp continuous_fst) continuous_const).inter ?_
      show IsClosed {y : Total r n 0 | ∀ d : Fin n, d.val < i.val → y.2.1 d = 1 / 2}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun d => isClosed_iInter fun _ =>
        isClosed_eq (by unfold HigherBord.Total; fun_prop) continuous_const
    exact ⟨hbox, closure_minimal (fun y hy => hy.2) hc hx⟩
  refine ⟨
    { I := I
      M := loopedLevelSet i I G
      subset_box := fun _ hx => hx.1
      isBounded := hbdd
      isClosed := hcl
      proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hbdd hcl hK hKc
      submersion := fun x hx => ?_
      cut_submersive := fun d j x hx h1 h2 => ?_ }, rfl, rfl⟩
  · refine ⟨⟨x, hx, rfl⟩, c + (i.val + 1), loopedLevelEquation i G, ?_,
      isLocalEquation_loopedLevel i hG hd hx,
      fun e he => (isLocalEquation_loopedLevel i hG hd hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
      omega
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  · have hid : ¬ d.val < i.val := by
      intro hlt
      rcases hI d hlt j x.2.2 with hh | hh <;> linarith [hx.2.2 d hlt]
    refine ⟨⟨x, hx, rfl⟩, c + (i.val + 1), loopedLevelEquation i G, ?_,
      isLocalEquation_loopedLevel i hG hd hx,
      fun e he => ⟨trivial, (isLocalEquation_loopedLevel i hG hd hx).simplexProj_mem hx he⟩,
      fun w hw => ?_⟩
    · rw [finrank_ambient]
      omega
    · have h0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
      refine ⟨(0, fun d' => if hd' : d ≤ d' then w.1 ⟨d', hd'⟩ else 0, 0), ?_, ?_⟩
      · rw [fderiv_loopedLevelEquation i hG]
        funext p
        refine Fin.addCases (fun p => ?_) (fun p => ?_) p
        · rw [Fin.append_left]
          simp
        · rw [Fin.append_right]
          refine Fin.cases rfl (fun d' => ?_) p
          simp only [Fin.cons_succ, Pi.zero_apply]
          refine dif_neg fun hle => hid ?_
          have : d.val ≤ d'.val := hle
          omega
      · refine Prod.ext (funext fun d' => ?_) h0.symm
        exact dif_pos d'.2

end Bordism

/-- The graph of the framing `φ`, with the labels `a`, of the part of the cylinder on the zero
set of `G` where the first `w` coordinates are not negative. -/
def loopedLevelGraph (I : ∀ d, IntSimplex (k d) 0) (G : (Fin r → ℝ) → Fin c → ℝ) (w : ℕ)
    (a : (Fin r → ℝ) → L) (φ : (Fin r → ℝ) →
      (Fin r → ℝ) × (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - j))) :
    Set (StratumGraph n j L 0) :=
  {z | ∃ x ∈ loopedLevelSet i I G, (∀ p : Fin r, (p : ℕ) < w → 0 ≤ x.1 p) ∧
    ∃ u : (Fin r → ℝ) × (Fin n → ℝ), fderiv ℝ G x.1 u.1 = 0 ∧
      (∀ d : Fin n, d.val < i.val → u.2 d = 0) ∧
      z = ((x.toInf, (extendZero r u.1, u.2)), ⟨WithTopology.toTopology ⊥ (a x.1), φ x.1 u⟩)}

variable {I : ∀ d, IntSimplex (k d) 0} {G : (Fin r → ℝ) → Fin c → ℝ} {a : (Fin r → ℝ) → L}
  {φ : (Fin r → ℝ) → (Fin r → ℝ) × (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - j))}

/-- A symmetric level set with locally constant labels and a continuous family of linear maps
that are injective on the tangent spaces gives a stratum with corners. -/
theorem isStratum_loopedLevelGraph (hG : ContDiff ℝ ∞ G)
    (hd : ∀ v, G v = 0 → Function.Surjective (fderiv ℝ G v))
    (hb : Bornology.IsBounded (G ⁻¹' {0})) (hI : HalfFreeBelow i I)
    (hN : n - j + c + i.val = r + n)
    (hsym : ∀ v, G v = 0 → ∀ p : Fin r, (p : ℕ) < w → G (Function.update v p (-(v p))) = 0)
    (ha : ∀ v, G v = 0 → ∀ᶠ v' in 𝓝[G ⁻¹' {0}] v, a v' = a v)
    (hφ : Continuous fun q : (Fin r → ℝ) × ((Fin r → ℝ) × (Fin n → ℝ)) => φ q.1 q.2)
    (hinj : ∀ v, G v = 0 → ∀ u, fderiv ℝ G v u.1 = 0 →
      (∀ d : Fin n, d.val < i.val → u.2 d = 0) → φ v u = 0 → u = 0) :
    IsStratum w I fun _ : Fin 1 => loopedLevelGraph i I G w a φ := by
  obtain ⟨σ, hσI, hσ⟩ := exists_loopedLevel i hG hd hb hI hN
  refine ⟨r, fun _ => σ, Subsingleton.pairwise, fun _ => ⟨hσI, ?_, ?_⟩⟩
  · intro x hx p hp
    rw [hσ] at hx ⊢
    exact ⟨hx.1, hsym x.1 hx.2.1 p hp, hx.2.2⟩
  have hv : ∀ x ∈ σ.M, ∀ u, u ∈ verticalSpace σ.M x ↔
      fderiv ℝ G x.1 u.1 = 0 ∧ ∀ d : Fin n, d.val < i.val → u.2 d = 0 :=
    fun x hx u => by
      rw [hσ] at hx ⊢
      exact mem_verticalSpace_loopedLevel i hG hd hx u
  have hGM : ∀ x ∈ σ.M, G x.1 = 0 := fun x hx => (hσ ▸ hx : x ∈ loopedLevelSet i I G).2.1
  refine ⟨fun q => ⟨WithTopology.toTopology ⊥ (a q.1.1.1), φ q.1.1.1 q.1.2⟩, ?_,
    fun x hx _ => ?_, ?_⟩
  · refine (Bundle.Trivial.isInducing_toProd (WithDiscreteTopology L)
      (EuclideanSpace ℝ (Fin (n - j)))).continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · refine continuous_iff_continuousAt.2 fun q => ?_
      have hc : Filter.Tendsto (fun q' : cornerBundle σ.M w => q'.1.1.1) (𝓝 q)
          (𝓝[G ⁻¹' {0}] q.1.1.1) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.comp (continuous_fst.comp
          continuous_subtype_val)).continuousAt, .of_forall fun q' => hGM _ q'.2.1.1⟩
      refine Filter.EventuallyEq.continuousAt (y := WithTopology.toTopology ⊥ (a q.1.1.1)) ?_
      filter_upwards [hc.eventually (ha q.1.1.1 (hGM _ q.2.1.1))] with q' hq'
      exact congrArg _ hq'
    · exact hφ.comp ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  · have hf : Module.finrank ℝ (verticalSpace σ.M x) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - j))) := by
      rw [σ.finrank_verticalSpace hx, finrank_euclideanSpace_fin]
    have hin : Function.Injective ((φ x.1).domRestrict (verticalSpace σ.M x)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      obtain ⟨h1, h2⟩ := (hv x hx u).1 u.2
      exact Subtype.ext (hinj x.1 (hGM x hx) u h1 h2 hu)
    refine ⟨WithTopology.toTopology ⊥ (a x.1),
      LinearMap.linearEquivOfInjective _ hin hf, fun q hq => ?_⟩
    subst hq
    rw [LinearMap.linearEquivOfInjective_apply]
    rfl
  · ext z
    constructor
    · rintro ⟨x, hx, hpos, u, h1, h2, rfl⟩
      have hxσ : x ∈ σ.M := hσ.symm ▸ hx
      exact ⟨⟨(x, u), ⟨hxσ, (hv x hxσ u).2 ⟨h1, h2⟩⟩, hpos⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨h1, h2⟩ := (hv _ q.2.1.1 _).1 q.2.1.2
      exact ⟨q.1.1, hσ ▸ q.2.1.1, q.2.2, q.1.2, h1, h2, rfl⟩

/-- The graph is at the times `1/2` of the directions before `i` and does not change along the
other directions. -/
theorem loopedLevelGraph_translate {z : StratumGraph n j L 0}
    (hz : z ∈ loopedLevelGraph i I G w a φ) :
    (∀ d : Fin n, d.val < i.val → z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0) ∧
      ∀ t : Fin n → ℝ, (∀ d : Fin n, d.val < i.val → t d = z.1.1.2.1 d) →
        ((t, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily I →
          ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) : StratumGraph n j L 0) ∈
            loopedLevelGraph i I G w a φ := by
  obtain ⟨x, hx, hpos, u, h1, h2, rfl⟩ := hz
  exact ⟨fun d hd => ⟨hx.2.2 d hd, h2 d hd⟩, fun t ht hbox =>
    ⟨(x.1, (t, x.2.2)), ⟨hbox, hx.2.1, fun d hd => (ht d hd).trans (hx.2.2 d hd)⟩, hpos, u, h1,
      h2, rfl⟩⟩

end CobordismSingularities
