import Canon.CobordismSingularities.Stratum
import Canon.Lemmas.CobordismSingularities.CircleCylinder
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# Cylinders on level sets in the body coordinates

For a smooth map `G` from `ℝ^r` to `ℝ^c` with surjective derivatives on its bounded zero set and
intervals in `n + 1` directions that leave the time `1/2` of the direction `0` free, the zero set
at the time `1/2` of the direction `0`, times the intervals of the other directions, is a bordism
in `ℝ^r × ℝ^(n+1)`.  When the zero set is symmetric in the first `w` coordinates, a continuous
family of linear maps, injective on the tangent spaces, frames its part in the orthant: it is a
stratum with corners, invariant under translations in the other directions.  The links of
codimension two are of this form.

## Main definitions

* `CobordismSingularities.levelCylinderGraph I G w a φ`: the framed graph.

## Main results

* `CobordismSingularities.isStratum_levelCylinderGraph`: it is a stratum with corners.
* `CobordismSingularities.levelCylinderGraph_translate`: it is a cylinder.
-/

open scoped ContDiff
open Bundle Module HigherBord

namespace CobordismSingularities

variable {r c n j w : ℕ} {k : Fin (n + 1) → ℕ} {L : Type}

/-- The zero set of `G` at the time `1/2` of the direction `0`, times the box of the intervals
`I` in the other directions. -/
def levelCylinderSet (I : ∀ i, IntSimplex (k i) 0) (G : (Fin r → ℝ) → Fin c → ℝ) :
    Set (Total r (n + 1) 0) :=
  {x | x.2 ∈ boxFamily I ∧ G x.1 = 0 ∧ x.2.1 0 = 1 / 2}

/-- The equations of the cylinder in the ambient vector space: those of the level set, the time
of the direction `0`, and the extended `0`-simplex. -/
noncomputable def levelCylinderEquation (n : ℕ) (G : (Fin r → ℝ) → Fin c → ℝ)
    (e : Ambient r (n + 1) 0) : Fin (c + 2) → ℝ :=
  Fin.cons (e.2.1 0 - 1 / 2) (Fin.cons (e.2.2 0 - 1) (G e.1))

/-- The equations of the cylinder are smooth. -/
theorem contDiff_levelCylinderEquation {G : (Fin r → ℝ) → Fin c → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (levelCylinderEquation n G) := by
  rw [contDiff_pi]
  intro i
  induction i using Fin.cases with
  | zero =>
    simp only [levelCylinderEquation, Fin.cons_zero]
    unfold HigherBord.Ambient
    fun_prop
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [levelCylinderEquation, Fin.cons_succ, Fin.cons_zero]
      unfold HigherBord.Ambient
      fun_prop
    | succ i =>
      simp only [levelCylinderEquation, Fin.cons_succ]
      exact (contDiff_pi.1 hG i).comp contDiff_fst

/-- The derivative of the equations of the cylinder. -/
theorem fderiv_levelCylinderEquation {G : (Fin r → ℝ) → Fin c → ℝ} (hG : ContDiff ℝ ∞ G)
    (x e : Ambient r (n + 1) 0) :
    fderiv ℝ (levelCylinderEquation n G) x e =
      Fin.cons (e.2.1 0) (Fin.cons (e.2.2 0) (fderiv ℝ G x.1 e.1)) := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_levelCylinderEquation hG).differentiable (by simp) x) fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simpa [levelCylinderEquation] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 0)).const_add (x.2.1 0)).sub_const (1 / 2)
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simpa [levelCylinderEquation] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)).sub_const 1
    | succ i =>
      have h1 : HasDerivAt (fun s : ℝ => x.1 + s • e.1) e.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e.1).const_add x.1
      have h2 : HasFDerivAt G (fderiv ℝ G x.1) (x.1 + (0 : ℝ) • e.1) := by
        simpa using ((hG.differentiable (by simp)) x.1).hasFDerivAt
      simpa [levelCylinderEquation] using hasDerivAt_pi.1 (h2.comp_hasDerivAt 0 h1) i

section Bordism

variable {I : ∀ i, IntSimplex (k i) 0} {G : (Fin r → ℝ) → Fin c → ℝ}

/-- The equations are a local equation of the cylinder at each of its points. -/
theorem isLocalEquation_levelCylinder (hG : ContDiff ℝ ∞ G)
    (hd : ∀ v, G v = 0 → Function.Surjective (fderiv ℝ G v)) {x : Total r (n + 1) 0}
    (hx : x ∈ levelCylinderSet I G) :
    IsLocalEquation (Total.toAmbient '' levelCylinderSet I G) x.toAmbient
      (levelCylinderEquation n G) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I
  refine ⟨contDiff_levelCylinderEquation hG, fun y => ?_, W, hWo, (hW x).2 hx.1, ?_⟩
  · obtain ⟨u, hu⟩ := hd x.1 hx.2.1 (Fin.tail (Fin.tail y))
    refine ⟨(u, Pi.single 0 (y 0), fun _ => y 1), ?_⟩
    rw [fderiv_levelCylinderEquation hG]
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      induction i using Fin.cases with
      | zero => simp
      | succ i =>
        simp only [Fin.cons_succ]
        exact congrFun hu i
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, ⟨-, h1, h2⟩, rfl⟩, hU⟩
      refine ⟨funext fun i => ?_, hU⟩
      have h3 := z.2.2.2
      rw [Fin.sum_univ_one] at h3
      induction i using Fin.cases with
      | zero =>
        show z.2.1 0 - 1 / 2 = 0
        linarith
      | succ i =>
        induction i using Fin.cases with
        | zero =>
          show z.2.2.1 0 - 1 = 0
          linarith
        | succ i => exact congrFun h1 i
    · rintro ⟨h, hU⟩
      have h0 : e.2.1 0 - 1 / 2 = 0 := congrFun h 0
      have h1 : e.2.2 0 - 1 = 0 := congrFun h (Fin.succ 0)
      have h2 : G e.1 = 0 := funext fun i => congrFun h i.succ.succ
      let z : Total r (n + 1) 0 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩)
      exact ⟨⟨z, ⟨(hW z).1 hU, h2, show e.2.1 0 = 1 / 2 by linarith⟩, rfl⟩, hU⟩

/-- The vertical vectors of the cylinder are the tangent vectors of the level set with no
component in the direction `0`. -/
theorem mem_verticalSpace_levelCylinder (hG : ContDiff ℝ ∞ G)
    (hd : ∀ v, G v = 0 → Function.Surjective (fderiv ℝ G v)) {x : Total r (n + 1) 0}
    (hx : x ∈ levelCylinderSet I G) (u : (Fin r → ℝ) × (Fin (n + 1) → ℝ)) :
    u ∈ verticalSpace (levelCylinderSet I G) x ↔ fderiv ℝ G x.1 u.1 = 0 ∧ u.2 0 = 0 := by
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' levelCylinderSet I G) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_levelCylinder hG hd hx) ⟨x, hx, rfl⟩,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_levelCylinderEquation hG]
  constructor
  · exact fun h => ⟨funext fun i => congrFun h i.succ.succ, congrFun h 0⟩
  · intro h
    funext i
    induction i using Fin.cases with
    | zero => exact h.2
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun h.1 i

/-- The cylinder on a bounded regular level set is a bordism. -/
theorem exists_levelCylinder (hG : ContDiff ℝ ∞ G)
    (hd : ∀ v, G v = 0 → Function.Surjective (fderiv ℝ G v))
    (hb : Bornology.IsBounded (G ⁻¹' {0})) (hI : HalfFree I) {N : ℕ}
    (hN : N + c + 1 = r + (n + 1)) :
    ∃ σ : PBordSimplex r N (n + 1) k 0, σ.I = I ∧ σ.M = levelCylinderSet I G := by
  have hbdd : Bornology.IsBounded (Prod.fst '' levelCylinderSet I G) :=
    hb.subset (by rintro v ⟨x, hx, rfl⟩; exact hx.2.1)
  have hcl : ∀ x ∈ closure (levelCylinderSet I G), x.2 ∈ boxFamily I →
      x ∈ levelCylinderSet I G := fun x hx hbox => by
    have hc : IsClosed {y : Total r (n + 1) 0 | G y.1 = 0 ∧ y.2.1 0 = 1 / 2} :=
      (isClosed_eq (hG.continuous.comp continuous_fst) continuous_const).inter
        (isClosed_eq (by unfold HigherBord.Total; fun_prop) continuous_const)
    exact ⟨hbox, closure_minimal (fun y hy => hy.2) hc hx⟩
  refine ⟨
    { I := I
      M := levelCylinderSet I G
      subset_box := fun _ hx => hx.1
      isBounded := hbdd
      isClosed := hcl
      proper := fun _ hK hKc => isCompact_inter_preimage_of_isBounded hbdd hcl hK hKc
      submersion := fun x hx => ?_
      cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl, rfl⟩
  · refine ⟨⟨x, hx, rfl⟩, c + 2, levelCylinderEquation n G, ?_,
      isLocalEquation_levelCylinder hG hd hx,
      fun e he => (isLocalEquation_levelCylinder hG hd hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
      omega
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  · have hi : i ≠ 0 := by
      rintro rfl
      rcases hI j x.2.2 with hh | hh <;> linarith [hx.2.2]
    refine ⟨⟨x, hx, rfl⟩, c + 2, levelCylinderEquation n G, ?_,
      isLocalEquation_levelCylinder hG hd hx,
      fun e he => ⟨trivial, (isLocalEquation_levelCylinder hG hd hx).simplexProj_mem hx he⟩,
      fun w hw => ?_⟩
    · rw [finrank_ambient]
      omega
    · have h0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
      refine ⟨(0, fun j' => if hj : i ≤ j' then w.1 ⟨j', hj⟩ else 0, 0), ?_, ?_⟩
      · rw [fderiv_levelCylinderEquation hG]
        funext l
        induction l using Fin.cases with
        | zero => exact dif_neg fun hle => hi (Fin.le_zero_iff.1 hle)
        | succ l =>
          induction l using Fin.cases with
          | zero => rfl
          | succ l => simp
      · refine Prod.ext (funext fun j' => ?_) h0.symm
        exact dif_pos j'.2

end Bordism

/-- The graph of the framing `φ`, with the label `a`, of the part of the cylinder on the zero set
of `G` where the first `w` coordinates are not negative. -/
def levelCylinderGraph (I : ∀ i, IntSimplex (k i) 0) (G : (Fin r → ℝ) → Fin c → ℝ) (w : ℕ)
    (a : L) (φ : (Fin r → ℝ) →
      (Fin r → ℝ) × (Fin (n + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1 - j))) :
    Set (StratumGraph (n + 1) j L 0) :=
  {z | ∃ x ∈ levelCylinderSet I G, (∀ p : Fin r, (p : ℕ) < w → 0 ≤ x.1 p) ∧
    ∃ u : (Fin r → ℝ) × (Fin (n + 1) → ℝ), fderiv ℝ G x.1 u.1 = 0 ∧ u.2 0 = 0 ∧
      z = ((x.toInf, (extendZero r u.1, u.2)), ⟨WithTopology.toTopology ⊥ a, φ x.1 u⟩)}

variable {I : ∀ i, IntSimplex (k i) 0} {G : (Fin r → ℝ) → Fin c → ℝ} {a : L}
  {φ : (Fin r → ℝ) →
    (Fin r → ℝ) × (Fin (n + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1 - j))}

/-- A symmetric level set with a continuous family of linear maps that are injective on the
tangent spaces gives a stratum with corners. -/
theorem isStratum_levelCylinderGraph (hG : ContDiff ℝ ∞ G)
    (hd : ∀ v, G v = 0 → Function.Surjective (fderiv ℝ G v))
    (hb : Bornology.IsBounded (G ⁻¹' {0})) (hI : HalfFree I)
    (hN : n + 1 - j + c + 1 = r + (n + 1))
    (hsym : ∀ v, G v = 0 → ∀ p : Fin r, (p : ℕ) < w → G (Function.update v p (-(v p))) = 0)
    (hφ : Continuous fun q : (Fin r → ℝ) × ((Fin r → ℝ) × (Fin (n + 1) → ℝ)) => φ q.1 q.2)
    (hinj : ∀ v, G v = 0 → ∀ u, fderiv ℝ G v u.1 = 0 → u.2 0 = 0 → φ v u = 0 → u = 0) :
    IsStratum w I fun _ : Fin 1 => levelCylinderGraph I G w a φ := by
  obtain ⟨σ, hσI, hσ⟩ := exists_levelCylinder hG hd hb hI hN
  refine ⟨r, fun _ => σ, Subsingleton.pairwise, fun _ => ⟨hσI, ?_, ?_⟩⟩
  · intro x hx p hp
    rw [hσ] at hx ⊢
    exact ⟨hx.1, hsym x.1 hx.2.1 p hp, hx.2.2⟩
  have hv : ∀ x ∈ σ.M, ∀ u, u ∈ verticalSpace σ.M x ↔ fderiv ℝ G x.1 u.1 = 0 ∧ u.2 0 = 0 :=
    fun x hx u => by
      rw [hσ] at hx ⊢
      exact mem_verticalSpace_levelCylinder hG hd hx u
  refine ⟨fun q => ⟨WithTopology.toTopology ⊥ a, φ q.1.1.1 q.1.2⟩, ?_, fun x hx _ => ?_, ?_⟩
  · refine (Bundle.Trivial.isInducing_toProd (WithDiscreteTopology L)
      (EuclideanSpace ℝ (Fin (n + 1 - j)))).continuous_iff.2 (continuous_const.prodMk ?_)
    show Continuous fun q : cornerBundle σ.M w => φ q.1.1.1 q.1.2
    exact hφ.comp ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))
  · have hGx : G x.1 = 0 := (hσ ▸ hx : x ∈ levelCylinderSet I G).2.1
    have hf : Module.finrank ℝ (verticalSpace σ.M x) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1 - j))) := by
      rw [σ.finrank_verticalSpace hx, finrank_euclideanSpace_fin]
    have hin : Function.Injective ((φ x.1).domRestrict (verticalSpace σ.M x)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      obtain ⟨h1, h2⟩ := (hv x hx u).1 u.2
      exact Subtype.ext (hinj x.1 hGx u h1 h2 hu)
    refine ⟨WithTopology.toTopology ⊥ a,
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

/-- The cylinder is at the time `1/2` of the direction `0` and does not change along the other
directions. -/
theorem levelCylinderGraph_translate {z : StratumGraph (n + 1) j L 0}
    (hz : z ∈ levelCylinderGraph I G w a φ) :
    z.1.1.2.1 0 = 1 / 2 ∧ z.1.2.2 0 = 0 ∧
      ∀ t : Fin (n + 1) → ℝ, t 0 = 1 / 2 →
        ((t, z.1.1.2.2) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈ boxFamily I →
          ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) : StratumGraph (n + 1) j L 0) ∈
            levelCylinderGraph I G w a φ := by
  obtain ⟨x, hx, hpos, u, h1, h2, rfl⟩ := hz
  exact ⟨hx.2.2, h2, fun t ht hbox =>
    ⟨(x.1, (t, x.2.2)), ⟨hbox, hx.2.1, ht⟩, hpos, u, h1, h2, rfl⟩⟩

end CobordismSingularities
