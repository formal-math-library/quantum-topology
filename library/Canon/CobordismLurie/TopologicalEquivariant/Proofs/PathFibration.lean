import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.DiscExtension
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.Setup
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# The path fibration of a weak equivalence lifts against boundaries

For a continuous map `c : A → B` inducing a weak equivalence of singular complexes, the start map
from the paths in `B` that end at the image of a marked point of `A` lifts against discs: a disc
in `B` whose boundary is given by such paths is first deformed, along the paths, to a disc with
boundary in `A`, then, the weak equivalence allowing it, relative to the boundary into `A`.

## Main results

* `CobordismLurie.TopEq.exists_lift_upToHomotopy`: lifting relative to the boundary up to homotopy.
* `CobordismLurie.TopEq.hasLiftingProperty_start`: lifting against boundaries of simplices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra Metric Set
open CartesianMonoidalCategory (fst)
open SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLurie.TopEq

/-- A weak equivalence of Kan complexes lifts simplices relative to their boundary up to a
homotopy that is constant on the boundary. -/
theorem exists_lift_upToHomotopy {K L : SSet.{0}} [SSet.KanComplex K] [SSet.KanComplex L]
    {f : K ⟶ L} (hf : Canon.IsWeakEquivalence f) {k : ℕ} (σ : (∂Δ[k] : SSet.{0}) ⟶ K)
    (τ : Δ[k] ⟶ L) (w : σ ≫ f = ∂Δ[k].ι ≫ τ) :
    ∃ (l : Δ[k] ⟶ K) (T : Δ[k] ⊗ Δ[1] ⟶ L), ∂Δ[k].ι ≫ l = σ ∧ SSet.ι₀ ≫ T = τ ∧
      SSet.ι₁ ≫ T = l ≫ f ∧ ∂Δ[k].ι ▷ Δ[1] ≫ T = fst _ _ ≫ σ ≫ f := by
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp f
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have hp : Canon.IsWeakEquivalence d.p :=
    (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_anodyne d.hi)).1
      (d.fac.symm ▸ hf)
  obtain ⟨r, H, hr, H₀, H₁, Hj⟩ := Canon.exists_deformation_retraction_of_anodyne d.hi
  have : HasLiftingProperty ∂Δ[k].ι d.p := hp.rlp_of_fibration _ (inferInstanceAs (Mono _))
  have sq : CommSq (σ ≫ d.i) ∂Δ[k].ι d.p τ := ⟨by rw [Category.assoc, d.fac, w]⟩
  refine ⟨sq.lift ≫ r, sq.lift ▷ Δ[1] ≫ H ≫ d.p, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, Category.assoc,
      hr, Category.comp_id]
  · rw [SSet.ι₀_comp_assoc, reassoc_of% H₀, sq.fac_right]
  · rw [SSet.ι₁_comp_assoc, reassoc_of% H₁, Category.assoc, d.fac]
  · rw [← comp_whiskerRight_assoc, sq.fac_left, comp_whiskerRight_assoc, reassoc_of% Hj,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, d.fac]

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- A map inducing a weak equivalence of singular complexes lifts discs relative to their
boundary up to a homotopy that is constant on the boundary. -/
theorem exists_disc_lift_upToHomotopy (c : C(A, B))
    (hc : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom c))) {k : ℕ}
    (g : C(closedBall (0 : Fin k → ℝ) 1, B)) (a : C(sphere (0 : Fin k → ℝ) 1, A))
    (hga : ∀ s, c (a s) = g ⟨s.1, sphere_subset_closedBall s.2⟩) :
    ∃ (L : C(closedBall (0 : Fin k → ℝ) 1, A))
      (K : C(closedBall (0 : Fin k → ℝ) 1 × unitInterval, B)),
      (∀ x, K (x, 0) = g x) ∧ (∀ x, K (x, 1) = c (L x)) ∧
      (∀ s : sphere (0 : Fin k → ℝ) 1, L ⟨s.1, sphere_subset_closedBall s.2⟩ = a s) ∧
      ∀ (s : sphere (0 : Fin k → ℝ) 1) t, K (⟨s.1, sphere_subset_closedBall s.2⟩, t) = c (a s) := by
  obtain ⟨ed, es, he⟩ := exists_realisation_disc k
  let σ' : SSet.toTop.obj (∂Δ[k] : SSet.{0}) ⟶ TopCat.of A :=
    TopCat.ofHom (a.comp (es.symm : C(_, _)))
  let τ' : SSet.toTop.obj (Δ[k] : SSet.{0}) ⟶ TopCat.of B :=
    TopCat.ofHom (g.comp (ed.symm : C(_, _)))
  have w' : σ' ≫ TopCat.ofHom c = SSet.toTop.map ∂Δ[k].ι ≫ τ' := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨s, rfl⟩ := es.surjective x
    show c (a (es.symm (es s))) = g (ed.symm (SSet.toTop.map ∂Δ[k].ι (es s)))
    rw [es.symm_apply_apply, he, ed.symm_apply_apply, hga]
  obtain ⟨l, T, hl, hT₀, hT₁, hT⟩ := exists_lift_upToHomotopy
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hc) (sSetTopAdj.homEquiv _ _ σ')
    (sSetTopAdj.homEquiv _ _ τ') (by
      rw [← Adjunction.homEquiv_naturality_right, w', Adjunction.homEquiv_naturality_left])
  let l' := (sSetTopAdj.homEquiv _ _).symm l
  let T' := (sSetTopAdj.homEquiv _ _).symm T
  have hl' : SSet.toTop.map ∂Δ[k].ι ≫ l' = σ' := by
    rw [← Adjunction.homEquiv_naturality_left_symm, hl, Equiv.symm_apply_apply]
  have hT₀' : SSet.toTop.map SSet.ι₀ ≫ T' = τ' := by
    rw [← Adjunction.homEquiv_naturality_left_symm, hT₀, Equiv.symm_apply_apply]
  have hT₁' : SSet.toTop.map SSet.ι₁ ≫ T' = l' ≫ TopCat.ofHom c := by
    rw [← Adjunction.homEquiv_naturality_left_symm, hT₁,
      Adjunction.homEquiv_naturality_right_symm]
  have hT' : SSet.toTop.map (∂Δ[k].ι ▷ Δ[1]) ≫ T' =
      SSet.toTop.map (fst _ _) ≫ σ' ≫ TopCat.ofHom c := by
    rw [← Adjunction.homEquiv_naturality_left_symm, hT,
      Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
      Equiv.symm_apply_apply]
  refine ⟨l'.hom.comp (ed : C(_, _)),
    ⟨fun z => T' ((CobordismProgram.Realization.prodInterval _).symm (ed z.1, z.2)),
      T'.hom.continuous.comp ((CobordismProgram.Realization.prodInterval _).symm.continuous.comp
        ((ed.continuous.comp continuous_fst).prodMk continuous_snd))⟩,
    fun x => ?_, fun x => ?_, fun s => ?_, fun s t => ?_⟩
  · show T' ((CobordismProgram.Realization.prodInterval _).symm (ed x, 0)) = g x
    rw [CobordismProgram.Realization.prodInterval_symm_zero]
    refine (ConcreteCategory.congr_hom hT₀' (ed x)).trans ?_
    show g (ed.symm (ed x)) = g x
    rw [ed.symm_apply_apply]
  · show T' ((CobordismProgram.Realization.prodInterval _).symm (ed x, 1)) = c (l' (ed x))
    rw [CobordismProgram.Realization.prodInterval_symm_one]
    exact ConcreteCategory.congr_hom hT₁' (ed x)
  · show l' (ed ⟨s.1, sphere_subset_closedBall s.2⟩) = a s
    rw [← he]
    refine (ConcreteCategory.congr_hom hl' (es s)).trans ?_
    show a (es.symm (es s)) = a s
    rw [es.symm_apply_apply]
  · show T' ((CobordismProgram.Realization.prodInterval _).symm
      (ed ⟨s.1, sphere_subset_closedBall s.2⟩, t)) = c (a s)
    rw [← he, CobordismProgram.Realization.prodInterval_symm_naturality]
    refine (ConcreteCategory.congr_hom hT' _).trans ?_
    have hb : SSet.toTop.map (fst (∂Δ[k] : SSet.{0}) Δ[1])
        ((CobordismProgram.Realization.prodInterval _).symm (es s, t)) = es s :=
      congrArg Prod.fst
        ((CobordismProgram.Realization.prodInterval _).apply_symm_apply (es s, t))
    show c (a (es.symm (SSet.toTop.map (fst (∂Δ[k] : SSet.{0}) Δ[1]) _))) = c (a s)
    rw [hb, es.symm_apply_apply]

/-- The radial projection onto the closed ball. -/
def radial {k : ℕ} (y : Fin k → ℝ) : closedBall (0 : Fin k → ℝ) 1 :=
  ⟨(max 1 ‖y‖)⁻¹ • y, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      inv_mul_le_iff₀ (lt_max_of_lt_left zero_lt_one), mul_one]
    exact le_max_right _ _⟩

/-- The radial projection is continuous. -/
theorem continuous_radial {k : ℕ} : Continuous (radial (k := k)) := by
  refine Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun y => ?_).smul
    continuous_id) _
  exact (lt_max_of_lt_left zero_lt_one).ne'

/-- Inside the ball the radial projection is the identity. -/
theorem radial_val_of_le {k : ℕ} {y : Fin k → ℝ} (hy : ‖y‖ ≤ 1) : (radial y).1 = y := by
  show (max 1 ‖y‖)⁻¹ • y = y
  rw [max_eq_left hy, inv_one, one_smul]

/-- Outside the open ball the radial projection lies on the sphere. -/
theorem radial_mem_sphere {k : ℕ} {y : Fin k → ℝ} (hy : 1 ≤ ‖y‖) :
    (radial y).1 ∈ sphere (0 : Fin k → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  show ‖(max 1 ‖y‖)⁻¹ • y‖ = 1
  rw [max_eq_right hy, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (zero_lt_one.trans_le hy).ne']

/-- Moving a point of the sphere outwards does not change its radial projection. -/
theorem radial_smul_of_mem_sphere {k : ℕ} {y : Fin k → ℝ} (hy : y ∈ sphere (0 : Fin k → ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) : (radial ((1 + t) • y)).1 = y := by
  have hn : ‖(1 + t) • y‖ = 1 + t := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hy, mul_one, Real.norm_of_nonneg (by linarith)]
  show (max 1 ‖(1 + t) • y‖)⁻¹ • (1 + t) • y = y
  rw [hn, max_eq_right (by linarith), smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- A disc whose boundary is the start of paths extends along these paths to the whole space:
inside the ball by the disc, outside by the path over the radial projection, at the time the
distance to the ball. -/
theorem exists_extended_disc (c : C(A, B)) {k : ℕ}
    (f : C(closedBall (0 : Fin k → ℝ) 1, B)) (r : C(sphere (0 : Fin k → ℝ) 1, PathsTo c))
    (hr : ∀ s, PathsTo.start c (r s) = f ⟨s.1, sphere_subset_closedBall s.2⟩) :
    ∃ gg : C(Fin k → ℝ, B), (∀ y, ‖y‖ ≤ 1 → gg y = f (radial y)) ∧
      ∀ (y : Fin k → ℝ) (h : 1 ≤ ‖y‖), gg y =
        (r ⟨(radial y).1, radial_mem_sphere h⟩).1.2 (Set.projIcc 0 1 zero_le_one (‖y‖ - 1)) := by
  classical
  have hγ : Continuous fun z : sphere (0 : Fin k → ℝ) 1 × unitInterval => (r z.1).1.2 z.2 :=
    continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp r.continuous)).comp
      continuous_fst).prodMk continuous_snd)
  let gg : (Fin k → ℝ) → B := fun y =>
    if h : ‖y‖ ≤ 1 then f (radial y)
    else (r ⟨(radial y).1, radial_mem_sphere (le_of_not_ge h)⟩).1.2
      (Set.projIcc 0 1 zero_le_one (‖y‖ - 1))
  have hgg_out : ∀ (y : Fin k → ℝ) (h : 1 ≤ ‖y‖), gg y =
      (r ⟨(radial y).1, radial_mem_sphere h⟩).1.2 (Set.projIcc 0 1 zero_le_one (‖y‖ - 1)) := by
    intro y h
    by_cases h' : ‖y‖ ≤ 1
    · have e : ‖y‖ - 1 = 0 := by linarith
      show dite _ _ _ = _
      rw [dif_pos h', e, Set.projIcc_left]
      exact (hr ⟨(radial y).1, radial_mem_sphere h⟩).symm
    · show dite _ _ _ = _
      rw [dif_neg h']
  have hgg : Continuous gg := by
    have hu : (fun y : Fin k → ℝ => ‖y‖) ⁻¹' Set.Iic 1 ∪ (fun y => ‖y‖) ⁻¹' Set.Ici 1 =
        Set.univ :=
      Set.eq_univ_of_forall fun y => le_total ‖y‖ 1
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Iic.preimage continuous_norm) (isClosed_Ici.preimage continuous_norm)
    · exact (f.continuous.comp continuous_radial).continuousOn.congr fun y hy => dif_pos hy
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      refine (hγ.comp (((continuous_subtype_val.comp (continuous_radial.comp
        continuous_subtype_val)).subtype_mk fun y => radial_mem_sphere y.2).prodMk
          ((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
            ((continuous_norm.comp continuous_subtype_val).sub
              (continuous_const (y := (1 : ℝ))))))).congr fun y => ?_
      exact (hgg_out y.1 y.2).symm
  exact ⟨⟨gg, hgg⟩, fun y hy => dif_pos hy, hgg_out⟩

/-- Two deformations of a map of a disc stacked in time: first the radial one from the disc to
its extension at twice the radius, then a second one, which is constant on the sphere and takes
less time the nearer a point is to the sphere. -/
theorem exists_stacked_deformation (c : C(A, B)) {k : ℕ} (gg : C(Fin k → ℝ, B))
    (L : C(closedBall (0 : Fin k → ℝ) 1, A))
    (K : C(closedBall (0 : Fin k → ℝ) 1 × unitInterval, B))
    (hK₀ : ∀ x, K (x, 0) = gg ((2 : ℝ) • x.1)) (hK₁ : ∀ x, K (x, 1) = c (L x))
    (hK : ∀ (s : sphere (0 : Fin k → ℝ) 1) t, K (⟨s.1, sphere_subset_closedBall s.2⟩, t) =
      c (L ⟨s.1, sphere_subset_closedBall s.2⟩)) :
    ∃ Γ : C(closedBall (0 : Fin k → ℝ) 1 × unitInterval, B),
      (∀ x, Γ (x, 1) = c (L (radial ((2 : ℝ) • x.1)))) ∧ (∀ x, Γ (x, 0) = gg x.1) ∧
      ∀ (s : sphere (0 : Fin k → ℝ) 1) (t : unitInterval),
        Γ (⟨s.1, sphere_subset_closedBall s.2⟩, t) = gg ((1 + t.1) • s.1) := by
  classical
  have hgg : Continuous gg := gg.continuous
  -- the point and the time of the two stacked deformations
  let pt : closedBall (0 : Fin k → ℝ) 1 × unitInterval → closedBall (0 : Fin k → ℝ) 1 :=
    fun z => radial ((1 + z.2.1) • z.1.1)
  have hpt : Continuous pt := continuous_radial.comp
    ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst))
  let time : closedBall (0 : Fin k → ℝ) 1 × unitInterval → ℝ :=
    fun z => z.2.1 * (2 - max 0 (2 * ‖z.1.1‖ - 1))
  have htime : Continuous time := by fun_prop
  -- the two stacked deformations
  let Γ : closedBall (0 : Fin k → ℝ) 1 × unitInterval → B := fun z =>
    if time z ≤ 1 then gg ((1 + time z) • (pt z).1)
    else K (pt z, Set.projIcc 0 1 zero_le_one (time z - 1))
  have hΓ : Continuous Γ := by
    refine continuous_if_le htime continuous_const ?_ ?_ ?_
    · exact (hgg.comp ((continuous_const.add htime).smul
        (continuous_subtype_val.comp hpt))).continuousOn
    · exact (K.continuous.comp (hpt.prodMk
        (continuous_projIcc.comp (htime.sub continuous_const)))).continuousOn
    · intro z hz
      rw [hz, sub_self, Set.projIcc_left]
      refine Eq.trans ?_ (hK₀ (pt z)).symm
      show gg ((1 + 1 : ℝ) • (pt z).1) = gg ((2 : ℝ) • (pt z).1)
      norm_num
  let m : closedBall (0 : Fin k → ℝ) 1 → closedBall (0 : Fin k → ℝ) 1 :=
    fun x => radial ((2 : ℝ) • x.1)
  have hm : ∀ x, pt (x, 1) = m x := fun x => by
    show radial ((1 + 1 : ℝ) • x.1) = radial ((2 : ℝ) • x.1)
    norm_num
  have hend : ∀ x, Γ (x, 1) = c (L (m x)) := by
    intro x
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have ht : time (x, 1) = 2 - max 0 (2 * ‖x.1‖ - 1) := by
      show (1 : ℝ) * _ = _
      rw [one_mul]
    rcases le_total (2 * ‖x.1‖) 1 with hin | hout
    · have ht2 : time (x, 1) = 2 := by rw [ht, max_eq_left (by linarith), sub_zero]
      show ite _ _ _ = _
      rw [if_neg (by rw [ht2]; norm_num), ht2, show (2 : ℝ) - 1 = 1 by norm_num,
        Set.projIcc_right, hm]
      exact hK₁ (m x)
    · have hs : (m x).1 ∈ sphere (0 : Fin k → ℝ) 1 :=
        radial_mem_sphere (by rw [norm_smul]; simpa using hout)
      have hKs : ∀ t, K (m x, t) = c (L (m x)) := fun t =>
        hK ⟨_, hs⟩ t
      show ite _ _ _ = _
      rw [hm]
      split_ifs with h1
      · have ht1 : time (x, 1) = 1 := le_antisymm h1 (by
          rw [ht, max_eq_right (by linarith)]
          linarith)
        rw [ht1, ← hKs 0, hK₀]
        show gg ((1 + 1 : ℝ) • (m x).1) = gg ((2 : ℝ) • (m x).1)
        norm_num
      · exact hKs _
  refine ⟨⟨Γ, hΓ⟩, hend, fun x => ?_, fun s t => ?_⟩
  · have ht : time (x, 0) = 0 := zero_mul _
    show ite _ _ _ = _
    rw [if_pos (by rw [ht]; exact zero_le_one), ht]
    have hp : (pt (x, 0)).1 = x.1 := by
      show (radial ((1 + 0 : ℝ) • x.1)).1 = x.1
      rw [add_zero, one_smul, radial_val_of_le (mem_closedBall_zero_iff.1 x.2)]
    rw [hp, add_zero, one_smul]
  · have ht : time (⟨s.1, sphere_subset_closedBall s.2⟩, t) = t.1 := by
      show t.1 * (2 - max 0 (2 * ‖s.1‖ - 1)) = t.1
      rw [mem_sphere_zero_iff_norm.1 s.2]
      norm_num
    show ite _ _ _ = _
    rw [if_pos (by rw [ht]; exact t.2.2), ht]
    have hp : (pt (⟨s.1, sphere_subset_closedBall s.2⟩, t)).1 = s.1 :=
      radial_smul_of_mem_sphere s.2 t.2.1
    rw [hp]

/-- The paths that end at the image of a point of `A` lift discs along their start, when the map
is a weak equivalence. -/
theorem exists_start_disc_lift (c : C(A, B))
    (hc : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom c))) {k : ℕ}
    (f : C(closedBall (0 : Fin k → ℝ) 1, B)) (r : C(sphere (0 : Fin k → ℝ) 1, PathsTo c))
    (hr : ∀ s, PathsTo.start c (r s) = f ⟨s.1, sphere_subset_closedBall s.2⟩) :
    ∃ r' : C(closedBall (0 : Fin k → ℝ) 1, PathsTo c), (∀ x, PathsTo.start c (r' x) = f x) ∧
      ∀ s : sphere (0 : Fin k → ℝ) 1, r' ⟨s.1, sphere_subset_closedBall s.2⟩ = r s := by
  classical
  -- the disc extended along the paths
  obtain ⟨gg, hgg_in, hgg_out⟩ := exists_extended_disc c f r hr
  have hgg : Continuous gg := gg.continuous
  let g : C(closedBall (0 : Fin k → ℝ) 1, B) :=
    ⟨fun x => gg ((2 : ℝ) • x.1), hgg.comp (continuous_subtype_val.const_smul (2 : ℝ))⟩
  let a : C(sphere (0 : Fin k → ℝ) 1, A) :=
    ⟨fun s => (r s).1.1, continuous_fst.comp (continuous_subtype_val.comp r.continuous)⟩
  have hga : ∀ s, c (a s) = g ⟨s.1, sphere_subset_closedBall s.2⟩ := fun s => by
    have hs : ‖s.1‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    have h2 : ‖(2 : ℝ) • s.1‖ = 2 := by rw [norm_smul, hs]; norm_num
    have hle : 1 ≤ ‖(2 : ℝ) • s.1‖ := by rw [h2]; exact one_le_two
    have e : (⟨(radial ((2 : ℝ) • s.1)).1, radial_mem_sphere hle⟩ :
        sphere (0 : Fin k → ℝ) 1) = s := by
      refine Subtype.ext ?_
      show (max 1 ‖(2 : ℝ) • s.1‖)⁻¹ • (2 : ℝ) • s.1 = s.1
      rw [h2, max_eq_right one_le_two, smul_smul]
      norm_num
    show c (r s).1.1 = gg ((2 : ℝ) • s.1)
    rw [hgg_out _ hle, e, h2, show (2 : ℝ) - 1 = 1 by norm_num, Set.projIcc_right]
    exact (r s).2.symm
  obtain ⟨L, K, hK₀, hK₁, hL, hK⟩ := exists_disc_lift_upToHomotopy c hc g a hga
  obtain ⟨Γ, hend, hzero, hsph⟩ := exists_stacked_deformation c gg L K hK₀ hK₁ fun s t =>
    (hK s t).trans (congrArg c (hL s)).symm
  refine ⟨⟨fun x => ⟨(L (radial ((2 : ℝ) • x.1)), Γ.curry x), hend x⟩, Continuous.subtype_mk
    ((L.continuous.comp (continuous_radial.comp
      (continuous_subtype_val.const_smul (2 : ℝ)))).prodMk Γ.curry.continuous) _⟩,
    fun x => ?_, fun s => ?_⟩
  · have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    show Γ (x, 0) = f x
    rw [hzero, hgg_in x.1 hx]
    exact congrArg f (Subtype.ext (radial_val_of_le hx))
  · have hrad : radial ((2 : ℝ) • s.1) = ⟨s.1, sphere_subset_closedBall s.2⟩ := by
      refine Subtype.ext ?_
      have h := radial_smul_of_mem_sphere s.2 zero_le_one
      norm_num at h
      exact h
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
    · show L (radial ((2 : ℝ) • s.1)) = (r s).1.1
      rw [hrad, hL]
      rfl
    · show Γ (⟨s.1, sphere_subset_closedBall s.2⟩, t) = (r s).1.2 t
      have hn : ‖(1 + t.1) • s.1‖ = 1 + t.1 := by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 s.2, mul_one,
          Real.norm_of_nonneg (by linarith [t.2.1])]
      have hle : 1 ≤ ‖(1 + t.1) • s.1‖ := by rw [hn]; linarith [t.2.1]
      have e : (⟨(radial ((1 + t.1) • s.1)).1, radial_mem_sphere hle⟩ :
          sphere (0 : Fin k → ℝ) 1) = s := Subtype.ext (radial_smul_of_mem_sphere s.2 t.2.1)
      rw [hsph, hgg_out _ hle, e, hn, add_sub_cancel_left, Set.projIcc_val]

/-- **The path fibration of a weak equivalence lifts against boundaries of simplices.** -/
theorem hasLiftingProperty_start (c : C(A, B))
    (hc : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom c))) (k : ℕ) :
    HasLiftingProperty (SSet.boundary k).ι (TopCat.toSSet.map (TopCat.ofHom (PathsTo.start c))) :=
  hasLiftingProperty_boundary_of_disc_lift _ (fun _ f r hr => exists_start_disc_lift c hc f r hr) k

end CobordismLurie.TopEq
