/-
Homeomorphisms of labelled complexes are made standard on the edges without walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.EdgeStar
import Canon.Lemmas.DefectTQFT.Bord.LineCircle
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.Manifold3.AxisGerm.Proofs.Straightening
import Canon.Lemmas.Topology.CylinderIsotopy

/-!
# Edges without walls

An isotopy that keeps the labels makes a homeomorphism of labelled complexes of dimension three
linear on an edge that meets no wall, and the cone on a piecewise linear map near its midpoint.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isotopy_isStandardAt`: the isotopy.
-/

open Set Topology Function Metric DecompositionSpace
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT

/-- The middle of a solid cylinder. -/
def cylinderMiddle : closedBall (0 : ℂ) 1 × I :=
  (⟨0, mem_closedBall_self zero_le_one⟩, ⟨1 / 2, by norm_num, by norm_num⟩)

theorem cylinderMiddle_mem : cylinderMiddle ∈ cylinderInterior :=
  ⟨by simp [cylinderMiddle], fun h => by simpa [cylinderMiddle] using congrArg Subtype.val h,
    fun h => by simpa [cylinderMiddle] using congrArg Subtype.val h⟩

/-- **Embeddings of solid cylinders that keep the axis** are straightened on the axis, and near its
middle up to a reflection. -/
theorem exists_cylinder_isotopy {U : Set (closedBall (0 : ℂ) 1 × I)} (hU : IsOpen U)
    {f : closedBall (0 : ℂ) 1 × I → closedBall (0 : ℂ) 1 × I} (hf : ContinuousOn f U)
    (hi : InjOn f U) (μ : I ≃o I) (hmid : cylinderMiddle ∈ U)
    (hax : ∀ w ∈ U, (w.1 : ℂ) = 0 → ((f w).1 : ℂ) = 0 ∧ μ (f w).2 = w.2) :
    ∃ Φ : SupportedIsotopy _ cylinderInterior, (∀ t w, ((Φ.slice t w).1 : ℂ) = 0 ↔ (w.1 : ℂ) = 0) ∧
      (∀ w, (w.1 : ℂ) = 0 → (Φ.slice 1 w).2 = μ w.2) ∧
      ∃ κ : ℂ ≃ₗᵢ[ℝ] ℂ, (κ = .refl ℝ ℂ ∨ κ = Complex.conjLIE) ∧
        ∀ᶠ w in 𝓝 cylinderMiddle,
          ((Φ.slice 1 (f w)).1 : ℂ) = κ w.1 ∧ (Φ.slice 1 (f w)).2 = w.2 := by
  obtain ⟨Φ, hΦ, hΦμ⟩ := exists_axis_isotopy μ
  let j (w : closedBall (0 : ℂ) 1 × I) : ℂ × ℝ := (w.1, w.2 - 1 / 2)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap
    ((Homeomorph.subRight (1 / 2 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal)
  -- the interior of the cylinder, where the embedding is read in space
  have hO : IsOpen cylinderInterior := (isOpen_lt
    (f := fun w : closedBall (0 : ℂ) 1 × I => ‖(w.1 : ℂ)‖) (by fun_prop) continuous_const).inter
    ((isClosed_singleton.isOpen_compl.preimage continuous_snd).inter
      (isClosed_singleton.isOpen_compl.preimage continuous_snd))
  have hjO : ∀ V ⊆ cylinderInterior, IsOpen V → IsOpen (j '' V) := fun V hVO hV => by
    obtain ⟨V', hV', rfl⟩ := hj.isInducing.isOpen_iff.1 hV
    have h : j '' (j ⁻¹' V') = V' ∩ {p | ‖p.1‖ < 1 ∧ -1 / 2 < p.2 ∧ p.2 < 1 / 2} := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨h1, h2, h3⟩ := hVO hw
        have h4 := w.2.2.1.lt_of_ne' fun h => h2 (Subtype.ext h)
        have h5 := w.2.2.2.lt_of_ne fun h => h3 (Subtype.ext h)
        exact ⟨hw, h1, by simp only [j]; linarith, by simp only [j]; linarith⟩
      · rintro ⟨hp, h1, h2, h3⟩
        have e : j (⟨p.1, mem_closedBall_zero_iff.2 h1.le⟩,
          ⟨p.2 + 1 / 2, by linarith, by linarith⟩) = p := Prod.ext rfl (add_sub_cancel_right _ _)
        exact ⟨_, mem_preimage.2 (e.symm ▸ hp), e⟩
    rw [h]
    exact hV'.inter ((isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))
  let F : ℂ × ℝ → ℂ × ℝ := extend j (fun w => j (Φ.slice 1 (f w))) id
  have hF : ∀ w, F (j w) = j (Φ.slice 1 (f w)) := hj.injective.extend_apply _ _
  have hnhds : ∀ w ∈ cylinderInterior, Filter.map j (𝓝 w) = 𝓝 (j w) := fun w hw =>
    hj.isInducing.map_nhds_of_mem w (Filter.mem_of_superset
      ((hjO _ subset_rfl hO).mem_nhds (mem_image_of_mem j hw)) (image_subset_range _ _))
  have hjm : j cylinderMiddle = 0 := Prod.ext rfl (sub_self _)
  obtain ⟨Ψ, hΨ, hΨ'⟩ := Manifold3.exists_isotopy_straighten_axis (h := F)
    (hjm ▸ (hjO (U ∩ cylinderInterior) inter_subset_right (hU.inter hO)).mem_nhds
      (mem_image_of_mem j ⟨hmid, cylinderMiddle_mem⟩)) (by
      rintro _ ⟨w, hw, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h : ContinuousAt (F ∘ j) w :=
        ((hj.continuous.comp (Φ.slice 1).continuous).continuousAt.comp
          (hf.continuousAt (hU.mem_nhds hw.1))).congr (.of_forall fun w => (hF w).symm)
      rw [ContinuousAt, ← hnhds w hw.2, Filter.tendsto_map'_iff]
      exact h) (by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
      rw [hF, hF] at h
      rw [hi hw.1 hw'.1 ((Φ.slice 1).injective (hj.injective h))]) (by
      rintro x ⟨w, hw, h⟩
      have h0 : (w.1 : ℂ) = 0 := congrArg Prod.fst h
      obtain ⟨h1, h2⟩ := hax w hw.1 h0
      rw [← h, hF]
      refine Prod.ext ?_ (congrArg (fun s : I => (s : ℝ) - 1 / 2) ((hΦμ _ h1).trans h2))
      rw [show (j (Φ.slice 1 (f w))).1 = ((f w).1 : ℂ) from congrArg Subtype.val (hΦ 1 _), h1]
      exact h0.symm)
    (hjm ▸ (hjO cylinderInterior subset_rfl hO).mem_nhds (mem_image_of_mem j cylinderMiddle_mem))
  obtain ⟨Θ, hΘ⟩ := exists_restrict_isotopy hj subset_rfl Ψ
  have hΘ0 (t w) (hw : (w.1 : ℂ) = 0) : Θ.slice t w = w := hj.injective <| by
    rw [hΘ, show j w = (0, (w.2 : ℝ) - 1 / 2) from Prod.ext hw rfl, hΨ]
  refine ⟨Φ.trans Θ, fun t w => ?_, fun w hw => ?_, ?_⟩
  · have h : ((Φ.slice t w).1 : ℂ) = w.1 := congrArg Subtype.val (hΦ t w)
    rw [Φ.trans_slice, ← h]
    refine ⟨fun h0 => ?_, fun h0 => by rw [hΘ0 t _ h0, h0]⟩
    rwa [(Θ.slice t).injective (hΘ0 t _ h0)] at h0
  · rw [Φ.trans_slice, hΘ0 1 _ ((congrArg Subtype.val (hΦ 1 w)).trans hw), hΦμ w hw]
  · obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℂ ≃ₗᵢ[ℝ] ℂ, (κ = .refl ℝ ℂ ∨ κ = Complex.conjLIE) ∧
        ∀ᶠ p in 𝓝 0, Ψ.slice 1 (F p) = (κ p.1, p.2) :=
      hΨ'.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [(hj.continuous.continuousAt (x := cylinderMiddle)).eventually (hjm ▸ hκ')]
      with w hw
    rw [hF, ← hΘ, ← Φ.trans_slice] at hw
    exact ⟨congrArg Prod.fst hw, Subtype.ext (sub_left_injective (congrArg Prod.snd hw))⟩

namespace StratifiedComplex

variable {D : DefectData.{u} 3}

/-- A homeomorphism that takes a vertex to a vertex takes lines out of it to lines out of it. -/
theorem nonempty_link_map {P Q : StratifiedComplex D.Label 0} (h : P.Space ≃ₜ Q.Space) {a a' : ℕ}
    (ha : ∀ x : P.Space, x.1 = Pi.single a 1 → (h x).1 = Pi.single a' 1) :
    Nonempty ((P.link a).Space → (Q.link a').Space) := by
  rcases isEmpty_or_nonempty (P.link a).Space with _ | ⟨⟨z⟩⟩
  · exact ⟨isEmptyElim⟩
  have hz : (h (rayPoint z 0)).1 = Pi.single a' 1 := ha _ (ray_zero _ _)
  have hc : Continuous fun t : I => (h (rayPoint z t)).1 a' :=
    (continuous_apply a').comp (continuous_subtype_val.comp
      (h.continuous.comp (continuous_rayPoint.comp (Continuous.prodMk_right z))))
  have h0 : ∀ᶠ t : I in 𝓝[>] 0, 0 < (h (rayPoint z t)).1 a' :=
    (hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (by simp [hz]))).filter_mono
      nhdsWithin_le_nhds
  have := nhdsGT_neBot_of_exists_gt (⟨1, one_pos⟩ : ∃ t : I, 0 < t)
  obtain ⟨t, ht, h1⟩ := (h0.and self_mem_nhdsWithin).exists
  obtain ⟨k, -⟩ := exists_rayPoint_eq _ ht fun h2 => h1.ne' (rayPoint_eq_iff.1 (h.injective
    (Subtype.ext ((val_eq_single_of_apply_eq_one h2).trans hz.symm)))).1
  exact ⟨fun _ => k⟩

/-- **Bare edges are made standard**: an isotopy that keeps the labels and rests away from the edge
makes a homeomorphism linear on a bare edge and a cone near its midpoint. -/
theorem exists_isotopy_isStandardAt {P Q : StratifiedComplex D.Label 0} (h : P.Space ≃ₜ Q.Space)
    (hl : ∀ x, Q.labelAt (h x) = P.labelAt x) {a b a' b' : ℕ} (hab : a ≠ b)
    (ha : ∀ x : P.Space, x.1 = Pi.single a 1 → (h x).1 = Pi.single a' 1)
    (hb : ∀ x : P.Space, x.1 = Pi.single b 1 → (h x).1 = Pi.single b' 1)
    (hbare : ∀ x : P.Space, P.support x.1 = {a, b} →
      P.IsBareAt x ∧ Q.support (h x).1 = {a', b'})
    (hmod : ∀ v ∈ ({a, b} : Set ℕ), IsModelledAt D.adjacency P v)
    (hmod' : ∀ v ∈ ({a', b'} : Set ℕ), IsModelledAt D.adjacency Q v) :
    ∃ Φ : SupportedIsotopy Q.Space {y | 3 / 4 < y.1 a' + y.1 b' ∧ y.1 a' ≠ 0 ∧ y.1 b' ≠ 0},
      (∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) ∧
      IsStandardAt (fun x => Φ.slice 1 (h x)) a b a' b' ∧
      IsStandardAt (fun x => Φ.slice 1 (h x)) b a b' a' := by
  by_cases hf : {a, b} ∈ P.faces
  swap
  · -- there is no edge
    have hno (a b : ℕ) (hf : {a, b} ∉ P.faces) (z : (P.link a).Space) : z.1 ≠ Pi.single b 1 := by
      intro hz
      have h1 : (P.link a).support z.1 = {b} := by
        ext k
        rw [← ne_zero_iff_mem_support, hz, Finset.mem_singleton]
        by_cases hk : k = b <;> simp [hk]
      exact hf (h1 ▸ (mem_faces_link.1 z.2.2.2.1).2.2)
    obtain ⟨φ⟩ := nonempty_link_map h ha
    obtain ⟨φ'⟩ := nonempty_link_map h hb
    exact ⟨.refl, fun t y => rfl, ⟨φ, fun z hz => absurd hz (hno a b hf z)⟩,
      ⟨φ', fun z hz => absurd hz (hno b a (Finset.pair_comm a b ▸ hf) z)⟩⟩
  -- the links of the two edges are circles
  obtain ⟨x₀, hx₀⟩ := exists_support_eq hf
  obtain ⟨⟨⟨i, y⟩, hy, hi, hwall⟩, hx₀'⟩ := hbare x₀ hx₀
  obtain rfl : i = 1 := Fin.ext hi
  have hf' : {a', b'} ∈ Q.faces := hx₀' ▸ (h x₀).2.2.2.1
  have hcircle {P : StratifiedComplex D.Label 0} {a b : ℕ} (hab : a ≠ b) (hf : {a, b} ∈ P.faces)
      (hm : IsModelledAt D.adjacency P a) (hy : P.label {a, b} = some ⟨1, y⟩) :
      IsDefectSphere D.adjacency (i := 1) ((P.link a).link b) := by
    have hb : {b} ∈ (P.link a).faces :=
      mem_faces_link.2 ⟨by simpa using hab, Finset.singleton_nonempty b, hf⟩
    exact isDefectSphere_link_line (FurtherTheory.PointDefects.isModelledAt_link hm hb)
      ((label_link_of_mem hb).trans hy)
  have hS := hcircle hab hf (hmod a (by simp)) (hx₀ ▸ hy)
  have hy' : Q.label {a', b'} = some ⟨1, y⟩ := by rw [← hx₀', ← labelAt, hl, hy]
  -- the ends of the edge
  obtain ⟨z₀⟩ : Nonempty ((P.link a).link b).Space := by
    obtain ⟨β, -, ⟨-, -, hβ⟩, -⟩ := exists_angles hS hS
    obtain ⟨z, -⟩ := hβ.superset (mem_sphere_zero_iff_norm.2 (norm_one (α := ℂ)))
    exact ⟨z⟩
  have h0 (a b : ℕ) (z) : edgeRay a b 0 0 z = Pi.single a 1 := by simp [edgeRay]
  have h1 (a b : ℕ) (z) : edgeRay a b 1 0 z = Pi.single b 1 := by simp [edgeRay]
  have hr (a b : ℕ) (s : ℝ) (z) : edgeRay a b s 0 z = edgeRay a b s 0 0 := by simp [edgeRay]
  have hab' : a' ≠ b' := by
    rintro rfl
    have e := h.injective (Subtype.ext
      ((ha ⟨_, edgeRay_mem_points z₀ (by simp) (by simp)⟩ (h0 a b _)).trans
        (hb ⟨_, edgeRay_mem_points z₀ (by simp) (by simp)⟩ (h1 a b _)).symm))
    have := congrFun (congrArg Subtype.val e) a
    simp [h0, h1, hab] at this
  have hS' := hcircle hab' hf' (hmod' a' (by simp)) hy'
  obtain ⟨α, α', ⟨hα, hαi, hαr⟩, ⟨hα', hαi', hαr'⟩, hψ⟩ := exists_angles hS hS'
  obtain ⟨e, he, hei, heq, -⟩ := exists_edgeCylinder hα hαi hαr hab
  obtain ⟨e', he', hei', heq', hO⟩ := exists_edgeCylinder hα' hαi' hαr' hab'
  -- the homeomorphism on the edge
  let ax (s : I) : closedBall (0 : ℂ) 1 × I := (⟨0, mem_closedBall_self zero_le_one⟩, s)
  have hax : Continuous ax := by fun_prop
  have hax0 {w : closedBall (0 : ℂ) 1 × I} (hw : (w.1 : ℂ) = 0) : w = ax w.2 :=
    Prod.ext (Subtype.ext hw) rfl
  obtain ⟨z₀'⟩ : Nonempty ((Q.link a').link b').Space := by
    obtain ⟨z, -⟩ := hαr'.superset (mem_sphere_zero_iff_norm.2 (norm_one (α := ℂ)))
    exact ⟨z⟩
  have hes (s : I) : (e (ax s)).1 = edgeRay a b s 0 0 :=
    (heq z₀ 0 (ax s) (zero_smul _ _).symm).trans (by simp [hr, ax])
  have hes' (s : I) : (e' (ax s)).1 = edgeRay a' b' s 0 0 :=
    (heq' z₀' 0 (ax s) (zero_smul _ _).symm).trans (by simp [hr, ax])
  have hend : h (e (ax 0)) = e' (ax 0) := Subtype.ext <|
    (ha _ ((hes 0).trans (h0 a b 0))).trans ((hes' 0).trans (h0 a' b' 0)).symm
  have hend' : h (e (ax 1)) = e' (ax 1) := Subtype.ext <|
    (hb _ ((hes 1).trans (h1 a b 0))).trans ((hes' 1).trans (h1 a' b' 0)).symm
  obtain ⟨μ, hμ⟩ := exists_orderIso_of_forall_mem_range (γ := fun s => h (e (ax s)))
    (γ' := fun s => e' (ax s)) (h.continuous.comp (he.comp hax))
    (h.injective.comp (hei.comp fun s s' h => congrArg Prod.snd h)) (he'.comp hax)
    (hei'.comp fun s s' h => congrArg Prod.snd h) hend hend' fun s => by
      by_cases hs0 : s = 0
      · exact ⟨0, by rw [hs0, hend]⟩
      by_cases hs1 : s = 1
      · exact ⟨1, by rw [hs1, hend']⟩
      · obtain ⟨s', hs'⟩ := exists_eq_edgeRay_of_support hab' _ (hbare (e (ax s))
          (support_of_eq_edgeRay hab ⟨unitInterval.pos_iff_ne_zero.2 hs0,
            unitInterval.lt_one_iff_ne_one.2 hs1⟩ _ (hes s))).2
        exact ⟨s', Subtype.ext ((hes' s').trans hs'.symm)⟩
  have hopen : IsOpen {y : Q.Space | 3 / 4 < y.1 a' + y.1 b' ∧ y.1 a' ≠ 0 ∧ y.1 b' ≠ 0} := by
    have hc (k : ℕ) : Continuous fun y : Q.Space => y.1 k :=
      (continuous_apply k).comp continuous_subtype_val
    exact (isOpen_lt continuous_const ((hc a').add (hc b'))).inter
      ((isOpen_ne.preimage (hc a')).inter (isOpen_ne.preimage (hc b')))
  -- the homeomorphism read in the two solid cylinders
  have : Nonempty (closedBall (0 : ℂ) 1 × I) := ⟨ax 0⟩
  let U : Set (closedBall (0 : ℂ) 1 × I) := {w | h (e w) ∈ e' '' cylinderInterior}
  let f := invFun e' ∘ h ∘ e
  have hf {w} (hw : w ∈ U) : e' (f w) = h (e w) := invFun_eq (image_subset_range _ _ hw)
  have hU : IsOpen U := (hO ▸ hopen).preimage (h.continuous.comp he)
  have hfc : ContinuousOn f U := (he'.isClosedEmbedding hei').isInducing.continuousOn_iff.2
    ((h.continuous.comp he).continuousOn.congr fun w hw => hf hw)
  have hfi : InjOn f U := fun w hw w' hw' h' => hei (h.injective (by rw [← hf hw, h', hf hw']))
  have hμm : h (e cylinderMiddle) = e' (ax (μ.symm cylinderMiddle.2)) := by
    rw [← hμ, μ.apply_symm_apply]
    rfl
  have hm : cylinderMiddle.2 ≠ 0 ∧ cylinderMiddle.2 ≠ 1 := by
    constructor <;> refine fun h => ?_ <;> have := congrArg Subtype.val h <;>
      norm_num [cylinderMiddle] at this
  have hm' : μ.symm cylinderMiddle.2 ≠ 0 ∧ μ.symm cylinderMiddle.2 ≠ 1 :=
    ⟨fun h => hm.1 ((μ.symm_apply_eq.1 h).trans μ.map_bot),
      fun h => hm.2 ((μ.symm_apply_eq.1 h).trans μ.map_top)⟩
  have hmid : cylinderMiddle ∈ U := ⟨_, ⟨by simp [ax], hm'⟩, hμm.symm⟩
  obtain ⟨Φ, hΦ, hΦμ, κ, hκ, hΦκ⟩ := exists_cylinder_isotopy hU hfc hfi μ hmid fun w hw hw0 => by
    have hw' : f w = ax (μ.symm w.2) := hei' (by
      rw [hf hw, ← hμ, OrderIso.apply_symm_apply, ← hax0 hw0])
    exact ⟨by rw [hw'], by rw [hw']; exact μ.apply_symm_apply _⟩
  obtain ⟨Ψ, hΨ, -⟩ := SupportedIsotopy.exists_glue (ι := Unit) (e := fun _ => e')
    (fun _ => he') (fun _ => hei') (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => hO ▸ hopen) (fun _ => Φ) (fun _ => hO.le)
  -- there are no walls at the edge
  have hlab {w : closedBall (0 : ℂ) 1 × I} (hw : w ∈ cylinderInterior) (hw0 : (w.1 : ℂ) ≠ 0) z
      (r : I) (hz : (w.1 : ℂ) = (r : ℝ) • α' z) :
      Q.labelAt (e' w) = ((Q.link a').link b').labelAt z := by
    have hr0 : (r : ℝ) ≠ 0 := fun h => hw0 (by rw [hz, h, zero_smul])
    exact labelAt_edgeRay z ⟨unitInterval.pos_iff_ne_zero.2 hw.2.1,
      unitInterval.lt_one_iff_ne_one.2 hw.2.2⟩ ⟨by linarith [r.2.1.lt_of_ne' hr0],
        by linarith [r.2.2]⟩ _ (heq' z r w hz)
  have hwall' : ∀ s z, ((Q.link a').link b').label s = some z → (z.1 : ℕ) ≠ 2 := fun s z hz h2 => by
    obtain ⟨k, rfl⟩ := exists_support_eq (mem_faces.2 (Option.isSome_of_mem hz))
    have hk (r : I) : ‖(r : ℝ) • α' k‖ = r := by
      have hk : ‖α' k‖ = 1 := mem_sphere_zero_iff_norm.1 (hαr' ▸ mem_range_self k)
      rw [norm_smul, hk, mul_one, Real.norm_of_nonneg r.2.1]
    let w (r : I) : closedBall (0 : ℂ) 1 × I :=
      (⟨(r : ℝ) • α' k, mem_closedBall_zero_iff.2 ((hk r).trans_le r.2.2)⟩,
        μ.symm cylinderMiddle.2)
    have hw : Continuous w := by fun_prop
    have hw0 : h.symm (e' (w 0)) = e cylinderMiddle := by
      rw [h.symm_apply_eq, hμm]
      exact congrArg e' (Prod.ext (Subtype.ext (zero_smul ℝ _)) rfl)
    have hc (v : ℕ) (hv : (e cylinderMiddle).1 v ≠ 0) :
        ∀ᶠ r : I in 𝓝[>] 0, (h.symm (e' (w r))).1 v ≠ 0 := by
      have : Continuous fun r => (h.symm (e' (w r))).1 v :=
        (continuous_apply v).comp (continuous_subtype_val.comp
          (h.symm.continuous.comp (he'.comp hw)))
      exact (this.continuousAt.eventually_ne (by rwa [hw0])).filter_mono nhdsWithin_le_nhds
    have hsup : P.support (e cylinderMiddle).1 = {a, b} := support_of_eq_edgeRay hab
      ⟨unitInterval.pos_iff_ne_zero.2 hm.1, unitInterval.lt_one_iff_ne_one.2 hm.2⟩ _ (hes _)
    have := nhdsGT_neBot_of_exists_gt (⟨1, one_pos⟩ : ∃ t : I, 0 < t)
    obtain ⟨r, ⟨hra, hrb⟩, hr⟩ := (((hc a ((ne_zero_iff_mem_support _ _).2 (by
      simp [hsup]))).and (hc b ((ne_zero_iff_mem_support _ _).2 (by simp [hsup])))).and
        (Ioo_mem_nhdsGT (show (0 : I) < 1 from one_pos))).exists
    have hr0 : (r : ℝ) ≠ 0 := (show (0 : ℝ) < r from hr.1).ne'
    refine hwall (P.support (h.symm (e' (w r))).1) z ?_ ?_ h2
    · rw [hx₀, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(ne_zero_iff_mem_support _ _).1 hra, (ne_zero_iff_mem_support _ _).1 hrb⟩
    · rw [← labelAt, ← hl, h.apply_symm_apply, ← hz]
      exact hlab ⟨(hk r).trans_lt hr.2, hm'⟩ (norm_ne_zero_iff.1 ((hk r).trans_ne hr0)) k r rfl
  obtain ⟨x, hx⟩ := exists_label_eq hS' hwall'
  refine ⟨Ψ, fun t y => ?_, ?_⟩
  · by_cases hy : y ∈ {y : Q.Space | 3 / 4 < y.1 a' + y.1 b' ∧ y.1 a' ≠ 0 ∧ y.1 b' ≠ 0}
    swap
    · rw [Ψ.slice_of_notMem t hy]
    rw [← hO] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hw' : Φ.slice t w ∈ cylinderInterior := by
      by_contra hn
      exact hn (by rwa [(Φ.slice t).injective (Φ.slice_of_notMem t hn)])
    rw [hΨ () t w]
    by_cases hw0 : (w.1 : ℂ) = 0
    · have key {w} (hw : w ∈ cylinderInterior) (hw0 : (w.1 : ℂ) = 0) :
          Q.labelAt (e' w) = some ⟨1, y⟩ := by
        rw [hax0 hw0, labelAt, support_of_eq_edgeRay hab' ⟨unitInterval.pos_iff_ne_zero.2 hw.2.1,
          unitInterval.lt_one_iff_ne_one.2 hw.2.2⟩ _ (hes' _), hy']
      rw [key hw' ((hΦ t w).2 hw0), key hw hw0]
    · have key {w} (hw : w ∈ cylinderInterior) (hw0 : (w.1 : ℂ) ≠ 0) :
          Q.labelAt (e' w) = some x := by
        obtain ⟨z, r, -, hz⟩ := exists_smul_eq hαr' w.1
        exact (hlab hw hw0 z r hz).trans (hx _ z.2.2.2.1)
      rw [key hw' (mt (hΦ t w).1 hw0), key hw hw0]
  · obtain ⟨ψ, A, hψA, hψα⟩ := hψ κ hκ
    have : Nonempty ((P.link a).link b).Space := ⟨z₀⟩
    refine isStandardAt_and_isStandardAt ψ hψA (fun s x hx => ?_) ?_
    · obtain rfl : x = e (ax s) := Subtype.ext (hx.trans (hes s).symm)
      have hs : h (e (ax s)) = e' (ax (μ.symm s)) := by rw [← hμ, μ.apply_symm_apply]
      rw [hs, hΨ () 1, hax0 ((hΦ 1 _).2 rfl), hΦμ _ rfl]
      exact (hes' _).trans (congrArg (fun s : I => edgeRay a' b' s 0 0) (μ.apply_symm_apply s))
    · obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (hΦκ.and (hU.mem_nhds hmid))
      filter_upwards [ball_mem_nhds (1 / 2, 0) (lt_min (div_pos hε four_pos)
        (show (0 : ℝ) < 1 / 4 by norm_num))] with q hq hq0 z x hx
      rw [mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, Real.dist_eq, Real.dist_eq,
        sub_zero, abs_of_nonneg hq0] at hq
      obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hq
      have h3' := abs_lt.1 h3
      let r : I := ⟨4 * q.2, by linarith, by linarith⟩
      have hr' : ‖(r : ℝ) • α z‖ = r := by
        have hz : ‖α z‖ = 1 := mem_sphere_zero_iff_norm.1 (hαr ▸ mem_range_self z)
        rw [norm_smul, hz, mul_one, Real.norm_of_nonneg r.2.1]
      let w : closedBall (0 : ℂ) 1 × I := (⟨(r : ℝ) • α z, mem_closedBall_zero_iff.2
        (hr'.trans_le r.2.2)⟩, ⟨q.1, by linarith, by linarith⟩)
      have hr4 : (r : ℝ) / 4 = q.2 := mul_div_cancel_left₀ _ four_ne_zero
      obtain rfl : x = e w := Subtype.ext (hx.trans (by rw [heq z r w rfl, hr4]))
      obtain ⟨⟨h6, h7⟩, h8⟩ := H (y := w) (by
        rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq]
        refine ⟨?_, ?_⟩
        · change dist ((r : ℝ) • α z) 0 < ε
          rw [dist_zero_right, hr']
          simp only [r]
          linarith
        · change dist q.1 (1 / 2) < ε
          rw [Real.dist_eq]
          linarith)
      rw [← hf h8, hΨ () 1, heq' (ψ z) r _ (by rw [h6, hψα, ← map_smul]), h7, hr4]

end StratifiedComplex

end DefectTQFT
