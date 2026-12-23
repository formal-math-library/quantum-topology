/-
The fundamental group of a set with an open solid torus taken out.
-/
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.SolidTori
import Canon.Lemmas.LowDimensionalTopology.Tower.SphereExterior
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Filling a drilled solid torus

A set with an open solid torus inside it retracts, off the core of the torus, onto what is left
after drilling along the radii of the discs.  So the drilled set carries the fundamental group of
the whole, and a homomorphism that kills the loops of the torus of the tube extends to the whole.

## Main results

* `LowDimensionalTopology.Tower.surjective_and_exists_monoidHom_of_drilled`.
-/

open Set Topology Function
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath mapOfEq fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Drilling an open solid torus out of the interior** keeps the fundamental group onto that of
the whole, and a homomorphism that kills the loops of the new torus extends. -/
theorem surjective_and_exists_monoidHom_of_drilled {Z : Set (EuclideanSpace ℝ (Fin 3))}
    {τ : SolidTori 1} (hτ : closure τ.openSet ⊆ interior Z)
    [PathConnectedSpace ↥(Z \ τ.openSet)] (x : ↥(Z \ τ.openSet)) :
    Surjective (FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(Z \ τ.openSet), Z)) x) ∧
    ∀ {H : Type} [Group H] (f : FundamentalGroup ↥(Z \ τ.openSet) x →* H),
      (∀ (z : ↥(Z \ τ.openSet)) (p : Path z x) (l : Path z z),
        (∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier τ.openSet) →
          f (fundamentalGroupMulEquivOfPath p (fromPath (qmk l))) = 1) →
      ∃ F : FundamentalGroup Z (Set.inclusion sdiff_subset x) →* H, ∀ v, F (FundamentalGroup.map
        (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(Z \ τ.openSet), Z)) x v) =
          f v := by
  set m := τ.map 0
  have hm : IsOpenEmbedding m := τ.isOpenEmbedding 0
  have hop : ∀ {q}, m q ∈ τ.openSet ↔ ‖q.2‖ < 1 := τ.map_mem_openSet_iff
  have hmem : ∀ {z}, z ∈ closure τ.openSet ↔ ∃ q, ‖q.2‖ ≤ 1 ∧ m q = z := fun {z} => by
    simp only [τ.closure_openSet, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
      mem_closedBall_zero_iff, Fin.exists_fin_one, m]
  have hZ : ∀ {q}, ‖q.2‖ ≤ 1 → m q ∈ Z := fun hq =>
    interior_subset (hτ (hmem.2 ⟨_, hq, rfl⟩))
  -- the push along the radii
  let fac : ℝ → ℂ → ℝ := fun s w => (1 - s) + s * (max 1 ‖w‖ / ‖w‖)
  let G : ℝ → Circle × ℂ → Circle × ℂ := fun s q => (q.1, fac s q.2 • q.2)
  let push : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun s => extend m (fun q => m (G s q)) id
  have hpon : ∀ s q, push s (m q) = m (G s q) := fun s q => hm.injective.extend_apply _ _ q
  have hnorm : ∀ (s : I) (w : ℂ), w ≠ 0 →
      ‖fac s w • w‖ = (1 - s) * ‖w‖ + s * max 1 ‖w‖ := fun s w hw => by
    have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 s.2.2)
      (mul_nonneg s.2.1 (div_nonneg (le_max_of_le_left zero_le_one) hp.le)))]
    field_simp
  have hfix : ∀ (s : ℝ) {z}, z ∉ τ.openSet → push s z = z := fun s z hz => by
    by_cases h : z ∈ range m
    · obtain ⟨q, rfl⟩ := h
      have hq : 1 ≤ ‖q.2‖ := not_lt.1 fun h' => hz (hop.2 h')
      rw [hpon]
      have : fac s q.2 = 1 := by
        simp only [fac, max_eq_right hq, div_self (by linarith : ‖q.2‖ ≠ 0)]
        ring
      simp [G, this]
    · exact extend_apply' _ _ z h
  let core : Set (EuclideanSpace ℝ (Fin 3)) := m '' (univ ×ˢ {0})
  have hcore : core ⊆ τ.openSet := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact hop.2 (by rw [show q.2 = 0 from hq, norm_zero]; exact one_pos)
  have hncore : ∀ {q}, m q ∉ core ↔ q.2 ≠ 0 := fun {q} =>
    ⟨fun h hq => h ⟨q, ⟨mem_univ _, hq⟩, rfl⟩, fun h ⟨p, hp, hpq⟩ =>
      h (hm.injective hpq ▸ hp.2)⟩
  let U : Set Z := (Subtype.val ⁻¹' core)ᶜ
  have hcorec : IsClosed core :=
    ((isCompact_univ.prod isCompact_singleton).image hm.continuous).isClosed
  have hUo : IsOpen U := (hcorec.preimage continuous_subtype_val).isOpen_compl
  have hcont : Continuous fun p : I × U => push p.1 (p.2 : Z) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hv : Continuous fun p : I × U => ((p.2 : Z) : EuclideanSpace ℝ (Fin 3)) := by fun_prop
    by_cases h : ((p.2 : Z) : EuclideanSpace ℝ (Fin 3)) ∈ range m
    · obtain ⟨q, hq⟩ := h
      have hq0 : q.2 ≠ 0 := hncore.1 fun hc => p.2.2 (show _ ∈ core from hq ▸ hc)
      have : Nonempty (Circle × ℂ) := ⟨q⟩
      let inv := (hm.toOpenPartialHomeomorph m).symm
      have hi : ContinuousAt (fun p : I × U => inv (p.2 : Z)) p :=
        ContinuousAt.comp' (inv.continuousAt (by
          rw [OpenPartialHomeomorph.symm_source, hm.toOpenPartialHomeomorph_target]
          exact ⟨q, hq⟩)) hv.continuousAt
      have hiq : inv (p.2 : Z) = q := hq ▸ hm.toOpenPartialHomeomorph_left_inv
      have hG : ContinuousAt (fun a : ℝ × (Circle × ℂ) => m (G a.1 a.2)) ((p.1 : ℝ), q) := by
        refine hm.continuous.continuousAt.comp' ?_
        have : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.2 hq0
        fun_prop (disch := assumption)
      refine (ContinuousAt.comp_of_eq (g := fun a : ℝ × (Circle × ℂ) => m (G a.1 a.2)) hG
        ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk hi)
        (by rw [hiq]; rfl)).congr ?_
      filter_upwards [hv.continuousAt (hm.isOpen_range.mem_nhds ⟨q, hq⟩)] with z hz
      obtain ⟨q', hq'⟩ := hz
      simp only [comp_apply, ← hq', hpon,
        show inv (m q') = q' from hm.toOpenPartialHomeomorph_left_inv]
    · have hc : ((p.2 : Z) : EuclideanSpace ℝ (Fin 3)) ∉ closure τ.openSet := fun hc => by
        obtain ⟨q, -, hq⟩ := hmem.1 hc
        exact h ⟨q, hq⟩
      refine hv.continuousAt.congr ?_
      filter_upwards [hv.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hc)] with z hz
      exact (hfix _ fun h => hz (subset_closure h)).symm
  have hin : ∀ (s : I) (z : U), push s (z : Z) ∈ Z ∧ push s (z : Z) ∉ core ∧
      (s = 1 → push s (z : Z) ∉ τ.openSet) := fun s z => by
    by_cases h : ((z : Z) : EuclideanSpace ℝ (Fin 3)) ∈ τ.openSet
    · obtain ⟨q, hq1, hq⟩ := hmem.1 (subset_closure h)
      have hq0 : q.2 ≠ 0 := hncore.1 fun hc => z.2 (show _ ∈ core from hq ▸ hc)
      have hp : 0 < ‖q.2‖ := norm_pos_iff.2 hq0
      have hn := hnorm s q.2 hq0
      rw [max_eq_left hq1] at hn
      rw [← hq, hpon]
      refine ⟨hZ (hn.trans_le ?_), hncore.2 (norm_ne_zero_iff.1 (hn ▸ ?_)), fun hs hm' => ?_⟩
      · nlinarith [s.2.1, s.2.2]
      · nlinarith [s.2.1, s.2.2]
      · have h1 : ‖fac (s : ℝ) q.2 • q.2‖ < 1 := hop.1 hm'
        rw [hn] at h1
        simp [hs] at h1
    · rw [hfix s h]
      exact ⟨(z : Z).2, fun hc => h (hcore hc), fun _ => h⟩
  -- the drilled set in the complement of the core
  let ι : C(↥(Z \ τ.openSet), U) :=
    ⟨fun y => ⟨⟨y, y.2.1⟩, fun hc => y.2.2 (hcore hc)⟩, by fun_prop⟩
  let r : C(U, ↥(Z \ τ.openSet)) :=
    ⟨fun z => ⟨push (1 : I) (z : Z), (hin 1 z).1, (hin 1 z).2.2 rfl⟩,
      (hcont.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  have hrι : r.comp ι = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => Subtype.ext (hfix _ y.2.2)
  have hr : r (ι x) = x := DFunLike.congr_fun hrι x
  have h0 : ∀ z, push 0 z = z := fun z => by
    by_cases h : z ∈ range m
    · obtain ⟨q, rfl⟩ := h
      simp [hpon, G, fac]
    · exact extend_apply' _ _ z h
  have hι : (ι.comp r).HomotopicRel (ContinuousMap.id U) {ι x} :=
    ⟨{ toFun := fun p => ⟨⟨push (σ p.1) (p.2 : Z), (hin _ p.2).1⟩, (hin _ p.2).2.1⟩
       continuous_toFun := ((hcont.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
         continuous_snd)).subtype_mk _).subtype_mk _
       map_zero_left := fun z => Subtype.ext (Subtype.ext (by simp [ι, r]))
       map_one_left := fun z => Subtype.ext (Subtype.ext (by simpa using h0 _))
       prop' := fun s y hy => by
         obtain rfl : y = ι x := hy
         exact Subtype.ext (Subtype.ext ((hfix _ x.2.2).trans (hfix _ x.2.2).symm)) }⟩
  have hbij := FundamentalGroup.bijective_mapOfEq_of_homotopicRel ι r rfl hr
    (hrι ▸ ContinuousMap.HomotopicRel.refl _) hι
  have : PathConnectedSpace U :=
    pathConnectedSpace_of_homotopic_id (f := r) (g := ι) hι.homotopic
  -- the open tube
  let ψ : ℂ → ℂ := fun w => (Homeomorph.unitBall w : ℂ)
  let k : ℂ × Circle → EuclideanSpace ℝ (Fin 3) := fun a => m (a.2, ψ a.1)
  have hψ : IsOpenEmbedding ψ :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  have hψ1 : ∀ w, ‖ψ w‖ < 1 := fun w => mem_ball_zero_iff.1 (Homeomorph.unitBall w).2
  have hψ0 : ∀ w, ψ w = 0 ↔ w = 0 := fun w => by
    refine ⟨fun h => hψ.injective (h.trans Homeomorph.coe_unitBall_apply_zero.symm), ?_⟩
    rintro rfl
    exact Homeomorph.coe_unitBall_apply_zero
  have hk : IsOpenEmbedding k :=
    hm.comp ((IsOpenEmbedding.id.prodMap hψ).comp (Homeomorph.prodComm ℂ Circle).isOpenEmbedding)
  let φ : Unit → ℂ × Circle → Z := fun _ a => ⟨k a, hZ (hψ1 a.1).le⟩
  have hφ : ∀ i, IsOpenEmbedding (φ i) := fun _ =>
    ⟨IsEmbedding.of_comp (hk.continuous.subtype_mk _) continuous_subtype_val hk.isEmbedding, by
      rw [show range (φ ()) = Subtype.val ⁻¹' range k from Set.ext fun z =>
        ⟨fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩]
      exact hk.isOpen_range.preimage continuous_subtype_val⟩
  have hoff : ∀ i a, φ i a ∈ U ↔ a.1 ≠ 0 := fun i a => hncore.trans (hψ0 a.1).not
  have hcov : U ∪ ⋃ i, range (φ i) = univ := eq_univ_of_forall fun z => by
    by_cases hz : (z : EuclideanSpace ℝ (Fin 3)) ∈ core
    · obtain ⟨q, ⟨-, hq⟩, hqz⟩ := hz
      refine Or.inr (mem_iUnion.2 ⟨(), (0, q.1), Subtype.ext ?_⟩)
      show m (q.1, ψ 0) = _
      rw [(hψ0 0).2 rfl, ← show q.2 = 0 from hq, ← hqz]
    · exact Or.inl hz
  obtain ⟨hsurj, hext⟩ := FundamentalGroup.surjective_and_exists_monoidHom_of_solidTori hUo hφ hoff
    (fun i j hij => absurd rfl hij) hcov (ι x)
  let val : C(U, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let inc : C(↥(Z \ τ.openSet), Z) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  have hcomp : ∀ v, FundamentalGroup.map inc x v =
      FundamentalGroup.map val (ι x) (FundamentalGroup.map ι x v) := fun v =>
    FundamentalGroup.map_comp_apply val ι x v
  have hmove : ∀ {z a : U} {b : ↥(Z \ τ.openSet)} (h : r a = b) (c : Path z a) (u),
      mapOfEq r h (fundamentalGroupMulEquivOfPath c u) =
        fundamentalGroupMulEquivOfPath ((c.map r.continuous).cast rfl h.symm)
          (FundamentalGroup.map r z u) := fun {z a b} h c u => by
    subst h
    rw [FundamentalGroup.mapOfEq_rfl_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    rfl
  refine ⟨fun w => ?_, fun {H} _ f hf => ?_⟩
  · obtain ⟨u, rfl⟩ := hsurj w
    obtain ⟨v, rfl⟩ := hbij.2 u
    exact ⟨v, (hcomp v).trans (by rw [FundamentalGroup.mapOfEq_rfl_apply])⟩
  · obtain ⟨F, hF⟩ := hext (f.comp (mapOfEq r hr)) (fun _ => PathConnectedSpace.somePath _ _)
      fun i β => by
        obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
        rw [MonoidHom.comp_apply, hmove]
        refine hf _ _ ((γ.map
          (FundamentalGroup.meridianIn (hφ i).continuous (hoff i)).continuous).map r.continuous)
          fun s => ?_
        have hs := (hin 1 (FundamentalGroup.meridianIn (hφ i).continuous (hoff i) (γ s))).2.2 rfl
        set w : ℂ := ((γ s : Circle) : ℂ)
        show push (1 : I) (m (1, ψ w)) ∈ frontier τ.openSet
        rw [hpon, τ.frontier_openSet]; refine mem_iUnion.2 ⟨0, ?_⟩
        refine ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
        show ‖fac (1 : I) (ψ w) • ψ w‖ = 1
        rw [hnorm 1 _ fun h => Circle.coe_ne_zero (γ s) ((hψ0 _).1 h), max_eq_left (hψ1 w).le]
        simp
    refine ⟨F, fun v => ?_⟩
    rw [show FundamentalGroup.map _ x v = _ from hcomp v]
    refine (hF _).trans (congrArg f ?_)
    rw [← FundamentalGroup.mapOfEq_rfl_apply ι,
      ← MonoidHom.comp_apply, FundamentalGroup.mapOfEq_comp ι r rfl hr hr,
      FundamentalGroup.mapOfEq_eq_id_of_homotopicRel (hrι ▸ ContinuousMap.HomotopicRel.refl _)]
    rfl

end LowDimensionalTopology.Tower

end
