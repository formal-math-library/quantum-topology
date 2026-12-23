import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarOpen
import Canon.CobordismSingularities.Structured.Proofs.Collar.GluedIdentification
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedContinuity
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetPoints
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallExtensionClosed
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlue

/-!
# Regular walls of identifications given on closed sets

Over a closed set of parameters covered by finitely many closed sets with identifications the
moved points carry continuous classes of representatives and are near each of them the image of a
projection, that of the double next to the wall, which keeps the parameters.  So, the links having
local projections, their walls glue to regular walls over the set, and these extend.

## Main results

* `CobordismSingularities.Collar.exists_projection_param`: projections keeping parameters.
* `CobordismSingularities.Collar.isRegularWalls_identifiedWalls_iUnion`: the gluing.
-/

open CategoryTheory Set Filter Function Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep StratumValue Walls
  IsLinkData IsRegularWalls HasLinkProjections classWalls rotWalls)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- A family of bordisms is near each of its points the image of a projection which keeps the
parameters. -/
theorem exists_projection_param {n l d : ℕ} {K : Fin n → ℕ} {I : IntervalGrid K l}
    {M : Set (Point n l)} (hM : IsBordismFamilyOfDim d I M) {x : Point n l} (hx : x ∈ M) :
    ∃ U : Set (Point n l), IsOpen U ∧ x ∈ U ∧ ∃ φ : Point n l → Ambient n, ContinuousOn φ U ∧
      ∀ y ∈ U, (φ y, y.2) ∈ M ∧ (y ∈ M → φ y = y.1) := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN x hx)
  obtain ⟨π₀, hπ₀⟩ := (Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint N ⁻¹' M}
      q.1)).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
  obtain ⟨O, W, σ, hO, hW, hqW, hσ, hval, huniq⟩ := hfam.exists_graph hx rfl
    π₀.toContinuousLinearMap fun v ↦ DFunLike.congr_fun hπ₀ v
  let r : Point n l → ((Fin N → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l :=
    fun y ↦ (projLinear n N y.1, y.2)
  have hr : Continuous r :=
    ((projLinear n N).continuous.comp continuous_fst).prodMk continuous_snd
  let t : Point n l → _ × Canon.TopologicalSimplex l :=
    fun y ↦ (π₀.toContinuousLinearMap (r y).1, y.2)
  have ht : Continuous t :=
    (π₀.toContinuousLinearMap.continuous.comp hr.fst).prodMk continuous_snd
  have hrq : r (inclPoint N q) = q := by
    simp only [r, inclPoint_eq, projLinear_inclLinear]
  refine ⟨r ⁻¹' W ∩ t ⁻¹' O, (hW.preimage hr).inter (hO.preimage ht), ⟨by
      rwa [mem_preimage, hrq], ?_⟩, fun y ↦ (inclPoint N (σ (t y), y.2)).1,
    continuous_fst.comp_continuousOn ((continuous_inclPoint N).comp_continuousOn
      ((hσ.continuousOn.comp ht.continuousOn fun _ hy ↦ hy.2).prodMk continuous_snd.continuousOn)),
    fun y hy ↦ ?_⟩
  · show ((π₀.toContinuousLinearMap (r (inclPoint N q)).1, q.2)) ∈ O
    rw [hrq]
    exact (huniq q hqW hx).1
  · refine ⟨(hval _ hy.2).1, fun hyM ↦ ?_⟩
    have hy' : inclPoint N (r y) = y := inclPoint_projLinear (hN y hyM)
    show (inclPoint N (σ (t y), y.2)).1 = y.1
    rw [show σ (t y) = (r y).1 from (huniq (r y) hy.1 (by rwa [mem_preimage, hy'])).2]
    exact congrArg Prod.fst hy'

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)} {β β' : Fin m} {c : ℕ}
  {z z' : Point n a.len × StratumRep X (Fin.last k).succ}

/-- Over `Q` any representative of an identified class may be taken. -/
theorem IsIdentificationOn.smul_mem (hω : IsIdentificationOn σ ω Q)
    (hz : z ∈ identifiedReps σ ω β c) (hQ : z.1.2 ∈ Q)
    (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) :
    (z.1, g • z.2) ∈ identifiedReps σ ω β c := by
  obtain ⟨h, hw⟩ := mem_identifiedReps_iff.1 hz
  refine mem_identifiedReps_iff.2 ⟨smul_mem_movedLift h g, ?_⟩
  show rotWalls g z.2.walls = ω z.1 (g • z.2.frame)
  rw [hw]
  exact (hω.smul β c _ h hQ g).symm

/-- Over `Q` the representatives over one point differ by rotations. -/
theorem IsIdentificationOn.exists_smul_eq (hk : k < n) (hσ : IsClassConfig σ)
    (hω : IsIdentificationOn σ ω Q) (hz : z ∈ identifiedReps σ ω β c)
    (hz' : z' ∈ identifiedReps σ ω β' c) (he : z.1 = z'.1) (hQ : z.1.2 ∈ Q) :
    ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ, g • z.2 = z'.2 := by
  obtain ⟨w, hw, hw', v, v', u, u', hv, hv', h₂, h₃, h₂', h₃'⟩ :=
    hσ.exists_eq_of_fst_eq hk hz hz' he
  obtain ⟨g, hg, hgu⟩ : ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
      pointRotate g v = v' ∧ g • u = u' := classMk_eq_classMk_iff.1 (hv.symm.trans hv')
  refine ⟨g, Structured.Excision.Rep.ext (by rw [← hgu, ← h₃] at h₃'; exact h₃'.symm) ?_ ?_⟩
  · show Structured.Excision.padSMul g z.2.vec = z'.2.vec
    rw [h₂, h₂', ← hg, moveFrame_pointRotate]
  · rw [(mem_identifiedReps_iff.1 hz').2, ← he,
      show (g • z.2).walls = _ from (mem_identifiedReps_iff.1 (hω.smul_mem hz hQ g)).2]
    show ω z.1 (g • z.2.frame) = _
    rw [h₃', h₃]
    exact congrArg (ω z.1) hgu

/-- A point of the double next to the wall is read back from its moved point. -/
theorem IsClassConfigPart.readCollar_eq (hk : k < n) (h : IsClassConfigPart σ β)
    (hz : z ∈ identifiedReps σ ω β k) :
    readCollar k z.1 ∈ classDouble σ β k ∧ 0 ≤ (readCollar k z.1).1.1 0 ∧
      shadowPoint k (readCollar k z.1) = z.1 := by
  obtain ⟨zS, hS, hs, hc, h₁, -, -⟩ := h.exists_mem_of_identifiedReps hk hz
  obtain ⟨hd, hpos⟩ := h.mem_classDouble_of_mem_liftStrata hk.le hS hc
  have he : readCollar k z.1 = zS.1 := by
    rw [h₁]
    exact Prod.ext (Prod.ext (collarBack_collarMove hs.1) rfl) rfl
  have h0 : 0 ≤ zS.1.1.1 0 := hpos 0 (by omega)
  refine ⟨he ▸ hd, by rwa [he], ?_⟩
  rw [he, h₁]
  refine Prod.ext (Prod.ext (congrArg (collarMove k) (funext fun q ↦ ?_)) rfl) rfl
  simp only [fold]
  split_ifs with hq
  · rw [Nat.lt_one_iff.1 hq, abs_of_nonneg h0]
  · rfl

/-- The points of the double next to the wall are moved to moved points. -/
theorem IsClassConfigPart.exists_identifiedReps_shadowPoint
    (h : IsClassConfigPart σ β) {w : Point n a.len} (hw : w ∈ classDouble σ β k) :
    ∃ z ∈ identifiedReps σ ω β k, z.1 = shadowPoint k w := by
  obtain ⟨v, u, hS, hc⟩ := h.exists_mem_liftStrata hw
  rw [show k + 1 - k = 1 by omega] at hS
  exact ⟨(shadowPoint k w, ⟨u, moveFrame k v.2, ω (shadowPoint k w) u⟩),
    ⟨(shadowPoint k w, (moveFrame k v.2, u)), ⟨_, hS, hc, rfl, rfl⟩, rfl⟩, rfl⟩

/-- **Regular walls glue.** Walls over a finite union of closed sets of parameters which are those
of identifications on each of them are regular. -/
theorem isRegularWalls_identifiedWalls_iUnion (hk : k < n) (hP : HasLinkProjections X)
    (hσ : IsClassConfig σ) {ι : Type} [Finite ι]
    {C : ι → Set (Canon.TopologicalSimplex a.len)} (hC : ∀ c, IsClosed (C c))
    (h : ∀ c, IsIdentificationOn σ ω (C c)) (j : ℕ) :
    IsRegularWalls (identifiedWalls σ ω (⋃ c, C c) j) := by
  classical
  set U₀ := ⋃ c, C c
  refine Structured.Excision.isRegularWalls_of_subtype (isClosed_iUnion_of_finite hC)
    (fun w ⟨β, c, z, hz, hzQ, hzw, _⟩ ↦ hzw ▸ hzQ) ?_
  let pt : Ambient n × U₀ → Point n a.len := fun y ↦ (y.1, (y.2 : Canon.TopologicalSimplex a.len))
  have hpt : Continuous pt :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hmemC : ∀ s : U₀, ∃ c, (s : Canon.TopologicalSimplex a.len) ∈ C c :=
    fun s ↦ mem_iUnion.1 s.2
  let D : Set (Ambient n × U₀) := {y | ∃ β, ∃ z ∈ identifiedReps σ ω β k, z.1 = pt y}
  -- the class over each point
  have hrep : ∀ y : D, ∃ r, ∃ β, (pt y.1, r) ∈ identifiedReps σ ω β k := fun y ↦
    let ⟨β, z, hz, he⟩ := y.2
    ⟨z.2, β, by rw [show pt y.1 = z.1 from he.symm]; exact hz⟩
  choose ρ hρ using hrep
  let κ : D → StratumValue X (Fin.last k).succ := fun y ↦ Quotient.mk _ (ρ y)
  have hκ : ∀ (y : D) (z : Point n a.len × StratumRep X (Fin.last k).succ) (β : Fin m),
      z ∈ identifiedReps σ ω β k → z.1 = pt y.1 → κ y = Quotient.mk _ z.2 := by
    intro y z β hz he
    obtain ⟨β', hy⟩ := hρ y
    obtain ⟨c, hc⟩ := hmemC y.1.2
    obtain ⟨g, hg⟩ := (h c).exists_smul_eq hk hσ hy hz he.symm hc
    exact (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, hg⟩)).symm
  have hκ' : ∀ (y : D) r, κ y = Quotient.mk _ r → ∃ β, (pt y.1, r) ∈ identifiedReps σ ω β k := by
    intro y r hr
    obtain ⟨β', hy⟩ := hρ y
    obtain ⟨c, hc⟩ := hmemC y.1.2
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hr.symm)
    exact ⟨β', (h c).smul_mem hy hc g⟩
  suffices hcw : IsRegularWalls (classWalls D κ j) by
    refine hcw.comap continuous_id ?_
    rintro w ⟨β, c, z, hz, hzQ, hzw, hfw, hw⟩
    obtain ⟨x, v, hx, hv, hz'⟩ :=
      (hσ β).exists_lift_of_movedLift hk (mem_identifiedReps_iff.1 hz).1
    let r : StratumRep X (Fin.last k).succ := ⟨z.2.frame, moveFrame k v.2, ω z.1 z.2.frame⟩
    have hr : (z.1, r) ∈ identifiedReps σ ω β k :=
      mem_identifiedReps_iff.2 ⟨⟨_, hx, hv, hz', rfl⟩, rfl⟩
    refine ⟨⟨β, _, hr, hzw⟩, r, hκ ⟨_, β, _, hr, hzw⟩ _ β hr hzw, hfw, ?_⟩
    show (w.1.2, w.2) ∈ ω z.1 z.2.frame j
    rwa [← (mem_identifiedReps_iff.1 hz).2]
  refine Structured.Excision.isRegularWalls_classWalls hP ?_ (fun x hx ↦ ?_) (fun y r hr ↦ ?_)
    (fun y₀ i' ↦ ?_) ?_ fun _ ↦ ⟨ι, inferInstance, fun c ↦ Subtype.val ⁻¹' C c,
      fun c ↦ (hC c).preimage continuous_subtype_val, Eventually.of_forall hmemC, fun c ↦ ?_⟩
  · -- the classes are continuous
    refine continuous_iff_continuousAt.2 fun y₀ ↦ tendsto_def.2 fun V hV ↦ ?_
    obtain ⟨β, hy₀⟩ := hρ y₀
    have hev := IsClassConfigPart.eventually_exists_smul_mem hk hσ hy₀
      (continuous_quot_mk.continuousAt.preimage_mem_nhds hV)
    filter_upwards [(hpt.comp continuous_subtype_val).continuousAt.eventually hev] with y hy
    obtain ⟨β', hy'⟩ := hρ y
    obtain ⟨g, hg⟩ := hy β' _ hy' rfl
    show κ y ∈ V
    rw [show κ y = Quotient.mk _ (g • ρ y) from
      (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)).symm]
    exact hg
  · -- near the points are the images of projections
    obtain ⟨β, z, hz, hzx⟩ := hx
    obtain ⟨hu, -, hback⟩ := (hσ β).readCollar_eq hk hz
    rw [hzx] at hu hback
    have hD : ∀ γ, IsBordismFamilyOfDim (n - k) σ.family.intervals (classDouble σ γ k) :=
      fun γ ↦ (hσ γ).isBordismFamilyOfDim_classDouble hk.le
    obtain ⟨U, hU, huU, φ, hφ, hφD⟩ := exists_projection_param (hD β) hu
    let O : Set (Point n a.len) := ⋂ γ : {γ // γ ≠ β}, (closure (classDouble σ γ.1 k))ᶜ
    have huO : readCollar k (pt x) ∈ O := mem_iInter.2 fun γ hγ ↦
      Set.disjoint_left.1 (σ.family.disjoint γ.2.symm) hu
        ((hD γ.1).isClosed _ hγ ((hD β).mem_box _ hu))
    have hread : Continuous fun y : Ambient n × U₀ ↦ readCollar k (pt y) :=
      (continuous_projPoint _ _).comp hpt
    refine ⟨(fun y ↦ readCollar k (pt y)) ⁻¹' (U ∩ O),
      (hU.inter (isOpen_iInter_of_finite fun _ ↦ isClosed_closure.isOpen_compl)).preimage hread,
      ⟨huU, huO⟩,
      fun y ↦ ((shadowPoint k (φ (readCollar k (pt y)),
        (y.2 : Canon.TopologicalSimplex a.len))).1, y.2), ?_,
      fun y hy ↦ ?_, fun y hy hyD ↦ ?_⟩
    · refine (continuous_fst.comp_continuousOn ((continuous_shadowPoint k).comp_continuousOn
        ?_)).prodMk continuous_snd.continuousOn
      exact (hφ.comp hread.continuousOn fun _ hy ↦ hy.1).prodMk
        (continuous_subtype_val.comp continuous_snd).continuousOn
    · obtain ⟨hφy, -⟩ := hφD _ hy.1
      obtain ⟨z', hz', he⟩ :=
        (hσ β).exists_identifiedReps_shadowPoint (ω := ω) (show (φ (readCollar k (pt y)),
          (y.2 : Canon.TopologicalSimplex a.len)) ∈ classDouble σ β k from hφy)
      exact ⟨β, z', hz', he⟩
    · obtain ⟨γ, z', hz', he⟩ := hyD
      obtain ⟨hu', -, hback'⟩ := (hσ γ).readCollar_eq hk hz'
      rw [he] at hu' hback'
      obtain rfl : γ = β := by
        by_contra hne
        exact mem_iInter.1 hy.2 ⟨γ, hne⟩ (subset_closure hu')
      have hfix : (φ (readCollar k (pt y)), (y.2 : Canon.TopologicalSimplex a.len)) =
          readCollar k (pt y) := Prod.ext ((hφD _ hy.1).2 hu') rfl
      refine Prod.ext ?_ rfl
      show (shadowPoint k _).1 = y.1
      rw [hfix, hback']
  · -- the classes have walls
    obtain ⟨β, hy⟩ := hκ' y r hr
    obtain ⟨c, hc⟩ := hmemC y.1.2
    exact (h c).walls β k _ hy hc
  · -- the classes are translated
    obtain ⟨β, hy₀⟩ := hρ y₀
    obtain ⟨hu, -, -⟩ := (hσ β).readCollar_eq hk hy₀
    have hbox : timeParam (pt y₀.1) ∈ σ.family.intervals.box :=
      ((hσ β).isBordismFamilyOfDim_classDouble hk.le).mem_box (readCollar k (pt y₀.1)) hu
    choose O hO hmem ε hε htr using fun c ↦ (h c).translated i' _ hbox
    cases nonempty_fintype ι
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option ι ↦ o.elim 1 ε),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hε, ?_⟩
    filter_upwards [((continuous_timeParam.comp hpt).comp continuous_subtype_val).continuousAt
      |>.preimage_mem_nhds ((isOpen_iInter_of_finite hO).mem_nhds (mem_iInter.2 hmem))]
      with y hy r hr
    obtain ⟨β', hy'⟩ := hκ' y r hr
    obtain ⟨c, hc⟩ := hmemC y.1.2
    intro l hl e U pt' V hw he u v hu' huc
    exact htr c β' k _ hy' hc (mem_iInter.1 hy c) l hl e U pt' V hw he u v hu'
      (huc.trans_le (Finset.inf'_le _ (Finset.mem_univ (some c))))
  · -- the choice of the walls is continuous
    choose g hg hgw using fun c ↦ ((h c).regular j).1
    choose sel hsel using hmemC
    let L : ((Ambient n × U₀) × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) →
        (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) :=
      fun x ↦ ((pt x.1.1, x.1.2), x.2)
    have hL : Continuous L := by fun_prop
    have hmem : ∀ c, ∀ w ∈ classWalls D κ j,
        (w.1.1.1.2 : Canon.TopologicalSimplex a.len) ∈ C c →
        (L w.1, w.2) ∈ identifiedWalls σ ω (C c) j := by
      rintro c w ⟨hy, r, hr, hf, hw⟩ hc
      obtain ⟨β, hr'⟩ := hκ' _ r hr
      exact ⟨β, k, _, hr', hc, rfl, hf, hw⟩
    have heq : ∀ w ∈ classWalls D κ j, w.2 = g (sel w.1.1.1.2) (L w.1) := fun w hw ↦
      hgw _ _ (hmem _ w hw (hsel _))
    refine ⟨fun x ↦ g (sel x.1.1.2) (L x), continuousOn_iff_continuous_domRestrict.2 ?_, heq⟩
    refine (locallyFinite_of_finite fun c ↦ {x : Prod.fst '' classWalls D κ j |
      (x.1.1.1.2 : Canon.TopologicalSimplex a.len) ∈ C c}).continuous
      (iUnion_eq_univ_iff.2 fun x ↦ ⟨_, hsel x.1.1.1.2⟩)
      (fun c ↦ (hC c).preimage (by fun_prop)) fun c ↦ continuousOn_iff_continuous_domRestrict.2 ?_
    refine ((hg c).comp_continuous
      (hL.comp (continuous_subtype_val.comp continuous_subtype_val)) ?_).congr ?_
    · rintro ⟨⟨_, w, hw, rfl⟩, hc⟩
      exact ⟨_, hmem c w hw hc, rfl⟩
    · rintro ⟨⟨_, w, hw, rfl⟩, hc⟩
      exact (hgw c _ (hmem c w hw hc)).symm.trans (heq w hw)
  · -- over the pieces the walls are those given
    refine ((h c).regular j).comap (φ := fun y : Ambient n × (Subtype.val ⁻¹' C c : Set U₀) ↦
      pt (y.1, y.2.1)) (hpt.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))) ?_
    rintro w ⟨hy, r, hr, hf, hw⟩
    obtain ⟨β, hr'⟩ := hκ' _ r hr
    exact ⟨β, k, _, hr', w.1.1.1.2.2, rfl, hf, hw⟩

end CobordismSingularities.Collar
