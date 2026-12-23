/-
Surgery on graph claspers of A-degree at least 2 does not change the angle by which an arc
winds with respect to a map from the manifold to the circle.
-/
import Canon.Clasper.AEquivalence
import Canon.Lemmas.Clasper.ADegree
import Canon.Lemmas.Clasper.ArcWinding
import Canon.Lemmas.Clasper.ClaspDegree
import Canon.Lemmas.Clasper.DiskLeafCrossing
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Clasper.SurgeryUnique

/-!
# `A_k`-moves with `k ≥ 2` and the winding of the arcs of a link

Let `f` realise surgery on a graph clasper for `γ`, let `w` be a continuous map to the circle and
consider the change `u = (w ∘ f) / w`, which is defined off the framed link and is `1` away from
the clasper.  Along the inner parallel of a component at a node or at a disk-leaf `u` has degree
`0`: `f` carries the parallel to a meridian of a new solid torus, and the parallel itself is null
homotopic in its star chart.  The sweep of the clasp carries this to the meridian of the
component at a disk-leaf, when the edge of the disk-leaf does not end at a leaf.  So `u` extends
across that component and has a logarithm along `γ` which vanishes outside the clasper.  The
hypothesis on the edges holds when the `A`-degree is at least `2`; a clasper made of one leaf and
one disk-leaf can change the winding (`Canon.Lemmas.Clasper.PuncturedWinding`).

## Main results

* `Clasper.GraphClasper.IsSurgeryMap.sameAngle_of_two_le_aDegree`: surgery keeps the winding.
* `Clasper.Link.IsAMove.sameAngle`, `Clasper.Link.AEquivalent.sameAngle`: so do `A_k`-moves and
  `A_k`-equivalence for `k ≥ 2`.
-/

open Set Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Clasper

/-- A quotient of two maps of degree `0` has degree `0`. -/
theorem degree_eq_zero_of_div {f a b : C(Circle, Circle)} (h : ∀ z, f z = a z / b z)
    (ha : Circle.degree a = 0) (hb : Circle.degree b = 0) : Circle.degree f = 0 := by
  have e := Circle.degree_zpow_mul_zpow a b 1 (-1)
  rw [ha, hb] at e
  simp only [mul_zero, add_zero] at e
  rw [← e]
  congr 1
  ext z
  simp [h, div_eq_mul_inv]

/-- The only place at a disk-leaf is the place of that disk-leaf. -/
theorem endConstituent_eq_inr_inl_iff {nl nd nn : ℕ} {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    {d : Fin nd} : endConstituent x = Sum.inr (Sum.inl d) ↔ x = Sum.inr (Sum.inl d) := by
  rcases x with l | d' | ⟨v, k⟩ <;> simp [endConstituent]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

section Atlas

variable {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- In the chart of a constituent a point of the core at a place is on a core at a slot of the
constituent or on a clasped core. -/
theorem IsAtlas.mem_cores_of_chart_eq (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ chartDomain c)
    {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {t : ℝ}
    (e : χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, 0))) = χ c p) :
    (endConstituent x = c ∧ p ∈ coreAtSlot (endSlot x)) ∨
      ∃ y, endConstituent y = c ∧ p ∈ flipCore (endSlot y) := by
  have hm := slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (w := 0) (by simp)
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hm hp).1 e with
    ⟨hc, he⟩ | ⟨x', y', -, -, -, hy', q, hq, e₁, e₂⟩
  · exact Or.inl ⟨hc, t, he⟩
  · refine Or.inr ⟨y', hy', ?_⟩
    have h1 := eq_of_slotRot_stdTube_eq (w := 0) (by simp) hq e₁
    rw [h1] at e₁
    rw [e₂, ← slotRot_injective _ e₁]
    exact slotRot_stdFlip_stdTube_mem_flipCore _ _ t

/-- Across an edge the meridian at one end is the meridian of the clasped solid torus in the
chart at the other end. -/
theorem IsAtlas.chart_stdFlip_meridian_eq (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : y ≠ x) (he : (ends y).1 = (ends x).1)
    {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hmem : slotRot (endSlot y) (stdFlip (twist (ends y).1) (stdTube (0, z))) ∈
      chartDomain (endConstituent y)) :
    χ (endConstituent y) (slotRot (endSlot y) (stdFlip (twist (ends y).1) (stdTube (0, z)))) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (0, z))) :=
  (h.2.2.2.2.2.2.1 _ _ _ _ hmem
    (slotRot_stdTube_mem_chartDomain_of_norm_le_two x 0 (hz.trans one_le_two))).2
    (Or.inr ⟨y, x, hxy, he, rfl, rfl, _,
      stdFlip_stdTube_zero_mem_stdOverlap _ hz, rfl, by rw [stdFlip_stdFlip]⟩)

end Atlas

namespace GraphClasper

variable {G : GraphClasper o γ}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
    Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}

/-- If the `A`-degree is at least `2`, no edge joins a disk-leaf to a leaf: the two would be a
component of `A`-degree `1`. -/
theorem ends_fst_ne_of_two_le_aDegree
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (hk : 2 ≤ G.aDegree)
    (d : Fin G.numDiskLeaves) (l : Fin G.numLeaves) :
    (ends (Sum.inr (Sum.inl d))).1 ≠ (ends (Sum.inl l)).1 := by
  intro he
  set cd : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes := Sum.inr (Sum.inl d) with hcd
  set cl : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes := Sum.inl l with hcl
  set V : Set M := χ cd '' chartDomain cd ∪ χ cl '' chartDomain cl
  set W : Set M := ⋃ c, ⋃ _ : c ≠ cd ∧ c ≠ cl, χ c '' chartDomain c
  have ho : ∀ c, IsOpen (χ c '' chartDomain c) := fun c =>
    hA.isOpen_image c (isOpen_chartDomain c) subset_rfl
  have hVW : Disjoint V W := by
    refine Set.disjoint_left.2 fun m hV hW => ?_
    simp only [W, mem_iUnion] at hW
    obtain ⟨c', ⟨hne₁, hne₂⟩, p', hp', rfl⟩ := hW
    have key : ∀ c, (c = cd ∨ c = cl) → ∀ p ∈ chartDomain c, χ c p ≠ χ c' p' := by
      intro c hc p hp e
      rcases (hA.2.2.2.2.2.2.1 c c' p p' hp hp').1 e with
        ⟨hcc, -⟩ | ⟨x, y, hxy, hedge, hx, hy, -⟩
      · rcases hc with rfl | rfl
        exacts [hne₁ hcc.symm, hne₂ hcc.symm]
      · have hxe : (ends x).1 = (ends (Sum.inl l)).1 := by
          rcases hc with rfl | rfl
          · rw [endConstituent_eq_inr_inl_iff.1 hx, he]
          · rw [endConstituent_eq_inl_iff.1 hx]
        rcases eq_or_eq_of_ends_fst_eq (a := Sum.inl l) (b := Sum.inr (Sum.inl d)) (x := y)
          Sum.inl_ne_inr he (hedge.symm.trans hxe) with rfl | rfl
        · exact hne₂ hy.symm
        · exact hne₁ hy.symm
    rcases hV with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    exacts [key cd (Or.inl rfl) p hp e, key cl (Or.inr rfl) p hp e]
  have hcov : G.carrier ⊆ V ∪ W := by
    intro m hm
    have hm' : m ∈ ⋃ c, χ c '' stdStar c := by
      rw [hA.iUnion_image_stdStar]
      exact hm
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hm'
    by_cases hc : c = cd ∨ c = cl
    · refine Or.inl ?_
      rcases hc with rfl | rfl
      exacts [Or.inl ⟨p, stdStar_subset_chartDomain _ hp, rfl⟩,
        Or.inr ⟨p, stdStar_subset_chartDomain _ hp, rfl⟩]
    · refine Or.inr (mem_iUnion₂.2 ⟨c, not_or.1 hc, p, stdStar_subset_chartDomain _ hp, rfl⟩)
  have hp₀ : χ cd (0, 1) ∈ G.diskLeaf d := by
    rw [hA.2.2.2.1 d]
    exact ⟨_, zero_one_mem_stdDisc, rfl⟩
  have hx₀ : χ cd (0, 1) ∈ G.carrier := G.diskLeaf_subset_carrier d hp₀
  set C := connectedComponentIn G.carrier (χ cd (0, 1))
  have hCV : C ⊆ V := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    ((ho cd).union (ho cl)) (isOpen_iUnion fun c => isOpen_iUnion fun _ => ho c) hVW
    ((connectedComponentIn_subset _ _).trans hcov)
    ⟨_, mem_connectedComponentIn hx₀, Or.inl ⟨_, zero_one_mem_chartDomain cd, rfl⟩⟩
  have hW : ∀ c, c ≠ cd → c ≠ cl → χ c (0, 1) ∉ C := fun c h₁ h₂ hc =>
    Set.disjoint_left.1 hVW (hCV hc)
      (mem_iUnion₂.2 ⟨c, ⟨h₁, h₂⟩, _, zero_one_mem_chartDomain c, rfl⟩)
  have h1 : {d' | G.diskLeaf d' ⊆ C} ⊆ {d} := fun d' hd' => by
    by_contra hne
    refine hW (Sum.inr (Sum.inl d')) (by simpa [hcd] using hne) Sum.inr_ne_inl (hd' ?_)
    rw [hA.2.2.2.1 d']
    exact ⟨_, zero_one_mem_stdDisc, rfl⟩
  have h2 : {v | G.node v ⊆ C} = ∅ := eq_empty_iff_forall_notMem.2 fun v hv => by
    refine hW (Sum.inr (Sum.inr v)) (by simp [hcd]) Sum.inr_ne_inl (hv ?_)
    rw [hA.2.2.2.2.1 v]
    exact ⟨_, zero_one_mem_stdDisc, rfl⟩
  have hle : componentADegree G.carrier G.diskLeaf G.node (χ cd (0, 1)) ≤ 1 := by
    show {d' | G.diskLeaf d' ⊆ C}.ncard + {v | G.node v ⊆ C}.ncard ≤ 1
    rw [h2, ncard_empty, add_zero]
    exact (ncard_le_ncard h1 (Set.toFinite _)).trans_eq (ncard_singleton d)
  have := G.aDegree_le_componentADegree hx₀
  omega

variable {N : Set M} {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M} {f : M → M} {w : M → Circle}

/-- A point of a chart which is neither on a core at a slot of the constituent nor on a core
clasped with one is off the framed link. -/
theorem chart_notMem_tubeCores
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes} {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) (hown : ∀ x, endConstituent x = c → p ∉ coreAtSlot (endSlot x))
    (hflip : ∀ x, endConstituent x = c → p ∉ flipCore (endSlot x)) : χ c p ∉ tubeCores κ := by
  intro hmem
  obtain ⟨x, t, e⟩ : ∃ x t, κ x (t, 0) = χ c p := by simpa [tubeCores] using hmem
  obtain ⟨y, rfl⟩ := ends.surjective x
  rw [hκ y t 0 (by simp)] at e
  rcases hA.mem_cores_of_chart_eq hp e with ⟨hc, h⟩ | ⟨x, hx, h⟩
  exacts [hown y hc h, hflip x hx h]

/-- The change of a circle-valued map under surgery has degree `0` along the inner parallel of a
component at a node or a disk-leaf. -/
theorem degree_change_parallel
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (htube : G.IsSurgeryTube N κ)
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hf : IsTubeRegluing o κ o f ν) (hw : Continuous w)
    (y : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3)
    (hy : ∀ l, y ≠ Sum.inl l) :
    ∃ par : C(Circle, Circle), Circle.degree par = 0 ∧ ∀ z : Circle, par z =
      w (f (χ (endConstituent y) (slotRot (endSlot y) (stdTube ((z : ℂ).arg, -1))))) /
        w (χ (endConstituent y) (slotRot (endSlot y) (stdTube ((z : ℂ).arg, -1)))) := by
  obtain ⟨hsm, -, -, hν, -, -, -, -, hglue⟩ := hf
  set c := endConstituent y with hc
  set k := endSlot y with hk
  have hD : ∀ (t : ℝ) (v : ℂ), ‖v‖ ≤ 1 → slotRot k (stdTube (t, v)) ∈ chartDomain c :=
    fun t v hv => slotRot_stdTube_mem_chartDomain_of_norm_le_two y t (hv.trans one_le_two)
  have hχ : ContinuousOn (χ c) (chartDomain c) := (hA.1 c).continuousOn
  have hwf : ContinuousOn (fun p => w (f p)) (tubeCores κ)ᶜ :=
    hw.comp_continuousOn hsm.continuousOn
  have hin : Continuous fun p : unitInterval × Circle =>
      slotRot k (stdTube ((p.2 : ℂ).arg, ((-(1 - (p.1 : ℝ) / 2) : ℝ) : ℂ))) :=
    (contDiff_slotRot k).continuous.comp' (continuous_stdTube_arg continuous_snd (by fun_prop))
  have hn : ∀ u : unitInterval, ‖((-(1 - (u : ℝ) / 2) : ℝ) : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [u.2.1, u.2.2]
  let H₁ : unitInterval × Circle → M := fun p =>
    χ c (slotRot k (stdTube ((p.2 : ℂ).arg, ((-(1 - (p.1 : ℝ) / 2) : ℝ) : ℂ))))
  have hH₁ : Continuous H₁ := hχ.comp_continuous hin fun p => hD _ _ (hn p.1)
  have hS₁ : ∀ p, H₁ p ∈ (tubeCores κ)ᶜ := fun p => by
    show χ (endConstituent y) (slotRot (endSlot y) _) ∉ _
    rw [← hκ y _ _ (hn p.1)]
    refine htube.apply_notMem_tubeCores _ _ (fun h => ?_) (hn p.1)
    rw [Complex.ofReal_eq_zero] at h
    linarith [p.1.2.2]
  let F : unitInterval → C(Circle, Circle) := fun u =>
    ⟨fun z => w (f (H₁ (u, z))), hwf.comp_continuous (hH₁.comp (by fun_prop)) fun z => hS₁ _⟩
  have e₁ : Circle.degree (F 0) = Circle.degree (F 1) :=
    degree_eq_of_continuousOn_family hwf hH₁ hS₁ (fun _ => rfl) fun _ => rfl
  have e₂ : Circle.degree (F 1) = 0 := by
    have hwν : ContinuousOn (fun q => w (ν (ends y) q)) (univ ×ˢ Metric.ball (0 : ℂ) 1) :=
      hw.comp_continuousOn (hν _).continuousOn
    rw [degree_eq_of_continuousOn_family hwν
      (H := fun p : unitInterval × Circle => (-π, (((1 - (p.1 : ℝ)) / 2 : ℝ) : ℂ) * (p.2 : ℂ)))
      (f₀ := F 1) (f₁ := ContinuousMap.const _ (w (ν (ends y) (-π, 0)))) (by fun_prop)
      (fun p => ⟨mem_univ _, ?_⟩) (fun z => ?_) (fun z => by simp), Circle.degree_const]
    · rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [p.1.2.1, p.1.2.2]
    · show w (f (H₁ (1, z))) = _
      congr 1
      have h := hglue (ends y) (z : ℂ).arg π (1 / 2) ⟨by norm_num, by norm_num⟩
      have hz : Complex.exp (((z : ℂ).arg : ℂ) * Complex.I) = z := by
        have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
        rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
      rw [hz, Complex.exp_pi_mul_I] at h
      convert h using 1
      · show f _ = f _
        rw [hκ y _ _ (by simp; norm_num)]
        simp only [H₁, Set.Icc.coe_one]
        norm_num
        rfl
      · norm_num
  -- the map itself along the parallel is null homotopic in the star chart
  have hstar : StarConvex ℝ (0 : ℝ × ℂ) (chartDomain c) := by
    rcases y with l | d | ⟨v, j⟩
    · exact absurd rfl (hy l)
    · exact starConvex_diskLeafDomain
    · exact starConvex_nodeDomain
  let B : C(Circle, Circle) :=
    ⟨fun z => w (H₁ (0, z)), hw.comp (hH₁.comp (by fun_prop))⟩
  have e₃ : Circle.degree B = 0 := by
    rw [degree_eq_of_continuousOn_family (hw.comp_continuousOn hχ)
      (H := fun p : unitInterval × Circle =>
        (1 - (p.1 : ℝ)) • slotRot k (stdTube ((p.2 : ℂ).arg, -1)))
      (f₀ := B) (f₁ := ContinuousMap.const _ (w (χ c 0)))
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((contDiff_slotRot k).continuous.comp'
          (continuous_stdTube_arg continuous_snd continuous_const)))
      (fun p => starConvex_zero_iff.1 hstar (hD _ _ (by simp)) (by linarith [p.1.2.2])
        (by linarith [p.1.2.1]))
      (fun z => by simp [B, H₁]) (fun z => by simp), Circle.degree_const]
  refine ⟨⟨fun z => F 0 z / B z, (F 0).continuous.div' B.continuous⟩,
    degree_eq_zero_of_div (fun z => rfl) (e₁.trans e₂) e₃, fun z => ?_⟩
  simp [F, B, H₁]

/-- The change of a circle-valued map under surgery has degree `0` along the meridian at a
disk-leaf whose edge does not end at a leaf. -/
theorem degree_change_meridian
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (htube : G.IsSurgeryTube N κ)
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hf : IsTubeRegluing o κ o f ν) (hw : Continuous w) (d : Fin G.numDiskLeaves)
    (hd : ∀ l, (ends (Sum.inr (Sum.inl d))).1 ≠ (ends (Sum.inl l)).1)
    {m : C(Circle, Circle)}
    (hm : ∀ z : Circle, m z = w (f (χ (Sum.inr (Sum.inl d)) (stdTube (0, z)))) /
      w (χ (Sum.inr (Sum.inl d)) (stdTube (0, z)))) :
    Circle.degree m = 0 := by
  set x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 :=
    Sum.inr (Sum.inl d) with hx
  obtain ⟨y, hy⟩ := ends.surjective ((ends x).1, !(ends x).2)
  have hyx : y ≠ x := fun h => by
    rw [h] at hy
    simpa using congrArg Prod.snd hy
  have he : (ends y).1 = (ends x).1 := by rw [hy]
  have hyl : ∀ l, y ≠ Sum.inl l := fun l h => hd l (by rw [h] at he; exact he.symm)
  obtain ⟨par, hpar0, hpar⟩ := degree_change_parallel hA htube hκ hf hw y hyl
  have hu : ContinuousOn (fun p => w (f p) / w p) (tubeCores κ)ᶜ :=
    (hw.comp_continuousOn hf.1.continuousOn).div' hw.continuousOn
  have hcyl : ∀ p ∈ modelCylinder, p ∈ chartDomain (endConstituent y) := fun p hp => by
    rcases y with l | d' | ⟨v, j⟩
    exacts [absurd rfl (hyl l), Or.inl hp, Or.inl hp]
  have hmer : ∀ z : Circle, m z =
      (fun p => w (f (χ (endConstituent y) p)) / w (χ (endConstituent y) p))
        (slotRot (endSlot y) (stdFlip (twist (ends y).1) (stdTube (0, z)))) := fun z => by
    have hn : ‖((z⁻¹ : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    have hmem : slotRot (endSlot y) (stdFlip (twist (ends y).1) (stdTube (0, (z : ℂ)))) ∈
        modelCylinder := by
      have h := slotRot_stdFlip_claspChamber_mem
        (claspSweep_mem_claspChamber (τ := 1) ⟨zero_le_one, le_rfl⟩ hn)
        ((abs_claspSweep_fst_le ⟨zero_le_one, le_rfl⟩ hn).trans_lt (by norm_num))
        (endSlot y) (twist (ends y).1)
      rwa [claspSweep_one hn, Circle.coe_inv, inv_inv] at h
    have h0 : slotRot (endSlot x) (stdTube (0, (z : ℂ))) = stdTube (0, (z : ℂ)) :=
      slotRot_zero_apply _
    show _ = _ / _
    rw [hm, hA.chart_stdFlip_meridian_eq hyx he (Circle.norm_coe z).le (hcyl _ hmem), h0]
    rfl
  rcases y with l | d' | ⟨v, j⟩
  · exact absurd rfl (hyl l)
  · refine degree_eq_zero_of_clasp (g := fun p => w (f (χ _ p)) / w (χ _ p)) (k := endSlot _)
      (twist (ends (Sum.inr (Sum.inl d'))).1) ?_ hpar hmer hpar0
    refine hu.comp ((hA.1 _).continuousOn.mono fun p hp => hcyl p hp.1) fun p hp => ?_
    refine chart_notMem_tubeCores hA hκ (hcyl p hp.1) (fun x' hx' h => hp.2 (Or.inl ?_))
      fun x' _ h => hp.2 (Or.inr (mem_iUnion.2 ⟨_, h⟩))
    rw [endConstituent_eq_inr_inl_iff.1 hx'] at h
    exact h
  · refine degree_eq_zero_of_node (g := fun p => w (f (χ _ p)) / w (χ _ p)) (k := endSlot _)
      (twist (ends (Sum.inr (Sum.inr (v, j)))).1) ?_ hpar hmer hpar0
    refine hu.comp ((hA.1 _).continuousOn.mono fun p hp => hp.1) fun p hp => ?_
    exact chart_notMem_tubeCores hA hκ hp.1 (fun x' _ h => hp.2 (Or.inl (mem_iUnion.2 ⟨_, h⟩)))
      fun x' _ h => hp.2 (Or.inr (mem_iUnion.2 ⟨_, h⟩))

/-- The points of a compact part of the neighbourhood which lie, in the chart of a disk-leaf,
on the side of the disc away from the band stay away from the ends of the cylinder. -/
theorem exists_lt_one_of_isCompact [T2Space M]
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) {K : Set M}
    (hK : IsCompact K) (hKN : K ⊆ ⋃ c, χ c '' chartDomain c) (d : Fin G.numDiskLeaves) :
    ∃ s, 14 / 15 ≤ s ∧ s < 1 ∧ ∀ p : ℝ × ℂ, |p.1| < 1 → ‖p.2‖ < 3 → p.2.re ≤ 3 / 2 →
      χ (Sum.inr (Sum.inl d)) p ∈ K → |p.1| < s ∧ ‖p.2‖ < 3 * s := by
  set cd : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes := Sum.inr (Sum.inl d)
  set R : Set (ℝ × ℂ) := {p | p ∈ diskLeafDomain ∧ 3 / 2 < p.2.re}
  set O : Set M := (χ cd '' R) ∪ ⋃ c, ⋃ _ : c ≠ cd, χ c '' chartDomain c
  have hOo : IsOpen O := by
    refine (hA.isOpen_image cd ((isOpen_chartDomain cd).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)))
      fun p hp => hp.1).union
      (isOpen_iUnion fun c => isOpen_iUnion fun _ =>
        hA.isOpen_image c (isOpen_chartDomain c) subset_rfl)
  let s : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 15)
  let T : ℕ → Set (ℝ × ℂ) := fun n => {p | |p.1| < s n ∧ ‖p.2‖ < 3 * s n}
  have hs : ∀ n, 14 / 15 ≤ s n ∧ s n < 1 := fun n => by
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : 0 < 1 / ((n : ℝ) + 15) := by positivity
    have h2 : 1 / ((n : ℝ) + 15) ≤ 1 / 15 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    constructor <;> simp only [s] <;> linarith
  have hTD : ∀ n, T n ⊆ chartDomain cd := fun n p hp =>
    Or.inl ⟨hp.1.trans (hs n).2, hp.2.trans (by linarith [(hs n).2])⟩
  have hmono : Monotone fun n => χ cd '' T n := fun a b hab => image_mono fun p hp => by
    have : s a ≤ s b := by
      have h1 : (a : ℝ) ≤ b := Nat.cast_le.2 hab
      have h2 : 1 / ((b : ℝ) + 15) ≤ 1 / ((a : ℝ) + 15) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [s]
      linarith
    exact ⟨hp.1.trans_le this, hp.2.trans_le (by linarith)⟩
  have hcyl : ∀ p ∈ diskLeafDomain, p.2.re ≤ 3 / 2 → |p.1| < 1 ∧ ‖p.2‖ < 3 := by
    rintro p (hp | ⟨h1, h2, -, h4⟩) hre
    · exact hp
    · refine ⟨h1, ?_⟩
      have e : ‖p.2‖ ^ 2 = p.2.re * p.2.re + p.2.im * p.2.im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      rw [abs_lt] at h4
      nlinarith [norm_nonneg p.2]
  have hcov : K \ O ⊆ ⋃ n, χ cd '' T n := by
    rintro m ⟨hmK, hmO⟩
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (hKN hmK)
    by_cases hc : c = cd
    · subst hc
      have hre : p.2.re ≤ 3 / 2 := not_lt.1 fun h => hmO (Or.inl ⟨p, ⟨hp, h⟩, rfl⟩)
      obtain ⟨h1, h2⟩ := hcyl p hp hre
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        (lt_min (sub_pos.2 h1) (sub_pos.2 (show ‖p.2‖ / 3 < 1 by linarith)))
      have h3 : 1 / ((n : ℝ) + 15) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      obtain ⟨h5, h6⟩ := lt_min_iff.1 hn
      exact mem_iUnion.2 ⟨n, p, ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩, rfl⟩
    · exact (hmO (Or.inr (mem_iUnion₂.2 ⟨c, hc, p, hp, rfl⟩))).elim
  obtain ⟨n, hn⟩ := (hK.diff hOo).elim_directed_cover _
    (fun n => hA.isOpen_image cd (show IsOpen (T n) from
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)) (hTD n)) hcov hmono.directed_le
  refine ⟨s n, (hs n).1, (hs n).2, fun p h1 h2 hre hpK => ?_⟩
  have hp : p ∈ chartDomain cd := Or.inl ⟨h1, h2⟩
  have hnot : χ cd p ∉ O := by
    rintro (⟨q, hq, e⟩ | h)
    · have : q = p := hA.injOn_diskLeafDomain d hq.1 hp e
      subst this
      linarith [hq.2]
    · obtain ⟨c, hc, q, hq, e⟩ := mem_iUnion₂.1 h
      rcases (hA.2.2.2.2.2.2.1 cd c p q hp hq).1 e.symm with
        ⟨hcc, -⟩ | ⟨x, y, -, -, hx, -, q', hq', e', -⟩
      · exact hc hcc.symm
      · rw [endConstituent_eq_inr_inl_iff.1 hx] at e'
        have hpe : p = q' := e'.trans (slotRot_zero_apply q')
        rw [hpe] at hre
        linarith [hq'.2.1]
  obtain ⟨q, hq, e⟩ := hn ⟨hpK, hnot⟩
  have : q = p := hA.injOn_diskLeafDomain d (hTD n hq) hp e
  exact this ▸ hq

/-- Over the middle of a disk-leaf the change of a circle-valued map under surgery has a
logarithm which is `0` near the two ends of the cylinder. -/
theorem exists_log_change_diskLeaf [T2Space M]
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (htube : G.IsSurgeryTube N κ)
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (hf : IsTubeRegluing o κ o f ν) (hw : Continuous w) {K : Set M} (hK : IsCompact K)
    (hKN : K ⊆ ⋃ c, χ c '' chartDomain c) (hfK : ∀ p, p ∉ K → f p = p)
    (d : Fin G.numDiskLeaves)
    (hd : ∀ l, (ends (Sum.inr (Sum.inl d))).1 ≠ (ends (Sum.inl l)).1) :
    ∃ (θ : ℝ × ℂ → ℝ) (s : ℝ), s < 1 ∧
      ContinuousOn θ {p | |p.1| < 1 ∧ ‖p.2‖ < 1 / 2} ∧
      ∀ p : ℝ × ℂ, |p.1| < 1 → ‖p.2‖ < 1 / 2 →
        Circle.exp (θ p) =
          w (f (χ (Sum.inr (Sum.inl d)) p)) / w (χ (Sum.inr (Sum.inl d)) p) ∧
        (s < |p.1| → θ p = 0) := by
  set cd : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes := Sum.inr (Sum.inl d)
  obtain ⟨s, hs0, hs1, hs⟩ := exists_lt_one_of_isCompact hA hK hKN d
  let g : ℝ × ℂ → Circle := fun p => w (f (χ cd p)) / w (χ cd p)
  have hu : ContinuousOn (fun p => w (f p) / w p) (tubeCores κ)ᶜ :=
    (hw.comp_continuousOn hf.1.continuousOn).div' hw.continuousOn
  have hrange : (range fun t : ℝ => stdTube (t, 0)) = coreAtSlot 0 :=
    congrArg range (funext fun t => (slotRot_zero_apply _).symm)
  have hg : ContinuousOn g
      ((diskLeafDomain \ flipCore 0) \ range fun t : ℝ => stdTube (t, 0)) := by
    refine hu.comp ((hA.1 cd).continuousOn.mono fun p hp => hp.1.1) fun p hp => ?_
    refine chart_notMem_tubeCores hA hκ hp.1.1 (fun x' hx' h => hp.2 ?_) fun x' hx' h => hp.1.2 ?_
    · rw [endConstituent_eq_inr_inl_iff.1 hx'] at h
      rw [hrange]
      exact h
    · rw [endConstituent_eq_inr_inl_iff.1 hx'] at h
      exact h
  have hU : ∀ (t : ℝ) (v : ℂ), ‖v‖ ≤ 1 → stdTube (t, v) ∈ diskLeafDomain \ flipCore 0 :=
    fun t v hv => ⟨(stdTube_mem_leafDomain_of_norm_le_two t (hv.trans one_le_two)).1.1, fun h => by
      refine slotRot_stdTube_notMem_flipCores 0 t hv (mem_iUnion.2 ⟨0, ?_⟩)
      rwa [slotRot_zero_apply]⟩
  obtain ⟨g', hg'c, hg'⟩ := exists_cap_stdTube hg one_pos one_le_two hU fun m hm => by
    refine degree_change_meridian hA htube hκ hf hw d hd fun z => ?_
    simp [hm, g, cd]
  -- the convex part of the cylinder away from the band
  let Q : Set (ℝ × ℂ) := Ioo (-1 : ℝ) 1 ×ˢ (Metric.ball (0 : ℂ) 3 ∩ {z | z.re < 3 / 2})
  have hQ : ∀ p, p ∈ Q ↔ |p.1| < 1 ∧ ‖p.2‖ < 3 ∧ p.2.re < 3 / 2 := fun p => by
    simp [Q, abs_lt]
  have hQU : Q ⊆ diskLeafDomain \ flipCore 0 := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := (hQ p).1 hp
    refine ⟨Or.inl ⟨h1, h2⟩, ?_⟩
    rintro ⟨t, rfl⟩
    simp [slotRot_zero_apply, stdFlip_false_apply, stdTube_zero_snd,
      Complex.exp_ofReal_mul_I_re] at h3
    linarith [Real.cos_le_one t]
  have hconv : Convex ℝ Q :=
    (convex_Ioo _ _).prod ((convex_ball _ _).inter (convex_halfSpace_re_lt _))
  have hQo : IsOpen Q :=
    isOpen_Ioo.prod (Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const))
  have hQ0 : (0 : ℝ × ℂ) ∈ Q := by simp [hQ]
  -- points far from the solid torus and outside the compact set
  have hone : ∀ p ∈ Q, (s ≤ |p.1| ∨ 3 * s ≤ ‖p.2‖) →
      (3 / 10 < |p.1| ∨ 41 / 20 < ‖p.2 - 1‖) → g' p = 1 := by
    intro p hp hout hfar
    obtain ⟨h1, h2, h3⟩ := (hQ p).1 hp
    rw [hg' p fun t v hv e => ?_]
    · show w (f (χ cd p)) / w (χ cd p) = 1
      rw [hfK _ fun hpK => ?_, div_self']
      obtain ⟨h4, h5⟩ := hs p h1 h2 h3.le hpK
      rcases hout with h | h <;> linarith
    · obtain ⟨b1, b2⟩ := stdTube_bounds t hv.le
      rw [← e] at b1 b2
      rcases hfar with h | h <;> linarith
  have hp₀ : ((s, 0) : ℝ × ℂ) ∈ Q := by
    rw [hQ]
    refine ⟨?_, by simp, by simp⟩
    rw [abs_of_pos (by linarith)]
    exact hs1
  obtain ⟨θ, hθc, hθe, hθ0⟩ := exists_lift_of_starConvex hQo (hconv hQ0) (hg'c.mono hQU) hp₀
    (e₀ := 0) (by
      rw [Circle.exp_zero, hone _ hp₀ (Or.inl (le_abs_self s)) (Or.inl ?_)]
      rw [abs_of_pos (by linarith)]
      linarith)
  have hzero : ∀ S : Set (ℝ × ℂ), Convex ℝ S → S ⊆ Q → (∀ p ∈ S, g' p = 1) →
      ∀ q ∈ S, θ q = 0 → ∀ p ∈ S, θ p = 0 := by
    intro S hS hSQ hS1 q hq hq0 p hp
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
    exact congrFun (Circle.eq_of_exp_eq (F := fun x : S => θ x) (G := fun _ : S => 0)
      (hθc.comp_continuous continuous_subtype_val fun x => hSQ x.2) continuous_const
      (fun x => by rw [hθe _ (hSQ x.2), hS1 _ x.2, Circle.exp_zero]) ⟨q, hq⟩ hq0) ⟨p, hp⟩
  let A : Set (ℝ × ℂ) := Ico s 1 ×ˢ (Metric.ball (0 : ℂ) 3 ∩ {z | z.re < 3 / 2})
  let B : Set (ℝ × ℂ) := Ioc (-1 : ℝ) (-s) ×ˢ (Metric.ball (0 : ℂ) 3 ∩ {z | z.re < 3 / 2})
  let V : Set (ℝ × ℂ) := Ioo (-1 : ℝ) 1 ×ˢ (Metric.ball (0 : ℂ) 3 ∩ {z | z.re ≤ -(3 * s)})
  have hAQ : A ⊆ Q := prod_mono (fun h hh => ⟨by linarith [hh.1], hh.2⟩) subset_rfl
  have hBQ : B ⊆ Q := prod_mono (fun h hh => ⟨hh.1, by linarith [hh.2]⟩) subset_rfl
  have hVQ : V ⊆ Q := prod_mono subset_rfl fun z hz =>
    ⟨hz.1, lt_of_le_of_lt (mem_ofPred.1 hz.2) (by linarith)⟩
  set h₀ : ℝ := (1 + s) / 2
  set ζ₀ : ℂ := ((-((3 + 3 * s) / 2) : ℝ) : ℂ)
  have hζ : ζ₀ ∈ Metric.ball (0 : ℂ) 3 ∧ ζ₀.re ≤ -(3 * s) := by
    refine ⟨?_, by simp [ζ₀]; linarith⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hh₀ : s < h₀ ∧ h₀ < 1 := by
    show s < (1 + s) / 2 ∧ (1 + s) / 2 < 1
    constructor <;> linarith
  have hA1 : ∀ p ∈ A, g' p = 1 := fun p hp => by
    have h := hp.1.1.trans (le_abs_self p.1)
    exact hone p (hAQ hp) (Or.inl h) (Or.inl (by linarith))
  have hB1 : ∀ p ∈ B, g' p = 1 := fun p hp => by
    have h : s ≤ |p.1| := le_trans (by linarith [hp.1.2]) (neg_le_abs p.1)
    exact hone p (hBQ hp) (Or.inl h) (Or.inl (by linarith))
  have hV1 : ∀ p ∈ V, g' p = 1 := fun p hp => by
    have hre : p.2.re ≤ -(3 * s) := hp.2.2
    refine hone p (hVQ hp) (Or.inr ?_) (Or.inr ?_)
    · exact le_trans (by linarith) ((neg_le_abs _).trans (Complex.abs_re_le_norm p.2))
    · refine lt_of_lt_of_le ?_ ((neg_le_abs _).trans (Complex.abs_re_le_norm (p.2 - 1)))
      rw [Complex.sub_re, Complex.one_re]
      linarith
  have hcA : Convex ℝ A :=
    (convex_Ico _ _).prod ((convex_ball _ _).inter (convex_halfSpace_re_lt _))
  have hcB : Convex ℝ B :=
    (convex_Ioc _ _).prod ((convex_ball _ _).inter (convex_halfSpace_re_lt _))
  have hcV : Convex ℝ V :=
    (convex_Ioo _ _).prod ((convex_ball _ _).inter (convex_halfSpace_re_le _))
  have hzA : ∀ p ∈ A, θ p = 0 := hzero A hcA hAQ hA1 (s, 0)
    ⟨⟨le_rfl, hs1⟩, by simp, by simp⟩ hθ0
  have hmA : ((h₀, ζ₀) : ℝ × ℂ) ∈ A :=
    ⟨⟨by linarith, by linarith⟩, hζ.1, lt_of_le_of_lt hζ.2 (by linarith)⟩
  have hzV : ∀ p ∈ V, θ p = 0 :=
    hzero V hcV hVQ hV1 (h₀, ζ₀) ⟨⟨by linarith, by linarith⟩, hζ.1, hζ.2⟩ (hzA _ hmA)
  have hzB : ∀ p ∈ B, θ p = 0 := hzero B hcB hBQ hB1 (-h₀, ζ₀)
    ⟨⟨by linarith, by linarith⟩, hζ.1, lt_of_le_of_lt hζ.2 (by linarith)⟩
    (hzV _ ⟨⟨by linarith, by linarith⟩, hζ.1, hζ.2⟩)
  have hmid : ∀ p : ℝ × ℂ, |p.1| < 1 → ‖p.2‖ < 1 / 2 → p ∈ Q := fun p h1 h2 => by
    rw [hQ]
    exact ⟨h1, by linarith, by linarith [Complex.re_le_norm p.2]⟩
  refine ⟨θ, s, hs1, hθc.mono fun p hp => hmid p hp.1 hp.2, fun p h1 h2 => ⟨?_, fun h => ?_⟩⟩
  · rw [hθe p (hmid p h1 h2), hg' p fun t v hv e => ?_]
    have := (stdTube_mem_leafDomain_of_norm_le_two t (hv.le.trans one_le_two)).2
    rw [← e] at this
    linarith
  · obtain ⟨-, h2', h3'⟩ := (hQ p).1 (hmid p h1 h2)
    rcases le_abs'.1 h.le with h' | h'
    · exact hzB p ⟨⟨(abs_lt.1 h1).1, h'⟩, mem_ball_zero_iff.2 h2', h3'⟩
    · exact hzA p ⟨⟨h', (abs_lt.1 h1).2⟩, mem_ball_zero_iff.2 h2', h3'⟩

/-- **Surgery on a graph clasper of `A`-degree at least `2` does not change the winding of an
arc.**  In a Hausdorff manifold, let a map realise surgery on such a graph clasper for `γ`, and
let a path in `γ` have its end points on the boundary.  Then the path and its image wind by the
same angle with respect to every continuous map to the circle. -/
theorem IsSurgeryMap.sameAngle_of_two_le_aDegree [T2Space M] (hk : 2 ≤ G.aDegree)
    (hf : G.IsSurgeryMap f) (hw : Continuous w) {α : unitInterval → M} (hα : Continuous α)
    (hαγ : ∀ t, α t ∈ γ) (h0 : α 0 ∈ I.boundary M) (h1 : α 1 ∈ I.boundary M) :
    SameAngle w α fun t => f (α t) := by
  classical
  obtain ⟨N, κ, ν, htube, ⟨K, hK, hKN, hfK⟩, -, hreg⟩ := hf
  obtain ⟨ends, twist, χ, hA, hN, hκ⟩ := id htube
  subst hN
  choose θ s hs hθc hθ using fun d => exists_log_change_diskLeaf hA htube hκ hreg hw hK hKN hfK d
    (ends_fst_ne_of_two_le_aDegree hA hk d)
  set cyl : Set (ℝ × ℂ) := {p | |p.1| < 1 ∧ ‖p.2‖ < 1 / 2}
  have hcD : cyl ⊆ diskLeafDomain := fun p hp => Or.inl ⟨hp.1, by linarith [hp.2]⟩
  have hinj : ∀ d d' p p', p ∈ cyl → p' ∈ cyl →
      χ (Sum.inr (Sum.inl d)) p = χ (Sum.inr (Sum.inl d')) p' → d = d' ∧ p = p' := by
    intro d d' p p' hp hp' e
    rcases (hA.2.2.2.2.2.2.1 (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inl d')) p p' (hcD hp)
        (hcD hp')).1 e with
      ⟨hc, hpp⟩ | ⟨x, y, -, -, -, -, q, hq, e', -⟩
    · exact ⟨by simpa using hc, hpp⟩
    · exfalso
      have h := congrArg (fun r : ℝ × ℂ => ‖r.2‖) e'
      simp only [slotRot, norm_mul, norm_slotDir, one_mul] at h
      linarith [hp.2, hq.2.1, Complex.re_le_norm q.2]
  -- the logarithm of the change
  let Δ : M → ℝ := fun m =>
    if h : ∃ dp : Fin G.numDiskLeaves × (ℝ × ℂ), dp.2 ∈ cyl ∧
      χ (Sum.inr (Sum.inl dp.1)) dp.2 = m then θ h.choose.1 h.choose.2 else 0
  have hΔ : ∀ d, ∀ p ∈ cyl, Δ (χ (Sum.inr (Sum.inl d)) p) = θ d p := by
    intro d p hp
    have h : ∃ dp : Fin G.numDiskLeaves × (ℝ × ℂ), dp.2 ∈ cyl ∧
        χ (Sum.inr (Sum.inl dp.1)) dp.2 = χ (Sum.inr (Sum.inl d)) p := ⟨(d, p), hp, rfl⟩
    obtain ⟨e1, e2⟩ := hinj _ _ _ _ h.choose_spec.1 hp h.choose_spec.2
    simp only [Δ, dif_pos h, e1, e2]
  have hcylo : IsOpen cyl :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hin : ∀ d, ∀ p ∈ cyl, ContinuousAt Δ (χ (Sum.inr (Sum.inl d)) p) := by
    intro d p hp
    rw [ContinuousAt, hΔ d p hp]
    intro W hW
    have hVn : cyl ∩ θ d ⁻¹' W ∈ 𝓝 p :=
      Filter.inter_mem (hcylo.mem_nhds hp) (((hθc d).continuousAt (hcylo.mem_nhds hp)) hW)
    obtain ⟨V, hVsub, hVo, hpV⟩ := mem_nhds_iff.1 hVn
    show Δ ⁻¹' W ∈ 𝓝 _
    refine Filter.mem_of_superset
      ((hA.isOpen_image (Sum.inr (Sum.inl d)) hVo fun q hq => hcD (hVsub hq).1).mem_nhds
        ⟨p, hpV, rfl⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    show Δ _ ∈ W
    rw [hΔ d q (hVsub hq).1]
    exact (hVsub hq).2
  -- a point of `γ` in the neighbourhood lies over the middle of a disk-leaf
  have hγN : ∀ m ∈ γ, m ∈ ⋃ c, χ c '' chartDomain c →
      ∃ d, ∃ p ∈ cyl, χ (Sum.inr (Sum.inl d)) p = m := by
    intro m hm hmN
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hmN
    rcases c with l | d | v
    · exact absurd hm (hA.2.2.2.2.2.2.2.1 l p hp)
    · obtain ⟨F, hF, hFγ⟩ := hA.2.2.2.2.2.2.2.2.2 d
      refine ⟨d, p, ⟨?_, hF _ ((hFγ p hp).1 hm)⟩, rfl⟩
      rcases hp with hp | hp
      exacts [hp.1, hp.1]
    · exact absurd hm (hA.2.2.2.2.2.2.2.2.1 v p hp)
  -- away from the neighbourhood the logarithm vanishes
  have hout : ∀ m, m ∉ ⋃ c, χ c '' chartDomain c → Δ =ᶠ[𝓝 m] fun _ => 0 := by
    intro m hm
    let C : Fin G.numDiskLeaves → Set M := fun d =>
      χ (Sum.inr (Sum.inl d)) '' (Icc (-(s d)) (s d) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2))
    have hCD : ∀ d, Icc (-(s d)) (s d) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2) ⊆ diskLeafDomain :=
      fun d p hp => Or.inl ⟨(abs_le.2 hp.1).trans_lt (hs d),
        (mem_closedBall_zero_iff.1 hp.2).trans_lt (by norm_num)⟩
    have hC : IsClosed (⋃ d, C d) := isClosed_iUnion_of_finite fun d =>
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
        ((hA.1 _).continuousOn.mono (hCD d))).isClosed
    have hmC : m ∉ ⋃ d, C d := fun h => by
      obtain ⟨d, p, hp, rfl⟩ := mem_iUnion.1 h
      exact hm (mem_iUnion.2 ⟨Sum.inr (Sum.inl d), p, hCD d hp, rfl⟩)
    filter_upwards [hC.isOpen_compl.mem_nhds hmC] with m' hm'
    by_cases h : ∃ dp : Fin G.numDiskLeaves × (ℝ × ℂ), dp.2 ∈ cyl ∧
        χ (Sum.inr (Sum.inl dp.1)) dp.2 = m'
    · obtain ⟨⟨d, p⟩, hp, rfl⟩ := h
      rw [hΔ d p hp]
      refine (hθ d p hp.1 hp.2).2 (not_le.1 fun hle => hm' ?_)
      exact mem_iUnion.2
        ⟨d, p, ⟨abs_le.1 hle, mem_closedBall_zero_iff.2 hp.2.le⟩, rfl⟩
    · exact dif_neg h
  have hbd : ∀ m ∈ I.boundary M, m ∉ ⋃ c, χ c '' chartDomain c := by
    intro m hm hmN
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hmN
    have h := (hA.2.1 c p hp).1
    rw [← ModelWithCorners.compl_boundary] at h
    exact h hm
  refine sameAngle_of_mul_exp (δ := fun t => Δ (α t)) (continuous_iff_continuousAt.2 fun t => ?_)
    (hout _ (hbd _ h0)).eq_of_nhds (hout _ (hbd _ h1)).eq_of_nhds fun t => ?_
  · refine ContinuousAt.comp (g := Δ) (f := α) ?_ hα.continuousAt
    by_cases ht : α t ∈ ⋃ c, χ c '' chartDomain c
    · obtain ⟨d, p, hp, e⟩ := hγN _ (hαγ t) ht
      exact e ▸ hin d p hp
    · exact continuousAt_const.congr (hout _ ht).symm
  · show w (f (α t)) = w (α t) * Circle.exp (Δ (α t))
    by_cases ht : α t ∈ ⋃ c, χ c '' chartDomain c
    · obtain ⟨d, p, hp, e⟩ := hγN _ (hαγ t) ht
      rw [← e, hΔ d p hp, (hθ d p hp.1 hp.2).1, mul_div_cancel]
    · rw [(hout _ ht).eq_of_nhds, Circle.exp_zero, mul_one, hfK _ fun h => ht (hKN h)]

end GraphClasper

namespace Link

variable {a c : ℕ} {P : Fin a × Bool → M}

/-- An arc of a link and of a result of surgery on a graph clasper of `A`-degree at least `2`
for it wind by the same angle with respect to every continuous map to the circle. -/
theorem IsSurgery.sameAngle_of_two_le_aDegree [T2Space M] {γ γ' : Link I M P c}
    {G : GraphClasper o γ.carrier} (h : γ.IsSurgery G γ') (hk : 2 ≤ G.aDegree) {w : M → Circle}
    (hw : Continuous w) (i : Fin a) : SameAngle w (γ.arc i) (γ'.arc i) := by
  obtain ⟨f, hf, harc, -⟩ := h
  have e : γ'.arc i = fun t => f (γ.arc i t) := funext fun t => harc i t
  rw [e]
  refine hf.sameAngle_of_two_le_aDegree hk hw (γ.continuous_arc i)
    (fun t => γ.arc_mem_carrier i t) ?_ ?_
  · exact (γ.arc_mem_boundary_iff i _).2 (Or.inl rfl)
  · exact (γ.arc_mem_boundary_iff i _).2 (Or.inr rfl)

/-- An arc of two links related by an `A_k`-move with `k ≥ 2` winds by the same angle with
respect to every continuous map to the circle. -/
theorem IsAMove.sameAngle [T2Space M] {k : ℕ} (hk : 2 ≤ k) {γ γ' : Link I M P c}
    (h : γ.IsAMove o k γ') {w : M → Circle} (hw : Continuous w) (i : Fin a) :
    SameAngle w (γ.arc i) (γ'.arc i) := by
  obtain ⟨G, γ₁, -, hdeg, hs, he⟩ := h
  exact (hs.sameAngle_of_two_le_aDegree (hdeg.symm ▸ hk) hw i).trans
    (hw.comp (γ₁.continuous_arc i)) (he.sameAngle hw i)

/-- An arc of two `A_k`-equivalent links, `k ≥ 2`, winds by the same angle with respect to every
continuous map to the circle. -/
theorem AEquivalent.sameAngle [T2Space M] {k : ℕ} (hk : 2 ≤ k) {γ γ' : Link I M P c}
    (h : γ.AEquivalent o k γ') {w : M → Circle} (hw : Continuous w) (i : Fin a) :
    SameAngle w (γ.arc i) (γ'.arc i) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with h1 | h1
    · exact h1.sameAngle hk hw i
    · exact h1.sameAngle hw i
  | refl x => exact SameAngle.refl _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans (hw.comp (y.continuous_arc i)) ih2

end Link

end Clasper
