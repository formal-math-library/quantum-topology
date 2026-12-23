/-
A far side of a split manifold replaced by a solid torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FillingGroup
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CutManifold
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.FillingOrientable
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Near
import Canon.Lemmas.Manifold3.FillingInterior
import Canon.Lemmas.TopManifold.DomainImage

/-!
# A far side replaced by a solid torus

The near side of a torus of a split manifold, filled along this torus, is again split along the
same piece: the attached solid torus takes the place of the far side, the other far sides stay,
and a collar of the torus continues radially into the solid torus.

## Main results

* `Manifold3.IsDehnFillingGluing.exists_collar`: the collar of an attached solid torus.
* `Manifold3.CyclicSurgery.TorusSplit.exists_replacement`: the new split.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Manifold3

/-- **The collar of an attached solid torus.** An inner collar of a filled torus continues
radially into the solid torus to a two-sided collar in the filling. -/
theorem IsDehnFillingGluing.exists_collar {A W : Type} [TopologicalSpace A] [TopologicalSpace W]
    {j : A → W} {g : Unit → closedBall (0 : ℂ) 1 × Circle → W} {τ : Circle × Circle → A}
    {m : Unit → Circle → A} (hg : IsDehnFillingGluing j g (fun _ => range τ) m)
    (hW : TopManifold.IsTopologicalManifold 3 W) (c : C((Circle × Circle) × ℝ, A))
    (hc0 : ∀ x, c (x, 0) = τ x) (hcinj : InjOn c {p | p.2 ≤ 0})
    (hoff : ∀ p : (Circle × Circle) × ℝ, p.2 < 0 → c p ∉ range τ) :
    ∃ e : (Circle × Circle) × ℝ → W, IsOpenEmbedding e ∧
      (∀ p, p.2 ≤ 0 → e p = j (c p)) ∧ (∀ p, e p ∈ range j ↔ p.2 ≤ 0) ∧
      ∀ p, e p ∈ range (g ()) ↔ 0 ≤ p.2 := by
  -- the coordinates of the torus in the solid torus
  let r := (hg.2.1 ()).isEmbedding.toHomeomorph
  have hmem : ∀ x, j (τ x) ∈ range (g ()) := fun x =>
    (hg.preimage_range ()).symm.subset (mem_range_self x)
  let ρ : Circle × Circle → closedBall (0 : ℂ) 1 × Circle := fun x => r.symm ⟨j (τ x), hmem x⟩
  have hτc : Continuous τ := by
    rw [show τ = fun x => c (x, (0 : ℝ)) from funext fun x => (hc0 x).symm]
    fun_prop
  have hρc : Continuous ρ := r.symm.continuous.comp ((hg.1.continuous.comp hτc).subtype_mk _)
  have hρ : ∀ x, g () (ρ x) = j (τ x) := fun x =>
    congrArg Subtype.val (r.apply_symm_apply ⟨j (τ x), hmem x⟩)
  have hρn : ∀ x, ‖((ρ x).1 : ℂ)‖ = 1 := fun x =>
    (hg.apply_mem_range_iff_norm_eq_one () _).1 (hρ x ▸ mem_range_self _)
  let out : (Circle × Circle) × ℝ → closedBall (0 : ℂ) 1 × Circle := fun p =>
    (⟨((1 + max p.2 0)⁻¹ : ℝ) • ((ρ p.1).1 : ℂ), mem_closedBall_zero_iff.2 (by
        rw [norm_smul, hρn, mul_one, Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_max_right _ _)))⟩, (ρ p.1).2)
  have houtc : Continuous out := by
    have h : Continuous fun p : (Circle × Circle) × ℝ => (1 + max p.2 0)⁻¹ :=
      (continuous_const.add (continuous_snd.max continuous_const)).inv₀ fun p =>
        (add_pos_of_pos_of_nonneg one_pos (le_max_right p.2 0)).ne'
    exact ((h.smul (continuous_subtype_val.comp (continuous_fst.comp
      (hρc.comp continuous_fst)))).subtype_mk _).prodMk
        (continuous_snd.comp (hρc.comp continuous_fst))
  have houtn : ∀ p : (Circle × Circle) × ℝ, ‖((out p).1 : ℂ)‖ = (1 + max p.2 0)⁻¹ := fun p => by
    show ‖((1 + max p.2 0)⁻¹ : ℝ) • ((ρ p.1).1 : ℂ)‖ = _
    rw [norm_smul, hρn, mul_one, Real.norm_of_nonneg (by positivity)]
  have hout0 : ∀ x, out (x, 0) = ρ x := fun x => Prod.ext (Subtype.ext (by simp [out])) rfl
  -- the two halves
  let e : (Circle × Circle) × ℝ → W := fun p => if p.2 ≤ 0 then j (c p) else g () (out p)
  have hle : ∀ p : (Circle × Circle) × ℝ, p.2 ≤ 0 → e p = j (c p) := fun p hp => if_pos hp
  have hge : ∀ p : (Circle × Circle) × ℝ, 0 ≤ p.2 → e p = g () (out p) := by
    rintro ⟨x, s⟩ (hs : 0 ≤ s)
    rcases hs.eq_or_lt with rfl | hs'
    · exact (hle _ le_rfl).trans (by rw [hc0, hout0, hρ])
    · exact if_neg (not_le.2 hs')
  have hcont : Continuous e := by
    refine Continuous.if_le (hg.1.continuous.comp c.continuous)
      ((hg.2.1 ()).continuous.comp houtc) continuous_snd continuous_const fun p hp => ?_
    obtain ⟨x, s⟩ := p
    obtain rfl : s = 0 := hp
    exact (congrArg j (hc0 x)).trans ((hρ x).symm.trans (congrArg (g ()) (hout0 x).symm))
  have hnotj : ∀ p : (Circle × Circle) × ℝ, 0 < p.2 → e p ∉ range j := fun p hp h => by
    rw [hge p hp.le, hg.apply_mem_range_iff_norm_eq_one, houtn, max_eq_left hp.le,
      inv_eq_one] at h
    linarith
  have hinj : Function.Injective e := by
    intro p q hpq
    rcases le_or_gt p.2 0 with hp | hp <;> rcases le_or_gt q.2 0 with hq | hq
    · exact hcinj hp hq (hg.1.injective ((hle p hp).symm.trans (hpq.trans (hle q hq))))
    · exact absurd ⟨c p, ((hle p hp).symm.trans hpq)⟩ (hnotj q hq)
    · exact absurd ⟨c q, ((hle q hq).symm.trans hpq.symm)⟩ (hnotj p hp)
    · rw [hge p hp.le, hge q hq.le] at hpq
      have h := (hg.2.1 ()).injective hpq
      have hn := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => ‖(z.1 : ℂ)‖) h
      simp only [houtn, max_eq_left hp.le, max_eq_left hq.le, inv_inj, add_right_inj] at hn
      have hz : ρ p.1 = ρ q.1 := by
        refine Prod.ext (Subtype.ext ?_) (congrArg Prod.snd h :)
        have h1 := congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) h
        simp only [out, hn] at h1
        exact smul_right_injective ℂ (inv_ne_zero (by positivity)) h1
      have hτ : τ p.1 = τ q.1 := hg.1.injective (by rw [← hρ, hz, hρ])
      refine Prod.ext ?_ hn
      have hmem0 : ∀ x : Circle × Circle,
          (x, (0 : ℝ)) ∈ {p : (Circle × Circle) × ℝ | p.2 ≤ 0} := fun x => le_refl (0 : ℝ)
      have h0 := hcinj (hmem0 p.1) (hmem0 q.1) (by rw [hc0, hc0, hτ])
      exact (Prod.ext_iff.1 h0).1
  have hopen : IsOpenMap e := fun S hS => isOpen_iff_mem_nhds.2 fun _ ⟨p, hp, hpe⟩ => by
    obtain ⟨ψ, hψ⟩ := TopManifold.exists_chart_circle_prod_circle p.1
    let χ := (ψ.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph (TopManifold.consCoord 2)
    have hpχ : p ∈ χ.source := ⟨hψ, trivial⟩
    have hopen := (TopManifold.isOpen_image_and_exists_chart_of_injOn hW
      (χ.isOpen_inter_preimage_symm hS)
      (hcont.comp_continuousOn (χ.continuousOn_symm.mono inter_subset_left))
      fun a ha b hb hab => χ.symm.injOn ha.1 hb.1 (hinj hab)).1
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨χ p, ⟨χ.map_source hpχ, ?_⟩, ?_⟩) ?_
    · show χ.symm (χ p) ∈ S
      rwa [χ.left_inv hpχ]
    · show e (χ.symm (χ p)) = _
      rw [χ.left_inv hpχ, hpe]
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hv.2, rfl⟩
  refine ⟨e, .of_continuous_injective_isOpenMap hcont hinj hopen,
    hle, fun p => ⟨fun h => ?_, fun hp => ?_⟩,
    fun p => ⟨fun h => ?_, fun hp => ?_⟩⟩
  · exact le_of_not_gt fun hp => hnotj p hp h
  · exact ⟨c p, (hle p hp).symm⟩
  · by_contra hp
    rw [hle p (le_of_not_ge hp)] at h
    exact hoff p (not_le.1 hp) ((hg.preimage_range ()).subset h)
  · exact ⟨out p, (hge p hp).symm⟩

namespace CyclicSurgery.TorusSplit

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ}
  {T : BoundaryTori P (k + 1)} {TM : BoundaryTori M 1}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold (𝓡∂ 3) ∞ M] in
/-- The collars of the other tori stay off the far side. -/
theorem collar_notMem_far (S : TorusSplit TM T) {i l : Fin k} (hli : l ≠ i)
    (p : (Circle × Circle) × ℝ) : S.collar l p ∉ S.far i := by
  intro hi
  rcases le_or_gt 0 p.2 with hp | hp
  · exact disjoint_left.1 (S.pairwise_disjoint_far hli) ((S.collar_mem_far_iff l p).2 hp) hi
  obtain ⟨_, ⟨x, rfl⟩, hy⟩ :=
    (S.range_inter_far i).subset ⟨(S.collar_mem_range_iff l p).2 hp.le, hi⟩
  -- near such a point there are points off the piece
  have hU : IsOpen (S.collar l '' {q | q.2 < 0}) :=
    (S.isOpenEmbedding_collar l).isOpenMap _ (isOpen_lt continuous_snd continuous_const)
  have hcont : Continuous fun s : ℝ => S.collar i (x, s) :=
    (S.isOpenEmbedding_collar i).continuous.comp (by fun_prop)
  obtain ⟨s, ⟨q, hq, hqs⟩, hs⟩ :=
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hU.preimage hcont).mem_nhds
      (x := (0 : ℝ)) ⟨p, hp, hy.symm.trans (S.collar_zero i x).symm⟩)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)))).exists
  have hqs' : S.collar i (x, s) = S.collar l q := hqs.symm
  have hr : S.collar i (x, s) ∈ range S.incl := by
    rw [hqs']
    exact (S.collar_mem_range_iff l q).2 (le_of_lt hq)
  exact absurd ((S.collar_mem_range_iff i (x, s)).1 hr) (not_le.2 hs)

/-- **A far side replaced by a solid torus.** The filling of the near side of a torus of a split
along this torus is split along the same piece, with the solid torus as this far side and the
other far sides kept. -/
theorem exists_replacement (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : TorusSplit TM T) (i : Fin k)
    [ChartedSpace (EuclideanHalfSpace 3) (S.near i)] (TA : BoundaryTori (S.near i) 2)
    (hTA₀ : ∀ x, (TA.torus 0 x : M) = TM.torus 0 x)
    (hTA₁ : ∀ x, (TA.torus 1 x : M) = S.collar i (x, 0)) {t : ℤ × ℤ} (ht : IsCoprime t.1 t.2) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : T2Space M') (_ : SecondCountableTopology M')
      (_ : CompactSpace M') (_ : ConnectedSpace M')
      (_ : ChartedSpace (EuclideanHalfSpace 3) M') (_ : IsManifold (𝓡∂ 3) ∞ M')
      (TM' : BoundaryTori M' 1) (j : C(S.near i, M')) (S' : TorusSplit TM' T),
      Manifold.IsOrientableB (𝓡∂ 3) M' ∧ (∀ x, j (TA.torus 0 x) = TM'.torus 0 x) ∧
      (∃ hcont : Continuous (TA.curve 1 t.1 t.2), (j.comp ⟨_, hcont⟩).Nullhomotopic) ∧
      (∀ a₀, Function.Surjective (FundamentalGroup.map j a₀)) ∧
      (∀ l, l ≠ i → ∃ φ : S.far l ≃ₜ S'.far l, ∀ x, φ (S.farTorus l x) = S'.farTorus l x) ∧
      ∃ g : closedBall (0 : ℂ) 1 × Circle ≃ₜ S'.far i,
        g '' {x | ‖(x.1 : ℂ)‖ = 1} = range (S'.farTorus i) ∧
        ∀ u, g (solidTorusMeridian u) = S'.farTorus i (u ^ t.1, u ^ t.2) := by
  -- the near side
  have hcut := S.isTorusCut_near i
  have hA : TopManifold.IsTopologicalManifold 3 (S.near i) := .of_chartedSpace
  have hoA : Canon.IsOrientableManifold 3 (S.near i) := by
    obtain ⟨cs, hsm, ho⟩ := hcut.exists_orientedStructure_left hor
    let := cs
    have : IsManifold (𝓡∂ 3) 1 (S.near i) := IsManifold.of_le (n := ∞) (by simp)
    exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace ho
  have : CompactSpace (S.near i) := isCompact_iff_compactSpace.1 hcut.isClosed_left.isCompact
  have := (TopManifold.IsTopologicalManifold.of_chartedSpace
    (n := 3) (X := M)).locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace (S.near i) := hcut.pathConnectedSpace_left
  have hbdA : TopManifold.boundary 3 (S.near i) = range (TA.torus 0) ∪ range (TA.torus 1) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← TA.iUnion_range]
    ext z
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  -- the filling
  obtain ⟨M', _, hW⟩ := exists_isDehnFilling_zpow (ι := Unit) hA (fun _ => TA.torus 1)
    (fun _ => (TA.isEmbedding 1).continuous.isClosedEmbedding (TA.isEmbedding 1).injective)
    (fun a b hab => absurd (Subsingleton.elim a b) hab)
    (fun _ => hbdA ▸ subset_union_right) (fun _ => t.1) (fun _ => t.2) (fun _ => ht)
  obtain ⟨j, g, hg⟩ := hW.exists_gluing
  have hM' := hW.isTopologicalManifold_filling
  have : T2Space M' := hg.t2Space
  have := hM'.secondCountableTopology
  have : CompactSpace M' := hg.compactSpace
  have : ConnectedSpace M' := hg.connectedSpace
  obtain ⟨cs, hsm⟩ := exists_smoothStructure_halfSpace hM'
  let := cs
  have : IsManifold (𝓡∂ 3) 1 M' := IsManifold.of_le (n := ∞) (by simp)
  have hbd : TopManifold.boundary 3 M' = range (j ∘ TA.torus 0) := by
    rw [hg.boundary_eq hA fun _ => hbdA ▸ subset_union_right, hbdA, iUnion_const,
      union_sdiff_right, range_comp,
      sdiff_eq_left.2 (TA.disjoint (by decide : (0 : Fin 2) ≠ 1))]
  let TM' : BoundaryTori M' 1 :=
    { torus := fun _ => j ∘ TA.torus 0
      isEmbedding := fun _ => hg.1.isEmbedding.comp (TA.isEmbedding 0)
      disjoint := fun a b hab => absurd (Subsingleton.elim a b) hab
      iUnion_range := by rw [iUnion_const, ← hbd, TopManifold.boundary_eq_modelBoundary] }
  -- the piece
  let inA : P → S.near i := fun x => ⟨S.incl x, Or.inl (mem_range_self x)⟩
  have hinA : IsClosedEmbedding inA :=
    (IsClosedEmbedding.of_comp_iff hcut.isClosed_left.isClosedEmbedding_subtypeVal).1
      S.isClosedEmbedding_incl
  have hrange : range inA = Subtype.val ⁻¹' range S.incl := by
    ext z
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let incl' : C(P, M') := ⟨j ∘ inA, hg.1.continuous.comp hinA.continuous⟩
  have hincl : ∀ z, j z ∈ range incl' ↔ (z : M) ∈ range S.incl := fun z =>
    ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val (hg.1.injective hx)⟩,
      fun ⟨x, hx⟩ => ⟨x, congrArg j (Subtype.ext hx)⟩⟩
  have hinclj : range incl' ⊆ range j := range_comp_subset_range inA j
  have hτ : ∀ x, TA.torus 1 x = inA (T.torus i.succ x) := fun x =>
    Subtype.ext ((hTA₁ x).trans (S.collar_zero i x))
  have hτfar : ∀ z ∈ range (TA.torus 1), (z : M) ∈ S.far i := by
    rintro _ ⟨x, rfl⟩
    rw [hTA₁]
    exact (S.collar_mem_far_iff i (x, 0)).2 le_rfl
  -- the far sides
  let far' : Fin k → Set M' := fun l =>
    if l = i then range (g ()) else j '' (Subtype.val ⁻¹' S.far l)
  have hfar : ∀ l, l ≠ i → far' l = j '' (Subtype.val ⁻¹' S.far l) := fun l hl => if_neg hl
  have hfari : far' i = range (g ()) := if_pos rfl
  have hfarA : ∀ l, l ≠ i → S.far l ⊆ S.near i := fun l hl x hx =>
    Or.inr (mem_iUnion.2 ⟨⟨l, hl⟩, hx⟩)
  -- the collars
  have hcollar : ∀ l, ∃ e : (Circle × Circle) × ℝ → M', IsOpenEmbedding e ∧
      (∀ x, e (x, 0) = incl' (T.torus l.succ x)) ∧ (∀ p, e p ∈ range incl' ↔ p.2 ≤ 0) ∧
      ∀ p, e p ∈ far' l ↔ 0 ≤ p.2 := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · let c : C((Circle × Circle) × ℝ, S.near l) :=
        ⟨fun p => ⟨S.collar l (p.1, min p.2 0),
          (hcut.mem_left_iff (p.1, min p.2 0)).2 (min_le_right _ _)⟩,
        ((S.isOpenEmbedding_collar l).continuous.comp (by fun_prop)).subtype_mk _⟩
      have hc : ∀ p : (Circle × Circle) × ℝ, p.2 ≤ 0 → (c p : M) = S.collar l p := fun p hp => by
        show S.collar l (p.1, min p.2 0) = S.collar l p
        rw [min_eq_left hp]
      obtain ⟨e, he, hec, hej, heg⟩ := hg.exists_collar hM' c
        (fun x => Subtype.ext (((hc (x, 0) le_rfl)).trans (hTA₁ x).symm))
        (fun p hp q hq hpq => (S.isOpenEmbedding_collar l).injective
          ((hc p hp).symm.trans ((congrArg Subtype.val hpq).trans (hc q hq))))
        (fun p hp hmem => not_le.2 hp ((S.collar_mem_far_iff l p).1 (hc p hp.le ▸ hτfar _ hmem)))
      refine ⟨e, he, fun x => (hec _ le_rfl).trans (congrArg j (Subtype.ext
          ((hc (x, 0) le_rfl).trans (S.collar_zero l x)))),
        fun p => ⟨fun h => (hej p).1 (hinclj h), fun hp => ?_⟩, fun p => hfari ▸ heg p⟩
      rw [hec p hp, hincl, hc p hp]
      exact (S.collar_mem_range_iff l p).2 hp
    · have hmem : ∀ p, S.collar l p ∈ S.near i := fun p =>
        (le_total p.2 0).elim (fun h => Or.inl ((S.collar_mem_range_iff l p).2 h))
          fun h => hfarA l hl ((S.collar_mem_far_iff l p).2 h)
      let c₁ : (Circle × Circle) × ℝ → S.near i := fun p => ⟨S.collar l p, hmem p⟩
      have hc₁ : IsOpenEmbedding c₁ := ⟨.of_comp
          ((S.isOpenEmbedding_collar l).continuous.subtype_mk _) continuous_subtype_val
          (S.isOpenEmbedding_collar l).isEmbedding, by
        rw [show range c₁ = Subtype.val ⁻¹' range (S.collar l) from Set.ext fun z =>
          ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩]
        exact (S.isOpenEmbedding_collar l).isOpen_range.preimage continuous_subtype_val⟩
      have hc₁τ : ∀ p, c₁ p ∈ (⋃ _ : Unit, range (TA.torus 1))ᶜ := fun p h =>
        S.collar_notMem_far hl p (hτfar _ ((mem_iUnion.1 h).choose_spec))
      let c₂ : (Circle × Circle) × ℝ → ((⋃ _ : Unit, range (TA.torus 1))ᶜ : Set (S.near i)) :=
        fun p => ⟨c₁ p, hc₁τ p⟩
      refine ⟨fun p => j (c₁ p), hg.isOpenEmbedding_compl.1.comp (f := c₂) ⟨.of_comp
          (hc₁.continuous.subtype_mk _) continuous_subtype_val hc₁.isEmbedding, ?_⟩,
        fun x => congrArg j (Subtype.ext (S.collar_zero l x)),
        fun p => (hincl _).trans (S.collar_mem_range_iff l p), fun p => ?_⟩
      · rw [show range c₂ = Subtype.val ⁻¹' range c₁ from Set.ext fun z =>
            ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩]
        exact hc₁.isOpen_range.preimage continuous_subtype_val
      · rw [hfar l hl, hg.1.injective.mem_set_image]
        exact S.collar_mem_far_iff l p
  choose collar' hcol hcol0 hcolr hcolf using hcollar
  let S' : TorusSplit TM' T :=
    { incl := incl'
      isClosedEmbedding_incl := hg.1.comp hinA
      incl_torus_zero := fun x =>
        congrArg j (Subtype.ext ((S.incl_torus_zero x).trans (hTA₀ x).symm))
      far := far'
      isClosed_far := fun l => by
        rcases eq_or_ne l i with rfl | hl
        · rw [hfari]; exact (hg.2.1 ()).isClosed_range
        · rw [hfar l hl]
          exact hg.1.isClosedMap _ ((S.isClosed_far l).preimage continuous_subtype_val)
      pairwise_disjoint_far := by
        have hone : ∀ l, l ≠ i → Disjoint (j '' (Subtype.val ⁻¹' S.far l)) (range (g ())) := by
          intro l hl
          rw [disjoint_left]
          rintro _ ⟨z, hz, rfl⟩ h
          exact disjoint_left.1 (S.pairwise_disjoint_far hl) hz
            (hτfar z ((hg.preimage_range ()).subset h))
        intro a b hab
        show Disjoint (far' a) (far' b)
        rcases eq_or_ne a i with rfl | ha
        · rw [hfari, hfar b hab.symm]; exact (hone b hab.symm).symm
        rcases eq_or_ne b i with rfl | hb
        · rw [hfari, hfar a ha]; exact hone a ha
        rw [hfar a ha, hfar b hb, disjoint_image_iff hg.1.injective]
        exact (S.pairwise_disjoint_far hab).preimage _
      range_union_far := eq_univ_of_forall fun y => by
        rcases hg.2.2.2.1.symm.subset (mem_univ y) with ⟨z, rfl⟩ | h
        · rcases z.2 with h | h
          · exact Or.inl ((hincl z).2 h)
          · obtain ⟨⟨l, hl⟩, hzl⟩ := mem_iUnion.1 h
            exact Or.inr (mem_iUnion.2 ⟨l, hfar l hl ▸ mem_image_of_mem j hzl⟩)
        · obtain ⟨⟨⟩, h'⟩ := mem_iUnion.1 h
          exact Or.inr (mem_iUnion.2 ⟨i, hfari ▸ h'⟩)
      range_inter_far := fun l => by
        show range incl' ∩ far' l = incl' '' range (T.torus l.succ)
        rcases eq_or_ne l i with rfl | hl
        · rw [hfari, ← range_comp]
          refine Subset.antisymm (fun y hy => ?_) (range_subset_iff.2 fun x => ?_)
          · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (hg.2.2.2.2.1 ()).subset ⟨hinclj hy.1, hy.2⟩
            exact ⟨x, (congrArg j (hτ x)).symm.trans hx⟩
          · refine ⟨mem_range_self _, ?_⟩
            show j (inA (T.torus l.succ x)) ∈ range (g ())
            rw [← hτ]
            exact (hg.preimage_range ()).symm.subset (mem_range_self x)
        · rw [hfar l hl, show range incl' = j '' range inA from range_comp j inA,
            ← image_inter hg.1.injective, hrange, ← preimage_inter, S.range_inter_far]
          show _ = (j ∘ inA) '' _
          rw [image_comp]
          congr 1
          ext z
          exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, Subtype.ext he⟩,
            fun ⟨x, hx, he⟩ => ⟨x, hx, congrArg Subtype.val he⟩⟩
      collar := collar'
      isOpenEmbedding_collar := hcol
      collar_zero := hcol0
      collar_mem_range_iff := hcolr
      collar_mem_far_iff := hcolf }
  obtain ⟨-, hnull, hsurj⟩ := TA.fillingMap_of_gluing 1 ht hW hg
  refine ⟨M', _, ‹_›, ‹_›, ‹_›, ‹_›, cs, hsm, TM', ⟨j, hg.1.continuous⟩, S',
    hW.isOrientableB hoA, fun _ => rfl, ⟨TA.continuous_curve 1 t.1 t.2, hnull⟩,
    fun a₀ => (hsurj a₀).1, fun l hl => ?_, ?_⟩
  · have hf : IsEmbedding (j ∘ inclusion (hfarA l hl)) :=
      hg.1.isEmbedding.comp (IsEmbedding.inclusion _)
    have hr : range (j ∘ inclusion (hfarA l hl)) = S'.far l := by
      show _ = far' l
      rw [hfar l hl, range_comp, range_inclusion]
      rfl
    refine ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hr), fun x => Subtype.ext ?_⟩
    exact (congrArg j (Subtype.ext (S.collar_zero l x))).trans (hcol0 l x).symm
  · have hr : range (g ()) = S'.far i := hfari.symm
    let G := (hg.2.1 ()).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
    have hG : ∀ z, (G z : M') = g () z := fun z => rfl
    have hv : ∀ x, (S'.farTorus i x : M') = j (TA.torus 1 x) := fun x =>
      (hcol0 i x).trans (congrArg j (hτ x)).symm
    refine ⟨G, ?_, fun u => Subtype.ext ?_⟩
    · refine Subtype.val_injective.image_injective ?_
      rw [image_image, ← range_comp]
      simp only [hG, Function.comp_def, hv]
      rw [hg.2.2.2.2.2.1 ()]
      exact (range_comp j (TA.torus 1)).symm
    · rw [hG, hv]
      exact hg.2.2.2.2.2.2 () u

end CyclicSurgery.TorusSplit

end Manifold3

end
