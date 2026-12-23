/-
The squares of the frontier of a normal fibred submanifold in the balls of thinner slabs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.RawWalls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Thin
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBandSides

/-!
# The frontier in thin balls

In thinner slabs the squares of the frontier grow by the products of their ends with intervals.
The ends fill chords of the trace and every chord is an end on either side: a square touches no
side of a disc over the trace with its interior, as the frontier is a surface.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsNormalFibred.slab_mem_frontier_iff`: in the open slabs the
  frontier is the product of its trace.
* `SkeinStructure.Guts.DiscSystem.IsNormalFibred.exists_frontier_pieces`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m} {C : Set X}

/-- In the open slabs the frontier is the product of its trace. -/
theorem IsNormalFibred.slab_mem_frontier_iff (hC : D.IsNormalFibred C) (i : Fin m)
    (z : closedBall (0 : ℂ) 1) {t : ℝ} (ht : |t| < 1) :
    D.slab i (z, t) ∈ frontier C ↔ D.slab i (z, 0) ∈ frontier C := by
  let f : closedBall (0 : ℂ) 1 × Ioo (-1 : ℝ) 1 → X := fun p => D.slab i (p.1, p.2)
  have hf : IsOpenEmbedding f := (D.isOpenEmbedding_slab i).comp
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hpre : f ⁻¹' frontier C = frontier (D.middleTrace C i) ×ˢ univ := by
    rw [hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
      show f ⁻¹' C = D.middleTrace C i ×ˢ univ from ?_, frontier_prod_univ_eq]
    ext ⟨v, s⟩
    simp only [mem_preimage, mem_prod, mem_univ, and_true, f]
    exact hC.slab_mem_iff i v s (abs_le.2 ⟨s.2.1.le, s.2.2.le⟩)
  have key : ∀ s : Ioo (-1 : ℝ) 1,
      f (z, s) ∈ frontier C ↔ z ∈ frontier (D.middleTrace C i) := fun s => by
    rw [← mem_preimage, hpre]
    simp
  exact (key ⟨t, abs_lt.1 ht⟩).trans (key ⟨0, by norm_num⟩).symm

/-- Two closed sets with the connected sets in their union in one of them. -/
theorem subset_of_isPreconnected {F R L : Set X} (hF : IsClosed F) (hR : IsClosed R)
    (hd : Disjoint F R) (hL : IsPreconnected L) (hsub : L ⊆ F ∪ R) {y : X} (hy : y ∈ L)
    (hyF : y ∈ F) : L ⊆ F :=
  (isPreconnected_iff_subset_of_disjoint_closed.1 hL F R hF hR hsub
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h => disjoint_left.1 hd hyF (h hy)

variable [T2Space X] [CompactSpace X]

/-- **The squares of the frontier in thin balls.** -/
theorem IsNormalFibred.exists_frontier_pieces (hX : IsPared P) (hC : D.IsNormalFibred C) {k₀ l : ℕ}
    {a : Fin k₀ → C(Circle × I, X)} {q : Fin l → C(I × I, X)} (H : IsBandFamily P a q)
    (hfr : (⋃ i, range (a i)) = frontier C) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hε : ε ≤ 1 / 4)
    {S R : Set X} (hR : IsClosed R) (hS : S = frontier C ∪ R) (hdR : Disjoint (frontier C) R)
    (K : Chords (D.thin h0 h1) S) :
    ∃ (n : ℕ) (c : Fin n → C(I × I, X)), (∀ p, IsEmbedding (c p)) ∧
      (∀ p x, c p x ∈ P ↔ x.2 = 0 ∨ x.2 = 1) ∧
      (⋃ p, range (c p)) = frontier C ∩ (D.thin h0 h1).cut ∧
      (Pairwise fun p p' => Disjoint (range (c p)) (range (c p'))) ∧
      (∀ p x i b z, c p x = (D.thin h0 h1).side i b z → x.1 = 0 ∨ x.1 = 1) ∧
      (∀ p x, c p x ∈ parabolic P → x.1 = 0 ∨ x.1 = 1) ∧
      (∀ p u, u = 0 ∨ u = 1 → K.IsRawEnd (c p) u) ∧
      (∀ p, ∃ d : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding d ∧ range d ⊆ (D.thin h0 h1).cut ∧
        IsOpen (Subtype.val ⁻¹' range d : Set (D.thin h0 h1).cut) ∧
        (range fun z => d (z, 0)) = range (c p)) ∧
      ∀ p, ∃ v : Bool → Fin m × Bool, v false ≠ v true ∧
        ∀ e u, c p (if e then 1 else 0, u) ∈ range ((D.thin h0 h1).side (v e).1 (v e).2) := by
  classical
  have hCcl := hC.isFibred.1
  have hFc : IsClosed (frontier C) := isClosed_frontier
  -- the trace
  have htr : ∀ i z, D.slab i (z, 0) ∈ frontier C →
      ∃ k, K.disc k = i ∧ z ∈ range (K.chord k) := fun i z h =>
    (K.slab_mem_iff i z 0 (by norm_num)).1
      (hS.symm.subset (Or.inl (show D.slab i (z, ε * 0) ∈ frontier C by rwa [mul_zero])))
  let F : Fin K.count → Prop := fun k => D.slab (K.disc k) (K.chord k 0, 0) ∈ frontier C
  have hall : ∀ k u, D.slab (K.disc k) (K.chord k u, 0) ∈ frontier C → ∀ v,
      D.slab (K.disc k) (K.chord k v, 0) ∈ frontier C := fun k u hu v => by
    refine subset_of_isPreconnected hFc hR hdR (isPreconnected_range (f := fun w : I =>
      D.slab (K.disc k) (K.chord k w, 0)) ((D.isOpenEmbedding_slab _).continuous.comp
        (by fun_prop))) ?_ ⟨u, rfl⟩ hu ⟨v, rfl⟩
    rintro _ ⟨w, rfl⟩
    have h := hS.subset (K.slab_chord_mem k w (t := 0) (by norm_num))
    rwa [show (D.thin h0 h1).slab (K.disc k) (K.chord k w, 0) =
        D.slab (K.disc k) (K.chord k w, 0) from
      congrArg (fun r => D.slab (K.disc k) (K.chord k w, r)) (mul_zero ε)] at h
  -- the squares
  have hA : ∀ i, IsClosed (range (a i)) := fun i => (isCompact_range (a i).continuous).isClosed
  have hAd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)) := fun i j h =>
    H.disjoint (i := Sum.inl i) (j := Sum.inl j) (fun h' => h (Sum.inl_injective h'))
  have hAcomp : ∀ {L : Set X}, IsPreconnected L → L ⊆ frontier C → ∀ {y i}, y ∈ L →
      y ∈ range (a i) → L ⊆ range (a i) := fun hL hsub y i hy hyi =>
    (hL.subset_connectedComponentIn hy (hfr.symm ▸ hsub)).trans
      (connectedComponentIn_iUnion_eq_of_pairwise_disjoint
        (fun i => isConnected_range (a i).continuous) hA hAd hyi).subset
  let 𝒬 : Set (Set X) := (fun x => connectedComponentIn (frontier C ∩ D.cut) x) ''
    (frontier C ∩ D.cut)
  -- a side of a chord of the frontier
  have hclos : ∀ k, F k → ∀ b u (r : ℝ), |r| ≤ 1 → D.slab (K.disc k) (K.chord k u, r) ∈ frontier C
      ∧ D.side (K.disc k) b (K.chord k u) ∈ frontier C ∩ D.cut := by
    intro k hk b u r hr
    have hline : ∀ s ∈ Icc (-1 : ℝ) 1, D.slab (K.disc k) (K.chord k u, s) ∈ frontier C :=
        fun s hs => by
      have hmaps : MapsTo (fun s => D.slab (K.disc k) (K.chord k u, s)) (Ioo (-1) 1)
          (frontier C) := fun s hs => (hC.slab_mem_frontier_iff _ _ (abs_lt.2 hs)).2 (hall k 0 hk u)
      have := hmaps.closure ((D.isOpenEmbedding_slab _).continuous.comp
        (continuous_const.prodMk continuous_id)) (show s ∈ closure (Ioo (-1 : ℝ) 1) by
          rwa [closure_Ioo (by norm_num)])
      rwa [hFc.closure_eq] at this
    exact ⟨hline r (abs_le.1 hr), hline _ (by cases b <;> simp [height]),
      range_side_subset_cut _ _ ⟨_, rfl⟩⟩
  -- the vertical sides of a square fill chords
  have : LocallyPathConnectedSpace (Circle × I) :=
    (TopManifold.isTopologicalManifold_circle.prod_one
      TopManifold.isTopologicalManifold_unitInterval).locallyPathConnectedSpace
  have hsurf : ∀ p : Circle × I, ∃ ψ : OpenPartialHomeomorph (Circle × I) (EuclideanHalfSpace 2),
      p ∈ ψ.source := fun p => TopManifold.exists_halfSpaceChart_prod' (k := 1) (m := 1)
    (TopManifold.exists_chart_circle p.1) (TopManifold.exists_halfSpaceChart_unitInterval p.2)
  have hend : ∀ {c : C(I × I, X)}, IsEmbedding c → (∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) →
      ∀ {x}, range c = connectedComponentIn (frontier C ∩ D.cut) x → ∀ {e : I}, e = 0 ∨ e = 1 →
      ∀ {i b}, (∀ u, c (e, u) ∈ range (D.side i b)) → ∃ l, K.disc l = i ∧ F l ∧
        range (verticalSide c e) = D.side i b '' range (K.chord l) := by
    intro c hc hcP x hcx e he i b hside
    choose z hz using hside
    have hcsub : range c ⊆ frontier C ∩ D.cut := hcx ▸ connectedComponentIn_subset _ _
    have hzc : Continuous z := ((D.isOpenEmbedding_slab i).isEmbedding.comp
      (isEmbedding_prodMkLeft _)).continuous_iff.2 (by
        rw [show (D.slab i ∘ fun y => (y, height b)) ∘ z = fun u => c (e, u) from funext hz]
        fun_prop)
    -- inside, the trace is below
    have hzS : ∀ u : I, u ≠ 0 → u ≠ 1 → D.slab i (z u, 0) ∈ frontier C := by
      intro u hu0 hu1
      by_contra hn
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hfr.symm.subset (hcsub (mem_range_self (e, u))).1)
      obtain ⟨y₀, hy₀⟩ := hj
      have hVo : IsOpen {v | D.slab i (v, 0) ∈ frontier C}ᶜ :=
        (hFc.preimage ((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop))).isOpen_compl
      let U : Set X := D.slab i '' ({v | D.slab i (v, 0) ∈ frontier C}ᶜ ×ˢ
        Ioo (height b - 1 / 2) (height b + 1 / 2))
      have hU : IsOpen U := (D.isOpenEmbedding_slab i).isOpenMap _ (hVo.prod isOpen_Ioo)
      have hUcut : U ∩ frontier C ⊆ D.cut := by
        rintro _ ⟨⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩, hf⟩
        refine (slab_mem_cut_iff i (v, t)).2 fun htt => hv ?_
        exact (hC.slab_mem_frontier_iff i v (abs_lt.2 htt)).1 hf
      let O : Set (Circle × I) := connectedComponentIn (a j ⁻¹' U) y₀
      have hOU : IsOpen (a j ⁻¹' U) := hU.preimage (a j).continuous
      have hy₀U : y₀ ∈ a j ⁻¹' U := by
        rw [mem_preimage, hy₀, ← hz u]
        exact ⟨(z u, height b), ⟨hn, by simp, by simp⟩, rfl⟩
      have hO : IsOpen O := hOU.connectedComponentIn
      have hOc : a j '' O ⊆ range c := by
        rw [hcx, connectedComponentIn_eq (x := x) (hcx.subset (mem_range_self (e, u)))]
        refine ((isPreconnected_connectedComponentIn.image _
          (a j).continuous.continuousOn).subset_connectedComponentIn
            ⟨y₀, mem_connectedComponentIn hy₀U, hy₀⟩ ?_)
        rintro _ ⟨y, hy, rfl⟩
        have hyU : a j y ∈ U := connectedComponentIn_subset (a j ⁻¹' U) y₀ hy
        have hyF : a j y ∈ frontier C := hfr.subset (mem_iUnion.2 ⟨j, y, rfl⟩)
        exact ⟨hyF, hUcut ⟨hyU, hyF⟩⟩
      have hsubA : range c ⊆ range (a j) := hAcomp (isPreconnected_range c.continuous)
        (fun y hy => (hcsub hy).1) (mem_range_self (e, u)) ⟨y₀, hy₀⟩
      choose g hg using fun p => hsubA (mem_range_self p)
      have hgc : Continuous g := (H.annulus j).1.continuous_iff.2 (by
        rw [show ⇑(a j) ∘ g = ⇑c from funext hg]
        exact c.continuous)
      have hge : IsEmbedding g := .of_comp hgc (a j).continuous (by
        rw [show ⇑(a j) ∘ g = ⇑c from funext hg]
        exact hc)
      have hO' : IsOpen (g ⁻¹' O) := hO.preimage hgc
      have hopen : IsOpenEmbedding fun p : g ⁻¹' O => g p := by
        refine ⟨hge.comp IsEmbedding.subtypeVal, ?_⟩
        convert hO using 1
        rw [show (fun p : g ⁻¹' O => g p) = g ∘ Subtype.val from rfl, range_comp, Subtype.range_coe,
          image_preimage_eq_inter_range, inter_eq_left]
        intro y hy
        obtain ⟨p, hp⟩ := hOc ⟨y, hy, rfl⟩
        exact ⟨p, (H.annulus j).1.injective ((hg p).trans hp)⟩
      have hgu : g (e, u) = y₀ := (H.annulus j).1.injective ((hg _).trans hy₀.symm)
      have hmem : (e, u) ∈ g ⁻¹' O := by rw [mem_preimage, hgu]; exact mem_connectedComponentIn hy₀U
      have hb : (e, u) ∈ TopManifold.boundary 2 (I × I) := by
        rw [boundary_unitSquare]
        exact Or.inl he
      have := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hopen ⟨_, hmem⟩).2
        ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hO'.isOpenEmbedding_subtypeVal
          ⟨_, hmem⟩).1 hb)
      change g (e, u) ∈ _ at this
      rw [hgu, TopManifold.boundary_circle_prod_unitInterval] at this
      have hP : c (e, u) ∈ P := hy₀ ▸ ((H.annulus j).2.2 y₀).2 this
      rcases (hcP _).1 hP with h | h
      exacts [hu0 h, hu1 h]
    have hzS' : ∀ u, D.slab i (z u, 0) ∈ frontier C := by
      have hd : Dense {u : I | u ≠ 0 ∧ u ≠ 1} := by
        refine Subtype.dense_iff.2 fun r hr => ?_
        have : r ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
        refine closure_mono (fun s hs => ?_) this
        exact ⟨⟨s, Ioo_subset_Icc_self hs⟩,
          ⟨fun h => hs.1.ne' (congrArg Subtype.val h), fun h => hs.2.ne (congrArg Subtype.val h)⟩,
          rfl⟩
      intro u
      have hcl : IsClosed {u | D.slab i (z u, 0) ∈ frontier C} :=
        hFc.preimage ((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop))
      exact (hd.mono fun v hv => hzS v hv.1 hv.2).closure_eq.symm.subset (mem_univ u) |>
        hcl.closure_subset
    have hzi : Function.Injective z := fun u v h =>
      congrArg Prod.snd (hc.injective (show c (e, u) = c (e, v) by rw [← hz, ← hz, h]))
    have hrim : ∀ u, u = 0 ∨ u = 1 → ‖(z u : ℂ)‖ = 1 := fun u hu =>
      ((D.slab_mem_iff i (z u, height b)).1
        (by rw [show D.slab i (z u, height b) = c (e, u) from hz u]; exact (hcP _).2 hu)).1
    obtain ⟨k, hk, hr⟩ := K.exists_range_eq i (γ := ⟨z, hzc⟩) hzi (fun u => htr i _ (hzS' u))
      (hrim 0 (Or.inl rfl)) (hrim 1 (Or.inr rfl))
    refine ⟨k, hk, ?_, ?_⟩
    · obtain ⟨u, hu⟩ : K.chord k 0 ∈ range z := hr.symm.subset (mem_range_self 0)
      show D.slab (K.disc k) (K.chord k 0, 0) ∈ frontier C
      rw [← hu, hk]
      exact hzS' u
    · rw [← hr, ← range_comp]
      exact congrArg range (funext fun u => (hz u).symm)
  -- finitely many squares, by the chords at their ends
  have hmem𝒬 : ∀ Q ∈ 𝒬, ∃ (c : C(I × I, X)) (w : Bool → Fin K.count × Bool),
      IsEmbedding c ∧ range c = Q ∧ (∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (K.disc (w false).1, (w false).2) ≠ (K.disc (w true).1, (w true).2) ∧
      (∀ e, F (w e).1 ∧ range (verticalSide c (if e then 1 else 0)) =
        D.side (K.disc (w e).1) (w e).2 '' range (K.chord (w e).1)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, v, v', hne, hce, hcx, hv, hv', hcP⟩ := hC.square x hx
    obtain ⟨l₁, e₁, f₁, r₁⟩ := hend hce hcP hcx (Or.inl rfl) (fun u => hv u)
    obtain ⟨l₂, e₂, f₂, r₂⟩ := hend hce hcP hcx (Or.inr rfl) (fun u => hv' u)
    refine ⟨c, fun e => if e then (l₂, v'.2) else (l₁, v.2), hce, hcx, hcP, ?_, fun e => ?_⟩
    · simpa [e₁, e₂] using hne
    · cases e
      · exact ⟨f₁, by simpa [e₁] using r₁⟩
      · exact ⟨f₂, by simpa [e₂] using r₂⟩
  have h𝒬fin : 𝒬.Finite := by
    refine (finite_range fun w : Fin K.count × Bool => connectedComponentIn (frontier C ∩ D.cut)
      (D.side (K.disc w.1) w.2 (K.chord w.1 0))).subset fun Q hQ => ?_
    obtain ⟨c, w, -, hcQ, -, -, hw⟩ := hmem𝒬 Q hQ
    obtain ⟨x, -, rfl⟩ := hQ
    refine ⟨w false, (connectedComponentIn_eq ?_).symm⟩
    dsimp only at hcQ
    rw [← hcQ]
    obtain ⟨u, hu⟩ := (hw false).2.symm.subset ⟨_, mem_range_self 0, rfl⟩
    exact ⟨_, hu⟩
  have := h𝒬fin.to_subtype
  let n := Nat.card 𝒬
  let Qs : Fin n → 𝒬 := (Finite.equivFin 𝒬).symm
  have hQs : Function.Bijective Qs := (Finite.equivFin 𝒬).symm.bijective
  choose c w hce hcr hcP hwne hwF hwr using fun p => hmem𝒬 (Qs p).1 (Qs p).2
  have hsubFC : ∀ p, range (c p) ⊆ frontier C ∩ D.cut := fun p => by
    obtain ⟨x, -, hx⟩ := (Qs p).2
    rw [hcr, ← hx]
    exact connectedComponentIn_subset _ _
  have hQeq : ∀ p p' y, y ∈ range (c p) → y ∈ range (c p') → p = p' := fun p p' y hy hy' => by
    refine hQs.1 (Subtype.ext ?_)
    obtain ⟨x, -, hx⟩ := (Qs p).2
    obtain ⟨x', -, hx'⟩ := (Qs p').2
    dsimp only at hx hx'
    rw [hcr, ← hx] at hy
    rw [hcr, ← hx'] at hy'
    rw [← hx, ← hx', connectedComponentIn_eq hy, connectedComponentIn_eq hy']
  -- every chord of the frontier is an end on either side
  have hclaim : ∀ k b, F k → ∃ p e, w p e = (k, b) := by
    intro k b hk
    let u₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let y := D.side (K.disc k) b (K.chord k u₀)
    have hy : y ∈ frontier C ∩ D.cut := (hclos k hk b u₀ 0 (by norm_num)).2
    obtain ⟨p, hp⟩ := hQs.2 ⟨_, y, hy, rfl⟩
    obtain ⟨⟨r, v⟩, hrv⟩ : y ∈ range (c p) := by
      rw [hcr, hp]
      exact mem_connectedComponentIn hy
    by_cases hr : r = 0 ∨ r = 1
    · obtain ⟨e, rfl⟩ : ∃ e : Bool, (if e then 1 else 0) = r :=
        hr.elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩
      obtain ⟨_, ⟨v', rfl⟩, hv'⟩ := (hwr p e).subset (mem_range_self v)
      obtain ⟨h1, h2, h3⟩ := side_eq_side_iff.1 (hv'.trans hrv)
      refine ⟨p, e, Prod.ext (by_contra fun hne => ?_) h2⟩
      exact disjoint_left.1 (K.disjoint_chord hne h1) (mem_range_self v') (h3 ▸ mem_range_self u₀)
    exfalso
    by_cases hv : v = 0 ∨ v = 1
    · have hP : D.side (K.disc k) b (K.chord k u₀) ∈ P := by
        show y ∈ P
        rw [← hrv]
        exact (hcP p _).2 hv
      have := ((D.slab_mem_iff _ _).1 hP).1
      rcases (K.norm_chord k u₀).1 this with h | h <;>
        · have := congrArg Subtype.val h
          norm_num [u₀] at this
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hfr.symm.subset (hsubFC p (mem_range_self (r, v))).1)
    have hsubA : range (c p) ⊆ range (a j) := hAcomp (isPreconnected_range (c p).continuous)
      (fun y hy => (hsubFC p hy).1) (mem_range_self (r, v)) hj
    choose g hg using fun x => hsubA (mem_range_self x)
    have hgc : Continuous g := (H.annulus j).1.continuous_iff.2 (by
      rw [show ⇑(a j) ∘ g = ⇑(c p) from funext hg]
      exact (c p).continuous)
    have hgi : Function.Injective g := fun x x' h => (hce p).injective (by rw [← hg, ← hg, h])
    simp only [not_or] at hr hv
    have hO := isOpen_image_openSquare hsurf hgc hgi
    set O := g '' {x : I × I | (x.1 ≠ 0 ∧ x.1 ≠ 1) ∧ x.2 ≠ 0 ∧ x.2 ≠ 1}
    let L : ℝ → X := fun s => D.slab (K.disc k) (K.chord k u₀, s)
    have hL : Continuous L := (D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)
    have hLsub : L '' Icc (-1) 1 ⊆ range (a j) :=
      hAcomp (isPreconnected_Icc.image _ hL.continuousOn)
        (by rintro _ ⟨s, hs, rfl⟩; exact (hclos k hk b u₀ s (abs_le.2 hs)).1)
        ⟨height b, by cases b <;> simp [height], rfl⟩ (by rw [hrv] at hj; exact hj)
    choose γ hγ using fun s : Icc (-1 : ℝ) 1 => hLsub ⟨s, s.2, rfl⟩
    have hγc : Continuous γ := (H.annulus j).1.continuous_iff.2 (by
      rw [show ⇑(a j) ∘ γ = fun s : Icc (-1 : ℝ) 1 => L s from funext hγ]
      exact hL.comp continuous_subtype_val)
    let h₀ : Icc (-1 : ℝ) 1 := ⟨height b, by cases b <;> simp [height]⟩
    have hh₀ : γ h₀ ∈ O := ⟨(r, v), ⟨hr, hv⟩,
      (H.annulus j).1.injective (by rw [hg, hγ]; exact hrv)⟩
    obtain ⟨s, hs, hsO⟩ : ∃ s : Icc (-1 : ℝ) 1, |(s : ℝ)| < 1 ∧ γ s ∈ O := by
      have hd : Dense {s : Icc (-1 : ℝ) 1 | |(s : ℝ)| < 1} := by
        refine Subtype.dense_iff.2 fun t ht => ?_
        have : t ∈ closure (Ioo (-1 : ℝ) 1) := by rwa [closure_Ioo (by norm_num)]
        refine closure_mono ?_ this
        intro s hs
        exact ⟨⟨s, Ioo_subset_Icc_self hs⟩, abs_lt.2 hs, rfl⟩
      obtain ⟨s, h1, h2⟩ := hd.inter_open_nonempty _ (hO.preimage hγc) ⟨h₀, hh₀⟩
      exact ⟨s, h2, h1⟩
    obtain ⟨x, -, hx⟩ := hsO
    have hcut : L s ∈ D.cut := by
      rw [← hγ s, ← hx, hg]
      exact (hsubFC p (mem_range_self _)).2
    exact (slab_mem_cut_iff _ _).1 hcut (abs_lt.1 hs)
  -- the squares grown into the slabs
  have hzex : ∀ p e, ∃ z : C(I, closedBall (0 : ℂ) 1),
      (∀ u, D.side (K.disc (w p e).1) (w p e).2 (z u) = c p (if e then 1 else 0, u)) ∧
      range z = range (K.chord (w p e).1) := by
    intro p e
    choose z hz using fun u => (hwr p e).subset (mem_range_self u)
    have hemb : IsEmbedding (D.side (K.disc (w p e).1) (w p e).2) :=
      (D.isOpenEmbedding_slab _).isEmbedding.comp (isEmbedding_prodMkLeft _)
    have hzc : Continuous z := hemb.continuous_iff.2 (by
      rw [show D.side (K.disc (w p e).1) (w p e).2 ∘ z = verticalSide (c p) (if e then 1 else 0)
        from funext fun u => (hz u).2]
      exact ContinuousMap.continuous _)
    refine ⟨⟨z, hzc⟩, fun u => (hz u).2, hemb.injective.image_injective ?_⟩
    rw [← range_comp, ← hwr p e]
    exact congrArg range (funext fun u => (hz u).2)
  choose zc hzc hzr using hzex
  let T : Fin n → I × I → X := fun p x =>
    if (x.1 : ℝ) ≤ 1 / 3 then D.slab (K.disc (w p false).1) (zc p false x.2,
      height (w p false).2 * (ε + 3 * x.1 * (1 - ε)))
    else if (x.1 : ℝ) ≤ 2 / 3 then c p (projIcc 0 1 zero_le_one (3 * (x.1 : ℝ) - 1), x.2)
    else D.slab (K.disc (w p true).1) (zc p true x.2,
      height (w p true).2 * (1 - (3 * (x.1 : ℝ) - 2) * (1 - ε)))
  have hTc : ∀ p, Continuous (T p) := fun p => by
    refine continuous_if_le (by fun_prop) continuous_const
      ((D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)).continuousOn
      (Continuous.continuousOn (continuous_if_le (by fun_prop) continuous_const
        ((c p).continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
          continuous_snd)).continuousOn
        ((D.isOpenEmbedding_slab _).continuous.comp (by fun_prop)).continuousOn ?_)) ?_
    · intro x hx
      have e1 : projIcc 0 1 zero_le_one (3 * (x.1 : ℝ) - 1) = 1 :=
        (projIcc_of_right_le _ (by rw [hx]; norm_num)).trans (Subtype.ext rfl)
      rw [e1, hx, show height (w p true).2 * (1 - (3 * (2 / 3 : ℝ) - 2) * (1 - ε)) =
        height (w p true).2 by ring]
      exact (hzc p true x.2).symm
    · intro x hx
      have e1 : projIcc 0 1 zero_le_one (3 * (x.1 : ℝ) - 1) = 0 :=
        (projIcc_of_le_left _ (by rw [hx]; norm_num)).trans (Subtype.ext rfl)
      rw [hx, if_pos (by norm_num), ← hx, e1, hx,
        show height (w p false).2 * (ε + 3 * (1 / 3 : ℝ) * (1 - ε)) = height (w p false).2 by ring]
      exact hzc p false x.2
  -- what a point of a grown square is
  have hlev : ∀ {b : Bool} {r : ℝ}, 0 ≤ r → |height b * r| = r := fun {b r} hr => by
    cases b <;> simp [height, abs_of_nonneg hr]
  have hlevinj : ∀ {b b' : Bool} {r r' : ℝ}, 0 < r → 0 < r' → height b * r = height b' * r' →
      b = b' ∧ r = r' := fun {b b' r r'} hr hr' h => by
    cases b <;> cases b' <;> simp only [height, Bool.false_eq_true, if_false, if_true] at h <;>
      first | exact ⟨rfl, by linarith⟩ | (exfalso; linarith)
  have hcases : ∀ p (x : I × I), (∃ r, ε ≤ r ∧ r < 1 ∧ ∃ e : Bool,
        T p x = D.slab (K.disc (w p e).1) (zc p e x.2, height (w p e).2 * r) ∧
        (x.1 : ℝ) = (if e then 1 - (r - ε) / (3 * (1 - ε)) else (r - ε) / (3 * (1 - ε)))) ∨
      (1 / 3 ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ 2 / 3 ∧
        T p x = c p (projIcc 0 1 zero_le_one (3 * (x.1 : ℝ) - 1), x.2)) := by
    intro p x
    have h1' : 0 < 1 - ε := by linarith
    rcases lt_trichotomy (x.1 : ℝ) (1 / 3) with h | h | h
    · refine Or.inl ⟨ε + 3 * x.1 * (1 - ε), by nlinarith [x.1.2.1], by nlinarith, false, ?_, ?_⟩
      · simp only [T, if_pos h.le]
      · simp only [Bool.false_eq_true, if_false]
        field_simp
        ring
    · refine Or.inr ⟨h.ge, by linarith, ?_⟩
      simp only [T, if_pos h.le]
      rw [h, show height (w p false).2 * (ε + 3 * (1 / 3) * (1 - ε)) = height (w p false).2 by ring,
        show projIcc 0 1 zero_le_one (3 * (1 / 3 : ℝ) - 1) = 0 from
          (projIcc_of_le_left _ (by norm_num)).trans (Subtype.ext rfl)]
      exact hzc p false x.2
    · rcases le_or_gt (x.1 : ℝ) (2 / 3) with h' | h'
      · exact Or.inr ⟨h.le, h', by simp only [T, if_neg h.not_ge, if_pos h']⟩
      · refine Or.inl ⟨1 - (3 * (x.1 : ℝ) - 2) * (1 - ε), by nlinarith [x.1.2.2], by nlinarith,
          true, ?_, ?_⟩
        · simp only [T, if_neg h.not_ge, if_neg h'.not_ge]
        · simp only [if_true]
          field_simp
          ring
  have hmid : ∀ {i z r} {b : Bool}, 0 ≤ r → r < 1 →
      D.slab i (z, height b * r) ∉ D.cut := fun {i z r b} hr hr' h =>
    (slab_mem_cut_iff _ _).1 h (abs_lt.1 (by rwa [hlev hr]))
  have hcut' : ∀ y ∈ D.cut, y ∈ (D.thin h0 h1).cut := fun y hy => by
    rw [thin_cut]
    rintro i ⟨⟨z, t⟩, ht, rfl⟩
    exact (slab_mem_cut_iff _ _).1 hy ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hslab' : ∀ i z t, D.slab i (z, t) ∈ (D.thin h0 h1).cut ↔ ε ≤ |t| := fun i z t => by
    have e : D.slab i (z, t) = (D.thin h0 h1).slab i (z, t / ε) := by
      show _ = D.slab i (z, ε * (t / ε))
      rw [mul_div_cancel₀ _ h0.ne']
    rw [e, slab_mem_cut_iff, mem_Ioo, ← abs_lt, abs_div, abs_of_pos h0, div_lt_one h0, not_lt]
  have hin : ∀ p x, T p x ∈ frontier C ∩ (D.thin h0 h1).cut := fun p x => by
    rcases hcases p x with ⟨r, hr, hr', e, he, -⟩ | ⟨-, -, he⟩ <;> rw [he]
    · obtain ⟨u, hu⟩ := (hzr p e).subset (mem_range_self x.2)
      rw [← hu]
      exact ⟨(hclos _ (hwF p e) true u _ (by rw [hlev (by linarith)]; linarith)).1,
        (hslab' _ _ _).2 (by rw [hlev (by linarith)]; exact hr)⟩
    · exact ⟨(hsubFC p (mem_range_self _)).1, hcut' _ (hsubFC p (mem_range_self _)).2⟩
  have hTc' : ∀ p e u, T p (if e then 1 else 0, u) =
      (D.thin h0 h1).side (K.disc (w p e).1) (w p e).2 (zc p e u) := fun p e u => by
    show _ = D.slab _ (_, ε * height (w p e).2)
    cases e
    · simp only [T, Bool.false_eq_true, if_false, Icc.coe_zero]
      rw [if_pos (by norm_num)]
      exact congrArg (fun r => D.slab _ (_, r)) (by ring)
    · simp only [T, if_true, Icc.coe_one]
      rw [if_neg (by norm_num), if_neg (by norm_num)]
      exact congrArg (fun r => D.slab _ (_, r)) (by ring)
  have hsame : ∀ p p' (e e' : Bool) (u u' : I),
      D.side (K.disc (w p e).1) (w p e).2 (zc p e u) =
        D.side (K.disc (w p' e').1) (w p' e').2 (zc p' e' u') → p = p' ∧ e = e' ∧ u = u' := by
    intro p p' e e' u u' h
    rw [hzc, hzc] at h
    obtain rfl : p = p' := hQeq p p' _ (mem_range_self _) ⟨_, h.symm⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hce p).injective h)
    refine ⟨rfl, ?_, h2⟩
    revert h1
    cases e <;> cases e' <;> simp
  have hTeq : ∀ p p' x x', T p x = T p' x' → p = p' ∧ x = x' := by
    intro p p' x x' h
    rcases hcases p x with ⟨r, hr, hr1, e, he, hx⟩ | ⟨hl, hu, he⟩ <;>
      rcases hcases p' x' with ⟨r', hr', hr1', e', he', hx'⟩ | ⟨hl', hu', he'⟩ <;>
      rw [he, he'] at h
    · have hi : K.disc (w p e).1 = K.disc (w p' e').1 := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
      rw [hi] at h
      obtain ⟨hz, ht⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective h)
      obtain ⟨hb, rfl⟩ := hlevinj (by linarith) (by linarith) ht
      obtain ⟨rfl, rfl, hu⟩ := hsame p p' e e' x.2 x'.2 (by rw [hi, hb, hz])
      exact ⟨rfl, Prod.ext (Subtype.ext (hx.trans hx'.symm)) hu⟩
    · exact absurd (h ▸ (hsubFC p' (mem_range_self _)).2) (hmid (by linarith) hr1)
    · exact absurd (h.symm ▸ (hsubFC p (mem_range_self _)).2) (hmid (by linarith) hr1')
    · obtain rfl := hQeq p p' _ (mem_range_self _) ⟨_, h.symm⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj ((hce p).injective h)
      refine ⟨rfl, Prod.ext (Subtype.ext ?_) h2⟩
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩,
        projIcc_of_mem _ ⟨by linarith, by linarith⟩] at h1
      have := congrArg Subtype.val h1
      simp only at this
      linarith
  let c' : Fin n → C(I × I, X) := fun p => ⟨T p, hTc p⟩
  have hc'e : ∀ p, IsEmbedding (c' p) := fun p =>
    ((hTc p).isClosedEmbedding fun x x' h => (hTeq p p x x' h).2).isEmbedding
  have hunion : (⋃ p, range (c' p)) = frontier C ∩ (D.thin h0 h1).cut := by
    refine Subset.antisymm (iUnion_subset fun p => range_subset_iff.2 (hin p)) fun y hy => ?_
    by_cases hyc : y ∈ D.cut
    · obtain ⟨p, hp⟩ := hQs.2 ⟨_, y, ⟨hy.1, hyc⟩, rfl⟩
      obtain ⟨⟨r, v⟩, hrv⟩ : y ∈ range (c p) := by
        rw [hcr, hp]
        exact mem_connectedComponentIn (show y ∈ frontier C ∩ D.cut from ⟨hy.1, hyc⟩)
      refine mem_iUnion.2 ⟨p, ⟨((⟨(1 + r) / 3, by linarith [r.2.1], by linarith [r.2.2]⟩ : I), v),
        ?_⟩⟩
      show T p _ = y
      have hsimp : ∀ hh : (1 + (r : ℝ)) / 3 ∈ I, T p (⟨_, hh⟩, v) = c p (r, v) := fun hh => by
        rcases hcases p (⟨_, hh⟩, v) with ⟨s, hs, hs1, e, -, hx⟩ | ⟨-, -, he⟩
        · exfalso
          have h3 : (s - ε) / (3 * (1 - ε)) < 1 / 3 := by
            rw [div_lt_iff₀ (by linarith)]
            linarith
          simp only at hx
          cases e <;> simp at hx <;> linarith [r.2.1, r.2.2]
        · rw [he]
          congr 2
          simp only
          rw [show 3 * ((1 + (r : ℝ)) / 3) - 1 = r by ring, projIcc_val]
      exact (hsimp _).trans hrv
    · simp only [cut, mem_ofPred_eq, not_forall, not_not] at hyc
      obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := hyc
      have ht' : |t| < 1 := abs_lt.2 ht
      obtain ⟨k, rfl, u, rfl⟩ := htr i z ((hC.slab_mem_frontier_iff i z ht').1 hy.1)
      have hk : F k := hall k u ((hC.slab_mem_frontier_iff _ _ ht').1 hy.1) 0
      have hε' := (hslab' _ _ _).1 hy.2
      obtain ⟨b, hb⟩ : ∃ b, height b * |t| = t := by
        rcases le_or_gt 0 t with h | h
        · exact ⟨true, by simp [height, abs_of_nonneg h]⟩
        · exact ⟨false, by simp [height, abs_of_neg h]⟩
      obtain ⟨p, e, hpe⟩ := hclaim k b hk
      obtain ⟨v, hv⟩ : K.chord k u ∈ range (zc p e) := by
        rw [hzr, hpe]
        exact mem_range_self u
      have hmem : (if e then 1 - (|t| - ε) / (3 * (1 - ε)) else (|t| - ε) / (3 * (1 - ε))) ∈ I := by
        have h3 : (|t| - ε) / (3 * (1 - ε)) < 1 / 3 := by
          rw [div_lt_iff₀ (by linarith)]
          linarith
        have h4 : 0 ≤ (|t| - ε) / (3 * (1 - ε)) := div_nonneg (by linarith) (by linarith)
        cases e <;> constructor <;> simp <;> linarith
      refine mem_iUnion.2 ⟨p, (⟨_, hmem⟩, v), ?_⟩
      show T p _ = _
      have h3 : (|t| - ε) / (3 * (1 - ε)) < 1 / 3 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      rcases hcases p (⟨_, hmem⟩, v) with ⟨s, hs, hs1, e', he, hx⟩ | ⟨hl, hu', -⟩
      · have h3' : (s - ε) / (3 * (1 - ε)) < 1 / 3 := by
          rw [div_lt_iff₀ (by linarith)]
          linarith
        obtain rfl : e' = e := by
          cases e <;> cases e' <;> simp at hx <;> first | rfl | linarith
        have hs' : s = |t| := by
          have hd : (3 * (1 - ε)) ≠ 0 := by linarith
          have hq : (s - ε) / (3 * (1 - ε)) = (|t| - ε) / (3 * (1 - ε)) := by
            cases e' <;> simp at hx <;> linarith
          linarith [(div_left_inj' hd).1 hq]
        rw [he, hs', hpe, hb]
        exact congrArg (fun z => D.slab (K.disc k) (z, t)) hv
      · exfalso
        cases e <;> simp at hl hu' <;> linarith
  -- the sides meet the grown squares at their ends
  have hse : ∀ p x i b z, c' p x = (D.thin h0 h1).side i b z → x.1 = 0 ∨ x.1 = 1 := by
    intro p x i b z hx
    change T p x = D.slab i (z, ε * height b) at hx
    rcases hcases p x with ⟨r, hr, -, e, he, hxe⟩ | ⟨-, -, he⟩ <;> rw [he] at hx
    · have hi : K.disc (w p e).1 = i := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, hx.symm⟩
      subst hi
      obtain ⟨-, ht⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective hx)
      obtain ⟨-, rfl⟩ := hlevinj (r := r) (b' := b) (r' := ε) (by linarith) h0
        (by rw [ht, mul_comm])
      simp only [sub_self, zero_div, sub_zero] at hxe
      cases e
      · exact Or.inl (Subtype.ext (by simpa using hxe))
      · exact Or.inr (Subtype.ext (by simpa using hxe))
    · refine absurd (hx ▸ (hsubFC p (mem_range_self _)).2) ?_
      rw [mul_comm]
      exact hmid h0.le h1
  refine ⟨n, c', hc'e, fun p x => ?_, hunion, fun p p' h => disjoint_left.2 ?_, ?_,
    fun p x hx => ?_, fun p u hu => ?_, fun p => ?_,
    fun p => ⟨fun e => (K.disc (w p e).1, (w p e).2), hwne p,
      fun e u => ⟨zc p e u, (hTc' p e u).symm⟩⟩⟩
  · show T p x ∈ P ↔ _
    rcases hcases p x with ⟨r, -, -, e, he, -⟩ | ⟨-, -, he⟩ <;> rw [he]
    · rw [D.slab_mem_iff, ← D.slab_mem_iff (K.disc (w p e).1) (_, height (w p e).2)]
      show D.side _ _ _ ∈ P ↔ _
      rw [hzc, hcP]
    · exact hcP p _
  · rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    exact h (hTeq p p' x x' hx'.symm).1
  · exact hse
  · exfalso
    have hy := (hin p x).1
    rw [← hfr] at hy
    obtain ⟨j, y, hy⟩ := mem_iUnion.1 hy
    have hb : T p x ∈ TopManifold.boundary 3 X := by
      have hcl : IsClosed (TopManifold.boundary 3 X) :=
        TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
          hX.isManifold.exists_halfSpace_chart x
      exact hcl.closure_subset (closure_mono sdiff_subset hx)
    rw [← hy] at hb
    exact (H.annulus_end j ((H.annulus_boundary j y).1 hb)).2 (hy ▸ hx)
  · obtain ⟨e, rfl⟩ : ∃ e : Bool, (if e then 1 else 0) = u :=
      hu.elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩
    refine Or.inl ⟨(w p e).1, (w p e).2, ?_⟩
    rw [← hzr p e, ← range_comp]
    exact congrArg range (funext fun v => hTc' p e v)
  · have hx₀ := hin p (0, 0)
    have hy₀ := hx₀.1
    rw [← hfr] at hy₀
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy₀
    obtain ⟨e, he, her, -⟩ := (H.annulus j).2.1
    let R' : Set X := (⋃ i ∈ {i | i ≠ j}, range (a i)) ∪ R
    refine K.exists_collar he
      (by rw [her, hS, ← hfr]; exact fun y hy => Or.inl (mem_iUnion.2 ⟨j, hy⟩))
      (R := R') (((toFinite _).isClosed_biUnion fun i _ => hA i).union hR) ?_ ?_ (hc'e p)
      (x₀ := c' p (0, 0)) ?_ ?_ fun u hu => ?_
    · rw [her]
      refine disjoint_union_right.2 ⟨disjoint_iUnion₂_right.2 fun i hi => hAd (Ne.symm hi), ?_⟩
      exact hdR.mono_left (fun y hy => hfr ▸ mem_iUnion.2 ⟨j, hy⟩)
    · rw [her, hS, ← hfr]
      rintro y (hy | hy)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        by_cases h : i = j
        · exact Or.inl (h ▸ hi)
        · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨i, h, hi⟩))
      · exact Or.inr (Or.inr hy)
    · rw [her]
      have hcomp :
          connectedComponentIn (frontier C ∩ (D.thin h0 h1).cut) (c' p (0, 0)) = range (c' p) := by
        rw [← hunion]
        exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint
          (fun p => isConnected_range (c' p).continuous)
          (fun p => (isCompact_range (c' p).continuous).isClosed)
          (fun p p' h => disjoint_left.2 fun _ ⟨x, hx⟩ ⟨x', hx'⟩ =>
            h (hTeq p p' x x' (hx.trans hx'.symm)).1) (mem_range_self _)
      refine Subset.antisymm ?_ ?_
      · rw [← hcomp]
        exact connectedComponentIn_mono _
          (inter_subset_inter_left _ fun y hy => hfr ▸ mem_iUnion.2 ⟨j, hy⟩)
      · refine (isPreconnected_range (c' p).continuous).subset_connectedComponentIn
          (mem_range_self _) (subset_inter ?_ (range_subset_iff.2 fun x => (hin p x).2))
        exact hAcomp (isPreconnected_range (c' p).continuous)
          (range_subset_iff.2 fun x => (hin p x).1)
          (mem_range_self _) hj
    · exact hse p
    · obtain ⟨e', rfl⟩ : ∃ e : Bool, (if e then 1 else 0) = u :=
        hu.elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩
      refine Or.inl ⟨(w p e').1, (w p e').2, ?_⟩
      rw [← hzr p e', ← range_comp]
      exact congrArg range (funext fun v => hTc' p e' v)

end SkeinStructure.Guts.DiscSystem

end
