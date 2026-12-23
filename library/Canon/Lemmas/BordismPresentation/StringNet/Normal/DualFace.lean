import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualBand
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists

/-!
# A dual graph in the shrunk polygons

In a polygon shrunk a little a dual graph has the colour of its vertex as value, on the legs in
the order of the sides.

## Main results

* `BordismPresentation.StringNets.sideCone_mem_shrunk_iff`: the height of a point of a cone.
* `BordismPresentation.StringNets.eventually_isFaceValue`: the reading of a polygon.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The time on the rim under a point of a cone. -/
noncomputable def coneRimTime (base : {b : F → D // ∀ f, M.face (b f) = f}) (d : D) (z : ℂ) : ℝ :=
  sideStart base d + sideDuration base d * coneTime z

/-- A point of a cone is the shrunk image of the point of the rim under it. -/
theorem sideCone_eq_homothety (d : D) (z : ℂ) :
    sideCone base d z =
      AffineMap.homothety squareCentre (1 - 2 * z.im) (rim (coneRimTime base d z)) := by
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sideCone, rimCone, coneRimTime,
    add_sub_cancel_left, add_comm]

/-- The shrunk square is inside a less shrunk open one. -/
theorem shrunk_subset {η η' : ℝ} (h0 : 0 < η') (h : η' < η) (h2 : η < 1 / 2) :
    AffineMap.homothety squareCentre (1 - 2 * η) '' unitSquare ⊆
      AffineMap.homothety squareCentre (1 - 2 * η') '' openUnitSquare := by
  rintro _ ⟨w, ⟨⟨a, b⟩, c, d⟩, rfl⟩
  rw [mem_shrunk_iff ⟨h0, h.trans h2⟩, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [squareCentre] <;> nlinarith

/-- The points of a cone in the shrunk square are the high ones. -/
theorem sideCone_mem_shrunk_iff {d : D} {z : ℂ} (hz : z ∈ coneTriangle) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) :
    (sideCone base d z ∈ AffineMap.homothety squareCentre (1 - 2 * η) '' unitSquare ↔ η ≤ z.im) ∧
      (η < z.im →
        sideCone base d z ∈ AffineMap.homothety squareCentre (1 - 2 * η) '' openUnitSquare) := by
  have hp : rim (coneRimTime base d z) ∈ unitSquare := by
    rw [coneRimTime, show sideDuration base d =
      sideStart base d + sideDuration base d - sideStart base d by ring]
    exact (rim_mem (Ico_subset_Icc_self
      (cone_time_mem (sideStart_mem d).1 (sideStart_mem d).2.1 (sideStart_mem d).2.2 hz).2)).1
  have hz2 : z.im < 1 / 2 := by linarith [hz.2.1, hz.2.2]
  have h0 : 0 < 1 - 2 * η := by linarith [hη.2]
  have hk : ∀ w : ℂ, AffineMap.homothety squareCentre (1 - 2 * η)
      (AffineMap.homothety squareCentre ((1 - 2 * z.im) / (1 - 2 * η)) w) =
        AffineMap.homothety squareCentre (1 - 2 * z.im) w := fun w => by
    rw [← AffineMap.homothety_mul_apply, mul_div_cancel₀ _ h0.ne']
  refine ⟨⟨fun hm => ?_, fun hle => ?_⟩, fun hlt => ?_⟩
  · by_contra hlt
    obtain ⟨η', h1, h2⟩ := exists_between (not_le.1 hlt)
    exact sideCone_notMem_shrunk hz ⟨hz.1.trans_lt h1, h2.trans hη.2⟩ h1.le
      (shrunk_subset (hz.1.trans_lt h1) h2 hη.2 hm)
  · rcases hle.lt_or_eq with hlt | heq
    · exact ⟨_, openUnitSquare_subset (homothety_mem_openUnitSquare
        (r := (1 - 2 * z.im) / (1 - 2 * η))
        ⟨(div_pos (by linarith) h0).le, (div_lt_one h0).2 (by linarith)⟩ hp),
        (hk _).trans (sideCone_eq_homothety d z).symm⟩
    · exact ⟨_, hp, by rw [sideCone_eq_homothety, heq]⟩
  · exact ⟨_, homothety_mem_openUnitSquare (r := (1 - 2 * z.im) / (1 - 2 * η))
      ⟨(div_pos (by linarith) h0).le, (div_lt_one h0).2 (by linarith)⟩ hp,
      (hk _).trans (sideCone_eq_homothety d z).symm⟩

/-- The sides of a polygon are numbered along its list of sides. -/
theorem sideIdx_eq {f : F} {d : D} (hf : M.face d = f) {i : ℕ}
    (h : (_root_.StringNet.walk M (base.1 f))[i]? = some d) : (sideIndex base d : ℕ) = i := by
  subst hf
  exact (List.getElem?_inj (sideIndex base d).2 (_root_.StringNet.nodup_walk M _)).1
    ((getElem?_sideIdx d).trans h.symm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [T2Space S] {U : Set S} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M} {G : ColouredGraph C σ U} {vf : F ≃ Fin G.numVertices}
  {ve : E ≃ Fin G.numEdges} {place time len : D → ℝ} {dir : D → ℂ}

/-- **In a slightly shrunk polygon the value of a dual graph is the colour of its vertex.** -/
theorem eventually_isFaceValue (hC : IsUnitCentral C)
    (H : IsExitFamily Δ o G.toGraphData vf ve place time len dir) (f : F)
    (hhe : G.halfEdges (vf f) =
      (_root_.StringNet.walk M (base.1 f)).map (fun d => (ve (M.edge d), o.1 d))) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsFaceValue G.toGraphData (faceDisc Δ η f) (G.ends (vf f)) (G.vertexColour (vf f)) := by
  classical
  obtain ⟨η₀, hη₀, l, H, hmargin⟩ := exists_margin H
  obtain ⟨z₀, hz₀, hz₀e⟩ := H.vertex_mem f
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < η₀ ∧ η < z₀.re ∧ z₀.re < 1 - η ∧ η < z₀.im ∧
      z₀.im < 1 - η ∧ ∀ d, η / (dir d).im < l d := by
    have key : ∀ g : ℝ → ℝ, Continuous g → g 0 < 0 → ∀ᶠ η in 𝓝[>] (0 : ℝ), g η < 0 :=
      fun g hg h0 => nhdsWithin_le_nhds (hg.continuousAt.eventually_lt continuousAt_const h0)
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz₀
    have hall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, η / (dir d).im - l d < 0 := eventually_all.2 fun d =>
      key (fun η => η / (dir d).im - l d) (by fun_prop) (by simpa using (H.exit d).pos)
    filter_upwards [key (fun η => η - η₀) (by fun_prop) (by simpa using hη₀.1),
      key (fun η => η - z₀.re) (by fun_prop) (by simpa using a1),
      key (fun η => z₀.re - (1 - η)) (by fun_prop) (by simpa using a2),
      key (fun η => η - z₀.im) (by fun_prop) (by simpa using a3),
      key (fun η => z₀.im - (1 - η)) (by fun_prop) (by simpa using a4), hall]
      with η b1 b2 b3 b4 b5 b6
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun d => by linarith [b6 d]⟩
  filter_upwards [hsmall, self_mem_nhdsWithin] with η ⟨hηη, hz1, hz2, hz3, hz4, hlen⟩ (hη : 0 < η)
  have hη4 : η ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hη, hηη.trans hη₀.2⟩
  have hη2 : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη, by linarith [hη4.2]⟩
  set g : ℂ →ᵃ[ℝ] ℂ := AffineMap.homothety squareCentre (1 - 2 * η) with hgdef
  set h := faceDisc Δ η f with hh
  have hd : IsEmbeddedDisc σ (range Δ.point)ᶜ h := isEmbeddedDisc_faceDisc Δ hη4 f
  have hgS : ∀ z ∈ unitSquare, g z ∈ openUnitSquare := fun z hz =>
    homothety_mem_openUnitSquare ⟨by linarith [hη4.2], by linarith⟩ hz
  have hginj : Injective g := (AffineMap.linear_injective_iff _).1
    (LinearMap.equivOfDetNeZero _ (det_homothety_pos (by linarith [hη4.2])).ne').injective
  have himage : ∀ y ∈ openUnitSquare, Δ.cell f y ∈ h '' unitSquare ↔ y ∈ g '' unitSquare := by
    intro y hy
    constructor
    · rintro ⟨z, hz, hze⟩
      exact ⟨z, hz, Δ.cell_injOn f (hgS z hz) hy hze⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  -- the heights and the legs
  set sη : D → ℝ := fun d => η / (dir d).im with hsη
  have hs : ∀ d, sη d ∈ Ioc (0 : ℝ) (l d) ∧ sη d < l d := fun d =>
    ⟨⟨div_pos hη (H.exit d).im_pos, (hlen d).le⟩, hlen d⟩
  set pt : D → ℂ := fun d => (place d : ℂ) + sη d • dir d with hpt
  have hptim : ∀ d, (pt d).im = η := fun d => by
    simp [hpt, hsη, div_mul_cancel₀ _ (H.exit d).im_pos.ne']
  have hpttri : ∀ d, pt d ∈ coneTriangle := fun d =>
    (H.exit d).mem_triangle _ ⟨(hs d).1.1.le, (hs d).1.2⟩
  set T : D → ℝ := fun d => coneRimTime base d (pt d) with hT
  have hgT : ∀ d, g (rim (T d)) = sideCone base d (pt d) := fun d => by
    rw [sideCone_eq_homothety, hptim]
  have hTmem : ∀ d, T d ∈ Ioo (sideStart base d) (sideStart base d + sideDuration base d) ∧
      T d ∈ Ico (0 : ℝ) 1 := fun d => by
    have := cone_time_mem (sideStart_mem (base := base) d).1 (sideStart_mem (base := base) d).2.1
      (sideStart_mem (base := base) d).2.2 (hpttri d)
    rwa [add_sub_cancel_left] at this
  have hrimfr : ∀ d, rim (T d) ∈ frontier unitSquare := fun d =>
    rim_mem_frontier (Ico_subset_Icc_self (hTmem d).2)
  set tm : D → ℝ := fun d => cond (o.1 d) (time d - sη d) (1 - (time d - sη d)) with htm
  have htmI : ∀ d, tm d ∈ Ioo (0 : ℝ) 1 := fun d => by
    have h0 : 0 < time d - sη d := by linarith [(H.exit d).le_time, (hs d).2]
    have h1 : time d - sη d < 1 := by linarith [(H.exit d).time_lt, (hs d).1.1]
    simp only [htm]
    cases o.1 d <;> simp <;> constructor <;> linarith
  have hedge : ∀ d, M.face d = f → G.edge (ve (M.edge d)) (tm d) = h (rim (T d)) := by
    intro d hf
    show G.germ (ve (M.edge d), o.1 d) (time d - sη d) = Δ.cell f (g (rim (T d)))
    rw [hgT, (H.exit d).germ_eq _ ⟨(hs d).1.1.le, (hs d).1.2⟩, hf]
  set leg : D → Leg C := fun d => ⟨rim (T d), (G.colour (ve (M.edge d)), o.1 d)⟩ with hleg
  set W := _root_.StringNet.walk M (base.1 f) with hW
  set L := W.map leg with hL
  have hWf : ∀ d ∈ W, M.face d = f := fun d hd => by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hd
    exact face_side f j
  have hfW : ∀ d, M.face d = f → d ∈ W := fun d hd =>
    (_root_.StringNet.mem_walk_base_iff M base.2 f d).2 hd
  have hrimL : IsRimList L := by
    rw [IsRimList, hL, List.pairwise_map]
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    refine ⟨T W[i], T W[j], (hTmem _).2.1, ?_, (hTmem _).2.2, rfl, rfl⟩
    have hfi := hWf _ (List.getElem_mem hi)
    have hfj := hWf _ (List.getElem_mem hj)
    refine (hTmem W[i]).1.2.trans_le (le_trans ?_ (hTmem W[j]).1.1.le)
    rw [sideStart, sideDuration, sideStart, sideIdx_eq hfi (List.getElem?_eq_getElem hi),
      sideIdx_eq hfj (List.getElem?_eq_getElem hj), hfi, hfj, ← add_div]
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right this (by positivity)
  have hLnd : (L.map Leg.point).Nodup := List.pairwise_map.2
    (hrimL.imp fun {x y} hxy (e : x.point = y.point) => by rw [e] at hxy; exact hxy.asymm hxy)
  have hLfr : ∀ x ∈ L, x.point ∈ frontier unitSquare := fun x hx => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
    exact hrimfr d
  -- the graph on the rim of the shrunk polygon
  have hon : ∀ z ∈ frontier unitSquare, h z ∈ G.support →
      ∃ d, M.face d = f ∧ z = rim (T d) := by
    intro z hz hzs
    have hzS := isPiece_unitSquare.frontier_subset hz
    rcases hmargin f (g z) (openUnitSquare_subset (hgS z hzS)) hzs with hin | ⟨d, hf, x, hx, he⟩
    · rw [mem_shrunk_iff ⟨hη₀.1, by linarith [hη₀.2]⟩] at hin
      refine absurd ?_ hz.2
      rw [interior_unitSquare]
      obtain ⟨⟨a, b⟩, c, e⟩ := hin
      simp only [hgdef, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im,
        smul_eq_mul, squareCentre] at a b c e
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hη4.2]
    · have htri := (H.exit d).mem_triangle x hx
      obtain ⟨hiff, hint⟩ := sideCone_mem_shrunk_iff (base := base) (d := d) htri hη2
      have hle := hiff.1 ⟨z, hzS, he⟩
      have heq : η = ((place d : ℂ) + x • dir d).im := hle.antisymm (not_lt.1 fun hlt => by
        obtain ⟨w, hw, hwe⟩ := hint hlt
        exact hz.2 (interior_unitSquare.symm ▸ hginj (hwe.trans he.symm) ▸ hw))
      have hx' : x = sη d := by
        rw [hsη, eq_div_iff (H.exit d).im_pos.ne']
        simpa using heq.symm
      subst hx'
      exact ⟨d, hf, hginj (he.trans (hgT d).symm)⟩
  have hne : ∀ z ∈ frontier unitSquare, ∀ v, G.vertex v ≠ h z := by
    intro z hz v hv
    obtain ⟨d, hf, rfl⟩ := hon z hz (hv ▸ .inl ⟨v, rfl⟩)
    exact (G.edge_mem _ _ (htmI d)).2 ⟨v, hv.trans (hedge d hf).symm⟩
  have hlegAt : ∀ d, M.face d = f → IsLegAt G.toGraphData h unitSquare (leg d) := by
    intro d hf
    refine ⟨ve (M.edge d), tm d, htmI d, hedge d hf, rfl, ?_⟩
    have hev : ∀ᶠ t in 𝓝[≠] tm d, time d - cond (o.1 d) t (1 - t) ∈ Ioo (0 : ℝ) (l d) := by
      refine nhdsWithin_le_nhds ((show Continuous fun t : ℝ =>
        time d - cond (o.1 d) t (1 - t) by cases o.1 d <;> simp <;> fun_prop).continuousAt
        |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_))
      have : time d - cond (o.1 d) (tm d) (1 - tm d) = sη d := by
        simp only [htm]
        cases o.1 d <;> simp
      rw [this]
      exact ⟨(hs d).1.1, (hs d).2⟩
    filter_upwards [hev, self_mem_nhdsWithin] with t ht hne'
    set x := time d - cond (o.1 d) t (1 - t) with hx
    have htri := (H.exit d).mem_triangle x ⟨ht.1.le, ht.2.le⟩
    have hg : G.edge (ve (M.edge d)) t =
        Δ.cell f (sideCone base d ((place d : ℂ) + x • dir d)) := by
      have hge := (H.exit d).germ_eq x ⟨ht.1.le, ht.2.le⟩
      rw [hx, sub_sub_cancel, hf, GraphData.germ] at hge
      rw [← hge]
      cases o.1 d <;> simp
    rw [hg, himage _ (show sideCone base d ((place d : ℂ) + x • dir d) ∈ openUnitSquare from
      (rimCone_mem squareCentre_mem (sideStart_mem d).1 (sideStart_mem d).2.1
        (sideStart_mem d).2.2 htri).2 (by simpa using mul_pos ht.1 (H.exit d).im_pos)),
      (sideCone_mem_shrunk_iff htri hη2).1]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.smul_im, smul_eq_mul]
    rw [← div_le_iff₀ (H.exit d).im_pos]
    change sη d ≤ x ↔ (t < tm d ↔ o.1 d = true)
    have hne'' : t ≠ tm d := hne'
    simp only [hx, htm] at hne'' ⊢
    revert hne''
    rcases o.1 d with _ | _ <;>
      simp only [cond_true, cond_false, Bool.false_eq_true, iff_true, iff_false, not_lt] <;>
      intro hne''
    · constructor <;> intro h' <;> linarith
    · constructor
      · intro h'; exact lt_of_le_of_ne (by linarith) hne''
      · intro h'; linarith
  have hlegs : HasLegs G.toGraphData h unitSquare L := by
    refine ⟨hLfr, fun x hx => ?_, hLnd, fun z hz => ?_, fun z hz hzs => ?_, hne⟩
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hx
      exact hlegAt d (hWf d hd')
    · exact hrimL.isCcwList.of_interior isPiece_unitSquare.convex
        (interior_unitSquare.symm ▸ squareCentre_mem) hz hLfr hLnd
    · obtain ⟨d, hf, rfl⟩ := hon z hz hzs
      exact ⟨leg d, List.mem_map_of_mem (hfW d hf), rfl⟩
  -- a value on these legs
  have hi : (interior unitSquare).Nonempty :=
    ⟨squareCentre, interior_unitSquare.symm ▸ squareCentre_mem⟩
  obtain ⟨L₀, c₀, hv₀⟩ := exists_hasValue G hd isPiece_unitSquare
    (isTransverse_of_hasLegs G hd isPiece_unitSquare hi hlegs)
  obtain ⟨c, ht⟩ := exists_turned
    ((hasLegs_of_hasValue G hd hv₀ isPiece_unitSquare).isRotated G hi hlegs) c₀
  have hv : HasValue G.toGraphData h unitSquare L c := ht.hasValue hv₀
  -- it is the colour of the vertex
  have hsub : ∀ y ∈ h '' unitSquare, y ∈ Δ.cell f '' openUnitSquare := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨g z, hgS z hz, rfl⟩
  have hvmem : G.vertex (vf f) ∈ h '' unitSquare := by
    rw [← hz₀e, himage _ hz₀]
    obtain ⟨w, hw, hwe⟩ := (mem_shrunk_iff hη2).2 ⟨⟨hz1, hz2⟩, hz3, hz4⟩
    exact ⟨w, openUnitSquare_subset hw, hwe⟩
  have hvone : ∀ v, G.vertex v ∈ h '' unitSquare → v = vf f := by
    intro v hv'
    obtain ⟨a, ha, hae⟩ := H.vertex_mem (vf.symm v)
    rw [Equiv.apply_symm_apply] at hae
    obtain ⟨b, hb, hbe⟩ := hsub _ hv'
    by_contra hne'
    exact Δ.cell_disjoint _ _ (fun e => hne' (by rw [← e, Equiv.apply_symm_apply])) a ha b hb
      (hae.trans hbe.symm)
  have hwhole : ∀ i, ¬ G.edge i '' Icc 0 1 ⊆ h '' unitSquare := by
    intro i hi'
    obtain ⟨d, hd'⟩ := M.edge_surjective (ve.symm i)
    have hτ : time d ∈ Icc (0 : ℝ) 1 :=
      ⟨(H.exit d).pos.le.trans (H.exit d).le_time, (H.exit d).time_lt.le⟩
    have hmem : G.germ (ve (M.edge d), o.1 d) (time d) ∈ h '' unitSquare := by
      refine hi' ⟨cond (o.1 d) (time d) (1 - time d), ?_, by simp [GraphData.germ, hd']⟩
      cases o.1 d <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
    obtain ⟨b, hb, hbe⟩ := hsub _ hmem
    exact Δ.cell_notMem f b hb (hbe ▸ ((H.exit d).mem_skeleton_iff _ hτ).2 rfl)
  obtain ⟨s, hs'⟩ := exists_isStopMap (h := h) G
  have hsleg : ∀ d, M.face d = f → s (leg d).point = (((ve (M.edge d)) : ℕ), tm d) := fun d hf =>
    hs' _ (isPiece_unitSquare.frontier_subset (hrimfr d)) _ _ (htmI d) (hedge d hf)
  have he : G.ends (vf f) = L.map Leg.colour := by
    simp [GraphData.ends, hhe, hL, hleg, hW, Function.comp_def]
  have hkey : keyed (legStops s L) (L.map (markLeg s)) = nodeLegs G.toGraphData (vf f) := by
    simp only [keyed, nodeLegs, hhe, hL, List.map_map]
    refine List.map_congr_left fun d hd' => Prod.ext rfl ?_
    have hf := hWf d hd'
    simp only [Function.comp, markLeg, hsleg d hf]
    -- the other leg on the edge lies beyond the crossing
    have hother : ∀ t, (((ve (M.edge d)) : ℕ), t) ∈ legStops s L →
        t = tm d ∨ t = tm (M.flip d) := by
      intro t htm'
      obtain ⟨x, hx, hxe⟩ := mem_legStops.1 htm'
      obtain ⟨d', hd'', rfl⟩ := List.mem_map.1 hx
      rw [hsleg d' (hWf d' hd''), Prod.mk.injEq] at hxe
      rcases (M.edge_eq_iff d' d).1 (ve.injective (Fin.ext hxe.1)) with rfl | h'
      · exact .inl hxe.2.symm
      · refine .inr (hxe.2.symm.trans ?_)
        rw [h', M.flip_flip]
    have h1 := (H.flip d).1
    have h2 := (hs d).1.1
    have h3 := (hs (M.flip d)).1.1
    cases hb : o.1 d
    · have hb' : o.1 (M.flip d) = true := by rw [o.2, hb]; rfl
      simp only [hleg, hb, stopKey]
      rw [if_neg]
      rintro ⟨t, ht, hmem⟩
      rcases hother t hmem with rfl | rfl <;> simp [htm, hb, hb'] at ht
      linarith
    · have hb' : o.1 (M.flip d) = false := by rw [o.2, hb]; rfl
      simp only [hleg, hb, stopKey]
      rw [if_neg]
      rintro ⟨t, ht, hmem⟩
      rcases hother t hmem with rfl | rfl <;> simp [htm, hb, hb'] at ht
      linarith
  have hN : IsNode G.toGraphData h unitSquare (nodeLegs G.toGraphData (vf f))
      (G.vertexColour (vf f) ≫ castLine (map_fst_nodeLegs G.toGraphData (vf f)).symm) :=
    .vertex (vf f) hvmem
  have hF := isForest_of_hasValue G hd hs' hv isPiece_unitSquare
    (fun a b ha hb => (hvone a ha).trans (hvone b hb).symm) hwhole hN
  have hnode : linePairing.IsForest (nodeLegs G.toGraphData (vf f))
      (G.vertexColour (vf f) ≫ castLine (map_fst_nodeLegs G.toGraphData (vf f)).symm)
      (keyed (legStops s L) (L.map (markLeg s))) (L.map Leg.colour)
      (G.vertexColour (vf f) ≫ castLine he) := by
    refine LetterPairing.IsForest.node.congr hkey.symm
      ((map_fst_nodeLegs G.toGraphData (vf f)).trans he) ?_
    simp [castLine, castIso]
  have hval : c = G.vertexColour (vf f) ≫ castLine he :=
    LetterPairing.IsForest.value_unique linePairing_isCyclic hC.isCentral hN.nodup_keys _ le_rfl
      hF hnode
  exact ⟨L, hrimL, he.symm, hval ▸ hv⟩

end BordismPresentation.StringNets
