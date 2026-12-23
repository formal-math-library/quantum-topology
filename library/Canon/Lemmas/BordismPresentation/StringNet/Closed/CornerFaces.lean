import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerExits
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerForest
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualFace

/-!
# The legs of shrunk polygons of a graph with straight exits

In a slightly shrunk polygon the legs of a graph with straight exits are the exits, side after side.

## Main definitions and results

* `BordismPresentation.StringNets.exitPoint`, `exitLegs`: the legs at a height.
* `BordismPresentation.StringNets.IsRimFamily.eventually_hasLegs`: they are the legs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The point of the rim of the shrunk polygon under the point of an exit at the height `η`. -/
noncomputable def exitPoint (base : {b : F → D // ∀ f, M.face (b f) = f}) (η : ℝ) (d : D) {n : ℕ}
    (c : RimExit n) : ℂ :=
  rim (coneRimTime base d ((c.place : ℂ) + (η / c.dir.im) • c.dir))

variable {C : Type u}

/-- The legs of the shrunk polygon `f` at the height `η`. -/
noncomputable def exitLegs (base : {b : F → D // ∀ f, M.face (b f) = f}) {n : ℕ}
    (col : Fin n → C) (K : D → List (RimExit n)) (η : ℝ) (f : F) : List (Leg C) :=
  (_root_.StringNet.walk M (base.1 f)).flatMap fun d =>
    (K d).map fun c => ⟨exitPoint base η d c, (col c.germ.1, c.germ.2)⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {U : Set S} {Δ : CellDecomposition σ M base} {G : ColouredGraph C σ U}
  {K : D → List (RimExit G.numEdges)} {η₀ : ℝ}

omit [PivotalCategoryB C] [T2Space S] in
/-- The time on the rim under the point of an exit. -/
theorem exitTime_mem {d : D} {c : RimExit G.numEdges} (hc : IsRimExit Δ G.toGraphData d c) {η : ℝ}
    (hη : 0 ≤ η) (hs : η / c.dir.im ≤ c.len) :
    coneRimTime base d ((c.place : ℂ) + (η / c.dir.im) • c.dir) ∈
        Ioo (sideStart base d) (sideStart base d + sideDuration base d) ∧
      coneRimTime base d ((c.place : ℂ) + (η / c.dir.im) • c.dir) ∈ Ico (0 : ℝ) 1 := by
  have := cone_time_mem (sideStart_mem (base := base) d).1 (sideStart_mem (base := base) d).2.1
    (sideStart_mem (base := base) d).2.2
    (hc.mem_triangle _ ⟨div_nonneg hη hc.im_pos.le, hs⟩)
  rwa [add_sub_cancel_left] at this

omit [T2Space S] in
/-- **The legs of a slightly shrunk polygon are the exits.** -/
theorem IsRimFamily.eventually_hasLegs (H : IsRimFamily Δ G.toGraphData K η₀) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f, IsRimList (exitLegs base G.colour K η f) ∧
      HasLegs G.toGraphData (faceDisc Δ η f) unitSquare (exitLegs base G.colour K η f) ∧
      ∀ d, M.face d = f → ∀ c ∈ K d, faceDisc Δ η f (exitPoint base η d c) =
        G.germ c.germ (c.time - η / c.dir.im) := by
  classical
  have hlen : ∀ d, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c ∈ (K d).toFinset, η / c.dir.im < c.len :=
    fun d => (Finset.eventually_all _).2 fun c hc =>
      nhdsWithin_le_nhds ((show Continuous fun η : ℝ => η / c.dir.im by fun_prop).continuousAt
        |>.preimage_mem_nhds (Iio_mem_nhds (by
          simpa using (H.exit d c (List.mem_toFinset.1 hc)).pos)))
  have hord : ∀ d, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c ∈ (K d).toFinset, ∀ c₂ ∈ (K d).toFinset,
      c.place < c₂.place → coneTime ((c.place : ℂ) + (η / c.dir.im) • c.dir) <
        coneTime ((c₂.place : ℂ) + (η / c₂.dir.im) • c₂.dir) :=
    fun d => (Finset.eventually_all _).2 fun c _ => (Finset.eventually_all _).2 fun c₂ _ => by
      by_cases h : c.place < c₂.place
      · have hc : ∀ e : RimExit G.numEdges, ContinuousAt
            (fun η : ℝ => coneTime ((e.place : ℂ) + (η / e.dir.im) • e.dir)) 0 := fun e => by
          unfold coneTime
          exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
        exact (nhdsWithin_le_nhds (((hc c).eventually_lt (hc c₂) (by simpa [coneTime] using h)))
          |> Filter.Eventually.mono) fun η hη _ => hη
      · exact Eventually.of_forall fun η h' => absurd h' h
  filter_upwards [eventually_all.2 hlen, eventually_all.2 hord, Ioo_mem_nhdsGT H.mem.1]
    with η hlen hord hη f
  have hη4 : η ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hη.1, hη.2.trans H.mem.2⟩
  have hη2 : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη.1, by linarith [hη4.2]⟩
  set g : ℂ →ᵃ[ℝ] ℂ := AffineMap.homothety squareCentre (1 - 2 * η) with hgdef
  set h := faceDisc Δ η f with hh
  have hgS : ∀ z ∈ unitSquare, g z ∈ openUnitSquare := fun z hz =>
    homothety_mem_openUnitSquare ⟨by linarith [hη4.2], by linarith [hη.1]⟩ hz
  have hginj : Injective g := (AffineMap.linear_injective_iff _).1
    (LinearMap.equivOfDetNeZero _ (det_homothety_pos (by linarith [hη4.2])).ne').injective
  have hs : ∀ d, ∀ c ∈ K d, η / c.dir.im < c.len := fun d c hc =>
    hlen d c (List.mem_toFinset.2 hc)
  have hT := fun d c (hc : c ∈ K d) => exitTime_mem (H.exit d c hc) hη.1.le (hs d c hc).le
  have hgT : ∀ d, ∀ c ∈ K d, g (exitPoint base η d c) =
      sideCone base d ((c.place : ℂ) + (η / c.dir.im) • c.dir) := fun d c hc => by
    rw [sideCone_eq_homothety]
    congr 2
    simp [hgdef, div_mul_cancel₀ _ (H.exit d c hc).im_pos.ne']
  have hval : ∀ d, M.face d = f → ∀ c ∈ K d, h (exitPoint base η d c) =
      G.germ c.germ (c.time - η / c.dir.im) := fun d hf c hc => by
    show Δ.cell f (g (exitPoint base η d c)) = _
    rw [hgT d c hc, (H.exit d c hc).germ_eq _
      ⟨div_nonneg hη.1.le (H.exit d c hc).im_pos.le, (hs d c hc).le⟩, hf]
  set W := _root_.StringNet.walk M (base.1 f) with hW
  have hWf : ∀ d ∈ W, M.face d = f := fun d hd => by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hd
    exact face_side f j
  have hfW : ∀ d, M.face d = f → d ∈ W := fun d hd =>
    (_root_.StringNet.mem_walk_base_iff M base.2 f d).2 hd
  have hrim : IsRimList (exitLegs base G.colour K η f) := by
    rw [IsRimList, exitLegs, List.pairwise_flatMap]
    refine ⟨fun d _ => List.pairwise_map.2 ((H.sorted d).imp_of_mem fun {c c₂} hc hc₂ hlt => ?_),
      List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_⟩
    · refine ⟨_, _, (hT d c hc).2.1, ?_, (hT d c₂ hc₂).2.2, rfl, rfl⟩
      have hd0 : 0 < sideDuration base d := by linarith [(sideStart_mem (base := base) d).2.1]
      exact add_lt_add_right (mul_lt_mul_of_pos_left
        (hord d c (List.mem_toFinset.2 hc) c₂ (List.mem_toFinset.2 hc₂) hlt) hd0) _
    · intro x hx y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.1 hy
      refine ⟨_, _, (hT _ c hc).2.1, ?_, (hT _ c₂ hc₂).2.2, rfl, rfl⟩
      refine (hT _ c hc).1.2.trans_le (le_trans ?_ (hT _ c₂ hc₂).1.1.le)
      rw [sideStart, sideDuration, sideStart, sideIdx_eq (hWf _ (List.getElem_mem hi))
          (List.getElem?_eq_getElem hi), sideIdx_eq (hWf _ (List.getElem_mem hj))
          (List.getElem?_eq_getElem hj), hWf _ (List.getElem_mem hi),
        hWf _ (List.getElem_mem hj), ← add_div]
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact div_le_div_of_nonneg_right this (by positivity)
  have hmemL : ∀ y ∈ exitLegs base G.colour K η f, ∃ d, M.face d = f ∧ ∃ c ∈ K d,
      (⟨exitPoint base η d c, (G.colour c.germ.1, c.germ.2)⟩ : Leg C) = y := fun y hy => by
    obtain ⟨d, hd, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    exact ⟨d, hWf d hd, c, hc, rfl⟩
  -- the graph on the rim of the shrunk polygon
  have hon : ∀ z ∈ frontier unitSquare, h z ∈ G.support →
      ∃ d, M.face d = f ∧ ∃ c ∈ K d, z = exitPoint base η d c := by
    intro z hz hzs
    have hzS := isPiece_unitSquare.frontier_subset hz
    rcases H.margin f (g z) (openUnitSquare_subset (hgS z hzS)) hzs with
      hin | ⟨d, hf, c, hc, x, hx, he⟩
    · rw [mem_shrunk_iff ⟨H.mem.1, by linarith [H.mem.2]⟩] at hin
      refine absurd ?_ hz.2
      rw [interior_unitSquare]
      obtain ⟨⟨a, b⟩, c, e⟩ := hin
      simp only [hgdef, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im,
        smul_eq_mul, squareCentre] at a b c e
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hη4.2, hη.2]
    · have htri := (H.exit d c hc).mem_triangle x hx
      obtain ⟨hiff, hint⟩ := sideCone_mem_shrunk_iff (base := base) (d := d) htri hη2
      have heq : η = ((c.place : ℂ) + x • c.dir).im :=
        (hiff.1 ⟨z, hzS, he⟩).antisymm (not_lt.1 fun hlt => by
          obtain ⟨w, hw, hwe⟩ := hint hlt
          exact hz.2 (interior_unitSquare.symm ▸ hginj (hwe.trans he.symm) ▸ hw))
      obtain rfl : x = η / c.dir.im := by
        rw [eq_div_iff (H.exit d c hc).im_pos.ne']
        simpa using heq.symm
      exact ⟨d, hf, c, hc, hginj (he.trans (hgT d c hc).symm)⟩
  have htime : ∀ d, ∀ c ∈ K d, c.time - η / c.dir.im ∈ Ioo (0 : ℝ) 1 := fun d c hc =>
    ⟨by linarith [(H.exit d c hc).le_time, hs d c hc],
      by linarith [(H.exit d c hc).time_le, div_pos hη.1 (H.exit d c hc).im_pos]⟩
  refine ⟨hrim, hrim.hasLegs (fun y hy => ?_) (fun y hy => ?_) (fun z hz hzs => ?_)
    (fun z hz v hv => ?_), hval⟩
  · obtain ⟨d, -, c, hc, rfl⟩ := hmemL y hy
    exact rim_mem_frontier (Ico_subset_Icc_self (hT d c hc).2)
  · obtain ⟨d, hf, c, hc, rfl⟩ := hmemL y hy
    have himage : ∀ w ∈ openUnitSquare, Δ.cell f w ∈ h '' unitSquare ↔ w ∈ g '' unitSquare :=
      fun w hw => ⟨fun ⟨u, hu, hue⟩ => ⟨u, hu, Δ.cell_injOn f (hgS u hu) hw hue⟩,
        fun ⟨u, hu, hue⟩ => ⟨u, hu, hue ▸ rfl⟩⟩
    obtain ⟨hτ0, hτ1⟩ := htime d c hc
    set τ₀ := c.time - η / c.dir.im with hτ₀
    have hgc : G.edge c.germ.1 (cond c.germ.2 τ₀ (1 - τ₀)) = h (exitPoint base η d c) := by
      rw [hval d hf c hc]; rfl
    refine ⟨c.germ.1, cond c.germ.2 τ₀ (1 - τ₀), by cases c.germ.2 <;> simp <;>
      constructor <;> linarith, hgc, rfl, ?_⟩
    have hev : ∀ᶠ t in 𝓝[≠] cond c.germ.2 τ₀ (1 - τ₀),
        c.time - cond c.germ.2 t (1 - t) ∈ Ioo (0 : ℝ) c.len := by
      refine nhdsWithin_le_nhds ((show Continuous fun t : ℝ => c.time - cond c.germ.2 t (1 - t) by
        cases c.germ.2 <;> simp <;> fun_prop).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ?_))
      have : c.time - cond c.germ.2 (cond c.germ.2 τ₀ (1 - τ₀))
          (1 - cond c.germ.2 τ₀ (1 - τ₀)) = η / c.dir.im := by
        cases c.germ.2 <;> simp [hτ₀]
      rw [this]
      exact ⟨div_pos hη.1 (H.exit d c hc).im_pos, hs d c hc⟩
    filter_upwards [hev, self_mem_nhdsWithin] with t ht hne'
    set x := c.time - cond c.germ.2 t (1 - t) with hx
    have htri := (H.exit d c hc).mem_triangle x ⟨ht.1.le, ht.2.le⟩
    have hg : G.edge c.germ.1 t = Δ.cell f (sideCone base d ((c.place : ℂ) + x • c.dir)) := by
      have hge := (H.exit d c hc).germ_eq x ⟨ht.1.le, ht.2.le⟩
      rw [hx, sub_sub_cancel, hf, GraphData.germ] at hge
      rw [← hge]
      cases c.germ.2 <;> simp
    have hwS : sideCone base d ((c.place : ℂ) + x • c.dir) ∈ openUnitSquare :=
      (rimCone_mem squareCentre_mem (sideStart_mem d).1 (sideStart_mem d).2.1
        (sideStart_mem d).2.2 htri).2 (by simpa using mul_pos ht.1 (H.exit d c hc).im_pos)
    rw [hg, himage _ hwS, (sideCone_mem_shrunk_iff htri hη2).1]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.smul_im, smul_eq_mul]
    rw [← div_le_iff₀ (H.exit d c hc).im_pos]
    have hne'' : t ≠ cond c.germ.2 τ₀ (1 - τ₀) := hne'
    simp only [hx, hτ₀] at hne'' ⊢
    revert hne''
    rcases c.germ.2 with _ | _ <;>
      simp only [cond_true, cond_false, Bool.false_eq_true, iff_true, iff_false, not_lt] <;>
      intro hne''
    · constructor <;> intro h' <;> linarith
    · constructor
      · intro h'; exact lt_of_le_of_ne (by linarith) hne''
      · intro h'; linarith
  · obtain ⟨d, hf, c, hc, rfl⟩ := hon z hz hzs
    exact ⟨_, List.mem_flatMap.2 ⟨d, hfW d hf, List.mem_map_of_mem hc⟩, rfl⟩
  · obtain ⟨d, hf, c, hc, rfl⟩ := hon z hz (hv ▸ .inl ⟨v, rfl⟩)
    obtain ⟨h0, h1⟩ := htime d c hc
    have e : G.vertex v = G.germ c.germ (c.time - η / c.dir.im) := hv.trans (hval d hf c hc)
    rcases hgerm : c.germ with ⟨i, _ | _⟩ <;> rw [hgerm] at e
    · exact (G.edge_mem i (1 - (c.time - η / c.dir.im)) ⟨by linarith, by linarith⟩).2 ⟨v, e⟩
    · exact (G.edge_mem i _ ⟨h0, h1⟩).2 ⟨v, e⟩

end BordismPresentation.StringNets
