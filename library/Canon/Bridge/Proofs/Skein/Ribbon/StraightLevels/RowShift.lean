import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.LevelShear
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.LevelGraphs
import Canon.Bridge.Proofs.Skein.Ribbon.RowBands
import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure

/-!
# Straightening a row of graphs

A row of graphs in a slab of the column is moved onto vertical lines at the places of a nested row,
except near the two ends of the slab. The map keeps the heights, is increasing on horizontal lines
and depends at each height only on the points of the row there, so it does the same to graphs with
the same row outside the cube.

## Main definitions

* `RibbonSkein.OtherBridge.rowShear`: the map.

## Main results

* `RibbonSkein.OtherBridge.IsGraphRow.exists_straightened`: the moved graph, its picture in every
  slab of the column and the straight row.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding coord columnBox
  IsFramedLeft)
open Canon.Skein.RibbonExamples (Space)
open Canon.Skein.RibbonTangle (IsEnd)

universe u v w

/-- The weight of a shear vanishes near and beyond the ends of the slab. -/
theorem shearWeight_eq_zero {lo hi η y : ℝ} (hη : 0 < η)
    (h : y ≤ lo + η / 2 ∨ hi - η / 2 ≤ y) : shearWeight lo hi η y = 0 := by
  rcases h with h | h
  · rw [shearWeight, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hη).le), zero_mul]
  · rw [shearWeight, Real.smoothTransition.zero_of_nonpos (x := (hi - η / 2 - y) / (η / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hη).le), mul_zero]

/-- The weight of a shear is one in the middle of the slab. -/
theorem shearWeight_eq_one {lo hi η y : ℝ} (hη : 0 < η) (h : lo + η ≤ y) (h' : y ≤ hi - η) :
    shearWeight lo hi η y = 1 := by
  rw [shearWeight, Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hη)).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hη)).2 (by linarith)), one_mul]

/-- The weight of a shear lies between zero and one. -/
theorem shearWeight_mem (lo hi η y : ℝ) : shearWeight lo hi η y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The places of a nested row increase. -/
theorem nestPlace_strictMono : StrictMono nestPlace := fun i j h => by
  rw [nestPlace_eq, nestPlace_eq]
  linarith [rowPos_strictMono h]

/-- The places of a nested row lie inside the column. -/
theorem abs_nestPlace_lt (k : ℕ) : |nestPlace k| < 1 := by
  rw [nestPlace_eq, abs_lt]
  constructor <;> linarith [(rowPos_mem k).1, (rowPos_mem k).2]

/-- A row with the places of a nested row in the middle of the slab and itself near the ends. -/
def straightTarget {n : ℕ} (g : Fin n → ℝ → Space) (lo hi η : ℝ) (k : Fin n) (y : ℝ) : Space :=
  g k y + shearWeight lo hi (4 * η) y • (!₂[nestPlace k, y, 0] - g k y)

/-- The map that straightens a row in a slab. -/
def rowShear : {n : ℕ} → (Fin n → ℝ → Space) → ℝ → ℝ → ℝ → Space → Space
  | 0, _, _, _, _ => id
  | _ + 1, g, lo, hi, η => shearMap g (straightTarget g lo hi η) lo hi η

/-- The maps of rows with the same points at a height act alike there. -/
theorem rowShear_congr {n : ℕ} {g g' : Fin n → ℝ → Space} {lo hi η : ℝ} {q : Space}
    (h : ∀ k, g k (q 1) = g' k (q 1)) : rowShear g lo hi η q = rowShear g' lo hi η q := by
  cases n with
  | zero => rfl
  | succ n => exact shearMap_congr h fun k => by simp [straightTarget, h k]

/-- Where a row is straight, and in the middle of its slab, its target is straight. -/
theorem straightTarget_eq {n : ℕ} {g : Fin n → ℝ → Space} {lo hi η y : ℝ} (hη : 0 < η) (k : Fin n)
    (hy : g k y = !₂[nestPlace k, y, 0] ∨ y ∈ Icc (lo + 4 * η) (hi - 4 * η)) :
    straightTarget g lo hi η k y = !₂[nestPlace k, y, 0] := by
  rcases hy with hy | hy
  · simp [straightTarget, hy]
  · simp [straightTarget, shearWeight_eq_one (by positivity : 0 < 4 * η) hy.1 hy.2]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- A map that keeps the heights and is increasing on horizontal lines keeps a vertical part of a
direction and the side of a framing. -/
theorem coord_one_planeDet_movePoint {F : Space → Space} {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d.direction.proj = d.framed.proj)
    (h : ∃ a b, 0 < a ∧ ∀ v : Space, fderiv ℝ F d.framed.proj v 0 = a * v 0 + b * v 1 ∧
      fderiv ℝ F d.framed.proj v 1 = v 1) :
    coord 1 (movePoint F d).direction = coord 1 d.direction ∧
      (0 < planeDet (movePoint F d) ↔ 0 < planeDet d) := by
  obtain ⟨a, b, ha, hab⟩ := h
  refine ⟨?_, ?_⟩
  · show coord 1 (tangentMap (𝓡 3) (𝓡 3) F d.direction) = _
    rw [coord_tangentMap, hd]
    exact (hab _).2
  · rw [planeDet_movePoint (a := a) (b := b) (c := 1) (e := 0) hd fun v =>
      ⟨(hab v).1, by simp [(hab v).2]⟩, mul_zero, sub_zero, mul_one]
    exact mul_pos_iff_of_pos_left ha

/-- The shear of a row with the straight target moves the graph, also when the row is empty. -/
theorem rowShear_spec [T2Space M] (hφ : IsPositiveEmbedding o φ) {n : ℕ} {g : Fin n → ℝ → Space}
    {e : Fin n → TangleEnd κ} {lo hi η : ℝ} (hη : 0 < η) (h : IsGraphRow φ T g e lo hi)
    (hG : ∀ k, ContDiff ℝ ∞ (straightTarget g lo hi η k))
    (hGm : ∀ y ∈ Icc lo hi, StrictMono fun k => straightTarget g lo hi η k y 0)
    (hGi : ∀ k, ∀ y ∈ Icc lo hi, |straightTarget g lo hi η k y 0| < 1 ∧
      |straightTarget g lo hi η k y 2| < 1)
    (hGy : ∀ k y, straightTarget g lo hi η k y 1 = y)
    (hend : ∀ k, ∀ y ∈ Icc lo hi, y ≤ lo + η ∨ hi - η ≤ y →
      straightTarget g lo hi η k y = g k y) :
    ContDiff ℝ ∞ (rowShear g lo hi η) ∧ (∀ q, rowShear g lo hi η q 1 = q 1) ∧
      (∀ q, q 1 ∉ Ioo lo hi → rowShear g lo hi η q = q) ∧
      (∀ q q', q 1 = q' 1 → q 0 < q' 0 → rowShear g lo hi η q 0 < rowShear g lo hi η q' 0) ∧
      (∀ q, ∃ a b, 0 < a ∧ ∀ v : Space, fderiv ℝ (rowShear g lo hi η) q v 0 = a * v 0 + b * v 1 ∧
        fderiv ℝ (rowShear g lo hi η) q v 1 = v 1) ∧
      (∀ k, ∀ y ∈ Icc lo hi, rowShear g lo hi η (g k y) = straightTarget g lo hi η k y) ∧
      ∃ T', IsMovedIn φ (columnBox lo hi) T T' ∧
        (spacePicture φ T').restrict (columnBox lo hi) = (movePoint (rowShear g lo hi η) ''
          ((spacePicture φ T).restrict (columnBox lo hi)).ribbons, ∅) := by
  cases n with
  | zero =>
    refine ⟨contDiff_id, fun q => rfl, fun q _ => rfl, fun q q' _ h => h,
      fun q => ⟨1, 0, one_pos, fun v => by simp [rowShear, fderiv_id]⟩, fun k => k.elim0,
      T, IsMovedIn.refl, Prod.ext ?_ ?_⟩
    · simp only [rowShear, movePoint_id, image_id']
    · refine eq_empty_of_forall_notMem ?_
      rintro c ⟨⟨i, hi⟩, p, hp⟩
      exact disjoint_left.1 h.coupons (mem_iUnion.2 ⟨i, p.1, p.2,
        (congrFun (congrArg Prod.fst hi) p :)⟩) hp
  | succ n =>
    exact exists_shear hφ T hη g (straightTarget g lo hi η) h.contDiff hG h.height hGy h.strictMono
      hGm h.inside hGi h.cover h.coupons hend

omit [FiniteDimensional ℝ E] in
/-- The straight target of a row is smooth, keeps the heights, is ordered and inside the column,
and is the row near the ends of the slab. -/
theorem IsGraphRow.straightTarget_spec {n : ℕ} {g : Fin n → ℝ → Space} {e : Fin n → TangleEnd κ}
    {lo hi η : ℝ} (hη : 0 < η) (h : IsGraphRow φ T g e lo hi) :
    (∀ k, ContDiff ℝ ∞ (straightTarget g lo hi η k)) ∧
      (∀ y ∈ Icc lo hi, StrictMono fun k => straightTarget g lo hi η k y 0) ∧
      (∀ k, ∀ y ∈ Icc lo hi, |straightTarget g lo hi η k y 0| < 1 ∧
        |straightTarget g lo hi η k y 2| < 1) ∧
      (∀ k y, straightTarget g lo hi η k y 1 = y) ∧
      ∀ k, ∀ y ∈ Icc lo hi, y ≤ lo + η ∨ hi - η ≤ y → straightTarget g lo hi η k y = g k y := by
  set G := straightTarget g lo hi η
  have hGy : ∀ k y, G k y 1 = y := fun k y => by simp [G, straightTarget, h.height k y]
  have hG : ∀ k, ContDiff ℝ ∞ (G k) := fun k => by
    refine (h.contDiff k).add ((by unfold shearWeight; fun_prop :
      ContDiff ℝ ∞ (shearWeight lo hi (4 * η))).smul (ContDiff.sub ?_ (h.contDiff k)))
    exact contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
  have hG02 : ∀ k y, G k y 0 = g k y 0 + shearWeight lo hi (4 * η) y * (nestPlace k - g k y 0) ∧
      G k y 2 = g k y 2 + shearWeight lo hi (4 * η) y * (0 - g k y 2) := fun k y => by
    simp [G, straightTarget]
  have hGm : ∀ y ∈ Icc lo hi, StrictMono fun k => G k y 0 := fun y hy i j hij => by
    have h1 : g i y 0 < g j y 0 := h.strictMono y hy hij
    have h2 := nestPlace_strictMono (show (i : ℕ) < j from hij)
    obtain ⟨hw0, hw1⟩ := shearWeight_mem lo hi (4 * η) y
    show G i y 0 < G j y 0
    rw [(hG02 i y).1, (hG02 j y).1]
    rcases hw1.eq_or_lt with hw | hw
    · rw [hw]; linarith
    · nlinarith [mul_pos (sub_pos.2 hw) (sub_pos.2 h1), mul_nonneg hw0 (sub_pos.2 h2).le]
  have hGi : ∀ k, ∀ y ∈ Icc lo hi, |G k y 0| < 1 ∧ |G k y 2| < 1 := fun k y hy => by
    obtain ⟨hw0, hw1⟩ := shearWeight_mem lo hi (4 * η) y
    have key : ∀ x p : ℝ, |x| < 1 → |p| < 1 →
        |x + shearWeight lo hi (4 * η) y * (p - x)| < 1 := fun x p hx hp => by
      rw [abs_lt] at hx hp ⊢
      rcases hw1.eq_or_lt with hw | hw
      · rw [hw]
        constructor <;> linarith
      · constructor
        · nlinarith [mul_pos (sub_pos.2 hw) (neg_lt_iff_pos_add.1 hx.1),
            mul_nonneg hw0 (neg_lt_iff_pos_add.1 hp.1).le]
        · nlinarith [mul_pos (sub_pos.2 hw) (sub_pos.2 hx.2),
            mul_nonneg hw0 (sub_pos.2 hp.2).le]
    rw [(hG02 k y).1, (hG02 k y).2]
    exact ⟨key _ _ (h.inside k y hy).1 (abs_nestPlace_lt k),
      key _ _ (h.inside k y hy).2 (by simp)⟩
  have hend : ∀ k, ∀ y ∈ Icc lo hi, y ≤ lo + η ∨ hi - η ≤ y → G k y = g k y := fun k y _ hy => by
    have h0 : shearWeight lo hi (4 * η) y = 0 := shearWeight_eq_zero (by positivity)
      (hy.imp (fun _ => by linarith) fun _ => by linarith)
    simp [G, straightTarget, h0]
  exact ⟨hG, hGm, hGi, hGy, hend⟩

/-- **Straightening a row.** The graph is moved in the slab of the row; in every slab of the column
its picture is the picture moved by the map; where the target is straight it is a straight row. -/
theorem IsGraphRow.exists_straightened [T2Space M] (hφ : IsPositiveEmbedding o φ)
    {s : List (TangleEnd κ)} {g : Fin s.length → ℝ → Space} {lo hi η : ℝ}
    (hη : 0 < η) (h : IsGraphRow φ T g s.get lo hi) :
    ContDiff ℝ ∞ (rowShear g lo hi η) ∧
    (∀ q, rowShear g lo hi η q 1 = q 1) ∧
    (∀ q, q 1 ∉ Ioo lo hi → rowShear g lo hi η q = q) ∧
    (∀ q q', q 1 = q' 1 → q 0 < q' 0 → rowShear g lo hi η q 0 < rowShear g lo hi η q' 0) ∧
    (∀ q, ∃ a b, 0 < a ∧ ∀ v : Space, fderiv ℝ (rowShear g lo hi η) q v 0 = a * v 0 + b * v 1 ∧
      fderiv ℝ (rowShear g lo hi η) q v 1 = v 1) ∧
    ∃ T', IsMovedIn φ (columnBox lo hi) T T' ∧
      (∀ a b, (spacePicture φ T').restrict (columnBox a b) =
        (movePoint (rowShear g lo hi η) '' ((spacePicture φ T).restrict (columnBox a b)).ribbons,
          ((spacePicture φ T).restrict (columnBox a b)).coupons)) ∧
      ∀ a b, lo ≤ a → a < b → b ≤ hi →
        (∀ k, ∀ y ∈ Icc a b, straightTarget g lo hi η k y = !₂[nestPlace k, y, 0]) →
        (∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj ∈ columnBox a b → 0 < planeDet d) →
          IsNestRow φ T' s a b := by
  set F := rowShear g lo hi η with hFdef
  set G := straightTarget g lo hi η
  obtain ⟨hG, hGm, hGi, hGy, hend⟩ := h.straightTarget_spec hη
  obtain ⟨hF, hF1, hFout, hFmono, hFd, hFg, T', hmov, hrest⟩ :=
    rowShear_spec hφ hη h hG hGm hGi hGy hend
  change ContDiff ℝ ∞ F at hF
  change ∀ q, F q 1 = q 1 at hF1
  change ∀ k, ∀ y ∈ Icc lo hi, F (g k y) = G k y at hFg
  -- near and beyond the ends of the slab nothing moves
  have hid : ∀ q : Space, q 1 ∉ Ioo lo hi → F =ᶠ[𝓝 q] id := by
    intro q hq
    have hcases : q 1 < lo + η / 2 ∨ hi - η / 2 < q 1 := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hq
      rcases hq with hq | hq
      exacts [.inl (by linarith), .inr (by linarith)]
    have hopen : ∀ᶠ p in 𝓝 q, p 1 < lo + η / 2 ∨ hi - η / 2 < p 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto q).eventually
        (((isOpen_gt' (lo + η / 2)).union (isOpen_lt' (hi - η / 2))).mem_nhds hcases)
    filter_upwards [hopen] with p hp
    rw [hFdef]
    have hw : shearWeight lo hi η (p 1) = 0 :=
      shearWeight_eq_zero hη (hp.imp le_of_lt le_of_lt)
    have hall : ∀ {m : ℕ} (g' : Fin m → ℝ → Space), rowShear g' lo hi η p = p := by
      intro m g'
      cases m with
      | zero => rfl
      | succ m => ext i; fin_cases i <;> simp [rowShear, shearMap, hw]
    exact hall g
  have hcol : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj ∈ columnBox lo hi →
      ∃ k, d.framed.proj = g k (d.framed.proj 1) := fun d hd hm => by
    obtain ⟨k, y, -, he⟩ := mem_iUnion.1
      (h.cover.subset ⟨(ribbonSet_spacePicture hφ).subset ⟨d, hd, rfl⟩, hm⟩)
    refine ⟨k, ?_⟩
    have he' : g k y = d.framed.proj := he
    rw [← he', h.height k y]
  have hdir : ∀ d ∈ (spacePicture φ T).ribbons, d.direction.proj = d.framed.proj :=
    fun d hd => direction_proj_of_mem_ribbons hφ.1.injective hd
  -- the parts outside the slab of the row
  have hout : ((RibbonPicture.ofGraph T'.1).restrict (φ '' columnBox lo hi)ᶜ) =
      (RibbonPicture.ofGraph T.1).restrict (φ '' columnBox lo hi)ᶜ := hmov.2
  have houtd : ∀ d : RibbonPoint κ (𝓡 3) Space, d.framed.proj ∉ columnBox lo hi →
      (d ∈ (spacePicture φ T').ribbons ↔ d ∈ (spacePicture φ T).ribbons) := fun d hd => by
    have hm : (mapPoint φ d : RibbonPoint κ I M).framed.proj ∈ (φ '' columnBox lo hi)ᶜ :=
      fun ⟨q, hq, he⟩ => hd (hφ.1.injective he ▸ hq)
    have := Set.ext_iff.1 (congrArg Prod.fst hout) (mapPoint φ d)
    exact ⟨fun hd' => (this.1 ⟨hd', hm⟩).1, fun hd' => (this.2 ⟨hd', hm⟩).1⟩
  have hnone : ∀ c ∈ (spacePicture φ T).coupons, ∀ p, c.1 p ∉ columnBox lo hi := by
    rintro c ⟨i, hi⟩ p hp
    exact disjoint_left.1 h.coupons (mem_iUnion.2 ⟨i, p.1, p.2,
      (congrFun (congrArg Prod.fst hi) p :)⟩) hp
  have hcpn : (spacePicture φ T').coupons = (spacePicture φ T).coupons := by
    have hnone' : ∀ c ∈ (spacePicture φ T').coupons, ∀ p, c.1 p ∉ columnBox lo hi :=
        fun c hc p hp => by
      have := Set.ext_iff.1 (congrArg Prod.snd hrest) c
      exact (this.1 ⟨hc, p, hp⟩).elim
    refine Set.ext fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · have hm : φ (c.1 ⟨0, le_rfl, zero_le_one⟩) ∈ (φ '' columnBox lo hi)ᶜ :=
        fun ⟨q, hq, he⟩ => hnone' c hc _ (hφ.1.injective he ▸ hq)
      exact ((Set.ext_iff.1 (congrArg Prod.snd hout) (φ ∘ c.1, c.2)).1 ⟨hc, _, hm⟩).1
    · have hm : φ (c.1 ⟨0, le_rfl, zero_le_one⟩) ∈ (φ '' columnBox lo hi)ᶜ :=
        fun ⟨q, hq, he⟩ => hnone c hc _ (hφ.1.injective he ▸ hq)
      exact ((Set.ext_iff.1 (congrArg Prod.snd hout) (φ ∘ c.1, c.2)).2 ⟨hc, _, hm⟩).1
  have hFcol : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj ∈ columnBox lo hi →
      F d.framed.proj ∈ columnBox lo hi := fun d hd hm => by
    obtain ⟨k, hk⟩ := hcol d hd hm
    rw [hk, hFg k _ hm.2.2]
    exact ⟨(hGi k _ hm.2.2).1.le, (hGi k _ hm.2.2).2.le, (hGy k _).symm ▸ hm.2.2⟩
  have hkeep : ∀ d ∈ (spacePicture φ T).ribbons, d.framed.proj ∉ columnBox lo hi →
      |d.framed.proj 0| ≤ 1 → |d.framed.proj 2| ≤ 1 → movePoint F d = d := fun d hd hm h0 h2 => by
    have hy : d.framed.proj 1 ∉ Ioo lo hi := fun hy => hm ⟨h0, h2, Ioo_subset_Icc_self hy⟩
    rw [movePoint_congr (hid _ hy) (hdir d hd), movePoint_id]
  have heq : ∀ a b, (spacePicture φ T').restrict (columnBox a b) =
      (movePoint F '' ((spacePicture φ T).restrict (columnBox a b)).ribbons,
        ((spacePicture φ T).restrict (columnBox a b)).coupons) := fun a b => by
    refine Prod.ext (Set.ext fun d => ⟨fun hd => ?_, ?_⟩) ?_
    · by_cases hm : d.framed.proj ∈ columnBox lo hi
      · obtain ⟨d₀, ⟨hd₀, hm₀⟩, rfl⟩ := ((Set.ext_iff.1 (congrArg Prod.fst hrest) d).1
          ⟨hd.1, hm⟩)
        have hin : F d₀.framed.proj ∈ columnBox a b := hd.2
        refine ⟨d₀, ⟨hd₀, hm₀.1, hm₀.2.1, ?_⟩, rfl⟩
        exact hF1 _ ▸ hin.2.2
      · have hd₀ := (houtd d hm).1 hd.1
        exact ⟨d, ⟨hd₀, hd.2⟩, hkeep d hd₀ hm hd.2.1 hd.2.2.1⟩
    · rintro ⟨d₀, ⟨hd₀, hm₀⟩, rfl⟩
      by_cases hm : d₀.framed.proj ∈ columnBox lo hi
      · refine ⟨((Set.ext_iff.1 (congrArg Prod.fst hrest) _).2 ⟨d₀, ⟨hd₀, hm⟩, rfl⟩).1, ?_⟩
        show F d₀.framed.proj ∈ columnBox a b
        exact ⟨(hFcol d₀ hd₀ hm).1, (hFcol d₀ hd₀ hm).2.1, (hF1 _).symm ▸ hm₀.2.2⟩
      · rw [hkeep d₀ hd₀ hm hm₀.1 hm₀.2.1]
        exact ⟨(houtd d₀ hm).2 hd₀, hm₀⟩
    · exact Set.ext fun c => and_congr_left fun _ => Set.ext_iff.1 hcpn c
  refine ⟨hF, hF1, hFout, hFmono, hFd, T', hmov, heq, fun a b ha hab hb hGk hpos => ?_⟩
  have hI : Icc a b ⊆ Icc lo hi := Icc_subset_Icc ha hb
  -- the map carries the whole graphs to the targets
  have hFg' : ∀ k z, F (g k z) = G k z := fun k z => by
    by_cases hz : z ∈ Icc lo hi
    · exact hFg k z hz
    · rw [(hid (g k z) (by rw [h.height k z]; exact fun hz' => hz (Ioo_subset_Icc_self hz')))
        |>.self_of_nhds]
      have h0 : shearWeight lo hi (4 * η) z = 0 := shearWeight_eq_zero (by positivity)
        ((not_and_or.1 hz).imp (fun h' => by linarith [not_le.1 h']) fun h' => by
          linarith [not_le.1 h'])
      simp [G, straightTarget, h0]
  have hsub := Canon.Skein.columnBox_subset (a := lo) (b := hi) (a' := a) (b' := b)
    (by linarith) (by linarith)
  refine ⟨fun i j hij => nestPlace_strictMono hij, fun j => abs_nestPlace_lt j, ?_,
    fun j y hy => ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun c hc => ?_
    obtain ⟨p, hp⟩ := hc.2
    have hc' : c ∈ (spacePicture φ T').coupons := hc.1.1
    rw [hcpn] at hc'
    exact hnone c hc' p (hsub hp)
  · show _ ∈ (flatten _).ribbonSet
    rw [ribbonSet_flatten, heq a b, ← hGk j y hy, ← hFg j y (hI hy)]
    obtain ⟨hz, hzc⟩ := h.cover.superset (mem_iUnion.2 ⟨j, y, hI hy, rfl⟩)
    obtain ⟨d₀, hd₀, he⟩ := (ribbonSet_spacePicture hφ).superset hz
    have he' : d₀.framed.proj = g j y := he
    exact ⟨movePoint F d₀, ⟨d₀, ⟨hd₀, he'.symm ▸ ⟨hzc.1, hzc.2.1, (h.height j y).symm ▸ hy⟩⟩, rfl⟩,
      congrArg F he'⟩
  · rintro _ ⟨d, hd, rfl⟩ hm
    rw [heq a b] at hd
    obtain ⟨d₀, ⟨hd₀, hm₀⟩, rfl⟩ := hd
    obtain ⟨k, hk⟩ := hcol d₀ hd₀ (hsub hm₀)
    set y := d₀.framed.proj 1
    have hy : y ∈ Icc a b := hm₀.2.2
    obtain ⟨hde, r, hr, hrd⟩ := h.direction d₀ hd₀ k y (hI hy) hk
    have hp : F d₀.framed.proj = !₂[nestPlace k, y, 0] := by rw [hk, hFg k y (hI hy), hGk k y hy]
    obtain ⟨h1c, hpd⟩ := coord_one_planeDet_movePoint (F := F) (hdir d₀ hd₀) (hFd _)
    refine ⟨k, ?_, ?_, isFramedLeft_flattenPoint.2 (hpd.2 (hpos d₀ hd₀ hm₀)), ⟨hde.1, ?_⟩, ?_⟩
    · show F d₀.framed.proj 0 = _
      simp [hp]
    · show F d₀.framed.proj 2 = _
      simp [hp]
    · show bif (s.get k).2 then 0 < coord 1 (movePoint F d₀).direction else
        coord 1 (movePoint F d₀).direction < 0
      rw [h1c]
      exact hde.2
    have hchain : ∀ i : Fin 3, i ≠ 1 → coord i (movePoint F d₀).direction = 0 := fun i hi1 => by
      show coord i (tangentMap (𝓡 3) (𝓡 3) F d₀.direction) = 0
      rw [coord_tangentMap, hdir d₀ hd₀, hk, hrd, map_smul]
      suffices fderiv ℝ F (g k y) (deriv (g k) y) i = 0 by simp [this]
      have h1 : HasDerivAt (F ∘ g k) (fderiv ℝ F (g k y) (deriv (g k) y)) y :=
        (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
          ((h.contDiff k).differentiable (by simp) y).hasDerivAt
      have h2 : (F ∘ g k) =ᶠ[𝓝 y] G k := .of_forall (hFg' k)
      have h3 : HasDerivWithinAt (G k) (!₂[(0 : ℝ), 1, 0]) (Icc a b) y := by
        have hl : HasDerivAt (fun z : ℝ => (!₂[nestPlace k, 0, 0] : Space) +
            z • (!₂[(0 : ℝ), 1, 0] : Space)) (!₂[(0 : ℝ), 1, 0]) y := by
          simpa using ((hasDerivAt_id y).smul_const (!₂[(0 : ℝ), 1, 0] : Space)).const_add
            (!₂[nestPlace k, 0, 0] : Space)
        refine hl.hasDerivWithinAt.congr (fun z hz => ?_) ?_ <;>
          (rw [hGk k _ (by assumption)]; ext i; fin_cases i <;> simp)
      have h4 := (h1.congr_of_eventuallyEq h2.symm).hasDerivWithinAt (s := Icc a b)
      rw [(uniqueDiffOn_Icc hab y hy).eq_deriv _ h4 h3]
      fin_cases i <;> simp at hi1 ⊢
    exact ⟨hchain 0 (by decide), hchain 2 (by decide)⟩

end RibbonSkein.OtherBridge
