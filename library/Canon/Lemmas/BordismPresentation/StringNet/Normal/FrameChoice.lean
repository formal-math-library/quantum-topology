import Canon.Lemmas.BordismPresentation.StringNet.Normal.Columns
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualMargin
import Canon.Lemmas.BordismPresentation.StringNet.Normal.FaceFrame

/-!
# Frames at one side and at two sides of a polygon

A frame at one side of a polygon has that side at its bottom and its top in the empty stretch
after the side; a frame at two sides has them at its bottom and at its top.  At a good height the
value of a graph in either frame, turned, is the reading of the polygon.

## Main results

* `BordismPresentation.StringNets.exists_frame_one`: a frame at one side.
* `BordismPresentation.StringNets.exists_frame_two`: a frame at two sides.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {η : ℝ}

/-- The places before and after a member of a list. -/
theorem exists_get_of_split {α : Type*} {L l₁ l₂ : List α} {x : α} (e : L = l₁ ++ x :: l₂) :
    (∃ k : Fin L.length, (k : ℕ) = l₁.length ∧ L.get k = x) ∧
      (∀ d ∈ l₁, ∃ k : Fin L.length, (k : ℕ) < l₁.length ∧ L.get k = d) ∧
      ∀ d ∈ l₂, ∃ k : Fin L.length, l₁.length < (k : ℕ) ∧ L.get k = d := by
  subst e
  refine ⟨⟨⟨l₁.length, by simp⟩, rfl, by simp⟩, fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd
    exact ⟨⟨k, by simp; omega⟩, hk, List.getElem_append_left hk⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd
    exact ⟨⟨l₁.length + (k + 1), by simp; omega⟩, by simp, by
      simp [List.getElem_append_right]⟩

/-- The side of a dart on the rim, and where its frame lies in it. -/
theorem frame_bounds (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {f : F} {d : D}
    (j : Fin (_root_.StringNet.walk M (base.1 f)).length)
    (hj : (_root_.StringNet.walk M (base.1 f)).get j = d) :
    sideStart base d = (j : ℝ) / (_root_.StringNet.walk M (base.1 f)).length ∧
      sideStart base d + sideDuration base d =
        ((j : ℝ) + 1) / (_root_.StringNet.walk M (base.1 f)).length ∧
      0 < sideDuration base d ∧ 0 ≤ sideStart base d ∧
      sideStart base d + sideDuration base d ≤ 1 ∧ sideStart base d < frameStart base η d ∧
      frameStart base η d < frameEnd base η d ∧
      frameEnd base η d < sideStart base d + sideDuration base d := by
  subst hj
  obtain ⟨e₁, e₂⟩ := sideStart_get (base := base) j rfl
  obtain ⟨f₁, f₂, -, f₄, f₅, f₆⟩ := frameStart_get (base := base) hη j
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 f)).length := by
    exact_mod_cast length_walk_pos (base := base) f
  have hsum : sideStart base ((_root_.StringNet.walk M (base.1 f)).get j) +
      sideDuration base ((_root_.StringNet.walk M (base.1 f)).get j) =
        ((j : ℝ) + 1) / (_root_.StringNet.walk M (base.1 f)).length := by
    rw [e₁, e₂, ← add_div]
  refine ⟨e₁, hsum, e₂ ▸ one_div_pos.2 hn, e₁ ▸ div_nonneg (Nat.cast_nonneg _) hn.le,
    hsum ▸ f₆, ?_, f₄, hsum ▸ f₅⟩
  rw [e₁, f₁]
  exact div_lt_div_of_pos_right
    (lt_add_of_pos_right _ (div_pos hη.1 (by linarith [hη.2]))) hn

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {Δ : CellDecomposition σ M base} {U : Set S} {G : ColouredGraph C σ U}

omit [PivotalCategoryB C] [T2Space S] in
/-- Next to a corner the line of a side is off the graph. -/
theorem IsFaceClearAt.gap_rim (H : IsFaceClearAt Δ G.toGraphData η) {f : F} {d : D}
    (hd : M.face d = f) {u τ : ℝ} (hu : u ∈ Icc η (2 * η) ∪ Icc (1 - 2 * η) (1 - η))
    (hτ : τ = sideStart base d + sideDuration base d * ((u - η) / (1 - 2 * η))) :
    faceDisc Δ η f (rim τ) ∉ G.support := by
  subst hd hτ
  show faceDisc Δ η (M.face d) (sideLinePoint base η d u) ∉ _
  rw [faceDisc_sidePoint Δ H.mem]
  exact H.gap d u hu

/-- **The value in a frame with given stretches, turned, is the reading.** -/
theorem IsFaceClearAt.exists_frameReading (hC : IsUnitCentral C)
    (H : IsFaceClearAt Δ G.toGraphData η)
    {W : D → List (ℝ × (C × Bool))} (hW : ∀ d, IsSideList Δ G η d (W d)) (f : F) {κ : ℂ → ℂ}
    {θ : ℝ → ℝ} {s e s' e' : ℝ} (hκ : IsSquareChange κ) (hs : 0 < s) (he' : e' < 1)
    (hθ : StrictMonoOn θ (Icc 0 1)) (h0 : θ 0 = s) (h1 : θ (1 / 4) = e) (h2 : θ (1 / 2) = s')
    (h3 : θ (3 / 4) = e') (h4 : θ 1 = s + 1)
    (hrim : ∀ t ∈ Icc (0 : ℝ) 1, κ (rim t) = rim (if θ t < 1 then θ t else θ t - 1))
    (hcor : ∀ a ∈ [s, e, s', e'], faceDisc Δ η f (rim a) ∉ G.support)
    {l₁ lb lr lt l₅ : List D}
    (hwalk : _root_.StringNet.walk M (base.1 f) = l₁ ++ (lb ++ (lr ++ (lt ++ l₅))))
    (I₁ : LegsIn (Ico 0 s) (l₁.flatMap (blockLegs base η W)))
    (Ib : LegsIn (Ioo s e) (lb.flatMap (blockLegs base η W)))
    (Ir : LegsIn (Ioo e s') (lr.flatMap (blockLegs base η W)))
    (It : LegsIn (Ioo s' e') (lt.flatMap (blockLegs base η W)))
    (I₅ : LegsIn (Ioo e' 1) (l₅.flatMap (blockLegs base η W)))
    {B R T P Q : List (C × Bool)} (eB : B = lb.flatMap fun d => (W d).map Prod.snd)
    (eR : R = lr.flatMap fun d => (W d).map Prod.snd)
    (eT : T = lt.flatMap fun d => (W d).map Prod.snd)
    (eP : P = l₁.flatMap fun d => (W d).map Prod.snd)
    (eQ : Q = l₅.flatMap fun d => (W d).map Prod.snd) :
    ∃ c : 𝟙_ C ⟶ lineObj (B ++ (R ++ (T ++ (Q ++ P)))),
      IsSquareValue G.toGraphData (faceDisc Δ η f ∘ κ) B R T (Q ++ P) c ∧
        IsFaceValue G.toGraphData (faceDisc Δ η f) (P ++ (B ++ (R ++ (T ++ Q))))
          (linePairing.turn (B ++ (R ++ (T ++ Q))) P (by simp) rfl c) := by
  have hd := isEmbeddedDisc_faceDisc Δ H.mem f
  have inc : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 → θ a < θ b := fun ha hab hb =>
    hθ ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
  have hlast : θ (3 / 4) < 1 := h3 ▸ he'
  have hcorner : ∀ z : ℂ, (z.re = 0 ∨ z.re = 1) → (z.im = 0 ∨ z.im = 1) →
      (faceDisc Δ η f ∘ κ) z ∉ G.support := by
    intro z hre him
    obtain ⟨t, ht, ht', rfl, hm⟩ : ∃ t, t ∈ Icc (0 : ℝ) (3 / 4) ∧ θ t < 1 ∧ z = rim t ∧
        θ t ∈ [s, e, s', e'] := by
      rcases hre with hre | hre <;> rcases him with him | him
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, (inc le_rfl (by norm_num) (by norm_num)).trans hlast,
          Complex.ext (by norm_num [rim, hre]) (by norm_num [rim, him]), by simp [h0]⟩
      · exact ⟨3 / 4, ⟨by norm_num, le_rfl⟩, hlast,
          Complex.ext (by norm_num [rim, hre]) (by norm_num [rim, him]), by simp [h3]⟩
      · exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩,
          (inc (by norm_num) (by norm_num) (by norm_num)).trans hlast,
          Complex.ext (by norm_num [rim, hre]) (by norm_num [rim, him]), by rw [h1]; simp⟩
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
          (inc (by norm_num) (by norm_num) (by norm_num)).trans hlast,
          Complex.ext (by norm_num [rim, hre]) (by norm_num [rim, him]), by rw [h2]; simp⟩
    rw [Function.comp_apply, hrim t ⟨ht.1, by linarith [ht.2]⟩, if_pos ht']
    exact hcor _ hm
  obtain ⟨L, c₀, hv⟩ := exists_hasValue G (hκ.isEmbeddedDisc hd) isPiece_unitSquare
    (isTransverse_comp G hd hκ (H.isTransverse_faceDisc f))
  obtain ⟨b, r, t, l, c, Z⟩ :=
    exists_isSquareValue G (hκ.isEmbeddedDisc hd) hv hcorner
  rw [← map_colour_blockLegs (base := base) (η := η)] at eB eR eT eP eQ
  subst eB eR eT eP eQ
  obtain ⟨rfl, rfl, rfl, rfl, hF⟩ := Z.faceValue hC G hd hκ hs he' hθ h0 h1 h2 h3 h4 hrim
    (fun L HL hL => (IsSideList.eq_face H hW HL hL).trans (by
      rw [hwalk]
      simp [List.flatMap_append])) I₁ Ib Ir It I₅
  exact ⟨c, Z, hF⟩

variable (Δ) in
/-- **A frame at one side.** -/
theorem exists_frame_one (hC : IsUnitCentral C) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (x : D) :
    ∃ (l₁ l₂ : List D) (κ : ℂ → ℂ),
      _root_.StringNet.walk M (base.1 (M.face x)) = l₁ ++ x :: l₂ ∧ x ∉ l₁ ++ l₂ ∧
      IsSquareChange κ ∧
      (∀ z ∈ coneTriangle,
        κ z = rimCone squareCentre (frameStart base η x) (frameEnd base η x) z) ∧
      ∀ G : ColouredGraph C σ U, IsFaceClearAt Δ G.toGraphData η →
        ∀ W : D → List (ℝ × (C × Bool)), (∀ d, IsSideList Δ G η d (W d)) →
        ∃ c : 𝟙_ C ⟶ lineObj ((W x).map Prod.snd ++ ([] ++ ([] ++
            ((l₂.flatMap fun d => (W d).map Prod.snd) ++
              l₁.flatMap fun d => (W d).map Prod.snd)))),
          IsSquareValue G.toGraphData (faceDisc Δ η (M.face x) ∘ κ) ((W x).map Prod.snd) [] []
            ((l₂.flatMap fun d => (W d).map Prod.snd) ++
              l₁.flatMap fun d => (W d).map Prod.snd) c ∧
          IsFaceValue G.toGraphData (faceDisc Δ η (M.face x))
            ((l₁.flatMap fun d => (W d).map Prod.snd) ++
              ((W x).map Prod.snd ++ l₂.flatMap fun d => (W d).map Prod.snd))
            (linePairing.turn ((W x).map Prod.snd ++ l₂.flatMap fun d => (W d).map Prod.snd)
              (l₁.flatMap fun d => (W d).map Prod.snd) (by simp) rfl c) := by
  obtain ⟨l₁, l₂, hw⟩ := List.append_of_mem
    ((_root_.StringNet.mem_walk_base_iff M base.2 (M.face x) x).2 rfl)
  have hnd := _root_.StringNet.nodup_walk M (base.1 (M.face x))
  rw [hw, List.nodup_middle, List.nodup_cons] at hnd
  obtain ⟨⟨i, hi, hix⟩, hbefore, hafter⟩ := exists_get_of_split hw
  obtain ⟨es, ee, hdur, hst, hle, hs, hse, he⟩ := frame_bounds hη i hix
  obtain ⟨h0, h4⟩ := hη
  have hd : 0 < 1 - 2 * η := by linarith
  set s' := sideStart base x + sideDuration base x * ((1 - 3 * η / 2 - η) / (1 - 2 * η)) with hs'
  set e' := sideStart base x + sideDuration base x * ((1 - 5 * η / 4 - η) / (1 - 2 * η)) with he'
  have hes : frameEnd base η x < s' :=
    add_lt_add_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hd) hdur) _
  have hse' : s' < e' :=
    add_lt_add_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hd) hdur) _
  have hee : e' < sideStart base x + sideDuration base x :=
    add_lt_add_right (mul_lt_of_lt_one_right hdur ((div_lt_one hd).2 (by linarith))) _
  obtain ⟨κ, kc, ki, kq, ko, ks, kcone, -, θ, tm, t0, t1, t2, t3, t4, trim⟩ :=
    exists_rimChange (hst.trans_lt hs) hse hes hse' (hee.trans_le hle)
  refine ⟨l₁, l₂, κ, hw, hnd.1, ⟨kc, ki, ks, kq, ko⟩, kcone, fun G H W hW => ?_⟩
  have hn : (0 : ℝ) ≤ (_root_.StringNet.walk M (base.1 (M.face x))).length := Nat.cast_nonneg _
  refine H.exists_frameReading hC hW (M.face x) ⟨kc, ki, ks, kq, ko⟩ (hst.trans_lt hs)
    (hee.trans_le hle) tm t0 t2 t3 t4 t1 trim (fun a ha => ?_) (lb := [x]) (lr := []) (lt := [])
    (by simpa using hw) ?_ ?_ (fun y hy => by simp at hy) (fun y hy => by simp at hy) ?_
    (by simp) rfl rfl rfl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact H.gap_rim (u := 2 * η) rfl (.inl ⟨by linarith, le_rfl⟩) (by rw [frameStart]; ring)
    · exact H.gap_rim (u := 1 - 2 * η) rfl (.inr ⟨le_rfl, by linarith⟩)
        (by rw [frameEnd]; ring)
    · exact H.gap_rim rfl (.inr ⟨by linarith, by linarith⟩) hs'
    · exact H.gap_rim rfl (.inr ⟨by linarith, by linarith⟩) he'
  · refine legsIn_blocks (f := M.face x) ⟨h0, h4⟩ (fun d => (hW d).mem) fun d hd => ?_
    obtain ⟨j, hj, rfl⟩ := hbefore d hd
    refine ⟨j, rfl, Ioo_subset_Ico_self.trans (Ico_subset_Ico (div_nonneg (Nat.cast_nonneg _) hn)
      (le_trans ?_ hs.le))⟩
    rw [es]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show (j : ℕ) + 1 ≤ i by omega)) hn
  · have h := legsIn_block ⟨h0, h4⟩ (fun d => (hW d).mem) i
    rw [hix] at h
    rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · refine legsIn_blocks (f := M.face x) ⟨h0, h4⟩ (fun d => (hW d).mem) fun d hd => ?_
    obtain ⟨j, hj, rfl⟩ := hafter d hd
    refine ⟨j, rfl, Ioo_subset_Ioo (hee.le.trans ?_)
      ((div_le_one (by exact_mod_cast length_walk_pos (base := base) (M.face x))).2
        (by exact_mod_cast j.2))⟩
    rw [ee]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show (i : ℕ) + 1 ≤ j by omega)) hn

variable (Δ) in
/-- **A frame at two sides.** -/
theorem exists_frame_two (hC : IsUnitCentral C) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {x y : D}
    (hf : M.face y = M.face x) (hxy : (sideIndex base x : ℕ) < sideIndex base y) :
    ∃ (l₁ l₂ l₃ : List D) (κ : ℂ → ℂ),
      _root_.StringNet.walk M (base.1 (M.face x)) = l₁ ++ x :: (l₂ ++ y :: l₃) ∧
      x ∉ l₁ ++ (l₂ ++ l₃) ∧ y ∉ l₁ ++ (l₂ ++ l₃) ∧
      IsSquareChange κ ∧
      (∀ z ∈ coneTriangle,
        κ z = rimCone squareCentre (frameStart base η x) (frameEnd base η x) z) ∧
      (∀ z ∈ coneTriangle, κ (1 + Complex.I - z) =
        rimCone squareCentre (frameStart base η y) (frameEnd base η y) z) ∧
      ∀ G : ColouredGraph C σ U, IsFaceClearAt Δ G.toGraphData η →
        ∀ W : D → List (ℝ × (C × Bool)), (∀ d, IsSideList Δ G η d (W d)) →
        ∃ c : 𝟙_ C ⟶ lineObj ((W x).map Prod.snd ++ ((l₂.flatMap fun d => (W d).map Prod.snd) ++
            ((W y).map Prod.snd ++ ((l₃.flatMap fun d => (W d).map Prod.snd) ++
              l₁.flatMap fun d => (W d).map Prod.snd)))),
          IsSquareValue G.toGraphData (faceDisc Δ η (M.face x) ∘ κ) ((W x).map Prod.snd)
            (l₂.flatMap fun d => (W d).map Prod.snd) ((W y).map Prod.snd)
            ((l₃.flatMap fun d => (W d).map Prod.snd) ++
              l₁.flatMap fun d => (W d).map Prod.snd) c ∧
          IsFaceValue G.toGraphData (faceDisc Δ η (M.face x))
            ((l₁.flatMap fun d => (W d).map Prod.snd) ++ ((W x).map Prod.snd ++
              ((l₂.flatMap fun d => (W d).map Prod.snd) ++
                ((W y).map Prod.snd ++ l₃.flatMap fun d => (W d).map Prod.snd))))
            (linePairing.turn ((W x).map Prod.snd ++
                ((l₂.flatMap fun d => (W d).map Prod.snd) ++
                  ((W y).map Prod.snd ++ l₃.flatMap fun d => (W d).map Prod.snd)))
              (l₁.flatMap fun d => (W d).map Prod.snd) (by simp) rfl c) := by
  set w := _root_.StringNet.walk M (base.1 (M.face x)) with hwdef
  have hnd : w.Nodup := _root_.StringNet.nodup_walk M _
  -- the place of `y` in the polygon of `x`
  obtain ⟨j, hjy, hij⟩ : ∃ j : Fin w.length, w.get j = y ∧ (sideIndex base x : ℕ) < j := by
    have h := getElem?_sideIdx (base := base) y
    generalize (sideIndex base y : ℕ) = n at h hxy
    rw [hf] at h
    obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨⟨_, hlt⟩, e, hxy⟩
  set i := sideIndex base x with hidef
  have hix : w.get i = x := get_sideIndex x
  obtain ⟨l₁, l₂, l₃, hw, hl₁, hl₂⟩ : ∃ l₁ l₂ l₃, w = l₁ ++ x :: (l₂ ++ y :: l₃) ∧
      l₁.length = i ∧ (l₁ ++ x :: l₂).length = j := by
    refine ⟨w.take i, (w.take j).drop (i + 1), w.drop (j + 1), ?_, by simp; omega, by simp; omega⟩
    have hi : w[(i : ℕ)]'i.2 = x := hix
    have hj : w[(j : ℕ)]'j.2 = y := hjy
    have h1 : w = w.take j ++ y :: w.drop (j + 1) := by
      rw [← hj, List.getElem_cons_drop, List.take_append_drop]
    have hi' : (i : ℕ) < (w.take j).length := by simp; omega
    have h2 : w.take j = w.take i ++ x :: (w.take j).drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i (w.take j), ← List.getElem_cons_drop hi']
      rw [List.take_take, min_eq_left (by omega), List.getElem_take, hi]
    exact h1.trans ((congrArg (· ++ y :: w.drop (j + 1)) h2).trans (by simp))
  have hw' : w = (l₁ ++ x :: l₂) ++ y :: l₃ := by rw [hw]; simp
  obtain ⟨-, hbx, hax⟩ := exists_get_of_split hw
  obtain ⟨-, hby, hay⟩ := exists_get_of_split hw'
  obtain ⟨esx, eex, -, hstx, -, hsx, hsex, hex⟩ := frame_bounds hη i hix
  obtain ⟨esy, eey, -, hsty, hley, hsy, hsey, hey⟩ := frame_bounds hη j hjy
  have hn : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hxy' : sideStart base x + sideDuration base x ≤ sideStart base y := by
    rw [esy, eex]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show (i : ℕ) + 1 ≤ j by omega)) hn
  obtain ⟨κ, kc, ki, kq, ko, ks, kcone, kcone', θ, tm, t0, t1, t2, t3, t4, trim⟩ :=
    exists_rimChange (hstx.trans_lt hsx) hsex ((hex.trans_le hxy').trans hsy) hsey
      (hey.trans_le hley)
  have hnd' := hnd
  rw [hw, List.nodup_middle, List.nodup_cons] at hnd'
  rw [hw', List.nodup_middle, List.nodup_cons] at hnd
  refine ⟨l₁, l₂, l₃, κ, hw, fun h => hnd'.1 (by simp at h ⊢; tauto),
    fun h => hnd.1 (by simp at h ⊢; tauto), ⟨kc, ki, ks, kq, ko⟩, kcone,
    fun z hz => by simpa using kcone' (1 + Complex.I - z) (by simpa using hz), fun G H W hW => ?_⟩
  obtain ⟨h0, h4⟩ := hη
  refine H.exists_frameReading hC hW (M.face x) ⟨kc, ki, ks, kq, ko⟩ (hstx.trans_lt hsx)
    (hey.trans_le hley) tm t0 t2 t3 t4 t1 trim (fun a ha => ?_) (lb := [x]) (lr := l₂) (lt := [y])
    (by simpa using hw) ?_ ?_ ?_ ?_ ?_ (by simp) rfl (by simp) rfl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact H.gap_rim (u := 2 * η) rfl (.inl ⟨by linarith, le_rfl⟩) (by rw [frameStart]; ring)
    · exact H.gap_rim (u := 1 - 2 * η) rfl (.inr ⟨le_rfl, by linarith⟩)
        (by rw [frameEnd]; ring)
    · exact H.gap_rim (u := 2 * η) hf (.inl ⟨by linarith, le_rfl⟩) (by rw [frameStart]; ring)
    · exact H.gap_rim (u := 1 - 2 * η) hf (.inr ⟨le_rfl, by linarith⟩)
        (by rw [frameEnd]; ring)
  · refine legsIn_blocks (f := M.face x) ⟨h0, h4⟩ (fun d => (hW d).mem) fun d hd => ?_
    obtain ⟨k, hk, rfl⟩ := hbx d hd
    refine ⟨k, rfl, Ioo_subset_Ico_self.trans (Ico_subset_Ico (div_nonneg (Nat.cast_nonneg _) hn)
      (le_trans ?_ hsx.le))⟩
    rw [esx]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show (k : ℕ) + 1 ≤ i by omega)) hn
  · have h := legsIn_block ⟨h0, h4⟩ (fun d => (hW d).mem) i
    rw [hix] at h
    rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · refine legsIn_blocks (f := M.face x) ⟨h0, h4⟩ (fun d => (hW d).mem) fun d hd => ?_
    obtain ⟨k, hk, rfl⟩ := hax d (List.mem_append_left _ hd)
    obtain ⟨k', hk', hkk⟩ := hby _ (List.mem_append_right _ (List.mem_cons_of_mem _ hd))
    obtain rfl : k' = k :=
      List.nodup_iff_injective_get.1 (_root_.StringNet.nodup_walk M _) hkk
    refine ⟨k', rfl, Ioo_subset_Ioo (hex.le.trans ?_) (le_trans ?_ hsy.le)⟩
    · rw [eex]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show (i : ℕ) + 1 ≤ k' by omega)) hn
    · rw [esy]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show (k' : ℕ) + 1 ≤ j by omega)) hn
  · have h := legsIn_block ⟨h0, h4⟩ (fun d => (hW d).mem) j
    rw [hjy] at h
    rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · refine legsIn_blocks (f := M.face x) ⟨h0, h4⟩ (fun d => (hW d).mem) fun d hd => ?_
    obtain ⟨k, hk, rfl⟩ := hay d hd
    refine ⟨k, rfl, Ioo_subset_Ioo (hey.le.trans ?_)
      ((div_le_one (by exact_mod_cast length_walk_pos (base := base) (M.face x))).2
        (by exact_mod_cast k.2))⟩
    rw [eey]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show (j : ℕ) + 1 ≤ k by omega)) hn

end BordismPresentation.StringNets
