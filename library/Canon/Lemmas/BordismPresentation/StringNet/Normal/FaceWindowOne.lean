import Canon.Lemmas.BordismPresentation.StringNet.Normal.BandSquare
import Canon.Lemmas.BordismPresentation.StringNet.Normal.FrameChoice
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Windows

/-!
# Windows at an edge between two polygons

A polygon with one side on the edge has the window of this side in the lower row of its frame; the
upper row misses the changed set.  So its reading is a common value followed by the morphism of
the window, and the other polygons do not change.

## Main results

* `BordismPresentation.StringNets.exists_face_window`: the window in one polygon.
* `BordismPresentation.StringNets.hasWindows_of_face_ne`: the windows at the edge.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Autonomous
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- A reading does not see equalities of the lists. -/
theorem IsFaceValue.congr {G : GraphData C S} {h : ℂ → S} {ℓ ℓ' : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj ℓ} {c' : 𝟙_ C ⟶ lineObj ℓ'} (e : ℓ = ℓ') (hc : HEq c c')
    (H : IsFaceValue G h ℓ c) : IsFaceValue G h ℓ' c' := by
  subst e
  obtain rfl := eq_of_heq hc
  exact H

omit [PivotalCategoryB C] in
/-- A morphism in a word does not see the name of its target. -/
theorem inWord_target_congr {U Z Y Y₁ W₀ : List (C × Bool)} (e : Y₁ = U ++ (Y ++ W₀))
    {f : lineObj Z ⟶ lineObj Y} :
    HEq (inWord (o := lineLetter) (L := U ++ (Z ++ W₀)) (L' := U ++ (Y ++ W₀)) U W₀ rfl rfl f)
      (inWord (o := lineLetter) (L := U ++ (Z ++ W₀)) (L' := Y₁) U W₀ rfl e f) := by
  subst e
  rfl

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {η : ℝ}
  {ι : Type w} [Finite ι] {U K : Set S} {a b h δ : ℝ}

/-- **The window in a polygon with one side on the edge.** -/
theorem exists_face_window (hC : IsUnitCentral C) (G : ι → ColouredGraph C σ U)
    (i₀ : ι) (Hc : ∀ i, IsFaceClearAt Δ (G i).toGraphData η)
    {W : ι → D → List (ℝ × (C × Bool))} (hW : ∀ i x, IsSideList Δ (G i) η x (W i x))
    (x : D) (hf : M.face (M.flip x) ≠ M.face x) (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    (hab : a < b) (hh : η < h) (hηδ : η < δ) (hha : h + 3 * δ < a) (hhb : h + 3 * δ < 1 - b)
    (hKx : K ⊆ edgeKite Δ x '' (Ioo a b ×ℂ Ioo (-h) h)) :
    ∃ w ∈ Ioo h (h + δ), ∃ P : ℝ → ℝ → Prop, (∀ᶠ A in cofinite, ∀ᶠ B in cofinite, P A B) ∧
      ∀ A B, kiteAbscissa η A ∈ Ioo (a - δ) a → kiteAbscissa η B ∈ Ioo b (b + δ) → P A B →
        ∃ (bl br X₂ τ X₁' : List (C × Bool)) (T : ι → List (C × Bool))
          (cp : ∀ i, 𝟙_ C ⟶ lineObj (oppositeLine (T i) ++ (X₂ ++ (τ ++ X₁'))))
          (eb : ∀ i, (W i x).map Prod.snd = bl ++ (oppositeLine (T i) ++ br)),
          (∀ i, IsSquareValue (G i).toGraphData (kiteFrame Δ η x ∘ rectMap A B η w)
              (oppositeLine (T i)) X₂ τ X₁' (cp i) ∧
            bl.length = {u ∈ Ioo (0 : ℝ) 1 |
              kiteFrame Δ η x ⟨A * u, η⟩ ∈ (G i).support}.ncard) ∧
          ∀ W' : D → List (C × Bool),
            W' x = bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br) →
            (∀ i y, M.face y = M.face x → y ≠ x → W' y = (W i y).map Prod.snd) →
            ∃ ν : 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base.1 (M.face x))).flatMap W'),
              ∀ i (g : ∀ y, lineObj (W' y) ⟶ lineObj ((W i y).map Prod.snd)),
                (∀ y, M.face y = M.face x → y ≠ x →
                  ∃ e : W' y = (W i y).map Prod.snd, g y = (castIso lineLetter e).hom) →
                HEq (g x) (inWord (o := lineLetter)
                  (L := bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br))
                  (L' := (W i x).map Prod.snd) bl br rfl (eb i) (windowMate (cp i))) →
                ∃ φ, IsFaceValue (G i).toGraphData (faceDisc Δ η (M.face x))
                    ((_root_.StringNet.walk M (base.1 (M.face x))).flatMap
                      fun y => (W i y).map Prod.snd) φ ∧
                  φ = ν ≫ blockLift g (_root_.StringNet.walk M (base.1 (M.face x))) := by
  have hη := (Hc i₀).mem
  obtain ⟨η0, η4⟩ := id hη
  obtain ⟨l₁, l₂, κ, hwalk, hx, hκ, hcone, hval⟩ := exists_frame_one (Δ := Δ) hC hη x
  choose c hsq hface using fun i => hval (G i) (Hc i) (W i) (hW i)
  set k := faceDisc Δ η (M.face x) ∘ κ
  have hd : IsEmbeddedDisc σ (range Δ.point)ᶜ k :=
    hκ.isEmbeddedDisc (isEmbeddedDisc_faceDisc Δ hη _)
  have hd₁ : IsEmbeddedDisc σ (range Δ.point)ᶜ (k ∘ rectMap 0 1 0 1) := by rwa [rectMap_unit]
  have hk : ∀ u w, η ≤ w → w + η < kiteAbscissa η u → w + η < 1 - kiteAbscissa η u →
      k ⟨u, (w - η) / (1 - 2 * η)⟩ = kiteFrame Δ η x ⟨u, w⟩ :=
    fun u w h₁ h₂ h₃ => faceDisc_frame Δ hη x hcone h₁ h₂ h₃
  have Hsq : ∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap 0 1 0 1) ((W i x).map Prod.snd) []
      [] ((l₂.flatMap fun y => (W i y).map Prod.snd) ++
        l₁.flatMap fun y => (W i y).map Prod.snd) (c i) := fun i => by
    rw [rectMap_unit]
    exact hsq i
  -- a point of the frame in the changed set is over the rectangle, low in the frame
  have place : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → k ⟨u, v⟩ ∈ K →
      kiteAbscissa η u ∈ Ioo a b ∧ v * (1 - 2 * η) + η < h := by
    intro u v hu hv hmem
    obtain ⟨q, hq, e⟩ := hKx hmem
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := id hq
    have hqr : q ∈ edgeRhombus := ⟨by rw [abs_lt]; constructor <;> linarith,
      by rw [abs_lt]; constructor <;> linarith⟩
    have hz : (⟨u, v⟩ : ℂ) ∈ unitSquare := ⟨hu, hv⟩
    rcases face_of_mem_faceDisc Δ hη x hqr (f := M.face x)
        ⟨κ ⟨u, v⟩, hκ.image_square ▸ mem_image_of_mem κ hz, e.symm⟩ with ⟨-, hqi⟩ | ⟨hf', -⟩
    · obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1
        (eq_of_frame hη hd.injOn hk hz hqi (by linarith) (by linarith) e.symm)
      simp only at e₁ e₂
      rw [e₁, e₂, div_mul_cancel₀ _ (by linarith), kiteAbscissa,
        mul_div_cancel₀ _ (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · exact absurd hf'.symm hf
  obtain ⟨Bp, hBp, hrow⟩ := exists_common_upper hC G i₀ hd₁ hK ha Hsq
  obtain ⟨w, hw, hwB⟩ : ∃ w ∈ Ioo h (h + δ), (w - η) / (1 - 2 * η) ∉ Bp := by
    obtain ⟨w, hw, hw'⟩ := ((Ioo_infinite (show h < h + δ by linarith)).sdiff
      (hBp.image fun p => p * (1 - 2 * η) + η)).nonempty
    refine ⟨w, hw, fun hmem => hw' ⟨_, hmem, ?_⟩⟩
    simp only
    rw [div_mul_cancel₀ _ (by linarith)]
    ring
  obtain ⟨hw₁, hw₂⟩ := id hw
  set p := (w - η) / (1 - 2 * η) with hp
  have hp0 : 0 < p := div_pos (by linarith) (by linarith)
  have hp1 : p < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hpw : p * (1 - 2 * η) = w - η := div_mul_cancel₀ _ (by linarith)
  obtain ⟨X, X', r₂, t₂, lu, c₂, eX, -, hlow⟩ := hrow p hwB hp0 hp1 <| disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ hzK
    obtain ⟨m1, m2⟩ := rectMap_mem zero_le_one hp1.le hz
    have := (place _ _ m1 ⟨hp0.le.trans m2.1, m2.2⟩ hzK).2
    nlinarith [m2.1]
  choose r₁ l₁' c₁ Hlow er et el ec using hlow
  refine ⟨w, hw, _, exists_sideStrip hC G i₀ hη (show η < w by linarith) hp hk
    (isEmbeddedDisc_rows hd₁ hp0 hp1).1 hK ha Hlow, fun A B hA hB hP => ?_⟩
  have inj : ∀ {u u' : ℝ}, kiteAbscissa η u < kiteAbscissa η u' → u < u' := fun {u u'} hlt => by
    simp only [kiteAbscissa] at hlt
    nlinarith
  obtain ⟨bl, br, X₂, τ, X₁', rr, ll, S₀, hwin⟩ := hP
    (inj (by linarith [hA.1, show kiteAbscissa η 0 = 2 * η by simp [kiteAbscissa]]))
    (inj (by linarith [hA.2, hB.1]))
    (inj (by linarith [hB.2, show kiteAbscissa η 1 = 1 - 2 * η by simp [kiteAbscissa]; ring]))
    (by linarith [hA.1]) (by linarith [hB.2]) fun u hu v hv hmem => by
      obtain ⟨⟨h₁, h₂⟩, -⟩ := place u v hu ⟨hv.1, hv.2.trans hp1.le⟩ hmem
      exact ⟨inj (hA.2.trans h₁), inj (h₂.trans hB.1)⟩
  choose T cp hval' eb hlen hr hl hc using hwin
  refine ⟨bl, br, X₂, τ, X₁', T, cp, eb, fun i => ⟨hval' i, hlen i⟩, fun W' hWx hW' => ?_⟩
  have mem : ∀ y ∈ l₁ ++ l₂, M.face y = M.face x ∧ y ≠ x := fun y hy =>
    ⟨(_root_.StringNet.mem_walk_base_iff M base.2 _ y).1
      (hwalk ▸ by rcases List.mem_append.1 hy with h | h <;> simp [h]), fun e => hx (e ▸ hy)⟩
  have flat : ∀ i (l : List D), (∀ y ∈ l, y ∈ l₁ ++ l₂) →
      (l.flatMap fun y => (W i y).map Prod.snd) = l.flatMap W' := fun i l hl =>
    List.flatMap_congr fun y hy => (hW' i y (mem y (hl y hy)).1 (mem y (hl y hy)).2).symm
  have f₁ := fun i => flat i l₁ fun y hy => List.mem_append_left _ hy
  have f₂ := fun i => flat i l₂ fun y hy => List.mem_append_right _ hy
  obtain ⟨er₁, er₂⟩ := List.append_eq_nil_iff.1 ((er i₀).symm)
  have et₂ : t₂ = [] := (et i₀).symm
  have elist : lu ++ ll = l₂.flatMap W' ++ l₁.flatMap W' := by
    rw [← f₁ i₀, ← f₂ i₀, el i₀, hl i₀]
  have err : rr = [] := (hr i₀).symm.trans er₁
  subst er₂ et₂ err
  rw [hwalk]
  let ν₀ : 𝟙_ C ⟶ lineObj (W' x ++ ([] ++ (l₂.flatMap W' ++ l₁.flatMap W'))) :=
    vGlue eX S₀ c₂ ≫ castLine (by rw [hWx, elist]; simp)
  refine ⟨linePairing.turn (W' x ++ ([] ++ l₂.flatMap W')) (l₁.flatMap W') (by simp) rfl ν₀ ≫
    castLine (show l₁.flatMap W' ++ (W' x ++ ([] ++ l₂.flatMap W')) =
      (l₁ ++ x :: l₂).flatMap W' by simp), fun i g hcast hg => ?_⟩
  refine ⟨_, (hface i).congr (by simp [List.flatMap_append, List.flatMap_cons]) ?_, rfl⟩
  refine HEq.trans ?_ (face_one_eq (s := W') (t := fun y => (W i y).map Prod.snd)
    (l₁ := l₁) (l₂ := l₂) (d := x) g (P := l₁.flatMap W') (Q := l₂.flatMap W') (R := []) ν₀
    (fun y hy => hcast y (mem y hy).1 (mem y hy).2) rfl rfl rfl)
  refine LetterPairing.turn_heq (by rw [f₂ i]; simp) (f₁ i) (by rw [f₁ i, f₂ i]; simp) _ _ _ _ ?_
  refine (ec i).trans ((vGlue_heq (b' := bl ++ (oppositeLine (T i) ++ br)) (r₁' := []) (eb i)
    (hr i) rfl (hl i) rfl rfl rfl rfl eX eX (hc i) HEq.rfl).trans ?_)
  refine HEq.trans (heq_of_eq (vGlue_bottom (Y := bl ++ (oppositeLine (T i) ++ br)) eX
    (inWord (o := lineLetter) (L' := bl ++ (oppositeLine (T i) ++ br)) bl br rfl rfl
      (windowMate (cp i))) S₀ c₂)) ?_
  refine comp_heq (by rw [hWx, elist]; simp) (by rw [← eb i, elist]; simp)
    (comp_castLine_heq _ _).symm ?_
  have key : ∀ {Z Z' Y Y' L L' M M' W₀ W₁ : List (C × Bool)} (hZ : Z = Z') (hY : Y = Y')
      (hL : L = L') (hM : M = M') (hW₀ : W₀ = W₁) (k₀ : L = [] ++ (Z ++ W₀))
      (k₁ : M = [] ++ (Y ++ W₀)) (k₂ : L' = [] ++ (Z' ++ W₁)) (k₃ : M' = [] ++ (Y' ++ W₁))
      {f : lineObj Z ⟶ lineObj Y} {f' : lineObj Z' ⟶ lineObj Y'}, HEq f f' →
      HEq (inWord (o := lineLetter) [] W₀ k₀ k₁ f) (inWord (o := lineLetter) [] W₁ k₂ k₃ f') := by
    intro Z Z' Y Y' L L' M M' W₀ W₁ hZ hY hL hM hW₀ k₀ k₁ k₂ k₃ f f' hf'
    subst hZ hY hL hM hW₀
    obtain rfl := eq_of_heq hf'
    rfl
  refine key hWx.symm (eb i).symm (by rw [hWx, elist]; simp) (by rw [← eb i, elist]; simp)
    (by rw [elist]; simp) _ _ _ _ (HEq.trans ?_ hg.symm)
  exact inWord_target_congr _

/-- **Windows at an edge between two polygons.** -/
theorem hasWindows_of_face_ne (hC : IsUnitCentral C) (G : ι → ColouredGraph C σ U)
    (i₀ : ι) (Hc : ∀ i, IsFaceClearAt Δ (G i).toGraphData η)
    {W : ι → D → List (ℝ × (C × Bool))} (hW : ∀ i x, IsSideList Δ (G i) η x (W i x))
    (d : D) (hf : M.face (M.flip d) ≠ M.face d) (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    (hab : a < b) (hh : η < h) (hηδ : η < δ) (hha : h + 3 * δ < a) (hhb : h + 3 * δ < 1 - b)
    (hKd : K ⊆ edgeKite Δ d '' (Ioo a b ×ℂ Ioo (-h) h)) :
    HasWindows Δ η (fun i => (G i).toGraphData) (fun i x => (W i x).map Prod.snd) d a b h δ := by
  have hη := (Hc i₀).mem
  have hbox : Ioo a b ×ℂ Ioo (-h) h ⊆ edgeRhombus := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
    exact ⟨by rw [abs_lt]; constructor <;> linarith [hη.1],
      by rw [abs_lt]; constructor <;> linarith [hη.1]⟩
  obtain ⟨w, hw, P, hP, H⟩ := exists_face_window hC G i₀ Hc hW d hf hK ha hab hh hηδ hha hhb hKd
  obtain ⟨w', hw', P', hP', H'⟩ := exists_face_window hC G i₀ Hc hW (M.flip d)
    (by rw [M.flip_flip]; exact hf.symm) hK ha (show 1 - b < 1 - a by linarith) hh hηδ
    (by linarith) (by linarith) (subset_kite_flip hbox hKd)
  refine ⟨w, hw, w', hw', P, P', hP, hP', fun A B hA hB hPA hPB => ?_⟩
  have e : ∀ x, kiteAbscissa η (1 - x) = 1 - kiteAbscissa η x := fun x => by
    simp only [kiteAbscissa]
    ring
  obtain ⟨bl, br, X₂, τ, X₁', T, cp, eb, Hv, Hf⟩ := H A B hA hB hPA
  obtain ⟨bl', br', Y₂, β, Y₁', T', cq, eb', Hv', Hf'⟩ := H' (1 - B) (1 - A)
    (by rw [e]; exact ⟨by linarith [hB.2], by linarith [hB.1]⟩)
    (by rw [e]; exact ⟨by linarith [hA.2], by linarith [hA.1]⟩) hPB
  refine ⟨bl, br, X₂, τ, X₁', bl', br', Y₂, β, Y₁', T, T', cp, cq, eb, eb',
    fun i => ⟨(Hv i).1, (Hv' i).1, (Hv i).2, (Hv' i).2⟩, fun W' h₁ h₂ h₃ => ?_⟩
  have off : ∀ {y}, M.face y = M.face d → y ≠ M.flip d := fun hy e => hf (e ▸ hy)
  have off' : ∀ {y}, M.face y = M.face (M.flip d) → y ≠ d := fun hy e => hf (e ▸ hy).symm
  obtain ⟨ν₁, hν₁⟩ := Hf W' h₁ fun i y hy hne => h₃ i y hne (off hy)
  obtain ⟨ν₂, hν₂⟩ := Hf' W' h₂ fun i y hy hne => h₃ i y (off' hy) hne
  have hrest : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → ∃ ν,
      ∀ i (g : ∀ x, lineObj (W' x) ⟶ lineObj ((W i x).map Prod.snd)),
        (∀ x, x ≠ d → x ≠ M.flip d →
          ∃ e : W' x = (W i x).map Prod.snd, g x = (castIso lineLetter e).hom) →
        ∃ φ, IsFaceValue (G i).toGraphData (faceDisc Δ η f)
            ((_root_.StringNet.walk M (base.1 f)).flatMap fun x => (W i x).map Prod.snd) φ ∧
          φ = ν ≫ blockLift g (_root_.StringNet.walk M (base.1 f)) := fun f n₁ n₂ => by
    obtain ⟨φ, hφ⟩ := IsSideList.exists_faceValue (Hc i₀) (hW i₀) f
    have hfl : ∀ y ∈ _root_.StringNet.walk M (base.1 f), y ≠ d ∧ y ≠ M.flip d := fun y hy => by
      have := (_root_.StringNet.mem_walk_base_iff M base.2 _ y).1 hy
      exact ⟨fun e => n₁ (e ▸ this.symm), fun e => n₂ (e ▸ this.symm)⟩
    have ew : (_root_.StringNet.walk M (base.1 f)).flatMap W' =
        (_root_.StringNet.walk M (base.1 f)).flatMap fun x => (W i₀ x).map Prod.snd :=
      List.flatMap_congr fun y hy => h₃ i₀ y (hfl y hy).1 (hfl y hy).2
    refine ⟨φ ≫ castLine ew.symm, fun i g hg => ⟨_, ?_, rfl⟩⟩
    have hdis : Disjoint (faceDisc Δ η f '' unitSquare) K := disjoint_left.2 fun p hp hpK => by
      obtain ⟨q, hq, rfl⟩ := hKd hpK
      rcases face_of_mem_faceDisc Δ hη d (hbox hq) hp with ⟨e, -⟩ | ⟨e, -⟩
      exacts [n₁ e, n₂ e]
    refine ((hφ.of_agreeOutside (G i) hK (ha i) hdis)).congr
      (List.flatMap_congr fun y hy =>
        (h₃ i₀ y (hfl y hy).1 (hfl y hy).2).symm.trans (h₃ i y (hfl y hy).1 (hfl y hy).2)) ?_
    obtain ⟨e₀, he₀⟩ := blockLift_eq_castIso g (l := _root_.StringNet.walk M (base.1 f))
      fun y hy => hg y (hfl y hy).1 (hfl y hy).2
    rw [he₀]
    exact ((comp_castLine_heq (φ ≫ castLine ew.symm) e₀).trans (comp_castLine_heq φ _)).symm
  choose ν₃ hν₃ using hrest
  classical
  refine ⟨fun f => if e₁ : f = M.face d then e₁ ▸ ν₁ else
    if e₂ : f = M.face (M.flip d) then e₂ ▸ ν₂ else ν₃ f e₁ e₂, fun i g g₁ g₂ g₃ f => ?_⟩
  rcases eq_or_ne f (M.face d) with rfl | e₁
  · simp only [dif_pos]
    exact hν₁ i g (fun y hy hne => g₁ y hne (off hy)) g₂
  rcases eq_or_ne f (M.face (M.flip d)) with rfl | e₂
  · simp only [dif_neg e₁, dif_pos]
    exact hν₂ i g (fun y hy hne => g₁ y (off' hy) hne) g₃
  · simp only [dif_neg e₁, dif_neg e₂]
    exact hν₃ f e₁ e₂ i g g₁

end BordismPresentation.StringNets
