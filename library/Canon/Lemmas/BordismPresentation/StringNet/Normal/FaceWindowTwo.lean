import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualMargin
import Canon.Lemmas.BordismPresentation.StringNet.Normal.FaceWindowOne

/-!
# Windows at an edge with one polygon at both sides

When one polygon lies at both sides of an edge, a frame at the two darts cuts into three rows: a
strip over each dart and a middle row that misses the kite.  The value of every graph in the frame
is one value followed by the morphisms of the two windows, so the readings of all polygons are.

## Main result

* `BordismPresentation.StringNets.hasWindows_of_face_eq`: the windows.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Autonomous
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {η : ℝ}
  {ι : Type w}

/-- **The reading of a frame at two sides with two strips**: one value followed by the morphisms
on the two blocks. -/
theorem exists_frame_two_reading {κ : Type*} {s : κ → List (C × Bool)} {l₁ l₂ l₃ : List κ}
    {x y : κ} {rr rm r₃ l₃' lm ll Xb Xc Xm Xm' : List (C × Bool)}
    (eR : l₂.flatMap s = rr ++ (rm ++ r₃))
    (eQP : l₃.flatMap s ++ l₁.flatMap s = (l₃' ++ lm) ++ ll)
    (eX : Xc = oppositeLine Xb) (em : Xm' = oppositeLine Xm)
    (sx : 𝟙_ C ⟶ lineObj (s x ++ (rr ++ (Xb ++ ll))))
    (cm : 𝟙_ C ⟶ lineObj (Xc ++ (rm ++ (Xm ++ lm))))
    (sy : 𝟙_ C ⟶ lineObj (s y ++ (l₃' ++ (Xm' ++ r₃)))) :
    ∃ ν : 𝟙_ C ⟶ lineObj ((l₁ ++ x :: (l₂ ++ y :: l₃)).flatMap s),
      ∀ (t : κ → List (C × Bool)) (g : ∀ z, lineObj (s z) ⟶ lineObj (t z)),
        (∀ z ∈ l₁ ++ (l₂ ++ l₃), ∃ h : s z = t z, g z = (castIso lineLetter h).hom) →
        ∀ c : 𝟙_ C ⟶ lineObj (t x ++ (l₂.flatMap t ++ (t y ++ (l₃.flatMap t ++ l₁.flatMap t)))),
          HEq c (vGlue eX (sx ≫ inWord (o := lineLetter) (L' := t x ++ (rr ++ (Xb ++ ll))) []
              (rr ++ (Xb ++ ll)) rfl rfl (g x))
            (vGlue (t := t y) em cm (linePairing.turn (t y ++ l₃') (Xm' ++ r₃)
              (List.append_assoc (t y) l₃' _).symm
              (show Xm' ++ (r₃ ++ (t y ++ l₃')) = (Xm' ++ r₃) ++ (t y ++ l₃') by simp)
              (sy ≫ inWord (o := lineLetter) (L' := t y ++ (l₃' ++ (Xm' ++ r₃))) []
                (l₃' ++ (Xm' ++ r₃)) rfl rfl (g y))))) →
          HEq (linePairing.turn (t x ++ (l₂.flatMap t ++ (t y ++ l₃.flatMap t))) (l₁.flatMap t)
              (by simp) rfl c) (ν ≫ blockLift g (l₁ ++ x :: (l₂ ++ y :: l₃))) := by
  let ν₁ : 𝟙_ C ⟶ lineObj (s x ++ (l₂.flatMap s ++ (s y ++ (l₃.flatMap s ++ l₁.flatMap s)))) :=
    vGlue eX sx (vGlue (t := s y) em cm (linePairing.turn (s y ++ l₃') (Xm' ++ r₃)
      (List.append_assoc (s y) l₃' _).symm
      (show Xm' ++ (r₃ ++ (s y ++ l₃')) = (Xm' ++ r₃) ++ (s y ++ l₃') by simp) sy)) ≫
      castLine (by rw [eR, eQP])
  refine ⟨linePairing.turn (s x ++ (l₂.flatMap s ++ (s y ++ l₃.flatMap s))) (l₁.flatMap s)
    (by simp) rfl ν₁ ≫ castLine (show l₁.flatMap s ++ (s x ++ (l₂.flatMap s ++
      (s y ++ l₃.flatMap s))) = (l₁ ++ x :: (l₂ ++ y :: l₃)).flatMap s by simp),
    fun t g hg c hc => ?_⟩
  have ht : ∀ {l : List κ}, (∀ z ∈ l, z ∈ l₁ ++ (l₂ ++ l₃)) → l.flatMap s = l.flatMap t :=
    fun hl => List.flatMap_congr fun z hz => (hg z (hl z hz)).1
  have e₁ := ht (l := l₁) fun z hz => List.mem_append_left _ hz
  have e₂ := ht (l := l₂) fun z hz => List.mem_append_right _ (List.mem_append_left _ hz)
  have e₃ := ht (l := l₃) fun z hz => List.mem_append_right _ (List.mem_append_right _ hz)
  refine HEq.trans ?_ (face_two_eq g ν₁ hg rfl rfl rfl rfl)
  refine LetterPairing.turn_heq (by rw [e₂, e₃]) e₁.symm (by rw [e₁, e₂, e₃]) _ _ _ _ ?_
  rw [vGlue_two eX em sx (g x) cm sy (g y)] at hc
  refine hc.trans (comp_heq ?_ ?_ (comp_heq ?_ ?_ (comp_castLine_heq _ _).symm ?_) ?_)
  iterate 4 rw [eR, eQP]
  · refine inWord_heq _ _ ?_ ?_ rfl ?_ _ _ _ _ _ <;> rw [eR, eQP]
  · refine inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _ <;> simp only [eR, eQP]

omit [PivotalCategoryB C] in
/-- A strip with the word and the morphism of the line of its dart. -/
theorem strip_step_heq {bl br Ω T rr t ll b r l B B' : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))}
    {S₀ : 𝟙_ C ⟶ lineObj ((bl ++ (Ω ++ br)) ++ (rr ++ (t ++ ll)))}
    {m : lineObj Ω ⟶ lineObj T}
    (hc : HEq c (S₀ ≫ inWord (o := lineLetter) (L' := (bl ++ (T ++ br)) ++ (rr ++ (t ++ ll))) []
      (rr ++ (t ++ ll)) rfl rfl
      (inWord (o := lineLetter) (L' := bl ++ (T ++ br)) bl br rfl rfl m)))
    (hB : B = bl ++ (Ω ++ br)) (hB' : B' = bl ++ (T ++ br)) (g : lineObj B ⟶ lineObj B')
    (hg : HEq g (inWord (o := lineLetter) (L := bl ++ (Ω ++ br)) (L' := B') bl br rfl hB' m)) :
    HEq c ((S₀ ≫ castLine (show (bl ++ (Ω ++ br)) ++ (rr ++ (t ++ ll)) =
        B ++ (rr ++ (t ++ ll)) by rw [hB])) ≫
      inWord (o := lineLetter) (L' := B' ++ (rr ++ (t ++ ll))) [] (rr ++ (t ++ ll)) rfl rfl g) := by
  subst hB hB'
  obtain rfl := eq_of_heq hg
  simpa [castLine] using hc

omit [T2Space S] [PivotalCategoryB C] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- In a frame at the two darts of an edge the rectangle around its middle is near the bottom or
near the top, over the two intervals. -/
theorem frame_place (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {x : D} {k : ℂ → S}
    (hinj : InjOn k unitSquare) (hmem : MapsTo k unitSquare
      (faceDisc Δ η (M.face x) '' unitSquare))
    (hkx : ∀ u w, η ≤ w → w + η < kiteAbscissa η u → w + η < 1 - kiteAbscissa η u →
      k ⟨u, (w - η) / (1 - 2 * η)⟩ = kiteFrame Δ η x ⟨u, w⟩)
    (hky : ∀ u w, η ≤ w → w + η < kiteAbscissa η u → w + η < 1 - kiteAbscissa η u →
      k (⟨1, 1⟩ - ⟨u, (w - η) / (1 - 2 * η)⟩) = kiteFrame Δ η (M.flip x) ⟨u, w⟩)
    {a b h : ℝ} (hha : h + η < a) (hhb : h + η < 1 - b) {K : Set S}
    (hKd : K ⊆ edgeKite Δ x '' (Ioo a b ×ℂ Ioo (-h) h)) {z : ℂ} (hz : z ∈ unitSquare)
    (hzK : k z ∈ K) :
    (z.im < (h - η) / (1 - 2 * η) ∧ kiteAbscissa η z.re ∈ Ioo a b) ∨
      (1 - (h - η) / (1 - 2 * η) < z.im ∧ kiteAbscissa η (1 - z.re) ∈ Ioo (1 - b) (1 - a)) := by
  obtain ⟨q, ⟨⟨qa, qb⟩, qh, qh'⟩, hq⟩ := hKd hzK
  obtain ⟨h0, h4⟩ := id hη
  have habs : ∀ r : ℝ, kiteAbscissa η ((r - 2 * η) / (1 - 4 * η)) = r := fun r => by
    rw [kiteAbscissa, mul_div_cancel₀ _ (by linarith)]
    ring
  have hqr : q ∈ edgeRhombus := by
    obtain ⟨e1, e2⟩ := abs_lt.2 (⟨qh, qh'⟩ : -h < q.im ∧ q.im < h) |> fun e =>
      (show |q.im| < q.re ∧ |q.im| < 1 - q.re from ⟨by linarith, by linarith⟩)
    constructor <;> linarith
  rcases face_of_mem_faceDisc Δ hη x hqr (hq ▸ hmem hz) with ⟨-, hv⟩ | ⟨-, hv⟩
  · have e := eq_of_frame hη hinj hkx hz hv (by linarith) (by linarith) hq.symm
    left
    constructor
    · rw [e]
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
    · rw [e, habs]
      exact ⟨qa, qb⟩
  · have hz' : ⟨1, 1⟩ - z ∈ unitSquare := by
      obtain ⟨⟨a, b⟩, c, d⟩ := hz
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
    have e := eq_of_frame (k := fun z => k (⟨1, 1⟩ - z)) (x := M.flip x) hη
      (fun u hu v hv e => by
        have := hinj (show ⟨1, 1⟩ - u ∈ unitSquare by
          obtain ⟨⟨a, b⟩, c, d⟩ := hu
          exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩)
          (show ⟨1, 1⟩ - v ∈ unitSquare by
          obtain ⟨⟨a, b⟩, c, d⟩ := hv
          exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩) e
        exact sub_right_injective this)
      hky hz' (q := 1 - q) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by rw [sub_sub_cancel, ← edgeKite_flip_sub Δ x hqr]; exact hq.symm)
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at e1 e2
    right
    constructor
    · have : (-q.im - η) / (1 - 2 * η) < (h - η) / (1 - 2 * η) :=
        div_lt_div_of_pos_right (by linarith) (by linarith)
      linarith
    · rw [e1, habs]
      exact ⟨by linarith, by linarith⟩

variable [Finite ι] {U : Set S} (G : ι → ColouredGraph C σ U)

/-- **Three rows of a square**: two strips and a common middle row that misses the set where the
graphs differ. -/
theorem exists_frame_rows (hC : IsUnitCentral C) (i₀ : ι) {k : ℂ → S}
    (hd : IsEmbeddedDisc σ (range Δ.point)ᶜ (k ∘ rectMap 0 1 0 1)) {K : Set S} (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K) {h δ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hh : η < h) (hδ : 0 < δ) (hhalf : h + δ < 1 / 2)
    (hoff : ∀ z ∈ unitSquare, k z ∈ K →
      z.im < (h - η) / (1 - 2 * η) ∨ 1 - (h - η) / (1 - 2 * η) < z.im)
    {b r t l : ι → List (C × Bool)} {c : ∀ i, 𝟙_ C ⟶ lineObj (b i ++ (r i ++ (t i ++ l i)))}
    (H : ∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap 0 1 0 1) (b i) (r i) (t i) (l i)
      (c i)) :
    ∃ w ∈ Ioo h (h + δ), ∃ w' ∈ Ioo h (h + δ),
      ∃ (Xb Xc rm Xm lm Xm' : List (C × Bool))
        (cm : 𝟙_ C ⟶ lineObj (Xc ++ (rm ++ (Xm ++ lm))))
        (eX : Xc = oppositeLine Xb) (em : Xm' = oppositeLine Xm)
        (r₁ l₁ r₃ l₃ : ι → List (C × Bool))
        (cb : ∀ i, 𝟙_ C ⟶ lineObj (b i ++ (r₁ i ++ (Xb ++ l₁ i))))
        (ct : ∀ i, 𝟙_ C ⟶ lineObj (t i ++ (l₃ i ++ (Xm' ++ r₃ i)))),
        (IsEmbeddedDisc σ (range Δ.point)ᶜ (k ∘ rectMap 0 1 0 ((w - η) / (1 - 2 * η))) ∧
          IsEmbeddedDisc σ (range Δ.point)ᶜ
            ((fun z => k (⟨1, 1⟩ - z)) ∘ rectMap 0 1 0 ((w' - η) / (1 - 2 * η)))) ∧
        (∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap 0 1 0 ((w - η) / (1 - 2 * η)))
          (b i) (r₁ i) Xb (l₁ i) (cb i)) ∧
        (∀ i, IsSquareValue (G i).toGraphData
          ((fun z => k (⟨1, 1⟩ - z)) ∘ rectMap 0 1 0 ((w' - η) / (1 - 2 * η)))
          (t i) (l₃ i) Xm' (r₃ i) (ct i)) ∧
        ∀ i, r i = r₁ i ++ (rm ++ r₃ i) ∧ l i = (l₃ i ++ lm) ++ l₁ i ∧
          HEq (c i) (vGlue eX (cb i) (vGlue (t := t i) em cm
            (linePairing.turn (t i ++ l₃ i) (Xm' ++ r₃ i) (List.append_assoc (t i) (l₃ i) _).symm
              (show Xm' ++ (r₃ i ++ (t i ++ l₃ i)) = (Xm' ++ r₃ i) ++ (t i ++ l₃ i) by simp)
              (ct i)))) := by
  obtain ⟨h0, h4⟩ := id hη
  have hd2 : 0 < 1 - 2 * η := by linarith
  choose Bad hBad hrow using fun i => (H i).exists_two_rows hC (G i) hd
  have pick : ∀ (Z : Set ℝ) (f : ℝ → ℝ), Z.Finite → Function.Injective f →
      ∃ w ∈ Ioo h (h + δ), f w ∉ Z := fun Z f hZf hf => by
    obtain ⟨w, hw, hw'⟩ := ((Ioo_infinite (show h < h + δ by linarith)).sdiff
      (hZf.preimage hf.injOn)).nonempty
    exact ⟨w, hw, hw'⟩
  have hinj : Function.Injective fun w : ℝ => (w - η) / (1 - 2 * η) := fun u v e =>
    sub_left_injective ((div_left_inj' hd2.ne').1 e)
  obtain ⟨w, hw, hpB⟩ := pick (⋃ i, Bad i) _ (finite_iUnion hBad) hinj
  set p := (w - η) / (1 - 2 * η) with hp
  have hph : (h - η) / (1 - 2 * η) < p := div_lt_div_of_pos_right (by linarith [hw.1]) hd2
  have hp0 : 0 < p := div_pos (by linarith [hw.1]) hd2
  have hp2 : p < 1 / 2 := by
    rw [hp, div_lt_iff₀ hd2]
    linarith [hw.2]
  choose b₁ r₁ X lo X' r₂ t₂ l₂' cbot cup eX Hbot Hup eb er et el ec using fun i =>
    hrow i p (fun h => hpB (mem_iUnion.2 ⟨i, h⟩)) hp0 (by linarith)
  obtain rfl : b = b₁ := funext eb
  obtain rfl : t = t₂ := funext et
  obtain ⟨-, hdu⟩ := isEmbeddedDisc_rows hd hp0 (by linarith)
  obtain ⟨Bad', hBad', hmid⟩ := exists_common_lower hC G i₀ hdu hK ha Hup
  obtain ⟨w', hw', hpB'⟩ := pick Bad' (fun w => 1 - (w - η) / (1 - 2 * η)) hBad'
    fun u v e => hinj (sub_right_injective e)
  set p' := (w' - η) / (1 - 2 * η) with hp'
  have hph' : (h - η) / (1 - 2 * η) < p' := div_lt_div_of_pos_right (by linarith [hw'.1]) hd2
  have hp0' : 0 < p' := div_pos (by linarith [hw'.1]) hd2
  have hp2' : p' < 1 / 2 := by
    rw [hp', div_lt_iff₀ hd2]
    linarith [hw'.2]
  have hdis : Disjoint ((k ∘ rectMap 0 1 p (1 - p')) '' unitSquare) K :=
    disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩ hzK
      obtain ⟨⟨m1, m2⟩, m3, m4⟩ := rectMap_mem zero_le_one (show p ≤ 1 - p' by linarith) hz
      rcases hoff _ ⟨⟨m1, m2⟩, by linarith, by linarith⟩ hzK with e | e <;> linarith
  obtain ⟨Xc, rm, Xm, lm, Xm', cm, em, -, htop⟩ :=
    hmid (1 - p') hpB' (by linarith) (by linarith) hdis
  choose r₃ lh ctop Htop eXc er₂ el₂ ec₂ using htop
  obtain rfl : X' = fun _ => Xc := funext eXc
  obtain ⟨Xb, rfl⟩ : ∃ Xb, X = fun _ => Xb :=
    ⟨X i₀, funext fun i => oppositeLine_injective ((eX i).symm.trans (eX i₀))⟩
  have etop : (k ∘ rectMap 0 1 (1 - p') 1) ∘ (fun z : ℂ => (⟨1, 1⟩ : ℂ) - z) =
      (fun z => k (⟨1, 1⟩ - z)) ∘ rectMap 0 1 0 p' := funext fun z => by
    simp only [Function.comp_apply, rectMap_apply]
    congr 1
    apply Complex.ext <;> simp [sub_eq_add_neg] <;> ring
  refine ⟨w, hw, w', hw', Xb, Xc, rm, Xm, lm, Xm', cm, eX i₀, em, r₁, lo, r₃, lh, cbot,
    fun i => _, ⟨(isEmbeddedDisc_rows hd hp0 (by linarith)).1, ?_⟩, Hbot,
    fun i => etop ▸ (Htop i).halfTurn, fun i => ⟨by rw [er i, er₂ i], by rw [el i, el₂ i], ?_⟩⟩
  · rw [← etop, show (fun z : ℂ => (⟨1, 1⟩ : ℂ) - z) = quarterTurn ∘ quarterTurn from
      (funext quarterTurn_quarterTurn).symm, ← Function.comp_assoc]
    exact isEmbeddedDisc_quarterTurn (isEmbeddedDisc_quarterTurn
      (isEmbeddedDisc_rows hdu (by linarith) (by linarith)).2)
  · exact (ec i).trans (vGlue_heq rfl rfl rfl rfl rfl (er₂ i) rfl (el₂ i) _ _ HEq.rfl
      ((ec₂ i).trans (vGlue_heq rfl rfl rfl rfl rfl rfl rfl rfl _ _ HEq.rfl
        (heq_of_eq (turn_turn _ _ _ _ _).symm))))

omit [Finite ι] in
/-- A polygon off the edge keeps its reading. -/
theorem exists_other_reading (i₀ : ι) (Hc : ∀ i, IsFaceClearAt Δ (G i).toGraphData η)
    {W : ι → D → List (ℝ × (C × Bool))} (hW : ∀ i z, IsSideList Δ (G i) η z (W i z))
    {K : Set S} (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K) {f : F}
    (hdisj : Disjoint (faceDisc Δ η f '' unitSquare) K) {W' : D → List (C × Bool)}
    (hW' : ∀ z ∈ _root_.StringNet.walk M (base.1 f), W' z = (W i₀ z).map Prod.snd) :
    ∃ ν : 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base.1 f)).flatMap W'),
      ∀ i (g : ∀ z, lineObj (W' z) ⟶ lineObj ((W i z).map Prod.snd)),
        (∀ z ∈ _root_.StringNet.walk M (base.1 f),
          ∃ e : W' z = (W i z).map Prod.snd, g z = (castIso lineLetter e).hom) →
        ∃ φ, IsFaceValue (G i).toGraphData (faceDisc Δ η f)
            ((_root_.StringNet.walk M (base.1 f)).flatMap fun z => (W i z).map Prod.snd) φ ∧
          φ = ν ≫ blockLift g (_root_.StringNet.walk M (base.1 f)) := by
  obtain ⟨φ, hφ⟩ := IsSideList.exists_faceValue (Hc i₀) (hW i₀) f
  have e : ((_root_.StringNet.walk M (base.1 f)).flatMap fun z => (W i₀ z).map Prod.snd) =
      (_root_.StringNet.walk M (base.1 f)).flatMap W' :=
    List.flatMap_congr fun z hz => (hW' z hz).symm
  refine ⟨φ ≫ castLine e, fun i g g₁ => ⟨_, ?_, rfl⟩⟩
  obtain ⟨el, ebl⟩ := blockLift_eq_castIso (o := lineLetter) g g₁
  rw [ebl]
  exact (hφ.of_agreeOutside (G i) hK (ha i) hdisj).congr (e.trans el)
    ((comp_castLine_heq (φ ≫ castLine e) el).trans (comp_castLine_heq φ e)).symm

/-- The windows when the dart comes before the reversed dart in their polygon. -/
theorem hasWindows_of_face_eq_of_lt (hC : IsUnitCentral C) (i₀ : ι)
    (Hc : ∀ i, IsFaceClearAt Δ (G i).toGraphData η)
    {W : ι → D → List (ℝ × (C × Bool))} (hW : ∀ i x, IsSideList Δ (G i) η x (W i x))
    (x : D) (hf : M.face x = M.face (M.flip x))
    (hlt : (sideIndex base x : ℕ) < sideIndex base (M.flip x)) {K : Set S} (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    {a b h δ : ℝ} (hab : a < b) (hh : η < h) (hηδ : η < δ) (hha : h + 3 * δ < a)
    (hhb : h + 3 * δ < 1 - b) (hKd : K ⊆ edgeKite Δ x '' (Ioo a b ×ℂ Ioo (-h) h)) :
    HasWindows Δ η (fun i => (G i).toGraphData) (fun i z => (W i z).map Prod.snd) x a b h δ := by
  classical
  have hη := (Hc i₀).mem
  obtain ⟨h0, h4⟩ := id hη
  set y := M.flip x with hy
  set Wc : ι → D → List (C × Bool) := fun i z => (W i z).map Prod.snd with hWcdef
  obtain ⟨l₁, l₂, l₃, κ, hwalk, hxl, hyl, hκ, hκx, hκy, Hfr⟩ :=
    exists_frame_two Δ hC hη hf.symm hlt
  set k : ℂ → S := faceDisc Δ η (M.face x) ∘ κ with hk
  choose c hZ hF using fun i => Hfr (G i) (Hc i) (W i) (hW i)
  have hdk : IsEmbeddedDisc σ (range Δ.point)ᶜ (k ∘ rectMap 0 1 0 1) := by
    rw [rectMap_unit, Function.comp_id]
    exact hκ.isEmbeddedDisc (isEmbeddedDisc_faceDisc Δ hη _)
  have hkx : ∀ u w, η ≤ w → w + η < kiteAbscissa η u → w + η < 1 - kiteAbscissa η u →
      k ⟨u, (w - η) / (1 - 2 * η)⟩ = kiteFrame Δ η x ⟨u, w⟩ := fun u w h1 h2 h3 =>
    faceDisc_frame Δ hη x hκx h1 h2 h3
  have hone : (⟨1, 1⟩ : ℂ) = 1 + Complex.I := Complex.ext (by simp) (by simp)
  have hky : ∀ u w, η ≤ w → w + η < kiteAbscissa η u → w + η < 1 - kiteAbscissa η u →
      (fun z => k (⟨1, 1⟩ - z)) ⟨u, (w - η) / (1 - 2 * η)⟩ = kiteFrame Δ η y ⟨u, w⟩ :=
    fun u w h1 h2 h3 => by
    show faceDisc Δ η (M.face x) (κ (⟨1, 1⟩ - _)) = _
    rw [hf, hone]
    exact faceDisc_frame Δ hη y (κ := fun z => κ (1 + Complex.I - z)) hκy h1 h2 h3
  have hmem : MapsTo k unitSquare (faceDisc Δ η (M.face x) '' unitSquare) := fun z hz => by
    rw [hk, Function.comp_apply]
    exact mem_image_of_mem _ (hκ.image_square ▸ mem_image_of_mem κ hz)
  have hinj : InjOn k unitSquare := by
    have hdk' := hdk
    rw [rectMap_unit, Function.comp_id] at hdk'
    exact hdk'.injOn
  have hloc : ∀ z ∈ unitSquare, k z ∈ K →
      (z.im < (h - η) / (1 - 2 * η) ∧ kiteAbscissa η z.re ∈ Ioo a b) ∨
      (1 - (h - η) / (1 - 2 * η) < z.im ∧ kiteAbscissa η (1 - z.re) ∈ Ioo (1 - b) (1 - a)) :=
    fun z hz => frame_place hη hinj hmem hkx hky (by linarith) (by linarith) hKd hz
  have hd2 : 0 < 1 - 2 * η := by linarith
  have hhalf : h + δ < 1 / 2 := by linarith
  have hZ' : ∀ i, IsSquareValue (G i).toGraphData (k ∘ rectMap 0 1 0 1) (Wc i x)
      (l₂.flatMap (Wc i)) (Wc i y) (l₃.flatMap (Wc i) ++ l₁.flatMap (Wc i)) (c i) := fun i => by
    rw [rectMap_unit, Function.comp_id]
    exact hZ i
  clear_value k
  obtain ⟨w, hw, w', hw', Xb, Xc, rm, Xm, lm, Xm', cm, eX, em, r₁, lo, r₃, lh, cb, ct,
      ⟨hdb, hdt⟩, Hbot, Htop, hrows⟩ :=
    exists_frame_rows G hC i₀ hdk hK ha hη hh (by linarith) hhalf
      (fun z hz hzK => (hloc z hz hzK).imp And.left And.left) hZ'
  have hPx := exists_sideStrip hC G i₀ hη (by linarith [hw.1] : η < w) rfl hkx hdb hK ha Hbot
  have hPy := exists_sideStrip hC G i₀ hη (by linarith [hw'.1] : η < w') rfl hky hdt hK ha Htop
  have hph : (h - η) / (1 - 2 * η) < (w - η) / (1 - 2 * η) :=
    div_lt_div_of_pos_right (by linarith [hw.1]) hd2
  have hp2 : (w - η) / (1 - 2 * η) < 1 / 2 := by
    rw [div_lt_iff₀ hd2]
    linarith [hw.2]
  have hp2' : (w' - η) / (1 - 2 * η) < 1 / 2 := by
    rw [div_lt_iff₀ hd2]
    linarith [hw'.2]
  have hph2 : (h - η) / (1 - 2 * η) < 1 / 2 := hph.trans hp2
  refine ⟨w, hw, w', hw', _, _, hPx, hPy, fun A B hA hB hPA hPB => ?_⟩
  have eflip : ∀ u, kiteAbscissa η (1 - u) = 1 - kiteAbscissa η u := fun u => by
    simp only [kiteAbscissa]
    ring
  have hlt' : ∀ {u v : ℝ}, kiteAbscissa η u < kiteAbscissa η v → u < v := fun h => by
    simp only [kiteAbscissa] at h
    by_contra hn
    nlinarith [not_lt.1 hn]
  have k0 : kiteAbscissa η 0 = 2 * η := by simp [kiteAbscissa]
  have k1 : kiteAbscissa η 1 = 1 - 2 * η := by simp only [kiteAbscissa]; ring
  have A0 : 0 < A := hlt' (by rw [k0]; linarith [hA.1])
  have B1 : B < 1 := hlt' (by rw [k1]; linarith [hB.2])
  have AB : A < B := hlt' (by linarith [hA.2, hB.1])
  obtain ⟨bl, br, X₂, τ, X₁', rr, ll, S₀, hSx⟩ := hPA A0 AB B1
    (by linarith [hA.1, hw.2]) (by linarith [hB.2, hw.2]) fun u hu v hv huK => by
      rcases hloc _ ⟨hu, hv.1, by linarith [hv.2]⟩ huK with ⟨-, e⟩ | ⟨e, -⟩
      · exact ⟨hlt' (by linarith [e.1, hA.2]), hlt' (by linarith [e.2, hB.1])⟩
      · exfalso
        linarith [hv.2]
  obtain ⟨bl', br', Y₂, β, Y₁', rr', ll', S₀', hSy⟩ := hPB (by linarith) (by linarith)
    (by linarith) (by rw [eflip]; linarith [hB.2, hw'.2])
    (by rw [eflip]; linarith [hA.1, hw'.2]) fun u hu v hv (huK : k (⟨1, 1⟩ - ⟨u, v⟩) ∈ K) => by
      rcases hloc (⟨1, 1⟩ - ⟨u, v⟩) ⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
        by simp; linarith [hv.2], by simp; linarith [hv.1]⟩ huK with ⟨e, -⟩ | ⟨-, e⟩
      · exfalso
        simp at e
        linarith [hv.2]
      · simp only [Complex.sub_re, sub_sub_cancel] at e
        exact ⟨hlt' (by rw [eflip]; linarith [e.1, hB.1]),
          hlt' (by rw [eflip]; linarith [e.2, hA.2])⟩
  choose T cp Sx ebx nx erx elx ecx using hSx
  choose T' cq Sy eby ny ery ely ecy using hSy
  refine ⟨bl, br, X₂, τ, X₁', bl', br', Y₂, β, Y₁', T, T', cp, cq, ebx, eby,
    fun i => ⟨Sx i, Sy i, nx i, ny i⟩, fun W' hW'x hW'y hW'z => ?_⟩
  simp only [List.mem_append, not_or] at hxl hyl
  suffices key : ∀ f, ∃ νf : 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base.1 f)).flatMap W'),
      ∀ i (g : ∀ z, lineObj (W' z) ⟶ lineObj (Wc i z)),
        (∀ z, z ≠ x → z ≠ y → ∃ e : W' z = Wc i z, g z = (castIso lineLetter e).hom) →
        HEq (g x) (inWord (o := lineLetter) (L := bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br))
          (L' := Wc i x) bl br rfl (ebx i) (windowMate (cp i))) →
        HEq (g y) (inWord (o := lineLetter) (L := bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br'))
          (L' := Wc i y) bl' br' rfl (eby i) (windowMate (cq i))) →
        ∃ φ, IsFaceValue (G i).toGraphData (faceDisc Δ η f)
            ((_root_.StringNet.walk M (base.1 f)).flatMap (Wc i)) φ ∧
          φ = νf ≫ blockLift g (_root_.StringNet.walk M (base.1 f)) by
    choose ν hν using key
    exact ⟨ν, fun i g g₁ g₂ g₃ f => hν f i g g₁ g₂ g₃⟩
  intro f
  by_cases hfx : f = M.face x
  · subst hfx
    have hsame : ∀ {l : List D}, x ∉ l → y ∉ l → l.flatMap W' = l.flatMap (Wc i₀) :=
      fun {l} hxl hyl => List.flatMap_congr fun z hz =>
        hW'z i₀ z (fun e => hxl (e ▸ hz)) fun e => hyl ((show z = y from e) ▸ hz)
    have eR : l₂.flatMap W' = rr ++ (rm ++ ll') := by
      rw [hsame hxl.2.1 hyl.2.1, (hrows i₀).1, erx i₀, ely i₀]
    have eQP : l₃.flatMap W' ++ l₁.flatMap W' = (rr' ++ lm) ++ ll := by
      rw [hsame hxl.2.2 hyl.2.2, hsame hxl.1 hyl.1, (hrows i₀).2.1, elx i₀, ery i₀]
    obtain ⟨ν, hν⟩ := exists_frame_two_reading (x := x) (y := y) eR eQP eX em
      (S₀ ≫ castLine (by rw [hW'x])) cm (S₀' ≫ castLine (by rw [hW'y]))
    refine ⟨ν ≫ castLine (by rw [hwalk]), fun i g g₁ g₂ g₃ => ⟨_, ?_, rfl⟩⟩
    have hne : ∀ z ∈ l₁ ++ (l₂ ++ l₃), z ≠ x ∧ z ≠ y := fun z hz =>
      ⟨fun e => by rw [e, List.mem_append, List.mem_append] at hz; tauto,
        fun e => by rw [e, List.mem_append, List.mem_append] at hz; tauto⟩
    refine (hF i).congr (by rw [hwalk]; simp [Wc]) (HEq.trans
      (hν (Wc i) g (fun z hz => g₁ z (hne z hz).1 (hne z hz).2) (c i) ?_)
      (comp_heq (by rw [hwalk]) (by rw [hwalk]) (comp_castLine_heq _ _).symm (by rw [hwalk])))
    refine (hrows i).2.2.trans (vGlue_heq rfl (erx i) rfl (elx i) rfl
      (by rw [ely i]) rfl (by rw [ery i]) _ _
      (strip_step_heq (ecx i) hW'x (ebx i) (g x) g₂)
      (vGlue_heq rfl rfl rfl rfl rfl (ely i) rfl (ery i) _ _ HEq.rfl
        (LetterPairing.turn_heq (by rw [ery i]) (by rw [ely i]) (by rw [ery i, ely i]) _ _ _ _
          (strip_step_heq (ecy i) hW'y (eby i) (g y) g₃))))
  · -- another polygon
    have hne : ∀ z ∈ _root_.StringNet.walk M (base.1 f), z ≠ x ∧ z ≠ y := fun z hz => by
      have e := (_root_.StringNet.mem_walk_base_iff M base.2 f z).1 hz
      exact ⟨fun h => hfx (e.symm.trans (congrArg M.face h)),
        fun h => hfx (e.symm.trans ((congrArg M.face h).trans hf.symm))⟩
    have hdisj : Disjoint (faceDisc Δ η f '' unitSquare) K := disjoint_left.2 fun s hs hsK => by
      obtain ⟨q, ⟨⟨qa, qb⟩, qh, qh'⟩, rfl⟩ := hKd hsK
      have hq : |q.im| < h := abs_lt.2 ⟨qh, qh'⟩
      rcases face_of_mem_faceDisc Δ hη x (show q ∈ edgeRhombus by constructor <;> linarith) hs with
        ⟨e, -⟩ | ⟨e, -⟩
      · exact hfx e
      · exact hfx (e.trans hf.symm)
    obtain ⟨ν, hν⟩ := exists_other_reading G i₀ Hc hW hK ha hdisj (W' := W')
      fun z hz => hW'z i₀ z (hne z hz).1 (hne z hz).2
    exact ⟨ν, fun i g g₁ _ _ => hν i g fun z hz => g₁ z (hne z hz).1 (hne z hz).2⟩

/-- **Windows at an edge with one polygon at both sides.** -/
theorem hasWindows_of_face_eq (hC : IsUnitCentral C) (i₀ : ι)
    (Hc : ∀ i, IsFaceClearAt Δ (G i).toGraphData η)
    {W : ι → D → List (ℝ × (C × Bool))} (hW : ∀ i x, IsSideList Δ (G i) η x (W i x))
    (d : D) (hf : M.face d = M.face (M.flip d)) {K : Set S} (hK : IsClosed K)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData K)
    {a b h δ : ℝ} (hab : a < b) (hh : η < h) (hηδ : η < δ) (hha : h + 3 * δ < a)
    (hhb : h + 3 * δ < 1 - b) (hKd : K ⊆ edgeKite Δ d '' (Ioo a b ×ℂ Ioo (-h) h)) :
    HasWindows Δ η (fun i => (G i).toGraphData) (fun i x => (W i x).map Prod.snd) d a b h δ := by
  rcases lt_trichotomy (sideIndex base d : ℕ) (sideIndex base (M.flip d)) with hlt | he | hlt
  · exact hasWindows_of_face_eq_of_lt G hC i₀ Hc hW d hf hlt hK ha hab hh hηδ hha hhb hKd
  · refine absurd ?_ (M.flip_ne d)
    have h1 := getElem?_sideIdx (base := base) d
    have h2 := getElem?_sideIdx (base := base) (M.flip d)
    rw [← he] at h2
    generalize (sideIndex base d : ℕ) = n at h1 h2
    rw [← hf, h1] at h2
    exact (Option.some.inj h2).symm
  · have := (Hc i₀).mem.1
    have hbox : Ioo a b ×ℂ Ioo (-h) h ⊆ edgeRhombus := fun q hq => by
      obtain ⟨⟨qa, qb⟩, qh, qh'⟩ := hq
      have := abs_lt.2 (⟨qh, qh'⟩ : -h < q.im ∧ q.im < h)
      constructor <;> linarith
    have := (hasWindows_of_face_eq_of_lt G hC i₀ Hc hW (M.flip d) (by rw [M.flip_flip, hf])
      (by rwa [M.flip_flip]) hK ha (a := 1 - b) (b := 1 - a) (by linarith) hh hηδ (by linarith)
      (by linarith) (subset_kite_flip hbox hKd)).flip
    rwa [M.flip_flip, sub_sub_cancel, sub_sub_cancel] at this

end BordismPresentation.StringNets
