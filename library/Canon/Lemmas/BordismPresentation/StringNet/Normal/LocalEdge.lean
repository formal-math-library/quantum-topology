import Canon.Lemmas.BordismPresentation.StringNet.Normal.BandWindow
import Canon.Lemmas.BordismPresentation.StringNet.Normal.FaceWindowOne
import Canon.Lemmas.BordismPresentation.StringNet.Normal.FaceWindowTwo
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Germ

/-!
# The normal form is local at an edge

At a small height graphs that agree outside a parallelogram in the kite of an edge, with one value
there, have windows at the edge; their morphisms move the readings to common lines, band values
and face values, so the graphs have one normal form.

## Main results

* `BordismPresentation.StringNets.exists_common_sidesClass`: the common normal form.
* `BordismPresentation.StringNets.eventually_isNormalAt_of_kite`: locality at an edge.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Autonomous
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- Morphisms on two lines and equalities on the others. -/
theorem exists_step_pair {D : Type t} {s t : D → List (C × Bool)} {d e : D} (hde : d ≠ e)
    (hst : ∀ x, x ≠ d → x ≠ e → s x = t x) {L₁ M₁ L₂ M₂ : List (C × Bool)}
    (f₁ : lineObj L₁ ⟶ lineObj M₁) (f₂ : lineObj L₂ ⟶ lineObj M₂) (s₁ : s d = L₁) (t₁ : t d = M₁)
    (s₂ : s e = L₂) (t₂ : t e = M₂) :
    ∃ g : ∀ x, lineObj (s x) ⟶ lineObj (t x),
      (∀ x, x ≠ d → x ≠ e → ∃ h : s x = t x, g x = (castIso lineLetter h).hom) ∧
      HEq (g d) f₁ ∧ HEq (g e) f₂ := by
  classical
  subst s₁ t₁ s₂ t₂
  refine ⟨fun x => if h : x = d then h ▸ f₁ else if h' : x = e then h' ▸ f₂ else
    (castIso lineLetter (hst x h h')).hom, fun x h h' => ⟨hst x h h', ?_⟩, ?_, ?_⟩
  · simp only [dif_neg h, dif_neg h']
  · simp only [dif_pos]
    rfl
  · simp only [dif_neg hde.symm, dif_pos]
    rfl

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Equalities on the two lines of a band do not change its value. -/
theorem band_unchanged {B B' T T' : List (C × Bool)} {f : lineObj B' ⟶ lineObj B}
    {g : lineObj T' ⟶ lineObj T} (hf : ∃ h : B' = B, f = (castIso lineLetter h).hom)
    (hg : ∃ h : T' = T, g = (castIso lineLetter h).hom)
    (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)) :
    HEq ((c ≫ inWord (o := lineLetter) [] (oppositeLine T)
        (show oppositeLine B ++ oppositeLine T = [] ++ (oppositeLine B ++ oppositeLine T) from rfl)
        rfl (linePairing.mate f)) ≫
      inWord (o := lineLetter) (oppositeLine B') []
        (show oppositeLine B' ++ oppositeLine T = oppositeLine B' ++ (oppositeLine T ++ []) by simp)
        (show oppositeLine B' ++ oppositeLine T' = oppositeLine B' ++ (oppositeLine T' ++ [])
          by simp)
        (linePairing.mate g)) c := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hg
  have key : ∀ {L₀ U W₀ X : List (C × Bool)} (h h' : L₀ = U ++ (X ++ W₀)) (x : 𝟙_ C ⟶ lineObj L₀)
      {f : lineObj X ⟶ lineObj X}, f = 𝟙 _ →
      x ≫ inWord (o := lineLetter) U W₀ h h' f = x := by
    intro L₀ U W₀ X h h' x f hf
    subst hf
    rw [inWord_id_self, Category.comp_id]
  exact heq_of_eq ((key _ _ _ (linePairing.mate_id _)).trans (key _ _ c (linePairing.mate_id _)))

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M} {η : ℝ}

variable (k) in
/-- **The common normal form** of graphs with windows at a positive dart. -/
theorem exists_common_sidesClass (hC : IsUnitCentral C) {ι : Type} [Finite ι]
    (G : ι → ColouredGraph C σ (range Δ.point)ᶜ) (i₀ : ι)
    (Hc : ∀ i, IsClearAt Δ (G i).toGraphData η) (d : D) (hd : o.1 d = true) {A₀ : ℂ →ᵃ[ℝ] ℂ}
    (hA₀ : 0 < LinearMap.det A₀.linear) {a b h δ : ℝ} (hab : a < b) (hh : η < h) (hηδ : η < δ)
    (hha : h + 3 * δ < a) (hhb : h + 3 * δ < 1 - b)
    (hsub : A₀ '' unitSquare ⊆ Ioo a b ×ℂ Ioo (-h) h)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData
      ((edgeKite Δ d ∘ A₀) '' unitSquare))
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}
    (hy : ∀ i, HasValue (G i).toGraphData (edgeKite Δ d ∘ A₀) unitSquare L y) :
    ∃ z, ∀ i, IsNormalAt k Δ o (G i).toGraphData η z := by
  obtain ⟨η0, η4⟩ := (Hc i₀).mem
  have hη := (Hc i₀).mem
  have Fc := fun i => (Hc i).toIsFaceClearAt
  choose W hW using fun i x => (Hc i).exists_sideList x
  choose pos hpos using exists_positive_dart o
  have hword := sideWord_positive (C := C) hpos
  have hbox : Ioo a b ×ℂ Ioo (-h) h ⊆ edgeRhombus := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith⟩
  set K := (edgeKite Δ d ∘ A₀) '' unitSquare with hKdef
  have hK : IsClosed K := (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc
    ((isPlaneChart_edgeKite Δ d).disc A₀ hA₀ (hsub.trans hbox)))).isClosed
  have hKd : K ⊆ edgeKite Δ d '' (Ioo a b ×ℂ Ioo (-h) h) := by
    rw [hKdef, image_comp]
    exact image_mono hsub
  -- bands of the other edges
  have other : ∀ x, x ≠ d → x ≠ M.flip d → Disjoint (bandDisc Δ η x '' unitSquare) K :=
    fun x n₁ n₂ => disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩ hzK
      obtain ⟨q, hq, e⟩ := hKd hzK
      rcases eq_or_flip_of_edgeKite_eq Δ (hbox hq) (bandAffine_mem hη hz) e with ⟨e', -⟩ | ⟨e', -⟩
      exacts [n₁ e'.symm, n₂ e']
  choose cb Hb using fun i x => (Hc i).exists_bandSquare (hW i) x
  have hband : ∀ i x, IsBandValue (G i).toGraphData (bandDisc Δ η x)
      ((W i (M.flip x)).map Prod.snd) ((W i x).map Prod.snd) (cb i x ≫ castLine (by simp)) :=
    fun i x => (Hb i x).bandValue rfl rfl
  have same : ∀ i x, x ≠ d → x ≠ M.flip d →
      (W i (M.flip x)).map Prod.snd = (W i₀ (M.flip x)).map Prod.snd ∧
        (W i x).map Prod.snd = (W i₀ x).map Prod.snd ∧
        HEq (cb i x ≫ castLine (by simp) :
            𝟙_ C ⟶ lineObj (oppositeLine ((W i (M.flip x)).map Prod.snd) ++
              oppositeLine ((W i x).map Prod.snd)))
          (cb i₀ x ≫ castLine (by simp) :
            𝟙_ C ⟶ lineObj (oppositeLine ((W i₀ (M.flip x)).map Prod.snd) ++
              oppositeLine ((W i₀ x).map Prod.snd))) := fun i x n₁ n₂ =>
    IsBandValue.eq (G i) (valuesUnique hC _) (isEmbeddedDisc_bandDisc Δ hη x) (hband i x)
      ((hband i₀ x).of_agreeOutside (G i) hK (ha i) (other x n₁ n₂))
  let Wc : ι → D → List (C × Bool) := fun i x => (W i x).map Prod.snd
  have hWc : ∀ i x, x ≠ d → x ≠ M.flip d → Wc i x = Wc i₀ x := fun i x n₁ n₂ =>
    (same i x n₁ n₂).2.1
  -- windows
  obtain ⟨w, ⟨hw₁, hw₂⟩, w', ⟨hw₁', hw₂'⟩, P, P', hP, hP', H⟩ :
      HasWindows Δ η (fun i => (G i).toGraphData) Wc d a b h δ := by
    by_cases hf : M.face d = M.face (M.flip d)
    · exact hasWindows_of_face_eq G hC i₀ Fc hW d hf hK ha hab hh hηδ hha hhb hKd
    · exact hasWindows_of_face_ne hC G i₀ Fc hW d (Ne.symm hf) hK ha hab hh hηδ hha hhb hKd
  have hbw := exists_band_step hC G i₀ Hc hW d hA₀ (hsub.trans hbox) ha hy (w := w) (w' := w')
    (by linarith) (by linarith)
  have hQ : ∀ᶠ B in cofinite, ∀ᶠ A in cofinite, P' (1 - B) (1 - A) := by
    have t := (sub_right_injective (b := (1 : ℝ))).tendsto_cofinite
    exact (t.eventually hP').mono fun B hB => t.eventually hB
  have hden : 0 < 1 - 4 * η := by linarith
  have hiv : ∀ {u v x : ℝ}, x ∈ Ioo ((u - 2 * η) / (1 - 4 * η)) ((v - 2 * η) / (1 - 4 * η)) →
      kiteAbscissa η x ∈ Ioo u v := fun {u v x} hx => by
    obtain ⟨l, r⟩ := hx
    rw [div_lt_iff₀ hden] at l
    rw [lt_div_iff₀ hden] at r
    simp only [kiteAbscissa, mem_Ioo]
    constructor <;> nlinarith
  have hδ : 0 < δ := η0.trans hηδ
  obtain ⟨A, hA, B, hB, ⟨hPA, hbA⟩, hPB⟩ := exists_pair_mem
    (a := (a - δ - 2 * η) / (1 - 4 * η)) (a' := (a - 2 * η) / (1 - 4 * η))
    (b := (b - 2 * η) / (1 - 4 * η)) (b' := (b + δ - 2 * η) / (1 - 4 * η))
    (div_lt_div_of_pos_right (by linarith) hden) (div_lt_div_of_pos_right (by linarith) hden)
    ((hP.and hbw).mono fun A hA => hA.1.and hA.2) hQ
  obtain ⟨bl, br, X₂, τ, X₁', bl', br', Y₂, β, Y₁', T, T', cp, cq, eb, eb', Hv, Hf⟩ :=
    H A B (hiv hA) (hiv hB) hPA hPB
  obtain ⟨hA₁, hA₂⟩ := hiv hA
  obtain ⟨hB₁, hB₂⟩ := hiv hB
  have hA0 : 0 < A := lt_trans (div_pos (by linarith) hden) hA.1
  have hB1 : B < 1 := lt_of_lt_of_le hB.2 ((div_le_one hden).2 (by linarith))
  have hAB : A < B := lt_trans (lt_trans hA.2 (div_lt_div_of_pos_right (by linarith) hden)) hB.1
  obtain ⟨cd, hcd⟩ := hbA hA0 hAB hB1
    (fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
      exact ⟨by rw [abs_lt]; constructor <;> linarith,
        by rw [abs_lt]; constructor <;> linarith⟩)
    (hsub.trans fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    bl br X₂ τ X₁' bl' br' Y₂ β Y₁' T T' cp cq (fun i => (Hv i).1) (fun i => (Hv i).2.1) eb eb'
    (fun i => (Hv i).2.2.1) (fun i => (Hv i).2.2.2)
  -- the common lines
  classical
  have hne : d ≠ M.flip d := (M.flip_ne d).symm
  let W' : D → List (C × Bool) := fun x =>
    if x = d then bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br)
    else if x = M.flip d then bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br')
    else Wc i₀ x
  have W₁ : W' d = bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br) := if_pos rfl
  have W₂ : W' (M.flip d) = bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br') := by
    simp [W', hne.symm]
  have W₃ : ∀ i x, x ≠ d → x ≠ M.flip d → W' x = Wc i x := fun i x n₁ n₂ => by
    simp [W', n₁, n₂, hWc i x n₁ n₂]
  obtain ⟨ν, hν⟩ := Hf W' W₁ W₂ W₃
  choose g g₁ g₂ g₃ using fun i => exists_step_pair (s := W') (t := Wc i) hne (W₃ i)
    (inWord (o := lineLetter) (L' := Wc i d) bl br rfl (eb i) (windowMate (cp i)))
    (inWord (o := lineLetter) (L' := Wc i (M.flip d)) bl' br' rfl (eb' i) (windowMate (cq i)))
    W₁ rfl W₂ rfl
  choose φ hφ hφν using fun i => hν i (g i) (g₁ i) (g₂ i) (g₃ i)
  choose cB hcB hcB' using hcd
  have hoff : ∀ e, pos e ≠ d → pos e ≠ M.flip d ∧
      M.flip (pos e) ≠ d ∧ M.flip (pos e) ≠ M.flip d := fun e n => by
    have n' : pos e ≠ M.flip d := fun e' => by
      have := (hpos e).2
      rw [e', o.2, hd] at this
      cases this
    exact ⟨n', fun e' => n' (by rw [← e', M.flip_flip]), fun e' => n (M.flip.injective e')⟩
  have hce : ∀ e, ∃ c' : 𝟙_ C ⟶ lineObj
      (oppositeLine (W' (M.flip (pos e))) ++ oppositeLine (W' (pos e))), ∀ i, ∃ c,
        IsBandValue (G i).toGraphData (bandDisc Δ η (pos e)) (Wc i (M.flip (pos e)))
          (Wc i (pos e)) c ∧
        c' = (c ≫ inWord (o := lineLetter) [] (oppositeLine (Wc i (pos e))) rfl rfl
          (linePairing.mate (g i (M.flip (pos e))))) ≫
            inWord (o := lineLetter) (oppositeLine (W' (M.flip (pos e)))) []
              (by simp [revFlip, oppositeLine]) (by simp [revFlip, oppositeLine])
              (linePairing.mate (g i (pos e))) := fun e => by
    rcases eq_or_ne (pos e) d with ep | ep
    · rw [ep]
      refine ⟨cd ≫ castLine (by rw [W₁, W₂]), fun i => ⟨cB i, hcB i, eq_of_heq ?_⟩⟩
      refine (comp_castLine_heq _ _).trans ((heq_of_eq (hcB' i)).trans ?_)
      have key : ∀ {V₁ V₁' U₁ U₁' : List (C × Bool)} (e₁ : V₁ = V₁') (e₂ : U₁ = U₁')
          {f : lineObj V₁ ⟶ lineObj (Wc i (M.flip d))}
          {f' : lineObj V₁' ⟶ lineObj (Wc i (M.flip d))}
          {q : lineObj U₁ ⟶ lineObj (Wc i d)} {q' : lineObj U₁' ⟶ lineObj (Wc i d)},
          HEq f f' → HEq q q' →
          HEq ((cB i ≫ inWord (o := lineLetter) [] (oppositeLine (Wc i d)) rfl
              (show oppositeLine V₁ ++ oppositeLine (Wc i d) =
                [] ++ (oppositeLine V₁ ++ oppositeLine (Wc i d)) from rfl) (linePairing.mate f)) ≫
            inWord (o := lineLetter) (oppositeLine V₁) []
              (show oppositeLine V₁ ++ oppositeLine (Wc i d) =
                oppositeLine V₁ ++ (oppositeLine (Wc i d) ++ []) by simp)
              (show oppositeLine V₁ ++ oppositeLine U₁ =
                oppositeLine V₁ ++ (oppositeLine U₁ ++ []) by simp) (linePairing.mate q))
            ((cB i ≫ inWord (o := lineLetter) [] (oppositeLine (Wc i d)) rfl
              (show oppositeLine V₁' ++ oppositeLine (Wc i d) =
                [] ++ (oppositeLine V₁' ++ oppositeLine (Wc i d)) from rfl) (linePairing.mate f')) ≫
            inWord (o := lineLetter) (oppositeLine V₁') []
              (show oppositeLine V₁' ++ oppositeLine (Wc i d) =
                oppositeLine V₁' ++ (oppositeLine (Wc i d) ++ []) by simp)
              (show oppositeLine V₁' ++ oppositeLine U₁' =
                oppositeLine V₁' ++ (oppositeLine U₁' ++ []) by simp) (linePairing.mate q')) := by
        intro V₁ V₁' U₁ U₁' e₁ e₂ f f' q q' hf hq
        subst e₁ e₂
        obtain rfl := eq_of_heq hf
        obtain rfl := eq_of_heq hq
        rfl
      exact key W₂.symm W₁.symm (g₃ i).symm (g₂ i).symm
    · obtain ⟨n₁, n₂, n₃⟩ := hoff e ep
      refine ⟨(cb i₀ (pos e) ≫ castLine (by simp [Wc]) :
        𝟙_ C ⟶ lineObj (oppositeLine (Wc i₀ (M.flip (pos e))) ++
          oppositeLine (Wc i₀ (pos e)))) ≫ castLine (by rw [W₃ i₀ _ ep n₁, W₃ i₀ _ n₂ n₃]),
        fun i => ⟨_, hband i (pos e), eq_of_heq ?_⟩⟩
      refine (comp_castLine_heq _ _).trans ((same i (pos e) ep n₁).2.2.symm.trans ?_)
      exact (band_unchanged (g₁ i _ n₂ n₃) (g₁ i _ ep n₁) _).symm
  choose c' hc' using hce
  choose c hcv hce' using fun i e => hc' e i
  refine ⟨sidesClass o k base.1 (fun e => W' (pos e)) (fun e => W' (M.flip (pos e))) c'
    (fun f => ν f ≫ castLine (by rw [hword])), fun i => ⟨fun e => Wc i (pos e),
    fun e => Wc i (M.flip (pos e)), c i, fun f => φ i f ≫ castLine (by rw [hword]),
    fun x hx => ?_, fun f => ?_, ?_⟩⟩
  · have := hcv i (M.edge x)
    have ex := positive_edge hpos hx
    have key : ∀ {p : D}, p = x → IsBandValue (G i).toGraphData (bandDisc Δ η p)
        (Wc i (M.flip (pos (M.edge x)))) (Wc i (pos (M.edge x))) (c i (M.edge x)) →
        IsBandValue (G i).toGraphData (bandDisc Δ η x)
          (Wc i (M.flip (pos (M.edge x)))) (Wc i (pos (M.edge x))) (c i (M.edge x)) :=
      fun e h => e ▸ h
    exact key ex this
  · exact (hφ i f).congr (by rw [hword]) (comp_castLine_heq _ _).symm
  · refine (sidesValue_of_step (fun _ _ => _root_.StringNet.mk_slide) hpos (g i) (c i) c' (hce' i) _
      _ ν (fun f => comp_castLine_heq _ _) fun f => ?_).symm
    exact (comp_castLine_heq _ _).trans (heq_of_eq (hφν i f))

omit [T2Space S] in
variable (Δ o) in
/-- A parallelogram in the kite of a dart is one in the kite of the positive dart of the edge, with
a margin. -/
theorem exists_positive_kite (d : D) {a b h : ℝ} (hbox : Icc a b ×ℂ Icc (-h) h ⊆ edgeRhombus)
    {A : ℂ →ᵃ[ℝ] ℂ} (hA : 0 < LinearMap.det A.linear)
    (hsub : A '' unitSquare ⊆ Ioo a b ×ℂ Ioo (-h) h) :
    ∃ (d' : D) (a' b' δ : ℝ) (A' : ℂ →ᵃ[ℝ] ℂ), o.1 d' = true ∧ 0 < LinearMap.det A'.linear ∧
      A' '' unitSquare ⊆ Ioo a' b' ×ℂ Ioo (-h) h ∧
      EqOn (edgeKite Δ d ∘ A) (edgeKite Δ d' ∘ A') unitSquare ∧
      a' < b' ∧ 0 < h ∧ 0 < δ ∧ h + 3 * δ < a' ∧ h + 3 * δ < 1 - b' := by
  wlog hd : o.1 d = true generalizing d a b A with H
  · set A' : ℂ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℂ 1 - A with hA'
    have eval : ∀ z, A' z = 1 - A z := fun z => rfl
    have hAb : A '' unitSquare ⊆ edgeRhombus := hsub.trans fun z hz =>
      hbox ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have e : EqOn (edgeKite Δ d ∘ A) (edgeKite Δ (M.flip d) ∘ A') unitSquare := fun z hz => by
      rw [Function.comp_apply, Function.comp_apply, eval]
      exact edgeKite_flip_sub Δ d (hAb (mem_image_of_mem A hz))
    have hbox' : Icc (1 - b) (1 - a) ×ℂ Icc (-h) h ⊆ edgeRhombus := by
      rintro z ⟨⟨z1, z2⟩, z3, z4⟩
      simpa using one_sub_mem_edgeRhombus (hbox (show 1 - z ∈ Icc a b ×ℂ Icc (-h) h from
        ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩))
    have hdet : 0 < LinearMap.det A'.linear := by
      have : A'.linear = -A.linear := by simp [hA']
      rw [det_eq_cross] at hA ⊢
      rw [this]
      simpa [cross] using hA
    have hsub' : A' '' unitSquare ⊆ Ioo (1 - b) (1 - a) ×ℂ Ioo (-h) h := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hsub (mem_image_of_mem A hz)
      rw [eval]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
    obtain ⟨d', a', b', δ, A'', h₁, h₂, h₃, h₄, h₅⟩ :=
      H (M.flip d) hbox' hdet hsub' (by rw [o.2]; simpa using hd)
    exact ⟨d', a', b', δ, A'', h₁, h₂, h₃, e.trans h₄, h₅⟩
  obtain ⟨⟨za, zb⟩, zc, ze⟩ := hsub (mem_image_of_mem A
    (openUnitSquare_subset squareCentre_mem))
  have hab : a < b := za.trans zb
  have hh : 0 < h := by linarith
  obtain ⟨h₁, -⟩ := hbox (show (⟨a, h⟩ : ℂ) ∈ Icc a b ×ℂ Icc (-h) h from
    ⟨⟨le_rfl, hab.le⟩, by simp; linarith, le_rfl⟩)
  obtain ⟨-, h₂⟩ := hbox (show (⟨b, h⟩ : ℂ) ∈ Icc a b ×ℂ Icc (-h) h from
    ⟨⟨hab.le, le_rfl⟩, by simp; linarith, le_rfl⟩)
  simp only [abs_of_pos hh] at h₁ h₂
  exact ⟨d, a, b, min (a - h) (1 - b - h) / 4, A, hd, hA, hsub, fun _ _ => rfl, hab, hh,
    div_pos (lt_min (by linarith) (by linarith)) (by norm_num),
    by linarith [min_le_left (a - h) (1 - b - h)], by linarith [min_le_right (a - h) (1 - b - h)]⟩

/-- **Locality at an edge**: graphs that agree outside a parallelogram in the kite of an edge and
have one value there have the same normal forms at small heights. -/
theorem eventually_isNormalAt_of_kite (hC : IsUnitCentral C) (d : D) {a b h : ℝ}
    (hbox : Icc a b ×ℂ Icc (-h) h ⊆ edgeRhombus)
    (G G' : ColouredGraph C σ (range Δ.point)ᶜ) {A : ℂ →ᵃ[ℝ] ℂ}
    (hA : 0 < LinearMap.det A.linear) (hsub : A '' unitSquare ⊆ Ioo a b ×ℂ Ioo (-h) h)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData ((edgeKite Δ d ∘ A) '' unitSquare))
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}
    (hy : HasValue G.toGraphData (edgeKite Δ d ∘ A) unitSquare L y)
    (hy' : HasValue G'.toGraphData (edgeKite Δ d ∘ A) unitSquare L y) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z, IsNormalAt k Δ o G.toGraphData η z →
      IsNormalAt k Δ o G'.toGraphData η z := by
  obtain ⟨d', a', b', δ, A', hd, hA', hsub', e, hab, hh, hδ, hha, hhb⟩ :=
    exists_positive_kite Δ o d hbox hA hsub
  rw [e.image_eq] at ha
  filter_upwards [eventually_isClearAt Δ G, eventually_isClearAt Δ G',
    Ioo_mem_nhdsGT (lt_min hδ hh)] with η H₁ H₂ hη z hz
  obtain ⟨z', hz'⟩ := exists_common_sidesClass k (o := o) hC
    (fun i : Bool => bif i then G else G') true (fun i => by cases i <;> assumption) d' hd hA' hab
    (hη.2.trans_le (min_le_right _ _)) (hη.2.trans_le (min_le_left _ _)) hha hhb hsub'
    (fun i => by cases i; exacts [ha, agreeOutside_self G _]) (L := L) (y := y)
    (fun i => by
      cases i
      exacts [hasValue_congr_map hy' isPiece_unitSquare e,
        hasValue_congr_map hy isPiece_unitSquare e])
  obtain rfl := IsNormalAt.eq G (valuesUnique hC G) H₁.mem hz (hz' true)
  exact hz' false

end BordismPresentation.StringNets
