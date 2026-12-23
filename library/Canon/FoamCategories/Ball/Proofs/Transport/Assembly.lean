/-
Transport of tangle maps between adapted pairs of drawings, from enlarged pairs.
-/
import Canon.FoamCategories.Ball.Proofs.FlatColumns
import Canon.FoamCategories.Ball.Proofs.MovedDrawings
import Canon.FoamCategories.Ball.Proofs.OuterPassing
import Canon.FoamCategories.Ball.Proofs.RigidDescending
import Canon.FoamCategories.Ball.Proofs.RoundMovePairs
import Canon.FoamCategories.Ball.Proofs.Transport.Exact
import Canon.Lemmas.FloerLinks.TangleMaps.Moved
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Product

/-!
# Transport

A tangle map of one adapted pair of drawings becomes one of every other.  The first pair is made
exact and put by a dilation into a disc concentric with that of the second and smaller; there it
is enlarged to a pair with the outside of the second, where the same pieces make a tangle map that
passes the comparisons.  In the large disc this pair and the second differ by local comparisons.

## Main definitions

* `FloerLinks.LocalMaps.HasEnlargedPairs`: what drawings are asked.

## Main results

* `FloerLinks.LocalMaps.exists_transported`: **transport of tangle maps.**
* `FloerLinks.LocalMaps.hasTransport_of_enlarged`: transport between sections.
* `FloerLinks.LocalMaps.hasSelfTransport_of_enlarged`: transport over one slice.
-/

noncomputable section

open CategoryTheory Set GlFoam FoamCat Canon.LinkCobordism
open FloerLinks.Adapted
open FloerLinks.OuterPassing (IsAlike)
open FloerLinks.TraceMatching (freeSupport)
open scoped Manifold

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A pair of drawings in a small disc is enlarged to a pair in a larger concentric disc with the
outsides of two given drawings, changed alike, if outside the passages to those are one. -/
def HasEnlargedPairs : Prop :=
  ∀ {L L' : Canon.Link}, L.IsGeneric → L'.IsGeneric →
    ∀ {c o : ℝ × ℝ} {r ρ₀ ρ : ℝ} {m₀ m : ℕ} {A A' : Drawn L} {B B' : Drawn L'},
    CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r →
    CrossesRim (Knot.Link.ofPeriodOne L' (Equiv.refl _)) c r →
    0 < ρ₀ → ρ₀ < ρ →
    AgreeOutside A.diagram B.diagram (Canon.roundDisc o ρ₀) m₀ →
    AgreeOutside A'.diagram B'.diagram (Canon.roundDisc o ρ) m →
    A.chart '' Canon.roundDisc o ρ₀ = Canon.roundDisc c r →
    B.chart '' Canon.roundDisc o ρ₀ = Canon.roundDisc c r →
    A'.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
    B'.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
    EqOn (A.chart.trans A'.chart.symm) (B.chart.trans B'.chart.symm)
      (interior (Canon.roundDisc o ρ₀))ᶜ →
    ∃ (A₁ : Drawn L) (B₁ : Drawn L'),
      AgreeOutside A'.diagram A₁.diagram (Canon.roundDisc o ρ) m ∧
      AgreeOutside B'.diagram B₁.diagram (Canon.roundDisc o ρ) m ∧
      AgreeOutside A₁.diagram B₁.diagram (Canon.roundDisc o ρ) m ∧
      TouchesRimAtEnds A₁.diagram (Canon.roundDisc o ρ) ∧
      TouchesRimAtEnds B₁.diagram (Canon.roundDisc o ρ) ∧
      EqOn A₁.chart A'.chart (interior (Canon.roundDisc o ρ))ᶜ ∧
      EqOn B₁.chart B'.chart (interior (Canon.roundDisc o ρ))ᶜ ∧
      A₁.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
      B₁.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
      IsAlike A A₁ B B₁ (Canon.roundDisc o ρ₀) m₀ m

variable {N : ℕ}

/-- Changes alike outside are so with the two links exchanged. -/
theorem isAlike_swap {L L' : Canon.Link} {A A₁ : Drawn L} {B B₁ : Drawn L'} {U : Set (ℝ × ℝ)}
    {m m₁ : ℕ} (h : IsAlike A A₁ B B₁ U m m₁) : IsAlike B B₁ A A₁ U m m₁ where
  agree := h.agree.symm
  agree₁ := h.agree₁.symm
  inside := h.inside'
  inside' := h.inside
  crossPoint := h.crossPoint'
  crossPoint' := h.crossPoint
  joined := h.joined'
  joined' := h.joined
  outer := h.outer.symm
  cover y hy hyU := by
    obtain ⟨z, hz, hzU, h₁, h₂⟩ :=
      h.cover y (mem_freeSupport_of_agreeOutside h.agree₁.symm hy hyU) hyU
    refine ⟨z, mem_freeSupport_of_agreeOutside h.agree hz hzU, hzU, ?_⟩
    rw [← h.outer fun hi => hzU (interior_subset hi)]
    exact ⟨h₂, h₁⟩

/-- The pieces of a tangle map make one in drawings changed alike, and it passes the comparisons. -/
theorem exists_passed (hC : HasComparisons N) {L L' : Canon.Link} (hL : L.IsGeneric)
    (hL' : L'.IsGeneric) {A A₁ : Drawn L} {B B₁ : Drawn L'} {U : Set (ℝ × ℝ)} {m m₁ : ℕ}
    (h : IsAlike A A₁ B B₁ U m m₁) {d : ℤ} {f : GradedChainMap N A.diagram B.diagram d}
    (hf : TangleMaps.IsTangleMap U m f) :
    ∃ (f₁ : GradedChainMap N A₁.diagram B₁.diagram d) (α : A.kom N ⟶ A₁.kom N)
      (β : B.kom N ⟶ B₁.kom N), TangleMaps.IsTangleMap U m₁ f₁ ∧ IsComparison A A₁ α ∧
        IsComparison B B₁ β ∧
        FoamKom.homMk (X := A.kom N) (Y := B.kom N) f ≫ β =
          α ≫ FoamKom.homMk (X := A₁.kom N) (Y := B₁.kom N) f₁ := by
  obtain ⟨-, tf, hloc, ht⟩ := hf
  obtain ⟨f₁, hf₁⟩ := ht _ _ m₁ h.agree₁ h.inside h.inside'
  obtain ⟨α, hα⟩ := hC.exists_comparison hL A A₁
  obtain ⟨β, hβ⟩ := hC.exists_comparison hL' B B₁
  exact ⟨f₁, α, β, .of_sameInside h.agree₁ h.inside h.inside' ht hf₁, hα, hβ,
    h.homMk_comm hloc hf₁ hα hβ⟩

/-- A tangle map after local comparisons and before others is a tangle map. -/
theorem exists_composed (hT : HasTangleAlgebra N) {L L' : Canon.Link} {A A' : Drawn L}
    {B B' : Drawn L'} {U : Set (ℝ × ℝ)} {m : ℕ} (hA : TouchesRimAtEnds A.diagram U)
    (hB : TouchesRimAtEnds B.diagram U)
    {u : GradedChainMap N A'.diagram A.diagram ((1 - (N : ℤ)) * 0)}
    {v : GradedChainMap N B.diagram B'.diagram ((1 - (N : ℤ)) * 0)} {d : ℤ}
    {f : GradedChainMap N A.diagram B.diagram d} (hu : TangleMaps.IsTangleMap U m u)
    (hv : TangleMaps.IsTangleMap U m v) (hf : TangleMaps.IsTangleMap U m f) :
    ∃ g : GradedChainMap N A'.diagram B'.diagram d, TangleMaps.IsTangleMap U m g ∧
      FoamKom.homMk (X := A'.kom N) (Y := B'.kom N) g =
        FoamKom.homMk (X := A'.kom N) (Y := A.kom N) u ≫
          FoamKom.homMk (X := A.kom N) (Y := B.kom N) f ≫
            FoamKom.homMk (X := B.kom N) (Y := B'.kom N) v := by
  obtain ⟨g, hg, hgh⟩ := exists_isTangleMap_of_eq
    (show (1 - (N : ℤ)) * 0 + (d + (1 - (N : ℤ)) * 0) = d by ring)
    (hT.compose hA hu (hT.compose hB hf hv))
  refine ⟨g, hg, ?_⟩
  rw [(FoamKom.homMk_eq_iff (X := A'.kom N) (Y := B'.kom N)).2 hgh,
    FoamKom.homMk_compose (Y := A.kom N), FoamKom.homMk_compose (Y := B.kom N)]

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b s t : ℝ}
  {X Y W W' : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}

section Transported

variable (hC : HasComparisons N) (hT : HasTangleAlgebra N) (hL : HasLocalComparisons N)
  (hE : HasEnlargedPairs)
include hC hT hL hE

/-- **Transport.**  Tangle maps between the drawings of one adapted pair, either way, give such
maps between those of every other, compared with them. -/
theorem exists_transported (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (S : K.Section s W) (S' : K.Section t W') (hst : s ≤ t)
    (hcrW : CrossesRim (Knot.Link.ofPeriodOne W.link (Equiv.refl _)) c r)
    (hcrW' : CrossesRim (Knot.Link.ofPeriodOne W'.link (Equiv.refl _)) c r)
    {A A' : Drawn W.link} {B B' : Drawn W'.link} {o o' : ℝ × ℝ} {ρ ρ' : ℝ} {m m' : ℕ}
    (h : SectionsAdapted K s t A B o ρ m) (h' : SectionsAdapted K s t A' B' o' ρ' m') :
    (∀ (d : ℤ) (f : GradedChainMap N A.diagram B.diagram d),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f →
      ∃ (f' : GradedChainMap N A'.diagram B'.diagram d) (α : A.kom N ⟶ A'.kom N)
        (β : B.kom N ⟶ B'.kom N), TangleMaps.IsTangleMap (Canon.roundDisc o' ρ') m' f' ∧
          IsComparison A A' α ∧ IsComparison B B' β ∧
          FoamKom.homMk (X := A.kom N) (Y := B.kom N) f ≫ β =
            α ≫ FoamKom.homMk (X := A'.kom N) (Y := B'.kom N) f') ∧
    (∀ (d : ℤ) (f : GradedChainMap N B.diagram A.diagram d),
      TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f →
      ∃ (f' : GradedChainMap N B'.diagram A'.diagram d) (β : B.kom N ⟶ B'.kom N)
        (α : A.kom N ⟶ A'.kom N), TangleMaps.IsTangleMap (Canon.roundDisc o' ρ') m' f' ∧
          IsComparison B B' β ∧ IsComparison A A' α ∧
          FoamKom.homMk (X := B.kom N) (Y := A.kom N) f ≫ α =
            β ≫ FoamKom.homMk (X := B'.kom N) (Y := A'.kom N) f') := by
  have hr := hcol.radius_pos.ne'
  have hWg := W.drawing.generic
  have hWg' := W'.drawing.generic
  obtain ⟨M, hmove⟩ := exists_outsideMotion hcol hX S S' hst
  -- the first pair, made exact
  obtain ⟨C, hAC, heqC⟩ :=
    hmove A h.radius_pos h.agree.2.2.2.2.2.1 h.rim h.chart_disc
  obtain ⟨B₀, -, hBB₀, himgB₀, heqB₀⟩ := exists_exactPair hcol S' h hAC heqC
  obtain ⟨v₀, hv₀, -, hv₀c⟩ := hL S' hBB₀
  obtain ⟨u₀, hu₀, -, hu₀c⟩ := hL S h.self
  obtain ⟨w₀, hw₀, -, hw₀c⟩ := hL S' (SectionsAdapted.symm hBB₀)
  -- put into a small disc
  have hρ₂ : 0 < ρ' / 2 := half_pos h'.radius_pos
  obtain ⟨hΦ, αd, βd, hαd, hβd, ed⟩ :=
    exists_comparisons_dilated (N := N) A B₀ o o' h.radius_pos hρ₂
  obtain ⟨hΦ', βd', αd', hβd', hαd', ed'⟩ :=
    exists_comparisons_dilated (N := N) B₀ A o o' h.radius_pos hρ₂
  set Θ := MovePlacement.dilation o o' h.radius_pos hρ₂ with hΘ
  have himage : Θ.map '' Canon.roundDisc o ρ = Canon.roundDisc o' (ρ' / 2) :=
    MovePlacement.image_dilation h.radius_pos hρ₂
  have hexact : EqOn (B₀.moved Θ hΦ).chart ((A.moved Θ hΦ).chart.trans M)
      (interior (Canon.roundDisc o' (ρ' / 2)))ᶜ := fun x hx => by
    refine heqB₀ fun hi => hx ?_
    rw [← himage, show (Θ.map '' Canon.roundDisc o ρ) =
        Θ.planeHomeo '' Canon.roundDisc o ρ from rfl,
      ← Θ.planeHomeo.image_interior]
    exact ⟨_, hi, Θ.planeHomeo.apply_symm_apply x⟩
  have himgd : ∀ {L : Canon.Link} (Z : Drawn L) (hΨ : ∃ ψ : PlaneIsotopy,
      ∀ x, ψ.toFun 1 x = Θ.symm.map x), Z.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
      (Z.moved Θ hΨ).chart '' Canon.roundDisc o' (ρ' / 2) = Canon.roundDisc c r :=
    fun {L} Z hΨ hZ => by
      rw [← hZ, ← himage, image_image]
      exact image_congr fun x _ => congrArg Z.chart (Θ.planeHomeo.symm_apply_apply x)
  -- enlarged to the outside of the second pair
  obtain ⟨C', hAC', heqC'⟩ := hmove A' h'.radius_pos h'.agree.2.2.2.2.2.1 h'.rim h'.chart_disc
  have himgA := himgd A hΦ h.chart_disc
  have hpass : EqOn ((A.moved Θ hΦ).chart.trans A'.chart.symm)
      ((B₀.moved Θ hΦ).chart.trans C'.chart.symm)
      (interior (Canon.roundDisc o' (ρ' / 2)))ᶜ := fun x hx => by
    refine (C'.chart.symm_apply_eq.2 ((hexact hx).trans (Eq.symm ?_))).symm
    set y := A'.chart.symm ((A.moved Θ hΦ).chart x) with hy
    have hyU : y ∉ interior (Canon.roundDisc o' ρ') := fun hi => by
      have hmem := mem_image_of_mem A'.chart hi
      rw [A'.chart.image_interior, h'.chart_disc, hy, A'.chart.apply_symm_apply, ← himgA,
        ← (A.moved Θ hΦ).chart.image_interior,
        (A.moved Θ hΦ).chart.injective.mem_set_image] at hmem
      exact hx hmem
    exact (heqC' hyU).trans (congrArg M (A'.chart.apply_symm_apply _))
  obtain ⟨A₁, B₁, hagA, hagB, hagAB, hrimA₁, hrimB₁, heqA₁, heqB₁, himgA₁, himgB₁, halike⟩ :=
    hE hWg hWg' hcrW hcrW' hρ₂ (by linarith [h'.radius_pos] : ρ' / 2 < ρ')
      (himage ▸ Θ.agreeOutside_diagram (h.agree.trans hBB₀.agree)) hAC'.agree himgA
      (himgd B₀ hΦ himgB₀) h'.chart_disc hAC'.chart_disc' hpass
  have hsub : Canon.roundDisc o' (ρ' / 2) ⊆ Canon.roundDisc o' ρ' := fun z hz =>
    le_trans (α := ℝ) hz (pow_le_pow_left₀ hρ₂.le (by linarith [h'.radius_pos]) 2)
  -- compared with the second pair in its disc
  have hA₁ : SectionsAdapted K s s A' A₁ o' ρ' m' :=
    isAdapted_of_eqOn (G := id) hr h'.radius_pos hagA h'.rim hrimA₁ h'.chart_disc himgA₁ heqA₁
      (planeProj_holeAt_notMem K s) (planeProj_circleAt_notMem K s) (fun _ => rfl)
      fun _ => image_id _
  have hCB₁ : SectionsAdapted K t t C' B₁ o' ρ' m' :=
    isAdapted_of_eqOn (G := id) hr h'.radius_pos hagB hAC'.rim' hrimB₁ hAC'.chart_disc' himgB₁
      heqB₁ (planeProj_holeAt_notMem K t) (planeProj_circleAt_notMem K t) (fun _ => rfl)
      fun _ => image_id _
  have hB₁ : SectionsAdapted K t t B₁ B' o' ρ' m' :=
    IsAdapted.symm_trans hCB₁ (IsAdapted.symm_trans hAC' h')
  obtain ⟨u, hu, -, huc⟩ := hL S hA₁
  obtain ⟨u', hu', -, hu'c⟩ := hL S (SectionsAdapted.symm hA₁)
  obtain ⟨v, hv, -, hvc⟩ := hL S' hB₁
  obtain ⟨v', hv', -, hv'c⟩ := hL S' (SectionsAdapted.symm hB₁)
  refine ⟨fun d f hf => ?_, fun d f hf => ?_⟩
  · obtain ⟨f₀, hf₀, e₀⟩ := exists_composed hT h.rim h.rim' hu₀ hv₀ hf
    have hf₀' := hf₀.moved Θ
    rw [himage] at hf₀'
    obtain ⟨f₁, α₁, β₁, hf₁, hα₁, hβ₁, e₁⟩ := exists_passed hC hWg hWg' halike hf₀'
    obtain ⟨f', hf', e'⟩ :=
      exists_composed hT hrimA₁ hrimB₁ hu hv (hT.enlarge hsub le_rfl hagAB hf₁)
    refine ⟨f', αd ≫ α₁ ≫ FoamKom.homMk u', FoamKom.homMk v₀ ≫ βd ≫ β₁ ≫ FoamKom.homMk v, hf',
      hαd.trans (hα₁.trans hu'c), hv₀c.trans (hβd.trans (hβ₁.trans hvc)), ?_⟩
    have hid : FoamKom.homMk (X := A.kom N) (Y := A.kom N) u₀ = 𝟙 _ :=
      hC.unique hWg hu₀c (.refl A)
    have hid' : FoamKom.homMk (X := A₁.kom N) (Y := A'.kom N) u' ≫
        FoamKom.homMk (X := A'.kom N) (Y := A₁.kom N) u = 𝟙 _ :=
      hC.unique hWg (hu'c.trans huc) (.refl A₁)
    rw [hid, Category.id_comp] at e₀
    rw [e', ← reassoc_of% e₀, reassoc_of% (ed d f₀), reassoc_of% e₁, Category.assoc, Category.assoc,
      reassoc_of% hid']
  · obtain ⟨f₀, hf₀, e₀⟩ := exists_composed hT h.rim' h.rim hw₀ hu₀ hf
    have hf₀' := hf₀.moved Θ
    rw [himage] at hf₀'
    obtain ⟨f₁, β₁, α₁, hf₁, hβ₁, hα₁, e₁⟩ := exists_passed hC hWg' hWg (isAlike_swap halike) hf₀'
    obtain ⟨f', hf', e'⟩ :=
      exists_composed hT hrimB₁ hrimA₁ hv' hu' (hT.enlarge hsub le_rfl hagAB.symm hf₁)
    refine ⟨f', FoamKom.homMk v₀ ≫ βd' ≫ β₁ ≫ FoamKom.homMk v, αd' ≫ α₁ ≫ FoamKom.homMk u', hf',
      hv₀c.trans (hβd'.trans (hβ₁.trans hvc)), hαd'.trans (hα₁.trans hu'c), ?_⟩
    have hid : FoamKom.homMk (X := A.kom N) (Y := A.kom N) u₀ = 𝟙 _ :=
      hC.unique hWg hu₀c (.refl A)
    have hid₀ : FoamKom.homMk (X := B.kom N) (Y := B₀.kom N) v₀ ≫
        FoamKom.homMk (X := B₀.kom N) (Y := B.kom N) w₀ = 𝟙 _ :=
      hC.unique hWg' (hv₀c.trans hw₀c) (.refl B)
    have hid' : FoamKom.homMk (X := B₁.kom N) (Y := B'.kom N) v ≫
        FoamKom.homMk (X := B'.kom N) (Y := B₁.kom N) v' = 𝟙 _ :=
      hC.unique hWg' (hvc.trans hv'c) (.refl B₁)
    rw [hid, Category.comp_id] at e₀
    rw [e', Category.assoc, Category.assoc, Category.assoc, reassoc_of% hid', ← reassoc_of% e₁,
      ← reassoc_of% (ed' d f₀), e₀, Category.assoc, reassoc_of% hid₀]

end Transported

section Powers

variable (hC : HasComparisons N) (hQ : HasComparisonPowers N)
include hC hQ

/-- Comparisons on either side of a map keep its powers. -/
theorem exists_between {L L' : Canon.Link} (hL : L.IsGeneric) (hL' : L'.IsGeneric)
    {A A' : Drawn L} {B B' : Drawn L'} {α : A.kom N ⟶ A'.kom N} {β : B.kom N ⟶ B'.kom N}
    (hα : IsComparison A A' α) (hβ : IsComparison B B' β) {d : ℤ}
    {f : GradedChainMap N A.diagram B.diagram d} {f' : GradedChainMap N A'.diagram B'.diagram d}
    (e : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f ≫ β =
      α ≫ FoamKom.homMk (X := A'.kom N) (Y := B'.kom N) f') :
    ∃ (F : GradedChainMap N A'.diagram A.diagram 0) (G : GradedChainMap N B.diagram B'.diagram 0),
      IsPowerNormal 0 F ∧ IsPowerNormal 0 G ∧
        FoamKom.IsHomotopic f' (FoamKom.compose F (FoamKom.compose f G)) := by
  obtain ⟨γ, hγ⟩ := hC.exists_comparison hL A' A
  obtain ⟨F, rfl, hF⟩ := hQ hL hγ
  obtain ⟨G, rfl, hG⟩ := hQ hL' hβ
  refine ⟨F, G, hF, hG, (FoamKom.homMk_eq_iff (X := A'.kom N) (Y := B'.kom N)).1 ?_⟩
  rw [FoamKom.homMk_compose (Y := A.kom N), FoamKom.homMk_compose (Y := B.kom N), e,
    ← Category.assoc, hC.unique hL (hγ.trans hα) (.refl A'), Category.id_comp]

/-- Comparisons keep the power of a degree. -/
theorem isPowerNormal_of_square {L L' : Canon.Link} (hL : L.IsGeneric) (hL' : L'.IsGeneric)
    {A A' : Drawn L} {B B' : Drawn L'} {α : A.kom N ⟶ A'.kom N} {β : B.kom N ⟶ B'.kom N}
    (hα : IsComparison A A' α) (hβ : IsComparison B B' β) {d e : ℤ}
    {f : GradedChainMap N A.diagram B.diagram d} {f' : GradedChainMap N A'.diagram B'.diagram d}
    (sq : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f ≫ β =
      α ≫ FoamKom.homMk (X := A'.kom N) (Y := B'.kom N) f') (hf : IsPowerNormal e f) :
    IsPowerNormal e f' := by
  obtain ⟨F, G, hF, hG, hh⟩ := exists_between hC hQ hL hL' hα hβ sq
  obtain ⟨p, hp, hn, hb⟩ := hF.compose A.uncoloured B'.uncoloured (.inl rfl)
    (hf.compose B.uncoloured B'.uncoloured (.inr rfl) hG)
  exact ⟨p, by omega, hn.of_isHomotopic B'.uncoloured hh, fun hd =>
    TangleMaps.IsRootBalanced.of_isHomotopic_of_eq hh (hb (by omega))⟩

/-- Comparisons of one slice keep a power. -/
theorem isRootNormal_of_square {L : Canon.Link} (hL : L.IsGeneric) {A A' : Drawn L}
    {α β : A.kom N ⟶ A'.kom N} (hα : IsComparison A A' α) (hβ : IsComparison A A' β) {d p : ℤ}
    {f : GradedChainMap N A.diagram A.diagram d} {f' : GradedChainMap N A'.diagram A'.diagram d}
    (sq : FoamKom.homMk (X := A.kom N) (Y := A.kom N) f ≫ β =
      α ≫ FoamKom.homMk (X := A'.kom N) (Y := A'.kom N) f') (hf : TangleMaps.IsRootNormal p f) :
    TangleMaps.IsRootNormal p f' := by
  obtain ⟨F, G, ⟨q, hq, -, hFb⟩, ⟨q', hq', -, hGb⟩, hh⟩ := exists_between hC hQ hL hL hα hβ sq
  have h := (hFb rfl).compose_isRootNormal A.uncoloured A'.uncoloured
    (hf.compose_isRootBalanced A.uncoloured A'.uncoloured (hGb rfl))
  rw [show q + (p + q') = p by omega] at h
  exact h.of_isHomotopic A'.uncoloured hh

end Powers

section Main

variable (hN : 2 ≤ N) (hC : HasComparisons N) (hT : HasTangleAlgebra N)
  (hL : HasLocalComparisons N) (hE : HasEnlargedPairs)
include hN hC hT hL hE

/-- **Transport between sections, from enlarged pairs.** -/
theorem hasTransport_of_enlarged : HasTransport N := by
  intro L₀ L₁ T c r a b X Y W W' K s t S S' hcol hX A B o ρ m h d f hf hp α β φ hα hβ e
    A' B' o' ρ' m' h'
  have hcr : ∀ {τ : ℝ} {Z : Canon.DrawnDiagram}, K.Section τ Z →
      CrossesRim (Knot.Link.ofPeriodOne Z.link (Equiv.refl _)) c r := fun {τ Z} R =>
    crossesRim_slice hcol R.time_mem R.isSliceAt
  obtain ⟨f', α', β', hf', hα', hβ', sq⟩ :
      ∃ (f' : GradedChainMap N A'.diagram B'.diagram ((1 - (N : ℤ)) * d))
        (α' : A.kom N ⟶ A'.kom N) (β' : B.kom N ⟶ B'.kom N),
        TangleMaps.IsTangleMap (Canon.roundDisc o' ρ') m' f' ∧
          IsComparison A A' α' ∧ IsComparison B B' β' ∧
          FoamKom.homMk (X := A.kom N) (Y := B.kom N) f ≫ β' =
            α' ≫ FoamKom.homMk (X := A'.kom N) (Y := B'.kom N) f' := by
    rcases le_total s t with hst | hts
    · exact (exists_transported hC hT hL hE hcol hX S S' hst (hcr S) (hcr S') h h').1 _ f hf
    · exact (exists_transported hC hT hL hE hcol hX S' S hts (hcr S') (hcr S)
        (SectionsAdapted.symm h) (SectionsAdapted.symm h')).2 _ f hf
  refine ⟨f', α ≫ α', β ≫ β', hf',
    isPowerNormal_of_square hC (hasComparisonPowers hN) W.drawing.generic W'.drawing.generic
      hα' hβ' sq hp, hα.trans hα', hβ.trans hβ', ?_⟩
  rw [reassoc_of% e, sq, Category.assoc]

/-- **Transport over one slice, from enlarged pairs.** -/
theorem hasSelfTransport_of_enlarged : HasSelfTransport N := by
  intro W c r A B o o' ρ ρ' m m' hcr hA hB p f hf hp
  -- the column at rest
  have hg := W.drawing.generic
  let T := Canon.LinkCobordism.product W.link
  have hsl : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ W.link := fun τ hτ =>
    Canon.LinkCobordism.isSliceAt_product W.link hτ
  have hgen : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ univ := fun τ hτ =>
    IsSliceAt.isGenericOver_univ (T := T) (hsl τ hτ) hg
  have hcol : T.IsColumn c r 0 1 := by
    refine isColumn_of_resting hcr.radius_pos zero_lt_one Subset.rfl isClosed_empty
      (empty_subset _) (fun τ hτ x _ => ?_) hg (hgen 0 (by simp)) (hgen 1 (by simp))
      fun i v hv => ?_
    · exact Set.ext_iff.1 (hsl τ hτ).1 x
    · have hv' : (2 * Real.pi)⁻¹ * (2 * Real.pi * v) = v := by field_simp
      refine ⟨fun h0 => hcr.transverse i (2 * Real.pi * v) ?_ ?_, fun j w e => ?_⟩
      · simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply, hv']
        exact hv
      · simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply]
        have hd := (W.link.hasDerivAt_sqDist_self c i
          ((2 * Real.pi)⁻¹ * (2 * Real.pi * v))).comp (2 * Real.pi * v)
          (by simpa using (hasDerivAt_id (2 * Real.pi * v)).const_mul (2 * Real.pi)⁻¹)
        rw [show deriv (fun u => (W.link.curve i ((2 * Real.pi)⁻¹ * u) 0 - c.1) ^ 2 +
          (W.link.curve i ((2 * Real.pi)⁻¹ * u) 1 - c.2) ^ 2) (2 * Real.pi * v) = _ from hd.deriv,
          hv', h0]
        ring
      · have hw' : (2 * Real.pi)⁻¹ * (2 * Real.pi * w) = w := by field_simp
        have key := hcr.injective i j (2 * Real.pi * v) (2 * Real.pi * w)
        simp only [Knot.Link.ofPeriodOne_apply, Equiv.refl_apply, hv', hw'] at key
        exact key e ((MorseFlat.mem_frontier_iff_discFun hcr.radius_pos.ne').2 (sub_eq_zero.2 hv))
  obtain ⟨K⟩ := hcol.exists_columnCut T.slice_zero T.slice_one W.drawing W.drawing
  let S := K.start hcol T.slice_zero
  have hself : ∀ {Z : Drawn W.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}, IsSelfAdapted c r Z o ρ m →
      SectionsAdapted K 0 0 Z Z o ρ m := fun {Z o ρ m} hZ =>
    ⟨hZ.radius_pos, hZ.agree, hZ.rim, hZ.rim', hZ.chart_disc, hZ.chart_disc',
      fun _ => Z.chart.apply_symm_apply _, fun i => by simp only [image_image,
        Homeomorph.apply_symm_apply]⟩
  obtain ⟨f', α, β, hf', hα, hβ, sq⟩ :=
    (exists_transported hC hT hL hE hcol T.slice_zero S S le_rfl hcr hcr (hself hA) (hself hB)).1
      _ f hf
  obtain rfl := hC.unique hg hα hβ
  exact ⟨f', α, hf', isRootNormal_of_square hC (hasComparisonPowers hN) hg hα hα sq hp, hα, sq⟩

end Main

end FloerLinks.LocalMaps

end
