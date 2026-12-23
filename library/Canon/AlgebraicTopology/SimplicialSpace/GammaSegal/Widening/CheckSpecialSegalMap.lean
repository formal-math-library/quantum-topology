import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

universe u

namespace SpecialGammaSegalMap

open CategoryTheory.FinPointed SSet

theorem nonempty_homotopy_mk {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g) : Nonempty (SSet.Homotopy f g) :=
  ⟨{ h := h
     h₀ := h₀
     h₁ := h₁
     rel := by
       ext n ⟨⟨x, hx⟩, _⟩
       simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }⟩

theorem nonempty_homotopy_refl {X Y : SSet.{u}} (a : X ⟶ Y) : Nonempty (SSet.Homotopy a a) :=
  ⟨RelativeMorphism.Homotopy.refl _⟩

theorem nonempty_homotopy_precomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {a b : X ⟶ Y}
    (H : Nonempty (SSet.Homotopy a b)) : Nonempty (SSet.Homotopy (e ≫ a) (e ≫ b)) := by
  obtain ⟨H⟩ := H
  exact nonempty_homotopy_mk (e ▷ Δ[1] ≫ H.h) (by rw [SSet.ι₀_comp_assoc, H.h₀])
    (by rw [SSet.ι₁_comp_assoc, H.h₁])

theorem edge_trans {Y : SSet.{u}} [KanComplex Y] {x y z : Δ[0] ⟶ Y}
    (h : ∃ e : Δ[1] ⟶ Y, stdSimplex.δ 1 ≫ e = x ∧ stdSimplex.δ 0 ≫ e = y)
    (h' : ∃ e : Δ[1] ⟶ Y, stdSimplex.δ 1 ≫ e = y ∧ stdSimplex.δ 0 ≫ e = z) :
    ∃ e : Δ[1] ⟶ Y, stdSimplex.δ 1 ≫ e = x ∧ stdSimplex.δ 0 ≫ e = z := by
  obtain ⟨e, he₁, he₀⟩ := h
  obtain ⟨e', he₁', he₀'⟩ := h'
  let f : ∀ j : Fin 3, j ≠ 1 → (Δ[1] ⟶ Y) := fun j _ => if j = 0 then e' else e
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    all_goals first | (exfalso; revert hjk hj hk; decide) | skip
    show stdSimplex.δ 1 ≫ e' = stdSimplex.δ 0 ≫ e
    rw [he₁', he₀]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  refine ⟨stdSimplex.δ 1 ≫ φ, ?_, ?_⟩
  · have h2 := hφ 2 (by decide)
    have : (stdSimplex.δ 1 ≫ stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 1 ≫ stdSimplex.δ 2 := by decide
    rw [← Category.assoc, this, Category.assoc, h2]
    exact he₁
  · have h0 := hφ 0 (by decide)
    have : (stdSimplex.δ 0 ≫ stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 := by decide
    rw [← Category.assoc, this, Category.assoc, h0]
    exact he₀'

theorem whiskerLeft_δ_one (X : SSet.{u}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ SSet.ι₀ := by
  ext1
  · simp only [Nat.reduceAdd, Fin.isValue, whiskerLeft_fst, Category.assoc, ι₀_fst,
      Category.comp_id]
  · rw [whiskerLeft_snd, stdSimplex.δ_one_eq_const]
    simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_const, ι₀,
      comp_lift, Category.comp_id, lift_snd]

theorem whiskerLeft_δ_zero (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ SSet.ι₁ := by
  ext1
  · simp only [Nat.reduceAdd, Fin.isValue, whiskerLeft_fst, Category.assoc, ι₁_fst,
      Category.comp_id]
  · rw [whiskerLeft_snd, stdSimplex.δ_zero_eq_const]
    simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_const, ι₁,
      comp_lift, Category.comp_id, lift_snd]

theorem nonempty_homotopy_iff {X K : SSet.{u}} (a b : X ⟶ K) :
    Nonempty (SSet.Homotopy a b) ↔ ∃ e : Δ[1] ⟶ (ihom X).obj K,
      stdSimplex.δ 1 ≫ e = MonoidalClosed.curry (fst X Δ[0] ≫ a) ∧
        stdSimplex.δ 0 ≫ e = MonoidalClosed.curry (fst X Δ[0] ≫ b) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨MonoidalClosed.curry H.h, ?_, ?_⟩
    · rw [← MonoidalClosed.curry_natural_left, whiskerLeft_δ_one, Category.assoc, H.h₀]
    · rw [← MonoidalClosed.curry_natural_left, whiskerLeft_δ_zero, Category.assoc, H.h₁]
  · rintro ⟨e, he₁, he₀⟩
    let p : X ⟶ X ⊗ Δ[0] := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
    have hp : p ≫ fst X Δ[0] = 𝟙 X := lift_fst _ _
    have key : ∀ (i : Fin 2) (c : X ⟶ K) (ι : X ⟶ X ⊗ Δ[1]),
        X ◁ stdSimplex.δ i = fst X Δ[0] ≫ ι →
          stdSimplex.δ i ≫ e = MonoidalClosed.curry (fst X Δ[0] ≫ c) →
            ι ≫ MonoidalClosed.uncurry e = c := by
      intro i c ι hι hc
      calc ι ≫ MonoidalClosed.uncurry e
          = p ≫ fst X Δ[0] ≫ ι ≫ MonoidalClosed.uncurry e := by rw [reassoc_of% hp]
        _ = p ≫ MonoidalClosed.uncurry (stdSimplex.δ i ≫ e) := by
            rw [MonoidalClosed.uncurry_natural_left, ← reassoc_of% hι]
        _ = c := by
            rw [hc, MonoidalClosed.uncurry_curry, reassoc_of% hp]
    exact nonempty_homotopy_mk (MonoidalClosed.uncurry e)
      (key 1 a SSet.ι₀ (whiskerLeft_δ_one X) he₁) (key 0 b SSet.ι₁ (whiskerLeft_δ_zero X) he₀)

theorem nonempty_homotopy_trans {X K : SSet.{u}} [KanComplex K] {a b c : X ⟶ K}
    (h : Nonempty (SSet.Homotopy a b)) (h' : Nonempty (SSet.Homotopy b c)) :
    Nonempty (SSet.Homotopy a c) :=
  (nonempty_homotopy_iff _ _).2
    (edge_trans ((nonempty_homotopy_iff _ _).1 h) ((nonempty_homotopy_iff _ _).1 h'))

theorem ι₀_associator (W X : SSet.{u}) :
    SSet.ι₀ ≫ (α_ W X Δ[1]).hom = W ◁ SSet.ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [SSet.ι₀]

theorem ι₁_associator (W X : SSet.{u}) :
    SSet.ι₁ ≫ (α_ W X Δ[1]).hom = W ◁ SSet.ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [SSet.ι₁]

theorem nonempty_homotopy_uncurry {W Y Z : SSet.{u}} {a b : Y ⟶ (ihom W).obj Z}
    (H : Nonempty (SSet.Homotopy a b)) :
    Nonempty (SSet.Homotopy (MonoidalClosed.uncurry a) (MonoidalClosed.uncurry b)) := by
  obtain ⟨H⟩ := H
  refine nonempty_homotopy_mk ((α_ W Y Δ[1]).hom ≫ MonoidalClosed.uncurry H.h) ?_ ?_
  · rw [reassoc_of% ι₀_associator, ← MonoidalClosed.uncurry_natural_left, H.h₀]
  · rw [reassoc_of% ι₁_associator, ← MonoidalClosed.uncurry_natural_left, H.h₁]

theorem nonempty_homotopy_curry {W Y Z : SSet.{u}} {a b : W ⊗ Y ⟶ Z}
    (H : Nonempty (SSet.Homotopy a b)) :
    Nonempty (SSet.Homotopy (MonoidalClosed.curry a) (MonoidalClosed.curry b)) := by
  obtain ⟨H⟩ := H
  refine nonempty_homotopy_mk (MonoidalClosed.curry ((α_ W Y Δ[1]).inv ≫ H.h)) ?_ ?_
  · rw [← MonoidalClosed.curry_natural_left, ← ι₀_associator, Category.assoc,
      Iso.hom_inv_id_assoc, H.h₀]
  · rw [← MonoidalClosed.curry_natural_left, ← ι₁_associator, Category.assoc,
      Iso.hom_inv_id_assoc, H.h₁]

theorem weakEquivalences_comp {X Y W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ W}
    (hf : SSet.weakEquivalences f) (hg : SSet.weakEquivalences g) :
    SSet.weakEquivalences (f ≫ g) := by
  intro Z hZ
  have : KanComplex Z := hZ
  obtain ⟨hfs, hfi⟩ := hf Z hZ
  obtain ⟨hgs, hgi⟩ := hg Z hZ
  refine ⟨fun a => ?_, fun h h' H => ?_⟩
  · obtain ⟨b, Hb⟩ := hfs a
    obtain ⟨k, Hk⟩ := hgs b
    refine ⟨k, ?_⟩
    rw [Category.assoc]
    exact nonempty_homotopy_trans (nonempty_homotopy_precomp f Hk) Hb
  · rw [Category.assoc, Category.assoc] at H
    exact hgi h h' (hfi _ _ H)

theorem weakEquivalences_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' H => ?_⟩
  · simpa only [IsIso.hom_inv_id_assoc] using nonempty_homotopy_refl g
  · simpa only [IsIso.inv_hom_id_assoc] using nonempty_homotopy_precomp (inv f) H

theorem weakEquivalences_whiskerLeft (W : SSet.{u}) {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.weakEquivalences f) : SSet.weakEquivalences (W ◁ f) := by
  intro Z hZ
  have : KanComplex Z := hZ
  obtain ⟨hs, hi⟩ := hf ((ihom W).obj Z) inferInstance
  refine ⟨fun g => ?_, fun h h' H => ?_⟩
  · obtain ⟨k, Hk⟩ := hs (MonoidalClosed.curry g)
    refine ⟨MonoidalClosed.uncurry k, ?_⟩
    have H' := nonempty_homotopy_uncurry Hk
    rwa [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at H'
  · have H' := nonempty_homotopy_curry H
    rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_natural_left] at H'
    have H'' := nonempty_homotopy_uncurry (hi _ _ H')
    rwa [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at H''

theorem weakEquivalences_prodMap_id {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.weakEquivalences f) (W : SSet.{u}) :
    SSet.weakEquivalences (prod.map f (𝟙 W)) := by
  have iso : ∀ T : SSet.{u}, IsIso (lift prod.snd prod.fst : T ⨯ W ⟶ W ⊗ T) := fun T =>
    ⟨⟨prod.lift (snd W T) (fst W T),
      prod.hom_ext (by simp) (by simp),
      CartesianMonoidalCategory.hom_ext _ _ (by simp [prod.lift_fst, prod.lift_snd])
        (by simp [prod.lift_fst, prod.lift_snd])⟩⟩
  have := iso X
  have := iso Y
  have h : prod.map f (𝟙 W) ≫ (lift prod.snd prod.fst : Y ⨯ W ⟶ W ⊗ Y) =
      (lift prod.snd prod.fst : X ⨯ W ⟶ W ⊗ X) ≫ W ◁ f :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hw : SSet.weakEquivalences
      (prod.map f (𝟙 W) ≫ (lift prod.snd prod.fst : Y ⨯ W ⟶ W ⊗ Y)) := by
    rw [h]
    exact weakEquivalences_comp (weakEquivalences_of_isIso _) (weakEquivalences_whiskerLeft W hf)
  have h' : prod.map f (𝟙 W) = (prod.map f (𝟙 W) ≫ (lift prod.snd prod.fst : Y ⨯ W ⟶ W ⊗ Y)) ≫
      inv (lift prod.snd prod.fst : Y ⨯ W ⟶ W ⊗ Y) := by
    simp
  rw [h']
  exact weakEquivalences_comp hw (weakEquivalences_of_isIso _)

theorem collapseLeft_comp_proj (l : ℕ) (j : Fin l) :
    collapseLeft l 1 ≫ proj l j = proj (l + 1) j.castSucc := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  rcases o with _ | i
  · rfl
  · induction i using Fin.addCases with
    | left a =>
      simp [collapseLeft, proj, ofPartial, Fin.ext_iff]
    | right b =>
      have hj := j.isLt
      simp [collapseLeft, proj, ofPartial, Fin.ext_iff]
      omega

theorem collapseRight_eq_proj (l : ℕ) : collapseRight l 1 = proj (l + 1) (Fin.last l) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  rcases o with _ | i
  · rfl
  · induction i using Fin.addCases with
    | left a =>
      have ha := a.isLt
      simp [collapseRight, proj, ofPartial, Fin.ext_iff]
      omega
    | right b =>
      simp [collapseRight, proj, ofPartial, Fin.ext_iff, Fin.fin_one_eq_zero b]

theorem proj_one_zero : proj 1 0 = 𝟙 (of 1) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  rcases o with _ | i
  · rfl
  · obtain rfl := Subsingleton.elim i 0
    rfl

theorem isIso_piLift_lastCases {C : Type*} [Category C] [HasFiniteProducts C] (A : C) (l : ℕ) :
    IsIso (Pi.lift fun i : Fin (l + 1) =>
      Fin.lastCases (motive := fun _ => (∏ᶜ fun _ : Fin l => A) ⨯ A ⟶ A) prod.snd
        (fun j => prod.fst ≫ Pi.π _ j) i) := by
  refine ⟨⟨prod.lift (Pi.lift fun j => Pi.π _ j.castSucc) (Pi.π _ (Fin.last l)), ?_, ?_⟩⟩
  · refine prod.hom_ext ?_ ?_
    · refine Pi.hom_ext _ _ fun j => ?_
      simp [prod.lift_fst]
    · simp [prod.lift_snd]
  · refine Pi.hom_ext _ _ fun i => ?_
    induction i using Fin.lastCases with
    | last => simp [prod.lift_snd]
    | cast j => simp [prod.lift_fst_assoc]

theorem segalMap_succ {C : Type*} [Category C] [HasFiniteProducts C] (X : GammaObject C)
    (l : ℕ) :
    X.segalMap (l + 1) =
      prod.lift (X.map (collapseLeft l 1)) (X.map (collapseRight l 1)) ≫
        prod.map (X.segalMap l) (𝟙 _) ≫
          Pi.lift fun i : Fin (l + 1) =>
            Fin.lastCases (motive := fun _ =>
              (∏ᶜ fun _ : Fin l => X.obj (of 1)) ⨯ X.obj (of 1) ⟶ X.obj (of 1)) prod.snd
              (fun j => prod.fst ≫ Pi.π _ j) i := by
  refine Pi.hom_ext _ _ fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp [GammaObject.segalMap, collapseRight_eq_proj, prod.lift_snd]
  | cast j =>
    simp [GammaObject.segalMap, ← collapseLeft_comp_proj, prod.lift_fst_assoc]

theorem weakEquivalences_segalMap {X : GammaObject SSet.{u}} (hX : X.IsSpecial) (l : ℕ) :
    SSet.weakEquivalences (X.segalMap l) := by
  induction l with
  | zero =>
    have e : (∏ᶜ fun _ : Fin 0 => X.obj (of 1)) ≅ Δ[0] :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := Pi.lift fun i => i.elim0
        hom_inv_id := Pi.hom_ext _ _ fun i => i.elim0
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have h : X.segalMap 0 = stdSimplex.isTerminalObj₀.from _ ≫ e.inv := by
      rw [Iso.eq_comp_inv]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]
    exact weakEquivalences_comp hX.2 (weakEquivalences_of_isIso _)
  | succ l ih =>
    have := isIso_piLift_lastCases (X.obj (of 1)) l
    rw [segalMap_succ]
    exact weakEquivalences_comp (hX.1 l 1)
      (weakEquivalences_comp (weakEquivalences_prodMap_id ih _) (weakEquivalences_of_isIso _))

theorem segalMap_one {X : GammaObject SSet.{u}} (hX : X.IsSpecial) :
    X.segalMap 1 ≫ Pi.π _ 0 = 𝟙 _ ∧ SSet.weakEquivalences (X.segalMap 1) :=
  ⟨by rw [GammaObject.segalMap, Pi.lift_π, proj_one_zero, X.map_id],
    weakEquivalences_segalMap hX 1⟩

theorem weakEquivalences_multiplicativeZigzag_fst {X : GammaObject SSet.{u}} (hX : X.IsSpecial)
    (l : ℕ) : SSet.weakEquivalences ((X.multiplicativeZigzag l).map WalkingSpan.Hom.fst) := by
  rw [GammaObject.multiplicativeZigzag, span_map_fst]
  exact weakEquivalences_segalMap hX l

end SpecialGammaSegalMap
