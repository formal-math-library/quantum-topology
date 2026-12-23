import Canon.Lyubashenko.Proofs.Bichrome.CircleCoupon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso

/-!
# The value of a word is natural in automorphisms of the colours

A family of automorphisms of the colours that is trivial on the coend conjugates the coupons of a
word without changing its value: the lowered ends are moved by the automorphisms, the contraction
of what is left is invariant under them, and the trace is cyclic.

## Main definitions

* `FieldTheoryResults.DGGPR.conjSlice`: a slice with its coupon conjugated by automorphisms of the colours.

## Main results

* `FieldTheoryResults.DGGPR.comp_zv`: the contraction of a word of events is invariant.
* `FieldTheoryResults.DGGPR.value_map_conjSlice`: the value of a word with conjugated coupons.
* `FieldTheoryResults.DGGPR.value_coupon_conj`: one coupon among coupons on untouched colours.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace FieldTheoryResults.DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (e : ∀ c : C, c ≅ c)

/-- A generator with its coupon conjugated by the automorphisms of the colours. -/
def conjGen : Generator C (Box C) → Generator C (Box C)
  | .coupon (s := s) (t := t) f =>
    .coupon (s := s) (t := t)
      (show Box C s t from (endsObjectMapIso e s).inv ≫ f ≫ (endsObjectMapIso e t).hom)
  | .crossing a b o => .crossing a b o
  | .cup a => .cup a
  | .cap a => .cap a

/-- A slice with its coupon conjugated by the automorphisms of the colours. -/
def conjSlice (x : Sl C) : Sl C := ⟨x.left, conjGen e x.gen, x.right⟩

@[simp]
theorem src_conjGen : ∀ g : Generator C (Box C), (conjGen e g).src = g.src
  | .coupon _ => rfl
  | .crossing _ _ _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl

@[simp]
theorem tgt_conjGen : ∀ g : Generator C (Box C), (conjGen e g).tgt = g.tgt
  | .coupon _ => rfl
  | .crossing _ _ _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl

theorem src_conjSlice (x : Sl C) : (conjSlice e x).src = x.src := by
  simp [Slice.src, conjSlice]

theorem tgt_conjSlice (x : Sl C) : (conjSlice e x).tgt = x.tgt := by
  simp [Slice.tgt, conjSlice]

theorem conjSlice_whisker (x : Sl C) (l r : List (TangleEnd C)) :
    conjSlice e (x.whisker l r) = (conjSlice e x).whisker l r := rfl

theorem isPath_map_conjSlice_iff : ∀ {W : List (Sl C)} {s t : List (TangleEnd C)},
    IsPath s (W.map (conjSlice e)) t ↔ IsPath s W t
  | [], _, _ => Iff.rfl
  | x :: W, s, t => by
    simp only [List.map_cons, IsPath, src_conjSlice, tgt_conjSlice, isPath_map_conjSlice_iff]

theorem conjSlice_cupsWord : ∀ s : List (TangleEnd C),
    (cupsWord (Coupon := Box C) s).map (conjSlice e) = cupsWord s
  | [] => rfl
  | a :: s => by
    have h := conjSlice_cupsWord s
    simp only [cupsWord, List.map_cons, List.map_map]
    refine congrArg₂ _ rfl ?_
    conv_rhs => rw [← h]
    simp [Function.comp_def, conjSlice_whisker]

theorem blockWord_conjGen (g : Generator C (Box C)) :
    blockWord (conjGen e g) = (blockWord g).map (conjSlice e) := by
  simp [blockWord, conjSlice_cupsWord, conjSlice]

theorem keep_conjGen (red : C → Prop) : ∀ g : Generator C (Box C),
    keep red (conjGen e g) = keep red g
  | .coupon _ => rfl
  | .crossing _ _ _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl

theorem low_conjSlice (red : C → Prop) (x : Sl C) :
    low red (conjSlice e x) =
      ⟨(low red x).ends, (low red x).vec.map (conjSlice e), (low red x).word⟩ := by
  rcases hk : keep red x.gen with _ | g
  · rw [low_of_keep_none hk, low_of_keep_none (x := conjSlice e x) (by simp [conjSlice,
      keep_conjGen, hk])]
    simp [conjSlice, block, blockWord_conjGen]
  · rw [low_of_keep hk, low_of_keep (x := conjSlice e x) (g := g) (by simp [conjSlice,
      keep_conjGen, hk])]
    simp [conjSlice]

/-- The normal form of a word with conjugated coupons. -/
theorem nf_map_conjSlice (red : C → Prop) : ∀ W : List (Sl C),
    nf red (W.map (conjSlice e)) =
      ⟨(nf red W).ends, (nf red W).vec.map (conjSlice e), (nf red W).word⟩
  | [] => rfl
  | x :: W => by
    simp [nf, nf_map_conjSlice red W, low_conjSlice, Normal.below, Function.comp_def,
      conjSlice_whisker]

section Fixed

variable {e}

/-- On untouched colours the automorphism of a line is the identity. -/
theorem endsObjectMapIso_hom_eq_id : ∀ {L : List (TangleEnd C)},
    (∀ a ∈ L, e a.1 = Iso.refl _) → (endsObjectMapIso e L).hom = 𝟙 (lineObj L)
  | [], _ => rfl
  | (c, b) :: L, h => by
    have hb : (endObjectMapIso e (c, b)).hom = 𝟙 _ := by
      cases b
      · show ((e c).inv)ᘁ = 𝟙 ((c : C)ᘁ)
        simp [h (c, false) List.mem_cons_self]
      · show (e c).hom = 𝟙 c
        simp [h (c, true) List.mem_cons_self]
    show (endObjectMapIso e (c, b)).hom ⊗ₘ (endsObjectMapIso e L).hom = _
    rw [hb, endsObjectMapIso_hom_eq_id fun a ha => h a (List.mem_cons_of_mem _ ha)]
    exact MonoidalCategory.id_tensorHom_id _ _

theorem endsObjectMapIso_inv_eq_id {L : List (TangleEnd C)} (h : ∀ a ∈ L, e a.1 = Iso.refl _) :
    (endsObjectMapIso e L).inv = 𝟙 (lineObj L) := by
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (endsObjectMapIso_hom_eq_id h).symm).trans (Iso.inv_hom_id _))

/-- A slice whose coupon meets untouched colours only is not changed. -/
theorem conjSlice_eq_self : ∀ {x : Sl C},
    (∀ s t (f : Box C s t), x.gen = .coupon f → ∀ a ∈ s ++ t, e a.1 = Iso.refl _) →
      conjSlice e x = x
  | ⟨l, .coupon (s := s) (t := t) f, r⟩, h => by
    have h' := h s t f rfl
    show Slice.mk l (.coupon _) r = Slice.mk l (.coupon _) r
    congr
    rw [endsObjectMapIso_hom_eq_id fun a ha => h' a (List.mem_append_right _ ha),
      endsObjectMapIso_inv_eq_id fun a ha => h' a (List.mem_append_left _ ha)]
    exact (Category.id_comp _).trans (Category.comp_id _)
  | ⟨_, .crossing _ _ _, _⟩, _ => rfl
  | ⟨_, .cup _, _⟩, _ => rfl
  | ⟨_, .cap _, _⟩, _ => rfl

end Fixed

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- A slice carries the automorphisms of its lines to those of the conjugated slice. -/
theorem eval_conjSlice (x : Sl C) :
    x.eval id boxMap ≫ (endsObjectMapIso e x.tgt).hom =
      (endsObjectMapIso e x.src).hom ≫
        eqToHom (congrArg lineObj (src_conjSlice e x).symm) ≫
          (conjSlice e x).eval id boxMap ≫
            eqToHom (congrArg lineObj (tgt_conjSlice e x)) := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon f =>
    refine Eq.trans (padEnds_natural e l r ?_)
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact (Iso.hom_inv_id_assoc (endsObjectMapIso e _) _).symm
  | crossing a b o =>
    exact (padEnds_natural e l r (rightUnitor_square (crossingMap_natural e a b o))).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  | cup a =>
    exact (padEnds_natural e l r (cup_square (cupMap_natural e a))).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  | cap a =>
    exact (padEnds_natural e l r (cap_square (capMap_natural e a))).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The ends of a word are moved by the automorphisms of the colours. -/
theorem evalPath_map_conjSlice : ∀ {W : List (Sl C)} {s t : List (TangleEnd C)}
    (h : IsPath s W t),
    evalPath id boxMap W h ≫ (endsObjectMapIso e t).hom =
      (endsObjectMapIso e s).hom ≫
        evalPath id boxMap (W.map (conjSlice e)) ((isPath_map_conjSlice_iff e).2 h)
  | [], s, t, h => by
    obtain rfl : s = t := h
    simp only [evalPath, List.map_nil, eqToHom_refl, Category.id_comp]
    exact (Category.comp_id _).symm
  | x :: W, _, t, ⟨rfl, h⟩ => by
    simp only [evalPath, List.map_cons, eqToHom_refl, Category.id_comp, Category.assoc,
      evalPath_map_conjSlice h]
    rw [← Category.assoc, eval_conjSlice]
    simp only [Category.assoc]
    refine congrArg (fun z => _ ≫ _ ≫ _ ≫ z) ?_
    have key : ∀ {L L' : List (TangleEnd C)} (q : L = L')
        (p : IsPath L (W.map (conjSlice e)) t) (p' : IsPath L' (W.map (conjSlice e)) t),
        eqToHom (congrArg lineObj q) ≫ evalPath id boxMap _ p' = evalPath id boxMap _ p := by
      rintro L _ rfl p p'
      simp
    exact key (tgt_conjSlice e x) _ _

/-- An untouched slice commutes with the automorphisms of its lines. -/
theorem eval_comm_of_conjSlice_eq {x : Sl C} (hx : conjSlice e x = x) :
    x.eval id boxMap ≫ (endsObjectMapIso e x.tgt).hom =
      (endsObjectMapIso e x.src).hom ≫ x.eval id boxMap := by
  have key : ∀ {y : Sl C}, y = x → ∀ (hs : y.src = x.src) (ht : y.tgt = x.tgt),
      eqToHom (congrArg lineObj hs.symm) ≫ y.eval id boxMap ≫ eqToHom (congrArg lineObj ht) =
        x.eval id boxMap := by
    rintro _ rfl hs ht
    simp
  exact (eval_conjSlice e x).trans (congrArg (_ ≫ ·) (key hx (src_conjSlice e x)
    (tgt_conjSlice e x)))

variable [HasZeroMorphisms C]

/-- Pulling an invariant family back along an untouched slice gives an invariant family. -/
theorem comp_pre {x : Sl C} (hx : conjSlice e x = x) {K : Val C}
    (hK : (endsObjectMapIso e x.tgt).hom ≫ K x.tgt = K x.tgt) (L : List (TangleEnd C)) :
    (endsObjectMapIso e L).hom ≫ pre x K L = pre x K L := by
  by_cases h : x.src = L
  · subst h
    have h' := eval_comm_of_conjSlice_eq e hx
    simp only [pre, dite_true, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← h', Category.assoc, hK]
  · simp [pre, h]

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

omit [HasZeroMorphisms C] in
/-- The passage of a pair to the dual tensor the colour is natural. -/
theorem pairIso_natural (X : C) : ∀ d : Bool,
    (endsObjectMapIso e (pairLine d X X)).hom ≫ (pairIso d X X).hom =
      (pairIso d X X).hom ≫ ((e X).invᘁ ⊗ₘ (e X).hom)
  | false => by
    show ((e X).invᘁ ⊗ₘ (e X).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (Xᘁ : C) ◁ (ρ_ X).hom =
      (Xᘁ : C) ◁ (ρ_ X).hom ≫ ((e X).invᘁ ⊗ₘ (e X).hom)
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      tensorHom_id, rightUnitor_naturality]
  | true => by
    show ((e X).hom ⊗ₘ (e X).invᘁ ⊗ₘ 𝟙 (𝟙_ C)) ≫ (X ◁ (ρ_ (Xᘁ : C)).hom ≫
        (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) =
      (X ◁ (ρ_ (Xᘁ : C)).hom ≫ (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ≫
        ((e X).invᘁ ⊗ₘ (e X).hom)
    simp only [Category.assoc, ← id_tensorHom, ← tensorHom_id]
    rw [← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.comp_id, tensorHom_id, rightUnitor_naturality, twist_naturality]

variable {e}

omit [HasZeroMorphisms C] in
/-- A leg of the coend is not changed. -/
theorem conjSlice_legS (hj : IsRightDualCoend F j) (hF : e F = Iso.refl F)
    (l r : List (TangleEnd C)) (d : Bool) (X : C) :
    conjSlice e (legS j l r d X) = legS j l r d X := by
  show Slice.mk l (.coupon _) r = Slice.mk l (.coupon _) r
  congr
  have htgt : (endsObjectMapIso e [(F, true)]).hom = 𝟙 _ :=
    endsObjectMapIso_hom_eq_id (by simp [hF])
  have hjX : ((e X).invᘁ ⊗ₘ (e X).hom) ≫ j X = j X := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← hj.dinatural (e X).hom,
      ← comp_whiskerRight_assoc, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
      id_whiskerRight, Category.id_comp]
  rw [htgt]
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
  rw [Iso.inv_comp_eq]
  show (pairIso d X X).hom ≫ j X ≫ (ρ_ F).inv =
    (endsObjectMapIso e (pairLine d X X)).hom ≫ (pairIso d X X).hom ≫ j X ≫ (ρ_ F).inv
  rw [reassoc_of% (pairIso_natural e X d), reassoc_of% hjX]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- An element of the coend is not changed. -/
theorem conjSlice_pointS (hF : e F = Iso.refl F) (l r : List (TangleEnd C)) :
    conjSlice e (pointS l r α) = pointS l r α := by
  refine conjSlice_eq_self fun s t f hf a ha => ?_
  obtain ⟨rfl, rfl⟩ : [] = s ∧ [(F, true)] = t :=
    ⟨congrArg Generator.src hf, congrArg Generator.tgt hf⟩
  obtain rfl : a = (F, true) := by simpa using ha
  exact hF

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem conjSlice_crossS (L : List (TangleEnd C)) (i : ℕ) (o : Bool) :
    conjSlice e (crossS L i o) = crossS L i o := rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem conjSlice_capS (L : List (TangleEnd C)) (i : ℕ) :
    conjSlice e (capS L i) = capS L i := rfl

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem conjSlice_cupS (L : List (TangleEnd C)) (i : ℕ) (a : TangleEnd C) :
    conjSlice e (cupS L i a) = cupS L i a := rfl

/-- **The contraction of a word of events is invariant** under automorphisms of the colours that
are trivial on the coend. -/
theorem comp_zv (hj : IsRightDualCoend F j) (hF : e F = Iso.refl F) :
    ∀ (w : List Ev) (L : List (TangleEnd C)),
      (endsObjectMapIso e L).hom ≫ zv j α w L = zv j α w L
  | [], L => by
    by_cases h : L = []
    · subst h
      exact Category.id_comp _
    · simp [zv, single, h]
  | .cross i o :: w, L => comp_pre e (conjSlice_crossS L i o) (comp_zv hj hF w _) L
  | .cap i :: w, L => comp_pre e (conjSlice_capS L i) (comp_zv hj hF w _) L
  | .cup i d :: w, L => by
    simp only [zv]
    split_ifs with hm
    · by_cases h : ∃ H, IsLift j (L.take i) (L.drop i) d (zv j α w) H
      · rw [closeV, dif_pos h]
        refine comp_pre e (conjSlice_pointS hF _ _) ?_ L
        simp only [pullW_nil]
        have hH := h.choose_spec
        let H' : Val C := fun M => (endsObjectMapIso e M).hom ≫ h.choose M
        refine IsLift.ext hj (H := H') (fun X => ?_) hH
        set x := legS j (L.take i) (L.drop i) d X
        have hx : x.eval id boxMap ≫ (endsObjectMapIso e x.tgt).hom =
            (endsObjectMapIso e x.src).hom ≫ x.eval id boxMap :=
          eval_comm_of_conjSlice_eq e (conjSlice_legS hj hF _ _ d X)
        refine (pullW_singleton_src x H').trans ?_
        show x.eval id boxMap ≫ (endsObjectMapIso e x.tgt).hom ≫ h.choose x.tgt = _
        rw [reassoc_of% hx, ← pullW_singleton_src x h.choose]
        exact (congrArg (_ ≫ ·) (hH X)).trans (comp_zv hj hF w _)
      · rw [closeV, dif_neg h]
        exact comp_zero
    · exact comp_pre e (conjSlice_cupS L i _) (comp_zv hj hF w _) L

variable {red : C → Prop} {I : ObjectProperty C} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- **Conjugated coupons give the same value.** -/
theorem value_map_conjSlice (hj : IsRightDualCoend F j) (hF : e F = Iso.refl F)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f)) (W : List (Sl C)) :
    value j α red t (W.map (conjSlice e)) = value j α red t W := by
  have gen : ∀ N : Normal C (Box C),
      N = ⟨(nf red W).ends, (nf red W).vec.map (conjSlice e), (nf red W).word⟩ →
      ∀ (p : IsPath [] N.vec N.ends) (q : I (lineObj N.ends))
        (p' : IsPath [] (nf red W).vec (nf red W).ends) (q' : I (lineObj (nf red W).ends)),
        t ⟨_, q⟩ (zv j α (evs N.word) N.ends ≫ evalPath id boxMap N.vec p) =
          t ⟨_, q'⟩ (zv j α (evs (nf red W).word) (nf red W).ends ≫
            evalPath id boxMap (nf red W).vec p') := by
    rintro _ rfl p q p' q'
    have h := evalPath_map_conjSlice e p'
    have h' : evalPath id boxMap (nf red W).vec p' ≫
        (endsObjectMapIso e (nf red W).ends).hom =
          evalPath id boxMap ((nf red W).vec.map (conjSlice e)) p :=
      h.trans (Category.id_comp _)
    refine Eq.trans (congrArg (fun f => t ⟨_, q⟩ (_ ≫ f)) h'.symm) ?_
    refine Eq.trans (congrArg (t _) (Category.assoc _ _ _).symm) ?_
    refine (ht ⟨_, q⟩ ⟨_, q'⟩ _ _).trans ?_
    exact congrArg (t _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (comp_zv hj hF _ _)))
  have hn := nf_map_conjSlice e red W
  unfold value
  by_cases h : IsPath [] (nf red W).vec (nf red W).ends ∧ I (lineObj (nf red W).ends)
  · rw [dif_pos h, dif_pos (by rw [hn]; exact ⟨(isPath_map_conjSlice_iff e).2 h.1, h.2⟩)]
    exact gen _ hn _ _ _ _
  · rw [dif_neg h, dif_neg]
    rw [hn]
    exact fun h' => h ⟨(isPath_map_conjSlice_iff e).1 h'.1, h'.2⟩

/-- A coupon may be conjugated when the other coupons meet untouched colours only. -/
theorem value_coupon_conj (hj : IsRightDualCoend F j) (hF : e F = Iso.refl F)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {b a : List (Sl C)} {l r : List (TangleEnd C)} {s u : List (TangleEnd C)}
    (hba : ∀ x ∈ b ++ a, ∀ s' t' (f : Box C s' t'), x.gen = .coupon f →
      ∀ z ∈ s' ++ t', e z.1 = Iso.refl _)
    (f : Box C s u) :
    value j α red t (b ++ ⟨l, .coupon
        (show Box C s u from (endsObjectMapIso e s).inv ≫ f ≫ (endsObjectMapIso e u).hom), r⟩ ::
          a) =
      value j α red t (b ++ ⟨l, .coupon f, r⟩ :: a) := by
  refine Eq.trans (congrArg _ ?_) (value_map_conjSlice hj hF ht _)
  rw [List.map_append, List.map_cons]
  have hb : b.map (conjSlice e) = b := (List.map_congr_left fun x hx =>
    conjSlice_eq_self (hba x (List.mem_append_left _ hx))).trans (List.map_id' b)
  have ha : a.map (conjSlice e) = a := (List.map_congr_left fun x hx =>
    conjSlice_eq_self (hba x (List.mem_append_right _ hx))).trans (List.map_id' a)
  rw [hb, ha]
  rfl

end FieldTheoryResults.DGGPR
