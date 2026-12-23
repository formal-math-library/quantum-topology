import Canon.DGGPR.StateSpace.Proofs.Words.OneStrand
import Canon.DGGPR.StateSpace.Proofs.Words.OpenedValue
import Canon.Lyubashenko.Proofs.Bichrome.RedLoops

/-!
# Red loops beside readable coupons may be reversed

Loops of a red colour are added to a closed graph with readable coupons. With a placeholder colour
for the loops to be reversed, the plain words of the two graphs come from one plain word, and have
one value.

## Main results

* `DGGPR.exists_isOpened_redirect`: the plain words of a recoloured and of a reversed word.
* `DGGPR.openedValue_redLoops_reverse`: **red loops may be run backwards**.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Canon.Skein Canon.Skein.RibbonLevel
open Lyubashenko.Contraction Lyubashenko.Bichrome
open scoped Manifold ContDiff

noncomputable section

namespace DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [HasZeroMorphisms C]

/-- A coupon with fixed ends is fixed. -/
theorem mapEnds_coupon_of_fixed {f : TangleEnd C → TangleEnd C} {s t : List (TangleEnd C)}
    (box : Box C s t) (h : ∀ a ∈ s ++ t, f a = a) :
    (⟨_, _, castBox f box⟩ : CouponLabel C (CouponColour C)) = ⟨s, t, box⟩ :=
  CouponLabel.mk_castBox f ⟨s, t, box⟩
    ((List.map_congr_left fun a ha => h a (List.mem_append_left _ ha)).trans (List.map_id' _))
    ((List.map_congr_left fun a ha => h a (List.mem_append_right _ ha)).trans (List.map_id' _))

/-- A word with fixed ends is fixed. -/
theorem map_mapEnds_of_fixed {f : TangleEnd C → TangleEnd C} {u : List (Sl C)}
    (h : ∀ x ∈ u, ∀ a ∈ x.src ++ x.tgt, f a = a) :
    u.map (Slice.mapEnds f (castBox f)) = u := by
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' _)
  obtain ⟨l, y, r⟩ := x
  have h' := h _ hx
  have fixed : ∀ m : List (TangleEnd C), (∀ a ∈ m, f a = a) → m.map f = m := fun m hm =>
    (List.map_congr_left hm).trans (List.map_id' m)
  have hl : l.map f = l := fixed l fun a ha => h' a (by simp [Slice.src, ha])
  have hr : r.map f = r := fixed r fun a ha => h' a (by simp [Slice.src, ha])
  have hy : y.mapEnds f (castBox f) = y := by
    cases y with
    | coupon box =>
      exact congrArg (fun a : CouponLabel C (CouponColour C) =>
        (Generator.coupon a.box : Generator C (Box C))) (mapEnds_coupon_of_fixed box fun a ha =>
          h' a (by
            rcases List.mem_append.1 ha with ha | ha
            · simp [Slice.src, Generator.src, ha]
            · simp [Slice.tgt, Generator.tgt, ha]))
    | crossing a b o =>
      simp [Generator.mapEnds, h' a (by simp [Slice.src, Generator.src]),
        h' b (by simp [Slice.src, Generator.src])]
    | cup a => simp [Generator.mapEnds, h' a (by simp [Slice.tgt, Generator.tgt])]
    | cap a => simp [Generator.mapEnds, h' a (by simp [Slice.src, Generator.src])]
  simp [Slice.mapEnds, hl, hr, hy]

/-- The coupons of a word whose coupons are fixed stay. -/
theorem forall_coupon_map {f : TangleEnd C → TangleEnd C} {w : List (Sl C)}
    {P : CouponLabel C (CouponColour C) → Prop}
    (hf : ∀ x ∈ w, ∀ s t (box : Box C s t), x.gen = .coupon box → ∀ a ∈ s ++ t, f a = a)
    (h : ∀ x ∈ w, ∀ s t (box : Box C s t), x.gen = .coupon box → P ⟨s, t, box⟩) :
    ∀ x ∈ w.map (Slice.mapEnds f (castBox f)), ∀ s t (box : Box C s t), x.gen = .coupon box →
      P ⟨s, t, box⟩ := by
  intro x hx s t box e
  obtain ⟨⟨l, y, r⟩, hy, rfl⟩ := List.mem_map.1 hx
  cases y with
  | coupon b =>
    cases e
    exact mapEnds_coupon_of_fixed b (hf _ hy _ _ b rfl) ▸ h _ hy _ _ b rfl
  | _ => cases e

omit [HasZeroMorphisms C] in
/-- Isotopic graphs have the same coupons. -/
theorem forall_label_iff_of_isIsotopic {P : CouponLabel C (CouponColour C) → Prop}
    {G G' : ClosedGraph C} (h : G.IsIsotopic G') :
    (∀ i, P (G.1.label i)) ↔ ∀ i, P (G'.1.label i) := by
  induction h with
  | rel T T' h =>
    obtain ⟨_, _, _, -, -, -, -, -, -, -, eL, eE, eC, -, -, hC, -⟩ := h
    exact eC.forall_congr fun {c} => by rw [hC]
  | refl T => exact Iff.rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

variable {J : ∀ ⦃s t : List (TangleEnd C)⦄, Box C s t → List (TangleEnd C) → List (Sl C)}

/-- The plain word made beside a fixed strand of a word with fixed coupons, with new ends. -/
theorem map_openedWord_of_fixed {f : TangleEnd C → TangleEnd C}
    (hf : ∀ a, f a.flip = (f a).flip) {c : TangleEnd C} (hc : f c = c) {b a : List (Sl C)}
    (hw : ∀ x ∈ b ++ a, ∀ s t (box : Box C s t), x.gen = .coupon box →
      (∀ a ∈ s ++ t, f a = a) ∧ ∀ y ∈ J box [c], ∀ a ∈ y.src ++ y.tgt, f a = a)
    (M K : List (TangleEnd C)) :
    (openedWord J c M K b a).map (Slice.mapEnds f (castBox f)) =
      openedWord J c (M.map f) (K.map f) (b.map (Slice.mapEnds f (castBox f)))
        (a.map (Slice.mapEnds f (castBox f))) :=
  map_openedWord (g := fun {s t} (box : Box C s t) => castBox f box) hf hc
    (fun x hx s t box e => (congrArg (fun l : CouponLabel C (CouponColour C) => J l.box [c])
      (mapEnds_coupon_of_fixed box (hw x hx s t box e).1)).trans
        (map_mapEnds_of_fixed (hw x hx s t box e).2).symm) M K

variable [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {hj : IsRightDualCoend F j} {α : 𝟙_ C ⟶ F}
  {red : C → Prop} {I : ObjectProperty C} {hI : ModifiedTrace.IsIdeal I} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  {ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f)}

/-- **The plain words of a recoloured and of a reversed word have one value**: the colours that
change are on no coupon. -/
theorem exists_isOpened_redirect (hα : IsReversalFixed j α) {g : C → C} {σ : C → Bool}
    (hg : ∀ X, ¬ red (g X) → g X = X ∧ σ X = false) {w : List (Sl C)} (hp : IsPath [] w [])
    (hw : IsReadable J (valueExchange hj α red hI ht) w) {X : C} (hX : ¬ red X ∧ I X)
    (hgX : g X = X ∧ σ X = false) (ho : Occurs X w)
    (hfix : ∀ x ∈ w, ∀ s t (box : Box C s t), x.gen = .coupon box →
      (∀ a ∈ s ++ t, g a.1 = a.1 ∧ σ a.1 = false) ∧
        ∀ d, ∀ y ∈ J box [(X, d)], ∀ a ∈ y.src ++ y.tgt, g a.1 = a.1 ∧ σ a.1 = false) :
    ∃ Z Z', IsOpened J (valueExchange hj α red hI ht)
        (w.map (redirectSlice g fun _ => false)) Z ∧
      IsOpened J (valueExchange hj α red hI ht)
        ((w.map (redirectSlice _root_.id σ)).map (redirectSlice g fun _ => false)) Z' ∧
      value j α red t Z = value j α red t Z' := by
  obtain ⟨x, hx, c, hc, rfl⟩ := ho
  obtain ⟨b, a, rfl⟩ := List.append_of_mem hx
  obtain ⟨m, hb, hxm, ha⟩ := isPath_append_iff.1 hp
  obtain ⟨M, K, hMK⟩ := List.append_of_mem hc
  have e : b ++ x :: a = (b ++ [x]) ++ a := by simp
  have hb' : IsPath [] (b ++ [x]) (M ++ c :: K) := hb.append ⟨hxm, hMK⟩
  rw [hMK] at ha
  rw [e] at hw hfix hp ⊢
  generalize b ++ [x] = b at *
  -- the coupons that may occur
  let fixed : TangleEnd C → Prop := fun a => g a.1 = a.1 ∧ σ a.1 = false
  let P : CouponLabel C (CouponColour C) → Prop := fun l =>
    (∀ a ∈ l.bottom ++ l.top, fixed a) ∧ (∀ y ∈ J l.box [c], ∀ a ∈ y.src ++ y.tgt, fixed a) ∧
      IsFamily (valueExchange hj α red hI ht) l.bottom l.top (J l.box)
  have hP : ∀ x ∈ b ++ a, ∀ s t (box : Box C s t), x.gen = .coupon box → P ⟨s, t, box⟩ :=
    fun x hx s t box h => ⟨(hfix x hx s t box h).1, (hfix x hx s t box h).2 c.2, hw x hx s t box h⟩
  have step : ∀ {f : TangleEnd C → TangleEnd C} {u v : List (Sl C)} {M K : List (TangleEnd C)},
      (∀ a, f a.flip = (f a).flip) → (∀ a, fixed a → f a = a) →
      IsPath [] u (M ++ c :: K) → IsPath (M ++ c :: K) v [] →
      (∀ x ∈ u ++ v, ∀ s t (box : Box C s t), x.gen = .coupon box → P ⟨s, t, box⟩) →
      IsPath [] (u.map (Slice.mapEnds f (castBox f))) (M.map f ++ c :: K.map f) ∧
      IsPath (M.map f ++ c :: K.map f) (v.map (Slice.mapEnds f (castBox f))) [] ∧
      (∀ x ∈ u.map (Slice.mapEnds f (castBox f)) ++ v.map (Slice.mapEnds f (castBox f)),
        ∀ s t (box : Box C s t), x.gen = .coupon box → P ⟨s, t, box⟩) ∧
      (openedWord J c M K u v).map (Slice.mapEnds f (castBox f)) =
        openedWord J c (M.map f) (K.map f) (u.map (Slice.mapEnds f (castBox f)))
          (v.map (Slice.mapEnds f (castBox f))) := by
    intro f u v M K hf hfix hu hv h
    have hc : f c = c := hfix c hgX
    refine ⟨by simpa [hc] using hu.mapEnds f (castBox f) hf,
      by simpa [hc] using hv.mapEnds f (castBox f) hf, ?_, map_openedWord_of_fixed hf hc
        (fun x hx s t box e => ⟨fun a ha => hfix a ((h x hx s t box e).1 a ha), fun y hy a ha =>
          hfix a ((h x hx s t box e).2.1 y hy a ha)⟩) M K⟩
    rw [← List.map_append]
    exact forall_coupon_map (fun x hx s t box e a ha => hfix a ((h x hx s t box e).1 a ha)) h
  have opened : ∀ {u v : List (Sl C)} {M K : List (TangleEnd C)}, IsPath [] u (M ++ c :: K) →
      IsPath (M ++ c :: K) v [] →
      (∀ x ∈ u ++ v, ∀ s t (box : Box C s t), x.gen = .coupon box → P ⟨s, t, box⟩) →
      IsOpened J (valueExchange hj α red hI ht) (u ++ v) (openedWord J c M K u v) :=
    fun hu hv h => isOpened_openedWord hX hu hv fun x hx s t box e => (h x hx s t box e).2.2
  obtain ⟨b₁, a₁, P₁, e₁⟩ := step (f := redirectEnd g fun _ => false) (redirectEnd_flip _ _)
    (fun a ha => by simp [redirectEnd, ha.1]) hb' ha hP
  obtain ⟨b₂, a₂, P₂, e₂⟩ := step (f := redirectEnd _root_.id σ) (redirectEnd_flip _ _)
    (fun a ha => by simp [redirectEnd, ha.2]) hb' ha hP
  obtain ⟨b₃, a₃, P₃, e₃⟩ := step (f := redirectEnd g fun _ => false) (redirectEnd_flip _ _)
    (fun a ha => by simp [redirectEnd, ha.1]) b₂ a₂ P₂
  have o₁ := opened b₁ a₁ P₁
  have o₂ := opened b₃ a₃ P₃
  rw [← e₁, ← List.map_append] at o₁
  rw [← e₃, ← e₂, ← List.map_append, ← List.map_append] at o₂
  refine ⟨_, _, o₁, o₂, ?_⟩
  -- the values
  have hpath : IsPath [] (openedWord J c M K b a) [] := by
    obtain ⟨_, _, _, _, _, -, -, -, -, h, h', e⟩ := opened hb' ha hP
    exact e ▸ h.plain.path.append h'.plain.path
  have hsep : IsSeparated (fun X => red (g X)) (openedWord J c M K b a) :=
    isSeparated_iff.2 <| couponsBlue_openedWord (fun x hx s t box h y hy s' t' box' h' a ha => by
      have hblue := ((hP x hx s t box h).2.2.plain ⟨c, by simp, hX⟩).blue y hy s' t' box' h' a ha
      have : a ∈ y.src ++ y.tgt := by
        rcases List.mem_append.1 ha with ha | ha
        · simp [Slice.src, h', Generator.src, ha]
        · simp [Slice.tgt, h', Generator.tgt, ha]
      rwa [((hP x hx s t box h).2.1 y hy a this).1]) M K
  have hb₀ : ∀ X, ¬ red (g X) → _root_.id X = X ∧ σ X = false := fun X h => ⟨rfl, (hg X h).2⟩
  have hb₁ : ∀ X, ¬ red (g X) → g X = X ∧ (fun _ : C => false) X = false :=
    fun X h => ⟨(hg X h).1, rfl⟩
  have hrev := isSeparated_redirect (red := fun X => red (g X)) hb₀ hsep
  have hpath' := hpath.mapEnds (redirectEnd _root_.id σ) (castBox _) (redirectEnd_flip _ _)
  exact (value_redirect hj hα hb₁ hpath hsep).trans
    ((value_redirect hj hα hb₁ hpath' hrev).trans (value_redirect hj hα hb₀ hpath hsep)).symm

/-- **Red loops beside readable coupons may be run backwards.** -/
theorem openedValue_redLoops_reverse [Infinite C] (hα : IsReversalFixed j α) {G : ClosedGraph C}
    (hG : IsReadableGraph J (valueExchange hj α red hI ht) G) {ρ : C} (hρ : red ρ)
    (L : SpatialFramedLink) (s : Fin L.numComponents → Bool)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image) :
    openedValue hj α red hI ht J
        (RibbonValue.withLoops G (L.reverseComponents s).toFramedLink (fun _ => ρ) hd') =
      openedValue hj α red hI ht J (RibbonValue.withLoops G L.toFramedLink (fun _ => ρ) hd) := by
  classical
  obtain ⟨e, he⟩ := hG.2
  -- a colour for the loops to be reversed
  let colours : List (Sl C) → Set C := fun u => {X | X ∈ (u.flatMap fun y => y.src ++ y.tgt).map Prod.fst}
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' ∉ {ρ} ∪ Set.range G.1.strandColour ∪
      ⋃ i, ⋃ d : Bool, colours (J (G.1.label i).box [(G.1.strandColour e, d)]) := by
    refine Set.Finite.exists_notMem (((Set.finite_singleton ρ).union (Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun d => List.finite_toSet _))
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Set.mem_iUnion, not_or,
    not_exists] at hρ'
  obtain ⟨⟨hne, hcol⟩, hJ⟩ := hρ'
  let g : C → C := fun X => if X = ρ' then ρ else X
  let σ : C → Bool := fun X => decide (X = ρ')
  let c : Fin L.numComponents → C := fun i => bif s i then ρ' else ρ
  have hfix : ∀ X, X ≠ ρ' → g X = X ∧ σ X = false := fun X h => ⟨if_neg h, decide_eq_false h⟩
  have hg : ∀ X, ¬ red (g X) → g X = X ∧ σ X = false := fun X hX => hfix X fun h =>
    hX (by simpa [g, h] using hρ)
  have hc : (fun i => g (c i)) = fun _ => ρ :=
    funext fun i => by cases h : s i <;> simp [g, c, h]
  have hs : (fun i => σ (c i)) = s :=
    funext fun i => by cases h : s i <;> simp [σ, c, h, Ne.symm hne]
  -- a drawing with the placeholder colour
  have hW := hG.withLoops L.toFramedLink c hd
  obtain ⟨G', d, hiso, hdraw⟩ :=
    exists_isIsotopic_isDrawing (RibbonValue.withLoops G L.toFramedLink c hd)
  let P : CouponLabel C (CouponColour C) → Prop := fun l => (∀ a ∈ l.bottom ++ l.top, a.1 ≠ ρ') ∧
    ∀ d, ∀ y ∈ J l.box [(G.1.strandColour e, d)], ∀ a ∈ y.src ++ y.tgt, a.1 ≠ ρ'
  have hP₀ : ∀ i, P (G.1.label i) := fun i => by
    refine ⟨fun a ha => ?_, fun d y hy a ha h => hJ i d ?_⟩
    · obtain ⟨b, hb⟩ := G.1.exists_edgeColour_eq i ha
      exact hb ▸ hcol (.inr b)
    · exact List.mem_map.2 ⟨a, List.mem_flatMap.2 ⟨y, hy, ha⟩, h⟩
  have hP : ∀ i, P (G'.1.label i) := (forall_label_iff_of_isIsotopic hiso).1 fun i => by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i
    · exact i.elim0
    · have h : (RibbonValue.withLoops G L.toFramedLink c hd).1.label (finSumFinEquiv (.inr i)) =
          G.1.label i := by
        simp [RibbonValue.withLoops, EmbeddedRibbonGraph.union]
      exact h ▸ hP₀ i
  have hedge : ∀ i, σ (G'.1.edgeColour i) = false := fun i => by
    obtain ⟨eL, eE, hcol'⟩ := hiso.exists_strandEquiv
    obtain ⟨m, rfl⟩ := eE.surjective i
    rw [show G'.1.edgeColour (eE m) =
        (RibbonValue.withLoops G L.toFramedLink c hd).1.edgeColour m from hcol' (.inr m)]
    show σ (Sum.elim (fun i => i.elim0) G.1.edgeColour (finSumFinEquiv.symm m)) = false
    rcases finSumFinEquiv.symm m with l | l
    · exact l.elim0
    · exact (hfix _ (hcol (.inr l))).2
  have hlab : ∀ m, (⟨_, _, castBox (redirectEnd _root_.id σ) (G'.1.label m).box⟩ :
      CouponLabel C (CouponColour C)) = G'.1.label m := fun m =>
    mapEnds_coupon_of_fixed _ fun a ha => by simp [redirectEnd, (hfix _ ((hP m).1 a ha)).2]
  have ho : Occurs (G.1.strandColour e) d.slices := by
    obtain ⟨e₁, he₁⟩ : ∃ e₁, (RibbonValue.withLoops G L.toFramedLink c hd).1.strandColour e₁ =
        G.1.strandColour e := by
      rcases e with i | i
      · exact ⟨.inl (Fin.natAdd _ i), by
          simp [RibbonValue.withLoops, EmbeddedRibbonGraph.union,
            EmbeddedRibbonGraph.strandColour]⟩
      · exact ⟨.inr (Fin.natAdd _ i), by
          simp [RibbonValue.withLoops, EmbeddedRibbonGraph.union,
            EmbeddedRibbonGraph.strandColour]⟩
    obtain ⟨eL, eE, hcol'⟩ := hiso.exists_strandEquiv
    obtain ⟨x, hx, a, ha, hae⟩ := exists_end_of_isDrawing hdraw (Equiv.sumCongr eL eE e₁)
    exact he₁ ▸ hcol' e₁ ▸ hae ▸ occurs_of_mem d.isPath hx ha
  -- the plain words of the two graphs
  obtain ⟨Z, Z', hZ, hZ', hval⟩ := exists_isOpened_redirect (hj := hj) (hI := hI) (ht := ht)
    (J := J) hα hg d.isPath ((hW.of_isIsotopic hiso).isReadable hdraw) he
    (hfix _ (hcol e)) ho fun x hx s t box h => by
      have := hdraw.forall_couponLabel P hP x hx box h
      exact ⟨fun a ha => hfix _ (this.1 a ha), fun d y hy a ha => hfix _ (this.2 d y hy a ha)⟩
  have slices : ∀ d : ClosedRibbonGraphDiagram C, (d.mapColours g (substituteBox g)).slices =
      d.slices.map (redirectSlice g fun _ => false) := fun d =>
    List.map_congr_left fun x _ => (Slice.mapColours_eq_mapEnds x).trans
      (congrArg (fun T => x.mapEnds T (castBox T))
        (funext fun a => by simp [redirectEnd, Prod.map]))
  have recolour : ∀ (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c : Fin K.numComponents → C)
      (h : Disjoint K.image G.1.image) (H : ClosedGraph C) (d : ClosedRibbonGraphDiagram C),
      (RibbonValue.withLoops G K c h).IsIsotopic H → IsDrawing (RibbonPicture.ofGraph H.1) d →
      ∀ Z, IsOpened J (valueExchange hj α red hI ht)
        (d.slices.map (redirectSlice g fun _ => false)) Z → (fun i => g (c i)) = (fun _ => ρ) →
      openedValue hj α red hI ht J (RibbonValue.withLoops G K (fun _ => ρ) h) =
        value j α red t Z := by
    intro K c h H d hiso hd Z hZ hc
    rw [← hc]
    refine openedValue_eq (hG.withLoops K _ h) (.trans _ _ _ (.symm _ _
      (substitute_withLoops_isIsotopic G K c g (fun e => (hfix _ (hcol e)).1) h))
      (hiso.substitute (f := g) (g := substituteBox g))) (d := d.mapColours g (substituteBox g))
      ?_ ?_
    · rw [RibbonPicture.ofGraph_substitute]
      exact hd.mapColours
    · rw [slices]
      exact hZ
  have hrev : ∀ s' (h : Disjoint (L.reverseComponents s').toFramedLink.image G.1.image), s' = s →
      ((RibbonValue.withLoops G L.toFramedLink c hd).reverseLoops σ).IsIsotopic
        (RibbonValue.withLoops G (L.reverseComponents s').toFramedLink c h) →
      ((RibbonValue.withLoops G L.toFramedLink c hd).reverseLoops σ).IsIsotopic
        (RibbonValue.withLoops G (L.reverseComponents s).toFramedLink c hd') := by
    rintro _ _ rfl h
    exact h
  have hiso' := hrev _ (by rw [hs]; exact hd') hs (withLoops_reverseComponents_isIsotopic G L σ c
    (fun e => (hfix _ (hcol e)).2) hd _)
  rw [recolour L.toFramedLink c hd G' d hiso hdraw Z hZ hc, hval]
  exact recolour (L.reverseComponents s).toFramedLink c hd' (G'.reverseLoops σ) _
    (.trans _ _ _ (.symm _ _ hiso') (hiso.reverseLoops σ))
    (hdraw.reverseLoops σ hedge (castBox _) hlab) Z' hZ' hc

end DGGPR

end
