/-
Surfaces beside the product on further curves.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SmoothingRenaming

/-!
# Surfaces beside a product

A surface from `S` to `T`, set beside the product on a smoothing `W`, is a surface from `S` and `W`
together to `T` and `W` together.  This respects gluing, products and the local relations, so it
acts on the morphisms of the disoriented cobordism category.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSurface.beside`;
* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_beside_comp`;
* `ClarkMorrisonWalker.besideMap`, `besideMap_comp`, `besideMap_mem_relationSpan`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum Function Relation

/-- Quotients along a bijection under which each generating pair goes to one, either way round. -/
theorem natCard_quot_equiv {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (e : α ≃ β)
    (h₁ : ∀ a a', r a a' → s (e a) (e a') ∨ s (e a') (e a))
    (h₂ : ∀ a a', s (e a) (e a') → r a a' ∨ r a' a) : Nat.card (Quot r) = Nat.card (Quot s) :=
  Nat.card_congr
    { toFun := Quot.lift (Quot.mk s ∘ e) fun a a' h =>
        (h₁ a a' h).elim Quot.sound fun h => (Quot.sound h).symm
      invFun := Quot.lift (Quot.mk r ∘ e.symm) fun b b' h =>
        (h₂ (e.symm b) (e.symm b') (by simpa using h)).elim Quot.sound fun h => (Quot.sound h).symm
      left_inv := Quot.ind fun a => congrArg (Quot.mk r) (e.symm_apply_apply a)
      right_inv := Quot.ind fun b => congrArg (Quot.mk s) (e.apply_symm_apply b) }

/-- A fibre sum over no point. -/
theorem fiberSum_of_forall_ne {α β M : Type*} [AddCommMonoid M] (e : α → M) (φ : α → β) (c : β)
    (h : ∀ a, φ a ≠ c) : fiberSum e φ c = 0 := by
  simp [fiberSum, h]

/-- A fibre sum into one summand of a disjoint union. -/
theorem fiberSum_comp_injective {α β γ M : Type*} [AddCommMonoid M] (e : α → M) (φ : α → β)
    {ψ : β → γ} (hψ : Injective ψ) (c : β) :
    fiberSum e (ψ ∘ φ) (ψ c) = fiberSum e φ c := by
  classical
  unfold fiberSum
  exact finsum_congr fun a => if_congr hψ.eq_iff rfl rfl

namespace DisorientedSurface

variable {S T U M : DisorientedSmoothing} (W : DisorientedSmoothing)

variable (S T) in
/-- A mark at the ends of a surface beside a product is one of either. -/
def besideMark : EndMark (S.disjointUnion W) (T.disjointUnion W) ≃ EndMark S T ⊕ EndMark W W :=
  ((Equiv.sumSumSumComm _ _ _ _).sumCongr (Equiv.sumSumSumComm _ _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)

variable (S T) in
/-- A piece of boundary of a surface beside a product is one of either. -/
def besidePiece (Z : Type) :
    BoundaryPiece (S.disjointUnion W) (T.disjointUnion W) (Z ⊕ W.Mark) ≃
      BoundaryPiece S T Z ⊕ BoundaryPiece W W W.Mark where
  toFun
    | inl (inl c) => inl (inl c)
    | inl (inr c) => inr (inl c)
    | inr (inl (inl c)) => inl (inr (inl c))
    | inr (inl (inr c)) => inr (inr (inl c))
    | inr (inr (inl z, b)) => inl (inr (inr (z, b)))
    | inr (inr (inr z, b)) => inr (inr (inr (z, b)))
  invFun
    | inl (inl c) => inl (inl c)
    | inl (inr (inl c)) => inr (inl (inl c))
    | inl (inr (inr (z, b))) => inr (inr (inl z, b))
    | inr (inl c) => inl (inr c)
    | inr (inr (inl c)) => inr (inl (inr c))
    | inr (inr (inr (z, b))) => inr (inr (inr z, b))
  left_inv := by rintro ((c | c) | (c | c) | ⟨z | z, b⟩) <;> rfl
  right_inv := by rintro ((c | c | ⟨z, b⟩) | (c | c | ⟨z, b⟩)) <;> rfl

variable (Y : DisorientedSurface S T)

/-- The seam at a mark of a surface beside a product. -/
def besideSeamAt (m : EndMark (S.disjointUnion W) (T.disjointUnion W)) : Y.Seam ⊕ W.Mark :=
  Sum.map Y.seamOf (Sum.elim id id) (besideMark S T W m)

/-- The steps along intervals are those of the surface and those of the product. -/
theorem intervalStep_beside
    (p q : BoundaryPiece (S.disjointUnion W) (T.disjointUnion W) (Y.Seam ⊕ W.Mark)) :
    IntervalStep (Y.besideSeamAt W) p q ↔
      LiftRel (IntervalStep Y.seamOf) (IntervalStep (Sum.elim id id))
        (besidePiece S T W Y.Seam p) (besidePiece S T W Y.Seam q) := by
  constructor
  · rintro (⟨⟨s | s, b⟩, rfl, rfl⟩ | ⟨⟨s | s, b⟩, rfl, rfl⟩)
    · exact .inl (.inl ⟨(s, b), rfl, rfl⟩)
    · exact .inr (.inl ⟨(s, b), rfl, rfl⟩)
    · exact .inl (.inr ⟨(s, b), rfl, rfl⟩)
    · exact .inr (.inr ⟨(s, b), rfl, rfl⟩)
  · generalize hp' : besidePiece S T W Y.Seam p = p'
    generalize hq' : besidePiece S T W Y.Seam q = q'
    obtain rfl := (Equiv.eq_symm_apply _).2 hp'
    obtain rfl := (Equiv.eq_symm_apply _).2 hq'
    rintro (⟨h⟩ | ⟨h⟩) <;> rcases h with ⟨⟨s, b⟩, rfl, rfl⟩ | ⟨⟨s, b⟩, rfl, rfl⟩
    · exact .inl ⟨(inl s, b), rfl, rfl⟩
    · exact .inr ⟨(inl s, b), rfl, rfl⟩
    · exact .inl ⟨(inr s, b), rfl, rfl⟩
    · exact .inr ⟨(inr s, b), rfl, rfl⟩

/-- A surface beside the product on `W`. -/
def beside : DisorientedSurface (S.disjointUnion W) (T.disjointUnion W) where
  Seam := Y.Seam ⊕ W.Mark
  Region := Y.Region ⊕ (W.Circle ⊕ W.Source × Bool)
  seamOf := Y.besideSeamAt W
  regionOf := Sum.map Y.regionOf (productRegionOf W) ∘ besidePiece S T W Y.Seam
  regionOf_step p q h := by
    show Sum.map _ _ (besidePiece S T W Y.Seam p) = Sum.map _ _ (besidePiece S T W Y.Seam q)
    have h' := (Y.intervalStep_beside W p q).1 h
    revert h'
    generalize besidePiece S T W Y.Seam p = p'
    generalize besidePiece S T W Y.Seam q = q'
    rintro (⟨h⟩ | ⟨h⟩)
    exacts [congrArg inl (Y.regionOf_step _ _ h), congrArg inr (productRegionOf_step _ _ h)]
  euler := Sum.elim Y.euler (Sum.elim (fun _ => 0) fun _ => 1)
  dots := Sum.elim Y.dots fun _ => 0
  seam_ends z := by
    have hentry : ∀ m, m.isEntry =
        Sum.elim EndMark.isEntry EndMark.isEntry (besideMark S T W m) := by
      rintro (((s | s) | (t | t)) | ((s | s) | (t | t))) <;> rfl
    rcases z with z | z
    · rcases Y.seam_ends z with h | ⟨a, b, ha, hb, h⟩
      · refine .inl fun m e => ?_
        revert e
        unfold besideSeamAt
        rcases besideMark S T W m with m' | m' <;> simp [h]
      · refine .inr ⟨(besideMark S T W).symm (inl a), (besideMark S T W).symm (inl b),
          by rw [hentry, Equiv.apply_symm_apply]; exact ha,
          by rw [hentry, Equiv.apply_symm_apply]; exact hb, fun m => ?_⟩
        simp only [besideSeamAt, Equiv.eq_symm_apply]
        rcases besideMark S T W m with m' | m' <;> simp [h]
    · rcases (product W).seam_ends z with h | ⟨a, b, ha, hb, h⟩
      · refine .inl fun m e => ?_
        revert e
        unfold besideSeamAt
        rcases besideMark S T W m with m' | m'
        · simp
        · exact fun e => h m' (inr.inj e)
      · refine .inr ⟨(besideMark S T W).symm (inr a), (besideMark S T W).symm (inr b),
          by rw [hentry, Equiv.apply_symm_apply]; exact ha,
          by rw [hentry, Equiv.apply_symm_apply]; exact hb, fun m => ?_⟩
        simp only [besideSeamAt, Equiv.eq_symm_apply]
        rcases besideMark S T W m with m' | m'
        · simp
        · exact inr.inj_iff.trans ((h m').trans (or_congr inr.inj_iff.symm inr.inj_iff.symm))
  exists_genus r := by
    rcases r with r | r
    · obtain ⟨g, hg⟩ := Y.exists_genus r
      let e : {p // Y.regionOf p = r} ≃ {p // (Sum.map Y.regionOf (productRegionOf W) ∘
          besidePiece S T W Y.Seam) p = inl r} :=
        Equiv.ofBijective (fun p => ⟨(besidePiece S T W Y.Seam).symm (inl p.1), by simp [p.2]⟩)
          ⟨fun p q e => Subtype.ext (inl.inj
            ((besidePiece S T W Y.Seam).symm.injective (congrArg Subtype.val e))), fun p => by
            rcases hp : besidePiece S T W Y.Seam p.1 with p' | p'
            · exact ⟨⟨p', Sum.inl_injective (β := W.Circle ⊕ W.Source × Bool) (by simpa [hp] using p.2)⟩,
                Subtype.ext (by simp [← hp])⟩
            · exact absurd p.2 (by simp [hp])⟩
      refine ⟨g, ?_⟩
      show Y.euler r = _
      rw [hg]
      congr 2
      have hval : ∀ a, besidePiece S T W Y.Seam (e a).1 = inl a.1 := fun a =>
        Equiv.apply_symm_apply _ _
      refine natCard_quot_equiv e
        (fun a a' h => .inl ((Y.intervalStep_beside W _ _).2 ?_)) fun a a' h => .inl ?_
      · rw [hval, hval]
        exact .inl h
      · have h' := (Y.intervalStep_beside W _ _).1 h
        rw [hval, hval] at h'
        cases h' with
        | inl h' => exact h'
    · obtain ⟨g, hg⟩ := (product W).exists_genus r
      let e : {p // productRegionOf W p = r} ≃ {p // (Sum.map Y.regionOf (productRegionOf W) ∘
          besidePiece S T W Y.Seam) p = inr r} :=
        Equiv.ofBijective (fun p => ⟨(besidePiece S T W Y.Seam).symm (inr p.1), by simp [p.2]⟩)
          ⟨fun p q e => Subtype.ext (inr.inj
            ((besidePiece S T W Y.Seam).symm.injective (congrArg Subtype.val e))), fun p => by
            rcases hp : besidePiece S T W Y.Seam p.1 with p' | p'
            · exact absurd p.2 (by simp [hp])
            · exact ⟨⟨p', Sum.inr_injective (α := Y.Region) (by simpa [hp] using p.2)⟩,
                Subtype.ext (by simp [← hp])⟩⟩
      replace hg : Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) r = 2 - 2 * (g : ℤ) -
          Nat.card (BoundaryCurveOf (Sum.elim id id) (productRegionOf W) r) := hg
      refine ⟨g, ?_⟩
      show Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) r = _
      rw [hg]
      congr 2
      have hval : ∀ a, besidePiece S T W Y.Seam (e a).1 = inr a.1 := fun a =>
        Equiv.apply_symm_apply _ _
      refine natCard_quot_equiv e
        (fun a a' h => .inl ((Y.intervalStep_beside W _ _).2 ?_)) fun a a' h => .inl ?_
      · rw [hval, hval]
        exact .inr h
      · have h' := (Y.intervalStep_beside W _ _).1 h
        rw [hval, hval] at h'
        cases h' with
        | inr h' => exact h'

variable {W}

/-- Homeomorphic surfaces stay so beside a product. -/
theorem IsHomeomorphic.beside {Y Y' : DisorientedSurface S T} (h : Y.IsHomeomorphic Y')
    (W : DisorientedSmoothing) : (Y.beside W).IsHomeomorphic (Y'.beside W) := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  refine ⟨eZ.sumCongr (Equiv.refl _), eR.sumCongr (Equiv.refl _), ?_, ?_, ?_, ?_⟩
  · rintro (((s | s) | (t | t)) | ((s | s) | (t | t))) <;>
      first | rfl | exact congrArg inl (hz _)
  · rintro ((c | c) | (c | c) | ⟨z | z, b⟩) <;>
      first | rfl | exact congrArg inl (hp _)
  · rintro (r | r)
    exacts [he r, rfl]
  · rintro (r | r)
    exacts [hd r, rfl]

/-- Beside a product the product is the product. -/
theorem isHomeomorphic_beside_product (S W : DisorientedSmoothing) :
    ((product S).beside W).IsHomeomorphic (product (S.disjointUnion W)) := by
  refine ⟨(Equiv.sumSumSumComm _ _ _ _).symm,
    ((Equiv.sumSumSumComm _ _ _ _).trans
      ((Equiv.refl _).sumCongr (Equiv.sumProdDistrib _ _ _).symm)), ?_, ?_, ?_, ?_⟩
  · rintro (((s | s) | (t | t)) | ((s | s) | (t | t))) <;> rfl
  · rintro ((c | c) | (c | c) | ⟨(s | t) | (s | t), b⟩) <;> rfl
  · rintro ((c | x) | (c | x)) <;> rfl
  · rintro ((c | x) | (c | x)) <;> rfl

/-- **Beside a product surfaces glue as they do alone.** -/
theorem isHomeomorphic_beside_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (W : DisorientedSmoothing) :
    ((f.beside W).comp (g.beside W)).IsHomeomorphic ((f.comp g).beside W) := by
  let seamTo : Quot ((f.beside W).SeamJoined (g.beside W)) → Quot (f.SeamJoined g) ⊕ W.Mark :=
    Quot.lift (Sum.elim (Sum.map (fun z => Quot.mk _ (inl z)) id)
      (Sum.map (fun z => Quot.mk _ (inr z)) id)) (by
      rintro _ _ ⟨(m | m) | (m | m), rfl, rfl⟩
      exacts [congrArg inl (Quot.sound ⟨inl m, rfl, rfl⟩), rfl,
        congrArg inl (Quot.sound ⟨inr m, rfl, rfl⟩), rfl])
  let seamFrom : Quot (f.SeamJoined g) ⊕ W.Mark → Quot ((f.beside W).SeamJoined (g.beside W)) :=
    Sum.elim
      (Quot.lift (Sum.elim (fun z => Quot.mk _ (inl (inl z))) fun z => Quot.mk _ (inr (inl z))) (by
        rintro _ _ ⟨m | m, rfl, rfl⟩
        exacts [Quot.sound ⟨inl (inl m), rfl, rfl⟩, Quot.sound ⟨inr (inl m), rfl, rfl⟩]))
      fun m => Quot.mk _ (inl (inr m))
  let eZ : Quot ((f.beside W).SeamJoined (g.beside W)) ≃ Quot (f.SeamJoined g) ⊕ W.Mark :=
    ⟨seamTo, seamFrom, by
      refine Quot.ind ?_
      rintro ((z | m) | (z | m))
      · rfl
      · rfl
      · rfl
      · rcases m with m | m
        exacts [Quot.sound ⟨inl (inr m), rfl, rfl⟩, Quot.sound ⟨inr (inr m), rfl, rfl⟩], by
      rintro (z | m)
      · induction z using Quot.ind with
        | mk z => rcases z with z | z <;> rfl
      · rfl⟩
  let regionTo : Quot ((f.beside W).RegionJoined (g.beside W)) →
      Quot (f.RegionJoined g) ⊕ (W.Circle ⊕ W.Source × Bool) :=
    Quot.lift (Sum.elim (Sum.map (fun r => Quot.mk _ (inl r)) id)
      (Sum.map (fun r => Quot.mk _ (inr r)) id)) (by
      rintro _ _ (⟨c | c, rfl, rfl⟩ | ⟨(m | m) | (m | m), i, rfl, rfl⟩)
      exacts [congrArg inl (Quot.sound (.inl ⟨c, rfl, rfl⟩)), rfl,
        congrArg inl (Quot.sound (.inr ⟨inl m, i, rfl, rfl⟩)), rfl,
        congrArg inl (Quot.sound (.inr ⟨inr m, i, rfl, rfl⟩)), rfl])
  let regionFrom : Quot (f.RegionJoined g) ⊕ (W.Circle ⊕ W.Source × Bool) →
      Quot ((f.beside W).RegionJoined (g.beside W)) :=
    Sum.elim
      (Quot.lift (Sum.elim (fun r => Quot.mk _ (inl (inl r))) fun r => Quot.mk _ (inr (inl r))) (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m | m, i, rfl, rfl⟩)
        exacts [Quot.sound (.inl ⟨inl c, rfl, rfl⟩), Quot.sound (.inr ⟨inl (inl m), i, rfl, rfl⟩),
          Quot.sound (.inr ⟨inr (inl m), i, rfl, rfl⟩)]))
      fun r => Quot.mk _ (inl (inr r))
  let eR : Quot ((f.beside W).RegionJoined (g.beside W)) ≃
      Quot (f.RegionJoined g) ⊕ (W.Circle ⊕ W.Source × Bool) :=
    ⟨regionTo, regionFrom, by
      refine Quot.ind ?_
      rintro ((r | r) | (r | r))
      · rfl
      · rfl
      · rfl
      · rcases r with c | ⟨s, i⟩
        exacts [Quot.sound (.inl ⟨inr c, rfl, rfl⟩),
          Quot.sound (.inr ⟨inl (inr s), i, rfl, rfl⟩)], by
      rintro (r | r)
      · induction r using Quot.ind with
        | mk r => rcases r with r | r <;> rfl
      · rfl⟩
  refine ⟨eZ, eR, ?_, ?_, fun C => ?_, fun C => ?_⟩
  · rintro (((s | s) | (t | t)) | ((s | s) | (t | t))) <;> rfl
  · rintro ((c | c) | (c | c) | ⟨z, i⟩)
    · rfl
    · rfl
    · rfl
    · rfl
    · induction z using Quot.ind with
      | mk z => rcases z with (z | m) | (z | m) <;> rfl
  · obtain ⟨C, rfl⟩ := eR.symm.surjective C
    erw [Equiv.apply_symm_apply]
    let pe : W.Circle ⊕ W.Source × Bool → ℤ := Sum.elim (fun _ => 0) fun _ => 1
    let φ : (f.Region ⊕ (W.Circle ⊕ W.Source × Bool)) ⊕ (g.Region ⊕ (W.Circle ⊕ W.Source × Bool)) →
        Quot (f.RegionJoined g) ⊕ (W.Circle ⊕ W.Source × Bool) :=
      Sum.elim (Sum.map (fun r => Quot.mk _ (inl r)) id) (Sum.map (fun r => Quot.mk _ (inr r)) id)
    let ψ : (T.Source × Bool) ⊕ (W.Source × Bool) →
        Quot (f.RegionJoined g) ⊕ (W.Circle ⊕ W.Source × Bool) :=
      Sum.elim (inl ∘ f.middleRegion g) fun x => inr (inr x)
    have key : Sum.elim (f.glueEuler g) pe C =
        fiberSum (Sum.elim (Sum.elim f.euler pe) (Sum.elim g.euler pe)) φ C -
          fiberSum (Sum.elim (fun _ => (1 : ℤ)) fun _ => 1) ψ C := by
      simp only [fiberSum_elim]
      rcases C with C | y
      · show f.glueEuler g C = fiberSum f.euler (inl ∘ fun r => Quot.mk _ (inl r)) (inl C) +
            fiberSum pe inr (inl C) + (fiberSum g.euler (inl ∘ fun r => Quot.mk _ (inr r)) (inl C) +
              fiberSum pe inr (inl C)) - (fiberSum (fun _ => (1 : ℤ)) (inl ∘ f.middleRegion g) (inl C) +
                fiberSum (fun _ => (1 : ℤ)) (inr ∘ inr) (inl C))
        rw [fiberSum_comp_injective _ _ inl_injective, fiberSum_comp_injective _ _ inl_injective,
          fiberSum_comp_injective _ _ inl_injective,
          fiberSum_of_forall_ne pe inr _ fun _ => inr_ne_inl,
          fiberSum_of_forall_ne (fun _ : W.Source × Bool => (1 : ℤ)) (inr ∘ inr) _
            fun _ => inr_ne_inl]
        simp only [glueEuler, fiberSum_elim, add_zero]
        rfl
      · show pe y = fiberSum f.euler (inl ∘ fun r => Quot.mk _ (inl r)) (inr y) +
            fiberSum pe (inr ∘ id) (inr y) + (fiberSum g.euler (inl ∘ fun r => Quot.mk _ (inr r))
              (inr y) + fiberSum pe (inr ∘ id) (inr y)) -
              (fiberSum (fun _ => (1 : ℤ)) (inl ∘ f.middleRegion g) (inr y) +
                fiberSum (fun _ => (1 : ℤ)) (inr ∘ inr) (inr y))
        rw [fiberSum_of_forall_ne f.euler (inl ∘ _) _ fun _ => inl_ne_inr,
          fiberSum_of_forall_ne g.euler (inl ∘ _) _ fun _ => inl_ne_inr,
          fiberSum_of_forall_ne (fun _ : T.Source × Bool => (1 : ℤ)) (inl ∘ _) _
            fun _ => inl_ne_inr,
          fiberSum_comp_injective _ id inr_injective, fiberSum_comp_injective _ inr inr_injective]
        have h₁ : fiberSum pe id y = pe y := fiberSum_equiv_self' pe (Equiv.refl _) y
        rw [h₁]
        rcases y with c | x
        · rw [fiberSum_of_forall_ne (fun _ : W.Source × Bool => (1 : ℤ)) _ _ fun _ => inr_ne_inl]
          simp [pe]
        · have h₂ : fiberSum (fun _ : W.Source × Bool => (1 : ℤ)) (inr ∘ id)
              (inr x : W.Circle ⊕ W.Source × Bool) = 1 :=
            (fiberSum_comp_injective _ _ inr_injective _).trans
              (fiberSum_equiv_self' _ (Equiv.refl _) x)
          have h₂' : fiberSum (fun _ : W.Source × Bool => (1 : ℤ)) inr
              (inr x : W.Circle ⊕ W.Source × Bool) = 1 := h₂
          rw [h₂']
          simp [pe]
    refine key.trans ?_
    refine congrArg₂ (· - ·)
      (fiberSum_read eR.symm _ _ φ (fun x => ?_) C).symm ?_
    · exact (eR.symm_apply_apply (Quot.mk _ x)).symm.trans
        (congrArg eR.symm (by rcases x with (r | r) | (r | r) <;> rfl))
    · refine Eq.trans ?_ (fiberSum_equiv (Equiv.sumProdDistrib T.Source W.Source Bool).symm eR.symm
        (fun _ => (1 : ℤ)) ((f.beside W).middleRegion (g.beside W)) ψ (fun x => ?_) C)
      · exact congrArg (fun e => fiberSum e ψ C) (funext fun x => by rcases x with x | x <;> rfl)
      · rcases x with x | x
        · exact (eR.symm_apply_apply _).symm.trans (congrArg eR.symm rfl)
        · rfl
  · obtain ⟨C, rfl⟩ := eR.symm.surjective C
    erw [Equiv.apply_symm_apply]
    let pd : W.Circle ⊕ W.Source × Bool → ℕ := fun _ => 0
    let φ : (f.Region ⊕ (W.Circle ⊕ W.Source × Bool)) ⊕ (g.Region ⊕ (W.Circle ⊕ W.Source × Bool)) →
        Quot (f.RegionJoined g) ⊕ (W.Circle ⊕ W.Source × Bool) :=
      Sum.elim (Sum.map (fun r => Quot.mk _ (inl r)) id) (Sum.map (fun r => Quot.mk _ (inr r)) id)
    have key : Sum.elim (fun C => fiberSum (Sum.elim f.dots g.dots) (Quot.mk (f.RegionJoined g)) C)
        pd C = fiberSum (Sum.elim (Sum.elim f.dots pd) (Sum.elim g.dots pd)) φ C := by
      simp only [fiberSum_elim]
      rcases C with C | y
      · show _ = fiberSum f.dots (inl ∘ fun r => Quot.mk _ (inl r)) (inl C) +
            fiberSum pd inr (inl C) + (fiberSum g.dots (inl ∘ fun r => Quot.mk _ (inr r)) (inl C) +
              fiberSum pd inr (inl C))
        rw [fiberSum_comp_injective _ _ inl_injective, fiberSum_comp_injective _ _ inl_injective]
        simp only [pd, fiberSum_zero, add_zero]
        rfl
      · show pd y = fiberSum f.dots (inl ∘ fun r => Quot.mk _ (inl r)) (inr y) +
            fiberSum pd inr (inr y) + (fiberSum g.dots (inl ∘ fun r => Quot.mk _ (inr r)) (inr y) +
              fiberSum pd inr (inr y))
        rw [fiberSum_of_forall_ne f.dots (inl ∘ _) _ fun _ => inl_ne_inr,
          fiberSum_of_forall_ne g.dots (inl ∘ _) _ fun _ => inl_ne_inr]
        simp [pd, fiberSum_zero]
    exact key.trans (fiberSum_read eR.symm _ _ φ (fun x => (eR.symm_apply_apply _).symm) C).symm

/-- The rearrangement of the rest, further curves and the curves of a picture. -/
def swapUnion (T W M : DisorientedSmoothing) :
    SmoothingIso ((T.disjointUnion W).disjointUnion M) ((T.disjointUnion M).disjointUnion W) where
  circle := (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  source := (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  sink := (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  interval_source := by rintro ((s | s) | s) b <;> rfl

/-- **A picture inserted and then set beside a product** is the picture inserted beside both. -/
theorem isHomeomorphic_beside_insertPicture (P : DisorientedSurface M DisorientedSmoothing.empty)
    (T W : DisorientedSmoothing) :
    ((P.insertPicture T).beside W).IsHomeomorphic
      (((product _).carry (swapUnion T W M) (.refl _)).comp
        (P.insertPicture (T.disjointUnion W))) := by
  refine IsHomeomorphic.trans ?_ (IsHomeomorphic.symm (((IsHomeomorphic.rfl' _).comp
    (carry_refl (P.insertPicture (T.disjointUnion W))).symm).trans ((carry_comp_carry _ _ _ _ _).trans
      ((isHomeomorphic_product_comp _).carry _ _))))
  refine ⟨(((Equiv.sumAssoc _ _ _).trans
      (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)).trans
        ((Equiv.sumSumSumComm _ _ _ _).sumCongr (Equiv.refl _))),
    (((Equiv.sumAssoc _ _ _).trans
      (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)).trans
        (((Equiv.sumSumSumComm _ _ _ _).trans
          ((Equiv.refl _).sumCongr (Equiv.sumProdDistrib _ _ _).symm)).sumCongr (Equiv.refl _))),
    ?_, ?_, ?_, ?_⟩
  · rintro ((((s | s) | s) | ((t | t) | t)) | ((s | s) | (t | t))) <;> rfl
  · rintro (((c | c) | c) | (c | c) | ⟨((s | t) | z) | (s | t), b⟩) <;> rfl
  · rintro (((c | x) | r) | (c | x)) <;> rfl
  · rintro (((c | x) | r) | (c | x)) <;> rfl

end DisorientedSurface

section linear

variable {R : Type} [CommRing R] {S T U : DisorientedSmoothing} (W : DisorientedSmoothing)

/-- A cobordism beside the product on `W`. -/
def besideCobordism (f : DisorientedCobordism S T) :
    DisorientedCobordism (S.disjointUnion W) (T.disjointUnion W) :=
  Quotient.map (fun Y => Y.beside W) (fun _ _ h => DisorientedSurface.IsHomeomorphic.beside h W) f

/-- A combination of cobordisms beside the product on `W`. -/
def besideMap : (Free.of R S ⟶ Free.of R T) →ₗ[R]
    (Free.of R (S.disjointUnion W) ⟶ Free.of R (T.disjointUnion W)) :=
  Finsupp.lmapDomain R R (besideCobordism W)

/-- The identity beside a product. -/
theorem besideMap_id : besideMap W (𝟙 (Free.of R S)) = 𝟙 (Free.of R (S.disjointUnion W)) :=
  Finsupp.mapDomain_single.trans (congrArg (fun f => Finsupp.single f (1 : R))
    (Quotient.sound (DisorientedSurface.isHomeomorphic_beside_product S W)))

/-- Combinations compose beside a product as they do alone. -/
theorem besideMap_comp (f : Free.of R S ⟶ Free.of R T) (g : Free.of R T ⟶ Free.of R U) :
    besideMap W (f ≫ g) = besideMap W f ≫ besideMap W g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [Preadditive.add_comp, map_add, map_add, hf, hf', Preadditive.add_comp]
  | single a c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => rw [Preadditive.comp_add, map_add, map_add, hg, hg', Preadditive.comp_add]
    | single b d =>
      refine (congrArg (besideMap W) (Free.single_comp_single R _ a b c d)).trans ?_
      refine Finsupp.mapDomain_single.trans (Eq.symm ?_)
      refine (congrArg₂ (· ≫ ·) Finsupp.mapDomain_single Finsupp.mapDomain_single).trans ?_
      refine (Free.single_comp_single R _ _ _ c d).trans (congrArg (fun f => Finsupp.single f _) ?_)
      induction a using Quotient.ind with | _ A => ?_
      induction b using Quotient.ind with | _ B => ?_
      exact Quotient.sound (A.isHomeomorphic_beside_comp B W)

/-- An inserted combination beside a product is inserted beside the product. -/
theorem besideMap_glueRelation (T : DisorientedSmoothing) (r : LocalCombination R) :
    besideMap W (glueRelation T r) =
      (Finsupp.single (DisorientedCobordism.mk ((DisorientedSurface.product _).carry
          (DisorientedSurface.swapUnion T W r.1) (.refl _))) 1 :
        Free.of R ((T.disjointUnion r.1).disjointUnion W) ⟶
          Free.of R ((T.disjointUnion W).disjointUnion r.1)) ≫
        glueRelation (T.disjointUnion W) r := by
  obtain ⟨M, q⟩ := r
  unfold glueRelation
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q q' hq hq' =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]
    erw [map_add, Preadditive.comp_add, hq, hq']
  | single P e =>
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    refine Finsupp.mapDomain_single.trans (Eq.symm ?_)
    refine (Free.single_comp_single R _ _ _ 1 e).trans ?_
    rw [one_mul]
    exact congrArg (fun f => Finsupp.single f e)
      (Quotient.sound (P.isHomeomorphic_beside_insertPicture T W).symm)

/-- **What vanishes modulo the relations vanishes beside a product.** -/
theorem besideMap_mem_relationSpan {rels : Set (LocalCombination R)}
    {z : Free.of R S ⟶ Free.of R T} (hz : z ∈ relationSpan rels _ _) :
    besideMap W z ∈ relationSpan rels _ _ := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem z hz =>
    obtain ⟨r, hr, T', f, g, rfl⟩ := hz
    rw [besideMap_comp, besideMap_comp, besideMap_glueRelation]
    exact Submodule.subset_span ⟨r, hr, T'.disjointUnion W, _, _,
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm⟩

end linear

end ClarkMorrisonWalker
