/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Absorption
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# The colours of a braid with coupons split into partial summands

The morphism of a level of coupons is natural in the colours, slot by slot away from the coupons.
So an idempotent at one slot of a label spreads along the strands of that label as far as they run
without meeting a coupon.  When every strand is reached in this way from one slot of its label,
the invariant is additive in splittings of all the colours at once.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.IsPassing`: the positions of the strands that pass the coupons.

## Main results

* `FieldTheoryResults.SurgeryHQFT.rowMap_layerHom`: a level of coupons is natural in the colours.
* `FieldTheoryResults.SurgeryHQFT.couponBraidTrace_eq_sum`: the invariant for split colours.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarTrace_comp_comm)

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {G : Type w'} {m : ℕ} {ι : Type} (inputs : Fin m → List (G × ι))

/-- The position `p` of a row with coupons belongs to a strand that passes the coupons. -/
def IsPassing : List (Fin m ⊕ (G × ι)) → ℕ → Prop
  | [], _ => False
  | .inl c :: r, p => (inputs c).length ≤ p ∧ IsPassing r (p - (inputs c).length)
  | .inr _ :: r, p => p = 0 ∨ IsPassing r (p - 1)

variable [Group G] {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (S : BraidedGCrossed k G C) {V V' : ι → C}
  (outputs : Fin m → List (G × ι)) (shift : Fin m → G)

/-- Morphisms of the colours along two rows side by side. -/
theorem rowMap_rowAppendIso : ∀ (r r' : List (G × ι)) (φ : ℕ → ∀ a, V a ⟶ V' a),
    rowMap S (r ++ r') φ ≫ (rowAppendIso S V' r r').hom =
      (rowAppendIso S V r r').hom ≫ (rowMap S r φ ⊗ₘ rowMap S r' fun p => φ (r.length + p))
  | [], r', φ => by
    simp [rowAppendIso, rowMap, rowObj]
  | a :: r, r', φ => by
    have h : (fun p => φ ((a :: r).length + p)) = fun p => φ (r.length + p + 1) :=
      funext fun p => by rw [List.length_cons]; congr 1; omega
    have key : ∀ {A A' R R' P Q P' Q' : C} (x : A ⟶ A') (y : R ⟶ R') (i : R ⟶ P ⊗ Q)
        (i' : R' ⟶ P' ⊗ Q') (u : P ⟶ P') (v : Q ⟶ Q'), y ≫ i' = i ≫ (u ⊗ₘ v) →
        (x ⊗ₘ y) ≫ A' ◁ i' ≫ (α_ A' P' Q').inv =
          A ◁ i ≫ (α_ A P Q).inv ≫ ((x ⊗ₘ u) ⊗ₘ v) := by
      intro A A' R R' P Q P' Q' x y i i' u v hy
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, hy, Category.comp_id,
        ← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.id_comp]
    simp only [List.cons_append, rowMap, rowAppendIso, rowObj, h, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, Category.assoc]
    exact key _ _ _ _ _ _ (rowMap_rowAppendIso r r' fun p => φ (p + 1))

/-- Morphisms of the colours along a row moved by `g`. -/
theorem rowMap_rowMoveIso (g : G) : ∀ (r : List (G × ι)) (φ : ℕ → ∀ a, V a ⟶ V' a),
    rowMap S (r.map (moveLabel g)) φ ≫ (rowMoveIso S V' g r).hom =
      (rowMoveIso S V g r).hom ≫ (S.action.F g).map (rowMap S r φ)
  | [], φ => by
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) ((S.action.F g).map_id _)).trans (Category.comp_id _)).symm
  | a :: r, φ => by
    have hγ : (S.action.F (g * a.1)).map (φ 0 a.2) ≫ (S.action.γ g a.1).inv.app (V' a.2) =
        (S.action.γ g a.1).inv.app (V a.2) ≫
          (S.action.F g).map ((S.action.F a.1).map (φ 0 a.2)) :=
      (S.action.γ g a.1).inv.naturality (φ 0 a.2)
    have key : ∀ {A A' B B' P P' Q Q' : C} (x : A ⟶ A') (y : B ⟶ B')
        (i : A ⟶ (S.action.F g).obj P) (i' : A' ⟶ (S.action.F g).obj P')
        (j : B ⟶ (S.action.F g).obj Q) (j' : B' ⟶ (S.action.F g).obj Q') (x' : P ⟶ P')
        (y' : Q ⟶ Q'), x ≫ i' = i ≫ (S.action.F g).map x' →
        y ≫ j' = j ≫ (S.action.F g).map y' →
        (x ⊗ₘ y) ≫ (i' ⊗ₘ j') ≫ Functor.LaxMonoidal.μ (S.action.F g) P' Q' =
          ((i ⊗ₘ j) ≫ Functor.LaxMonoidal.μ (S.action.F g) P Q) ≫
            (S.action.F g).map (x' ⊗ₘ y') := by
      intro A A' B B' P P' Q Q' x y i i' j j' x' y' hx hy
      rw [tensorHom_comp_tensorHom_assoc, Category.assoc, ← Functor.LaxMonoidal.μ_natural,
        tensorHom_comp_tensorHom_assoc, hx, hy]
    exact key _ _ _ _ _ _ _ _ hγ (rowMap_rowMoveIso g r fun p => φ (p + 1))

/-- **A level of coupons is natural in the colours**, slot by slot at the strands that pass and
uniformly at the coupons. -/
theorem rowMap_layerHom (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S V' (inputs c) ⟶ rowObj S V' (outputs c))
    (hlen : ∀ c, (inputs c).length = (outputs c).length) {χ χ' : ∀ a, V a ⟶ V' a}
    (hf : ∀ c, rowMap S (inputs c) (fun _ => χ) ≫ f' c = f c ≫ rowMap S (outputs c) (fun _ => χ')) :
    ∀ (segs : List (Fin m ⊕ (G × ι))) (φ ψ : ℕ → ∀ a, V a ⟶ V' a),
      (∀ p, IsPassing inputs segs p → φ p = ψ p) →
      (∀ p, ¬ IsPassing inputs segs p → φ p = χ ∧ ψ p = χ') →
      rowMap S (layerTop inputs shift segs) φ ≫ layerHom S V' inputs outputs shift f' segs =
        layerHom S V inputs outputs shift f segs ≫ rowMap S (layerBottom outputs shift segs) ψ
  | [], φ, ψ, _, _ => by
    simp only [layerTop, layerBottom, layerHom, rowMap]
    exact (Category.id_comp _).trans (Category.id_comp _).symm
  | .inr a :: r, φ, ψ, h, h' => by
    have hr := rowMap_layerHom f f' hlen hf r (fun p => φ (p + 1)) (fun p => ψ (p + 1))
      (fun p hp => h (p + 1) (Or.inr (by simpa using hp)))
      (fun p hp => h' (p + 1) (by simpa [IsPassing] using hp))
    have key : ∀ {A A' B B' E E' : C} (x : A ⟶ A') (y : B ⟶ B') (z : E ⟶ E') (F : B ⟶ E)
        (F' : B' ⟶ E'), y ≫ F' = F ≫ z →
        (x ⊗ₘ y) ≫ (whiskerLeftIso A' (λ_ B').symm ≪≫ (α_ A' (𝟙_ C) B').symm).hom ≫
            (𝟙 (A' ⊗ 𝟙_ C) ⊗ₘ F') ≫
            (whiskerLeftIso A' (λ_ E').symm ≪≫ (α_ A' (𝟙_ C) E').symm).inv =
          ((whiskerLeftIso A (λ_ B).symm ≪≫ (α_ A (𝟙_ C) B).symm).hom ≫
            (𝟙 (A ⊗ 𝟙_ C) ⊗ₘ F) ≫
            (whiskerLeftIso A (λ_ E).symm ≪≫ (α_ A (𝟙_ C) E).symm).inv) ≫ (x ⊗ₘ z) := by
      intro A A' B B' E E' x y z F F' hy
      have e : ∀ (A : C) {B E : C} (F : B ⟶ E),
          (whiskerLeftIso A (λ_ B).symm ≪≫ (α_ A (𝟙_ C) B).symm).hom ≫
            (𝟙 (A ⊗ 𝟙_ C) ⊗ₘ F) ≫
            (whiskerLeftIso A (λ_ E).symm ≪≫ (α_ A (𝟙_ C) E).symm).inv = A ◁ F :=
        fun A B E F => by simp
      rw [e, e, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, hy, Category.comp_id, Category.id_comp]
    have h0 : φ 0 = ψ 0 := h 0 (Or.inl rfl)
    show ((S.action.F a.1).map (φ 0 a.2) ⊗ₘ _) ≫ _ = _ ≫ ((S.action.F a.1).map (ψ 0 a.2) ⊗ₘ _)
    rw [h0]
    exact key _ _ _ _ _ hr
  | .inl c :: r, φ, ψ, h, h' => by
    have hr := rowMap_layerHom f f' hlen hf r (fun p => φ ((inputs c).length + p))
      (fun p => ψ ((inputs c).length + p))
      (fun p hp => h _ ⟨Nat.le_add_right _ _, by simpa using hp⟩)
      (fun p hp => h' _ fun hq => hp (by simpa using hq.2))
    have hin : rowMap S ((inputs c).map (moveLabel (shift c))) φ =
        rowMap S ((inputs c).map (moveLabel (shift c))) (fun _ => χ) :=
      rowMap_congr S _ fun p hp => by
        rw [(h' p fun hq => absurd hq.1 (by simpa using hp)).1]
    have hout : rowMap S ((outputs c).map (moveLabel (shift c))) ψ =
        rowMap S ((outputs c).map (moveLabel (shift c))) (fun _ => χ') :=
      rowMap_congr S _ fun p hp => by
        rw [(h' p fun hq => absurd hq.1 (by simpa [hlen] using hp)).2]
    have hl : ((outputs c).map (moveLabel (shift c))).length =
        ((inputs c).map (moveLabel (shift c))).length := by simp [hlen]
    have hmove : rowMap S ((inputs c).map (moveLabel (shift c))) φ ≫
          (rowMoveIso S V' (shift c) (inputs c)).hom ≫ (S.action.F (shift c)).map (f' c) ≫
            (rowMoveIso S V' (shift c) (outputs c)).inv =
        ((rowMoveIso S V (shift c) (inputs c)).hom ≫ (S.action.F (shift c)).map (f c) ≫
          (rowMoveIso S V (shift c) (outputs c)).inv) ≫
          rowMap S ((outputs c).map (moveLabel (shift c))) ψ := by
      rw [hin, hout, reassoc_of% rowMap_rowMoveIso, ← Functor.map_comp_assoc, hf,
        Functor.map_comp_assoc]
      simp only [Category.assoc]
      refine congrArg (_ ≫ _ ≫ ·) ?_
      rw [Iso.eq_inv_comp, ← Category.assoc, ← rowMap_rowMoveIso, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    simp only [layerTop, layerBottom, layerHom, Category.assoc]
    rw [reassoc_of% rowMap_rowAppendIso, tensorHom_comp_tensorHom_assoc]
    simp only [List.length_map]
    rw [hmove, hr, ← tensorHom_comp_tensorHom_assoc]
    refine congrArg (_ ≫ _ ≫ ·) ?_
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, rowMap_rowAppendIso]
    simp [hlen]

variable {d : ι → G}

/-- The morphism of a word, up to the row at its top, moves morphisms of the colours along its
strands. -/
theorem wordHom_eqToHom_rowMap (hV : ∀ a, S.grading.component (d a) (V a))
    (hV' : ∀ a, S.grading.component (d a) (V' a)) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    {r r' : List (G × ι)} (h : wordRow d w r = r') (hn : r'.length = n)
    (φ ψ : ℕ → ∀ a, V a ⟶ V' a) (hφ : ∀ y : Fin n, ψ (Braid.strandPerm w y : Fin n) = φ y) :
    wordHom S d V hV w r ≫ eqToHom (congrArg (rowObj S V) h) ≫ rowMap S r' φ =
      rowMap S r ψ ≫ wordHom S d V' hV' w r ≫ eqToHom (congrArg (rowObj S V') h) := by
  subst h
  rw [length_wordRow] at hn
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hr : ∀ φ : ℕ → ∀ a, V a ⟶ V' a, ∀ r : List (G × ι), r.length = n →
      rowMap S r φ = rowMap S r (slots fun y : Fin n => φ y) := fun φ r hl =>
    rowMap_congr S r fun p hp => by simp [slots, hl ▸ hp]
  rw [hr φ _ (by rw [length_wordRow, hn]), hr ψ _ hn, wordHom_rowMap S hV hV' w r hn]
  refine congrArg (fun t => rowMap S r (slots t) ≫ _) (funext fun y => ?_)
  rw [← hφ, Equiv.apply_symm_apply]

variable [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

omit [MonoidalPreadditive C] in
open scoped Classical in
/-- **An idempotent spreads along the strands** that run without meeting a coupon. -/
theorem scalarTrace_rowMap_spread (hlen : ∀ c, (inputs c).length = (outputs c).length)
    (hV : ∀ a, S.grading.component (d a) (V a))
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) (ε : ∀ a, V a ⟶ V a)
    (hε : ∀ a, ε a ≫ ε a = ε a) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (hn : (layerTop inputs shift segs).length = n) (B : Finset (Fin n))
    (hB : ∀ s : Fin n, ∃ b ∈ B, ∃ i, (Braid.strandPerm w ^ i) b = s ∧
      ∀ i', 0 < i' → i' ≤ i → IsPassing inputs segs ((Braid.strandPerm w ^ i') b : Fin n)) :
    scalarTrace k (rowMap S (layerTop inputs shift segs)
          (fun p a => if p ∈ B.image Fin.val then ε a else 𝟙 _) ≫
        layerHom S V inputs outputs shift f segs ≫ wordHom S d V hV w _ ≫
          eqToHom (congrArg (rowObj S V) h)) =
      scalarTrace k (rowMap S (layerTop inputs shift segs) (fun _ => ε) ≫
        layerHom S V inputs outputs shift f segs ≫ wordHom S d V hV w _ ≫
          eqToHom (congrArg (rowObj S V) h)) := by
  set π := Braid.strandPerm w
  set T := layerTop inputs shift segs
  let φ (s : Finset (Fin n)) (p : ℕ) (a : ι) : V a ⟶ V a :=
    if p ∈ s.image Fin.val then ε a else 𝟙 _
  let τ (s : Finset (Fin n)) : k :=
    scalarTrace k (rowMap S T (φ s) ≫ layerHom S V inputs outputs shift f segs ≫
      wordHom S d V hV w _ ≫ eqToHom (congrArg (rowObj S V) h))
  have hmul : ∀ (r : List (G × ι)) s t,
      rowMap S r (φ s) ≫ rowMap S r (φ t) = rowMap S r (φ (s ∪ t)) := fun r s t => by
    rw [rowMap_comp]
    refine congrArg _ (funext₂ fun p a => ?_)
    simp only [φ, Finset.image_union, Finset.mem_union]
    by_cases h₁ : p ∈ s.image Fin.val <;> by_cases h₂ : p ∈ t.image Fin.val <;> simp [h₁, h₂, hε]
  have hstep : ∀ (s : Finset (Fin n)) (x : Fin n), IsPassing inputs segs x → π.symm x ∈ s →
      τ s = τ (insert x s) := by
    intro s x hx hs
    have hlay : rowMap S T (φ {x}) ≫ layerHom S V inputs outputs shift f segs =
        layerHom S V inputs outputs shift f segs ≫
          rowMap S (layerBottom outputs shift segs) (φ {x}) :=
      rowMap_layerHom inputs S outputs shift f f hlen
        (χ := fun a => 𝟙 _) (χ' := fun a => 𝟙 _) (fun c => by rw [rowMap_id, rowMap_id]; simp)
        segs _ _ (fun _ _ => rfl) fun p hp => by
          have : ∀ a, φ {x} p a = 𝟙 _ := fun a => by
            simp only [φ, Finset.image_singleton, Finset.mem_singleton]
            refine if_neg fun e => hp ?_
            rw [e]
            exact hx
          exact ⟨funext this, funext this⟩
    have hword := wordHom_eqToHom_rowMap S hV hV w h hn (φ {π.symm x}) (φ {x}) fun y => by
      funext a
      simp only [φ, Finset.image_singleton, Finset.mem_singleton, Fin.val_inj]
      exact if_congr ⟨fun e => by rw [← e, Equiv.symm_apply_apply],
        fun e => by rw [e]; exact π.apply_symm_apply x⟩ rfl rfl
    have e₁ : rowMap S T (φ s) = rowMap S T (φ {π.symm x}) ≫ rowMap S T (φ s) := by
      rw [hmul, Finset.singleton_union, Finset.insert_eq_of_mem hs]
    calc τ s
        = scalarTrace k ((rowMap S T (φ {π.symm x}) ≫ rowMap S T (φ s)) ≫
            layerHom S V inputs outputs shift f segs ≫ wordHom S d V hV w _ ≫
              eqToHom (congrArg (rowObj S V) h)) := by rw [← e₁]
      _ = scalarTrace k ((rowMap S T (φ s) ≫ rowMap S T (φ {x})) ≫
            layerHom S V inputs outputs shift f segs ≫ wordHom S d V hV w _ ≫
              eqToHom (congrArg (rowObj S V) h)) := by
        rw [Category.assoc, scalarTrace_comp_comm]
        simp only [Category.assoc]
        rw [hword, ← reassoc_of% hlay]
      _ = τ (insert x s) := by
        rw [hmul, Finset.union_comm, Finset.singleton_union]
  have hins : ∀ (x : Fin n) (s : Finset (Fin n)), B ⊆ s → τ s = τ (insert x s) := by
    intro x
    obtain ⟨b, hb, i, rfl, hi⟩ := hB x
    induction i with
    | zero => exact fun s hs => by simp [Finset.insert_eq_of_mem (hs hb)]
    | succ i ih =>
      intro s hs
      have ih' := ih (fun i' h₀ h₁ => hi i' h₀ (h₁.trans i.le_succ))
      have hp : IsPassing inputs segs ((π ^ (i + 1)) b : Fin n) := hi _ i.succ_pos le_rfl
      have he : π.symm ((π ^ (i + 1)) b) = (π ^ i) b := by
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
      rw [ih' s hs, hstep _ _ hp (he ▸ Finset.mem_insert_self _ _), Finset.insert_comm]
      exact (ih' _ (hs.trans (Finset.subset_insert _ _))).symm
  have hall : ∀ s, τ B = τ (B ∪ s) := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert x s _ ih =>
      rw [ih, Finset.union_insert, ← hins x _ Finset.subset_union_left]
  refine (hall Finset.univ).trans ?_
  rw [Finset.union_eq_right.2 (Finset.subset_univ B)]
  refine congrArg (scalarTrace k) (congrArg (· ≫ _) (rowMap_congr S _ fun p hp => ?_))
  exact if_pos (Finset.mem_image_of_mem Fin.val (Finset.mem_univ ⟨p, hn ▸ hp⟩))

/-- **The colours split**: when every label has one slot from which its strands are reached
without meeting a coupon, and the colour of every label is split by morphisms to and from other
colours, the invariant is the sum over the choices of a part for every label. -/
theorem couponBraidTrace_eq_sum [Fintype ι] [DecidableEq ι]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hlen : ∀ c, (inputs c).length = (outputs c).length)
    (hV : ∀ a, S.grading.component (d a) (V a))
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (hn : (layerTop inputs shift segs).length = n)
    {M : ι → Type} [∀ a, Fintype (M a)] {U : ∀ a, M a → C}
    (hU : ∀ a l, S.grading.component (d a) (U a l))
    (p : ∀ a l, V a ⟶ U a l) (q : ∀ a l, U a l ⟶ V a)
    (hsum : ∀ a, ∑ l, p a l ≫ q a l = 𝟙 (V a))
    (hp : ∀ a l, p a l ≫ q a l ≫ p a l = p a l) (hq : ∀ a l, q a l ≫ p a l ≫ q a l = q a l)
    (hchain : ∀ a, ∃ b : Fin n, ((layerTop inputs shift segs)[b.val]?.map Prod.snd) = some a ∧
      (IsPassing inputs segs b → ∀ l, q a l ≫ p a l = 𝟙 _) ∧
      ∀ s : Fin n, ((layerTop inputs shift segs)[s.val]?.map Prod.snd) = some a →
        ∃ i, (Braid.strandPerm w ^ i) b = s ∧
          ∀ i', 0 < i' → i' ≤ i → IsPassing inputs segs ((Braid.strandPerm w ^ i') b : Fin n)) :
    couponBraidTrace S V inputs outputs shift f d hV w segs h =
      ∑ κ : ∀ a, M a, couponBraidTrace S (fun a => U a (κ a)) inputs outputs shift
        (fun c => rowMap S (inputs c) (fun _ a => q a (κ a)) ≫ f c ≫
          rowMap S (outputs c) (fun _ a => p a (κ a))) d (fun a => hU a (κ a)) w segs h := by
  classical
  choose b hb hbpass hreach using hchain
  set T := layerTop inputs shift segs
  set B : Finset (Fin n) := Finset.univ.image b
  have hlab : ∀ (s : ℕ) (hs : s < T.length), (T[s]?.map Prod.snd) = some (T[s]).2 :=
    fun s hs => by simp [hs]
  have hB : ∀ s : Fin n, ∃ x ∈ B, ∃ i, (Braid.strandPerm w ^ i) x = s ∧
      ∀ i', 0 < i' → i' ≤ i → IsPassing inputs segs ((Braid.strandPerm w ^ i') x : Fin n) :=
    fun s => ⟨b _, Finset.mem_image_of_mem b (Finset.mem_univ _),
      hreach _ s (hlab s (by omega))⟩
  set L := layerHom S V inputs outputs shift f segs
  set W := wordHom S d V hV w (layerBottom outputs shift segs) ≫ eqToHom (congrArg (rowObj S V) h)
  let F : (∀ a, V a ⟶ V a) → k := fun X => scalarTrace k
    (rowMap S T (fun p a => if p ∈ B.image Fin.val then X a else 𝟙 _) ≫ L ≫ W)
  have hF : couponBraidTrace S V inputs outputs shift f d hV w segs h = F fun a => 𝟙 _ := by
    simp only [F, ite_self, rowMap_id, Category.id_comp]
    rw [couponBraidTrace, ← Category.assoc, scalarTrace_comp_comm]
  have hlin : ∀ c (X : ∀ a, V a ⟶ V a),
      ∑ l, F (Function.update X c (p c l ≫ q c l)) = F (Function.update X c (𝟙 _)) := by
    intro c X
    let φ : ℕ → ∀ a, V a ⟶ V a := fun p a => if p ∈ B.image Fin.val then X a else 𝟙 _
    have hc : ∀ v : V c ⟶ V c,
        rowMap S T (fun p a => if p ∈ B.image Fin.val then Function.update X c v a else 𝟙 _) =
          rowMap S T (Function.update φ (b c) (Function.update X c v)) := fun v =>
      rowMap_congr S _ fun s hs => by
        rcases eq_or_ne s (b c : ℕ) with rfl | hne
        · rw [Function.update_self, if_pos (Finset.mem_image_of_mem _
            (Finset.mem_image_of_mem b (Finset.mem_univ c)))]
        · rw [Function.update_of_ne hne]
          by_cases hsB : s ∈ B.image Fin.val
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hsB
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
            have ha : (T[(b a : ℕ)]).2 = a :=
              Option.some_injective _ ((hlab _ hs).symm.trans (hb a))
            simp only [φ, if_pos hsB]
            exact Function.update_of_ne (fun e => hne (by rw [ha.symm.trans e])) _ _
          · simp only [φ, if_neg hsB]
    simp only [F, hc]
    have hupd : rowMap S T (Function.update φ (b c) (Function.update X c (𝟙 _))) =
        ∑ l, rowMap S T (Function.update φ (b c) (Function.update X c (p c l ≫ q c l))) := by
      rw [← rowMap_update_sum S _ _ T φ _ (by omega)]
      refine rowMap_congr S _ fun s hs => ?_
      rcases eq_or_ne s (b c : ℕ) with rfl | hne
      · have ha : (T[(b c : ℕ)]).2 = c :=
          Option.some_injective _ ((hlab _ hs).symm.trans (hb c))
        simp only [Function.update_self]
        rw [ha]
        simp [hsum]
      · simp only [Function.update_of_ne hne]
    rw [hupd, Preadditive.sum_comp]
    exact (map_sum (AddMonoidHom.mk' (scalarTrace k (X := rowObj S V T))
      fun f g => PivotalCategoryB.scalarTrace_add k hunit f g) _ _).symm
  have hexp := sum_prod_exchange (fun _ _ => (1 : k)) (fun (_ : ι) (_ : Unit) => (1 : k))
    (fun a l => p a l ≫ q a l) (fun a _ => 𝟙 (V a)) F fun c X => by simpa using hlin c X
  simp only [Finset.prod_const_one, one_mul, Fintype.sum_unique] at hexp
  rw [hF, ← hexp]
  refine Finset.sum_congr rfl fun κ _ => ?_
  -- the morphisms of one choice
  set V' := fun a => U a (κ a)
  let P : ∀ a, V a ⟶ V' a := fun a => p a (κ a)
  let Q : ∀ a, V' a ⟶ V a := fun a => q a (κ a)
  let e : ∀ a, V a ⟶ V a := fun a => P a ≫ Q a
  let ε : ∀ a, V' a ⟶ V' a := fun a => Q a ≫ P a
  have he : ∀ a, e a ≫ e a = e a := fun a => by
    simp only [e, P, Q, Category.assoc]
    rw [reassoc_of% hp a (κ a)]
  have hε : ∀ a, ε a ≫ ε a = ε a := fun a => by
    simp only [ε, P, Q, Category.assoc]
    rw [reassoc_of% hq a (κ a)]
  set f' := fun c => rowMap S (inputs c) (fun _ => Q) ≫ f c ≫ rowMap S (outputs c) (fun _ => P)
  set hV' := fun a => hU a (κ a)
  set L' := layerHom S V' inputs outputs shift f' segs
  set W' := wordHom S d V' hV' w (layerBottom outputs shift segs) ≫
    eqToHom (congrArg (rowObj S V') h)
  have hspread := scalarTrace_rowMap_spread inputs S outputs shift hlen hV f e he w segs h hn B hB
  have hspread' := scalarTrace_rowMap_spread inputs S outputs shift hlen hV' f' ε hε w segs h hn B hB
  let q₀ : ℕ → ∀ a, V' a ⟶ V' a := fun p => if IsPassing inputs segs p then fun a => 𝟙 _ else ε
  have hQ : rowMap S T q₀ ≫ L' = L' := by
    rw [rowMap_layerHom inputs S outputs shift f' f' hlen (χ := ε) (χ' := fun a => 𝟙 _)
      (fun c => ?_) segs q₀ (fun _ a => 𝟙 _) (fun p hp => if_pos hp)
      (fun p hp => ⟨if_neg hp, rfl⟩), rowMap_id, Category.comp_id]
    rw [rowMap_id, Category.comp_id]
    simp only [f']
    rw [← Category.assoc, rowMap_comp]
    refine congrArg (fun t => rowMap S (inputs c) t ≫ _) (funext₂ fun _ a => ?_)
    simp only [ε, Q, P, Category.assoc, hq]
  have habsorb : rowMap S T (fun p a => if p ∈ B.image Fin.val then ε a else 𝟙 _) ≫ L' = L' := by
    conv_lhs => rw [← hQ, ← Category.assoc, rowMap_comp]
    conv_rhs => rw [← hQ]
    refine congrArg (· ≫ L') (rowMap_congr S _ fun s hs => ?_)
    by_cases hsB : s ∈ B.image Fin.val
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hsB
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
      have ha : (T[(b a : ℕ)]).2 = a := Option.some_injective _ ((hlab _ hs).symm.trans (hb a))
      simp only [if_pos hsB, q₀]
      revert ha
      generalize (T[(b a : ℕ)]).2 = a'
      rintro rfl
      by_cases hP : IsPassing inputs segs (b a')
      · rw [if_pos hP, Category.comp_id]
        exact hbpass a' hP (κ a')
      · rw [if_neg hP, hε]
    · simp [hsB]
  -- both sides become the trace of the idempotent at every slot
  refine Eq.trans hspread ?_
  let ψ : ℕ → ∀ a, V a ⟶ V a := fun p => if IsPassing inputs segs p then fun a => 𝟙 _ else e
  let ψ' : ℕ → ∀ a, V a ⟶ V a := fun p =>
    if hp : p < n then ψ (Braid.strandPerm w ⟨p, hp⟩ : Fin n) else fun a => 𝟙 _
  have hLe : layerHom S V inputs outputs shift (fun c => f c ≫ rowMap S (outputs c) fun _ => e)
      segs = L ≫ rowMap S (layerBottom outputs shift segs) ψ := by
    rw [← rowMap_layerHom inputs S outputs shift f _ hlen (χ := fun a => 𝟙 _) (χ' := e)
      (fun c => by rw [rowMap_id, Category.id_comp]) segs (fun _ a => 𝟙 _) ψ
      (fun p hp => (if_pos hp).symm) (fun p hp => ⟨rfl, if_neg hp⟩), rowMap_id, Category.id_comp]
  have hL' : L' ≫ rowMap S (layerBottom outputs shift segs) (fun _ => Q) =
      rowMap S T (fun _ => Q) ≫
        layerHom S V inputs outputs shift (fun c => f c ≫ rowMap S (outputs c) fun _ => e) segs :=
    (rowMap_layerHom inputs S outputs shift f' _ hlen (χ := Q) (χ' := Q)
      (fun c => by simp [f', e, rowMap_comp]) segs _ _ (fun _ _ => rfl)
      fun _ _ => ⟨rfl, rfl⟩).symm
  have hW := wordHom_eqToHom_rowMap S hV' hV w h hn (fun _ => Q) (fun _ => Q) fun _ => rfl
  have hWψ := wordHom_eqToHom_rowMap S hV hV w h hn ψ' ψ fun y => by
    funext a
    simp [ψ', y.isLt]
  calc scalarTrace k (rowMap S T (fun _ => e) ≫ L ≫ W)
      = scalarTrace k ((rowMap S T (fun _ => e) ≫ L ≫ W) ≫ rowMap S T ψ') := by
        conv_rhs => rw [scalarTrace_comp_comm, ← Category.assoc, rowMap_comp]
        refine congrArg (fun t => scalarTrace k (rowMap S T t ≫ _)) (funext₂ fun p a => ?_)
        simp only [ψ', ψ]
        split_ifs <;> simp [he]
    _ = scalarTrace k (rowMap S T (fun _ => e) ≫
          layerHom S V inputs outputs shift (fun c => f c ≫ rowMap S (outputs c) fun _ => e)
            segs ≫ W) := by
        simp only [W, Category.assoc] at hWψ ⊢
        rw [hWψ, hLe, Category.assoc]
    _ = scalarTrace k (rowMap S T (fun _ => ε) ≫ L' ≫ W') := by
        rw [show (fun (_ : ℕ) => e) = fun _ a => P a ≫ Q a from rfl, ← rowMap_comp, Category.assoc,
          ← reassoc_of% hL']
        simp only [W, W'] at hW ⊢
        rw [← hW, show (fun (_ : ℕ) => ε) = fun _ a => Q a ≫ P a from rfl,
          ← rowMap_comp S T (fun _ => Q) (fun _ => P), Category.assoc,
          scalarTrace_comp_comm k (rowMap S T fun _ => Q)]
        simp only [Category.assoc]
        rfl
    _ = _ := by
        refine hspread'.symm.trans ?_
        rw [← Category.assoc, habsorb, couponBraidTrace,
          ← Category.assoc (wordHom S d V' hV' w _), scalarTrace_comp_comm]

end FieldTheoryResults.SurgeryHQFT

end
