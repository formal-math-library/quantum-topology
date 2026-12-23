/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.DropLabels
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Segments
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The invariant of a drawing without its unit colours

Dropping the labels coloured by the unit object of degree `1` commutes with words and with levels
of coupons, if the dropped coupons carry identities.  So it does not change the invariant of the
closed braid.

## Main results

* `ShortProofs.SurgeryHQFT.IsDrop.wordHom`: a word and the word of its kept strands.
* `ShortProofs.SurgeryHQFT.IsDrop.layerHom`: a level of coupons and its kept segments.
* `ShortProofs.SurgeryHQFT.couponBraidTrace_drop`: the invariant.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT Braid
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι ι' : Type}
  {V : ι → C} {V' : ι' → C} {pre : ι → Option ι'}

omit [Preadditive C] in
/-- A map in front of two maps side by side. -/
theorem tensor_append {A A' R R' T T' U U' : C} (u : A ⟶ A') (p : R ⟶ R') (q : U ⟶ U')
    (f : T ≅ R ⊗ U) (f' : T' ≅ R' ⊗ U') :
    u ⊗ₘ (f.hom ≫ (p ⊗ₘ q) ≫ f'.inv) =
      (whiskerLeftIso A f ≪≫ (α_ A R U).symm).hom ≫ ((u ⊗ₘ p) ⊗ₘ q) ≫
        (whiskerLeftIso A' f' ≪≫ (α_ A' R' U').symm).inv := by
  simp [← id_tensorHom]

omit [Preadditive C] in
/-- A map to the unit in front of two maps side by side. -/
theorem unit_tensor_append {A R R' T T' U U' : C} (u : A ⟶ 𝟙_ C) (p : R ⟶ R') (q : U ⟶ U')
    (f : T ≅ R ⊗ U) (f' : T' ≅ R' ⊗ U') :
    (u ⊗ₘ (f.hom ≫ (p ⊗ₘ q) ≫ f'.inv)) ≫ (λ_ T').hom =
      (whiskerLeftIso A f ≪≫ (α_ A R U).symm).hom ≫ (((u ⊗ₘ p) ≫ (λ_ R').hom) ⊗ₘ q) ≫ f'.inv := by
  have key : (whiskerLeftIso (𝟙_ C) f' ≪≫ (α_ (𝟙_ C) R' U').symm).inv ≫ (λ_ T').hom =
      (λ_ R').hom ▷ U' ≫ f'.inv := by simp
  rw [tensor_append u p q f f', Category.assoc, Category.assoc, key, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

section

variable (F : C ⥤ C) [F.Monoidal]

omit [Preadditive C] in
/-- A map in front of a moved map. -/
theorem tensor_moved {A A' X X' R R' T T' : C} (u : A ⟶ A') (p : R ⟶ R') (c : X ≅ F.obj A)
    (c' : X' ≅ F.obj A') (mv : T ≅ F.obj R) (mv' : T' ≅ F.obj R') (w : X ⟶ X')
    (hw : c.hom ≫ F.map u ≫ c'.inv = w) :
    w ⊗ₘ (mv.hom ≫ F.map p ≫ mv'.inv) =
      (tensorIso c mv ≪≫ Functor.Monoidal.μIso F A R).hom ≫ F.map (u ⊗ₘ p) ≫
        (tensorIso c' mv' ≪≫ Functor.Monoidal.μIso F A' R').inv := by
  simp only [Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom, Iso.trans_inv,
    tensorIso_inv, Functor.Monoidal.μIso_inv, Functor.Monoidal.map_tensor, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, hw]

omit [Preadditive C] in
/-- A map to the unit in front of a moved map. -/
theorem unit_tensor_moved {A X R R' T T' : C} (u : A ⟶ 𝟙_ C) (p : R ⟶ R') (c : X ≅ F.obj A)
    (mv : T ≅ F.obj R) (mv' : T' ≅ F.obj R') (w : X ⟶ 𝟙_ C)
    (hw : c.hom ≫ F.map u ≫ η F = w) :
    (w ⊗ₘ (mv.hom ≫ F.map p ≫ mv'.inv)) ≫ (λ_ T').hom =
      (tensorIso c mv ≪≫ Functor.Monoidal.μIso F A R).hom ≫ F.map ((u ⊗ₘ p) ≫ (λ_ R').hom) ≫
        mv'.inv := by
  simp only [Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom, Functor.map_comp,
    Functor.Monoidal.map_tensor, Functor.Monoidal.map_leftUnitor, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, ← leftUnitor_naturality,
    ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, hw]

end

omit [Preadditive C] in
/-- Maps side by side and their identifications with their parts. -/
theorem side_by_side_comp {A B A' B' U U₁ U' U₁' T T₁ T' T₁' : C} {M : A ⟶ B} {L : U ⟶ U₁}
    {M' : A' ⟶ B'} {L' : U' ⟶ U₁'} {pa : A ⟶ A'} {qb : B ⟶ B'} {p : U ⟶ U'} {q : U₁ ⟶ U₁'}
    (a : T ≅ A ⊗ U) (b : T₁ ≅ B ⊗ U₁) (a' : T' ≅ A' ⊗ U') (b' : T₁' ≅ B' ⊗ U₁')
    (hM : M ≫ qb = pa ≫ M') (hL : L ≫ q = p ≫ L') :
    (a.hom ≫ (M ⊗ₘ L) ≫ b.inv) ≫ b.hom ≫ (qb ⊗ₘ q) ≫ b'.inv =
      (a.hom ≫ (pa ⊗ₘ p) ≫ a'.inv) ≫ a'.hom ≫ (M' ⊗ₘ L') ≫ b'.inv := by
  simp [hM, hL]

omit [Preadditive C] in
/-- A map to units beside a map and its part. -/
theorem unit_beside_comp {A B U U₁ U' U₁' T T₁ : C} {M : A ⟶ B} {L : U ⟶ U₁} {L' : U' ⟶ U₁'}
    {pa : A ⟶ 𝟙_ C} {qb : B ⟶ 𝟙_ C} {p : U ⟶ U'} {q : U₁ ⟶ U₁'}
    (a : T ≅ A ⊗ U) (b : T₁ ≅ B ⊗ U₁) (hM : M ≫ qb = pa) (hL : L ≫ q = p ≫ L') :
    (a.hom ≫ (M ⊗ₘ L) ≫ b.inv) ≫ b.hom ≫ (qb ⊗ₘ q) ≫ (λ_ U₁').symm.inv =
      (a.hom ≫ (pa ⊗ₘ p) ≫ (λ_ U').symm.inv) ≫ L' := by
  rw [side_by_side_comp a b (λ_ U').symm (λ_ U₁').symm (M' := 𝟙 _) (hM.trans (Category.comp_id pa).symm) hL]
  simp [id_tensorHom]

omit [Preadditive C] [MonoidalCategory C] in
/-- A moved map and its part. -/
theorem moved_comp (F : C ⥤ C) {A B A' B' T T₁ T' T₁' : C} {f : A ⟶ B} {f' : A' ⟶ B'}
    {p : A ⟶ A'} {q : B ⟶ B'} (a : T ≅ F.obj A) (b : T₁ ≅ F.obj B) (a' : T' ≅ F.obj A')
    (b' : T₁' ≅ F.obj B') (h : f ≫ q = p ≫ f') :
    (a.hom ≫ F.map f ≫ b.inv) ≫ b.hom ≫ F.map q ≫ b'.inv =
      (a.hom ≫ F.map p ≫ a'.inv) ≫ a'.hom ≫ F.map f' ≫ b'.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, h]

omit [Preadditive C] [MonoidalCategory C] in
/-- A moved map to a unit. -/
theorem moved_comp_unit (F : C ⥤ C) {A B A' T T₁ T' : C} {f : A ⟶ B} {p : A ⟶ A'} {q : B ⟶ A'}
    (a : T ≅ F.obj A) (b : T₁ ≅ F.obj B) (a' : T' ≅ F.obj A') (h : f ≫ q = p) :
    (a.hom ≫ F.map f ≫ b.inv) ≫ b.hom ≫ F.map q ≫ a'.inv = a.hom ≫ F.map p ≫ a'.inv := by
  simp [← Functor.map_comp_assoc, h]

/-- Isomorphisms with the same morphism identify alike. -/
theorem IsDrop.of_hom_eq {r : List (G × ι)} {r' : List (G × ι')}
    {p p' : rowObj S V r ≅ rowObj S V' r'} (hp : IsDrop S pre r r' p) (h : p.hom = p'.hom) :
    IsDrop S pre r r' p' :=
  Iso.ext h ▸ hp

/-- Parts of two rows side by side. -/
theorem IsDrop.append {r : List (G × ι)} {r' : List (G × ι')} {p : rowObj S V r ≅ rowObj S V' r'}
    (hp : IsDrop S pre r r' p) {s : List (G × ι)} {s' : List (G × ι')}
    {q : rowObj S V s ≅ rowObj S V' s'} (hq : IsDrop S pre s s' q) :
    IsDrop S pre (r ++ s) (r' ++ s')
      (rowAppendIso S V r s ≪≫ tensorIso p q ≪≫ (rowAppendIso S V' r' s').symm) := by
  induction hp with
  | nil =>
    have key : ∀ {A B : C} (f : A ⟶ B),
        f = (λ_ A).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ B).hom := fun f => by simp [id_tensorHom]
    exact hq.of_hom_eq (key _)
  | @kept r r' e a b hb hg h _ ih =>
    exact (IsDrop.kept a b hb hg h ih).of_hom_eq (tensor_append _ _ _ _ _)
  | @dropped r r' e a hb h _ ih =>
    exact (IsDrop.dropped a hb h ih).of_hom_eq (unit_tensor_append _ _ _ _ _)

/-- The isomorphism of moved equal colours is moved to that of the further moved ones. -/
theorem gamma_inv_map_eqToHom (g : G) {a b : G} (hg : a = b) {Y Y' : C} (hY : Y = Y') :
    (S.action.γ g a).inv.app Y ≫
        (S.action.F g).map (eqToHom (show (S.action.F a).obj Y = (S.action.F b).obj Y' by
          rw [hg, hY])) ≫ (S.action.γ g b).hom.app Y' =
      eqToHom (show (S.action.F (g * a)).obj Y = (S.action.F (g * b)).obj Y' by rw [hg, hY]) := by
  subst hg hY
  simp

/-- A moved unit colour moved further. -/
theorem gamma_inv_map_movedUnitIso (g a : G) {Y : C} (h : Y = 𝟙_ C) :
    (S.action.γ g a).inv.app Y ≫ (S.action.F g).map (movedUnitIso S a h).hom ≫
        η (S.action.F g) = (movedUnitIso S (g * a) h).hom := by
  subst h
  have hm : ∀ m : G, (movedUnitIso S m (rfl : 𝟙_ C = 𝟙_ C)).hom = η (S.action.F m) := fun m => by
    simp [movedUnitIso]
  have hu := NatTrans.IsMonoidal.unit (τ := (S.action.γ g a).hom)
  rw [Functor.LaxMonoidal.comp_ε] at hu
  rw [hm, hm, ← cancel_epi (ε (S.action.F (g * a)))]
  conv_lhs => rw [← hu]
  simp [← Functor.map_comp_assoc]

/-- A moved row has the moved part. -/
theorem IsDrop.move (hcol : ∀ a, V a = (pre a).elim (𝟙_ C) V') (g : G) {r : List (G × ι)}
    {r' : List (G × ι')} {p : rowObj S V r ≅ rowObj S V' r'} (hp : IsDrop S pre r r' p) :
    IsDrop S pre (r.map (moveLabel g)) (r'.map (moveLabel g))
      (rowMoveIso S V g r ≪≫ (S.action.F g).mapIso p ≪≫ (rowMoveIso S V' g r').symm) := by
  induction hp with
  | nil =>
    have key : ∀ (F : C ⥤ C) [F.Monoidal], 𝟙 (𝟙_ C) = (Functor.Monoidal.εIso F ≪≫
        F.mapIso (Iso.refl (𝟙_ C)) ≪≫ (Functor.Monoidal.εIso F).symm).hom := fun F _ => by simp
    exact IsDrop.nil.of_hom_eq (key _)
  | @kept r r' e a b hb hg h _ ih =>
    have hY : V a.2 = V' b.2 := by simpa [hb] using hcol a.2
    exact (IsDrop.kept (moveLabel g a) (moveLabel g b) hb (congrArg (g * ·) hg)
      (show (S.action.F (g * a.1)).obj (V a.2) = (S.action.F (g * b.1)).obj (V' b.2) by
        rw [hg, hY]) ih).of_hom_eq
      (tensor_moved _ _ _ _ _ _ _ _ (gamma_inv_map_eqToHom g hg hY))
  | @dropped r r' e a hb h _ ih =>
    exact (IsDrop.dropped (moveLabel g a) hb h ih).of_hom_eq
      (unit_tensor_moved _ _ _ _ _ _ _ (gamma_inv_map_movedUnitIso g a.1 h))

/-- A row of kept labels is its part, in other names. -/
theorem IsDrop.of_map (lift : ι' → ι) (hpre : ∀ b, pre (lift b) = some b)
    (hcol : ∀ a, V a = (pre a).elim (𝟙_ C) V') :
    ∀ r' : List (G × ι'), ∃ h : rowObj S V (r'.map (Prod.map id lift)) = rowObj S V' r',
      IsDrop S pre (r'.map (Prod.map id lift)) r' (eqToIso h)
  | [] => ⟨rfl, IsDrop.nil⟩
  | b :: r' => by
    obtain ⟨h, hd⟩ := IsDrop.of_map lift hpre hcol r'
    have hY : V (lift b.2) = V' b.2 := by simpa [hpre] using hcol (lift b.2)
    refine ⟨congrArg₂ (· ⊗ ·) (congrArg ((S.action.F b.1).obj) hY) h, ?_⟩
    refine (IsDrop.kept (b.1, lift b.2) b (hpre _) rfl
      (congrArg ((S.action.F b.1).obj) hY) hd).of_hom_eq ?_
    have key : ∀ {A A' B B' : C} (e : A = A') (e' : B = B'),
        (eqToHom e ⊗ₘ eqToHom e') = eqToHom (congrArg₂ (· ⊗ ·) e e') := by
      rintro A _ B _ rfl rfl
      simp
    exact key (congrArg ((S.action.F b.1).obj) hY) h

/-- A row of dropped labels has the empty part, the isomorphism of a row of unit colours. -/
theorem IsDrop.of_forall_none : ∀ (r : List (G × ι)) (h : ∀ a ∈ r, V a.2 = 𝟙_ C),
    (∀ a ∈ r, pre a.2 = none) →
      IsDrop S pre r [] (V' := V') (rowUnitIso S V r h : rowObj S V r ≅ 𝟙_ C)
  | [], _, _ => IsDrop.nil
  | a :: r, h, hn =>
    IsDrop.dropped a (hn a List.mem_cons_self) (h a List.mem_cons_self)
      (IsDrop.of_forall_none r _ fun b hb => hn b (List.mem_cons_of_mem a hb))

variable (d : ι → G) (hV : ∀ c, S.grading.component (d c) (V c)) (d' : ι' → G)
  (hV' : ∀ c, S.grading.component (d' c) (V' c)) (hd : ∀ a, d a = (pre a).elim 1 d')
  (hcol : ∀ a, V a = (pre a).elim (𝟙_ C) V')

include hd hcol in
/-- **A word and the word of its kept strands.** -/
theorem IsDrop.wordHom {n n' : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) {r : List (G × ι)}
    {r' : List (G × ι')} {p : rowObj S V r ≅ rowObj S V' r'}, IsDrop S pre r r' p →
    r.length = n → ∀ (K : Fin n → Bool),
    (∀ i : Fin n, (wordRow d w r)[i.val]?.map (fun a => (pre a.2).isSome) = some (K i)) →
    slotRank K n = n' →
    ∃ q, IsDrop S pre (wordRow d w r) (wordRow d' (dropWord n' w K) r') q ∧
      DefectTQFT.wordHom S d V hV w r ≫ q.hom =
        p.hom ≫ DefectTQFT.wordHom S d' V' hV' (dropWord n' w K) r'
  | [], _, _, p, hp, _, _, _, _ =>
    ⟨p, hp, (Category.id_comp p.hom).trans (Category.comp_id p.hom).symm⟩
  | (i, b) :: w, r, r', p, hp, hr, K, hK, hn => by
    have hlen : (wordRow d w r).length = n := by
      rw [DefectTQFT.SurgeryHQFT.length_wordRow, hr]
    have hi : i.val + 1 < n := by omega
    have hK' : ∀ j : Fin n, (wordRow d w r)[j.val]?.map (fun a => (pre a.2).isSome) =
        some ((K ∘ BraidGroup.adjSwap n i) j) := fun j => by
      have h := hK (BraidGroup.adjSwap n i j)
      have e := congrArg (Option.map fun c => (pre c).isSome)
        (getElem?_crossRow_snd (d := d) i b (wordRow d w r) (BraidGroup.adjSwap n i j).val
          (by rw [hlen]; exact hi))
      simp only [Option.map_map, Function.comp_def] at e
      rw [wordRow] at h
      rw [e, show Equiv.swap (i.val) (i.val + 1) (BraidGroup.adjSwap n i j).val = j.val by
        rw [Fin.val_injective.swap_apply (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, hi⟩]
        exact congrArg Fin.val (Equiv.swap_apply_self _ _ j)] at h
      exact h
    have hn' := (slotRank_comp_adjSwap_top K i).trans hn
    obtain ⟨q₀, hq₀, hc₀⟩ := IsDrop.wordHom w hp hr _ hK' hn'
    have hread : ∀ j : Fin n, (pre ((wordRow d w r)[j.val]'(hlen.symm ▸ j.isLt)).2).isSome =
        K (BraidGroup.adjSwap n i j) := fun j => by
      simpa [List.getElem?_eq_getElem (hlen.symm ▸ j.isLt : j.val < (wordRow d w r).length)]
        using hK' j
    have hrank : ((wordRow d w r).take i).countP (fun a => (pre a.2).isSome) = slotRank K i := by
      rw [← slotRank_comp_adjSwap K i (j := i) (by omega),
        show K ∘ BraidGroup.adjSwap n i = _ from funext fun j => (hread j).symm]
      exact (slotRank_eq_countP (fun a : G × ι => (pre a.2).isSome) _ hlen i.val (by omega)).symm
    have h1 : (pre ((wordRow d w r)[i.val]'(by omega)).2).isSome = K ⟨i + 1, hi⟩ := by
      rw [hread ⟨i, by omega⟩]
      exact congrArg K (Equiv.swap_apply_left _ _)
    have h2 : (pre ((wordRow d w r)[i.val + 1]'(by omega)).2).isSome = K ⟨i, by omega⟩ := by
      rw [hread ⟨i + 1, hi⟩]
      exact congrArg K (Equiv.swap_apply_right _ _)
    by_cases h : K ⟨i, by omega⟩ ∧ K ⟨i + 1, hi⟩
    · obtain ⟨q, hq, hc⟩ := IsDrop.crossHom_of_kept d hV d' hV' hd hcol i b hq₀ (by omega)
        (h1.trans h.2) (h2.trans h.1)
      revert q
      rw [hrank, dropWord_cons_of_kept b w hn h.1 h.2]
      intro q hq hc
      refine ⟨q, hq, ?_⟩
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc₀).trans (Category.assoc _ _ _))))
    · obtain ⟨q, hq, hc⟩ := IsDrop.crossHom_of_dropped d hV d' hd i b hq₀ (by omega)
        (fun e => h ⟨h2.symm.trans e.2, h1.symm.trans e.1⟩)
      rw [dropWord_cons_of_dropped b w h]
      refine ⟨q, hq, ?_⟩
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans hc₀)

variable {m m' : ℕ} {inputs outputs : Fin m → List (G × ι)}
  {inputs' outputs' : Fin m' → List (G × ι')} {shift : Fin m → G} {shift' : Fin m' → G}
  {f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)}
  {f' : ∀ c, rowObj S V' (inputs' c) ⟶ rowObj S V' (outputs' c)}
  {sel : Fin m ⊕ (G × ι) → Option (Fin m' ⊕ (G × ι'))}

include hcol in
/-- **A level of coupons and its kept segments.** -/
theorem IsDrop.layerHom
    (hcoupon : ∀ c c', sel (.inl c) = some (.inl c') → shift' c' = shift c ∧
      ∃ p q, IsDrop S pre (inputs c) (inputs' c') p ∧ IsDrop S pre (outputs c) (outputs' c') q ∧
        f c ≫ q.hom = p.hom ≫ f' c')
    (hdropped : ∀ c, sel (.inl c) = none → ∃ p q, IsDrop S (V' := V') pre (inputs c) [] p ∧
      IsDrop S (V' := V') pre (outputs c) [] q ∧ f c ≫ q.hom = p.hom)
    (hkind : ∀ c b, sel (.inl c) ≠ some (.inr b)) (hkind' : ∀ a c, sel (.inr a) ≠ some (.inl c))
    (hpass : ∀ a b, sel (.inr a) = some (.inr b) → a.1 = b.1 ∧ pre a.2 = some b.2)
    (hpass' : ∀ a, sel (.inr a) = none → pre a.2 = none) :
    ∀ segs : List (Fin m ⊕ (G × ι)), ∃ p q,
      IsDrop S pre (layerTop inputs shift segs) (layerTop inputs' shift' (segs.filterMap sel)) p ∧
      IsDrop S pre (layerBottom outputs shift segs)
        (layerBottom outputs' shift' (segs.filterMap sel)) q ∧
      FieldTheoryResults.SurgeryHQFT.layerHom S V inputs outputs shift f segs ≫ q.hom =
        p.hom ≫ FieldTheoryResults.SurgeryHQFT.layerHom S V' inputs' outputs' shift' f' (segs.filterMap sel)
  | [] => ⟨_, _, .nil, .nil, rfl⟩
  | .inl c :: r => by
    obtain ⟨p, q, hp, hq, hc⟩ := IsDrop.layerHom hcoupon hdropped hkind hkind' hpass hpass' r
    rcases hs : sel (.inl c) with _ | c' | b
    · obtain ⟨pc, qc, hpc, hqc, hcc⟩ := hdropped c hs
      rw [List.filterMap_cons_none hs]
      exact ⟨_, _, (hpc.move hcol (shift c)).append hp, (hqc.move hcol (shift c)).append hq,
        unit_beside_comp _ _ (moved_comp_unit _ _ _ _ hcc) hc⟩
    · obtain ⟨hsc, pc, qc, hpc, hqc, hcc⟩ := hcoupon c c' hs
      rw [List.filterMap_cons_some hs]
      simp only [layerTop, layerBottom, FieldTheoryResults.SurgeryHQFT.layerHom]
      generalize shift' c' = g at hsc ⊢
      subst hsc
      exact ⟨_, _, (hpc.move hcol (shift c)).append hp, (hqc.move hcol (shift c)).append hq,
        side_by_side_comp _ _ _ _ (moved_comp _ _ _ _ _ hcc) hc⟩
    · exact absurd hs (hkind c b)
  | .inr a :: r => by
    obtain ⟨p, q, hp, hq, hc⟩ := IsDrop.layerHom hcoupon hdropped hkind hkind' hpass hpass' r
    rcases hs : sel (.inr a) with _ | c | b
    · have hY : V a.2 = 𝟙_ C := by simpa [hpass' a hs] using hcol a.2
      rw [List.filterMap_cons_none hs]
      have h1 := IsDrop.dropped a (hpass' a hs) hY (IsDrop.nil (S := S) (V := V) (V' := V'))
      exact ⟨_, _, h1.append hp, h1.append hq, unit_beside_comp _ _ (Category.id_comp _) hc⟩
    · exact absurd hs (hkind' a c)
    · obtain ⟨hg, hpre⟩ := hpass a b hs
      have hY : V a.2 = V' b.2 := by simpa [hpre] using hcol a.2
      rw [List.filterMap_cons_some hs]
      have h1 := IsDrop.kept a b hpre hg (show (S.action.F a.1).obj (V a.2) =
        (S.action.F b.1).obj (V' b.2) by rw [hg, hY]) (IsDrop.nil (S := S) (V := V) (V' := V'))
      exact ⟨_, _, h1.append hp, h1.append hq,
        side_by_side_comp _ _ _ _ ((Category.id_comp _).trans (Category.comp_id _).symm) hc⟩

variable [RightRigidCategory C] [PivotalCategoryB C]

include hd hcol in
/-- **Dropping unit colours keeps the invariant** of a closed braid with coupons. -/
theorem couponBraidTrace_drop
    (hcoupon : ∀ c c', sel (.inl c) = some (.inl c') → shift' c' = shift c ∧
      ∃ p q, IsDrop S pre (inputs c) (inputs' c') p ∧ IsDrop S pre (outputs c) (outputs' c') q ∧
        f c ≫ q.hom = p.hom ≫ f' c')
    (hdropped : ∀ c, sel (.inl c) = none → ∃ p q, IsDrop S (V' := V') pre (inputs c) [] p ∧
      IsDrop S (V' := V') pre (outputs c) [] q ∧ f c ≫ q.hom = p.hom)
    (hkind : ∀ c b, sel (.inl c) ≠ some (.inr b)) (hkind' : ∀ a c, sel (.inr a) ≠ some (.inl c))
    (hpass : ∀ a b, sel (.inr a) = some (.inr b) → a.1 = b.1 ∧ pre a.2 = some b.2)
    (hpass' : ∀ a, sel (.inr a) = none → pre a.2 = none)
    {n n' : ℕ} (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (hlen : (layerTop inputs shift segs).length = n) (K : Fin n → Bool)
    (hK : ∀ i : Fin n,
      (layerTop inputs shift segs)[i.val]?.map (fun a => (pre a.2).isSome) = some (K i))
    (hn : slotRank K n = n') {w' : List (Fin (n' - 1) × Bool)} (hw : w' = dropWord n' w K)
    {segs' : List (Fin m' ⊕ (G × ι'))} (hsegs : segs' = segs.filterMap sel)
    (h' : wordRow d' w' (layerBottom outputs' shift' segs') = layerTop inputs' shift' segs') :
    couponBraidTrace S V inputs outputs shift f d hV w segs h =
      couponBraidTrace S V' inputs' outputs' shift' f' d' hV' w' segs' h' := by
  subst hw hsegs
  obtain ⟨p, q, hp, hq, hc⟩ :=
    IsDrop.layerHom hcol hcoupon hdropped hkind hkind' hpass hpass' segs
  have hlen' : (layerBottom outputs shift segs).length = n := by
    rw [← DefectTQFT.SurgeryHQFT.length_wordRow (d := d) w, h, hlen]
  obtain ⟨t, ht, hct⟩ := IsDrop.wordHom d hV d' hV' hd hcol w hq hlen' K
    (fun i => by rw [h]; exact hK i) hn
  obtain ⟨e, hpt⟩ := (ht.congr h.symm rfl).unique hp
  have hp' : p.hom = eqToHom (congrArg (rowObj S V) h.symm) ≫ t.hom ≫
      eqToHom (congrArg (rowObj S V') e) := by
    rw [← hpt]
    simp
  rw [couponBraidTrace, couponBraidTrace,
    show DefectTQFT.wordHom S d V hV w (layerBottom outputs shift segs) ≫
        eqToHom (congrArg (rowObj S V) h) ≫
          FieldTheoryResults.SurgeryHQFT.layerHom S V inputs outputs shift f segs =
      q.hom ≫ (DefectTQFT.wordHom S d' V' hV' (dropWord n' w K)
          (layerBottom outputs' shift' (segs.filterMap sel)) ≫
        eqToHom (congrArg (rowObj S V') h') ≫
          FieldTheoryResults.SurgeryHQFT.layerHom S V' inputs' outputs' shift' f'
            (segs.filterMap sel)) ≫ q.inv by
      rw [← cancel_mono q.hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hc, hp', eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, reassoc_of% hct],
    PivotalCategoryB.scalarTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ShortProofs.SurgeryHQFT
