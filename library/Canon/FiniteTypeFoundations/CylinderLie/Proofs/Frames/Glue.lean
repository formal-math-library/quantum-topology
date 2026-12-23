/-
Crossed clasps of the leaves of two deep slots.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.GlueOuter
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SlotBands
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SlotPair
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeletesClasp

/-!
# Crossed clasps of the leaves of two slots

A plat of leaves in the slots of two braids side by side does not see twists which join a leaf of
the first to a leaf of the second, when morphisms as deep as the sum of the two depths may be
replaced by identities: the leaf of the first and that of the second are opened in their slots,
where their clasp is deleted, and the crossings which bring them back to their places carry the
deletion with them.

## Main results

* `FiniteTypeFoundations.LinkedRings.plug_leafPlat_congr_crossed`.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C}

/-- The passes of the arc of a slot to the place `k`. -/
def slotPass (s s' D E : C) {m : ℕ} (k : Fin (m + 1)) :
    (s ⊗ s') ⊗ ((D ⊗ E) ⊗ arcsObj s s' m) ⟶ (D ⊗ E) ⊗ arcsObj s s' (m + 1) :=
  (α_ _ _ _).inv ≫ passLeaf s s' D E ▷ arcsObj s s' m ≫ (α_ _ _ _).hom ≫
    (D ⊗ E) ◁ insArc s s' k

private theorem rowMap_slot_aux (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) {S S₁ D E A W : C}
    (a : 𝟙_ C ⟶ S ⊗ ((D ⊗ E) ⊗ A)) (κ : S ⊗ s ≅ S₁) (h : S₁ ⟶ S₁)
    (δ : S ⊗ (D ⊗ E) ⟶ 𝟙_ C) (ins : (s ⊗ s') ⊗ A ⟶ W) :
    (((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ a) ⊗≫ (𝟙_ C ⊗ S) ◁ (η ▷ ((D ⊗ E) ⊗ A)) ⊗≫
        (𝟙_ C ◁ κ.hom ≫ 𝟙_ C ◁ h ≫ 𝟙_ C ◁ κ.inv) ▷ (s' ⊗ ((D ⊗ E) ⊗ A)) ⊗≫
        (𝟙_ C ⊗ S) ◁ (claspArcs η ev ▷ ((D ⊗ E) ⊗ A)) ⊗≫
        (𝟙_ C ⊗ S) ◁ (passLeaf s s' D E ▷ A) ⊗≫
        𝟙_ C ◁ (δ ▷ ((s ⊗ s') ⊗ A)) ⊗≫ 𝟙_ C ◁ ins) ≫ (λ_ W).hom =
      a ≫ ((ρ_ S).inv ≫ S ◁ η ⊗≫ (κ.hom ≫ h ≫ κ.inv) ▷ s' ⊗≫ S ◁ claspArcs η ev) ▷
          ((D ⊗ E) ⊗ A) ≫
        slotPost ((α_ _ _ _).inv ≫ passLeaf s s' D E ▷ A ≫ (α_ _ _ _).hom ≫ (D ⊗ E) ◁ ins) δ := by
  simp only [slotPost]
  have hδ : (α_ S (D ⊗ E) ((s ⊗ s') ⊗ A)).inv ≫ δ ▷ ((s ⊗ s') ⊗ A) ≫ (λ_ _).hom ≫ ins =
      S ◁ (D ⊗ E) ◁ ins ≫ (α_ S (D ⊗ E) W).inv ≫ δ ▷ W ≫ (λ_ W).hom := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp
  calc _ = a ≫ ((ρ_ S).inv ≫ S ◁ η ⊗≫ (κ.hom ≫ h ≫ κ.inv) ▷ s' ⊗≫ S ◁ claspArcs η ev) ▷
          ((D ⊗ E) ⊗ A) ⊗≫ S ◁ (passLeaf s s' D E ▷ A) ⊗≫
          ((α_ S (D ⊗ E) ((s ⊗ s') ⊗ A)).inv ≫ δ ▷ ((s ⊗ s') ⊗ A) ≫ (λ_ _).hom ≫ ins) := by
        monoidal
    _ = _ := by rw [hδ]; monoidal

/-- A clasped row opened at one of its arcs. -/
theorem exists_slotForm (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) {i m : ℕ} (k : Fin (m + 1))
    {c : ↥(PureBraidGroup (m + 1))} (hc : c ∈ pureLCS (m + 1) i) :
    ∃ (D E : C) (e : 𝟙_ C ⟶ prodList (List.replicate m s) ⊗ ((D ⊗ E) ⊗ arcsObj s s' m))
      (δ : prodList (List.replicate m s) ⊗ (D ⊗ E) ⟶ 𝟙_ C)
      (vc : List (Fin (m + 1 - 1) × Bool))
      (hvc : BraidGroup.mk (m + 1) (FreeGroup.mk vc) ∈ PureBraidGroup (m + 1)),
      (⟨_, hvc⟩ : ↥(PureBraidGroup (m + 1))) ∈ pureLCS (m + 1) i ∧
      clasped η ev (m + 1) (braidMap (List.replicate (m + 1) s) List.length_replicate c) =
        e ≫ slotLeaf η ev (headFamily (positions vc) (List.replicate m s)) ▷
            ((D ⊗ E) ⊗ arcsObj s s' m) ≫ slotPost (slotPass s s' D E k) δ := by
  obtain ⟨D, E, a, δ, κ, w, hw, h⟩ := exists_rowMap_isolate η ev k
  obtain ⟨vc, hvc, hmem, hκ⟩ := exists_braidMap_slot hw hc
  refine ⟨D, E, a, δ, vc, hvc, hmem, ?_⟩
  rw [clasped_eq_rowMap, h]
  simp only [slotLeaf, slotPass, ← hκ]
  refine Eq.trans ?_ (rowMap_slot_aux η ev a κ
    (braidMap (List.replicate (m + 1) s) List.length_replicate c) δ (insArc s s' k))
  monoidal

variable {η : 𝟙_ C ⟶ s ⊗ s'} {ev : s ⊗ s' ⟶ 𝟙_ C}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- The deletion between the opened leaves, carried to their places. -/
theorem deletesClasp_slots {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _))
    {X Xb : C} {F : ∀ a, X ⊗ a ⟶ X ⊗ a} {G : ∀ a, Xb ⊗ a ⟶ Xb ⊗ a}
    (hF : IsHeadFamily i fun a => (β_ X a).inv ≫ F a ≫ (β_ X a).hom)
    (hG : IsHeadFamily j fun a => (β_ Xb a).inv ≫ G a ≫ (β_ Xb a).hom)
    {S R D W Q : C} (bR : Bands R) (bD : Bands D) (bM : Bands W)
    {χ : ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ R ⟶ D ⊗ W}
    (hχ : Carries (((Bands.arc s s' 1).tensor (Bands.arc s s' 2)).tensor bR) (bD.tensor bM) χ)
    (hR : ∀ t ∈ bR.tags, t < 2) (e : S ⟶ (X ⊗ Xb) ⊗ R) (δ : (X ⊗ Xb) ⊗ D ⟶ Q) {n : ℕ}
    (hn : bM.objs.length = n) {p q : Fin n} {r r' : ℕ} (hr : r < 2) (hr' : r' < 2)
    (hp : bM.tags[p.val]? = some (2 + r)) (hq : bM.tags[q.val]? = some (4 + r')) :
    DeletesClasp Ψ bM.objs hn
      (e ≫ ((slotLeaf η ev F ⊗ₘ slotLeaf η ev G) ≫ tensorμ X (s ⊗ s') Xb (s ⊗ s')) ▷ R ≫
        (α_ _ _ _).hom ≫ (X ⊗ Xb) ◁ χ ≫ (α_ _ _ _).inv ≫ δ ▷ W ≫ Q ◁ bM.iso.inv) p q := by
  set b₄ := ((Bands.arc s s' 1).tensor (Bands.arc s s' 2)).tensor bR with hb₄
  have htags : b₄.tags = 2 :: 3 :: 4 :: 5 :: bR.tags := rfl
  obtain ⟨N, hN⟩ : ∃ N, (s :: s' :: s :: s' :: bR.objs).length = N := ⟨_, rfl⟩
  obtain ⟨vg, ht, hvg⟩ := hχ.exists_word (show b₄.objs.length = N from hN)
  have hlen : N = bD.objs.length + n := by
    have h := congrArg List.length ht
    rw [length_permuteBy] at h
    change b₄.tags.length = (bD.tags ++ bM.tags).length at h
    rw [List.length_append, bD.length_tags, bM.length_tags, b₄.length_tags, hn] at h
    exact hN.symm.trans h
  have hT : b₄.tags.length = N := b₄.length_tags.trans hN
  let p₀ : Fin N := ⟨r, by rw [← hN]; simp; omega⟩
  let q₀ : Fin N := ⟨2 + r', by rw [← hN]; simp; omega⟩
  let pT : Fin N := ⟨bD.objs.length + p.val, by omega⟩
  let qT : Fin N := ⟨bD.objs.length + q.val, by omega⟩
  have huniq : ∀ (o : Fin N), o.val < 4 → ∀ i : Fin N,
      b₄.tags[i.val]? = b₄.tags[o.val]? → i = o := fun o ho i h => by
    rw [htags] at h
    have e4 : ∀ k : ℕ, k < 4 → (2 :: 3 :: 4 :: 5 :: bR.tags)[k]? = some (2 + k) := fun k hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [e4 o.val ho] at h
    rcases lt_or_ge i.val 4 with hi | hi
    · rw [e4 i.val hi] at h
      exact Fin.ext (by simpa using h)
    · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 4 := ⟨i.val - 4, by omega⟩
      rw [hk] at h
      have := hR _ (List.mem_of_getElem? (show bR.tags[k]? = some (2 + o.val) from h))
      omega
  have hπ : ∀ (o : Fin N) (_ : o.val < 4) (c : Fin n) (c' : Fin N),
      c'.val = bD.objs.length + c.val → bM.tags[c.val]? = some (2 + o.val) →
        BraidGroup.toPerm N (BraidGroup.mk N (FreeGroup.mk vg)) o = c' := by
    intro o ho c c' hc' hc
    refine toPerm_eq_of_tags hT ht ?_ (huniq o ho)
    show (bD.tags ++ bM.tags)[c'.val]? = b₄.tags[o.val]?
    rw [hc', ← bD.length_tags, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hc,
      htags]
    rcases (by omega : o.val = 0 ∨ o.val = 1 ∨ o.val = 2 ∨ o.val = 3) with h | h | h | h <;>
      rw [h] <;> rfl
  have hM' : (bD.objs ++ bM.objs).length = N := by
    rw [List.length_append, hn]; exact hlen.symm
  have h₀ := deletesClasp_slotLeaves hpair hj hdeep hF hG bR.objs hN p₀ q₀ hr (by simp [q₀])
    (by simp [q₀]; omega)
  have h₁ := h₀.carry (M' := bD.objs ++ bM.objs) hM'
    (χ := show prodList (s :: s' :: s :: s' :: bR.objs) ⟶ prodList (bD.objs ++ bM.objs) from
      b₄.iso.hom ≫ χ ≫ (bD.tensor bM).iso.inv) hvg
    (hπ p₀ (by simp [p₀]; omega) p pT rfl hp)
    (hπ q₀ (by simp [q₀]; omega) q qT rfl (by
      rw [hq]; simp only [q₀]; congr 1; omega))
  have h₂ := h₁.dropPrefix hn (p' := p) (q' := q) rfl rfl ((X ⊗ Xb) ◁ bD.iso.hom ≫ δ)
  intro x y hx hy
  let e' : S ⟶ (X ⊗ Xb) ⊗ prodList bR.objs := e ≫ (X ⊗ Xb) ◁ bR.iso.inv
  have key : e ≫ ((slotLeaf η ev F ⊗ₘ slotLeaf η ev G) ≫ tensorμ X (s ⊗ s') Xb (s ⊗ s')) ▷ R ≫
      (α_ _ _ _).hom ≫ (X ⊗ Xb) ◁ χ ≫ (α_ _ _ _).inv ≫ δ ▷ W ≫ Q ◁ bM.iso.inv =
      e' ≫ (twoArcs (slotLeaf η ev F) (slotLeaf η ev G) bR.objs ≫ (X ⊗ Xb) ◁
          (show prodList (s :: s' :: s :: s' :: bR.objs) ⟶ prodList (bD.objs ++ bM.objs) from
            b₄.iso.hom ≫ χ ≫ (bD.tensor bM).iso.inv)) ≫
        (X ⊗ Xb) ◁ (appendIso bD.objs bM.objs).inv ≫ (α_ _ _ _).inv ≫
          ((X ⊗ Xb) ◁ bD.iso.hom ≫ δ) ▷ prodList bM.objs := by
    have hι : b₄.iso.hom =
        (show prodList (s :: s' :: s :: s' :: bR.objs) ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ R from
          (𝟙 (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList bR.objs)))) ⊗≫
            ((s ⊗ s') ⊗ (s ⊗ s')) ◁ bR.iso.hom)) := by
      show (appendIso [s, s', s, s'] bR.objs).inv ≫
          ((((appendIso [s, s'] [s, s']).inv) ≫
            ((((appendIso [s] [s']).inv) ≫ ((ρ_ s).hom ⊗ₘ (ρ_ s').hom)) ⊗ₘ
              (((appendIso [s] [s']).inv) ≫ ((ρ_ s).hom ⊗ₘ (ρ_ s').hom)))) ⊗ₘ bR.iso.hom) = _
      show (s ◁ (s' ◁ (s ◁ (s' ◁ (λ_ (prodList bR.objs)).inv ≫
              (α_ s' (𝟙_ C) (prodList bR.objs)).inv) ≫ (α_ s (s' ⊗ 𝟙_ C) _).inv) ≫
            (α_ s' (s ⊗ s' ⊗ 𝟙_ C) _).inv) ≫ (α_ s (s' ⊗ s ⊗ s' ⊗ 𝟙_ C) _).inv) ≫
          (((s ◁ (s' ◁ (λ_ (s ⊗ s' ⊗ 𝟙_ C)).inv ≫ (α_ s' (𝟙_ C) _).inv) ≫
              (α_ s (s' ⊗ 𝟙_ C) _).inv) ≫
            (((s ◁ (λ_ (s' ⊗ 𝟙_ C)).inv ≫ (α_ s (𝟙_ C) _).inv) ≫
                ((ρ_ s).hom ⊗ₘ (ρ_ s').hom)) ⊗ₘ
              ((s ◁ (λ_ (s' ⊗ 𝟙_ C)).inv ≫ (α_ s (𝟙_ C) _).inv) ≫
                ((ρ_ s).hom ⊗ₘ (ρ_ s').hom)))) ⊗ₘ bR.iso.hom) =
        (𝟙 (s ⊗ (s' ⊗ (s ⊗ (s' ⊗ prodList bR.objs)))) ⊗≫
          ((s ⊗ s') ⊗ (s ⊗ s')) ◁ bR.iso.hom)
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    have htwo := twoArcs_eq_tensor (slotLeaf η ev F) (slotLeaf η ev G) bR.objs bR.iso.hom
    rw [← hι] at htwo
    have hdrop : (X ⊗ Xb) ◁ (bD.tensor bM).iso.inv ≫ (X ⊗ Xb) ◁ (appendIso bD.objs bM.objs).inv ≫
        (α_ _ _ _).inv ≫ ((X ⊗ Xb) ◁ bD.iso.hom ≫ δ) ▷ prodList bM.objs =
        (α_ _ _ _).inv ≫ δ ▷ W ≫ Q ◁ bM.iso.inv := by
      show (X ⊗ Xb) ◁ ((bD.iso.inv ⊗ₘ bM.iso.inv) ≫ (appendIso bD.objs bM.objs).hom) ≫
        (X ⊗ Xb) ◁ (appendIso bD.objs bM.objs).inv ≫ (α_ _ _ _).inv ≫
          ((X ⊗ Xb) ◁ bD.iso.hom ≫ δ) ▷ prodList bM.objs = _
      rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, MonoidalCategory.tensorHom_def',
        MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
      calc _ = (X ⊗ Xb) ◁ D ◁ bM.iso.inv ≫ (α_ _ _ _).inv ≫
            ((X ⊗ Xb) ◁ (bD.iso.inv ≫ bD.iso.hom)) ▷ prodList bM.objs ≫ δ ▷ _ := by monoidal
        _ = _ := by simp
    have split : ∀ {A A₁ A₂ A₃ B V : C} (E : S ⟶ A) (T : A ⟶ (X ⊗ Xb) ⊗ A₁) (ι : A₁ ⟶ A₂)
        (J : A₃ ⟶ B) (U : A ⟶ (X ⊗ Xb) ⊗ A₂) (K : A₂ ⟶ A₃) (rest : (X ⊗ Xb) ⊗ B ⟶ V)
        (fin : (X ⊗ Xb) ⊗ A₃ ⟶ V), T ≫ (X ⊗ Xb) ◁ ι = U → (X ⊗ Xb) ◁ J ≫ rest = fin →
        E ≫ (T ≫ (X ⊗ Xb) ◁ (ι ≫ K ≫ J)) ≫ rest = E ≫ U ≫ (X ⊗ Xb) ◁ K ≫ fin := by
      intro A A₁ A₂ A₃ B V E T ι J U K rest fin h h'
      subst h h'
      simp
    refine Eq.trans ?_ (split e' _ _ _ _ χ _ _ htwo hdrop).symm
    simp only [e', Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [key]
  refine (SlotEq.of_eq ?_).trans ((h₂ x y hx hy).comp_left e')
  simp only [Category.assoc]

include hpair in
/-- A clasp of a leaf of each slot is deleted below the plat. -/
theorem plugBelow_deletes {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _)) {Z : C} {m n N : ℕ}
    {L : List C} (hN : (L ++ legsList s s' (m + n)).length = N) (ι : Z ⟶ prodList L)
    {c : ↥(PureBraidGroup m)} (hc : c ∈ pureLCS m i) {d : ↥(PureBraidGroup n)}
    (hd : d ∈ pureLCS n j) (a b : Fin N) (ha : L.length ≤ a.val) (ha' : a.val < L.length + 2 * m)
    (hb : L.length + 2 * m ≤ b.val) (x y : ↥(PureBraidGroup N))
    (hx : (x : BraidGroup N) = PureBraidGroup.A a b) (hy : y ∈ Subgroup.normalClosure {x}) :
    SlotEq Ψ (plugBelow η ev (besideBraid c d) ι ≫ braidMap (L ++ legsList s s' (m + n)) hN y)
      (plugBelow η ev (besideBraid c d) ι) := by
  have hb' : b.val < L.length + 2 * (m + n) := by
    have hlt := b.isLt
    have hlen := hN
    rw [List.length_append, length_legsList] at hlen
    omega
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  let k : Fin (m + 1) := ⟨(a.val - L.length) / 2, by omega⟩
  let k' : Fin (n + 1) := ⟨(b.val - (L.length + 2 * (m + 1))) / 2, by omega⟩
  obtain ⟨D, E, e, δ, vc, hvc, hc', hA⟩ := exists_slotForm η ev k hc
  obtain ⟨D', E', e', δ', vd, hvd, hd', hB⟩ := exists_slotForm η ev k' hd
  let τ : Fin (m + 1) → ℕ := fun o => if o = k then 1 else 0
  let τ' : Fin (n + 1) → ℕ := fun o => if o = k' then 2 else 0
  let bL := Bands.ofList L 0
  let bM := bL.tensor (Bands.arcs s s' (Fin.append τ τ'))
  let dD := (Bands.single D 0).tensor (Bands.single E 0)
  let dD' := (Bands.single D' 0).tensor (Bands.single E' 0)
  let A₀ := Bands.arcs s s' fun _ : Fin m => 0
  let B₀ := Bands.arcs s s' fun _ : Fin n => 0
  have hg : Carries ((Bands.arc s s' 1).tensor (dD.tensor A₀)) (dD.tensor (Bands.arcs s s' τ))
      (slotPass s s' D E k) := by
    have h := carries_insArc (s := s) (s' := s') k τ
    rw [show τ k = 1 from if_pos rfl, show (fun o => τ (k.succAbove o)) = fun _ => 0 from
      funext fun o => if_neg (Fin.succAbove_ne k o)] at h
    exact (Carries.associator _ _ _).inv.comp <| ((carries_passLeaf _ _ _).whiskerRight _).comp <|
      (Carries.associator _ _ _).comp <| h.whiskerLeft dD
  have hg' : Carries ((Bands.arc s s' 2).tensor ((dD'.tensor B₀).tensor bL))
      (dD'.tensor ((Bands.arcs s s' τ').tensor bL))
      ((α_ _ _ _).inv ≫ slotPass s s' D' E' k' ▷ prodList L ≫ (α_ _ _ _).hom) := by
    have h := carries_insArc (s := s) (s' := s') k' τ'
    rw [show τ' k' = 2 from if_pos rfl, show (fun o => τ' (k'.succAbove o)) = fun _ => 0 from
      funext fun o => if_neg (Fin.succAbove_ne k' o)] at h
    have h' : Carries ((Bands.arc s s' 2).tensor (dD'.tensor B₀))
        (dD'.tensor (Bands.arcs s s' τ')) (slotPass s s' D' E' k') :=
      (Carries.associator _ _ _).inv.comp <| ((carries_passLeaf _ _ _).whiskerRight _).comp <|
        (Carries.associator _ _ _).comp <| h.whiskerLeft dD'
    exact (Carries.associator _ _ _).inv.comp <| (h'.whiskerRight bL).comp
      (Carries.associator _ _ _)
  let φ : arcsObj s s' (m + 1) ⊗ (arcsObj s s' (n + 1) ⊗ prodList L) ⟶
      prodList L ⊗ arcsObj s s' (m + 1 + (n + 1)) :=
    (α_ _ _ _).inv ≫ (β_ _ (prodList L)).hom ≫ prodList L ◁ (rowsIso s s' (m + 1) (n + 1)).hom
  have hφ : Carries ((Bands.arcs s s' τ).tensor ((Bands.arcs s s' τ').tensor bL)) bM φ :=
    (Carries.associator _ _ _).inv.comp
      ((Carries.crossPair true _ bL).comp ((carries_rowsIso τ τ').whiskerLeft bL))
  let bR := (dD.tensor A₀).tensor ((dD'.tensor B₀).tensor bL)
  let bD := dD.tensor dD'
  have hχ : Carries (((Bands.arc s s' 1).tensor (Bands.arc s s' 2)).tensor bR) (bD.tensor bM)
      ((tensorδ _ _ _ _ ≫ (slotPass s s' D E k ⊗ₘ
          ((α_ _ _ _).inv ≫ slotPass s s' D' E' k' ▷ prodList L ≫ (α_ _ _ _).hom)) ≫
        tensorμ _ _ _ _) ≫ ((D ⊗ E) ⊗ (D' ⊗ E')) ◁ φ) :=
    ((Carries.tensorδ _ _ _ _).comp ((hg.tensor hg').comp (Carries.tensorμ _ _ _ _))).comp
      (hφ.whiskerLeft bD)
  have hR : ∀ t ∈ bR.tags, t < 2 := by
    intro t ht
    change t ∈ (([0] ++ [0]) ++ arcTags fun _ : Fin m => 0) ++
      ((([0] ++ [0]) ++ arcTags fun _ : Fin n => 0) ++ List.replicate L.length 0) at ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ((rfl | rfl) | h) | ((rfl | rfl) | h) | h <;>
      first
      | omega
      | exact lt_two_of_mem_arcTags h
      | (rw [(List.mem_replicate.1 h).2]; omega)
  have hn' : bM.objs.length = N := hN
  have hread : ∀ (o : Fin (m + 1 + (n + 1))) (r : ℕ) (c : Fin N), r < 2 →
      c.val = L.length + (2 * o.val + r) →
        bM.tags[c.val]? = some (2 * Fin.append τ τ' o + r) := by
    intro o r c hr hc
    show (List.replicate L.length 0 ++ arcTags (Fin.append τ τ'))[c.val]? = _
    rw [List.getElem?_append_right (by simp [hc]), List.length_replicate, hc,
      Nat.add_sub_cancel_left]
    exact getElem?_arcTags _ o r hr
  have hp := hread (Fin.castAdd (n + 1) k) ((a.val - L.length) % 2) a (by omega)
    (by simp only [Fin.val_castAdd, k]; omega)
  have hq := hread (Fin.natAdd (m + 1) k') ((b.val - (L.length + 2 * (m + 1))) % 2) b (by omega)
    (by simp only [Fin.val_natAdd, k']; omega)
  rw [Fin.append_left, show τ k = 1 from if_pos rfl] at hp
  rw [Fin.append_right, show τ' k' = 2 from if_pos rfl] at hq
  let δδ := tensorδ (prodList (List.replicate m s)) (D ⊗ E) (prodList (List.replicate n s))
    (D' ⊗ E') ≫ (δ ⊗ₘ δ') ≫ (λ_ (𝟙_ C)).hom
  let pre : Z ⟶ 𝟙_ C ⊗ (𝟙_ C ⊗ prodList L) :=
    ι ≫ (λ_ (prodList L)).inv ≫ 𝟙_ C ◁ (λ_ (prodList L)).inv
  have hdel := deletesClasp_slots hpair hj hdeep
    (isHeadFamily_headFamily (La := List.replicate m s) (by simp) hvc hc')
    (isHeadFamily_headFamily (La := List.replicate n s) (by simp) hvd hd')
    bR bD bM hχ hR
    (pre ≫ (e ⊗ₘ (e' ▷ prodList L ≫ (α_ _ _ _).hom)) ≫ tensorμ _ _ _ _) δδ hn'
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hp hq x y hx hy
  have hbelow : plugBelow η ev (besideBraid c d) ι =
      ((pre ≫ (e ⊗ₘ (e' ▷ prodList L ≫ (α_ _ _ _).hom)) ≫ tensorμ _ _ _ _) ≫
        ((slotLeaf η ev (headFamily (positions vc) (List.replicate m s)) ⊗ₘ
            slotLeaf η ev (headFamily (positions vd) (List.replicate n s))) ≫
              tensorμ _ _ _ _) ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ ((tensorδ _ _ _ _ ≫ (slotPass s s' D E k ⊗ₘ
              ((α_ _ _ _).inv ≫ slotPass s s' D' E' k' ▷ prodList L ≫ (α_ _ _ _).hom)) ≫
            tensorμ _ _ _ _) ≫ ((D ⊗ E) ⊗ (D' ⊗ E')) ◁ φ) ≫ (α_ _ _ _).inv ≫ δδ ▷ _ ≫
              𝟙_ C ◁ bM.iso.inv) ≫ (λ_ _).hom := by
    have hts := tensor_slots e (e' ▷ prodList L ≫ (α_ _ _ _).hom)
      (slotLeaf η ev (headFamily (positions vc) (List.replicate m s)))
      (slotLeaf η ev (headFamily (positions vd) (List.replicate n s))) (slotPass s s' D E k)
      ((α_ _ _ _).inv ≫ slotPass s s' D' E' k' ▷ prodList L ≫ (α_ _ _ _).hom) δ δ'
    rw [← slot_whiskerRight, ← hA, ← hB] at hts
    obtain ⟨fa, hfa⟩ : ∃ fa, fa = clasped η ev (m + 1)
      (braidMap (List.replicate (m + 1) s) List.length_replicate c) := ⟨_, rfl⟩
    obtain ⟨fb, hfb⟩ : ∃ fb, fb = clasped η ev (n + 1)
      (braidMap (List.replicate (n + 1) s) List.length_replicate d) := ⟨_, rfl⟩
    rw [← hfa, ← hfb] at hts
    have hstep : plugBelow η ev (besideBraid c d) ι =
        pre ≫ (fa ⊗ₘ fb ▷ prodList L) ≫ φ ≫ bM.iso.inv := by
      have hβ : (λ_ (prodList L)).inv ≫ 𝟙_ C ◁ (λ_ (prodList L)).inv ≫
          (fa ⊗ₘ fb ▷ prodList L) ≫ (α_ _ _ _).inv ≫ (β_ _ (prodList L)).hom =
          (ρ_ (prodList L)).inv ≫ prodList L ◁ ((λ_ (𝟙_ C)).inv ≫ (fa ⊗ₘ fb)) := by
        rw [← tensorHom_id fb, associator_inv_naturality_assoc,
          BraidedCategory.braiding_naturality, id_tensorHom, MonoidalCategory.whiskerLeft_comp]
        have hu := BraidedCategory.braiding_naturality_left (λ_ (𝟙_ C)).inv (prodList L)
        rw [braiding_tensorUnit_left] at hu
        calc _ = (λ_ (prodList L)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ prodList L ≫
              (β_ (𝟙_ C ⊗ 𝟙_ C) (prodList L)).hom) ≫ prodList L ◁ (fa ⊗ₘ fb) := by
              simp only [← Category.assoc]
              congr 2
              monoidal
          _ = _ := by rw [hu]; simp
      show (ρ_ Z).inv ≫ Z ◁ clasped η ev (m + 1 + (n + 1)) _ ≫
          (ι ⊗ₘ (legsIso s s' (m + 1 + (n + 1))).inv) ≫ (appendIso L _).hom = _
      rw [clasped_besideBraid, ← hfa, ← hfb]
      show _ = pre ≫ (fa ⊗ₘ fb ▷ prodList L) ≫ φ ≫
        ((𝟙 (prodList L) ⊗ₘ (legsIso s s' (m + 1 + (n + 1))).inv) ≫ (appendIso L _).hom)
      simp only [pre, φ, Category.assoc]
      rw [reassoc_of% hβ, MonoidalCategory.tensorHom_def' ι, id_tensorHom]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
      rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    rw [hstep, hts]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [leftUnitor_naturality, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      leftUnitor_naturality_assoc]
  rw [hbelow]
  have pass : ∀ {B : C} (P : Z ⟶ 𝟙_ C ⊗ B) (f : B ⟶ B),
      (P ≫ (λ_ B).hom) ≫ f = (P ≫ 𝟙_ C ◁ f) ≫ (λ_ B).hom := fun P f => by simp
  exact (SlotEq.of_eq (pass _ _)).trans (hdel.comp_right (λ_ _).hom)

include hpair in
/-- **Crossed clasps of the leaves of two slots cost the sum of the depths**, whatever the caps
under the leaves. -/
theorem plug_leafPlat_congr_crossed {i j : ℕ} (hj : 1 ≤ j)
    (hdeep : ∀ (L : List C) f, IsDeepMap (i + j) L f → SlotEq Ψ f (𝟙 _)) {Z T : C} {m n N : ℕ}
    {L : List C} (hN : (L ++ legsList s s' (m + n)).length = N) (ι : Z ⟶ prodList L)
    (τ : prodList L ⟶ T) (κ : Fin (m + n) → (s ⊗ s' ⟶ 𝟙_ C))
    {c : ↥(PureBraidGroup m)} (hc : c ∈ pureLCS m i) {d : ↥(PureBraidGroup n)}
    (hd : d ∈ pureLCS n j) {x y : ↥(PureBraidGroup N)}
    (h : x⁻¹ * y ∈ Subgroup.normalClosure {z : ↥(PureBraidGroup N) | ∃ a b : Fin N,
      L.length ≤ a.val ∧ a.val < L.length + 2 * m ∧ L.length + 2 * m ≤ b.val ∧
        (z : BraidGroup N) = PureBraidGroup.A a b}) :
    SlotEq Ψ (plug η ev (besideBraid c d) (leafPlat hN ι x τ κ))
      (plug η ev (besideBraid c d) (leafPlat hN ι y τ κ)) := by
  refine slotEq_plug_leafPlat_of_deletes η ev (besideBraid c d) hN ι τ κ
    (R := fun a b => L.length ≤ a.val ∧ a.val < L.length + 2 * m ∧ L.length + 2 * m ≤ b.val)
    (fun a b hab => plugBelow_deletes hpair hj hdeep hN ι hc hd a b hab.1 hab.2.1 hab.2.2) ?_
  simpa only [and_assoc] using h

end FiniteTypeFoundations.LinkedRings

end
