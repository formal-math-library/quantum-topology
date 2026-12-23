/-
Signs and free leaves from doubled leaves.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DoubledLeaves

/-!
# Signs and free leaves from doubled leaves

Let the linear maps of places agree, on elements of trees, with their restrictions and with some
doublings: a free leaf of framing `0` into a ring and the opposite ring; a free leaf into two free
leaves; a free leaf of some framing other than `0` into a clasped pair; two free leaves of framing
`0` into a positive and a negative pair. Then a free leaf kills the element of a tree, and
changing a sign negates it.

## Main definitions

* `CylinderLie.RestrictsTrees`, `CylinderLie.DoublesTrees`: the two hypotheses.

## Main results

* `CylinderLie.DoublesTrees.apply_free`, `CylinderLie.DoublesTrees.exists_smul_positive`.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi Jacobi.Diagram ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra ChordRoot

variable {g k : ℕ} {W : Type*} [AddCommGroup W] [Module ℚ W]
  (φ : ∀ {n : ℕ}, (Fin n → LeafSite g n) → DrinfeldKohnoLieAlgebra ℚ n →ₗ[ℚ] W)

/-- On trees with `k` vertices the maps depend only on the places of the strands of the legs. -/
def RestrictsTrees (k : ℕ) : Prop :=
  ∀ {m} (col : Fin m → LeafSite g m), IsFramePlaces col →
    ∀ (f : Fin (k + 2) → Fin m), Function.Injective f →
    ∀ D : Diagram (Fin k) (Fin (k + 2)), D.Connected → ¬ D.HasCycle → ∀ i,
      φ col (fromRoot (genFamily ℚ) (f i) (D.word ℚ f (Sum.inr i))) =
        φ (fun a => (col (f a)).restrict f)
          (fromRoot (genFamily ℚ) i (D.word ℚ id (Sum.inr i)))

/-- `col₂` is a doubling of `col` at `i` for the trees with `k` vertices. -/
def DoublesAt (col : Fin (k + 2) → LeafSite g (k + 2))
    (col₂ : Fin (k + 2 + 1) → LeafSite g (k + 2 + 1)) (i : Fin (k + 2)) : Prop :=
  ∀ ψ : DrinfeldKohnoLieAlgebra ℚ (k + 2) →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ (k + 2 + 1),
    (∀ p q, p ≠ q → ψ (genFamily ℚ p q) = ∑ a ∈ strandsOver (doubling i) p,
      ∑ b ∈ strandsOver (doubling i) q, genFamily ℚ a b) →
    ∀ D : Diagram (Fin k) (Fin (k + 2)), D.Connected → ¬ D.HasCycle → ∀ l,
      φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
        φ col₂ (ψ (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))))

/-- On trees with `k` vertices the maps agree with the doublings of a ring, of a free leaf, of a
clasped pair as one leaf and of two pairs as two leaves. -/
structure DoublesTrees (k : ℕ) : Prop where
  ring : ∀ (col : Fin (k + 2) → LeafSite g (k + 2)) (i : Fin (k + 2))
    (u : LeafSite g (k + 2)), IsFramePlaces col → col i = .free 0 → u.IsRing →
    DoublesAt φ col (doubleLeaf col i (u.move Fin.castSucc) (u.flip.move Fin.castSucc)) i
  free : ∀ (col : Fin (k + 2) → LeafSite g (k + 2)) (i : Fin (k + 2)) (t t' : ℤ),
    IsFramePlaces col → col i = .free (t + t') →
    DoublesAt φ col (doubleLeaf col i (.free t) (.free t')) i
  pair : ∃ t : ℤ, t ≠ 0 ∧ ∀ (col : Fin (k + 2) → LeafSite g (k + 2)) (i : Fin (k + 2)),
    IsFramePlaces col → col i = .free t →
    DoublesAt φ col (doubleLeaf col i (.pair (Fin.last _) true) (.pair i.castSucc true)) i
  pairs : ∀ (col : Fin (k + 2) → LeafSite g (k + 2)) (a b : Fin (k + 2)),
    IsFramePlaces col → a ≠ b → col a = .free 0 → col b = .free 0 →
    ∀ (ψ : DrinfeldKohnoLieAlgebra ℚ (k + 2) →ₗ⁅ℚ⁆ DrinfeldKohnoLieAlgebra ℚ (k + 2 + 1))
      (ψ' : DrinfeldKohnoLieAlgebra ℚ (k + 2 + 1) →ₗ⁅ℚ⁆
        DrinfeldKohnoLieAlgebra ℚ (k + 2 + 1 + 1)),
    (∀ p q, p ≠ q → ψ (genFamily ℚ p q) = ∑ x ∈ strandsOver (doubling a) p,
      ∑ y ∈ strandsOver (doubling a) q, genFamily ℚ x y) →
    (∀ p q, p ≠ q → ψ' (genFamily ℚ p q) = ∑ x ∈ strandsOver (doubling b.castSucc) p,
      ∑ y ∈ strandsOver (doubling b.castSucc) q, genFamily ℚ x y) →
    ∀ D : Diagram (Fin k) (Fin (k + 2)), D.Connected → ¬ D.HasCycle → ∀ l,
      φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
        φ (doublePair col a b) (ψ' (ψ (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l)))))

variable {φ} {D : Diagram (Fin k) (Fin (k + 2))} (hc : D.Connected) (hD : ¬ D.HasCycle)

include hc hD

/-- A doubling adds the values of the two copies. -/
theorem DoublesAt.apply_eq_add (hrestrict : RestrictsTrees φ k)
    {col : Fin (k + 2) → LeafSite g (k + 2)} {col₂ : Fin (k + 2 + 1) → LeafSite g (k + 2 + 1)}
    {i : Fin (k + 2)} (h₂ : IsFramePlaces col₂) (h : DoublesAt φ col col₂ i) (l : Fin (k + 2)) :
    φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
      φ (fun a => (col₂ (Fin.castSucc a)).restrict Fin.castSucc)
          (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) +
        φ (fun a => (col₂ (Function.update Fin.castSucc i (Fin.last _) a)).restrict
            (Function.update Fin.castSucc i (Fin.last _)))
          (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) := by
  obtain ⟨l', hl'⟩ := exists_ne i
  have hroot : ∀ l₁ : Fin (k + 2),
      fromRoot (genFamily ℚ) l₁ (D.word ℚ id (Sum.inr l₁)) =
        fromRoot (genFamily ℚ) l' (D.word ℚ id (Sum.inr l')) := fun l₁ =>
    lift_word_eq_lift_word isInfinitesimalBraid_genFamily hc hD Function.injective_id l₁ l'
  simp only [hroot l]
  obtain ⟨ψ, hψ⟩ := exists_cable (R := ℚ) (doubling i)
  rw [h ψ hψ D hc hD l', show fromRoot (genFamily ℚ) l' (D.word ℚ id (Sum.inr l')) =
      fromRoot (genFamily ℚ) (id l') (D.word ℚ id (Sum.inr l')) from rfl,
    cable_word_eq_add hc hD Function.injective_id hl'.symm hψ, map_add]
  refine congrArg₂ (· + ·) (hrestrict col₂ h₂ _ (Fin.castSucc_injective _) D hc hD l') ?_
  have hs := hrestrict col₂ h₂ _ (injective_update_castSucc i) D hc hD l'
  rw [Function.update_of_ne hl'] at hs
  exact hs

/-- The value is that at any root. -/
theorem apply_root (col : Fin (k + 2) → LeafSite g (k + 2)) (l l' : Fin (k + 2)) :
    φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
      φ col (fromRoot (genFamily ℚ) l' (D.word ℚ id (Sum.inr l'))) :=
  congrArg (φ col)
    (lift_word_eq_lift_word isInfinitesimalBraid_genFamily hc hD Function.injective_id l l')

variable (hrestrict : RestrictsTrees φ k) (hdouble : DoublesTrees φ k)

include hrestrict hdouble

/-- **A free leaf kills the element of a tree.** -/
theorem DoublesTrees.apply_free {col : Fin (k + 2) → LeafSite g (k + 2)}
    (hcol : IsFramePlaces col) {i : Fin (k + 2)} {t : ℤ} (hi : col i = .free t)
    (l : Fin (k + 2)) : φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) = 0 := by
  have hnot : ∀ b σ, col i ≠ .pair b σ := fun b σ e => by simp [hi] at e
  let F : ℤ → W := fun s =>
    φ (Function.update col i (.free s)) (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l)))
  have hupd : ∀ s, IsFramePlaces (Function.update col i (.free s)) := fun s =>
    hcol.update hnot fun b σ e => by cases e
  have hnot' : ∀ s b σ, Function.update col i (.free s) i ≠ .pair b σ := fun s b σ e => by
    simp at e
  have hadd : ∀ s s', F (s + s') = F s + F s' := by
    intro s s'
    have hp : ∀ (r : ℤ) b σ, (LeafSite.free r : LeafSite g (k + 2 + 1)) ≠ .pair b σ :=
      fun r b σ => by simp
    have h₂ := (hupd (s + s')).doubleLeaf (hnot' _) (Or.inl ⟨hp s, hp s'⟩)
    have h := DoublesAt.apply_eq_add hc hD hrestrict h₂
      (hdouble.free _ i s s' (hupd _) (Function.update_self _ _ _)) l
    rw [restrict_doubleLeaf_fst, restrict_doubleLeaf_snd (hupd _) (hnot' _)] at h
    simpa [F, LeafSite.restrict] using h
  have hzero : F 0 = 0 := by simpa using hadd 0 0
  obtain ⟨t₀, ht₀, hpair⟩ := hdouble.pair
  have ht : F t₀ = 0 := by
    have h₂ := (hupd t₀).doubleLeaf (hnot' _) (u := .pair (Fin.last _) true)
      (v := .pair i.castSucc true) (.inr ⟨true, rfl, rfl⟩)
    have h := DoublesAt.apply_eq_add hc hD hrestrict h₂
      (hpair _ i (hupd _) (Function.update_self _ _ _)) l
    rw [restrict_doubleLeaf_fst, restrict_doubleLeaf_snd (hupd _) (hnot' _),
      restrict_pair_of_forall_ne (fun j => (Fin.castSucc_lt_last j).ne),
      restrict_pair_of_forall_ne (fun j e => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self] at e
          exact (Fin.castSucc_lt_last j).ne e.symm
        · rw [Function.update_of_ne hj] at e
          exact hj (Fin.castSucc_injective _ e))] at h
    simp only [Function.update_idem] at h
    simpa [F, hzero] using h.trans (congrArg₂ (· + ·) hzero hzero)
  let Fhom : ℤ →+ W := { toFun := F, map_zero' := hzero, map_add' := hadd }
  have hsmul : ∀ s : ℤ, F s = (s : ℚ) • F 1 := fun s => by
    have h := map_zsmul Fhom s 1
    rw [smul_eq_mul, mul_one] at h
    rw [Int.cast_smul_eq_zsmul]
    exact h
  have h1 : F 1 = 0 := by
    have := (hsmul t₀).symm.trans ht
    exact (smul_eq_zero.mp this).resolve_left (Int.cast_ne_zero.mpr ht₀)
  have := hsmul t
  rw [h1, smul_zero] at this
  simpa [F, ← hi, Function.update_eq_self] using this

/-- Changing the sign of a ring negates. -/
theorem DoublesTrees.apply_flip_ring {col : Fin (k + 2) → LeafSite g (k + 2)}
    (hcol : IsFramePlaces col) {i : Fin (k + 2)} (hi : (col i).IsRing) (l : Fin (k + 2)) :
    φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
      -φ (Function.update col i (col i).flip)
        (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) := by
  have h₀ : IsFramePlaces (Function.update col i (.free 0)) :=
    hcol.update hi.ne_pair fun b σ e => by cases e
  have hnot : ∀ b σ, Function.update col i (.free 0) i ≠ .pair b σ := fun b σ e => by simp at e
  have h₂ := h₀.doubleLeaf hnot (u := (col i).move Fin.castSucc)
    (v := (col i).flip.move Fin.castSucc) (.inl ⟨fun b σ e => by
      cases hw : col i <;> simp [hw, LeafSite.move, LeafSite.IsRing] at e hi,
      fun b σ e => by
        cases hw : col i <;> simp [hw, LeafSite.move, LeafSite.flip, LeafSite.IsRing] at e hi⟩)
  have h := DoublesAt.apply_eq_add hc hD hrestrict h₂
    (hdouble.ring _ i (col i) h₀ (Function.update_self _ _ _) hi) l
  rw [restrict_doubleLeaf_fst, restrict_doubleLeaf_snd h₀ hnot,
    apply_free hc hD hrestrict hdouble h₀ (Function.update_self _ _ _),
    restrict_move (Fin.castSucc_injective _) fun _ _ _ => rfl,
    restrict_move (injective_update_castSucc i) fun b σ e => by
      cases hw : col i <;> simp [hw, LeafSite.flip, LeafSite.IsRing] at e hi,
    Function.update_idem, Function.update_idem, Function.update_eq_self] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Changing the sign of a pair negates. -/
theorem DoublesTrees.apply_flip_pair {col : Fin (k + 2) → LeafSite g (k + 2)}
    (hcol : IsFramePlaces col) {a b : Fin (k + 2)} (hab : a ≠ b) (ha : col a = .pair b false)
    (hk : 0 < k) (l : Fin (k + 2)) :
    φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
      -φ (Function.update (Function.update col a (.pair b true)) b (.pair a true))
        (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) := by
  have hb : col b = .pair a false := (hcol a b false ha).2
  obtain ⟨col₀, hcol₀⟩ : ∃ c : Fin (k + 2) → LeafSite g (k + 2),
      c = Function.update (Function.update col a (.free 0)) b (.free 0) := ⟨_, rfl⟩
  have h₀a : col₀ a = .free 0 := by
    rw [hcol₀, Function.update_of_ne hab, Function.update_self]
  have h₀b : col₀ b = .free 0 := by rw [hcol₀, Function.update_self]
  have h₀ : IsFramePlaces col₀ := by
    intro x y σ e
    rw [hcol₀] at e ⊢
    rcases eq_or_ne x b with rfl | hxb
    · simp at e
    rcases eq_or_ne x a with rfl | hxa
    · simp [hab] at e
    simp only [Function.update_of_ne hxb, Function.update_of_ne hxa] at e
    obtain ⟨hne, hy⟩ := hcol x y σ e
    have hyb : y ≠ b := fun e' => hxa (LeafSite.pair.inj (hy.symm.trans (e' ▸ hb))).1
    have hya : y ≠ a := fun e' => hxb (LeafSite.pair.inj (hy.symm.trans (e' ▸ ha))).1
    exact ⟨hne, by rw [Function.update_of_ne hyb, Function.update_of_ne hya, hy]⟩
  have hna : ∀ c σ, col₀ a ≠ .pair c σ := fun c σ e => by simp [h₀a] at e
  have hnb : ∀ c σ, col₀ b ≠ .pair c σ := fun c σ e => by simp [h₀b] at e
  -- a root away from both
  obtain ⟨r, hra, hrb⟩ : ∃ r : Fin (k + 2), r ≠ a ∧ r ≠ b := by
    obtain ⟨r, hr⟩ := ({a, b} : Finset (Fin (k + 2))).exists_mem_notMem_of_card_lt_card
      (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hab]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ⟨r, hr.2⟩
  rw [apply_root hc hD col l r, apply_root hc hD _ l r]
  obtain ⟨ψ, hψ⟩ := exists_cable (R := ℚ) (doubling a)
  obtain ⟨ψ', hψ'⟩ := exists_cable (R := ℚ) (doubling b.castSucc)
  have key := hdouble.pairs col₀ a b h₀ hab h₀a h₀b ψ ψ' hψ hψ' D hc hD r
  rw [apply_free hc hD hrestrict hdouble h₀ h₀a,
    show fromRoot (genFamily ℚ) r (D.word ℚ id (Sum.inr r)) =
      fromRoot (genFamily ℚ) (id r) (D.word ℚ id (Sum.inr r)) from rfl,
    cable_word_eq_add hc hD Function.injective_id hra.symm hψ] at key
  -- the two words on which the second leaf is doubled
  have hstep : ∀ c : Fin (k + 2) → Fin (k + 2 + 1), Function.Injective c →
      c r = r.castSucc → c b = b.castSucc →
      φ (doublePair col₀ a b)
          (ψ' (fromRoot (genFamily ℚ) r.castSucc (D.word ℚ c (Sum.inr r)))) =
        φ (fun x => (doublePair col₀ a b (c x).castSucc).restrict (Fin.castSucc ∘ c))
            (fromRoot (genFamily ℚ) r (D.word ℚ id (Sum.inr r))) +
          φ (fun x => (doublePair col₀ a b
              (Function.update Fin.castSucc b.castSucc (Fin.last _) (c x))).restrict
                (Function.update Fin.castSucc b.castSucc (Fin.last _) ∘ c))
            (fromRoot (genFamily ℚ) r (D.word ℚ id (Sum.inr r))) := by
    intro c hcinj hcr hcb
    have e := cable_word_eq_add (φ := ψ') hc hD hcinj hrb.symm
      (fun p q hpq => by rw [hcb]; exact hψ' p q hpq)
    rw [hcb, hcr] at e
    rw [e, map_add]
    have h3 := h₀.doublePair hab hna hnb
    have h₁ := hrestrict _ h3 _ ((Fin.castSucc_injective _).comp hcinj) D hc hD r
    have h₂ := hrestrict _ h3 _ ((injective_update_castSucc b.castSucc).comp hcinj) D hc hD r
    rw [Function.comp_apply, hcr] at h₁
    rw [Function.comp_apply, hcr,
      Function.update_of_ne (fun e' => hrb (Fin.castSucc_injective _ e'))] at h₂
    exact congrArg₂ (· + ·) h₁ h₂
  rw [map_add, map_add] at key
  have hs : Function.update Fin.castSucc a (Fin.last _) b = b.castSucc :=
    Function.update_of_ne hab.symm _ _
  have hsr : Function.update Fin.castSucc a (Fin.last _) r = r.castSucc :=
    Function.update_of_ne hra _ _
  have e₁ := hstep Fin.castSucc (Fin.castSucc_injective _) rfl rfl
  have e₂ := hstep _ (injective_update_castSucc a) hsr hs
  simp only [Function.comp_id, id_eq] at key
  rw [e₁, e₂] at key
  -- the places on one copy of each
  have hout : ∀ (f : Fin (k + 2) → Fin (k + 2 + 1 + 1)), Function.Injective f →
      (∀ x, x ≠ a → x ≠ b → f x = x.castSucc.castSucc) →
      ∀ u v, (doublePair col₀ a b (f a)).restrict f = u →
        (doublePair col₀ a b (f b)).restrict f = v →
        (fun x => (doublePair col₀ a b (f x)).restrict f) =
          Function.update (Function.update col a u) b v := by
    intro f hf hother u v hu hv
    rw [restrict_doublePair h₀ hab hna hnb hf hother, hu, hv, hcol₀]
    simp only [Function.update_comm hab.symm, Function.update_idem]
  set s := Function.update (Fin.castSucc : Fin (k + 2) → Fin (k + 2 + 1)) a (Fin.last _) with hsdef
  set s' := Function.update (Fin.castSucc : Fin (k + 2 + 1) → Fin (k + 2 + 1 + 1)) b.castSucc
    (Fin.last _) with hs'def
  have hsa : s a = Fin.last _ := Function.update_self _ _ _
  have hso : ∀ x, x ≠ a → s x = x.castSucc := fun x hx => Function.update_of_ne hx _ _
  have hs'o : ∀ y, y ≠ b.castSucc → s' y = y.castSucc := fun y hy => Function.update_of_ne hy _ _
  have hs'b : s' b.castSucc = Fin.last _ := Function.update_self _ _ _
  have hne : ∀ {x}, x ≠ b → (Fin.castSucc x : Fin (k + 2 + 1)) ≠ b.castSucc :=
    fun hx e => hx (Fin.castSucc_injective _ e)
  have hlb : (Fin.last (k + 2) : Fin (k + 2 + 1)) ≠ b.castSucc := (Fin.castSucc_lt_last b).ne'
  have hcc : Function.Injective (Fin.castSucc ∘ Fin.castSucc :
      Fin (k + 2) → Fin (k + 2 + 1 + 1)) :=
    (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)
  have hp₁ : doublePair col₀ a b a.castSucc.castSucc = .pair b.castSucc.castSucc true := by
    simp [doublePair, hab]
  have hp₁' : doublePair col₀ a b b.castSucc.castSucc = .pair a.castSucc.castSucc true := by
    simp [doublePair]
  have hp₂ : doublePair col₀ a b (Fin.last _).castSucc = .pair (Fin.last _) false := by
    simp [doublePair]
  have hp₂' : doublePair col₀ a b (Fin.last _) = .pair (Fin.last _).castSucc false := by
    simp [doublePair]
  have hinj₁ : Function.Injective (s' ∘ Fin.castSucc) :=
    (injective_update_castSucc _).comp (Fin.castSucc_injective _)
  have hinj₂ : Function.Injective (Fin.castSucc ∘ s) :=
    (Fin.castSucc_injective _).comp (injective_update_castSucc _)
  have hinj₃ : Function.Injective (s' ∘ s) :=
    (injective_update_castSucc _).comp (injective_update_castSucc _)
  have f₁ := hout (Fin.castSucc ∘ Fin.castSucc) hcc (fun x _ _ => rfl) (.pair b true)
    (.pair a true)
    (by rw [Function.comp_apply, hp₁]; exact restrict_pair_apply hcc b true)
    (by rw [Function.comp_apply, hp₁']; exact restrict_pair_apply hcc a true)
  have f₂ := hout (s' ∘ Fin.castSucc) hinj₁
    (fun x _ hxb => by rw [Function.comp_apply, hs'o _ (hne hxb)]) (.free 0) (.free 0)
    (by
      rw [Function.comp_apply, hs'o _ (hne hab), hp₁]
      refine restrict_pair_of_forall_ne (fun j e => ?_) true
      rcases eq_or_ne j b with rfl | hj
      · rw [Function.comp_apply, hs'b] at e
        exact (Fin.castSucc_lt_last _).ne e.symm
      · rw [Function.comp_apply, hs'o _ (hne hj)] at e
        exact hj (hcc e))
    (by
      rw [Function.comp_apply, hs'b, hp₂']
      refine restrict_pair_of_forall_ne (fun j e => ?_) false
      rcases eq_or_ne j b with rfl | hj
      · rw [Function.comp_apply, hs'b] at e
        exact (Fin.castSucc_lt_last _).ne e.symm
      · rw [Function.comp_apply, hs'o _ (hne hj)] at e
        exact (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ e))
  have f₃ := hout (Fin.castSucc ∘ s) hinj₂
    (fun x hxa _ => by rw [Function.comp_apply, hso x hxa]) (.free 0) (.free 0)
    (by
      rw [Function.comp_apply, hsa, hp₂]
      exact restrict_pair_of_forall_ne (fun j => (Fin.castSucc_lt_last _).ne) false)
    (by
      rw [Function.comp_apply, hso b hab.symm, hp₁']
      refine restrict_pair_of_forall_ne (fun j e => ?_) true
      rcases eq_or_ne j a with rfl | hj
      · rw [Function.comp_apply, hsa] at e
        exact (Fin.castSucc_lt_last j).ne' (Fin.castSucc_injective _ e)
      · rw [Function.comp_apply, hso j hj] at e
        exact hj (hcc e))
  have f₄ := hout (s' ∘ s) hinj₃
    (fun x hxa hxb => by rw [Function.comp_apply, hso x hxa, hs'o _ (hne hxb)])
    (.pair b false) (.pair a false)
    (by
      rw [Function.comp_apply, hsa, hs'o _ hlb, hp₂,
        show (Fin.last (k + 2 + 1) : Fin (k + 2 + 1 + 1)) = (s' ∘ s) b by
          rw [Function.comp_apply, hso b hab.symm, hs'b]]
      exact restrict_pair_apply hinj₃ b false)
    (by
      rw [Function.comp_apply, hso b hab.symm, hs'b, hp₂',
        show (Fin.last (k + 2)).castSucc = (s' ∘ s) a by
          rw [Function.comp_apply, hsa, hs'o _ hlb]]
      exact restrict_pair_apply hinj₃ a false)
  simp only [Function.comp_apply] at f₁ f₂ f₃ f₄
  rw [f₁, f₂, f₃, f₄, ← hcol₀, apply_free hc hD hrestrict hdouble h₀ h₀a] at key
  rw [add_zero, zero_add, ← hb, ← ha, Function.update_eq_self a col, Function.update_eq_self]
    at key
  exact eq_neg_of_add_eq_zero_right key.symm

/-- **Signs**: the value is a multiple of that with all signs positive. -/
theorem DoublesTrees.exists_smul_positive (hk : 0 < k) (l : Fin (k + 2))
    {col : Fin (k + 2) → LeafSite g (k + 2)} (hcol : IsFramePlaces col) :
    ∃ r : ℚ, φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
      r • φ (fun a => (col a).positive) (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) := by
  classical
  generalize hN : (Finset.univ.filter fun a => col a ≠ (col a).positive).card = N
  induction N using Nat.strong_induction_on generalizing col with
  | _ N ih =>
    by_cases hall : ∀ a, col a = (col a).positive
    · exact ⟨1, by rw [one_smul, ← funext hall]⟩
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    suffices h : ∀ col' : Fin (k + 2) → LeafSite g (k + 2), IsFramePlaces col' →
        (∀ x, (col' x).positive = (col x).positive) →
        (∀ x, col x = (col x).positive → col' x = (col' x).positive) →
        col' a = (col' a).positive →
        φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
          -φ col' (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) →
        ∃ r : ℚ, φ col (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) =
          r • φ (fun a => (col a).positive)
            (fromRoot (genFamily ℚ) l (D.word ℚ id (Sum.inr l))) by
      rcases hw : col a with ⟨i, σ⟩ | ⟨i, σ⟩ | ⟨b, σ⟩ | t
      iterate 2
        have hσ : σ = false := by
          cases σ
          · rfl
          · exact absurd (by rw [hw]; rfl) ha
        subst hσ
        have hr : (col a).IsRing := by rw [hw]; trivial
        refine h (Function.update col a (col a).flip)
          (hcol.update hr.ne_pair fun b' σ' e => by simp [hw, LeafSite.flip] at e) (fun x => ?_)
          (fun x hx => ?_) (by simp [hw, LeafSite.flip, LeafSite.positive])
          (apply_flip_ring hc hD hrestrict hdouble hcol hr l)
        · rcases eq_or_ne x a with rfl | hne
          · simp [hw, LeafSite.flip, LeafSite.positive]
          · rw [Function.update_of_ne hne]
        · rcases eq_or_ne x a with rfl | hne
          · exact absurd hx ha
          · rw [Function.update_of_ne hne]; exact hx
      · have hσ : σ = false := by
          cases σ
          · rfl
          · exact absurd (by rw [hw]; rfl) ha
        subst hσ
        obtain ⟨hne, hb⟩ := hcol a b false hw
        refine h (Function.update (Function.update col a (.pair b true)) b (.pair a true))
          (fun x y τ e => ?_) (fun x => ?_) (fun x hx => ?_)
          (by simp [hne.symm, LeafSite.positive])
          (apply_flip_pair hc hD hrestrict hdouble hcol hne.symm hw hk l)
        · rcases eq_or_ne x b with rfl | hxb
          · simp only [Function.update_self] at e
            obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
            exact ⟨hne.symm, by simp [hne.symm]⟩
          rcases eq_or_ne x a with rfl | hxa
          · simp only [Function.update_of_ne hxb, Function.update_self] at e
            obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
            exact ⟨hne, by simp⟩
          simp only [Function.update_of_ne hxb, Function.update_of_ne hxa] at e
          obtain ⟨hxy, hy⟩ := hcol x y τ e
          have hyb : y ≠ b := fun e' => hxa (LeafSite.pair.inj (hy.symm.trans (e' ▸ hb))).1
          have hya : y ≠ a := fun e' => hxb (LeafSite.pair.inj (hy.symm.trans (e' ▸ hw))).1
          exact ⟨hxy, by rw [Function.update_of_ne hyb, Function.update_of_ne hya, hy]⟩
        · rcases eq_or_ne x b with rfl | hxb
          · simp [hb, LeafSite.positive]
          rcases eq_or_ne x a with rfl | hxa
          · simp [hxb, hw, LeafSite.positive]
          rw [Function.update_of_ne hxb, Function.update_of_ne hxa]
        · rcases eq_or_ne x b with rfl | hxb
          · simp [LeafSite.positive]
          rcases eq_or_ne x a with rfl | hxa
          · simp [hxb, LeafSite.positive]
          rw [Function.update_of_ne hxb, Function.update_of_ne hxa]
          exact hx
      · exact absurd (by rw [hw]; rfl) ha
    intro col' hcol' hpos hkeep hfixed hneg
    have hlt : (Finset.univ.filter fun x => col' x ≠ (col' x).positive).card < N := by
      rw [← hN]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
        (Finset.monotone_filter_right _ fun x _ hx e => hx (hkeep x e)) |>.mpr
          ⟨a, by simpa using ha, by simpa using hfixed⟩)
    obtain ⟨r, hr⟩ := ih _ hlt hcol' rfl
    simp only [hpos] at hr
    exact ⟨-r, by rw [hneg, hr, neg_smul]⟩

end FiniteTypeFoundations.CylinderLie
