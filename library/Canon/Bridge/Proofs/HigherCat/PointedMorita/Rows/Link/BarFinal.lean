import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ActiveInert
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Mathlib.Data.Prod.Lex

/-!
# The simplicial objects final in the cellular maps under a map

Let `f : [a] ⟶ [K]` be monotone.  A sequence over `[K]` with the `a + 1` values of `f` marked and,
after the marks, a block of `p + 1` copies of every value from the first to before the last one,
is natural in `p`, and a map from it to a cellular sequence with marks is a `p`-chain in each
fibre.  These chains are contracted by the greatest element of each fibre, so doing this in every
direction gives a functor from the opposite of the simplex category which is final among the
cellular maps actively under a map.

## Main results

* `Canon.MultiSimplex.blockUnder`
* `Canon.MultiSimplex.isWeakEquivalence_nerve_blockUnder`
-/

open CategoryTheory Opposite Simplicial Limits

namespace Canon.MultiSimplex

/-! ### One direction -/

section Blocks

variable {a K : ℕ} (f : Fin (a + 1) →o Fin (K + 1)) (p : ℕ)

/-- The marks, ranked by their places, and the places of the blocks, ranked after them. -/
noncomputable def blockSet : Finset (Fin (K + 1) ×ₗ ℕ) :=
  Finset.univ.image (fun q : Fin (a + 1) ↦ toLex (f q, (q : ℕ))) ∪
    ((Finset.univ.filter fun v ↦ f 0 ≤ v ∧ v < f (Fin.last a)) ×ˢ
      (Finset.univ : Finset (Fin (p + 1)))).image fun r ↦ toLex (r.1, a + 1 + (r.2 : ℕ))

theorem mem_blockSet {r : Fin (K + 1) ×ₗ ℕ} :
    r ∈ blockSet f p ↔ (∃ q : Fin (a + 1), toLex (f q, (q : ℕ)) = r) ∨
      ∃ v, (f 0 ≤ v ∧ v < f (Fin.last a)) ∧ ∃ t : Fin (p + 1),
        toLex (v, a + 1 + (t : ℕ)) = r := by
  simp [blockSet]

/-- The number of steps of the sequence with blocks of `p + 1` copies. -/
noncomputable def blockLen : ℕ :=
  (blockSet f p).card - 1

theorem card_blockSet : (blockSet f p).card = blockLen f p + 1 :=
  (Nat.sub_add_cancel (Finset.card_pos.2 ⟨_, (mem_blockSet f p).2 (.inl ⟨0, rfl⟩)⟩)).symm

/-- The places of the sequence, in their order. -/
noncomputable def blockEquiv : Fin (blockLen f p + 1) ≃o blockSet f p :=
  (blockSet f p).orderIsoOfFin (card_blockSet f p)

/-- The values of the sequence. -/
noncomputable def blockValue : Fin (blockLen f p + 1) →o Fin (K + 1) :=
  ⟨fun x ↦ (ofLex (blockEquiv f p x).1).1, fun _ _ h ↦
    Prod.Lex.monotone_fst _ _ ((blockEquiv f p).monotone h)⟩

/-- The marks. -/
noncomputable def blockMark : Fin (a + 1) →o Fin (blockLen f p + 1) :=
  ⟨fun q ↦ (blockEquiv f p).symm ⟨_, (mem_blockSet f p).2 (.inl ⟨q, rfl⟩)⟩, fun _ _ h ↦
    (blockEquiv f p).symm.monotone (Prod.Lex.toLex_mono ⟨f.monotone h, Fin.le_def.1 h⟩)⟩

/-- The place of a copy of a value. -/
noncomputable def blockCopy (v : Fin (K + 1)) (hv : f 0 ≤ v ∧ v < f (Fin.last a))
    (t : Fin (p + 1)) : Fin (blockLen f p + 1) :=
  (blockEquiv f p).symm ⟨_, (mem_blockSet f p).2 (.inr ⟨v, hv, t, rfl⟩)⟩

variable {f p}

theorem blockValue_mark (q : Fin (a + 1)) : blockValue f p (blockMark f p q) = f q := by
  show (ofLex (blockEquiv f p ((blockEquiv f p).symm _)).1).1 = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem blockValue_copy (v : Fin (K + 1)) (hv : f 0 ≤ v ∧ v < f (Fin.last a)) (t : Fin (p + 1)) :
    blockValue f p (blockCopy f p v hv t) = v := by
  show (ofLex (blockEquiv f p ((blockEquiv f p).symm _)).1).1 = _
  rw [OrderIso.apply_symm_apply]
  rfl

/-- Every place is a mark or a copy. -/
theorem exists_mark_or_copy (x : Fin (blockLen f p + 1)) :
    (∃ q, x = blockMark f p q) ∨ ∃ v hv t, x = blockCopy f p v hv t := by
  rcases (mem_blockSet f p).1 (blockEquiv f p x).2 with ⟨q, hq⟩ | ⟨v, hv, t, ht⟩
  · exact .inl ⟨q, ((blockEquiv f p).symm_apply_apply x).symm.trans
      (congrArg _ (Subtype.ext hq.symm))⟩
  · exact .inr ⟨v, hv, t, ((blockEquiv f p).symm_apply_apply x).symm.trans
      (congrArg _ (Subtype.ext ht.symm))⟩

theorem blockMark_le_copy {q : Fin (a + 1)} {v : Fin (K + 1)}
    (hv : f 0 ≤ v ∧ v < f (Fin.last a)) (t : Fin (p + 1)) (h : f q ≤ v) :
    blockMark f p q ≤ blockCopy f p v hv t := by
  refine (blockEquiv f p).symm.monotone (Prod.Lex.toLex_mono ⟨h, ?_⟩)
  have := q.2
  show (q : ℕ) ≤ a + 1 + (t : ℕ)
  omega

theorem blockCopy_mono {v : Fin (K + 1)} (hv : f 0 ≤ v ∧ v < f (Fin.last a)) :
    Monotone (blockCopy f p v hv) := fun _ _ h ↦
  (blockEquiv f p).symm.monotone (Prod.Lex.toLex_mono
    ⟨le_refl v, Nat.add_le_add_left (Fin.le_def.1 h) _⟩)

theorem blockMark_zero : blockMark f p 0 = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  rcases exists_mark_or_copy (f := f) (p := p) 0 with ⟨q, e⟩ | ⟨v, hv, t, e⟩
  · exact ((blockMark f p).monotone (Fin.zero_le q)).trans e.ge
  · exact (blockMark_le_copy hv t hv.1).trans e.ge

theorem blockMark_last : blockMark f p (Fin.last a) = Fin.last _ := by
  refine le_antisymm (Fin.le_last _) ?_
  rcases exists_mark_or_copy (f := f) (p := p) (Fin.last _) with ⟨q, e⟩ | ⟨v, hv, t, e⟩
  · exact e.le.trans ((blockMark f p).monotone (Fin.le_last q))
  · refine e.le.trans (le_of_lt ((blockValue f p).monotone.reflect_lt ?_))
    rw [blockValue_copy, blockValue_mark]
    exact hv.2

/-- The sequence is cellular. -/
theorem blockValue_succ_le (x : Fin (blockLen f p)) :
    (blockValue f p x.succ : ℕ) ≤ blockValue f p x.castSucc + 1 := by
  by_contra hlt
  replace hlt : (blockValue f p x.castSucc : ℕ) + 1 < blockValue f p x.succ := not_le.1 hlt
  let v : Fin (K + 1) :=
    ⟨blockValue f p x.castSucc + 1, by have := (blockValue f p x.succ).isLt; omega⟩
  have h₀ : blockValue f p x.castSucc < v := Fin.lt_def.2 (Nat.lt_succ_self _)
  have h₁ : v < blockValue f p x.succ := Fin.lt_def.2 hlt
  have hv : f 0 ≤ v ∧ v < f (Fin.last a) := by
    refine ⟨le_of_lt (lt_of_le_of_lt ?_ h₀), h₁.trans_le ?_⟩
    · rw [← blockValue_mark (p := p) 0, blockMark_zero]
      exact (blockValue f p).monotone (Fin.zero_le _)
    · rw [← blockValue_mark (p := p) (Fin.last a), blockMark_last]
      exact (blockValue f p).monotone (Fin.le_last _)
  rw [← blockValue_copy v hv 0] at h₀ h₁
  have h₀' := (blockValue f p).monotone.reflect_lt h₀
  have h₁' := (blockValue f p).monotone.reflect_lt h₁
  exact (Fin.castSucc_lt_iff_succ_le.1 h₀').not_gt h₁'

/-- Two maps out of the sequence which agree at the marks and at the copies are equal. -/
theorem block_hom_ext {L : ℕ} {g g' : Fin (blockLen f p + 1) →o Fin (L + 1)}
    (h : ∀ q, g (blockMark f p q) = g' (blockMark f p q))
    (h' : ∀ v hv t, g (blockCopy f p v hv t) = g' (blockCopy f p v hv t)) : g = g' :=
  OrderHom.ext _ _ (funext fun x ↦ by
    rcases exists_mark_or_copy x with ⟨q, rfl⟩ | ⟨v, hv, t, rfl⟩
    exacts [h q, h' v hv t])

/-- Marks and a chain in every fibre are a map out of the sequence over `[K]`. -/
theorem exists_blockDesc {L : ℕ} (χ : Fin (L + 1) →o Fin (K + 1))
    (μ : Fin (a + 1) →o Fin (L + 1)) (hμ : ∀ q, χ (μ q) = f q)
    (σ : ∀ v, f 0 ≤ v ∧ v < f (Fin.last a) → Fin (p + 1) →o Fin (L + 1))
    (hσ : ∀ v hv t, χ (σ v hv t) = v)
    (hle : ∀ v hv q t, f q ≤ v → μ q ≤ σ v hv t) :
    ∃ g : Fin (blockLen f p + 1) →o Fin (L + 1), (∀ x, χ (g x) = blockValue f p x) ∧
      (∀ q, g (blockMark f p q) = μ q) ∧ ∀ v hv t, g (blockCopy f p v hv t) = σ v hv t := by
  classical
  have hex : ∀ x, ∃ y : Fin (L + 1), (∀ q, x = blockMark f p q → y = μ q) ∧
      ∀ v hv t, x = blockCopy f p v hv t → y = σ v hv t := by
    have hne : ∀ q v hv t, blockMark f p q ≠ blockCopy f p v hv t := fun q v hv t e ↦ by
      have e' := congrArg (fun r : blockSet f p ↦ (ofLex r.1).2)
        ((blockEquiv f p).symm.injective e)
      change (q : ℕ) = a + 1 + (t : ℕ) at e'
      have := q.2
      omega
    intro x
    rcases exists_mark_or_copy x with ⟨q, rfl⟩ | ⟨v, hv, t, rfl⟩
    · refine ⟨μ q, fun q' e ↦ congrArg μ ?_, fun v hv t e ↦ absurd e (hne q v hv t)⟩
      exact Fin.ext (congrArg (fun r : blockSet f p ↦ (ofLex r.1).2)
        ((blockEquiv f p).symm.injective e))
    · refine ⟨σ v hv t, fun q e ↦ absurd e.symm (hne q v hv t), fun v' hv' t' e ↦ ?_⟩
      have e' := (blockEquiv f p).symm.injective e
      obtain rfl : v = v' := congrArg (fun r : blockSet f p ↦ (ofLex r.1).1) e'
      obtain rfl : t = t' := Fin.ext (Nat.add_left_cancel
        (congrArg (fun r : blockSet f p ↦ (ofLex r.1).2) e'))
      rfl
  choose g hgq hgv using hex
  have hval : ∀ x, χ (g x) = blockValue f p x := fun x ↦ by
    rcases exists_mark_or_copy x with ⟨q, rfl⟩ | ⟨v, hv, t, rfl⟩
    · rw [hgq _ q rfl, hμ, blockValue_mark]
    · rw [hgv _ v hv t rfl, hσ, blockValue_copy]
  refine ⟨⟨g, fun x y hxy ↦ ?_⟩, hval, fun q ↦ hgq _ q rfl, fun v hv t ↦ hgv _ v hv t rfl⟩
  rcases lt_or_eq_of_le ((blockValue f p).monotone hxy) with hlt | he
  · exact le_of_lt (χ.monotone.reflect_lt (by rw [hval, hval]; exact hlt))
  rcases exists_mark_or_copy x with ⟨q, rfl⟩ | ⟨v, hv, t, rfl⟩ <;>
    rcases exists_mark_or_copy y with ⟨q', rfl⟩ | ⟨v', hv', t', rfl⟩
  · rw [hgq _ q rfl, hgq _ q' rfl]
    have h : (toLex (f q, (q : ℕ)) : Fin (K + 1) ×ₗ ℕ) ≤ toLex (f q', (q' : ℕ)) :=
      (blockEquiv f p).symm.le_iff_le.1 hxy
    rw [blockValue_mark, blockValue_mark] at he
    rcases (Prod.Lex.toLex_le_toLex).1 h with h | ⟨-, h⟩
    · exact absurd h he.not_lt
    · exact μ.monotone h
  · rw [hgq _ q rfl, hgv _ v' hv' t' rfl]
    rw [blockValue_mark, blockValue_copy] at he
    exact hle _ _ _ _ he.le
  · exfalso
    have h : (toLex (v, a + 1 + (t : ℕ)) : Fin (K + 1) ×ₗ ℕ) ≤ toLex (f q', (q' : ℕ)) :=
      (blockEquiv f p).symm.le_iff_le.1 hxy
    rw [blockValue_copy, blockValue_mark] at he
    rcases (Prod.Lex.toLex_le_toLex).1 h with h | ⟨-, h⟩
    · exact absurd h he.not_lt
    · have := q'.2
      change a + 1 + (t : ℕ) ≤ (q' : ℕ) at h
      omega
  · rw [hgv _ v hv t rfl, hgv _ v' hv' t' rfl]
    rw [blockValue_copy, blockValue_copy] at he
    subst he
    have h : (toLex (v, a + 1 + (t : ℕ)) : Fin (K + 1) ×ₗ ℕ) ≤ toLex (v, a + 1 + (t' : ℕ)) :=
      (blockEquiv f p).symm.le_iff_le.1 hxy
    rcases (Prod.Lex.toLex_le_toLex).1 h with h | ⟨-, h⟩
    · exact absurd h (lt_irrefl v)
    · exact (σ v hv).monotone (Fin.le_def.2 (Nat.le_of_add_le_add_left h))

/-- A map of the parameters moves the copies. -/
theorem exists_blockMap {p' : ℕ} (θ : Fin (p + 1) →o Fin (p' + 1)) :
    ∃ g : Fin (blockLen f p + 1) →o Fin (blockLen f p' + 1),
      (∀ x, blockValue f p' (g x) = blockValue f p x) ∧
      (∀ q, g (blockMark f p q) = blockMark f p' q) ∧
      ∀ v hv t, g (blockCopy f p v hv t) = blockCopy f p' v hv (θ t) :=
  exists_blockDesc (blockValue f p') (blockMark f p') blockValue_mark
    (fun v hv ↦ ⟨fun t ↦ blockCopy f p' v hv (θ t), (blockCopy_mono hv).comp θ.monotone⟩)
    (fun v hv _ ↦ blockValue_copy v hv _) fun _ hv _ _ h ↦ blockMark_le_copy hv _ h

/-- In a cellular sequence with the marks every value has a greatest place, after the marks up to
it. -/
theorem exists_top {L : ℕ} (χ : Fin (L + 1) →o Fin (K + 1))
    (hχ : ∀ t : Fin L, (χ t.succ : ℕ) ≤ χ t.castSucc + 1) (μ : Fin (a + 1) →o Fin (L + 1))
    (hμ : ∀ q, χ (μ q) = f q) (v : Fin (K + 1)) (hv : f 0 ≤ v ∧ v < f (Fin.last a)) :
    ∃ y, χ y = v ∧ ∀ y', χ y' ≤ v → y' ≤ y := by
  classical
  let S := Finset.univ.filter fun y ↦ χ y ≤ v
  have hS : S.Nonempty := ⟨μ 0, by simpa [S, hμ] using hv.1⟩
  have hle : χ (S.max' hS) ≤ v := by
    have := S.max'_mem hS
    simp only [S, Finset.mem_filter] at this
    exact this.2
  have hmax : ∀ y', χ y' ≤ v → y' ≤ S.max' hS := fun y' h ↦
    S.le_max' _ (by simpa [S] using h)
  refine ⟨_, le_antisymm hle ?_, hmax⟩
  by_contra hlt
  replace hlt : (χ (S.max' hS) : ℕ) < v := Fin.lt_def.1 (not_le.1 hlt)
  obtain ⟨t, ht⟩ : ∃ t : Fin L, t.castSucc = S.max' hS := by
    refine Fin.exists_castSucc_eq.2 fun e ↦ ?_
    have hlast : f (Fin.last a) ≤ χ (Fin.last L) :=
      (hμ _).ge.trans (χ.monotone (Fin.le_last _))
    rw [e] at hlt
    exact (hv.2.trans_le hlast).not_gt (Fin.lt_def.2 hlt)
  have h₁ := hχ t
  rw [ht] at h₁
  have := hmax t.succ (Fin.le_def.2 (by omega))
  rw [← ht] at this
  exact (Fin.castSucc_lt_succ (i := t)).not_ge this

end Blocks

/-! ### All directions -/

variable {n : ℕ} {k : MultiSimplex n} (d : (Over k)ᵒᵖ)

/-- The multi-simplex with marks at the values of the map and blocks of `[p]` in every
direction. -/
noncomputable def blockShape (p : SimplexCategory) : MultiSimplex n := fun i ↦
  ⦋blockLen (d.unop.hom i).toOrderHom p.len⦌

/-- Its map into `k`. -/
noncomputable def blockProj (p : SimplexCategory) : blockShape d p ⟶ k := fun i ↦
  SimplexCategory.Hom.mk (blockValue (d.unop.hom i).toOrderHom p.len)

/-- Its marks. -/
noncomputable def blockMarks (p : SimplexCategory) : d.unop.left ⟶ blockShape d p := fun i ↦
  SimplexCategory.Hom.mk (blockMark (d.unop.hom i).toOrderHom p.len)

/-- It is a cellular map actively under `d`. -/
noncomputable def blockObj (p : SimplexCategory) : (activeUnder d).FullSubcategory :=
  ⟨CostructuredArrow.mk
      (Y := op (⟨Over.mk (blockProj d p), fun _ x ↦ blockValue_succ_le x⟩ : CellularOver k))
      (Over.homMk (blockMarks d p) (funext fun _ ↦ SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun q ↦ blockValue_mark q))) :
          d.unop ⟶ Over.mk (blockProj d p)).op,
    fun _ ↦ ⟨blockMark_zero, blockMark_last⟩⟩

/-- The moves of the copies. -/
noncomputable def blockMap {p p' : SimplexCategory} (θ : p ⟶ p') :
    blockShape d p ⟶ blockShape d p' := fun i ↦
  SimplexCategory.Hom.mk (exists_blockMap (f := (d.unop.hom i).toOrderHom) θ.toOrderHom).choose

theorem blockMap_spec {p p' : SimplexCategory} (θ : p ⟶ p') (i : Fin n) :
    (∀ x, blockValue (d.unop.hom i).toOrderHom p'.len ((blockMap d θ i).toOrderHom x) =
      blockValue (d.unop.hom i).toOrderHom p.len x) ∧
    (∀ q, (blockMap d θ i).toOrderHom (blockMark _ p.len q) = blockMark _ p'.len q) ∧
    ∀ v hv t, (blockMap d θ i).toOrderHom (blockCopy (d.unop.hom i).toOrderHom p.len v hv t) =
      blockCopy _ p'.len v hv (θ.toOrderHom t) :=
  (exists_blockMap (f := (d.unop.hom i).toOrderHom) θ.toOrderHom).choose_spec

/-- The functor of the sequences with marks and blocks. -/
noncomputable def blockUnder : SimplexCategoryᵒᵖ ⥤ (activeUnder d).FullSubcategory where
  obj p := blockObj d p.unop
  map {p p'} θ := ObjectProperty.homMk (CostructuredArrow.homMk
    (ObjectProperty.homMk (Over.homMk (blockMap d θ.unop) (funext fun i ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (blockMap_spec d θ.unop i).1)))) :
        (⟨Over.mk (blockProj d p'.unop), fun _ x ↦ blockValue_succ_le x⟩ : CellularOver k) ⟶
          ⟨Over.mk (blockProj d p.unop), fun _ x ↦ blockValue_succ_le x⟩).op
    (Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (blockMap_spec d θ.unop i).2.1))))))
  map_id p := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (funext fun i ↦
      SimplexCategory.Hom.ext _ _ (block_hom_ext (blockMap_spec d (𝟙 p.unop) i).2.1
        (blockMap_spec d (𝟙 p.unop) i).2.2))))))
  map_comp {_ _ _} θ θ' := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (funext fun i ↦
      SimplexCategory.Hom.ext _ _ (block_hom_ext
        (fun q ↦ ((blockMap_spec d (θ ≫ θ').unop i).2.1 q).trans
          ((congrArg (blockMap d θ.unop i).toOrderHom ((blockMap_spec d θ'.unop i).2.1 q)).trans
            ((blockMap_spec d θ.unop i).2.1 q)).symm)
        fun v hv t ↦ ((blockMap_spec d (θ ≫ θ').unop i).2.2 v hv t).trans
          ((congrArg (blockMap d θ.unop i).toOrderHom
            ((blockMap_spec d θ'.unop i).2.2 v hv t)).trans
              ((blockMap_spec d θ.unop i).2.2 v hv _)).symm))))))

variable {d}

/-- The map underlying one out of a sequence with blocks. -/
noncomputable abbrev blockArrow {l : (activeUnder d).FullSubcategory} (S : StructuredArrow l (blockUnder d)) :
    blockShape d S.right.unop ⟶ l.obj.left.unop.obj.left :=
  S.hom.hom.left.unop.hom.left

theorem blockArrow_spec {l : (activeUnder d).FullSubcategory}
    (S : StructuredArrow l (blockUnder d)) (i : Fin n) :
    (∀ x, (l.obj.left.unop.obj.hom i).toOrderHom ((blockArrow S i).toOrderHom x) =
      blockValue (d.unop.hom i).toOrderHom S.right.unop.len x) ∧
    ∀ q, (blockArrow S i).toOrderHom (blockMark _ S.right.unop.len q) =
      (l.obj.hom.unop.left i).toOrderHom q :=
  ⟨fun x ↦ congrArg (fun g : blockShape d S.right.unop ⟶ k ↦ (g i).toOrderHom x)
      (Over.w S.hom.hom.left.unop.hom),
    fun q ↦ congrArg (fun g : op l.obj.left.unop.obj ⟶ d ↦ (g.unop.left i).toOrderHom q)
      (CostructuredArrow.w S.hom.hom)⟩

/-- Two maps out of a sequence with blocks into a cellular map under `d` agree when they agree on
the copies. -/
theorem blockUnder_hom_ext {l : (activeUnder d).FullSubcategory} {p : SimplexCategoryᵒᵖ}
    (g g' : l ⟶ (blockUnder d).obj p)
    (h : ∀ i v hv t,
      (g.hom.left.unop.hom.left i).toOrderHom (blockCopy (d.unop.hom i).toOrderHom _ v hv t) =
        (g'.hom.left.unop.hom.left i).toOrderHom (blockCopy _ p.unop.len v hv t)) : g = g' :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (funext fun i ↦
      SimplexCategory.Hom.ext _ _ (block_hom_ext
        (fun q ↦ ((blockArrow_spec (StructuredArrow.mk g) i).2 q).trans
          ((blockArrow_spec (StructuredArrow.mk g') i).2 q).symm)
        (h i)))))))

/-- Chains in the fibres of a cellular map actively under `d` are an arrow to a sequence with
blocks. -/
theorem exists_blockHom (l : (activeUnder d).FullSubcategory) (p : SimplexCategory)
    (σ : ∀ (i : Fin n) v, (d.unop.hom i).toOrderHom 0 ≤ v ∧
        v < (d.unop.hom i).toOrderHom (Fin.last _) →
      Fin (p.len + 1) →o Fin ((l.obj.left.unop.obj.left i).len + 1))
    (hσ : ∀ i v hv t, (l.obj.left.unop.obj.hom i).toOrderHom (σ i v hv t) = v)
    (hle : ∀ i v hv q t, (d.unop.hom i).toOrderHom q ≤ v →
      (l.obj.hom.unop.left i).toOrderHom q ≤ σ i v hv t) :
    ∃ g : l ⟶ (blockUnder d).obj (op p), ∀ i v hv t,
      (g.hom.left.unop.hom.left i).toOrderHom
        (blockCopy (d.unop.hom i).toOrderHom p.len v hv t) = σ i v hv t := by
  have hμ : ∀ i q, (l.obj.left.unop.obj.hom i).toOrderHom ((l.obj.hom.unop.left i).toOrderHom q) =
      (d.unop.hom i).toOrderHom q := fun i q ↦
    congrArg (fun g : d.unop.left ⟶ k ↦ (g i).toOrderHom q) (Over.w l.obj.hom.unop)
  choose g hg hgq hgv using fun i ↦
    exists_blockDesc (f := (d.unop.hom i).toOrderHom) (l.obj.left.unop.obj.hom i).toOrderHom
      (l.obj.hom.unop.left i).toOrderHom (hμ i) (σ i) (hσ i) (hle i)
  exact ⟨ObjectProperty.homMk (CostructuredArrow.homMk
    (ObjectProperty.homMk (Over.homMk (fun i ↦ SimplexCategory.Hom.mk (g i))
      (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (hg i))))) :
        (⟨Over.mk (blockProj d p), fun _ x ↦ blockValue_succ_le x⟩ : CellularOver k) ⟶
          l.obj.left.unop).op
    (Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (hgq i))))))), hgv⟩

/-- A monotone map extended by a bound at a new greatest element. -/
def extendTop {α : Type*} [Preorder α] {m : ℕ} (σ : Fin m →o α) (y : α) (h : ∀ t, σ t ≤ y) :
    Fin (m + 1) →o α :=
  ⟨Fin.lastCases (motive := fun _ ↦ α) y σ, fun a b hab ↦ by
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_rfl
      | cast a => simpa using h a
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (Fin.castSucc_lt_last b).not_ge
      | cast a => simpa using σ.monotone (Fin.castSucc_le_castSucc_iff.1 hab)⟩

theorem extendTop_last {α : Type*} [Preorder α] {m : ℕ} (σ : Fin m →o α) (y : α) (h) :
    extendTop σ y h (Fin.last m) = y := by
  show Fin.lastCases (motive := fun _ ↦ α) y σ (Fin.last m) = y
  simp

theorem extendTop_castSucc {α : Type*} [Preorder α] {m : ℕ} (σ : Fin m →o α) (y : α) (h)
    (t : Fin m) : extendTop σ y h t.castSucc = σ t := by
  show Fin.lastCases (motive := fun _ ↦ α) y σ t.castSucc = σ t
  simp

/-- Adding a greatest element to a map. -/
def appendTop {p p' : SimplexCategory} (θ : p ⟶ p') : ⦋p.len + 1⦌ ⟶ ⦋p'.len + 1⦌ :=
  SimplexCategory.Hom.mk (extendTop
    (Fin.castSuccOrderEmb.toOrderHom.comp θ.toOrderHom) (Fin.last (p'.len + 1))
    fun _ ↦ Fin.le_last _)

theorem appendTop_last {p p' : SimplexCategory} (θ : p ⟶ p') :
    (appendTop θ).toOrderHom (Fin.last (p.len + 1)) = Fin.last (p'.len + 1) :=
  extendTop_last _ _ fun _ ↦ Fin.le_last _

theorem appendTop_castSucc {p p' : SimplexCategory} (θ : p ⟶ p') (t : Fin (p.len + 1)) :
    (appendTop θ).toOrderHom t.castSucc = (θ.toOrderHom t).castSucc :=
  extendTop_castSucc _ _ (fun _ ↦ Fin.le_last _) t

theorem appendTop_id (p : SimplexCategory) : appendTop (𝟙 p) = 𝟙 _ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
    induction t using Fin.lastCases with
    | last => exact appendTop_last (𝟙 p)
    | cast t => exact appendTop_castSucc (𝟙 p) t))

theorem appendTop_comp {p p' p'' : SimplexCategory} (θ : p ⟶ p') (θ' : p' ⟶ p'') :
    appendTop (θ ≫ θ') = appendTop θ ≫ appendTop θ' :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
    induction t using Fin.lastCases with
    | last =>
      exact (appendTop_last (θ ≫ θ')).trans ((congrArg (appendTop θ').toOrderHom
        (appendTop_last θ)).trans (appendTop_last θ')).symm
    | cast t =>
      exact (appendTop_castSucc (θ ≫ θ') t).trans ((congrArg (appendTop θ').toOrderHom
        (appendTop_castSucc θ t)).trans (appendTop_castSucc θ' _)).symm))

/-- An arrow to a sequence with blocks extends by given bounds in the fibres. -/
theorem exists_appendHom {l : (activeUnder d).FullSubcategory}
    (S : StructuredArrow l (blockUnder d))
    (top : ∀ (i : Fin n) v, (d.unop.hom i).toOrderHom 0 ≤ v ∧
        v < (d.unop.hom i).toOrderHom (Fin.last _) →
      Fin ((l.obj.left.unop.obj.left i).len + 1))
    (htop : ∀ i v hv, (l.obj.left.unop.obj.hom i).toOrderHom (top i v hv) = v)
    (hmax : ∀ i v hv y, (l.obj.left.unop.obj.hom i).toOrderHom y ≤ v → y ≤ top i v hv) :
    ∃ g : l ⟶ (blockUnder d).obj (op ⦋S.right.unop.len + 1⦌), ∀ i v hv,
      (∀ t, (g.hom.left.unop.hom.left i).toOrderHom
          (blockCopy (d.unop.hom i).toOrderHom _ v hv (Fin.castSucc t)) =
        (blockArrow S i).toOrderHom (blockCopy (d.unop.hom i).toOrderHom _ v hv t)) ∧
      (g.hom.left.unop.hom.left i).toOrderHom
          (blockCopy (d.unop.hom i).toOrderHom _ v hv (Fin.last _)) = top i v hv := by
  let f := fun i ↦ (d.unop.hom i).toOrderHom
  let χ := fun i ↦ (l.obj.left.unop.obj.hom i).toOrderHom
  let μ := fun i ↦ (l.obj.hom.unop.left i).toOrderHom
  have hμ : ∀ i q, χ i (μ i q) = f i q := fun i q ↦
    congrArg (fun g : d.unop.left ⟶ k ↦ (g i).toOrderHom q) (Over.w l.obj.hom.unop)
  let g := fun i ↦ (blockArrow S i).toOrderHom
  have hg : ∀ i v hv t, χ i (g i (blockCopy (f i) _ v hv t)) = v := fun i v hv t ↦
    ((blockArrow_spec S i).1 _).trans (blockValue_copy v hv t)
  let σ := fun i v (hv : f i 0 ≤ v ∧ v < f i (Fin.last _)) ↦
    extendTop ⟨fun t ↦ g i (blockCopy (f i) S.right.unop.len v hv t),
        (g i).monotone.comp (blockCopy_mono hv)⟩ (top i v hv)
      fun t ↦ hmax i v hv _ (hg i v hv t).le
  have hσl : ∀ i v hv, σ i v hv (Fin.last _) = top i v hv := fun i v hv ↦ extendTop_last _ _ _
  have hσc : ∀ i v hv t, σ i v hv t.castSucc = g i (blockCopy (f i) _ v hv t) :=
    fun i v hv t ↦ extendTop_castSucc _ _ _ t
  obtain ⟨g', hg'⟩ := exists_blockHom l ⦋S.right.unop.len + 1⦌ σ
    (fun i v hv t ↦ by
      induction t using Fin.lastCases with
      | last => exact (congrArg (χ i) (hσl i v hv)).trans (htop i v hv)
      | cast t => exact (congrArg (χ i) (hσc i v hv t)).trans (hg i v hv t))
    (fun i v hv q t h ↦ by
      induction t using Fin.lastCases with
      | last => exact (hmax i v hv _ ((hμ i q).trans_le h)).trans (hσl i v hv).ge
      | cast t =>
        exact (((blockArrow_spec S i).2 q).ge.trans
          ((g i).monotone (blockMark_le_copy hv t h))).trans (hσc i v hv t).ge)
  exact ⟨g', fun i v hv ↦ ⟨fun t ↦ (hg' i v hv _).trans (hσc i v hv t),
    (hg' i v hv _).trans (hσl i v hv)⟩⟩

/-- The sequences with blocks are final among the cellular maps actively under `d`. -/
theorem isWeakEquivalence_nerve_blockUnder (l : (activeUnder d).FullSubcategory) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (blockUnder d)))) := by
  let f := fun i ↦ (d.unop.hom i).toOrderHom
  let χ := fun i ↦ (l.obj.left.unop.obj.hom i).toOrderHom
  let μ := fun i ↦ (l.obj.hom.unop.left i).toOrderHom
  have hμ : ∀ i q, χ i (μ i q) = f i q := fun i q ↦
    congrArg (fun g : d.unop.left ⟶ k ↦ (g i).toOrderHom q) (Over.w l.obj.hom.unop)
  choose top htop hmax using fun i v hv ↦
    exists_top (χ i) (l.obj.left.unop.property i) (μ i) (hμ i) v hv
  obtain ⟨g₀, hg₀⟩ := exists_blockHom l ⦋0⦌ (fun i v hv ↦ ⟨fun _ ↦ top i v hv, monotone_const⟩)
    (fun i v hv _ ↦ htop i v hv) fun i v hv q _ h ↦ hmax i v hv _ ((hμ i q).trans_le h)
  choose g hg using fun S : StructuredArrow l (blockUnder d) ↦ exists_appendHom S top htop hmax
  have hw : ∀ {S S' : StructuredArrow l (blockUnder d)} (φ : S ⟶ S') i v hv t,
      (blockArrow S' i).toOrderHom (blockCopy (f i) _ v hv t) =
        (blockArrow S i).toOrderHom (blockCopy (f i) _ v hv (φ.right.unop.toOrderHom t)) :=
    fun {S S'} φ i v hv t ↦ by
      refine (congrArg (fun h : l ⟶ (blockUnder d).obj S'.right ↦
        (h.hom.left.unop.hom.left i).toOrderHom (blockCopy (f i) _ v hv t))
          (StructuredArrow.w φ)).symm.trans ?_
      exact congrArg (blockArrow S i).toOrderHom ((blockMap_spec d φ.right.unop i).2.2 v hv t)
  let G : StructuredArrow l (blockUnder d) ⥤ StructuredArrow l (blockUnder d) :=
    { obj := fun S ↦ StructuredArrow.mk (g S)
      map := fun {S S'} φ ↦ StructuredArrow.homMk (appendTop φ.right.unop).op
        (blockUnder_hom_ext _ _ fun i v hv t ↦ by
          refine (congrArg ((g S).hom.left.unop.hom.left i).toOrderHom
            ((blockMap_spec d (appendTop φ.right.unop) i).2.2 v hv t)).trans ?_
          induction t using Fin.lastCases with
          | last =>
            refine Eq.trans ?_ (((hg S i v hv).2).trans ((hg S' i v hv).2).symm)
            exact congrArg (fun x ↦ ((g S).hom.left.unop.hom.left i).toOrderHom
              (blockCopy (f i) _ v hv x)) (appendTop_last φ.right.unop)
          | cast t =>
            refine Eq.trans ?_ (((hg S i v hv).1 _).trans
              ((hw φ i v hv t).symm.trans ((hg S' i v hv).1 t).symm))
            exact congrArg (fun x ↦ ((g S).hom.left.unop.hom.left i).toOrderHom
              (blockCopy (f i) _ v hv x)) (appendTop_castSucc φ.right.unop t))
      map_id := fun S ↦ StructuredArrow.ext _ _
        (congrArg Quiver.Hom.op (appendTop_id S.right.unop))
      map_comp := fun φ ψ ↦ StructuredArrow.ext _ _
        (congrArg Quiver.Hom.op (appendTop_comp ψ.right.unop φ.right.unop)) }
  let keep : ∀ p : SimplexCategory, p ⟶ ⦋p.len + 1⦌ := fun p ↦
    SimplexCategory.Hom.mk Fin.castSuccOrderEmb.toOrderHom
  let last : ∀ p : SimplexCategory, ⦋0⦌ ⟶ ⦋p.len + 1⦌ := fun p ↦
    SimplexCategory.const ⦋0⦌ ⦋p.len + 1⦌ (Fin.last (p.len + 1))
  refine isWeakEquivalence_terminalFrom_nerve_of_natTrans G (StructuredArrow.mk g₀)
    { app := fun S ↦ StructuredArrow.homMk (keep S.right.unop).op
        (blockUnder_hom_ext _ _ fun i v hv t ↦ (congrArg
          ((g S).hom.left.unop.hom.left i).toOrderHom
          ((blockMap_spec d (keep S.right.unop) i).2.2 v hv t)).trans ((hg S i v hv).1 t))
      naturality := fun S S' φ ↦ StructuredArrow.ext _ _ (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦
          appendTop_castSucc φ.right.unop t)))) }
    { app := fun S ↦ StructuredArrow.homMk (last S.right.unop).op
        (blockUnder_hom_ext _ _ fun i v hv t ↦ ((congrArg
          ((g S).hom.left.unop.hom.left i).toOrderHom
          ((blockMap_spec d (last S.right.unop) i).2.2 v hv t)).trans
            ((hg S i v hv).2)).trans (hg₀ i v hv t).symm)
      naturality := fun S S' φ ↦ StructuredArrow.ext _ _ (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
          appendTop_last φ.right.unop)))) }

end Canon.MultiSimplex
