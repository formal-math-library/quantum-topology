import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CollageChains
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.Algebra.BigOperators.Fin

/-!
# The chains of the collage, paired around the word of no letters

The nondegenerate chains of `HigherFusion.WordCollage` other than the word of no letters pair: a
chain with a unit or counit arrow among its steps goes with the face omitting the source of the
unit, respectively the target of the counit. So the nerve is built from the word of no letters by
inner horns, horns at the first vertex whose first edge is a unit arrow and horns at the last
vertex whose last edge is a counit arrow.
-/

namespace HigherFusion.WordCollage

open CategoryTheory Simplicial Canon.NerveChain

variable {s : Bool} {k : ℕ}

/-- The subcomplex of the word of no letters. -/
def freeSubcomplex (s : Bool) : (nerve (WordCollage s)).Subcomplex where
  obj _ := {x | ∀ i, x.obj i = free s}
  map _ _ hx _ := hx _

theorem right_mono (x : ComposableArrows (WordCollage s) k) {i j : Fin (k + 1)} (h : i ≤ j)
    (hi : (x.obj i).right = true) : (x.obj j).right = true :=
  Hom.right_of_right (x.map (homOfLE h)) hi

theorem lt_of_left_right (x : ComposableArrows (WordCollage s) k) {i j : Fin (k + 1)}
    (hi : (x.obj i).right = false) (hj : (x.obj j).right = true) : i < j :=
  not_le.1 fun h ↦ Bool.false_ne_true (hi.symm.trans (right_mono x h hj))

theorem crossing_unique (x : ComposableArrows (WordCollage s) k) {i j : Fin k}
    (hi : (x.obj i.castSucc).right = false) (hi' : (x.obj i.succ).right = true)
    (hj : (x.obj j.castSucc).right = false) (hj' : (x.obj j.succ).right = true) : i = j := by
  have h₁ := lt_of_left_right x hi hj'
  have h₂ := lt_of_left_right x hj hi'
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  exact Fin.ext (by omega)

theorem IsUnitArrow.of_eq {X Y X' Y' : WordCollage s} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : IsUnitArrow f) (e : Arrow.mk f = Arrow.mk f') : IsUnitArrow f' := by
  obtain rfl : X = X' := congrArg (·.left) e
  obtain rfl : Y = Y' := congrArg (·.right) e
  rwa [← Arrow.mk_injective _ _ e]

theorem IsCounitArrow.of_eq {X Y X' Y' : WordCollage s} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : IsCounitArrow f) (e : Arrow.mk f = Arrow.mk f') : IsCounitArrow f' := by
  obtain rfl : X = X' := congrArg (·.left) e
  obtain rfl : Y = Y' := congrArg (·.right) e
  rwa [← Arrow.mk_injective _ _ e]

theorem IsUnitArrow.eq_of_right {a b : Arrow (WordCollage s)} (ha : IsUnitArrow a.hom)
    (hb : IsUnitArrow b.hom) (h : a.right = b.right) : a = b := by
  obtain ⟨X, Y, f⟩ := a
  obtain ⟨X', Y', g⟩ := b
  obtain rfl : Y = Y' := h
  exact IsUnitArrow.arrow_eq ha hb

theorem IsCounitArrow.eq_of_left {a b : Arrow (WordCollage s)} (ha : IsCounitArrow a.hom)
    (hb : IsCounitArrow b.hom) (h : a.left = b.left) : a = b := by
  obtain ⟨X, Y, f⟩ := a
  obtain ⟨X', Y', g⟩ := b
  obtain rfl : X = X' := h
  exact IsCounitArrow.arrow_eq ha hb

/-- A nondegenerate chain with a unit or counit arrow at the step `p`. -/
structure Top (s : Bool) where
  /-- One less than the number of steps. -/
  dim : ℕ
  /-- The chain. -/
  chain : ComposableArrows (WordCollage s) (dim + 1)
  /-- The basic step. -/
  p : Fin (dim + 1)
  nonDegenerate : (chain : (nerve (WordCollage s)) _⦋dim + 1⦌) ∈
    (nerve (WordCollage s)).nonDegenerate (dim + 1)
  basic : IsBasic (step chain p)

namespace Top

variable (t : Top s)

open Classical in
/-- The omitted vertex: the source of a unit arrow, the target of a counit arrow. -/
noncomputable def index : Fin (t.dim + 2) :=
  if IsUnitArrow (step t.chain t.p).hom then t.p.castSucc else t.p.succ

theorem index_cases :
    IsUnitArrow (step t.chain t.p).hom ∧ t.index = t.p.castSucc ∨
      IsCounitArrow (step t.chain t.p).hom ∧ t.index = t.p.succ := by
  rcases t.basic with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg fun h' ↦ h.not_misses h'.misses⟩

/-- The face which omits the vertex `index`. -/
noncomputable abbrev face : ComposableArrows (WordCollage s) t.dim :=
  (nerve (WordCollage s)).δ t.index t.chain

theorem face_obj (i : Fin (t.dim + 1)) : t.face.obj i = t.chain.obj (t.index.succAbove i) :=
  rfl

theorem castSucc_left : (t.chain.obj t.p.castSucc).right = false :=
  t.basic.left

theorem succ_right : (t.chain.obj t.p.succ).right = true :=
  t.basic.right

theorem obj_right_iff (l : Fin (t.dim + 2)) :
    (t.chain.obj l).right = true ↔ (t.p : ℕ) < l := by
  constructor
  · exact lt_of_left_right t.chain t.castSucc_left
  · exact fun h ↦ right_mono t.chain (show t.p.succ ≤ l from h) t.succ_right

theorem obj_left_iff (l : Fin (t.dim + 2)) :
    (t.chain.obj l).right = false ↔ (l : ℕ) ≤ t.p := by
  rw [← Bool.not_eq_true, t.obj_right_iff, not_lt]

/-- The vertices of the face that lie on the right. -/
theorem face_right_iff (i : Fin (t.dim + 1)) :
    IsUnitArrow (step t.chain t.p).hom ∧ ((t.face.obj i).right = true ↔ (t.p : ℕ) ≤ i) ∨
      IsCounitArrow (step t.chain t.p).hom ∧ ((t.face.obj i).right = true ↔ (t.p : ℕ) < i) := by
  rw [face_obj, obj_right_iff]
  rcases t.index_cases with ⟨h, e⟩ | ⟨h, e⟩
  · refine Or.inl ⟨h, ?_⟩
    rw [e, Fin.succAbove]
    split_ifs with hl <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hl ⊢ <;> omega
  · refine Or.inr ⟨h, ?_⟩
    rw [e, Fin.succAbove]
    split_ifs with hl <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hl ⊢
    omega

theorem succAbove_unit {q : Fin t.dim} (e : t.index = q.succ.castSucc) :
    t.face.obj q.castSucc = t.chain.obj q.castSucc.castSucc ∧
      t.face.obj q.succ = t.chain.obj q.succ.succ := by
  rw [face_obj, face_obj, e, Fin.succAbove_castSucc_self,
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_succ))]
  exact ⟨rfl, rfl⟩

theorem face_mem_nonDegenerate :
    (t.face : (nerve (WordCollage s)) _⦋t.dim⦌) ∈
      (nerve (WordCollage s)).nonDegenerate t.dim := by
  refine HigherFusion.face_mem_nonDegenerate t.index t.nonDegenerate fun q hq e ↦ ?_
  obtain ⟨e₁, e₂⟩ := t.succAbove_unit hq.symm
  have h := congrArg WordCollage.right (e₁.symm.trans (e.trans e₂))
  rcases t.index_cases with ⟨-, hp⟩ | ⟨-, hp⟩ <;>
  · rw [hp] at hq
    have hq' := congrArg Fin.val hq
    simp only [Fin.val_castSucc, Fin.val_succ] at hq'
    rw [(t.obj_left_iff _).2 (by simp; omega), (t.obj_right_iff _).2 (by simp; omega)] at h
    exact Bool.false_ne_true h

/-- The face has no basic step. -/
theorem not_isBasic_face (r : Fin t.dim) : ¬ IsBasic (step t.face r) := fun hb ↦ by
  have hl : (t.face.obj r.castSucc).right = false := hb.left
  have hr : (t.face.obj r.succ).right = true := hb.right
  rcases t.index_cases with ⟨h, e⟩ | ⟨h, e⟩
  · have hp : (t.p : ℕ) = r + 1 := by
      rw [face_obj, obj_left_iff, e, Fin.succAbove] at hl
      rw [face_obj, obj_right_iff, e, Fin.succAbove] at hr
      split_ifs at hl hr <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    have hp' : t.p = r.succ := Fin.ext (by simpa using hp)
    have hi : t.index = r.succ.castSucc := by rw [e, hp']
    have hu := h.of_eq (show step t.chain t.p = _ by rw [hp', step_after])
    rw [face, hi, step_face_middle] at hb
    refine (mem_nonDegenerate_iff.1 t.nonDegenerate) r.castSucc
      (hu.eq_id_of_basic_comp _ ?_ hb)
    exact (t.obj_left_iff _).2 (by simp; omega)
  · have hp : (t.p : ℕ) = r := by
      rw [face_obj, obj_left_iff, e, Fin.succAbove] at hl
      rw [face_obj, obj_right_iff, e, Fin.succAbove] at hr
      split_ifs at hl hr <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    have hp' : t.p = r.castSucc := Fin.ext (by simpa using hp)
    have hi : t.index = r.succ.castSucc := by rw [e, hp', Fin.succ_castSucc]
    have hc : IsCounitArrow (t.chain.map (homOfLE (Fin.castSucc_le_succ r.castSucc))) :=
      h.of_eq (congrArg (step t.chain) hp')
    rw [face, hi, step_face_middle] at hb
    refine (mem_nonDegenerate_iff.1 t.nonDegenerate) r.succ ?_
    rw [step_after]
    exact (hc.eq_id_of_basic_comp _ hb).trans
      (congrArg (fun X ↦ Arrow.mk (𝟙 X)) (congrArg t.chain.obj (Fin.succ_castSucc r)))

theorem chain_notMem : (show (nerve (WordCollage s)) _⦋t.dim + 1⦌ from t.chain) ∉
    (freeSubcomplex s).obj _ := fun h ↦
  Bool.false_ne_true (t.castSucc_left.symm.trans
    ((congrArg WordCollage.right ((h t.p.castSucc).trans (h t.p.succ).symm)).trans t.succ_right))

theorem face_notMem : (show (nerve (WordCollage s)) _⦋t.dim⦌ from t.face) ∉
    (freeSubcomplex s).obj _ := fun h ↦ by
  have hp := h t.p
  rw [face_obj] at hp
  rcases t.index_cases with ⟨hu, e⟩ | ⟨hc, e⟩
  · rw [e, Fin.succAbove_castSucc_self] at hp
    have hl : (t.chain.obj t.p.succ).len = (t.chain.obj t.p.castSucc).len + 1 := hu.len
    have hr := t.succ_right
    have hpos := (t.chain.obj t.p.castSucc).pos
    rw [hp] at hl hr
    obtain rfl : s = true := hr
    have := hpos (Or.inr rfl)
    simp [free] at hl
    omega
  · rw [e, Fin.succAbove_succ_self] at hp
    have hl : (t.chain.obj t.p.succ).len = (t.chain.obj t.p.castSucc).len := hc.len
    have hr := t.castSucc_left
    have hpos := (t.chain.obj t.p.succ).pos (Or.inl t.succ_right)
    rw [hp] at hl hr
    obtain rfl : s = false := hr
    simp [free] at hl
    omega

end Top

/-- A chain from whose left part every map to some right vertex misses the last letter. -/
def IsUnitKind (x : ComposableArrows (WordCollage s) k) : Prop :=
  ∃ j, (x.obj j).right = true ∧
    ∀ i (h : i ≤ j), (x.obj i).right = false → Misses (x.map (homOfLE h))

theorem Top.isUnitKind_face_iff (t : Top s) :
    IsUnitKind t.face ↔ IsUnitArrow (step t.chain t.p).hom := by
  rcases t.index_cases with ⟨h, e⟩ | ⟨h, e⟩
  · refine iff_of_true ?_ h
    refine ⟨t.p, ?_, fun i hi hil ↦ ?_⟩
    · rw [face_obj, e, Fin.succAbove_castSucc_self]
      exact t.succ_right
    · have hle : t.index.succAbove i ≤ t.p.castSucc := (t.obj_left_iff _).1 hil
      have hle' : t.p.castSucc.succ = t.p.succ.castSucc := Fin.succ_castSucc _
      intro x
      have hs : t.index.succAbove t.p = t.p.succ := by rw [e, Fin.succAbove_castSucc_self]
      have key : Arrow.mk (t.face.map (homOfLE hi)) =
          Arrow.mk (t.chain.map (homOfLE hle) ≫
            t.chain.map (homOfLE (Fin.castSucc_le_succ t.p))) := by
        rw [← Functor.map_comp]
        exact map_arrow t.chain rfl hs _ _
      have hm : Misses (t.chain.map (homOfLE hle) ≫
            t.chain.map (homOfLE (Fin.castSucc_le_succ t.p))) := h.misses.comp _
      exact misses_of_eq key hm x
  · refine iff_of_false ?_ fun h' ↦ h.not_misses h'.misses
    rintro ⟨j, hj, hm⟩
    rw [face_obj, obj_right_iff] at hj
    have hne := Fin.val_ne_iff.2 (Fin.succAbove_ne t.index j)
    rw [e] at hne hj
    simp only [Fin.val_succ] at hne
    have hp : t.index.succAbove t.p = t.p.castSucc := by rw [e, Fin.succAbove_succ_self]
    have hij : t.p ≤ j := by
      by_contra hc
      rw [Fin.succAbove_of_castSucc_lt _ _ (by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hc ⊢; omega)] at hj
      simp only [Fin.le_def, Fin.val_castSucc] at hc hj
      omega
    have hle : t.p.succ ≤ t.index.succAbove j := by
      rw [e]
      exact hj
    have key : Arrow.mk (t.face.map (homOfLE hij)) =
        Arrow.mk (t.chain.map (homOfLE (Fin.castSucc_le_succ t.p)) ≫
          t.chain.map (homOfLE hle)) := by
      rw [← Functor.map_comp]
      exact map_arrow t.chain hp rfl _ _
    refine h.not_misses_comp _ (misses_of_eq key.symm (hm t.p hij ?_))
    rw [face_obj, hp]
    exact t.castSucc_left
where
  misses_of_eq {X Y X' Y' : WordCollage s} {f : X ⟶ Y} {f' : X' ⟶ Y'}
      (e : Arrow.mk f = Arrow.mk f') (h : Misses f') : Misses f := by
    obtain rfl : X = X' := congrArg (·.left) e
    obtain rfl : Y = Y' := congrArg (·.right) e
    rwa [Arrow.mk_injective _ _ e]

/-- A top chain is determined by its face. -/
theorem Top.eq_of_face {t t' : Top s}
    (h : SSet.S.mk (X := nerve (WordCollage s)) t.face =
      SSet.S.mk (X := nerve (WordCollage s)) t'.face) : t = t' := by
  obtain ⟨d, y, p, h₁, h₂⟩ := t
  obtain ⟨d', y', p', h₁', h₂'⟩ := t'
  obtain rfl : d = d' := congrArg SSet.S.dim h
  let t : Top s := ⟨d, y, p, h₁, h₂⟩
  let t' : Top s := ⟨d, y', p', h₁', h₂'⟩
  have hf : t.face = t'.face := (SSet.S.ext_iff _ _).1 h
  have hk : IsUnitArrow (step y p).hom ↔ IsUnitArrow (step y' p').hom := by
    rw [← t.isUnitKind_face_iff, hf, t'.isUnitKind_face_iff]
  have hne : ∀ {X Y : WordCollage s} {f : X ⟶ Y}, IsUnitArrow f → IsCounitArrow f → False :=
    fun hu hc ↦ hc.not_misses hu.misses
  obtain rfl : p = p' := by
    have e₁ := t.face_right_iff p
    have e₂ := t'.face_right_iff p
    have e₃ := t.face_right_iff p'
    have e₄ := t'.face_right_iff p'
    rw [hf] at e₁ e₃
    rcases e₁ with ⟨u, a⟩ | ⟨u, a⟩ <;> rcases e₂ with ⟨v, b⟩ | ⟨v, b⟩
    · rcases e₃ with ⟨-, c⟩ | ⟨u', -⟩
      · rcases e₄ with ⟨-, d⟩ | ⟨v', -⟩
        · have := a.symm.trans b
          have := c.symm.trans d
          simp [t, t'] at *
          exact Fin.ext (by omega)
        · exact (hne v v').elim
      · exact (hne u u').elim
    · exact (hne (hk.1 u) v).elim
    · exact (hne (hk.2 v) u).elim
    · rcases e₃ with ⟨u', -⟩ | ⟨-, c⟩
      · exact (hne u' u).elim
      · rcases e₄ with ⟨v', -⟩ | ⟨-, d⟩
        · exact (hne v' v).elim
        · have := a.symm.trans b
          have := c.symm.trans d
          simp [t, t'] at *
          exact Fin.ext (by omega)
  suffices y = y' by subst this; rfl
  rcases t.index_cases with ⟨u, e⟩ | ⟨u, e⟩ <;>
    rcases t'.index_cases with ⟨v, e'⟩ | ⟨v, e'⟩
  · have hf' : (nerve (WordCollage s)).δ p.castSucc y =
      (nerve (WordCollage s)).δ p.castSucc y' := by
      rw [Top.face, Top.face, e, e'] at hf
      exact hf
    have htop : y.obj p.succ = y'.obj p.succ := by
      have := congrArg (fun z : ComposableArrows (WordCollage s) d ↦ z.obj p) hf'
      exact ((congrArg y.obj (Fin.succAbove_castSucc_self p)).symm.trans this).trans
        (congrArg y'.obj (Fin.succAbove_castSucc_self p))
    have hp : step y p = step y' p := u.eq_of_right v htop
    refine ext_face p.castSucc hf' fun j hj ↦ hj.elim (fun hj ↦ ?_)
      (fun hj ↦ by obtain rfl := Fin.castSucc_injective _ hj; exact hp)
    obtain ⟨q, rfl⟩ : ∃ q : Fin d, p = q.succ :=
      ⟨⟨j, by have := congrArg Fin.val hj; simp at this; omega⟩,
        Fin.ext (by have := congrArg Fin.val hj; simp at this ⊢; omega)⟩
    obtain rfl : j = q.castSucc :=
      Fin.ext (by have := congrArg Fin.val hj; simp at this ⊢; omega)
    have hq := congrArg (fun z : ComposableArrows (WordCollage s) d ↦ step z q) hf'
    simp only at hq
    rw [step_face_middle, step_face_middle] at hq
    exact arrow_eq_of_comp_unit (u.of_eq (step_after y q)) (v.of_eq (step_after y' q)) hq
  · exact (hne (hk.1 u) v).elim
  · exact (hne (hk.2 v) u).elim
  · have hf' : (nerve (WordCollage s)).δ p.succ y = (nerve (WordCollage s)).δ p.succ y' := by
      rw [Top.face, Top.face, e, e'] at hf
      exact hf
    have hbot : y.obj p.castSucc = y'.obj p.castSucc := by
      have := congrArg (fun z : ComposableArrows (WordCollage s) d ↦ z.obj p) hf'
      exact ((congrArg y.obj (Fin.succAbove_succ_self p)).symm.trans this).trans
        (congrArg y'.obj (Fin.succAbove_succ_self p))
    have hp : step y p = step y' p := u.eq_of_left v hbot
    refine ext_face p.succ hf' fun j hj ↦ hj.elim
      (fun hj ↦ by obtain rfl := Fin.succ_injective _ hj; exact hp) (fun hj ↦ ?_)
    obtain ⟨q, rfl⟩ : ∃ q : Fin d, p = q.castSucc :=
      ⟨⟨p, (by
        have h₁ : (j : ℕ) = p + 1 := congrArg Fin.val hj
        have h₂ : (j : ℕ) < d + 1 := j.isLt
        omega : (p : ℕ) < d)⟩, rfl⟩
    obtain rfl : j = q.succ :=
      Fin.ext (by have := congrArg Fin.val hj; simp at this ⊢; omega)
    rw [Fin.succ_castSucc] at hf'
    have hq := congrArg (fun z : ComposableArrows (WordCollage s) d ↦ step z q) hf'
    simp only at hq
    rw [step_face_middle, step_face_middle] at hq
    rw [step_after, step_after]
    exact arrow_eq_of_counit_comp u v hq

theorem mk_id_comp {C : Type*} [Category C] {a b c d : C} {f : a ⟶ b} (g : b ⟶ c)
    (h : Arrow.mk f = Arrow.mk (𝟙 d)) : Arrow.mk (f ≫ g) = Arrow.mk g := by
  obtain rfl : a = d := congrArg (·.left) h
  obtain rfl : b = a := congrArg (·.right) h
  rw [show f = 𝟙 b from Arrow.mk_injective _ _ h, Category.id_comp]

theorem mk_comp_id {C : Type*} [Category C] {a b c d : C} (f : a ⟶ b) {g : b ⟶ c}
    (h : Arrow.mk g = Arrow.mk (𝟙 d)) : Arrow.mk (f ≫ g) = Arrow.mk f := by
  obtain rfl : b = d := congrArg (·.left) h
  obtain rfl : c = b := congrArg (·.right) h
  rw [show g = 𝟙 c from Arrow.mk_injective _ _ h, Category.comp_id]

theorem ne_id_of_crossing {a : Arrow (WordCollage s)} (h₁ : a.left.right = false)
    (h₂ : a.right.right = true) (X : WordCollage s) : a ≠ Arrow.mk (𝟙 X) := fun e ↦ by
  subst e
  exact Bool.false_ne_true (h₁.symm.trans h₂)

/-- A chain which is neither a top one nor made of the word of no letters is a face of one. -/
theorem exists_top (x : ComposableArrows (WordCollage s) k)
    (hx : (x : (nerve (WordCollage s)) _⦋k⦌) ∈ (nerve (WordCollage s)).nonDegenerate k)
    (hx' : (show (nerve (WordCollage s)) _⦋k⦌ from x) ∉ (freeSubcomplex s).obj _)
    (hb : ∀ r, ¬ IsBasic (step x r)) :
    ∃ t : Top s, SSet.S.mk (X := nerve (WordCollage s)) x =
      SSet.S.mk (X := nerve (WordCollage s)) t.face := by
  suffices ∃ (y : ComposableArrows (WordCollage s) (k + 1)) (i : Fin (k + 2)) (p : Fin (k + 1)),
      (nerve (WordCollage s)).δ i y = x ∧ IsBasic (step y p) ∧
      (IsUnitArrow (step y p).hom → i = p.castSucc) ∧
      (IsCounitArrow (step y p).hom → i = p.succ) ∧
      ∀ j : Fin (k + 1), j.succ = i ∨ j.castSucc = i →
        step y j ≠ Arrow.mk (𝟙 (y.obj j.castSucc)) by
    obtain ⟨y, i, p, hy, hp, hu, hc, hs⟩ := this
    let t : Top s := ⟨k, y, p, mem_nonDegenerate_of_face i (Eq.mpr (congrArg (· ∈ _) hy) hx) hs, hp⟩
    have hi : t.index = i := t.index_cases.elim (fun h ↦ h.2.trans (hu h.1).symm)
      fun h ↦ h.2.trans (hc h.1).symm
    refine ⟨t, congrArg SSet.S.mk ?_⟩
    rw [Top.face, hi]
    exact hy.symm
  have hne : ∀ {X Y : WordCollage s} {f : X ⟶ Y}, IsUnitArrow f → IsCounitArrow f → False :=
    fun hu hc ↦ hc.not_misses hu.misses
  cases h₀ : (x.obj 0).right with
  | true =>
    obtain ⟨U, u, hu⟩ := exists_isUnitArrow h₀ fun hs ↦ by
      subst hs
      by_contra hlen
      have h0 : x.obj 0 = free true := WordCollage.ext h₀
        (by have := (x.obj 0).pos (Or.inr rfl); simp [free]; omega)
      exact hx' fun i ↦
        eq_free_of_hom_from_free (eqToHom h0.symm ≫ x.map (homOfLE (Fin.zero_le i)))
    refine ⟨x.precomp u, 0, 0, δ_zero_precomp x u, Or.inl hu, fun _ ↦ rfl,
      fun hc ↦ (hne hu hc).elim, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := hj.elim (fun e ↦ (Fin.succ_ne_zero j e).elim)
      fun e ↦ Fin.ext (congrArg Fin.val e : (j : ℕ) = 0)
    exact ne_id_of_crossing hu.left hu.right _
  | false =>
    cases h₁ : (x.obj (Fin.last k)).right with
    | false =>
      have hpos : 0 < (x.obj (Fin.last k)).len := by
        by_contra hlen
        cases s with
        | true => exact hlen ((x.obj _).pos (Or.inr rfl))
        | false =>
          have hl : x.obj (Fin.last k) = free false :=
            WordCollage.ext h₁ (by simp [free]; omega)
          exact hx' fun i ↦
            eq_free_of_hom_to_free (x.map (homOfLE (Fin.le_last i)) ≫ eqToHom hl)
      obtain ⟨V, c, hc⟩ := exists_isCounitArrow h₁ hpos
      obtain ⟨y, hy, hyc⟩ := exists_append x c
      have hc' : IsCounitArrow (step y (Fin.last k)).hom := hc.of_eq hyc.symm
      refine ⟨y, Fin.last (k + 1), Fin.last k, hy, Or.inr hc',
        fun hu ↦ (hne hu hc').elim, fun _ ↦ (Fin.succ_last k).symm, fun j hj ↦ ?_⟩
      obtain rfl : j = Fin.last k := hj.elim (fun e ↦ Fin.succ_injective _ (e.trans
        (Fin.succ_last k).symm)) fun e ↦ absurd e (Fin.castSucc_lt_last j).ne
      exact ne_id_of_crossing hc'.left hc'.right _
    | true =>
      obtain ⟨q, hq, hq'⟩ : ∃ q : Fin k,
          (x.obj q.castSucc).right = false ∧ (x.obj q.succ).right = true := by
        by_contra hno
        simp only [not_exists, not_and, Bool.not_eq_true] at hno
        have : ∀ i, (x.obj i).right = false := fun i ↦ Fin.induction h₀ hno i
        exact Bool.false_ne_true ((this _).symm.trans h₁)
      have hpos : q.castSucc.succ = q.succ.castSucc := Fin.succ_castSucc q
      have hsteps : ∀ {y : ComposableArrows (WordCollage s) (k + 1)} (j : Fin (k + 1)),
          j.succ = q.succ.castSucc ∨ j.castSucc = q.succ.castSucc →
          step y q.castSucc ≠ Arrow.mk (𝟙 (y.obj q.castSucc.castSucc)) →
          step y q.succ ≠ Arrow.mk (𝟙 (y.obj q.succ.castSucc)) →
          step y j ≠ Arrow.mk (𝟙 (y.obj j.castSucc)) := by
        rintro y j (e | e) h h'
        · obtain rfl : j = q.castSucc := Fin.succ_injective _ (e.trans hpos.symm)
          exact h
        · obtain rfl : j = q.succ := Fin.castSucc_injective _ e
          exact h'
      by_cases hm : Misses (x.map (homOfLE (Fin.castSucc_le_succ q)))
      · obtain ⟨U, g, u, hu, hgu⟩ := exists_factor_unit hq hq' hm
        obtain ⟨y, hy, hyg, hyu⟩ := exists_insert x q g u hgu
        rw [hpos] at hy
        have hu' : IsUnitArrow (step y q.succ).hom := hu.of_eq hyu.symm
        refine ⟨y, q.succ.castSucc, q.succ, hy, Or.inl hu', fun _ ↦ rfl,
          fun hc ↦ (hne hu' hc).elim, fun j hj ↦ hsteps j hj (fun e ↦ hb q ?_)
          (ne_id_of_crossing hu'.left hu'.right _)⟩
        refine Or.inl (hu.of_eq ?_)
        rw [← mk_id_comp u (hyg.symm.trans e), hgu]
        rfl
      · obtain ⟨V, c, g, hc, hcg⟩ := exists_factor_counit hq hq' hm
        obtain ⟨y, hy, hyc, hyg⟩ := exists_insert x q c g hcg
        rw [hpos] at hy
        have hc' : IsCounitArrow (step y q.castSucc).hom := hc.of_eq hyc.symm
        refine ⟨y, q.succ.castSucc, q.castSucc, hy, Or.inr hc',
          fun hu ↦ (hne hu hc').elim, fun _ ↦ hpos.symm, fun j hj ↦ hsteps j hj
          (ne_id_of_crossing hc'.left hc'.right _) (fun e ↦ hb q ?_)⟩
        refine Or.inr (hc.of_eq ?_)
        rw [← mk_comp_id c (hyg.symm.trans e), hcg]
        rfl

/-- The weight of a word: sources of basic arrows weigh more than counit targets and less than
unit targets. -/
def weight (X : WordCollage s) : ℕ :=
  2 * X.len + if X.right then 0 else 1

/-- The total weight of a chain. -/
def chainWeight (x : ComposableArrows (WordCollage s) k) : ℕ :=
  ∑ i, weight (x.obj i)

theorem chainWeight_δ (x : ComposableArrows (WordCollage s) (k + 1)) (i : Fin (k + 2)) :
    chainWeight x = weight (x.obj i) +
      chainWeight ((nerve (WordCollage s)).δ i x : ComposableArrows (WordCollage s) k) :=
  Fin.sum_univ_succAbove (fun l ↦ weight (x.obj l)) i

/-- A face of a top chain, other than its own, with no basic step omits the other end of the basic
step, and so weighs less. -/
theorem Top.chainWeight_lt (t : Top s) {i : Fin (t.dim + 2)} (hi : i ≠ t.index)
    (hb : ∀ r, ¬ IsBasic
      (step ((nerve (WordCollage s)).δ i t.chain : ComposableArrows (WordCollage s) t.dim) r)) :
    chainWeight ((nerve (WordCollage s)).δ i t.chain : ComposableArrows (WordCollage s) t.dim) <
      chainWeight t.face := by
  have hi' : i = t.p.castSucc ∨ i = t.p.succ := by
    by_contra h
    rw [not_or] at h
    have h₁ : (i : ℕ) ≠ t.p := fun e ↦ h.1 (Fin.ext e)
    have h₂ : (i : ℕ) ≠ t.p + 1 := fun e ↦ h.2 (Fin.ext e)
    rcases lt_or_gt_of_ne h₁ with hl | hl
    · obtain ⟨r, hr⟩ : ∃ r : Fin t.dim, (r : ℕ) + 1 = t.p :=
        ⟨⟨(t.p : ℕ) - 1, by omega⟩, by simp only; omega⟩
      refine hb r ?_
      rw [step_δ_ge _ (by omega : (i : ℕ) ≤ r), show r.succ = t.p from Fin.ext hr]
      exact t.basic
    · obtain ⟨r, hr⟩ : ∃ r : Fin t.dim, (r : ℕ) = t.p :=
        ⟨⟨(t.p : ℕ), by omega⟩, rfl⟩
      refine hb r ?_
      rw [step_δ_lt _ (by omega : (r : ℕ) + 1 < i), show r.castSucc = t.p from Fin.ext hr]
      exact t.basic
  have e₁ := chainWeight_δ t.chain i
  have e₂ := chainWeight_δ t.chain t.index
  have hw₁ : weight (t.chain.obj t.p.castSucc) = 2 * (t.chain.obj t.p.castSucc).len + 1 := by
    simp [weight, t.castSucc_left]
  have hw₂ : weight (t.chain.obj t.p.succ) = 2 * (t.chain.obj t.p.succ).len := by
    simp [weight, t.succ_right]
  change _ < chainWeight ((nerve (WordCollage s)).δ t.index t.chain :
    ComposableArrows (WordCollage s) t.dim)
  rcases t.index_cases with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases hi' with rfl | rfl
  · exact (hi e.symm).elim
  · have hl : (t.chain.obj t.p.succ).len = (t.chain.obj t.p.castSucc).len + 1 := h.len
    rw [e] at e₂ ⊢
    omega
  · have hl : (t.chain.obj t.p.succ).len = (t.chain.obj t.p.castSucc).len := h.len
    rw [e] at e₂ ⊢
    omega
  · exact (hi e.symm).elim

/-- The pairing of the chains of the collage around the word of no letters. -/
noncomputable def pairingCore (s : Bool) : (freeSubcomplex s).PairingCore where
  ι := Top s
  dim t := t.dim
  simplex t := t.chain
  index t := t.index
  nonDegenerate₁ t := t.nonDegenerate
  nonDegenerate₂ t := t.face_mem_nonDegenerate
  notMem₁ t := t.chain_notMem
  notMem₂ t := t.face_notMem
  injective_type₁' {t t'} h := by
    obtain ⟨d, y, p, h₁, h₂⟩ := t
    obtain ⟨d', y', p', h₁', h₂'⟩ := t'
    obtain rfl : d = d' := Nat.succ.inj (congrArg SSet.S.dim h)
    obtain rfl : y = y' := (SSet.S.ext_iff _ _).1 h
    obtain rfl : p = p' := crossing_unique y h₂.left h₂.right h₂'.left h₂'.right
    rfl
  injective_type₂' h := Top.eq_of_face h
  type₁_ne_type₂' t t' h := by
    obtain ⟨d, y, p, h₁, h₂⟩ := t
    obtain ⟨d', y', p', h₁', h₂'⟩ := t'
    obtain rfl : d + 1 = d' := congrArg SSet.S.dim h
    have e := (SSet.S.ext_iff _ _).1 h
    exact Top.not_isBasic_face ⟨d + 1, y', p', h₁', h₂'⟩ p
      ((congrArg (fun z : ComposableArrows (WordCollage s) (d + 1) ↦ IsBasic (step z p)) e).mp h₂)
  surjective' x := by
    obtain ⟨k, x, hx, hx', rfl⟩ := x.mk_surjective
    by_cases hb : ∃ r, IsBasic (step x r)
    · obtain ⟨r, hr⟩ := hb
      obtain _ | d := k
      · exact r.elim0
      · exact ⟨⟨d, x, r, hx, hr⟩, Or.inl rfl⟩
    · obtain ⟨t, ht⟩ := exists_top x hx hx' (not_exists.1 hb)
      exact ⟨t, Or.inr ht⟩

instance pairingCore_isProper (s : Bool) : (pairingCore s).IsProper where
  isUniquelyCodimOneFace t := by
    refine (SSet.S.IsUniquelyCodimOneFace.iff _ _).2 ⟨Top.index t, rfl, fun i hi ↦ ?_⟩
    by_contra hne
    have hi' : ((nerve (WordCollage s)).δ i (Top.chain t) :
        ComposableArrows (WordCollage s) (Top.dim t)) = Top.face t := hi
    refine lt_irrefl (chainWeight (Top.face t)) ?_
    have := Top.chainWeight_lt t hne fun r ↦ ?_
    · exact lt_of_eq_of_lt (congrArg chainWeight hi').symm this
    · exact fun h ↦ Top.not_isBasic_face t r
        ((congrArg (fun z : ComposableArrows (WordCollage s) (Top.dim t) ↦ IsBasic (step z r))
          hi').mp h)

instance pairingCore_isRegular (s : Bool) : (pairingCore s).IsRegular := by
  refine SSet.Subcomplex.PairingCore.WeakRankFunction.isRegular (α := ℕ)
    { rank := fun t : Top s ↦ chainWeight t.face
      lt := fun {t t'} htt hd ↦ ?_ }
  obtain ⟨hne, hlt⟩ := htt
  obtain ⟨f, hf, hfs⟩ := SSet.N.le_iff_exists_mono.1 hlt.le
  obtain ⟨d, y, p, h₁, h₂⟩ := t
  obtain rfl : d = Top.dim t' := hd
  change (⦋Top.dim t'⦌ ⟶ ⦋Top.dim t' + 1⦌) at f
  have : Mono (show ⦋Top.dim t'⦌ ⟶ ⦋Top.dim t' + 1⦌ from f) := hf
  obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono f
  have hx : ((nerve (WordCollage s)).δ i (Top.chain t') :
      ComposableArrows (WordCollage s) (Top.dim t')) =
        Top.face ⟨Top.dim t', y, p, h₁, h₂⟩ := hfs
  have hb : ∀ r, ¬ IsBasic (step ((nerve (WordCollage s)).δ i (Top.chain t') :
      ComposableArrows (WordCollage s) (Top.dim t')) r) := fun r h ↦
    Top.not_isBasic_face ⟨Top.dim t', y, p, h₁, h₂⟩ r
      ((congrArg (fun z : ComposableArrows (WordCollage s) (Top.dim t') ↦ IsBasic (step z r))
        hx).mp h)
  refine lt_of_eq_of_lt (congrArg chainWeight hx).symm (Top.chainWeight_lt t' ?_ hb)
  rintro rfl
  exact hne (Top.eq_of_face (congrArg SSet.S.mk hx.symm))

end HigherFusion.WordCollage
