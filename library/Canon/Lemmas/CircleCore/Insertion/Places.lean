/-
Cells that are changed at one place.
-/
import Canon.Lemmas.CircleCore.Fillings.Lifts

/-!
# Cells that are changed at one place

A place in a grid is a label, a column and a row. Two cells agree off a place if they have the same
faces, except those that see the place: those which keep the label and cross the column and the row.
Something can be put into a cell at a place, in an essentially unique way, if the faces that do not
see the place generate, together with some others, a shape with fillers.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Sees π t`: the face `t` sees the place `π`.
* `AdditionalLemmas.CircleCore.AgreeOff π p q`: the cells `p` and `q` agree off the place `π`.
* `AdditionalLemmas.CircleCore.LooksLike π p y`: the cells `y` look like `p` off the place `π`.
* `AdditionalLemmas.CircleCore.exists_withFree`: cells with a given face that otherwise look like `p`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Steps

variable {a a' : ℕ} {x x' : SimplexCategoryᵒᵖ}

/-- A map of simplices crosses a step of its target. -/
def Crosses (i : Fin a) (t : op ⦋a⦌ ⟶ x) : Prop :=
  t.unop.toOrderHom 0 ≤ i.castSucc ∧ i.succ ≤ t.unop.toOrderHom (Fin.last _)

/-- A composite crosses only what its first map crosses. -/
theorem Crosses.left {i : Fin a} {s : op ⦋a⦌ ⟶ x} {t : x ⟶ x'} (h : Crosses i (s ≫ t)) :
    Crosses i s :=
  ⟨(s.unop.toOrderHom.monotone (Fin.zero_le _)).trans h.1,
    h.2.trans (s.unop.toOrderHom.monotone (Fin.le_last _))⟩

/-- The step `i'` of the source goes over the step `i` of the target. -/
def Carries (s : op ⦋a⦌ ⟶ op ⦋a'⦌) (i : Fin a) (i' : Fin a') : Prop :=
  s.unop.toOrderHom i'.castSucc ≤ i.castSucc ∧ i.castSucc < s.unop.toOrderHom i'.succ

theorem carries_id (i : Fin a) : Carries (𝟙 _) i i :=
  ⟨le_rfl, Fin.castSucc_lt_succ⟩

theorem Carries.crosses_comp_iff {s : op ⦋a⦌ ⟶ op ⦋a'⦌} {i : Fin a} {i' : Fin a'}
    (h : Carries s i i') {t : op ⦋a'⦌ ⟶ x} : Crosses i (s ≫ t) ↔ Crosses i' t := by
  have hs := s.unop.toOrderHom.monotone
  constructor
  · rintro ⟨h₀, h₁⟩
    constructor
    · by_contra! H
      exact absurd ((hs (Fin.castSucc_lt_iff_succ_le.1 H)).trans h₀) h.2.not_ge
    · by_contra! H
      exact absurd (h₁.trans ((hs (Fin.le_castSucc_iff.2 H)).trans h.1)) Fin.castSucc_lt_succ.not_ge
  · rintro ⟨h₀, h₁⟩
    exact ⟨(hs h₀).trans h.1, (Fin.castSucc_lt_iff_succ_le.1 h.2).trans (hs h₁)⟩

theorem Carries.comp {a'' : ℕ} {s : op ⦋a⦌ ⟶ op ⦋a'⦌} {s' : op ⦋a'⦌ ⟶ op ⦋a''⦌} {i : Fin a}
    {i' : Fin a'} {i'' : Fin a''} (h : Carries s i i') (h' : Carries s' i' i'') :
    Carries (s ≫ s') i i'' :=
  ⟨(s.unop.toOrderHom.monotone h'.1).trans h.1,
    h.2.trans_le (s.unop.toOrderHom.monotone (Fin.castSucc_lt_iff_succ_le.1 h'.2))⟩

end Steps

section Places

variable {m a b m' a' b' : ℕ} {d d' : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}

/-- The index of the cells over `⟨m⟩` with `a` columns and `b` rows. -/
abbrev gridObj (m a b : ℕ) : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ :=
  (m, op ⦋a⦌, op ⦋b⦌)

/-- Maps of indices agree if they do so on labels, lines and levels. -/
theorem gridObj_hom_ext {s t : gridObj m a b ⟶ gridObj m' a' b'}
    (h : (∀ j : Fin (m + 1), (s.1.hom.toFun j : Fin (m' + 1)) = t.1.hom.toFun j) ∧
      (∀ i : Fin (a' + 1), (s.2.1.unop.toOrderHom i : Fin (a + 1)) = t.2.1.unop.toOrderHom i) ∧
      ∀ i : Fin (b' + 1), (s.2.2.unop.toOrderHom i : Fin (b + 1)) = t.2.2.unop.toOrderHom i :=
        by decide) : s = t :=
  Prod.ext (SegalGamma.hom_ext h.1) (Prod.ext
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h.2.1))))
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h.2.2)))))

/-- The map of indices with the labels `γ`, the lines `α` and the levels `β`. -/
def gridFace (m' : ℕ) (γ : Fin m → Fin (m' + 1)) (α : Fin (a' + 1) → Fin (a + 1))
    (β : Fin (b' + 1) → Fin (b + 1)) (hα : Monotone α := by decide) (hβ : Monotone β := by decide) :
    gridObj m a b ⟶ gridObj m' a' b' :=
  SegalGamma.ofFun γ ×ₘ Quiver.Hom.op (SimplexCategory.Hom.mk ⟨α, hα⟩ : ⦋a'⦌ ⟶ ⦋a⦌) ×ₘ
    Quiver.Hom.op (SimplexCategory.Hom.mk ⟨β, hβ⟩ : ⦋b'⦌ ⟶ ⦋b⦌)

/-- The face `t` of a cell sees the place `π`, given by a label, a column and a row. -/
def Sees (π : Fin m × Fin a × Fin b) (t : gridObj m a b ⟶ d) : Prop :=
  t.1.hom.toFun π.1.succ ≠ 0 ∧ Crosses π.2.1 t.2.1 ∧ Crosses π.2.2 t.2.2

/-- A face of a face sees only what the face sees. -/
theorem Sees.left {π : Fin m × Fin a × Fin b} {s : gridObj m a b ⟶ d} {t : d ⟶ d'}
    (h : Sees π (s ≫ t)) : Sees π s :=
  ⟨fun e => h.1 ((congrArg t.1.hom.toFun e).trans t.1.hom.map_point), h.2.1.left, h.2.2.left⟩

/-- The face `s` shows the place `π` as its place `π'`. -/
def Shows (s : gridObj m a b ⟶ gridObj m' a' b') (π : Fin m × Fin a × Fin b)
    (π' : Fin m' × Fin a' × Fin b') : Prop :=
  s.1.hom.toFun π.1.succ = π'.1.succ ∧ Carries s.2.1 π.2.1 π'.2.1 ∧ Carries s.2.2 π.2.2 π'.2.2

theorem Shows.sees_comp_iff {s : gridObj m a b ⟶ gridObj m' a' b'} {π : Fin m × Fin a × Fin b}
    {π' : Fin m' × Fin a' × Fin b'} (h : Shows s π π') {t : gridObj m' a' b' ⟶ d} :
    Sees π (s ≫ t) ↔ Sees π' t :=
  and_congr (not_congr (by rw [← h.1]; rfl))
    (and_congr h.2.1.crosses_comp_iff h.2.2.crosses_comp_iff)

theorem Shows.comp {m'' a'' b'' : ℕ} {s : gridObj m a b ⟶ gridObj m' a' b'}
    {s' : gridObj m' a' b' ⟶ gridObj m'' a'' b''} {π : Fin m × Fin a × Fin b}
    {π' : Fin m' × Fin a' × Fin b'} {π'' : Fin m'' × Fin a'' × Fin b''} (h : Shows s π π')
    (h' : Shows s' π' π'') : Shows (s ≫ s') π π'' :=
  ⟨(congrArg s'.1.hom.toFun h.1).trans h'.1, h.2.1.comp h'.2.1, h.2.2.comp h'.2.2⟩

variable {n : ℕ}
  {Z : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} n}
  {X Y : NUpleSimplicialSpace.{u} n}

/-- The cells `p` and `q` have the same faces, except those that see the place `π`. -/
def AgreeOff (π : Fin m × Fin a × Fin b) (p q : (Z.obj (gridObj m a b)).Obj) : Prop :=
  ∀ ⦃d⦄ (t : gridObj m a b ⟶ d), ¬ Sees π t → objMap (Z.map t) p = objMap (Z.map t) q

namespace AgreeOff

variable {π : Fin m × Fin a × Fin b} {p q r : (Z.obj (gridObj m a b)).Obj}

theorem refl (π : Fin m × Fin a × Fin b) (p : (Z.obj (gridObj m a b)).Obj) : AgreeOff π p p :=
  fun _ _ _ => rfl

theorem of_eq (h : p = q) : AgreeOff π p q := h ▸ refl π p

theorem symm (h : AgreeOff π p q) : AgreeOff π q p := fun _ t ht => (h t ht).symm

theorem trans (h : AgreeOff π p q) (h' : AgreeOff π q r) : AgreeOff π p r :=
  fun _ t ht => (h t ht).trans (h' t ht)

/-- Faces that show the place. -/
theorem map (h : AgreeOff π p q) {s : gridObj m a b ⟶ gridObj m' a' b'}
    {π' : Fin m' × Fin a' × Fin b'} (hs : Shows s π π') :
    AgreeOff π' (objMap (Z.map s) p) (objMap (Z.map s) q) := fun _ t ht => by
  have h' (p) : objMap (Z.map t) (objMap (Z.map s) p) = objMap (Z.map (s ≫ t)) p :=
    (congrArg (objMap · p) (Z.map_comp s t)).symm
  rw [h', h']
  exact h _ fun H => ht (hs.sees_comp_iff.1 H)

end AgreeOff

/-- The cells `y` look like `p` off the place `π`. -/
def LooksLike (π : Fin m × Fin a × Fin b) (p : (Z.obj (gridObj m a b)).Obj)
    (y : X ⟶ Z.obj (gridObj m a b)) : Prop :=
  ∀ ⦃d⦄ (t : gridObj m a b ⟶ d), ¬ Sees π t → y ≫ Z.map t = constHom (objMap (Z.map t) p) X

namespace LooksLike

variable {π : Fin m × Fin a × Fin b} {p q : (Z.obj (gridObj m a b)).Obj}
  {y : X ⟶ Z.obj (gridObj m a b)}

theorem of_agreeOff (h : LooksLike π p y) (h' : AgreeOff π p q) : LooksLike π q y :=
  fun _ t ht => (h t ht).trans (congrArg (constHom · X) (h' t ht))

/-- Faces that show the place. -/
theorem map (h : LooksLike π p y) {s : gridObj m a b ⟶ gridObj m' a' b'}
    {π' : Fin m' × Fin a' × Fin b'} (hs : Shows s π π') :
    LooksLike π' (objMap (Z.map s) p) (y ≫ Z.map s) := fun _ t ht => by
  have h' : objMap (Z.map t) (objMap (Z.map s) p) = objMap (Z.map (s ≫ t)) p :=
    (congrArg (objMap · p) (Z.map_comp s t)).symm
  rw [Category.assoc, ← Functor.map_comp, h']
  exact h _ fun H => ht (hs.sees_comp_iff.1 H)

end LooksLike

end Places

section Fill

variable {n : ℕ} {J : Type} [SmallCategory J] {Z : J ⥤ NUpleSimplicialSpace.{u} n} {c e : J}

/-- The face `s` of a cell, together with all faces with the property `F`. -/
def withFree (s : c ⟶ e) (F : ∀ {d}, (c ⟶ d) → Prop) :
    ∀ k : Option {f : Σ d, c ⟶ d // F f.2}, c ⟶ k.elim e fun f => f.1.1
  | none => s
  | some f => f.1.2

theorem exists_withFree_comp_iff (s : c ⟶ e) (F : ∀ {d}, (c ⟶ d) → Prop)
    (hF : ∀ {d d'} {f : c ⟶ d} (g : d ⟶ d'), F f → F (f ≫ g)) {x : J} (f : c ⟶ x) :
    (∃ k, ∃ t : _ ⟶ x, withFree s F k ≫ t = f) ↔ (∃ t : e ⟶ x, s ≫ t = f) ∨ F f := by
  constructor
  · rintro ⟨_ | g, t, rfl⟩
    · exact .inl ⟨t, rfl⟩
    · exact .inr (hF t g.2)
  · rintro (⟨t, h⟩ | h)
    · exact ⟨none, t, h⟩
    · exact ⟨some ⟨⟨x, f⟩, h⟩, 𝟙 x, Category.comp_id f⟩

/-- **Cells with a given face `y` that otherwise look like `p`.** -/
theorem exists_withFree (s : c ⟶ e) [Epi s] (F : ∀ {d}, (c ⟶ d) → Prop)
    (hF : ∀ {d d'} {f : c ⟶ d} (g : d ⟶ d'), F f → F (f ≫ g))
    (h : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces Z (withFree s F)))
    {A B : NUpleSimplicialSpace.{u} n} (i : A ⟶ B) [Mono i] {q : A ⟶ Z.obj c} {p : B ⟶ Z.obj c}
    {y : B ⟶ Z.obj e}
    (hy : ∀ {d} (t : e ⟶ d), F (s ≫ t) → y ≫ Z.map t = p ≫ Z.map (s ≫ t))
    (hqy : i ≫ y = q ≫ Z.map s) (hqp : ∀ {d} (t : c ⟶ d), F t → i ≫ p ≫ Z.map t = q ≫ Z.map t) :
    ∃ w : B ⟶ Z.obj c, i ≫ w = q ∧ w ≫ Z.map s = y ∧
      ∀ {d} (t : c ⟶ d), F t → w ≫ Z.map t = p ≫ Z.map t := by
  let v : ∀ k : Option {f : Σ d, c ⟶ d // F f.2}, B ⟶ Z.obj (k.elim e fun f => f.1.1)
    | none => y
    | some f => p ≫ Z.map f.1.2
  have free {d₁ d₂ d : J} {f : c ⟶ d₁} {f' : c ⟶ d₂} (t : d₁ ⟶ d) (t' : d₂ ⟶ d)
      (h : f ≫ t = f' ≫ t') : (p ≫ Z.map f) ≫ Z.map t = (p ≫ Z.map f') ≫ Z.map t' := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h]
  have mixed {d d'} {f : c ⟶ d'} (hf : F f) (t : e ⟶ d) (t' : d' ⟶ d) (h : s ≫ t = f ≫ t') :
      y ≫ Z.map t = (p ≫ Z.map f) ≫ Z.map t' := by
    rw [hy t (h ▸ hF t' hf), h, Functor.map_comp, Category.assoc]
  let b : B ⟶ faces Z (withFree s F) := faces.lift v fun {k k' d} t t' h => by
    obtain _ | f := k <;> obtain _ | f' := k'
    · exact congrArg (y ≫ Z.map ·) ((cancel_epi s).1 h)
    · exact mixed f'.2 t t' h
    · exact (mixed f.2 t' t h.symm).symm
    · exact free t t' h
  have sq : CommSq q i (toFaces Z (withFree s F)) b := ⟨faces.hom_ext (by
    rintro (_ | f)
    · exact hqy.symm
    · exact (hqp f.1.2 f.2).symm)⟩
  have := h i ‹_›
  obtain ⟨⟨w, hw, hw'⟩⟩ := (inferInstance : sq.HasLift).exists_lift
  have hw' (k) := congrArg (· ≫ faces.proj Z (withFree s F) k) hw'
  exact ⟨w, hw, hw' none, fun {d} t ht => hw' (some ⟨⟨d, t⟩, ht⟩)⟩

end Fill

end AdditionalLemmas.CircleCore

end
