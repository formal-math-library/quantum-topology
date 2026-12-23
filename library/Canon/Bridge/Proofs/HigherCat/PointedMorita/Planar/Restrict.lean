import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Curve

/-!
# Restricted curves and pushed tags

A curve `D` in `[b]` restricts a curve `C` in `[a]` along `g : [b] ⟶ [a]` and maps `φ`, `ψ` of
finite pointed sets when its visits are those of the vertices over the visits of `C`, in their
order, with the tags between `φ` and `ψ`. Then the lines of `D` at `ξ` are those of `C` at `ξ ≫ g`, and its folds
those of `C` between `φ` and `ψ`, exactly.

## Main definitions and results

* `Canon.Planar.Curve.Restricts`, `Canon.Planar.Curve.push`
* `Canon.Planar.Curve.Restricts.lineMap_eq`, `Canon.Planar.Curve.Restricts.afterValue_eq`
-/

open CategoryTheory Opposite Simplicial

namespace Canon.Planar.Curve

variable {q p p' p'' : SegalGamma} {A B : SimplexCategory}

/-- `D` is the restriction of `C` along `g`, with the tags between `φ` and `ψ`. -/
structure Restricts (D : Curve q p'' B) (C : Curve p p' A) (g : B ⟶ A) (φ : q ⟶ p)
    (ψ : p' ⟶ p'') where
  /-- The visit of `C` under a visit of `D`. -/
  under : Fin D.length → Fin C.length
  /-- The visited vertices lie over the visited ones. -/
  vertex_eq : ∀ t, g.toOrderHom (D.visit t).vertex = (C.visit (under t)).vertex
  /-- The directions agree. -/
  up_eq : ∀ t, (D.visit t).up = (C.visit (under t)).up
  /-- The tags are between `φ` and `ψ`. -/
  tag_eq : ∀ t, (D.visit t).tag = φ ≫ (C.visit (under t)).tag ≫ ψ
  /-- Later visits lie over later visits, or further in the direction of the same visit. -/
  order : ∀ s t, s < t → under s < under t ∨ under s = under t ∧
    if (D.visit s).up then (D.visit s).vertex < (D.visit t).vertex
    else (D.visit t).vertex < (D.visit s).vertex
  /-- Every vertex over a visited one is visited. -/
  cover : ∀ s u, g.toOrderHom u = (C.visit s).vertex → ∃ t, under t = s ∧ (D.visit t).vertex = u

variable {D : Curve q p'' B} {C : Curve p p' A} {g : B ⟶ A} {φ : q ⟶ p} {ψ : p' ⟶ p''}
  {l l' : SimplexCategory}

namespace Restricts

variable (R : Restricts D C g φ ψ)

/-- A lift along the restricted curve as one along the curve. -/
def toPoint {ξ : l ⟶ B} (x : D.Point ξ) : C.Point (ξ ≫ g) :=
  ⟨R.under x.idx, x.vtx, by
    show g.toOrderHom (ξ.toOrderHom x.vtx) = _
    rw [x.over]
    exact R.vertex_eq _⟩

theorem toPoint_strictMono {ξ : l ⟶ B} : StrictMono (R.toPoint (ξ := ξ)) := by
  intro x y h
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.1 h
  have key : R.toPoint x ≠ R.toPoint y ∧ R.toPoint x ≤ R.toPoint y := by
    rcases (Point.le_iff _ _).1 hle with h₁ | ⟨h₁, h₂⟩
    · rcases R.order _ _ (Fin.lt_def.2 h₁) with h₃ | ⟨h₃, h₄⟩
      · exact ⟨fun e => h₃.ne (congrArg Point.idx e :), (Point.le_iff _ _).2 (Or.inl h₃)⟩
      · refine ⟨fun e => ?_, (Point.le_iff _ _).2 (Or.inr ⟨h₃, ?_⟩)⟩
        · have e' : x.vtx = y.vtx := (congrArg Point.vtx e :)
          have : (D.visit x.idx).vertex = (D.visit y.idx).vertex := by
            rw [← x.over, ← y.over, e']
          rw [this] at h₄
          split_ifs at h₄ <;> exact lt_irrefl _ h₄
        · change if (C.visit (R.under x.idx)).up then x.vtx ≤ y.vtx else y.vtx ≤ x.vtx
          rw [← R.up_eq]
          have hmono : ∀ {i i' : Fin (l.len + 1)}, i ≤ i' → ξ.toOrderHom i ≤ ξ.toOrderHom i' :=
            fun h => ξ.toOrderHom.monotone h
          rw [← x.over, ← y.over] at h₄
          split_ifs at h₄ ⊢
          · exact le_of_lt (lt_of_not_ge fun hh => absurd (hmono hh) (not_le.2 h₄))
          · exact le_of_lt (lt_of_not_ge fun hh => absurd (hmono hh) (not_le.2 h₄))
    · refine ⟨fun e => hne (Point.ext h₁ (congrArg Point.vtx e :)),
        (Point.le_iff _ _).2 (Or.inr ⟨congrArg R.under h₁, ?_⟩)⟩
      change if (C.visit (R.under x.idx)).up then x.vtx ≤ y.vtx else y.vtx ≤ x.vtx
      rw [← R.up_eq]
      exact h₂
  exact lt_of_le_of_ne key.2 key.1

theorem toPoint_surjective {ξ : l ⟶ B} : Function.Surjective (R.toPoint (ξ := ξ)) := fun z => by
  obtain ⟨t, ht, hu⟩ := R.cover z.idx (ξ.toOrderHom z.vtx) z.over
  exact ⟨⟨t, z.vtx, hu.symm⟩, Point.ext ht rfl⟩

/-- The lifts along the restricted curve are those along the curve. -/
noncomputable def pointIso (ξ : l ⟶ B) : D.Point ξ ≃o C.Point (ξ ≫ g) :=
  R.toPoint_strictMono.orderIsoOfSurjective _ R.toPoint_surjective

include R in
theorem card_eq (ξ : l ⟶ B) : D.card ξ = C.card (ξ ≫ g) :=
  Fintype.card_congr (R.pointIso ξ).toEquiv

theorem enum_eq (ξ : l ⟶ B) (i : Fin (D.card ξ)) :
    C.enum (ξ ≫ g) (Fin.cast (R.card_eq ξ) i) = R.toPoint (D.enum ξ i) := by
  have h : (Fin.castOrderIso (R.card_eq ξ)).trans (C.enum (ξ ≫ g)) =
      (D.enum ξ).trans (R.pointIso ξ) := Subsingleton.elim _ _
  exact congrArg (fun e => e i) h

theorem enum_symm_eq (ξ : l ⟶ B) (x : D.Point ξ) :
    (((C.enum (ξ ≫ g)).symm (R.toPoint x)) : ℕ) = ((D.enum ξ).symm x : ℕ) := by
  have h := R.enum_eq ξ ((D.enum ξ).symm x)
  rw [OrderIso.apply_symm_apply] at h
  rw [← h, OrderIso.symm_apply_apply]
  rfl

include R in
theorem lineObj_eq (ξ : l ⟶ B) : D.lineObj ξ = C.lineObj (ξ ≫ g) := by
  rw [lineObj, lineObj, R.card_eq]

include R in
theorem linePos_eq {ξ' : l' ⟶ B} {ξ : l ⟶ B} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') (j : ℕ) :
    D.linePos f hf j =
      C.linePos f (show f ≫ ξ ≫ g = ξ' ≫ g by rw [← Category.assoc, hf]) j := by
  unfold linePos
  by_cases h : 1 ≤ j ∧ j ≤ D.card ξ'
  · have h' : 1 ≤ j ∧ j ≤ C.card (ξ' ≫ g) := by rw [← R.card_eq]; exact h
    rw [dif_pos h, dif_pos h', ← R.enum_symm_eq]
    refine congrArg (fun z : C.Point (ξ ≫ g) => ((C.enum (ξ ≫ g)).symm z : ℕ) + 1) ?_
    rw [show (⟨j - 1, by omega⟩ : Fin (C.card (ξ' ≫ g))) =
      Fin.cast (R.card_eq ξ') ⟨j - 1, by omega⟩ from rfl, R.enum_eq]
    rfl
  · have h' : ¬(1 ≤ j ∧ j ≤ C.card (ξ' ≫ g)) := by rw [← R.card_eq]; exact h
    rw [dif_neg h, dif_neg h', R.card_eq]

include R in
theorem lineMap_eq {ξ' : l' ⟶ B} {ξ : l ⟶ B} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') :
    D.lineMap f hf = eqToHom (R.lineObj_eq ξ') ≫
      C.lineMap f (show f ≫ ξ ≫ g = ξ' ≫ g by rw [← Category.assoc, hf]) ≫
        eqToHom (R.lineObj_eq ξ).symm := by
  have key : ∀ {X X' : SimplexCategory} (h : X = X') (i : Fin (X.len + 1)),
      ((eqToHom h).toOrderHom i : ℕ) = i := by
    rintro X _ rfl i
    rfl
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))
  show D.linePos f hf j = ((eqToHom (R.lineObj_eq ξ).symm).toOrderHom
    ((C.lineMap f _).toOrderHom ((eqToHom (R.lineObj_eq ξ')).toOrderHom j)) : ℕ)
  rw [key, lineMap_apply, key]
  exact R.linePos_eq f hf j

include R in
theorem afterValue_eq (ξ : l ⟶ B) (j : ℕ) (c : Fin q.card) :
    D.afterValue ξ j c = (φ.toFun c).bind fun c' =>
      (C.afterValue (ξ ≫ g) j c').bind fun d => (ψ.toFun d.1).map fun e => (e, d.2) := by
  unfold afterValue
  by_cases h : 1 ≤ j ∧ j ≤ D.card ξ
  · have h' : 1 ≤ j ∧ j ≤ C.card (ξ ≫ g) := by rw [← R.card_eq]; exact h
    simp only [dif_pos h, dif_pos h']
    rw [show (⟨j - 1, by omega⟩ : Fin (C.card (ξ ≫ g))) =
      Fin.cast (R.card_eq ξ) ⟨j - 1, by omega⟩ from rfl, R.enum_eq]
    simp only [toPoint]
    rw [R.up_eq, R.tag_eq]
    have key : ∀ (o : Option (Fin l.len)) (oc : Option (Fin p.card))
        (u : Fin p.card → Option (Fin p'.card)),
        (o.bind fun i => (oc.bind fun c' => (u c').bind ψ.toFun).map fun d => (d, i)) =
          oc.bind fun c' => (o.bind fun i => (u c').map fun d => (d, i)).bind
            fun d => (ψ.toFun d.1).map fun e => (e, d.2) := by
      intro o oc u
      rcases o with _ | i <;> rcases oc with _ | c'
      · rfl
      · rfl
      · rfl
      · simp only [Option.bind_some]
        cases u c' <;> rfl
    exact key _ _ _
  · have h' : ¬(1 ≤ j ∧ j ≤ C.card (ξ ≫ g)) := by rw [← R.card_eq]; exact h
    simp only [dif_neg h, dif_neg h', Option.bind_none]
    cases φ.toFun c <;> rfl

end Restricts

/-- The curve with every tag pushed along `ψ`. -/
def push (C : Curve p p' A) (ψ : p' ⟶ p'') : Curve p p'' A where
  length := C.length
  visit t := ⟨(C.visit t).vertex, (C.visit t).up, (C.visit t).tag ≫ ψ⟩

/-- Pushing the tags is a restriction along the identity. -/
def Restricts.ofPush (C : Curve p p' A) (ψ : p' ⟶ p'') :
    Restricts (C.push ψ) C (𝟙 A) (𝟙 p) ψ where
  under := id
  vertex_eq _ := rfl
  up_eq _ := rfl
  tag_eq _ := (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, h.symm⟩

theorem IsValid.push {C : Curve p p' A} (h : C.IsValid) (ψ : p' ⟶ p'') : (C.push ψ).IsValid where
  start := h.start
  step s t e := (h.step s t e).imp (fun ⟨h₁, h₂⟩ => ⟨h₁, congrArg (· ≫ ψ) h₂⟩) id

end Canon.Planar.Curve
