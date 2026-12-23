/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.WeightsClose
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SweepStrands
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.Weighting

/-!
# The weights of the binding through the closed row

With one slot chosen on each component the weights of the binding are the squares of the weights
of the sheets on the corners, on the first and last gap and on the halves of the slits at the
chosen slots.  In the order of the sweep these close to the weights of the pipes at those slots and
of the lines at the ends.

## Main definitions

* `FieldTheoryResults.Orbifold.rowChoice`: the edges of the row at the chosen slots.

## Main results

* `FieldTheoryResults.Orbifold.rowLines_sweepMap`: weights of the row in the order of the sweep.
* `FieldTheoryResults.Orbifold.bindingWeight_rowClose`: the weights of the binding closed.
-/

open Function CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand Index number rowTable rowClockwise)
open DefectTQFT.BookPage (pictureStrands)
open DefectTQFT.BookPicture (signedIso mapList_layerMap)
open TangleB.RibbonCat (signedObj)
open ReshetikhinTuraev (Component)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Rows with the same endomorphisms** factor by factor have one endomorphism. -/
theorem mapList_congr {L L' : Type*} (o : L → C) (o' : L' → C) (φ : ∀ x, o x ⟶ o x)
    (φ' : ∀ x, o' x ⟶ o' x) : ∀ {l : List L} {l' : List L'},
    l.map (fun x => (⟨o x, φ x⟩ : Σ A : C, A ⟶ A)) = l'.map (fun x => ⟨o' x, φ' x⟩) →
    ∀ e : listObj o l = listObj o' l',
      mapList o φ l ≫ eqToHom e = eqToHom e ≫ mapList o' φ' l'
  | [], [], _, e => (Category.comp_id _).trans (Category.id_comp _).symm
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: l', h, e => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    have hl : listObj o l = listObj o' l' :=
      listObj_eq_of_map_eq (by simpa [comp_def] using congrArg (List.map Sigma.fst) h₂)
    have ih := mapList_congr o o' φ φ' h₂ hl
    obtain ⟨h₀, h₀'⟩ := Sigma.mk.inj h₁
    have gen : ∀ {A B R R' : C} {f : A ⟶ A} {g : B ⟶ B} {F : R ⟶ R} {G : R' ⟶ R'} (a : A = B)
        (r : R = R'), f ≍ g → F ≫ eqToHom r = eqToHom r ≫ G → ∀ e : A ⊗ R = B ⊗ R',
        (f ⊗ₘ F) ≫ eqToHom e = eqToHom e ≫ (g ⊗ₘ G) := by
      intro A B R R' f g F G a r hf hF e
      subst a r
      simp_all
    exact gen h₀ hl h₀' ih e

/-- An endomorphism of one more factor in front. -/
theorem tensor_eqToHom {A R R' : C} {f : A ⟶ A} {F : R ⟶ R} {G : R' ⟶ R'} (r : R = R')
    (hF : F ≫ eqToHom r = eqToHom r ≫ G) (e : A ⊗ R = A ⊗ R') :
    (f ⊗ₘ F) ≫ eqToHom e = eqToHom e ≫ (f ⊗ₘ G) := by
  subst r
  simp_all

variable [RightRigidCategory C]

/-- The endomorphism at a strand of a row at rest. -/
def pageEnd {n : ℕ} {X : C} (g : Fin (4 * (n + 1)) → (X ⟶ X)) (sl : Fin n → C) :
    ∀ x : PageStrand n,
      labelLetter (pageFactor X sl) x ⟶ labelLetter (pageFactor X sl) x
  | .inl x => signedEnd (g x) (!(rowTable n x).2)
  | .inr _ => 𝟙 _

variable [BraidedCategory C]

/-- **Weights of the row in the order of the sweep.** -/
theorem rowLines_sweepMap {n : ℕ} {X : C} (g : Fin (4 * (n + 1)) → (X ⟶ X)) (sl : Fin n → C)
    (e : listObj (labelLetter (pageFactor X sl)) (sweepStrands n) =
      listObj sweepObj (sweepWord X sl)) :
    rowLines g sl ≫ sweepMap X sl = sweepMap X sl ≫ eqToHom e.symm ≫
      mapList (labelLetter (pageFactor X sl)) (pageEnd g sl) (sweepStrands n) ≫ eqToHom e := by
  have hp : (rowWord X sl).map signedObj =
      (pictureStrands n).map (labelLetter (pageFactor X sl)) := by
    rw [rowWord, List.map_map]
    rfl
  rw [sweepMap_eq X sl layerPath_sweepStrands hp]
  let L := (pictureStrands n).map (pageDecor g sl)
  have hline : ∀ W : List (Decor C), ∀ eW, lineMap W ≫ eqToHom eW =
      eqToHom eW ≫ mapList (fun d : Decor C => signedObj d.1) (fun d => d.2) W := by
    intro W
    induction W with
    | nil => intro eW; exact (Category.comp_id _).trans (Category.id_comp _).symm
    | cons d W ih =>
      exact fun eW => tensor_eqToHom (f := d.2) (F := lineMap W)
        (G := mapList (fun d : Decor C => signedObj d.1) (fun d => d.2) W)
        (listObj_map signedObj Sigma.fst W).symm (ih _) eW
  have hsame : L.map (fun d : Decor C => (⟨signedObj d.1, d.2⟩ : Σ A : C, A ⟶ A)) =
      (pictureStrands n).map fun x => ⟨labelLetter (pageFactor X sl) x, pageEnd g sl x⟩ := by
    simp only [L, List.map_map]
    exact List.map_congr_left fun x _ => by rcases x with x | i <;> rfl
  have h₁ := hline L (listObj_map signedObj Sigma.fst L).symm
  have h₂ := mapList_congr _ _ _ _ hsame
    (listObj_eq_of_map_eq (by simpa [comp_def] using congrArg (List.map Sigma.fst) hsame))
  have front : rowLines g sl ≫ (signedIso (labelLetter (pageFactor X sl)) hp).hom =
      (signedIso (labelLetter (pageFactor X sl)) hp).hom ≫
        mapList (labelLetter (pageFactor X sl)) (pageEnd g sl) (pictureStrands n) := by
    have gen : ∀ {U A A' B : C} {f : A ⟶ A} {f' : A' ⟶ A'} {h : B ⟶ B} (p : U = A) (q : A = A')
        (r : A' = B) (s : U = B), f ≫ eqToHom q = eqToHom q ≫ f' →
        f' ≫ eqToHom r = eqToHom r ≫ h →
        (eqToHom p ≫ f ≫ eqToHom p.symm) ≫ eqToHom s = eqToHom s ≫ h := by
      intro U A A' B f f' h p q r s hf hh
      subst p q r
      simp_all
    exact gen (congrArg (listObj signedObj) (rowWord_eq_decor g sl)) _ _
      (listObj_eq_of_map_eq hp) h₁ h₂
  rw [reassoc_of% front, reassoc_of% mapList_layerMap (pageEnd g sl) layerPath_sweepStrands]
  simp

end Rows

section Choice

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

variable (w) in
/-- **The edges of the row at the chosen slots** of the components. -/
def rowChoice (s : Component w → Fin n) :
    Fin 6 ⊕ (Component w × Bool) → Fin 6 ⊕ (Fin n × Bool) :=
  Sum.map id (Prod.map s id)

/-- They lie in their classes. -/
theorem boundClass_rowChoice {s : Component w → Fin n} (hs : ∀ c, Component.mk w (s c) = c)
    (z : Fin 6 ⊕ (Component w × Bool)) : boundClass w (rowChoice w s z) = z := by
  rcases z with j | ⟨c, b⟩
  · rfl
  · simp [rowChoice, boundClass, hs]

/-- **The exponents on the binding** at each triangle. -/
theorem bindingExponent_number {s : Component w → Fin n} (hs : ∀ c, Component.mk w (s c) = c) :
    (∀ k : Fin n, bindingExponent w (rowChoice w s) (number n (.inl (k, true))) =
        Pi.single 2 (if s (Component.mk w k) = k then 2 else 0)) ∧
      (∀ k : Fin n, bindingExponent w (rowChoice w s) (number n (.inl (k, false))) =
        Pi.single 1 (if s (Component.mk w k) = k then 2 else 0)) ∧
      (∀ g : Fin (n + 1), bindingExponent w (rowChoice w s) (number n (.inr (.inl (g, true)))) =
        Pi.single 1 (if g = 0 then 2 else 0)) ∧
      (∀ g : Fin (n + 1), bindingExponent w (rowChoice w s) (number n (.inr (.inl (g, false)))) =
        Pi.single 2 (if g = Fin.last n then 2 else 0)) ∧
      ∀ b : Bool, bindingExponent w (rowChoice w s) (number n (.inr (.inr b))) = ![0, 2, 2] := by
  classical
  have key : ∀ (x : Index n) (a : Fin 3), bindingExponent w (rowChoice w s) (number n x) a =
      (∑ j : Fin 6, if (boundEdge n (.inl j)).1 = x ∧
        legCorner (boundEdge n (.inl j)).2 = a then 2 else 0) +
      ∑ y : Component w × Bool, if (.inl (s y.1, y.2) : Index n) = x ∧
        legCorner (bif y.2 then 2 else 0) = a then 2 else 0 := fun x a => by
    simp only [bindingExponent, Fintype.sum_sum_type, (number n).injective.eq_iff]
    rfl
  have hsum : ∀ (k : Fin n) (b : Bool) (a : Fin 3),
      (∑ y : Component w × Bool, if (.inl (s y.1, y.2) : Index n) = .inl (k, b) ∧
        legCorner (bif y.2 then 2 else 0) = a then 2 else 0) =
      if s (Component.mk w k) = k ∧ legCorner (bif b then 2 else 0) = a then 2 else 0 := by
    intro k b a
    rw [Finset.sum_eq_single (Component.mk w k, b)]
    · simp
    · rintro ⟨c, b'⟩ - hne
      refine if_neg fun h => hne ?_
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      simp [hs]
    · simp
  refine ⟨fun k => ?_, fun k => ?_, fun g => ?_, fun g => ?_, fun b => ?_⟩
  all_goals
    funext a
    rw [key]
  · rw [hsum]
    fin_cases a <;> simp [boundEdge, Fin.sum_univ_six, legCorner, Pi.single]
  · rw [hsum]
    fin_cases a <;> simp [boundEdge, Fin.sum_univ_six, legCorner, Pi.single]
  · fin_cases a <;> simp [boundEdge, Fin.sum_univ_six, legCorner, Pi.single, eq_comm]
  · fin_cases a <;> simp [boundEdge, Fin.sum_univ_six, legCorner, Pi.single, eq_comm]
  · cases b <;> fin_cases a <;> simp [boundEdge, Fin.sum_univ_six, legCorner]

end Choice

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The line weights of the binding. -/
theorem lineWeight_values (m : Fin 2) (c : Prop) [Decidable c] :
    lineWeight D (Pi.single m.succ (if c then 2 else 0)) =
        (if c then D.weightAt m else 𝟙 D.T : D.T ⟶ D.T) ∧
      lineWeight D ![0, 2, 2] = (cornerWeights D : D.T ⟶ D.T) := by
  constructor
  · rw [lineWeight_single]
    split_ifs
    · fin_cases m <;>
        simp [regionWeight, pow_two, CategoryTheory.End.mul_def, weightAt_eq_sheetWeight, End.of]
    · exact pow_zero _
  · simp [lineWeight, regionWeight, pow_two, CategoryTheory.End.mul_def, weightAt_eq_sheetWeight,
      cornerWeights, End.of]

/-- The endomorphisms after the first gap, with their objects. -/
def tailEnds : ∀ {n : ℕ} (_sl : Fin n → C) (_b : Fin n → Bool), List (Σ A : C, A ⟶ A)
  | 0, _, _ => [⟨D.T, cornerWeights D⟩]
  | n + 1, sl, b =>
    [⟨D.T, bif b 0 then D.weightAt 1 else 𝟙 _⟩, ⟨(sl 0)ᘁ, 𝟙 _⟩,
        ⟨(D.Tᘁ : C), bif b 0 then (D.weightAt 0)ᘁ else 𝟙 _⟩] ++
      [⟨D.T, endLine D n⟩, ⟨(D.Tᘁ : C), 𝟙 _⟩] ++ tailEnds (fun s => sl s.succ) fun s => b s.succ

/-- Their side by side product is the weights after the first gap. -/
theorem tailEnds_lines : ∀ {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool),
    ∃ e : listObj Sigma.fst (tailEnds D sl b) = listObj sweepObj (gapsTail D.T sl),
      mapList Sigma.fst (fun d => d.2) (tailEnds D sl b) ≫ eqToHom e =
        eqToHom e ≫ tailLines D sl b
  | 0, _, _ => ⟨rfl, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | n + 1, sl, b => by
    obtain ⟨e, he⟩ := tailEnds_lines (fun s => sl s.succ) fun s => b s.succ
    refine ⟨congrArg (fun R => D.T ⊗ (((sl 0)ᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))) e,
      ?_⟩
    refine tensor_eqToHom
      (congrArg (fun R => ((sl 0)ᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R)))) e) ?_ _
    refine tensor_eqToHom (congrArg (fun R => (D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))) e) ?_ _
    refine tensor_eqToHom (congrArg (fun R => D.T ⊗ ((D.Tᘁ : C) ⊗ R)) e) ?_ _
    exact tensor_eqToHom (congrArg (fun R => (D.Tᘁ : C) ⊗ R) e) (tensor_eqToHom e he _) _

/-- Their list, slot by slot. -/
theorem tailEnds_eq : ∀ {n : ℕ} (sl : Fin n → C) (b : Fin n → Bool), tailEnds D sl b =
    (List.finRange n).flatMap (fun s : Fin n =>
      [⟨D.T, bif b s then D.weightAt 1 else 𝟙 _⟩, ⟨(sl s)ᘁ, 𝟙 _⟩,
          ⟨(D.Tᘁ : C), bif b s then (D.weightAt 0)ᘁ else 𝟙 _⟩,
          ⟨D.T, endLine D (n - (s + 1))⟩, ⟨(D.Tᘁ : C), 𝟙 _⟩]) ++ [⟨D.T, cornerWeights D⟩]
  | 0, _, _ => rfl
  | n + 1, sl, b => by
    simp [tailEnds, tailEnds_eq (fun s => sl s.succ), List.finRange_succ, List.flatMap_map]

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **The weights of the binding in the order of the sweep.** -/
theorem bindingWeight_sweepStrands {s : Component w → Fin n}
    (hs : ∀ c, Component.mk w (s c) = c) (sl : Fin n → C) :
    (sweepStrands n).map (fun x => (⟨labelLetter (pageFactor D.T sl) x,
      pageEnd (bindingWeight w D (rowChoice w s)) sl x⟩ : Σ A : C, A ⟶ A)) =
    ⟨(D.Tᘁ : C), (cornerWeights D)ᘁ⟩ :: ⟨D.T, endLine D n⟩ :: ⟨(D.Tᘁ : C), (D.weightAt 0)ᘁ⟩ ::
      tailEnds D sl fun j => decide (s (Component.mk w j) = j) := by
  let g := bindingWeight w D (rowChoice w s)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := bindingExponent_number hs
  let G : PageStrand n → Σ A : C, A ⟶ A := fun x =>
    ⟨labelLetter (pageFactor D.T sl) x, pageEnd g sl x⟩
  let b : Fin n → Bool := fun j => decide (s (Component.mk w j) = j)
  have at' : ∀ (x : Index n) (c : Bool) (f : D.T ⟶ D.T), rowClockwise x = !c →
      lineWeight D (bindingExponent w (rowChoice w s) (number n x)) = f →
      G (.inl (number n x)) = ⟨signedObj (D.T, c), signedEnd f c⟩ := by
    intro x c f hc hf
    have h : (!(rowTable n (number n x)).2) = c := by simp [rowTable, hc]
    subst h
    exact congrArg (fun t : D.T ⟶ D.T => Sigma.mk (β := fun A : C => A ⟶ A) _ (signedEnd t _)) hf
  have slot : ∀ j : Fin n, [G (.inl (number n (.inl (j, true)))), G (.inr j),
      G (.inl (number n (.inl (j, false))))] =
      [⟨D.T, bif b j then D.weightAt 1 else 𝟙 _⟩, ⟨(sl j)ᘁ, 𝟙 _⟩,
        ⟨(D.Tᘁ : C), bif b j then (D.weightAt 0)ᘁ else 𝟙 _⟩] := fun j => by
    rw [at' _ true _ rfl ((congrArg (lineWeight D) (h₁ j)).trans (lineWeight_values D 1 _).1),
      at' _ false _ rfl ((congrArg (lineWeight D) (h₂ j)).trans (lineWeight_values D 0 _).1)]
    by_cases hj : s (Component.mk w j) = j <;>
      simp [b, hj, signedEnd] <;> exact ⟨rfl, rfl, rfl⟩
  have gap : ∀ j : Fin (n + 1), [G (.inl (number n (.inr (.inl (j, false))))),
      G (.inl (number n (.inr (.inl (j, true)))))] =
      [⟨D.T, endLine D (n - j)⟩,
        ⟨(D.Tᘁ : C), if j = 0 then (D.weightAt 0)ᘁ else 𝟙 _⟩] := fun j => by
    rw [at' _ true _ rfl ((congrArg (lineWeight D) (h₄ j)).trans (lineWeight_values D 1 _).1),
      at' _ false _ rfl ((congrArg (lineWeight D) (h₃ j)).trans (lineWeight_values D 0 _).1)]
    have hend : (if j = Fin.last n then D.weightAt 1 else 𝟙 D.T) = endLine D (n - j) := by
      split_ifs with h
      · simp [h, endLine]
      · obtain ⟨m, hm⟩ : ∃ m, n - (j : ℕ) = m + 1 :=
          ⟨n - j - 1, by have := Fin.val_lt_last h; omega⟩
        rw [hm]; rfl
    rw [← hend]
    by_cases hj : j = 0 <;> simp [hj, signedEnd] <;> exact ⟨rfl, rfl⟩
  have hb : ∀ c : Bool, G (.inl (number n (.inr (.inr c)))) =
      ⟨signedObj (D.T, c), signedEnd (cornerWeights D) c⟩ := fun c =>
    at' _ c _ rfl ((congrArg (lineWeight D) (h₅ c)).trans (lineWeight_values D 0 True).2)
  change (sweepStrands n).map G = _
  rw [tailEnds_eq]
  simp only [sweepStrands, regionOrder, regionGap, regionSlot, List.map_cons, List.map_append,
    List.map_flatMap, List.map_nil]
  have e₀ := gap 0
  simp only [List.cons.injEq, and_true] at e₀
  simp only [regionEmb, regionTri, Sum.map_inl, Sum.map_inr, zero_add, Fin.eta, hb,
    e₀.1, e₀.2]
  refine congrArg (List.cons _ ∘ List.cons _ ∘ List.cons _) ?_
  refine congrArg (fun l : List (Σ A : C, A ⟶ A) => l ++ [⟨D.T, cornerWeights D⟩]) ?_
  refine List.flatMap_congr fun j _ => ?_
  refine (congrArg₂ (fun x y : List (Σ A : C, A ⟶ A) => x ++ y) (slot j) (gap j.succ)).trans ?_
  simp [Fin.succ_ne_zero]
  exact ⟨rfl, rfl⟩

/-- **The weights of the binding in the order of the sweep.** -/
theorem bindingWeight_sweepMap {s : Component w → Fin n} (hs : ∀ c, Component.mk w (s c) = c)
    (sl : Fin n → C) :
    rowLines (bindingWeight w D (rowChoice w s)) sl ≫ sweepMap D.T sl = sweepMap D.T sl ≫
      sweepLines D sl fun j => decide (s (Component.mk w j) = j) := by
  let b : Fin n → Bool := fun j => decide (s (Component.mk w j) = j)
  have he : listObj (labelLetter (pageFactor D.T sl)) (sweepStrands n) =
      listObj sweepObj (sweepWord D.T sl) := listObj_eq_of_map_eq (by
    rw [← map_sweepStrands, List.map_map]
    rfl)
  have h := bindingWeight_sweepStrands D hs sl
  obtain ⟨e, ht⟩ := tailEnds_lines D sl b
  let T₀ : List (Σ A : C, A ⟶ A) := ⟨(D.Tᘁ : C), (cornerWeights D)ᘁ⟩ :: ⟨D.T, endLine D n⟩ ::
    ⟨(D.Tᘁ : C), (D.weightAt 0)ᘁ⟩ :: tailEnds D sl b
  have e' : listObj Sigma.fst T₀ = listObj sweepObj (sweepWord D.T sl) :=
    congrArg (fun R => (D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))) e
  have h₁ : mapList Sigma.fst (fun d => d.2) T₀ ≫ eqToHom e' = eqToHom e' ≫ sweepLines D sl b :=
    tensor_eqToHom (congrArg (fun R => D.T ⊗ ((D.Tᘁ : C) ⊗ R)) e)
      (tensor_eqToHom (congrArg (fun R => (D.Tᘁ : C) ⊗ R) e) (tensor_eqToHom e ht _) _) _
  have h₂ := mapList_congr _ _ _ _ (h.trans (List.map_id' T₀).symm) (he.trans e'.symm)
  have gen : ∀ {U A A' B : C} {f : A ⟶ A} {f' : A' ⟶ A'} {g : B ⟶ B} (q : A = B) (p : A' = B)
      (r : A = A'), f ≫ eqToHom r = eqToHom r ≫ f' → f' ≫ eqToHom p = eqToHom p ≫ g →
      ∀ m : U ⟶ B, m ≫ eqToHom q.symm ≫ f ≫ eqToHom q = m ≫ g := by
    intro U A A' B f f' g q p r hf hg m
    subst r p
    simp_all
  exact (rowLines_sweepMap (bindingWeight w D (rowChoice w s)) sl he).trans
    (gen he e' (he.trans e'.symm) h₂ h₁ _)

variable [IsIdempotentComplete C]

/-- **The weights of the binding closed**: those of the pipes at the chosen slots and of the lines
at the ends. -/
theorem bindingWeight_rowClose {s : Component w → Fin n} (hs : ∀ c, Component.mk w (s c) = c)
    (sl : Fin n → C) :
    rowLines (bindingWeight w D (rowChoice w s)) sl ≫ rowClose D sl = rowClose D sl ≫
      endsWeight D (slotsMap (pipeBead D sl fun j => decide (s (Component.mk w j) = j))).1 :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (bindingWeight_sweepMap D hs sl)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sweepLines_close D sl _)).trans
      (Category.assoc _ _ _).symm)))

end FieldTheoryResults.Orbifold

end
