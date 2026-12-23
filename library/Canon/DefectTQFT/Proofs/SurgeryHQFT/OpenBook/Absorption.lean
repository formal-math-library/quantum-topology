/-
The Kirby colours of the neutral component absorbed by the colours of a labelled closed braid.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.DefectTQFT.GModular.KirbyColour

/-!
# Absorption on a labelled closed braid

The coloured trace of a closed braid is natural in the colours, also slot by slot, so it adds up
over the summands of the colour of one component.  Hence Kirby colours of the neutral component
next to fixed objects of the degrees of the components give the dimensions of these objects times
the sum over the simple objects of those degrees.

## Main definitions

* `DefectTQFT.SurgeryHQFT.rowMap`: morphisms of the colours along a row, slot by slot.

## Main results

* `DefectTQFT.SurgeryHQFT.wordHom_rowMap`: naturality, the slots permuted by the strands.
* `DefectTQFT.SurgeryHQFT.colouredBraidTrace_eq_sum`: additivity in the colour of a component.
* `DefectTQFT.SurgeryHQFT.sum_colouredBraidTrace_tensor`: absorption.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Rows

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  {d : ι → G} {V V' V'' : ι → C}

/-- The morphism of a row given by morphisms of the colours at its slots. -/
def rowMap : ∀ (r : List (G × ι)), (ℕ → ∀ c, V c ⟶ V' c) → (rowObj S V r ⟶ rowObj S V' r)
  | [], _ => 𝟙 _
  | a :: r, φ => (S.action.F a.1).map (φ 0 a.2) ⊗ₘ rowMap r fun p => φ (p + 1)

theorem rowMap_comp : ∀ (r : List (G × ι)) (φ : ℕ → ∀ c, V c ⟶ V' c) (ψ : ℕ → ∀ c, V' c ⟶ V'' c),
    rowMap S r φ ≫ rowMap S r ψ = rowMap S r fun p c => φ p c ≫ ψ p c
  | [], _, _ => Category.id_comp _
  | a :: r, φ, ψ => by
    simp only [rowMap, rowObj, ← rowMap_comp r, Functor.map_comp]
    exact tensorHom_comp_tensorHom _ _ _ _

theorem rowMap_id : ∀ r : List (G × ι), rowMap S r (fun _ c => 𝟙 (V c)) = 𝟙 _
  | [] => rfl
  | a :: r => by simp [rowMap, rowObj, rowMap_id r]

theorem rowMap_congr : ∀ (r : List (G × ι)) {φ ψ : ℕ → ∀ c, V c ⟶ V' c},
    (∀ (p : ℕ) (hp : p < r.length), φ p (r[p]).2 = ψ p (r[p]).2) → rowMap S r φ = rowMap S r ψ
  | [], _, _, _ => rfl
  | a :: r, φ, ψ, h => by
    have h0 : φ 0 a.2 = ψ 0 a.2 := h 0 (by simp)
    simp only [rowMap, h0]
    rw [rowMap_congr r fun p hp => h (p + 1) (by simpa using hp)]

theorem eqToHom_rowMap {r r' : List (G × ι)} (h : r = r') (φ : ℕ → ∀ c, V c ⟶ V' c) :
    eqToHom (congrArg (rowObj S V) h) ≫ rowMap S r' φ =
      rowMap S r φ ≫ eqToHom (congrArg (rowObj S V') h) := by
  subst h
  simp

theorem rowMap_update_sum [MonoidalPreadditive C] {σ : Type*} (s : Finset σ) (f : σ → ∀ c, V c ⟶ V' c) :
    ∀ (r : List (G × ι)) (φ : ℕ → ∀ c, V c ⟶ V' c) (p : ℕ), p < r.length →
      rowMap S r (Function.update φ p fun c => ∑ a ∈ s, f a c) =
        ∑ a ∈ s, rowMap S r (Function.update φ p (f a))
  | a :: r, φ, 0, _ => by
    have hmap : ∀ g : σ → (V a.2 ⟶ V' a.2),
        (S.action.F a.1).map (∑ j ∈ s, g j) = ∑ j ∈ s, (S.action.F a.1).map (g j) := fun g =>
      map_sum (AddMonoidHom.mk' (fun x : V a.2 ⟶ V' a.2 => (S.action.F a.1).map x)
        fun x y => S.map_add a.1 x y) g s
    simp only [rowMap, Function.update_self]
    rw [hmap, sum_tensor]
    simp only [Function.update_of_ne (Nat.succ_ne_zero _)]
    rfl
  | a :: r, φ, p + 1, hp => by
    have hshift : ∀ g : ∀ c, V c ⟶ V' c, (fun q => Function.update φ (p + 1) g (q + 1)) =
        Function.update (fun q => φ (q + 1)) p g := fun g => funext fun q => by
      rcases eq_or_ne q p with rfl | hq
      · simp
      · simp [hq]
    simp only [rowMap, hshift, Function.update_of_ne (Nat.succ_ne_zero p).symm]
    rw [rowMap_update_sum s f r _ p (by simpa using hp), tensor_sum]
    rfl

omit [Preadditive C] [Linear k C] in
/-- A square of pairs next to a third factor. -/
theorem pair_square {A B A' B' P Q P' Q' R R' : C} {M : A ⊗ B ⟶ P ⊗ Q} {M' : A' ⊗ B' ⟶ P' ⊗ Q'}
    {u : P ⟶ P'} {v : Q ⟶ Q'} {x : A ⟶ A'} {y : B ⟶ B'} (z : R ⟶ R')
    (h : M ≫ (u ⊗ₘ v) = (x ⊗ₘ y) ≫ M') :
    ((α_ A B R).inv ≫ M ▷ R ≫ (α_ P Q R).hom) ≫ (u ⊗ₘ v ⊗ₘ z) =
      (x ⊗ₘ y ⊗ₘ z) ≫ (α_ A' B' R').inv ≫ M' ▷ R' ≫ (α_ P' Q' R').hom := by
  simp only [Category.assoc, ← associator_naturality, associator_inv_naturality_assoc]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h, Category.id_comp,
    Category.comp_id]

variable (hV : ∀ c, S.grading.component (d c) (V c)) (hV' : ∀ c, S.grading.component (d c) (V' c))

omit [Preadditive C] [Linear k C] in
/-- A square of braidings followed by squares at the moved factor. -/
theorem braid_square {X X' Y Y' Z Z' U U' : C} {c : X ⊗ Y ⟶ Z ⊗ X} {c' : X' ⊗ Y' ⟶ Z' ⊗ X'}
    {γ : Z ⟶ U} {γ' : Z' ⟶ U'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'} {u : U ⟶ U'}
    (h₁ : (x ⊗ₘ y) ≫ c' = c ≫ (z ⊗ₘ x)) (h₂ : z ≫ γ' = γ ≫ u) :
    (c ≫ γ ▷ X) ≫ (u ⊗ₘ x) = (x ⊗ₘ y) ≫ c' ≫ γ' ▷ X' := by
  rw [reassoc_of% h₁]
  simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, h₂, Category.id_comp,
    Category.comp_id]

omit [Preadditive C] [Linear k C] in
/-- A square of inverse braidings preceded by squares at the moved factor. -/
theorem braid_square_inv {X X' Y Y' Z Z' A A' : C} {c : X ⊗ Y ≅ Z ⊗ X} {c' : X' ⊗ Y' ≅ Z' ⊗ X'}
    {q : A ⟶ Z} {q' : A' ⟶ Z'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'} {u : A ⟶ A'}
    (h₁ : (x ⊗ₘ y) ≫ c'.hom = c.hom ≫ (z ⊗ₘ x)) (h₂ : q ≫ z = u ≫ q') :
    (q ▷ X ≫ c.inv) ≫ (x ⊗ₘ y) = (u ⊗ₘ x) ≫ q' ▷ X' ≫ c'.inv := by
  have h : c.inv ≫ (x ⊗ₘ y) = (z ⊗ₘ x) ≫ c'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₁]
    simp
  rw [Category.assoc, h]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h₂, Category.id_comp, Category.comp_id]

/-- The crossed braiding is natural in both arguments at once. -/
theorem braiding_tensorHom (g : G) {X X' Y Y' : C} (hX : S.grading.component g X)
    (hX' : S.grading.component g X') (x : X ⟶ X') (y : Y ⟶ Y') :
    (x ⊗ₘ y) ≫ (S.braiding g X' hX' Y').hom =
      (S.braiding g X hX Y).hom ≫ ((S.action.F g).map y ⊗ₘ x) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc,
    S.braiding_naturality_left g hX hX' x Y', ← Category.assoc, S.braiding_naturality_right,
    Category.assoc, ← MonoidalCategory.tensorHom_def]

/-- A crossing moves morphisms of the colours with their strands. -/
theorem crossHom_rowMap : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)), i + 1 < r.length →
    ∀ φ : ℕ → ∀ c, V c ⟶ V' c,
      crossHom S d V hV i e r ≫ rowMap S (crossRow d i e r) φ =
        rowMap S r (fun p => φ (Equiv.swap i (i + 1) p)) ≫ crossHom S d V' hV' i e r
  | 0, true, a :: b :: r, _, φ => by
    have h0 : (fun p => φ (Equiv.swap 0 1 (p + 1 + 1))) = fun p => φ (p + 1 + 1) :=
      funext fun p => by rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp only [rowMap, crossRow, crossHom, rowObj, zero_add, h0, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    refine pair_square (C := C) _ (braid_square (C := C) (braiding_tensorHom S _ _ _ _ _) ?_)
    exact (S.action.γ (strandDegree d a) b.1).hom.naturality (φ 0 b.2)
  | 0, false, a :: b :: r, _, φ => by
    have h0 : (fun p => φ (Equiv.swap 0 1 (p + 1 + 1))) = fun p => φ (p + 1 + 1) :=
      funext fun p => by rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp only [rowMap, crossRow, crossHom, rowObj, zero_add, h0, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    refine pair_square (C := C) _ (braid_square_inv (C := C) (braiding_tensorHom S _ _ _ _ _) ?_)
    have he : ∀ {m m' : G} (e : m = m') {X Y : C} (f : X ⟶ Y),
        eqToHom (congrArg (fun m => (S.action.F m).obj X) e) ≫ (S.action.F m').map f =
          (S.action.F m).map f ≫ eqToHom (congrArg (fun m => (S.action.F m).obj Y) e) := by
      rintro m m' rfl X Y f
      simp
    have hγ : (S.action.F (strandDegree d b * ((strandDegree d b)⁻¹ * a.1))).map (φ 1 a.2) ≫
        (S.action.γ (strandDegree d b) ((strandDegree d b)⁻¹ * a.1)).inv.app (V' a.2) =
      (S.action.γ (strandDegree d b) ((strandDegree d b)⁻¹ * a.1)).inv.app (V a.2) ≫
        (S.action.F (strandDegree d b)).map ((S.action.F ((strandDegree d b)⁻¹ * a.1)).map
          (φ 1 a.2)) :=
      (S.action.γ (strandDegree d b) ((strandDegree d b)⁻¹ * a.1)).inv.naturality (φ 1 a.2)
    exact (Category.assoc _ _ _).trans ((congrArg (eqToHom _ ≫ ·) hγ.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (he (mul_inv_cancel_left (strandDegree d b) a.1).symm (φ 1 a.2))).trans
          (Category.assoc _ _ _))))
  | i + 1, e, a :: r, hr, φ => by
    have hs : ∀ p, Equiv.swap (i + 1) (i + 1 + 1) (p + 1) = Equiv.swap i (i + 1) p + 1 := fun p => by
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    have h0 : Equiv.swap (i + 1) (i + 1 + 1) 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    simp only [rowMap, crossRow, crossHom, rowObj, hs, h0]
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← whiskerLeft_comp,
      crossHom_rowMap i e r (by simpa using hr) fun p => φ (p + 1)]
    simp [MonoidalCategory.tensorHom_def, whisker_exchange_assoc, whisker_exchange]

theorem length_crossRow : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    (crossRow d i e r).length = r.length
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, _ :: _ :: _ => rfl
  | 0, false, _ :: _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => by simp [crossRow, length_crossRow i e r]

theorem length_wordRow {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    (wordRow d w r).length = r.length
  | [], _ => rfl
  | a :: w, r => by rw [wordRow, length_crossRow, length_wordRow w]

/-- Morphisms of the colours given slot by slot. -/
def slots {n : ℕ} (φ : Fin n → ∀ c, V c ⟶ V' c) (p : ℕ) (c : ι) : V c ⟶ V' c :=
  if h : p < n then φ ⟨p, h⟩ c else 0

/-- **The morphism of a word is natural in the colours, slot by slot.** -/
theorem wordHom_rowMap {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    r.length = n → ∀ φ : Fin n → ∀ c, V c ⟶ V' c,
      wordHom S d V hV w r ≫ rowMap S (wordRow d w r) (slots φ) =
        rowMap S r (slots fun a => φ ((Braid.strandPerm w).symm a)) ≫ wordHom S d V' hV' w r
  | [], r, _, φ => by
    simp only [wordHom, wordRow, Category.id_comp, Category.comp_id]
    rfl
  | a :: w, r, hr, φ => by
    have ha : a.1.val + 1 < n := by omega
    have hs : (fun p => slots φ (Equiv.swap a.1.val (a.1.val + 1) p)) =
        slots fun b => φ (Braid.BraidGroup.adjSwap n a.1 b) := funext₂ fun p c => by
      by_cases hp : p < n
      · have hq : Equiv.swap a.1.val (a.1.val + 1) p < n := by
          simp only [Equiv.swap_apply_def]
          split_ifs <;> omega
        simp only [slots, dif_pos hp, dif_pos hq]
        refine congrArg (φ · c) (Fin.ext ?_)
        exact Fin.val_injective.swap_apply
          (⟨a.1.val, by omega⟩ : Fin n) ⟨a.1.val + 1, ha⟩ ⟨p, hp⟩
      · have hq : ¬ Equiv.swap a.1.val (a.1.val + 1) p < n := by
          rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
          exact hp
        simp only [slots, dif_neg hp, dif_neg hq]
    simp only [wordHom, wordRow, Category.assoc]
    rw [crossHom_rowMap S hV hV' _ _ _ (by rw [length_wordRow, hr]; exact ha), hs,
      ← Category.assoc, wordHom_rowMap w r hr, Category.assoc]
    rfl

end Rows

section Trace

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} (ht : wordRow d w (slotRow w t) = slotRow w t)
  {V V' : ReshetikhinTuraev.Component w → C} (hV : ∀ c, S.grading.component (d c) (V c))
  (hV' : ∀ c, S.grading.component (d c) (V' c))

open PivotalCategoryB (scalarTrace scalarTrace_comp_comm)

/-- The endomorphism of the bottom row whose trace is the coloured trace. -/
def closingHom : rowObj S V (slotRow w t) ⟶ rowObj S V (slotRow w t) :=
  wordHom S d V hV w (slotRow w t) ≫ eqToHom (congrArg (rowObj S V) ht)

theorem closingHom_rowMap (φ : Fin n → ∀ c, V c ⟶ V' c) :
    closingHom S ht hV ≫ rowMap S (slotRow w t) (slots φ) =
      rowMap S (slotRow w t) (slots fun a => φ ((Braid.strandPerm w).symm a)) ≫
        closingHom S ht hV' := by
  rw [closingHom, closingHom, Category.assoc, eqToHom_rowMap S ht, ← Category.assoc,
    wordHom_rowMap S hV hV' w _ (by simp [slotRow]), Category.assoc]

theorem rowMap_slotRow_congr {φ ψ : ℕ → ∀ c, V c ⟶ V' c}
    (h : ∀ a : Fin n, φ a (ReshetikhinTuraev.Component.mk w a) =
      ψ a (ReshetikhinTuraev.Component.mk w a)) :
    rowMap S (slotRow w t) φ = rowMap S (slotRow w t) ψ :=
  rowMap_congr S _ fun p hp => by
    have hp' : p < n := by simpa [slotRow] using hp
    have key : ∀ z : G × ReshetikhinTuraev.Component w,
        z = (t ⟨p, hp'⟩, ReshetikhinTuraev.Component.mk w ⟨p, hp'⟩) → φ p z.2 = ψ p z.2 := by
      rintro _ rfl
      exact h ⟨p, hp'⟩
    exact key _ (by simp [slotRow])

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The coloured trace is additive in the colour of one component**: over colourings that split
it. -/
theorem colouredBraidTrace_eq_sum_of_splitting [MonoidalPreadditive C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {c₀ : ReshetikhinTuraev.Component w}
    {m : ℕ} {U : Fin m → ReshetikhinTuraev.Component w → C}
    (hU : ∀ j c, S.grading.component (d c) (U j c)) (P : ∀ j c, V c ⟶ U j c)
    (Q : ∀ j c, U j c ⟶ V c) (hQP : ∀ j c, Q j c ≫ P j c = 𝟙 _)
    (hPQ : ∀ j c, c ≠ c₀ → P j c ≫ Q j c = 𝟙 _) (hsum : ∑ j, P j c₀ ≫ Q j c₀ = 𝟙 _) :
    colouredBraidTrace S w t d V hV ht = ∑ j, colouredBraidTrace S w t d (U j) (hU j) ht := by
  classical
  set π := Braid.strandPerm w
  obtain ⟨b, hb⟩ : ∃ b, ReshetikhinTuraev.Component.mk w b = c₀ := by
    induction c₀ using Quotient.inductionOn with
    | h b => exact ⟨b, rfl⟩
  -- the idempotent of a summand in a set of slots
  let e (j : Fin m) (s : Finset (Fin n)) (a : Fin n) (c : ReshetikhinTuraev.Component w) : V c ⟶ V c :=
    if a ∈ s then P j c ≫ Q j c else 𝟙 _
  let τ (j : Fin m) (s : Finset (Fin n)) : k :=
    scalarTrace k (rowMap S (slotRow w t) (slots (e j s)) ≫ closingHom S ht hV)
  have hmul : ∀ j s s', rowMap S (slotRow w t) (slots (e j s)) ≫
      rowMap S (slotRow w t) (slots (e j s')) = rowMap S (slotRow w t) (slots (e j (s ∪ s'))) := by
    intro j s s'
    rw [rowMap_comp]
    refine congrArg _ (funext₂ fun p c => ?_)
    by_cases hp : p < n
    · simp only [slots, dif_pos hp, e, Finset.mem_union]
      by_cases h₁ : (⟨p, hp⟩ : Fin n) ∈ s <;> by_cases h₂ : (⟨p, hp⟩ : Fin n) ∈ s' <;>
        simp [h₁, h₂, reassoc_of% hQP j c]
    · simp [slots, dif_neg hp]
  have hstep : ∀ j s, τ j s = τ j (s ∪ s.image π) := by
    intro j s
    have hmove : (fun a => e j s (π.symm a)) = e j (s.image π) := funext₂ fun a c => by
      simp only [e, Finset.mem_image]
      exact if_congr ⟨fun h => ⟨_, h, π.apply_symm_apply a⟩,
        fun ⟨x, hx, hxa⟩ => by rwa [← hxa, π.symm_apply_apply]⟩ rfl rfl
    simp only [τ]
    conv_lhs => rw [← Finset.union_self s, ← hmul, Category.assoc, scalarTrace_comp_comm,
      Category.assoc, closingHom_rowMap S ht hV hV]
    rw [← Category.assoc, hmove, hmul]
  have hiter : ∀ (j : Fin m) (l : ℕ),
      τ j {b} = τ j ((Finset.range (l + 1)).image fun i => (π ^ i) b) := by
    intro j l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [ih, hstep]
      refine congrArg _ (Finset.ext fun x => ?_)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨i + 1, by omega, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
      · rintro ⟨i, hi, rfl⟩
        rcases i with _ | i
        · exact Or.inl ⟨0, by omega, rfl⟩
        · exact Or.inr ⟨_, ⟨i, by omega, rfl⟩, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hval : ∀ j, τ j {b} = colouredBraidTrace S w t d (U j) (hU j) ht := by
    intro j
    rw [hiter j (orderOf π)]
    have hall : rowMap S (slotRow w t)
        (slots (e j ((Finset.range (orderOf π + 1)).image fun i => (π ^ i) b))) =
        rowMap S (slotRow w t) (slots fun _ : Fin n => P j) ≫
          rowMap S (slotRow w t) (slots fun _ : Fin n => Q j) := by
      rw [rowMap_comp]
      refine rowMap_slotRow_congr S fun a => ?_
      simp only [slots, dif_pos a.isLt, Fin.eta, e]
      split_ifs with ha
      · rfl
      refine (hPQ j _ fun h => ha ?_).symm
      obtain ⟨i, hi, hx⟩ := (Quotient.exact (hb.trans h.symm) : π.SameCycle b a).exists_pow_eq'
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_lt hi), hx⟩
    simp only [τ, hall, Category.assoc]
    rw [← closingHom_rowMap S ht (hU j) hV (φ := fun _ : Fin n => Q j), ← Category.assoc,
      scalarTrace_comp_comm, ← Category.assoc, rowMap_comp]
    rw [rowMap_slotRow_congr S (ψ := fun _ c => 𝟙 (U j c)) fun a => by simp [slots, hQP],
      rowMap_id, Category.id_comp]
    rfl
  rw [← Finset.sum_congr rfl fun j _ => hval j]
  have hone : (𝟙 _ : rowObj S V (slotRow w t) ⟶ _) =
      ∑ j, rowMap S (slotRow w t) (slots (e j {b})) := by
    have hupd : ∀ j, slots (e j {b}) =
        Function.update (slots fun (_ : Fin n) c => 𝟙 (V c)) b.val fun c => P j c ≫ Q j c :=
      fun j => funext₂ fun p c => by
        by_cases hpb : p = b.val
        · subst hpb
          simp [slots, e]
        · by_cases hp : p < n <;> simp [slots, e, hp, Fin.ext_iff, hpb]
    simp only [hupd]
    rw [← rowMap_update_sum S _ _ _ _ _ (by simp [slotRow]),
      rowMap_slotRow_congr S (ψ := fun _ c => 𝟙 (V c)) ?_, rowMap_id]
    intro a
    rcases eq_or_ne a b with rfl | hab
    · simp only [Function.update_self]
      rw [hb]
      exact hsum
    · simp [Function.update_of_ne (Fin.val_ne_of_ne hab), slots]
  calc colouredBraidTrace S w t d V hV ht
      = scalarTrace k (𝟙 _ ≫ closingHom S ht hV) := by rw [Category.id_comp]; rfl
    _ = _ := by
      rw [hone, Preadditive.sum_comp]
      exact map_sum (AddMonoidHom.mk' (scalarTrace k (X := rowObj S V (slotRow w t)))
        fun f g => PivotalCategoryB.scalarTrace_add k hunit f g) _ _

end Trace

/-- An identity of weighted sums in each coordinate gives the identity of the sums over all
choices, weighted by the products, for coordinates numbered by `Fin m`. -/
theorem sum_prod_exchange_fin {κ : Type*} [CommSemiring κ] : ∀ {m : ℕ} {O : Fin m → Type*}
    {α β : Fin m → Type*} [∀ c, Fintype (α c)] [∀ c, Fintype (β c)] (a : ∀ c, α c → κ)
    (b : ∀ c, β c → κ) (P : ∀ c, α c → O c) (Q : ∀ c, β c → O c) (F : (∀ c, O c) → κ),
    (∀ c (X : ∀ c, O c), ∑ i, a c i * F (Function.update X c (P c i)) =
      ∑ j, b c j * F (Function.update X c (Q c j))) →
    ∑ x : ∀ c, α c, (∏ c, a c (x c)) * F (fun c => P c (x c)) =
      ∑ y : ∀ c, β c, (∏ c, b c (y c)) * F (fun c => Q c (y c)) := by
  intro m
  induction m with
  | zero =>
    intro O α β _ _ a b P Q F _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
    exact congrArg F (funext fun c => c.elim0)
  | succ m ih =>
    intro O α β _ _ a b P Q F h
    rw [← Fintype.sum_equiv (Fin.consEquiv α) _ _ (fun _ => rfl),
      ← Fintype.sum_equiv (Fin.consEquiv β) _ _ (fun _ => rfl), Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have hconsP : ∀ z x, (fun c => P c (Fin.cons (α := α) z x c)) =
        Fin.cons (α := O) (P 0 z) fun c => P c.succ (x c) := fun z x => funext fun c => by
      induction c using Fin.cases <;> simp
    have hconsQ : ∀ z x, (fun c => Q c (Fin.cons (α := β) z x c)) =
        Fin.cons (α := O) (Q 0 z) fun c => Q c.succ (x c) := fun z x => funext fun c => by
      induction c using Fin.cases <;> simp
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hconsP,
      hconsQ]
    have hrest : ∀ z : O 0,
        ∑ x : ∀ c : Fin m, α c.succ, (∏ c, a c.succ (x c)) *
            F (Fin.cons (α := O) z fun c => P c.succ (x c)) =
          ∑ y : ∀ c : Fin m, β c.succ, (∏ c, b c.succ (y c)) *
            F (Fin.cons (α := O) z fun c => Q c.succ (y c)) := fun z =>
      ih (fun c => a c.succ) (fun c => b c.succ) (fun c => P c.succ) (fun c => Q c.succ)
        (fun X => F (Fin.cons (α := O) z X)) fun c X => by
          simp only [Fin.cons_update]
          exact h c.succ _
    calc _ = ∑ i, a 0 i * ∑ y : ∀ c : Fin m, β c.succ, (∏ c, b c.succ (y c)) *
          F (Fin.cons (α := O) (P 0 i) fun c => Q c.succ (y c)) :=
        Finset.sum_congr rfl fun i _ => by rw [← hrest, Finset.mul_sum]; simp [mul_assoc]
      _ = ∑ y : ∀ c : Fin m, β c.succ, (∏ c, b c.succ (y c)) *
          ∑ i, a 0 i * F (Fin.cons (α := O) (P 0 i) fun c => Q c.succ (y c)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
      _ = ∑ y : ∀ c : Fin m, β c.succ, (∏ c, b c.succ (y c)) *
          ∑ j, b 0 j * F (Fin.cons (α := O) (Q 0 j) fun c => Q c.succ (y c)) := by
        refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
        rcases isEmpty_or_nonempty (α 0) with hα | ⟨⟨i⟩⟩ <;>
          rcases isEmpty_or_nonempty (β 0) with hβ | ⟨⟨j⟩⟩
        · simp
        all_goals
          first
          | simpa only [Fin.update_cons_zero] using
              h 0 (Fin.cons (α := O) (P 0 i) fun c => Q c.succ (y c))
          | simpa only [Fin.update_cons_zero] using
              h 0 (Fin.cons (α := O) (Q 0 j) fun c => Q c.succ (y c))
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm, mul_assoc]

/-- An identity of weighted sums in each coordinate gives the identity of the sums over all
choices, weighted by the products. -/
theorem sum_prod_exchange {κ : Type*} [CommSemiring κ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : ι → Type*} {α β : ι → Type*} [∀ c, Fintype (α c)] [∀ c, Fintype (β c)]
    (a : ∀ c, α c → κ) (b : ∀ c, β c → κ) (P : ∀ c, α c → O c) (Q : ∀ c, β c → O c)
    (F : (∀ c, O c) → κ) (h : ∀ c (X : ∀ c, O c), ∑ i, a c i * F (Function.update X c (P c i)) =
      ∑ j, b c j * F (Function.update X c (Q c j))) :
    ∑ x : ∀ c, α c, (∏ c, a c (x c)) * F (fun c => P c (x c)) =
      ∑ y : ∀ c, β c, (∏ c, b c (y c)) * F (fun c => Q c (y c)) := by
  set e := (Fintype.equivFin ι).symm
  rw [← Fintype.sum_equiv (Equiv.piCongrLeft α e) _ _ (fun _ => rfl),
    ← Fintype.sum_equiv (Equiv.piCongrLeft β e) _ _ (fun _ => rfl)]
  have hP : ∀ x, (fun c => P c (Equiv.piCongrLeft α e x c)) =
      Equiv.piCongrLeft O e fun j => P (e j) (x j) := fun x => funext fun c => by
    obtain ⟨j, rfl⟩ := e.surjective c
    simp only [Equiv.piCongrLeft_apply_apply]
  have hQ : ∀ x, (fun c => Q c (Equiv.piCongrLeft β e x c)) =
      Equiv.piCongrLeft O e fun j => Q (e j) (x j) := fun x => funext fun c => by
    obtain ⟨j, rfl⟩ := e.surjective c
    simp only [Equiv.piCongrLeft_apply_apply]
  convert sum_prod_exchange_fin (fun c => a (e c)) (fun c => b (e c)) (fun c => P (e c))
    (fun c => Q (e c)) (fun X => F (Equiv.piCongrLeft O e X)) ?_ using 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hP, ← e.prod_comp]
    simp only [Equiv.piCongrLeft_apply_apply]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hQ, ← e.prod_comp]
    simp only [Equiv.piCongrLeft_apply_apply]
  · intro c X
    have hupd : ∀ v, Equiv.piCongrLeft O e (Function.update X c v) =
        Function.update (Equiv.piCongrLeft O e X) (e c) v := fun v => funext fun j => by
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [Equiv.piCongrLeft_apply_apply]
      rcases eq_or_ne j c with rfl | hj
      · simp
      · rw [Function.update_of_ne hj, Function.update_of_ne (e.injective.ne hj),
          Equiv.piCongrLeft_apply_apply]
    simpa only [hupd] using h (e c) _

section Absorption

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) {n : ℕ}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (ht : wordRow d w (slotRow w t) = slotRow w t)

/-- The coloured trace of colourings of the degrees of the components. -/
abbrev traceAt (X : ∀ c, {Y : C // S.grading.component (d c) Y}) : k :=
  colouredBraidTrace S w t d (fun c => (X c).1) (fun c => (X c).2) ht

omit [MonoidalLinear k C] in
open Module in
/-- **The coloured trace adds up over the simple summands of the colour of a component**, with
their multiplicities. -/
theorem colouredBraidTrace_eq_sum (hγ : S.grading.IsGFusion k)
    {c₀ : ReshetikhinTuraev.Component w} {N : ℕ} {R : Fin N → C}
    (hR : S.grading.IsRepresentativeSimples k (d c₀) R)
    (X : ∀ c, {Y : C // S.grading.component (d c) Y}) :
    traceAt S ht X = ∑ j, (finrank k (R j ⟶ (X c₀).1) : k) *
      traceAt S ht (Function.update X c₀ ⟨R j, hR.mem j⟩) := by
  classical
  have hfin := hγ.finite_hom
  obtain ⟨m, s, p, q, htot, hqp, hne⟩ := KirbyColour.exists_splitting hR (X c₀).2
  let U (j : Fin m) : ∀ c, {Y : C // S.grading.component (d c) Y} :=
    Function.update X c₀ ⟨R (s j), hR.mem _⟩
  have hU : ∀ (j : Fin m), (U j c₀).1 = R (s j) := fun j => by simp [U]
  have hU' : ∀ (j : Fin m) c, c ≠ c₀ → (U j c).1 = (X c).1 := fun j c h => by
    simp [U, Function.update_of_ne h]
  have hsum : traceAt S ht X = ∑ j, traceAt S ht (U j) := by
    refine colouredBraidTrace_eq_sum_of_splitting S ht (fun c => (X c).2) hγ.unit_end (c₀ := c₀)
      (fun j c => (U j c).2)
      (fun j c => if h : c = c₀ then
          eqToHom (by rw [h]) ≫ p j ≫ eqToHom (by rw [h, hU j])
        else eqToHom (hU' j c h).symm)
      (fun j c => if h : c = c₀ then
          eqToHom (by rw [h, hU j]) ≫ q j ≫ eqToHom (by rw [h])
        else eqToHom (hU' j c h)) (fun j c => ?_) (fun j c h => ?_) ?_
    · by_cases h : c = c₀
      · subst h
        simp [reassoc_of% hqp j]
      · simp [h]
    · simp [h]
    · simpa using htot
  rw [hsum, ← Finset.sum_fiberwise Finset.univ s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [KirbyColour.finrank_hom_splitting hR htot hqp hne i, Finset.sum_congr rfl
    (g := fun _ => traceAt S ht (Function.update X c₀ ⟨R i, hR.mem i⟩)) fun j hj => by
      obtain rfl := (Finset.mem_filter.1 hj).2
      rfl, Finset.sum_const, nsmul_eq_mul]

/-- **Absorption.**  Kirby colours of the neutral component next to objects `y` of the degrees of
the components give the product of the dimensions of `y` times the Kirby colours of those
degrees. -/
theorem sum_colouredBraidTrace_tensor (hS : S.IsGModular) {N₁ : ℕ} {I : Fin N₁ → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) {N : G → ℕ} {R : ∀ a, Fin (N a) → C}
    (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a))
    {y : ReshetikhinTuraev.Component w → C} (hy : ∀ c, S.grading.component (d c) (y c)) :
    ∑ col : ReshetikhinTuraev.Component w → Fin N₁,
        (∏ c, PivotalCategoryB.scalarDim k (I (col c))) *
          colouredBraidTrace S w t d (fun c => I (col c) ⊗ y c)
            (fun c => by simpa using S.grading.tensor_mem (hI.mem (col c)) (hy c)) ht =
      (∏ c, PivotalCategoryB.scalarDim k (y c)) *
        ∑ l : ∀ c, Fin (N (d c)), (∏ c, PivotalCategoryB.scalarDim k (R (d c) (l c))) *
          colouredBraidTrace S w t d (fun c => R (d c) (l c)) (fun c => (hR _).mem (l c)) ht := by
  classical
  have := hS.2.1
  have hγ := hS.1
  have hfin := hγ.finite_hom
  have hdeg : ∀ c i, S.grading.component (d c) (I i ⊗ y c) := fun c i => by
    simpa using S.grading.tensor_mem (hI.mem i) (hy c)
  refine Eq.trans (sum_prod_exchange (fun _ i => PivotalCategoryB.scalarDim k (I i))
    (fun c j => PivotalCategoryB.scalarDim k (y c) * PivotalCategoryB.scalarDim k (R (d c) j))
    (O := fun c => {Y : C // S.grading.component (d c) Y}) (fun c i => ⟨I i ⊗ y c, hdeg c i⟩)
    (fun c j => ⟨R (d c) j, (hR _).mem j⟩) (traceAt S ht) fun c X => ?_) ?_
  · calc _ = ∑ i, PivotalCategoryB.scalarDim k (I i) * ∑ j,
          (Module.finrank k (R (d c) j ⟶ I i ⊗ y c) : k) *
            traceAt S ht (Function.update X c ⟨R (d c) j, (hR _).mem j⟩) :=
        Finset.sum_congr rfl fun i _ => by
          rw [colouredBraidTrace_eq_sum S ht hγ (hR (d c)) (Function.update X c ⟨_, hdeg c i⟩)]
          simp only [Function.update_idem]
          rw [Function.update_self]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [← mul_assoc, ← Finset.sum_mul]
        rw [KirbyColour.sum_scalarDim_mul_finrank_tensor_right hγ hI (hy c)
          (by simpa using (hR (d c)).mem j)]
        ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]

end Absorption

end DefectTQFT.SurgeryHQFT

end
