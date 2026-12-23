/-
Windows of the row of segments and of the product of its pipes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RowSplit
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotMarks
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.WindowNested
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.MembersJoined

/-!
# Windows of a row

An operator on a window of the segments of a row that the maps of the window carry to a morphism
of `C_A` is carried by the maps of the row to that morphism on the window.  The idempotents of
separated windows commute, so the same holds for operators on separated windows together.

## Main definitions

* `FieldTheoryResults.Orbifold.windowLift`: the operator on the segments that a morphism of `C_A` gives.

## Main results

* `FieldTheoryResults.Orbifold.windowOp_comm`, `windowsOp_comm`: separated windows commute.
* `FieldTheoryResults.Orbifold.windowOp_rowProj`, `windowsOp_rowProj`: windows past the projection.
* `FieldTheoryResults.Orbifold.rowIncl_windowOp`: one window.
* `FieldTheoryResults.Orbifold.rowIncl_windowsOp`: separated windows.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

section Windows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A window beyond the first slots acts on the other slots alone. -/
theorem exists_windowOp_eq_whiskerLeft : ∀ (g : ℕ) {a g' m' M n : ℕ} (h : M + g = n)
    (h' : m' + g' + a = n) (W : Fin n → C)
    (f : slotsObj (fun j : Fin g' => W ⟨j + a, by omega⟩) ⟶
      slotsObj (fun j : Fin g' => W ⟨j + a, by omega⟩)),
    g ≤ a → ∃ X, windowOp a g' m' h' W f =
      (slotsSplit g M h W).hom ≫ _ ◁ X ≫ (slotsSplit g M h W).inv
  | 0, a, g', m', M, n, h, h', W, f, _ => by
    subst h
    refine ⟨windowOp a g' m' h' W f, ?_⟩
    change _ = (λ_ (slotsObj W)).inv ≫ 𝟙_ C ◁ _ ≫ (λ_ (slotsObj W)).hom
    simp
  | g + 1, a + 1, g', m', M, n, h, h', W, f, hle => by
    obtain rfl : n = M + g + 1 := by omega
    obtain ⟨X, hX⟩ := exists_windowOp_eq_whiskerLeft g (n := M + g) rfl
      (show m' + g' + a = M + g by omega)
      (fun s => W s.succ) f (by omega)
    refine ⟨X, ?_⟩
    rw [windowOp_succ h', hX]
    change _ = (W 0 ◁ (slotsSplit g M rfl fun s => W s.succ).hom ≫ (α_ _ _ _).inv) ≫ _ ◁ X ≫
      (α_ _ _ _).hom ≫ W 0 ◁ (slotsSplit g M rfl fun s => W s.succ).inv
    simp

/-- **Separated windows commute.** -/
theorem windowOp_comm : ∀ {a g m a' g' m' n : ℕ} (h : m + g + a = n) (h' : m' + g' + a' = n)
    (W : Fin n → C) (f : slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩) ⟶
      slotsObj (fun j : Fin g => W ⟨j + a, by omega⟩))
    (f' : slotsObj (fun j : Fin g' => W ⟨j + a', by omega⟩) ⟶
      slotsObj (fun j : Fin g' => W ⟨j + a', by omega⟩)),
    a + g ≤ a' → windowOp a g m h W f ≫ windowOp a' g' m' h' W f' =
      windowOp a' g' m' h' W f' ≫ windowOp a g m h W f
  | 0, g, m, a', g', m', n, h, h', W, f, f', hle => by
    obtain ⟨X, hX⟩ := exists_windowOp_eq_whiskerLeft g h h' W f' (by omega)
    rw [windowOp_zero, hX]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact congrArg ((slotsSplit g m h W).hom ≫ ·) (whisker_exchange_assoc ..).symm
  | a + 1, g, m, 0, g', m', n, h, h', W, f, f', hle => by omega
  | a + 1, g, m, a' + 1, g', m', n, h, h', W, f, f', hle => by
    obtain rfl : n = m + g + a + 1 := by omega
    rw [windowOp_succ h, windowOp_succ h', ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, windowOp_comm rfl _ (fun s => W s.succ) f f' (by omega)]

/-- A window commutes with windows separated from it. -/
theorem windowsOp_comm : ∀ {r : ℕ} {a g m : Fin r → ℕ} {a' g' m' n : ℕ}
    (h : ∀ i, m i + g i + a i = n) (h' : m' + g' + a' = n) (W : Fin n → C)
    (f : ∀ i, slotsObj (fun j : Fin (g i) => W ⟨j + a i, by have := h i; omega⟩) ⟶
      slotsObj (fun j : Fin (g i) => W ⟨j + a i, by have := h i; omega⟩))
    (f' : slotsObj (fun j : Fin g' => W ⟨j + a', by omega⟩) ⟶
      slotsObj (fun j : Fin g' => W ⟨j + a', by omega⟩)),
    (∀ i, a i + g i ≤ a' ∨ a' + g' ≤ a i) →
      windowsOp a g m h W f ≫ windowOp a' g' m' h' W f' =
        windowOp a' g' m' h' W f' ≫ windowsOp a g m h W f
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [windowsOp]
  | _ + 1, a, g, m, a', g', m', n, h, h', W, f, f', hd => by
    simp only [windowsOp, Category.assoc]
    rw [windowsOp_comm (fun i => h i.succ) h' W _ f' fun i => hd i.succ, ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact (hd 0).elim (windowOp_comm _ _ W _ _) fun e => (windowOp_comm _ _ W _ _ e).symm

end Windows

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} [IsIdempotentComplete C]

section Steps

variable {A Z L R : D.CrossingObject} {x z y w : C}

/-- An operator on the left of a split that the section carries to a morphism. -/
theorem section_split_comp (s : z ≅ y ⊗ w) (s' : Z ≅ L ⊗ R) {iz : Z.X ⟶ z} {il : L.X ⟶ y}
    {ir : R.X ⟶ w} {q : y ⟶ y} {G : L ⟶ L} (hq : il ≫ q = G.1 ≫ il)
    (hi : iz = s'.hom.1 ≫ pairIncl L R ≫ (il ⊗ₘ ir) ≫ s.inv) :
    iz ≫ s.hom ≫ q ▷ w ≫ s.inv = (s'.hom ≫ G ▷ R ≫ s'.inv).1 ≫ iz := by
  subst hi
  have e : s'.inv.1 ≫ s'.hom.1 = 𝟙 (L ⊗ R).X := congrArg Subtype.val s'.inv_hom_id
  simp only [comp_fst, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e, reassoc_of% pairIncl_natural_left, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, hq]

/-- The same with nothing on the right. -/
theorem section_split_zero_comp (s : z ≅ y ⊗ 𝟙_ C) (s' : Z ≅ L ⊗ 𝟙_ D.CrossingObject)
    {iz : Z.X ⟶ z} {il : L.X ⟶ y} {q : y ⟶ y} {G : L ⟶ L} (hq : il ≫ q = G.1 ≫ il)
    (hi : iz ≫ s.hom = s'.hom.1 ≫ (ρ_ L).hom.1 ≫ il ≫ (ρ_ y).inv) :
    iz ≫ s.hom ≫ q ▷ 𝟙_ C ≫ s.inv = (s'.hom ≫ G ▷ 𝟙_ _ ≫ s'.inv).1 ≫ iz := by
  have t : (s'.hom ≫ G ▷ 𝟙_ _ ≫ s'.inv) ≫ s'.hom ≫ (ρ_ L).hom =
      s'.hom ≫ (ρ_ L).hom ≫ G := by
    simp
  rw [reassoc_of% hi, ← rightUnitor_inv_naturality_assoc, reassoc_of% hq, ← comp_fst_assoc,
    ← comp_fst_assoc, Category.assoc, ← t]
  simp only [comp_fst, Category.assoc]
  rw [← reassoc_of% hi, Iso.hom_inv_id, Category.comp_id]

/-- An operator on the left of a split that the projection carries to a morphism. -/
theorem split_comp_projection (s : z ≅ y ⊗ w) (s' : Z ≅ L ⊗ R) {pz : z ⟶ Z.X} {pl : y ⟶ L.X}
    {pr : w ⟶ R.X} {q : y ⟶ y} {G : L ⟶ L} (hq : q ≫ pl = pl ≫ G.1)
    (hp : pz = s.hom ≫ (pl ⊗ₘ pr) ≫ pairProj L R ≫ s'.inv.1) :
    (s.hom ≫ q ▷ w ≫ s.inv) ≫ pz = pz ≫ (s'.hom ≫ G ▷ R ≫ s'.inv).1 := by
  subst hp
  have e : s'.inv.1 ≫ s'.hom.1 = 𝟙 (L ⊗ R).X := congrArg Subtype.val s'.inv_hom_id
  simp only [comp_fst, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% e, pairProj_whiskerRight_assoc, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, hq]

/-- An operator after a first factor that the section carries to a morphism. -/
theorem section_succ_comp {i₀ : A.X ⟶ x} {iz : Z.X ⟶ z} {q : z ⟶ z} {G : Z ⟶ Z}
    (hq : iz ≫ q = G.1 ≫ iz) :
    (pairIncl A Z ≫ (i₀ ⊗ₘ iz)) ≫ x ◁ q = (A ◁ G).1 ≫ pairIncl A Z ≫ (i₀ ⊗ₘ iz) := by
  rw [reassoc_of% pairIncl_natural_right, Category.assoc, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, hq]

/-- An operator after a first factor that the projection carries to a morphism. -/
theorem succ_comp_projection {p₀ : x ⟶ A.X} {pz : z ⟶ Z.X} {q : z ⟶ z} {G : Z ⟶ Z}
    (hq : q ≫ pz = pz ≫ G.1) :
    x ◁ q ≫ (p₀ ⊗ₘ pz) ≫ pairProj A Z = ((p₀ ⊗ₘ pz) ≫ pairProj A Z) ≫ (A ◁ G).1 := by
  rw [Category.assoc, pairProj_whiskerLeft, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.id_comp, hq]

end Steps

/-- The operator on the segments of a window that a morphism of `C_A` gives. -/
def windowLift {g n a : ℕ} (h : g + a ≤ n) (S : Fin (n + 1) → C)
    (G : slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩)) ⟶
      slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩))) :
    slotsObj (fun j : Fin (g + 1) => pipeStrands D (S ⟨j + a, by omega⟩)) ⟶
      slotsObj (fun j : Fin (g + 1) => pipeStrands D (S ⟨j + a, by omega⟩)) :=
  rowProj (fun j : Fin (g + 1) => S ⟨j + a, by omega⟩) ≫ G.1 ≫
    rowIncl (fun j : Fin (g + 1) => S ⟨j + a, by omega⟩)

/-- A window lift passes the section of the row. -/
theorem rowIncl_windowLift : ∀ {a g m n : ℕ} (h : m + (g + 1) + a = n + 1) (S : Fin (n + 1) → C)
    (G : slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩)) ⟶
      slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩))),
    rowIncl S ≫ windowOp a (g + 1) m h (fun s => pipeStrands D (S s))
        (windowLift (by omega) S G) =
      (windowOp a (g + 1) m h (fun s => pipeObject D (S s)) G).1 ≫ rowIncl S
  | 0, g, m, n, h, S, G => by
    have hq : rowIncl (fun j : Fin (g + 1) => S ⟨j + 0, by omega⟩) ≫
        windowLift (by omega) S G = G.1 ≫ rowIncl _ := by
      rw [windowLift, reassoc_of% rowIncl_proj]
    rw [windowOp_zero, windowOp_zero]
    obtain _ | m := m
    · exact section_split_zero_comp _ _ hq (rowIncl_split_zero (by omega) S)
    · exact section_split_comp _ _ hq (rowIncl_split (by omega) S)
  | a + 1, g, m, n, h, S, G => by
    obtain _ | n := n
    · omega
    rw [windowOp_succ h, windowOp_succ h, rowIncl_succ]
    exact section_succ_comp (rowIncl_windowLift (by omega) (fun s => S s.succ) G)

/-- **An operator on a window that the projection of the window carries to a morphism of `C_A`
passes the projection of the row.** -/
theorem windowOp_rowProj : ∀ {a g m n : ℕ} (h : m + (g + 1) + a = n + 1) (S : Fin (n + 1) → C)
    {X : slotsObj (fun j : Fin (g + 1) => pipeStrands D (S ⟨j + a, by omega⟩)) ⟶
      slotsObj (fun j : Fin (g + 1) => pipeStrands D (S ⟨j + a, by omega⟩))}
    {f : slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩)) ⟶
      slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩))},
    X ≫ rowProj (fun j : Fin (g + 1) => S ⟨j + a, by omega⟩) = rowProj _ ≫ f.1 →
    windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) X ≫ rowProj S =
      rowProj S ≫ (windowOp a (g + 1) m h (fun s => pipeObject D (S s)) f).1
  | 0, g, m, n, h, S, _, _, hq => by
    rw [windowOp_zero, windowOp_zero]
    exact split_comp_projection _ _ hq (rowProj_split (by omega) S)
  | a + 1, g, m, n, h, S, _, _, hq => by
    obtain _ | n := n
    · omega
    rw [windowOp_succ h, windowOp_succ h, rowProj_succ]
    exact succ_comp_projection (windowOp_rowProj (by omega) (fun s => S s.succ) hq)

/-- A window lift passes the projection of the row. -/
theorem windowLift_rowProj {a g m n : ℕ} (h : m + (g + 1) + a = n + 1) (S : Fin (n + 1) → C)
    (G : slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩)) ⟶
      slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩))) :
    windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) (windowLift (by omega) S G) ≫
        rowProj S =
      rowProj S ≫ (windowOp a (g + 1) m h (fun s => pipeObject D (S s)) G).1 :=
  windowOp_rowProj h S (by
    rw [windowLift, Category.assoc, Category.assoc, rowIncl_proj]
    exact congrArg _ (Category.comp_id _))

variable {a g m n : ℕ} (h : m + (g + 1) + a = n + 1) (S : Fin (n + 1) → C)

/-- The section of a row absorbs the idempotent of a window. -/
theorem rowIncl_windowLift_id :
    rowIncl S ≫ windowOp a (g + 1) m h (fun s => pipeStrands D (S s))
      (windowLift (by omega) S (𝟙 _)) = rowIncl S := by
  rw [rowIncl_windowLift, windowOp_id, id_fst]
  exact Category.id_comp _

/-- The projection of a row absorbs the idempotent of a window. -/
theorem windowLift_id_rowProj :
    windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) (windowLift (by omega) S (𝟙 _)) ≫
      rowProj S = rowProj S := by
  rw [windowLift_rowProj, windowOp_id, id_fst]
  exact Category.comp_id _

variable {X : slotsObj (fun j : Fin (g + 1) => pipeStrands D (S ⟨j + a, by omega⟩)) ⟶
    slotsObj (fun j : Fin (g + 1) => pipeStrands D (S ⟨j + a, by omega⟩))}
  {f : slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩)) ⟶
    slotsObj (fun j : Fin (g + 1) => pipeObject D (S ⟨j + a, by omega⟩))}
  (hX : rowIncl (fun j : Fin (g + 1) => S ⟨j + a, by omega⟩) ≫ X ≫ rowProj _ = f.1)

include hX in
/-- Between the idempotents of its window an operator is the lift of its morphism. -/
theorem windowLift_comp_windowLift :
    windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) (windowLift (by omega) S (𝟙 _)) ≫
      windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) X ≫
        windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) (windowLift (by omega) S (𝟙 _)) =
      windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) (windowLift (by omega) S f) := by
  rw [← windowOp_comp, ← windowOp_comp]
  refine congrArg (windowOp a (g + 1) m h fun s => pipeStrands D (S s)) ?_
  simp only [windowLift, id_fst, Category.assoc]
  erw [Category.id_comp, reassoc_of% hX, Category.id_comp]

include hX in
/-- **An operator on a window of a row**: it becomes the morphism that the maps of the window
carry it to. -/
theorem rowIncl_windowOp :
    rowIncl S ≫ windowOp a (g + 1) m h (fun s => pipeStrands D (S s)) X ≫ rowProj S =
      (windowOp a (g + 1) m h (fun s => pipeObject D (S s)) f).1 := by
  conv_lhs => rw [← windowLift_id_rowProj h S, ← rowIncl_windowLift_id h S]
  simp only [Category.assoc]
  rw [reassoc_of% windowLift_comp_windowLift h S hX, reassoc_of% rowIncl_windowLift,
    rowIncl_proj]
  exact Category.comp_id _

/-- Operators on windows that the projections of their windows carry to morphisms of `C_A` pass
the projection of the row together. -/
theorem windowsOp_rowProj : ∀ {r : ℕ} (a g m : Fin r → ℕ) {n : ℕ}
    (h : ∀ i, m i + (g i + 1) + a i = n + 1) (S : Fin (n + 1) → C)
    {X : ∀ i, slotsObj (fun j : Fin (g i + 1) =>
        pipeStrands D (S ⟨j + a i, by have := h i; omega⟩)) ⟶
      slotsObj (fun j : Fin (g i + 1) => pipeStrands D (S ⟨j + a i, by have := h i; omega⟩))}
    {f : ∀ i, slotsObj (fun j : Fin (g i + 1) =>
        pipeObject D (S ⟨j + a i, by have := h i; omega⟩)) ⟶
      slotsObj (fun j : Fin (g i + 1) => pipeObject D (S ⟨j + a i, by have := h i; omega⟩))},
    (∀ i, X i ≫ rowProj (fun j : Fin (g i + 1) => S ⟨j + a i, by have := h i; omega⟩) =
      rowProj _ ≫ (f i).1) →
    windowsOp a (fun i => g i + 1) m h (fun s => pipeStrands D (S s)) X ≫ rowProj S =
      rowProj S ≫ (windowsOp a (fun i => g i + 1) m h (fun s => pipeObject D (S s)) f).1
  | 0, _, _, _, _, _, S, _, _, _ => by
    change 𝟙 _ ≫ rowProj S = rowProj S ≫ 𝟙 (slotsObj fun s => pipeObject D (S s)).X
    rw [Category.id_comp]
    exact (Category.comp_id _).symm
  | r + 1, a, g, m, n, h, S, _, _, hq => by
    rw [windowsOp, windowsOp, comp_fst, Category.assoc,
      windowsOp_rowProj _ _ _ (fun i => h i.succ) S fun i => hq i.succ,
      reassoc_of% windowOp_rowProj (h 0) S (hq 0)]

/-- **Operators on separated windows of a row.** -/
theorem rowIncl_windowsOp : ∀ {r : ℕ} (a g m : Fin r → ℕ) {n : ℕ}
    (h : ∀ i, m i + (g i + 1) + a i = n + 1) (S : Fin (n + 1) → C)
    (X : ∀ i, slotsObj (fun j : Fin (g i + 1) =>
        pipeStrands D (S ⟨j + a i, by have := h i; omega⟩)) ⟶
      slotsObj (fun j : Fin (g i + 1) => pipeStrands D (S ⟨j + a i, by have := h i; omega⟩)))
    (f : ∀ i, slotsObj (fun j : Fin (g i + 1) =>
        pipeObject D (S ⟨j + a i, by have := h i; omega⟩)) ⟶
      slotsObj (fun j : Fin (g i + 1) => pipeObject D (S ⟨j + a i, by have := h i; omega⟩))),
    (∀ i i', i ≠ i' → a i + (g i + 1) ≤ a i' ∨ a i' + (g i' + 1) ≤ a i) →
    (∀ i, rowIncl (fun j : Fin (g i + 1) => S ⟨j + a i, by have := h i; omega⟩) ≫ X i ≫
      rowProj _ = (f i).1) →
    rowIncl S ≫ windowsOp a (fun i => g i + 1) m h (fun s => pipeStrands D (S s)) X ≫ rowProj S =
      (windowsOp a (fun i => g i + 1) m h (fun s => pipeObject D (S s)) f).1
  | 0, _, _, _, _, _, S, _, _, _, _ => by
    change rowIncl S ≫ 𝟙 _ ≫ rowProj S = 𝟙 (slotsObj fun s => pipeObject D (S s)).X
    rw [Category.id_comp, rowIncl_proj]
  | r + 1, a, g, m, n, h, S, X, f, hd, hX => by
    let Rest := windowsOp (fun i => a i.succ) (fun i => g i.succ + 1) (fun i => m i.succ)
      (fun i => h i.succ) (fun s => pipeStrands D (S s)) fun i => X i.succ
    have ih : rowIncl S ≫ Rest ≫ rowProj S = (windowsOp (fun i => a i.succ)
        (fun i => g i.succ + 1) (fun i => m i.succ) (fun i => h i.succ)
          (fun s => pipeObject D (S s)) fun i => f i.succ).1 :=
      rowIncl_windowsOp _ _ _ (fun i => h i.succ) S _ _
        (fun i i' hi => hd i.succ i'.succ fun e => hi (Fin.succ_injective _ e)) fun i => hX i.succ
    have hc := windowsOp_comm (fun i => h i.succ) (h 0) (fun s => pipeStrands D (S s))
      (fun i => X i.succ) (windowLift (by have := h 0; omega) S (𝟙 _))
      fun i => hd i.succ 0 (Fin.succ_ne_zero i)
    rw [windowsOp, windowsOp, comp_fst, ← ih]
    conv_lhs => rw [← windowLift_id_rowProj (h 0) S, ← rowIncl_windowLift_id (h 0) S]
    simp only [Category.assoc, Rest]
    rw [reassoc_of% hc, reassoc_of% windowLift_comp_windowLift (h 0) S (hX 0),
      reassoc_of% rowIncl_windowLift]

end FieldTheoryResults.Orbifold

end
