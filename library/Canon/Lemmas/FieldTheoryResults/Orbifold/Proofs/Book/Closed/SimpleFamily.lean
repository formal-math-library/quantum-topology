/-
Operators at windows of the pipes as families on the simple objects of `C_A`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SurgerySum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.MembersJoined
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotMarks
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Pipe operators as families on simple objects

Operators on products of pipes, with no naturality, placed at slots in different components of a
closed braid, have in the surgery sum of `C` with the beads of the weight the same value as
families of operators on the duals of the simple objects of `C_A` have in the surgery sum of
`C_A`, up to `φ⁴` to the number of components plus one.  Each family depends only on its
operator: it is its compression by the decompositions of the pipes into simple objects.

## Main results

* `FieldTheoryResults.Orbifold.isSlotPlacement_windowsOp`: separated windows are placements.
* `FieldTheoryResults.Orbifold.sum_slotTrace_compressedFamily`: the compression in any linear category.
* `FieldTheoryResults.Orbifold.sum_weightEndo_eq_sum_compressedFamily`: the compression of pipes in `C_A`
  for given decompositions of the pipes.
* `FieldTheoryResults.Orbifold.exists_simpleFamily_of_pipeOperator`: the families on the duals of the
  simple objects, with the surgery factors.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open Braid (strandPerm)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A sum over families, weighted outside the range of `σ`, of a function of their restriction
along `σ` is a product. -/
theorem sum_prod_compl_mul_restrict {k : Type*} [CommSemiring k] {g : Type*} [Fintype g]
    [DecidableEq g] {m : ℕ} {S : Fin m → Type*} [∀ j, Fintype (S j)] (σ : g → Fin m)
    (hσ : Function.Injective σ) (wt : ∀ j, S j → k)
    (G : (∀ i, S (σ i)) → k) :
    ∑ z : ∀ j, S j, (∏ j ∈ (Finset.univ.image σ)ᶜ, wt j (z j)) * G (fun i => z (σ i)) =
      (∏ j ∈ (Finset.univ.image σ)ᶜ, ∑ s, wt j s) * ∑ r, G r := by
  classical
  let p : Fin m → Prop := fun j => j ∈ Finset.univ.image σ
  let e : g ≃ {j // p j} := Equiv.ofBijective (fun i => ⟨σ i, by simp [p]⟩)
    ⟨fun a b h => hσ (congrArg Subtype.val h), fun ⟨j, hj⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      exact ⟨i, rfl⟩⟩
  let q : (∀ j, S j) ≃ (∀ i, S (σ i)) × (∀ j : {j // ¬p j}, S j) :=
    (Equiv.piEquivPiSubtypeProd p S).trans
      (Equiv.prodCongr (Equiv.piCongrLeft' (fun j : {j // p j} => S j) e.symm) (Equiv.refl _))
  have hsub : ∀ f : Fin m → k, ∏ j ∈ (Finset.univ.image σ)ᶜ, f j = ∏ j : {j // ¬p j}, f j :=
    fun f => Finset.prod_subtype _ (fun j => by simp [p]) f
  have h₁ : ∀ z, (∏ j ∈ (Finset.univ.image σ)ᶜ, wt j (z j)) * G (fun i => z (σ i)) =
      (∏ j : {j // ¬p j}, wt j ((q z).2 j)) * G (q z).1 := fun z => by
    rw [hsub]
    rfl
  rw [Finset.sum_congr rfl fun z _ => h₁ z, q.sum_comp (fun r => (∏ j, wt j.1 (r.2 j)) * G r.1),
    Fintype.sum_prod_type, hsub, Fintype.prod_sum]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {k : Type w}
  [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C]

section Windows

omit [BraidedCategory C] [HasFiniteBiproducts C]

/-- **Separated windows are placements.** -/
theorem isSlotPlacement_windowsOp : ∀ {r : ℕ} (a g m : Fin r → ℕ) {n : ℕ}
    (h : ∀ i, m i + g i + a i = n),
    (∀ i i', i < i' → a i + g i ≤ a i' ∨ a i' + g i' ≤ a i) →
    IsSlotPlacement (C := C) k (fun i (j : Fin (g i)) => (⟨j + a i, by have := h i; omega⟩ : Fin n))
      (windowsOp a g m h)
  | 0, a, g, m, n, h, _ =>
    { map_update_add := fun _ _ i => i.elim0
      map_update_smul := fun _ _ i => i.elim0
      map_left := fun W u f hu => by
        have : u = fun s => 𝟙 (W s) := funext fun s => hu s fun i => i.elim0
        rw [this, slotsMap_id]
        exact Category.id_comp _
      map_right := fun W u f hu => by
        have : u = fun s => 𝟙 (W s) := funext fun s => hu s fun i => i.elim0
        rw [this, slotsMap_id]
        exact Category.comp_id _
      natural := fun u f f' h' => windowsOp_natural a g m h u f f' h' }
  | r + 1, a, g, m, n, h, hd => by
    have ih := isSlotPlacement_windowsOp (fun i => a i.succ) (fun i => g i.succ)
      (fun i => m i.succ) (fun i => h i.succ) fun i i' hi =>
        hd i.succ i'.succ (Fin.succ_lt_succ_iff.2 hi)
    let sl : ∀ i, Fin (g i) → Fin n := fun i j => ⟨j + a i, by have := h i; omega⟩
    have hne : ∀ i j j', sl 0 j ≠ sl (Fin.succ i) j' := fun i j j' e => by
      have := congrArg Fin.val e
      simp only [sl] at this
      rcases hd 0 i.succ (Fin.succ_pos i) with h' | h' <;> omega
    let rest (W : Fin n → C) := windowsOp (fun i => a i.succ) (fun i => g i.succ)
      (fun i => m i.succ) (fun i => h i.succ) W
    -- morphisms at the first window and at the others
    have hsplit : ∀ (W : Fin n → C) (u : ∀ s, W s ⟶ W s),
        (∀ s, (∀ i j, sl i j ≠ s) → u s = 𝟙 _) → ∃ u₀ u' : ∀ s, W s ⟶ W s,
          slotsMap u = slotsMap u₀ ≫ slotsMap u' ∧ slotsMap u = slotsMap u' ≫ slotsMap u₀ ∧
          (∀ s, (∀ j, sl 0 j ≠ s) → u₀ s = 𝟙 _) ∧ (∀ j, u₀ (sl 0 j) = u (sl 0 j)) ∧
          (∀ s, (∀ i j, sl (Fin.succ i) j ≠ s) → u' s = 𝟙 _) ∧
          ∀ i j, u' (sl (Fin.succ i) j) = u (sl (Fin.succ i) j) := by
      classical
      intro W u hu
      refine ⟨fun s => if ∃ j, sl 0 j = s then u s else 𝟙 _,
        fun s => if ∃ j, sl 0 j = s then 𝟙 _ else u s, ?_, ?_, fun s hs => ?_, fun j => ?_,
        fun s hs => ?_, fun i j => ?_⟩
      · rw [slotsMap_comp]
        exact congrArg slotsMap (funext fun s => by split_ifs <;> simp)
      · rw [slotsMap_comp]
        exact congrArg slotsMap (funext fun s => by split_ifs <;> simp)
      · exact if_neg fun ⟨j, e⟩ => hs j e
      · exact if_pos ⟨j, rfl⟩
      · by_cases e : ∃ j, sl 0 j = s
        · exact if_pos e
        · exact (if_neg e).trans (hu s fun i =>
            i.cases (fun j e' => e ⟨j, e'⟩) fun i' => hs i')
      · exact if_neg fun ⟨j', e⟩ => hne i j' j e
    have hcross : ∀ (W : Fin n → C) (u₀ : ∀ s, W s ⟶ W s) f,
        (∀ s, (∀ j, sl 0 j ≠ s) → u₀ s = 𝟙 _) →
          rest W f ≫ slotsMap u₀ = slotsMap u₀ ≫ rest W f := fun W u₀ f h₀ =>
      windowsOp_natural _ _ _ _ u₀ f f fun i => by
        have : (slotsMap fun j => u₀ (sl (Fin.succ i) j)) = 𝟙 _ :=
          (congrArg slotsMap (funext fun j => h₀ _ fun j' e => hne i j' j e)).trans (slotsMap_id _)
        rw [this]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact
      { map_update_add := fun W f i x y => by
          induction i using Fin.cases with
          | zero =>
            simp only [windowsOp, Function.update_self,
              Function.update_of_ne (Fin.succ_ne_zero _)]
            rw [windowOp_add, Preadditive.add_comp]
          | succ i =>
            have e : ∀ z, (fun i' => Function.update f (Fin.succ i) z (Fin.succ i')) =
                Function.update (fun i' => f (Fin.succ i')) i z := fun z => funext fun i' => by
              by_cases hi : i' = i
              · subst hi; simp
              · simp [hi]
            simp only [windowsOp, e, Function.update_of_ne (Fin.succ_ne_zero i).symm]
            rw [ih.map_update_add, Preadditive.comp_add]
        map_update_smul := fun W f i c x => by
          induction i using Fin.cases with
          | zero =>
            simp only [windowsOp, Function.update_self,
              Function.update_of_ne (Fin.succ_ne_zero _)]
            rw [windowOp_smul, Linear.smul_comp]
          | succ i =>
            have e : ∀ z, (fun i' => Function.update f (Fin.succ i) z (Fin.succ i')) =
                Function.update (fun i' => f (Fin.succ i')) i z := fun z => funext fun i' => by
              by_cases hi : i' = i
              · subst hi; simp
              · simp [hi]
            simp only [windowsOp, e, Function.update_of_ne (Fin.succ_ne_zero i).symm]
            rw [ih.map_update_smul, Linear.comp_smul]
        map_left := fun W u f hu => by
          obtain ⟨u₀, u', -, e₂, h₀, h₀', h', h''⟩ := hsplit W u hu
          have hc : slotsMap u' ≫ windowOp (a 0) (g 0) (m 0) (h 0) W (f 0) =
              windowOp (a 0) (g 0) (m 0) (h 0) W (f 0) ≫ slotsMap u' :=
            (windowOp_natural _ _ _ _ u' (f 0) (f 0) (by
              have : (slotsMap fun j => u' (sl 0 j)) = 𝟙 _ := (congrArg slotsMap
                (funext fun j => h' _ fun i j' e => hne i j j' e.symm)).trans (slotsMap_id _)
              rw [this]
              exact (Category.comp_id _).trans (Category.id_comp _).symm)).symm
          change slotsMap u ≫ windowOp _ _ _ _ W (f 0) ≫ rest W _ = windowOp _ _ _ _ W _ ≫ rest W _
          rw [e₂, Category.assoc, ← windowOp_slotsMap (a 0) (g 0) (m 0) (h 0) W u₀ h₀,
            ← Category.assoc (windowOp _ _ _ _ _ _), ← windowOp_comp, reassoc_of% (show
              slotsMap u' ≫ windowOp (a 0) (g 0) (m 0) (h 0) W _ = _ from
              (windowOp_natural _ _ _ _ u' _ _ (by
                have : (slotsMap fun j => u' (sl 0 j)) = 𝟙 _ := (congrArg slotsMap
                  (funext fun j => h' _ fun i j' e => hne i j j' e.symm)).trans (slotsMap_id _)
                rw [this]
                exact (Category.comp_id _).trans (Category.id_comp _).symm)).symm),
            ih.map_left W u' _ h']
          exact congrArg₂ (fun x y => windowOp _ _ _ _ W x ≫ rest W y)
            (congrArg (· ≫ f 0) (congrArg slotsMap (funext h₀')))
            (funext fun i => congrArg (· ≫ f i.succ) (congrArg slotsMap (funext (h'' i))))
        map_right := fun W u f hu => by
          obtain ⟨u₀, u', -, e₂, h₀, h₀', h', h''⟩ := hsplit W u hu
          change (windowOp _ _ _ _ W (f 0) ≫ rest W _) ≫ slotsMap u =
            windowOp _ _ _ _ W _ ≫ rest W _
          rw [e₂, Category.assoc, ← Category.assoc (rest W _), ih.map_right W u' _ h',
            hcross W u₀ _ h₀, ← Category.assoc,
            ← windowOp_slotsMap (a 0) (g 0) (m 0) (h 0) W u₀ h₀, ← windowOp_comp]
          exact congrArg₂ (fun x y => windowOp _ _ _ _ W x ≫ rest W y)
            (congrArg (f 0 ≫ ·) (congrArg slotsMap (funext h₀')))
            (funext fun i => congrArg (f i.succ ≫ ·) (congrArg slotsMap (funext (h'' i))))
        natural := fun u f f' h' => windowsOp_natural a g m h u f f' h' }

end Windows

variable {J I : Type*} [Fintype J] (P : J → C) (h : ∀ a, P a ⟶ P a) (d : J → k) (R : I → C)
  {T : J → I → Type*} [∀ a x, Fintype (T a x)] (ι : ∀ a x, T a x → (R x ⟶ P a))
  (p : ∀ a x, T a x → (P a ⟶ R x)) (t : I → k) {g : ℕ}
  (K : ∀ a : Fin g → J, slotsObj (fun i => P (a i)) ⟶ slotsObj fun i => P (a i))

/-- One block of the compression: the operator between the beads and inclusions and the
projections of chosen summands. -/
def compressedBlock (x : Fin g → I) (r : ∀ i, Σ a, T a (x i)) :
    slotsObj (fun i => R (x i)) ⟶ slotsObj fun i => R (x i) :=
  slotsMap (a := fun i => R (x i)) (b := fun i => P (r i).1)
      (fun i => ι (r i).1 (x i) (r i).2 ≫ h (r i).1) ≫
    K (fun i => (r i).1) ≫
      slotsMap (a := fun i => P (r i).1) (b := fun i => R (x i)) fun i => p (r i).1 (x i) (r i).2

/-- **The compression** of an operator family on products of objects `P a` to products of objects
`R x`: the blocks at all summands, weighted with `d`, divided by the weights `t`. -/
def compressedFamily (x : Fin g → I) :
    slotsObj (fun i => R (x i)) ⟶ slotsObj fun i => R (x i) :=
  (∏ i, t (x i))⁻¹ • ∑ r : ∀ i, Σ a, T a (x i), (∏ i, d (r i).1) • compressedBlock P h R ι p K x r

omit K in
/-- **The compressed families**: when the objects `R x` decompose the `P a`, the beads `h` have
scalar diagonal blocks `c` there and `t x ≠ 0` are their weighted sums, operators `K i` on
products of objects `P a` and their compressions have the same weighted sum of traces in every
closed braid with all the slots of the operators in different components. -/
theorem sum_slotTrace_compressedFamily [Fintype I]
    (htot : ∀ a, ∑ x, ∑ i, p a x i ≫ ι a x i = 𝟙 (P a)) (c : ∀ a x, T a x → k)
    (hc : ∀ a x i, ι a x i ≫ h a ≫ p a x i = c a x i • 𝟙 (R x))
    (ht : ∀ x, ∑ a, ∑ i, d a * c a x i = t x) (ht0 : ∀ x, t x ≠ 0)
    (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)
    (htr : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    {r : ℕ} {g : Fin r → ℕ}
    (K : ∀ i (a : Fin (g i) → J), slotsObj (fun j => P (a j)) ⟶ slotsObj fun j => P (a j))
    {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (comp : Fin n → Fin m) (base : Fin m → Fin n)
    (hπ : ∀ s, comp ((strandPerm w).symm s) = comp s) (hbase : ∀ j, comp (base j) = j)
    (hcycle : ∀ s, Equiv.Perm.SameCycle (strandPerm w).symm (base (comp s)) s)
    (slot : ∀ i, Fin (g i) → Fin n)
    (hslot : Function.Injective fun z : Σ i, Fin (g i) => comp (slot z.1 z.2))
    (op : ∀ W : Fin n → C,
      (∀ i, slotsObj (fun j => W (slot i j)) ⟶ slotsObj fun j => W (slot i j)) →
        (slotsObj W ⟶ slotsObj W)) (hop : IsSlotPlacement k slot op) :
    ∑ col : Fin m → J, (∏ j, d (col j)) *
        tr _ (slotsMap (slotBeads (strandPerm w).symm comp base hπ
            fun j => ⟨P (col j), h (col j)⟩) ≫
          slotBraid w (fun s => P (col (comp s))) ≫
            op _ fun i => K i fun j => col (comp (slot i j))) =
      ∑ x : Fin m → I, (∏ j, t (x j)) *
        tr _ (eqToHom (congrArg slotsObj (funext fun s =>
            congrArg (fun j => R (x j)) (hπ s).symm)) ≫
          slotBraid w (fun s => R (x (comp s))) ≫
            op _ fun i =>
              compressedFamily P h d R ι p t (K i) fun j => x (comp (slot i j))) := by
  classical
  let π : Equiv.Perm (Fin n) := (strandPerm w).symm
  -- one object of which all colours are retracts
  let O : J ⊕ I → C := Sum.elim P R
  let Z : C := ⨁ O
  let iP (a : J) : P a ⟶ Z := biproduct.ι O (.inl a)
  let rP (a : J) : Z ⟶ P a := biproduct.π O (.inl a)
  let iR (x : I) : R x ⟶ Z := biproduct.ι O (.inr x)
  let rR (x : I) : Z ⟶ R x := biproduct.π O (.inr x)
  have hP : ∀ a, iP a ≫ rP a = 𝟙 (P a) := fun a => biproduct.ι_π_self O (.inl a)
  have hR : ∀ x, iR x ≫ rR x = 𝟙 (R x) := fun x => biproduct.ι_π_self O (.inr x)
  let B : slotsObj (fun _ : Fin n => Z) ⟶ slotsObj fun _ => Z := slotBraid w fun _ => Z
  let M (y : Fin n → (Z ⟶ Z)) := slotsMap (a := fun _ : Fin n => Z) (b := fun _ => Z) y
  let N (i : Fin r) (y : Fin (g i) → (Z ⟶ Z)) :=
    slotsMap (a := fun _ : Fin (g i) => Z) (b := fun _ => Z) y
  let oz := op fun _ => Z
  have hMM : ∀ y y', M y ≫ M y' = M fun s => y s ≫ y' s := fun y y' => slotsMap_comp _ _
  have hB : ∀ y, B ≫ M y = M (fun s => y (π s)) ≫ B := fun y =>
    slotBraid_naturality w (a := fun _ => Z) (a' := fun _ => Z) y
  -- the marks: the slots of the operator, base slots at the other components
  let mark : Fin m → Fin n := fun j =>
    if hj : ∃ z : Σ i, Fin (g i), comp (slot z.1 z.2) = j then slot hj.choose.1 hj.choose.2
    else base j
  have hm : ∀ j, comp (mark j) = j := fun j => by
    simp only [mark]
    split
    · next hj => exact hj.choose_spec
    · exact hbase j
  have hms : ∀ i j, mark (comp (slot i j)) = slot i j := fun i j => by
    have hj : ∃ z : Σ i, Fin (g i), comp (slot z.1 z.2) = comp (slot i j) := ⟨⟨i, j⟩, rfl⟩
    simp only [mark, dif_pos hj]
    exact congrArg (fun z : Σ i, Fin (g i) => slot z.1 z.2) (hslot (a₂ := ⟨i, j⟩) hj.choose_spec)
  have hmark : ∀ s, π.SameCycle s (mark (comp s)) := fun s =>
    (hcycle s).symm.trans (by simpa only [hm] using hcycle (mark (comp s)))
  let σ (z : Σ i, Fin (g i)) : Fin m := comp (slot z.1 z.2)
  let off : Finset (Fin m) := (Finset.univ.image σ)ᶜ
  have hoff : ∀ i j, comp (slot i j) ∉ off := fun i j h' =>
    Finset.mem_compl.1 h' (Finset.mem_image.2 ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩)
  let Off (a : Fin m → (Z ⟶ Z)) :=
    M (placeBeads comp mark fun j => if j ∈ off then a j else 𝟙 Z)
  have hOffs : ∀ (a : Fin m → (Z ⟶ Z)) i j,
      placeBeads comp mark (fun j => if j ∈ off then a j else 𝟙 Z) (slot i j) = 𝟙 Z :=
    fun a i j => by simp [placeBeads, hoff]
  -- operators at the slots and beads away from them commute
  have hcomm : ∀ y, (∀ i j, y (slot i j) = 𝟙 Z) → ∀ f, oz f ≫ M y = M y ≫ oz f := fun y hy f =>
    hop.natural (W := fun _ => Z) (W' := fun _ => Z) y f f fun i => by
      rw [show (slotsMap fun j => y (slot i j)) = 𝟙 (slotsObj fun _ : Fin (g i) => Z) from
        (congrArg slotsMap (funext (hy i))).trans (slotsMap_id _)]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  -- beads at the marks enter the operators
  have hmr : ∀ a f, oz f ≫ M (placeBeads comp mark a) =
        oz (fun i => f i ≫ N i fun j => a (comp (slot i j))) ≫ Off a ∧
      M (placeBeads comp mark a) ≫ oz f =
        oz (fun i => N i (fun j => a (comp (slot i j))) ≫ f i) ≫ Off a := by
    intro a f
    let u : Fin n → (Z ⟶ Z) := placeBeads comp mark fun j => if j ∈ off then 𝟙 Z else a j
    have hu : ∀ s, (∀ i j, slot i j ≠ s) → u s = 𝟙 Z := fun s hs => by
      by_cases e : mark (comp s) = s
      · have : comp s ∈ off := by
          simp only [off, σ, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨⟨i, j⟩, hi⟩
          exact hs i j (by rw [← hms i j, hi, e])
        simp [u, placeBeads, e, this]
      · simp [u, placeBeads, e]
    have hu' : ∀ i, N i (fun j => u (slot i j)) = N i fun j => a (comp (slot i j)) := fun i =>
      congrArg (N i) (funext fun j => by simp [u, placeBeads, hoff, hms])
    have e₁ : M (placeBeads comp mark a) = M u ≫ Off a := by
      rw [hMM]
      refine congrArg M (funext fun s => ?_)
      by_cases e : mark (comp s) = s <;> by_cases e' : comp s ∈ off <;>
        simp [u, placeBeads, e, e']
    have e₂ : M u ≫ Off a = Off a ≫ M u := by
      rw [hMM, hMM]
      refine congrArg M (funext fun s => ?_)
      by_cases e : mark (comp s) = s <;> by_cases e' : comp s ∈ off <;>
        simp [u, placeBeads, e, e']
    constructor
    · rw [e₁, ← Category.assoc]
      refine congrArg (· ≫ Off a) ((hop.map_right (fun _ => Z) u f hu).trans ?_)
      exact congrArg oz (funext fun i => congrArg (f i ≫ ·) (hu' i))
    · rw [e₁, Category.assoc, ← hcomm _ (hOffs a) f, ← Category.assoc]
      refine congrArg (· ≫ Off a) ((hop.map_left (fun _ => Z) u f hu).trans ?_)
      exact congrArg oz (funext fun i => congrArg (· ≫ f i) (hu' i))
  have hOffc : ∀ a f, oz f ≫ Off a = Off a ≫ oz f := fun a f => hcomm _ (hOffs a) f
  have hOffm : ∀ a b, Off a ≫ Off b = Off fun j => a j ≫ b j := fun a b => by
    rw [hMM]
    refine congrArg M (funext fun s => ?_)
    by_cases e : mark (comp s) = s <;> by_cases e' : comp s ∈ off <;> simp [placeBeads, e, e']
  -- colours with beads as retracts
  let eP (a : J) : Z ⟶ Z := rP a ≫ iP a
  let eR (x : I) : Z ⟶ Z := rR x ≫ iR x
  let hh (a : J) : Z ⟶ Z := rP a ≫ h a ≫ iP a
  have heP : ∀ a, eP a ≫ eP a = eP a := fun a => by simp [eP, reassoc_of% hP]
  have heR : ∀ x, eR x ≫ eR x = eR x := fun x => by simp [eR, reassoc_of% hR]
  have heh : ∀ a, eP a ≫ hh a = hh a ∧ hh a ≫ eP a = hh a := fun a => by
    simp [eP, hh, reassoc_of% hP]
  -- the value at simple colours
  let lift {i : Fin r} (x : Fin (g i) → I)
      (f : slotsObj (fun j => R (x j)) ⟶ slotsObj fun j => R (x j)) :=
    slotsMap (a := fun _ : Fin (g i) => Z) (b := fun j => R (x j)) (fun j => rR (x j)) ≫ f ≫
      slotsMap (a := fun j => R (x j)) (b := fun _ : Fin (g i) => Z) fun j => iR (x j)
  have hlift : ∀ (i : Fin r) (x : Fin (g i) → I) f,
      N i (fun j => eR (x j)) ≫ lift x f = lift x f ∧
      lift x f ≫ N i (fun j => eR (x j)) = lift x f := fun i x f => by
    simp only [lift, N, eR, Category.assoc]
    constructor
    · rw [← Category.assoc, slotsMap_comp]
      exact congrArg (fun y => slotsMap y ≫ _) (funext fun i => by simp [hR])
    · rw [slotsMap_comp]
      exact congrArg (fun y => _ ≫ f ≫ slotsMap y) (funext fun i => by simp [reassoc_of% hR])
  let xs (x : Fin m → I) (i : Fin r) : Fin (g i) → I := fun j => x (comp (slot i j))
  let Φ (x : Fin m → I) : MultilinearMap k
      (fun i : Fin r => slotsObj (fun j => R (xs x i j)) ⟶ slotsObj fun j => R (xs x i j)) k :=
    { toFun := fun f => tr _ (B ≫ oz (fun i => lift (xs x i) (f i)) ≫ Off fun j => eR (x j))
      map_update_add' := fun {inst} f i y z => by
        cases Subsingleton.elim inst (instDecidableEqFin r)
        simp only [Function.apply_update fun i v => lift (xs x i) v]
        simp only [lift, Preadditive.add_comp, Preadditive.comp_add]
        refine (congrArg (fun q => tr _ (B ≫ q ≫ _)) (hop.map_update_add _ _ i _ _)).trans ?_
        simp only [Preadditive.add_comp, Preadditive.comp_add]
        exact map_add _ _ _
      map_update_smul' := fun {inst} f i z y => by
        cases Subsingleton.elim inst (instDecidableEqFin r)
        simp only [Function.apply_update fun i v => lift (xs x i) v]
        simp only [lift, Linear.smul_comp, Linear.comp_smul]
        refine (congrArg (fun q => tr _ (B ≫ q ≫ _)) (hop.map_update_smul _ _ i _ _)).trans ?_
        simp only [Linear.smul_comp, Linear.comp_smul]
        exact map_smul _ _ _ }
  have hright : ∀ (x : Fin m → I) f,
      tr _ (eqToHom (congrArg slotsObj (funext fun s =>
          congrArg (fun j => R (x j)) (hπ s).symm)) ≫
        slotBraid w (fun s => R (x (comp s))) ≫ op (fun s => R (x (comp s))) f) = Φ x f := by
    intro x f
    let G := oz (fun i => lift (xs x i) (f i)) ≫ Off fun j => eR (x j)
    have hG : (G ≫ slotsMap (a := fun _ => Z) (b := fun s => R (x (comp s)))
          fun s => rR (x (comp s))) =
        (slotsMap (a := fun _ => Z) (b := fun s => R (x (comp s))) fun s => rR (x (comp s))) ≫
          op (fun s => R (x (comp s))) f := by
      rw [Category.assoc, slotsMap_comp]
      refine Eq.trans (congrArg (fun y => oz _ ≫ slotsMap y) (funext fun s => ?_))
        (hop.natural (W := fun _ => Z) (W' := fun s => R (x (comp s))) (fun s => rR (x (comp s)))
          _ f fun i => ?_)
      · by_cases e : mark (comp s) = s <;> by_cases e' : comp s ∈ off <;>
          simp [placeBeads, eR, e, e', hR]
      · simp only [lift, xs, Category.assoc, slotsMap_comp]
        refine congrArg (_ ≫ ·) ((congrArg (f i ≫ ·) ?_).trans (Category.comp_id _))
        exact (congrArg slotsMap (funext fun j => hR _)).trans (slotsMap_id _)
    refine (trace_retract (fun X => tr X) (fun f g => htr f g) comp w hπ (fun j => iR (x j))
      (fun j => rR (x j)) (fun j => hR _) G _ hG).trans ?_
    refine (trace_spread_marks π B hB (fun X => tr X) (fun f g => htr f g) comp mark hπ hmark
      (fun j => eR (x j)) (fun j => heR _) G ?_ ?_ fun y hy hym => ?_).trans rfl
    · change M _ ≫ G = G
      simp only [G, ← Category.assoc, (hmr _ _).2]
      rw [Category.assoc, hOffm]
      exact congrArg₂ (fun y z => oz y ≫ Off z) (funext fun i => (hlift i _ (f i)).1)
        (funext fun j => heR _)
    · change G ≫ M _ = G
      simp only [G, Category.assoc]
      rw [show Off (fun j => eR (x j)) ≫ M (placeBeads comp mark fun j => eR (x j)) =
          M (placeBeads comp mark fun j => eR (x j)) ≫ Off fun j => eR (x j) from by
        rw [hMM, hMM]
        refine congrArg M (funext fun s => ?_)
        by_cases e : mark (comp s) = s <;> by_cases e' : comp s ∈ off <;> simp [placeBeads, e, e'],
        ← Category.assoc, (hmr _ _).1, Category.assoc, hOffm]
      exact congrArg₂ (fun y z => oz y ≫ Off z) (funext fun i => (hlift i _ (f i)).2)
        (funext fun j => heR _)
    · have h0 : ∀ i j, y (slot i j) = 𝟙 Z := fun i j => hym _ (by rw [hms])
      simp only [G, Category.assoc]
      rw [← reassoc_of% hcomm y h0]
      refine congrArg (oz _ ≫ ·) ((hMM _ _).trans (Eq.trans ?_ (hMM _ _).symm))
      refine congrArg M (funext fun s => ?_)
      by_cases e : mark (comp s) = s
      · simp [hym s e]
      · simp [placeBeads, e]
  -- the value at pipes
  have hleft : ∀ col : Fin m → J,
      tr _ (slotsMap (slotBeads π comp base hπ fun j => ⟨P (col j), h (col j)⟩) ≫
          slotBraid w (fun s => P (col (comp s))) ≫
            op _ fun i => K i fun j => col (comp (slot i j))) =
        ∑ z : ∀ j, Σ x, T (col j) x, (∏ j ∈ off, c (col j) (z j).1 (z j).2) *
          Φ (fun j => (z j).1) fun i => compressedBlock P h R ι p (K i)
            (fun j => (z (comp (slot i j))).1) fun j =>
              ⟨col (comp (slot i j)), (z (comp (slot i j))).2⟩ := by
    intro col
    let a (i : Fin r) : Fin (g i) → J := fun j => col (comp (slot i j))
    let Kz (i : Fin r) :=
      slotsMap (a := fun _ : Fin (g i) => Z) (b := fun j => P (a i j)) (fun j => rP (a i j)) ≫
        K i (a i) ≫ slotsMap (a := fun j => P (a i j)) (b := fun _ : Fin (g i) => Z)
          fun j => iP (a i j)
    let bead : ∀ s, P (col (comp s)) ⟶ P (col (comp s)) := fun s =>
      if base (comp s) = s then h (col (comp s)) else 𝟙 _
    let G := oz Kz ≫ M (placeBeads comp base fun j => hh (col j))
    let E : Fin n → (Z ⟶ Z) := fun s => eP (col (comp s))
    have hG : (G ≫ slotsMap (a := fun _ => Z) (b := fun s => P (col (comp s)))
          fun s => rP (col (comp s))) =
        (slotsMap (a := fun _ => Z) (b := fun s => P (col (comp s))) fun s => rP (col (comp s))) ≫
          (op (fun s => P (col (comp s))) (fun i => K i (a i)) ≫
            slotsMap (a := fun s => P (col (comp s))) (b := fun s => P (col (comp s))) bead) := by
      rw [Category.assoc, slotsMap_comp, ← Category.assoc _ (op _ _),
        ← hop.natural (W := fun _ => Z) (W' := fun s => P (col (comp s)))
          (fun s => rP (col (comp s))) Kz (fun i => K i (a i)) fun i => ?_, Category.assoc,
        slotsMap_comp]
      · refine congrArg (fun y => oz _ ≫ slotsMap y) (funext fun s => ?_)
        by_cases e : base (comp s) = s <;> simp [placeBeads, bead, hh, e, hP]
      · simp only [Kz, Category.assoc, slotsMap_comp]
        refine congrArg (_ ≫ ·) ((congrArg (K i (a i) ≫ ·) ?_).trans (Category.comp_id _))
        exact (congrArg slotsMap (funext fun j => hP _)).trans (slotsMap_id _)
    have hb : slotsMap (slotBeads π comp base hπ fun j => ⟨P (col j), h (col j)⟩) =
        slotsMap (a := fun s => P (col (comp s))) (b := fun s => P (col (comp s))) bead ≫
          eqToHom (congrArg slotsObj (funext fun s =>
            congrArg (fun j => P (col j)) (hπ s).symm)) := by
      rw [← slotsMap_eqToHom fun s => congrArg (fun j => P (col j)) (hπ s).symm, slotsMap_comp]
      rfl
    rw [hb, Category.assoc, htr, Category.assoc, Category.assoc]
    refine ((trace_retract (fun X => tr X) (fun f g => htr f g) comp w hπ (fun j => iP (col j))
      (fun j => rP (col j)) (fun j => hP _) G _ hG)).trans ?_
    -- the beads to the marks, then the idempotents off the other slots
    let H := M (placeBeads comp mark fun j => hh (col j)) ≫ oz Kz
    have hKe : ∀ i, Kz i ≫ N i (fun j => eP (a i j)) = Kz i := fun i => by
      simp only [Kz, N, Category.assoc, slotsMap_comp]
      exact congrArg (fun y => _ ≫ K i (a i) ≫ slotsMap y)
        (funext fun i => by simp [eP, reassoc_of% hP])
    have hHe : H ≫ M (placeBeads comp mark fun j => eP (col j)) = H := by
      simp only [H, Category.assoc, (hmr _ _).1]
      rw [show (fun i => Kz i ≫ N i fun j => eP (col (comp (slot i j)))) = Kz from funext hKe,
        hOffc, ← Category.assoc, hMM]
      refine congrArg (· ≫ oz Kz) (congrArg M (funext fun s => ?_))
      by_cases e : mark (comp s) = s <;> by_cases e' : comp s ∈ off <;>
        simp [placeBeads, e, e', (heh _).2]
    have hG1 : tr _ (B ≫ G ≫ M E) = tr _ (B ≫ H) := by
      have e₁ : G ≫ M E = (oz Kz ≫ M E) ≫ M (placeBeads comp base fun j => hh (col j)) := by
        simp only [G, Category.assoc, hMM]
        refine congrArg (fun y => oz Kz ≫ M y) (funext fun s => ?_)
        by_cases e : base (comp s) = s <;> simp [placeBeads, E, e, (heh _).1, (heh _).2]
      rw [e₁, trace_move_marks π B hB (fun X => tr X) (fun f g => htr f g) comp mark hπ hmark hm
        base hbase _ (fun j => hh (col j)) fun j s hs hne => ?_]
      · rw [← Category.assoc (M (placeBeads comp mark _))]
        refine trace_spread_marks π B hB (fun X => tr X) (fun f g => htr f g) comp mark hπ hmark
          (fun j => eP (col j)) (fun j => heP _) H ?_ hHe fun y hy hym => ?_
        · change M _ ≫ H = H
          simp only [H, ← Category.assoc, hMM]
          refine congrArg (· ≫ oz Kz) (congrArg M (funext fun s => ?_))
          by_cases e : mark (comp s) = s <;> simp [placeBeads, e, (heh _).1]
        · simp only [H, Category.assoc]
          rw [hcomm y fun i j => hym _ (by rw [hms]), ← Category.assoc, ← Category.assoc, hMM, hMM]
          refine congrArg (· ≫ oz Kz) (congrArg M (funext fun s => ?_))
          by_cases e : mark (comp s) = s
          · simp [hym s e]
          · simp [placeBeads, e]
      · rw [Category.assoc, hMM, ← Category.assoc, ← hcomm _ ?_, Category.assoc, hMM]
        · refine congrArg (fun y => oz Kz ≫ M y) (funext fun r => ?_)
          by_cases e : r = s
          · subst e; simp [E, hs, (heh _).1, (heh _).2]
          · simp [e]
        · intro i j
          rw [Function.update_of_ne fun e => hne (by rw [← hs, ← e, hms])]
    refine hG1.trans ?_
    -- the decompositions at the marks
    let q : ∀ j, (Σ x, T (col j) x) → (Z ⟶ Z) :=
      fun j z => rP (col j) ≫ p _ z.1 z.2 ≫ iR z.1
    let q' : ∀ j, (Σ x, T (col j) x) → (Z ⟶ Z) :=
      fun j z => rR z.1 ≫ ι _ z.1 z.2 ≫ iP (col j)
    have he : (fun j => eP (col j)) = fun j => ∑ z, q j z ≫ q' j z := funext fun j => by
      rw [Fintype.sum_sigma]
      have : ∀ x i, q j ⟨x, i⟩ ≫ q' j ⟨x, i⟩ = rP (col j) ≫ (p _ x i ≫ ι _ x i) ≫ iP (col j) :=
        fun x i => by simp [q, q', reassoc_of% hR]
      simp only [this, ← Preadditive.comp_sum, ← Preadditive.sum_comp, htot, Category.id_comp, eP]
    have hexp : M (placeBeads comp mark fun j => eP (col j)) =
        ∑ r : ∀ j, Σ x, T (col j) x,
          M (placeBeads comp mark fun j => q j (r j) ≫ q' j (r j)) := by
      rw [he]
      exact (markMap comp mark k hm).map_sum fun j z => q j z ≫ q' j z
    conv_lhs => rw [← hHe, hexp, Preadditive.comp_sum, Preadditive.comp_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e₂ : M (placeBeads comp mark fun j => q j (z j) ≫ q' j (z j)) =
        M (placeBeads comp mark fun j => q j (z j)) ≫
          M (placeBeads comp mark fun j => q' j (z j)) := by
      rw [hMM]
      refine congrArg M (funext fun s => ?_)
      by_cases e : mark (comp s) = s <;> simp [placeBeads, e]
    rw [e₂, ← Category.assoc H, trace_move_marks π B hB (fun X => tr X) (fun f g => htr f g) comp
      mark hπ hmark hm mark hm _ (fun j => q' j (z j)) fun j s hs hne => ?_]
    swap
    · let δ : Fin n → (Z ⟶ Z) := Function.update (fun _ => 𝟙 Z) s (q' j (z j))
      have h0 : ∀ i j, δ (slot i j) = 𝟙 Z := fun i j =>
        Function.update_of_ne (fun e => hne (by rw [← hs, ← e, hms])) _ _
      have hp : ∀ b, M (placeBeads comp mark b) ≫ M δ = M δ ≫ M (placeBeads comp mark b) :=
        fun b => by
        rw [hMM, hMM]
        refine congrArg M (funext fun t => ?_)
        by_cases e : t = s
        · subst e; simp [placeBeads, hs, hne]
        · simp [δ, e]
      change ((M _ ≫ oz Kz) ≫ M _) ≫ M δ = M δ ≫ (M _ ≫ oz Kz) ≫ M _
      rw [Category.assoc, hp, Category.assoc, ← Category.assoc (oz Kz), hcomm δ h0, Category.assoc,
        ← Category.assoc _ (M δ), hp, Category.assoc, Category.assoc]
    let x : Fin m → I := fun j => (z j).1
    have e₃ : M (placeBeads comp mark fun j => q' j (z j)) ≫ H ≫
          M (placeBeads comp mark fun j => q j (z j)) =
        oz (fun i => N i (fun j => q' _ (z (comp (slot i j))) ≫ hh (a i j)) ≫ Kz i ≫
            N i fun j => q _ (z (comp (slot i j)))) ≫
          Off fun j => (q' j (z j) ≫ hh (col j)) ≫ q j (z j) := by
      simp only [H]
      rw [← Category.assoc, ← Category.assoc (M (placeBeads comp mark _)), hMM]
      have : (fun s => placeBeads comp mark (fun j => q' j (z j)) s ≫
          placeBeads comp mark (fun j => hh (col j)) s) =
          placeBeads comp mark fun j => q' j (z j) ≫ hh (col j) := funext fun s => by
        by_cases e : mark (comp s) = s <;> simp [placeBeads, e]
      rw [this, Category.assoc, (hmr _ _).1, ← Category.assoc, (hmr _ _).2, Category.assoc, hOffm]
    rw [e₃]
    have hf : (fun i => N i (fun j => q' _ (z (comp (slot i j))) ≫ hh (a i j)) ≫ Kz i ≫
          N i fun j => q _ (z (comp (slot i j)))) =
        fun i => lift (xs x i) (compressedBlock P h R ι p (K i) (xs x i) fun j =>
          ⟨col (comp (slot i j)), (z (comp (slot i j))).2⟩) := funext fun i => by
      simp only [N, Kz, lift, compressedBlock, q, q', hh, a, x, xs, Category.assoc]
      simp only [← Category.assoc, slotsMap_comp]
      simp only [Category.assoc]
      refine congrArg₂ (fun y y' => slotsMap y ≫ K i _ ≫ slotsMap y') (funext fun j => ?_)
        (funext fun j => ?_) <;> simp [hP, reassoc_of% hP]
    rw [hf]
    have hblock : (fun j => (q' j (z j) ≫ hh (col j)) ≫ q j (z j)) =
        fun j => c (col j) (x j) (z j).2 • eR (x j) := funext fun j => by
      simp [q, q', hh, eR, x, reassoc_of% hP, reassoc_of% hc (col j) (z j).1 (z j).2]
    rw [hblock]
    have hsm : Off (fun j => c (col j) (x j) (z j).2 • eR (x j)) =
        (∏ j ∈ off, c (col j) (x j) (z j).2) • Off fun j => eR (x j) := by
      have h := (markMap comp mark k hm).map_smul_univ
        (fun j => if j ∈ off then c (col j) (x j) (z j).2 else 1)
        (fun j => if j ∈ off then eR (x j) else 𝟙 Z)
      rw [Finset.prod_ite_mem, Finset.univ_inter] at h
      refine Eq.trans ?_ h
      exact congrArg (fun b => M (placeBeads comp mark b)) (funext fun j => by
        by_cases e : j ∈ off <;> simp [e])
    rw [hsm, Linear.comp_smul, Linear.comp_smul, map_smul, smul_eq_mul]
    rfl
  -- the two sums
  simp only [hright]
  rw [Finset.sum_congr rfl fun col _ => congrArg (_ * ·) (hleft col)]
  simp only [Finset.mul_sum]
  let e : (Σ col : Fin m → J, ∀ j, Σ x, T (col j) x) ≃
      (Σ x : Fin m → I, ∀ j, Σ a, T a (x j)) :=
    { toFun := fun z => ⟨fun j => (z.2 j).1, fun j => ⟨z.1 j, (z.2 j).2⟩⟩
      invFun := fun z => ⟨fun j => (z.2 j).1, fun j => ⟨z.1 j, (z.2 j).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let val (z : Σ x : Fin m → I, ∀ j, Σ a, T a (x j)) : k :=
    (∏ j, d (z.2 j).1) * ((∏ j ∈ off, c (z.2 j).1 (z.1 j) (z.2 j).2) *
      Φ z.1 fun i => compressedBlock P h R ι p (K i) (xs z.1 i) fun j => z.2 (comp (slot i j)))
  refine ((Fintype.sum_sigma fun z => val (e z)).symm.trans (e.sum_comp val)).trans
    ((Fintype.sum_sigma val).trans (Finset.sum_congr rfl fun x _ => ?_))
  simp only [val]
  let G (v : ∀ y : Σ i, Fin (g i), Σ a, T a (x (σ y))) : k :=
    (∏ y, d (v y).1) * Φ x fun i => compressedBlock P h R ι p (K i) (xs x i) fun j => v ⟨i, j⟩
  have hd : ∀ f : Fin m → k, ∏ j, f j = (∏ j ∈ off, f j) * ∏ y, f (σ y) := fun f => by
    rw [← Finset.prod_image (f := f) (g := σ) hslot.injOn]
    exact (Finset.prod_compl_mul_prod _ f).symm
  -- the compressions, expanded
  have hF : Φ x (fun i => compressedFamily P h d R ι p t (K i) (xs x i)) =
      (∏ y, t (x (σ y)))⁻¹ * ∑ v : ∀ y : Σ i, Fin (g i), Σ a, T a (x (σ y)), G v := by
    simp only [compressedFamily]
    rw [(Φ x).map_smul_univ (fun i => (∏ j, t (xs x i j))⁻¹), (Φ x).map_sum, smul_eq_mul,
      Finset.prod_inv_distrib, Fintype.prod_sigma]
    refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.piCurry fun i (j : Fin (g i)) =>
      Σ a, T a (x (comp (slot i j)))).symm _ _ fun v => ?_)
    rw [(Φ x).map_smul_univ (fun i => ∏ j, d (v i j).1), smul_eq_mul]
    simp only [G, Fintype.prod_sigma]
    rfl
  calc
    _ = ∑ z : ∀ j, Σ a, T a (x j), (∏ j ∈ off, d (z j).1 * c (z j).1 (x j) (z j).2) *
          G (fun y => z (σ y)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hd fun j => d (z j).1, Finset.prod_mul_distrib]
      simp only [G, σ]
      ring
    _ = (∏ j ∈ off, ∑ z : Σ a, T a (x j), d z.1 * c z.1 (x j) z.2) * ∑ v, G v :=
      sum_prod_compl_mul_restrict (S := fun j => Σ a, T a (x j)) σ hslot
        (fun j z => d z.1 * c z.1 (x j) z.2) G
    _ = _ := by
      have h0 : ∏ y, t (x (σ y)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ht0 _
      have ht' : ∀ j, ∑ z : Σ a, T a (x j), d z.1 * c z.1 (x j) z.2 = t (x j) := fun j => by
        rw [Fintype.sum_sigma]
        exact ht (x j)
      simp only [xs] at hF
      simp only [ht', hd fun j => t (x j), hF]
      field_simp

section Pipes

open DefectTQFT DefectTQFT.SpecialOrbifoldDatum TensorCat CategoryTheory.Semisimple
open ReshetikhinTuraev (surgeryFactor)

universe w₀ v₀ u₀

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w₀} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **Pipe operators as families on simple objects**: for objects `R x` with the classes `σ x`
that decompose the pipes by inclusions `ι` and projections `p`, the weighted traces in `C` of
operators on pipes at slots in different components, with the beads of the weight, sum to
`(tr ψ⁴) ^ (m + 1)` times the traces in `C_A` of their compressions. -/
theorem sum_weightEndo_eq_sum_compressedFamily (hC : IsPremodular k θ) (hD : D.IsSimple)
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (P : TensorCat.SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ P a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ P a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f)
    {I : Type*} [Fintype I] (σ : I ≃ TensorCat.SimpleClass D.CrossingObject)
    (R : I → D.CrossingObject)
    (e : ∀ x, R x ≅ (σ x).out) {T : TensorCat.SimpleClass C → I → Type*} [∀ a x, Fintype (T a x)]
    (ι : ∀ a x, T a x → (R x ⟶ P a)) (p : ∀ a x, T a x → (P a ⟶ R x))
    (htot : ∀ a, ∑ x, ∑ i, p a x i ≫ ι a x i = 𝟙 (P a))
    {r : ℕ} {g : Fin r → ℕ}
    (K : ∀ i (a : Fin (g i) → TensorCat.SimpleClass C),
      slotsObj (fun j => P (a j)) ⟶ slotsObj fun j => P (a j))
    {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (comp : Fin n → Fin m) (base : Fin m → Fin n)
    (hπ : ∀ s, comp ((strandPerm w).symm s) = comp s) (hbase : ∀ j, comp (base j) = j)
    (hcycle : ∀ s, Equiv.Perm.SameCycle (strandPerm w).symm (base (comp s)) s)
    (slot : ∀ i, Fin (g i) → Fin n)
    (hslot : Function.Injective fun z : Σ i, Fin (g i) => comp (slot z.1 z.2))
    (op : ∀ W : Fin n → D.CrossingObject,
      (∀ i, slotsObj (fun j => W (slot i j)) ⟶ slotsObj fun j => W (slot i j)) →
        (slotsObj W ⟶ slotsObj W)) (hop : IsSlotPlacement k slot op) :
    ∑ col : Fin m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
        endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm comp base hπ
            fun j => ⟨P (col j), weightEndo (φ (col j))⟩) ≫
          slotBraid w (fun s => P (col (comp s))) ≫
            op (fun s => P (col (comp s))) fun i => K i fun j => col (comp (slot i j))).1 ≫
          (slotsObj fun s => P (col (comp s))).weightSq)) =
      endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) ^ (m + 1) *
        ∑ x : Fin m → I, (∏ j, ribbonScalarDim k (orbifoldTwist D) (R (x j))) *
          endScalar k (ribbonTrace (orbifoldTwist D)
            (eqToHom (congrArg slotsObj (funext fun s =>
                congrArg (fun j => R (x j)) (hπ s).symm)) ≫
              slotBraid w (fun s => R (x (comp s))) ≫
                op _ fun i => compressedFamily P (fun a => weightEndo (φ a))
                  (fun a => ribbonScalarDim k θ a.out) R ι p
                  (fun x => endScalar k (ribbonTrace θ
                      (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
                    ribbonScalarDim k (orbifoldTwist D) (R x))
                  (K i) fun j => x (comp (slot i j)))) := by
  classical
  have := isFusion_crossingObject D hD
  have := (CrossingObject.hasFiniteBiproducts_and_isIdempotentComplete (D := D)).1
  have := hC.1
  have := (CrossingObject.isFiniteAbelian D).toIsLocallyFinite
  have := fun X Y : D.CrossingObject => IsLocallyFinite.finite_hom (k := k) X Y
  have : HasKernels D.CrossingObject := by
    obtain ⟨a', ha'⟩ := IsLocallyFinite.abelian (k := k) (C := D.CrossingObject)
    rw [← ha']
    exact a'.has_kernels
  let t₀ := endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))
  let d (x : I) := ribbonScalarDim k (orbifoldTwist D) (R x)
  have hAC : ∀ (X : D.CrossingObject) (f : X ⟶ X),
      endScalar k (ribbonTrace θ (f.1 ≫ X.weightSq)) =
        t₀ * endScalar k (ribbonTrace (orbifoldTwist D) f) := fun X f => by
    rw [← smul_ribbonTrace_psi_eq hD f, endScalar_smul TensorCat.IsFusion.unit_end, mul_comm]
  have hdim : ∀ x, ribbonScalarDim k (orbifoldTwist D) (σ x).out = d x := fun x =>
    ribbonScalarDim_eq_of_iso k _ (e x).symm
  have hR : ∀ x, Function.Bijective (algebraMap k (End (R x))) := fun x =>
    bijective_algebraMap_end_of_iso (IsLocallyFinite.bijective_algebraMap_end k (σ x).out)
      (e x).symm
  let c (a : TensorCat.SimpleClass C) (x : I) (i : T a x) : k :=
    endScalar k (ι a x i ≫ weightEndo (φ a) ≫ p a x i)
  -- the blocks of the weight at one class sum to its weighted trace
  have ht : ∀ y, ∑ a, ∑ i, ribbonScalarDim k θ a.out * c a y i = t₀ * d y := by
    intro y
    let Tr (A : D.CrossingObject) : (A ⟶ A) →ₗ[k] k :=
      { toFun := fun f => LinearMap.trace k (R y ⟶ A) (Linear.rightComp k (R y) f)
        map_add' := fun f g => by
          rw [← map_add]
          exact congrArg _ (LinearMap.ext fun u => Preadditive.comp_add _ _ _ u f g)
        map_smul' := fun z f => by
          rw [RingHom.id_apply, ← map_smul]
          exact congrArg _ (LinearMap.ext fun u => Linear.comp_smul _ _ _ u z f) }
    have hcyc : ∀ A B (f : A ⟶ B) (g : B ⟶ A), Tr A (f ≫ g) = Tr B (g ≫ f) := fun A B f g => by
      have h₁ : Linear.rightComp k (R y) (f ≫ g) =
          Linear.rightComp k (R y) g ∘ₗ Linear.rightComp k (R y) f :=
        LinearMap.ext fun u => (Category.assoc u f g).symm
      have h₂ : Linear.rightComp k (R y) (g ≫ f) =
          Linear.rightComp k (R y) f ∘ₗ Linear.rightComp k (R y) g :=
        LinearMap.ext fun u => (Category.assoc u g f).symm
      change LinearMap.trace k _ _ = LinearMap.trace k _ _
      rw [h₁, h₂]
      exact LinearMap.trace_comp_comm' _ _
    have hone : ∀ (A : D.CrossingObject) (x : TensorCat.SimpleClass D.CrossingObject), (A ≅ x.out) →
        Tr A (𝟙 A) = if x = σ y then 1 else 0 := by
      intro A x eA
      have h1 : Tr A (𝟙 A) = (Module.finrank k (R y ⟶ A) : k) := by
        change LinearMap.trace k _ (Linear.rightComp k (R y) (𝟙 A)) = _
        rw [show Linear.rightComp k (R y) (𝟙 A) = LinearMap.id from
          LinearMap.ext fun u => Category.comp_id u, LinearMap.trace_id]
      rw [h1, (Linear.homCongr k (e y) eA).finrank_eq]
      split_ifs with hx
      · subst hx
        rw [(bijective_algebraMap_end_iff_finrank _).1
          (IsLocallyFinite.bijective_algebraMap_end k _), Nat.cast_one]
      · have : Subsingleton ((σ y).out ⟶ x.out) :=
          ⟨fun f g => by
            rw [TensorCat.SimpleClass.homOrthogonal_out.eq_zero (Ne.symm hx) f,
              TensorCat.SimpleClass.homOrthogonal_out.eq_zero (Ne.symm hx) g]⟩
        rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    have key := sum_dim_smul_eq_sum_weight_smul hC P φ hφ Tr hcyc
    simp only [smul_eq_mul, hone _ _ (Iso.refl _), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at key
    have hw : endScalar k (ribbonTrace θ (σ y).out.weightSq) = t₀ * d y := by
      rw [← hdim, ← Category.id_comp (σ y).out.weightSq, ← CrossingObject.id_fst, hAC]
      rfl
    rw [← hw, ← key]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
    refine congrArg (_ * ·) ?_
    conv_rhs => rw [← Category.comp_id (weightEndo (φ a)), ← htot a, Preadditive.comp_sum, map_sum]
    rw [Finset.sum_eq_single y]
    · rw [Preadditive.comp_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Category.assoc, hcyc, ← endScalar_smul_id_eq (hR y) (_ ≫ _), map_smul, smul_eq_mul,
        hone _ _ (e y), if_pos rfl, mul_one]
    · intro x _ hx
      rw [Preadditive.comp_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Category.assoc, hcyc, ← endScalar_smul_id_eq (hR x) (_ ≫ _), map_smul, smul_eq_mul,
        hone _ _ (e x), if_neg fun h' => hx (σ.injective h'), mul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  let trA (X : D.CrossingObject) : (X ⟶ X) →ₗ[k] k :=
    { toFun := fun f => endScalar k (ribbonTrace (orbifoldTwist D) f)
      map_add' := fun f g => by
        rw [TensorCat.ribbonTrace_add, endScalar_add TensorCat.IsFusion.unit_end]
      map_smul' := fun z f => by
        rw [TensorCat.ribbonTrace_smul, endScalar_smul TensorCat.IsFusion.unit_end]
        rfl }
  have core := sum_slotTrace_compressedFamily P (fun a => weightEndo (φ a))
    (fun a => ribbonScalarDim k θ a.out) R ι p (fun x => t₀ * d x) htot c
    (fun a x i => (endScalar_smul_id_eq (hR x) _).symm) ht
    (fun x => mul_ne_zero hD.endScalar_psi_ne_zero
      (by rw [← hdim]; exact ribbonScalarDim_ne_zero k _ _))
    trA (fun f g => congrArg (endScalar k) (TensorCat.ribbonTrace_comm (orbifoldTwist D) f g))
    K w comp base hπ hbase hcycle slot hslot op hop
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_assoc, ← Finset.mul_sum] at core
  simp only [hAC, mul_left_comm _ t₀, ← Finset.mul_sum]
  rw [pow_succ', mul_assoc]
  exact congrArg (t₀ * ·) core

/-- **The families on the duals of the simple objects**: every operator family on products of
pipes gives one on products of duals of simple objects of `C_A` with the same surgery sums, for
any number of operators at slots in different components. -/
theorem exists_simpleFamily_of_pipeOperator (hC : IsModular k θ) (hD : D.IsSimple) {ρ : k}
    (hg : gaussSum k (orbifoldTwist D) (-1) *
      (((D.phi ^ 4 : kˣ) : k) *
        endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom))) =
      gaussSum k θ (-1))
    [Fintype (TensorCat.SimpleClass C)] [Fintype (TensorCat.SimpleClass D.CrossingObject)]
    (P : TensorCat.SimpleClass C → D.CrossingObject)
    (φ : ∀ a (X : D.CrossingObject), (X ⟶ P a) ≃ₗ[k] (X.X ⟶ a.out))
    (hφ : ∀ a (X Y : D.CrossingObject) (u : X ⟶ Y) (f : Y ⟶ P a),
      φ a X (u ≫ f) = u.1 ≫ φ a Y f) :
    ∃ F : ∀ {g : ℕ},
        (∀ a : Fin g → TensorCat.SimpleClass C,
          slotsObj (fun j => P (a j)) ⟶ slotsObj fun j => P (a j)) →
        ∀ x : Fin g → TensorCat.SimpleClass D.CrossingObject,
          slotsObj (fun j => ((x j).outᘁ : D.CrossingObject)) ⟶
            slotsObj fun j => ((x j).outᘁ : D.CrossingObject),
      ∀ {r : ℕ} {g : Fin r → ℕ} (K : ∀ i (a : Fin (g i) → TensorCat.SimpleClass C),
          slotsObj (fun j => P (a j)) ⟶ slotsObj fun j => P (a j))
        {n m : ℕ} (w : List (Fin (n - 1) × Bool)) (comp : Fin n → Fin m) (base : Fin m → Fin n)
        (hπ : ∀ s, comp ((strandPerm w).symm s) = comp s), (∀ j, comp (base j) = j) →
        (∀ s, Equiv.Perm.SameCycle (strandPerm w).symm (base (comp s)) s) →
      ∀ (slot : ∀ i, Fin (g i) → Fin n),
        (Function.Injective fun z : Σ i, Fin (g i) => comp (slot z.1 z.2)) →
      ∀ (op : ∀ W : Fin n → D.CrossingObject,
          (∀ i, slotsObj (fun j => W (slot i j)) ⟶ slotsObj fun j => W (slot i j)) →
            (slotsObj W ⟶ slotsObj W)), IsSlotPlacement k slot op → ∀ σ : ℤ,
        surgeryFactor k (orbifoldTwist D) (D.sqrtDim ρ) σ m *
          ∑ x : Fin m → TensorCat.SimpleClass D.CrossingObject,
            (∏ j, ribbonScalarDim k (orbifoldTwist D) (x j).out) *
              endScalar k (ribbonTrace (orbifoldTwist D)
                (eqToHom (congrArg slotsObj (funext fun s =>
                    congrArg (fun j => ((x j).outᘁ : D.CrossingObject)) (hπ s).symm)) ≫
                  slotBraid w (fun s => ((x (comp s)).outᘁ : D.CrossingObject)) ≫
                  op _ fun i => F (K i) fun j => x (comp (slot i j)))) =
          ((D.phi ^ 4 : kˣ) : k) ^ (m + 1) * (surgeryFactor k θ ρ σ m *
            ∑ col : Fin m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
              endScalar k (ribbonTrace θ ((slotsMap (slotBeads (strandPerm w).symm comp base hπ
                  fun j => ⟨P (col j), weightEndo (φ (col j))⟩) ≫
                slotBraid w (fun s => P (col (comp s))) ≫
                  op (fun s => P (col (comp s))) fun i =>
                    K i fun j => col (comp (slot i j))).1 ≫
                (slotsObj fun s => P (col (comp s))).weightSq))) := by
  classical
  have := isFusion_crossingObject D hD
  have := (CrossingObject.isFiniteAbelian D).toIsLocallyFinite
  have := CrossingObject.isSemisimple D
  let σd : TensorCat.SimpleClass D.CrossingObject ≃ TensorCat.SimpleClass D.CrossingObject :=
    (TensorCat.SimpleClass.dual_involutive k (C := D.CrossingObject)).toPerm
  let e (x : TensorCat.SimpleClass D.CrossingObject) : (x.outᘁ : D.CrossingObject) ≅ (σd x).out :=
    (TensorCat.SimpleClass.nonempty_dual_out_iso k x (x.outᘁ : D.CrossingObject)).some.symm
  let dec (a : TensorCat.SimpleClass C) :=
    (nonempty_decomposition_out k (P a) :
      Nonempty (Decomposition (fun x : TensorCat.SimpleClass D.CrossingObject => x.out) (P a))).some
  refine ⟨fun {g} K => compressedFamily P (fun a => weightEndo (φ a))
    (fun a => ribbonScalarDim k θ a.out) (fun x => (x.outᘁ : D.CrossingObject))
    (T := fun a x => {j : Fin (dec a).n // (dec a).idx j = σd x})
    (fun a x i => (e x).hom ≫ (dec a).incl (σd x) i)
    (fun a x i => (dec a).proj (σd x) i ≫ (e x).inv)
    (fun x => endScalar k (ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) *
      ribbonScalarDim k (orbifoldTwist D) (x.outᘁ : D.CrossingObject)) K,
    fun K n m w comp base hπ hbase hcycle slot hslot op hop σ => ?_⟩
  have key := sum_weightEndo_eq_sum_compressedFamily hC.1 hD P φ hφ σd
    (fun x => (x.outᘁ : D.CrossingObject)) e
    (T := fun a x => {j : Fin (dec a).n // (dec a).idx j = σd x})
    (fun a x i => (e x).hom ≫ (dec a).incl (σd x) i)
    (fun a x i => (dec a).proj (σd x) i ≫ (e x).inv)
    (fun a => by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact (σd.sum_comp fun y => ∑ i, (dec a).proj y i ≫ (dec a).incl y i).trans
        (dec a).sum_proj_incl)
    K w comp base hπ hbase hcycle slot hslot op hop
  have hd : ∀ x : TensorCat.SimpleClass D.CrossingObject,
      ribbonScalarDim k (orbifoldTwist D) (x.outᘁ : D.CrossingObject) =
        ribbonScalarDim k (orbifoldTwist D) x.out := fun x => by
    rw [ribbonScalarDim_eq_of_iso k _ (e x)]
    exact congrArg (endScalar k) ((isRibbon_orbifoldTwist D hD).ribbonDim_dual_out k x)
  simp only [hd] at key ⊢
  have hgne : gaussSum k θ (-1) ≠ 0 := fun h => by
    have := hC.gaussSum_mul_gaussSum k
    rw [h, mul_zero] at this
    exact (hC.isUnit_premodularDim k).ne_zero this.symm
  rw [sqrtDim, surgeryFactor_div (mul_ne_zero (Units.ne_zero _) hD.endScalar_psi_ne_zero) hgne hg
    σ m, mul_pow, key]
  ring

end Pipes

end FieldTheoryResults.Orbifold

end
