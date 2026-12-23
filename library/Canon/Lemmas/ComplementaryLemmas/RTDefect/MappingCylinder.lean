/-
The mapping cylinders of the symmetries of a decorated sphere on the states of this sphere.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.FurtherTheory.RTDefect.RegionDuals
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Mapping cylinders on the states of a sphere

A map `f` of a decorated sphere to itself has a mapping cylinder `H_f`: the cylinder over the
sphere, whose lines are a ribbon braid.  This braid moves the punctures of the sphere by a braid `β`
and turns the strands there.  The theory takes the cylinder to an operator `Z(H_f)` on the states.
With its lower row bent up a state is a morphism from the unit to the product of the objects on the
equator, and on this product the ribbon braid acts by the turns and by the braidings of different
objects, `Anyon.braidMor`.

A state is invariant in the sense of `DefectTQFT.RTDefect.PointLabel.IsInvariant`, where all strands
end in one object, if and only if these operators fix it.

## Main definitions and results

* `DefectTQFT.RTDefect.MappingCylinder.equatorEquiv`: states as morphisms from the unit to the
  product of the objects on the equator.
* `DefectTQFT.RTDefect.MappingCylinder.cylinderMap`: the operator of the mapping cylinder of a
  symmetry.
* `DefectTQFT.RTDefect.MappingCylinder.isInvariant_iff`: the invariant states are those that the
  operators of all mapping cylinders fix.
* `DefectTQFT.RTDefect.MappingCylinder.nonempty_leftRigidCategory`: the duals that bend the lower
  row exist.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect.MappingCylinder

section Rows

variable {ι : Type w}

/-- A row with the entries `i` and `i + 1` exchanged. -/
def swapRow : ∀ {n : ℕ}, Fin n → (Fin (n + 1) → ι) → (Fin (n + 1) → ι)
  | 0, i, _ => i.elim0
  | n + 1, i, s =>
    Fin.cases (motive := fun _ => Fin (n + 2) → ι)
      (Fin.cons (s 1) (Fin.cons (s 0) fun j => s j.succ.succ))
      (fun i => Fin.cons (s 0) (swapRow i fun j => s j.succ)) i

/-- The entries of a row after an exchange. -/
theorem swapRow_adjSwap : ∀ {n : ℕ} (i : Fin n) (s : Fin (n + 1) → ι) (j : Fin (n + 1)),
    swapRow i s (BraidGroup.adjSwap (n + 1) i j) = s j
  | 0, i, _, _ => i.elim0
  | n + 1, i, s, j => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact congrArg (swapRow 0 s) (Equiv.swap_apply_left _ _)
      | succ j =>
        induction j using Fin.cases with
        | zero => exact congrArg (swapRow 0 s) (Equiv.swap_apply_right _ _)
        | succ j =>
          exact congrArg (swapRow 0 s) (Equiv.swap_apply_of_ne_of_ne
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        exact congrArg (swapRow i.succ s) (Equiv.swap_apply_of_ne_of_ne
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))
      | succ j =>
        have h : BraidGroup.adjSwap (n + 2) i.succ j.succ =
            (BraidGroup.adjSwap (n + 1) i j).succ := by
          simp only [BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
          split_ifs <;> simp_all
        exact (congrArg (swapRow i.succ s) h).trans (swapRow_adjSwap i (fun j => s j.succ) j)

/-- The exchange of two entries of a row is that of two entries of its list. -/
theorem swapAt_ofFn {B : Type u} (W : ι → B) : ∀ {n : ℕ} (i : Fin n) (s : Fin (n + 1) → ι),
    Anyon.swapAt i.val (List.ofFn fun j => W (s j)) = List.ofFn fun j => W (swapRow i s j)
  | 0, i, _ => i.elim0
  | n + 1, i, s => by
    induction i using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := fun j => W (swapRow 0 s j)),
        List.ofFn_succ (f := fun j : Fin (n + 1) => W (swapRow 0 s j.succ))]
      rfl
    | succ i =>
      rw [List.ofFn_succ, List.ofFn_succ (f := fun j => W (swapRow i.succ s j))]
      exact congrArg (W (s 0) :: ·) (swapAt_ofFn W i fun j => s j.succ)

/-- The row of all ends if the lower row `X` is bent up to the left of the upper row `Y`.  The
entries `false` mark the ends that come from the lower row. -/
def bentRow : ∀ {n m N : ℕ}, n + m = N → (Fin n → ι) → (Fin m → Bool × ι) → Fin N → Bool × ι
  | 0, _, _, _, _, Y => fun i => Y (i.cast (by omega))
  | _ + 1, _, _, _, X, Y => bentRow (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y)

/-- The ends of the upper row come last. -/
theorem bentRow_upper : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι)
    (i : Fin m) (j : Fin N) (_ : j.val = n + i.val), bentRow h X Y j = Y i
  | 0, _, _, _, _, Y, _, _, hj => congrArg Y (Fin.ext (by simpa using hj))
  | _ + 1, _, _, _, X, Y, i, j, hj =>
    bentRow_upper (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) i.succ j
      (by simp; omega)

/-- The ends of the lower row come first, from the right to the left. -/
theorem bentRow_lower : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι)
    (i : Fin n) (j : Fin N) (_ : j.val + i.val + 1 = n), bentRow h X Y j = (false, X i)
  | 0, _, _, _, _, _, i, _, _ => i.elim0
  | n + 1, m, N, h, X, Y, i, j, hj => by
    induction i using Fin.cases with
    | zero =>
      exact bentRow_upper (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) 0 j
        (by simpa using hj)
    | succ i =>
      exact bentRow_lower (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) i j
        (by simp at hj; omega)

end Rows

section Colours

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {ι : Type w} {W : ι → B} {Z : B}
  (z : ∀ a, W a ⟶ Z)

/-- The product of a sequence of objects is their product as charges at points on a line. -/
theorem orderedTensor_eq_chargeObj : ∀ {n : ℕ} (X : Fin n → B),
    orderedTensor X = Anyon.chargeObj X
  | 0, _ => rfl
  | _ + 1, X => (congrArg (X 0 ⊗ ·) (orderedTensor_eq_chargeObj _)).trans
      (congrArg Anyon.chargeTensor List.ofFn_succ.symm)

/-- The product of morphisms to `Z` from the objects of a row. -/
def colourRow {n : ℕ} (s : Fin n → ι) :
    Anyon.chargeObj (fun j => W (s j)) ⟶ tensorPow Z n :=
  eqToHom (orderedTensor_eq_chargeObj _).symm ≫ colourUpper fun j => z (s j)

/-- The product of split monomorphisms to `Z` is one. -/
theorem exists_colourUpper_comp_eq_id : ∀ {n : ℕ} {X : Fin n → B} (z : ∀ i, X i ⟶ Z)
    (r : ∀ i, Z ⟶ X i) (_ : ∀ i, z i ≫ r i = 𝟙 _), ∃ q, colourUpper z ≫ q = 𝟙 _
  | 0, _, _, _, _ => ⟨𝟙 _, Category.comp_id _⟩
  | _ + 1, _, z, r, h => by
    obtain ⟨q, hq⟩ := exists_colourUpper_comp_eq_id (fun i => z i.succ) (fun i => r i.succ)
      fun i => h i.succ
    exact ⟨r 0 ⊗ₘ q, (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (fun f g => f ⊗ₘ g) (h 0) hq).trans (id_tensorHom_id _ _))⟩

/-- The product of a row embeds into a power of one object. -/
theorem exists_mono_colourRow [Limits.HasZeroMorphisms B] [Limits.HasFiniteBiproducts B]
    (W : ι → B) {n : ℕ} (s : Fin n → ι) :
    ∃ (Z : B) (z : ∀ a, W a ⟶ Z), Mono (colourRow z s) := by
  classical
  let Z : B := ⨁ fun i => W (s i)
  let z (a : ι) : W a ⟶ Z :=
    if h : ∃ i, s i = a then
      eqToHom (congrArg W h.choose_spec.symm) ≫ Limits.biproduct.ι (fun i => W (s i)) h.choose
    else 0
  have hz (i : Fin n) : ∃ r : Z ⟶ W (s i), z (s i) ≫ r = 𝟙 _ := by
    have h : ∃ j, s j = s i := ⟨i, rfl⟩
    refine ⟨Limits.biproduct.π (fun i => W (s i)) h.choose ≫ eqToHom (congrArg W h.choose_spec), ?_⟩
    simp [z, h]
  choose r hr using hz
  obtain ⟨q, hq⟩ := exists_colourUpper_comp_eq_id (fun i => z (s i)) r hr
  have : Mono (colourUpper fun i => z (s i)) := mono_of_mono_fac hq
  exact ⟨Z, z, mono_comp _ _⟩

/-- Morphisms in front of the ends of an upper row. -/
theorem orderedTensorHom_colourUpper : ∀ {n : ℕ} {X Y : Fin n → B} (g : ∀ i, X i ⟶ Y i)
    (z : ∀ i, Y i ⟶ Z), orderedTensorHom g ≫ colourUpper z = colourUpper fun i => g i ≫ z i
  | 0, _, _, _, _ => Category.comp_id _
  | _ + 1, _, _, g, z => (tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg (g 0 ≫ z 0 ⊗ₘ ·) (orderedTensorHom_colourUpper _ _))

/-- Morphisms behind the ends of a lower row. -/
theorem bendLower_orderedTensorHom : ∀ {n m N : ℕ} (h : n + m = N) {X Y : Fin n → B}
    (g : ∀ i, X i ⟶ Y i) (c : ∀ i, 𝟙_ B ⟶ Z ⊗ X i) (f : orderedTensor Y ⟶ tensorPow Z m),
    bendLower h c (orderedTensorHom g ≫ f) = bendLower h (fun i => c i ≫ Z ◁ g i) f
  | 0, _, _, _, _, _, _, _, f => congrArg (· ≫ eqToHom _) (Category.id_comp f)
  | n + 1, m, N, h, X, Y, g, c, f => by
    have key {X Y R R' S : B} (c : 𝟙_ B ⟶ Z ⊗ X) (g : X ⟶ Y) (G : R ⟶ R') (f : Y ⊗ R' ⟶ S) :
        (λ_ R).inv ≫ c ▷ R ≫ (α_ Z X R).hom ≫ Z ◁ ((g ⊗ₘ G) ≫ f) =
          G ≫ (λ_ R').inv ≫ (c ≫ Z ◁ g) ▷ R' ≫ (α_ Z Y R').hom ≫ Z ◁ f := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
      simp [tensorHom_def]
    exact (congrArg (bendLower (by omega) fun i => c i.succ) (key (c 0) (g 0) _ f)).trans
      (bendLower_orderedTensorHom (by omega) (fun i => g i.succ) (fun i => c i.succ) _)

variable [BraidedCategory B]

variable (W) in
/-- The braiding of the objects `i` and `i + 1` of a row. -/
def crossRow : ∀ {n : ℕ} (i : Fin n) (s : Fin (n + 1) → ι),
    (orderedTensor fun j => W (s j)) ⟶ orderedTensor fun j => W (swapRow i s j)
  | 0, i, _ => i.elim0
  | n + 1, i, s =>
    Fin.cases (motive := fun i => (orderedTensor fun j => W (s j)) ⟶
        orderedTensor fun j => W (swapRow (n := n + 1) i s j))
      ((α_ _ _ _).inv ≫ (β_ (W (s 0)) (W (s 1))).hom ▷ _ ≫ (α_ _ _ _).hom)
      (fun i => W (s 0) ◁ crossRow i fun j => s j.succ) i

/-- Morphisms from the objects to `Z` carry the braiding to a generator of the braid group. -/
theorem crossRow_colourUpper : ∀ {n : ℕ} (i : Fin n) (s : Fin (n + 1) → ι),
    crossRow W i s ≫ colourUpper (fun j => z (swapRow i s j)) =
      colourUpper (fun j => z (s j)) ≫ (gen Z n i).hom
  | 0, i, _ => i.elim0
  | n + 1, i, s => by
    induction i using Fin.cases with
    | zero =>
      have key {X Y R R' : B} (f : X ⟶ Z) (g : Y ⟶ Z) (h : R ⟶ R') :
          ((α_ _ _ _).inv ≫ (β_ X Y).hom ▷ _ ≫ (α_ _ _ _).hom) ≫ (g ⊗ₘ f ⊗ₘ h) =
            (f ⊗ₘ g ⊗ₘ h) ≫ (α_ _ _ _).inv ≫ (β_ Z Z).hom ▷ _ ≫ (α_ _ _ _).hom := by
        have e : (β_ X Y).hom ▷ R ≫ ((g ⊗ₘ f) ⊗ₘ h) = ((f ⊗ₘ g) ⊗ₘ h) ≫ (β_ Z Z).hom ▷ R' := by
          rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]
        rw [Category.assoc, Category.assoc, ← associator_naturality, reassoc_of% e,
          ← associator_inv_naturality_assoc]
      exact key _ _ _
    | succ i =>
      have key {X R R' T T' : B} (f : X ⟶ Z) (g : R ⟶ R') (h : R' ⟶ T') (h' : R ⟶ T) (g' : T ⟶ T')
          (e : g ≫ h = h' ≫ g') : X ◁ g ≫ (f ⊗ₘ h) = (f ⊗ₘ h') ≫ Z ◁ g' := by
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e,
          Category.id_comp, Category.comp_id]
      exact key _ _ _ _ _ (crossRow_colourUpper i fun j => s j.succ)

variable (W) in
/-- The braiding of two neighbours in a row is the exchange of two charges on a line. -/
theorem crossAt_eq_crossRow : ∀ {n : ℕ} (i : Fin n) (s : Fin (n + 1) → ι) (l : List B)
    (h : (orderedTensor fun j => W (s j)) = Anyon.chargeTensor l)
    (h' : Anyon.chargeTensor (Anyon.swapAt i.val l) = orderedTensor fun j => W (swapRow i s j))
    (_ : l = List.ofFn fun j => W (s j)),
    eqToHom h ≫ (Anyon.crossAt i.val l).hom ≫ eqToHom h' = crossRow W i s
  | 0, i, _, _, _, _, _ => i.elim0
  | n + 1, i, s, l, h, h', hl => by
    induction i using Fin.cases with
    | zero =>
      have key {a b R T : B} (e : R = T) (p : a ⊗ b ⊗ R = a ⊗ b ⊗ T) (q : b ⊗ a ⊗ T = b ⊗ a ⊗ R) :
          eqToHom p ≫ ((α_ a b T).inv ≫ (β_ a b).hom ▷ T ≫ (α_ b a T).hom) ≫ eqToHom q =
            (α_ a b R).inv ≫ (β_ a b).hom ▷ R ≫ (α_ b a R).hom := by
        subst e
        simp
      obtain rfl : l = W (s 0) :: W (s 1) :: List.ofFn fun j => W (s j.succ.succ) := by
        rw [hl, List.ofFn_succ, List.ofFn_succ]
        rfl
      exact key (orderedTensor_eq_chargeObj _) h h'
    | succ i =>
      have key {a R T R' T' : B} (e : R = T) (e' : T' = R') (f : T ⟶ T') (p : a ⊗ R = a ⊗ T)
          (q : a ⊗ T' = a ⊗ R') :
          eqToHom p ≫ a ◁ f ≫ eqToHom q = a ◁ (eqToHom e ≫ f ≫ eqToHom e') := by
        subst e e'
        simp
      obtain rfl : l = W (s 0) :: List.ofFn fun j => W (s j.succ) := by
        rw [hl, List.ofFn_succ]
      refine (key (orderedTensor_eq_chargeObj _) ((congrArg Anyon.chargeTensor
        (swapAt_ofFn W i fun j => s j.succ)).trans (orderedTensor_eq_chargeObj _).symm)
        (Anyon.crossAt i.val _).hom h h').trans ?_
      exact congrArg (W (s 0) ◁ ·) (crossAt_eq_crossRow i (fun j => s j.succ) _ _ _ rfl)

/-- Morphisms from the objects to `Z` carry the action of a braid on a product of different objects
to its action on the power of `Z`. -/
theorem braidMor_colourRow {n : ℕ} (g : BraidGroup n) : ∀ (s s' : Fin n → ι)
    (_ : ∀ i, s' (BraidGroup.toPerm n g i) = s i)
    (h : ∀ i, W (s' (BraidGroup.toPerm n g i)) = W (s i)),
    Anyon.braidMor g (fun j => W (s j)) (fun j => W (s' j)) h ≫ colourRow z s' =
      colourRow z s ≫ (rep Z n g).hom := by
  induction g using BraidGroup.induction_σ with
  | one =>
    intro s s' hs h
    obtain rfl : s' = s := funext fun i => by simpa using hs i
    rw [Anyon.braidMor_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | gen i =>
    intro s s' hs h
    obtain ⟨e, he⟩ := Anyon.braidMor_σ i (fun j => W (s j)) (fun j => W (s' j)) h
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have hi : BraidGroup.toPerm (n + 1) (BraidGroup.σ i) = BraidGroup.adjSwap (n + 1) i :=
        BraidGroup.lift_σ _ _ _ i
      obtain rfl : s' = swapRow (n := n) i s := funext fun j => by
        obtain ⟨k, rfl⟩ := (BraidGroup.adjSwap (n + 1) i).surjective j
        rw [swapRow_adjSwap, ← hs k, hi]
      have hr : rep Z (n + 1) (BraidGroup.σ i) = gen Z n i :=
        BraidGroup.lift_σ (n := n + 1) (gen Z n) (gen_comm Z n) (gen_braid Z n) i
      have h₁ := crossRow_colourUpper (n := n) z i s
      rw [← crossAt_eq_crossRow (n := n) W i s _ (orderedTensor_eq_chargeObj _)
        ((congrArg Anyon.chargeTensor e).trans (orderedTensor_eq_chargeObj _).symm) rfl] at h₁
      rw [he, hr]
      refine Eq.trans ?_ ((congrArg (eqToHom _ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)
      simp [colourRow]
  | mul a b ha hb =>
    intro s s' hs h
    have h₁ (i) : s' (BraidGroup.toPerm n a (BraidGroup.toPerm n b i)) = s i := by
      simpa using hs i
    rw [Anyon.braidMor_mul a b _ (fun j => W (s' (BraidGroup.toPerm n a j))) _
      (fun i => congrArg W (h₁ i)) fun i => rfl, Category.assoc, ha _ _ fun i => rfl,
      ← Category.assoc, hb _ _ h₁, Category.assoc, map_mul]
    rfl
  | inv a ha =>
    intro s s' hs h
    have hs' (i) : s (BraidGroup.toPerm n a i) = s' i := by
      simpa using (hs (BraidGroup.toPerm n a i)).symm
    have h₁ := ha s' s hs' fun i => congrArg W (hs' i)
    have h₂ := Anyon.braidMor_inv_comp a (fun j => W (s' j)) (fun j => W (s j))
      (fun i => congrArg W (hs' i)) h
    rw [map_inv]
    refine (Iso.eq_comp_inv (rep Z n a)).2 ?_
    rw [Category.assoc, ← h₁, ← Category.assoc, h₂, Category.id_comp]

end Colours

section Bend

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [LeftRigidCategory B] {ι : Type w}
  (V : ι → B)

/-- The object at the end of a strand of an upper row, and at that of a strand of a lower row which
is bent up. -/
def endObj : Bool × ι → B
  | (true, a) => V a
  | (false, a) => HasLeftDual.leftDual (V a)

/-- Morphisms from a lower row to an upper row are morphisms from the unit to the row of all ends:
the lower objects are bent up to the left, one after the other from the left on. -/
def bendEquiv : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι),
    ((orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i)) ≃
      (𝟙_ B ⟶ orderedTensor fun i => endObj V (bentRow h X Y i))
  | 0, m, N, _, _, _ => (eqToIso (by
      obtain rfl : N = m := by omega
      rfl)).homToEquiv
  | _ + 1, _, _, _, X, Y =>
    (tensorLeftHomEquiv _ (HasLeftDual.leftDual (V (X 0))) (V (X 0)) _).trans
      (bendEquiv (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y))

variable {V} {Z : B} (z : ∀ a, endObj V a ⟶ Z)

/-- The end in `Z` of a strand which is bent up. -/
def bentEnd (a : ι) : 𝟙_ B ⟶ Z ⊗ V a :=
  η_ (HasLeftDual.leftDual (V a)) (V a) ≫ z (false, a) ▷ V a

/-- All ends in `Z` come from morphisms of the objects and their duals. -/
theorem exists_bentEnd (c : ∀ a, 𝟙_ B ⟶ Z ⊗ V a) (z : ∀ a, V a ⟶ Z) :
    ∃ z' : ∀ a, endObj V a ⟶ Z, bentEnd z' = c ∧ ∀ a, z' (true, a) = z a := by
  have key {A A' : B} [ExactPairing A' A] (c : 𝟙_ B ⟶ Z ⊗ A) :
      ∃ q : A' ⟶ Z, η_ A' A ≫ q ▷ A = c := by
    obtain ⟨f, rfl⟩ := (tensorRightHomEquiv (𝟙_ B) A' A Z).surjective c
    refine ⟨(λ_ _).inv ≫ f, ?_⟩
    simp [tensorRightHomEquiv, unitors_equal]
  choose q hq using fun a => key (A := V a) (A' := HasLeftDual.leftDual (V a)) (c a)
  exact ⟨fun | (true, a) => z a | (false, a) => q a, funext hq, fun _ => rfl⟩

/-- Bending with ends in one object `Z`. -/
theorem bendEquiv_colourUpper : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι)
    (Y : Fin m → Bool × ι)
    (f : (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => endObj V (Y i)),
    bendEquiv V h X Y f ≫ colourUpper (fun i => z (bentRow h X Y i)) =
      bendLower h (fun i => bentEnd z (X i)) (f ≫ colourUpper fun i => z (Y i))
  | 0, m, N, h, X, Y, f => by
    obtain rfl : N = m := by omega
    exact (congrArg (· ≫ colourUpper fun i => z (Y i)) (Category.comp_id f)).trans
      (Category.comp_id _).symm
  | n + 1, m, N, h, X, Y, f => by
    refine (bendEquiv_colourUpper (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y)
      (tensorLeftHomEquiv _ (HasLeftDual.leftDual (V (X 0))) (V (X 0)) _ f)).trans ?_
    refine congrArg (bendLower (by omega) fun i => bentEnd z (X i.succ)) ?_
    have key {A A' R S T : B} [ExactPairing A' A] (f : A ⊗ R ⟶ S) (g : A' ⟶ Z) (q : S ⟶ T) :
        tensorLeftHomEquiv R A' A S f ≫ (g ⊗ₘ q) =
          (λ_ _).inv ≫ (η_ A' A ≫ g ▷ A) ▷ _ ≫ (α_ _ _ _).hom ≫ Z ◁ (f ≫ q) := by
      simp [tensorLeftHomEquiv, tensorHom_def, whisker_exchange_assoc]
    exact key (A := V (X 0)) (A' := HasLeftDual.leftDual (V (X 0))) f (z (false, X 0))
      (colourUpper fun i => z (Y i))

end Bend

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The strands at the places of the equator of a sphere, each with the row from which it comes. -/
abbrev ends (d : SphereDrawing P E) : Fin (size d.marks) → Bool × StrandLabel P E d.regions :=
  bentRow rfl (d.strand false) fun i => (true, d.strand true i)

variable {d : SphereDrawing P E}

/-- The strand at the place of a puncture. -/
theorem ends_place (q : Puncture d.marks) : ends d (place q) = (q.1, d.strand q.1 q.2) := by
  obtain ⟨_ | _, i⟩ := q
  · exact bentRow_lower _ _ _ i _ (by simp [place]; omega)
  · exact bentRow_upper _ _ _ i _ (by simp [place])

/-- The braid of a symmetry carries strands to equal strands. -/
theorem ends_toPerm {back : ∀ b, Fin (d.marks b).length → ℕ} {β : BraidGroup (size d.marks)}
    {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}
    (h : IsSymmetry d.around back d.sphere d.strand β π r) (i : Fin (size d.marks)) :
    ends d (BraidGroup.toPerm _ β i) = ends d i := by
  have hi : ∃ q, place (marks := d.marks) q = i := by
    induction i using Fin.addCases with
    | left i => exact ⟨⟨false, i.rev⟩, congrArg (Fin.castAdd _) i.rev_rev⟩
    | right i => exact ⟨⟨true, i⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hi
  obtain ⟨h₁, h₂, h₃⟩ := h.1 q
  rw [← h₃, ends_place, ends_place]
  exact Prod.ext h₁ h₂

variable (d) in
/-- The duals that bend the lower row of a sphere exist. -/
theorem nonempty_leftRigidCategory :
    Nonempty (LeftRigidCategory (regionProduct E d.regions).carrier) :=
  ⟨BraidedCategory.rigidCategoryOfRightRigidCategory.toLeftRigidCategory⟩

variable [LeftRigidCategory (regionProduct E d.regions).carrier]

variable (d) in
/-- The morphisms from the lower row of a sphere to the upper one are the morphisms from the unit to
the product of the objects on the equator, where the lower objects are replaced by their duals. -/
def equatorEquiv :
    ((orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) ≃
    (𝟙_ _ ⟶ Anyon.chargeObj fun i => endObj StrandLabel.obj (ends d i)) :=
  (bendEquiv StrandLabel.obj rfl (d.strand false) fun i => (true, d.strand true i)).trans
    (eqToIso (orderedTensor_eq_chargeObj _)).homToEquiv

/-- The operator `Z(H_f)` of the mapping cylinder of a map `f` of a sphere, which moves the
punctures on the equator by the braid `β` and turns the strands by `ρ`.  In the cylinder over the
sphere the lines are a ribbon braid, the braid `β` with the turns.  It acts on the product of the
objects on the equator by the turns and the braidings. -/
def cylinderMap {β : BraidGroup (size d.marks)}
    (h : ∀ i, ends d (BraidGroup.toPerm _ β i) = ends d i)
    (ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj :=
  (equatorEquiv d).symm (equatorEquiv d (orderedTensorHom (fun i => (ρ false i).inv) ≫ f ≫
    orderedTensorHom fun i => (ρ true i).hom) ≫
      Anyon.braidMor β _ _ fun i => congrArg (endObj StrandLabel.obj) (h i))

/-- A state on the equator with ends in one object `Z`. -/
theorem equatorEquiv_colourRow {Z : (regionProduct E d.regions).carrier}
    (z : ∀ a, endObj StrandLabel.obj a ⟶ Z)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    equatorEquiv d f ≫ colourRow z (ends d) =
      bendLower rfl (fun i => bentEnd z (d.strand false i))
        (f ≫ colourUpper fun i => z (true, d.strand true i)) := by
  refine Eq.trans ?_ (bendEquiv_colourUpper z rfl (d.strand false)
    (fun i => (true, d.strand true i)) f)
  have key {X Y Y' T : (regionProduct E d.regions).carrier} (g : X ⟶ Y) (p : Y = Y') (q : Y ⟶ T) :
      (g ≫ eqToHom p) ≫ eqToHom p.symm ≫ q = g ≫ q := by
    simp
  exact key _ (orderedTensor_eq_chargeObj _) _

/-- The operator of a mapping cylinder on a state with ends in one object `Z`. -/
theorem cylinderMap_colourRow {Z : (regionProduct E d.regions).carrier}
    (z : ∀ a, endObj StrandLabel.obj a ⟶ Z) {β : BraidGroup (size d.marks)}
    (h : ∀ i, ends d (BraidGroup.toPerm _ β i) = ends d i)
    (ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    equatorEquiv d (cylinderMap h ρ f) ≫ colourRow z (ends d) =
      bendLower rfl (fun i => bentEnd z (d.strand false i) ≫ Z ◁ (ρ false i).inv)
        (f ≫ colourUpper fun i => (ρ true i).hom ≫ z (true, d.strand true i)) ≫
          (rep Z (size d.marks) β).hom := by
  rw [cylinderMap, Equiv.apply_symm_apply, Category.assoc, braidMor_colourRow z β _ _ h,
    ← Category.assoc, equatorEquiv_colourRow, Category.assoc, Category.assoc]
  refine congrArg (· ≫ (rep Z (size d.marks) β).hom)
    ((bendLower_orderedTensorHom rfl _ _ _).trans ?_)
  exact congrArg (fun q => bendLower rfl _ (f ≫ q)) (orderedTensorHom_colourUpper _ _)

/-- A state is invariant if and only if the operators of the mapping cylinders of all symmetries of
the sphere fix it. -/
theorem isInvariant_iff {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
    {h : IsEquator d left right back} (x : PointLabel h)
    (like : HasLikeWalls d.around d.sphere d.strand) :
    x.IsInvariant like ↔ ∀ β π r (hs : IsSymmetry d.around back d.sphere d.strand β π r),
      ∀ ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj,
        (∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) →
          cylinderMap (ends_toPerm hs) ρ x.hom = x.hom := by
  constructor
  · intro hx β π r hs ρ hρ
    have := (regionProduct E d.regions).hasFiniteBiproducts
    obtain ⟨Z, z, hz⟩ := exists_mono_colourRow (endObj StrandLabel.obj) (ends d)
    refine (equatorEquiv d).injective ((cancel_mono (colourRow z (ends d))).1 ?_)
    rw [cylinderMap_colourRow, equatorEquiv_colourRow]
    exact hx β π r hs ρ hρ Z (bentEnd z) fun a => z (true, a)
  · intro hx β π r hs ρ hρ Z c z
    obtain ⟨z', rfl, hz⟩ := exists_bentEnd c z
    obtain rfl : (fun a => z' (true, a)) = z := funext hz
    have h₁ := cylinderMap_colourRow z' (ends_toPerm hs) ρ x.hom
    rw [hx β π r hs ρ hρ, equatorEquiv_colourRow] at h₁
    exact h₁.symm

end DefectTQFT.RTDefect.MappingCylinder

end
