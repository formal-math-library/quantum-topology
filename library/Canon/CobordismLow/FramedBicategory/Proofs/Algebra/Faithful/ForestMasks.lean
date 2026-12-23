/-
Closed shadows tell the components of forests apart.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Forests
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Algebra.BigOperators.Fin

/-!
# Closed shadows tell the components of forests apart

Suppose that a functor `G` sees each circle as one to which a state with any number of handles
belongs, and that it tells multisets of closed genera apart. Closing every leg of a forest by such
states gives the list of genera of its components, each with the handles put on its legs. Many
handles on two legs then show whether the legs share a component.

## Main definitions

* `CobordismLow.FramedFrobenius.ClosingStates`: the states with handles and their laws.
* `CobordismLow.FramedFrobenius.Forest.genera`: the genera of a forest closed with handles.

## Main results

* `CobordismLow.FramedFrobenius.ClosingStates.mask_eq`: equal shadows have equal components at
  the first leg.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)

noncomputable section

namespace CobordismLow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {E : Type u'} [Category.{v'} E] [MonoidalCategory E] [SymmetricCategory E]

section States

variable (G : C ⥤ E) [G.LaxBraided]

/-- Two states of the image side by side. -/
def mergeStates {P Q : C} (s : 𝟙_ E ⟶ G.obj P) (t : 𝟙_ E ⟶ G.obj Q) : 𝟙_ E ⟶ G.obj (P ⊗ Q) :=
  (λ_ (𝟙_ E)).inv ≫ (s ⊗ₘ t) ≫ μ G P Q

/-- States side by side follow morphisms. -/
theorem mergeStates_map {P P' Q Q' : C} (s : 𝟙_ E ⟶ G.obj P) (t : 𝟙_ E ⟶ G.obj Q)
    (f : P ⟶ P') (g : Q ⟶ Q') :
    mergeStates G s t ≫ G.map (f ⊗ₘ g) = mergeStates G (s ≫ G.map f) (t ≫ G.map g) := by
  simp only [mergeStates, Category.assoc, ← Functor.LaxMonoidal.μ_natural,
    tensorHom_comp_tensorHom_assoc]

/-- States side by side follow a morphism of the first. -/
@[reassoc]
theorem mergeStates_whiskerRight {P P' Q : C} (s : 𝟙_ E ⟶ G.obj P) (t : 𝟙_ E ⟶ G.obj Q)
    (f : P ⟶ P') : mergeStates G s t ≫ G.map (f ▷ Q) = mergeStates G (s ≫ G.map f) t := by
  rw [← tensorHom_id, mergeStates_map, CategoryTheory.Functor.map_id, Category.comp_id]

/-- States side by side follow a morphism of the second. -/
@[reassoc]
theorem mergeStates_whiskerLeft {P Q Q' : C} (s : 𝟙_ E ⟶ G.obj P) (t : 𝟙_ E ⟶ G.obj Q)
    (g : Q ⟶ Q') : mergeStates G s t ≫ G.map (P ◁ g) = mergeStates G s (t ≫ G.map g) := by
  rw [← id_tensorHom, mergeStates_map, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Three states side by side may be bracketed either way. -/
theorem mergeStates_assoc {P Q R : C} (s : 𝟙_ E ⟶ G.obj P) (t : 𝟙_ E ⟶ G.obj Q)
    (r : 𝟙_ E ⟶ G.obj R) :
    mergeStates G (mergeStates G s t) r ≫ G.map (α_ P Q R).hom =
      mergeStates G s (mergeStates G t r) := by
  have h₁ : (mergeStates G s t ⊗ₘ r) =
      (λ_ (𝟙_ E)).inv ▷ 𝟙_ E ≫ ((s ⊗ₘ t) ⊗ₘ r) ≫ μ G P Q ▷ G.obj R := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    rfl
  have h₂ : (s ⊗ₘ mergeStates G t r) =
      𝟙_ E ◁ (λ_ (𝟙_ E)).inv ≫ (s ⊗ₘ (t ⊗ₘ r)) ≫ G.obj P ◁ μ G Q R := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    rfl
  have h₃ : (λ_ (𝟙_ E)).inv ≫ (λ_ (𝟙_ E)).inv ▷ 𝟙_ E ≫ (α_ (𝟙_ E) (𝟙_ E) (𝟙_ E)).hom =
      (λ_ (𝟙_ E)).inv ≫ 𝟙_ E ◁ (λ_ (𝟙_ E)).inv := by monoidal
  change ((λ_ (𝟙_ E)).inv ≫ (mergeStates G s t ⊗ₘ r) ≫ μ G (P ⊗ Q) R) ≫ _ =
    (λ_ (𝟙_ E)).inv ≫ (s ⊗ₘ mergeStates G t r) ≫ μ G P (Q ⊗ R)
  rw [h₁, h₂]
  simp only [Category.assoc]
  rw [Functor.LaxMonoidal.associativity, associator_naturality_assoc, reassoc_of% h₃]

/-- States side by side may change places. -/
theorem mergeStates_braiding {P Q : C} (s : 𝟙_ E ⟶ G.obj P) (t : 𝟙_ E ⟶ G.obj Q) :
    mergeStates G s t ≫ G.map (β_ P Q).hom = mergeStates G t s := by
  simp only [mergeStates, Category.assoc, Functor.LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc]
  simp [unitors_inv_equal]

/-- A state beside the empty one. -/
theorem mergeStates_unit_left {Q : C} (t : 𝟙_ E ⟶ G.obj Q) :
    mergeStates G (ε G) t ≫ G.map (λ_ Q).hom = t := by
  simp only [mergeStates, Category.assoc]
  rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality]
  simp

/-- The empty state beside a state. -/
@[reassoc]
theorem mergeStates_unit_right {P : C} (s : 𝟙_ E ⟶ G.obj P) :
    mergeStates G s (ε G) ≫ G.map (ρ_ P).hom = s := by
  simp only [mergeStates, Category.assoc]
  rw [tensorHom_def, Category.assoc, ← Functor.LaxMonoidal.right_unitality,
    rightUnitor_naturality, unitors_inv_equal]
  simp

/-- The empty state may be added on the left. -/
@[reassoc]
theorem mergeStates_unit_left_inv {Q : C} (t : 𝟙_ E ⟶ G.obj Q) :
    t ≫ G.map (λ_ Q).inv = mergeStates G (ε G) t := by
  conv_lhs => rw [← mergeStates_unit_left G t, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

end States

namespace FramedFrobenius

variable (F : FramedFrobenius C)

/-- States with handles on the image of every circle, following the operations of the structure,
with closed genera told apart. -/
structure ClosingStates (G : C ⥤ E) [G.LaxBraided] where
  /-- The state with `k` handles on a circle. -/
  state : ℕ → ∀ q : ℤ, 𝟙_ E ⟶ G.obj (F.X q)
  /-- Rotations do not move the states. -/
  state_spin : ∀ (k : ℕ) (q n : ℤ), state k q ≫ G.map (F.spin q n) = state k q
  /-- The disc is the state without handles. -/
  state_one : ε G ≫ G.map F.one = state 0 0
  /-- A product of states adds the handles. -/
  state_mul : ∀ (k l : ℕ) {p q s : ℤ} (h : p + q = s),
    mergeStates G (state k p) (state l q) ≫ G.map (F.mul h) = state (k + l) s
  /-- A handle is the state with one handle. -/
  state_handle : ∀ a b : ℤ, ε G ≫ G.map (F.handle a b) = state 1 2
  /-- Closed surfaces with different genera are told apart. -/
  perm_of_eq : ∀ l l' : List ℕ,
    l.foldr (fun g s => mergeStates G (state g 2 ≫ G.map F.counit) s ≫ G.map (λ_ (𝟙_ C)).hom)
        (ε G) =
      l'.foldr (fun g s => mergeStates G (state g 2 ≫ G.map F.counit) s ≫ G.map (λ_ (𝟙_ C)).hom)
        (ε G) → l.Perm l'

/-- A value put in front of the selected ones when the flag is set. -/
def consVal {p : ℤ} {S : List ℤ} (k : ℕ) (f : Fin S.length → ℕ) :
    ∀ b : Bool, Fin (consIf b p S).length → ℕ
  | true => Fin.cons k f
  | false => f

/-- The values at the selected legs. -/
def picked : ∀ (ps : List ℤ) (m : Fin ps.length → Bool),
    (Fin ps.length → ℕ) → Fin (selected ps m).length → ℕ
  | [], _, _ => Fin.elim0
  | _ :: ps, m, k => consVal (k 0) (picked ps (m ∘ Fin.succ) (k ∘ Fin.succ)) (m 0)

/-- The sum of the values at the selected legs. -/
theorem sum_picked : ∀ (ps : List ℤ) (m : Fin ps.length → Bool) (k : Fin ps.length → ℕ),
    ∑ i, picked ps m k i = ∑ i, if m i then k i else 0
  | [], _, _ => rfl
  | p :: ps, m, k => by
    have key : ∀ (b : Bool) (S : List ℤ) (f : Fin S.length → ℕ),
        ∑ i, consVal (p := p) (k 0) f b i = (if b then k 0 else 0) + ∑ i, f i := by
      intro b S f
      cases b
      · exact (zero_add _).symm
      · exact Fin.sum_cons (k 0) f
    refine (key (m 0) _ _).trans ?_
    rw [sum_picked ps (m ∘ Fin.succ) (k ∘ Fin.succ)]
    exact (Fin.sum_univ_succ (n := ps.length) fun i => if m i then k i else 0).symm

/-- The genera of the components of a forest, handles being put on its legs. -/
def Forest.genera : ∀ {ps : List ℤ}, Forest ps → (Fin ps.length → ℕ) → List ℕ
  | _, .closed l, _ => l.map fun _ => 1
  | _ :: ps, .node m x _ rest, k =>
    (k 0 + ∑ i, picked ps m (k ∘ Fin.succ) i + x.handles.length) ::
      Forest.genera rest (picked ps (not ∘ m) (k ∘ Fin.succ))

/-- The total genus of a forest. -/
def Forest.weight : ∀ {ps : List ℤ}, Forest ps → ℕ
  | _, .closed _ => 1
  | _, .node _ x _ rest => x.handles.length + Forest.weight rest

/-- A component has at most the total genus and all the handles put on the legs. -/
theorem Forest.le_of_mem_genera : ∀ {ps : List ℤ} (T : Forest ps) (k : Fin ps.length → ℕ)
    {e : ℕ}, e ∈ T.genera k → e ≤ T.weight + ∑ i, k i
  | _, .closed l, k, e, he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 (show e ∈ l.map fun _ => 1 from he)
    simp [Forest.weight]
  | p :: ps, .node m x hx rest, k, e, he => by
    have hs : ∀ m' : Fin ps.length → Bool,
        ∑ i, picked ps m' (k ∘ Fin.succ) i ≤ ∑ i, (k ∘ Fin.succ) i := fun m' => by
      rw [sum_picked]
      exact Finset.sum_le_sum fun i _ => by split <;> simp
    have hk : ∑ i, k i = k 0 + ∑ i, (k ∘ Fin.succ) i := Fin.sum_univ_succ (n := ps.length) k
    simp only [Forest.genera, List.mem_cons] at he
    simp only [Forest.weight]
    rcases he with rfl | he
    · have := hs m
      omega
    · have := Forest.le_of_mem_genera rest _ he
      have := hs (not ∘ m)
      omega

namespace ClosingStates

variable {F} {G : C ⥤ E} [G.LaxBraided] (S : F.ClosingStates G)

/-- The scalar of a genus. -/
def scalar (g : ℕ) : 𝟙_ E ⟶ G.obj (𝟙_ C) :=
  S.state g 2 ≫ G.map F.counit

/-- The scalar of a list of genera. -/
def scalars (l : List ℕ) : 𝟙_ E ⟶ G.obj (𝟙_ C) :=
  l.foldr (fun g s => mergeStates G (S.scalar g) s ≫ G.map (λ_ (𝟙_ C)).hom) (ε G)

/-- States with handles on all legs. -/
def closeAt : ∀ ps : List ℤ, (Fin ps.length → ℕ) → (𝟙_ E ⟶ G.obj (F.legsObj ps))
  | [], _ => ε G
  | p :: ps, k => mergeStates G (S.state (k 0) p) (closeAt ps (k ∘ Fin.succ))

/-- Closed legs taken to the front are closed. -/
theorem closeAt_extract : ∀ (ps : List ℤ) (m : Fin ps.length → Bool) (k : Fin ps.length → ℕ),
    S.closeAt ps k ≫ G.map (F.extract ps m).hom =
      mergeStates G (S.closeAt (selected ps m) (picked ps m k))
        (S.closeAt (selected ps (not ∘ m)) (picked ps (not ∘ m) k))
  | [], _, _ => mergeStates_unit_left_inv G (ε G)
  | p :: ps, m, k => by
    have key : ∀ (b : Bool) (A B : List ℤ)
        (i : F.legsObj ps ≅ F.legsObj A ⊗ F.legsObj B) (fA : Fin A.length → ℕ)
        (fB : Fin B.length → ℕ),
        S.closeAt ps (k ∘ Fin.succ) ≫ G.map i.hom =
          mergeStates G (S.closeAt A fA) (S.closeAt B fB) →
        mergeStates G (S.state (k 0) p) (S.closeAt ps (k ∘ Fin.succ)) ≫
            G.map (F.extractCons p i b).hom =
          mergeStates G (S.closeAt (consIf b p A) (consVal (k 0) fA b))
            (S.closeAt (consIf (!b) p B) (consVal (k 0) fB (!b))) := by
      intro b A B i fA fB h
      cases b
      · change mergeStates G (S.state (k 0) p) (S.closeAt ps (k ∘ Fin.succ)) ≫
            G.map ((F.X p ◁ i.hom) ≫ (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ F.legsObj B ≫
              (α_ _ _ _).hom) =
          mergeStates G (S.closeAt A fA)
            (mergeStates G (S.state (k 0) p) (S.closeAt B fB))
        simp only [Functor.map_comp]
        rw [mergeStates_whiskerLeft_assoc, h, ← mergeStates_assoc]
        simp only [Category.assoc, Iso.map_hom_inv_id_assoc]
        rw [mergeStates_whiskerRight_assoc, mergeStates_braiding, mergeStates_assoc]
      · change mergeStates G (S.state (k 0) p) (S.closeAt ps (k ∘ Fin.succ)) ≫
            G.map ((F.X p ◁ i.hom) ≫ (α_ _ _ _).inv) =
          mergeStates G (mergeStates G (S.state (k 0) p) (S.closeAt A fA)) (S.closeAt B fB)
        simp only [Functor.map_comp]
        rw [mergeStates_whiskerLeft_assoc, h, ← mergeStates_assoc]
        simp only [Category.assoc, Iso.map_hom_inv_id, Category.comp_id]
    exact key (m 0) _ _ _ _ _ (closeAt_extract ps (m ∘ Fin.succ) (k ∘ Fin.succ))

/-- The product of closed legs is the state with all the handles. -/
theorem closeAt_legsMul : ∀ (ps : List ℤ) (t : Fin ps.length → ℤ) (k : Fin ps.length → ℕ),
    S.closeAt ps k ≫ G.map (F.legsMul ps t) = S.state (∑ i, k i) ps.sum
  | [], _, _ => S.state_one
  | p :: ps, t, k => by
    have hk : ∑ i, k i = k 0 + ∑ i, (k ∘ Fin.succ) i := Fin.sum_univ_succ (n := ps.length) k
    simp only [legsMul, closeAt, Functor.map_comp]
    rw [mergeStates_whiskerRight_assoc, mergeStates_whiskerLeft_assoc, S.state_spin,
      closeAt_legsMul ps, S.state_mul, hk]

/-- Multiplication by handles adds them. -/
theorem state_handlesMul : ∀ (l : List (ℤ × ℤ)) {s u : ℤ} (h : 2 * (l.length : ℤ) + s = u)
    (n : ℕ), S.state n s ≫ G.map (F.handlesMul l h) = S.state (l.length + n) u
  | [], s, u, h, n => by
    obtain rfl : s = u := by simpa using h
    simp [handlesMul]
  | x :: l, s, u, h, n => by
    simp only [handlesMul, leftMul, Functor.map_comp]
    rw [reassoc_of% (state_handlesMul l rfl n), mergeStates_unit_left_inv_assoc,
      mergeStates_whiskerRight_assoc, S.state_handle, S.state_mul]
    congr 1
    simp only [List.length_cons]
    omega

/-- A closed connected composite is the scalar of its genus. -/
theorem closeAt_eval (ps : List ℤ) (x : HandleMoves.Params (Fin ps.length))
    (h : 2 * (x.handles.length : ℤ) + ps.sum = 2) (k : Fin ps.length → ℕ) :
    S.closeAt ps k ≫ G.map (F.eval ps x h) = S.scalar (∑ i, k i + x.handles.length) := by
  simp only [eval, Functor.map_comp]
  rw [reassoc_of% (S.closeAt_legsMul ps x.shift k), reassoc_of% (S.state_handlesMul _ h _),
    scalar, add_comm]

/-- A scalar followed by a morphism is the scalar beside that morphism. -/
theorem scalar_comp (g : ℕ) (f : 𝟙_ C ⟶ 𝟙_ C) :
    S.scalar g ≫ G.map f = mergeStates G (S.scalar g) (ε G ≫ G.map f) ≫
      G.map (λ_ (𝟙_ C)).hom := by
  rw [← mergeStates_whiskerLeft, Category.assoc, ← Functor.map_comp, leftUnitor_naturality,
    Functor.map_comp, unitors_equal, mergeStates_unit_right_assoc]

/-- A forest closed with handles is the scalar of its genera. -/
theorem closeAt_value : ∀ {ps : List ℤ} (T : Forest ps) (k : Fin ps.length → ℕ),
    S.closeAt ps k ≫ G.map (T.value F) = S.scalars (T.genera k)
  | _, .closed l, k => by
    simp only [Forest.value, closeAt, Forest.genera]
    induction l with
    | nil => simp [tori, scalars]
    | cons h l ih =>
      have e : ε G ≫ G.map (F.torus h) = S.scalar 1 :=
        (S.closeAt_eval [] ⟨[h], Fin.elim0⟩ _ Fin.elim0).trans (by simp)
      simp only [tori, Functor.map_comp]
      rw [reassoc_of% e, scalar_comp, ih]
      rfl
  | p :: ps, .node m x hx rest, k => by
    simp only [Forest.value, attach, Functor.map_comp, closeAt]
    have hsum : k 0 + ∑ i, picked ps m (k ∘ Fin.succ) i =
        ∑ i, (Fin.cons (k 0) (picked ps m (k ∘ Fin.succ)) :
          Fin (p :: selected ps m).length → ℕ) i := (Fin.sum_cons _ _).symm
    rw [mergeStates_whiskerLeft_assoc, closeAt_extract]
    rw [← mergeStates_assoc, Category.assoc, Iso.map_hom_inv_id_assoc]
    change mergeStates G (S.closeAt (p :: selected ps m) (Fin.cons (k 0) _)) _ ≫ _ = _
    rw [mergeStates_whiskerRight_assoc, closeAt_eval]
    erw [← hsum]
    have e : ∀ (s : 𝟙_ E ⟶ G.obj (𝟙_ C)) {R : C} (r : 𝟙_ E ⟶ G.obj R) (b : R ⟶ 𝟙_ C),
        mergeStates G s r ≫ G.map (λ_ R).hom ≫ G.map b =
          mergeStates G s (r ≫ G.map b) ≫ G.map (λ_ (𝟙_ C)).hom := fun s R r b => by
      rw [← mergeStates_whiskerLeft, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        leftUnitor_naturality]
    rw [e, closeAt_value rest]
    rfl

include S in
/-- Forests with equal shadows have the same component at the first leg. -/
theorem mask_eq {p : ℤ} {ps : List ℤ} (m m' : Fin ps.length → Bool) {x hx x' hx'}
    (rest : Forest (selected ps (not ∘ m))) (rest' : Forest (selected ps (not ∘ m')))
    (h : G.map ((Forest.node (p := p) m x hx rest).value F) =
      G.map ((Forest.node (p := p) m' x' hx' rest').value F)) : m = m' := by
  classical
  funext j
  suffices key : ∀ {m m' : Fin ps.length → Bool} {x hx x' hx'}
      {rest : Forest (selected ps (not ∘ m))} {rest' : Forest (selected ps (not ∘ m'))},
      G.map ((Forest.node (p := p) m x hx rest).value F) =
        G.map ((Forest.node (p := p) m' x' hx' rest').value F) → m j = true → m' j = true by
    rcases hm : m j <;> rcases hm' : m' j <;> first
      | rfl
      | (have := key h hm; simp [hm'] at this)
      | (have := key h.symm hm'; simp [hm] at this)
  intro m m' x hx x' hx' rest rest' h hj
  by_contra hj'
  let N := x'.handles.length + rest'.weight + 1
  let k : Fin (p :: ps).length → ℕ := Fin.cons N (Pi.single j N)
  have hk : k ∘ Fin.succ = Pi.single j N := funext fun i => Fin.cons_succ _ _ i
  have hp := (S.perm_of_eq _ _ (((S.closeAt_value (Forest.node m x hx rest) k).symm.trans
      (congrArg (S.closeAt (p :: ps) k ≫ ·) h)).trans
        (S.closeAt_value (Forest.node m' x' hx' rest') k))).mem_iff
      (a := N + N + x.handles.length)
  have hsum : ∀ n : Fin ps.length → Bool,
      ∑ i, picked ps n (Pi.single j N) i = if n j then N else 0 := fun n => by
    rw [sum_picked, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
      (fun hi => absurd (Finset.mem_univ j) hi), Pi.single_eq_same]
  have hmem : N + N + x.handles.length ∈ (Forest.node m' x' hx' rest').genera k := by
    refine hp.1 ?_
    simp only [Forest.genera, hk, hsum, hj, if_true, List.mem_cons]
    exact Or.inl (by simp [k])
  simp only [Forest.genera, hk, hsum, hj', if_false, List.mem_cons, add_zero] at hmem
  rcases hmem with e | e
  · simp only [k, Fin.cons_zero] at e
    omega
  · have := Forest.le_of_mem_genera rest' _ e
    rw [hsum] at this
    split at this <;> omega

end ClosingStates

end FramedFrobenius

end CobordismLow
