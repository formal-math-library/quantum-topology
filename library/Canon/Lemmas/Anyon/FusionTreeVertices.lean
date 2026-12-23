/-
Fusion-tree states composed of vertices.
-/
import Canon.Lemmas.Anyon.FusionTree

/-!
# Fusion-tree states are composed of vertices

A fusion-tree state of a row of anyons is a unit state in which every edge of some binary tree on
the anyons carries a definite charge.  Such states are those that are composed of vertices along a
tree with a simple charge at each edge: a vertex splits a charge into two.

## Main definitions

* `Anyon.IsTreeVector`: the states composed of vertices along a labelled tree.
* `Anyon.IsTreeSpace`: the linear combinations of such states along one labelled tree.

## Main results

* `Anyon.isFusionTreeState_iff`: a unit state is a fusion-tree state exactly when it is a linear
  combination of states composed of vertices along one labelled tree.
* `Anyon.isFusionTreeState_iff_isTreeVector`: without fusion multiplicities it is itself composed
  of vertices.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Splitting a row of charges in three does not depend on the order. -/
theorem appendIso_assoc : ∀ a b c : List C,
    (appendIso (a ++ b) c).hom ≫ (appendIso a b).hom ▷ chargeTensor c ≫ (α_ _ _ _).hom =
      eqToHom (congrArg chargeTensor (List.append_assoc a b c)) ≫ (appendIso a (b ++ c)).hom ≫
        chargeTensor a ◁ (appendIso b c).hom
  | [], b, c => by
    change (appendIso b c).hom ≫ (λ_ (chargeTensor b)).inv ▷ chargeTensor c ≫ (α_ _ _ _).hom =
      𝟙 _ ≫ (λ_ (chargeTensor (b ++ c))).inv ≫ 𝟙_ C ◁ (appendIso b c).hom
    simp
  | x :: a, b, c => by
    have he : ∀ {l l' : List C} (h : l = l') (h' : chargeTensor (x :: l) = chargeTensor (x :: l')),
        eqToHom h' = x ◁ eqToHom (congrArg chargeTensor h) := by
      rintro l _ rfl h'
      exact (eqToHom_refl _ h').trans (whiskerLeft_id x _).symm
    have h := congrArg (x ◁ ·) (appendIso_assoc a b c)
    simp only [whiskerLeft_comp] at h
    refine Eq.trans ?_ (congrArg (· ≫ _) (he (List.append_assoc a b c) _).symm)
    change (x ◁ (appendIso (a ++ b) c).hom ≫ (α_ x _ _).inv) ≫
      (x ◁ (appendIso a b).hom ≫ (α_ x _ _).inv) ▷ chargeTensor c ≫
        (α_ (x ⊗ chargeTensor a) _ _).hom = _ ≫ (x ◁ (appendIso a (b ++ c)).hom ≫ (α_ x _ _).inv) ≫
          (x ⊗ chargeTensor a) ◁ (appendIso b c).hom
    have hR := associator_inv_naturality_right x (chargeTensor a) (appendIso b c).hom
    have hM := associator_inv_naturality_middle x (appendIso a b).hom (chargeTensor c)
    simp only [Category.assoc, comp_whiskerRight]
    rw [← hR, ← reassoc_of% hM, ← reassoc_of% h]
    simp

variable (x : C)

/-- Splitting a line in three does not depend on the order. -/
theorem lineSplit_assoc (a b c : ℕ) :
    (lineSplit x (a + b) c).hom ≫ (lineSplit x a b).hom ▷ chargeTensor (List.replicate c x) ≫
        (α_ _ _ _).hom =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (Nat.add_assoc a b c)) ≫
        (lineSplit x a (b + c)).hom ≫
          chargeTensor (List.replicate a x) ◁ (lineSplit x b c).hom := by
  have key : ∀ {la lb lc lab lbc l l' : List C} (h₁ : lab = la ++ lb) (h₂ : lbc = lb ++ lc)
      (h₃ : l = lab ++ lc) (h₄ : l' = la ++ lbc) (h₅ : l = l'),
      (eqToIso (congrArg chargeTensor h₃) ≪≫ appendIso lab lc).hom ≫
          (eqToIso (congrArg chargeTensor h₁) ≪≫ appendIso la lb).hom ▷ chargeTensor lc ≫
            (α_ _ _ _).hom =
        eqToHom (congrArg chargeTensor h₅) ≫
          (eqToIso (congrArg chargeTensor h₄) ≪≫ appendIso la lbc).hom ≫
            chargeTensor la ◁ (eqToIso (congrArg chargeTensor h₂) ≪≫ appendIso lb lc).hom := by
    intro la lb lc lab lbc l l' h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄
    simpa using appendIso_assoc la lb lc
  exact key (List.replicate_add a b x) (List.replicate_add b c x) (List.replicate_add (a + b) c x)
    (List.replicate_add a (b + c) x) (congrArg (List.replicate · x) (Nat.add_assoc a b c))

/-- An operation on the `j` anyons after the first `i` of `i + (j + l)`. -/
def onInterval (i l : ℕ) {j : ℕ}
    (E : chargeTensor (List.replicate j x) ⟶ chargeTensor (List.replicate j x)) :
    chargeTensor (List.replicate (i + (j + l)) x) ⟶ chargeTensor (List.replicate (i + (j + l)) x) :=
  (lineSplit x i (j + l)).hom ≫
    chargeTensor (List.replicate i x) ◁ ((lineSplit x j l).hom ≫
      E ▷ chargeTensor (List.replicate l x) ≫ (lineSplit x j l).inv) ≫
    (lineSplit x i (j + l)).inv

variable {x} {j r : ℕ}

/-- Operations on an interval one after another. -/
theorem onInterval_comp (i l : ℕ)
    (E F : chargeTensor (List.replicate j x) ⟶ chargeTensor (List.replicate j x)) :
    onInterval x i l (E ≫ F) = onInterval x i l E ≫ onInterval x i l F := by
  simp [onInterval]

/-- The two ways to split a line in three. -/
theorem lineSplit_trans (a b c : ℕ) :
    lineSplit x (a + b) c ≪≫ whiskerRightIso (lineSplit x a b) (chargeTensor (List.replicate c x)) =
      eqToIso (congrArg (fun N => chargeTensor (List.replicate N x)) (Nat.add_assoc a b c)) ≪≫
        lineSplit x a (b + c) ≪≫
          whiskerLeftIso (chargeTensor (List.replicate a x)) (lineSplit x b c) ≪≫
            (α_ _ _ _).symm := by
  ext
  simp [← reassoc_of% lineSplit_assoc x a b c]

/-- An operation on the last part of a line does not depend on the form of its length. -/
theorem lineSplit_conj_eqToHom (i : ℕ) {N N' : ℕ} (h : N = N')
    (X : chargeTensor (List.replicate N' x) ⟶ chargeTensor (List.replicate N' x)) :
    (lineSplit x i N).hom ≫ chargeTensor (List.replicate i x) ◁
        (eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h) ≫ X ≫
          eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h.symm)) ≫
          (lineSplit x i N).inv =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate (i + N) x)) h) ≫
        ((lineSplit x i N').hom ≫ chargeTensor (List.replicate i x) ◁ X ≫
          (lineSplit x i N').inv) ≫
        eqToHom (congrArg (fun N => chargeTensor (List.replicate (i + N) x)) h.symm) := by
  subst h
  simp

/-- An operation on the first part of an interval, on the whole line. -/
theorem onInterval_left (i l : ℕ)
    (E : chargeTensor (List.replicate j x) ⟶ chargeTensor (List.replicate j x)) :
    onInterval x i l ((lineSplit x j r).hom ≫ E ▷ chargeTensor (List.replicate r x) ≫
        (lineSplit x j r).inv) =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (by omega)) ≫
        onInterval x i (r + l) E ≫
          eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (by omega)) := by
  refine Eq.trans ?_ (lineSplit_conj_eqToHom i (Nat.add_assoc j r l) _)
  rw [onInterval]
  congr 3
  have h := lineSplit_trans (x := x) j r l
  have h1 := congrArg Iso.hom h
  have h2 := congrArg Iso.inv h
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom,
    eqToIso.inv, Category.assoc] at h1 h2
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h1, h2, ← whiskerRight_tensor_assoc, ← whisker_exchange_assoc]
  simp

/-- An operation on the last part of an interval, on the whole line. -/
theorem onInterval_right (i l : ℕ)
    (F : chargeTensor (List.replicate r x) ⟶ chargeTensor (List.replicate r x)) :
    onInterval x i l ((lineSplit x j r).hom ≫ chargeTensor (List.replicate j x) ◁ F ≫
        (lineSplit x j r).inv) =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (by omega)) ≫
        onInterval x (i + j) l F ≫
          eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (by omega)) := by
  have h := lineSplit_trans (x := x) j r l
  have h1 := congrArg Iso.hom h
  have h2 := congrArg Iso.inv h
  have g := lineSplit_trans (x := x) i j (r + l)
  have g1 := congrArg Iso.hom g
  have g2 := congrArg Iso.inv g
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom,
    eqToIso.inv, Category.assoc] at h1 h2 g1 g2
  have key : (lineSplit x (j + r) l).hom ≫ ((lineSplit x j r).hom ≫
      chargeTensor (List.replicate j x) ◁ F ≫ (lineSplit x j r).inv) ▷
        chargeTensor (List.replicate l x) ≫ (lineSplit x (j + r) l).inv =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (Nat.add_assoc j r l)) ≫
        ((lineSplit x j (r + l)).hom ≫ chargeTensor (List.replicate j x) ◁ ((lineSplit x r l).hom ≫
          F ▷ chargeTensor (List.replicate l x) ≫ (lineSplit x r l).inv) ≫
          (lineSplit x j (r + l)).inv) ≫
        eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (Nat.add_assoc j r l).symm)
          := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% h1, h2]
    simp
  rw [onInterval, key]
  refine (lineSplit_conj_eqToHom i (Nat.add_assoc j r l) _).trans ?_
  have hY : onInterval x (i + j) l F = (lineSplit x (i + j) (r + l)).hom ≫
      (lineSplit x i j).hom ▷ chargeTensor (List.replicate (r + l) x) ≫
        (chargeTensor (List.replicate i x) ⊗ chargeTensor (List.replicate j x)) ◁
          ((lineSplit x r l).hom ≫ F ▷ chargeTensor (List.replicate l x) ≫ (lineSplit x r l).inv) ≫
        (lineSplit x i j).inv ▷ chargeTensor (List.replicate (r + l) x) ≫
          (lineSplit x (i + j) (r + l)).inv := by
    rw [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc, onInterval]
  rw [hY, reassoc_of% g1, g2]
  simp

/-- An operation on the anyons after the first `i` fixes the state `v`. -/
def FixesFrom {k : ℕ} {t : C} (v : t ⟶ chargeTensor (List.replicate k x)) (i : ℕ)
    (E : chargeTensor (List.replicate j x) ⟶ chargeTensor (List.replicate j x)) : Prop :=
  ∃ (l : ℕ) (h : k = i + (j + l)),
    v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h) ≫ onInterval x i l E =
      v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h)

variable {k : ℕ} {t : C} {v : t ⟶ chargeTensor (List.replicate k x)} {i : ℕ}
  {E F : chargeTensor (List.replicate j x) ⟶ chargeTensor (List.replicate j x)}

/-- What follows an operation without changing it fixes the states that the operation fixes. -/
theorem FixesFrom.of_comp_eq (h : FixesFrom v i E) (hEF : E ≫ F = E) : FixesFrom v i F := by
  obtain ⟨l, hl, h⟩ := h
  refine ⟨l, hl, ?_⟩
  rw [← Category.assoc] at h ⊢
  rw [← h, Category.assoc, ← onInterval_comp, hEF]

/-- Two operations that fix a state, one after the other. -/
theorem FixesFrom.comp (hE : FixesFrom v i E) (hF : FixesFrom v i F) : FixesFrom v i (E ≫ F) := by
  obtain ⟨l, hl, hE⟩ := hE
  obtain ⟨l', hl', hF⟩ := hF
  obtain rfl : l = l' := by omega
  refine ⟨l, hl, ?_⟩
  rw [← Category.assoc] at hE hF ⊢
  rw [onInterval_comp, ← Category.assoc, hE, hF]

/-- An operation on the whole line fixes a state in whatever form its length is written. -/
theorem comp_eqToHom_fixed_iff {N N' : ℕ} (hN : k = N) (hN' : k = N')
    (G : chargeTensor (List.replicate N x) ⟶ chargeTensor (List.replicate N x))
    (G' : chargeTensor (List.replicate N' x) ⟶ chargeTensor (List.replicate N' x))
    (h : G = eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (hN.symm.trans hN')) ≫
      G' ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (hN'.symm.trans hN))) :
    v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) hN) ≫ G =
        v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) hN) ↔
      v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) hN') ≫ G' =
        v ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) hN') := by
  subst hN hN' h
  simp

/-- An operation on the first part of an interval fixes the same states as on the interval. -/
theorem fixesFrom_left (hk : i + (j + r) ≤ k) :
    FixesFrom v i ((lineSplit x j r).hom ≫ E ▷ chargeTensor (List.replicate r x) ≫
      (lineSplit x j r).inv) ↔ FixesFrom v i E := by
  constructor
  · rintro ⟨l, hl, h⟩
    exact ⟨r + l, by omega, (comp_eqToHom_fixed_iff hl (by omega) _ _ (onInterval_left i l E)).1 h⟩
  · rintro ⟨l, hl, h⟩
    obtain ⟨l, rfl⟩ : ∃ l', l = r + l' := ⟨l - r, by omega⟩
    exact ⟨l, by omega, (comp_eqToHom_fixed_iff (by omega) hl _ _ (onInterval_left i l E)).2 h⟩

/-- An operation on the last part of an interval fixes the same states as on the interval. -/
theorem fixesFrom_right :
    FixesFrom v i ((lineSplit x r j).hom ≫ chargeTensor (List.replicate r x) ◁ E ≫
      (lineSplit x r j).inv) ↔ FixesFrom v (i + r) E := by
  constructor
  · rintro ⟨l, hl, h⟩
    exact ⟨l, by omega, (comp_eqToHom_fixed_iff hl (by omega) _ _ (onInterval_right i l E)).1 h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨l, by omega, (comp_eqToHom_fixed_iff (by omega) hl _ _ (onInterval_right i l E)).2 h⟩

/-- An operation on all anyons fixes a state exactly when it does so on the whole line. -/
theorem fixesFrom_zero_iff {v : t ⟶ chargeTensor (List.replicate j x)} :
    FixesFrom v 0 E ↔ v ≫ E = v := by
  have h0 : ∀ n, (lineSplit x 0 n).hom =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add n)) ≫
        (λ_ (chargeTensor (List.replicate n x))).inv := fun n => rfl
  have h0' : ∀ n, (lineSplit x 0 n).inv = (λ_ (chargeTensor (List.replicate n x))).hom ≫
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add n).symm) := fun n =>
    rfl
  have h1 : (lineSplit x j 0).hom ≫ E ▷ chargeTensor (List.replicate 0 x) ≫
      (lineSplit x j 0).inv = E := by
    have hr : lineSplit x j 0 = (ρ_ (chargeTensor (List.replicate j x))).symm := by
      ext
      refine (cancel_mono (ρ_ (chargeTensor (List.replicate j x))).hom).1 ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (appendIso_nil (List.replicate j x))).trans ?_
      simp
    rw [hr]
    exact (congrArg (_ ≫ ·) (rightUnitor_naturality E)).trans (Iso.inv_hom_id_assoc _ _)
  have h : onInterval x 0 0 E =
      eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add j)) ≫ E ≫
        eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (zero_add j).symm) := by
    rw [onInterval, h1, h0, h0']
    change (eqToHom _ ≫ (λ_ _).inv) ≫ 𝟙_ C ◁ E ≫ (λ_ _).hom ≫ eqToHom _ = _
    simp
  have hf := comp_eqToHom_fixed_iff (v := v) (zero_add j).symm rfl _ _ h
  constructor
  · rintro ⟨l, hl, hv⟩
    obtain rfl : l = 0 := by omega
    simpa using hf.1 hv
  · intro hv
    exact ⟨0, (zero_add j).symm, hf.2 (by simpa using hv)⟩

end Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The states of `k` anyons of charge `x` with total charge `t` composed of vertices along a
fusion tree with a simple charge at each edge: an anyon is a tree, and two trees with total charges
`a` and `b` are joined by a vertex, a morphism `u` from `t` to `a ⊗ b`. -/
inductive IsTreeVector (x : C) : (k : ℕ) → (t : C) → (t ⟶ chargeTensor (List.replicate k x)) → Prop
  /-- The tree of one anyon. -/
  | leaf {t : C} [Simple t] (f : t ⟶ chargeTensor (List.replicate 1 x)) : IsTreeVector x 1 t f
  /-- Two trees joined. -/
  | node {j l : ℕ} {a b t : C} [Simple t] {f : a ⟶ chargeTensor (List.replicate j x)}
      {g : b ⟶ chargeTensor (List.replicate l x)} (hf : IsTreeVector x j a f)
      (hg : IsTreeVector x l b g) (u : t ⟶ a ⊗ b) :
      IsTreeVector x (j + l) t (u ≫ (f ⊗ₘ g) ≫ (lineSplit x j l).inv)

/-- The states of `k` anyons of charge `x` with total charge `t` that are composed of vertices
along one fusion tree with a simple charge at each edge: the tree of one anyon allows every
morphism from `t`, and two trees with total charges `a` and `b` are joined by a vertex, a morphism
from `t` to `a ⊗ b`.  The states of one tree are the linear combinations of those composed of
vertices. -/
inductive IsTreeSpace (x : C) :
    (k : ℕ) → (t : C) → Submodule ℂ (t ⟶ chargeTensor (List.replicate k x)) → Prop
  /-- The tree of one anyon. -/
  | leaf (t : C) [Simple t] : IsTreeSpace x 1 t ⊤
  /-- Two trees joined. -/
  | node {j l : ℕ} {a b : C} {V : Submodule ℂ (a ⟶ chargeTensor (List.replicate j x))}
      {W : Submodule ℂ (b ⟶ chargeTensor (List.replicate l x))} (hV : IsTreeSpace x j a V)
      (hW : IsTreeSpace x l b W) (t : C) [Simple t] :
      IsTreeSpace x (j + l) t (Submodule.span ℂ {v | ∃ u : t ⟶ a ⊗ b, ∃ f ∈ V, ∃ g ∈ W,
        v = u ≫ (f ⊗ₘ g) ≫ (lineSplit x j l).inv})

/-- The total charge of a tree is simple. -/
theorem IsTreeSpace.simple {x : C} {k : ℕ} {t : C}
    {V : Submodule ℂ (t ⟶ chargeTensor (List.replicate k x))} (h : IsTreeSpace x k t V) :
    Simple t := by
  cases h <;> assumption

/-- A state composed of vertices is a state of a tree. -/
theorem IsTreeVector.exists_isTreeSpace {x : C} {k : ℕ} {t : C}
    {v : t ⟶ chargeTensor (List.replicate k x)} (h : IsTreeVector x k t v) :
    ∃ V, IsTreeSpace x k t V ∧ v ∈ V := by
  induction h with
  | @leaf t _ f => exact ⟨⊤, .leaf t, Submodule.mem_top⟩
  | @node j l a b t _ f g _ _ u ihf ihg =>
    obtain ⟨V, hV, hfV⟩ := ihf
    obtain ⟨W, hW, hgW⟩ := ihg
    exact ⟨_, .node hV hW t, Submodule.subset_span ⟨u, f, hfV, g, hgW, rfl⟩⟩

variable [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The states of one fusion tree with the product of the projections to the charges of its
edges. -/
inductive IsTreeProj (x : C) : (k : ℕ) → (t : C) →
    Submodule ℂ (t ⟶ chargeTensor (List.replicate k x)) →
    (chargeTensor (List.replicate k x) ⟶ chargeTensor (List.replicate k x)) → Prop
  | leaf (t : C) [Simple t] : IsTreeProj x 1 t ⊤ (chargeProj (SimpleClass.mk t) _)
  | node {j l : ℕ} {a b : C} {V : Submodule ℂ (a ⟶ chargeTensor (List.replicate j x))}
      {W : Submodule ℂ (b ⟶ chargeTensor (List.replicate l x))}
      {E : chargeTensor (List.replicate j x) ⟶ chargeTensor (List.replicate j x)}
      {F : chargeTensor (List.replicate l x) ⟶ chargeTensor (List.replicate l x)}
      (hV : IsTreeProj x j a V E) (hW : IsTreeProj x l b W F) (t : C) [Simple t] :
      IsTreeProj x (j + l) t (Submodule.span ℂ {v | ∃ u : t ⟶ a ⊗ b, ∃ f ∈ V, ∃ g ∈ W,
        v = u ≫ (f ⊗ₘ g) ≫ (lineSplit x j l).inv})
        (((lineSplit x j l).hom ≫ (E ⊗ₘ F) ≫ (lineSplit x j l).inv) ≫
          chargeProj (SimpleClass.mk t) _)

/-- The projection to a simple charge factors through copies of it. -/
theorem exists_chargeProj_eq_sum (t : C) [Simple t] (X : C) :
    ∃ (n : ℕ) (p : Fin n → (X ⟶ t)) (q : Fin n → (t ⟶ X)),
      chargeProj (SimpleClass.mk t) X = ∑ i, p i ≫ q i := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso t
  refine ⟨_, fun i => dagger ((exists_orthonormal_hom (SimpleClass.mk t).out X).choose i) ≫ e.hom,
    fun i => e.inv ≫ (exists_orthonormal_hom (SimpleClass.mk t).out X).choose i, ?_⟩
  rw [chargeProj_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

namespace IsTreeProj

variable {x : C} {k : ℕ} {t : C} {V : Submodule ℂ (t ⟶ chargeTensor (List.replicate k x))}
  {E : chargeTensor (List.replicate k x) ⟶ chargeTensor (List.replicate k x)}

/-- The total charge of a tree is simple. -/
theorem simple (h : IsTreeProj x k t V E) : Simple t := by
  cases h <;> assumption

/-- The product of the projections is idempotent. -/
theorem comp_self (h : IsTreeProj x k t V E) : E ≫ E = E := by
  induction h with
  | leaf t => exact chargeProj_comp_self _ _
  | @node j l a b V W E F _ _ t _ hE hF =>
    have h1 : ((lineSplit x j l).hom ≫ (E ⊗ₘ F) ≫ (lineSplit x j l).inv) ≫
        ((lineSplit x j l).hom ≫ (E ⊗ₘ F) ≫ (lineSplit x j l).inv) =
          (lineSplit x j l).hom ≫ (E ⊗ₘ F) ≫ (lineSplit x j l).inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, hE, hF]
    generalize (lineSplit x j l).hom ≫ (E ⊗ₘ F) ≫ (lineSplit x j l).inv = D at h1
    rw [Category.assoc, ← Category.assoc (chargeProj _ _), ← chargeProj_natural, Category.assoc,
      chargeProj_comp_self, ← Category.assoc, h1]

/-- The product of the projections is within the total charge. -/
theorem chargeProj_comp (h : IsTreeProj x k t V E) :
    chargeProj (@SimpleClass.mk C _ _ t h.simple) _ ≫ E = E := by
  cases h with
  | leaf t => exact chargeProj_comp_self _ _
  | node _ _ t =>
    rw [← chargeProj_natural, Category.assoc, chargeProj_comp_self]

/-- The product of the projections fixes the states of the tree, and its values are such
states. -/
theorem comp_eq_and_mem (h : IsTreeProj x k t V E) :
    (∀ v ∈ V, v ≫ E = v) ∧ ∀ v : t ⟶ chargeTensor (List.replicate k x), v ≫ E ∈ V := by
  induction h with
  | leaf t => exact ⟨fun v _ => comp_chargeProj_mk v, fun v => Submodule.mem_top⟩
  | @node j l a b V W E F hV hW t _ ihV ihW =>
    constructor
    · intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨u, f, hf, g, hg, rfl⟩ := hv
        rw [← Category.assoc, comp_chargeProj_mk]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc,
          ihV.1 f hf, ihW.1 g hg]
      | zero => exact Limits.zero_comp
      | add v w _ _ hv hw => rw [Preadditive.add_comp, hv, hw]
      | smul z v _ hv => rw [Linear.smul_comp, hv]
    · intro v
      have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
      have := hV.simple
      have := hW.simple
      obtain ⟨m, p, q, hE⟩ := exists_chargeProj_eq_sum a (chargeTensor (List.replicate j x))
      obtain ⟨n, p', q', hF⟩ := exists_chargeProj_eq_sum b (chargeTensor (List.replicate l x))
      have hsum : v ≫ ((lineSplit x j l).hom ≫ (E ⊗ₘ F) ≫ (lineSplit x j l).inv) =
          ∑ i', ∑ i, (v ≫ (lineSplit x j l).hom ≫ (p i ⊗ₘ p' i')) ≫ ((q i ≫ E) ⊗ₘ (q' i' ≫ F)) ≫
            (lineSplit x j l).inv := by
        conv_lhs => rw [← hV.chargeProj_comp, ← hW.chargeProj_comp, hE, hF]
        simp only [Preadditive.sum_comp, sum_tensor, tensor_sum, Preadditive.comp_sum,
          Category.assoc, tensorHom_comp_tensorHom_assoc]
      rw [← Category.assoc, comp_chargeProj_mk, hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun i' _ =>
        Submodule.subset_span ⟨_, _, ihV.2 _, _, ihW.2 _, rfl⟩

/-- The states of the tree are those that the projection fixes. -/
theorem comp_eq_iff (h : IsTreeProj x k t V E) (v : t ⟶ chargeTensor (List.replicate k x)) :
    v ≫ E = v ↔ v ∈ V :=
  ⟨fun hv => hv ▸ h.comp_eq_and_mem.2 v, h.comp_eq_and_mem.1 v⟩

/-- The projection depends on the class of the total charge alone. -/
theorem congr_charge (h : IsTreeProj x k t V E) {t' : C} [Simple t']
    (ht : @SimpleClass.mk C _ _ t h.simple = SimpleClass.mk t') :
    ∃ V', IsTreeProj x k t' V' E := by
  cases h with
  | leaf t =>
    have ht : SimpleClass.mk t = SimpleClass.mk t' := ht
    rw [ht]
    exact ⟨_, .leaf t'⟩
  | node hV hW t =>
    have ht : SimpleClass.mk t = SimpleClass.mk t' := ht
    rw [ht]
    exact ⟨_, .node hV hW t'⟩

end IsTreeProj

/-- The states of a tree have a projection. -/
theorem IsTreeSpace.exists_isTreeProj {x : C} {k : ℕ} {t : C}
    {V : Submodule ℂ (t ⟶ chargeTensor (List.replicate k x))} (h : IsTreeSpace x k t V) :
    ∃ E, IsTreeProj x k t V E := by
  induction h with
  | leaf t => exact ⟨_, .leaf t⟩
  | node _ _ t ihV ihW =>
    obtain ⟨E, hE⟩ := ihV
    obtain ⟨F, hF⟩ := ihW
    exact ⟨_, .node hE hF t⟩

/-- The states fixed by the product of the projections are those of a tree. -/
theorem IsTreeProj.isTreeSpace {x : C} {k : ℕ} {t : C}
    {V : Submodule ℂ (t ⟶ chargeTensor (List.replicate k x))}
    {E : chargeTensor (List.replicate k x) ⟶ chargeTensor (List.replicate k x)}
    (h : IsTreeProj x k t V E) : IsTreeSpace x k t V := by
  induction h with
  | leaf t => exact .leaf t
  | node _ _ t ihV ihW => exact .node ihV ihW t

/-- A definite charge of an interval in terms of its projection. -/
theorem hasDefiniteCharge_iff {x : C} {k : ℕ} {t : C} {v : t ⟶ chargeTensor (List.replicate k x)}
    {i j : ℕ} : HasDefiniteCharge x v i j ↔
      ∃ c, FixesFrom v i (chargeProj c (chargeTensor (List.replicate j x))) :=
  ⟨fun ⟨l, h, c, hc⟩ => ⟨c, l, h, hc⟩, fun ⟨c, l, h, hc⟩ => ⟨l, h, c, hc⟩⟩

/-- A state has a fusion tree of definite charges exactly when the product of the projections of
some tree fixes it. -/
theorem hasFusionTree_iff {x : C} {k : ℕ} {t : C} {v : t ⟶ chargeTensor (List.replicate k x)}
    {i j : ℕ} : HasFusionTree x v i j ↔ ∃ a V E, IsTreeProj x j a V E ∧ FixesFrom v i E := by
  constructor
  · intro h
    induction h with
    | leaf h =>
      obtain ⟨c, hc⟩ := hasDefiniteCharge_iff.1 h
      exact ⟨c.out, _, _, .leaf c.out, by rwa [SimpleClass.mk_out]⟩
    | @node i j l _ _ h ihl ihr =>
      obtain ⟨a, V, E, hE, hvE⟩ := ihl
      obtain ⟨b, W, F, hF, hvF⟩ := ihr
      obtain ⟨c, hc⟩ := hasDefiniteCharge_iff.1 h
      have hk : i + (j + l) ≤ k := by
        obtain ⟨m, hm, -⟩ := hc
        omega
      refine ⟨c.out, _, _, .node hE hF c.out, ?_⟩
      rw [SimpleClass.mk_out]
      refine FixesFrom.comp ?_ hc
      have h := ((fixesFrom_left (r := l) hk).2 hvE).comp (fixesFrom_right.2 hvF)
      simpa [tensorHom_def] using h
  · rintro ⟨a, V, E, hE, h⟩
    induction hE generalizing i with
    | leaf t => exact .leaf (hasDefiniteCharge_iff.2 ⟨_, h⟩)
    | @node j l a b V W E F hE hF t _ ihE ihF =>
      have hk : i + (j + l) ≤ k := by
        obtain ⟨m, hm, -⟩ := h
        omega
      refine .node (ihE ((fixesFrom_left (r := l) hk).1 (h.of_comp_eq ?_)))
        (ihF (fixesFrom_right.1 (h.of_comp_eq ?_)))
        (hasDefiniteCharge_iff.2 ⟨_, h.of_comp_eq (F := chargeProj (SimpleClass.mk t) _) ?_⟩)
      · rw [Category.assoc, ← chargeProj_natural, ← Category.assoc]
        congr 1
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hE.comp_self, Category.comp_id]
      · rw [Category.assoc, ← chargeProj_natural, ← Category.assoc]
        congr 1
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, hF.comp_self, Category.comp_id]
      · rw [Category.assoc, chargeProj_comp_self]

/-- **Fusion-tree states are composed of vertices**: a unit state of `k` anyons of charge `x` with
simple total charge `t` is a fusion-tree state exactly when there are no anyons or it is a linear
combination of states composed of vertices along one fusion tree with a simple charge at each
edge. -/
theorem isFusionTreeState_iff (x : C) {k : ℕ} {t : C} [Simple t]
    (v : t ⟶ chargeTensor (List.replicate k x)) :
    IsFusionTreeState x v ↔ IsUnitState v ∧ (k = 0 ∨ ∃ V, IsTreeSpace x k t V ∧ v ∈ V) := by
  refine and_congr_right fun hv => or_congr_right ⟨fun h => ?_, fun ⟨V, hV, hvV⟩ => ?_⟩
  · obtain ⟨a, V, E, hE, h⟩ := hasFusionTree_iff.1 h
    have hvE := fixesFrom_zero_iff.1 h
    have := hE.simple
    have hat : SimpleClass.mk a = SimpleClass.mk t := by
      by_contra hne
      have h0 : chargeProj (SimpleClass.mk a) t = 0 :=
        (Category.comp_id _).symm.trans (chargeProj_comp_eq_zero (𝟙 t) hne)
      have hv0 : v = 0 := by
        rw [← hvE, ← hE.chargeProj_comp, ← Category.assoc, chargeProj_natural, h0]
        simp
      exact zero_ne_one (((stateNormSq_eq_zero_iff v).2 hv0).symm.trans hv)
    obtain ⟨V', hV'⟩ := hE.congr_charge hat
    exact ⟨V', hV'.isTreeSpace, (hV'.comp_eq_iff v).1 hvE⟩
  · obtain ⟨E, hE⟩ := hV.exists_isTreeProj
    exact hasFusionTree_iff.2 ⟨_, _, E, hE, fixesFrom_zero_iff.2 ((hE.comp_eq_iff v).2 hvV)⟩

omit [DaggerCategory C] [IsCStarFusion C] in
/-- Without fusion multiplicities the states of a tree are the multiples of one of them, which is
composed of vertices. -/
theorem IsTreeSpace.exists_isTreeVector (h1 : ∀ a b t : C, Simple a → Simple b → Simple t →
    Module.finrank ℂ (t ⟶ a ⊗ b) ≤ 1) {x : C} [Simple x] {k : ℕ} {t : C}
    {V : Submodule ℂ (t ⟶ chargeTensor (List.replicate k x))} (h : IsTreeSpace x k t V) :
    ∃ f, (∀ z : ℂ, IsTreeVector x k t (z • f)) ∧ ∀ v ∈ V, ∃ z : ℂ, v = z • f := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h0 : ∀ a b t : C, Simple a → Simple b → Simple t →
      ∃ u : t ⟶ a ⊗ b, ∀ u' : t ⟶ a ⊗ b, ∃ z : ℂ, u' = z • u := fun a b t ha hb ht => by
    obtain ⟨u, hu⟩ := finrank_le_one_iff.1 (h1 a b t ha hb ht)
    exact ⟨u, fun u' => (hu u').imp fun z hz => hz.symm⟩
  induction h with
  | leaf t =>
    obtain ⟨f, hf⟩ := h0 x (𝟙_ C) t inferInstance inferInstance inferInstance
    exact ⟨f, fun z => .leaf _, fun v _ => hf v⟩
  | @node j l a b V W hV hW t _ ihV ihW =>
    obtain ⟨f, hf, hfV⟩ := ihV
    obtain ⟨g, hg, hgW⟩ := ihW
    obtain ⟨u, hu⟩ := h0 a b t hV.simple hW.simple inferInstance
    refine ⟨u ≫ (f ⊗ₘ g) ≫ (lineSplit x j l).inv, fun z => ?_, fun v hv => ?_⟩
    · rw [← Linear.smul_comp]
      have := hf 1
      have := hg 1
      rw [one_smul] at *
      exact .node ‹_› ‹_› _
    · induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨u', f', hf', g', hg', rfl⟩ := hv
        obtain ⟨z, rfl⟩ := hu u'
        obtain ⟨z', rfl⟩ := hfV f' hf'
        obtain ⟨z'', rfl⟩ := hgW g' hg'
        refine ⟨z * (z' * z''), ?_⟩
        simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
        congr 1
        ring
      | zero => exact ⟨0, (zero_smul _ _).symm⟩
      | add v w _ _ hv hw =>
        obtain ⟨z, rfl⟩ := hv
        obtain ⟨z', rfl⟩ := hw
        exact ⟨z + z', (add_smul _ _ _).symm⟩
      | smul z v _ hv =>
        obtain ⟨z', rfl⟩ := hv
        exact ⟨z * z', smul_smul _ _ _⟩

/-- **Without fusion multiplicities a fusion-tree state is composed of vertices**: a unit state of
`k` anyons of a simple charge `x` with simple total charge `t` is a fusion-tree state exactly when
there are no anyons or it is composed of vertices along a fusion tree with a simple charge at each
edge. -/
theorem isFusionTreeState_iff_isTreeVector (h1 : ∀ a b t : C, Simple a → Simple b → Simple t →
    Module.finrank ℂ (t ⟶ a ⊗ b) ≤ 1) (x : C) [Simple x] {k : ℕ} {t : C} [Simple t]
    (v : t ⟶ chargeTensor (List.replicate k x)) :
    IsFusionTreeState x v ↔ IsUnitState v ∧ (k = 0 ∨ IsTreeVector x k t v) := by
  rw [isFusionTreeState_iff]
  refine and_congr_right fun _ => or_congr_right
    ⟨fun ⟨V, hV, hv⟩ => ?_, fun h => h.exists_isTreeSpace⟩
  obtain ⟨f, hf, h⟩ := hV.exists_isTreeVector h1
  obtain ⟨z, rfl⟩ := h v hv
  exact hf z

end Anyon
