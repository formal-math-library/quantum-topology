import Mathlib.CategoryTheory.Bicategory.Coherence
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Order.Fin.Basic

/-!
# Composites of strings of 1-cells in a bicategory

A string of `n` composable 1-cells in a bicategory `E` has a composite over every interval of
`{0, …, n}`.  A monotone map `γ` from `{0, …, m}` to `{0, …, n}` therefore turns it into a string of
`m` composable 1-cells, the composites over the intervals from `γ (s - 1)` to `γ s`.  This is
functorial in the 1-cells of the string, and functorial in `γ` up to coherent isomorphisms.  The
coherence is that of the free bicategory.

## Main definitions

* `ComparisonTheorems.TCPresentation.Str a`: the strings of 1-cells along the objects `a 0, …, a n`.
* `ComparisonTheorems.TCPresentation.Str.restrict γ h`: the composites over the intervals of `γ`.
* `ComparisonTheorems.TCPresentation.Str.restrictComp`: the composites of composites are composites.

## Main results

* `Str.restrict_id`, `Str.restrictComp_id_left`, `Str.restrictComp_id_right` and
  `Str.restrictComp_assoc`: the laws of a strictly unitary pseudofunctor.
-/

universe w v u

open CategoryTheory Bicategory Quiver

namespace ComparisonTheorems.TCPresentation

/-- The points `0, …, n` of a string of `n` arrows. -/
def Chain (n : ℕ) : Type :=
  Fin (n + 1)

namespace Chain

variable {n m : ℕ}

/-- The arrows of a string, one from each point to the next: the arrows from `i` to `j` are the `t`
such that `i` is the point `t` and `j` the next one. -/
def Step (i j : Chain n) : Type :=
  (t : Fin n) ×' (_ : t.castSucc = i) ×' t.succ = j

/-- The arrow from the point `t` to the next one. -/
def Step.mk (t : Fin n) : Step t.castSucc t.succ :=
  ⟨t, rfl, rfl⟩

/-- The points and the arrows of a string. -/
instance : Quiver (Chain n) where
  Hom := Step

/-- Arrows that end at the same point start at the same point. -/
theorem Step.source_eq {i j i' j' : Chain n} (e : Step i j) (e' : Step i' j') (h : j = j') :
    i = i' := by
  obtain ⟨t, rfl, rfl⟩ := e
  obtain ⟨t', rfl, rfl⟩ := e'
  obtain rfl : t = t' := Fin.succ_inj.1 h
  rfl

/-- There is at most one arrow that ends at a given point. -/
theorem Step.heq {i j i' j' : Chain n} (e : Step i j) (e' : Step i' j') (h : j = j') :
    e ≍ e' := by
  obtain ⟨t, rfl, rfl⟩ := e
  obtain ⟨t', rfl, rfl⟩ := e'
  obtain rfl : t = t' := Fin.succ_inj.1 h
  rfl

/-- An arrow goes from a point to the next one. -/
theorem Step.val_eq {i j : Chain n} (e : Step i j) : Fin.val j = Fin.val i + 1 := by
  obtain ⟨t, rfl, rfl⟩ := e
  rfl

/-- A path goes from a point to a later one or to itself. -/
theorem val_le_of_path {i j : Chain n} (p : Path i j) : Fin.val i ≤ Fin.val j := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih => exact ih.trans (e.val_eq.symm ▸ Nat.le_succ _)

/-- There is at most one path between two points of a string. -/
instance subsingleton_path (i j : Chain n) : Subsingleton (Path i j) where
  allEq p q := by
    induction p with
    | nil =>
      cases q with
      | nil => rfl
      | cons q e => exact absurd (val_le_of_path q) (by rw [e.val_eq]; omega)
    | cons p e ih =>
      cases q with
      | nil => exact absurd (val_le_of_path p) (by rw [e.val_eq]; omega)
      | cons q e' =>
        obtain rfl := Step.source_eq e e' rfl
        obtain rfl : e = e' := eq_of_heq (Step.heq e e' rfl)
        rw [ih q]

/-- There is a path from each point of a string to every later one. -/
theorem nonempty_path {i j : Fin (n + 1)} (h : i ≤ j) : Nonempty (@Path (Chain n) _ i j) := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 h
    exact ⟨.nil⟩
  | succ t ih =>
    obtain rfl | h := eq_or_lt_of_le h
    · exact ⟨.nil⟩
    · exact ⟨(ih (Fin.le_castSucc_iff.2 h)).some.cons (Step.mk t)⟩

/-- The formal composite of a path, followed by an arrow, without a superfluous identity. -/
def snoc {i : Chain n} : ∀ {j l : Chain n}, Path i j → FreeBicategory.Hom i j → Step j l →
    FreeBicategory.Hom i l
  | _, _, .nil, _, e => .of e
  | _, _, .cons _ _, w, e => w.comp (.of e)

/-- The composite of the arrows of a path in a string, as a formal composite without
superfluous identities. -/
def ofPath {i : Chain n} : ∀ {j : Chain n}, Path i j → FreeBicategory.Hom i j
  | _, .nil => .id _
  | _, .cons p e => snoc p (ofPath p) e

/-- The formal composite of the arrows from a point of a string to a later one. -/
noncomputable def word {i j : Fin (n + 1)} (h : i ≤ j) : FreeBicategory.Hom (B := Chain n) i j :=
  ofPath (nonempty_path h).some

/-- The formal composite of a single arrow is this arrow. -/
theorem word_step (t : Fin n) :
    word (Fin.castSucc_lt_succ (i := t)).le = FreeBicategory.Hom.of (Step.mk t) := by
  have h := (subsingleton_path _ _).allEq (nonempty_path (Fin.castSucc_lt_succ (i := t)).le).some
    (Path.cons .nil (Step.mk t))
  exact (congrArg ofPath h).trans rfl

/-- Any two formal composites between two points of a string are isomorphic, in exactly one way. -/
noncomputable def isoOfHom {i j : FreeBicategory (Chain n)} (f g : i ⟶ j) : f ≅ g :=
  letI : Category (FreeBicategory.Hom (B := Chain n) i j) := FreeBicategory.homCategory i j
  (FreeBicategory.normalizeEquiv (B := Chain n) i j).functor.preimageIso
    (Discrete.eqToIso ((subsingleton_path (n := n) i j).allEq _ _))

/-- Any two 2-cells between two formal composites are equal. -/
theorem hom_eq {i j : FreeBicategory (Chain n)} {f g : i ⟶ j} (η θ : f ⟶ g) : η = θ :=
  Subsingleton.elim _ _

end Chain

open FreeBicategory

variable {E : Type u} [Bicategory.{w, v} E] {n m p : ℕ}

/-- Whiskering a square of 2-cells on the left, with a 2-cell between the whiskering 1-cells. -/
theorem whiskerLeft_square {A B C : E} {f f' : A ⟶ B} (φ : f ⟶ f') {g g' h h' : B ⟶ C} {θ : g ⟶ h}
    {ψ' : h ⟶ h'} {ψ : g ⟶ g'} {θ' : g' ⟶ h'} (e : θ ≫ ψ' = ψ ≫ θ') :
    f ◁ θ ≫ φ ▷ h ≫ f' ◁ ψ' = (φ ▷ g ≫ f' ◁ ψ) ≫ f' ◁ θ' := by
  rw [whisker_exchange_assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, e]

/-- Whiskering a square of 2-cells on the right, with a 2-cell between the whiskering 1-cells. -/
theorem whiskerRight_square {A B C : E} {f f' : B ⟶ C} (φ : f ⟶ f') {g g' h h' : A ⟶ B} {θ : g ⟶ h}
    {ψ' : h ⟶ h'} {ψ : g ⟶ g'} {θ' : g' ⟶ h'} (e : θ ≫ ψ' = ψ ≫ θ') :
    θ ▷ f ≫ ψ' ▷ f ≫ h' ◁ φ = (ψ ▷ f ≫ g' ◁ φ) ≫ θ' ▷ f' := by
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, Category.assoc, whisker_exchange]

/-- Horizontal composition respects composition of 2-cells. -/
theorem hcomp_comp {A B C : E} {f f' f'' : A ⟶ B} {g g' g'' : B ⟶ C} (φ : f ⟶ f') (φ' : f' ⟶ f'')
    (ψ : g ⟶ g') (ψ' : g' ⟶ g'') :
    (φ ▷ g ≫ f' ◁ ψ) ≫ φ' ▷ g' ≫ f'' ◁ ψ' = (φ ≫ φ') ▷ g ≫ f'' ◁ (ψ ≫ ψ') := by
  rw [Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp]

/-- Horizontal composition of squares of 2-cells. -/
theorem hcomp_square {A B C : E} {f f' l l' : A ⟶ B} {g g' k k' : B ⟶ C} {φ : f ⟶ f'} {κ' : f' ⟶ l'}
    {κ : f ⟶ l} {φ' : l ⟶ l'} {ψ : g ⟶ g'} {μ' : g' ⟶ k'} {μ : g ⟶ k} {ψ' : k ⟶ k'}
    (e : φ ≫ κ' = κ ≫ φ') (e' : ψ ≫ μ' = μ ≫ ψ') :
    (φ ▷ g ≫ f' ◁ ψ) ≫ κ' ▷ g' ≫ l' ◁ μ' = (κ ▷ g ≫ l ◁ μ) ≫ φ' ▷ k ≫ l' ◁ ψ' := by
  rw [hcomp_comp, hcomp_comp, e, e']

/-- The horizontal composite of identities is an identity. -/
theorem eqToHom_hcomp {A B C : E} {f f' : A ⟶ B} {g g' : B ⟶ C} (h : f = f') (h' : g = g') :
    eqToHom h ▷ g ≫ f' ◁ eqToHom h' = eqToHom (by rw [h, h']) := by
  subst h h'
  simp

/-- The right unitor is natural. -/
theorem rightUnitor_square {A B : E} {f g : A ⟶ B} (φ : f ⟶ g) :
    (ρ_ f).hom ≫ φ = (φ ▷ 𝟙 B ≫ g ◁ 𝟙 (𝟙 B)) ≫ (ρ_ g).hom := by
  simp

/-- The inverse of the right unitor is natural. -/
theorem rightUnitor_inv_square {A B : E} {f g : A ⟶ B} (φ : f ⟶ g) :
    (ρ_ f).inv ≫ φ ▷ 𝟙 B ≫ g ◁ 𝟙 (𝟙 B) = φ ≫ (ρ_ g).inv := by
  simp

/-- The left unitor is natural. -/
theorem leftUnitor_square {A B : E} {f g : A ⟶ B} (φ : f ⟶ g) :
    (λ_ f).hom ≫ φ = (𝟙 (𝟙 A) ▷ f ≫ 𝟙 A ◁ φ) ≫ (λ_ g).hom := by
  simp

/-- The inverse of the left unitor is natural. -/
theorem leftUnitor_inv_square {A B : E} {f g : A ⟶ B} (φ : f ⟶ g) :
    (λ_ f).inv ≫ 𝟙 (𝟙 A) ▷ f ≫ 𝟙 A ◁ φ = φ ≫ (λ_ g).inv := by
  simp

section Lift

variable {B : Type*} [Quiver B] (F : B ⥤q E) {a b c : FreeBicategory B}

/-- Extending a map of 1-cells to formal composites respects whiskering on the left. -/
theorem lift_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (FreeBicategory.lift F).map₂ (f ◁ η) = liftHom F f ◁ (FreeBicategory.lift F).map₂ η := by
  obtain ⟨η⟩ := η
  rfl

/-- Extending a map of 1-cells to formal composites respects whiskering on the right. -/
theorem lift_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (FreeBicategory.lift F).map₂ (η ▷ h) = (FreeBicategory.lift F).map₂ η ▷ liftHom F h := by
  obtain ⟨η⟩ := η
  rfl

/-- Extending a map of 1-cells to formal composites respects horizontal composition. -/
theorem lift_hcomp {f g : a ⟶ b} (η : f ⟶ g) {h l : b ⟶ c} (θ : h ⟶ l) :
    (FreeBicategory.lift F).map₂ (η ▷ h ≫ g ◁ θ) = (FreeBicategory.lift F).map₂ η ▷ liftHom F h ≫
      liftHom F g ◁ (FreeBicategory.lift F).map₂ θ := by
  rw [PrelaxFunctor.map₂_comp, lift_whiskerLeft, lift_whiskerRight]
  rfl

end Lift

/-- The strings of `n` composable 1-cells of a bicategory along the objects `a 0, …, a n`. -/
abbrev Str (a : Fin (n + 1) → E) : Type v :=
  ∀ t : Fin n, (a t.castSucc ⟶ a t.succ)

namespace Str

variable {a : Fin (n + 1) → E}

/-- The members of an identity of strings are identities. -/
theorem eqToHom_apply {x y : Str a} (h : x = y) (t : Fin n) :
    (eqToHom h : x ⟶ y) t = eqToHom (congrFun h t) :=
  Functor.eqToHom_proj h t

/-- The member of a string at an arrow of `{0, …, n}`. -/
def edge (x : Str a) : ∀ {i j : Chain n}, Chain.Step i j → (a i ⟶ a j)
  | _, _, ⟨t, rfl, rfl⟩ => x t

/-- A string as a map from the arrows of `{0, …, n}` to the 1-cells of the bicategory. -/
abbrev toPrefunctor (x : Str a) : Chain n ⥤q E where
  obj := a
  map e := x.edge e

/-- The 2-cell between the members of two strings at an arrow of `{0, …, n}`. -/
def edgeHom {x y : Str a} (f : x ⟶ y) : ∀ {i j : Chain n} (e : Chain.Step i j), x.edge e ⟶ y.edge e
  | _, _, ⟨t, rfl, rfl⟩ => f t

/-- The 2-cells between the formal composites of two strings that are given by 2-cells between their
members. -/
def mapHom {x y : Str a} (f : x ⟶ y) : ∀ {i j : Chain n} (v : FreeBicategory.Hom i j),
    liftHom x.toPrefunctor v ⟶ liftHom y.toPrefunctor v
  | _, _, .of e => edgeHom f e
  | _, _, .id _ => 𝟙 _
  | _, _, .comp v v' => mapHom f v ▷ _ ≫ _ ◁ mapHom f v'

/-- Identities between the members of a string give identities between the composites. -/
theorem mapHom_id (x : Str a) {i j : Chain n} (v : FreeBicategory.Hom i j) :
    mapHom (𝟙 x) v = 𝟙 _ := by
  induction v with
  | of e => obtain ⟨t, rfl, rfl⟩ := e; rfl
  | id => rfl
  | comp v v' h h' => simp [mapHom, h, h']

/-- The 2-cells between the formal composites are compatible with composition. -/
theorem mapHom_comp {x y z : Str a} (f : x ⟶ y) (g : y ⟶ z) {i j : Chain n}
    (v : FreeBicategory.Hom i j) : mapHom (f ≫ g) v = mapHom f v ≫ mapHom g v := by
  induction v with
  | of e => obtain ⟨t, rfl, rfl⟩ := e; rfl
  | id => exact (Category.comp_id _).symm
  | comp v v' h h' => simp [mapHom, h, h', whisker_exchange_assoc]

/-- The 2-cell between empty composites is an identity. -/
@[simp]
theorem mapHom_one {x y : Str a} (f : x ⟶ y) (i : FreeBicategory (Chain n)) :
    mapHom f (𝟙 i) = 𝟙 (𝟙 (a i)) :=
  rfl

/-- The 2-cell between composites of formal composites is a horizontal composite. -/
@[simp]
theorem mapHom_mul {x y : Str a} (f : x ⟶ y) {i j l : FreeBicategory (Chain n)} (v : i ⟶ j)
    (v' : j ⟶ l) : mapHom f (v ≫ v') = mapHom f v ▷ liftHom x.toPrefunctor v' ≫
      liftHom y.toPrefunctor v ◁ mapHom f v' :=
  rfl

/-- The 2-cells between formal composites are natural in the members of the string. -/
theorem map₂_mapHom {x y : Str a} (f : x ⟶ y) {i j : FreeBicategory (Chain n)} {v v' : i ⟶ j}
    (η : v ⟶ v') :
    (FreeBicategory.lift x.toPrefunctor).map₂ η ≫ mapHom f v' =
      mapHom f v ≫ (FreeBicategory.lift y.toPrefunctor).map₂ η := by
  rcases η with ⟨η'⟩
  clear η
  change liftHom₂ x.toPrefunctor η' ≫ mapHom f _ = mapHom f _ ≫ liftHom₂ y.toPrefunctor η'
  induction η' with
  | id => simp [liftHom₂]
  | vcomp η θ h h' =>
    rw [liftHom₂, liftHom₂, Category.assoc, h', ← Category.assoc, h, Category.assoc]
  | whisker_left v η h => exact whiskerLeft_square _ h
  | whisker_right v η h => exact whiskerRight_square _ h
  | associator => simp [liftHom₂]
  | associator_inv => simp [liftHom₂]
  | right_unitor => simp [liftHom₂]
  | right_unitor_inv => simp [liftHom₂]
  | left_unitor => simp [liftHom₂]
  | left_unitor_inv => simp [liftHom₂]

/-- The composites of the members of the strings along a formal composite, as a functor. -/
@[simps]
def compose (a : Fin (n + 1) → E) {i j : Chain n} (v : FreeBicategory.Hom i j) :
    Str a ⥤ (a i ⟶ a j) where
  obj x := liftHom x.toPrefunctor v
  map f := mapHom f v
  map_id x := mapHom_id x v
  map_comp f g := mapHom_comp f g v

/-- For a monotone map `γ` from `{0, …, m}` to `{0, …, n}`, the functor that sends a string of `n`
composable 1-cells to the string of its `m` composites over the intervals from `γ (s - 1)` to
`γ s`. -/
noncomputable def coarsen (a : Fin (n + 1) → E) (γ : Fin (m + 1) →o Fin (n + 1)) :
    Str a ⥤ Str (a ∘ γ) :=
  Functor.pi' fun s => compose a (Chain.word (γ.monotone (Fin.castSucc_lt_succ (i := s)).le))

end Str

namespace Chain

/-- The formal composite over the interval from `γ (s - 1)` to `γ s`. -/
noncomputable def substEdge (γ : Fin (m + 1) →o Fin (n + 1)) :
    ∀ {i j : Chain m}, Step i j → FreeBicategory.Hom (B := Chain n) (γ i) (γ j)
  | _, _, ⟨s, rfl, rfl⟩ => word (γ.monotone (Fin.castSucc_lt_succ (i := s)).le)

/-- A monotone map `γ` from `{0, …, m}` to `{0, …, n}` sends the arrows of `{0, …, m}` to formal
composites of arrows of `{0, …, n}`. -/
noncomputable abbrev subst (γ : Fin (m + 1) →o Fin (n + 1)) :
    Chain m ⥤q FreeBicategory (Chain n) where
  obj := γ
  map e := substEdge γ e

end Chain

namespace Str

variable {a : Fin (n + 1) → E} (γ : Fin (m + 1) →o Fin (n + 1))

/-- A member of the coarser string is the formal composite that it stands for. -/
noncomputable def edgeIso (x : Str a) : ∀ {i j : Chain m} (e : Chain.Step i j),
    ((coarsen a γ).obj x).edge e ≅ liftHom x.toPrefunctor (Chain.substEdge γ e)
  | _, _, ⟨_, rfl, rfl⟩ => Iso.refl _

/-- The composites of members of the coarser string are composites of members of the string. -/
noncomputable def substIso (x : Str a) : ∀ {i j : Chain m} (v : FreeBicategory.Hom i j),
    liftHom ((coarsen a γ).obj x).toPrefunctor v ≅
      liftHom x.toPrefunctor (liftHom (Chain.subst γ) v)
  | _, _, .of e => edgeIso γ x e
  | _, _, .id _ => Iso.refl _
  | _, _, .comp v v' => whiskerRightIso (substIso x v) _ ≪≫ whiskerLeftIso _ (substIso x v')

/-- The composites of members of the coarser string are composites of members of the string. -/
theorem liftHom_coarsen (x : Str a) {i j : Chain m} (v : FreeBicategory.Hom i j) :
    liftHom ((coarsen a γ).obj x).toPrefunctor v =
      liftHom x.toPrefunctor (liftHom (Chain.subst γ) v) := by
  induction v with
  | of e => obtain ⟨s, rfl, rfl⟩ := e; rfl
  | id => rfl
  | comp v v' h h' => exact congrArg₂ (· ≫ ·) h h'

/-- The identification of composites with composites of composites is an identity. -/
theorem substIso_hom (x : Str a) {i j : Chain m} (v : FreeBicategory.Hom i j) :
    (substIso γ x v).hom = eqToHom (liftHom_coarsen γ x v) := by
  induction v with
  | of e => obtain ⟨s, rfl, rfl⟩ := e; rfl
  | id => rfl
  | comp v v' h h' =>
    exact (congrArg₂ (fun α β => α ▷ _ ≫ _ ◁ β) h h').trans (eqToHom_hcomp _ _)

/-- The identification of composites with composites of composites is natural in the string. -/
theorem mapHom_substIso {x y : Str a} (f : x ⟶ y) {i j : Chain m} (v : FreeBicategory.Hom i j) :
    mapHom ((coarsen a γ).map f) v ≫ (substIso γ y v).hom =
      (substIso γ x v).hom ≫ mapHom f (liftHom (Chain.subst γ) v) := by
  induction v with
  | of e =>
    obtain ⟨t, rfl, rfl⟩ := e
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | id => rfl
  | comp v v' h h' => exact hcomp_square h h'

/-- The identification of composites with composites of composites is natural in the formal
composite. -/
theorem map₂_substIso (x : Str a) {i j : FreeBicategory (Chain m)} {v v' : i ⟶ j} (η : v ⟶ v') :
    (FreeBicategory.lift ((coarsen a γ).obj x).toPrefunctor).map₂ η ≫ (substIso γ x v').hom =
      (substIso γ x v).hom ≫ (FreeBicategory.lift x.toPrefunctor).map₂
        ((FreeBicategory.lift (Chain.subst γ)).map₂ η) := by
  rcases η with ⟨η'⟩
  clear η
  induction η' with
  | id => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | vcomp η θ h h' =>
    exact (Category.assoc _ _ _).trans ((congrArg _ h').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
        (congrArg _ ((FreeBicategory.lift x.toPrefunctor).map₂_comp _ _).symm)))))
  | whisker_left v η h =>
    exact (whiskerLeft_square _ h).trans (congrArg _ (lift_whiskerLeft x.toPrefunctor
      (liftHom (Chain.subst γ) v) ((FreeBicategory.lift (Chain.subst γ)).map₂ η.mk)).symm)
  | whisker_right v η h =>
    exact (whiskerRight_square _ h).trans (congrArg _ (lift_whiskerRight x.toPrefunctor
      ((FreeBicategory.lift (Chain.subst γ)).map₂ η.mk) (liftHom (Chain.subst γ) v)).symm)
  | associator f g h =>
    change (α_ _ _ _).hom ≫ (_ ▷ _ ≫ _ ◁ (_ ▷ _ ≫ _ ◁ _)) =
      ((_ ▷ _ ≫ _ ◁ _) ▷ _ ≫ _ ◁ _) ≫ (α_ _ _ _).hom
    simp
  | associator_inv f g h =>
    change (α_ _ _ _).inv ≫ ((_ ▷ _ ≫ _ ◁ _) ▷ _ ≫ _ ◁ _) =
      (_ ▷ _ ≫ _ ◁ (_ ▷ _ ≫ _ ◁ _)) ≫ (α_ _ _ _).inv
    simp
  | right_unitor f => exact rightUnitor_square _
  | right_unitor_inv f => exact rightUnitor_inv_square _
  | left_unitor f => exact leftUnitor_square _
  | left_unitor_inv f => exact leftUnitor_inv_square _

end Str

namespace Chain

/-- The formal composite over an interval of formal composites over smaller intervals is the one
over the large interval. -/
noncomputable def substWordIso (γ : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)} (h : i ≤ j) :
    liftHom (subst γ) (word h) ≅ word (γ.monotone h) :=
  isoOfHom _ _

end Chain

namespace Str

variable (a : Fin (n + 1) → E) (γ : Fin (m + 1) →o Fin (n + 1)) (δ : Fin (p + 1) →o Fin (m + 1))

/-- The composites over intervals of composites over smaller intervals are the composites over the
large intervals. -/
noncomputable def coarsenComp : coarsen a γ ⋙ coarsen (a ∘ γ) δ ≅ coarsen a (γ.comp δ) :=
  NatIso.ofComponents
    (fun x => Pi.isoMk fun r => eqToIso (liftHom_coarsen γ x _) ≪≫
      (FreeBicategory.lift x.toPrefunctor).map₂Iso
        (Chain.substWordIso γ (δ.monotone Fin.castSucc_lt_succ.le)))
    fun {x y} f => funext fun r => by
      have h := (congrArg (_ ≫ ·) (substIso_hom γ y _).symm).trans ((mapHom_substIso γ f
        (Chain.word (δ.monotone (Fin.castSucc_lt_succ (i := r)).le))).trans
          (congrArg (· ≫ _) (substIso_hom γ x _)))
      have h' := map₂_mapHom f (Chain.substWordIso γ
        (δ.monotone (Fin.castSucc_lt_succ (i := r)).le)).hom
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        ((Category.assoc _ _ _).trans ((congrArg _ h'.symm).trans (Category.assoc _ _ _).symm)))

/-- The members of the identification of composites of composites with composites. -/
theorem coarsenComp_hom_app_apply (x : Str a) (r : Fin p) : (coarsenComp a γ δ).hom.app x r =
    (substIso γ x (Chain.word (δ.monotone Fin.castSucc_lt_succ.le))).hom ≫
      (FreeBicategory.lift x.toPrefunctor).map₂
        (Chain.substWordIso γ (δ.monotone (Fin.castSucc_lt_succ (i := r)).le)).hom :=
  congrArg (· ≫ _) (substIso_hom γ x _).symm

variable {a}

/-- Replacing arrows by formal composites twice is doing so once. -/
noncomputable def _root_.ComparisonTheorems.TCPresentation.Chain.substSubst {i j : Chain p}
    (v : FreeBicategory.Hom i j) :
    liftHom (Chain.subst γ) (liftHom (Chain.subst δ) v) ≅ liftHom (Chain.subst (γ.comp δ)) v :=
  Chain.isoOfHom _ _

/-- The identification of composites of composites with composites, applied to the members of a
string, is compatible with formal composites. -/
theorem mapHom_coarsenComp (x : Str a) {i j : Chain p} (v : FreeBicategory.Hom i j) :
    mapHom ((coarsenComp a γ δ).hom.app x) v ≫ (substIso (γ.comp δ) x v).hom =
      (substIso δ ((coarsen a γ).obj x) v).hom ≫ (substIso γ x (liftHom (Chain.subst δ) v)).hom ≫
        (FreeBicategory.lift x.toPrefunctor).map₂ (Chain.substSubst γ δ v).hom := by
  induction v with
  | of e =>
    obtain ⟨r, rfl, rfl⟩ := e
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (coarsenComp_hom_app_apply a γ δ x r).trans (congrArg (fun u => (substIso γ x
      (Chain.word (δ.monotone (Fin.castSucc_lt_succ (i := r)).le))).hom ≫
        (FreeBicategory.lift x.toPrefunctor).map₂ u) ?_)
    exact Chain.hom_eq _ _
  | id i =>
    have e := congrArg (FreeBicategory.lift x.toPrefunctor).map₂
      (Chain.hom_eq (Chain.substSubst γ δ (.id i)).hom (𝟙 _))
    exact (Category.id_comp (𝟙 (𝟙 _))).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
      (e.trans ((FreeBicategory.lift x.toPrefunctor).map₂_id _)))).symm
  | comp v v' h h' =>
    have e := congrArg (FreeBicategory.lift x.toPrefunctor).map₂
      (Chain.hom_eq (Chain.substSubst γ δ (v.comp v')).hom
        ((Chain.substSubst γ δ v).hom ▷ _ ≫ _ ◁ (Chain.substSubst γ δ v').hom))
    refine (hcomp_comp _ _ _ _).trans (Eq.trans ?_ (congrArg (fun t => _ ≫ _ ≫ t)
      (e.trans (lift_hcomp _ _ _)).symm))
    refine Eq.trans ?_ (congrArg (fun t => _ ≫ t) (hcomp_comp _ _ _ _)).symm
    refine Eq.trans ?_ (hcomp_comp _ _ _ _).symm
    exact congrArg₂ (fun α β => α ▷ _ ≫ _ ◁ β) h h'

/-- The identifications of composites of composites are associative. -/
theorem coarsenComp_assoc {q : ℕ} (ε : Fin (q + 1) →o Fin (p + 1)) (x : Str a) :
    (coarsen (a ∘ γ ∘ δ) ε).map ((coarsenComp a γ δ).hom.app x) ≫
        (coarsenComp a (γ.comp δ) ε).hom.app x =
      (coarsenComp (a ∘ γ) δ ε).hom.app ((coarsen a γ).obj x) ≫
        (coarsenComp a γ (δ.comp ε)).hom.app x := by
  funext s
  have h := mapHom_coarsenComp γ δ x (Chain.word (ε.monotone (Fin.castSucc_lt_succ (i := s)).le))
  have h' := map₂_substIso γ x (Chain.substWordIso δ
    (ε.monotone (Fin.castSucc_lt_succ (i := s)).le)).hom
  refine (congrArg (_ ≫ ·) (coarsenComp_hom_app_apply a (γ.comp δ) ε x s)).trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) (coarsenComp_hom_app_apply (a ∘ γ) δ ε _ s).symm
      (coarsenComp_hom_app_apply a γ (δ.comp ε) x s).symm))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Eq.trans ?_
    (Category.assoc _ _ _).symm))
  refine (Category.assoc _ _ _).trans (congrArg _ ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _) h').symm.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg _ ?_) (Category.assoc _ _ _).symm)
  refine ((FreeBicategory.lift x.toPrefunctor).map₂_comp _ _).symm.trans (Eq.trans ?_
    ((FreeBicategory.lift x.toPrefunctor).map₂_comp _ _))
  exact congrArg _ (Chain.hom_eq _ _)

variable (a) in
/-- The intervals with one member do not change a string. -/
theorem coarsen_id : coarsen a OrderHom.id = 𝟭 (Str a) := by
  refine Functor.pi_ext _ _ fun t => ?_
  exact congrArg (compose a) (Chain.word_step t)

/-- The 2-cell of a formal composite of formal composites of single arrows is an identity. -/
theorem substIso_id (x : Str a) {i j : FreeBicategory (Chain n)} (v : i ⟶ j)
    (u : (liftHom (Chain.subst (OrderHom.id : Fin (n + 1) →o Fin (n + 1))) v : i ⟶ j) ⟶ v)
    (h : liftHom ((coarsen a OrderHom.id).obj x).toPrefunctor v = liftHom x.toPrefunctor v) :
    (substIso OrderHom.id x v).hom ≫ (FreeBicategory.lift x.toPrefunctor).map₂ u = eqToHom h := by
  have hx : (show Str a from (coarsen a OrderHom.id).obj x) = x :=
    congrArg (fun F : Str a ⥤ Str a => F.obj x) (coarsen_id a)
  have H : ∀ {i j : FreeBicategory (Chain n)} (w : i ⟶ j),
      liftHom ((coarsen a OrderHom.id).obj x).toPrefunctor w = liftHom x.toPrefunctor w :=
    fun {i j} w => @congrArg (Str a) (a i ⟶ a j) _ _ (fun y => liftHom y.toPrefunctor w) hx
  induction v with
  | of e =>
    obtain ⟨t, rfl, rfl⟩ := e
    refine (Category.id_comp _).trans ((congrArg (FreeBicategory.lift x.toPrefunctor).map₂
      (Chain.hom_eq u (eqToHom (Chain.word_step t)))).trans ?_)
    exact eqToHom_map ((FreeBicategory.lift x.toPrefunctor).mapFunctor _ _) _
  | id i =>
    refine (Category.id_comp _).trans ((congrArg (FreeBicategory.lift x.toPrefunctor).map₂
      (Chain.hom_eq u (𝟙 _))).trans ?_)
    exact (FreeBicategory.lift x.toPrefunctor).map₂_id _
  | comp v v' ih ih' =>
    have e := congrArg (FreeBicategory.lift x.toPrefunctor).map₂
      (Chain.hom_eq u ((Chain.isoOfHom _ _).hom ▷ _ ≫ _ ◁ (Chain.isoOfHom _ _).hom))
    refine (congrArg _ (e.trans (lift_hcomp _ _ _))).trans ((hcomp_comp _ _ _ _).trans ?_)
    exact (congrArg₂ (fun α β => α ▷ _ ≫ _ ◁ β) (ih _ (H v)) (ih' _ (H v'))).trans
      (eqToHom_hcomp _ _)

/-- Composites over intervals with one member are the members. -/
theorem substIso_step (x : Str a) (s : Fin m)
    {v : FreeBicategory.Hom (B := Chain m) s.castSucc s.succ} (hv : v = .of (Chain.Step.mk s))
    (u : liftHom (Chain.subst γ) v ⟶ (Chain.word (γ.monotone Fin.castSucc_lt_succ.le) :
      (show FreeBicategory (Chain n) from γ s.castSucc) ⟶ γ s.succ))
    (h : liftHom ((coarsen a γ).obj x).toPrefunctor v = (coarsen a γ).obj x s) :
    (substIso γ x v).hom ≫ (FreeBicategory.lift x.toPrefunctor).map₂ u = eqToHom h := by
  subst hv
  refine (Category.id_comp _).trans ((congrArg (FreeBicategory.lift x.toPrefunctor).map₂
    (Chain.hom_eq u (𝟙 _))).trans ?_)
  exact (FreeBicategory.lift x.toPrefunctor).map₂_id _

/-- The identification of composites of composites is an identity if the first intervals have one
member. -/
theorem coarsenComp_id_left (x : Str a) (h : (coarsen a γ).obj ((coarsen a OrderHom.id).obj x) =
    (coarsen a γ).obj x) : (coarsenComp a OrderHom.id γ).hom.app x = eqToHom h := by
  funext s
  exact (coarsenComp_hom_app_apply a OrderHom.id γ x s).trans
    ((substIso_id x _ _ (congrFun h s)).trans (eqToHom_apply h s).symm)

/-- The identification of composites of composites is an identity if the second intervals have one
member. -/
theorem coarsenComp_id_right (x : Str a)
    (h : (coarsen (a ∘ γ) OrderHom.id).obj ((coarsen a γ).obj x) = (coarsen a γ).obj x) :
    (coarsenComp a γ OrderHom.id).hom.app x = eqToHom h := by
  funext s
  exact (coarsenComp_hom_app_apply a γ OrderHom.id x s).trans
    ((substIso_step γ x s (Chain.word_step s) _ (congrFun h s)).trans (eqToHom_apply h s).symm)

/-! ### Strings with prescribed objects -/

variable {γ δ} {b : Fin (m + 1) → E} {c : Fin (p + 1) → E}

/-- For a monotone map `γ` from `{0, …, m}` to `{0, …, n}`, the functor that sends a string of `n`
composable 1-cells to the string of its `m` composites over the intervals from `γ (s - 1)` to `γ s`.
The objects of the strings are prescribed. -/
noncomputable def restrict (γ : Fin (m + 1) →o Fin (n + 1)) (h : a ∘ γ = b) : Str a ⥤ Str b :=
  h ▸ coarsen a γ

/-- The composites of composites are the composites over the large intervals. -/
noncomputable def restrictComp {ε : Fin (p + 1) →o Fin (n + 1)} : ∀ (h : a ∘ γ = b) (h' : b ∘ δ = c)
    (h'' : a ∘ ε = c) (_ : γ.comp δ = ε), restrict γ h ⋙ restrict δ h' ≅ restrict ε h''
  | rfl, rfl, _, rfl => coarsenComp a γ δ

/-- The intervals with one member do not change a string. -/
theorem restrict_id {ι : Fin (n + 1) →o Fin (n + 1)} (h : a ∘ ι = a) (e : ι = OrderHom.id) :
    restrict ι h = 𝟭 (Str a) := by
  subst e
  exact coarsen_id a

/-- The identification of composites is an identity if the first intervals have one member. -/
theorem restrictComp_id_left {ι : Fin (n + 1) →o Fin (n + 1)} (h : a ∘ ι = a) (h' : a ∘ γ = b)
    (e : ι.comp γ = γ) (e' : ι = OrderHom.id) (x : Str a)
    (H : (restrict γ h').obj ((restrict ι h).obj x) = (restrict γ h').obj x) :
    (restrictComp h h' h' e).hom.app x = eqToHom H := by
  subst e' h'
  exact coarsenComp_id_left γ x H

/-- The identification of composites is an identity if the second intervals have one member. -/
theorem restrictComp_id_right {ι : Fin (m + 1) →o Fin (m + 1)} (h : a ∘ γ = b) (h' : b ∘ ι = b)
    (e : γ.comp ι = γ) (e' : ι = OrderHom.id) (x : Str a)
    (H : (restrict ι h').obj ((restrict γ h).obj x) = (restrict γ h).obj x) :
    (restrictComp h h' h e).hom.app x = eqToHom H := by
  subst e' h
  exact coarsenComp_id_right γ x H

/-- The identifications of composites of composites are associative. -/
theorem restrictComp_assoc {q : ℕ} {d : Fin (q + 1) → E} {ε : Fin (q + 1) →o Fin (p + 1)}
    {γδ : Fin (p + 1) →o Fin (n + 1)} {δε : Fin (q + 1) →o Fin (m + 1)}
    {γδε : Fin (q + 1) →o Fin (n + 1)} (h₁ : a ∘ γ = b) (h₂ : b ∘ δ = c) (h₃ : c ∘ ε = d)
    (h₁₂ : a ∘ γδ = c) (h₂₃ : b ∘ δε = d) (h₁₂₃ : a ∘ γδε = d) (e₁₂ : γ.comp δ = γδ)
    (e₂₃ : δ.comp ε = δε) (e : γδ.comp ε = γδε) (e' : γ.comp δε = γδε) (x : Str a) :
    (restrict ε h₃).map ((restrictComp h₁ h₂ h₁₂ e₁₂).hom.app x) ≫
        (restrictComp h₁₂ h₃ h₁₂₃ e).hom.app x =
      (restrictComp h₂ h₃ h₂₃ e₂₃).hom.app ((restrict γ h₁).obj x) ≫
        (restrictComp h₁ h₂₃ h₁₂₃ e').hom.app x := by
  subst h₁ h₂ h₃ e₁₂ e₂₃ e
  exact coarsenComp_assoc γ δ ε x

end Str

end ComparisonTheorems.TCPresentation
