import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Free.GapMaps
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.KanFamilies
import Canon.Lemmas.InfinityCat.SectionKan.Stage
import Canon.Lemmas.InfinityCat.NerveBijective
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The hull of an object over the interval

An object over the interval `[1]` is a row of zeros followed by a row of ones.  If it has both, it
has a gap between the last zero and the first one.  The hull of an object has one more zero after
the zeros and one more one before the ones.  It is universal: a map from an object with both ends,
in the opposite category, factors through exactly one map to the hull that keeps the gap.

The maps that keep the gap form a part of a collage, which has all maps at a later time.

## Main definitions and results

* `Checks.MoritaMapping.IsEnd`: the objects at the ends of the interval.
* `Checks.MoritaMapping.OverInterval.hull`, `Checks.MoritaMapping.existsUnique_hull`: the hull.
* `Checks.MoritaMapping.isInert_toHull_comp`, `Checks.MoritaMapping.isInert_hull`: inert maps.
* `Checks.MoritaMapping.Collage`, `Checks.MoritaMapping.exists_gapIso`: the collage.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace Checks.MoritaMapping

namespace OverInterval

variable {x y z : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)}

/-- The number of letters after the first one. -/
abbrev len (x : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) : ℕ := (x.left.shape 0).len

/-- The number of zeros. -/
def zeros (x : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) : ℕ :=
  (Finset.univ.filter fun i : Fin (len x + 1) => (x.hom 0).toOrderHom i = (0 : Fin 2)).card

theorem zeros_le (x : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) : zeros x ≤ len x + 1 :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- The letters before the last zero are zeros. -/
theorem hom_eq_zero_iff (i : Fin (len x + 1)) :
    (x.hom 0).toOrderHom i = (0 : Fin 2) ↔ (i : ℕ) < zeros x := by
  constructor
  · intro h
    have h' : Finset.Iic i ⊆ Finset.univ.filter fun i : Fin (len x + 1) =>
        (x.hom 0).toOrderHom i = (0 : Fin 2) := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, le_antisymm
        (((x.hom 0).toOrderHom.monotone (Finset.mem_Iic.1 hj)).trans h.le) (Fin.zero_le _)⟩
    have := Finset.card_le_card h'
    rw [Fin.card_Iic] at this
    exact this
  · intro h
    by_contra h₀
    have h' : (Finset.univ.filter fun i : Fin (len x + 1) =>
        (x.hom 0).toOrderHom i = (0 : Fin 2)) ⊆ Finset.Iio i := fun j hj =>
      Finset.mem_Iio.2 (lt_of_not_ge fun hij => h₀ (le_antisymm
        (((x.hom 0).toOrderHom.monotone hij).trans (Finset.mem_filter.1 hj).2.le) (Fin.zero_le _)))
    have := Finset.card_le_card h'
    rw [Fin.card_Iio] at this
    exact absurd h this.not_gt

/-- The place of a letter under a map. -/
def value (f : x ⟶ y) (n : ℕ) : ℕ :=
  (f.left 0).toOrderHom ⟨min n (len x), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem value_le (f : x ⟶ y) (n : ℕ) : value f n ≤ len y :=
  Nat.le_of_lt_succ ((f.left 0).toOrderHom _).2

theorem value_mono (f : x ⟶ y) {m n : ℕ} (h : m ≤ n) : value f m ≤ value f n :=
  (f.left 0).toOrderHom.monotone (min_le_min_right _ h)

theorem value_lt_zeros (f : x ⟶ y) {n : ℕ} (h : n ≤ len x) : value f n < zeros y ↔ n < zeros x := by
  let i : Fin (len x + 1) := ⟨min n (len x), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hi : (i : ℕ) = n := min_eq_left h
  refine (hom_eq_zero_iff ((f.left 0).toOrderHom i)).symm.trans
    (Iff.trans ?_ ((hom_eq_zero_iff i).trans (by rw [hi])))
  have h := congrArg (fun g : x.left ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌ => (g 0).toOrderHom i)
    (Over.w f)
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem value_comp (f : x ⟶ y) (g : y ⟶ z) (n : ℕ) : value (f ≫ g) n = value g (value f n) :=
  congrArg (fun i => ((g.left 0).toOrderHom i : ℕ)) (Fin.ext (min_eq_left (value_le f n)).symm)

theorem hom_ext {f g : x ⟶ y} (h : ∀ n ≤ len x, value f n = value g n) : f = g := by
  refine Over.OverMorphism.ext (funext fun k => ?_)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
  have h' := h i (Nat.le_of_lt_succ i.2)
  have hi : (⟨min i (len x), Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (len x + 1)) = i :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2))
  rwa [value, value, hi] at h'

/-- Maps over the interval are monotone maps that keep the zeros and the ones. -/
def mkHom (φ : ℕ → ℕ) (h₁ : ∀ n ≤ len x, φ n ≤ len y) (h₂ : ∀ m n, m ≤ n → n ≤ len x → φ m ≤ φ n)
    (h₃ : ∀ n ≤ len x, φ n < zeros y ↔ n < zeros x) : x ⟶ y :=
  Over.homMk (Fin.cases (SimplexCategory.Hom.mk
    ⟨fun i => ⟨φ i, Nat.lt_succ_of_le (h₁ i (Nat.le_of_lt_succ i.2))⟩,
      fun i j h => h₂ i j h (Nat.le_of_lt_succ j.2)⟩) nofun) <| by
    refine funext fun k => ?_
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    have key : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b := by decide
    exact key _ _ ((hom_eq_zero_iff (x := y) ⟨φ i, _⟩).trans
      ((h₃ i (Nat.le_of_lt_succ i.2)).trans (hom_eq_zero_iff i).symm))

theorem value_mkHom {φ : ℕ → ℕ} (h₁ : ∀ n ≤ len x, φ n ≤ len y)
    (h₂ : ∀ m n, m ≤ n → n ≤ len x → φ m ≤ φ n) (h₃ : ∀ n ≤ len x, φ n < zeros y ↔ n < zeros x)
    {n : ℕ} (h : n ≤ len x) : value (mkHom φ h₁ h₂ h₃) n = φ n :=
  congrArg φ (min_eq_left h)

/-- The hull of an object over the interval: it has one more zero, after the zeros, and one more
one, before the ones. -/
def hull (x : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) :
    Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :=
  Over.mk (Y := DeltaN.of fun _ => ⦋len x + 2⦌) fun _ => SimplexCategory.Hom.mk
    ⟨fun i => if (i : ℕ) ≤ zeros x then (0 : Fin 2) else 1, fun i j hij => by
      have h : (i : ℕ) ≤ j := hij
      dsimp only
      split_ifs with h₁ h₂ h₃
      exacts [le_rfl, Fin.zero_le _, absurd (h.trans h₃) h₁, le_rfl]⟩

theorem len_hull (x : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) : len (hull x) = len x + 2 := rfl

theorem zeros_hull (x : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) :
    zeros (hull x) = zeros x + 1 := by
  have h : ∀ i : Fin (len (hull x) + 1), (i : ℕ) < zeros (hull x) ↔ (i : ℕ) ≤ zeros x := fun i => by
    rw [← hom_eq_zero_iff]
    change (if (i : ℕ) ≤ zeros x then (0 : Fin 2) else 1) = 0 ↔ _
    split_ifs with h
    exacts [iff_of_true rfl h, iff_of_false (by decide) h]
  have h₁ := zeros_le x
  have h₂ := len_hull x
  have h₃ := (h ⟨zeros x, by omega⟩).2 le_rfl
  have h₄ := (h ⟨zeros x + 1, by omega⟩).1
  dsimp only at h₃ h₄
  omega

/-- The inclusion of an object in its hull. -/
def toHull (x : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) : x ⟶ hull x :=
  mkHom (fun n => if n < zeros x then n else n + 2)
    (fun n hn => by rw [len_hull]; split_ifs <;> omega)
    (fun m n h _ => by split_ifs <;> omega)
    fun n _ => by rw [zeros_hull]; split_ifs <;> omega

theorem value_toHull {n : ℕ} (h : n ≤ len x) :
    value (toHull x) n = if n < zeros x then n else n + 2 :=
  value_mkHom _ _ _ h

/-- A map to an object with zeros and ones extends to the hull: the new letters go to the last zero
and to the first one. -/
def fromHull (h₀ : 0 < zeros y) (h₁ : zeros y ≤ len y) (f : x ⟶ y) : hull x ⟶ y :=
  mkHom (fun n => if n < zeros x then value f n else if n = zeros x then zeros y - 1 else
      if n = zeros x + 1 then zeros y else value f (n - 2))
    (fun n hn => by
      have := value_le f n
      have := value_le f (n - 2)
      split_ifs <;> omega)
    (fun m n hmn hn => by
      rw [len_hull] at hn
      have := zeros_le x
      have h₂ := value_mono f hmn
      have h₃ := value_mono f (show m - 2 ≤ n - 2 by omega)
      have h₄ := value_lt_zeros f (n := m)
      have h₅ := value_lt_zeros f (n := n - 2)
      split_ifs <;> omega)
    fun n hn => by
      rw [len_hull] at hn
      rw [zeros_hull]
      have := zeros_le x
      have h₄ := value_lt_zeros f (n := n)
      have h₅ := value_lt_zeros f (n := n - 2)
      split_ifs <;> omega

theorem value_fromHull (h₀ : 0 < zeros y) (h₁ : zeros y ≤ len y) (f : x ⟶ y) {n : ℕ}
    (hn : n ≤ len x + 2) : value (fromHull h₀ h₁ f) n = if n < zeros x then value f n else
      if n = zeros x then zeros y - 1 else if n = zeros x + 1 then zeros y else value f (n - 2) :=
  value_mkHom _ _ _ hn

end OverInterval

open OverInterval

/-- An object over the interval lies at one of its ends. -/
def IsEnd (x : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ) : Prop :=
  nerveEquiv.symm x ∈ intervalEnds.{u}.obj (op ⦋0⦌)

theorem isEnd_iff {x : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ} :
    IsEnd x ↔ zeros x.unop = 0 ∨ zeros x.unop = len x.unop + 1 := by
  have key : IsEnd x ↔ ∃ e : Fin 2, ∀ i, (x.unop.hom 0).toOrderHom i = e := by
    refine (mem_intervalEnds_iff.trans ?_)
    constructor
    · rintro ⟨e, X, h⟩
      refine ⟨e, fun i => ?_⟩
      have h' : op ((DeltaN.endpointFunctor.{u} e).obj
          ((X : ComposableArrows _ 0).obj 0).unop) = x := Functor.congr_obj h 0
      subst h'
      rfl
    · rintro ⟨e, h⟩
      refine ⟨e, nerveEquiv.symm (op x.unop.left), ComposableArrows.ext₀
        (congrArg (fun φ : x.unop.left ⟶ DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌ => op (Over.mk φ))
          (funext fun k => ?_))⟩
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => (h i).symm))
  have hz := zeros_le x.unop
  have h₁ : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
  rw [key]
  constructor
  · rintro ⟨e, h⟩
    by_cases he : e = 0
    · have := (hom_eq_zero_iff (Fin.last _)).1 ((h _).trans he)
      rw [Fin.val_last] at this
      exact Or.inr (by omega)
    · have := (hom_eq_zero_iff 0).not.1 fun h' => he ((h 0).symm.trans h')
      rw [Fin.val_zero] at this
      exact Or.inl (by omega)
  · rintro (h | h)
    · exact ⟨1, fun i => h₁ _ fun h' => absurd ((hom_eq_zero_iff i).1 h') (by omega)⟩
    · exact ⟨0, fun i => (hom_eq_zero_iff i).2 (by
        have : (i : ℕ) < len x.unop + 1 := i.2
        omega)⟩

/-- A map keeps the gap if it sends the last zero and the first one to neighbours. -/
theorem gapMaps_iff {x y : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ} (f : x ⟶ y) :
    gapMaps f ↔ (0 < zeros y.unop → zeros y.unop ≤ len y.unop →
      value f.unop (zeros y.unop) = value f.unop (zeros y.unop - 1) + 1) := by
  have hv : ∀ i : Fin (len y.unop + 1),
      ((f.unop.left 0).toOrderHom i : ℕ) = value f.unop i := fun i =>
    congrArg (fun i => ((f.unop.left 0).toOrderHom i : ℕ))
      (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2)).symm)
  have h₁ : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
  constructor
  · intro h h₀ hl
    have h' := h ⟨zeros y.unop - 1, show zeros y.unop - 1 < len y.unop by omega⟩
      ((hom_eq_zero_iff _).2 (Nat.sub_lt h₀ one_pos))
      (h₁ _ ((hom_eq_zero_iff _).not.2
        (show ¬ zeros y.unop - 1 + 1 < zeros y.unop by omega)))
    rw [hv, hv, Fin.val_succ, Fin.val_castSucc, Nat.sub_add_cancel h₀] at h'
    exact h'
  · intro h i hi₀ hi₁
    have h₂ := (hom_eq_zero_iff i.castSucc).1 hi₀
    have h₃ := (hom_eq_zero_iff i.succ).not.1 fun h => absurd (h.symm.trans hi₁) (by decide)
    rw [Fin.val_castSucc] at h₂
    rw [Fin.val_succ] at h₃
    have h₄ : zeros y.unop = i + 1 := by omega
    have h₅ : (i : ℕ) < len y.unop := i.2
    have h' := h (by omega) (by omega)
    rw [h₄, Nat.add_sub_cancel] at h'
    rw [hv, hv, Fin.val_succ, Fin.val_castSucc, h']

theorem isInert_iff {x y : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)} (f : x ⟶ y) :
    DeltaN.IsInert f.left ↔ ∀ n ≤ len x, value f n = value f 0 + n := by
  have hv : ∀ i : Fin (len x + 1), ((f.left 0).toOrderHom i : ℕ) = value f i := fun i =>
    congrArg (fun i => ((f.left 0).toOrderHom i : ℕ))
      (Fin.ext (min_eq_left (Nat.le_of_lt_succ i.2)).symm)
  constructor
  · intro h n hn
    have h' := h 0 ⟨n, Nat.lt_succ_of_le hn⟩
    rwa [hv, hv] at h'
  · intro h k i
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact (hv i).trans ((h i (Nat.le_of_lt_succ i.2)).trans
      (congrArg (· + (i : ℕ)) (hv 0).symm))

variable {x y t : (Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌))ᵒᵖ}

theorem not_isEnd_iff : ¬ IsEnd x ↔ 0 < zeros x.unop ∧ zeros x.unop ≤ len x.unop := by
  have := zeros_le x.unop
  rw [isEnd_iff]
  omega

theorem not_isEnd_hull (x : Over (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)) : ¬ IsEnd (op (hull x)) := by
  have := zeros_le x
  rw [not_isEnd_iff, zeros_hull, len_hull]
  omega

/-- **The hull** of `x` is universal among the objects with both ends: a map from such an object to
`x` factors through exactly one map to the hull that keeps the gap. -/
theorem existsUnique_hull (ht : ¬ IsEnd t) (f : t ⟶ x) :
    ∃! g : t ⟶ op (hull x.unop), gapMaps g ∧ g ≫ (toHull x.unop).op = f := by
  obtain ⟨h₀, h₁⟩ := not_isEnd_iff.1 ht
  have hx := zeros_le x.unop
  refine ⟨(fromHull h₀ h₁ f.unop).op, ⟨(gapMaps_iff _).2 fun _ _ => ?_,
    Quiver.Hom.unop_inj (hom_ext fun n hn => ?_)⟩, fun g ⟨hg, hgf⟩ =>
      Quiver.Hom.unop_inj (hom_ext fun n hn => ?_)⟩
  · change value (fromHull h₀ h₁ f.unop) (zeros (hull x.unop)) =
      value (fromHull h₀ h₁ f.unop) (zeros (hull x.unop) - 1) + 1
    rw [zeros_hull, value_fromHull h₀ h₁ f.unop (by omega),
      value_fromHull h₀ h₁ f.unop (by omega)]
    split_ifs <;> omega
  · change value (toHull x.unop ≫ fromHull h₀ h₁ f.unop) n = value f.unop n
    change n ≤ len x.unop at hn
    rw [value_comp, value_toHull hn, value_fromHull h₀ h₁ f.unop (by split_ifs <;> omega)]
    by_cases h : n < zeros x.unop
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  · change value g.unop n = value (fromHull h₀ h₁ f.unop) n
    change n ≤ len x.unop + 2 at hn
    have h := (gapMaps_iff g).1 hg
    change 0 < zeros (hull x.unop) → zeros (hull x.unop) ≤ len x.unop + 2 →
      value g.unop (zeros (hull x.unop)) = value g.unop (zeros (hull x.unop) - 1) + 1 at h
    have hf : ∀ n ≤ len x.unop, value g.unop (if n < zeros x.unop then n else n + 2) =
        value f.unop n := fun n hn => by
      rw [← hgf, ← value_toHull hn]
      exact (value_comp _ _ n).symm
    have hl : len (hull x.unop) = len x.unop + 2 := rfl
    have h₂ := value_lt_zeros g.unop (n := zeros x.unop) (show _ ≤ len x.unop + 2 by omega)
    have h₃ := value_lt_zeros g.unop (n := zeros x.unop + 1) (show _ ≤ len x.unop + 2 by omega)
    change _ ↔ _ < zeros (hull x.unop) at h₂ h₃
    rw [zeros_hull] at h h₂ h₃
    rw [Nat.add_sub_cancel] at h
    rw [value_fromHull h₀ h₁ f.unop hn]
    split_ifs with h₄ h₅ h₆
    · rw [← hf n (by omega), if_pos h₄]
    · subst h₅
      omega
    · subst h₆
      omega
    · rw [← hf (n - 2) (by omega), if_neg (by omega), Nat.sub_add_cancel (by omega)]

/-- An inert map to an object at one end stays inert on the hull. -/
theorem isInert_toHull_comp (hy : IsEnd y) (f : x ⟶ y) (hf : DeltaN.IsInert f.unop.left) :
    DeltaN.IsInert ((toHull x.unop).op ≫ f).unop.left := by
  have h₁ := (isInert_iff f.unop).1 hf
  refine (isInert_iff (f.unop ≫ toHull x.unop)).2 fun n hn => ?_
  have hv : ∀ n, value (f.unop ≫ toHull x.unop) n =
      if value f.unop n < zeros x.unop then value f.unop n else value f.unop n + 2 := fun n => by
    rw [value_comp, value_toHull (value_le _ _)]
  have h₂ := value_lt_zeros f.unop hn
  have h₃ := value_lt_zeros f.unop (Nat.zero_le (len y.unop))
  have h₄ := h₁ n hn
  have h₅ := isEnd_iff.1 hy
  rw [hv, hv]
  split_ifs <;> omega

/-- The map between hulls that is induced by an inert map is inert. -/
theorem isInert_hull (hy : ¬ IsEnd y) (f : x ⟶ y) (hf : DeltaN.IsInert f.unop.left)
    (g : op (hull x.unop) ⟶ op (hull y.unop)) (hg : gapMaps g)
    (h : g ≫ (toHull y.unop).op = (toHull x.unop).op ≫ f) : DeltaN.IsInert g.unop.left := by
  obtain ⟨h₀, h₁⟩ := not_isEnd_iff.1 hy
  have h₂ := (isInert_iff f.unop).1 hf
  have hx := zeros_le x.unop
  have hfg : ∀ n ≤ len y.unop, value g.unop (if n < zeros y.unop then n else n + 2) =
      if value f.unop n < zeros x.unop then value f.unop n else value f.unop n + 2 := fun n hn => by
    rw [← value_toHull hn, ← value_toHull (value_le f.unop n)]
    refine (value_comp (toHull y.unop) g.unop n).symm.trans (Eq.trans ?_ (value_comp _ _ n))
    exact congrArg (fun φ => value φ n) (congrArg Quiver.Hom.unop h)
  have h₃ := (gapMaps_iff g).1 hg
  change 0 < zeros (hull y.unop) → zeros (hull y.unop) ≤ len y.unop + 2 →
    value g.unop (zeros (hull y.unop)) = value g.unop (zeros (hull y.unop) - 1) + 1 at h₃
  have h₄ := value_lt_zeros g.unop (n := zeros y.unop) (show _ ≤ len y.unop + 2 by omega)
  have h₅ := value_lt_zeros g.unop (n := zeros y.unop + 1) (show _ ≤ len y.unop + 2 by omega)
  change _ < zeros (hull x.unop) ↔ _ < zeros (hull y.unop) at h₄ h₅
  rw [zeros_hull] at h₃
  rw [zeros_hull, zeros_hull] at h₄ h₅
  rw [Nat.add_sub_cancel] at h₃
  have h₆ := fun n hn => value_lt_zeros f.unop (n := n) hn
  have h₇ := hfg 0 (Nat.zero_le _)
  rw [if_pos h₀, if_pos ((h₆ 0 (Nat.zero_le _)).2 h₀)] at h₇
  have h₈ := h₂ (zeros y.unop) h₁
  have h₉ := h₂ (zeros y.unop - 1) (by omega)
  have h₁₀ := (h₆ (zeros y.unop) h₁)
  have h₁₁ := (h₆ (zeros y.unop - 1) (by omega))
  refine (isInert_iff g.unop).2 fun n hn => ?_
  change n ≤ len y.unop + 2 at hn
  rcases lt_trichotomy n (zeros y.unop) with hn' | rfl | hn'
  · have := hfg n (by omega)
    rw [if_pos hn', if_pos ((h₆ n (by omega)).2 hn'), h₂ n (by omega)] at this
    omega
  · omega
  · by_cases hn'' : n = zeros y.unop + 1
    · subst hn''
      omega
    · have := hfg (n - 2) (by omega)
      rw [if_neg (by omega), if_neg (by rw [h₆ _ (by omega)]; omega), h₂ _ (by omega),
        Nat.sub_add_cancel (by omega)] at this
      omega

/-- There is no map from an object at one end to an object with both ends. -/
theorem IsEnd.of_hom (f : x ⟶ y) (hx : IsEnd x) : IsEnd y := by
  have h₀ := value_lt_zeros f.unop (Nat.zero_le (len y.unop))
  have h₁ := value_lt_zeros f.unop (le_refl (len y.unop))
  have h₂ := value_le f.unop (len y.unop)
  have h₃ := zeros_le y.unop
  have h₄ := isEnd_iff.1 hx
  refine isEnd_iff.2 ?_
  omega

theorem gapMaps_of_isEnd (f : x ⟶ y) (hy : IsEnd y) : gapMaps f :=
  (gapMaps_iff f).2 fun h₀ h₁ => absurd hy (not_isEnd_iff.2 ⟨h₀, h₁⟩)

/-- The collage: at time `0` the objects with both ends and the maps that keep the gap, at time `1`
all objects over the interval. -/
abbrev Collage : Type u := SectionKan.Stage (fun x => ¬ IsEnd.{u} x) gapMaps.{u}

/-- The objects at time `0` and those at the ends of the interval. -/
def Collage.IsGap : ObjectProperty Collage.{u} := fun q => q.time = 0 ∨ IsEnd q.obj

open Classical in
/-- The maps that keep the gap, as a part of the collage. -/
def toCollage : WideSubcategory gapMaps.{u} ⥤ Collage.IsGap.{u}.FullSubcategory where
  obj x := ⟨⟨x.obj, if IsEnd x.obj then 1 else 0, fun h h' => by
    rw [if_pos h'] at h
    exact absurd h (by decide)⟩, by
      by_cases h : IsEnd x.obj
      · exact Or.inr h
      · exact Or.inl (if_neg h)⟩
  map {x y} f := ObjectProperty.homMk ⟨f.hom, by
    change (if IsEnd x.obj then (1 : Fin 2) else 0) ≤ if IsEnd y.obj then 1 else 0
    split_ifs with h₁ h₂ h₂
    exacts [le_rfl, absurd (h₁.of_hom f.hom) h₂, Fin.zero_le _, le_rfl], fun _ => f.property⟩

/-- The maps that keep the gap are the part of the collage at time `0` and at the ends. -/
theorem exists_gapIso :
    ∃ e : nerve (WideSubcategory gapMaps.{u}) ≅ nerve Collage.IsGap.{u}.FullSubcategory,
      e.hom ≫ nerveMap (Collage.IsGap.ι ⋙ SectionKan.Stage.proj _ _) =
        nerveMap (wideSubcategoryInclusion gapMaps.{u}) := by
  have : IsIso (nerveMap toCollage.{u}) := isIso_nerveMap_of_bijective _
    ⟨fun x y h => ?_, fun q => ?_⟩ fun x y => ⟨fun f g h => ?_, fun f => ?_⟩
  · exact ⟨asIso (nerveMap toCollage), rfl⟩
  · exact WideSubcategory.ext (congrArg (fun q : Collage.IsGap.FullSubcategory => q.obj.obj) h)
  · refine ⟨⟨q.obj.obj⟩, ObjectProperty.FullSubcategory.ext (SectionKan.Stage.ext rfl ?_)⟩
    by_cases h : IsEnd q.obj.obj
    · have key : ∀ a : Fin 2, a ≠ 0 → 1 = a := by decide
      exact (if_pos h).trans (key _ fun h' => q.obj.mem h' h)
    · exact (if_neg h).trans (q.property.resolve_right h).symm
  · exact WideSubcategory.hom_ext _ (congrArg (fun φ => φ.hom.1) h)
  · refine ⟨⟨f.hom.1, ?_⟩, rfl⟩
    by_cases h : IsEnd y.obj
    · exact gapMaps_of_isEnd _ h
    · exact f.hom.2.2 (if_neg h)

end Checks.MoritaMapping
