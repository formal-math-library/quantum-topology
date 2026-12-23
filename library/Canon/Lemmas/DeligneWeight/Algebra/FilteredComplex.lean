/-
Complexes with an increasing filtration, and the maps that are bijective on the graded pieces.
-/
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Abel

/-!
# Complexes with a weight filtration

A complex with a weight filtration is given here by one abelian group with a differential and by the
subgroups of the elements of each degree and of at most each weight.  All maps are additive, so that
extensions of scalars and complex conjugation are maps of such complexes.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex`: complexes with a weight filtration.
* `FurtherNotions.DeligneWeight.FilteredComplex.cocycles K n m l` and
  `FurtherNotions.DeligneWeight.FilteredComplex.coboundaries K n m l`: the elements that represent a
  cohomology class of degree `n` of the part of weights between `l` and `m`, and those that
  represent zero.
* `FurtherNotions.DeligneWeight.FilteredComplex.Hom.IsQuasiIso f`: the map `f` is bijective on the
  cohomology of the graded pieces.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.Hom.IsQuasiIso.bijectiveBetween`: such a map is
  bijective on the cohomology of the part of weights between any two numbers.
-/

namespace FurtherNotions.DeligneWeight

universe u v w

/-- A **complex with a weight filtration**: an abelian group with a differential, and its elements
of degree `n` and of weight at most `m`. -/
structure FilteredComplex where
  /-- The elements of all degrees. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  /-- The differential. -/
  d : carrier →+ carrier
  /-- The elements of degree `n` and of weight at most `m`. -/
  weight : ℤ → ℤ → AddSubgroup carrier
  d_d : ∀ x, d (d x) = 0
  monotone_weight : ∀ n, Monotone (weight n)
  d_mem : ∀ {n m x}, x ∈ weight n m → d x ∈ weight (n + 1) m

namespace FilteredComplex

instance : CoeSort FilteredComplex.{u} (Type u) := ⟨carrier⟩

instance (K : FilteredComplex.{u}) : AddCommGroup K := K.addCommGroup

section

variable (K : FilteredComplex.{u})

/-- The elements of degree `n` and weight at most `m` whose differentials have weight at most `l`:
the cocycles of the part of weights between `l` and `m`. -/
def cocycles (n m l : ℤ) : AddSubgroup K := K.weight n m ⊓ (K.weight (n + 1) l).comap K.d

/-- The elements of degree `n` that up to weight `l` are differentials of elements of weight at most
`m`: the coboundaries of the part of weights between `l` and `m`. -/
def coboundaries (n m l : ℤ) : AddSubgroup K := K.weight n l ⊔ (K.weight (n - 1) m).map K.d

end

variable {K : FilteredComplex.{u}} {n m l k : ℤ} {x y : K}

/-- The definition of the cocycles. -/
theorem mem_cocycles :
    x ∈ K.cocycles n m l ↔ x ∈ K.weight n m ∧ K.d x ∈ K.weight (n + 1) l := Iff.rfl

/-- A coboundary is the differential of an element of weight at most `m`, up to weight `l`. -/
theorem mem_coboundaries :
    x ∈ K.coboundaries n m l ↔ ∃ y ∈ K.weight (n - 1) m, x - K.d y ∈ K.weight n l := by
  rw [coboundaries, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, -, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨_, h, _, ⟨y, hy, rfl⟩, sub_add_cancel _ _⟩

/-- The filtration is increasing. -/
theorem weight_le (h : l ≤ m) : K.weight n l ≤ K.weight n m := K.monotone_weight n h

/-- The differential of an element of degree `n - 1` has degree `n`. -/
theorem d_mem_of_sub_one (hx : x ∈ K.weight (n - 1) m) : K.d x ∈ K.weight n m := by
  simpa using K.d_mem hx

/-- Elements of weight at most `l` are coboundaries of the part above `l`. -/
theorem mem_coboundaries_of_weight (hx : x ∈ K.weight n l) : x ∈ K.coboundaries n m l :=
  AddSubgroup.mem_sup_left hx

/-- The differentials of the elements of weight at most `m` are coboundaries. -/
theorem d_mem_coboundaries (hx : x ∈ K.weight n m) : K.d x ∈ K.coboundaries (n + 1) m l :=
  AddSubgroup.mem_sup_right ⟨x, by simpa using hx, rfl⟩

/-- A differential is a cocycle. -/
theorem d_mem_cocycles (hx : K.d x ∈ K.weight n m) : K.d x ∈ K.cocycles n m l :=
  ⟨hx, by simp [K.d_d, zero_mem]⟩

/-- Coboundaries are cocycles. -/
theorem coboundaries_le_cocycles (h : l ≤ m) : K.coboundaries n m l ≤ K.cocycles n m l := by
  refine sup_le (fun x hx => ⟨weight_le h hx, K.d_mem hx⟩) ?_
  rintro - ⟨x, hx, rfl⟩
  exact d_mem_cocycles (d_mem_of_sub_one hx)

/-- The cocycles grow with both weights. -/
theorem cocycles_mono {m' l' : ℤ} (hm : m ≤ m') (hl : l ≤ l') :
    K.cocycles n m l ≤ K.cocycles n m' l' :=
  fun _ hx => ⟨weight_le hm hx.1, weight_le hl hx.2⟩

/-- A **map of complexes with weight filtrations**: an additive map that commutes with the
differentials and respects the degrees and the weights. -/
structure Hom (K : FilteredComplex.{u}) (L : FilteredComplex.{v}) where
  /-- The map of the groups. -/
  toFun : K →+ L
  map_d' : ∀ x, toFun (K.d x) = L.d (toFun x)
  map_mem' : ∀ {n m x}, x ∈ K.weight n m → toFun x ∈ L.weight n m

namespace Hom

variable {L : FilteredComplex.{v}} {M : FilteredComplex.{w}}

instance : FunLike (Hom K L) K L where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (Hom K L) K L where
  map_add f := f.toFun.map_add
  map_zero f := f.toFun.map_zero

/-- A map of complexes commutes with the differentials. -/
theorem map_d (f : Hom K L) (x : K) : f (K.d x) = L.d (f x) := f.map_d' x

/-- A map of complexes respects the degrees and the weights. -/
theorem map_mem (f : Hom K L) (hx : x ∈ K.weight n m) : f x ∈ L.weight n m := f.map_mem' hx

/-- A map of complexes takes cocycles to cocycles. -/
theorem map_mem_cocycles (f : Hom K L) (hx : x ∈ K.cocycles n m l) : f x ∈ L.cocycles n m l :=
  ⟨f.map_mem hx.1, by simpa [map_d] using f.map_mem hx.2⟩

/-- A map of complexes takes coboundaries to coboundaries. -/
theorem map_mem_coboundaries (f : Hom K L) (hx : x ∈ K.coboundaries n m l) :
    f x ∈ L.coboundaries n m l := by
  obtain ⟨y, hy, h⟩ := mem_coboundaries.1 hx
  exact mem_coboundaries.2 ⟨f y, f.map_mem hy, by simpa [map_d] using f.map_mem h⟩

/-- The map `f` is **bijective on the cohomology** of the part of weights between `l` and `m`. -/
structure BijectiveBetween (f : Hom K L) (l m : ℤ) : Prop where
  mem_coboundaries : ∀ n, ∀ x ∈ K.cocycles n m l, f x ∈ L.coboundaries n m l →
    x ∈ K.coboundaries n m l
  exists_lift : ∀ n, ∀ y ∈ L.cocycles n m l, ∃ x ∈ K.cocycles n m l, y - f x ∈ L.coboundaries n m l

/-- The map `f` is a **quasi-isomorphism**: it is bijective on the cohomology of the graded
pieces. -/
def IsQuasiIso (f : Hom K L) : Prop := ∀ m, f.BijectiveBetween (m - 1) m

/-- The case of an empty part. -/
theorem BijectiveBetween.refl (f : Hom K L) (m : ℤ) : f.BijectiveBetween m m where
  mem_coboundaries _ _ hx _ := mem_coboundaries_of_weight hx.1
  exists_lift _ y hy :=
    ⟨0, zero_mem _, by simpa using mem_coboundaries_of_weight hy.1⟩

/-- Two adjacent parts give the union: this is the five lemma. -/
theorem BijectiveBetween.trans {f : Hom K L} (hl : f.BijectiveBetween l m)
    (hk : f.BijectiveBetween m k) (hlm : l ≤ m) (hmk : m ≤ k) : f.BijectiveBetween l k where
  mem_coboundaries n x hx hfx := by
    obtain ⟨v, hv, hfv⟩ := FilteredComplex.mem_coboundaries.1 hfx
    obtain ⟨x₂, hx₂, hx₁⟩ := FilteredComplex.mem_coboundaries.1 <|
      hk.mem_coboundaries n x (cocycles_mono le_rfl hlm hx) <|
        FilteredComplex.mem_coboundaries.2 ⟨v, hv, weight_le hlm hfv⟩
    have hv' : L.d (v - f x₂) ∈ L.weight n m := by
      rw [map_sub, ← map_d]
      simpa using sub_mem (f.map_mem hx₁) (weight_le hlm hfv)
    obtain ⟨x₃, hx₃, h₃⟩ := hk.exists_lift (n - 1) (v - f x₂) <|
      mem_cocycles.2 ⟨sub_mem hv (f.map_mem hx₂), by simpa using hv'⟩
    obtain ⟨w, hw, hu⟩ := FilteredComplex.mem_coboundaries.1 h₃
    have hx₃' : K.d x₃ ∈ K.weight n m := by simpa using hx₃.2
    obtain ⟨x₄, hx₄, h₄⟩ := FilteredComplex.mem_coboundaries.1 <|
      hl.mem_coboundaries n (x - K.d x₂ - K.d x₃)
        (mem_cocycles.2 ⟨sub_mem hx₁ hx₃', by simpa [K.d_d] using hx.2⟩) <|
        FilteredComplex.mem_coboundaries.2 ⟨_, hu, by simpa [map_d, L.d_d] using hfv⟩
    refine FilteredComplex.mem_coboundaries.2 ⟨x₂ + x₃ + x₄,
      add_mem (add_mem hx₂ hx₃.1) (weight_le hmk hx₄), ?_⟩
    rwa [map_add, map_add, ← sub_sub, ← sub_sub]
  exists_lift n y hy := by
    obtain ⟨x₁, hx₁, h₁⟩ := hk.exists_lift n y (cocycles_mono le_rfl hlm hy)
    obtain ⟨v, hv, hu⟩ := FilteredComplex.mem_coboundaries.1 h₁
    obtain ⟨x₂, hx₂, h₂⟩ := FilteredComplex.mem_coboundaries.1 <|
      hl.mem_coboundaries (n + 1) (K.d x₁) (d_mem_cocycles hx₁.2) <|
        FilteredComplex.mem_coboundaries.2 ⟨-(y - f x₁ - L.d v), by simpa using neg_mem hu, by
          simpa [map_d, L.d_d] using hy.2⟩
    rw [add_sub_cancel_right] at hx₂
    obtain ⟨x₃, hx₃, h₃⟩ := hl.exists_lift n (y - f x₁ - L.d v + f x₂) <|
      mem_cocycles.2 ⟨add_mem hu (f.map_mem hx₂), by
        have := sub_mem (mem_cocycles.1 hy).2 (f.map_mem h₂)
        simpa [map_d, L.d_d, sub_add] using this⟩
    obtain ⟨w, hw, h₄⟩ := FilteredComplex.mem_coboundaries.1 h₃
    refine ⟨x₁ - x₂ + x₃, add_mem
      (mem_cocycles.2 ⟨sub_mem hx₁.1 (weight_le hmk hx₂), by simpa using h₂⟩)
      (cocycles_mono hmk le_rfl hx₃), FilteredComplex.mem_coboundaries.2
        ⟨v + w, add_mem hv (weight_le hmk hw), ?_⟩⟩
    convert h₄ using 1
    simp only [map_add, map_sub]
    abel

/-- A quasi-isomorphism is bijective on the cohomology of the part of weights between any two
numbers. -/
theorem IsQuasiIso.bijectiveBetween {f : Hom K L} (hf : f.IsQuasiIso) (h : l ≤ m) :
    f.BijectiveBetween l m := by
  induction m, h using Int.leInduction with
  | base => exact .refl f l
  | succ m h ih => exact ih.trans (by simpa using hf (m + 1)) h (by omega)

end Hom

end FilteredComplex

end FurtherNotions.DeligneWeight
