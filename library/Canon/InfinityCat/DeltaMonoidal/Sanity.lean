import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.MonoidBar
import Canon.InfinityCat.Models.ThickPoint
import Canon.InfinityCat.NDelta.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.PresentablyMonoidal
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.DeltaMonoidal
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Presentable
import Canon.Lemmas.HigherCat.ClassifyingGamma
import Canon.Lemmas.InfinityCat.TruthValuesDelta
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaBaseChange
import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Mathlib.GroupTheory.EckmannHilton

/-!
# Tests for `Δⁿ`-monoidal infinity-categories

Inert, active and cellular morphisms of `Δⁿ` contain the identities and are closed under
composition; inert morphisms are cellular, and a morphism that is inert and active is an
identity.  The two outer faces of `[2]` are inert and not active, the inner face is active but
neither inert nor cellular, and the degeneracy of `[1]` is active and cellular but not inert.
There is exactly one active morphism from `[1]` to `[k]`, and every morphism of the simplex
category is an active morphism followed by an inert one.

The corolla is the vertex `([1], …, [1])` of `NDelta n`, and the edge of a cell of `I` is the
edge from `I` to the corolla of the inert morphism that picks out the cell.

With no tensor product the monoidal infinity-categories are the infinity-categories.
The identity of `NDelta n` is a `Δⁿ`-monoidal infinity-category, with one object; for `n ≥ 1`
the inclusions of the empty simplicial subset and of the vertex `([0], …, [0])` are not, and
every fibre of a `Δⁿ`-monoidal infinity-category has an object.  The fibres of a coCartesian
fibration and their products are quasicategories, so the Segal condition asks for an inverse of
each Segal map up to invertible natural transformations.  The nerve of the category of
elements of a functor from the opposite of `Δⁿ` to sets is a `Δⁿ`-monoidal infinity-category
exactly when the functor satisfies Segal's condition; the constant functor at a set with two
elements does not.  A monoid, commutative or not, gives a `Δ¹`-monoidal infinity-category
through its bar construction: its underlying infinity-category has the elements of the monoid
as objects, and its tensor product is the multiplication, in the order of the factors.  Two
compatible tensor products on an infinity-category whose fibres are sets are one commutative
multiplication (Eckmann–Hilton), and every commutative monoid arises in this way, with both
tensor products its multiplication.  The
truth values, with disjunction as each of `n` tensor products, are a `Δⁿ`-monoidal
infinity-category for every `n` whose underlying infinity-category is the poset of truth
values, which has a morphism that is not an identity.  So are the rational vector spaces, with the
tensor product over `ℚ` in each of the `n` directions; their underlying infinity-category has
equivalences that are not identities.  Every underlying monoidal
infinity-category of a `Δⁿ`-monoidal infinity-category, its pullback along the inclusion of an
axis, is a monoidal infinity-category.

The Segal maps are equivalences and need not be isomorphisms, and coCartesian lifts need not be
unique: the product of the base with the nerve of the category with two objects and exactly
one morphism between any two objects is a `Δⁿ`-monoidal infinity-category; for `n ≥ 1` its
Segal map over `([0], …, [0])` is an equivalence from an infinity-category with two objects to
a point, and every edge of the base has two different coCartesian lifts with the same source.
-/

namespace InfinityCat

namespace DeltaMonoidalSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open MonoidBar

/-! ### Inert, active and cellular morphisms -/

section Maps

variable {n : ℕ}

/-- The functor that lifts the objects of the `n`-fold product of the simplex category to `Δⁿ`
is an equivalence of categories. -/
theorem isEquivalence_lift (n : ℕ) : (DeltaN.lift.{u} n).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.shape, ⟨Iso.refl _⟩⟩⟩

/-- The functor `DeltaN.lift` is bijective on objects and on the morphisms between two
objects: `Δⁿ` is the `n`-fold product of the simplex category with its objects lifted. -/
theorem lift_bijective (n : ℕ) :
    Function.Bijective (DeltaN.lift.{u} n).obj ∧
      ∀ I J : Fin n → SimplexCategory,
        Function.Bijective ((DeltaN.lift.{u} n).map : (I ⟶ J) → _) :=
  ⟨ULift.up_bijective, fun _ _ => Function.bijective_id⟩

/-- The morphism of `Δ¹` given by a morphism of the simplex category. -/
def single {a b : SimplexCategory} (f : a ⟶ b) :
    DeltaN.of.{u} (fun _ : Fin 1 => a) ⟶ DeltaN.of fun _ => b :=
  fun _ => f

/-- A morphism of `Δ¹` is inert exactly when its only component sends `i` to `f 0 + i`. -/
theorem isInert_single_iff {a b : SimplexCategory} (f : a ⟶ b) :
    DeltaN.IsInert (single.{u} f) ↔
      ∀ i : Fin (a.len + 1), (f.toOrderHom i : ℕ) = (f.toOrderHom 0 : ℕ) + i :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- A morphism of `Δ¹` is active exactly when its only component preserves the least and the
greatest element. -/
theorem isActive_single_iff {a b : SimplexCategory} (f : a ⟶ b) :
    DeltaN.IsActive (single.{u} f) ↔
      f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last _) = Fin.last _ :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- A morphism of `Δ¹` is cellular exactly when its only component sends consecutive elements
to equal or consecutive elements. -/
theorem isCellular_single_iff {a b : SimplexCategory} (f : a ⟶ b) :
    DeltaN.IsCellular (single.{u} f) ↔
      ∀ i : Fin a.len, (f.toOrderHom i.succ : ℕ) ≤ (f.toOrderHom i.castSucc : ℕ) + 1 :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- The identities of `Δⁿ` are inert. -/
theorem isInert_id (X : DeltaN.{u} n) : DeltaN.IsInert (𝟙 X) :=
  fun _ _ => (Nat.zero_add _).symm

/-- The identities of `Δⁿ` are active. -/
theorem isActive_id (X : DeltaN.{u} n) : DeltaN.IsActive (𝟙 X) :=
  fun _ => ⟨rfl, rfl⟩

/-- The identities of `Δⁿ` are cellular. -/
theorem isCellular_id (X : DeltaN.{u} n) : DeltaN.IsCellular (𝟙 X) :=
  fun _ _ => Nat.le_refl _

/-- Inert morphisms of `Δⁿ` are closed under composition. -/
theorem isInert_comp {X Y Z : DeltaN.{u} n} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : DeltaN.IsInert f)
    (hg : DeltaN.IsInert g) : DeltaN.IsInert (f ≫ g) := by
  intro k i
  change ((g k).toOrderHom ((f k).toOrderHom i) : ℕ) =
    ((g k).toOrderHom ((f k).toOrderHom 0) : ℕ) + i
  rw [hg k, hg k ((f k).toOrderHom 0), hf k i]
  omega

/-- Active morphisms of `Δⁿ` are closed under composition. -/
theorem isActive_comp {X Y Z : DeltaN.{u} n} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : DeltaN.IsActive f)
    (hg : DeltaN.IsActive g) : DeltaN.IsActive (f ≫ g) := by
  intro k
  refine ⟨?_, ?_⟩
  · change (g k).toOrderHom ((f k).toOrderHom 0) = 0
    rw [(hf k).1, (hg k).1]
  · change (g k).toOrderHom ((f k).toOrderHom (Fin.last _)) = Fin.last _
    rw [(hf k).2, (hg k).2]

/-- Cellular morphisms of `Δⁿ` are closed under composition. -/
theorem isCellular_comp {X Y Z : DeltaN.{u} n} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : DeltaN.IsCellular f) (hg : DeltaN.IsCellular g) : DeltaN.IsCellular (f ≫ g) := by
  intro k i
  change ((g k).toOrderHom ((f k).toOrderHom i.succ) : ℕ) ≤
    ((g k).toOrderHom ((f k).toOrderHom i.castSucc) : ℕ) + 1
  have hmono : (f k).toOrderHom i.castSucc ≤ (f k).toOrderHom i.succ :=
    (f k).toOrderHom.monotone (Fin.castSucc_lt_succ).le
  rcases (Nat.lt_or_ge ((f k).toOrderHom i.castSucc : ℕ) ((f k).toOrderHom i.succ : ℕ)) with h | h
  · have hlt : ((f k).toOrderHom i.castSucc : ℕ) < (Y.shape k).len := by
      have : ((f k).toOrderHom i.succ : ℕ) < (Y.shape k).len + 1 :=
        ((f k).toOrderHom i.succ).isLt
      omega
    have hs : (f k).toOrderHom i.succ =
        Fin.succ ⟨((f k).toOrderHom i.castSucc : ℕ), hlt⟩ := by
      apply Fin.ext
      have := hf k i
      simp only [Fin.val_succ]
      omega
    have hc : Fin.castSucc ⟨((f k).toOrderHom i.castSucc : ℕ), hlt⟩ =
        (f k).toOrderHom i.castSucc := Fin.ext rfl
    have key := hg k ⟨((f k).toOrderHom i.castSucc : ℕ), hlt⟩
    rw [← hs, hc] at key
    exact key
  · have : (f k).toOrderHom i.succ = (f k).toOrderHom i.castSucc :=
      le_antisymm (Fin.le_def.2 h) hmono
    rw [this]
    exact Nat.le_succ _

/-- Every inert morphism of `Δⁿ` is cellular. -/
theorem isCellular_of_isInert {X Y : DeltaN.{u} n} {f : X ⟶ Y} (hf : DeltaN.IsInert f) :
    DeltaN.IsCellular f := by
  intro k i
  rw [hf k i.succ, hf k i.castSucc]
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

/-- The morphism from the corolla that picks out a cell is inert. -/
theorem isInert_cellHom (I : Fin n → SimplexCategory) (c : DeltaN.Cell I) :
    DeltaN.IsInert (DeltaN.cellHom.{u} I c) := by
  intro k i
  change ((SimplexCategory.mkOfSucc (c k)).toOrderHom i : ℕ) =
    ((SimplexCategory.mkOfSucc (c k)).toOrderHom 0 : ℕ) + i
  fin_cases i <;> rfl

/-- The inner face of `[2]`, the map from `[1]` onto `{0, 2}`, is injective but not inert: it
is not the inclusion of an interval. -/
theorem not_isInert_single_δ_one :
    ¬ DeltaN.IsInert (single.{u} (SimplexCategory.δ (1 : Fin 3))) ∧
      Function.Injective (SimplexCategory.δ (1 : Fin 3)).toOrderHom :=
  ⟨(isInert_single_iff _).not.2 (by decide), by decide⟩

/-- The inner face of `[2]` is active, although it is not surjective. -/
theorem isActive_single_δ_one :
    DeltaN.IsActive (single.{u} (SimplexCategory.δ (1 : Fin 3))) ∧
      ¬ Function.Surjective (SimplexCategory.δ (1 : Fin 3)).toOrderHom :=
  ⟨(isActive_single_iff _).2 (by decide), by decide⟩

/-- The inner face of `[2]` is not cellular: it sends the consecutive elements `0` and `1` to
`0` and `2`. -/
theorem not_isCellular_single_δ_one :
    ¬ DeltaN.IsCellular (single.{u} (SimplexCategory.δ (1 : Fin 3))) :=
  (isCellular_single_iff _).not.2 (by decide)

/-- The outer face of `[2]` with image `{1, 2}` is inert and cellular but not active: it does
not preserve the least element. -/
theorem isInert_single_δ_zero :
    DeltaN.IsInert (single.{u} (SimplexCategory.δ (0 : Fin 3))) ∧
      DeltaN.IsCellular (single.{u} (SimplexCategory.δ (0 : Fin 3))) ∧
      ¬ DeltaN.IsActive (single.{u} (SimplexCategory.δ (0 : Fin 3))) :=
  ⟨(isInert_single_iff _).2 (by decide), (isCellular_single_iff _).2 (by decide),
    (isActive_single_iff _).not.2 (by decide)⟩

/-- The outer face of `[2]` with image `{0, 1}` is inert but not active: it preserves the
least element and not the greatest. -/
theorem isInert_single_δ_two :
    DeltaN.IsInert (single.{u} (SimplexCategory.δ (2 : Fin 3))) ∧
      ¬ DeltaN.IsActive (single.{u} (SimplexCategory.δ (2 : Fin 3))) :=
  ⟨(isInert_single_iff _).2 (by decide), (isActive_single_iff _).not.2 (by decide)⟩

/-- The degeneracy from `[1]` to `[0]` is active and cellular but not inert. -/
theorem isActive_single_σ_zero :
    DeltaN.IsActive (single.{u} (SimplexCategory.σ (0 : Fin 1))) ∧
      DeltaN.IsCellular (single.{u} (SimplexCategory.σ (0 : Fin 1))) ∧
      ¬ DeltaN.IsInert (single.{u} (SimplexCategory.σ (0 : Fin 1))) :=
  ⟨(isActive_single_iff _).2 (by decide), (isCellular_single_iff _).2 (by decide),
    (isInert_single_iff _).not.2 (by decide)⟩

/-- A morphism of `Δⁿ` that is both inert and active is an identity: source and target have the
same shape and every component is the identity map. -/
theorem eq_of_isInert_of_isActive {X Y : DeltaN.{u} n} {f : X ⟶ Y} (hi : DeltaN.IsInert f)
    (ha : DeltaN.IsActive f) (k : Fin n) :
    (X.shape k).len = (Y.shape k).len ∧
      ∀ i : Fin ((X.shape k).len + 1), ((f k).toOrderHom i : ℕ) = i := by
  have h0 : ((f k).toOrderHom 0 : ℕ) = 0 := congrArg Fin.val (ha k).1
  refine ⟨?_, fun i => by rw [hi k i, h0, Nat.zero_add]⟩
  have h1 := hi k (Fin.last _)
  rw [(ha k).2, h0] at h1
  simpa using h1.symm

/-- There is exactly one active morphism from `[1]` to `[k]`: the one with image `{0, k}`. -/
theorem existsUnique_isActive (k : ℕ) :
    ∃! f : ⦋1⦌ ⟶ ⦋k⦌, DeltaN.IsActive (single.{u} f) := by
  refine ⟨SimplexCategory.mkHom ⟨fun i => if i = 0 then 0 else Fin.last k, ?_⟩, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact (isActive_single_iff _).2 ⟨rfl, rfl⟩
  · intro g hg
    obtain ⟨h0, h1⟩ := (isActive_single_iff _).1 hg
    ext i : 3
    fin_cases i
    · exact h0
    · exact h1

/-- Every morphism of the simplex category is an active morphism followed by an inert one: it
maps onto the interval between the images of the least and the greatest element, and that
interval is included in the target. -/
theorem exists_isActive_isInert_comp {a b : SimplexCategory} (f : a ⟶ b) :
    ∃ (c : SimplexCategory) (g : a ⟶ c) (h : c ⟶ b),
      DeltaN.IsActive (single.{u} g) ∧ DeltaN.IsInert (single.{u} h) ∧ g ≫ h = f := by
  have hmono : ∀ i : Fin (a.len + 1), (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom i ∧
      (f.toOrderHom i : ℕ) ≤ f.toOrderHom (Fin.last _) := fun i =>
    ⟨Fin.le_def.1 (f.toOrderHom.monotone (Fin.zero_le i)),
      Fin.le_def.1 (f.toOrderHom.monotone (Fin.le_last i))⟩
  refine ⟨⦋(f.toOrderHom (Fin.last _) : ℕ) - (f.toOrderHom 0 : ℕ)⦌,
    SimplexCategory.mkHom ⟨fun i => ⟨(f.toOrderHom i : ℕ) - (f.toOrderHom 0 : ℕ), by
      have := hmono i
      change _ < (f.toOrderHom (Fin.last _) : ℕ) - (f.toOrderHom 0 : ℕ) + 1
      omega⟩, fun i j hij => by
      have := Fin.le_def.1 (f.toOrderHom.monotone hij)
      exact Fin.mk_le_mk.2 (Nat.sub_le_sub_right this _)⟩,
    SimplexCategory.mkHom ⟨fun j => ⟨(f.toOrderHom 0 : ℕ) + j, by
      have hj : (j : ℕ) < (f.toOrderHom (Fin.last _) : ℕ) - (f.toOrderHom 0 : ℕ) + 1 := j.isLt
      have h1 := (f.toOrderHom (Fin.last _)).isLt
      have h2 := (hmono (Fin.last _)).1
      omega⟩, fun i j hij => Fin.mk_le_mk.2 (Nat.add_le_add_left (Fin.le_def.1 hij) _)⟩,
    (isActive_single_iff _).2 ⟨?_, ?_⟩, (isInert_single_iff _).2 ?_, ?_⟩
  · exact Fin.ext (Nat.sub_self _)
  · exact Fin.ext rfl
  · intro j
    rfl
  · ext i : 3
    apply Fin.ext
    have := (hmono i).1
    change (f.toOrderHom 0 : ℕ) + ((f.toOrderHom i : ℕ) - (f.toOrderHom 0 : ℕ)) = f.toOrderHom i
    omega

end Maps

/-! ### The corolla and the edges of the cells -/

section Base

variable {n : ℕ}

/-- The corolla is the vertex of the family `([1], …, [1])`. -/
theorem corolla_eq_pt : NDelta.corolla.{u} n = NDelta.pt fun _ => ⦋1⦌ :=
  rfl

/-- The edge from `I` to the corolla given by a cell of `I` is the edge of the inert morphism
from the corolla to `I` that picks out this cell, as a morphism from `I` to the corolla of the
opposite of `Δⁿ`. -/
theorem homEquiv_cellEdge (I : Fin n → SimplexCategory) (c : DeltaN.Cell I) :
    nerve.homEquiv (NDelta.cellEdge.{u} I c) = (DeltaN.cellHom.{u} I c).op :=
  nerve.homEquiv_edgeMk (DeltaN.cellHom.{u} I c).op

end Base

/-! ### `Δⁿ`-monoidal infinity-categories -/

section Monoidal

variable {n : ℕ} {C : SSet.{u}}

/-- The identity of `NDelta n` is a `Δⁿ`-monoidal infinity-category: every edge is coCartesian,
each fibre is a point, and so is each product of fibres. -/
theorem isDeltaMonoidal_id : IsDeltaMonoidal n (𝟙 (NDelta.{u} n)) where
  isCoCartesianFibration :=
    ⟨⟨fun _ _ _ _ => inferInstance⟩, fun _ f hf => ⟨f, hf, rfl, isCoCartesianEdge_id f⟩⟩
  segal I := by
    have hmem : ∀ x : (NDelta.{u} n) _⦋0⦌, x ∈ (fibre (𝟙 (NDelta.{u} n)) x).obj (op ⦋0⦌) :=
      fun x => (vertex_mem_fibre_iff (𝟙 (NDelta.{u} n)) _ _).2 rfl
    refine ⟨fun _ => const ⟨NDelta.corolla n, hmem _⟩, fun c => ?_, ?_⟩
    · refine ⟨snd _ _ ≫ yonedaEquiv.symm (NDelta.cellEdge I c).edge,
        ⟨Category.comp_id _, fun k => isCoCartesianEdge_id _⟩, ?_, ?_⟩
      · rw [ι₀_snd_yonedaEquiv_symm, (NDelta.cellEdge I c).src_eq]
        exact (fibre_ι_comp (𝟙 (NDelta.{u} n)) (NDelta.pt I)).symm.trans (Category.comp_id _)
      · rw [ι₁_snd_yonedaEquiv_symm, (NDelta.cellEdge I c).tgt_eq]
        exact (const_comp (⟨NDelta.corolla n, hmem _⟩ :
          (fibre (𝟙 (NDelta.{u} n)) (NDelta.corolla n) : SSet.{u}) _⦋0⦌)
          (fibre (𝟙 (NDelta.{u} n)) (NDelta.corolla n)).ι).symm
    · have : IsIso (Pi.lift fun _ : DeltaN.Cell I =>
          (const ⟨NDelta.corolla n, hmem _⟩ :
            (fibre (𝟙 (NDelta.{u} n)) (NDelta.pt I) : SSet.{u}) ⟶
              fibre (𝟙 (NDelta.{u} n)) (NDelta.corolla n))) :=
        ⟨⟨const ⟨NDelta.pt I, hmem _⟩, hom_ext_ofSimplex_vertex (NDelta.pt I) _ _,
          Limits.Pi.hom_ext _ _ fun _ => hom_ext_ofSimplex_vertex (NDelta.corolla n) _ _⟩⟩
      exact isEquivalence_of_isIso _

/-- For `n ≥ 1`, every fibre of a `Δⁿ`-monoidal infinity-category has an object: the fibre over
`([0], …, [0])` is equivalent to a point, the empty product, and an object there can be pushed
forward along the edge from `([0], …, [0])` to `I`.  Over the corolla this is a unit object of
the underlying infinity-category. -/
theorem exists_vertex_over_pt (hn : 0 < n) (p : C ⟶ NDelta.{u} n) [h : IsDeltaMonoidal n p]
    (I : Fin n → SimplexCategory) : ∃ x : C _⦋0⦌, p.app _ x = NDelta.pt I := by
  obtain ⟨F, -, -, -, G, -, -⟩ := h.segal fun _ => ⦋0⦌
  let z : Δ[0] ⟶ ∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin n => ⦋0⦌) =>
      (fibre p (NDelta.corolla n) : SSet.{u}) :=
    Pi.lift fun c => (show Fin 0 from c ⟨0, hn⟩).elim0
  let x₀ : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌ := yonedaEquiv (z ≫ G)
  have hx₀ : p.app _ x₀.1 = NDelta.pt fun _ => ⦋0⦌ := (vertex_mem_fibre_iff p _ _).1 x₀.2
  let f : Edge (NDelta.pt.{u} fun _ : Fin n => ⦋0⦌) (NDelta.pt I) :=
    nerve.edgeMk (show DeltaN.of.{u} I ⟶ DeltaN.of fun _ => ⦋0⦌ from
      fun k => (I k).const ⦋0⦌ 0).op
  obtain ⟨e, -, hpe, -⟩ := h.isCoCartesianFibration.2 x₀.1 f.edge (f.src_eq.trans hx₀.symm)
  exact ⟨C.δ 0 e, by rw [δ_naturality_apply, hpe, f.tgt_eq]⟩

/-- For `n ≥ 1`, the inclusion of the empty simplicial subset of `NDelta n` is not a
`Δⁿ`-monoidal infinity-category: its fibre over `([0], …, [0])` is empty, not equivalent to a
point. -/
theorem not_isDeltaMonoidal_bot (hn : 0 < n) :
    ¬ IsDeltaMonoidal n (⊥ : (NDelta.{u} n).Subcomplex).ι := by
  intro h
  obtain ⟨x, -⟩ := exists_vertex_over_pt hn (⊥ : (NDelta.{u} n).Subcomplex).ι fun _ => ⦋0⦌
  exact x.2

/-- For `n ≥ 1`, the inclusion of the vertex `([0], …, [0])` of `NDelta n` is not a
`Δⁿ`-monoidal infinity-category: there is nothing over the corolla. -/
theorem not_isDeltaMonoidal_ofSimplex_pt_zero (hn : 0 < n) :
    ¬ IsDeltaMonoidal n (Subcomplex.ofSimplex (NDelta.pt.{u} fun _ : Fin n => ⦋0⦌)).ι := by
  intro h
  obtain ⟨x, hx⟩ := exists_vertex_over_pt hn
    (Subcomplex.ofSimplex (NDelta.pt.{u} fun _ : Fin n => ⦋0⦌)).ι fun _ => ⦋1⦌
  have h0 := vertex_of_mem_ofSimplex_vertex (NDelta.pt.{u} fun _ : Fin n => ⦋0⦌) x.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h0
  have := congrFun (NDeltaSanity.pt_injective (hx.symm.trans h0)) ⟨0, hn⟩
  exact absurd (congrArg SimplexCategory.len this) (by decide)

/-- A `Δⁿ`-monoidal infinity-category is an inner fibration over `NDelta n`. -/
theorem innerFibration (p : C ⟶ NDelta.{u} n) [h : IsDeltaMonoidal n p] : InnerFibration p :=
  h.isCoCartesianFibration.1

/-- The fibres of a coCartesian fibration and their products are quasicategories, so that the
Segal maps are maps of quasicategories: a coCartesian fibration over `NDelta n` is a
`Δⁿ`-monoidal infinity-category exactly when, for every `I`, functors associated to the edges
of the cells of `I` give a map to the product of copies of the fibre over the corolla that has
an inverse up to invertible natural transformations. -/
theorem isDeltaMonoidal_iff_exists_inverse (p : C ⟶ NDelta.{u} n) :
    IsDeltaMonoidal n p ↔ IsCoCartesianFibration p ∧ ∀ I : Fin n → SimplexCategory,
      ∃ F : DeltaN.Cell I → ((fibre p (NDelta.pt I) : SSet.{u}) ⟶ fibre p (NDelta.corolla n)),
        (∀ c, IsAssociatedFunctor p (NDelta.cellEdge I c) (F c)) ∧
          ∃ G, AreNaturallyEquivalent (𝟙 _) (Pi.lift F ≫ G) ∧
            AreNaturallyEquivalent (G ≫ Pi.lift F) (𝟙 _) := by
  constructor
  · intro h
    refine ⟨h.isCoCartesianFibration, fun I => ?_⟩
    obtain ⟨F, hF, -, -, hG⟩ := h.segal I
    exact ⟨F, hF, hG⟩
  · rintro ⟨hp, h⟩
    have : InnerFibration p := hp.1
    refine ⟨hp, fun I => ?_⟩
    obtain ⟨F, hF, hG⟩ := h I
    exact ⟨F, hF, inferInstance, inferInstance, hG⟩

/-- With no tensor product a monoidal infinity-category is just an infinity-category. -/
theorem isDeltaMonoidal_zero_iff (p : C ⟶ NDelta.{u} 0) :
    IsDeltaMonoidal 0 p ↔ Quasicategory C := by
  refine ⟨fun _ => ?_, fun _ => isDeltaMonoidal_zero p⟩
  have : Quasicategory (NDelta.{u} 0) := inferInstanceAs (Quasicategory (nerve _))
  have := innerFibration p
  exact quasicategory_of_innerFibration p

/-! ### The underlying infinity-category -/

/-- The objects of the underlying infinity-category are the vertices lying over the corolla
`([1], …, [1])`. -/
theorem vertex_mem_deltaUnderlying_iff (p : C ⟶ NDelta.{u} n) (x : C _⦋0⦌) :
    x ∈ (deltaUnderlying n p).obj (op ⦋0⦌) ↔ p.app _ x = NDelta.corolla n :=
  vertex_mem_fibre_iff p _ x

/-- The corolla is an object of the underlying infinity-category of the identity of
`NDelta n`. -/
theorem corolla_mem_deltaUnderlying_id :
    NDelta.corolla.{u} n ∈ (deltaUnderlying n (𝟙 (NDelta.{u} n))).obj (op ⦋0⦌) :=
  (vertex_mem_deltaUnderlying_iff _ _).2 rfl

/-- For `n ≥ 1`, the vertex `([0], …, [0])` is not an object of the underlying
infinity-category of the identity of `NDelta n`. -/
theorem pt_zero_notMem_deltaUnderlying_id (hn : 0 < n) :
    NDelta.pt.{u} (fun _ : Fin n => ⦋0⦌) ∉
      (deltaUnderlying n (𝟙 (NDelta.{u} n))).obj (op ⦋0⦌) := fun h =>
  absurd (congrArg SimplexCategory.len
    (congrFun (NDeltaSanity.pt_injective ((vertex_mem_deltaUnderlying_iff _ _).1 h)) ⟨0, hn⟩))
    (by decide)

/-- The underlying infinity-category of the identity of `NDelta n` is the point given by the
corolla. -/
theorem deltaUnderlying_id :
    deltaUnderlying n (𝟙 (NDelta.{u} n)) = Subcomplex.ofSimplex (NDelta.corolla n) :=
  rfl

/-- The underlying infinity-category of a `Δⁿ`-monoidal infinity-category is a
quasicategory. -/
theorem quasicategory_deltaUnderlying (p : C ⟶ NDelta.{u} n) [h : IsDeltaMonoidal n p] :
    Quasicategory (deltaUnderlying n p : SSet.{u}) :=
  haveI : InnerFibration p := h.isCoCartesianFibration.1
  inferInstance

end Monoidal

/-! ### Discrete models -/

section Discrete


/-- The nerve of the category of elements of a functor `F` from the opposite of `Δⁿ` to sets is
a `Δⁿ`-monoidal infinity-category exactly when `F` satisfies Segal's condition on the nose: for
every `I`, the maps induced by the cells of `I` identify `F(I)` with the product of copies of
the value of `F` at the corolla, indexed by the cells of `I`. -/
theorem isDeltaMonoidal_nerveMap_π_iff (n : ℕ) (F : (DeltaN.{u} n)ᵒᵖ ⥤ Type u) :
    IsDeltaMonoidal n (C := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) ↔
      ∀ I : Fin n → SimplexCategory, Function.Bijective
        fun (a : F.obj (op (DeltaN.of I))) (c : DeltaN.Cell I) =>
          F.map (DeltaN.cellHom I c).op a := by
  constructor
  · intro h I
    obtain ⟨G, hG, hE⟩ := h.segal I
    exact bijective_of_isEquivalence_pi_lift F (fun c => (DeltaN.cellHom I c).op) G hG hE
  · intro hF
    refine ⟨isCoCartesianFibration_nerveMap_π F, fun I => ?_⟩
    have hiso := isIso_pi_lift_fibreElementsMap F (fun c => (DeltaN.cellHom.{u} I c).op) (hF I)
    exact ⟨fun c => fibreElementsMap F (DeltaN.cellHom I c).op,
      fun c => isAssociatedFunctor_fibreElementsMap F (DeltaN.cellHom I c).op,
      @isEquivalence_of_isIso _ _ _ hiso
        (@quasicategory_fibre _ _ _ (isCoCartesianFibration_nerveMap_π F).1 _)⟩


variable {M : Type u} [Monoid M]

variable (M) in
/-- A monoid `M`, commutative or not, gives a `Δ¹`-monoidal infinity-category: the nerve of the
category of elements of its bar construction, over the nerve of the opposite of `Δ¹`. -/
theorem isDeltaMonoidal_monoid :
    IsDeltaMonoidal 1 (C := nerve (barFunctor.{u} M).Elements)
      (nerveMap (CategoryOfElements.π (barFunctor M))) :=
  (isDeltaMonoidal_nerveMap_π_iff 1 (barFunctor M)).2 (barFunctor_segal M)


/-- In the bar construction the active morphism from `[1]` to `[2]` induces the multiplication
of `M`, in the order of the entries. -/
theorem barFunctor_map_mul (x : Fin 2 → M) (j : Fin 1) :
    (barFunctor M).map (single.{u} (SimplexCategory.δ (1 : Fin 3))).op x j = x 0 * x 1 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h0 : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.castSucc (0 : Fin 1)) : ℕ) = 0 :=
    rfl
  have h1 : ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) = 2 := rfl
  change segProd x ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.castSucc (0 : Fin 1)))
    ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (Fin.succ (0 : Fin 1))) = _
  rw [h0, h1]
  simp [segProd, List.range']

variable (M) in
/-- The simplices of the underlying infinity-category of the `Δ¹`-monoidal infinity-category of
a monoid `M`, in every dimension, are the elements of `M`. -/
def underlyingMonoidEquiv (Δ : SimplexCategoryᵒᵖ) :
    ((deltaUnderlying 1 (C := nerve (barFunctor.{u} M).Elements)
      (nerveMap (CategoryOfElements.π (barFunctor M))) : SSet.{u}).obj Δ) ≃ M :=
  (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) Δ).trans (Equiv.funUnique (Fin 1) M)

variable (M) in
/-- In the `Δ¹`-monoidal infinity-category of a monoid `M`, the map from the fibre over `[2]` to
the underlying infinity-category induced by the multiplication of `M` is a functor associated
to the edge of the active morphism from `[1]` to `[2]`: the tensor product is the
multiplication. -/
theorem isAssociatedFunctor_mul_monoid :
    IsAssociatedFunctor (X := nerve (barFunctor.{u} M).Elements)
      (nerveMap (CategoryOfElements.π (barFunctor M)))
      (nerve.edgeMk (single.{u} (SimplexCategory.δ (1 : Fin 3))).op)
      (fibreElementsMap (barFunctor M) (single.{u} (SimplexCategory.δ (1 : Fin 3))).op) :=
  isAssociatedFunctor_fibreElementsMap (barFunctor M) _

/-- The functor associated to the edge of the active morphism from `[1]` to `[2]` in the
`Δ¹`-monoidal infinity-category of a monoid sends the simplex attached to the pair `x` to the
simplex attached to the product `x 0 * x 1`. -/
theorem underlyingMonoidEquiv_mul (Δ : SimplexCategoryᵒᵖ) (x : Fin 2 → M) :
    underlyingMonoidEquiv M Δ
      ((fibreElementsMap (barFunctor M) (single.{u} (SimplexCategory.δ (1 : Fin 3))).op).app Δ
        ((fibreElementsEquiv (barFunctor M) (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋2⦌)) Δ).symm
          (show (barFunctor M).obj (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋2⦌)) from x))) =
      x 0 * x 1 := by
  refine (congrArg (underlyingMonoidEquiv M Δ)
    (fibreElementsMap_app_symm (barFunctor M) (single.{u} (SimplexCategory.δ (1 : Fin 3))).op Δ
      (show (barFunctor M).obj (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋2⦌)) from x))).trans ?_
  refine (congrArg (Equiv.funUnique (Fin 1) M) (Equiv.apply_symm_apply
    (fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) Δ) _)).trans ?_
  exact barFunctor_map_mul x 0

/-- The tensor product of the `Δ¹`-monoidal infinity-category of a monoid keeps the order of the
factors: for the permutations of three points, exchanging the two entries changes the image
under the map induced by the active morphism from `[1]` to `[2]`. -/
theorem barFunctor_map_mul_ne :
    ∃ x : Fin 2 → Equiv.Perm (Fin 3),
      (barFunctor (Equiv.Perm (Fin 3))).map (single.{0} (SimplexCategory.δ (1 : Fin 3))).op x ≠
        (barFunctor (Equiv.Perm (Fin 3))).map (single.{0} (SimplexCategory.δ (1 : Fin 3))).op
          (x ∘ Equiv.swap 0 1) := by
  refine ⟨![Equiv.swap 0 1, Equiv.swap 1 2], fun h => ?_⟩
  have h0 := congrFun h 0
  rw [barFunctor_map_mul, barFunctor_map_mul] at h0
  revert h0
  decide

/-- For `n ≥ 1`, the nerve of the category of elements of the constant functor at a set with two
elements is not a `Δⁿ`-monoidal infinity-category: the value of the functor at `([0], …, [0])`
has two elements, and the empty power of a set has one. -/
theorem not_isDeltaMonoidal_const {n : ℕ} (hn : 0 < n) :
    ¬ IsDeltaMonoidal n
      (C := nerve ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj (ULift.{u} Bool)).Elements)
      (nerveMap
        (CategoryOfElements.π ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj (ULift.{u} Bool)))) := by
  rw [isDeltaMonoidal_nerveMap_π_iff]
  intro h
  have h2 := @(h fun _ => ⦋0⦌).1 ⟨true⟩ ⟨false⟩
    (funext fun c => (show Fin 0 from c ⟨0, hn⟩).elim0)
  exact absurd (congrArg ULift.down h2) (by decide)

end Discrete

/-! ### Two compatible tensor products on a set: Eckmann–Hilton -/

section TwoTensor

/-- The morphism of `Δ²` from the corolla `([1], [1])` to `([a], [b])` given by two morphisms
of the simplex category. -/
def corollaHom {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) :
    DeltaN.corolla.{u} 2 ⟶ DeltaN.of ![a, b] :=
  fun k => match k with
    | 0 => f
    | 1 => g

/-- The morphism of `Δ²` from `([a], [b])` to `([a'], [b'])` given by two morphisms of the
simplex category. -/
def pairHom {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    DeltaN.of.{u} ![a, b] ⟶ DeltaN.of ![a', b'] :=
  fun k => match k with
    | 0 => f
    | 1 => g

/-- The morphism of `Δ²` from `([a], [b])` to the corolla `([1], [1])` given by two morphisms of
the simplex category. -/
def toCorolla {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌) :
    DeltaN.of.{u} ![a, b] ⟶ DeltaN.corolla 2 :=
  fun k => match k with
    | 0 => f
    | 1 => g

/-- The endomorphism of the corolla `([1], [1])` of `Δ²` given by two endomorphisms of `[1]`. -/
def corollaEnd (f g : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) : DeltaN.corolla.{u} 2 ⟶ DeltaN.corolla 2 :=
  fun k => match k with
    | 0 => f
    | 1 => g

/-- Composition of morphisms of `Δ²` out of the corolla is computed in each coordinate. -/
theorem corollaHom_comp_pairHom {a a' b b' : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b)
    (f' : a ⟶ a') (g' : b ⟶ b') :
    corollaHom.{u} f g ≫ pairHom.{u} f' g' = corollaHom.{u} (f ≫ f') (g ≫ g') := by
  funext k
  fin_cases k <;> rfl

/-- A morphism of `Δ²` out of the corolla followed by one into the corolla is computed in each
coordinate. -/
theorem corollaHom_comp_toCorolla {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b)
    (f' : a ⟶ ⦋1⦌) (g' : b ⟶ ⦋1⦌) :
    corollaHom.{u} f g ≫ toCorolla.{u} f' g' = corollaEnd.{u} (f ≫ f') (g ≫ g') := by
  funext k
  fin_cases k <;> rfl

/-- The endomorphism of the corolla given by two identities is the identity. -/
theorem corollaEnd_id : corollaEnd.{u} (𝟙 _) (𝟙 _) = 𝟙 (DeltaN.corolla.{u} 2) := by
  funext k
  fin_cases k <;> rfl

/-- The morphism of `Δ²` that picks out a cell of `([a], [b])`, in terms of the two
coordinates of the cell. -/
theorem cellHom_eq_corollaHom {a b : SimplexCategory} (c : DeltaN.Cell ![a, b]) :
    DeltaN.cellHom.{u} ![a, b] c =
      corollaHom.{u} (SimplexCategory.mkOfSucc (c 0)) (SimplexCategory.mkOfSucc (c 1)) := by
  funext k
  fin_cases k <;> rfl

/-- The cell of `([p], [q])` with coordinates `i` and `j`. -/
def cellPair {p q : ℕ} (i : Fin p) (j : Fin q) : DeltaN.Cell ![⦋p⦌, ⦋q⦌] :=
  fun k => match k with
    | 0 => i
    | 1 => j

section Segal

variable (F : (DeltaN.{u} 2)ᵒᵖ ⥤ Type u)

/-- The functor `F` carries composites of morphisms of `Δ²` to composites, in the reverse
order. -/
theorem map_op_map_op {X Y Z : DeltaN.{u} 2} (f : X ⟶ Y) (g : Y ⟶ Z) (z : F.obj (op Z)) :
    F.map f.op (F.map g.op z) = F.map (f ≫ g).op z := by
  rw [op_comp, Functor.map_comp_apply]

variable (hF : ∀ I : Fin 2 → SimplexCategory, Function.Bijective
  fun (a : F.obj (op (DeltaN.of I))) (c : DeltaN.Cell I) => F.map (DeltaN.cellHom I c).op a)
include hF

/-- Under Segal's condition every family of elements of the value of `F` at the corolla indexed
by the cells of `([p], [q])` is the family of the cells of an element of `F([p], [q])`. -/
theorem exists_of_cells (p q : ℕ) (φ : Fin p → Fin q → F.obj (op (DeltaN.corolla 2))) :
    ∃ x : F.obj (op (DeltaN.of ![⦋p⦌, ⦋q⦌])), ∀ i j,
      F.map (corollaHom (SimplexCategory.mkOfSucc i) (SimplexCategory.mkOfSucc j)).op x =
        φ i j := by
  obtain ⟨x, hx⟩ := (hF ![⦋p⦌, ⦋q⦌]).2 fun c => φ (c 0) (c 1)
  refine ⟨x, fun i j => ?_⟩
  have h := congrFun hx (cellPair i j)
  beta_reduce at h
  rwa [cellHom_eq_corollaHom] at h

/-- Under Segal's condition an element of `F([p], [q])` is determined by its cells. -/
theorem ext_of_cells (p q : ℕ) {x y : F.obj (op (DeltaN.of ![⦋p⦌, ⦋q⦌]))}
    (h : ∀ (i : Fin p) (j : Fin q),
      F.map (corollaHom (SimplexCategory.mkOfSucc i) (SimplexCategory.mkOfSucc j)).op x =
        F.map (corollaHom (SimplexCategory.mkOfSucc i) (SimplexCategory.mkOfSucc j)).op y) :
    x = y :=
  (hF ![⦋p⦌, ⦋q⦌]).1 (funext fun c => by
    beta_reduce
    rw [cellHom_eq_corollaHom]
    exact h (c 0) (c 1))

/-- Under Segal's condition the first tensor product is a binary operation on the value of `F`
at the corolla: the image of an element of `F([2], [1])` under the active map in the first
coordinate only depends on its two cells. -/
theorem exists_mul_first :
    ∃ m : F.obj (op (DeltaN.corolla 2)) → F.obj (op (DeltaN.corolla 2)) →
        F.obj (op (DeltaN.corolla 2)),
      ∀ x : F.obj (op (DeltaN.of ![⦋2⦌, ⦋1⦌])),
        F.map (corollaHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op x =
          m (F.map (corollaHom (SimplexCategory.mkOfSucc (0 : Fin 2)) (𝟙 ⦋1⦌)).op x)
            (F.map (corollaHom (SimplexCategory.mkOfSucc (1 : Fin 2)) (𝟙 ⦋1⦌)).op x) := by
  choose X hX using fun a b : F.obj (op (DeltaN.corolla 2)) =>
    exists_of_cells F hF 2 1 fun i _ => if i = 0 then a else b
  refine ⟨fun a b => F.map (corollaHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op (X a b),
    fun x => congrArg _ (ext_of_cells F hF 2 1 fun i j => ?_)⟩
  have h1 : SimplexCategory.mkOfSucc (0 : Fin 1) = 𝟙 ⦋1⦌ := by decide
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [hX, h1]
  fin_cases i <;> rfl

/-- Under Segal's condition the second tensor product is a binary operation on the value of
`F` at the corolla. -/
theorem exists_mul_second :
    ∃ m : F.obj (op (DeltaN.corolla 2)) → F.obj (op (DeltaN.corolla 2)) →
        F.obj (op (DeltaN.corolla 2)),
      ∀ y : F.obj (op (DeltaN.of ![⦋1⦌, ⦋2⦌])),
        F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).op y =
          m (F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.mkOfSucc (0 : Fin 2))).op y)
            (F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.mkOfSucc (1 : Fin 2))).op y) := by
  choose Y hY using fun a b : F.obj (op (DeltaN.corolla 2)) =>
    exists_of_cells F hF 1 2 fun _ j => if j = 0 then a else b
  refine ⟨fun a b => F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).op (Y a b),
    fun y => congrArg _ (ext_of_cells F hF 1 2 fun i j => ?_)⟩
  have h1 : SimplexCategory.mkOfSucc (0 : Fin 1) = 𝟙 ⦋1⦌ := by decide
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hY, h1]
  fin_cases j <;> rfl

omit hF in
/-- Eckmann–Hilton for infinity-categories with two compatible tensor products whose fibres are
sets: if the nerve of the category of elements of a functor `F` from the opposite of `Δ²` to
sets is a `Δ²`-monoidal infinity-category, then the two tensor products are one commutative
multiplication.  There is a commutative monoid structure on the value of `F` at the corolla
`([1], [1])` for which the active maps `([1], [1]) → ([2], [1])` and `([1], [1]) → ([1], [2])`
both induce the product of the two cells. -/
theorem exists_commMonoid_of_isDeltaMonoidal_two
    (h : IsDeltaMonoidal 2 (C := nerve F.Elements) (nerveMap (CategoryOfElements.π F))) :
    ∃ _ : CommMonoid (F.obj (op (DeltaN.corolla 2))),
      (∀ x : F.obj (op (DeltaN.of ![⦋2⦌, ⦋1⦌])),
        F.map (corollaHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op x =
          F.map (corollaHom (SimplexCategory.mkOfSucc (0 : Fin 2)) (𝟙 ⦋1⦌)).op x *
            F.map (corollaHom (SimplexCategory.mkOfSucc (1 : Fin 2)) (𝟙 ⦋1⦌)).op x) ∧
      ∀ y : F.obj (op (DeltaN.of ![⦋1⦌, ⦋2⦌])),
        F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).op y =
          F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.mkOfSucc (0 : Fin 2))).op y *
            F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.mkOfSucc (1 : Fin 2))).op y := by
  have hF := (isDeltaMonoidal_nerveMap_π_iff 2 F).1 h
  obtain ⟨m₁, hm₁⟩ := exists_mul_first F hF
  obtain ⟨m₂, hm₂⟩ := exists_mul_second F hF
  -- the units
  obtain ⟨u₁, -⟩ := exists_of_cells F hF 0 1 fun i _ => i.elim0
  obtain ⟨u₂, -⟩ := exists_of_cells F hF 1 0 fun _ j => j.elim0
  have hu₁ : ∀ u : F.obj (op (DeltaN.of ![⦋0⦌, ⦋1⦌])), u = u₁ := fun u =>
    ext_of_cells F hF 0 1 fun i _ => i.elim0
  have hu₂ : ∀ u : F.obj (op (DeltaN.of ![⦋1⦌, ⦋0⦌])), u = u₂ := fun u =>
    ext_of_cells F hF 1 0 fun _ j => j.elim0
  have hid : ∀ a : F.obj (op (DeltaN.corolla 2)),
      F.map (corollaEnd.{u} (𝟙 _) (𝟙 _)).op a = a := fun a => by
    rw [corollaEnd_id, op_id, Functor.map_id_apply]
  have e10 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  have e11 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  have e20 : SimplexCategory.mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
    decide
  have e21 : SimplexCategory.mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
    decide
  have e30 : SimplexCategory.mkOfSucc (1 : Fin 2) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by decide
  have e31 : SimplexCategory.mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by decide
  let e₁ : F.obj (op (DeltaN.corolla 2)) :=
    F.map (corollaHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌)).op u₁
  let e₂ : F.obj (op (DeltaN.corolla 2)) :=
    F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))).op u₂
  have h₁ : EckmannHilton.IsUnital m₁ e₁ :=
    { left_id := fun a => by
        have hx := hm₁ (F.map (toCorolla (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)).op a)
        have hc : F.map (corollaHom (SimplexCategory.mkOfSucc (0 : Fin 2)) (𝟙 ⦋1⦌)).op
            (F.map (toCorolla (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)).op a) = e₁ := by
          rw [map_op_map_op, corollaHom_comp_toCorolla, e31, Category.comp_id,
            ← Category.comp_id (𝟙 ⦋1⦌), ← corollaHom_comp_toCorolla, ← map_op_map_op,
            hu₁ (F.map (toCorolla (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌)).op a)]
        rw [hc, map_op_map_op, map_op_map_op, corollaHom_comp_toCorolla,
          corollaHom_comp_toCorolla, e11, e21, Category.comp_id, hid] at hx
        exact hx.symm
      right_id := fun a => by
        have hx := hm₁ (F.map (toCorolla (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)).op a)
        have hc : F.map (corollaHom (SimplexCategory.mkOfSucc (1 : Fin 2)) (𝟙 ⦋1⦌)).op
            (F.map (toCorolla (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)).op a) = e₁ := by
          rw [map_op_map_op, corollaHom_comp_toCorolla, e30, Category.comp_id,
            ← Category.comp_id (𝟙 ⦋1⦌), ← corollaHom_comp_toCorolla, ← map_op_map_op,
            hu₁ (F.map (toCorolla (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌)).op a)]
        rw [hc, map_op_map_op, map_op_map_op, corollaHom_comp_toCorolla,
          corollaHom_comp_toCorolla, e10, e20, Category.comp_id, hid] at hx
        exact hx.symm }
  have h₂ : EckmannHilton.IsUnital m₂ e₂ :=
    { left_id := fun a => by
        have hy := hm₂ (F.map (toCorolla (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 2))).op a)
        have hc : F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.mkOfSucc (0 : Fin 2))).op
            (F.map (toCorolla (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 2))).op a) = e₂ := by
          rw [map_op_map_op, corollaHom_comp_toCorolla, e31, Category.comp_id,
            ← Category.comp_id (𝟙 ⦋1⦌), ← corollaHom_comp_toCorolla, ← map_op_map_op,
            hu₂ (F.map (toCorolla (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2))).op a)]
        rw [hc, map_op_map_op, map_op_map_op, corollaHom_comp_toCorolla,
          corollaHom_comp_toCorolla, e11, e21, Category.comp_id, hid] at hy
        exact hy.symm
      right_id := fun a => by
        have hy := hm₂ (F.map (toCorolla (𝟙 ⦋1⦌) (SimplexCategory.σ (1 : Fin 2))).op a)
        have hc : F.map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.mkOfSucc (1 : Fin 2))).op
            (F.map (toCorolla (𝟙 ⦋1⦌) (SimplexCategory.σ (1 : Fin 2))).op a) = e₂ := by
          rw [map_op_map_op, corollaHom_comp_toCorolla, e30, Category.comp_id,
            ← Category.comp_id (𝟙 ⦋1⦌), ← corollaHom_comp_toCorolla, ← map_op_map_op,
            hu₂ (F.map (toCorolla (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2))).op a)]
        rw [hc, map_op_map_op, map_op_map_op, corollaHom_comp_toCorolla,
          corollaHom_comp_toCorolla, e10, e20, Category.comp_id, hid] at hy
        exact hy.symm }
  -- the interchange law
  have distrib : ∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d) := by
    intro a b c d
    obtain ⟨z, hz⟩ := exists_of_cells F hF 2 2 fun i j =>
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
    have hrow : ∀ i : Fin 2,
        F.map (corollaHom (SimplexCategory.mkOfSucc i) (SimplexCategory.δ (1 : Fin 3))).op z =
          m₂ (F.map (corollaHom (SimplexCategory.mkOfSucc i)
              (SimplexCategory.mkOfSucc (0 : Fin 2))).op z)
            (F.map (corollaHom (SimplexCategory.mkOfSucc i)
              (SimplexCategory.mkOfSucc (1 : Fin 2))).op z) := fun i => by
      have hy := hm₂ (F.map (pairHom (SimplexCategory.mkOfSucc i) (𝟙 ⦋2⦌)).op z)
      rw [map_op_map_op, map_op_map_op, map_op_map_op, corollaHom_comp_pairHom,
        corollaHom_comp_pairHom, corollaHom_comp_pairHom] at hy
      simpa only [Category.comp_id, Category.id_comp] using hy
    have hcol : ∀ j : Fin 2,
        F.map (corollaHom (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.mkOfSucc j)).op z =
          m₁ (F.map (corollaHom (SimplexCategory.mkOfSucc (0 : Fin 2))
              (SimplexCategory.mkOfSucc j)).op z)
            (F.map (corollaHom (SimplexCategory.mkOfSucc (1 : Fin 2))
              (SimplexCategory.mkOfSucc j)).op z) := fun j => by
      have hx := hm₁ (F.map (pairHom (𝟙 ⦋2⦌) (SimplexCategory.mkOfSucc j)).op z)
      rw [map_op_map_op, map_op_map_op, map_op_map_op, corollaHom_comp_pairHom,
        corollaHom_comp_pairHom, corollaHom_comp_pairHom] at hx
      simpa only [Category.comp_id, Category.id_comp] using hx
    have hx := hm₁ (F.map (pairHom (𝟙 ⦋2⦌) (SimplexCategory.δ (1 : Fin 3))).op z)
    have hy := hm₂ (F.map (pairHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋2⦌)).op z)
    rw [map_op_map_op, map_op_map_op, map_op_map_op, corollaHom_comp_pairHom,
      corollaHom_comp_pairHom, corollaHom_comp_pairHom] at hx hy
    simp only [Category.comp_id, Category.id_comp] at hx hy
    rw [hrow, hrow, hz, hz, hz, hz] at hx
    rw [hcol, hcol, hz, hz, hz, hz] at hy
    exact hx.symm.trans hy
  have hmul : m₁ = m₂ := EckmannHilton.mul h₁ h₂ distrib
  let inst : MulOneClass (F.obj (op (DeltaN.corolla 2))) :=
    { mul := m₂, one := e₂, one_mul := h₂.left_id, mul_one := h₂.right_id }
  exact ⟨EckmannHilton.commMonoid h₁ distrib,
    fun x => (hm₁ x).trans (congrFun (congrFun hmul _) _), fun y => hm₂ y⟩

end Segal

section CommMonoid

open SymmetricMonoidalSanity

variable (M : Type u) [CommMonoid M]

/-- A commutative monoid `M` gives an infinity-category with `n` compatible tensor products for
every `n`: the nerve of the category of elements of the functor that sends `I` to the families
of elements of `M` indexed by the cells of `I`, the restriction along the cut functor of the
functor `{*, 1, …, k} ↦ M^k` on pointed finite sets. -/
theorem isDeltaMonoidal_commMonoid (n : ℕ) :
    IsDeltaMonoidal n (C := nerve (DeltaN.cut.{u} n ⋙ monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (DeltaN.cut.{u} n ⋙ monoidFunctor M))) :=
  isDeltaMonoidal_of_isPullback_cut
    (isPullback_nerveMap_elements_precomp (DeltaN.cut.{u} n) (monoidFunctor M))
    (isSymmetricMonoidal_monoid M)

variable {M}

/-- The functor of a commutative monoid on the opposite of `Δⁿ`: the entry of the image of `x`
under a morphism `g` at a cell `d` of the source of `g` is the product of the entries of `x` at
the cells that `g` carries into `d`. -/
theorem cut_monoidFunctor_map_apply {n : ℕ} {X Y : DeltaN.{u} n} (g : X ⟶ Y)
    (x : Fin (DeltaN.numCells Y.shape) → M) (d : DeltaN.Cell X.shape) :
    (monoidFunctor M).map ((DeltaN.cut.{u} n).map g.op) x (DeltaN.cellEquiv X.shape d) =
      ∏ c : DeltaN.Cell Y.shape with
        ∀ k, (g k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
          (c k).succ ≤ (g k).toOrderHom (d k).succ,
        x (DeltaN.cellEquiv Y.shape c) := by
  have h : ∀ {m n : FinPtd.{u}} (f : m ⟶ n) (y : Fin m.card → M) (j : Fin n.card),
      (monoidFunctor M).map f y j = ∏ i with f i = some j, y i := fun _ _ _ => rfl
  refine (h ((DeltaN.cut.{u} n).map g.op) x _).trans ?_
  symm
  refine Finset.prod_equiv (DeltaN.cellEquiv Y.shape) (fun c => ?_) fun c _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (DeltaN.cut_map_eq_some_iff g c d).symm

/-- The cells of `([2], [1])` are numbered by their first coordinate. -/
def cellsTwoOne : Fin 2 ≃ DeltaN.Cell ![⦋2⦌, ⦋1⦌] where
  toFun i := cellPair i 0
  invFun c := c 0
  left_inv _ := rfl
  right_inv c := by
    funext k
    fin_cases k
    · rfl
    · exact Subsingleton.elim (α := Fin 1) _ _

/-- The cells of `([1], [2])` are numbered by their second coordinate. -/
def cellsOneTwo : Fin 2 ≃ DeltaN.Cell ![⦋1⦌, ⦋2⦌] where
  toFun j := cellPair 0 j
  invFun c := c 1
  left_inv _ := rfl
  right_inv c := by
    funext k
    fin_cases k
    · exact Subsingleton.elim (α := Fin 1) _ _
    · rfl

/-- In the infinity-category with two compatible tensor products of a commutative monoid `M`
the first tensor product is the multiplication of `M`: the active map
`([1], [1]) → ([2], [1])` sends a family indexed by the two cells of `([2], [1])` to the
product of its two entries. -/
theorem commMonoid_map_mul_first (x : Fin (DeltaN.numCells ![⦋2⦌, ⦋1⦌]) → M)
    (j : Fin (DeltaN.numCells (DeltaN.corolla.{u} 2).shape)) :
    (monoidFunctor M).map
        ((DeltaN.cut.{u} 2).map (corollaHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op) x j =
      x (DeltaN.cellEquiv _ (cellPair 0 0)) * x (DeltaN.cellEquiv _ (cellPair 1 0)) := by
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv (DeltaN.corolla.{u} 2).shape).surjective j
  rw [cut_monoidFunctor_map_apply, Finset.filter_true_of_mem fun c _ => ?_,
    ← Equiv.prod_comp cellsTwoOne, Fin.prod_univ_two]
  · rfl
  · revert c d
    decide

/-- In the infinity-category with two compatible tensor products of a commutative monoid `M`
the second tensor product is the multiplication of `M` as well. -/
theorem commMonoid_map_mul_second (x : Fin (DeltaN.numCells ![⦋1⦌, ⦋2⦌]) → M)
    (j : Fin (DeltaN.numCells (DeltaN.corolla.{u} 2).shape)) :
    (monoidFunctor M).map
        ((DeltaN.cut.{u} 2).map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).op) x j =
      x (DeltaN.cellEquiv _ (cellPair 0 0)) * x (DeltaN.cellEquiv _ (cellPair 0 1)) := by
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv (DeltaN.corolla.{u} 2).shape).surjective j
  rw [cut_monoidFunctor_map_apply, Finset.filter_true_of_mem fun c _ => ?_,
    ← Equiv.prod_comp cellsOneTwo, Fin.prod_univ_two]
  · rfl
  · revert c d
    decide

variable (M) in
/-- A real example with two compatible tensor products: for a commutative monoid `M` the nerve
of the category of elements of the functor sending `I` to the families of elements of `M`
indexed by the cells of `I` is an infinity-category with two compatible tensor products, and
both tensor products are the multiplication of `M`: the active maps
`([1], [1]) → ([2], [1])` and `([1], [1]) → ([1], [2])` send a family indexed by two cells to
the product of its two entries. -/
theorem isDeltaMonoidal_commMonoid_two :
    IsDeltaMonoidal 2 (C := nerve (DeltaN.cut.{u} 2 ⋙ monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (DeltaN.cut.{u} 2 ⋙ monoidFunctor M))) ∧
      (∀ (x : Fin (DeltaN.numCells ![⦋2⦌, ⦋1⦌]) → M)
        (j : Fin (DeltaN.numCells (DeltaN.corolla.{u} 2).shape)),
        (monoidFunctor M).map
            ((DeltaN.cut.{u} 2).map (corollaHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op) x j =
          x (DeltaN.cellEquiv _ (cellPair 0 0)) * x (DeltaN.cellEquiv _ (cellPair 1 0))) ∧
      ∀ (x : Fin (DeltaN.numCells ![⦋1⦌, ⦋2⦌]) → M)
        (j : Fin (DeltaN.numCells (DeltaN.corolla.{u} 2).shape)),
        (monoidFunctor M).map
            ((DeltaN.cut.{u} 2).map (corollaHom (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).op) x j =
          x (DeltaN.cellEquiv _ (cellPair 0 0)) * x (DeltaN.cellEquiv _ (cellPair 0 1)) :=
  ⟨isDeltaMonoidal_commMonoid M 2, commMonoid_map_mul_first, commMonoid_map_mul_second⟩

end CommMonoid

end TwoTensor

/-! ### The truth values -/

section TruthValues

/-- The truth values with `n` compatible tensor products, all of them disjunction, are a
`Δⁿ`-monoidal infinity-category, for every `n`: the pullback of the symmetric monoidal
infinity-category of truth values along the nerve of the cut functor from the opposite of `Δⁿ`
to pointed finite sets. -/
theorem isDeltaMonoidal_truthValues (n : ℕ) : IsDeltaMonoidal n (PropFam.deltaProj.{u} n) :=
  PropFam.isDeltaMonoidal_deltaProj n

/-- The underlying infinity-category of the `Δⁿ`-monoidal infinity-category of truth values is
the poset of truth values: its objects have truth values, all of which occur, its morphisms go
from a truth value to a truth value that it implies, and maps to it are determined by the truth
values of their vertices.  So it is not the nerve of a set: it has a morphism from an object of
value false to an object of value true. -/
theorem exists_isThin_deltaUnderlying_truthValues (n : ℕ) :
    IsDeltaMonoidal n (PropFam.deltaProj.{u} n) ∧
      ∃ val : (deltaUnderlying n (PropFam.deltaProj.{u} n) : SSet.{u}) _⦋0⦌ → Prop,
        IsThin (deltaUnderlying n (PropFam.deltaProj.{u} n) : SSet.{u}) val (fun _ => True) ∧
          ∃ e : (deltaUnderlying n (PropFam.deltaProj.{u} n) : SSet.{u}) _⦋1⦌,
            ¬ val ((deltaUnderlying n (PropFam.deltaProj.{u} n) : SSet.{u}).δ 1 e) ∧
              val ((deltaUnderlying n (PropFam.deltaProj.{u} n) : SSet.{u}).δ 0 e) := by
  have hthin := PropFam.isThin_fibre (PropFam.isPullback_deltaProj.{u} n)
    (op (DeltaN.corolla.{u} n)) (DeltaN.numCells_corolla.{u} n)
  refine ⟨isDeltaMonoidal_truthValues n, _, hthin, ?_⟩
  obtain ⟨f, hf⟩ := hthin.2.2.2 Δ[1]
    (fun v => stdSimplex.obj₀Equiv v = (1 : Fin 2)) (fun _ => trivial) (fun e h => by
      have := stdSimplex_δ_one_le_δ_zero e
      rw [h] at this
      exact le_antisymm (Fin.le_last _) this)
  have h1 : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 (stdSimplex.objEquiv.symm (𝟙 _))) =
      (0 : Fin 2) := rfl
  have h0 : stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 (stdSimplex.objEquiv.symm (𝟙 _))) =
      (1 : Fin 2) := rfl
  refine ⟨f.app _ (stdSimplex.objEquiv.symm (𝟙 _)), ?_, ?_⟩
  · refine fun h => absurd (h1.symm.trans ((hf _).1 ?_)) (by decide)
    rw [δ_naturality_apply]
    exact h
  · exact (congrArg _ (δ_naturality_apply f (n := 0) 0 _)).mp ((hf _).2 h0)

end TruthValues

/-! ### Vector spaces -/

section VectorSpaces

open FoundationalLemmas.TensorPresentable

/-- The vector spaces over `ℚ` with `n` compatible tensor products, all of them the tensor product
over `ℚ`: the pullback of this symmetric monoidal infinity-category along the nerve of the cut
functor. -/
noncomputable abbrev vectDelta (n : ℕ) :
    pullback RatVect.vectTensor.proj (NDelta.cut n) ⟶ NDelta.{1} n :=
  pullback.snd _ _

/-- A real example for every `n`: the vector spaces over `ℚ`, a presentably symmetric monoidal
infinity-category, form a `Δⁿ`-monoidal infinity-category with the tensor product over `ℚ` in each
of the `n` directions. Its fibre over `I` is the nerve of the category of the families of vector
spaces indexed by the cells of `I`. -/
theorem isDeltaMonoidal_vectDelta (n : ℕ) :
    RatVect.vectTensor.IsPresentablySymmetricMonoidal.{0} ∧ IsDeltaMonoidal n (vectDelta n) ∧
      (∀ (k : Fin n) (D : SSet.{1}) (r : D ⟶ NDelta 1), IsUnderlyingMonoidal (vectDelta n) k r →
        IsDeltaOfSymmetric RatVect.vectTensor.proj r) ∧
      ∀ I, Nonempty (nerve (Fin (DeltaN.numCells I) → ModuleCat.{0} ℚ) ≅
        (fibre (vectDelta n) (NDelta.pt I) : SSet.{1})) := by
  have sq := IsPullback.of_hasPullback RatVect.vectTensor.proj (NDelta.cut.{1} n)
  exact ⟨((isTensorPresentable_iff_isPresentablySymmetricMonoidal _ _).1
      RatVect.isTensorPresentable_vectTensor).2.2.2, RatVect.isDeltaMonoidal_of_isPullback_proj sq,
    fun _ _ _ => IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨_, sq⟩,
    RatVect.nonempty_fibre_iso_nerve sq⟩

/-- The underlying infinity-category of this `Δⁿ`-monoidal infinity-category has an equivalence that
is not homotopic to an identity: doubling a rational number. -/
theorem exists_isInvertibleEdge_vectDelta (n : ℕ) :
    ∃ (x : (deltaUnderlying n (vectDelta n) : SSet.{1}) _⦋0⦌) (f : SSet.Edge x x),
      IsInvertibleEdge f ∧ IsEmpty (SSet.Edge.CompStruct f (SSet.Edge.id x) (SSet.Edge.id x)) :=
  RatVect.exists_isInvertibleEdge_not_homotopic_id (IsPullback.of_hasPullback _ _)

end VectorSpaces

/-! ### The underlying monoidal infinity-categories -/

section Underlying

variable {n : ℕ} {C D : SSet.{u}}

/-- The morphism of the simplex category that picks out the elementary interval `{i, i + 1}`
sends `y` to `i + y`. -/
theorem val_mkOfSucc {m : ℕ} (i : Fin m) (y : Fin 2) :
    ((SimplexCategory.mkOfSucc i).toOrderHom y : ℕ) = i + y := by
  fin_cases y <;> rfl

/-- The inclusion of the `k`-th axis sends the corolla of `Δ¹` to the corolla of `Δⁿ`. -/
theorem incl_obj_corolla (k : Fin n) :
    (DeltaN.incl.{u} k).obj (DeltaN.corolla 1) = DeltaN.corolla n :=
  congrArg DeltaN.of (funext fun j => SimplexCategory.ext (DeltaN.len_inclFactor_one k j))

/-- The cells of the image of `I` under the inclusion of the `k`-th axis are the cells of
`I`. -/
def inclCellEquiv (k : Fin n) (I : Fin 1 → SimplexCategory) :
    DeltaN.Cell I ≃ DeltaN.Cell ((DeltaN.incl.{u} k).obj (DeltaN.of I)).shape where
  toFun c := DeltaN.inclCell k (DeltaN.of.{u} I) (c 0)
  invFun c' := fun j => ⟨c' k, by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact DeltaN.cell_val_self_lt k (DeltaN.of.{u} I) c'⟩
  left_inv c := funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Fin.ext (DeltaN.inclCell_val_self k (DeltaN.of.{u} I) (c 0))
  right_inv c' := DeltaN.cell_ext_of_val_self k (DeltaN.of.{u} I)
    (DeltaN.inclCell_val_self k (DeltaN.of.{u} I) _)

/-- Every underlying monoidal infinity-category of a `Δⁿ`-monoidal infinity-category is a
monoidal infinity-category: an infinity-category with `n` compatible tensor products has `n`
tensor products, one for each axis. -/
theorem isDeltaMonoidal_of_isUnderlyingMonoidal {p : C ⟶ NDelta.{u} n} {k : Fin n}
    {r : D ⟶ NDelta.{u} 1} (h : IsUnderlyingMonoidal p k r) : IsDeltaMonoidal 1 r := by
  obtain ⟨hp, t, sq⟩ := h
  refine isDeltaMonoidal_of_isPullback_nerveMap (DeltaN.incl.{u} k) sq hp (incl_obj_corolla k)
    fun I => ⟨inclCellEquiv k I, fun c j x => ?_⟩
  by_cases hj : j = k
  · subst hj
    refine (DeltaN.val_inclFactor_map_self j (SimplexCategory.mkOfSucc (c 0)) x).trans ?_
    rw [val_mkOfSucc]
    exact congrArg (· + (x : ℕ)) (DeltaN.inclCell_val_self j (DeltaN.of I) (c 0)).symm
  · refine (DeltaN.val_inclFactor_map_of_ne k hj (SimplexCategory.mkOfSucc (c 0)) x).trans ?_
    have h0 : (inclCellEquiv.{u} k I c j : ℕ) = 0 :=
      DeltaN.cell_val_of_ne k (DeltaN.of.{u} I) _ hj
    rw [h0, Nat.zero_add]

end Underlying

/-! ### A real example whose Segal maps are not isomorphisms -/

section Thick

/-- A real example whose Segal maps are equivalences and not isomorphisms: the product of the
base `N((Δⁿ)ᵒᵖ)` with the nerve of the category with objects the elements of a nonempty type
`A` and exactly one morphism between any two objects is an infinity-category with `n`
compatible tensor products.  Its underlying infinity-category is equivalent to a point and has
the elements of `A` as objects. -/
theorem isDeltaMonoidal_fst_nerve_codiscrete (n : ℕ) (A : Type u) [Nonempty A] :
    IsDeltaMonoidal n (fst (NDelta.{u} n) (nerve (Codiscrete A))) := by
  have := HigherCat.kanComplex_nerve_codiscrete A
  exact isDeltaMonoidal_fst _ fun _ => ThickPoint.isEquivalence_pi_lift_id _ A

/-- The product of the base `N((Δⁿ⁺¹)ᵒᵖ)` with the nerve of the category with objects the
elements of `A` and exactly one morphism between any two objects, where `A` has two elements,
is an infinity-category with `n + 1` compatible tensor products whose Segal map over
`([0], …, [0])` is an equivalence and not an isomorphism: its source has the elements of `A` as
objects, and its target, a product over the cells of `([0], …, [0])`, of which there are none,
is a point. -/
theorem isEquivalence_segal_and_not_isIso (n : ℕ) (A : Type u) [Nontrivial A]
    (F : DeltaN.Cell (fun _ : Fin (n + 1) => ⦋0⦌) →
      ((fibre (fst (NDelta.{u} (n + 1)) (nerve (Codiscrete A)))
        (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
          fibre (fst (NDelta.{u} (n + 1)) (nerve (Codiscrete A))) (NDelta.corolla (n + 1)))) :
    IsDeltaMonoidal (n + 1) (fst (NDelta.{u} (n + 1)) (nerve (Codiscrete A))) ∧
      IsEquivalence (Pi.lift F) ∧ ¬ IsIso (Pi.lift F) := by
  have : IsEmpty (DeltaN.Cell fun _ : Fin (n + 1) => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  refine ⟨isDeltaMonoidal_fst_nerve_codiscrete (n + 1) A, ?_,
    fun hiso => ThickPoint.not_injective_pi_lift_of_isEmpty _ A _ _ F ?_⟩
  · obtain ⟨F', -, hF'⟩ := (isDeltaMonoidal_fst_nerve_codiscrete (n + 1) A).segal fun _ => ⦋0⦌
    rwa [show F = F' from funext fun c => isEmptyElim c]
  · have : IsIso ((Pi.lift F).app (op ⦋0⦌)) := inferInstance
    exact ((isIso_iff_bijective _).1 this).injective

/-- The product of the base with the nerve of the category with objects the elements of `A`
and exactly one morphism between any two objects, where `A` has two elements, is an
infinity-category with `n` compatible tensor products in which coCartesian lifts are not
unique: every edge of the base has two different coCartesian lifts with the same source. -/
theorem exists_ne_isCoCartesianEdge_fst_nerve_codiscrete (n : ℕ) (A : Type u) [Nontrivial A]
    (f : (NDelta.{u} n) _⦋1⦌) :
    IsDeltaMonoidal n (fst (NDelta.{u} n) (nerve (Codiscrete A))) ∧
      ∃ e e' : (NDelta.{u} n ⊗ nerve (Codiscrete A) : SSet.{u}) _⦋1⦌, e ≠ e' ∧
        (NDelta.{u} n ⊗ nerve (Codiscrete A)).δ 1 e =
          (NDelta.{u} n ⊗ nerve (Codiscrete A)).δ 1 e' ∧
        (fst (NDelta.{u} n) (nerve (Codiscrete A))).app _ e = f ∧
        (fst (NDelta.{u} n) (nerve (Codiscrete A))).app _ e' = f ∧
        IsCoCartesianEdge (fst (NDelta.{u} n) (nerve (Codiscrete A))) e ∧
        IsCoCartesianEdge (fst (NDelta.{u} n) (nerve (Codiscrete A))) e' :=
  ⟨isDeltaMonoidal_fst_nerve_codiscrete n A, ThickPoint.exists_ne_isCoCartesianEdge_fst _ A f⟩

end Thick

end DeltaMonoidalSanity

end InfinityCat
