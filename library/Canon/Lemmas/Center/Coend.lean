/-
The coend of `Z ↦ Z' ⊗ V ⊗ Z` over a finite split semisimple monoidal category.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The object `⨁ᵢ X'ᵢ ⊗ V ⊗ Xᵢ` as a coend

Let `C` be a linear monoidal category, `X : ι → C` a finite Hom-orthogonal family of objects with
scalar endomorphisms such that every object is a finite direct sum of members of the family
(`CenterInduction.IsSplitSemisimple`), and let `X' i` be a right dual of `X i`.

For an object `V` we consider `indObj X X' V = ⨁ᵢ X' i ⊗ V ⊗ X i`. For every object `Z` with a
right dual `Z'` (any exact pairing) there is a canonical morphism
`iota : Z' ⊗ V ⊗ Z ⟶ indObj X X' V`; these morphisms are dinatural in `Z` (`iota_dinatural`),
restrict to the inclusions of the summands on the members of the family (`iota_family`), and
are universal among dinatural families, also after applying an additive functor
(`map_iota_desc`). In other words `indObj X X' V` is the coend of `Z ↦ Z' ⊗ V ⊗ Z`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w v₂ u₂

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Dmap

variable (V : C)

/-- The morphism `A' ⊗ V ⊗ Z ⟶ B' ⊗ V ⊗ W` induced by `a : A' ⟶ B'` and `b : Z ⟶ W`. -/
def dmap {A' B' Z W : C} (a : A' ⟶ B') (b : Z ⟶ W) : A' ⊗ V ⊗ Z ⟶ B' ⊗ V ⊗ W :=
  a ▷ (V ⊗ Z) ≫ B' ◁ V ◁ b

/-- `dmap` in the other order of whiskerings. -/
theorem dmap_eq' {A' B' Z W : C} (a : A' ⟶ B') (b : Z ⟶ W) :
    dmap V a b = A' ◁ V ◁ b ≫ a ▷ (V ⊗ W) := by
  rw [dmap, whisker_exchange]

/-- The map `dmap V` of two identities is the identity. -/
@[simp]
theorem dmap_id (A' Z : C) : dmap V (𝟙 A') (𝟙 Z) = 𝟙 _ := by
  simp [dmap]

/-- The map `dmap V` respects composition in both arguments. -/
@[reassoc (attr := simp)]
theorem dmap_comp {A' B' D' Z W T : C} (a : A' ⟶ B') (a' : B' ⟶ D') (b : Z ⟶ W) (b' : W ⟶ T) :
    dmap V a b ≫ dmap V a' b' = dmap V (a ≫ a') (b ≫ b') := by
  simp only [dmap, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The map `dmap V` vanishes when its left argument is zero. -/
@[simp]
theorem dmap_zero_left {A' B' Z W : C} (b : Z ⟶ W) : dmap V (0 : A' ⟶ B') b = 0 := by
  simp [dmap]

/-- The map `dmap V` vanishes when its right argument is zero. -/
@[simp]
theorem dmap_zero_right {A' B' Z W : C} (a : A' ⟶ B') : dmap V a (0 : Z ⟶ W) = 0 := by
  simp [dmap]

/-- The map `dmap V` is additive in the left argument. -/
theorem dmap_add_left {A' B' Z W : C} (a a' : A' ⟶ B') (b : Z ⟶ W) :
    dmap V (a + a') b = dmap V a b + dmap V a' b := by
  simp [dmap]

/-- The map `dmap V` is additive in the right argument. -/
theorem dmap_add_right {A' B' Z W : C} (a : A' ⟶ B') (b b' : Z ⟶ W) :
    dmap V a (b + b') = dmap V a b + dmap V a b' := by
  simp [dmap]

/-- The map `dmap V` takes a finite sum in the left argument to the sum of the values. -/
theorem dmap_sum_left {A' B' Z W : C} {J : Type*} (s : Finset J) (a : J → (A' ⟶ B'))
    (b : Z ⟶ W) : dmap V (∑ j ∈ s, a j) b = ∑ j ∈ s, dmap V (a j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, dmap_add_left, ih]

/-- The map `dmap V` takes a finite sum in the right argument to the sum of the values. -/
theorem dmap_sum_right {A' B' Z W : C} {J : Type*} (s : Finset J) (a : A' ⟶ B')
    (b : J → (Z ⟶ W)) : dmap V a (∑ j ∈ s, b j) = ∑ j ∈ s, dmap V a (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, dmap_add_right, ih]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The map `dmap V` commutes with scalars in the left argument. -/
theorem dmap_smul_left {A' B' Z W : C} (c : k) (a : A' ⟶ B') (b : Z ⟶ W) :
    dmap V (c • a) b = c • dmap V a b := by
  simp [dmap]

/-- The map `dmap V` commutes with scalars in the right argument. -/
theorem dmap_smul_right {A' B' Z W : C} (c : k) (a : A' ⟶ B') (b : Z ⟶ W) :
    dmap V a (c • b) = c • dmap V a b := by
  simp [dmap]

end Dmap

section Family

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} (X X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]

variable (k) in
/-- The family `X` is Hom-orthogonal with scalar endomorphisms, and every object is a finite
direct sum of members of the family. -/
structure IsSplitSemisimple : Prop where
  /-- There are no nonzero morphisms between distinct members. -/
  orth : HomOrthogonal X
  /-- Every endomorphism of a member is a scalar. -/
  scalar : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)
  /-- Every object decomposes over the family. -/
  decomp : ∀ Z : C, Nonempty (Decomposition X Z)

variable (V : C)

/-- The `i`-th summand `X' i ⊗ V ⊗ X i` of the induced object. -/
abbrev summand (i : ι) : C := X' i ⊗ V ⊗ X i

variable [HasBiproduct (summand X X' V)]

/-- The object `⨁ᵢ X' i ⊗ V ⊗ X i`. -/
noncomputable abbrev indObj : C := ⨁ summand X X' V

/-- The inclusion of the `i`-th summand of `indObj`. -/
noncomputable abbrev inj (i : ι) : X' i ⊗ V ⊗ X i ⟶ indObj X X' V := biproduct.ι (summand X X' V) i

/-- The projection to the `i`-th summand of `indObj`. -/
noncomputable abbrev prj (i : ι) : indObj X X' V ⟶ X' i ⊗ V ⊗ X i := biproduct.π (summand X X' V) i

variable {X}

/-- The inclusions of the summands are dinatural with respect to morphisms between members of
the family. -/
theorem inj_dinatural (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    {i i' : ι} (g : X i ⟶ X i') :
    dmap V (rightMate (X i) (X' i) (X i') (X' i') g) (𝟙 (X i)) ≫ inj X X' V i =
      dmap V (𝟙 (X' i')) g ≫ inj X X' V i' := by
  by_cases h : i = i'
  · subst h
    obtain ⟨c, rfl⟩ := hs i g
    rw [rightMate_smul, rightMate_id, dmap_smul_left, dmap_smul_right]
  · have : g = 0 := o.eq_zero h g
    subst this
    rw [rightMate_zero, dmap_zero_left, dmap_zero_right, zero_comp, zero_comp]

/-- The morphism `Z' ⊗ V ⊗ Z ⟶ ⨁ᵢ X' i ⊗ V ⊗ X i` attached to a decomposition of `Z` and a
right dual `Z'` of `Z`. -/
noncomputable def iotaOf {Z : C} (D : Decomposition X Z) (Z' : C) [ExactPairing Z Z'] :
    Z' ⊗ V ⊗ Z ⟶ indObj X X' V :=
  ∑ j, dmap V (rightMate (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)) (D.π j) ≫
    inj X X' V (D.idx j)

/-- The morphisms `iotaOf` are dinatural; in particular they do not depend on the
decomposition. -/
theorem iotaOf_dinatural (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Z W : C}
    (D : Decomposition X Z) (E : Decomposition X W) (Z' W' : C) [ExactPairing Z Z']
    [ExactPairing W W'] (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ≫ iotaOf X' V D Z' =
      dmap V (𝟙 W') f ≫ iotaOf X' V E W' := by
  have key : ∀ j l, dmap V (rightMate (X (D.idx j)) (X' (D.idx j)) W W' (D.ι j ≫ f ≫ E.π l ≫ E.ι l))
      (D.π j) ≫ inj X X' V (D.idx j) =
      dmap V (rightMate (X (E.idx l)) (X' (E.idx l)) W W' (E.ι l)) (D.π j ≫ D.ι j ≫ f ≫ E.π l) ≫
        inj X X' V (E.idx l) := by
    intro j l
    have h1 : D.ι j ≫ f ≫ E.π l ≫ E.ι l = (D.ι j ≫ f ≫ E.π l) ≫ E.ι l := by
      simp only [Category.assoc]
    rw [h1, rightMate_comp (Y' := X' (E.idx l))]
    calc _ = dmap V (rightMate (X (E.idx l)) (X' (E.idx l)) W W' (E.ι l)) (D.π j) ≫
          dmap V (rightMate (X (D.idx j)) (X' (D.idx j)) (X (E.idx l)) (X' (E.idx l))
            (D.ι j ≫ f ≫ E.π l)) (𝟙 _) ≫ inj X X' V (D.idx j) := by
          rw [dmap_comp_assoc, Category.comp_id]
      _ = dmap V (rightMate (X (E.idx l)) (X' (E.idx l)) W W' (E.ι l)) (D.π j) ≫
          dmap V (𝟙 _) (D.ι j ≫ f ≫ E.π l) ≫ inj X X' V (E.idx l) := by
          rw [inj_dinatural X' V o hs]
      _ = _ := by
          rw [dmap_comp_assoc, Category.comp_id]
  calc dmap V (rightMate Z Z' W W' f) (𝟙 Z) ≫ iotaOf X' V D Z'
      = ∑ j, dmap V (rightMate (X (D.idx j)) (X' (D.idx j)) W W' (D.ι j ≫ f)) (D.π j) ≫
          inj X X' V (D.idx j) := by
        rw [iotaOf, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dmap_comp_assoc, Category.id_comp, ← rightMate_comp]
    _ = ∑ j, ∑ l, dmap V (rightMate (X (D.idx j)) (X' (D.idx j)) W W'
          (D.ι j ≫ f ≫ E.π l ≫ E.ι l)) (D.π j) ≫ inj X X' V (D.idx j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Preadditive.sum_comp, ← dmap_sum_left, ← rightMate_sum]
        congr 3
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, E.total, Category.comp_id]
    _ = ∑ j, ∑ l, dmap V (rightMate (X (E.idx l)) (X' (E.idx l)) W W' (E.ι l))
          (D.π j ≫ D.ι j ≫ f ≫ E.π l) ≫ inj X X' V (E.idx l) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => key j l
    _ = ∑ l, ∑ j, dmap V (rightMate (X (E.idx l)) (X' (E.idx l)) W W' (E.ι l))
          (D.π j ≫ D.ι j ≫ f ≫ E.π l) ≫ inj X X' V (E.idx l) := Finset.sum_comm
    _ = ∑ l, dmap V (rightMate (X (E.idx l)) (X' (E.idx l)) W W' (E.ι l)) (f ≫ E.π l) ≫
          inj X X' V (E.idx l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Preadditive.sum_comp, ← dmap_sum_right]
        congr 2
        simp only [← Category.assoc]
        rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, D.total, Category.id_comp]
    _ = dmap V (𝟙 W') f ≫ iotaOf X' V E W' := by
        rw [iotaOf, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [dmap_comp_assoc, Category.id_comp]

/-- The canonical morphism `Z' ⊗ V ⊗ Z ⟶ ⨁ᵢ X' i ⊗ V ⊗ X i`, for an object `Z` with a right
dual `Z'`. -/
noncomputable def iota (h : IsSplitSemisimple k X) (Z Z' : C) [ExactPairing Z Z'] :
    Z' ⊗ V ⊗ Z ⟶ indObj X X' V :=
  iotaOf X' V (h.decomp Z).some Z'

/-- The canonical morphism can be computed from any decomposition. -/
theorem iota_eq_iotaOf (h : IsSplitSemisimple k X) {Z : C} (D : Decomposition X Z) (Z' : C)
    [ExactPairing Z Z'] : iota X' V h Z Z' = iotaOf X' V D Z' := by
  have := iotaOf_dinatural X' V h.orth h.scalar (h.decomp Z).some D Z' Z' (𝟙 Z)
  rwa [rightMate_id, dmap_id, Category.id_comp, Category.id_comp] at this

/-- The canonical morphisms `iota` are dinatural in the object `Z`. -/
theorem iota_dinatural (h : IsSplitSemisimple k X) (Z Z' W W' : C) [ExactPairing Z Z']
    [ExactPairing W W'] (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ≫ iota X' V h Z Z' =
      dmap V (𝟙 W') f ≫ iota X' V h W W' :=
  iotaOf_dinatural X' V h.orth h.scalar _ _ Z' W' f

/-- The decomposition of a member of the family with one summand. -/
def Decomposition.ofMember (X : ι → C) (i : ι) : Decomposition X (X i) where
  n := 1
  idx _ := i
  ι _ := 𝟙 _
  π _ := 𝟙 _
  ι_π _ := Category.id_comp _
  ι_π_ne j j' hj := absurd (Subsingleton.elim j j') hj
  total := by simp

/-- On a member of the family, the canonical morphism is the inclusion of its summand. -/
theorem iota_family (h : IsSplitSemisimple k X) (i : ι) :
    iota X' V h (X i) (X' i) = inj X X' V i := by
  rw [iota_eq_iotaOf X' V h (Decomposition.ofMember X i), iotaOf]
  change ∑ _j : Fin 1, dmap V (rightMate (X i) (X' i) (X i) (X' i) (𝟙 (X i))) (𝟙 (X i)) ≫
    inj X X' V i = _
  rw [Fin.sum_univ_one, rightMate_id, dmap_id, Category.id_comp]

section Universal

variable [Fintype ι] {P : Type u₂} [Category.{v₂} P] [Preadditive P] (G : C ⥤ P) [G.Additive]
  {T : P}

omit [MonoidalPreadditive C] [∀ i, ExactPairing (X i) (X' i)] in
/-- The identity of `indObj` is the sum of the projections followed by the inclusions. -/
theorem prj_inj_total : ∑ i, prj X X' V i ≫ inj X X' V i = 𝟙 (indObj X X' V) :=
  IsBilimit.total (biproduct.isBilimit _)

omit [MonoidalPreadditive C] [∀ i, ExactPairing (X i) (X' i)] in
/-- A morphism out of the image of `indObj` under an additive functor is determined by its
restrictions to the summands. -/
theorem map_indObj_hom_ext {f g : G.obj (indObj X X' V) ⟶ T}
    (hfg : ∀ i, G.map (inj X X' V i) ≫ f = G.map (inj X X' V i) ≫ g) : f = g := by
  have key : ∀ u : G.obj (indObj X X' V) ⟶ T,
      u = ∑ i, G.map (prj X X' V i) ≫ G.map (inj X X' V i) ≫ u := by
    intro u
    simp only [← Category.assoc, ← G.map_comp]
    rw [← Preadditive.sum_comp, ← G.map_sum, prj_inj_total, G.map_id, Category.id_comp]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun i _ => by rw [hfg]

omit [MonoidalPreadditive C] [∀ i, ExactPairing (X i) (X' i)] in
/-- The morphism out of the image of `indObj` with prescribed restrictions to the summands. -/
theorem map_inj_desc (ψ : ∀ i, G.obj (X' i ⊗ V ⊗ X i) ⟶ T) (a : ι) :
    G.map (inj X X' V a) ≫ ∑ i, G.map (prj X X' V i) ≫ ψ i = ψ a := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single a]
  · rw [← Category.assoc, ← G.map_comp, biproduct.ι_π_self, G.map_id, Category.id_comp]
  · intro i _ hi
    rw [← Category.assoc, ← G.map_comp, biproduct.ι_π_ne _ (Ne.symm hi), G.map_zero, zero_comp]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- **Universal property.** Let `φ` be a family of morphisms `G (Z' ⊗ V ⊗ Z) ⟶ T`, one for each
object `Z` with a right dual `Z'`, that is dinatural in `Z`. Then the morphism
`G (⨁ᵢ X' i ⊗ V ⊗ X i) ⟶ T` assembled from its members on the family `X` restricts to `φ` along
every canonical morphism `iota`. -/
theorem map_iota_desc (h : IsSplitSemisimple k X)
    (φ : ∀ (Z Z' : C) [ExactPairing Z Z'], G.obj (Z' ⊗ V ⊗ Z) ⟶ T)
    (hφ : ∀ (Z Z' W W' : C) [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W),
      G.map (dmap V (rightMate Z Z' W W' f) (𝟙 Z)) ≫ φ Z Z' =
        G.map (dmap V (𝟙 W') f) ≫ φ W W')
    (Z Z' : C) [ExactPairing Z Z'] :
    G.map (iota X' V h Z Z') ≫ ∑ i, G.map (prj X X' V i) ≫ φ (X i) (X' i) = φ Z Z' := by
  obtain ⟨D⟩ := h.decomp Z
  rw [iota_eq_iotaOf X' V h D, iotaOf, G.map_sum, Preadditive.sum_comp]
  have step : ∀ j, G.map (dmap V (rightMate (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)) (D.π j) ≫
      inj X X' V (D.idx j)) ≫ ∑ i, G.map (prj X X' V i) ≫ φ (X i) (X' i) =
      G.map (dmap V (rightMate Z Z' Z Z' (D.π j ≫ D.ι j)) (𝟙 Z)) ≫ φ Z Z' := by
    intro j
    rw [G.map_comp, Category.assoc, map_inj_desc X' V G (fun i => φ (X i) (X' i))]
    have h2 : dmap V (rightMate (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)) (D.π j) =
        dmap V (rightMate (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)) (𝟙 Z) ≫
          dmap V (𝟙 _) (D.π j) := by
      rw [dmap_comp, Category.comp_id, Category.id_comp]
    rw [h2, G.map_comp, Category.assoc, ← hφ Z Z' (X (D.idx j)) (X' (D.idx j)) (D.π j),
      ← Category.assoc, ← G.map_comp, dmap_comp, Category.comp_id,
      ← rightMate_comp (Y' := X' (D.idx j))]
  rw [Finset.sum_congr rfl fun j _ => step j, ← Preadditive.sum_comp, ← G.map_sum,
    ← dmap_sum_left, ← rightMate_sum, D.total, rightMate_id, dmap_id, G.map_id, Category.id_comp]

end Universal

end Family

end CenterInduction
