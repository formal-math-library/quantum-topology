import Canon.HigherCat.DeltaMonoid
import Canon.Lemmas.HigherCat.BarCells
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.MonoidNerve
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for `Δᵐ`-monoids in n-fold Segal spaces

The cells of an object `J = ([j₁], …, [jₘ])` of `Δᵐ` are tested by values: there are
`j₁ ⋯ jₘ` of them, the morphism of a cell sends `0` and `1` in the coordinate `k` to the two
ends of the `k`-th elementary interval of the cell, different cells have different morphisms,
and the morphisms of the cells are exactly the morphisms from the corolla that are inclusions
of elementary intervals in every coordinate.

For `Δᵐ`-monoids the example is a commutative monoid `A`: its `m`-fold bar construction, whose
value at `J` is the set of labellings of the cells of `J` by elements of `A`, taken as discrete
spaces constant in all `n` directions. A morphism from the corolla to `J` sends a labelling to
the sum of the labels in its box, so that each of the `m` multiplications of the value at the
corolla is the addition of `A`. In general a functor to sets, taken in this way, is a
`Δᵐ`-monoid exactly when its Segal maps are bijective. For `m = 0` a `Δᵐ`-monoid is a single
n-fold Segal space. The constant functor on a discrete space is a `Δᵐ`-monoid with `m > 0` only
for a one-point space, and for every `Δᵐ`-monoid the value at a `J` with an entry `[0]` is
levelwise weakly contractible.
-/

namespace HigherCat

namespace DeltaMonoidSanity

universe u

open CategoryTheory Simplicial Opposite Limits

variable {m n : ℕ}

/-! ### The cells -/

/-- In the coordinate `k` the morphism of a cell `c` of `J` sends `0` to the lower end `c k` of
the `k`-th elementary interval of the cell. -/
theorem cellMorphism_apply_zero (J : Fin m → SimplexCategory) (c : ∀ k, Fin (J k).len)
    (k : Fin m) : (cellMorphism J c k).toOrderHom 0 = (c k).castSucc :=
  rfl

/-- In the coordinate `k` the morphism of a cell `c` of `J` sends `1` to the upper end
`c k + 1` of the `k`-th elementary interval of the cell. -/
theorem cellMorphism_apply_one (J : Fin m → SimplexCategory) (c : ∀ k, Fin (J k).len)
    (k : Fin m) : (cellMorphism J c k).toOrderHom 1 = (c k).succ :=
  rfl

/-- Different cells have different morphisms. -/
theorem cellMorphism_injective (J : Fin m → SimplexCategory) :
    Function.Injective (cellMorphism J) := fun c c' h => by
  funext k
  have h0 : (cellMorphism J c k).toOrderHom 0 = (cellMorphism J c' k).toOrderHom 0 := by rw [h]
  exact Fin.castSucc_injective _ h0

/-- The morphisms of the cells of `J` are exactly the morphisms from the corolla to `J` that in
every coordinate are the inclusion of an elementary interval `{i, i + 1}`. -/
theorem exists_cellMorphism_eq_iff (J : Fin m → SimplexCategory)
    (f : (fun _ : Fin m => ⦋1⦌) ⟶ J) :
    (∃ c, cellMorphism J c = f) ↔
      ∀ k, ((f k).toOrderHom 1 : ℕ) = ((f k).toOrderHom 0 : ℕ) + 1 := by
  constructor
  · rintro ⟨c, rfl⟩ k
    rfl
  · intro h
    refine ⟨fun k => ⟨(f k).toOrderHom 0, ?_⟩, ?_⟩
    · have := ((f k).toOrderHom 1).2
      have := h k
      omega
    · funext k
      apply SimplexCategory.Hom.ext
      ext i : 2
      fin_cases i
      · rfl
      · exact Fin.ext (h k).symm

/-- The object `([j₁], …, [jₘ])` has `j₁ ⋯ jₘ` cells. -/
theorem card_cells (J : Fin m → SimplexCategory) :
    Nat.card (∀ k, Fin (J k).len) = ∏ k, (J k).len := by
  rw [Nat.card_pi]
  simp

/-- The corolla has one cell, and its morphism is the identity. -/
theorem cellMorphism_corolla (c : ∀ _ : Fin m, Fin (⦋1⦌ : SimplexCategory).len) :
    cellMorphism (fun _ : Fin m => ⦋1⦌) c = 𝟙 _ := by
  funext k
  apply SimplexCategory.Hom.ext
  ext i : 2
  have hc : c k = 0 := Subsingleton.elim (α := Fin 1) _ _
  fin_cases i
  · exact (cellMorphism_apply_zero _ c k).trans (by rw [hc]; rfl)
  · exact (cellMorphism_apply_one _ c k).trans (by rw [hc]; rfl)

/-! ### `Δᵐ`-monoids -/

/-- The n-fold Segal space underlying a `Δᵐ`-monoid, its value at the corolla, is an n-fold
Segal space, and so is every other value. -/
theorem isNFoldSegal_obj_of_isDeltaMonoid
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} n} (hB : IsDeltaMonoid B)
    (J : Fin m → SimplexCategory) :
    IsNFoldSegal (B.obj (op fun _ => ⦋1⦌)) ∧ IsNFoldSegal (B.obj (op J)) :=
  ⟨hB.1 _, hB.1 _⟩

/-- In a `Δᵐ`-monoid the value at a `J` with an entry `[0]` is levelwise weakly contractible:
such a `J` has no cell, and at every multi-index the map from the value to the point is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_obj_to_stdSimplex_zero
    {B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} n} (hB : IsDeltaMonoid B)
    (J : Fin m → SimplexCategory) {i : Fin m} (hi : (J i).len = 0)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (f : (B.obj (op J)).obj k ⟶ Δ[0]) :
    IsWeakEquivalence f := by
  have h := hB.2 J k
  have hE : IsEmpty (∀ i, Fin (J i).len) := ⟨fun c => (hi ▸ c i).elim0⟩
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from
      (∏ᶜ fun _ : (∀ i, Fin (J i).len) => (B.obj (op fun _ => ⦋1⦌)).obj k)) :=
    ⟨Pi.lift fun c => hE.elim c, Pi.hom_ext _ _ fun c => hE.elim c,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext f (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _)]
  exact h.comp (isWeakEquivalence_of_isIso _)

/-- A `Δ⁰`-monoid is a single n-fold Segal space: the product of no copy of the simplex
category has one object, the corolla, which has one cell. -/
theorem isDeltaMonoid_zero_iff
    (B : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} n) :
    IsDeltaMonoid B ↔ IsNFoldSegal (B.obj (op fun _ => ⦋1⦌)) := by
  have hJ : ∀ J : Fin 0 → SimplexCategory, J = fun _ => ⦋1⦌ := fun J =>
    funext fun i => i.elim0
  refine ⟨fun h => h.1 _, fun h => ⟨fun J => ?_, fun J k => ?_⟩⟩
  · rw [← op_unop J, hJ J.unop]
    exact h
  · obtain rfl := hJ J
    have e : ∀ c, (B.map (cellMorphism (fun _ : Fin 0 => ⦋1⦌) c).op).app k = 𝟙 _ := fun c => by
      rw [cellMorphism_corolla, op_id, B.map_id]
      rfl
    have : IsIso (Pi.lift fun c => (B.map (cellMorphism (fun _ : Fin 0 => ⦋1⦌) c).op).app k) :=
      ⟨Pi.π _ (fun i => i.elim0), by rw [Pi.lift_π, e], Pi.hom_ext _ _ fun c => by
        rw [Category.assoc, Pi.lift_π, e, Category.comp_id, Category.id_comp]
        exact congrArg (Pi.π _) (funext fun i => i.elim0)⟩
    exact isWeakEquivalence_of_isIso _

/-- A functor `F` from the opposite of `Δᵐ` to sets, taken as discrete spaces constant in all
`n` directions, is a `Δᵐ`-monoid exactly when for every `J` the map from `F J` to the families
of elements of the value at the corolla indexed by the cells of `J` is bijective. -/
theorem isDeltaMonoid_comp_const_iff (n : ℕ) (F : (Fin m → SimplexCategory)ᵒᵖ ⥤ Type u) :
    IsDeltaMonoid (F ⋙ SimplicialObject.const (Type u) ⋙
      Functor.const (Fin n → SimplexCategory)ᵒᵖ) ↔
      ∀ J : Fin m → SimplexCategory,
        Function.Bijective fun (x : F.obj (op J)) (c : ∀ i, Fin (J i).len) =>
          F.map (cellMorphism J c).op x := by
  have key : ∀ (J : Fin m → SimplexCategory) (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence (Pi.lift fun c : (∀ i, Fin (J i).len) =>
        ((F ⋙ SimplicialObject.const (Type u) ⋙
          Functor.const (Fin n → SimplexCategory)ᵒᵖ).map (cellMorphism J c).op).app k) ↔
      Function.Bijective fun (x : F.obj (op J)) (c : ∀ i, Fin (J i).len) =>
        F.map (cellMorphism J c).op x := fun J k =>
    isWeakEquivalence_pi_lift_discrete_map_iff
      (fun (c : ∀ i, Fin (J i).len) (x : F.obj (op J)) => F.map (cellMorphism J c).op x)
  exact ⟨fun h J => (key J (op (zeroIndex n))).1 (h.2 J _),
    fun h => ⟨fun J => isNFoldSegal_const n _, fun J k => (key J k).2 (h J)⟩⟩

/-- The constant functor on a set `S`, as a discrete space constant in all directions, is a
`Δᵐ`-monoid with `m > 0` only when `S` has exactly one element: its Segal maps are the diagonal
maps from `S` to its powers, and a `J` with an entry `[0]` has no cell. -/
theorem isDeltaMonoid_const_discrete_iff (hm : 0 < m) (n : ℕ) (S : Type u) :
    IsDeltaMonoid ((Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const (Type u)).obj S))) ↔ Nonempty (Unique S) := by
  have key : ∀ (J : Fin m → SimplexCategory) (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsWeakEquivalence (Pi.lift fun c : (∀ i, Fin (J i).len) =>
        (((Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj
          ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
            ((SimplicialObject.const (Type u)).obj S))).map (cellMorphism J c).op).app k) ↔
        Function.Bijective fun (s : S) (_ : ∀ i, Fin (J i).len) => s := fun J k =>
    isWeakEquivalence_pi_lift_discrete_map_iff (fun (_ : ∀ i, Fin (J i).len) (s : S) => s)
  constructor
  · intro h
    obtain ⟨hi, hs⟩ := (key (zeroIndex m) (op (zeroIndex n))).1 (h.2 _ _)
    have hE : IsEmpty (∀ i, Fin (zeroIndex m i).len) := ⟨fun c => (c ⟨0, hm⟩).elim0⟩
    obtain ⟨s, -⟩ := hs fun c => hE.elim c
    exact ⟨⟨⟨s⟩, fun t => hi (funext fun c => hE.elim c)⟩⟩
  · rintro ⟨hS⟩
    refine ⟨fun J => isNFoldSegal_const n _, fun J k => (key J k).2 ⟨fun s t _ => ?_, fun g => ?_⟩⟩
    · exact (hS.uniq s).trans (hS.uniq t).symm
    · exact ⟨default, funext fun c => (hS.uniq (g c)).symm⟩

/-- The constant functor on the discrete space with two points is not a `Δᵐ`-monoid when
`m > 0`. -/
theorem not_isDeltaMonoid_const_discrete_bool (hm : 0 < m) (n : ℕ) :
    ¬ IsDeltaMonoid ((Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj
      ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const Type).obj Bool))) := fun h => by
  obtain ⟨hU⟩ := (isDeltaMonoid_const_discrete_iff hm n Bool).1 h
  exact absurd ((hU.uniq true).trans (hU.uniq false).symm) (by decide)

/-- The functor represented by the corolla, whose value at `J` is the set of morphisms from `J`
to the corolla, is not a `Δᵐ`-monoid when `m > 0`: its value at `([0], …, [0])` has more than
one element. -/
theorem not_isDeltaMonoid_yoneda_comp_const (hm : 0 < m) (n : ℕ) :
    ¬ IsDeltaMonoid (yoneda.obj (fun _ : Fin m => ⦋1⦌) ⋙ SimplicialObject.const Type ⋙
      Functor.const (Fin n → SimplexCategory)ᵒᵖ) := fun h => by
  have hb := (isDeltaMonoid_comp_const_iff n _).1 h (zeroIndex m)
  have hE : IsEmpty (∀ i, Fin (zeroIndex m i).len) := ⟨fun c => (c ⟨0, hm⟩).elim0⟩
  have h01 : (fun _ : Fin m => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
      fun _ : Fin m => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
    hb.1 (a₁ := fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (a₂ := fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (funext fun c => hE.elim c)
  have h' := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => f.toOrderHom 0) (congrFun h01 ⟨0, hm⟩)
  exact absurd (show (0 : Fin 2) = 1 from h') (by decide)

/-! ### The bar construction of a commutative monoid -/

/-- The `m`-fold bar construction of a commutative monoid `A` as a functor to n-uple simplicial
spaces: its value at `J` is the constant diagram on the discrete space of the labellings of
the cells of `J` by elements of `A`. -/
def barMonoid (m n : ℕ) (A : Type u) [AddCommMonoid A] :
    (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} n :=
  barSet m A ⋙ SimplicialObject.const (Type u) ⋙ Functor.const _

/-- The morphism of a cell `c` of `J` sends a labelling of the cells of `J` to the label of
`c`. -/
theorem barSet_map_cellMorphism (A : Type u) [AddCommMonoid A] (J : Fin m → SimplexCategory)
    (c : ∀ k, Fin (J k).len) (x : (barSet m A).obj (op J)) :
    barSet.cubeEquiv A ((barSet m A).map (cellMorphism J c).op x) = barSet.cellsEquiv A J x c :=
  rfl

/-- A commutative monoid is a `Δᵐ`-monoid for every `m`: its `m`-fold bar construction, as
discrete spaces constant in all directions. The Segal maps are the bijections that send a
labelling of the cells of `J` to the family of its labels. -/
theorem isDeltaMonoid_barMonoid (m n : ℕ) (A : Type u) [AddCommMonoid A] :
    IsDeltaMonoid (barMonoid m n A) := by
  refine (isDeltaMonoid_comp_const_iff n (barSet m A)).2 fun J => ?_
  refine ((Equiv.piCongrRight fun _ => barSet.cubeEquiv A).bijective.of_comp_iff' _).1 ?_
  exact (barSet.cellsEquiv A J).bijective

/-- The n-fold Segal space underlying the bar construction of `A`, its value at the corolla,
is the discrete space `A`, constant in all directions. -/
theorem nonempty_barMonoid_obj_corolla_iso (m n : ℕ) (A : Type u) [AddCommMonoid A] :
    Nonempty ((barMonoid m n A).obj (op fun _ => ⦋1⦌) ≅
      (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        ((SimplicialObject.const (Type u)).obj A)) :=
  ⟨(SimplicialObject.const (Type u) ⋙ Functor.const _).mapIso
    (Equiv.toIso (barSet.cubeEquiv A))⟩

/-- In the bar construction of `A`, a morphism `f` from the corolla to `J` sends a labelling
of the cells of `J` to the sum of the labels of the cells in the box of `f`, those between the
images of `0` and of `1` in every coordinate. -/
theorem barSet_map_corolla (A : Type u) [AddCommMonoid A] (J : Fin m → SimplexCategory)
    (f : (fun _ : Fin m => ⦋1⦌) ⟶ J) (x : (barSet m A).obj (op J)) :
    barSet.cubeEquiv A ((barSet m A).map f.op x) =
      ∑ c with ∀ i, (f i).toOrderHom 0 ≤ (c i).castSucc ∧ (c i).succ ≤ (f i).toOrderHom 1,
        barSet.cubeEquiv A ((barSet m A).map (cellMorphism J c).op x) :=
  barSet.apply_eq_sum x _ _

/-- The multiplications of the bar construction of `A` are the addition of `A`: a morphism
from the corolla to `J` that preserves the end points in every coordinate sends a labelling of
the cells of `J` to the sum of all its labels. -/
theorem barSet_map_active (A : Type u) [AddCommMonoid A] (J : Fin m → SimplexCategory)
    (f : (fun _ : Fin m => ⦋1⦌) ⟶ J) (h0 : ∀ i, (f i).toOrderHom 0 = 0)
    (h1 : ∀ i, (f i).toOrderHom 1 = Fin.last _) (x : (barSet m A).obj (op J)) :
    barSet.cubeEquiv A ((barSet m A).map f.op x) =
      ∑ c : (∀ k, Fin (J k).len),
        barSet.cubeEquiv A ((barSet m A).map (cellMorphism J c).op x) := by
  rw [barSet_map_corolla]
  refine Finset.sum_congr (Finset.filter_true_of_mem fun c _ i => ?_) fun _ _ => rfl
  rw [h0, h1]
  exact ⟨Fin.zero_le _, Fin.le_last _⟩

/-- The bar construction of a commutative monoid `A` is a `Δᵐ`-monoid whose underlying set, the
value at the corolla, is `A` and whose multiplications are the addition of `A`: there is a
bijection from the value at the corolla to `A` under which every morphism from the corolla to
`J` that preserves the end points in every coordinate sends an element of the value at `J` to
the sum of its labels, the images of its restrictions to the cells of `J`. -/
theorem isDeltaMonoid_barMonoid_and_map_active (m n : ℕ) (A : Type u) [AddCommMonoid A] :
    IsDeltaMonoid (barMonoid m n A) ∧
      ∃ e : (barSet m A).obj (op fun _ => ⦋1⦌) ≃ A,
        ∀ (J : Fin m → SimplexCategory) (f : (fun _ : Fin m => ⦋1⦌) ⟶ J),
          (∀ i, (f i).toOrderHom 0 = 0) → (∀ i, (f i).toOrderHom 1 = Fin.last _) →
            ∀ x : (barSet m A).obj (op J),
              e ((barSet m A).map f.op x) =
                ∑ c : (∀ k, Fin (J k).len), e ((barSet m A).map (cellMorphism J c).op x) :=
  ⟨isDeltaMonoid_barMonoid m n A, barSet.cubeEquiv A,
    fun J f h0 h1 x => barSet_map_active A J f h0 h1 x⟩

/-! ### A monoid whose Segal maps are not isomorphisms -/

/-- The functor constant at a Kan complex `K` that contracts onto a vertex, constant in all
directions, is a `Δᵐ`-monoid: its Segal maps are the diagonal maps from `K` to its powers,
which are weak homotopy equivalences. -/
theorem isDeltaMonoid_const_of_homotopy (m n : ℕ) (K : SSet.{u}) [SSet.KanComplex K]
    (x₀ : Δ[0] ⟶ K) (f : K ⟶ Δ[0]) (H : SSet.Homotopy (𝟙 K) (f ≫ x₀)) :
    IsDeltaMonoid ((Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj
      (NUpleSimplicialSpace.const n K)) :=
  ⟨fun _ => isNFoldSegal_const n K,
    fun _ _ => isWeakEquivalence_pi_lift_id_of_homotopy x₀ f H⟩

/-- A `Δᵐ`-monoid whose Segal maps are weak homotopy equivalences and not isomorphisms: the
functor constant at the nerve of the codiscrete category on a type `T` with two distinct
elements, a contractible Kan complex whose vertices are the elements of `T`.  Its Segal map
at `([2], …, [2])` is the diagonal map from the nerve to a power with at least two
coordinates, which misses the families of distinct vertices.  So the weak homotopy
equivalences of the definition cannot be replaced by isomorphisms. -/
theorem isDeltaMonoid_const_nerve_codiscrete_and_not_isIso (hm : 0 < m) (n : ℕ) (T : Type u)
    [Nontrivial T] (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsDeltaMonoid ((Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj
        (NUpleSimplicialSpace.const n (nerve (Codiscrete T)))) ∧
      ¬ IsIso (Pi.lift fun c : (∀ i, Fin ((fun _ : Fin m => (⦋2⦌ : SimplexCategory)) i).len) =>
        (((Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj
          (NUpleSimplicialSpace.const n (nerve (Codiscrete T)))).map
            (cellMorphism (fun _ : Fin m => (⦋2⦌ : SimplexCategory)) c).op).app k) := by
  have := kanComplex_nerve_codiscrete T
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  refine ⟨isDeltaMonoid_const_of_homotopy m n _ _ (SSet.stdSimplex.isTerminalObj₀.from _)
    (nerveCodiscreteContraction T a _), ?_⟩
  refine not_isIso_pi_lift_id (a := nerveEquiv.symm (Codiscrete.mk a))
    (b := nerveEquiv.symm (Codiscrete.mk b)) (fun h => hab ?_)
    (c₁ := fun _ => (0 : Fin 2)) (c₂ := fun _ => (1 : Fin 2)) (fun h => ?_)
  · exact congrArg Codiscrete.as (nerveEquiv.symm.injective h)
  · exact absurd (congrFun h ⟨0, hm⟩) (by decide)

end DeltaMonoidSanity

end HigherCat
