import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.CategoryTheory.SymmetricWord

/-!
# Ordered tensor products over the fibres of a map of finite pointed sets

For a family `X` of objects of a monoidal category and a list `l` of indices, `listTensor X l` is
the tensor product of the `X i` for `i` in `l`, in the order of the list and bracketed to the
right, with a unit at the end. The fibres of a map `f` of finite pointed sets are lists in
increasing order, which gives the tensor products `fibreTensor f X j` of the `X i` with `f i = j`.

In a symmetric monoidal category the tensor product of the `X i` with `g (f i) = k` can be collected
over the fibres of `f` first (`regroup`): its factors are put into the order in which the fibres
of `f` follow one another, and are then bracketed fibre by fibre.

## Main definitions

* `CategoryTheory.FinPointed.fibreList f j`: the indices `i` with `f i = j`, in increasing order.
* `CategoryTheory.MonoidalCategory.listTensor X l`: the tensor product of the `X i`, `i ∈ l`.
* `CategoryTheory.MonoidalCategory.fibreTensor f X j`: the tensor product of the `X i`, `f i = j`.
* `ComplementaryLemmas.regroup f g X k`: the isomorphism
  `⨂_{g (f i) = k} X i ≅ ⨂_{g j = k} ⨂_{f i = j} X i`.
-/

universe v w

open CategoryTheory MonoidalCategory

noncomputable section

namespace CategoryTheory

/-- The fibre of `f : ⟨n⟩ ⟶ ⟨m⟩` over `j`, as a list in increasing order. -/
def FinPointed.fibreList {n m : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m) (j : Fin m) :
    List (Fin n) :=
  (List.finRange n).filter fun i => f.hom.toFun (some i) = some j

/-- The transposition of the two elements of `⟨2⟩` other than the base point. -/
def FinPointed.swap : FinPointed.of 2 ⟶ FinPointed.of 2 := FinPointed.ofPartial fun i => some i.rev

variable {C : Type w} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product `X i₁ ⊗ (X i₂ ⊗ ⋯ ⊗ (X iᵣ ⊗ 𝟙))` over a list `i₁, …, iᵣ`. -/
abbrev MonoidalCategory.listTensor {ι : Type*} (X : ι → C) (l : List ι) : C :=
  SymmetricWord.obj X l

/-- The tensor product over a list of a family of morphisms. -/
def MonoidalCategory.listTensorMap {ι : Type*} {X Y : ι → C} (φ : ∀ i, X i ⟶ Y i)
    (l : List ι) : listTensor X l ⟶ listTensor Y l :=
  match l with
  | [] => 𝟙 _
  | i :: l => φ i ⊗ₘ listTensorMap φ l

/-- The tensor product of the `X i` with `f i = j`, in increasing order of `i`. -/
abbrev MonoidalCategory.fibreTensor {n m : ℕ} (f : FinPointed.of n ⟶ FinPointed.of m)
    (X : Fin n → C) (j : Fin m) : C := listTensor X (FinPointed.fibreList f j)

/-- The tensor product over a list with the single entry `j` is `X j`, by the right unitor. -/
def MonoidalCategory.listTensorSingletonHom {ι : Type*} (X : ι → C) {l : List ι} {j : ι}
    (hl : l = [j]) : listTensor X l ⟶ X j :=
  eqToHom (congrArg (listTensor X) hl) ≫ (ρ_ (X j)).hom

/-- The tensor product over a fibre of the identity is `X j`, by the right unitor. -/
def MonoidalCategory.fibreTensorIdHom {n : ℕ} (X : Fin n → C) (j : Fin n) :
    fibreTensor (𝟙 (FinPointed.of n)) X j ⟶ X j :=
  listTensorSingletonHom X (l := FinPointed.fibreList (𝟙 _) j) (by
    show (List.finRange n).filter (fun i => decide (some i = some j)) = [j]
    simp only [Option.some.injEq]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j)]
    rfl)

end CategoryTheory

namespace ComplementaryLemmas

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] {n m l : ℕ}

/-- The list of a fibre has no repetitions. -/
theorem nodup_fibreList (f : FinPointed.of n ⟶ FinPointed.of m) (j : Fin m) :
    (FinPointed.fibreList f j).Nodup :=
  (List.nodup_finRange n).filter _

/-- An index lies in the list of a fibre if and only if it is mapped there. -/
theorem mem_fibreList {f : FinPointed.of n ⟶ FinPointed.of m} {j : Fin m} {i : Fin n} :
    i ∈ FinPointed.fibreList f j ↔ f.hom.toFun (some i) = some j := by
  simp [FinPointed.fibreList]

/-- The fibre of a composite consists of fibres of the first map, up to order. -/
theorem fibreList_comp_perm (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) (k : Fin l) :
    (FinPointed.fibreList (f ≫ g) k).Perm
      ((FinPointed.fibreList g k).flatMap (FinPointed.fibreList f)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_fibreList _ _) (List.nodup_flatMap.2
    ⟨fun j _ => nodup_fibreList f j, ?_⟩)).2 fun i => ?_
  · refine (nodup_fibreList g k).imp fun {j j'} hj i hi hi' => hj ?_
    exact Option.some_injective _ ((mem_fibreList.1 hi).symm.trans (mem_fibreList.1 hi'))
  · simp only [List.mem_flatMap, mem_fibreList]
    change g.hom.toFun (f.hom.toFun (some i)) = some k ↔ _
    constructor
    · intro h
      cases hf : f.hom.toFun (some i) with
      | none =>
        rw [hf] at h
        exact absurd (g.hom.map_point.symm.trans h) (by simp [FinPointed.of])
      | some j => exact ⟨j, by rwa [hf] at h, rfl⟩
    · rintro ⟨j, hg, hf⟩
      rw [hf, hg]

/-- A tensor product over lists that follow one another is bracketed list by list. -/
def collect {ι κ : Type*} (X : ι → C) (F : κ → List ι) :
    ∀ L : List κ, listTensor X (L.flatMap F) ≅ listTensor (fun j => listTensor X (F j)) L
  | [] => Iso.refl _
  | j :: L => SymmetricWord.append X (F j) (L.flatMap F) ≪≫ whiskerLeftIso _ (collect X F L)

/-- The canonical isomorphism `⨂_{g (f i) = k} X i ≅ ⨂_{g j = k} ⨂_{f i = j} X i` of a symmetric
monoidal category: the factors are rearranged so that the fibres of `f` follow one another, and
then bracketed fibre by fibre. -/
def regroup [SymmetricCategory C] (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) (X : Fin n → C) (k : Fin l) :
    fibreTensor (f ≫ g) X k ≅ fibreTensor g (fibreTensor f X) k :=
  SymmetricWord.perm X (fibreList_comp_perm f g k) ≪≫
    collect X (FinPointed.fibreList f) (FinPointed.fibreList g k)

end ComplementaryLemmas
