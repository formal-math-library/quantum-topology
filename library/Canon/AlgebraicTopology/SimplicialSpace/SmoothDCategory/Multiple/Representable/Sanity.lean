import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple.Representable

open CategoryTheory Opposite Simplicial CategoryTheory.FinPointed

noncomputable section

namespace CategoryTheory

namespace SmoothDCategoryMultipleRepresentableSanity

/-- A type that injects into `Fin 2` has no three pairwise distinct elements. -/
theorem not_three_of_injective_fin_two {T : Type} (g : T → Fin 2)
    (hg : ∀ x y, g x = g y → x = y) : ¬ ∃ x y z : T, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rintro ⟨x, y, z, hxy, hxz, hyz⟩
  have h2 : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
  rcases h2 (g x) (g y) (g z) with h | h | h
  exacts [hxy (hg _ _ h), hxz (hg _ _ h), hyz (hg _ _ h)]

/-- The one slot `0` of `S = {0} ⊆ Fin 2`. -/
abbrev slotZero : ↥({0} : Set (Fin 2)) := ⟨0, Set.mem_singleton _⟩

/-- The explicit object `(ℝ¹, ⟨1⟩, ([0], [2]))` of the index category in two
simplicial directions. -/
abbrev pointZeroTwo : (CartesianSpaceᵒᵖ × FinPointed) × (Fin 2 → SimplexCategory)ᵒᵖ :=
  ((op (ExtendedSimplex.cartesianSpace 1), of 1), op ![⦋0⦌, ⦋2⦌])

/-- The dictionary: `(discreteCorepr (op m)).obj (op n)` is the constant simplicial set on
`n ⟶ m`, through `(op m ⟶ op n) ≃ (n ⟶ m)` (`opEquiv`).
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
def discreteCorepr_op_obj_op_iso {C : Type} [SmallCategory C] (m n : C) :
    (discreteCorepr (op m)).obj (op n) ≅ (Functor.const SimplexCategoryᵒᵖ).obj (n ⟶ m) :=
  (Functor.const SimplexCategoryᵒᵖ).mapIso (opEquiv (op m) (op n)).toIso

/-- The dictionary holds: `(discreteCorepr (op m)).obj (op n)` is isomorphic to the constant
simplicial set on `n ⟶ m`.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem nonempty_discreteCorepr_op_obj_op_iso {C : Type} [SmallCategory C] (m n : C) :
    Nonempty ((discreteCorepr (op m)).obj (op n) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (n ⟶ m)) :=
  ⟨discreteCorepr_op_obj_op_iso m n⟩

/-- Levelwise, the simplices of `(discreteCorepr (op m)).obj (op n)` in every degree are the
maps `op m ⟶ op n`.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem discreteCorepr_op_obj_op_obj {C : Type} [SmallCategory C] (m n : C)
    (k : SimplexCategoryᵒᵖ) : ((discreteCorepr (op m)).obj (op n)).obj k = (op m ⟶ op n) :=
  rfl

/-- The functor `c ↦ Y_c` takes the value `discreteCorepr c` at `op c`.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem discreteCoreprFunctor_obj {K : Type} [SmallCategory K] (c : K) :
    (discreteCoreprFunctor K).obj (op c) = discreteCorepr c :=
  rfl

/-- `j_{Δ^S}(m)` is the ordered composite: the projection, restriction to `Δ^S`, and the
discrete representable of `op m`.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem discreteRepr_eq {ι : Type} (S : Set ι) {A : Type*} [Category A]
    (m : S → SimplexCategory) :
    Multisimplex.discreteRepr (A := A) S m =
      Prod.snd _ _ ⋙ (Multisimplex.restrict S).op ⋙ discreteCorepr (op m) :=
  rfl

/-- The functor of `m` takes the value `discreteRepr S m` at `m`.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem discreteReprFunctor_obj {ι : Type} (S : Set ι) {A : Type*} [Category A]
    (m : S → SimplexCategory) :
    (Multisimplex.discreteReprFunctor (A := A) S).obj m = Multisimplex.discreteRepr S m :=
  rfl

/-- The module's external tensoring is tensoring with `j_{Δ^S}(m)` after `c_S`.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem externalTensor_eq_discreteRepr {ι : Type} (S : Set ι) [DecidablePred (· ∈ S)]
    {A : Type*} [Category A] (m : S → SimplexCategory) :
    Multisimplex.externalTensor (A := A) S m =
      Multisimplex.constAlong S ⋙ MonoidalCategory.tensorLeft (Multisimplex.discreteRepr S m) :=
  rfl

/-- The functor `c ↦ Y_c` on `Δ`, on the vertex `1 : [0] ⟶ [1]`: the induced map
`Y_{[1]} ⟶ Y_{[0]}` sends the identity of `[1]` (in degree `[1]`, a simplex of every degree)
to the vertex `1 : [0] ⟶ [1]`. The identity map, or the vertex `0`, would give another value.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem discreteCoreprFunctor_map_vertex_one :
    ((((discreteCoreprFunctor SimplexCategory).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app ⦋1⦌).app (op ⦋0⦌) (𝟙 ⦋1⦌)).toOrderHom 0 =
      (1 : Fin 2) :=
  rfl

/-- `j_{Δ^S}([1])` for `S = {0} ⊆ Fin 2`, over `ℝ¹`, `⟨1⟩` and `n = ([0], [2])`: its vertices
are the maps `n_S = [0] ⟶ [1]`, two distinct ones and no three. Reading the slot `1` would give
the four maps `[2] ⟶ [1]`; the reversed maps `[1] ⟶ [0]` would give one.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem discreteRepr_first_slot_two_vertices :
    (∃ x y : (((Multisimplex.discreteRepr (A := CartesianSpaceᵒᵖ × FinPointed)
        ({0} : Set (Fin 2)) fun _ => ⦋1⦌).obj pointZeroTwo).obj (op ⦋0⦌)), x ≠ y) ∧
      ¬ ∃ x y z : (((Multisimplex.discreteRepr (A := CartesianSpaceᵒᵖ × FinPointed)
        ({0} : Set (Fin 2)) fun _ => ⦋1⦌).obj pointZeroTwo).obj (op ⦋0⦌)),
        x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  show (∃ x y : (op (fun _ => ⦋1⦌ : ↥({0} : Set (Fin 2)) → SimplexCategory) ⟶
      op ((Multisimplex.restrict ({0} : Set (Fin 2))).obj ![⦋0⦌, ⦋2⦌])), x ≠ y) ∧
    ¬ ∃ x y z : (op (fun _ => ⦋1⦌ : ↥({0} : Set (Fin 2)) → SimplexCategory) ⟶
      op ((Multisimplex.restrict ({0} : Set (Fin 2))).obj ![⦋0⦌, ⦋2⦌])),
      x ≠ y ∧ x ≠ z ∧ y ≠ z
  refine ⟨⟨Quiver.Hom.op fun _ => SimplexCategory.const _ ⦋1⦌ 0,
    Quiver.Hom.op fun _ => SimplexCategory.const _ ⦋1⦌ 1, fun h => ?_⟩,
    not_three_of_injective_fin_two (fun x => (x.unop slotZero).toOrderHom 0) fun x y h => ?_⟩
  · exact absurd (congrArg (fun x => (Quiver.Hom.unop x slotZero).toOrderHom 0) h) (by decide)
  · apply Quiver.Hom.unop_inj
    funext i
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := hi
    apply SimplexCategory.Hom.ext
    ext j
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := by
      change j < 1 at hj
      omega
    exact congrArg Fin.val h

/-- `j_{Δ^S}` on the map `f = 1 : [0] ⟶ [1]` in the slot of `S = {0} ⊆ Fin 2`, over `ℝ¹`, `⟨1⟩`
and `n = ([0], [2])`: the vertex `n_S ⟶ [0]` goes to the vertex `1 : n_S ⟶ [1]`. The identity
on vertices is not even typed; the map `0` would give the vertex `0`.
Catalogue: qt-def-external-tensoring-left-adjoint-to-partial-evaluation. -/
theorem discreteReprFunctor_map_vertex_one :
    (((((Multisimplex.discreteReprFunctor (A := CartesianSpaceᵒᵖ × FinPointed)
        ({0} : Set (Fin 2))).map
          (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :
            (fun _ => ⦋0⦌ : ↥({0} : Set (Fin 2)) → SimplexCategory) ⟶ fun _ => ⦋1⦌)).app
          pointZeroTwo).app (op ⦋0⦌)
        (Quiver.Hom.op fun _ => SimplexCategory.const _ ⦋0⦌ 0)).unop slotZero).toOrderHom 0 =
      (1 : Fin 2) :=
  rfl

end SmoothDCategoryMultipleRepresentableSanity

end CategoryTheory
