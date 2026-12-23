import Canon.CobordismGeneral.DualPart.Proofs.Completion
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.HigherCat.Duals.Witnesses.PicardExtension
import Canon.HigherCat.EnMonoidal.Sanity
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.FullyDualizableCategory
import Canon.HigherCat.KDualizable
import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherCat.KTuplyMonoidal.Sanity
import Canon.Lemmas.HigherCat.Proofs.RecursiveAdjoints

/-!
# Adjoints with fixed ends, wherever adjoints are asked for

`HigherCat.AdmitsAdjoints` asks for adjoints through relations that let the ends of a 1-morphism
move along paths of objects. In a bicategory the ends of units and counits are fixed and 2-morphisms
have one horizontal composite. Here the two are compared in each of the situations in
which the statements of the library ask for adjoints or duals: complete n-fold Segal spaces,
k-monoidal ones and monoids in them, which are complete only from the place `k` on, and bar
constructions, up to and including the morphisms of the highest dimension, whose 2-morphisms are
paths. The same morphisms have adjoints each time.

## Main definitions and results

* `HigherCat.HasFixedEndAdjoints Y`: every 1-morphism of the bicategory of a bisimplicial space `Y`
  has a left and a right adjoint there, in the sense of Mathlib.
* `HigherCat.hasFixedEndAdjoints_cells_one_iff`: these are the adjoints in the homotopy 2-category of
  an n-fold Segal space.
* `HigherCat.admitsAdjoints_iff_hasFixedEndAdjoints`: the comparison.
* `HigherCat.hasDuals_iff_hasFixedEndAdjoints`, `isKDualizable_iff_hasFixedEndAdjoints`,
  `IsKMonoidal.hasAdjoints_iff_hasFixedEndAdjoints`,
  `EnMonoidalCategory.admitsAdjoints_iff_hasFixedEndAdjoints`,
  `isFullyDualizable_iff_hasFixedEndAdjoints`: its cases.
* `HigherCat.IsKMonoidal.admitsAdjoints_add_iff_rec`: for k-monoidal spaces, the definition of Lurie.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace HigherCat

/-- Adjoints with fixed ends. The rows and columns of the bisimplicial space `Y` are Segal spaces,
and in its bicategory every 1-morphism has a left and a right adjoint. The objects of this bicategory
are the points of `Y_{0,0}`, a 1-morphism from `a` to `b` is a point of `Y_{1,0}` with paths from its
ends to `a` and `b`, and the 2-morphisms keep `a` and `b` fixed.

For the 1-morphisms of an n-fold Segal space this bicategory is the homotopy 2-category
(`HigherCat.hasFixedEndAdjoints_cells_one_iff`). For its `j`-morphisms with `j ≥ 2` the paths are those
of `(j - 1)`-morphisms and may move the objects below them, so it has more 1-morphisms than the
homotopy 2-category of a space of morphisms. In a complete space the adjoints exist in both or in
neither (`HigherCat.admitsAdjoints_iff_rec`). -/
def HasFixedEndAdjoints (Y : SimplicialObject (SimplicialObject SSet.{u})) : Prop :=
  ∃ (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)),
    ∀ (a b : MarkedBicat (isMarked_pinned hr hc)) (f : a ⟶ b),
      (∃ l : b ⟶ a, Nonempty (l ⊣ f)) ∧ ∃ r : b ⟶ a, Nonempty (f ⊣ r)

open AdmitsAdjoints in
/-- In a bisimplicial space with complete rows every 1-morphism has adjoints up to moving its ends
exactly when every 1-morphism of the bicategory has adjoints. -/
theorem forall_exists_isAdjointPair_iff {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hr : ∀ a, IsCompleteSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) :
    (∀ f : levelPoint Y 1, (∃ l, IsAdjointPair Y l f) ∧ ∃ r, IsAdjointPair Y f r) ↔
      HasFixedEndAdjoints Y := by
  refine ⟨fun h => ⟨fun a => (hr a).1, hc, fun a b f => ?_⟩, fun ⟨hr', hc', h⟩ e => ?_⟩
  · exact ⟨(CobordismLurie.HomotopyBicategory.exists_isAdjointPair_left_iff
        (hrows := fun a => (hr a).1) (hcols := hc) (hr _) (hr _) f).1 (h _).1,
      (CobordismLurie.HomotopyBicategory.exists_isAdjointPair_right_iff
        (hrows := fun a => (hr a).1) (hcols := hc) (hr _) (hr _) f).1 (h _).2⟩
  · have H := h _ _ (valueArr hr' hc' e rfl rfl)
    have he : mapPoint (pinnedι Y) (valueArr hr' hc' e rfl rfl).edge = e :=
      mapPoint_pinnedι_pinAt e
    have L := (CobordismLurie.HomotopyBicategory.exists_isAdjointPair_left_iff
      (hrows := hr') (hcols := hc') (hr _) (hr _) (valueArr hr' hc' e rfl rfl)).2 H.1
    have R := (CobordismLurie.HomotopyBicategory.exists_isAdjointPair_right_iff
      (hrows := hr') (hcols := hc') (hr _) (hr _) (valueArr hr' hc' e rfl rfl)).2 H.2
    rw [he] at L R
    exact ⟨L, R⟩

open CobordismLurie HomotopyBicategory in
/-- **Adjoints in the homotopy 2-category.** For an n-fold Segal space `X`, complete or not, adjoints with
fixed ends for 1-morphisms are adjoints in the homotopy 2-category of `X`, which is biequivalent to the
one used in `HasFixedEndAdjoints` (`CobordismLurie.HomotopyBicategory.cellsComparison`). -/
theorem hasFixedEndAdjoints_cells_one_iff {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) :
    HasFixedEndAdjoints (X.cells 1) ↔ ∀ (a b : HomotopyBicategory X hX) (f : a ⟶ b),
      (∃ l : b ⟶ a, Nonempty (l ⊣ f)) ∧ ∃ r : b ⟶ a, Nonempty (f ⊣ r) := by
  let M := cellsComparison hX
  have := isEquivalence_hom_cellsComparison hX
  refine ⟨fun ⟨hr, hc, h⟩ a b f => ⟨(M.exists_leftAdjoint_iff f).1 (h _ _ _).1,
    (M.exists_rightAdjoint_iff f).1 (h _ _ _).2⟩, fun h =>
      ⟨isSegalSpace_cellsOne_row hX, isSegalSpace_cellsOne_column hX, fun a b g => ?_⟩⟩
  obtain ⟨a, rfl⟩ := surjective_obj_cellsComparison hX a
  obtain ⟨b, rfl⟩ := surjective_obj_cellsComparison hX b
  let i := (M.hom a b).objObjPreimageIso g
  obtain ⟨l, ⟨adj⟩⟩ := (M.exists_leftAdjoint_iff ((M.hom a b).objPreimage g)).2 (h _ _ _).1
  obtain ⟨r, ⟨adj'⟩⟩ := (M.exists_rightAdjoint_iff ((M.hom a b).objPreimage g)).2 (h _ _ _).2
  exact ⟨⟨l, ⟨adj.ofIsoRight i⟩⟩, r, ⟨adj'.ofIsoLeft i⟩⟩

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N}

open NUpleSimplicialSpace in
/-- The extension by a constant direction is complete in that direction. -/
theorem satisfiesCSS_extension_last
    (hK : ∀ K : Fin N → SimplexCategory, SSet.KanComplex (X.obj (op K))) :
    SatisfiesCSS X.extension (Fin.last N) := fun k => by
  change IsCompleteSegalSpace (((extensionFunctor N).obj X).slice (Fin.last N) _)
  rw [extensionFunctor_obj_slice_last]
  exact (isCompleteSegalSpace_const_iff _).2 (hK _)

/-- **Fixed ends change nothing.** Let `X` be an n-fold Segal space with `N` directions and let
`0 < j ≤ N`. If `X` is complete in the direction of the `(j + 1)`-morphisms, which asks nothing for
`j = N`, then its `j`-morphisms have adjoints in the sense of `AdmitsAdjoints` exactly when they have
them in the bicategory of `j`- and `(j + 1)`-morphisms, where ends are fixed and horizontal composition
is an operation. -/
theorem admitsAdjoints_iff_hasFixedEndAdjoints {j : ℕ} (hX : IsNFoldSegal X)
    (hK : ∀ K : Fin N → SimplexCategory, SSet.KanComplex (X.obj (op K))) (h₀ : 0 < j) (hj : j ≤ N)
    (hc : ∀ h : j < N, SatisfiesCSS X ⟨j, h⟩) :
    AdmitsAdjoints j X ↔ HasFixedEndAdjoints (X.cells j) := by
  rcases hj.lt_or_eq with h | rfl
  · exact forall_exists_isAdjointPair_iff
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row h (hc h))
      (hX.1.isSegalSpace_cells_column h₀ h)
  · exact forall_exists_isAdjointPair_iff (Y := X.extension.cells j)
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row j.lt_succ_self
        (satisfiesCSS_extension_last hK))
      ((isNFoldSegal_extensionFunctor_obj hK hX).1.isSegalSpace_cells_column h₀ j.lt_succ_self)

/-- Adjoints in a complete n-fold Segal space are adjoints with fixed ends. -/
theorem hasAdjoints_iff_hasFixedEndAdjoints (hX : IsCompleteNFoldSegal X) :
    HasAdjoints X ↔ ∀ j, 0 < j → j < N → HasFixedEndAdjoints (X.cells j) :=
  forall₃_congr fun _ h₀ hj =>
    admitsAdjoints_iff_hasFixedEndAdjoints hX.1 hX.2.1 h₀ hj.le fun _ => hX.2.2 _

/-- In a k-monoidal complete Segal space, given by its delooping, the morphisms from the objects of
the monoidal category on have adjoints exactly when they have adjoints with fixed ends. -/
theorem IsKMonoidal.admitsAdjoints_iff_hasFixedEndAdjoints {k j : ℕ} (h : IsKMonoidal k 0 X)
    (h₀ : 0 < j) (hk : k ≤ j) (hj : j ≤ N) :
    AdmitsAdjoints j X ↔ HasFixedEndAdjoints (X.cells j) :=
  HigherCat.admitsAdjoints_iff_hasFixedEndAdjoints h.1.1 h.1.2.1 h₀ hj
    fun _ => h.1.2.2.1 _ (by simpa using hk)

/-- A k-monoidal complete Segal space has adjoints exactly when the objects and the morphisms of the
monoidal category have adjoints with fixed ends. -/
theorem IsKMonoidal.hasAdjoints_iff_hasFixedEndAdjoints {k : ℕ} (h : IsKMonoidal k 0 X)
    (hk : k ≤ N) :
    HasAdjoints X ↔ ∀ j, 0 < j → k ≤ j → j < N → HasFixedEndAdjoints (X.cells j) :=
  (h.hasAdjoints_iff hk).trans (forall₄_congr fun _ h₀ hkj hj =>
    h.admitsAdjoints_iff_hasFixedEndAdjoints h₀ hkj hj.le)

/-- In an `E_k`-monoidal `(∞, n)`-category the objects have duals, and the morphisms adjoints, exactly
when they have them with fixed ends. -/
theorem EnMonoidalCategory.admitsAdjoints_iff_hasFixedEndAdjoints {k n j : ℕ}
    (X : EnMonoidalCategory.{u} k n) (h₀ : 0 < j) (hk : k ≤ j) (hj : j ≤ k + n) :
    AdmitsAdjoints j X.carrier ↔ HasFixedEndAdjoints (X.carrier.cells j) :=
  have h := X.isIteratedMonoid.isHybrid
  HigherCat.admitsAdjoints_iff_hasFixedEndAdjoints h.1 h.2.1 h₀ hj
    fun _ => h.2.2.1 _ (by simpa using hk)

section Shift

variable {k n j : ℕ}

/-- The cells of `j`-morphisms after `k` directions at `1` are those of `(k + j)`-morphisms. -/
theorem cellIndexFunctor_comp_shiftIndexFunctor (hj : 0 < j) :
    cellIndexFunctor j n ⋙ shiftIndexFunctor k n = cellIndexFunctor (k + j) (k + n) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Functor.assoc, shiftIndexFunctor_comp_eval_castAdd]
    change _ = if ((Fin.castAdd n i : Fin (k + n)) : ℕ) + 1 < k + j then _ else _
    rw [if_pos (by rw [Fin.val_castAdd]; omega)]
    rfl
  | right i =>
    rw [Functor.assoc, shiftIndexFunctor_comp_eval_natAdd]
    change (if (i : ℕ) + 1 < j then _ else if (i : ℕ) + 1 = j then _ else if (i : ℕ) = j then _
      else _) = if ((Fin.natAdd k i : Fin (k + n)) : ℕ) + 1 < k + j then _ else
        if ((Fin.natAdd k i : Fin (k + n)) : ℕ) + 1 = k + j then _ else
          if ((Fin.natAdd k i : Fin (k + n)) : ℕ) = k + j then _ else _
    simp only [Fin.val_natAdd]
    split_ifs <;> first | rfl | omega

/-- Adjoints for `(k + j)`-morphisms are adjoints for the `j`-morphisms of the levels
`(1, …, 1, •)` with `k` entries `1`. -/
theorem admitsAdjoints_add_iff (hj : 0 < j) (X : NUpleSimplicialSpace.{u} (k + n)) :
    AdmitsAdjoints (k + j) X ↔ AdmitsAdjoints j ((shiftIndexFunctor k n).op ⋙ X) := by
  have e : NUpleSimplicialSpace.cells j ((shiftIndexFunctor k n).op ⋙ X) = X.cells (k + j) := by
    change Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      (cellIndexFunctor j n ⋙ shiftIndexFunctor k n).op ⋙ X) = _
    rw [cellIndexFunctor_comp_shiftIndexFunctor hj]
    rfl
  unfold AdmitsAdjoints
  rw [e]

/-- **Adjoints in a k-monoidal category.** The levels `(1, …, 1, •)` of a k-monoidal complete Segal space,
given by its delooping, form a complete n-fold Segal space, and for `0 < j < n` the
`(k + j)`-morphisms of the delooping have adjoints exactly when the `j`-morphisms of that space have
them in the sense of Lurie, in homotopy 2-categories. -/
theorem IsKMonoidal.admitsAdjoints_add_iff_rec {X : NUpleSimplicialSpace.{u} (k + n)}
    (h : IsKMonoidal k 0 X) (hj : 0 < j) (hjn : j < n) :
    ∃ hX : IsCompleteNFoldSegal ((shiftIndexFunctor k n).op ⋙ X),
      AdmitsAdjoints (k + j) X ↔ CobordismLurie.AdmitsAdjointsRec j _ hX.1 :=
  have hX := KTuplyMonoidalStructure.isCompleteNFoldSegal
    (D := (shiftIndexFunctor k n).op ⋙ X) ⟨X, h, Iso.refl _⟩
  ⟨hX, (admitsAdjoints_add_iff hj X).trans (admitsAdjoints_iff_rec hX hj hjn)⟩

end Shift

section SymmetricMonoidal

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hA : IsSymmetricMonoidalComplete A)
include hA

/-- The objects of a symmetric monoidal `(∞, n)`-category have duals exactly when they have
adjoints with fixed ends in the bar construction. -/
theorem admitsAdjoints_one_deloopingSpace_iff_hasFixedEndAdjoints :
    AdmitsAdjoints 1 (deloopingSpace A) ↔ HasFixedEndAdjoints ((deloopingSpace A).cells 1) :=
  admitsAdjoints_iff_hasFixedEndAdjoints
    (hA.1.isNFoldSegal_deloopingSpace fun m K => (hA.2 m).2.1 K.unop)
    (fun _ => (hA.2 _).2.1 _) one_pos (by omega) fun h =>
      CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := ⟨0, by omega⟩)
        fun m => (hA.2 m).2.2 _

/-- A symmetric monoidal `(∞, n)`-category has duals exactly when it has them with fixed ends. -/
theorem hasDuals_iff_hasFixedEndAdjoints :
    HasDuals A ↔ HasFixedEndAdjoints ((deloopingSpace A).cells 1) ∧
      ∀ j, 0 < j → j < n → HasFixedEndAdjoints ((A.obj (1 : ℕ)).cells j) :=
  and_congr (admitsAdjoints_one_deloopingSpace_iff_hasFixedEndAdjoints hA)
    (hasAdjoints_iff_hasFixedEndAdjoints (hA.2 _))

/-- A symmetric monoidal `(∞, n)`-category is `k`-dualizable, for `k ≤ n`, exactly when it has the duals
and adjoints in question with fixed ends. -/
theorem isKDualizable_iff_hasFixedEndAdjoints {k : ℕ} (hk : k ≤ n) :
    IsKDualizable k A ↔ HasFixedEndAdjoints ((deloopingSpace A).cells 1) ∧
      ∀ j, 0 < j → j < k → HasFixedEndAdjoints ((A.obj (1 : ℕ)).cells j) :=
  and_congr (admitsAdjoints_one_deloopingSpace_iff_hasFixedEndAdjoints hA)
    (forall₃_congr fun _ h₀ hj => admitsAdjoints_iff_hasFixedEndAdjoints (hA.2 _).1 (hA.2 _).2.1 h₀
      (hj.le.trans hk) fun _ => (hA.2 _).2.2 _)

end SymmetricMonoidal

/-- An object of a symmetric monoidal `(∞, n)`-category with `n ≥ 1` is fully dualizable exactly when it
is equivalent to a value of a symmetric monoidal functor from a symmetric monoidal
`(∞, n)`-category that has duals and adjoints with fixed ends. -/
theorem isFullyDualizable_iff_hasFixedEndAdjoints {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidalComplete A)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsFullyDualizable A x ↔
      ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (F : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj),
        IsSymmetricMonoidalComplete D ∧
        (HasFixedEndAdjoints ((deloopingSpace D).cells 1) ∧
          ∀ j, 0 < j → j < n + 1 → HasFixedEndAdjoints ((D.obj (1 : ℕ)).cells j)) ∧
        IsEquivalentObj (A.obj (1 : ℕ))
          (((F.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) d) x := by
  refine ⟨fun ⟨D₀, F₀, d₀, hD₀, hd₀, e₀⟩ => ?_, fun ⟨D, F, d, hD, hd, e⟩ =>
    ⟨D, F, d, hD.1, (hasDuals_iff_hasFixedEndAdjoints hD).2 hd, e⟩⟩
  obtain ⟨D, F, hD, -, hd, h⟩ :=
    CobordismGeneral.DualPart.exists_complete_hasDualCells_over hA hD₀ hd₀ F₀
  obtain ⟨d, hd'⟩ := h (1 : ℕ) (op (zeroIndex (n + 1))) d₀
  exact ⟨D, F, d, hD, (hasDuals_iff_hasFixedEndAdjoints hD).1 hd,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2
      (hd'.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).1 e₀))⟩

end HigherCat
