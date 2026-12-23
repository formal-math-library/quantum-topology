/-
Tests of the degree parts of Khovanov's field theory.
-/
import Canon.Khovanov.ColouredHomology.DegreePart
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.GradedRank
import Canon.Lemmas.BarNatan.DottedRepresentable

/-!
# Tests for the degree parts of the field theory

* The rank of the part of degree `j` at `O{m}` is the number of sets `T` of circles of `O` with
  `c - 2 |T| + m = j`, where `c` is the number of circles: `1` has degree `1` and `x` has degree
  `-1`.
* The values on the empty collection and on one circle, with and without shift.
* A cobordism acts by composing with it.
* Each part sits in Khovanov's field theory on dotted cobordisms, naturally and injectively.
* The parts together are the whole module of morphisms out of the empty collection: it is their
  internal direct sum.
* With `v₊` for a disk and `v₋` for a dotted one, a new circle, closing a circle, cutting a circle
  in two and joining two circles give the maps `ε`, `η`, `Δ` and `m` of Definition 7.1.
-/

namespace BarNatan

namespace DegreePartSanity

open CategoryTheory

variable (R : Type) [CommRing R]

/-- The rank of a part is the number of the states of that degree. -/
theorem finrank_tqftPart [Nontrivial R] (O : Smoothing 0) (m j : ℤ) :
    Module.finrank R ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
        (ShiftedDotted.of R O m)) =
      (Finset.univ.filter fun T : Finset O.Loop =>
        (Fintype.card O.Loop : ℤ) - 2 * T.card = j - m).card := by
  refine (Module.finrank_eq_card_basis
    (ShiftedDotted.closedHomBasis R j (ShiftedDotted.of R O m))).trans ?_
  rw [← Fintype.card_subtype]
  rfl

/-- The empty collection has the ground ring, in degree `0`. -/
theorem nonempty_linearEquiv_empty :
    Nonempty ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval 0).obj
        (ShiftedDotted.of R (Smoothing.circles 0) 0) ≃ₗ[R] R) ∧
      ∀ j ≠ 0, Subsingleton ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
        (ShiftedDotted.of R (Smoothing.circles 0) 0)) := by
  let b : ∀ j, Module.Basis ((Smoothing.circles 0).StatesOfDegree (j - 0)) R
      ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
        (ShiftedDotted.of R (Smoothing.circles 0) 0)) := fun j =>
    ShiftedDotted.closedHomBasis R j (ShiftedDotted.of R (Smoothing.circles 0) 0)
  have hs : ∀ T : Finset (Smoothing.circles 0).Loop, (Smoothing.circles 0).stateDegree T = 0 := by
    decide
  refine ⟨?_, fun j hj => ?_⟩
  · have : Subsingleton ((Smoothing.circles 0).StatesOfDegree (0 - 0)) :=
      ⟨fun T T' => Subtype.ext (Subsingleton.elim (α := Finset (Fin 0)) T.1 T'.1)⟩
    exact ⟨(b 0).repr.trans (Finsupp.uniqueLinearEquiv R R ⟨∅, hs ∅⟩)⟩
  · have : IsEmpty ((Smoothing.circles 0).StatesOfDegree (j - 0)) :=
      ⟨fun T => hj (by rw [← sub_zero j, ← T.2, hs])⟩
    exact (b j).repr.toEquiv.subsingleton

/-- A circle has the ranks `1, 1` in the degrees `1` and `-1` and `0` in degree `0`. -/
theorem finrank_tqftPart_circle [Nontrivial R] :
    Module.finrank R ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval 1).obj
        (ShiftedDotted.of R (Smoothing.circles 1) 0)) = 1 ∧
      Module.finrank R ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval (-1)).obj
        (ShiftedDotted.of R (Smoothing.circles 1) 0)) = 1 ∧
      Module.finrank R ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval 0).obj
        (ShiftedDotted.of R (Smoothing.circles 1) 0)) = 0 := by
  simp only [finrank_tqftPart]
  decide

/-- A shift moves the degrees up. -/
theorem finrank_tqftPart_shifted [Nontrivial R] :
    Module.finrank R ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval 6).obj
        (ShiftedDotted.of R (Smoothing.circles 1) 5)) = 1 ∧
      Module.finrank R ((ShiftedDotted.tqftPart R ⋙ GradedObject.eval (-6)).obj
        (ShiftedDotted.of R (Smoothing.circles 1) 5)) = 0 := by
  simp only [finrank_tqftPart]
  decide

/-- Each part is, naturally, a submodule of Khovanov's field theory on dotted cobordisms. -/
theorem exists_injective_natural (j : ℤ) :
    ∃ η : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j) ⟶ ShiftedDotted.forget R 0 ⋙
        dottedFunctor R,
      ∀ X, Function.Injective (η.app X).hom := by
  refine ⟨{ app := fun X =>
              ModuleCat.ofHom ((ShiftedDotted.forget R 0).mapLinearMap R
                (X := ShiftedDotted.of R (Smoothing.circles 0) j) (Y := X)) ≫
                (dottedRepresentableIso R (Smoothing.circles 0)).hom.app X.obj.obj
            naturality := fun X Y φ => ?_ }, fun X f g h => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    exact congrArg (fun t => t.hom f.hom)
      ((dottedRepresentableIso R (Smoothing.circles 0)).hom.naturality φ.hom)
  · refine WideSubcategory.hom_ext _ ?_
    exact (ModuleCat.mono_iff_injective
      ((dottedRepresentableIso R (Smoothing.circles 0)).hom.app X.obj.obj)).1 inferInstance h

/-- An element of a part as a morphism of dotted cobordisms, its degree forgotten. -/
noncomputable def forgetDegree (j : ℤ) (X : ShiftedDotted R 0) :
    (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj X →ₗ[R]
      (Cob3Dotl.of R (Smoothing.circles 0) ⟶ X.obj.obj) :=
  (ShiftedDotted.forget R 0).mapLinearMap R

/-- The whole module of morphisms out of the empty collection, the value of the tautological
functor of the empty smoothing, is the internal direct sum of the parts. -/
theorem isInternal_tqftPart (O : Smoothing 0) (m : ℤ) :
    DirectSum.IsInternal fun j : ℤ =>
      LinearMap.range (forgetDegree R j (ShiftedDotted.of R O m)) := by
  have h : ∀ j : ℤ, LinearMap.range (forgetDegree R j (ShiftedDotted.of R O m)) =
      Cob3Dotl.homDeg R (Smoothing.circles 0) O (j - m) := by
    intro j
    ext f
    refine ⟨?_, fun hf => ⟨ShiftedDotted.homMk R f ?_, rfl⟩⟩
    · rintro ⟨g, rfl⟩
      rw [← Cob3Dotl.homogeneous_eq_homDeg]
      exact g.property
    · rw [← Cob3Dotl.homogeneous_eq_homDeg] at hf
      exact hf
  have hi := Cob3Dotl.isInternal_homDeg R (Smoothing.circles 0) O
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [funext h]
    exact hi.submodule_iSupIndep.comp (sub_left_injective (b := m))
  · refine (iSup_congr h).trans (Eq.trans ?_ hi.submodule_iSup_eq_top)
    exact Function.Surjective.iSup_comp (f := fun j : ℤ => j - m)
      (fun d => ⟨d + m, add_sub_cancel_right d m⟩) (Cob3Dotl.homDeg R (Smoothing.circles 0) O)

variable {R}

/-- A cobordism acts by composing with it, also after forgetting the degrees. -/
theorem forget_tqftPart_map (j : ℤ) {X Y : ShiftedDotted R 0} (φ : X ⟶ Y)
    (g : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj X) :
    (ShiftedDotted.forget R 0).map
        (((ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).map φ).hom g) =
      (ShiftedDotted.forget R 0).map g ≫ (ShiftedDotted.forget R 0).map φ :=
  rfl

/-- The coordinates of an element of a part at `n` circles: its coefficient at the tensor product
with `v₋`, a dotted disk, at the circles of a set and `v₊`, a disk, at the others. -/
noncomputable def coordinate {j m : ℤ} {n : ℕ}
    (g : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
      (ShiftedDotted.of R (Smoothing.circles n) m)) : Finset (Fin n) → R :=
  dottedEval R (Smoothing.circles 0) (Smoothing.circles n) ((ShiftedDotted.forget R 0).map g)

/-- An element of a part is determined by its coordinates. -/
theorem coordinate_injective {j m : ℤ} {n : ℕ} :
    Function.Injective (coordinate (R := R) (j := j) (m := m) (n := n)) := fun _ _ h =>
  WideSubcategory.hom_ext _ ((dottedEval_bijective_of_isEmpty R _ _).1 h)

/-- The coordinates of the image of an element under a cobordism `C` without dots, read as a
morphism of degree `0` by a shift of its target. -/
noncomputable def image {a b : ℕ} (C : Cobordism (Smoothing.circles a) (Smoothing.circles b))
    {j m : ℤ} (g : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
      (ShiftedDotted.of R (Smoothing.circles a) m)) : Finset (Fin b) → R :=
  coordinate (((ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).map
    (ShiftedDotted.homMk R (Y := ShiftedDotted.of R (Smoothing.circles b) (m - C.degree))
      (Cob3Dotl.homMk R (DottedCobordism.ofCobordism C)) (by
        have h := Cob3Dotl.homMk_mem_homogeneous (R := R) (DottedCobordism.ofCobordism C)
        rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism,
          ← sub_sub_cancel m C.degree] at h
        exact h))).hom g)

/-- In coordinates a cobordism acts by the matrix of Khovanov's field theory. -/
theorem image_eq_sum {a b : ℕ} (C : Cobordism (Smoothing.circles a) (Smoothing.circles b))
    {j m : ℤ} (g : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
      (ShiftedDotted.of R (Smoothing.circles a) m)) (T : Finset (Fin b)) :
    image C g T = ∑ S : Finset (Fin a), coordinate g S * ((C.khovanovEntry S T : ℤ) : R) :=
  (congrFun (dottedEval_comp (R := R) (O₀ := Smoothing.circles 0) (O' := Smoothing.circles a)
    (O'' := Smoothing.circles b) _ _) T).trans (dottedFunctor_map_homMk_ofCobordism R C _ T)

/-- A sum over the sets of one circle. -/
theorem sum_one (v : Finset (Fin 1) → R) : ∑ S, v S = v ∅ + v {0} := by
  rw [show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- **The map `m`**: joining two circles sends `v₊ ⊗ v₊` to `v₊`, both `v₋ ⊗ v₊` and `v₊ ⊗ v₋` to
`v₋`, and `v₋ ⊗ v₋` to `0`. -/
theorem image_join {j m : ℤ} (g : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
    (ShiftedDotted.of R (Smoothing.circles 2) m)) :
    image (Cobordism.elementary 1 2) g ∅ = coordinate g ∅ ∧
      image (Cobordism.elementary 1 2) g {0} = coordinate g {0} + coordinate g {1} := by
  have h : ∀ (S : Finset (Fin 2)) (T : Finset (Fin 1)),
      (Cobordism.elementary 1 2).khovanovEntry S T = if S.card = T.card then 1 else 0 := by
    intro S T
    revert S
    revert T
    decide
  have hs : ∀ v : Finset (Fin 2) → R, ∑ S, v S = v ∅ + (v {0} + (v {1} + v {0, 1})) := fun v => by
    rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
  simp only [image_eq_sum, h, hs]
  simp

/-- **The map `Δ`**: cutting a circle in two sends `v₊` to `v₊ ⊗ v₋ + v₋ ⊗ v₊` and `v₋` to
`v₋ ⊗ v₋`. -/
theorem image_cut {j m : ℤ} (g : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
    (ShiftedDotted.of R (Smoothing.circles 1) m)) :
    image (Cobordism.elementary 2 1) g ∅ = 0 ∧
      image (Cobordism.elementary 2 1) g {0} = coordinate g ∅ ∧
      image (Cobordism.elementary 2 1) g {1} = coordinate g ∅ ∧
      image (Cobordism.elementary 2 1) g {0, 1} = coordinate g {0} := by
  have h : ∀ (S : Finset (Fin 1)) (T : Finset (Fin 2)),
      (Cobordism.elementary 2 1).khovanovEntry S T = if T.card = S.card + 1 then 1 else 0 := by
    intro S T
    revert S
    revert T
    decide
  simp only [image_eq_sum, h, sum_one]
  simp

/-- **The maps `ε` and `η`**: a new circle carries `v₊`, and closing a circle sends `v₊` to `0` and
`v₋` to `1`. -/
theorem image_open_close {j m : ℤ} (g : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
      (ShiftedDotted.of R (Smoothing.circles 0) m))
    (f : (ShiftedDotted.tqftPart R ⋙ GradedObject.eval j).obj
      (ShiftedDotted.of R (Smoothing.circles 1) m)) :
    image (Cobordism.elementary 1 0) g ∅ = coordinate g ∅ ∧
      image (Cobordism.elementary 1 0) g {0} = 0 ∧
      image (Cobordism.elementary 0 1) f ∅ = coordinate f {0} := by
  have h : (Cobordism.elementary 1 0).khovanovEntry (∅ : Finset (Fin 0)) (∅ : Finset (Fin 1)) = 1 ∧
      (Cobordism.elementary 1 0).khovanovEntry (∅ : Finset (Fin 0)) ({0} : Finset (Fin 1)) = 0 := by
    decide
  have h' : ∀ S : Finset (Fin 1), (Cobordism.elementary 0 1).khovanovEntry S (∅ : Finset (Fin 0)) =
      if S = ∅ then 0 else 1 := by decide
  have hs : ∀ v : Finset (Fin 0) → R, ∑ S, v S = v ∅ := fun v => Fintype.sum_unique v
  simp only [image_eq_sum, h.1, h.2, h', sum_one, hs]
  simp

end DegreePartSanity

end BarNatan
