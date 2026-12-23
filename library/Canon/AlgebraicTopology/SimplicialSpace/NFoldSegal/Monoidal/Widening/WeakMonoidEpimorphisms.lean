import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal
import Mathlib.AlgebraicTopology.ModelCategory.Basic

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace WeakMonoidWidening

/-- The monoid `(ℕ, +)`, written multiplicatively.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.

Catalogue: qt-def-segal-monoid. -/
abbrev Nm : Type := Multiplicative ℕ

/-- The nerve of the one-object category `Bℕ` of the monoid `(ℕ, +)`, a simplicial set: its
`n`-simplices are strings of `n` natural numbers.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.
Catalogue: qt-def-segal-monoid. -/
abbrev nerveNat : SimplicialObject Type := nerve (SingleObj Nm)

/-- `Bℕ` has one object.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.

Catalogue: qt-def-segal-monoid. -/
theorem singleObj_eq (a b : SingleObj Nm) : a = b := Subsingleton.elim a b

/-- A simplex of the nerve of `Bℕ` is determined by its successive arrows.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.

Catalogue: qt-def-segal-monoid. -/
theorem cArr_ext {m : ℕ} {s s' : ComposableArrows (SingleObj Nm) m}
    (h : ∀ (i : ℕ) (hi : i < m), s.map' i (i + 1) = s'.map' i (i + 1)) : s = s' :=
  ComposableArrows.ext (fun _ => singleObj_eq _ _) fun i hi =>
    (conj_eqToHom_iff_heq _ _ (singleObj_eq _ _) (singleObj_eq _ _)).2 (heq_of_eq (h i hi))

/-- A 1-simplex of the nerve of `Bℕ` is determined by its arrow.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.

Catalogue: qt-def-segal-monoid. -/
theorem cArr1_ext {f g : ComposableArrows (SingleObj Nm) 1} (h : f.hom = g.hom) : f = g :=
  ComposableArrows.ext₁ (singleObj_eq _ _) (singleObj_eq _ _)
    ((conj_eqToHom_iff_heq _ _ (singleObj_eq _ _) (singleObj_eq _ _)).2 (heq_of_eq h))

/-- The Segal maps `X_n → X_1ⁿ` of the nerve of `Bℕ`, with components along the spine edges, are
bijections: a string of `n` natural numbers is the same as `n` natural numbers.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.
Catalogue: qt-def-segal-monoid. -/
theorem bijective_segalMap_nerveNat (n : ℕ) :
    Function.Bijective (Pi.lift fun i : Fin n => nerveNat.map (mkOfSucc i).op) := by
  refine ⟨fun s s' h => ?_, fun z => ?_⟩
  · have he (i : Fin n) : nerveNat.map (mkOfSucc i).op s = nerveNat.map (mkOfSucc i).op s' := by
      have := congrArg (Pi.π (fun _ : Fin n => nerveNat _⦋1⦌) i) h
      simpa only [Types.pi_lift_π_apply] using this
    exact cArr_ext (s := s) (s' := s') fun i hi =>
      congrArg (fun v : ComposableArrows (SingleObj Nm) 1 => (v.hom : Nm)) (he ⟨i, hi⟩)
  · let e : Fin n → ComposableArrows (SingleObj Nm) 1 := fun i =>
      Pi.π (fun _ : Fin n => nerveNat _⦋1⦌) i z
    let s : nerveNat _⦋n⦌ := (ComposableArrows.mkOfObjOfMapSucc (n := n)
      (fun _ => SingleObj.star Nm) (fun i => (e i).hom) : ComposableArrows (SingleObj Nm) n)
    refine ⟨s, Types.limit_ext _ _ _ fun ⟨i⟩ => ?_⟩
    change Pi.π (fun _ : Fin n => nerveNat _⦋1⦌) i _ = Pi.π (fun _ : Fin n => nerveNat _⦋1⦌) i z
    refine (Types.pi_lift_π_apply _ _ i s).trans ?_
    exact cArr1_ext (f := nerveNat.map (mkOfSucc i).op s) (g := e i)
      (ComposableArrows.mkOfObjOfMapSucc_map_succ (fun _ => SingleObj.star Nm)
        (fun i => (e i).hom) i.val i.isLt)

/-- The first fact: the nerve of `Bℕ` is a weak monoid in sets when the weak equivalences are
taken to be the epimorphisms (the surjections), a class that the source's standing assumption
excludes (`weakEquivalences_ne_epimorphisms`).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.
Catalogue: qt-def-segal-monoid. -/
theorem isWeakMonoid_epimorphisms_nerveNat :
    SimplicialObject.IsWeakMonoid (MorphismProperty.epimorphisms Type) nerveNat := fun n =>
  (MorphismProperty.epimorphisms.iff _).2
    ((epi_iff_surjective _).2 (bijective_segalMap_nerveNat n).2)

/-- Non-degeneracy: the 1-simplices with arrows `0` and `1` of the nerve of `Bℕ` are distinct, so
the witness is not the point.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.
Catalogue: qt-def-segal-monoid. -/
theorem nerveNat_one_simplices_ne :
    (ComposableArrows.mk₁ (C := SingleObj Nm) (X₀ := SingleObj.star Nm) (X₁ := SingleObj.star Nm)
      (1 : Nm) : nerveNat _⦋1⦌) ≠
    ComposableArrows.mk₁ (C := SingleObj Nm) (X₀ := SingleObj.star Nm) (X₁ := SingleObj.star Nm)
      (Multiplicative.ofAdd 1 : Nm) := fun h => by
  have e : (1 : Nm) = Multiplicative.ofAdd 1 :=
    congrArg (fun F : ComposableArrows (SingleObj Nm) 1 => (F.hom : Nm)) h
  exact absurd e (by decide)

/-- The epimorphisms of sets do not satisfy two-out-of-three: for `f : * → Bool` picking `true`
and `g : Bool → *`, both `g` and `f ≫ g` are surjective while `f` is not.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.
Catalogue: qt-def-segal-monoid. -/
theorem not_hasTwoOutOfThreeProperty_epimorphisms :
    ¬ (MorphismProperty.epimorphisms Type).HasTwoOutOfThreeProperty := fun h => by
  have hf := (MorphismProperty.epimorphisms Type).of_postcomp
    (TypeCat.ofHom fun _ : PUnit.{1} => true) (TypeCat.ofHom fun _ : Bool => PUnit.unit)
    ((MorphismProperty.epimorphisms.iff _).2 ((epi_iff_surjective _).2 fun _ => ⟨true, rfl⟩))
    ((MorphismProperty.epimorphisms.iff _).2
      ((epi_iff_surjective _).2 fun _ => ⟨PUnit.unit, rfl⟩))
  obtain ⟨x, hx⟩ := (epi_iff_surjective _).1 ((MorphismProperty.epimorphisms.iff _).1 hf) false
  exact Bool.false_ne_true (hx : true = false).symm

/-- The second fact: the standing assumption fails at the witness. For every model structure on
sets, its weak equivalences are not the epimorphisms (those of a model category satisfy
two-out-of-three).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.
Catalogue: qt-def-segal-monoid. -/
theorem weakEquivalences_ne_epimorphisms (M : HomotopicalAlgebra.ModelCategory Type) :
    @HomotopicalAlgebra.weakEquivalences Type _ M.categoryWithWeakEquivalences ≠
      MorphismProperty.epimorphisms Type := fun h =>
  not_hasTwoOutOfThreeProperty_epimorphisms (h ▸ M.cm2)

/-- Beside the witness: with the weak equivalences of sets taken to be the bijections (the
isomorphisms), the nerve of `Bℕ` is a weak monoid as well.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Remark 3.18, pdf p. 24.
Catalogue: qt-def-segal-monoid. -/
theorem isWeakMonoid_isomorphisms_nerveNat :
    SimplicialObject.IsWeakMonoid (MorphismProperty.isomorphisms Type) nerveNat := fun n =>
  (MorphismProperty.isomorphisms.iff _).2
    ((isIso_iff_bijective _).2 (bijective_segalMap_nerveNat n))

end WeakMonoidWidening
