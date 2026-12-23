import Canon.Algebra.Homology.BoundedHomotopyCategory.Sanity
import Canon.Lemmas.FurtherTheorems.TangleMovieMap.ArcComplex
import Canon.MatrixFactorization.Basic.Sanity
import Canon.FurtherTheorems.TangleMovieMap.Category
import Canon.StandardForms.KhovanovRozansky.Sanity

/-!
# Tests for the category `K_w`

The category of Khovanov and Rozansky, of bounded complexes of factorizations with
finite-dimensional cohomology, is a full subcategory of this one.  Chain homotopies and homotopies of
factorizations are both divided out.  The morphisms from the complex of a strand to those of its
shifted factorizations are computed.  With no end points the objects are graded vector spaces.
-/

namespace FurtherTheorems.TangleMovieMap

open CategoryTheory HomologicalComplex MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool}

section Bounded

open StandardForms.KhovanovRozansky.Sanity

/-- The homotopy category of factorizations with finite-dimensional cohomology is full in that of
all factorizations. -/
theorem full_inclusion {ι : Type} {w : MvPolynomial ι ℚ} : (inclusion ι n w).Full where
  map_surjective := by
    rintro X Y f
    obtain ⟨f, rfl⟩ := (toHmfAll ι n w).map_surjective f
    exact ⟨ObjectProperty.homMk ((CategoryTheory.Quotient.functor _).map f), rfl⟩

/-- The homotopy category of factorizations with finite-dimensional cohomology embeds in that of all
factorizations. -/
theorem faithful_inclusion {ι : Type} {w : MvPolynomial ι ℚ} : (inclusion ι n w).Faithful where
  map_injective := by
    rintro X Y f g h
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨g, rfl⟩ := ObjectProperty.homMk_surjective g
    obtain ⟨f, rfl⟩ := (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor (Weighted.homotopyRel ι n w (fun _ => 2))).map_surjective g
    exact congrArg ObjectProperty.homMk
      (CategoryTheory.Quotient.sound _ ((toHmfAll_map_eq_iff _ _).1 h))

/-- The category of Khovanov and Rozansky, of bounded complexes of factorizations with
finite-dimensional cohomology, in `K_w`. -/
noncomputable def fromBounded (n : ℕ) (ε : Fin a ⊕ Fin b → Bool) :
    (complexCategory (Fin a ⊕ Fin b) n (boundaryPotential n ε) fun _ => 2).1 ⥤ Kw n ε :=
  ObjectProperty.ι _ ⋙ (inclusion (Fin a ⊕ Fin b) n (boundaryPotential n ε)).mapHomotopyCategory _

/-- Link. `K_w` contains the category of bounded complexes, with all its morphisms. -/
theorem fullyFaithful_fromBounded : (fromBounded n ε).Full ∧ (fromBounded n ε).Faithful := by
  have := full_inclusion (ι := Fin a ⊕ Fin b) (n := n) (w := boundaryPotential n ε)
  have := faithful_inclusion (ι := Fin a ⊕ Fin b) (n := n) (w := boundaryPotential n ε)
  exact ⟨inferInstanceAs (ObjectProperty.ι _ ⋙ (inclusion _ _ _).mapHomotopyCategory _).Full,
    inferInstanceAs (ObjectProperty.ι _ ⋙ (inclusion _ _ _).mapHomotopyCategory _).Faithful⟩

end Bounded

section Homotopies

open BoundedHomotopyCategory

/-- Property. Chain homotopies are divided out: a complex with two terms and an isomorphism between
them is zero in `K_w`, although it is no zero complex unless the terms are zero. -/
theorem isZero_ofComplex_double (X : hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε)) :
    let A := double (𝟙 X) (show (ComplexShape.up ℤ).Rel 0 1 by simp)
    Limits.IsZero ((Kw.ofComplex n ε).obj A) ∧ (Limits.IsZero A → Limits.IsZero X) := by
  refine ⟨(Limits.IsZero.iff_id_eq_zero _).2 (((Kw.ofComplex n ε).map_id _).symm.trans
    (congrArg (·.hom) (classOf_id_idComplex X))), fun h => ?_⟩
  exact by_contra fun hX => not_isZero_idComplex X hX h

/-- Property. Homotopies of factorizations are divided out: a complex with one term is zero in `K_w`
exactly when its term is contractible. -/
theorem isZero_term_iff (M : GradedFactorization (Fin a ⊕ Fin b) n (boundaryPotential n ε)) :
    Limits.IsZero ((Kw.ofComplex n ε).obj ((single _ _ 0).obj ((toHmfAll _ n _).obj M))) ↔
      GradedFactorization.Homotopic (𝟙 M) 0 := by
  rw [Limits.IsZero.iff_id_eq_zero, ← Arc.toComplexes_map_eq_zero_iff,
    (Arc.toComplexes _ n _).map_id]
  exact Iff.rfl

/-- Property. Between complexes with one term in different cohomological degrees there is no
morphism but zero. -/
theorem eq_zero_of_single_ne (X Y : hmfAll (Fin a ⊕ Fin b) n (boundaryPotential n ε)) {i j : ℤ}
    (h : i ≠ j) (φ : (Kw.ofComplex n ε).obj ((single _ _ i).obj X) ⟶
      (Kw.ofComplex n ε).obj ((single _ _ j).obj Y)) : φ = 0 := by
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective φ
  have h₀ : ψ = 0 := HomologicalComplex.hom_ext _ _ fun k => by
    by_cases hk : k = i
    · exact (isZero_single_obj_X _ j Y k (hk ▸ h)).eq_of_tgt _ _
    · exact (isZero_single_obj_X _ i X k hk).eq_of_src _ _
  rw [h₀]
  exact (HomotopyCategory.quotient _ _).map_zero _ _

end Homotopies

section Strand

variable (n : ℕ)

/-- Example. The complex of a strand: its factorization, in cohomological degree `0`. -/
noncomputable abbrev strand : Kw n (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool) :=
  (Kw.ofComplex n _).obj ((single _ _ 0).obj ((toHmfAll _ n _).obj (Arc.strandFactorization n)))

/-- Example. The complex of the factorization of a strand with all degrees raised by `q`. -/
noncomputable abbrev raisedStrand (q : ℤ) : Kw n (Sum.isLeft : Fin 1 ⊕ Fin 1 → Bool) :=
  (Kw.ofComplex n _).obj ((single _ _ 0).obj
    ((toHmfAll _ n _).obj ((Arc.strandFactorization n).gradingShift q)))

/-- Value. From the complex of a strand to that with all degrees raised by `q` there is a morphism
other than zero exactly for `q = 0, -2, …, -2 (n - 1)`. -/
theorem exists_ne_zero_raisedStrand_iff (q : ℤ) :
    (∃ φ : strand n ⟶ raisedStrand n q, φ ≠ 0) ↔ ∃ k < n, q = -2 * (k : ℤ) :=
  Arc.exists_ne_zero_iff _ (by decide)

/-- Value. Any two morphisms from the complex of a strand to that with raised degrees are
proportional. -/
theorem exists_zsmul_eq_zsmul_raisedStrand (q : ℤ) (φ ψ : strand n ⟶ raisedStrand n q) :
    ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ s • φ = t • ψ :=
  Arc.exists_zsmul_eq_zsmul _ (by decide) φ ψ

/-- Value. From the complex of a strand to that of the factorization with the other parity there is
no morphism but zero. -/
theorem eq_zero_of_hom_shift (φ : strand n ⟶ (Kw.ofComplex n _).obj ((single _ _ 0).obj
    ((toHmfAll _ n _).obj ((Arc.strandFactorization n).gradingShift 0).shift))) : φ = 0 :=
  Arc.eq_zero_of_shift _ Sum.inr_ne_inl φ

end Strand

section Line

/-- Example. Without end points: the ground field in the parity `s.1` and the degree `s.2`, as a
factorization. -/
noncomputable abbrev lineFactorization (n : ℕ) (s : ZMod 2 × ℤ) :
    GradedFactorization (Fin 0 ⊕ Fin 0) n (boundaryPotential n isEmptyElim) :=
  (GradedFactorization.zeroDifferential _ n Unit (fun _ => s.1) fun _ => s.2).ofEq
    (Fintype.sum_empty _).symm

/-- Example. This factorization as an object of `K_w`. -/
noncomputable abbrev line (n : ℕ) (s : ZMod 2 × ℤ) :
    Kw n (isEmptyElim : Fin 0 ⊕ Fin 0 → Bool) :=
  (Kw.ofComplex n _).obj ((single _ _ 0).obj ((toHmfAll _ n _).obj (lineFactorization n s)))

/-- Between lines in different degrees there is no morphism but zero. -/
theorem eq_of_hom_line {n : ℕ} {s t : ZMod 2 × ℤ} (φ : line n s ⟶ line n t) (hφ : φ ≠ 0) :
    s = t := by
  let L := lineFactorization n
  obtain ⟨u, rfl⟩ := (Arc.toComplexes _ n _).map_surjective φ
  have hu : (L t).basis.repr (u.1 ((L s).basis ())) () ≠ 0 := fun h0 => by
    have h1 : (L t).basis.repr (u.1 ((L s).basis ())) = 0 := Finsupp.ext fun _ => h0
    have h2 : u = 0 :=
      Subtype.ext ((L s).basis.ext fun _ => (LinearEquiv.map_eq_zero_iff _).1 h1)
    exact hφ (h2 ▸ (Arc.toComplexes _ n _).map_zero _ _)
  obtain ⟨hp, hd⟩ := u.2.1 () ()
  obtain ⟨d, hd'⟩ := MvPolynomial.ne_zero_iff.1 hu
  have h3 := (hasDegree_iff _ _).1 hd d hd'
  rw [Subsingleton.elim d 0, map_zero] at h3
  refine Prod.ext (by_contra fun h => hu (hp fun e => h ?_)) ?_
  · exact ((add_zero s.1).symm.trans e.symm :)
  · change 2 * ((0 : ℕ) : ℤ) = s.2 + 0 - t.2 at h3
    omega

/-- Value. Without end points the objects are graded vector spaces: a line is not zero, and lines in
different degrees are not isomorphic. -/
theorem nonempty_line_iso_iff (n : ℕ) (s t : ZMod 2 × ℤ) :
    ¬Limits.IsZero (line n s) ∧ (Nonempty (line n s ≅ line n t) ↔ s = t) := by
  have h0 : ¬Limits.IsZero (line n s) := fun h => by
    obtain ⟨k, -, hk⟩ := (isZero_term_iff (lineFactorization n s)).1 h
    have h1 : (lineFactorization n s).basis () - 0 = k 0 + 0 :=
      LinearMap.congr_fun hk ((lineFactorization n s).basis ())
    rw [map_zero, add_zero, sub_zero] at h1
    exact (lineFactorization n s).basis.ne_zero () h1
  refine ⟨h0, fun ⟨f⟩ => eq_of_hom_line f.hom fun h => h0 ((Limits.IsZero.iff_id_eq_zero _).2
    (f.hom_inv_id.symm.trans ((congrArg (· ≫ _) h).trans Limits.zero_comp))), ?_⟩
  rintro rfl
  exact ⟨Iso.refl _⟩

end Line

end FurtherTheorems.TangleMovieMap
