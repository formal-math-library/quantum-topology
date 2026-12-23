import Canon.LanglandsStatement.SatakeTorus.Convolution
import Canon.LanglandsStatement.SatakeTorus.DModules.Sanity
import Canon.Lemmas.RefinedNotions.SatakeTorus.Comparison
import Canon.Lemmas.RefinedNotions.SatakeTorus.ConvolutionUnique
import Canon.Lemmas.RefinedNotions.SatakeTorus.GradedValues
import Canon.Lemmas.RefinedNotions.SatakeTorus.SumOfDeltas
import Canon.Lemmas.SatakeTheory.CohomologyNotions.TotalRank

/-!
# Tests for convolution, delta modules and de Rham cohomology on the Grassmannian of a torus

* The value of the delta module at `y` is a line at `y` and zero at the other rational points, which
  determines it, and there are other objects (`finrank_fibre_delta`, `nonempty_iso_delta_iff`,
  `nonempty_delta_iso_delta_iff`, `exists_finrank_fibre_eq`).
* Maps from it to `A` are the elements of the value of `A` at `y`.  The delta modules are the simple
  objects, and every object is a finite sum of them (`exists_existsUnique_map_eq`,
  `exists_simple_iff`, `exists_isColimit_delta`).
* The monoidal structure is convolution: its products are the direct images of the twisted external
  products, and its associativity constraint takes `(a ⋆ b) ⋆ c` to `a ⋆ (b ⋆ c)`.  Every other
  choice of these products gives it up to exactly one isomorphism (`exists_convolutionStructure`,
  `nonempty_convolutionProduct_iff`, `existsUnique_monoidal`).
* The values at the rational points take it to the tensor product of graded vector spaces
  (`nonempty_monoidal_rationalValues`, `finrank_fibre_convolution`).
* The convolution of the delta modules at `a` and `b` is that at `a + b`, and the unit is that at the
  base point, so convolution is not the tensor product of the values
  (`nonempty_convolution_delta_iso`, `nonempty_unit_iso`, `isEmpty_convolution_delta_iso`,
  `exists_finrank_fibre_square`).
* De Rham cohomology is the direct image to the point.  It has the sum of the dimensions of the
  values, one for a delta module, so it is not the value at one point (`exists_directImage`,
  `finrank_deRhamCohomology`, `finrank_deRhamCohomology_delta`,
  `isEmpty_deRhamCohomology_iso_fibre`).
* It is a faithful functor and takes convolution to the tensor product, as a monoidal functor
  (`faithful_deRhamCohomology`, `nonempty_monoidal_deRhamCohomology`).
* The comparison with stalks respects delta modules, convolution and de Rham cohomology
  (`nonempty_stalks_delta_iso`, `isConvolution_iff_monoidal`,
  `nonempty_deRhamCohomology_stalks_iso`).
-/

noncomputable section

namespace RefinedNotions.TorusDModule.ConvolutionSanity

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry LanglandsStatement Opposite
open StatementNotions.SatakeTorus StatementNotions.SatakeTorus.DModulesSanity
open scoped Classical

/-! ### Delta modules -/

section Delta

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] {A : TorusDModule k M}
  {y z : TorusGrassmannianPoints k M}

/-- **The value of the delta module at `y`** is a line at `y` and zero at the other points. -/
theorem finrank_fibre_delta (y z : TorusGrassmannianPoints k M) :
    Module.finrank k ((TorusDModule.fibre z).obj (delta y)) = if z = y then 1 else 0 :=
  (fibreIso (deltaModule y) z).toLinearEquiv.finrank_eq.trans (finrank_rationalValue_delta y z)

/-- These dimensions determine it up to isomorphism. -/
theorem nonempty_iso_delta_iff : Nonempty (A ≅ delta y) ↔
    ∀ z, Module.finrank k ((TorusDModule.fibre z).obj A) = if z = y then 1 else 0 :=
  nonempty_iso_iff.trans (forall_congr' fun z => by rw [finrank_fibre_delta])

/-- Delta modules at different points are not isomorphic. -/
theorem nonempty_delta_iso_delta_iff : Nonempty (delta (k := k) y ≅ delta z) ↔ y = z := by
  refine ⟨fun h => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  have h' := nonempty_iso_delta_iff.1 h y
  rw [finrank_fibre_delta, if_pos rfl] at h'
  exact (ite_ne_right_iff.1 (h' ▸ one_ne_zero : (if y = z then 1 else 0) ≠ 0)).1

/-- **Maps from the delta module at `y` to `A` are the elements of the value of `A` at `y`**: each is
the image of one generator by exactly one map. -/
theorem exists_existsUnique_map_eq (y : TorusGrassmannianPoints k M) :
    ∃ e : (TorusDModule.fibre y).obj (delta y), ∀ (A : TorusDModule k M)
      (a : (TorusDModule.fibre y).obj A),
        ∃! φ : delta y ⟶ A, (TorusDModule.fibre y).map φ e = a :=
  ⟨deltaValueEquiv y 1, fun _ a => ⟨deltaDesc a, map_deltaDesc a,
    fun _ h => delta_hom_ext (h.trans (map_deltaDesc a).symm)⟩⟩

variable (k M) in
/-- **The simple objects are the delta modules.** -/
theorem exists_simple_iff : ∃ _ : HasZeroMorphisms (TorusDModule k M),
    ∀ A : TorusDModule k M, Simple A ↔ ∃ y, Nonempty (A ≅ delta y) :=
  let ⟨h⟩ := nonempty_hasZeroMorphisms k M
  ⟨h, simple_iff⟩

/-- **Every object is a finite sum of delta modules.** -/
theorem exists_isColimit_delta (A : TorusDModule k M) :
    ∃ (J : Type u) (_ : Finite J) (X : J → TorusDModule k M) (i : ∀ j, X j ⟶ A),
      (∀ j, ∃ y, X j = delta y) ∧ Nonempty (IsColimit (Cofan.mk A i)) :=
  TorusDModule.exists_isColimit_delta A

/-- The comparison with stalks takes delta modules to delta modules. -/
theorem nonempty_stalks_delta_iso (y : TorusGrassmannianPoints k M) :
    Nonempty ((dModuleEquivalence k M).functor.obj (delta y) ≅ TorusSatakeCat.delta y) :=
  ⟨stalksDeltaIso y⟩

/-- **Every family of dimensions that are almost all zero is that of the values of an object**, so
there are objects that are not delta modules. -/
theorem exists_finrank_fibre_eq (n : TorusGrassmannianPoints k M →₀ ℕ) :
    ∃ A : TorusDModule k M, ∀ y, Module.finrank k ((TorusDModule.fibre y).obj A) = n y := by
  let V : TorusGrassmannianPoints k M → ModuleCat.{u} k := fun y => ModuleCat.of k (Fin (n y) → k)
  have hV : IsTorusSatakeFamily V := ⟨fun y => inferInstanceAs (Module.Finite k (Fin (n y) → k)),
    n.hasFiniteSupport.subset fun y hy => fun h0 => ?_, fun y _ g => arc_smul_eq g y⟩
  · refine ⟨TorusDModule.ofFamily ⟨V, hV⟩, fun y => ?_⟩
    refine (fibreIso (TorusDModule.ofFamily ⟨V, hV⟩) y).toLinearEquiv.finrank_eq.trans
      ((familyValueEquiv V y).symm.finrank_eq.trans (Module.finrank_fin_fun k))
  · have : IsEmpty (Fin (n y)) := by rw [h0]; infer_instance
    exact not_nontrivial_iff_subsingleton.2 (inferInstanceAs (Subsingleton (Fin (n y) → k))) hy

end Delta

/-- The dimension of a sum of vector spaces, almost all of them zero. -/
theorem finrank_coproduct {k : Type u} [Field k] {ι : Type u} {V : ι → ModuleCat.{u} k}
    (hV : ∀ i, Module.Finite k (V i)) (h : {i | Nontrivial (V i)}.Finite) :
    Module.finrank k (∐ V : ModuleCat.{u} k) = ∑ᶠ i, Module.finrank k (V i) := by
  refine (ModuleCat.coprodIsoDirectSum V).toLinearEquiv.finrank_eq.trans
    ((SatakeTheory.finrank_directSum_of_subsingleton (fun i => (V i : Type u)) h.toFinset
      (fun i hi => not_nontrivial_iff_subsingleton.1 fun h' => hi (h.mem_toFinset.2 h'))
      fun i _ => hV i).trans (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm)
  by_contra h'
  rw [Finset.mem_coe, h.mem_toFinset, Set.mem_ofPred_eq, not_nontrivial_iff_subsingleton] at h'
  exact hi Module.finrank_zero_of_subsingleton

/-! ### Convolution -/

section Convolution

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] (A B : TorusDModule k M)
  (a b y : TorusGrassmannianPoints k M)

variable (k M) in
/-- **The monoidal structure is convolution**: it has functorial convolution products
`A ⋆ B = m_!(A ⊠̃ B)`, and its associativity constraint takes `(a ⋆ b) ⋆ c` to `a ⋆ (b ⋆ c)`. -/
theorem exists_convolutionStructure :
    ∃ c : ConvolutionStructure k M, c.toMonoidalCategory = convolutionMonoidal k M :=
  ⟨convolution k M, rfl⟩

variable {A B} in
/-- **The tensor product of `A` and `B` is their convolution product**, and there is no other. -/
theorem nonempty_convolutionProduct_iff {C : TorusDModule k M} :
    Nonempty (ConvolutionProduct A B C) ↔
      Nonempty ((convolutionMonoidal k M).tensorObj A B ≅ C) :=
  DModulesSanity.nonempty_convolutionProduct_iff ((convolution k M).product A B)

/-- **Every other choice of the convolution products gives the same monoidal category**: exactly
one structure of a monoidal functor on the identity takes `a ⋆ b` to `a ⋆ b`. -/
theorem existsUnique_monoidal (c : ConvolutionStructure k M) :
    ∃! F : @Functor.Monoidal _ _ (convolutionMonoidal k M) _ _ c.toMonoidalCategory
        (𝟭 (TorusDModule k M)),
      ∀ (A B : TorusDModule k M) {R : CommAlgCat.{u} k}
        {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
        {x y z : (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)}
        {p : (twistedSquare k (AddMonoidAlgebra k M)).obj (Red R)} (h : IsTwistedClass g x y z p)
        (a : A.crystal.value R x) (b : B.crystal.value R y),
        Crystal.valueMap (F.μ A B).1 R z ((c.product A B).mul h a b) =
          ((convolution k M).product A B).mul h a b :=
  SatakeTorus.existsUnique_monoidal_identity (convolution k M) c

variable (k M) in
set_option synthInstance.maxSize 256 in
/-- **The values at the rational points take convolution to the tensor product of graded vector
spaces**, as a monoidal functor. -/
theorem nonempty_monoidal_rationalValues : Nonempty
    (@Functor.Monoidal _ _ (convolutionMonoidal k M) _ _ _ (rationalValues k M)) :=
  (exists_monoidal_rationalValues (convolution k M)).nonempty

/-- **The dimensions of the values of a convolution.** -/
theorem finrank_fibre_convolution :
    Module.finrank k ((TorusDModule.fibre y).obj ((convolutionMonoidal k M).tensorObj A B)) =
      ∑ᶠ a, Module.finrank k ((TorusDModule.fibre a).obj A) *
        Module.finrank k ((TorusDModule.fibre (y - a)).obj B) := by
  obtain ⟨i⟩ := nonempty_fibre_tensorObj_iso (convolution k M) A B y
  have hA := isTorusSatakeFamily_fibres k M A
  have hB := isTorusSatakeFamily_fibres k M B
  have := hA.1
  have := hB.1
  refine i.toLinearEquiv.finrank_eq.trans ((finrank_coproduct (fun a => ?_)
    (hA.2.1.subset fun a ha => ?_)).trans (finsum_congr fun a => Module.finrank_tensorProduct ..))
  · exact inferInstanceAs (Module.Finite k (TensorProduct k ((TorusDModule.fibre a).obj A)
      ((TorusDModule.fibre (y - a)).obj B)))
  · by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact not_nontrivial_iff_subsingleton.2 (inferInstanceAs (Subsingleton (TensorProduct k
      ((TorusDModule.fibre a).obj A) ((TorusDModule.fibre (y - a)).obj B)))) ha

/-- **The convolution of the delta modules at `a` and `b` is that at `a + b`.** -/
theorem nonempty_convolution_delta_iso :
    Nonempty ((convolutionMonoidal k M).tensorObj (delta a) (delta b) ≅ delta (a + b)) :=
  nonempty_tensor_delta_iso (convolution k M) a b

variable (k M) in
/-- **The unit of convolution is the delta module at the base point.** -/
theorem nonempty_unit_iso : Nonempty ((convolutionMonoidal k M).tensorUnit ≅ delta 0) :=
  nonempty_unit_iso_delta (convolution k M)

/-- **Convolution is not the tensor product of the values**: the square of the delta module at a point
other than the base point is another module. -/
theorem isEmpty_convolution_delta_iso (ha : a ≠ 0) :
    IsEmpty ((convolutionMonoidal k M).tensorObj (delta a) (delta a) ≅ delta a) := by
  obtain ⟨i⟩ := nonempty_convolution_delta_iso (k := k) a a
  refine ⟨fun j => ha ?_⟩
  have h : a + a = a := nonempty_delta_iso_delta_iff.1 ⟨i.symm ≪≫ j⟩
  exact (eq_sub_of_add_eq (G := TorusGrassmannianPoints k M) h).trans
    (sub_self (G := TorusGrassmannianPoints k M) a)

/-- **An example**: the square of a module with a line at the base point and one at `a` has
dimension two at `a`. -/
theorem exists_finrank_fibre_square (ha : a ≠ 0) : ∃ A : TorusDModule k M,
    (∀ y, Module.finrank k ((TorusDModule.fibre y).obj A) = if y = 0 ∨ y = a then 1 else 0) ∧
      Module.finrank k ((TorusDModule.fibre a).obj
        ((convolutionMonoidal k M).tensorObj A A)) = 2 := by
  obtain ⟨A, hA⟩ := exists_finrank_fibre_eq (k := k)
    (Finsupp.indicator {0, a} fun (_ : TorusGrassmannianPoints k M) _ => 1)
  replace hA (y) : Module.finrank k ((TorusDModule.fibre y).obj A) =
      if y = 0 ∨ y = a then 1 else 0 := (hA y).trans (by simp [Finsupp.indicator])
  refine ⟨A, hA, ?_⟩
  rw [finrank_fibre_convolution, finsum_eq_sum_of_support_subset (s := {0, a})]
  · rw [Finset.sum_pair ha.symm, show a - 0 = a from sub_zero (G := TorusGrassmannianPoints k M) a,
      show a - a = 0 from sub_self (G := TorusGrassmannianPoints k M) a, hA, hA]
    simp
  · intro y hy
    rw [Function.mem_support, hA] at hy
    simpa using (ite_ne_right_iff.1 (left_ne_zero_of_mul hy)).1

/-- An equivalence with stalks respects convolution exactly if it is monoidal for this structure. -/
theorem isConvolution_iff_monoidal {e : TorusDModule k M ≌ TorusSatakeCat k M} :
    IsConvolution e ↔ Nonempty (@Functor.Monoidal _ _ (convolutionMonoidal k M) _ _
      (LanglandsSatake.Torus.convolutionMonoidal k M) e.functor) :=
  ⟨fun h => isConvolution_iff.1 h (convolution k M), fun h => ⟨convolution k M, h⟩⟩

end Convolution

/-! ### De Rham cohomology -/

section DeRham

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **De Rham cohomology adds up the values**, so it has the sum of their dimensions. -/
theorem finrank_deRhamCohomology (A : TorusDModule k M) :
    Module.finrank k ((deRhamCohomology k M).obj A) =
      ∑ᶠ y, Module.finrank k ((TorusDModule.fibre y).obj A) :=
  finrank_coproduct (isTorusSatakeFamily_fibres k M A).1 (isTorusSatakeFamily_fibres k M A).2.1

/-- **The cohomology of a delta module is a line.** -/
theorem finrank_deRhamCohomology_delta (y : TorusGrassmannianPoints k M) :
    Module.finrank k ((deRhamCohomology k M).obj (delta y)) = 1 := by
  rw [finrank_deRhamCohomology, finsum_eq_single _ y fun z hz => by
    rw [finrank_fibre_delta, if_neg hz], finrank_fibre_delta, if_pos rfl]

variable (k M) in
/-- **De Rham cohomology is the direct image to the point**: maps from the crystal on the point that it
gives are maps from the D-module to inverse images, naturally. -/
theorem exists_directImage :
    ∃ i : ∀ A : TorusDModule k M,
        (Crystal.inverseImage (toPoint (loopQuotient k (AddMonoidAlgebra k M))) ⋙
          coyoneda.obj (op A.crystal)).CorepresentableBy
            ((pointCrystals k).inverse.obj ((deRhamCohomology k M).obj A)),
      ∀ {A B : TorusDModule k M} (φ : A ⟶ B) {W : Crystal (point k)}
        (f : (pointCrystals k).inverse.obj ((deRhamCohomology k M).obj B) ⟶ W),
        (i A).homEquiv ((pointCrystals k).inverse.map ((deRhamCohomology k M).map φ) ≫ f) =
          φ.1 ≫ (i B).homEquiv f :=
  ⟨deRhamDirectImage, deRhamDirectImage_naturality⟩

variable (k M) in
/-- The comparison with stalks respects de Rham cohomology. -/
theorem nonempty_deRhamCohomology_stalks_iso : Nonempty
    (deRhamCohomology k M ≅ (dModuleEquivalence k M).functor ⋙ TorusSatakeCat.deRhamCohomology) :=
  ⟨deRhamStalksIso k M⟩

variable (k M) in
/-- **De Rham cohomology takes convolution to the tensor product**, as a monoidal functor. -/
theorem nonempty_monoidal_deRhamCohomology : Nonempty
    (@Functor.Monoidal _ _ (convolutionMonoidal k M) _ _ _ (deRhamCohomology k M)) :=
  (exists_monoidal_deRhamCohomology (convolution k M)).nonempty

variable (k M) in
/-- **A map is determined by the one on de Rham cohomology**, and is an isomorphism if that is. -/
theorem faithful_deRhamCohomology :
    (deRhamCohomology k M).Faithful ∧ (deRhamCohomology k M).ReflectsIsomorphisms :=
  ⟨inferInstance, inferInstance⟩

/-- **It is not the value at one point**: the cohomology of a delta module at another point is not
zero. -/
theorem isEmpty_deRhamCohomology_iso_fibre {y z : TorusGrassmannianPoints k M} (h : y ≠ z) :
    IsEmpty (deRhamCohomology k M ≅ TorusDModule.fibre z) :=
  ⟨fun i => zero_ne_one ((finrank_fibre_delta (k := k) y z).trans (if_neg h.symm) |>.symm.trans
    ((i.app (delta y)).toLinearEquiv.finrank_eq.symm.trans (finrank_deRhamCohomology_delta y)))⟩

end DeRham

end RefinedNotions.TorusDModule.ConvolutionSanity

end
