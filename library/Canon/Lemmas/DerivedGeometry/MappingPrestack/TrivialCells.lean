import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Attaching contractible pairs of cells

Adjoin to a semifree algebra `R` generators `bᵢ` in degree `nᵢ` and `aᵢ` in degree `nᵢ + 1` with
`d aᵢ = bᵢ`.  The extension is semifree, a map out of `R` extends to it with any values on the
`aᵢ`, and the inclusion of `R` is inverse up to homotopy to the map that kills the generators:
the homotopy scales them by the coordinate of the interval.

So every map of semifree algebras is, up to such an extension of its source, surjective in
positive degrees.

## Main results

* `DerivedGeometry.TrivialCells.extension`, `DerivedGeometry.TrivialCells.desc`.
* `DerivedGeometry.TrivialCells.exists_invStruct`: the inclusion is invertible.
* `DerivedGeometry.exists_positive_surjective_replacement`: surjectivity in positive degrees.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The coordinate of the interval, as a form. -/
def intervalForm : ((polynomialForms k).obj (op ⦋1⦌)).obj.carrier :=
  (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0) : PolynomialForm k 1)

omit [Algebra ℚ k] in
theorem intervalForm_mem : intervalForm (k := k) ∈
    ((polynomialForms k).obj (op ⦋1⦌)).obj.deg 0 :=
  PolynomialForm.mem_deg_iff.2 (Or.inr ⟨0, by simp, by
    show _ ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ 0
    rw [pow_zero]
    exact Submodule.algebraMap_mem _⟩)

omit [Algebra ℚ k] in
/-- The coordinate vanishes at the start of the interval. -/
theorem pullback_intervalForm_one :
    ((polynomialForms k).map (SimplexCategory.δ (1 : Fin 2)).op).hom.toAlgHom intervalForm =
      (0 : ((polynomialForms k).obj (op ⦋0⦌)).obj.carrier) := by
  change PolynomialForm.pullback _ (algebraMap _ _ _) = _
  rw [PolynomialForm.pullback_algebraMap, PolynomialForm.coordinateMap, MvPolynomial.aeval_X,
    Finset.filter_false_of_mem fun j _ ↦ by fin_cases j; decide, Finset.sum_empty, map_zero]
  rfl

omit [Algebra ℚ k] in
/-- The coordinate is one at the end of the interval. -/
theorem pullback_intervalForm_zero :
    ((polynomialForms k).map (SimplexCategory.δ (0 : Fin 2)).op).hom.toAlgHom intervalForm =
      (1 : ((polynomialForms k).obj (op ⦋0⦌)).obj.carrier) := by
  change PolynomialForm.pullback _ (algebraMap _ _ _) = _
  rw [PolynomialForm.pullback_algebraMap, PolynomialForm.coordinateMap, MvPolynomial.aeval_X,
    Finset.filter_true_of_mem fun j _ ↦ by fin_cases j; decide,
    PolynomialForm.sum_vertexCoordinate, map_one]
  rfl

/-- A map of semifree algebras with a retraction is invertible in their infinity-category once
a map into forms on the interval joins the idempotent to the identity. -/
theorem exists_invStruct_of_formsHomotopy (A B : (semifreeAlgebras k).Obj) (f : A.1 ⟶ B.1)
    (g : B.1 ⟶ A.1) (h : f ≫ g = 𝟙 A.1) (H : B.1 ⟶ (tensorForms B.1).obj (op ⦋1⦌))
    (h₁ : H ≫ (tensorForms B.1).map (SimplexCategory.δ (1 : Fin 2)).op =
      (g ≫ f) ≫ constants B.1 (op ⦋0⦌))
    (h₀ : H ≫ (tensorForms B.1).map (SimplexCategory.δ (0 : Fin 2)).op =
      𝟙 _ ≫ constants B.1 (op ⦋0⦌)) :
    ∃ e : SSet.Edge (X := DGAlgebra k)
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm A))
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm B)),
      e.edge = (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (homOfMap f : A ⟶ B)) ∧
        Nonempty e.InvStruct := by
  have hfg : (homOfMap f : A ⟶ B) ≫ (homOfMap g : B ⟶ A) = 𝟙 A :=
    (homOfMap_comp f g).symm.trans ((congrArg homOfMap h).trans homOfMap_id)
  let γ : (sHom B B) _⦋1⦌ := (mapsUnderFormsEquiv _ _ (op ⦋1⦌)).symm H
  have hγ : ∀ (j : Fin 2) (u : B.1 ⟶ B.1),
      H ≫ (tensorForms B.1).map (SimplexCategory.δ j).op = u ≫ constants _ (op ⦋0⦌) →
      (sHom B B).δ j γ = homEquiv' B B (homOfMap u) := fun j u hu ↦ by
    apply (mapsUnderFormsEquiv _ _ (op ⦋0⦌)).injective
    refine (mapsUnderFormsEquiv_map _ _).trans ?_
    rw [Equiv.apply_symm_apply, mapsUnderFormsEquiv_homOfMap]
    exact hu
  have e₁ := (hγ 1 _ h₁).trans (congrArg (homEquiv' B B) (homOfMap_comp g f))
  have e₀ := (hγ 0 _ h₀).trans (congrArg (homEquiv' B B) homOfMap_id)
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y ↦ kanComplex_mapsUnderForms Y.1 X.2
  obtain ⟨γ'⟩ := SSet.KanHomotopy.exists_edge_symm (SSet.Edge.mk γ e₁ e₀)
  exact CoherentNerve.exists_invStruct_of_homotopies (homOfMap f) (homOfMap g)
    ((sHom A A).σ 0 (homEquiv' A A (𝟙 A))) (SSet.δ_comp_σ_succ'_apply (by rfl) _)
    ((SSet.δ_comp_σ_self'_apply (by rfl) _).trans (congrArg _ hfg.symm))
    γ'.edge γ'.src_eq γ'.tgt_eq

namespace TrivialCells

variable (R : CommDGAlgCat.{u} k) {ι : Type u} (n : ι → ℕ)

/-- The cycles in degree `nᵢ`. -/
abbrev bottom : CellExtension R :=
  CellExtension.ofCycles R n 0 (fun _ ↦ zero_mem _) (fun _ ↦ map_zero _)

/-- The cycles that the upper cells bound are cycles. -/
theorem d_bottom_gen (i : ι) : (bottom R n).total.obj.d ((bottom R n).gen i) = 0 := by
  rw [CellExtension.ofCycles_d_gen, Pi.zero_apply, map_zero]

/-- The generators in degree `nᵢ + 1`, bounding the cycles. -/
abbrev top : CellExtension (bottom R n).total :=
  CellExtension.ofCycles (bottom R n).total (fun i ↦ n i + 1) (bottom R n).gen
    (fun i ↦ by
      have := (bottom R n).gen_mem i
      simpa using this)
    (d_bottom_gen R n)

/-- The extension by the pairs. -/
abbrev extension : CommDGAlgCat.{u} k :=
  (top R n).total

/-- The extension of a semifree algebra, as a semifree algebra. -/
abbrev extensionObj (R : (semifreeAlgebras k).Obj) {ι : Type u} (n : ι → ℕ) :
    (semifreeAlgebras k).Obj :=
  ⟨extension R.1 n, (top R.1 n).isSemifree_total ((bottom R.1 n).isSemifree_total R.2)⟩

/-- The inclusion. -/
abbrev incl : R ⟶ extension R n :=
  (bottom R n).incl ≫ (top R n).incl

variable {R n}

variable {S : CommDGAlgCat.{u} k} (g : R ⟶ S) (y : ι → S.obj.carrier)
  (hy : ∀ i, y i ∈ S.obj.deg ((n i : ℤ) + 1))

include hy in
omit [Algebra ℚ k] in
theorem d_value_mem (i : ι) : S.obj.d (y i) ∈ S.obj.deg (n i : ℤ) := by
  simpa using S.obj.d_mem (hy i)

include hy in
omit [Algebra ℚ k] in
theorem value_mem (i : ι) : y i ∈ S.obj.deg ((n i + 1 : ℕ) : ℤ) := by
  push_cast
  exact hy i

/-- The extension of a map to the lower generators, by the differentials of the given values. -/
def descBottom : (bottom R n).total ⟶ S :=
  CellExtension.liftCycles n 0 _ _ g (y := fun i ↦ S.obj.d (y i))
    (d_value_mem y hy)
    (fun i ↦ by rw [S.obj.d_d, Pi.zero_apply, map_zero])

theorem incl_descBottom : (bottom R n).incl ≫ descBottom g y hy = g :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
    (CellExtension.extend_coeff (E := bottom R n) g (d_value_mem y hy))))

theorem descBottom_gen (i : ι) :
    (descBottom g y hy).hom.toAlgHom ((bottom R n).gen i) = S.obj.d (y i) :=
  CellExtension.extend_gen (E := bottom R n) g (d_value_mem y hy) i

/-- The extension of a map with given values on the upper generators. -/
def desc : extension R n ⟶ S :=
  CellExtension.liftCycles (fun i ↦ n i + 1) (bottom R n).gen _ _ (descBottom g y hy)
    (y := y) (value_mem y hy) (fun i ↦ (descBottom_gen g y hy i).symm)

theorem top_incl_desc : (top R n).incl ≫ desc g y hy = descBottom g y hy :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
    (CellExtension.extend_coeff (E := top R n) (descBottom g y hy) (value_mem y hy))))

/-- The extension of a map extends it. -/
theorem incl_desc : incl R n ≫ desc g y hy = g := by
  rw [Category.assoc, top_incl_desc, incl_descBottom]

/-- The values of the extension of a map on the upper generators. -/
theorem desc_gen (i : ι) : (desc g y hy).hom.toAlgHom ((top R n).gen i) = y i :=
  CellExtension.extend_gen (E := top R n) (descBottom g y hy) (value_mem y hy) i

/-- Maps out of the extension are known on `R` and on the upper generators. -/
theorem hom_ext {F F' : extension R n ⟶ S} (h₁ : incl R n ≫ F = incl R n ≫ F')
    (h₂ : ∀ i, F.hom.toAlgHom ((top R n).gen i) = F'.hom.toAlgHom ((top R n).gen i)) :
    F = F' := by
  refine CellExtension.hom_ext (E := top R n) (CellExtension.hom_ext (E := bottom R n) ?_
    fun i ↦ ?_) h₂
  · rw [← Category.assoc, h₁, Category.assoc]
  · have key : ∀ G : extension R n ⟶ S,
        (((top R n).incl ≫ G).hom.toAlgHom ((bottom R n).gen i)) =
          S.obj.d (G.hom.toAlgHom ((top R n).gen i)) := fun G ↦ by
      rw [← G.hom.map_d, CellExtension.ofCycles_d_gen]
      rfl
    rw [key, key, h₂]

variable (R n)

/-- The map that kills the generators. -/
abbrev retraction : extension R n ⟶ R :=
  desc (𝟙 R) (fun _ ↦ 0) (fun _ ↦ zero_mem _)

/-- The homotopy that scales the generators by the coordinate of the interval. -/
def homotopy : (extension R n) ⟶ (tensorForms (extension R n)).obj (op ⦋1⦌) :=
  desc (incl R n ≫ constants (extension R n) (op ⦋1⦌))
    (fun i ↦ CommDGAlgCat.tm ((top R n).gen i) (intervalForm (k := k)))
    (fun i ↦ by
      have := CommDGAlgCat.tm_mem ((top R n).gen_mem i) (intervalForm_mem (k := k))
      push_cast at this
      rw [add_zero] at this
      exact this)

/-- The homotopy starts at the composite through `R`. -/
theorem homotopy_δ_one :
    homotopy R n ≫ (tensorForms (extension R n)).map (SimplexCategory.δ (1 : Fin 2)).op =
      (retraction R n ≫ incl R n) ≫ constants (extension R n) (op ⦋0⦌) := by
  refine hom_ext ((Category.assoc _ _ _).symm.trans ?_) fun i ↦ ?_
  · refine (congrArg (· ≫ _) (incl_desc _ _ _)).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg _ (constants_map _))).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ incl R n) (incl_desc (𝟙 R) _ _)).trans (Category.id_comp _))))).symm
  · refine (congrArg ((tensorForms (extension R n)).map _).hom.toAlgHom
      (desc_gen _ _ _ i)).trans ?_
    refine Eq.trans ?_ ((congrArg (incl R n ≫ constants _ (op ⦋0⦌)).hom.toAlgHom
      (desc_gen (𝟙 R) _ _ i)).trans (map_zero _)).symm
    change CommDGAlgCat.tm ((top R n).gen i)
      (((polynomialForms k).map _).hom.toAlgHom intervalForm) = _
    rw [pullback_intervalForm_one]
    exact CommDGAlgCat.tm_zero _

/-- The homotopy ends at the identity. -/
theorem homotopy_δ_zero :
    homotopy R n ≫ (tensorForms (extension R n)).map (SimplexCategory.δ (0 : Fin 2)).op =
      𝟙 _ ≫ constants (extension R n) (op ⦋0⦌) := by
  rw [Category.id_comp]
  refine hom_ext ((Category.assoc _ _ _).symm.trans ?_) fun i ↦ ?_
  · refine (congrArg (· ≫ _) (incl_desc _ _ _)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg _ (constants_map _))
  · refine (congrArg ((tensorForms (extension R n)).map _).hom.toAlgHom
      (desc_gen _ _ _ i)).trans ?_
    change CommDGAlgCat.tm ((top R n).gen i)
      (((polynomialForms k).map _).hom.toAlgHom intervalForm) = _
    rw [pullback_intervalForm_zero]
    rfl

/-- **The inclusion is invertible** in the infinity-category of semifree algebras. -/
theorem exists_invStruct (R : (semifreeAlgebras k).Obj) {ι : Type u} (n : ι → ℕ) :
    ∃ e : SSet.Edge (X := DGAlgebra k)
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm R))
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm (extensionObj R n))),
      e.edge = (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (homOfMap (incl R.1 n) : R ⟶ extensionObj R n)) ∧
        Nonempty e.InvStruct :=
  exists_invStruct_of_formsHomotopy R (extensionObj R n) (incl R.1 n) (retraction R.1 n)
    (incl_desc _ _ _) (homotopy R.1 n) (homotopy_δ_one R.1 n) (homotopy_δ_zero R.1 n)

end TrivialCells

/-- **Surjectivity in positive degrees up to equivalence.** Every map out of a semifree algebra
factors through an extension of it by contractible pairs of cells as a map that is surjective in
positive degrees. -/
theorem exists_positive_surjective_replacement (R : (semifreeAlgebras k).Obj)
    {S : CommDGAlgCat.{u} k} (g : R.1 ⟶ S) :
    ∃ (ι : Type u) (n : ι → ℕ) (φ : TrivialCells.extension R.1 n ⟶ S),
      TrivialCells.incl R.1 n ≫ φ = g ∧
        ∀ (m : ℕ), ∀ s ∈ S.obj.deg ((m : ℤ) + 1),
          ∃ r ∈ (TrivialCells.extension R.1 n).obj.deg ((m : ℤ) + 1), φ.hom.toAlgHom r = s := by
  let n : (Σ m : ℕ, S.obj.deg ((m : ℤ) + 1)) → ℕ := fun p ↦ p.1
  refine ⟨_, n, TrivialCells.desc g (fun p ↦ p.2.1) (fun p ↦ p.2.2), TrivialCells.incl_desc _ _ _,
    fun m s hs ↦ ⟨(TrivialCells.top R.1 n).gen ⟨m, s, hs⟩, ?_, TrivialCells.desc_gen _ _ _ _⟩⟩
  have := (TrivialCells.top R.1 n).gen_mem ⟨m, s, hs⟩
  simpa [n] using this

end DerivedGeometry

end
