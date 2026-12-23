import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Limits.Presheaf

/-!
# Chains of simplicial sets and the spaces of complexes

The chains `C_*(X)` of a simplicial set `X` with integer coefficients, as a cochain complex in
degrees `≤ 0`, have a right adjoint: the `m`-simplices of the simplicial set of a complex `I` are
the maps of complexes from `C_*(Δ^m)` to `I`.  Maps of simplicial sets to it are homotopic exactly
when the corresponding maps of complexes are.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.chains`, `ComplementaryLemmas.EilenbergMacLane.space`,
  `ComplementaryLemmas.EilenbergMacLane.adj`: the two functors and their adjunction.
* `ComplementaryLemmas.EilenbergMacLane.nonempty_homotopy_iff`: the comparison of homotopies.
-/

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- The integers are a projective abelian group. -/
instance projective_int : Projective (AddCommGrpCat.of ℤ) where
  factors {E X} f e he := by
    obtain ⟨x, hx⟩ := (AddCommGrpCat.epi_iff_surjective e).1 he (f (1 : ℤ))
    refine ⟨AddCommGrpCat.ofHom (zmultiplesHom E x), ?_⟩
    ext
    simpa using hx

/-- The chains of a simplicial set are projective in every degree. -/
instance (X : SSet.{0}) (n : ℕ) : Projective ((X.chainComplex (AddCommGrpCat.of ℤ)).X n) :=
  inferInstanceAs (Projective (∐ fun _ : X _⦋n⦌ => AddCommGrpCat.of ℤ))

/-- The chains of simplicial sets with integer coefficients, as cochain complexes in degrees
`≤ 0`. -/
def chains : SSet.{0} ⥤ CochainComplex AddCommGrpCat.{0} ℤ :=
  (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ) ⋙
    ComplexShape.embeddingDownNat.extendFunctor AddCommGrpCat.{0}

/-- Maps from the chains of a simplicial set to an acyclic complex are nullhomotopic. -/
instance (X : SSet.{0}) : (chains.obj X).IsKProjective :=
  inferInstanceAs (CochainComplex.IsKProjective
    ((X.chainComplex (AddCommGrpCat.of ℤ)).extend ComplexShape.embeddingDownNat))

/-! ### The adjunction -/

/-- The extended complex in degree `-n` is the complex in degree `n`. -/
def extendEvalIso (n : ℕ) (i : ℤ) (h : ComplexShape.embeddingDownNat.f n = i) :
    ComplexShape.embeddingDownNat.extendFunctor AddCommGrpCat.{0} ⋙
        HomologicalComplex.eval AddCommGrpCat.{0} (.up ℤ) i ≅
      HomologicalComplex.eval AddCommGrpCat.{0} (.down ℕ) n :=
  NatIso.ofComponents (fun K => K.extendXIso _ h) fun {K L} f =>
    (congrArg (· ≫ (L.extendXIso _ h).hom) (HomologicalComplex.extendMap_f f _ h)).trans
      (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl)

/-- Chains in one degree preserve colimits, so chains do. -/
instance : PreservesColimitsOfSize.{0, 0}
    ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)) where
  preservesColimitsOfShape {J _} :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n =>
      inferInstanceAs (PreservesColimitsOfShape J
        ((evaluation _ _).obj (Opposite.op ⦋n⦌) ⋙ sigmaConst.obj (AddCommGrpCat.of ℤ)))

/-- Extending complexes by zero preserves colimits. -/
instance : PreservesColimitsOfSize.{0, 0}
    (ComplexShape.embeddingDownNat.extendFunctor AddCommGrpCat.{0}) where
  preservesColimitsOfShape {J _} :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i => by
      by_cases h : ∃ n, ComplexShape.embeddingDownNat.f n = i
      · obtain ⟨n, h⟩ := h
        exact preservesColimitsOfShape_of_natIso (extendEvalIso n i h).symm
      · refine Functor.preservesColimitsOfShape_of_isZero _ ?_ _
        rw [Functor.isZero_iff]
        exact fun K => K.isZero_extend_X _ _ (not_exists.1 h)

/-- Chains preserve colimits. -/
instance : PreservesColimitsOfSize.{0, 0} chains :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0} (_ ⋙ _))

/-- The simplicial set of a complex `I`: its `m`-simplices are the maps from the chains of the
`m`-simplex to `I`. -/
def space : CochainComplex AddCommGrpCat.{0} ℤ ⥤ SSet.{0} :=
  Presheaf.restrictedULiftYoneda.{0} (SSet.stdSimplex ⋙ chains)

/-- Maps from `X` to the simplicial set of `I` are the maps from the chains of `X` to `I`. -/
def adj : chains ⊣ space :=
  haveI := Presheaf.isLeftKanExtension_of_preservesColimits.{0} chains
    (Iso.refl (SSet.stdSimplex ⋙ chains))
  Presheaf.uliftYonedaAdjunction.{0} chains (Iso.refl (SSet.stdSimplex ⋙ chains)).hom

/-! ### Homotopies -/

open Classical in
/-- The part of a chain of `X × Δ¹` that lies over the end `1`. -/
def endPart (X : SSet.{0}) (n : ℕ) :
    ((X ⊗ Δ[1]).chainComplex (AddCommGrpCat.of ℤ)).X n ⟶
      (X.chainComplex (AddCommGrpCat.of ℤ)).X n :=
  Sigma.desc fun p => if ∀ k, p.2 k = 1 then X.ιChainComplex p.1 else 0

/-- The chains at the end `0` have no part over the end `1`. -/
theorem chainComplexMap_ι₀_endPart (X : SSet.{0}) (n : ℕ) :
    (SSet.chainComplexMap (SSet.ι₀ (X := X)) (AddCommGrpCat.of ℤ)).f n ≫ endPart X n = 0 := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, comp_zero]
  refine (Sigma.ι_desc _ _).trans (if_neg fun h => ?_)
  exact absurd (h 0) (by simp)

/-- The chains at the end `1` are their own part over the end `1`. -/
theorem chainComplexMap_ι₁_endPart (X : SSet.{0}) (n : ℕ) :
    (SSet.chainComplexMap (SSet.ι₁ (X := X)) (AddCommGrpCat.of ℤ)).f n ≫ endPart X n = 𝟙 _ := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, Category.comp_id]
  exact (Sigma.ι_desc _ _).trans (if_pos fun k => by simp)

section Extend

variable {ι ι' : Type} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  {K L M : HomologicalComplex AddCommGrpCat.{0} c}

/-- A family of maps, extended by zero to the extended complexes. -/
def extendFamily (r : ∀ i, K.X i ⟶ L.X i) (i' : ι') : (K.extend e).X i' ⟶ (L.extend e).X i' :=
  open Classical in
  if h : ∃ i, e.f i = i' then
    (K.extendXIso e h.choose_spec).hom ≫ r h.choose ≫ (L.extendXIso e h.choose_spec).inv
  else 0

/-- Extending by zero is compatible with composition with a map of complexes. -/
theorem extendMap_extendFamily (a : K ⟶ L) (r : ∀ i, L.X i ⟶ M.X i) (i' : ι') :
    (HomologicalComplex.extendMap a e).f i' ≫ extendFamily e r i' =
      extendFamily e (fun i => a.f i ≫ r i) i' := by
  by_cases h : ∃ i, e.f i = i'
  · rw [extendFamily, extendFamily, dif_pos h, dif_pos h,
      HomologicalComplex.extendMap_f _ _ h.choose_spec]
    simp
  · exact (K.isZero_extend_X _ _ (not_exists.1 h)).eq_of_src _ _

/-- The family of zero maps is extended to zero. -/
theorem extendFamily_zero (i' : ι') : extendFamily e (fun i => (0 : K.X i ⟶ L.X i)) i' = 0 := by
  unfold extendFamily
  split_ifs <;> simp

/-- The family of identities is extended to the identities. -/
theorem extendFamily_id (i' : ι') : extendFamily e (fun i => 𝟙 (K.X i)) i' = 𝟙 _ := by
  by_cases h : ∃ i, e.f i = i'
  · rw [extendFamily, dif_pos h]
    simp
  · exact (K.isZero_extend_X _ _ (not_exists.1 h)).eq_of_src _ _

end Extend

/-- The part over the end `1`, for the complexes in degrees `≤ 0`. -/
def endPartExtend (X : SSet.{0}) (i : ℤ) :
    (chains.obj (X ⊗ Δ[1])).X i ⟶ (chains.obj X).X i :=
  extendFamily ComplexShape.embeddingDownNat (endPart X) i

/-- The chains at the end `0` have no part over the end `1`. -/
theorem map_ι₀_endPartExtend (X : SSet.{0}) (i : ℤ) :
    (chains.map (SSet.ι₀ (X := X))).f i ≫ endPartExtend X i = 0 := by
  refine (extendMap_extendFamily _ _ _ i).trans (Eq.trans ?_ (extendFamily_zero _ i))
  exact congrArg (extendFamily _ · i) (funext (chainComplexMap_ι₀_endPart X))

/-- The chains at the end `1` are their own part over the end `1`. -/
theorem map_ι₁_endPartExtend (X : SSet.{0}) (i : ℤ) :
    (chains.map (SSet.ι₁ (X := X))).f i ≫ endPartExtend X i = 𝟙 _ := by
  refine (extendMap_extendFamily _ _ _ i).trans (Eq.trans ?_ (extendFamily_id _ i))
  exact congrArg (extendFamily _ · i) (funext (chainComplexMap_ι₁_endPart X))

variable {X : SSet.{0}} {I : CochainComplex AddCommGrpCat.{0} ℤ}

/-- A homotopy between two maps of complexes out of the chains of `X` gives a map out of the chains
of `X × Δ¹` that restricts to them at the two ends. -/
theorem exists_extension_of_homotopy {f g : chains.obj X ⟶ I} (h : Homotopy f g) :
    ∃ F : chains.obj (X ⊗ Δ[1]) ⟶ I, chains.map SSet.ι₀ ≫ F = f ∧ chains.map SSet.ι₁ ≫ F = g := by
  let N : chains.obj (X ⊗ Δ[1]) ⟶ I :=
    Homotopy.nullHomotopicMap fun i j => endPartExtend X i ≫ h.hom i j
  have h₀ : chains.map SSet.ι₀ ≫ N = 0 := by
    refine (Homotopy.comp_nullHomotopicMap _ _).trans ?_
    have : (fun i j => (chains.map (SSet.ι₀ (X := X))).f i ≫ endPartExtend X i ≫ h.hom i j) =
        0 := by
      funext i j
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h.hom i j) (map_ι₀_endPartExtend X i)).trans zero_comp)
    rw [this]
    ext i : 1
    simp [Homotopy.nullHomotopicMap]
  have h₁ : chains.map SSet.ι₁ ≫ N = f - g := by
    refine (Homotopy.comp_nullHomotopicMap _ _).trans ?_
    have : (fun i j => (chains.map (SSet.ι₁ (X := X))).f i ≫ endPartExtend X i ≫ h.hom i j) =
        fun i j => h.hom i j := by
      funext i j
      rw [← Category.assoc, map_ι₁_endPartExtend, Category.id_comp]
    rw [this]
    ext i : 1
    simp [Homotopy.nullHomotopicMap, h.comm i]
  refine ⟨chains.map (fst X Δ[1]) ≫ f - N, ?_, ?_⟩
  · rw [Preadditive.comp_sub, h₀, sub_zero, ← Category.assoc, ← chains.map_comp, SSet.ι₀_fst,
      chains.map_id, Category.id_comp]
  · rw [Preadditive.comp_sub, h₁, ← Category.assoc, ← chains.map_comp, SSet.ι₁_fst,
      chains.map_id, Category.id_comp, sub_sub_cancel]

/-- Maps to the simplicial set of a complex are homotopic exactly when the corresponding maps of
complexes are. -/
theorem nonempty_homotopy_iff (f g : chains.obj X ⟶ I) :
    Nonempty (SSet.Homotopy (adj.homEquiv X I f) (adj.homEquiv X I g)) ↔
      Nonempty (Homotopy f g) := by
  refine ⟨fun ⟨H⟩ => ?_, fun ⟨h⟩ => ?_⟩
  · have h := ((H.chainComplexMap (AddCommGrpCat.of ℤ)).extend
      ComplexShape.embeddingDownNat).compRight (adj.counit.app I)
    refine ⟨(Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq ?_))⟩
    · exact ((adj.homEquiv_counit (g := adj.homEquiv X I f)).symm.trans
        ((adj.homEquiv X I).symm_apply_apply f)).symm
    · exact (adj.homEquiv_counit (g := adj.homEquiv X I g)).symm.trans
        ((adj.homEquiv X I).symm_apply_apply g)
  · obtain ⟨F, h₀, h₁⟩ := exists_extension_of_homotopy h
    refine ⟨{ h := adj.homEquiv _ _ F, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    · exact (adj.homEquiv_naturality_left _ _).symm.trans (congrArg (adj.homEquiv X I) h₀)
    · exact (adj.homEquiv_naturality_left _ _).symm.trans (congrArg (adj.homEquiv X I) h₁)
    · ext m ⟨⟨_, hx⟩, _⟩
      exact hx.elim

end ComplementaryLemmas.EilenbergMacLane
