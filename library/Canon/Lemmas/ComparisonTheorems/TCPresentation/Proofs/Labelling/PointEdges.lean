/-
Edges of spaces of algebras from homotopies.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LevelEdges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.PointValues
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.NerveExt

/-!
# Edges of spaces of algebras from homotopies

A homotopy between the values of two points, by equivalences over identities, is the value of an
edge.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.partValue`: the value of a point of a part of the space of algebras.
* `ComparisonTheorems.TCPresentation.pointValue_comp_proj`: the values of points lie over the base.
* `ComparisonTheorems.TCPresentation.exists_edge_of_homotopy`: the edge of a homotopy.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink

namespace ComparisonTheorems.TCPresentation

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  (hι : IsAlgRowsEmbedding π ι) {i : T ⟶ Y} (hi : ∀ K, IsComponentInclusion ((i.app (1 : ℕ)).app K))
  {K : Fin (n + 1 + m) → SimplexCategory}

/-- The value of a point of a part of the space of algebras. -/
noncomputable abbrev partValue (ι : Y ⟶ rowsAmbient 𝒱 n) (i : T ⟶ Y)
    (y : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    chainDomain n m K ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) :=
  pointValue (((i ≫ ι).app (1 : ℕ)).app (op K) |>.app _ y)

/-- The ends of a homotopy. -/
theorem whiskerLeft_δ_comp {C D : SSet.{u}} (h : C ⊗ Δ[1] ⟶ D) :
    C ◁ stdSimplex.δ 1 ≫ h = fst _ _ ≫ ι₀ ≫ h ∧ C ◁ stdSimplex.δ 0 ≫ h = fst _ _ ≫ ι₁ ≫ h := by
  constructor
  · rw [← Category.assoc (fst _ _)]
    refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const,
        stdSimplex.δ_one_eq_const, comp_const]
  · rw [← Category.assoc (fst _ _)]
    refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · rw [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const,
        stdSimplex.δ_zero_eq_const, comp_const]

/-- A homotopy with ends over a map to a nerve and degenerate components lies over this map. -/
theorem homotopy_comp_eq_fst {C V : SSet.{u}} {D : Type u} [Category.{0} D] {h : C ⊗ Δ[1] ⟶ V}
    {p : V ⟶ nerve D} {b : C ⟶ nerve D} (h₀ : (ι₀ ≫ h) ≫ p = b) (h₁ : (ι₁ ≫ h) ≫ p = b)
    (hb : ∀ x : C _⦋0⦌, p.app _ (h.app _ (C.σ 0 x, stdSimplex.objMk₁ 1)) =
      (nerve D).σ 0 (b.app _ x)) : h ≫ p = fst _ _ ≫ b :=
  FieldTheoryResults.DefectTriple.nerve_cylinder_hom_ext ((Category.assoc _ _ _).symm.trans h₀)
    ((Category.assoc _ _ _).symm.trans h₁)
    fun x => (hb x).trans (SSet.σ_naturality_apply b 0 x).symm

/-- The value of a point as a family over the point. -/
theorem levelValue_yonedaEquiv_symm (y : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    levelValue (SSet.yonedaEquiv.symm y ≫ (i.app (1 : ℕ)).app (op K) ≫ (ι.app (1 : ℕ)).app (op K)) =
      fst _ _ ≫ partValue ι i y := by
  have h : SSet.yonedaEquiv.symm y = SSet.const y := by
    rw [Equiv.symm_apply_eq]
    exact (const_app_vertex (X := Δ[0]) y (stdSimplex.objEquiv.symm (𝟙 _))).symm
  rw [h]
  exact (congrArg levelValue (const_comp _ _)).trans (levelValue_const _)

section

include hπ hι

/-- The values of points lie over the base. -/
theorem pointValue_comp_proj (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    pointValue (((ι.app (1 : ℕ)).app (op K)).app _ y) ≫ π.app _ =
      fst _ _ ≫ valueBase (1 : ℕ) _ := by
  have h := levelValue_comp_proj hπ hι (SSet.const y : Δ[0] ⟶ _)
  rw [const_comp, levelValue_const, Category.assoc] at h
  have h' := congrArg (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
  simpa only [lift_fst_assoc, Category.id_comp] using h'

end

include hπ hι hi

/-- A homotopy by equivalences over identities between the values of two points is the value of an
edge between them. -/
theorem exists_edge_of_homotopy {y y' : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {h : chainDomain n m K ⊗ Δ[1] ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))}
    (h₀ : ι₀ ≫ h = partValue ι i y) (h₁ : ι₁ ≫ h = partValue ι i y')
    (hb : ∀ x : (chainDomain n m K) _⦋0⦌, (π.app _).app _ (h.app _
      ((chainDomain n m K).σ 0 x, stdSimplex.objMk₁ 1)) =
        NFin.{u}.σ 0 ((π.app _).app _ ((partValue ι i y).app _ x)))
    (he : ∀ x : (chainDomain n m K) _⦋0⦌, IsEquivalenceEdge_o
      (Edge.mk' (h.app _ ((chainDomain n m K).σ 0 x, stdSimplex.objMk₁ 1)))) :
    ∃ e : Edge y y', ∀ {K' : Fin (n + 1 + m) → SimplexCategory} (w : K' ⟶ K)
        [IsIso ((dropFunctor (n + 1) m).map w)]
        (v : chainDomain n m K' ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))),
        ((T.obj (1 : ℕ)).map w.op).app _ y = ((T.obj (1 : ℕ)).map w.op).app _ y' →
          chainDomainMap w ▷ Δ[1] ≫ h = fst _ _ ≫ v →
            SSet.yonedaEquiv.symm e.edge ≫ (T.obj (1 : ℕ)).map w.op =
              SSet.const (((T.obj (1 : ℕ)).map w.op).app _ y) := by
  have hy : ∀ y, partValue ι i (K := K) y ≫ π.app _ = fst _ _ ≫ valueBase (1 : ℕ) _ :=
    fun y => pointValue_comp_proj hπ hι (((i.app (1 : ℕ)).app (op K)).app _ y)
  have h₁' : stdSimplex.objMk₁.{u} (n := 1) 1 = stdSimplex.objEquiv.symm (𝟙 _) := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨e, -, he⟩ := exists_edge_levelValue hπ hι hi (y := y) (y' := y') (h := h)
    ((whiskerLeft_δ_comp h).1.trans ((congrArg (fst _ _ ≫ ·) h₀).trans
      (levelValue_yonedaEquiv_symm y).symm))
    ((whiskerLeft_δ_comp h).2.trans ((congrArg (fst _ _ ≫ ·) h₁).trans
      (levelValue_yonedaEquiv_symm y').symm))
    (homotopy_comp_eq_fst ((congrArg (· ≫ π.app _) h₀).trans (hy y))
      ((congrArg (· ≫ π.app _) h₁).trans (hy y')) fun x => (hb x).trans
        (congrArg (fun φ => NFin.{u}.σ 0 (φ.app _ x)) (hy y)))
    fun x => h₁' ▸ he x
  exact ⟨e, he⟩

end ComparisonTheorems.TCPresentation
