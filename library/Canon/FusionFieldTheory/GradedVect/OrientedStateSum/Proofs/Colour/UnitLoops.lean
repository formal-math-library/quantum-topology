/-
Connected loops give null homotopic loops; the loops of the 1-morphisms of vector spaces.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.VectDoubleLoops
import Canon.FusionFieldTheory.Proofs.Powers.ColourSequence

/-!
# The target of whiskering is simply connected

Whiskering by a fibre functor lands in the endomorphisms of vector spaces, whose space is simply
connected at the identity.

* `FusionFieldTheory.Colour.exists_triangle_of_loopsConnected`: connected loops bound triangles.
* `FusionFieldTheory.Colour.exists_triangle_unit`: the statement at vector spaces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat TensorCat

noncomputable section

namespace FusionFieldTheory.Colour

/-- If the loops at a vertex are connected, every loop there is null homotopic. -/
theorem exists_triangle_of_loopsConnected {T : SSet.{0}} [SSet.KanComplex T] {t : T _⦋0⦌}
    (hL : Converse.LoopsConnected T t) (P : Δ[1] ⟶ T)
    (hP : ∀ i, intervalVertex i ≫ P = SSet.const t) :
    ∃ u : Δ[2] ⟶ T, SSet.stdSimplex.δ 2 ≫ u = P ∧ SSet.stdSimplex.δ 0 ≫ u = SSet.const t ∧
      SSet.stdSimplex.δ 1 ≫ u = SSet.const t := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (loopsAt t) := kanComplex_hoPullback _ _
  refine exists_triangle_of_pathArrow_eq_id P hP ?_
  have h : ∀ i, pathSpace.incl Δ[0] i ≫ fst Δ[1] Δ[0] ≫ P = SSet.const t := fun i => by
    rw [← Category.assoc]
    exact (congrArg (· ≫ P) (show pathSpace.incl Δ[0] i ≫ fst Δ[1] Δ[0] = intervalVertex i by
      simp [pathSpace.incl, intervalVertex])).trans (hP i)
  let v : Δ[0] ⟶ loopsAt t := familyOfLoops t (fst Δ[1] Δ[0] ≫ P) h
  have : Subsingleton (SSet.π₀ (loopsAt t)) := hL
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _
    (Subsingleton.elim (SSet.π₀.mk (SSet.yonedaEquiv v)) (SSet.π₀.mk (constantLoop t)))
  let E : Δ[1] ⟶ loopsAt t := SSet.yonedaEquiv.symm e.edge
  have hE₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ E = v := by
    refine SSet.yonedaEquiv.injective ?_
    rw [← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      Equiv.apply_symm_apply]
  have hE₁ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ E =
      SSet.const (constantLoop t) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  let H := uncurry (E ≫ hoPullback.path _ _)
  have side : ∀ (i : Fin 2) (w : Δ[0] ⟶ loopsAt t),
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ E = w →
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H =
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          uncurry (w ≫ hoPullback.path _ _) := fun i w hw => by
    rw [← hw, Category.assoc, uncurry_natural_left, ← Category.assoc]
    simp [H, SSet.comp_const]
  refine (pathArrow_eq_of_square (z := t) (P := P) (Q := SSet.const t) H ?_ ?_ fun i => ?_).trans
    (pathArrow_const _)
  · rw [side 0 v hE₀]
    change _ ≫ uncurry (familyOfLoops t _ h ≫ _) = P
    rw [← Category.id_comp (familyOfLoops t _ h), uncurry_familyOfLoops]
    simp
  · rw [side 1 _ hE₁, uncurry_const_constantLoop, SSet.comp_const]
  · change pathSpace.incl Δ[1] i ≫ H = _
    fin_cases i
    · exact (pathSpace.comp_ev _ _).symm.trans ((Category.assoc _ _ _).trans
        (((congrArg (E ≫ ·) (hoPullback.condition₀ _ _).symm)).trans (by simp [SSet.comp_const])))
    · exact (pathSpace.comp_ev _ _).symm.trans ((Category.assoc _ _ _).trans
        (((congrArg (E ≫ ·) (hoPullback.condition₁ _ _).symm)).trans (by simp [SSet.comp_const])))

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- Every loop of 1-morphisms of vector spaces at a vertex equivalent to the identity is null
homotopic. -/
theorem exists_triangle_unit
    [SSet.KanComplex (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
      (P.obj (FinTensorCat.vect k))).core]
    {t : (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
      (P.obj (FinTensorCat.vect k))).Obj}
    (ht : IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
      (P.obj (FinTensorCat.vect k))) t (P.one (FinBimodCat.regular (FinTensorCat.vect k))))
    (Q : Δ[1] ⟶ (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
      (P.obj (FinTensorCat.vect k))).core) (hQ : ∀ i, intervalVertex i ≫ Q = SSet.const t) :
    ∃ u : Δ[2] ⟶ (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
        (P.obj (FinTensorCat.vect k))).core,
      SSet.stdSimplex.δ 2 ≫ u = Q ∧ SSet.stdSimplex.δ 0 ≫ u = SSet.const t ∧
      SSet.stdSimplex.δ 1 ≫ u = SSet.const t := by
  have hH := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k)
  refine exists_triangle_of_loopsConnected (Converse.LoopsConnected.congr ?_
    (Converse.loopsConnected_idHom_vect P)) Q hQ
  exact ((isEquivalentObj_iff_of_isCompleteNFoldSegal hH _ _).1
    (P.one_regular _)).symm.trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hH _ _).1 ht).symm

end FusionFieldTheory.Colour
