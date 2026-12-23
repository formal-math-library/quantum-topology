import Canon.AlgebraicGeometry.Spectral.EllipticCurve
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ZeroFunctors
import Canon.Lemmas.ComplementaryLemmas.Spectral.EllipticExample
import Canon.Lemmas.ComplementaryLemmas.Spectral.ReducedAlgebras
import Canon.Lemmas.ComplementaryLemmas.Spectral.SchemeFromSpaces
import Canon.Lemmas.ComplementaryLemmas.Spectral.StrictAbelianSchemes
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ZeroMaps
import Canon.Lemmas.ComplementaryLemmas.Spectral.SchemesOver
import Canon.Lemmas.ComplementaryLemmas.Spectral.VarietyMorphisms
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SimplicialCategory

namespace AlgebraicGeometry.Spectral.EllipticStacksOver

/-- The vertex `i` of the edge `Δ¹ ⟶ M` of a point `W` of `M^{Δ¹}` is `W` evaluated at
`i`. -/
private lemma const_comp_homOfVertex {M : SSet.{u + 1}}
    (W : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj M) (i : Fin 2) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      SSet.homOfVertex (SSet.yonedaEquiv W) =
      W ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app M := by
  have h1 : W ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (Δ[1] ◁ W) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2 : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd]
      exact SSet.stdSimplex.ext₀
  rw [← Category.assoc W, h1, SSet.homOfVertex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_eq,
    ← Category.assoc, h2, Category.assoc]

/-- The source and target of the edge of a vertex of a mapping space. -/
private lemma homSpace_edge_faces {M : SSet.{u + 1}} {x y : M _⦋0⦌} (v : (M.homSpace x y) _⦋0⦌) :
    M.δ 1 (SSet.yonedaEquiv (SSet.homOfVertex
      ((pullback.fst _ _ : M.homSpace x y ⟶ (ihom Δ[1]).obj M).app _ v))) = x ∧
    M.δ 0 (SSet.yonedaEquiv (SSet.homOfVertex
      ((pullback.fst _ _ : M.homSpace x y ⟶ (ihom Δ[1]).obj M).app _ v))) = y := by
  unfold SSet.homSpace at v
  let f0 : (ihom Δ[1]).obj M ⟶ M ⊗ M :=
    lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app M)
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app M)
  let g0 : (Δ[0] : SSet.{u + 1}) ⟶ M ⊗ M := lift (SSet.const x) (SSet.const y)
  let V : (Δ[0] : SSet.{u + 1}) ⟶ pullback f0 g0 := SSet.yonedaEquiv.symm v
  have hV : (pullback.fst f0 g0).app _ v = SSet.yonedaEquiv (V ≫ pullback.fst f0 g0) :=
    (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv v)).symm.trans
      (SSet.yonedaEquiv_comp _ _).symm
  have hS : V ≫ pullback.snd f0 g0 = 𝟙 _ := SSet.stdSimplex.ext₀
  have hc : (V ≫ pullback.fst f0 g0) ≫ f0 = g0 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hS, Category.id_comp]
  constructor
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      SSet.stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_symm_zero]
    erw [hV]
    rw [const_comp_homOfVertex]
    simpa only [f0, g0, Category.assoc, lift_fst] using hc =≫ fst _ _
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      SSet.stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_symm_zero]
    erw [hV]
    rw [const_comp_homOfVertex]
    simpa only [f0, g0, Category.assoc, lift_snd] using hc =≫ snd _ _

/-- The edge of the point `curry (fst ≫ f)` of `M^{Δ¹}` is `f`. -/
private lemma homOfVertex_yonedaEquiv_curry {M : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ M) :
    SSet.homOfVertex (SSet.yonedaEquiv
      (curry (fst _ _ ≫ f) : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj M)) = f := by
  rw [SSet.homOfVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Every edge `x ⟶ y` is the edge of a vertex of the mapping space `Hom_M(x, y)`. -/
private lemma exists_homSpace_edge_eq {M : SSet.{u + 1}} {x y : M _⦋0⦌} (e : SSet.Edge x y) :
    ∃ v : (M.homSpace x y) _⦋0⦌, SSet.yonedaEquiv (SSet.homOfVertex
      ((pullback.fst _ _ : M.homSpace x y ⟶ (ihom Δ[1]).obj M).app _ v)) = e.edge := by
  let f0 : (ihom Δ[1]).obj M ⟶ M ⊗ M :=
    lift (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app M)
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app M)
  let g0 : (Δ[0] : SSet.{u + 1}) ⟶ M ⊗ M := lift (SSet.const x) (SSet.const y)
  let f : (Δ[1] : SSet.{u + 1}) ⟶ M := SSet.yonedaEquiv.symm e.edge
  let W : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj M := curry (fst _ _ ≫ f)
  have hW : SSet.homOfVertex (SSet.yonedaEquiv W) = f := homOfVertex_yonedaEquiv_curry f
  have key (i : Fin 2) :
      W ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app M =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ f := by
    rw [← const_comp_homOfVertex, hW]
  have h0 : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ f = SSet.const x := by
    rw [← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      SSet.yonedaEquiv_symm_zero]
  have h1 : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ f = SSet.const y := by
    rw [← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      SSet.yonedaEquiv_symm_zero]
  let L : (Δ[0] : SSet.{u + 1}) ⟶ pullback f0 g0 := pullback.lift W (𝟙 _) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [f0, g0, Category.assoc, lift_fst, Category.id_comp]
      rw [key, h0]
    · simp only [f0, g0, Category.assoc, lift_snd, Category.id_comp]
      rw [key, h1])
  refine ⟨SSet.yonedaEquiv L, ?_⟩
  have hL : (pullback.fst f0 g0).app _ (SSet.yonedaEquiv L) = SSet.yonedaEquiv W := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  erw [hL]
  rw [hW]
  exact Equiv.apply_symm_apply _ _

open SSet in
/-- Restricting a curried map along `f` (as in `Canon.CategoryTheory.Monoidal.Hochschild`).
-/
private theorem curry_eHomWhiskerRight {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

open SSet in
/-- The constant map `B ⟶ B^{Δ⁰}` is `curry snd`. -/
private theorem toEHomStdSimplexZero_eq (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

open SSet in
/-- The endpoint `i` of a transformation `ℓ : K ⟶ X^{Δ¹}`, uncurried, given as `q`. -/
private theorem evVertex_cond {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X))
    (q : K ⊗ W ⟶ X) (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = curry (q ≫ X.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ q := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  rw [← uncurry_natural_right, h, uncurry_curry, toEHomStdSimplexZero_eq]
  exact (curry_natural_left _ _).symm.trans (congrArg curry (whiskerLeft_snd _ _))

open SSet in
/-- The endpoint `i` of the leg of a cocone at a vertex `v`, as a map `Δ⁰ ⟶ X`. -/
private theorem coconeLeg_const {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (v : K _⦋0⦌) (i : Fin 2) (q : K ⊗ Δ[0] ⟶ X)
    (h : yonedaEquiv.symm c ≫ pullback.fst _ _ ≫ (ihom K).map (X.evVertex i) =
      curry (q ≫ X.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      lift (𝟙 Δ[1]) (const v) ≫ coconeHomotopy c = lift (const v) (𝟙 Δ[0]) ≫ q := by
  let ℓ := yonedaEquiv.symm c ≫ pullback.fst _ _
  have hℓ : yonedaEquiv.symm (coconeLegs c) = ℓ := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have key := evVertex_cond ℓ q i (by rw [← h]; simp only [ℓ, Category.assoc])
  let G : K ⟶ K ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have e : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      lift (𝟙 Δ[1]) (const v) ≫ Δ[1] ◁ G = lift (𝟙 _) (const v ≫ G) ≫
        (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, lift_fst, Category.comp_id, whiskerRight_fst,
        lift_fst_assoc, Category.id_comp]
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, whiskerRight_snd, lift_snd]
      rw [← Category.assoc, comp_const]
  have e' := e =≫ uncurry (uncurry ℓ)
  simp only [Category.assoc] at e'
  have hU : Δ[1] ◁ (G ≫ uncurry (yonedaEquiv.symm (coconeLegs c))) ≫ (ihom.ev Δ[1]).app X =
      Δ[1] ◁ G ≫ uncurry (uncurry ℓ) := by
    rw [hℓ, MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).trans (congrArg _ (uncurry_eq (uncurry ℓ)).symm)
  rw [coconeHomotopy]
  erw [hU]
  change _ ≫ lift (𝟙 Δ[1]) (const v) ≫ Δ[1] ◁ G ≫ uncurry (uncurry ℓ) = _
  rw [e', key]
  simp only [comp_lift, Category.comp_id, IsTerminal.comp_from, IsTerminal.from_self,
    lift_snd_assoc, G]

open SSet in
/-- The leg of a cocone at `v` starts at `p(v)`. -/
private theorem coconeLeg_src {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (v : K _⦋0⦌) :
    X.δ 1 (yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ coconeHomotopy c)) = p.app _ v := by
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
    stdSimplex.δ_one_eq_const, yonedaEquiv_symm_zero,
    coconeLeg_const c v 0 (fst K Δ[0] ≫ p) ?_]
  · simp only [lift_fst_assoc, const_comp]
  · have := congrArg (fun t ↦ yonedaEquiv.symm c ≫ t ≫ fst _ _) (pullback.condition
      (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
      (g := lift (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))
        (curry (snd K X ≫ X.toEHomStdSimplexZero))))
    simp only [Category.assoc, lift_fst, comp_const] at this
    rw [this, ← yonedaEquiv_symm_zero, diagramVertex, Equiv.symm_apply_apply, Category.assoc]

open SSet in
/-- The leg of a cocone at `v` ends at the apex. -/
private theorem coconeLeg_tgt {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (v : K _⦋0⦌) :
    X.δ 0 (yonedaEquiv (lift (𝟙 Δ[1]) (const v) ≫ coconeHomotopy c)) = coconeApex c := by
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
    stdSimplex.δ_zero_eq_const, yonedaEquiv_symm_zero,
    coconeLeg_const c v 1 (snd K Δ[0] ≫ yonedaEquiv.symm c ≫ pullback.snd _ _) ?_]
  · apply yonedaEquiv.injective
    simp only [yonedaEquiv_symm_zero, const_comp, comp_const, coconeApex]
  · have := congrArg (fun t ↦ yonedaEquiv.symm c ≫ t ≫ snd _ _) (pullback.condition
      (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
      (g := lift (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))
        (curry (snd K X ≫ X.toEHomStdSimplexZero))))
    simp only [Category.assoc, lift_snd] at this
    rw [this, ← Category.assoc (yonedaEquiv.symm c),
      ← curry_natural_left (yonedaEquiv.symm c ≫ pullback.snd _ _)
        (snd K X ≫ X.toEHomStdSimplexZero), whiskerLeft_snd_assoc]
    simp only [Category.assoc]

end AlgebraicGeometry.Spectral.EllipticStacksOver
