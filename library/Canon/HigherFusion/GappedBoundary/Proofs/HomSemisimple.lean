/-
The 2-morphisms between two 1-morphisms out of a unit form a semisimple category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.EndFusionValue

/-!
# 2-morphisms between 1-morphisms out of a unit

The 2-morphisms between two 1-morphisms of the fully dualizable part out of a unit are, by
transposition, the 2-morphisms from the identity of the unit to a 1-morphism. So they form,
compatibly with scalar multiples, a semisimple category.

* `HigherFusion.exists_transposition_between`: the transposition.
* `HigherFusion.FusEmbedding.exists_linearComparison_hom`: the comparison.
* `HigherFusion.FusEmbedding.comp_eq_id_symm_hom`: one-sided inverses there are two-sided.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable BraidedDualizability.ThreeCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}

/-- Whiskering by `f` followed by some counit is an equivalence onto the 2-morphisms to `o`. -/
theorem exists_isEquivalence_whiskerSnd_between {f f' o : (X.homSpace a b).Obj}
    {g : (X.homSpace b a).Obj} {w : (X.homSpace a a).Obj} {p' : (X.homSpace a b).Obj}
    (τ' : (arrowSpan hX a a b).Point w f' p') (l : hoCat ((X.homSpace a b).homSpace f f'))
    [IsIso (hoCat.homMk l.as)]
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk g)))
    (ψ : (arrowHom hX a a).obj (hoCat.mk w) ≅
      (arrowHom hX a b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g)) :
    ∃ e₀ : hoCat ((X.homSpace a b).homSpace p' o),
      ((arrowSpan hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap l ⋙
        compRight (isCompleteNFoldSegal_homSpace hX a b) f e₀).IsEquivalence := by
  obtain ⟨e₀, he₀⟩ := exists_map_homMk_eq (arrowHom hX a b)
    (isCompleteNFoldSegal_homSpace hX a b).1
    (((arrowFrame hX a a b).iso τ').hom ≫
      (arrowHom hX a a).obj (hoCat.mk w) ◁ inv ((arrowHom hX a b).map (hoCat.homMk l.as)) ≫
        ψ.hom ▷ (arrowHom hX a b).obj (hoCat.mk f) ≫ (α_ _ _ _).hom ≫
          (arrowHom hX a b).obj (hoCat.mk o) ◁ adj.counit ≫ (ρ_ _).hom)
  exact ⟨e₀, isEquivalence_whiskerSnd_arrows hX (leftUnitPoint hX a b f) τ' l adj ψ e₀ he₀⟩

/-- When the arrows have adjoints, whiskering by `f : a ⟶ b` and composing with a counit is an
equivalence from the 2-morphisms out of an identity of `a` to some arrow `w` onto those from `f` to
`o`. -/
theorem exists_transposition_between (h : AdmitsAdjointCells (X.cells 1))
    (f o : (X.homSpace a b).Obj) :
    ∃ (w : (X.homSpace a a).Obj) (f' p' : (X.homSpace a b).Obj)
      (τ' : (arrowSpan hX a a b).Point w f' p') (l : hoCat ((X.homSpace a b).homSpace f f'))
      (e₀ : hoCat ((X.homSpace a b).homSpace p' o)),
      ((arrowSpan hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap l ⋙
        compRight (isCompleteNFoldSegal_homSpace hX a b) f e₀).IsEquivalence := by
  obtain ⟨g₁, ⟨adj₁⟩⟩ := (adjoints_of_admitsAdjointCells (n := n + 1) hX h
    ((arrowHom hX a b).obj (hoCat.mk f))).2
  have := essSurj_markedHom (n := n + 1) hX (x := b) (y := a)
  let g := (arrowHom hX b a).objPreimage g₁
  let adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj g) := adj₁.ofIsoRight ((arrowHom hX b a).objObjPreimageIso g₁).symm
  have := essSurj_markedHom (n := n + 1) hX (x := a) (y := a)
  let i₀ := (arrowHom hX a a).objObjPreimageIso
    ((arrowHom hX a b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj g)
  have := (arrowSpan hX a a b).isPairSpan.isEquivalence
  let S := Functor.prod' (hoCat.map (arrowSpan hX a a b).first)
    (hoCat.map (arrowSpan hX a a b).second)
  let w₀ := (arrowHom hX a a).objPreimage
    ((arrowHom hX a b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj g)
  let t := (S.objPreimage (w₀, hoCat.mk f)).as
  let it : S.obj (hoCat.mk t) ≅ (w₀, hoCat.mk f) := S.objObjPreimageIso _
  let τ' : (arrowSpan hX a a b).Point (objMap (arrowSpan hX a a b).first t)
      (objMap (arrowSpan hX a a b).second t) (objMap (arrowSpan hX a a b).third t) :=
    ⟨t, rfl, rfl, rfl⟩
  obtain ⟨k, hk⟩ := exists_isIso_homMk (isCompleteNFoldSegal_homSpace hX a b).1
    ((CategoryTheory.Prod.snd _ _).mapIso it).symm
  let ψ : (arrowHom hX a a).obj (hoCat.mk (objMap (arrowSpan hX a a b).first t)) ≅
      (arrowHom hX a b).obj (hoCat.mk o) ≫ (arrowHom hX b a).obj (hoCat.mk g.as) :=
    (arrowHom hX a a).mapIso ((CategoryTheory.Prod.fst _ _).mapIso it) ≪≫ i₀
  obtain ⟨e₀, he⟩ := @exists_isEquivalence_whiskerSnd_between _ _ hX _ _ _ _ _ g.as _ _ τ'
    (hoCat.mk k) hk adj ψ
  exact ⟨_, _, _, τ', hoCat.mk k, e₀, he⟩

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The comparison of the 2-morphisms out of the identity of a unit, moved along an equivalence
that keeps products. -/
theorem exists_linearComparison_of_keeps {a b : (E.part.obj (1 : ℕ)).Obj}
    {f o : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} (ha : IsUnitObj E.part a)
    {y w : ((E.part.obj (1 : ℕ)).homSpace a a).Obj}
    (k : (((E.part.obj (1 : ℕ)).homSpace a a).homSpace ((E.part.obj (1 : ℕ)).idHom a) y).Obj)
    (hk : IsIso (hoCat.homMk k))
    (Q : hoCat (((E.part.obj (1 : ℕ)).homSpace a a).homSpace y w) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f o)) [Q.IsEquivalence]
    (hQ : ∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := E.part) φ η θ →
      IsUnitMultiple (C := E.part) φ (Q.map η) (Q.map θ)) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ), IsSemisimple M.carrier ∧
      ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f o) ⥤ M.carrier,
        G.IsEquivalence ∧ E.PreservesScalarMultiples G := by
  obtain ⟨T, hT, hm⟩ := exists_transposed_keeps E.part_complete
    (isEquivalence_compLeft_two (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) a a)
      w k hk) Q hQ
  obtain ⟨M, hM, G, hG, hl⟩ := E.exists_linearComparison_unitArrow ha w
  exact ⟨M, hM, T ⋙ G, inferInstance,
    preservesScalarMultiples_comp E T (fun H => isScalarMultiple_map E hm H) hl⟩

-- The implicit arguments of `arrowSpan` at `n := 0` are slow to unify with the literal `3`.
set_option maxHeartbeats 400000 in
/-- **The 2-morphisms between 1-morphisms out of a unit form a semisimple category**, compatibly
with scalar multiples. -/
theorem exists_linearComparison_hom {a b : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
    (f o : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ), IsSemisimple M.carrier ∧
      ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f o) ⥤ M.carrier,
        G.IsEquivalence ∧ E.PreservesScalarMultiples G := by
  have hC := E.part_complete
  have hX := hC.2 (1 : ℕ)
  obtain ⟨w, f', p', τ', l, e₀, hQ⟩ := exists_transposition_between (n := 0) hX
    (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2) f o
  obtain ⟨j⟩ := nonempty_idHom_iso_pathArrow (n := 0) hX a
    (objMap (startPath (E.part.obj (1 : ℕ)) a b) f)
  obtain ⟨k, hk⟩ := exists_isIso_homMk (isCompleteNFoldSegal_homSpace hX a a).1 j
  have hY := isCompleteNFoldSegal_homSpace hX a b
  let Q := (arrowSpan (n := 0) hX a a b).swap.whiskerFst (leftUnitPoint hX a b f).swap τ'.swap l ⋙
    compRight hY f e₀
  exact @exists_linearComparison_of_keeps C E a b f o ha _ w k hk Q hQ
    (@fun a' φ g h η θ H => isUnitMultiple_transposeMap hC (leftUnitPoint hX a b f).swap τ'.swap l
      hY e₀ H)

/-- A one-sided inverse of a 3-morphism between 1-morphisms out of a unit is two-sided. -/
theorem comp_eq_id_symm_hom {a b : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
    {f o : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    {w : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f o)} {s t : w ⟶ w}
    (h : s ≫ t = 𝟙 w) : t ≫ s = 𝟙 w := by
  obtain ⟨M, -, G, hG, -⟩ := E.exists_linearComparison_hom ha f o
  have : Module.Finite ℂ (End (G.obj w)) := M.isFiniteAbelian.finite_hom (G.obj w) (G.obj w)
  have := IsArtinianRing.of_finite ℂ (End (G.obj w))
  refine G.map_injective ?_
  rw [G.map_comp, G.map_id]
  exact mul_eq_one_symm (M := End (G.obj w)) (by
    rw [End.mul_def, ← G.map_comp, h]
    exact G.map_id w)

end FusEmbedding

end HigherFusion

end
