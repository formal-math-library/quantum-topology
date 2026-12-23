/-
The splitting of the composite of a boundary triple.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.BoundaryTriple
import Canon.HigherFusion.GappedBoundary.Proofs.UnitDecomposition.ArrowWhiskered
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# The splitting at the arrow of a boundary triple

A splitting of the composite `q` of `f` and its adjoint into identities of the source, whiskered by
`f`, splits the composite `r` of the triple into copies of `f`, the inclusions being those of the
triple.

* `HigherFusion.UnitSplitting.exists_precomp`: splittings along an invertible 1-morphism.
* `HigherFusion.BoundaryTriple.exists_splitting`: the splitting.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading BraidedDualizability.ThreeCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

universe w v u in
/-- A splitting into copies of `a` is one into copies of an object equivalent to `a`. -/
theorem UnitSplitting.exists_precomp {K : Type u} [Bicategory.{w, v} K] {a a' b : K}
    (S : UnitSplitting a b) (x : a' ⟶ a) (y : a ⟶ a') (i : x ≫ y ≅ 𝟙 a') (j : y ≫ x ≅ 𝟙 a) :
    ∃ S' : UnitSplitting a' b, ∃ h : S'.n = S.n,
      ∀ k, Nonempty (S'.s k ≅ x ≫ S.s (Fin.cast h k)) := by
  let E := (Bicategory.precompEquivalenceOfIso i.symm j b).symm.trans S.equiv
  let e : ∀ k, E.functor.obj (x ≫ S.s k) ≅ S.equiv.functor.obj (S.s k) := fun k =>
    S.equiv.functor.mapIso ((Bicategory.precompEquivalenceOfIso i.symm j b).unitIso.app
        (S.s k)).symm
  let c : ∀ k, (S.p k ≫ y) ≫ x ≫ S.s k ≅ S.p k ≫ S.s k := fun k =>
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ((α_ y x _).symm ≪≫
      Bicategory.whiskerRightIso j _ ≪≫ λ_ _)
  let d : ∀ k l, (x ≫ S.s k) ≫ S.p l ≫ y ≅ x ≫ (S.s k ≫ S.p l) ≫ y := fun k l =>
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso x (α_ _ _ _).symm
  let T : (a ⟶ a) ⥤ (a' ⟶ a') :=
    (Bicategory.postcomp a y) ⋙ Bicategory.precomp a' x
  refine ⟨{
    n := S.n, s := fun k => x ≫ S.s k, p := fun k => S.p k ≫ y
    ι := fun k => (c k).hom ≫ S.ι k
    isColimit := isColimitOfCofanIso _ _ S.isColimit c (Iso.refl _) fun k => by simp
    diag := fun k => ⟨d k k ≪≫ T.mapIso (S.diag k).some ≪≫
      Bicategory.whiskerLeftIso x (λ_ y) ≪≫ i⟩
    offDiag := fun k l h => ?_
    model := S.model, equiv := E
    simple := fun k => @Simple.of_iso _ _ _ _ _ (S.simple k) (e k)
    orth := fun k l h => ⟨fun f g => ?_⟩
    decomp := fun m => (S.decomp m).map fun d =>
      { n := d.n, idx := d.idx
        ι := fun k => (e (d.idx k)).hom ≫ d.ι k
        π := fun k => d.π k ≫ (e (d.idx k)).inv
        ι_π := fun k => by simp [reassoc_of% d.ι_π k]
        ι_π_ne := fun k k' hk => by simp [reassoc_of% d.ι_π_ne k k' hk]
        total := by simpa using d.total } }, rfl, fun k => ⟨Iso.refl _⟩⟩
  · have hpre : (Bicategory.precomp a' x).IsEquivalence :=
      (Bicategory.precompEquivalenceOfIso i.symm j a').isEquivalence_functor
    have hpost : (Bicategory.postcomp a y).IsEquivalence := (Bicategory.postcompEquivalenceOfIso
        j.symm i a).isEquivalence_functor
    exact (isZero_obj_of_isEquivalence T (S.offDiag k l h)).of_iso (d k l)
  · have := S.orth h
    rw [← cancel_epi (e k).inv, ← cancel_mono (e l).hom]
    exact Subsingleton.elim _ _

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {hX : IsCompleteNFoldSegal X} {a b : X.Obj}
  {f : (X.homSpace a b).Obj}

namespace BoundaryTriple

variable (D : BoundaryTriple hX f)

/-- **The splitting at `f`.** A splitting of `q` into identities splits `r` into copies of `f`,
the inclusions being those of the triple at the inclusions of the splitting. -/
theorem exists_splitting
    (hadj : ∀ {x y : (X.homSpace a a).Obj}
      (h : markedObj (isCompleteNFoldSegal_homSpace hX a a) x ⟶
        markedObj (isCompleteNFoldSegal_homSpace hX a a) y),
      (∃ l, Nonempty (Bicategory.Adjunction l h)) ∧ ∃ r, Nonempty (Bicategory.Adjunction h r))
    (S : UnitSplitting (markedObj (isCompleteNFoldSegal_homSpace hX a a) (X.idHom a))
      (markedObj (isCompleteNFoldSegal_homSpace hX a a) D.q)) :
    ∃ (S' : UnitSplitting (markedObj (isCompleteNFoldSegal_homSpace hX a a)
          (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂)))
        (markedObj (isCompleteNFoldSegal_homSpace hX a a) D.q))
      (s : Fin S'.n → hoCat ((X.homSpace a a).homSpace
        (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂)) D.q)),
      (∀ j, Nonempty ((markedHom (isCompleteNFoldSegal_homSpace hX a a) _ _).obj (s j) ≅
        S'.s j)) ∧
      ∃ (P : Fin S'.n → (markedObj (isCompleteNFoldSegal_homSpace hX a b) D.r ⟶
          markedObj (isCompleteNFoldSegal_homSpace hX a b) f))
        (c : ∀ j, P j ≫ (markedHom (isCompleteNFoldSegal_homSpace hX a b) f D.r).obj
          (D.inclusion (s j)) ⟶ 𝟙 _),
        Nonempty (IsColimit (Cofan.mk (𝟙 _) c)) ∧
        (∀ j, Nonempty ((markedHom (isCompleteNFoldSegal_homSpace hX a b) f D.r).obj
          (D.inclusion (s j)) ≫ P j ≅ 𝟙 _)) ∧
        ∀ i j, i ≠ j → IsZero ((markedHom (isCompleteNFoldSegal_homSpace hX a b) f D.r).obj
          (D.inclusion (s i)) ≫ P j) := by
  let hU := isCompleteNFoldSegal_homSpace hX a a
  let hY := isCompleteNFoldSegal_homSpace hX a b
  -- the unit of the left unit point is an identity
  obtain ⟨ie⟩ := nonempty_pathArrow_iso_id hX a (objMap (startPath X a b) D.f₂)
  obtain ⟨id'⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX a
  let ia : hoCat.mk (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂)) ≅
      hoCat.mk (X.idHom a) :=
    (arrowHom hX a a).preimageIso (ie ≪≫ id'.symm)
  obtain ⟨ex, hex⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice ia.hom
  obtain ⟨ey, hey⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice ia.inv
  obtain ⟨u₁⟩ := nonempty_iso_of_homMk_eq hU
    ((homMk_compFunctor_obj hU (hoCat.mk ex) (hoCat.mk ey)).trans
      ((congrArg₂ (· ≫ ·) hex hey).trans (ia.hom_inv_id.trans (hoCat.homMk_idHom _).symm)))
  obtain ⟨u₂⟩ := nonempty_iso_of_homMk_eq hU
    ((homMk_compFunctor_obj hU (hoCat.mk ey) (hoCat.mk ex)).trans
      ((congrArg₂ (· ≫ ·) hey hex).trans (ia.inv_hom_id.trans (hoCat.homMk_idHom _).symm)))
  obtain ⟨i₁⟩ := nonempty_iso_id_markedHom_idHom hU
    (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂))
  obtain ⟨i₂⟩ := nonempty_iso_id_markedHom_idHom hU (X.idHom a)
  obtain ⟨S', -, -⟩ := S.exists_precomp ((markedHom hU _ _).obj (hoCat.mk ex))
    ((markedHom hU _ _).obj (hoCat.mk ey))
    ((markedCompIsoApp hU _ _).symm ≪≫ (markedHom hU _ _).mapIso u₁ ≪≫ i₁)
    ((markedCompIsoApp hU _ _).symm ≪≫ (markedHom hU _ _).mapIso u₂ ≪≫ i₂)
  obtain ⟨A, hA⟩ := S'.exists_arrowSplitting
  -- whiskered by the last arrow
  have := D.isIso₁
  have := D.isIso₂
  let adj₂ := D.adj.ofIsoLeft (asIso ((arrowHom hX a b).map (hoCat.homMk D.k₁.as)) ≪≫
    asIso ((arrowHom hX a b).map (hoCat.homMk D.k₂.as)))
  obtain ⟨A', hA'⟩ := A.exists_whiskered_arrows hX adj₂ hadj
    (leftUnitPoint hX a b D.f₂) D.τ₁
  obtain ⟨c', ⟨hc'⟩, hd', hz'⟩ := A'.exists_marked
  -- carried to `f`
  obtain ⟨ky, hky⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice
    (inv (hoCat.homMk D.k₂.as))
  obtain ⟨v₁⟩ := nonempty_iso_of_homMk_eq hY
    ((homMk_compFunctor_obj hY D.k₂ (hoCat.mk ky)).trans
      ((congrArg (hoCat.homMk D.k₂.as ≫ ·) hky).trans
        ((IsIso.hom_inv_id _).trans (hoCat.homMk_idHom _).symm)))
  obtain ⟨v₂⟩ := nonempty_iso_of_homMk_eq hY
    ((homMk_compFunctor_obj hY (hoCat.mk ky) D.k₂).trans
      ((congrArg (· ≫ hoCat.homMk D.k₂.as) hky).trans
        ((IsIso.inv_hom_id _).trans (hoCat.homMk_idHom _).symm)))
  obtain ⟨j₁⟩ := nonempty_iso_id_markedHom_idHom hY f
  obtain ⟨j₂⟩ := nonempty_iso_id_markedHom_idHom hY D.f₂
  let H := markedHom hY
  let κ := (H f D.f₂).obj D.k₂
  let κ' := (H D.f₂ f).obj (hoCat.mk ky)
  let w₁ : κ ≫ κ' ≅ 𝟙 _ := (markedCompIsoApp hY _ _).symm ≪≫ (H f f).mapIso v₁ ≪≫ j₁
  let w₂ : κ' ≫ κ ≅ 𝟙 _ := (markedCompIsoApp hY _ _).symm ≪≫ (H _ _).mapIso v₂ ≪≫ j₂
  have hQ : ∀ j, Nonempty ((H f D.r).obj (D.inclusion (A.s j)) ≅
      κ ≫ (H D.f₂ D.r).obj (A'.s j)) := fun j => by
    obtain ⟨I⟩ := CompSpan.nonempty_comp_swap (arrowSpan hX a a b) (leftUnitPoint hX a b D.f₂) D.τ₁
    exact ⟨markedCompIsoApp hY _ _ ≪≫ Bicategory.whiskerLeftIso κ ((H _ _).mapIso
      ((eqToIso (hA' j).1 ≪≫ I.app (hoCat.mk ((X.homSpace a b).idHom D.f₂), A.s j)).symm))⟩
  let P j := (H D.r D.f₂).obj (A'.p j) ≫ κ'
  let e : ∀ j, P j ≫ (H f D.r).obj (D.inclusion (A.s j)) ≅
      (H D.r D.f₂).obj (A'.p j) ≫ (H D.f₂ D.r).obj (A'.s j) := fun j =>
    Bicategory.whiskerLeftIso (P j) (hQ j).some ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso w₂ _ ≪≫ λ_ _)
  let d : ∀ i j, (H f D.r).obj (D.inclusion (A.s i)) ≫ P j ≅
      κ ≫ ((H D.f₂ D.r).obj (A'.s i) ≫ (H D.r D.f₂).obj (A'.p j)) ≫ κ' := fun i j =>
    Bicategory.whiskerRightIso (hQ i).some (P j) ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso κ (α_ _ _ _).symm
  refine ⟨S', A.s, hA, P, fun j => (e j).hom ≫ c' j,
    ⟨isColimitOfCofanIso _ _ hc' e (Iso.refl _) fun j => by simp⟩,
    fun j => ⟨d j j ≪≫ Bicategory.whiskerLeftIso κ
      (Bicategory.whiskerRightIso (hd' j).some κ' ≪≫ λ_ κ') ≪≫ w₁⟩, fun i j h => ?_⟩
  have hpre : (Bicategory.precomp _ κ).IsEquivalence :=
    (Bicategory.precompEquivalenceOfIso w₁.symm w₂ (markedObj hY f)).isEquivalence_functor
  have hpost : (Bicategory.postcomp (markedObj hY D.f₂) κ').IsEquivalence :=
    (Bicategory.postcompEquivalenceOfIso w₂.symm w₁ _).isEquivalence_functor
  exact (isZero_obj_of_isEquivalence
    (Bicategory.postcomp (markedObj hY D.f₂) κ' ⋙ Bicategory.precomp (markedObj hY f) κ)
    (hz' i j h)).of_iso (d i j)

end BoundaryTriple

end HigherFusion

end
