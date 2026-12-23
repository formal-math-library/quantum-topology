import Canon.CobordismLow.Powers.Proofs.Constants

/-!
# Essential constancy from the equivalence for all targets

Let `A` be a functor on Segal's category with globular values.  Symmetric monoidal functors out of
a product with a walking cell are those into the globular power by it, so the functors out of `A`
into every target form an `∞`-groupoid as soon as composition with constant objects is a weak
equivalence.  It is one when evaluation at an object identifies the functors into every target
with its fully dualizable objects, as those of a globular cell power are constant.

## Main results

* `CobordismLow.Powers.isEssentiallyConstant_symmMonoidalFun_of_postcomp`
* `CobordismLow.Powers.isEssentiallyConstant_symmMonoidalFun`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismLow.Powers

open HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace (directionFunctor)

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- The projection of a product with the cell of the zero multi-index is an isomorphism. -/
theorem isIso_fst_zeroCell (F : Diagram n) :
    IsIso (fst F (cellDiagram (zeroIndex n))) := by
  let p := fst F (cellDiagram (zeroIndex n))
  have : ∀ d q, IsIso ((p.app d).app q) := fun d q => by
    rw [isIso_iff_bijective]
    refine ⟨fun x y h => Prod.ext h ?_, fun x =>
      ⟨(x, ULift.up (Quot.mk _ (toZero d.2.unop))), rfl⟩⟩
    obtain ⟨_, ⟨⟨f⟩⟩⟩ := x
    obtain ⟨_, ⟨⟨g⟩⟩⟩ := y
    exact congrArg (fun e => ULift.up (Quot.mk _ e)) (funext fun _ => Subsingleton.elim _ _)
  have : ∀ d, IsIso (p.app d) := fun d => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app p

/-- The projection to the multi-index vanishing above an index is a degeneracy of the frozen
indices. -/
theorem exists_toZeroAbove_eq (i : Fin n) (M : Fin n → SimplexCategory) (hM : M i = ⦋0⦌) :
    ∃ (e : M = (freezeFunctor i M).obj M)
      (e' : (freezeFunctor i M).obj (zeroIndex n) = Canon.MultiSimplicialSpace.zeroAbove i M),
      Canon.MultiSimplicialSpace.toZeroAbove i M =
        eqToHom e ≫ (freezeFunctor i M).map (toZero M) ≫ eqToHom e' := by
  have hz : ∀ j, ¬ j < i → Canon.MultiSimplicialSpace.zeroAbove i M j = ⦋0⦌ := fun j hj => by
    rcases (not_lt.1 hj).eq_or_lt with h | h
    · rw [Canon.MultiSimplicialSpace.zeroAbove, if_neg (by omega), ← h, hM]
    · exact if_pos h
  have e : M = (freezeFunctor i M).obj M := funext fun j => by
    simp only [freezeFunctor, Functor.pi'_obj]
    split_ifs with h₁ h₂
    · rfl
    · exact h₂ ▸ hM
    · rfl
  have e' : (freezeFunctor i M).obj (zeroIndex n) =
      Canon.MultiSimplicialSpace.zeroAbove i M := funext fun j => by
    by_cases hj : j < i
    · rw [Canon.MultiSimplicialSpace.zeroAbove, if_neg (not_lt.2 hj.le)]
      simp only [freezeFunctor, Functor.pi'_obj, if_pos hj]
      rfl
    · rw [hz j hj]
      simp only [freezeFunctor, Functor.pi'_obj, if_neg hj]
      split_ifs <;> rfl
  refine ⟨e, e', funext fun j => ?_⟩
  by_cases hj : j < i
  · have key : ∀ {G : (Fin n → SimplexCategory) ⥤ SimplexCategory}
        (_ : G = (Functor.const _).obj (M j)) (h : G.obj M = G.obj (zeroIndex n)),
        G.map (toZero M) = eqToHom h := by
      rintro G rfl h
      rfl
    rw [Pi.comp_apply, Pi.comp_apply, Functor.eqToHom_proj, Functor.eqToHom_proj,
      Canon.MultiSimplicialSpace.toZeroAbove, dif_neg (not_lt.2 hj.le)]
    simp only [freezeFunctor, Functor.pi'_map, key (if_pos hj) (by simp [if_pos hj])]
    exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm
  · have : Subsingleton (M j ⟶ Canon.MultiSimplicialSpace.zeroAbove i M j) := by
      rw [hz j hj]
      infer_instance
    exact Subsingleton.elim _ _

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  (hglob : ∀ (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory),
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ A.obj m))

include hglob in
/-- A functor with globular values is globular on the pointed form of Segal's category. -/
theorem isWeakEquivalence_map_toZeroAbove (m : Canon.SegalGamma) (i : Fin n)
    (k : Canon.MultiSimplex n) (hk : k i = ⦋0⦌) :
    Canon.IsWeakEquivalence
      ((Canon.GammaSpace.levels ((indexEquivalence n).inverse ⋙ Functor.uncurry.obj A)).obj m
        |>.map (Canon.MultiSimplicialSpace.toZeroAbove i k).op) := by
  obtain ⟨e, e', h⟩ := exists_toZeroAbove_eq i k hk
  let X := A.obj (fromCanonGamma.obj m)
  have hX : ∀ {a b : (Fin n → SimplexCategory)} (f : a ⟶ b),
      ((Canon.GammaSpace.levels ((indexEquivalence n).inverse ⋙ Functor.uncurry.obj A)).obj m).map
        f.op = X.map f.op := fun f => by
    change (A.map (fromCanonGamma.map (𝟙 m))).app _ ≫ _ = _
    exact (congrArg (· ≫ _) ((congrArg (fun g => (A.map g).app _) (fromCanonGamma.map_id m)).trans
      (NatTrans.congr_app (A.map_id (fromCanonGamma.obj m)) _))).trans (Category.id_comp _)
  rw [hX, h, op_comp, op_comp, X.map_comp, X.map_comp]
  have hid : ∀ {a b : Fin n → SimplexCategory} (q : a = b),
      HigherCat.IsWeakEquivalence (X.map (eqToHom q).op) := by
    rintro a _ rfl
    rw [eqToHom_refl, op_id, X.map_id]
    exact isWeakEquivalence_id _
  exact (isWeakEquivalence_iff _).2 (((hid e').comp (hglob _ i k k)).comp (hid e))

/-- Functors into a target are constant along a walking cell as soon as, in a fibrant model,
composition with the constant objects of its power is a weak equivalence of maps out of the
pointed form. -/
theorem isWeakEquivalence_precomp_cell {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) {Z : Canon.GammaSpace.{0} n}
    (hZ' : Canon.IsInjectivelyFibrant Z) {β : Functor.uncurry.obj C ⟶ ofIndex Z}
    (hβ : ∀ d, HigherCat.IsWeakEquivalence (β.app d)) (F : Diagram n)
    (k : Fin n → SimplexCategory)
    (h : Canon.IsWeakEquivalence (Canon.mapSpace.postcomp ((indexEquivalence n).inverse ⋙ F)
      (constPow Z (cellShape k)))) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp (F ◁ (Functor.whiskerLeft _
      ((NUpleSimplicialSpace.cell.{0} n).map (toZero k)) :
        cellDiagram k ⟶ cellDiagram (zeroIndex n))) (Functor.uncurry.obj C)) := by
  let Ψ := (indexEquivalence n).functor
  let Y := (indexEquivalence n).inverse ⋙ F
  let V := Canon.GammaSpace.constantLevels (cellShape k)
  let G' := ofIndex Z
  let T : cellDiagram k ⟶ cellDiagram (zeroIndex n) :=
    Functor.whiskerLeft _ ((NUpleSimplicialSpace.cell.{0} n).map (toZero k))
  refine isWeakEquivalence_coherentNat_precomp_of_model hC hZ' hβ ?_
  -- reduce to the projection
  have : IsIso (fst F (cellDiagram (zeroIndex n))) := isIso_fst_zeroCell F
  let pre₀ := (Canon.mapSpace.isoOfIso (asIso (fst F (cellDiagram (zeroIndex n)))) G').inv
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso pre₀)).1 ?_
  change Canon.IsWeakEquivalence (Canon.mapSpace.precomp (fst F (cellDiagram (zeroIndex n))) G' ≫
    Canon.mapSpace.precomp (F ◁ T) G')
  rw [← Canon.mapSpace.precomp_comp, CartesianMonoidalCategory.whiskerLeft_fst]
  -- identify the product with the restricted one
  let cY : Ψ ⋙ Y ≅ F :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (indexEquivalence n).unitIso.symm F ≪≫ F.leftUnitor
  let w : Ψ ⋙ V ≅ cellDiagram k := Iso.refl _
  let e : Ψ ⋙ (V ⊗ Y) ≅ F ⊗ cellDiagram k := restrictTensorIso cY w
  have he : Functor.whiskerLeft Ψ (snd V Y) ≫ cY.hom = e.hom ≫ fst F _ := by
    refine NatTrans.ext (funext fun d => ?_)
    change snd (V.obj (Ψ.obj d)) (Y.obj (Ψ.obj d)) ≫ cY.hom.app d =
      ((β_ _ _).hom ≫ (cY.hom.app d ⊗ₘ w.hom.app d)) ≫ fst _ _
    simp
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
    (Canon.mapSpace.isoOfIso e G').inv)).1 ?_
  change Canon.IsWeakEquivalence (Canon.mapSpace.precomp (fst F _) G' ≫
    Canon.mapSpace.precomp e.hom G')
  rw [← Canon.mapSpace.precomp_comp, ← he, Canon.mapSpace.precomp_comp]
  refine (Canon.IsWeakEquivalence.of_isIso (Canon.mapSpace.isoOfIso cY G').inv).comp ?_
  -- on the pointed form
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (reindexMap Ψ Y Z))).1 ?_
  rw [← precomp_comp_reindexMap, ← postcomp_constPow_comp_diagramExpIso]
  exact (h.comp (Canon.IsWeakEquivalence.of_isIso _)).comp (Canon.IsWeakEquivalence.of_isIso _)

/-- Composition with a map of targets of maps out of the pointed form is a weak equivalence when
it is one on coherent transformations out of a product with the cell of the zero multi-index. -/
theorem isWeakEquivalence_postcomp_of_coherentNat {Z : Canon.GammaSpace.{0} n}
    (hZ' : Canon.IsInjectivelyFibrant Z) {k : Fin n → SimplexCategory}
    (c : Z ⟶ corePower Z (cellShape k)) (F : Diagram n)
    (h : Canon.IsWeakEquivalence (coherentNat.postcomp (F ⊗ cellDiagram (zeroIndex n))
      (Functor.uncurry.map (gammaMap c)))) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.postcomp ((indexEquivalence n).inverse ⋙ F) c) := by
  let Ψ := (indexEquivalence n).functor
  let Y := (indexEquivalence n).inverse ⋙ F
  let E := corePower Z (cellShape k)
  let G' := ofIndex Z
  have hG' : Canon.IsInjectivelyFibrant G' := hZ'.comp_equivalence (indexEquivalence n)
  have : IsIso (fst F (cellDiagram (zeroIndex n))) := isIso_fst_zeroCell F
  let cY : Ψ ⋙ Y ≅ F :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (indexEquivalence n).unitIso.symm F ≪≫ F.leftUnitor
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
    (reindexMap Ψ Y E))).1 ?_
  rw [postcomp_comp_reindexMap, Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (reindexMap Ψ Y Z))]
  -- composition with the constant objects
  let δ : G' ⟶ ofIndex E := Functor.whiskerLeft Ψ c
  have hE : Canon.IsInjectivelyFibrant (ofIndex E) :=
    (isInjectivelyFibrant_corePower (cellShape k) hZ').comp_equivalence (indexEquivalence n)
  refine (Canon.IsWeakEquivalence.comp_iff_left (isWeakEquivalence_toCoherentNat _ hE)).1 ?_
  rw [← toCoherentNat_comp_postcomp, Canon.IsWeakEquivalence.comp_iff_right
    (isWeakEquivalence_toCoherentNat _ hG')]
  let b : F ⊗ cellDiagram (zeroIndex n) ⟶ Ψ ⋙ Y := fst F _ ≫ cY.inv
  have hb' : ∀ G₁ : Diagram n, IsIso (coherentNat.precomp b G₁) := fun G₁ => by
    have : IsIso b := IsIso.comp_isIso
    exact Functor.map_isIso (coherentNatFunctor G₁) b.op
  have := hb' G'
  have := hb' (ofIndex E)
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (coherentNat.precomp b (ofIndex E)))).1 ?_
  rw [coherentNat.precomp_postcomp, Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (coherentNat.precomp b G'))]
  let u := uncurryOfGammaSpaceIso Z
  let u' := uncurryOfGammaSpaceIso E
  have hu : δ = u.inv ≫ Functor.uncurry.map (gammaMap c) ≫ u'.hom :=
    (Iso.eq_inv_comp u).2 (uncurryOfGammaSpaceIso_naturality c).symm
  change Canon.IsWeakEquivalence (coherentNat.postcomp _ δ)
  rw [hu, coherentNat.postcomp_comp, coherentNat.postcomp_comp]
  have : IsIso (coherentNat.postcomp (F ⊗ cellDiagram (zeroIndex n)) u.inv) :=
    isIso_coherentNat_postcomp _ u.symm
  have := isIso_coherentNat_postcomp (F ⊗ cellDiagram (zeroIndex n)) u'
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    (h.comp (Canon.IsWeakEquivalence.of_isIso _))

include hglob in
/-- The functors out of `A` into every target form an `∞`-groupoid as soon as composition with
the constant objects of the globular powers by walking cells is a weak equivalence. -/
theorem isEssentiallyConstant_symmMonoidalFun_of_postcomp
    (h : ∀ (Z : Canon.GammaSpace.{0} n), Z.IsSymmetricMonoidalCompleteNFoldSegalSpace →
      Canon.IsInjectivelyFibrant Z → ∀ (k : Fin n → SimplexCategory)
        (c : Z ⟶ corePower Z (cellShape k)),
        c ≫ corePowerι Z (cellShape k) = constPow Z (cellShape k) →
        Canon.IsWeakEquivalence (coherentNat.postcomp
          (Functor.uncurry.obj A ⊗ cellDiagram (zeroIndex n))
          (Functor.uncurry.map (gammaMap c))))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun A C) := by
  intro k
  obtain ⟨Z, β, hZ, hZ', hβ⟩ := exists_fibrant_model hC
  change HigherCat.IsWeakEquivalence (coherentNat.precomp (Functor.uncurry.obj A ◁
    (Functor.whiskerLeft _ ((NUpleSimplicialSpace.cell.{0} n).map (toZero k)) :
      cellDiagram k ⟶ cellDiagram (zeroIndex n))) (Functor.uncurry.obj C))
  refine isWeakEquivalence_precomp_cell hC hZ' hβ (Functor.uncurry.obj A) k ?_
  -- the constant objects are globular
  obtain ⟨c, hc⟩ := exists_constCore (cellShape k) hZ
  rw [← hc, Canon.mapSpace.postcomp_comp]
  have := isIso_postcomp_corePowerι (W := cellShape k) (Z := Z)
    (X := (indexEquivalence n).inverse ⋙ Functor.uncurry.obj A)
    (isWeakEquivalence_map_toZeroAbove hglob)
  exact (isWeakEquivalence_postcomp_of_coherentNat hZ' c _ (h Z hZ hZ' k c hc)).comp
    (Canon.IsWeakEquivalence.of_isIso _)

variable (p : (A.obj (1 : ℕ)).Obj)

include hglob in
/-- If evaluation at an object identifies the functors into every target with the fully
dualizable objects, the functors into every target form an `∞`-groupoid. -/
theorem isEssentiallyConstant_symmMonoidalFun
    (h : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C),
      ∃ φ : (symmMonoidalFun A C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = symmMonoidalFun.evalObj C p ∧
          HigherCat.IsWeakEquivalence φ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun A C) := by
  cases n with
  | zero =>
    intro k
    obtain rfl : k = zeroIndex 0 := funext fun i => i.elim0
    rw [show toZero (zeroIndex 0) = 𝟙 _ from funext fun i => i.elim0]
    exact isWeakEquivalence_of_isIso _
  | succ N =>
    refine isEssentiallyConstant_symmMonoidalFun_of_postcomp hglob
      (fun Z hZ hZ' k c hc => ?_) C hC
    obtain ⟨a, k₀, rfl⟩ : ∃ a k₀, k = (directionFunctor 0 k₀).obj a :=
      ⟨k 0, k, funext fun i => by induction i using Fin.cases <;> rfl⟩
    obtain ⟨φ, hφ, hφ'⟩ := h _ (isSymmetricMonoidalComplete_ofGammaSpace hZ)
    obtain ⟨φ', hι, hφ''⟩ := h _ (isSymmetricMonoidalComplete_ofGammaSpace
      (isSymmetricMonoidalCompleteNFoldSegalSpace_corePower
        (cellShape ((directionFunctor 0 k₀).obj a)) hZ hZ'))
    obtain ⟨ψ, hψ, hψ'⟩ :=
      exists_fullyDualizableCore_constCore_isWeakEquivalence hZ hZ' k₀ a hc
    refine (Canon.IsWeakEquivalence.comp_iff_left ((isWeakEquivalence_iff _).2 hφ'')).1 ?_
    have e : coherentNat.postcomp (Functor.uncurry.obj A ⊗ cellDiagram (zeroIndex (N + 1)))
        (Functor.uncurry.map (gammaMap c)) ≫ φ' = φ ≫ ψ := by
      refine (cancel_mono (Subfunctor.ι _)).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hι).trans (Eq.trans ?_
        ((congrArg (· ≫ _) hφ.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (φ ≫ ·) hψ.symm).trans (Category.assoc _ _ _).symm)))))
      refine (congrArg (_ ≫ ·) (symmMonoidalFun.evalObj_eq _ p)).trans (Eq.trans ?_
        (congrArg (· ≫ _) (symmMonoidalFun.evalObj_eq _ p).symm))
      exact coherentNat.postcomp_evalAt _ _ _
    exact (congrArg Canon.IsWeakEquivalence e).mpr
      (((isWeakEquivalence_iff _).2 hφ').comp hψ')

end CobordismLow.Powers
