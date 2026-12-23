import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.GammaTarget
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.LoopEvaluation
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.WholeValue
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.RelativeTensor
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.Checks.Proofs.HigherCat.CompleteEquivalences
import Canon.Lemmas.HigherCat.NFoldLoopingMonoidal

/-!
# The endomorphisms of the unit of the Morita category

The symmetric monoidal Morita category of a good symmetric monoidal infinity-category has an
injectively fibrant model with a presentation by composite algebras and an equivalence from its
`n`-fold endomorphisms of a unit to the infinity-category, which sends an endomorphism that comes
from a composite algebra to the object underlying it.

## Main results

* `HigherBord.exists_moritaGammaPresentation_loops`
-/

universe u v

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat
open HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (toGammaSpace isWeakEquivalence_iff π₀_mk_app_eq)
open InfinityCat.Rectification (underlyingComparison)

namespace HigherBord

variable {n : ℕ}

/-- Isomorphic shapes are equal, and an isomorphism between them is the identity. -/
theorem exists_eq_of_isIso {k : ℕ} {K K' : Fin k → SimplexCategory} (α : K ⟶ K') [IsIso α] :
    ∃ h : K = K', α = eqToHom h := by
  have h (i : Fin k) : K i = K' i := SimplexCategory.skeletal ⟨CategoryTheory.Pi.isoApp (asIso α) i⟩
  obtain rfl : K = K' := funext h
  refine ⟨rfl, funext fun i => ?_⟩
  have : IsIso (α i) := (CategoryTheory.Pi.isoApp (asIso α) i).isIso_hom
  exact SimplexCategory.eq_id_of_isIso (α i)

/-- A function on the vertices of all levels does not depend on the name of the level. -/
theorem apply_map_of_isIso {k : ℕ} {T : Type v} (X : NUpleSimplicialSpace.{u} k)
    (f : ∀ K : Fin k → SimplexCategory, (X.obj (op K)) _⦋0⦌ → T) {K K' : Fin k → SimplexCategory}
    (α : K ⟶ K') [IsIso α] (z : (X.obj (op K')) _⦋0⦌) :
    f K ((X.map α.op).app (op ⦋0⦌) z) = f K' z := by
  obtain ⟨rfl, rfl⟩ := exists_eq_of_isIso α
  exact congrArg (f K) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (X.map_id (op K)) (op ⦋0⦌)) z)

/-- The diagram of a `Γ`-object has its structure maps. -/
theorem toGammaSpace_map_id {k : ℕ} (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) (m : ℕ)
    {K K' : (Fin k → SimplexCategory)ᵒᵖ} (f : K ⟶ K') :
    (toGammaSpace Y).map ((𝟙 _, f) : (Canon.SegalGamma.mk m, K) ⟶ (Canon.SegalGamma.mk m, K')) =
      (Y.obj m).map f :=
  (Category.comp_id _).symm.trans
    (((HigherCat.Bridge.toGammaSpaceLevel Y m).hom.naturality f).trans (Category.id_comp _))

/-- A map to the diagram of a `Γ`-object respects the structure maps of a level. -/
theorem π₀_mk_app_map {k : ℕ} {Z : Canon.GammaSpace.{u} k}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} k} (χ : Z ⟶ toGammaSpace Y) {m : ℕ}
    {K K' : (Fin k → SimplexCategory)ᵒᵖ} (f : K ⟶ K') {z : (Z.obj (Canon.SegalGamma.mk m, K)) _⦋0⦌}
    {y : ((Y.obj m).obj K) _⦋0⦌}
    (h : SSet.π₀.mk ((χ.app (Canon.SegalGamma.mk m, K)).app (op ⦋0⦌) z) = SSet.π₀.mk y) :
    SSet.π₀.mk ((χ.app (Canon.SegalGamma.mk m, K')).app (op ⦋0⦌)
      ((Z.map ((𝟙 _, f) : (Canon.SegalGamma.mk m, K) ⟶ (Canon.SegalGamma.mk m, K'))).app
        (op ⦋0⦌) z)) = SSet.π₀.mk (((Y.obj m).map f).app (op ⦋0⦌) y) := by
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_app_eq ((Y.obj m).map f) h)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (χ.naturality
    ((𝟙 _, f) : (Canon.SegalGamma.mk m, K) ⟶ (Canon.SegalGamma.mk m, K'))) (op ⦋0⦌)) z).trans ?_
  exact congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    ((χ.app (Canon.SegalGamma.mk m, K)).app (op ⦋0⦌) z)) (toGammaSpace_map_id Y m f)

/-- A map of diagrams respects the change of the name of a level. -/
theorem π₀_mk_app_map_inv {k : ℕ} {Z M : Canon.GammaSpace.{u} k} (χ : Z ⟶ M) {o : Canon.SegalGamma}
    {K K' : Fin k → SimplexCategory} (α : K ⟶ K') [IsIso α] {z : (Z.obj (o, op K)) _⦋0⦌}
    {v : (M.obj (o, op K')) _⦋0⦌}
    (h : SSet.π₀.mk ((χ.app (o, op K)).app (op ⦋0⦌) z) =
      SSet.π₀.mk ((M.map ((𝟙 o, α.op) : (o, op K') ⟶ (o, op K))).app (op ⦋0⦌) v)) :
    SSet.π₀.mk ((χ.app (o, op K')).app (op ⦋0⦌)
      ((Z.map ((𝟙 o, (inv α).op) : (o, op K) ⟶ (o, op K'))).app (op ⦋0⦌) z)) = SSet.π₀.mk v := by
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app (χ.naturality
    ((𝟙 o, (inv α).op) : (o, op K) ⟶ (o, op K'))) (op ⦋0⦌)) z)).trans ?_
  refine (π₀_mk_app_eq (M.map ((𝟙 o, (inv α).op) : (o, op K) ⟶ (o, op K'))) h).trans
    (congrArg SSet.π₀.mk ?_)
  have e : ((𝟙 o, α.op) : (o, op K') ⟶ (o, op K)) ≫
      ((𝟙 o, (inv α).op) : (o, op K) ⟶ (o, op K')) = 𝟙 (o, op K') :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (IsIso.inv_hom_id α))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((M.map_comp _ _).symm.trans
    ((congrArg M.map e).trans (M.map_id _))) (op ⦋0⦌)) v

/-- The Morita category of a good symmetric monoidal infinity-category with its presentation and the
equivalence from the endomorphisms of its unit to the infinity-category. -/
theorem exists_moritaGammaPresentation_loops (n : ℕ) {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (hq : IsGood q) :
    let N : NUpleSimplicialSpace.{u + 1} 1 :=
      (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
        classifyingDiagram (underlying q : SSet.{u + 1})
    ∃ (Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1))
      (M : MoritaGammaPresentation q n Alg)
      (e₀ : ((M.algebras ⋙ underlyingSegal (n + 1)).obj (0 : ℕ)).Obj) (d : (Alg.obj (0 : ℕ)).Obj)
      (hd : ((M.toCategory.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e₀ = d)
      (w : (nFoldLoopGamma n Alg d).obj (1 : ℕ) ⟶ N),
      HigherCat.IsSymmetricMonoidal Alg ∧ Canon.IsInjectivelyFibrant (toGammaSpace Alg) ∧
      (∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (Alg.obj m)) ∧
      (∀ m, IsNUpleSegal (M.algebras.obj m)) ∧ IsDwyerKanEquivalence w ∧
      ∀ γ : ((nFoldLoopGamma n (M.algebras ⋙ underlyingSegal (n + 1)) e₀).obj (1 : ℕ)).Obj,
        ∃ s : N.Obj, M.IsUnderlyingObject γ s ∧
          IsEquivalentObj N ((((nFoldLoopGammaMap n M.toCategory hd).app (1 : ℕ) ≫ w).app
            (op fun _ => ⦋0⦌)).app (op ⦋0⦌) γ) s := by
  intro N
  have hsym := hq.isSymmetricMonoidal
  have hgood : ∀ (D : SSet.{u + 1}) (r : D ⟶ NDelta.{u + 1} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r :=
    fun D r => hq.hasGoodRelativeTensorProducts
  have := Rectification.quasicategory_underlying hsym
  have hN : Canon.IsInjectivelyFibrant N :=
    InfinityCat.isInjectivelyFibrant_classifyingDiagram_oneIndex
  have cN : IsCompleteNFoldSegal N :=
    (HigherCat.Bridge.isCompleteNFoldSegal_of_canon
      (Canon.isCompleteNFoldSegalSpace_classifyingDiagram (underlying q : SSet.{u + 1}))).of_iso
        (classifyingDiagramIso (underlying q : SSet.{u + 1}))
  obtain ⟨Y, ι, hι, sY, hprod, Z, χ₁, χ₂, kZ, -, kM, w₁, w₂, hval⟩ :=
    exists_algGamma_wholeValue hq n
  obtain ⟨Alg, i, hi, hsm, -, hfib, hcpl⟩ :=
    exists_fibrant_isMoritaGamma hsym hgood ⟨ι, hι⟩ sY hprod
  obtain ⟨α, hα, e₀, f, hf, hobj⟩ := exists_nFoldLoopGamma_tracked hN (underlyingComparison hsym)
    (Rectification.isLevelwiseWeakEquivalence_underlyingComparison hsym) sY kZ kM w₁ w₂
  let M : MoritaGammaPresentation q n Alg := ⟨Y, ι, i, hsym, hgood, hι, hi⟩
  let d : (Alg.obj (0 : ℕ)).Obj := objMap (i.app (0 : ℕ)) e₀
  let L := (nFoldLoopGammaMap n i (e := e₀) (e' := d) rfl).app (1 : ℕ)
  have hL : IsCompletion L := IsCompletion.nFoldLoopGammaMap_app i rfl (1 : ℕ) (hi _)
  have kN : ∀ K, SSet.KanComplex (N.obj K) := hN.kanComplex_obj
  -- the loops before completion are complete already
  have cL : IsCompleteNFoldSegal
      ((nFoldLoopGamma n (Y ⋙ underlyingSegal (n + 1)) e₀).obj (1 : ℕ)) :=
    (HigherCat.isCompleteNFoldSegal_iff_of_levelwise f
      (fun K => hL.1.1.kanComplex_obj 0 K.unop) kN fun K => (isWeakEquivalence_iff _).1 (hf K)).2 cN
  have wL : Canon.IsLevelwiseWeakEquivalence L := fun K => (isWeakEquivalence_iff _).2
    ((Checks.HomotopyCategory.isDwyerKanEquivalence_iff_forall_isWeakEquivalence cL hL.2.1 L).1
      hL.2.2 K)
  obtain ⟨w, hw, hwf⟩ := exists_extension_objMap hN wL hf
  refine ⟨Alg, M, e₀, d, rfl, w, hsm, hfib, hcpl, sY,
    isDwyerKanEquivalence_of_forall_isWeakEquivalence w
      (fun K => hL.2.1.2.1 K.unop) kN fun K => (isWeakEquivalence_iff _).1 (hw K), fun γ => ?_⟩
  obtain ⟨x, z, h₁, h₂, h₃⟩ := hobj γ
  let y := (((underlyingSegalCounit (n + 1)).app (Y.obj (1 : ℕ))).app _).app (op ⦋0⦌)
    (loopCell ((Y ⋙ underlyingSegal (n + 1)) ⋙ renumberFunctor n) e₀ γ)
  obtain ⟨s, hs, hxs⟩ := hval _ _ x (π₀_mk_app_map χ₁ (inv α).op h₁) (π₀_mk_app_map_inv χ₂ α h₂)
  refine ⟨s, hs.trans ?_, ?_⟩
  · refine Eq.trans (congrArg wholeValue ?_) (apply_map_of_isIso ((gammaAmbient V n).obj (1 : ℕ))
      (fun K z => wholeValue z) (inv α) (((ι.app (1 : ℕ)).app _).app (op ⦋0⦌) y))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((ι.app (1 : ℕ)).naturality (inv α).op) (op ⦋0⦌)) y
  · have := kN (op fun _ => ⦋0⦌)
    obtain ⟨E⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq (N.obj (op fun _ => ⦋0⦌))
      ((hwf γ).trans h₃)
    exact (isEquivalentObj_of_edge N E).trans_of_isNFoldSegal cN.1 hxs

end HigherBord
