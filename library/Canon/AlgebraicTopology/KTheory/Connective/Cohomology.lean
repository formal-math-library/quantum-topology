import Canon.AlgebraicTopology.KTheory.Connective.Basic
import Canon.AlgebraicTopology.SteenrodAlgebra.Basic
import Canon.AlgebraicTopology.SteenrodAlgebra.Subalgebra
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.AOne
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.DavisMahowald.KoComparison
import Canon.AlgebraicTopology.AdamsSpectralSequence.Resolution
import Canon.AlgebraicTopology.AdamsSpectralSequence.Indexing
import Canon.AlgebraicTopology.Spectrum.Symmetric.Connective
import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveSpectrum
import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSequence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Canon.AlgebraicTopology.Spectrum.Diagram.Basic


universe w v u v₁ u₁

open CategoryTheory MonoidalCategory Limits Pretriangulated

noncomputable section

namespace PointedTopCat

variable {J : Type u₁} [Category.{v₁} J] {X Y : J ⥤ PointedTopCat.{u}}

def diagramHomotopyFiberMap (f : X ⟶ Y) {d d' : J} (φ : d ⟶ d') :
    C((f.app d).right.hom.HomotopyFiber (X.obj d).pt,
      (f.app d').right.hom.HomotopyFiber (X.obj d').pt) :=
  have hn : ∀ x, (Y.map φ).right.hom ((f.app d).right.hom x) =
      (f.app d').right.hom ((X.map φ).right.hom x) := fun x =>
    congrArg (fun g : X.obj d ⟶ Y.obj d' => g.right.hom x) (f.naturality φ).symm
  have hb : (X.map φ).right.hom (X.obj d).pt = (X.obj d').pt :=
    congrArg (fun g : TopCat.of PUnit.{u + 1} ⟶ (X.obj d').right => g.hom PUnit.unit)
      (Under.w (X.map φ))
  { toFun := fun p => ⟨((Y.map φ).right.hom.comp p.1.1, (X.map φ).right.hom p.1.2),
      by rw [ContinuousMap.comp_apply, p.2.1, hn, hb],
      by rw [ContinuousMap.comp_apply, p.2.2, hn]⟩
    continuous_toFun := (((ContinuousMap.continuous_postcomp _).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk ((X.map φ).right.hom.continuous.comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }

def diagramHomotopyFiber (f : X ⟶ Y) : J ⥤ PointedTopCat.{u} where
  obj d := of ((f.app d).right.hom.HomotopyFiber (X.obj d).pt)
    ⟨(ContinuousMap.const unitInterval ((f.app d).right.hom (X.obj d).pt), (X.obj d).pt), rfl, rfl⟩
  map {d d'} φ := Under.homMk (TopCat.ofHom (diagramHomotopyFiberMap f φ)) (by
    have hb : (X.map φ).right.hom (X.obj d).pt = (X.obj d').pt :=
      congrArg (fun g : TopCat.of PUnit.{u + 1} ⟶ (X.obj d').right => g.hom PUnit.unit)
        (Under.w (X.map φ))
    refine TopCat.ext fun _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => ?_) hb)
    show (Y.map φ).right.hom ((f.app d).right.hom (X.obj d).pt) = (f.app d').right.hom _
    rw [← hb]
    exact congrArg (fun g : X.obj d ⟶ Y.obj d' => g.right.hom _) (f.naturality φ).symm)
  map_id _ := Under.UnderMorphism.ext (TopCat.ext fun _ => Subtype.ext (Prod.ext
    (ContinuousMap.ext fun _ => by
      simp only [diagramHomotopyFiberMap, CategoryTheory.Functor.map_id, Under.id_right,
        TopCat.hom_id, ContinuousMap.id_comp, ContinuousMap.id_apply, Prod.mk.eta, Subtype.coe_eta]
      rfl)
    (by
      simp only [diagramHomotopyFiberMap, CategoryTheory.Functor.map_id, Under.id_right,
        TopCat.hom_id, ContinuousMap.id_comp, ContinuousMap.id_apply, Prod.mk.eta, Subtype.coe_eta]
      rfl)))
  map_comp _ _ := Under.UnderMorphism.ext (TopCat.ext fun _ => Subtype.ext (Prod.ext
    (ContinuousMap.ext fun _ => by
      simp only [diagramHomotopyFiberMap, Functor.map_comp, Under.comp_right, TopCat.hom_comp,
        ContinuousMap.comp_assoc, ContinuousMap.comp_apply]
      rfl)
    (by
      simp only [diagramHomotopyFiberMap, Functor.map_comp, Under.comp_right, TopCat.hom_comp,
        ContinuousMap.comp_assoc, ContinuousMap.comp_apply]
      rfl)))

end PointedTopCat

namespace SymmetricSpectrum.HomotopySetting

section Generic

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) {D : Type u₁}
  [Category.{v₁} D] [Preadditive D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

abbrev IsConnectedBelow (n : ℤ) (X : D) : Prop :=
  ∀ k < n, IsZero ((S.trueHomotopyLift L k).obj X)

structure ConnectedCover (n : ℤ) (X : D) where
  cover : D
  toSelf : cover ⟶ X
  isConnectiveCover : S.IsConnectiveCover L n toSelf

variable {S L} in
def ConnectedCover.lift {n : ℤ} {X Y : D} (c : S.ConnectedCover L n X)
    (hY : S.IsConnectedBelow L n Y) (g : Y ⟶ X) : Y ⟶ c.cover :=
  (Equiv.ofBijective _ (c.isConnectiveCover.2 Y fun k hk => hY k (by omega))).symm g

end Generic

open SSet.SymmetricSpectrum

section Covers

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
  (S : HomotopySetting.{w} SSet.SymmetricSpectrum.{0}) (L : SSet.SymmetricSpectrum.{0} ⥤ D)
  [L.IsLocalization S.stableEquivalence]

structure RealKTheoryCovers [L.IsLocalization S.stableEquivalence] where
  bo : S.ConnectedCover L 1 (L.obj connectiveRealKTheory)
  bso : S.ConnectedCover L 2 (L.obj connectiveRealKTheory)
  bspin : S.ConnectedCover L 4 (L.obj connectiveRealKTheory)

abbrev BString := S.ConnectedCover L 8 (L.obj connectiveRealKTheory)

variable {S L}

def RealKTheoryCovers.bsoToBo (T : RealKTheoryCovers S L) : T.bso.cover ⟶ T.bo.cover :=
  T.bo.lift (fun k hk => T.bso.isConnectiveCover.1 k (by omega)) T.bso.toSelf

def RealKTheoryCovers.bspinToBso (T : RealKTheoryCovers S L) : T.bspin.cover ⟶ T.bso.cover :=
  T.bso.lift (fun k hk => T.bspin.isConnectiveCover.1 k (by omega)) T.bspin.toSelf

def RealKTheoryCovers.bstringToBspin (T : RealKTheoryCovers S L) (b : BString S L) :
    b.cover ⟶ T.bspin.cover :=
  T.bspin.lift (fun k hk => b.isConnectiveCover.1 k (by omega)) b.toSelf

end Covers

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (S : HomotopySetting.{w} SSet.SymmetricSpectrum.{0}) (L : SSet.SymmetricSpectrum.{0} ⥤ D)
  [L.IsLocalization S.stableEquivalence]

structure KuCofiberSequence [L.IsLocalization S.stableEquivalence]
    (_suspIso : S.susp ⋙ L ≅ L ⋙ shiftFunctor D (1 : ℤ)) where
  bu : S.ConnectedCover L 2 (L.obj connectiveComplexKTheory)
  j : L.obj connectiveComplexKTheory ⟶ L.obj (eilenbergMacLane ℤ)
  k : L.obj (eilenbergMacLane ℤ) ⟶ bu.cover⟦(1 : ℤ)⟧
  distinguished : Triangle.mk bu.toSelf j k ∈ distTriang D

end SymmetricSpectrum.HomotopySetting

namespace SteenrodAlgebra

abbrev eOne : Subalgebra (ZMod 2) (SteenrodAlgebra 2) := exteriorSubalgebra 2 1

abbrev DualTwo.EOneDual : Type := DualTwo.ProfileQuotient fun i => if (i : ℕ) ≤ 2 then 1 else 0

end SteenrodAlgebra

namespace ConnectiveKTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {K : ConnectiveKTheory} {S : SymmetricSpectrum.HomotopySetting.{w} OrthogonalSpectrum.{0}}
  {γ : OrthogonalSpectrum.{0} ⥤ C} [γ.IsLocalization S.stableEquivalence]
  {sphereIso : γ.obj S.sphere ≅ 𝟙_ C} {suspIso : S.susp ⋙ γ ≅ γ ⋙ shiftFunctor C (1 : ℤ)} {H : C}

structure AdamsTower.GSpectrum (A : K.AdamsTower S γ sphereIso suspIso H) (σ : ℕ) where
  two_le : 2 ≤ σ
  hz : C
  hz_eq_zero (k : ℤ) : k ≠ 0 → ∀ f : (𝟙_ C)⟦k⟧ ⟶ hz, f = 0
  hzπ₀ : ((𝟙_ C)⟦(0 : ℤ)⟧ ⟶ hz) ≃+ ℤ
  ψ : A.cover σ ⟶ hz⟦(2 : ℤ)⟧
  bijective_π₂ : Function.Bijective fun f : (𝟙_ C)⟦(2 : ℤ)⟧ ⟶ A.cover σ => f ≫ ψ
  obj : C
  ι : obj ⟶ A.cover σ
  δ : hz⟦(2 : ℤ)⟧ ⟶ obj⟦(1 : ℤ)⟧
  distinguished : Triangle.mk ι ψ δ ∈ distTriang C

end ConnectiveKTheory
