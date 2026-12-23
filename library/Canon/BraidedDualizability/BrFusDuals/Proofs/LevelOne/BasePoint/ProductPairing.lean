/-
The pairing of the two product algebras of an object and the vector spaces.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Restriction
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing

/-!
# The pairing of the product algebras at an object

A pairing composed with a monoidal functor that keeps the central functors is a pairing. The
extension of the central functor of the opposite of the product algebra of the vector spaces and
`Y` is such a functor on the product algebra of `Y` and the vector spaces, and since both are
free over `Y` the resulting pairing is an equivalence.

* `BraidedDualizability.LevelOne.pairingPrecomp`: composition with a functor of central algebras.
* `BraidedDualizability.LevelOne.exists_productAlg_pairing`: the pairing of the product algebras.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.LevelOne

section Generic

variable {D E K : Type*} [Category D] [MonoidalCategory D] [Category E] [MonoidalCategory E]
  [Category K] [MonoidalCategory K]

/-- Crossings respected by two functors are respected by their composite. -/
theorem crossing_comp_functor (F : D ⥤ E) [F.Monoidal] (G : E ⥤ K) [G.Monoidal] {X d : D}
    {Y : E} {R : K} (i : F.obj X ⟶ Y) (σ : X ⊗ d ⟶ d ⊗ X)
    (τ : Y ⊗ F.obj d ⟶ F.obj d ⊗ Y) (g : G.obj Y ⟶ R)
    (β : R ⊗ G.obj (F.obj d) ⟶ G.obj (F.obj d) ⊗ R)
    (hF : F.map σ ≫ δ F d X ≫ F.obj d ◁ i = δ F X d ≫ i ▷ F.obj d ≫ τ)
    (hG : G.map τ ≫ δ G (F.obj d) Y ≫ G.obj (F.obj d) ◁ g =
      δ G Y (F.obj d) ≫ g ▷ G.obj (F.obj d) ≫ β) :
    (F ⋙ G).map σ ≫ δ (F ⋙ G) d X ≫ (F ⋙ G).obj d ◁ (G.map i ≫ g) =
      δ (F ⋙ G) X d ≫ (G.map i ≫ g) ▷ (F ⋙ G).obj d ≫ β := by
  simp only [comp_δ, Functor.comp_map, Functor.comp_obj, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [δ_natural_right_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
    hF]
  simp only [Functor.map_comp, Category.assoc]
  rw [hG, ← δ_natural_left_assoc]

end Generic

variable {k : Type u} [Field k]

section Precomp

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {C : Canon.CentralAlgebra A B}
  {D E : Canon.CentralAlgebra B A} (h : Canon.CentralAlgebra.MopPairing C E)
  (F : D.carrier ⥤ E.carrier) [F.Monoidal] (hF : IsCocontinuousLinear k F)
  (il : D.leftFunctor ⋙ F ≅ E.leftFunctor) (hil : NatTrans.IsMonoidal il.hom)
  (hl : ∀ (b : B.carrier) (d : D.carrier),
    F.map ((D.central.left.obj b).2.β d).hom ≫ δ F d _ ≫ F.obj d ◁ il.hom.app b =
      δ F _ d ≫ il.hom.app b ▷ F.obj d ≫ ((E.central.left.obj b).2.β (F.obj d)).hom)
  (ir : D.rightFunctor ⋙ F ≅ E.rightFunctor) (hir : NatTrans.IsMonoidal ir.hom)
  (hr : ∀ (a : A.carrier) (d : D.carrier),
    F.map ((D.central.right.obj a).2.β d).hom ≫ δ F d _ ≫ F.obj d ◁ ir.hom.app a =
      δ F _ d ≫ ir.hom.app a ▷ F.obj d ≫ ((E.central.right.obj a).2.β (F.obj d)).hom)

/-- A pairing after a monoidal functor that keeps both central functors. -/
def pairingPrecomp : Canon.CentralAlgebra.MopPairing C D where
  functor := F ⋙ h.functor
  monoidal := inferInstance
  cocontinuous := by
    have hc := IsCocontinuousLinear.comp k hF (⟨h.cocontinuous.additive, h.cocontinuous.linear,
      h.cocontinuous.preservesColimits⟩ :
      IsCocontinuousLinear k (h.functor ⋙ unmopFunctor C.carrier))
    exact ⟨hc.1, hc.2.1, hc.2.2⟩
  leftIso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight il h.functor ≪≫ h.leftIso
  leftIso_isMonoidal := by
    have := hil
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  leftIso_crossing b d := by
    have e : ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight il h.functor ≪≫
        h.leftIso).hom.app b = h.functor.map (il.hom.app b) ≫ h.leftIso.hom.app b := by
      simp
    rw [e]
    exact crossing_comp_functor F h.functor (il.hom.app b) _ _ _ _ (hl b d)
      (h.leftIso_crossing b (F.obj d))
  rightIso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ir h.functor ≪≫ h.rightIso
  rightIso_isMonoidal := by
    have := hir
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  rightIso_crossing a d := by
    have e : ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ir h.functor ≪≫
        h.rightIso).hom.app a = h.functor.map (ir.hom.app a) ≫ h.rightIso.hom.app a := by
      simp
    rw [e]
    exact crossing_comp_functor F h.functor (ir.hom.app a) _ _ _ _ (hr a d)
      (h.rightIso_crossing a (F.obj d))

end Precomp

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided

attribute [local instance] instMonoidalCarrierBrAlgRightFunctor
  instMonoidalCarrierBrAlgLeftFunctor

section Products

variable {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W} {D : CentralAlg X Y}
  (e : PairExtension π D.functor)

/-- The extension carries the braiding with an image of a pair to the crossing of that image. -/
theorem crossing_extension (p : X.carrier × Y.bop.carrier) (d : W.carrier) :
    (TwoCells.underlying e).map (β_ (π.functor.obj p) d).hom ≫
        δ (TwoCells.underlying e) d (π.functor.obj p) ≫
          (TwoCells.underlying e).obj d ◁ (e.iso.hom.app p).f =
      δ (TwoCells.underlying e) (π.functor.obj p) d ≫
        (e.iso.hom.app p).f ▷ (TwoCells.underlying e).obj d ≫
          ((D.functor.obj p).2.β ((TwoCells.underlying e).obj d)).hom := by
  have hb := congrArg Center.Hom.f (e.map_braiding (π.functor.obj p) d)
  have hι := (e.iso.hom.app p).comm ((TwoCells.underlying e).obj d)
  have h₁ : (δ e.functor (π.functor.obj p) d).f ≫ (μ e.functor (π.functor.obj p) d).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.δ_μ e.functor (π.functor.obj p) d)
  have h₂ : (μ e.functor d (π.functor.obj p)).f ≫ (δ e.functor d (π.functor.obj p)).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.μ_δ e.functor d (π.functor.obj p))
  have hb' : (e.functor.map (β_ (π.functor.obj p) d).hom).f ≫
      (δ e.functor d (π.functor.obj p)).f =
      (δ e.functor (π.functor.obj p) d).f ≫
        ((e.functor.obj (π.functor.obj p)).2.β ((TwoCells.underlying e).obj d)).hom := by
    have h := congrArg (fun t => (δ e.functor (π.functor.obj p) d).f ≫ t ≫
      (δ e.functor d (π.functor.obj p)).f) hb
    simp only [Center.comp_f, Category.assoc] at h
    rw [reassoc_of% h₁] at h
    refine h.trans (congrArg ((δ e.functor (π.functor.obj p) d).f ≫ ·) ?_)
    exact (congrArg (_ ≫ ·) h₂).trans (Category.comp_id _)
  have hδ : ∀ a b : W.carrier, δ (TwoCells.underlying e) a b = (δ e.functor a b).f :=
    fun a b => Category.comp_id _
  rw [hδ, hδ]
  refine (congrArg (fun t => t ≫ _) hb').trans ?_ |> (Category.assoc _ _ _).symm.trans
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hι.symm)

/-- The extension between the underlying central algebras. -/
def extensionFunctor : (alg (TwoCells.productAlg π)).carrier ⥤ (alg D).carrier :=
  TwoCells.underlying e

instance : (extensionFunctor e).Monoidal :=
  (inferInstance : (TwoCells.underlying e).Monoidal)

/-- The central functor of the product algebra on the first factor is monoidal. -/
local instance leftProductMonoidal : (alg (TwoCells.productAlg π)).leftFunctor.Monoidal :=
  instMonoidalCarrierBrAlgLeftFunctor (TwoCells.productAlg π)

/-- The central functor of the product algebra on the second factor is monoidal. -/
local instance rightProductMonoidal : (alg (TwoCells.productAlg π)).rightFunctor.Monoidal :=
  instMonoidalCarrierBrAlgRightFunctor (TwoCells.productAlg π)

/-- The agreement of the extension on the first factor, under the forgetful functor. -/
def extensionLeftIso : (alg (TwoCells.productAlg π)).leftFunctor ⋙ extensionFunctor e ≅
    (alg D).leftFunctor :=
  NatIso.ofComponents (fun x => (Center.forget D.carrier).mapIso (e.iso.app (x, 𝟙_ _)))
    fun {_ _} f =>
      congrArg Center.Hom.f (e.iso.hom.naturality (Prod.mkHom f (𝟙 (𝟙_ Y.bop.carrier))))

/-- The agreement of the extension on the second factor, under the forgetful functor. -/
def extensionRightIso : (alg (TwoCells.productAlg π)).rightFunctor ⋙ extensionFunctor e ≅
    (alg D).rightFunctor :=
  NatIso.ofComponents (fun y => (Center.forget D.carrier).mapIso (e.iso.app (𝟙_ _, y)))
    fun {_ _} g =>
      congrArg Center.Hom.f (e.iso.hom.naturality (Prod.mkHom (𝟙 (𝟙_ X.carrier)) g))

/-- The agreement on the first factor is monoidal. -/
theorem isMonoidal_extensionLeftIso : NatTrans.IsMonoidal (extensionLeftIso e).hom := by
  have := e.isMonoidal_iso
  have h : NatTrans.IsMonoidal (Functor.whiskerRight
      (Functor.whiskerLeft (Prod.sectL X.carrier (𝟙_ Y.bop.carrier)) e.iso.hom)
      (Center.forget D.carrier)) := inferInstance
  refine ⟨?_, fun x x' => ?_⟩
  · refine Eq.trans ?_ (h.unit.trans rfl)
    refine congrArg (· ≫ _) ?_
    change (𝟙 _ ≫ (ε e.functor).f) ≫ (e.functor.map (𝟙 _ ≫
        ((𝟙 _ ≫ ε π.functor) ≫ π.functor.map (ε (Prod.sectL X.carrier (𝟙_ Y.bop.carrier)))))).f =
      𝟙 _ ≫ ((ε e.functor ≫ e.functor.map (ε π.functor)) ≫
        e.functor.map (π.functor.map (ε (Prod.sectL X.carrier (𝟙_ Y.bop.carrier))))).f
    simp
  · refine Eq.trans ?_ ((h.tensor x x').trans rfl)
    refine congrArg (· ≫ _) ?_
    change (𝟙 _ ≫ (μ e.functor _ _).f) ≫ (e.functor.map (𝟙 _ ≫
        ((𝟙 _ ≫ μ π.functor _ _) ≫
          π.functor.map (μ (Prod.sectL X.carrier (𝟙_ Y.bop.carrier)) x x')))).f =
      𝟙 _ ≫ ((μ e.functor _ _ ≫ e.functor.map (μ π.functor _ _)) ≫
        e.functor.map (π.functor.map (μ (Prod.sectL X.carrier (𝟙_ Y.bop.carrier)) x x'))).f
    simp only [Center.tensor_fst, prodMonoidal_tensorObj, Category.id_comp, Functor.map_comp,
      Center.comp_f, Category.assoc]
    exact congrArg (· ≫ _) (Category.id_comp _)

/-- The agreement on the second factor is monoidal. -/
theorem isMonoidal_extensionRightIso : NatTrans.IsMonoidal (extensionRightIso e).hom := by
  have := e.isMonoidal_iso
  have h : NatTrans.IsMonoidal (Functor.whiskerRight
      (Functor.whiskerLeft (Prod.sectR (𝟙_ X.carrier) Y.bop.carrier) e.iso.hom)
      (Center.forget D.carrier)) := inferInstance
  refine ⟨?_, fun x x' => ?_⟩
  · refine Eq.trans ?_ (h.unit.trans rfl)
    refine congrArg (· ≫ _) ?_
    change (𝟙 _ ≫ (ε e.functor).f) ≫ (e.functor.map (𝟙 _ ≫
        ((𝟙 _ ≫ ε π.functor) ≫ π.functor.map (ε (Prod.sectR (𝟙_ X.carrier) Y.bop.carrier))))).f =
      𝟙 _ ≫ ((ε e.functor ≫ e.functor.map (ε π.functor)) ≫
        e.functor.map (π.functor.map (ε (Prod.sectR (𝟙_ X.carrier) Y.bop.carrier)))).f
    simp
  · refine Eq.trans ?_ ((h.tensor x x').trans rfl)
    refine congrArg (· ≫ _) ?_
    change (𝟙 _ ≫ (μ e.functor _ _).f) ≫ (e.functor.map (𝟙 _ ≫
        ((𝟙 _ ≫ μ π.functor _ _) ≫
          π.functor.map (μ (Prod.sectR (𝟙_ X.carrier) Y.bop.carrier) x x')))).f =
      𝟙 _ ≫ ((μ e.functor _ _ ≫ e.functor.map (μ π.functor _ _)) ≫
        e.functor.map (π.functor.map (μ (Prod.sectR (𝟙_ X.carrier) Y.bop.carrier) x x'))).f
    simp only [Center.tensor_fst, prodMonoidal_tensorObj, Category.id_comp, Functor.map_comp,
      Center.comp_f, Category.assoc]
    exact congrArg (· ≫ _) (Category.id_comp _)

/-- A pairing with a central algebra gives one with the product algebra. -/
def productPairing {C : Canon.CentralAlgebra (br Y) (br X)}
    (h : Canon.CentralAlgebra.MopPairing C (alg D)) :
    Canon.CentralAlgebra.MopPairing C (alg (TwoCells.productAlg π)) :=
  pairingPrecomp h (extensionFunctor e) e.isCocontinuousLinear (extensionLeftIso e)
    (isMonoidal_extensionLeftIso e) (fun x d => crossing_extension e (x, 𝟙_ _) d)
    (extensionRightIso e) (isMonoidal_extensionRightIso e)
    (fun y d => crossing_extension e (𝟙_ _, y) d)

end Products



/-- The product algebras of the vector spaces and `Y` and of `Y` and the vector spaces are paired
by an equivalence. -/
theorem exists_productAlg_pairing {Y W W' : BrTensCat k}
    (π : BrTensCat.Product (BrTensCat.vect k) Y.bop W)
    (π' : BrTensCat.Product Y (BrTensCat.vect k).bop W') :
    ∃ h : Canon.CentralAlgebra.MopPairing (alg (TwoCells.productAlg π))
      (alg (TwoCells.productAlg π')), h.functor.IsEquivalence := by
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π'
    (mopAlg (TwoCells.productAlg π))
  let h := productPairing e (mopAlgPairing (TwoCells.productAlg π))
  refine ⟨h, ?_⟩
  let C := TwoCells.productAlg π
  have := isEquivalence_right_productAlg π
  let R : Y.carrier ⥤ C.carrier := C.right ⋙ Center.forget C.carrier
  have : R.IsEquivalence := isEquivalence_right_productAlg π
  have : (mopFunctor C.carrier).IsEquivalence :=
    (CategoryTheory.MonoidalOpposite.mopEquiv C.carrier).isEquivalence_functor
  have hR : (R ⋙ mopFunctor C.carrier).IsEquivalence :=
    Functor.isEquivalence_trans R (mopFunctor C.carrier)
  let L : Y.carrier ⥤ (TwoCells.productAlg π').carrier :=
    (TwoCells.productAlg π').left ⋙ Center.forget (TwoCells.productAlg π').carrier
  have := isEquivalence_left_productAlg π'
  have : L.IsEquivalence := isEquivalence_left_productAlg π'
  let H : (TwoCells.productAlg π').carrier ⥤ C.carrierᴹᵒᵖ := h.functor
  let i : R ⋙ mopFunctor C.carrier ≅ L ⋙ H := h.leftIso.symm
  have : (L ⋙ H).IsEquivalence := Functor.isEquivalence_of_iso i
  exact (Functor.isEquivalence_of_comp_left L H :)

end BraidedDualizability.LevelOne

end
