import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositionTransport
import Canon.Lemmas.BraidedDualizability.ReverseBraided
import Canon.Other.Proofs.HigherCategory.BraidedMorita.HigherProduct
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear

/-!
# Central algebras restricted along braided functors

A central algebra over `A'`, `B` is one over `A`, `B` along a braided cocontinuous linear functor
`A ⥤ A'`, and likewise on the second side. Compositions and products of central algebras are
kept by restriction on the outer sides, with the same projection and the same pairing.

## Main definitions

* `BraidedDualizability.Objects.restrictSource`, `restrictTarget`: the restricted algebras.
* `BraidedDualizability.Objects.compositionRestrictSource`, `compositionRestrictTarget`
* `BraidedDualizability.Objects.productRestrictSource`, `productRestrictTarget`
* `BraidedDualizability.CentralStructureIso.productFactors`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability

universe u

variable {k : Type u} [Field k] {A A₁ B B₁ : Canon.BraidedTensorCat.{u, u, u + 1} k}

namespace Objects

/-- Whiskering a monoidal transformation by a monoidal functor, rebracketed, is monoidal. -/
theorem isMonoidal_whisker_rebracket {P Q R R' S Z : Type*} [Category P] [MonoidalCategory P]
    [Category Q] [MonoidalCategory Q] [Category R] [MonoidalCategory R] [Category R']
    [MonoidalCategory R'] [Category S] [MonoidalCategory S] [Category Z] [MonoidalCategory Z]
    (F : P ⥤ Q) [F.Monoidal] {L : Q ⥤ R} [L.Monoidal] {K : R ⥤ Z} [K.Monoidal] {L' : Q ⥤ R'}
    [L'.Monoidal] {J : R' ⥤ S} [J.Monoidal] {K' : S ⥤ Z} [K'.Monoidal]
    (τ : L ⋙ K ⟶ (L' ⋙ J) ⋙ K') [h : NatTrans.IsMonoidal τ]
    (τ' : (F ⋙ L) ⋙ K ⟶ ((F ⋙ L') ⋙ J) ⋙ K') (hτ : ∀ x, τ'.app x = τ.app (F.obj x)) :
    NatTrans.IsMonoidal τ' where
  unit := by
    have e := (NatTrans.IsMonoidal.unit (τ := Functor.whiskerLeft F τ))
    simpa [hτ, Functor.LaxMonoidal.comp_ε, ← Functor.map_comp] using e
  tensor x y := by
    have e := (NatTrans.IsMonoidal.tensor (τ := Functor.whiskerLeft F τ) x y)
    simpa [hτ, Functor.LaxMonoidal.comp_μ, ← Functor.map_comp] using e

/-- A monoidal transformation after a monoidal square, rebracketed, is monoidal. -/
theorem isMonoidal_square_rebracket {P P₁ Q R S Z : Type*} [Category P] [MonoidalCategory P]
    [Category P₁] [MonoidalCategory P₁] [Category Q] [MonoidalCategory Q] [Category R]
    [MonoidalCategory R] [Category S] [MonoidalCategory S] [Category Z] [MonoidalCategory Z]
    {K : P ⥤ Q} [K.Monoidal] {H : Q ⥤ R} [H.Monoidal] {G : P ⥤ P₁} [G.Monoidal] {K₁ : P₁ ⥤ R}
    [K₁.Monoidal] {L : R ⥤ S} [L.Monoidal] {J : S ⥤ Z} [J.Monoidal] {M : P₁ ⥤ Z} [M.Monoidal]
    {M' : P ⥤ Z} [M'.Monoidal] (ψ : K ⋙ H ⟶ G ⋙ K₁) [NatTrans.IsMonoidal ψ]
    (τ : K₁ ⋙ L ⋙ J ⟶ M) [NatTrans.IsMonoidal τ] (ι : G ⋙ M ⟶ M') [NatTrans.IsMonoidal ι]
    (τ' : K ⋙ (H ⋙ L) ⋙ J ⟶ M')
    (hτ : ∀ x, τ'.app x = J.map (L.map (ψ.app x)) ≫ τ.app (G.obj x) ≫ ι.app x) :
    NatTrans.IsMonoidal τ' where
  unit := by
    have e₁ := congrArg (fun t => J.map (L.map t)) (NatTrans.IsMonoidal.unit (τ := ψ))
    have e₂ := NatTrans.IsMonoidal.unit (τ := τ)
    have e₃ := NatTrans.IsMonoidal.unit (τ := ι)
    have e₄ := τ.naturality (ε G)
    simp only [Functor.LaxMonoidal.comp_ε, Functor.map_comp, Functor.comp_map, Category.assoc]
      at e₁ e₂ e₃ e₄
    simp only [Functor.LaxMonoidal.comp_ε, Functor.map_comp, Functor.comp_map, Category.assoc, hτ]
    rw [reassoc_of% e₁, reassoc_of% e₄, reassoc_of% e₂, e₃]
  tensor x y := by
    have e₁ := congrArg (fun t => J.map (L.map t)) (NatTrans.IsMonoidal.tensor (τ := ψ) x y)
    have e₂ := NatTrans.IsMonoidal.tensor (τ := τ) (G.obj x) (G.obj y)
    have e₃ := NatTrans.IsMonoidal.tensor (τ := ι) x y
    have e₄ := τ.naturality (μ G x y)
    simp only [Functor.LaxMonoidal.comp_μ, Functor.map_comp, Functor.comp_map, Category.assoc]
      at e₁ e₂ e₃ e₄
    simp only [Functor.LaxMonoidal.comp_μ, Functor.map_comp, Functor.comp_map, Category.assoc, hτ]
    rw [reassoc_of% e₁]
    simp only [Functor.comp_obj, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
    rw [← Functor.map_comp_assoc J, ← Functor.LaxMonoidal.μ_natural, Functor.map_comp_assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc]
    rw [reassoc_of% e₄, reassoc_of% e₂, e₃]

/-- Rebracketing a pair of composites of monoidal functors. -/
noncomputable def prodRebracket {P P' Q Q' R R' S S' Z : Type*} [Category P] [Category P']
    [Category Q] [Category Q'] [Category R] [Category R'] [Category S] [Category S'] [Category Z]
    (F : P ⥤ Q) (F' : P' ⥤ Q') (L : Q ⥤ R) (L' : Q' ⥤ R') (J : R ⥤ S) (J' : R' ⥤ S')
    (K : S × S' ⥤ Z) :
    F.prod F' ⋙ (L ⋙ J).prod (L' ⋙ J') ⋙ K ≅ ((F ⋙ L) ⋙ J).prod ((F' ⋙ L') ⋙ J') ⋙ K :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- Rebracketing a pair of composites of monoidal functors is monoidal. -/
instance isMonoidal_prodRebracket {P P' Q Q' R R' S S' Z : Type*} [Category P] [Category P']
    [Category Q] [Category Q'] [Category R] [Category R'] [Category S] [Category S'] [Category Z]
    [MonoidalCategory P] [MonoidalCategory P'] [MonoidalCategory Q] [MonoidalCategory Q']
    [MonoidalCategory R] [MonoidalCategory R'] [MonoidalCategory S] [MonoidalCategory S']
    [MonoidalCategory Z] (F : P ⥤ Q) (F' : P' ⥤ Q') (L : Q ⥤ R) (L' : Q' ⥤ R') (J : R ⥤ S)
    (J' : R' ⥤ S') (K : S × S' ⥤ Z) [F.Monoidal] [F'.Monoidal] [L.Monoidal] [L'.Monoidal]
    [J.Monoidal] [J'.Monoidal] [K.Monoidal] :
    NatTrans.IsMonoidal (prodRebracket F F' L L' J J' K).hom where
  unit := by
    simp only [prodRebracket, prodMonoidal_tensorUnit, Functor.comp_obj, Functor.prod_obj,
      Functor.LaxMonoidal.comp_ε, Functor.comp_map, Functor.prod_map, Functor.prod_ε_fst,
      Functor.prod_ε_snd, Category.assoc, Category.comp_id, NatIso.ofComponents_hom_app,
      Iso.refl_hom, ← Functor.map_comp]
    exact congrArg (fun m => ε K ≫ K.map m) (Prod.hom_ext (by simp [Functor.LaxMonoidal.comp_ε])
      (by simp [Functor.LaxMonoidal.comp_ε]))
  tensor x y := by
    simp only [prodRebracket, Functor.comp_obj, Functor.prod_obj, prodMonoidal_tensorObj,
      Functor.LaxMonoidal.comp_μ, Functor.comp_map, Functor.prod_map, Functor.prod_μ_fst,
      Functor.prod_μ_snd, Category.assoc, Category.comp_id, Category.id_comp,
      NatIso.ofComponents_hom_app, Iso.refl_hom, tensorHom_id, id_whiskerRight, ← Functor.map_comp]
    exact congrArg (fun m => μ K _ _ ≫ K.map m) (Prod.hom_ext
      (by simp [Functor.LaxMonoidal.comp_μ]) (by simp [Functor.LaxMonoidal.comp_μ]))

variable (C : Canon.CentralAlgebra A₁ B) (F : A.carrier ⥤ A₁.carrier) [F.Braided]

/-- A central algebra with its first side restricted along a braided functor. -/
@[reducible]
noncomputable def restrictSource (hF : Canon.IsCocontinuousLinear k F) :
    Canon.CentralAlgebra A B where
  toTensorCat := C.toTensorCat
  central :=
    { left := F ⋙ C.central.left
      right := C.central.right
      right_braided := C.central.right_braided
      centralize := fun a b => C.central.centralize (F.obj a) b
      left_additive :=
        (hF.comp ⟨C.central.left_additive, C.central.left_linear,
          C.central.left_preservesColimits⟩).additive
      left_linear :=
        (hF.comp ⟨C.central.left_additive, C.central.left_linear,
          C.central.left_preservesColimits⟩).linear
      left_preservesColimits :=
        (hF.comp ⟨C.central.left_additive, C.central.left_linear,
          C.central.left_preservesColimits⟩).preservesColimits
      right_additive := C.central.right_additive
      right_linear := C.central.right_linear
      right_preservesColimits := C.central.right_preservesColimits }

variable (D : Canon.CentralAlgebra A B₁) (G : B.carrier ⥤ B₁.carrier) [G.Braided]

/-- A central algebra with its second side restricted along a braided functor. -/
@[reducible]
noncomputable def restrictTarget (hG : Canon.IsCocontinuousLinear k G) :
    Canon.CentralAlgebra A B where
  toTensorCat := D.toTensorCat
  central :=
    { left := D.central.left
      right := G ⋙ D.central.right
      right_braided := fun x y => by
        have h := D.central.right_braided (G.obj x) (G.obj y)
        simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← Functor.map_comp,
          μ_map_braiding_inv]
        simp only [Functor.map_comp, reassoc_of% h]
        rfl
      centralize := fun a b => D.central.centralize a (G.obj b)
      left_additive := D.central.left_additive
      left_linear := D.central.left_linear
      left_preservesColimits := D.central.left_preservesColimits
      right_additive :=
        (hG.comp ⟨D.central.right_additive, D.central.right_linear,
          D.central.right_preservesColimits⟩).additive
      right_linear :=
        (hG.comp ⟨D.central.right_additive, D.central.right_linear,
          D.central.right_preservesColimits⟩).linear
      right_preservesColimits :=
        (hG.comp ⟨D.central.right_additive, D.central.right_linear,
          D.central.right_preservesColimits⟩).preservesColimits }

variable {E : Canon.BraidedTensorCat.{u, u, u + 1} k}

/-- A composition with the outer first side restricted. -/
noncomputable def compositionRestrictSource {C' : Canon.CentralAlgebra A₁ B}
    {D' : Canon.CentralAlgebra B E} {T : Canon.CentralAlgebra A₁ E}
    (γ : Canon.CentralAlgebraComposition C' D' T) (hF : Canon.IsCocontinuousLinear k F) :
    Canon.CentralAlgebraComposition (restrictSource C' F hF) D' (restrictSource T F hF) where
  proj := γ.proj
  monoidal := γ.monoidal
  cocontinuousBilinear := γ.cocontinuousBilinear
  middle := γ.middle
  middle_isMonoidal := γ.middle_isMonoidal
  middle_crossing := γ.middle_crossing
  leftIso := Functor.isoWhiskerLeft F γ.leftIso
  leftIso_isMonoidal := by
    have := γ.leftIso_isMonoidal
    exact isMonoidal_whisker_rebracket F γ.leftIso.hom _ fun _ => rfl
  leftIso_crossing a p := γ.leftIso_crossing (F.obj a) p
  rightIso := γ.rightIso
  rightIso_isMonoidal := γ.rightIso_isMonoidal
  rightIso_crossing := γ.rightIso_crossing
  universal := γ.universal

/-- A composition with the outer second side restricted. -/
noncomputable def compositionRestrictTarget {C' : Canon.CentralAlgebra A E}
    {D' : Canon.CentralAlgebra E B₁} {T : Canon.CentralAlgebra A B₁}
    (γ : Canon.CentralAlgebraComposition C' D' T) (hG : Canon.IsCocontinuousLinear k G) :
    Canon.CentralAlgebraComposition C' (restrictTarget D' G hG) (restrictTarget T G hG) where
  proj := γ.proj
  monoidal := γ.monoidal
  cocontinuousBilinear := γ.cocontinuousBilinear
  middle := γ.middle
  middle_isMonoidal := γ.middle_isMonoidal
  middle_crossing := γ.middle_crossing
  leftIso := γ.leftIso
  leftIso_isMonoidal := γ.leftIso_isMonoidal
  leftIso_crossing := γ.leftIso_crossing
  rightIso := Functor.isoWhiskerLeft G γ.rightIso
  rightIso_isMonoidal := by
    have := γ.rightIso_isMonoidal
    exact isMonoidal_whisker_rebracket G γ.rightIso.hom _ fun _ => rfl
  rightIso_crossing e p := γ.rightIso_crossing (G.obj e) p
  universal := γ.universal

section Product

variable {A' A₁' B' B₁' PA PA₁ PB PB₁ : Canon.BraidedTensorCat.{u, u, u + 1} k}

/-- A product of central algebras with the first sides restricted along braided functors that
commute with the products. -/
noncomputable def productRestrictSource {πA : Canon.BraidedTensorCatProduct A A' PA}
    {πA₁ : Canon.BraidedTensorCatProduct A₁ A₁' PA₁} {πB : Canon.BraidedTensorCatProduct B B' PB}
    {C' : Canon.CentralAlgebra A₁ B} {D' : Canon.CentralAlgebra A₁' B'}
    {T : Canon.CentralAlgebra PA₁ PB} (π : Canon.CentralAlgebraProduct πA₁ πB C' D' T)
    {F' : A'.carrier ⥤ A₁'.carrier} [F'.Braided] {H : PA.carrier ⥤ PA₁.carrier} [H.Braided]
    (ψ : πA.box ⋙ H ≅ F.prod F' ⋙ πA₁.box) [NatTrans.IsMonoidal ψ.hom]
    (hF : Canon.IsCocontinuousLinear k F) (hF' : Canon.IsCocontinuousLinear k F')
    (hH : Canon.IsCocontinuousLinear k H) :
    Canon.CentralAlgebraProduct πA πB (restrictSource C' F hF) (restrictSource D' F' hF')
      (restrictSource T H hH) where
  toTensorCatProduct := π.toTensorCatProduct
  leftIso := NatIso.ofComponents
    (fun x => T.leftFunctor.mapIso (ψ.app x) ≪≫ π.leftIso.app (F.obj x.1, F'.obj x.2))
    (fun {x y} f => by
      have h₁ := ψ.hom.naturality f
      have h₂ := π.leftIso.hom.naturality (Prod.mkHom (F.map f.1) (F'.map f.2))
      change T.leftFunctor.map (H.map (πA.box.map f)) ≫ T.leftFunctor.map (ψ.hom.app y) ≫ _ =
        (T.leftFunctor.map (ψ.hom.app x) ≫ _) ≫ _
      rw [← Functor.map_comp_assoc, show H.map (πA.box.map f) ≫ ψ.hom.app y = _ from h₁,
        Functor.map_comp_assoc, Category.assoc]
      exact congrArg (T.leftFunctor.map (ψ.hom.app x) ≫ ·) h₂)
  leftIso_isMonoidal := by
    have := π.leftIso_isMonoidal
    refine isMonoidal_square_rebracket (L := T.central.left) (J := Canon.DrinfeldCenter.forget _)
      ψ.hom π.leftIso.hom (prodRebracket F F' C'.central.left D'.central.left
        (Canon.DrinfeldCenter.forget _) (Canon.DrinfeldCenter.forget _) π.box).hom _ fun x => ?_
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  leftIso_crossing x p := by
    have h := (T.central.left.map (ψ.hom.app x)).comm (π.box.obj p)
    exact crossing_comp h.symm (π.leftIso_crossing (F.obj x.1, F'.obj x.2) p)
  rightIso := π.rightIso
  rightIso_isMonoidal := π.rightIso_isMonoidal
  rightIso_crossing := π.rightIso_crossing

/-- A product of central algebras with the second sides restricted along braided functors that
commute with the products. -/
noncomputable def productRestrictTarget {πA : Canon.BraidedTensorCatProduct A A' PA}
    {πB : Canon.BraidedTensorCatProduct B B' PB}
    {πB₁ : Canon.BraidedTensorCatProduct B₁ B₁' PB₁}
    {C' : Canon.CentralAlgebra A B₁} {D' : Canon.CentralAlgebra A' B₁'}
    {T : Canon.CentralAlgebra PA PB₁} (π : Canon.CentralAlgebraProduct πA πB₁ C' D' T)
    {G' : B'.carrier ⥤ B₁'.carrier} [G'.Braided] {H : PB.carrier ⥤ PB₁.carrier} [H.Braided]
    (ψ : πB.box ⋙ H ≅ G.prod G' ⋙ πB₁.box) [NatTrans.IsMonoidal ψ.hom]
    (hG : Canon.IsCocontinuousLinear k G) (hG' : Canon.IsCocontinuousLinear k G')
    (hH : Canon.IsCocontinuousLinear k H) :
    Canon.CentralAlgebraProduct πA πB (restrictTarget C' G hG) (restrictTarget D' G' hG')
      (restrictTarget T H hH) where
  toTensorCatProduct := π.toTensorCatProduct
  leftIso := π.leftIso
  leftIso_isMonoidal := π.leftIso_isMonoidal
  leftIso_crossing := π.leftIso_crossing
  rightIso := NatIso.ofComponents
    (fun x => T.rightFunctor.mapIso (ψ.app x) ≪≫ π.rightIso.app (G.obj x.1, G'.obj x.2))
    (fun {x y} f => by
      have h₁ := ψ.hom.naturality f
      have h₂ := π.rightIso.hom.naturality (Prod.mkHom (G.map f.1) (G'.map f.2))
      change T.rightFunctor.map (H.map (πB.box.map f)) ≫ T.rightFunctor.map (ψ.hom.app y) ≫ _ =
        (T.rightFunctor.map (ψ.hom.app x) ≫ _) ≫ _
      rw [← Functor.map_comp_assoc, show H.map (πB.box.map f) ≫ ψ.hom.app y = _ from h₁,
        Functor.map_comp_assoc, Category.assoc]
      exact congrArg (T.rightFunctor.map (ψ.hom.app x) ≫ ·) h₂)
  rightIso_isMonoidal := by
    have := π.rightIso_isMonoidal
    refine isMonoidal_square_rebracket (L := T.central.right) (J := Canon.DrinfeldCenter.forget _)
      ψ.hom π.rightIso.hom (prodRebracket G G' C'.central.right D'.central.right
        (Canon.DrinfeldCenter.forget _) (Canon.DrinfeldCenter.forget _) π.box).hom _ fun x => ?_
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  rightIso_crossing x p := by
    have h := (T.central.right.map (ψ.hom.app x)).comm (π.box.obj p)
    exact crossing_comp h.symm (π.rightIso_crossing (G.obj x.1, G'.obj x.2) p)

end Product

end Objects

namespace CentralStructureIso

variable {A' B' PA PB : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T T' : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}
  {s' t' : Canon.CentralStructure k A'.carrier B'.carrier T'.carrier}
  {πA : Canon.BraidedTensorCatProduct A A' PA} {πB : Canon.BraidedTensorCatProduct B B' PB}
  {E : Canon.CentralAlgebra PA PB}

/-- A pair of monoidal isomorphisms followed by a monoidal functor is monoidal. -/
theorem isMonoidal_prod_whisker {P P' Q Q' Z : Type*} [Category P] [Category P'] [Category Q]
    [Category Q'] [Category Z] [MonoidalCategory P] [MonoidalCategory P'] [MonoidalCategory Q]
    [MonoidalCategory Q'] [MonoidalCategory Z] {F G : P ⥤ Q} [F.Monoidal] [G.Monoidal]
    {F' G' : P' ⥤ Q'} [F'.Monoidal] [G'.Monoidal] (α : F ⟶ G) [NatTrans.IsMonoidal α]
    (β : F' ⟶ G') [NatTrans.IsMonoidal β] (K : Q × Q' ⥤ Z) [K.Monoidal] :
    NatTrans.IsMonoidal (Functor.whiskerRight (NatTrans.prod α β) K) := by
  have : NatTrans.IsMonoidal (NatTrans.prod α β) :=
    { unit := Prod.hom_ext (by simp) (by simp)
      tensor := fun x y => Prod.hom_ext (by simp) (by simp) }
  infer_instance

/-- A product of central algebras with the central structures of both factors replaced by
isomorphic ones. -/
noncomputable def productFactors (e : CentralStructureIso s t) (e' : CentralStructureIso s' t')
    (π : Canon.CentralAlgebraProduct πA πB (Canon.CentralAlgebra.mk T s)
      (Canon.CentralAlgebra.mk T' s') E) :
    Canon.CentralAlgebraProduct πA πB (Canon.CentralAlgebra.mk T t)
      (Canon.CentralAlgebra.mk T' t') E where
  toTensorCatProduct := π.toTensorCatProduct
  leftIso := π.leftIso ≪≫ Functor.isoWhiskerRight (NatIso.prod e.leftForget e'.leftForget) _
  leftIso_isMonoidal := by
    have := π.leftIso_isMonoidal
    have : NatTrans.IsMonoidal
        (Functor.isoWhiskerRight (NatIso.prod e.leftForget e'.leftForget) π.box).hom :=
      isMonoidal_prod_whisker e.leftForget.hom e'.leftForget.hom π.box
    exact NatTrans.IsMonoidal.comp _ _
  leftIso_crossing x p :=
    crossing_comp (π.leftIso_crossing x p)
      (pairCrossing_naturality_central π.box (e.leftIso.hom.app x.1) (e'.leftIso.hom.app x.2) p)
  rightIso := π.rightIso ≪≫ Functor.isoWhiskerRight (NatIso.prod e.rightForget e'.rightForget) _
  rightIso_isMonoidal := by
    have := π.rightIso_isMonoidal
    have : NatTrans.IsMonoidal
        (Functor.isoWhiskerRight (NatIso.prod e.rightForget e'.rightForget) π.box).hom :=
      isMonoidal_prod_whisker e.rightForget.hom e'.rightForget.hom π.box
    exact NatTrans.IsMonoidal.comp _ _
  rightIso_crossing x p :=
    crossing_comp (π.rightIso_crossing x p)
      (pairCrossing_naturality_central π.box (e.rightIso.hom.app x.1) (e'.rightIso.hom.app x.2) p)

end CentralStructureIso

end BraidedDualizability
