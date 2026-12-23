import Canon.AlgebraicGeometry.RanSpace.FactorizationModule
import Canon.AlgebraicGeometry.RanSpace.Sheaf
import Canon.Lemmas.ComplementaryLemmas.FactorizationModule.PlacedModule
import Canon.Lemmas.ComplementaryLemmas.FactorizationModule.PlacedModules
import Canon.Lemmas.SatakeTheory.Unique.Cobar.MapsExtending
import Canon.RepresentationTheory.GeometricLanglands.Factorization.UnitCategory

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace ComplementaryLemmas

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  {𝒮 : Type*} [Category 𝒮]

/-- The operations of a sheaf theory `Shv(S × Y)` from which the source builds its functors: the
`!`-pullbacks `g^!` in the first variable and the product `⊗^!`. The product is commutative,
associative and unital (the unit is `ω`), `!`-pullbacks are functorial, preserve `⊗^!` and `ω` and
commute with each other, and pushforward satisfies the projection formula
`g_*(g^! F ⊗^! G) = F ⊗^! g_* G`. The laws are equations of morphisms of `𝒞`.
See more: agkrrv-restricted-variation, §13.1.1, §13.6.5.
Catalogue: rt-con-functor-f-y-c-ran-y-qcoh-shv. -/
structure ShriekOperations (Shv : 𝒮 ⥤ 𝒮ᵒᵖ ⥤ 𝒞) where
  /-- `!`-pullback `g^! : Shv(S' × Y) → Shv(S × Y)` in the first variable. -/
  upperShriek {S S' : 𝒮} (g : S ⟶ S') (Y : 𝒮) :
    (Shv.obj S').obj (op Y) ⟶ (Shv.obj S).obj (op Y)
  /-- `id^! = id`. -/
  upperShriek_id (S Y : 𝒮) : upperShriek (𝟙 S) Y = 𝟙 _
  /-- `(g' ∘ g)^! = g^! ∘ g'^!`. -/
  upperShriek_comp {S S' S'' : 𝒮} (g : S ⟶ S') (g' : S' ⟶ S'') (Y : 𝒮) :
    upperShriek (g ≫ g') Y = upperShriek g' Y ≫ upperShriek g Y
  /-- Base change: `g^!` commutes with `!`-pullback in `Y`. -/
  upperShriek_natural {S S' : 𝒮} (g : S ⟶ S') {Y Y' : 𝒮} (h : Y ⟶ Y') :
    (Shv.obj S').map h.op ≫ upperShriek g Y = upperShriek g Y' ≫ (Shv.obj S).map h.op
  /-- `⊗^!` on `Shv(S × Y)`. -/
  tensorShriek (S Y : 𝒮) :
    (Shv.obj S).obj (op Y) ⊗ (Shv.obj S).obj (op Y) ⟶ (Shv.obj S).obj (op Y)
  /-- `G ⊗^! F = F ⊗^! G`. -/
  tensorShriek_comm (S Y : 𝒮) : (β_ _ _).hom ≫ tensorShriek S Y = tensorShriek S Y
  /-- `(F ⊗^! G) ⊗^! H = F ⊗^! (G ⊗^! H)`. -/
  tensorShriek_assoc (S Y : 𝒮) : tensorShriek S Y ▷ _ ≫ tensorShriek S Y =
    (α_ _ _ _).hom ≫ _ ◁ tensorShriek S Y ≫ tensorShriek S Y
  /-- The unit `ω ∈ Shv(S × Y)` of `⊗^!`. -/
  unitShv (S Y : 𝒮) : 𝟙_ 𝒞 ⟶ (Shv.obj S).obj (op Y)
  /-- `ω ⊗^! F = F`. -/
  unitShv_tensorShriek (S Y : 𝒮) : unitShv S Y ▷ _ ≫ tensorShriek S Y = (λ_ _).hom
  /-- `⊗^!` commutes with `!`-pullback in `Y`. -/
  tensorShriek_natural (S : 𝒮) {Y Y' : 𝒮} (h : Y ⟶ Y') :
    ((Shv.obj S).map h.op ⊗ₘ (Shv.obj S).map h.op) ≫ tensorShriek S Y =
      tensorShriek S Y' ≫ (Shv.obj S).map h.op
  /-- `!`-pullback in `Y` preserves `ω`. -/
  unitShv_natural (S : 𝒮) {Y Y' : 𝒮} (h : Y ⟶ Y') :
    unitShv S Y' ≫ (Shv.obj S).map h.op = unitShv S Y
  /-- `g^! F ⊗^! g^! G = g^!(F ⊗^! G)`. -/
  tensorShriek_upperShriek {S S' : 𝒮} (g : S ⟶ S') (Y : 𝒮) :
    (upperShriek g Y ⊗ₘ upperShriek g Y) ≫ tensorShriek S Y =
      tensorShriek S' Y ≫ upperShriek g Y
  /-- `g^! ω = ω`. -/
  unitShv_upperShriek {S S' : 𝒮} (g : S ⟶ S') (Y : 𝒮) :
    unitShv S' Y ≫ upperShriek g Y = unitShv S Y
  /-- Projection formula `g_*(g^! F ⊗^! G) = F ⊗^! g_* G`. -/
  tensorShriek_proj {S S' : 𝒮} (g : S ⟶ S') (Y : 𝒮) :
    upperShriek g Y ▷ _ ≫ tensorShriek S Y ≫ (Shv.map g).app (op Y) =
      _ ◁ (Shv.map g).app (op Y) ≫ tensorShriek S' Y

namespace ShriekOperations

variable [HasFiniteProducts 𝒮] {Shv : 𝒮 ⥤ 𝒮ᵒᵖ ⥤ 𝒞} (E : ShriekOperations Shv)

/-- The action `F ⊗ G = pr₂^! F ⊗^! G` of `Shv(B)` on `Shv(A × B)`: pull back along
`pr₂ : A × B → B`, then tensor.
See more: agkrrv-restricted-variation, §13.8.7.
Catalogue: rt-con-functor-f-ran-c-ran-ran-c-ran-qcoh. -/
noncomputable def actSnd (A B : 𝒮) :
    (Shv.obj B).obj (op (⊤_ 𝒮)) ⊗ (Shv.obj (A ⨯ B)).obj (op (⊤_ 𝒮)) ⟶
      (Shv.obj (A ⨯ B)).obj (op (⊤_ 𝒮)) :=
  E.upperShriek prod.snd _ ▷ _ ≫ E.tensorShriek _ _

/-- Projection formula along `g × id`: `(g × id)_*(F ⊗ G) = F ⊗ (g × id)_* G`.
See more: agkrrv-restricted-variation, §13.8.7.
Catalogue: rt-con-functor-f-ran-c-ran-ran-c-ran-qcoh. -/
theorem actSnd_proj {A A' : 𝒮} (g : A ⟶ A') (B : 𝒮) :
    E.actSnd A B ≫ (Shv.map (prod.map g (𝟙 B))).app _ =
      _ ◁ (Shv.map (prod.map g (𝟙 B))).app _ ≫ E.actSnd A' B := by
  have h : (prod.snd : A ⨯ B ⟶ B) = prod.map g (𝟙 B) ≫ prod.snd := by
    rw [prod.map_snd, Category.comp_id]
  rw [actSnd, actSnd, h, E.upperShriek_comp, comp_whiskerRight, Category.assoc, Category.assoc,
    E.tensorShriek_proj, ← whisker_exchange_assoc]

/-- Projection formula along `id × g`: `(id × g)_*(g^! F ⊗ G) = F ⊗ (id × g)_* G`.
See more: agkrrv-restricted-variation, §13.8.7.
Catalogue: rt-con-functor-f-ran-c-ran-ran-c-ran-qcoh. -/
theorem actSnd_proj_snd (A : 𝒮) {B B' : 𝒮} (g : B ⟶ B') :
    E.upperShriek g _ ▷ _ ≫ E.actSnd A B ≫ (Shv.map (prod.map (𝟙 A) g)).app _ =
      _ ◁ (Shv.map (prod.map (𝟙 A) g)).app _ ≫ E.actSnd A B' := by
  have h : prod.snd ≫ g = prod.map (𝟙 A) g ≫ prod.snd := (prod.map_snd _ _).symm
  rw [actSnd, actSnd, Category.assoc, ← comp_whiskerRight_assoc, ← E.upperShriek_comp, h,
    E.upperShriek_comp, comp_whiskerRight_assoc, E.tensorShriek_proj, ← whisker_exchange_assoc]

end ShriekOperations

end ComplementaryLemmas

namespace AlgebraicGeometry.Ran

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  [HasColimitsOfShape (TwArr FintypeCat.Skeleton.{0}) 𝒞] {𝒮 : Type*} [Category 𝒮]
  [HasFiniteProducts 𝒮] (C : TensorPowers 𝒞) (Shv : 𝒮 ⥤ 𝒮ᵒᵖ ⥤ 𝒞) (X : 𝒮)

/-- `C_{Ran × Y} := colim_{(I → J)} C^{⊗I} ⊗ Shv(X^J × Y)`; `C_Ran = C_{Ran × pt}`.
See more: agkrrv-restricted-variation, §13.6.2-13.6.3.
Catalogue: rt-con-functoriality-c-ran-y-y-comparison-functor-c-ran-shv-c-ran-y. -/
noncomputable abbrev cRanParam (Y : 𝒮) : 𝒞 := cRan C (Shv.flip.obj (op Y)) X

/-- `C_{Ran × Y₂} → C_{Ran × Y₁}`,
`ins_{I→J}(V ⊗ F) ↦ ins_{I→J}(V ⊗ (id × f)^! F)`.
See more: agkrrv-restricted-variation, §13.6.2-13.6.3.
Catalogue: rt-con-functoriality-c-ran-y-y-comparison-functor-c-ran-shv-c-ran-y. -/
noncomputable def cRanParamPullback {Y₁ Y₂ : 𝒮} (f : Y₁ ⟶ Y₂) :
    cRanParam C Shv X Y₂ ⟶ cRanParam C Shv X Y₁ :=
  colim.map (Functor.whiskerLeft TwArr.proj (Functor.whiskerRight (NatTrans.prod (𝟙 _)
    (Functor.whiskerLeft (FintypeCat.Skeleton.incl.op ⋙ diagonalPowers X) (Shv.flip.map f.op)))
      (tensor 𝒞)))

/-- `(13.22)`: `C_Ran ≃ C_{Ran × pt} → C_{Ran × Y}`, `!`-pullback along `Y → pt`.
See more: agkrrv-restricted-variation, §13.6.2-13.6.3.
Catalogue: rt-con-functoriality-c-ran-y-y-comparison-functor-c-ran-shv-c-ran-y. -/
noncomputable def cRanToParam (Y : 𝒮) : cRanParam C Shv X (⊤_ 𝒮) ⟶ cRanParam C Shv X Y :=
  cRanParamPullback C Shv X (terminal.from Y)

/-- `(13.21)`: `Shv(Y) → C_{Ran × Y}`, `M ↦ ins_{∅→∅}(1 ⊗ M)`, the insertion at `∅ → ∅` along
`C^{⊗∅} ≃ 𝟙` and `X^∅ = pt`.
See more: agkrrv-restricted-variation, §13.6.2-13.6.3.
Catalogue: rt-con-functoriality-c-ran-y-y-comparison-functor-c-ran-shv-c-ran-y. -/
noncomputable def cRanParamUnit (Y : 𝒮) : (Shv.obj (⊤_ 𝒮)).obj (op Y) ⟶ cRanParam C Shv X Y :=
  (λ_ _).inv ≫ ((C.powEmpty.inv ≫ C.pow.map (FintypeCat.homMk PEmpty.elim)) ⊗ₘ
      (Shv.map (Pi.lift fun j => Fin.elim0 j.down)).app (op Y)) ≫
    colimit.ι (twArrDiagram C (Shv.flip.obj (op Y)) X) ⟨Arrow.mk (𝟙 (FintypeCat.Skeleton.mk 0))⟩

/-- The shape of `(13.23)`, `c ⊗ M ↦ m((13.22)(c) ⊗ (13.21)(M))`, for a map
`m : C_{Ran × Y} ⊗ C_{Ran × Y} → C_{Ran × Y}`. It is not `(13.23)`, which uses the unital
symmetric monoidal structure of `C_{Ran × Y}`, not available upstream.
See more: agkrrv-restricted-variation, §13.6.2-13.6.3.
Catalogue: rt-con-functoriality-c-ran-y-y-comparison-functor-c-ran-shv-c-ran-y. -/
noncomputable def cRanParamComparison (Y : 𝒮)
    (m : cRanParam C Shv X Y ⊗ cRanParam C Shv X Y ⟶ cRanParam C Shv X Y) :
    cRanParam C Shv X (⊤_ 𝒮) ⊗ (Shv.obj (⊤_ 𝒮)).obj (op Y) ⟶ cRanParam C Shv X Y :=
  (cRanToParam C Shv X Y ⊗ₘ cRanParamUnit C Shv X Y) ≫ m

/-- The symmetric monoidal functor `(8.9)` `e : Rep(G) → QCoh(M) ⊗ H` as its tensor powers
`e^{⊗I} : R^{⊗I} → Q^{⊗I} ⊗ H^{⊗I}`, natural in `I` (`e` symmetric monoidal), unital and
compatible with `I ⊔ J`.
See more: agkrrv-restricted-variation, §8.4.9, unnumbered (functor (8.13)).
Catalogue: rt-con-functor-e-i-induced-system-s-i. -/
structure _root_.CategoryTheory.TensorPowers.Family (R Q H : TensorPowers 𝒞) where
  /-- `e^{⊗I} : R^{⊗I} → Q^{⊗I} ⊗ H^{⊗I}`, natural in `I`. -/
  app : R.pow ⟶ Q.pow.prod' H.pow ⋙ tensor 𝒞
  /-- Unitality: `e^{⊗∅}(1) = 1 ⊗ 1`. -/
  app_empty :
    R.powEmpty.inv ≫ app.app _ = (λ_ (𝟙_ 𝒞)).inv ≫ (Q.powEmpty.inv ⊗ₘ H.powEmpty.inv)
  /-- Compatibility with `I ⊔ J`: `e^{⊗(I ⊔ J)} = e^{⊗I} ⊗ e^{⊗J}`. -/
  app_sum (I J : FintypeCat.{0}) : app.app (.of (I ⊕ J)) ≫
      ((Q.powSum I J).hom ⊗ₘ (H.powSum I J).hom) ≫ tensorμ _ _ _ _ =
    (R.powSum I J).hom ≫ (app.app I ⊗ₘ app.app J)

/-- `E_I : R^{⊗I} → Q ⊗ H^{⊗I}`: `e^{⊗I}`, then the product `Q^{⊗I} → Q`.
See more: agkrrv-restricted-variation, §8.4.9, unnumbered (functor (8.13)).
Catalogue: rt-con-functor-e-i-induced-system-s-i. -/
noncomputable def _root_.CategoryTheory.TensorPowers.Family.toProd {R Q H : TensorPowers 𝒞}
    (e : R.Family Q H) (I : FintypeCat.{0}) : R.pow.obj I ⟶ Q.pow.obj (.of PUnit) ⊗ H.pow.obj I :=
  e.app.app I ≫ Q.pow.map (FintypeCat.homMk fun _ => PUnit.unit) ▷ H.pow.obj I

/-- `S_I : R^{⊗I} → D ⊗ H^{⊗I}`, `V ↦ (S ⊗ Id)(E_I^V)`, for `S : Q → D`.
See more: agkrrv-restricted-variation, §8.4.9, unnumbered (functor (8.13)).
Catalogue: rt-con-functor-e-i-induced-system-s-i. -/
noncomputable def _root_.CategoryTheory.TensorPowers.Family.induced {R Q H : TensorPowers 𝒞}
    (e : R.Family Q H) {D : 𝒞} (S : Q.pow.obj (.of PUnit) ⟶ D) (I : FintypeCat.{0}) :
    R.pow.obj I ⟶ D ⊗ H.pow.obj I :=
  e.toProd I ≫ S ▷ H.pow.obj I

variable {Shv} (E : ComplementaryLemmas.ShriekOperations Shv)

open scoped MonObj in
/-- The functor `(13.1)`: a symmetric monoidal functor `F : C → QCoh(Z) ⊗ Shv(X)`, given by its
powers `F_J : C^{⊗J} → QCoh(Z) ⊗ Shv(X^J)`, which are natural in `J`, unital and compatible with
`⊔`: `F_{I ⊔ J} = F_I ⊠ F_J`, where `G ⊠ H = pr_I^! G ⊗^! pr_J^! H`. `QCoh(Z)` is a commutative
algebra `Q` of `𝒞`. The values of `F` are not required to be lisse.
See more: agkrrv-restricted-variation, §13.1.1, equation (13.1).
Catalogue: rt-con-functor-f-y-c-ran-y-qcoh-shv. -/
structure HeckeData (Q : 𝒞) [MonObj Q] [IsCommMonObj Q] where
  /-- `F_J : C^{⊗J} → QCoh(Z) ⊗ Shv(X^J)`. -/
  F (J : FintypeCat.{0}) :
    C.pow.obj J ⟶ Q ⊗ (Shv.obj ((diagonalPowers X).obj (op J))).obj (op (⊤_ 𝒮))
  /-- Naturality in `J`: `F_{J'}(mult_φ V) = Δ_φ^! F_J(V)`, `Δ_φ : X^{J'} → X^J`. -/
  F_natural {J J' : FintypeCat.{0}} (φ : J ⟶ J') :
    C.pow.map φ ≫ F J' = F J ≫ Q ◁ E.upperShriek ((diagonalPowers X).map φ.op) _
  /-- `F_∅(1) = 1 ⊠ ω`. -/
  F_empty : C.powEmpty.inv ≫ F (.of PEmpty) = (λ_ (𝟙_ 𝒞)).inv ≫ (η[Q] ⊗ₘ E.unitShv _ _)
  /-- `F_{I ⊔ J}(V ⊠ W) = F_I(V) ⊠ F_J(W)`, with `G ⊠ H = pr_I^! G ⊗^! pr_J^! H` on `X^{I ⊔ J}`. -/
  F_sum (I J : FintypeCat.{0}) : (C.powSum I J).inv ≫ F (.of (I ⊕ J)) =
    (F I ⊗ₘ F J) ≫ tensorμ _ _ _ _ ≫ (μ[Q] ⊗ₘ
      (E.upperShriek ((diagonalPowers X).map (FintypeCat.homMk (Y := .of (I ⊕ J)) Sum.inl).op) _ ⊗ₘ
        E.upperShriek ((diagonalPowers X).map (FintypeCat.homMk (Y := .of (I ⊕ J)) Sum.inr).op) _) ≫
      E.tensorShriek _ _)

variable {C X E} {Q : 𝒞} [MonObj Q] [IsCommMonObj Q] (D : HeckeData C X E Q)

/-- `V ⊗ F_Y ↦ (Id ⊗ (p_Y)_*)(F_J(mult^ψ V) ⊗ F_Y)` on `C^{⊗I} ⊗ Shv(X^J × Y)`.
See more: agkrrv-restricted-variation, §13.6.5.
Catalogue: rt-con-functor-f-y-c-ran-y-qcoh-shv. -/
noncomputable def HeckeData.fTildeParamComponent (Y : 𝒮) (a : TwArr FintypeCat.Skeleton.{0}) :
    (twArrDiagram C (Shv.flip.obj (op Y)) X).obj a ⟶ Q ⊗ (Shv.obj (⊤_ 𝒮)).obj (op Y) :=
  (C.pow.map (FintypeCat.Skeleton.incl.map a.arr.hom) ≫ D.F _) ▷ _ ≫ (α_ _ _ _).hom ≫
    Q ◁ ((Shv.obj _).map (terminal.from Y).op ▷ _ ≫ E.tensorShriek _ Y ≫
      (Shv.map (terminal.from _)).app (op Y))

/-- `F̃^Y : C_{Ran × Y} → QCoh(Z) ⊗ Shv(Y)`, by its values on `ins_{I→J}(V ⊗ F_Y)`. Their
naturality over `TwArr` along `(ψ_I, ψ_J)` is derived from the fields: `F_natural` for `ψ_J`, and,
for the diagonal `d = Δ_{ψ_J} : S → S'`, `(Id ⊗ p_*)(F ⊗^! d_* G) = (Id ⊗ p_*)(d^! F ⊗^! G)` (base
change of `d^!` along `Y → pt`, the projection formula for `d`, and `p_{S*} = p_{S'*} d_*`).
See more: agkrrv-restricted-variation, §13.6.5.
Catalogue: rt-con-functor-f-y-c-ran-y-qcoh-shv. -/
noncomputable def HeckeData.fTildeParam (Y : 𝒮) :
    cRanParam C Shv X Y ⟶ Q ⊗ (Shv.obj (⊤_ 𝒮)).obj (op Y) :=
  colimit.desc _ ⟨_,
    { app := D.fTildeParamComponent Y
      naturality := fun a b φ => by
        have push {S S' : 𝒮} (d : S ⟶ S') {K : 𝒞} (p : K ⟶ Q ⊗ (Shv.obj S').obj (op (⊤_ 𝒮))) :
            K ◁ (Shv.map d).app (op Y) ≫ p ▷ _ ≫ (α_ _ _ _).hom ≫
                Q ◁ ((Shv.obj S').map (terminal.from Y).op ▷ _ ≫ E.tensorShriek S' Y ≫
                  (Shv.map (terminal.from S')).app (op Y)) =
              (p ≫ Q ◁ E.upperShriek d _) ▷ _ ≫ (α_ _ _ _).hom ≫
                Q ◁ ((Shv.obj S).map (terminal.from Y).op ▷ _ ≫ E.tensorShriek S Y ≫
                  (Shv.map (terminal.from S)).app (op Y)) := by
          have ht : terminal.from S = d ≫ terminal.from S' := Subsingleton.elim _ _
          rw [ht, Shv.map_comp, NatTrans.comp_app, comp_whiskerRight, Category.assoc,
            associator_naturality_middle_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc,
            ← E.upperShriek_natural, comp_whiskerRight_assoc,
            reassoc_of% (E.tensorShriek_proj d Y), ← whisker_exchange_assoc]
          simp only [whiskerLeft_comp]
          rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
        have hw : FintypeCat.Skeleton.incl.map a.arr.hom =
            FintypeCat.Skeleton.incl.map φ.src ≫ FintypeCat.Skeleton.incl.map b.arr.hom ≫
              FintypeCat.Skeleton.incl.map φ.tgt := by
          rw [φ.w, Functor.map_comp, Functor.map_comp]
        refine Eq.trans ?_ (Category.comp_id _).symm
        dsimp only [HeckeData.fTildeParamComponent, twArrDiagram, TwArr.proj, Functor.comp_obj,
          Functor.prod_obj, Functor.flip_obj_obj, Functor.comp_map, Functor.prod_map,
          Functor.flip_obj_map, tensor_map, tensor_obj, Functor.op_obj, Functor.op_map]
        conv_rhs => rw [hw, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          D.F_natural (FintypeCat.Skeleton.incl.map φ.tgt),
          ← Category.assoc (C.pow.map (FintypeCat.Skeleton.incl.map b.arr.hom)),
          comp_whiskerRight, Category.assoc, ← push]
        rw [MonoidalCategory.tensorHom_def, Category.assoc]
        rfl }⟩

variable (C Shv X) in
/-- `(I₁ → J₁, I₂ → J₂) ↦ (C^{⊗I₁} ⊗ C^{⊗I₂}) ⊗ Shv(X^{J₁} × X^{J₂})`, colimit
`C_{Ran × Ran}`.
See more: agkrrv-restricted-variation, §13.8.7.
Catalogue: rt-con-functor-f-ran-c-ran-ran-c-ran-qcoh. -/
noncomputable def twArrDiagram₂ :
    TwArr FintypeCat.Skeleton.{0} × TwArr FintypeCat.Skeleton.{0} ⥤ 𝒞 :=
  (TwArr.proj.prod TwArr.proj) ⋙
    (((CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙
          FintypeCat.Skeleton.incl ⋙ C.pow).prod'
        (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _ ⋙
          FintypeCat.Skeleton.incl ⋙ C.pow) ⋙ tensor 𝒞).prod'
      ((CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _ ⋙
          FintypeCat.Skeleton.incl.op ⋙ diagonalPowers X).prod'
        (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _ ⋙
          FintypeCat.Skeleton.incl.op ⋙ diagonalPowers X) ⋙
        Functor.uncurry.obj prod.functor ⋙ Shv.flip.obj (op (⊤_ 𝒮)))) ⋙ tensor 𝒞

/-- `V₁ ⊗ V₂ ⊗ F ↦ ins_{I₁→J₁}(V₁ ⊗ F₁)`, `F₁ = (Id ⊗ (p_{J₁})_*)(F_{J₂}(mult V₂) ⊗ F)`.
See more: agkrrv-restricted-variation, §13.8.7.
Catalogue: rt-con-functor-f-ran-c-ran-ran-c-ran-qcoh. -/
noncomputable def HeckeData.fTildeRanComponent
    (a : TwArr FintypeCat.Skeleton.{0} × TwArr FintypeCat.Skeleton.{0}) :
    (twArrDiagram₂ C Shv X).obj a ⟶ cRanParam C Shv X (⊤_ 𝒮) ⊗ Q :=
  (α_ _ _ _).hom ≫ _ ◁ ((C.pow.map (FintypeCat.Skeleton.incl.map a.2.arr.hom) ≫ D.F _) ▷ _ ≫
    (α_ _ _ _).hom ≫ Q ◁ (E.actSnd _ _ ≫ (Shv.map prod.fst).app _) ≫ (β_ _ _).hom) ≫
      (α_ _ _ _).inv ≫ colimit.ι (twArrDiagram C (Shv.flip.obj (op (⊤_ 𝒮))) X) a.1 ▷ Q

/-- `F̃_Ran : C_{Ran × Ran} → C_Ran ⊗ QCoh(Z)`, by its values on `ins_{(I₁→J₁),(I₂→J₂)}`.
Their naturality over `TwArr × TwArr` along `(φ₁, φ₂)` is derived from the fields: `F_natural`
for the target map of `φ₂`; the projection formulas `actSnd_proj_snd` for `id × Δ₂` and
`actSnd_proj` for `Δ₁ × id`, with `(Δ₁ × Δ₂)_* = (id × Δ₂)_* (Δ₁ × id)_*` and
`pr₁_* (id × Δ₂)_* (Δ₁ × id)_* = Δ₁_* pr₁_*`; associator and braiding naturality; and the
insertions `ins` of `C_Ran` along `φ₁` (`colimit.w`).
See more: agkrrv-restricted-variation, §13.8.7.
Catalogue: rt-con-functor-f-ran-c-ran-ran-c-ran-qcoh. -/
noncomputable def HeckeData.fTildeRan
    [HasColimitsOfShape (TwArr FintypeCat.Skeleton.{0} × TwArr FintypeCat.Skeleton.{0}) 𝒞] :
    colimit (twArrDiagram₂ C Shv X) ⟶ cRanParam C Shv X (⊤_ 𝒮) ⊗ Q :=
  colimit.desc _ ⟨_,
    { app := D.fTildeRanComponent
      naturality := fun a b φ => by
        have proj {A A' B B' : 𝒮} (g : A ⟶ A') (h : B ⟶ B') :
            _ ◁ (Shv.map (prod.map g (𝟙 B) ≫ prod.map (𝟙 A') h)).app (op (⊤_ 𝒮)) ≫
                E.actSnd A' B' ≫ (Shv.map prod.fst).app _ =
              E.upperShriek h _ ▷ _ ≫ E.actSnd A B ≫ (Shv.map prod.fst).app _ ≫
                (Shv.map g).app _ := by
          have hp : prod.map g (𝟙 B) ≫ prod.map (𝟙 A') h ≫ prod.fst = prod.fst ≫ g := by
            simp only [prod.map_fst, Category.comp_id]
          rw [Shv.map_comp, NatTrans.comp_app, whiskerLeft_comp, Category.assoc,
            ← reassoc_of% (E.actSnd_proj_snd A' h), whisker_exchange_assoc,
            ← reassoc_of% (E.actSnd_proj g B), ← NatTrans.comp_app, ← NatTrans.comp_app,
            ← Shv.map_comp, ← Shv.map_comp, ← Category.assoc, hp, Shv.map_comp,
            NatTrans.comp_app, Category.assoc]
        have move {U₁ U₁' U₂ U₂' Z : 𝒞} {A A' B B' : 𝒮} (m₁ : U₁ ⟶ U₁') (m₂ : U₂ ⟶ U₂')
            (G : U₂' ⟶ Q ⊗ (Shv.obj B').obj (op (⊤_ 𝒮))) (g : A ⟶ A') (h : B ⟶ B')
            (ι : U₁' ⊗ (Shv.obj A').obj (op (⊤_ 𝒮)) ⟶ Z) :
            ((m₁ ⊗ₘ m₂) ⊗ₘ (Shv.map (prod.map g (𝟙 B) ≫ prod.map (𝟙 A') h)).app (op (⊤_ 𝒮))) ≫
                (α_ _ _ _).hom ≫ U₁' ◁ (G ▷ _ ≫ (α_ _ _ _).hom ≫
                  Q ◁ (E.actSnd A' B' ≫ (Shv.map prod.fst).app _) ≫ (β_ _ _).hom) ≫
                (α_ _ _ _).inv ≫ ι ▷ Q =
              (α_ _ _ _).hom ≫ U₁ ◁ ((m₂ ≫ G ≫ Q ◁ E.upperShriek h _) ▷ _ ≫
                  (α_ _ _ _).hom ≫ Q ◁ (E.actSnd A B ≫ (Shv.map prod.fst).app _) ≫
                    (β_ _ _).hom) ≫
                (α_ _ _ _).inv ≫ ((m₁ ⊗ₘ (Shv.map g).app _) ≫ ι) ▷ Q := by
          rw [associator_naturality_assoc, tensorHom_def' m₁, Category.assoc,
            ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
            associator_inv_naturality_left_assoc, tensorHom_def' m₁ ((Shv.map g).app _),
            comp_whiskerRight _ ι, comp_whiskerRight (_ ◁ _), Category.assoc,
            ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
          congr 2
          rw [Category.assoc, Category.assoc, Category.assoc,
            ← BraidedCategory.braiding_naturality_right, ← whiskerLeft_comp_assoc,
            MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, proj,
            comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
            associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
          simp only [Category.assoc]
        have e₂ : C.pow.map (FintypeCat.Skeleton.incl.map a.2.arr.hom) ≫ D.F _ =
            C.pow.map (FintypeCat.Skeleton.incl.map φ.2.src) ≫
              (C.pow.map (FintypeCat.Skeleton.incl.map b.2.arr.hom) ≫ D.F _) ≫
                Q ◁ E.upperShriek
                  ((diagonalPowers X).map (FintypeCat.Skeleton.incl.map φ.2.tgt).op) _ := by
          rw [φ.2.w, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
            Category.assoc, Category.assoc, D.F_natural, Category.assoc]
        have e₁ := (colimit.w (twArrDiagram C (Shv.flip.obj (op (⊤_ 𝒮))) X) φ.1).symm
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine (move (C.pow.map (FintypeCat.Skeleton.incl.map φ.1.src))
          (C.pow.map (FintypeCat.Skeleton.incl.map φ.2.src))
          (C.pow.map (FintypeCat.Skeleton.incl.map b.2.arr.hom) ≫ D.F _)
          ((diagonalPowers X).map (FintypeCat.Skeleton.incl.map φ.1.tgt).op)
          ((diagonalPowers X).map (FintypeCat.Skeleton.incl.map φ.2.tgt).op)
          (colimit.ι (twArrDiagram C (Shv.flip.obj (op (⊤_ 𝒮))) X) b.1)).trans ?_
        rw [HeckeData.fTildeRanComponent, e₂, e₁]
        rfl }⟩

end AlgebraicGeometry.Ran

namespace ComplementaryLemmas

open InfinityCat

variable {P : Type u}

/-- The pointed set of the indices of a family, with the index of the marked member. -/
def MarkedFamily.index (z : Finset P) : MarkedFamily z ⥤ MarkedPointed.{v} :=
  Under.post (PointFamily.index P ⋙ FinPtd.changeUniverse)

/-- The indices of a family with a marked member, on nerves and in the next universe. -/
def MarkedFamily.toMarkedPointed (z : Finset P) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (MarkedFamily z)) ⟶ nerve MarkedPointed.{u + 1} where
  app d := ↾fun x => (x.down : (nerve (MarkedFamily z)).obj d) ⋙ MarkedFamily.index z
  naturality _ _ _ := rfl

/-- The morphism that forgets the second of two members. -/
def PointFamily.fst (S T : Finset P) : PointFamily.pair S T ⟶ PointFamily.single S :=
  (PointFamily.pair S T).member (0 : Fin 2)

/-- The morphism that forgets the first of two members. -/
def PointFamily.snd (S T : Finset P) : PointFamily.pair S T ⟶ PointFamily.single T :=
  (PointFamily.pair S T).member (1 : Fin 2)

/-- The morphism of families that joins the empty set to `z`. -/
def PointFamily.joinEmpty (z : Finset P) : PointFamily.pair z ∅ ⟶ PointFamily.single z where
  map _ := some (0 : Fin 1)
  subset {i _} _ := (Fin.forall_fin_two.2 ⟨Finset.Subset.refl _, Finset.empty_subset _⟩ :
    ∀ i : Fin 2, ![z, ∅] i ⊆ z) i
  disjoint {i i' _} _ _ := (Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun hne => absurd rfl hne, fun _ => Finset.disjoint_empty_right _⟩,
      Fin.forall_fin_two.2 ⟨fun _ => Finset.disjoint_empty_left _, fun hne => absurd rfl hne⟩⟩ :
    ∀ i i' : Fin 2, i ≠ i' → Disjoint (![z, ∅] i) (![z, ∅] i')) i i'

/-- The pointed sets with a marked point, as families of empty sets with a marked member. -/
def MarkedFamily.empty (P : Type u) : MarkedPointed.{u} ⥤ MarkedFamily (∅ : Finset P) :=
  Under.post (PointFamily.empty P)

/-- Without a marked member it does not matter how the marked member would be inserted. -/
theorem MarkedFamily.unmarked_comp_map {z : Finset P} {X : PointFamily P}
    (f g : X ⟶ PointFamily.single z) :
    MarkedFamily.unmarked z ⋙ Under.map f = MarkedFamily.unmarked z ⋙ Under.map g := by
  have h (S : PointFamily P) : f ≫ ((MarkedFamily.unmarked z).obj S).hom =
      g ≫ ((MarkedFamily.unmarked z).obj S).hom :=
    PointFamily.Hom.ext (funext fun i => (Option.bind_fun_none (f.map i)).trans
      (Option.bind_fun_none (g.map i)).symm)
  have key {S T : PointFamily P} (u : S ⟶ T) {a a' : X ⟶ S} {b b' : X ⟶ T} (ha : a = a')
      (hb : b = b') (w : a ≫ u = b) (w' : a' ≫ u = b') :
      HEq (Under.homMk u w : Under.mk a ⟶ Under.mk b)
        (Under.homMk u w' : Under.mk a' ⟶ Under.mk b') := by
    subst ha hb
    rfl
  exact CategoryTheory.Functor.hext (fun S => congrArg Under.mk (h S)) fun S T u =>
    key u (h S) (h T)
      ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (Under.w ((MarkedFamily.unmarked z).map u))))
    ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (Under.w ((MarkedFamily.unmarked z).map u))))

end ComplementaryLemmas

namespace SSet

open ComplementaryLemmas InfinityCat SatakeTheory

variable {P : Type u} {V : PresentableBase.{w, u}} {A A₁ A₂ : UnitalFactorizationCategory P V}
  {z : Finset P}

/-- The infinity-category `Funct_{A₁ → A₂}(C₁, C₂)` of the functors compatible with factorization
over `Φ : A₁ → A₂`: its morphisms are the transformations over the families that are the identity on
`Φ`.
See more: GLC II (Kac–Moody localization and the FLE), §B.12.10.
Catalogue: rt-def-functor-between-factorization-module-categories-compatible-f. -/
noncomputable def factorizationModuleFunctors
    (Φ : FactorizationFunctor A₁.toLaxFactorizationCategory A₂.toLaxFactorizationCategory)
    (C₁ : FactorizationModuleCategory A₁ z) (C₂ : FactorizationModuleCategory A₂ z) :
    ((ihom (C₁.unions : SSet.{u})).obj (C₂.unions : SSet.{u})).Subcomplex :=
  mapsExtending (Subcomplex.lift (A₁.unions.ι ≫ C₁.unmarked) C₁.range_unmarked_le)
      (C₁.unions.ι ≫ C₁.proj) (C₂.unions.ι ≫ C₂.proj)
      (Φ.toMap ≫ Subcomplex.lift (A₂.unions.ι ≫ C₂.unmarked) C₂.range_unmarked_le) ⊓
    InfinityCat.fullSubcomplex _
      (Set.range fun F : FactorizationModuleFunctor Φ C₁ C₂ => homVertexEquiv _ _ F.toMap)

/-- A functor `F : C → C₂` compatible with factorization over `Φ : A₁ → A₂` *exhibits `C` as the
restriction* `Res_Φ(C₂)` of the `A₂`-module category `C₂` along `Φ`: composition with `F` is an
equivalence from the functors of `A₁`-module categories `C₁ → C` to the functors `C₁ → C₂` over `Φ`.
See more: GLC II (Kac–Moody localization and the FLE), §B.12.11.
Catalogue: rt-def-restriction-res-factorization-module-category-along-factoriz. -/
def FactorizationModuleFunctor.IsRestriction
    {Φ : FactorizationFunctor A₁.toLaxFactorizationCategory A₂.toLaxFactorizationCategory}
    {C : FactorizationModuleCategory A₁ z} {C₂ : FactorizationModuleCategory A₂ z}
    (F : FactorizationModuleFunctor Φ C C₂) : Prop :=
  ∀ C₁ : FactorizationModuleCategory A₁ z,
    ∃ R : (factorizationModuleFunctors (.id _) C₁ C : SSet.{u}) ⟶
        factorizationModuleFunctors Φ C₁ C₂,
      R ≫ (factorizationModuleFunctors Φ C₁ C₂).ι =
          (factorizationModuleFunctors (.id _) C₁ C).ι ≫ (ihom _).map F.toMap ∧
        IsEquivalence R

variable (A z) in
/-- The infinity-category of the unital factorization module categories over `A` at `z`.  Its
morphisms are the functors over `V` that are compatible with factorization and with the insertion of
the unit.
See more: GLC II (Kac–Moody localization and the FLE), §C.14.4–C.14.5. -/
noncomputable def factorizationModuleCategories :
    ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (MarkedFamily z)))).obj
      (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1})).Subcomplex :=
  mapsExtending (SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z))
      (SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.toFamilies z ≫ PointFamily.toNFin P) ≫
        NFin.ofULift) (commutativeModulesOver.proj PrLTensor.proj V) A.toMap ⊓
    InfinityCat.fullSubcomplex _
      (Set.range fun C : FactorizationModuleCategory A z => homVertexEquiv _ _ C.toMap)

variable (V) in
/-- The module categories over `V` placed at the marked member of a family, with `V` at the other
members: a choice for `ComplementaryLemmas.exists_placedModules`, by which it is determined. -/
noncomputable def placedModules : nerve MarkedPointed.{u + 1} ⊗
    (underlying (commutativeModulesOver.proj PrLTensor.proj V) : SSet.{u + 1}) ⟶
      (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1}) :=
  (exists_placedModules PrLTensor.proj V).choose

theorem placedModules_proj : placedModules V ≫ commutativeModulesOver.proj PrLTensor.proj V =
    fst _ _ ≫ MarkedPointed.target :=
  (exists_placedModules PrLTensor.proj V).choose_spec.1

theorem unmarked_placedModules : MarkedPointed.unmarked ▷ _ ≫ placedModules V =
    fst _ _ ≫ regularAlgebra PrLTensor.proj V :=
  (exists_placedModules PrLTensor.proj V).choose_spec.2.1

theorem base_placedModules : lift (SSet.const MarkedPointed.base) (𝟙 _) ≫ placedModules V =
    (underlying (commutativeModulesOver.proj PrLTensor.proj V)).ι :=
  (exists_placedModules PrLTensor.proj V).choose_spec.2.2.1

theorem isPlacing_placedModules
    (N : (underlying (commutativeModulesOver.proj PrLTensor.proj V) : SSet.{u + 1}) _⦋0⦌) :
    MarkedPointed.IsPlacing (MarkedPointed.values N)
      (lift (𝟙 _) (SSet.const N) ≫ placedModules V) :=
  (exists_placedModules PrLTensor.proj V).choose_spec.2.2.2 N

variable {K : SSet.{u + 1}} (F : SSet.uliftFunctor.{u + 1, u}.obj (nerve (MarkedFamily z)) ⊗ K ⟶
  (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1}))

/-- A family of factorization module categories is a map to their infinity-category. -/
theorem range_curry_le_factorizationModuleCategories
    (hproj : F ≫ commutativeModulesOver.proj PrLTensor.proj V = fst _ _ ≫
      SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.toFamilies z ≫ PointFamily.toNFin P) ≫
        NFin.ofULift)
    (hunmarked : SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ▷ K ≫ F =
      fst _ _ ≫ A.toMap)
    (hunion : ∀ (x : K _⦋0⦌) (e : (nerve (MarkedFamily z)) _⦋1⦌),
      PointFamily.IsUnionEdge ((MarkedFamily.toFamilies z).app _ e) →
        IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj V)
          ((lift (𝟙 _) (SSet.const x) ≫ F).app _ ⟨e⟩)) :
    Subcomplex.range (MonoidalClosed.curry F) ≤ factorizationModuleCategories A z := by
  refine le_inf (MapsExtending.range_curry_le F hproj hunmarked) (range_le_fullSubcomplex _ fun x =>
    ⟨⟨lift (𝟙 _) (SSet.const x) ≫ F, ?_, ?_, hunion x⟩, (Equiv.eq_symm_apply _).1
      ((homVertexEquiv_symm_app_eq_lift_comp_uncurry (MonoidalClosed.curry F) x).trans
        (by rw [MonoidalClosed.uncurry_curry])).symm⟩)
  · rw [Category.assoc, hproj, lift_fst_assoc, Category.id_comp]
  · have h : SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ≫
        lift (𝟙 _) (SSet.const x) = lift (𝟙 _) (SSet.const x) ≫
          SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ▷ K := by
      simp
    rw [reassoc_of% h, hunmarked, lift_fst_assoc, Category.id_comp]

variable (P) in
/-- The functor `(C.86)`, `C₀ ↦ C`, from the crystals of categories on `Z₀` to the unital
factorization module categories over `Vect` at `Z`, where `Z` is a point `z` of the Ran space: a
crystal of categories on `Z₀` is then a presentable infinity-category `C₀` over `V`, and `C_T = C₀`
for all finite sets `T ⊇ z`, with the tensor product of `V` as its structure.  The tensor product
over `V` is assumed to exist.
See more: GLC II (Kac–Moody localization and the FLE), §C.16.6, unnumbered, formula (C.86).
See more: GLC II (Kac–Moody localization and the FLE), §B.12.5.
Catalogue: rt-con-crystals-categories-z-factorization-module-categories-vect. -/
noncomputable def CrysCatToFactModule [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
    (h : IsCoCartesianFibration (commutativeModulesOver.proj PrLTensor.proj V)) (z : Finset P) :
    (underlying (commutativeModulesOver.proj PrLTensor.proj V) : SSet.{u + 1}) ⟶
      factorizationModuleCategories (.vect P h) z :=
  Subcomplex.lift (MonoidalClosed.curry
      (MarkedFamily.toMarkedPointed z ▷ _ ≫ placedModules V)) <| by
    refine range_curry_le_factorizationModuleCategories _ ?_ ?_ fun N e _ =>
      isCoCartesianEdge_of_isPlacing h (isPlacing_placedModules N)
        ((MarkedFamily.toMarkedPointed z).app _ ⟨e⟩)
    · rw [Category.assoc, placedModules_proj, whiskerRight_fst_assoc]
      rfl
    · have hu : SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ≫
          MarkedFamily.toMarkedPointed z =
            (SSet.uliftFunctor.{u + 1, u}.map (PointFamily.toNFin P) ≫ NFin.ofULift) ≫
              MarkedPointed.unmarked := rfl
      rw [← comp_whiskerRight_assoc, hu, comp_whiskerRight_assoc, unmarked_placedModules,
        whiskerRight_fst_assoc]
      rfl

variable (A z) in
/-- The functor `(G.1)`, `C ↦ R ⊗_Q C`, from the module categories over `Q = QCoh(LS^mer_{H,x})` to
the factorization module categories over `Rep(H)` at `x`, for a given factorization module category
`R` over `Rep(H)` with an action of `Q`, whose underlying category is `Q`.  Here `V` is `Q`, and `A`
is `Rep(H) ⊗ Q`, whose module categories over `Q` are those of `Rep(H)` with an action of `Q` that
commutes with `Rep(H)`; the values of the functor keep this action, which differs from the source as we read it, where they are taken without the action.  The
tensor products are given by one map on the families of finite sets with a place for `R` and a place
for `C`.
See more: GLC II (Kac–Moody localization and the FLE), §G.1.1–G.1.4.
Catalogue: rt-con-factorization-module-functor-qcoh-mod-rep-mod-fact-x. -/
structure QCohModFactFunctor where
  /-- The module category `R = QCoh(LS^{mer,reg}_H)^{factx,Rep(H)}`. -/
  vac : FactorizationModuleCategory A z
  /-- `R_z ≃ Q`, as module categories over `Q`. -/
  vac_obj : ∃ e : Edge (vac.toMap.app _ ⟨MarkedFamily.pt (Finset.Subset.refl z)⟩)
    (regularModule PrLTensor.proj V).1, InfinityCat.IsInvertibleEdge e
  /-- A family `S₁, …, Sₙ` goes to the `A_{Sᵢ}`, but with `R_T` for the member `T = Sᵢ` at the place
  of `R`, and tensored with `C` at the place of `C`. -/
  toMap : SSet.uliftFunctor.{u + 1, u}.obj (nerve (Under (PointFamily.pair z ∅))) ⊗
    (underlying (commutativeModulesOver.proj PrLTensor.proj V) : SSet.{u + 1}) ⟶
      (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1})
  toMap_proj : toMap ≫ commutativeModulesOver.proj PrLTensor.proj V = fst _ _ ≫
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.forget _) ≫ PointFamily.toNFin P) ≫
      NFin.ofULift
  /-- Without a place for `C` the value is that of `R`. -/
  toMap_left : SSet.uliftFunctor.{u + 1, u}.map
    (nerveMap (Under.map (PointFamily.fst z ∅))) ▷ _ ≫ toMap =
      fst _ _ ≫ vac.toMap
  /-- Without a place for `R` the value at empty sets is that of `C`. -/
  toMap_right : SSet.uliftFunctor.{u + 1, u}.map (nerveMap
    (MarkedFamily.empty P ⋙ Under.map (PointFamily.snd z ∅))) ▷ _ ≫ toMap =
      (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (MarkedFamily.empty P)) ≫
        MarkedFamily.toMarkedPointed ∅) ▷ _ ≫ placedModules V
  /-- The value at a union of disjoint sets is the tensor product of the values at the sets. -/
  isCoCartesianEdge
    (N : (underlying (commutativeModulesOver.proj PrLTensor.proj V) : SSet.{u + 1}) _⦋0⦌)
    (e : (nerve (Under (PointFamily.pair z ∅))) _⦋1⦌) :
      PointFamily.IsUnionEdge ((nerveMap (Under.forget _)).app _ e) →
        IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj V)
          ((lift (𝟙 _) (SSet.const N) ≫ toMap).app _ ⟨e⟩)

/-- The functor `C ↦ R ⊗_Q C` to the infinity-category of factorization module categories: both
places are at the marked set `T ⊇ z`.
See more: GLC II (Kac–Moody localization and the FLE), §G.1.1–G.1.4.
Catalogue: rt-con-factorization-module-functor-qcoh-mod-rep-mod-fact-x. -/
noncomputable def QCohModFactFunctor.toFunctor (G : QCohModFactFunctor A z) :
    (underlying (commutativeModulesOver.proj PrLTensor.proj V) : SSet.{u + 1}) ⟶
      factorizationModuleCategories A z :=
  Subcomplex.lift (MonoidalClosed.curry
      (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.map (PointFamily.joinEmpty z))) ▷ _ ≫
        G.toMap)) <| by
    refine range_curry_le_factorizationModuleCategories _ ?_ ?_ fun N e he => ?_
    · rw [Category.assoc, G.toMap_proj, whiskerRight_fst_assoc]
      rfl
    · have h : SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ≫
          SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.map (PointFamily.joinEmpty z))) =
            SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ≫
              SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.map (PointFamily.fst z ∅))) :=
        congrArg (fun F => SSet.uliftFunctor.{u + 1, u}.map (nerveMap F))
          (MarkedFamily.unmarked_comp_map _ _)
      rw [← G.vac.toMap_unmarked, ← whiskerRight_fst_assoc, ← G.toMap_left,
        ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]
    · exact G.isCoCartesianEdge N ((nerveMap (Under.map (PointFamily.joinEmpty z))).app _ e) he

/-- The functor `(G.2)`: the functor `(G.1)` for `Q^∧ = QCoh((LS^mer_{H,x})^∧_reg)`, with the module
category `R^∧ = R ⊗_Q Q^∧` over `A' = A ⊗_Q Q^∧`.
See more: GLC II (Kac–Moody localization and the FLE), §G.1.7, unnumbered (G.2).
Catalogue: rt-con-formal-completion-variant-factorization-module-functor. -/
structure QCohModFactFunctor.FormalCompletion (G : QCohModFactFunctor A z)
    {V' : PresentableBase.{w, u}} (A' : UnitalFactorizationCategory P V') extends
    QCohModFactFunctor A' z where
  /-- The restriction `Q → Q^∧`. -/
  restr : Edge V V'
  /-- The restriction `R → R^∧`. -/
  vacRestr : SSet.uliftFunctor.{u + 1, u}.obj (nerve (MarkedFamily z)) ⊗ Δ[1] ⟶
    commutativeModules PrLTensor.proj
  vacRestr_proj : vacRestr ≫ commutativeModules.proj PrLTensor.proj =
    lift (snd _ _ ≫ yonedaEquiv.symm restr.edge) (fst _ _ ≫
      SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.toFamilies z ≫ PointFamily.toNFin P) ≫
        NFin.ofULift)
  vacRestr_zero : ι₀ ≫ vacRestr = G.vac.toMap ≫ (commutativeModulesOver PrLTensor.proj V).ι
  vacRestr_one : ι₁ ≫ vacRestr = vac.toMap ≫ (commutativeModulesOver PrLTensor.proj V').ι
  /-- `R_T ⊗_Q Q^∧ ≃ R^∧_T` and `A_S ⊗_Q Q^∧ ≃ A'_S`. -/
  isCoCartesianEdge_vacRestr (x : (nerve (MarkedFamily z)) _⦋0⦌) :
    IsCoCartesianEdge (commutativeModules.proj PrLTensor.proj)
      (vacRestr.app _ (⟨(nerve (MarkedFamily z)).σ 0 x⟩, yonedaEquiv (𝟙 _)))

end SSet
