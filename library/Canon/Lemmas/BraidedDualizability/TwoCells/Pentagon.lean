/-
The pentagon of the relational associators of composites of bimodule categories.
-/
import Canon.Lemmas.BraidedDualizability.TwoCells.Quadruples
import Canon.Lemmas.BraidedDualizability.TwoCells.Squares
import Canon.Lemmas.BraidedDualizability.TwoCells.Triples
import Canon.Lemmas.PrTensor.IsoSquare

/-!
# The pentagon

For four bimodule categories `M`, `N`, `P`, `L` that can be composed, both paths from
`((M ⊠ N) ⊠ P) ⊠ L` to `M ⊠ (N ⊠ (P ⊠ L))` carry `((m ⊠ n) ⊠ x) ⊠ l` to `m ⊠ (n ⊠ (x ⊠ l))`,
naturally and compatibly with the three balancings and the two outer actions. Functors out of
the composite are determined by this, so the two paths are isomorphic.

* `BraidedDualizability.TwoCells.nonempty_iso_bimodAssociator_pentagon`: for bimodule categories.
* `BraidedDualizability.TwoCells.nonempty_iso_associator_pentagon`: for centered bimodule
  categories.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (comp_trans_symm_hom_eq)

variable {k : Type u} [Field k]

/-- The balancing of a balanced functor is natural in its second variable. -/
theorem balancing_naturality_snd {B M N L : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
    [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M] [Category.{u} N]
    [Preadditive N] [Linear k N] [MonoidalLeftAction B N] [Category.{u} L] [Preadditive L]
    [Linear k L] (T : TensorCat.BalancedFunctor k B M N L) (m : M) (β : B) {n n' : N}
    (g : n ⟶ n') :
    (T.balancing m β n).hom ≫ (T.functor.obj m).map (β ⊴ₗ g) =
      (T.functor.obj (m ⊙ᵣ β)).map g ≫ (T.balancing m β n').hom := by
  simpa using (T.balancing_naturality (𝟙 m) (𝟙 β) g).symm

section bimodule

variable {C D E F G : TensCat k}

/-- The pentagon of the associators of composites of bimodule categories. -/
theorem nonempty_iso_bimodAssociator_pentagon
    {M : BimodCatB C D} {N : BimodCatB D E} {P : BimodCatB E F} {L : BimodCatB F G}
    {MN : BimodCatB C E} {MNP : BimodCatB C F} {W : BimodCatB C G} {NP : BimodCatB D F}
    {MNP' : BimodCatB C F} {W' : BimodCatB C G} {NPL : BimodCatB D G} {U : BimodCatB C G}
    {PL : BimodCatB E G} {V : BimodCatB C G} {NPL' : BimodCatB D G} {U' : BimodCatB C G}
    (cMN : BimodCatB.Composite M N MN) (cMNP : BimodCatB.Composite MN P MNP)
    (cW : BimodCatB.Composite MNP L W) (cNP : BimodCatB.Composite N P NP)
    (cMNP' : BimodCatB.Composite M NP MNP') (cW' : BimodCatB.Composite MNP' L W')
    (cNPL : BimodCatB.Composite NP L NPL) (cU : BimodCatB.Composite M NPL U)
    (cPL : BimodCatB.Composite P L PL) (cV : BimodCatB.Composite MN PL V)
    (cNPL' : BimodCatB.Composite N PL NPL') (cU' : BimodCatB.Composite M NPL' U')
    {a₁ : W ⟶ V} {a₂ : V ⟶ U'} {a₃ : MNP ⟶ MNP'} {b₁ : W ⟶ W'} {b₂ : W' ⟶ U}
    {a₄ : NPL ⟶ NPL'} {b₃ : U ⟶ U'}
    (ha₁ : TensorCat.IsAssociator cMNP.functor cW.functor cPL.functor cV.functor
      a₁.toBimoduleFunctor)
    (ha₂ : TensorCat.IsAssociator cMN.functor cV.functor cNPL'.functor cU'.functor
      a₂.toBimoduleFunctor)
    (ha₃ : TensorCat.IsAssociator cMN.functor cMNP.functor cNP.functor cMNP'.functor
      a₃.toBimoduleFunctor)
    (hb₁ : BimodCatB.IsInducedFunctor cW cW' a₃ (𝟙 L) b₁)
    (hb₂ : TensorCat.IsAssociator cMNP'.functor cW'.functor cNPL.functor cU.functor
      b₂.toBimoduleFunctor)
    (ha₄ : TensorCat.IsAssociator cNP.functor cNPL.functor cPL.functor cNPL'.functor
      a₄.toBimoduleFunctor)
    (hb₃ : BimodCatB.IsInducedFunctor cU cU' (𝟙 M) a₄ b₃) :
    Nonempty (a₁ ≫ a₂ ≅ b₁ ≫ b₂ ≫ b₃) := by
  obtain ⟨e₁, a₁m, a₁n, a₁x, a₁B, a₁C, a₁l, a₁r⟩ := exists_associator_laws ha₁
  obtain ⟨e₂, a₂m, a₂n, a₂x, a₂B, a₂C, a₂l, a₂r⟩ := exists_associator_laws ha₂
  obtain ⟨e₃, a₃m, a₃n, a₃x, a₃B, a₃C, a₃l, a₃r⟩ := exists_associator_laws ha₃
  obtain ⟨g₂, b₂m, b₂n, b₂x, b₂B, b₂C, b₂l, b₂r⟩ := exists_associator_laws hb₂
  obtain ⟨e₄, a₄m, a₄n, a₄x, a₄B, a₄C, a₄l, a₄r⟩ := exists_associator_laws ha₄
  obtain ⟨f₁, b₁m, b₁n, b₁B, b₁l, b₁r⟩ := exists_induced_id_right_laws hb₁
  obtain ⟨f₃, b₃m, b₃n, b₃B, b₃l, b₃r⟩ := exists_induced_id_left_laws hb₃
  have := U'.isLocallyPresentable
  let s₁ := fun (m : M.carrier) (n : N.carrier) (x : P.carrier) (l : L.carrier) =>
    a₂.toBimoduleFunctor.toFunctor.mapIso (e₁ ((cMN.functor.functor.obj m).obj n) x l) ≪≫
      e₂ m n ((cPL.functor.functor.obj x).obj l)
  let s₂ := fun (m : M.carrier) (n : N.carrier) (x : P.carrier) (l : L.carrier) =>
    b₃.toBimoduleFunctor.toFunctor.mapIso
        (b₂.toBimoduleFunctor.toFunctor.mapIso
            (f₁ ((cMNP.functor.functor.obj ((cMN.functor.functor.obj m).obj n)).obj x) l ≪≫
              (cW'.functor.functor.flip.obj l).mapIso (e₃ m n x)) ≪≫
          g₂ m ((cNP.functor.functor.obj n).obj x) l) ≪≫
      (f₃ m ((cNPL.functor.functor.obj ((cNP.functor.functor.obj n).obj x)).obj l) ≪≫
        (cU'.functor.functor.obj m).mapIso (e₄ n x l))
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_triples_of_quadruples
    cMN.functor cMNP.functor cW.functor (a₁ ≫ a₂).toBimoduleFunctor.toFunctor
    (b₁ ≫ b₂ ≫ b₃).toBimoduleFunctor.toFunctor cMN.isRelativeDeligneKellyProduct
    cMNP.isRelativeDeligneKellyProduct.isCocontinuousBilinear
    cW.isRelativeDeligneKellyProduct.isCocontinuousBilinear
    ⟨(a₁ ≫ a₂).toBimoduleFunctor.isRightExactLinear.1,
      (a₁ ≫ a₂).toBimoduleFunctor.isRightExactLinear.2.1, (a₁ ≫ a₂).preservesColimits⟩
    ⟨(b₁ ≫ b₂ ≫ b₃).toBimoduleFunctor.isRightExactLinear.1,
      (b₁ ≫ b₂ ≫ b₃).toBimoduleFunctor.isRightExactLinear.2.1,
      (b₁ ≫ b₂ ≫ b₃).preservesColimits⟩
    MN.leftAction_bilinear.1 MN.rightAction_bilinear.1 U'.leftAction_bilinear.1
    U'.rightAction_bilinear.1 cMNP.bimoduleStructure.2.2.1 cW.bimoduleStructure.2.2.1
    (fun m n x l => s₁ m n x l ≪≫ (s₂ m n x l).symm)
    (fun f n x l => comp_trans_symm_hom_eq _ _ _ _ _ _ _
      (Squares.step a₂.toBimoduleFunctor.toFunctor
          (a₁m ((cMN.functor.functor.map f).app n) x l) (a₂m f n _))
      (Squares.step b₃.toBimoduleFunctor.toFunctor
        (Squares.step b₂.toBimoduleFunctor.toFunctor
            (Squares.lift (cW'.functor.functor.flip.obj l) (b₁m _ l) (a₃m f n x))
          (b₂m f _ l))
        (Squares.paste (b₃m f _) ((cU'.functor.functor.map f).naturality (e₄ n x l).hom).symm)))
    (fun m _ _ g x l => comp_trans_symm_hom_eq _ _ _ _ _ _ _
      (Squares.step a₂.toBimoduleFunctor.toFunctor
          (a₁m ((cMN.functor.functor.obj m).map g) x l) (a₂n m g _))
      (Squares.step b₃.toBimoduleFunctor.toFunctor
        (Squares.step b₂.toBimoduleFunctor.toFunctor
            (Squares.lift (cW'.functor.functor.flip.obj l) (b₁m _ l) (a₃n m g x))
          (b₂n m _ l))
        (Squares.lift (cU'.functor.functor.obj m) (b₃n m _) (a₄m g x l))))
    (fun m n _ _ h l => comp_trans_symm_hom_eq _ _ _ _ _ _ _
      (Squares.step a₂.toBimoduleFunctor.toFunctor (a₁n _ h l) (a₂x m n _))
      (Squares.step b₃.toBimoduleFunctor.toFunctor
        (Squares.step b₂.toBimoduleFunctor.toFunctor
            (Squares.lift (cW'.functor.functor.flip.obj l) (b₁m _ l) (a₃x m n h))
          (b₂n m _ l))
        (Squares.lift (cU'.functor.functor.obj m) (b₃n m _) (a₄n n h l))))
    (fun m n x l l' s => comp_trans_symm_hom_eq _ _ _ _ _ _ _
      (Squares.step a₂.toBimoduleFunctor.toFunctor (a₁x _ x s) (a₂x m n _))
      (Squares.step b₃.toBimoduleFunctor.toFunctor
        (Squares.step b₂.toBimoduleFunctor.toFunctor
          (Squares.paste (b₁n _ s) ((cW'.functor.functor.map (e₃ m n x).hom).naturality s))
          (b₂x m _ s))
        (Squares.lift (cU'.functor.functor.obj m) (b₃n m _) (a₄x n x s))))
    (fun m β n x l => comp_trans_symm_hom_eq _ _ _ _ _ _ _
      (Squares.step a₂.toBimoduleFunctor.toFunctor (a₁m (cMN.functor.balancing m β n).hom x l)
        (Squares.move_inv₂ (cU'.functor.functor.obj m) (a₂B m β n _)
            (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)))
      (Squares.step b₃.toBimoduleFunctor.toFunctor
        (Squares.step b₂.toBimoduleFunctor.toFunctor
          (Squares.lift (cW'.functor.functor.flip.obj l) (b₁m _ l)
            (Squares.move_inv₂ (cMNP'.functor.functor.obj m) (a₃B m β n x)
              (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)))
          (Squares.bal_step b₂.toBimoduleFunctor.toFunctor (cW'.functor.functor.flip.obj l)
            (cU.functor.functor.obj m) (b₂B m β _ l) (b₂n m _ l)
            (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)))
        (Squares.bal_induced b₃.toBimoduleFunctor.toFunctor (cU.functor.functor.obj m)
          (cU'.functor.functor.obj m) (b₃B m β _) (b₃n m _) (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)
          (balancing_naturality_snd cU'.functor m β (e₄ n x l).hom)
          (Squares.inv_act a₄.toBimoduleFunctor.toFunctor
              (F := (MonoidalLeftAction.curriedAction _ NPL'.carrier).obj β) (a₄l β n x l)
            (Functor.LeftLinear.μₗ_comp_δₗ _ _ _) (by
              rw [Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
                Functor.LeftLinear.μₗ_comp_δₗ, CategoryTheory.Functor.map_id, NatTrans.id_app,
                Category.id_comp]
              exact Functor.LeftLinear.μₗ_comp_δₗ _ _ _)
            (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)))))
    (fun m n γ x l => comp_trans_symm_hom_eq _ _ _ _ _ _ _
      (Squares.step a₂.toBimoduleFunctor.toFunctor
        (Squares.split a₁.toBimoduleFunctor.toFunctor (cW.functor.functor.flip.obj l) (a₁m _ x l)
          (Squares.move_inv₂ (cV.functor.functor.obj _) (a₁B _ γ x l)
            (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)))
        (Squares.split_before a₂.toBimoduleFunctor.toFunctor (cU'.functor.functor.obj m)
          (a₂C m n γ _) (a₂x m n _)))
      (Squares.step b₃.toBimoduleFunctor.toFunctor
        (Squares.step b₂.toBimoduleFunctor.toFunctor
            (Squares.lift (cW'.functor.functor.flip.obj l) (b₁m _ l) (a₃C m n γ x))
          (b₂n m _ l))
        (Squares.lift (cU'.functor.functor.obj m) (b₃n m _)
          (Squares.move_inv₂ (cNPL'.functor.functor.obj n) (a₄B n γ x l)
            (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)))))
    (fun m n x d l => comp_trans_symm_hom_eq _ _ _ _ _ _ _
      (Squares.step a₂.toBimoduleFunctor.toFunctor (a₁C _ x d l) (a₂x m n _))
      (Squares.step b₃.toBimoduleFunctor.toFunctor
        (Squares.step b₂.toBimoduleFunctor.toFunctor
          (Squares.lift_bal b₁.toBimoduleFunctor.toFunctor (cW'.functor.functor.flip.obj l)
            (b₁m _ l) (b₁B _ d l)
            (PrTensorLemmas.balancing_hom_naturality_left cW'.functor (e₃ m n x).hom d l).symm
            (a₃r m n x d))
          (Squares.split_after b₂.toBimoduleFunctor.toFunctor (cW'.functor.functor.flip.obj l)
            (cU.functor.functor.obj m) (b₂n m _ l) (b₂C m _ d l)))
        (Squares.lift (cU'.functor.functor.obj m) (b₃n m _) (a₄C n x d l))))
    (fun α m n x l => Squares.act_cancel
      (F := (MonoidalLeftAction.curriedAction _ U'.carrier).obj α)
      (Squares.act_step a₂.toBimoduleFunctor.toFunctor
          (F := (MonoidalLeftAction.curriedAction _ V.carrier).obj α)
          (F' := (MonoidalLeftAction.curriedAction _ U'.carrier).obj α)
        (Squares.act_pre a₁.toBimoduleFunctor.toFunctor (cW.functor.functor.flip.obj l)
            (F := (MonoidalLeftAction.curriedAction _ V.carrier).obj α) (a₁m _ x l) (a₁l α _ x l))
        (δₗ_naturality_right a₂.toBimoduleFunctor.toFunctor α _) (a₂l α m n _))
      (Squares.act_step₂ b₂.toBimoduleFunctor.toFunctor b₃.toBimoduleFunctor.toFunctor
          (F := (MonoidalLeftAction.curriedAction _ W'.carrier).obj α)
          (F' := (MonoidalLeftAction.curriedAction _ U.carrier).obj α)
          (F'' := (MonoidalLeftAction.curriedAction _ U'.carrier).obj α)
        (Squares.lift_act b₁.toBimoduleFunctor.toFunctor (cW'.functor.functor.flip.obj l)
            (F := (MonoidalLeftAction.curriedAction _ W'.carrier).obj α) (b₁m _ l) (b₁l α _ l)
          (δₗ_naturality_right (cW'.functor.functor.flip.obj l) α (e₃ m n x).hom).symm
          (a₃l α m n x))
        (δₗ_naturality_right b₂.toBimoduleFunctor.toFunctor α _) (b₂l α m _ l)
            (δₗ_naturality_right b₃.toBimoduleFunctor.toFunctor α _)
        (Squares.act_post (F := (MonoidalLeftAction.curriedAction _ U'.carrier).obj α) (b₃l α m _)
          (cU'.bimoduleStructure.2.1 α m (e₄ n x l).hom).symm)))
    (fun m n x l d => Squares.act_cancel
        (F := (MonoidalRightAction.curriedAction _ U'.carrier).obj d)
      (Squares.act_step a₂.toBimoduleFunctor.toFunctor
          (F := (MonoidalRightAction.curriedAction _ V.carrier).obj d)
          (F' := (MonoidalRightAction.curriedAction _ U'.carrier).obj d) (a₁r _ x l d)
        (δᵣ_naturality_left a₂.toBimoduleFunctor.toFunctor _ d)
        (Squares.act_merge a₂.toBimoduleFunctor.toFunctor (cU'.functor.functor.obj m)
            (F := (MonoidalRightAction.curriedAction _ U'.carrier).obj d) (a₂x m n _)
            (a₂r m n _ d)))
      (Squares.act_step₂ b₂.toBimoduleFunctor.toFunctor b₃.toBimoduleFunctor.toFunctor
          (F := (MonoidalRightAction.curriedAction _ W'.carrier).obj d)
          (F' := (MonoidalRightAction.curriedAction _ U.carrier).obj d)
          (F'' := (MonoidalRightAction.curriedAction _ U'.carrier).obj d)
        (Squares.act_post (F := (MonoidalRightAction.curriedAction _ W'.carrier).obj d) (b₁r _ l d)
          (cW'.bimoduleStructure.2.2.1 (e₃ m n x).hom l d).symm)
        (δᵣ_naturality_left b₂.toBimoduleFunctor.toFunctor _ d) (b₂r m _ l d)
            (δᵣ_naturality_left b₃.toBimoduleFunctor.toFunctor _ d)
        (Squares.lift_act b₃.toBimoduleFunctor.toFunctor (cU'.functor.functor.obj m)
            (F := (MonoidalRightAction.curriedAction _ U'.carrier).obj d) (b₃n m _) (b₃r m _ d)
          (δᵣ_naturality_left (cU'.functor.functor.obj m) (e₄ n x l).hom d).symm (a₄r n x l d))))
  exact nonempty_iso_of_triples cMNP cW (a₁ ≫ a₂) (b₁ ≫ b₂ ≫ b₃) φ h₁ h₂ h₃ h₄ h₅ h₆ h₇

end bimodule

variable {A B : BrTensCat k} {C D E F G : CentralAlg A B}

/-- The pentagon of the associators of composites of centered bimodule categories. -/
theorem nonempty_iso_associator_pentagon
    {M : CenteredBimod C D} {N : CenteredBimod D E} {P : CenteredBimod E F}
    {L : CenteredBimod F G}
    {MN : CenteredBimod C E} {MNP : CenteredBimod C F} {W : CenteredBimod C G}
    {NP : CenteredBimod D F} {MNP' : CenteredBimod C F} {W' : CenteredBimod C G}
    {NPL : CenteredBimod D G} {U : CenteredBimod C G}
    {PL : CenteredBimod E G} {V : CenteredBimod C G} {NPL' : CenteredBimod D G}
    {U' : CenteredBimod C G}
    (cMN : CenteredBimod.Composite M N MN) (cMNP : CenteredBimod.Composite MN P MNP)
    (cW : CenteredBimod.Composite MNP L W) (cNP : CenteredBimod.Composite N P NP)
    (cMNP' : CenteredBimod.Composite M NP MNP') (cW' : CenteredBimod.Composite MNP' L W')
    (cNPL : CenteredBimod.Composite NP L NPL) (cU : CenteredBimod.Composite M NPL U)
    (cPL : CenteredBimod.Composite P L PL) (cV : CenteredBimod.Composite MN PL V)
    (cNPL' : CenteredBimod.Composite N PL NPL') (cU' : CenteredBimod.Composite M NPL' U')
    {a₁ : W ⟶ V} {a₂ : V ⟶ U'} {a₃ : MNP ⟶ MNP'} {b₁ : W ⟶ W'} {b₂ : W' ⟶ U}
    {a₄ : NPL ⟶ NPL'} {b₃ : U ⟶ U'}
    (ha₁ : TensorCat.IsAssociator cMNP.toComposite.functor cW.toComposite.functor
      cPL.toComposite.functor cV.toComposite.functor a₁.toHom.toBimoduleFunctor)
    (ha₂ : TensorCat.IsAssociator cMN.toComposite.functor cV.toComposite.functor
      cNPL'.toComposite.functor cU'.toComposite.functor a₂.toHom.toBimoduleFunctor)
    (ha₃ : TensorCat.IsAssociator cMN.toComposite.functor cMNP.toComposite.functor
      cNP.toComposite.functor cMNP'.toComposite.functor a₃.toHom.toBimoduleFunctor)
    (hb₁ : CenteredBimod.IsInducedFunctor cW cW' a₃ (𝟙 L) b₁)
    (hb₂ : TensorCat.IsAssociator cMNP'.toComposite.functor cW'.toComposite.functor
      cNPL.toComposite.functor cU.toComposite.functor b₂.toHom.toBimoduleFunctor)
    (ha₄ : TensorCat.IsAssociator cNP.toComposite.functor cNPL.toComposite.functor
      cPL.toComposite.functor cNPL'.toComposite.functor a₄.toHom.toBimoduleFunctor)
    (hb₃ : CenteredBimod.IsInducedFunctor cU cU' (𝟙 M) a₄ b₃) :
    Nonempty (a₁ ≫ a₂ ≅ b₁ ≫ b₂ ≫ b₃) := by
  obtain ⟨η⟩ := nonempty_iso_bimodAssociator_pentagon cMN.toComposite cMNP.toComposite
    cW.toComposite cNP.toComposite cMNP'.toComposite cW'.toComposite cNPL.toComposite
    cU.toComposite cPL.toComposite cV.toComposite cNPL'.toComposite cU'.toComposite
    ha₁ ha₂ ha₃ hb₁ hb₂ ha₄ hb₃
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

end BraidedDualizability.TwoCells
