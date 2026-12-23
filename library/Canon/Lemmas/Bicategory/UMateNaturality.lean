/-
The mate `u•` of the cell `u` of braided monoidal homomorphism data is a modification.
-/
import Canon.Lemmas.Bicategory.OmegaStarNaturality

/-!
# The mate `u•` of `u` is natural

For braided monoidal homomorphism data `H : M → M′`, the cell `u•_{A,B}`
(`BraidedMonoidalHomomorphismData.uMate`) is the mate of the inverse of `u_{B,A}` under the
adjoint equivalences `b′ ⊣ b′•` and `H(b) ⊣ H(b•)`.

* `core_uMate_squareComm`: over plain cells of a bicategory, the mate of the inverse of a
  family of cells that satisfies the modification law (`SquareComm`), under two families of
  adjoint equivalences whose counit and unit satisfy it, satisfies the modification law.
* `BraidedMonoidalHomomorphismData.uMate_naturality`: the modification law of `u•` in `(A, B)`.
* `BraidedMonoidalHomomorphismData.uMate_hom_eq_mateEquiv`: `u•_{A,B}` is Mathlib's mate of the
  inverse of `u_{B,A}` under `b′ ⊣ b′•` and `H(b) ⊣ H(b•)`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Squares

variable {C : Type*} [Bicategory C]

/-- The inverse right unitors satisfy the modification law. -/
theorem SquareComm.rightUnitor_inv {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) :
    SquareComm n (pasteNat n (idNat v)) (ρ_ x).inv (ρ_ x').inv :=
  SquareComm.inv (ρ_ x) (ρ_ x') (SquareComm.rightUnitor_hom n)

/-- The mate of the inverse of a family of cells `w : l₁ ≫ h ≅ g ≫ l₂` satisfies the
modification law if `w`, the counit `k : r₁ ≫ l₁ ≅ 𝟙` and the unit `e : 𝟙 ≅ l₂ ≫ r₂` do, over
plain cells of a bicategory: every cell of the pasting is whiskered along pasted squares. -/
theorem core_uMate_squareComm {c d e f c' d' e' f' : C} {xc : c ⟶ c'} {xd : d ⟶ d'}
    {xe : e ⟶ e'} {xf : f ⟶ f'} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f} {r₂ : f ⟶ e} {g : c ⟶ e}
    {h : d ⟶ f} {l₁' : c' ⟶ d'} {r₁' : d' ⟶ c'} {l₂' : e' ⟶ f'} {r₂' : f' ⟶ e'} {g' : c' ⟶ e'}
    {h' : d' ⟶ f'} {nl₁ : xc ≫ l₁' ≅ l₁ ≫ xd} {nr₁ : xd ≫ r₁' ≅ r₁ ≫ xc}
    {nl₂ : xe ≫ l₂' ≅ l₂ ≫ xf} {nr₂ : xf ≫ r₂' ≅ r₂ ≫ xe} {ng : xc ≫ g' ≅ g ≫ xe}
    {nh : xd ≫ h' ≅ h ≫ xf} (k : r₁ ≫ l₁ ≅ 𝟙 d) (k' : r₁' ≫ l₁' ≅ 𝟙 d') (w : l₁ ≫ h ≅ g ≫ l₂)
    (w' : l₁' ≫ h' ≅ g' ≫ l₂') (η : 𝟙 e ≅ l₂ ≫ r₂) (η' : 𝟙 e' ≅ l₂' ≫ r₂')
    (hk : SquareComm (pasteNat nr₁ nl₁) (idNat xd) k.hom k'.hom)
    (hw : SquareComm (pasteNat nl₁ nh) (pasteNat ng nl₂) w.hom w'.hom)
    (hη : SquareComm (idNat xe) (pasteNat nl₂ nr₂) η.hom η'.hom) :
    SquareComm (pasteNat nr₁ ng) (pasteNat nh nr₂)
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ η ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso w.symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso k _ ≪≫ λ_ _ : r₁ ≫ g ≅ h ≫ r₂).hom
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ η' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso w'.symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso k' _ ≪≫ λ_ _ : r₁' ≫ g' ≅ h' ≫ r₂').hom :=
  (SquareComm.rightUnitor_inv _).comp <|
    (SquareComm.whiskerLeft _ hη).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.associator_inv _ _ _)).comp <|
    (SquareComm.whiskerLeft _ ((SquareComm.inv w w' hw).whiskerRight _)).comp <|
    (SquareComm.whiskerLeft _ (SquareComm.associator_hom _ _ _)).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (hk.whiskerRight _).comp (SquareComm.leftUnitor_hom _)

/-- Over plain cells of a bicategory, the pasting that defines the mate of the inverse of `w`
is Mathlib's mate of `w⁻¹` under adjunctions `l₁ ⊣ r₁` with counit `k` and `l₂ ⊣ r₂` with unit
`η`. -/
theorem core_uMate_eq_mateEquiv {c d e f : C} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
    {r₂ : f ⟶ e} {g : c ⟶ e} {h : d ⟶ f} (k : r₁ ≫ l₁ ≅ 𝟙 d) (w : l₁ ≫ h ≅ g ≫ l₂)
    (η : 𝟙 e ≅ l₂ ≫ r₂) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (hk : adj₁.counit = k.hom)
    (hη : adj₂.unit = η.hom) :
    ((ρ_ _).symm ≪≫ whiskerLeftIso _ η ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso w.symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso k _ ≪≫ λ_ _ : r₁ ≫ g ≅ h ≫ r₂).hom =
      mateEquiv adj₁ adj₂ w.inv := by
  rw [mateEquiv_apply', hk, hη]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Squares

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'}

/-- The counit `b• ≫ b ≅ 𝟙` of the braiding satisfies the modification law. -/
theorem Braiding.bCounitIso_squareComm (β : Braiding S) {A B A' B' : M} (f : A ⟶ A')
    (g : B ⟶ B') :
    SquareComm (pasteNat (β.bInvNat f g) (β.bNat f g)) (idNat (S.tensorHom g f))
      (β.bCounitIso A B).hom (β.bCounitIso A' B').hom :=
  β.counit.hom.as.naturality (f ×ₘ g)

/-- The unit `𝟙 ≅ b ≫ b•` of the braiding satisfies the modification law. -/
theorem Braiding.unit_squareComm (β : Braiding S) {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    SquareComm (idNat (S.tensorHom f g)) (pasteNat (β.bNat f g) (β.bInvNat f g))
      (β.unit.hom.as.app (A, B)) (β.unit.hom.as.app (A', B')) :=
  β.unit.hom.as.naturality (f ×ₘ g)

namespace BraidedMonoidalHomomorphismData

variable {π : Pentagonator S} {π' : Pentagonator S'} {hπ : π.Associahedron}
  {hπ' : π'.Associahedron} {U : TensorUnit S} {U' : TensorUnit S'} {ν : TwoUnitors U}
  {ν' : TwoUnitors U'} {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'} (H : BraidedMonoidalHomomorphismData Br Br')

/-- The modification law of `u•`: its components are natural in `(A, B)`. -/
theorem uMate_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S'.tensorHom (H.map f) (H.map g) ◁ (H.uMate A' B').hom ≫
        (pasteNat (tensorComparisonNat H.χ.hom f g)
          (H.mapSquare (Br.braiding.bInvNat g f))).hom =
      (pasteNat (Br'.braiding.bInvNat (H.map g) (H.map f))
          (tensorComparisonNat H.χ.hom g f)).hom ≫
        (H.uMate A B).hom ▷ H.map (S.tensorHom g f) :=
  core_uMate_squareComm (Br'.braiding.bCounitIso (H.obj B) (H.obj A))
    (Br'.braiding.bCounitIso (H.obj B') (H.obj A')) (H.u B A) (H.u B' A')
    ((H.mapId _).symm ≪≫ H.map₂Iso ⟨Br.braiding.unit.hom.as.app (B, A),
      Br.braiding.unit.inv.as.app (B, A),
      congrArg (fun m => m.as.app (B, A)) Br.braiding.unit.hom_inv_id,
      congrArg (fun m => m.as.app (B, A)) Br.braiding.unit.inv_hom_id⟩ ≪≫ H.mapComp _ _)
    ((H.mapId _).symm ≪≫ H.map₂Iso ⟨Br.braiding.unit.hom.as.app (B', A'),
      Br.braiding.unit.inv.as.app (B', A'),
      congrArg (fun m => m.as.app (B', A')) Br.braiding.unit.hom_inv_id,
      congrArg (fun m => m.as.app (B', A')) Br.braiding.unit.inv_hom_id⟩ ≪≫ H.mapComp _ _)
    (Br'.braiding.bCounitIso_squareComm (H.map g) (H.map f)) (H.u_naturality g f)
    ((SquareComm.inv _ _ (SquareComm.mapId_hom H.toPseudofunctor _)).comp <|
      (SquareComm.map H.toPseudofunctor (Br.braiding.unit_squareComm g f)).comp <|
      SquareComm.mapComp_hom H.toPseudofunctor _ _)

/-- `u•_{A,B}` is Mathlib's mate of the inverse of `u_{B,A}` under the adjunctions `b′ ⊣ b′•`
and `H(b) ⊣ H(b•)`. -/
theorem uMate_hom_eq_mateEquiv (A B : M) :
    (H.uMate A B).hom =
      mateEquiv (Br'.braiding.bAdjunction (H.obj B) (H.obj A))
        (H.mapAdjunction (Br.braiding.bAdjunction B A)) (H.u B A).inv :=
  core_uMate_eq_mateEquiv (Br'.braiding.bCounitIso (H.obj B) (H.obj A)) (H.u B A)
    ((H.mapId _).symm ≪≫ H.map₂Iso ⟨Br.braiding.unit.hom.as.app (B, A),
      Br.braiding.unit.inv.as.app (B, A),
      congrArg (fun m => m.as.app (B, A)) Br.braiding.unit.hom_inv_id,
      congrArg (fun m => m.as.app (B, A)) Br.braiding.unit.inv_hom_id⟩ ≪≫ H.mapComp _ _)
    _ _ rfl rfl

end BraidedMonoidalHomomorphismData

end CategoryTheory.Bicategory
