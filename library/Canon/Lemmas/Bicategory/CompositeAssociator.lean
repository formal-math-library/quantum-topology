import Canon.Lemmas.Bicategory.CompositeEndsAssoc
import Canon.Lemmas.Bicategory.CompositeUnitSquares
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit

/-!
# The cells of threefold composites

The associativity cells and the unit cells of the two bracketings of a composite of three monoidal
homomorphisms correspond to one another.
-/

universe w₀ w₁ w₂ w₃ v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- Squares of threefold composites in two bracketings correspond along the comparison of their
ends. -/
theorem SquareComm.of_assoc {E D : Type*} [Bicategory E] [Bicategory D] (K : E ⥤ᵖ D)
    {p p' : D} {a₀ a₀' a₁ a₁' a₂ a₂' : E} {u : p ⟶ p'} {v : a₀ ⟶ a₀'} {v₁ : a₁ ⟶ a₁'}
    {v₂ : a₂ ⟶ a₂'} {x : p ⟶ K.obj a₀} {x' : p' ⟶ K.obj a₀'} {y : a₀ ⟶ a₁} {y' : a₀' ⟶ a₁'}
    {z : a₁ ⟶ a₂} {z' : a₁' ⟶ a₂'} {yz : a₀ ⟶ a₂} {yz' : a₀' ⟶ a₂'} {xy : p ⟶ K.obj a₁}
    {xy' : p' ⟶ K.obj a₁'} {l r : p ⟶ K.obj a₂} {l' r' : p' ⟶ K.obj a₂'}
    {ρ : u ≫ x' ≅ x ≫ K.map v} {τ : v ≫ y' ≅ y ≫ v₁} {σ : v₁ ≫ z' ≅ z ≫ v₂}
    {τσ : v ≫ yz' ≅ yz ≫ v₂} {ρτ : u ≫ xy' ≅ xy ≫ K.map v₁} {L : u ≫ l' ≅ l ≫ K.map v₂}
    {R : u ≫ r' ≅ r ≫ K.map v₂} {a : y ≫ z ≅ yz} {a' : y' ≫ z' ≅ yz'} {b : x ≫ K.map yz ≅ l}
    {b' : x' ≫ K.map yz' ≅ l'} {c : x ≫ K.map y ≅ xy} {c' : x' ≫ K.map y' ≅ xy'}
    {d : xy ≫ K.map z ≅ r} {d' : xy' ≫ K.map z' ≅ r'}
    (ha : SquareComm (pasteNat τ σ) τσ a.hom a'.hom)
    (hb : SquareComm (pasteNat ρ (K.mapSquare τσ)) L b.hom b'.hom)
    (hc : SquareComm (pasteNat ρ (K.mapSquare τ)) ρτ c.hom c'.hom)
    (hd : SquareComm (pasteNat ρτ (K.mapSquare σ)) R d.hom d'.hom) {e : l ⟶ r} {e' : l' ⟶ r'}
    (he : x ◁ K.map₂ a.hom ≫ b.hom ≫ e =
      x ◁ (K.mapComp y z).hom ≫ (α_ _ _ _).inv ≫ c.hom ▷ K.map z ≫ d.hom)
    (he' : x' ◁ K.map₂ a'.hom ≫ b'.hom ≫ e' =
      x' ◁ (K.mapComp y' z').hom ≫ (α_ _ _ _).inv ≫ c'.hom ▷ K.map z' ≫ d'.hom) :
    SquareComm L R e e' := by
  have h₁ := ((SquareComm.map K ha).whiskerLeft ρ).comp hb
  have h₂ := ((SquareComm.mapComp_hom K τ σ).whiskerLeft ρ).comp <|
    (SquareComm.associator_inv ρ (K.mapSquare τ) (K.mapSquare σ)).comp <|
      (hc.whiskerRight (K.mapSquare σ)).comp hd
  rw [← he, ← he', ← Category.assoc, ← Category.assoc] at h₂
  exact SquareComm.of_comp_left (σ := whiskerLeftIso x (K.map₂Iso a) ≪≫ b)
    (σ' := whiskerLeftIso x' (K.map₂Iso a') ≪≫ b') h₁ h₂

/-- The comparisons of an end that is already composed agree. -/
theorem core_refl_assoc {E D : Type*} [Bicategory E] [Bicategory D] (K : E ⥤ᵖ D) {p : D}
    {a b c : E} (x : p ⟶ K.obj a) (y : a ⟶ b) (z : b ⟶ c) :
    x ◁ K.map₂ (𝟙 (y ≫ z)) ≫ 𝟙 (x ≫ K.map (y ≫ z)) ≫
        (whiskerLeftIso x (K.mapComp y z) ≪≫ (α_ _ _ _).symm).hom =
      x ◁ (K.mapComp y z).hom ≫ (α_ _ _ _).inv ≫ 𝟙 (x ≫ K.map y) ▷ K.map z ≫ 𝟙 _ := by
  simp

namespace MonoidalHomomorphismData

variable {M : Type u₀} [Bicategory.{w₀, v₀} M] {M' : Type u₁} [Bicategory.{w₁, v₁} M']
  {M'' : Type u₂} [Bicategory.{w₂, v₂} M''] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {T : TensorAssociator N} {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {V : TensorUnit T} (F : MonoidalHomomorphismData U U') (G : MonoidalHomomorphismData U' U'')
  (K : MonoidalHomomorphismData U'' V)

/-- The first bracketing of a threefold composite. -/
abbrev compFirst : MonoidalHomomorphismData U V :=
  SymBicatComp.compMonoidal (SymBicatComp.compMonoidal F G) K

/-- The second bracketing of a threefold composite. -/
abbrev compSecond : MonoidalHomomorphismData U V :=
  SymBicatComp.compMonoidal F (SymBicatComp.compMonoidal G K)

/-- The comparison of the tensor constraints of the two bracketings. -/
def assocχ (A B : M) : (compFirst F G K).χApp A B ≅ (compSecond F G K).χApp A B :=
  whiskerLeftIso _ (K.mapComp (G.χApp (F.obj A) (F.obj B)) (G.map (F.χApp A B))) ≪≫
    (α_ _ _ _).symm

/-- The comparison of the unit constraints of the two bracketings. -/
def assocι : (compFirst F G K).ι.hom ≅ (compSecond F G K).ι.hom :=
  whiskerLeftIso K.ι.hom (K.mapComp G.ι.hom (G.map F.ι.hom)) ≪≫ (α_ _ _ _).symm

section Ends

variable {F G K} {P Q : N} {A'' B'' : M''} {A' B' : M'} {A B : M} {X₁ : P ⟶ K.obj A''}
  {X₂ : Q ⟶ K.obj B''} {Y₁ : A'' ⟶ G.obj A'} {Y₂ : B'' ⟶ G.obj B'} {Z₁ : A' ⟶ F.obj A}
  {Z₂ : B' ⟶ F.obj B} {YZ₁ : A'' ⟶ G.obj (F.obj A)} {YZ₂ : B'' ⟶ G.obj (F.obj B)}
  {XY₁ : P ⟶ K.obj (G.obj A')} {XY₂ : Q ⟶ K.obj (G.obj B')}
  {L₁ R₁ : P ⟶ K.obj (G.obj (F.obj A))} {L₂ R₂ : Q ⟶ K.obj (G.obj (F.obj B))}

/-- The comparisons of ends of a threefold composite agree. -/
theorem compTensorEnd_assoc {a₁ : Y₁ ≫ G.map Z₁ ≅ YZ₁} {a₂ : Y₂ ≫ G.map Z₂ ≅ YZ₂}
    {b₁ : X₁ ≫ K.map YZ₁ ≅ L₁} {b₂ : X₂ ≫ K.map YZ₂ ≅ L₂} {c₁ : X₁ ≫ K.map Y₁ ≅ XY₁}
    {c₂ : X₂ ≫ K.map Y₂ ≅ XY₂} {d₁ : XY₁ ≫ K.map (G.map Z₁) ≅ R₁}
    {d₂ : XY₂ ≫ K.map (G.map Z₂) ≅ R₂} {e₁ : L₁ ≅ R₁} {e₂ : L₂ ≅ R₂}
    (h₁ : X₁ ◁ K.map₂ a₁.hom ≫ b₁.hom ≫ e₁.hom =
      X₁ ◁ (K.mapComp Y₁ (G.map Z₁)).hom ≫ (α_ _ _ _).inv ≫ c₁.hom ▷ K.map (G.map Z₁) ≫ d₁.hom)
    (h₂ : X₂ ◁ K.map₂ a₂.hom ≫ b₂.hom ≫ e₂.hom =
      X₂ ◁ (K.mapComp Y₂ (G.map Z₂)).hom ≫ (α_ _ _ _).inv ≫ c₂.hom ▷ K.map (G.map Z₂) ≫ d₂.hom) :
    K.tensorEnd X₁ X₂ ◁ K.map₂ (compTensorEnd (H := F) (K := G) a₁ a₂).hom ≫
        (compTensorEnd (H := SymBicatComp.compMonoidal F G) (K := K) b₁ b₂).hom ≫
        (T.tensorHomIso e₁ e₂).hom ▷ (compFirst F G K).χApp A B ≫
          T.tensorHom R₁ R₂ ◁ (assocχ F G K A B).hom =
      K.tensorEnd X₁ X₂ ◁ (K.mapComp (G.tensorEnd Y₁ Y₂) (G.map (F.tensorEnd Z₁ Z₂))).hom ≫
        (α_ _ _ _).inv ≫ (compTensorEnd (H := G) (K := K) c₁ c₂).hom ▷
            K.map (G.map (F.tensorEnd Z₁ Z₂)) ≫
          (compTensorEnd (H := F) (K := SymBicatComp.compMonoidal G K) d₁ d₂).hom := by
  have key {P : N} {A'' : M''} {A' : M'} {A : M} {X : P ⟶ K.obj A''} {Y : A'' ⟶ G.obj A'}
      {Z : A' ⟶ F.obj A} {YZ : A'' ⟶ G.obj (F.obj A)} {XY : P ⟶ K.obj (G.obj A')}
      {L R : P ⟶ K.obj (G.obj (F.obj A))} {a : Y ≫ G.map Z ≅ YZ} {b : X ≫ K.map YZ ≅ L}
      {c : X ≫ K.map Y ≅ XY} {d : XY ≫ K.map (G.map Z) ≅ R} {e : L ≅ R}
      (h : X ◁ K.map₂ a.hom ≫ b.hom ≫ e.hom =
        X ◁ (K.mapComp Y (G.map Z)).hom ≫ (α_ _ _ _).inv ≫ c.hom ▷ K.map (G.map Z) ≫ d.hom) :
      X ◁ ((K.mapComp Y (G.map Z)).inv ≫ K.map₂ a.hom) ≫ b.hom ≫ e.hom =
        (α_ _ _ _).inv ≫ c.hom ▷ K.map (G.map Z) ≫ d.hom := by
    rw [whiskerLeft_comp, Category.assoc, h, whiskerLeft_inv_hom_assoc]
  have hT := core_merge_assoc T.tensor (p := (P, Q)) (x := (X₁ ×ₘ X₂ : (P, Q) ⟶ _))
    (y := (K.map Y₁ ×ₘ K.map Y₂ : (K.obj A'', K.obj B'') ⟶ (K.obj (G.obj A'), K.obj (G.obj B'))))
    (w := (K.map (G.map Z₁) ×ₘ K.map (G.map Z₂) : (K.obj (G.obj A'), K.obj (G.obj B')) ⟶
      (K.obj (G.obj (F.obj A)), K.obj (G.obj (F.obj B)))))
    (yw := (K.map YZ₁ ×ₘ K.map YZ₂ : (K.obj A'', K.obj B'') ⟶ _)) (xy := XY₁ ×ₘ XY₂)
    (z := L₁ ×ₘ L₂) (z' := R₁ ×ₘ R₂)
    (((K.mapComp Y₁ (G.map Z₁)).inv ≫ K.map₂ a₁.hom) ×ₘ
      ((K.mapComp Y₂ (G.map Z₂)).inv ≫ K.map₂ a₂.hom))
    (Iso.prod c₁ c₂).hom (Iso.prod d₁ d₂).hom (Iso.prod b₁ b₂).hom (Iso.prod e₁ e₂).hom
    (Prod.ext (key h₁) (key h₂)) (core_comp_map₂ (K.toPseudofunctor.prod K.toPseudofunctor)
      T.tensor (Y₁ ×ₘ Y₂ : (A'', B'') ⟶ (G.obj A', G.obj B'))
      (G.map Z₁ ×ₘ G.map Z₂ : (G.obj A', G.obj B') ⟶ (G.obj (F.obj A), G.obj (F.obj B)))
      (h := (YZ₁ ×ₘ YZ₂ : (A'', B'') ⟶ (G.obj (F.obj A), G.obj (F.obj B)))) (Iso.prod a₁ a₂).hom)
  exact core_end_assoc K.χ.hom
    (y := (Y₁ ×ₘ Y₂ : (A'', B'') ⟶ (G.obj A', G.obj B')))
    (w := (G.map Z₁ ×ₘ G.map Z₂ : (G.obj A', G.obj B') ⟶ (G.obj (F.obj A), G.obj (F.obj B))))
    (yw := (YZ₁ ×ₘ YZ₂ : (A'', B'') ⟶ (G.obj (F.obj A), G.obj (F.obj B))))
    (Iso.prod a₁ a₂).hom _ _ _ _ _ _ (K.mapSquare (G.χ.hom.naturality (Z₁ ×ₘ Z₂)))
    (core_comp_map₂ S''.tensor K.toPseudofunctor _ _ _).symm
    (core_map₂_endMove K.toPseudofunctor _ (G.mapComp _ _).hom (G.χ.hom.naturality (Z₁ ×ₘ Z₂)))
    _ _ _ _ hT

end Ends

/-- The comparisons of identity ends of a threefold composite agree. -/
theorem idEndIso_assoc (A : M) :
    𝟙 _ ◁ K.map₂ (F.idEndIso G A).hom ≫
        ((SymBicatComp.compMonoidal F G).idEndIso K A).hom ≫ 𝟙 _ =
      𝟙 _ ◁ (K.mapComp (𝟙 (G.obj (F.obj A))) (G.map (𝟙 (F.obj A)))).hom ≫ (α_ _ _ _).inv ≫
        (G.idEndIso K (F.obj A)).hom ▷ K.map (G.map (𝟙 (F.obj A))) ≫
          (F.idEndIso (SymBicatComp.compMonoidal G K) A).hom := by
  change 𝟙 _ ◁ K.map₂ ((λ_ _).hom ≫ (G.mapId _).hom) ≫ ((λ_ _).hom ≫ (K.mapId _).hom) ≫ 𝟙 _ =
    𝟙 _ ◁ (K.mapComp (𝟙 (G.obj (F.obj A))) (G.map (𝟙 (F.obj A)))).hom ≫ (α_ _ _ _).inv ≫
      ((λ_ _).hom ≫ (K.mapId _).hom) ▷ K.map (G.map (𝟙 (F.obj A))) ≫
        (λ_ _).hom ≫ K.map₂ (G.mapId _).hom ≫ (K.mapId _).hom
  simp [Pseudofunctor.map₂_left_unitor]

/-- The comparison of the ends `(χ ⊗ 1) ≫ χ` of the two bracketings. -/
def assocLeft (A B C : M) : (compFirst F G K).χLeft A B C ≅ (compSecond F G K).χLeft A B C :=
  whiskerRightIso (T.tensorHomIso (assocχ F G K A B) (Iso.refl _)) _ ≪≫
    whiskerLeftIso _ (assocχ F G K (S.tensorObj A B) C)

/-- The comparison of the ends `(1 ⊗ χ) ≫ χ` of the two bracketings. -/
def assocRight (A B C : M) : (compFirst F G K).χRight A B C ≅ (compSecond F G K).χRight A B C :=
  whiskerRightIso (T.tensorHomIso (Iso.refl _) (assocχ F G K B C)) _ ≪≫
    whiskerLeftIso _ (assocχ F G K A (S.tensorObj B C))

/-- The associativity squares of the two bracketings correspond. -/
theorem assocωSquare (A B C : M) :
    SquareComm ((compFirst F G K).ωSquare A B C) ((compSecond F G K).ωSquare A B C)
      (assocLeft F G K A B C).hom (assocRight F G K A B C).hom := by
  have hd := F.compωSquare (SymBicatComp.compMonoidal G K) A B C
  have hm : (SymBicatComp.compMonoidal G K).mapSquare (F.ωSquare A B C) =
      K.mapSquare (G.mapSquare (F.ωSquare A B C)) := Pseudofunctor.mapSquare_comp _ _ _
  rw [hm] at hd
  refine SquareComm.of_assoc K.toPseudofunctor (F.compωSquare G A B C)
    ((SymBicatComp.compMonoidal F G).compωSquare K A B C)
    (G.compωSquare K (F.obj A) (F.obj B) (F.obj C)) hd ?_ ?_
  · rw [compEndLeft_eq, compEndLeft_eq, compEndLeft_eq, compEndLeft_eq]
    exact compTensorEnd_assoc (e₁ := assocχ F G K A B) (e₂ := Iso.refl _)
      (core_refl_assoc K.toPseudofunctor _ _ _) (idEndIso_assoc F G K C)
  · rw [compEndRight_eq, compEndRight_eq, compEndRight_eq, compEndRight_eq]
    exact compTensorEnd_assoc (e₁ := Iso.refl _) (e₂ := assocχ F G K B C)
      (idEndIso_assoc F G K A) (core_refl_assoc K.toPseudofunctor _ _ _)

/-- The comparison of the ends `(ι ⊗ 1) ≫ χ` of the two bracketings. -/
def assocUnitLeft (A : M) :
    (compFirst F G K).tensorEnd (compFirst F G K).ι.hom (𝟙 ((compFirst F G K).obj A)) ≅
      (compSecond F G K).tensorEnd (compSecond F G K).ι.hom (𝟙 ((compSecond F G K).obj A)) :=
  whiskerRightIso (T.tensorHomIso (assocι F G K) (Iso.refl _)) _ ≪≫
    whiskerLeftIso _ (assocχ F G K U.unit A)

/-- The comparison of the ends `(1 ⊗ ι) ≫ χ` of the two bracketings. -/
def assocUnitRight (A : M) :
    (compFirst F G K).tensorEnd (𝟙 ((compFirst F G K).obj A)) (compFirst F G K).ι.hom ≅
      (compSecond F G K).tensorEnd (𝟙 ((compSecond F G K).obj A)) (compSecond F G K).ι.hom :=
  whiskerRightIso (T.tensorHomIso (Iso.refl _) (assocι F G K)) _ ≪≫
    whiskerLeftIso _ (assocχ F G K A U.unit)

/-- The left unit squares of the two bracketings correspond. -/
theorem assocγSquare (A : M) :
    SquareComm ((compFirst F G K).γSquare A) ((compSecond F G K).γSquare A)
      (assocUnitLeft F G K A).hom (𝟙 _) := by
  have hd := F.compγSquare (SymBicatComp.compMonoidal G K) A
  have hm : (SymBicatComp.compMonoidal G K).mapSquare (F.γSquare A) =
      K.mapSquare (G.mapSquare (F.γSquare A)) := Pseudofunctor.mapSquare_comp _ _ _
  rw [hm] at hd
  exact SquareComm.of_assoc K.toPseudofunctor (F.compγSquare G A)
    ((SymBicatComp.compMonoidal F G).compγSquare K A) (G.compγSquare K (F.obj A)) hd
    (compTensorEnd_assoc (e₁ := assocι F G K) (e₂ := Iso.refl _)
      (core_refl_assoc K.toPseudofunctor _ _ _) (idEndIso_assoc F G K A)) (idEndIso_assoc F G K A)

/-- The right unit squares of the two bracketings correspond. -/
theorem assocδEndSquare (A : M) :
    SquareComm ((compFirst F G K).δEndSquare A) ((compSecond F G K).δEndSquare A)
      (assocUnitRight F G K A).hom (𝟙 _) := by
  have hd := F.compδEndSquare (SymBicatComp.compMonoidal G K) A
  have hm : (SymBicatComp.compMonoidal G K).mapSquare (F.δEndSquare A) =
      K.mapSquare (G.mapSquare (F.δEndSquare A)) := Pseudofunctor.mapSquare_comp _ _ _
  rw [hm] at hd
  exact SquareComm.of_assoc K.toPseudofunctor (F.compδEndSquare G A)
    ((SymBicatComp.compMonoidal F G).compδEndSquare K A) (G.compδEndSquare K (F.obj A)) hd
    (compTensorEnd_assoc (e₁ := Iso.refl _) (e₂ := assocι F G K) (idEndIso_assoc F G K A)
      (core_refl_assoc K.toPseudofunctor _ _ _)) (idEndIso_assoc F G K A)

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
