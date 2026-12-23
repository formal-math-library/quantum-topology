/-
Tensored ends and associativity squares along a monoidal transformation.
-/
import Canon.Lemmas.Bicategory.OverCubes

/-!
# Cells over cells along a monoidal transformation

A transformation `θ : F ⟶ G` of homomorphisms of bicategories carries a square along `F` with an end
`e` to one along `G` with the end `e ≫ θ`. So 2-morphisms that lie over 2-morphisms along `F` do so
along `G`. For a monoidal transformation this is compatible with tensor products and with the
associativity squares.

* `CategoryTheory.Pseudofunctor.StrongTrans.overCell_map`: cells over cells.
* `CategoryTheory.Bicategory.MonoidalTransformationData.tensorSquare_squareComm`: tensored squares.
* `CategoryTheory.Bicategory.MonoidalTransformationData.ωSquareAt_squareComm`: associativity
  squares.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F G : A ⥤ᵖ D}
  (θ : StrongTrans F G) {z z' w : D} {X Y Z : A} {e : z ⟶ F.obj X} {e' : z ⟶ G.obj X}
  {e₁ : z' ⟶ F.obj Y} {e₁' : z' ⟶ G.obj Y} {e₂ : w ⟶ F.obj Z} {e₂' : w ⟶ G.obj Z}
  {c : e ≫ θ.app X ≅ e'} {c₁ : e₁ ≫ θ.app Y ≅ e₁'} {c₂ : e₂ ≫ θ.app Z ≅ e₂'}

/-- Cells over cells are transported along a transformation. -/
theorem overCell_map {u v : z ⟶ z'} {p q : X ⟶ Y} {n : u ≫ e₁ ≅ e ≫ F.map p}
    {m : v ≫ e₁ ≅ e ≫ F.map q} {n' : u ≫ e₁' ≅ e' ≫ G.map p} {m' : v ≫ e₁' ≅ e' ≫ G.map q}
    (hn : SquareComm (pasteNat n (θ.naturality p)) n' c.hom c₁.hom)
    (hm : SquareComm (pasteNat m (θ.naturality q)) m' c.hom c₁.hom) {t : u ⟶ v} {s : p ⟶ q}
    (h : F.OverCell n m t s) : G.OverCell n' m' t s :=
  LegsComm.congr_ends c c₁ hn hm (LegsComm.pasteNat h (θ.naturality_naturality s))

/-- Composite squares along a transformation. -/
theorem compOver_squareComm {u : z ⟶ z'} {v : z' ⟶ w} {p : X ⟶ Y} {q : Y ⟶ Z}
    {n : u ≫ e₁ ≅ e ≫ F.map p} {m : v ≫ e₂ ≅ e₁ ≫ F.map q} {n' : u ≫ e₁' ≅ e' ≫ G.map p}
    {m' : v ≫ e₂' ≅ e₁' ≫ G.map q}
    (hn : SquareComm (pasteNat n (θ.naturality p)) n' c.hom c₁.hom)
    (hm : SquareComm (pasteNat m (θ.naturality q)) m' c₁.hom c₂.hom) :
    SquareComm (pasteNat (F.compOver n m) (θ.naturality (p ≫ q))) (G.compOver n' m') c.hom
      c₂.hom := by
  have h := hn.sqVPaste hm
  rw [← pasteNat_sqVPaste] at h
  exact h.of_legsComm_iso (Iso.refl _) (G.mapComp p q).symm
    ((OverCell.compOver_legsComm n m).pasteNat (θ.naturality_sqVPaste p q))
    (OverCell.compOver_legsComm n' m')

/-- Identity squares along a transformation. -/
theorem idOver_squareComm (c : e ≫ θ.app X ≅ e') :
    SquareComm (pasteNat (F.idOver e) (θ.naturality (𝟙 X))) (G.idOver e') c.hom c.hom := by
  have h₁ : LegsComm (unitSquare e) (F.idOver e) (𝟙 (𝟙 z)) (F.mapId X).inv := by
    simp [LegsComm, unitSquare, idOver]
  have h₂ : LegsComm (unitSquare e') (G.idOver e') (𝟙 (𝟙 z)) (G.mapId X).inv := by
    simp [LegsComm, unitSquare, idOver]
  have h₃ : LegsComm (θ.naturality (𝟙 X)) (unitSquare (θ.app X)) (F.mapId X).hom
      (G.mapId X).hom := by
    simp [LegsComm, unitSquare]
  have h₄ : SquareComm (unitSquare (e ≫ θ.app X)) (unitSquare e') c.hom c.hom := by
    simp [SquareComm, unitSquare]
  rw [← pasteNat_unitSquare] at h₄
  exact h₄.of_legsComm_iso (Iso.refl _) (G.mapId X).symm
    (h₁.pasteNat (LegsComm.inv (F.mapId X) (G.mapId X) h₃)) h₂

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Two squares that close cubes with the same third one are conjugate. -/
theorem SquareComm.of_cubes {a₀ a₁ c₀ c₁ b₀ b₁ d₀ d₁ : D} {m₀ : a₀ ⟶ c₀} {m₁ : a₁ ⟶ c₁}
    {k₀ : b₀ ⟶ d₀} {k₁ : b₁ ⟶ d₁} {a : a₀ ⟶ a₁} {a' : c₀ ⟶ c₁} {x : a₀ ⟶ b₀} {x' : c₀ ⟶ d₀}
    {y : a₁ ⟶ b₁} {y' : c₁ ⟶ d₁} {n : b₀ ⟶ b₁} {n' : d₀ ⟶ d₁} {x₂ : a₀ ⟶ d₀} {y₂ : a₁ ⟶ d₁}
    {A : m₀ ≫ a' ≅ a ≫ m₁} {X : m₀ ≫ x' ≅ x ≫ k₀} {Y : m₁ ≫ y' ≅ y ≫ k₁} {N : k₀ ≫ n' ≅ n ≫ k₁}
    {W : a ≫ y ≅ x ≫ n} {W' : a' ≫ y' ≅ x' ≫ n'} {V : a ≫ y₂ ≅ x₂ ≫ n'} {s : m₀ ≫ x' ≅ x₂}
    {t : m₁ ≫ y' ≅ y₂} {I : 𝟙 d₀ ≫ n' ≅ n' ≫ 𝟙 d₁} (hI : I.hom = (λ_ n').hom ≫ (ρ_ n').inv)
    (hW : SquareComm (pasteNat A Y) (pasteNat X N) W.hom W'.hom)
    (hV : SquareComm (pasteNat A (rhoFace t)) (pasteNat (rhoFace s) I) V.hom W'.hom) :
    SquareComm (pasteNat W N.symm) V (X.symm ≪≫ s).hom (Y.symm ≪≫ t).hom := by
  have h := core_conjCube A W' s t I hI
  have e : V.hom = (conjSquare (pasteNat A.symm W') s t).hom :=
    eq_of_whiskerRight (λ_ (𝟙 d₁)) ((cancel_epi _).1 (hV.symm.trans h))
  unfold SquareComm at *
  rw [e]
  simp only [pasteNat, conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at hW ⊢
  rw [← cancel_epi ((α_ m₀ a' y').inv ≫ A.hom ▷ y' ≫ (α_ a m₁ y').hom ≫ a ◁ Y.hom)]
  simp [← reassoc_of% hW, -Bicategory.whiskerRight_comp, -comp_whiskerLeft]

/-- A pasted square with its first factor replaced. -/
theorem core_faceMerge {a a' b b' c c' : D} {u : a ⟶ a'} {w : a' ⟶ b'} {v : a ⟶ b} {q : b ⟶ b'}
    {r : b' ⟶ c'} {y : b ⟶ c} {k : c ⟶ c'} {x : a ⟶ b'} (N : u ≫ w ≅ v ≫ q) (R : q ≫ r ≅ y ≫ k)
    (S : u ≫ w ≅ x) :
    (pasteNat N R).symm ≪≫ (α_ u w r).symm ≪≫ whiskerRightIso S r =
      α_ v y k ≪≫ whiskerLeftIso v R.symm ≪≫ (α_ v q r).symm ≪≫
        whiskerRightIso (N.symm ≪≫ S) r := by
  ext
  simp [pasteNat]

/-- A 2-morphism before the first factor of a merged composite. -/
theorem core_endCongr {a b b' c c' : D} {x y : a ⟶ b} {z : a ⟶ b'} {r : b ⟶ c} {k : c ⟶ c'}
    {q : b ⟶ b'} {r' : b' ⟶ c'} (T : x ⟶ y) (R : r ≫ k ⟶ q ≫ r') (S : y ≫ q ⟶ z) :
    T ▷ r ▷ k ≫ (α_ y r k).hom ≫ y ◁ R ≫ (α_ y q r').inv ≫ S ▷ r' =
      (α_ x r k).hom ≫ x ◁ R ≫ (α_ x q r').inv ≫ (T ▷ q ≫ S) ▷ r' := by
  rw [comp_whiskerRight, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- The image of a merged composite with a 2-morphism before the first factor. -/
theorem core_map₂_merge {E : Type u₁} [Bicategory.{w₁, v₁} E] (T : E ⥤ᵖ D) {a b c : E}
    {x x' : a ⟶ b} {z : a ⟶ c} (s : x ⟶ x') (f : b ⟶ c) (e : x' ≫ f ⟶ z) :
    T.map₂ s ▷ T.map f ≫ (T.mapComp x' f).inv ≫ T.map₂ e =
      (T.mapComp x f).inv ≫ T.map₂ (s ▷ f ≫ e) := by
  simp [Pseudofunctor.map₂_whisker_right]

end Plain

namespace MonoidalTransformationData

open MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H H' : MonoidalHomomorphismData U U'} (θ : MonoidalTransformationData H H')
  {P P₁ Q Q₁ R : M'} {A A₁ B B₁ C : M}

/-- Isomorphisms of ends along a transformation, tensored. -/
def tensorEndIso {X : P ⟶ H.obj A} {Y : Q ⟶ H.obj B} {X' : P ⟶ H'.obj A} {Y' : Q ⟶ H'.obj B}
    (c : X ≫ θ.app A ≅ X') (d : Y ≫ θ.app B ≅ Y') :
    H.tensorEnd X Y ≫ θ.app (S.tensorObj A B) ≅ H'.tensorEnd X' Y' :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (θ.tensorMod A B).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor _ _ _ _ ≪≫ S'.tensorHomIso c d) _

/-- Tensored squares along a transformation. -/
theorem tensorSquare_squareComm {X : P ⟶ H.obj A} {X₁ : P₁ ⟶ H.obj A₁} {X' : P ⟶ H'.obj A}
    {X₁' : P₁ ⟶ H'.obj A₁} {Y : Q ⟶ H.obj B} {Y₁ : Q₁ ⟶ H.obj B₁} {Y' : Q ⟶ H'.obj B}
    {Y₁' : Q₁ ⟶ H'.obj B₁} {p : P ⟶ P₁} {q : Q ⟶ Q₁} {f : A ⟶ A₁} {g : B ⟶ B₁}
    {σ : p ≫ X₁ ≅ X ≫ H.map f} {σ' : p ≫ X₁' ≅ X' ≫ H'.map f} {τ : q ≫ Y₁ ≅ Y ≫ H.map g}
    {τ' : q ≫ Y₁' ≅ Y' ≫ H'.map g} {c : X ≫ θ.app A ≅ X'} {c₁ : X₁ ≫ θ.app A₁ ≅ X₁'}
    {d : Y ≫ θ.app B ≅ Y'} {d₁ : Y₁ ≫ θ.app B₁ ≅ Y₁'}
    (hσ : SquareComm (pasteNat σ (θ.naturality f)) σ' c.hom c₁.hom)
    (hτ : SquareComm (pasteNat τ (θ.naturality g)) τ' d.hom d₁.hom) :
    SquareComm (pasteNat (H.tensorSquare σ τ) (θ.naturality (S.tensorHom f g)))
      (H'.tensorSquare σ' τ') (θ.tensorEndIso c d).hom (θ.tensorEndIso c₁ d₁).hom :=
  (SquareComm.associator_hom _ _ _).comp <|
  (SquareComm.whiskerLeft _ (SquareComm.inv _ _ (θ.tensorMod_naturality f g))).comp <|
  (SquareComm.associator_inv _ _ _).comp <|
  SquareComm.whiskerRight ((S'.tensorator_squareComm _ _ _ _).comp
    (S'.tensorNat_squareComm hσ hτ)) _

/-- A face of a transformation between tensored ends and a merge. -/
theorem endFace_endMerge {X : P ⟶ H.obj A} {Y : Q ⟶ H.obj B} {X' : P ⟶ H'.obj A} {Y' : Q ⟶ H'.obj B}
    {m : P ⟶ P₁} {m' : Q ⟶ Q₁} {X₁ : P₁ ⟶ H'.obj A} {Y₁ : Q₁ ⟶ H'.obj B}
    (σ : m ≫ X₁ ≅ X ≫ θ.app A) (τ : m' ≫ Y₁ ≅ Y ≫ θ.app B) (s : m ≫ X₁ ≅ X')
    (t : m' ≫ Y₁ ≅ Y') : (θ.endFace σ τ).symm ≪≫ endMerge s t =
      θ.tensorEndIso (σ.symm ≪≫ s) (τ.symm ≪≫ t) := by
  refine (core_faceMerge _ _ _).trans ?_
  have h : (S'.tensorHomIso (σ.symm ≪≫ s) (τ.symm ≪≫ t)).hom =
      (S'.tensorHomIso σ τ).inv ≫ (S'.tensorHomIso s t).hom :=
    S'.tensor.map₂_comp (f := (X ≫ θ.app A) ×ₘ (Y ≫ θ.app B)) (g := (m ≫ X₁) ×ₘ (m' ≫ Y₁))
      (h := X' ×ₘ Y') (σ.inv ×ₘ τ.inv) (s.hom ×ₘ t.hom)
  refine congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ whiskerRightIso f _) (Iso.ext ?_)
  simp [TensorAssociator.tensorNat, h]

/-- Associativity squares along a transformation. -/
theorem ωSquareAt_squareComm (hω : θ.AssocCube) {X : P ⟶ H.obj A} {Y : Q ⟶ H.obj B}
    {Z : R ⟶ H.obj C} {X' : P ⟶ H'.obj A} {Y' : Q ⟶ H'.obj B} {Z' : R ⟶ H'.obj C}
    (c : X ≫ θ.app A ≅ X') (d : Y ≫ θ.app B ≅ Y') (e : Z ≫ θ.app C ≅ Z') :
    SquareComm (pasteNat (H.ωSquareAt X Y Z) (θ.naturality (S.assocApp A B C)))
      (H'.ωSquareAt X' Y' Z') (θ.tensorEndIso (θ.tensorEndIso c d) e).hom
      (θ.tensorEndIso c (θ.tensorEndIso d e)).hom := by
  let I := SymBicatGeneral.idMTD H'
  have h₁ := θ.ωAtCube hω (Iso.refl (X ≫ θ.app A)) (Iso.refl (Y ≫ θ.app B))
    (Iso.refl (Z ≫ θ.app C))
  have h₂ := I.ωAtCube (I.mbta1_iff_assocCube.1 (SymBicatGeneral.idMTD_mbta1 H')) (rhoFace c)
    (rhoFace d) (rhoFace e)
  simp only [I, endFace_rhoFace] at h₂
  have h := SquareComm.of_cubes (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])
    h₁ h₂
  simp only [endFace_endMerge] at h
  simpa using h

/-- Isomorphisms of ends before tensoring. -/
theorem tensorEndIso_congr {X Y : P ⟶ H.obj A} {X₂ Y₂ : Q ⟶ H.obj B} {X' : P ⟶ H'.obj A}
    {Y' : Q ⟶ H'.obj B} (x : X ≅ Y) (y : X₂ ≅ Y₂) (c : Y ≫ θ.app A ≅ X') (d : Y₂ ≫ θ.app B ≅ Y') :
    (H.tensorEndIso x y).hom ▷ θ.app (S.tensorObj A B) ≫ (θ.tensorEndIso c d).hom =
      (θ.tensorEndIso (whiskerRightIso x _ ≪≫ c) (whiskerRightIso y _ ≪≫ d)).hom := by
  refine (core_endCongr (S'.tensorHomIso x y).hom (θ.tensorMod A B).inv _).trans ?_
  exact congrArg (fun t => _ ≫ _ ≫ _ ≫ t ▷ _) (core_map₂_merge S'.tensor
    (x := (X ×ₘ X₂ : (P, Q) ⟶ _)) (x' := (Y ×ₘ Y₂ : (P, Q) ⟶ _)) (z := (X' ×ₘ Y' : (P, Q) ⟶ _))
    (x.hom ×ₘ y.hom) (θ.app A ×ₘ θ.app B) (c.hom ×ₘ d.hom))

end MonoidalTransformationData

end CategoryTheory.Bicategory
