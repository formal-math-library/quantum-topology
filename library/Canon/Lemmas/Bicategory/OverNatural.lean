/-
Naturality cells and constraints over naturality cells and constraints along a homomorphism.
-/
import Canon.Lemmas.Bicategory.OverUnits
import Canon.Lemmas.Bicategory.UnitTriangle

/-!
# The constraints of a tensor product over constraints

Along homomorphism data `H` the naturality cells of the associator and of the unitors of the
target lie over those of the source (`overCell_assocNat`, `overCell_lNat`, `overCell_rNat`), so
does the counit of the right unitor (`overCell_rCounit`), and if `H` satisfies (HTA1) or (HTA2),
so does the pentagonator (`overCell_pentagonator`) or the middle 2-unitor (`overCell_middle`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Commuting 2-cells between the inverse squares commute with the squares. -/
theorem LegsComm.of_squareComm_symm {a a' b b' : D} {x : a ⟶ b} {x' : a' ⟶ b'}
    {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂}
    {s : u ⟶ u₂} {t : v ⟶ v₂} (h : SquareComm n.symm m.symm s t) : LegsComm n m s t := by
  unfold SquareComm at h
  simp only [Iso.symm_hom] at h
  rw [legsComm_iff_inv, h]

/-- A square closes a cube with the identity square of its second leg. -/
theorem core_squareCube {z w a b : D} {u : z ⟶ w} {e : z ⟶ a} {e' : w ⟶ b} {q : a ⟶ b}
    (n : u ≫ e' ≅ e ≫ q) (N : 𝟙 a ≫ q ≅ q ≫ 𝟙 b) (hN : N.hom = (λ_ q).hom ≫ (ρ_ q).inv) :
    SquareComm (pasteNat n.symm (rhoFace (ρ_ e'))) (pasteNat (rhoFace (ρ_ e)) N) n.hom
      (idNat q).hom := by
  simp only [SquareComm, pasteNat, rhoFace, idNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, hN]
  calc
    _ = 𝟙 (e ≫ q ≫ 𝟙 b) ⊗≫ 𝟙 _ := by bicategory
    _ = (α_ _ _ _).inv ≫ (n.inv ≫ n.hom) ▷ 𝟙 b ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- An identity over a 1-cell out of an object closes a cube with itself. -/
theorem core_idCube_left {z a : D} (e : z ⟶ a) {i : a ⟶ a} (φ : i ≅ 𝟙 a)
    (N : 𝟙 a ≫ i ≅ i ≫ 𝟙 a) (hN : N.hom = (λ_ i).hom ≫ (ρ_ i).inv) :
    SquareComm (pasteNat (idNat (𝟙 z)) (rhoFace (λ_ e))) (pasteNat (rhoFace (λ_ e)) N)
      (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e φ.symm).hom
      (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e φ.symm).hom := by
  simp only [SquareComm, pasteNat, rhoFace, idNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, hN]
  bicategory

/-- The pasting of a square with its mate expands by the units. -/
theorem core_mate_unitSquare {a a' b b' : D} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'}
    {r₂ : b' ⟶ b} {X : a ⟶ b} {X' : a' ⟶ b'} (η : 𝟙 b ≅ l₂ ≫ r₂) (ε : r₁ ≫ l₁ ≅ 𝟙 a')
    (η₁ : 𝟙 a ≅ l₁ ≫ r₁) (h : leftZigzag η₁.hom ε.hom = (λ_ _).hom ≫ (ρ_ _).inv)
    (n : l₁ ≫ X' ≅ X ≫ l₂) :
    LegsComm (unitSquare X) (sqVPaste n (mateSquare η ε n)) η₁.hom η.hom := by
  simp only [LegsComm, sqVPaste, mateSquare, unitSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (η₁.hom ▷ X ≫ (l₁ ≫ r₁) ◁ ((ρ_ X).inv ≫ X ◁ η.hom ≫ (α_ _ _ _).inv ≫
            n.inv ▷ r₂ ≫ (α_ _ _ _).hom)) ⊗≫
          l₁ ◁ ε.hom ▷ (X' ≫ r₂) ⊗≫ n.hom ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ X ◁ η.hom ⊗≫ n.inv ▷ r₂ ⊗≫ leftZigzag η₁.hom ε.hom ▷ (X' ≫ r₂) ⊗≫
          n.hom ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ X ◁ η.hom ⊗≫ (n.inv ≫ n.hom) ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A square between contracted identities pasted with a square, through the contractions. -/
theorem core_idNatCube {a a' b b' : D} {i : a ⟶ a} {i' : a' ⟶ a'} {v : a ⟶ a'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {w : b ⟶ b'} (φ : i ≅ 𝟙 a) (φ' : i' ≅ 𝟙 a') (T : v ≫ i' ≅ i ≫ v)
    (hT : T.hom = v ◁ φ'.hom ≫ (ρ_ v).hom ≫ (λ_ v).inv ≫ φ.inv ▷ v) (c : v ≫ x' ≅ x ≫ w) :
    SquareComm (pasteNat T c) c (whiskerRightIso φ x ≪≫ λ_ x).hom
      (whiskerRightIso φ' x' ≪≫ λ_ x').hom := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, hT]
  symm
  calc
    _ = 𝟙 _ ⊗≫ v ◁ φ'.hom ▷ x' ⊗≫ (φ.inv ▷ (v ≫ x') ≫ i ◁ c.hom) ⊗≫
          φ.hom ▷ (x ≫ w) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ v ◁ φ'.hom ▷ x' ⊗≫ c.hom ⊗≫ (φ.inv ≫ φ.hom) ▷ (x ≫ w) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A prism over a naturality cell as a relation between pastings of squares. -/
theorem core_prismLegs {a a' b b' c c' d d' : D} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {p : d ⟶ d'} {X : a ⟶ b} {X' : a' ⟶ b'} {Y : b ⟶ c} {Y' : b' ⟶ c'} {L : c ⟶ d}
    {L' : c' ⟶ d'} {l : a ⟶ d} {l' : a' ⟶ d'} (tN : u ≫ X' ≅ X ≫ v) (cN : v ≫ Y' ≅ Y ≫ w)
    (mS : w ≫ L' ≅ L ≫ p) (lN : u ≫ l' ≅ l ≫ p) (g : l ≅ X ≫ Y ≫ L) (g' : l' ≅ X' ≫ Y' ≫ L')
    (h : u ◁ g'.hom ≫ (pasteNat tN (pasteNat cN mS)).hom = lN.hom ≫ g.hom ▷ p) :
    LegsComm (sqVPaste (pasteNat tN cN) (ρ_ l' ≪≫ g' ≪≫ (α_ _ _ _).symm))
      (sqVPaste (ρ_ l ≪≫ g ≪≫ (α_ _ _ _).symm) (idNat p)) lN.hom mS.hom := by
  simp only [LegsComm, sqVPaste, pasteNat, idNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at h ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ (u ◁ g'.hom ≫ (α_ _ _ _).inv ≫ tN.hom ▷ (Y' ≫ L') ≫ (α_ _ _ _).hom ≫
          X ◁ ((α_ _ _ _).inv ≫ cN.hom ▷ L' ≫ (α_ _ _ _).hom ≫ Y ◁ mS.hom ≫
            (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (lN.hom ≫ g.hom ▷ p) ⊗≫ 𝟙 _ := by rw [← h]
    _ = _ := by bicategory

end Plain

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.OverCell

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D} {z w x y : D} {X Y Z W : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
  {e'' : x ⟶ F.obj Z} {e₃ : y ⟶ F.obj W}

/-- An identity square is the unit square. -/
theorem idOver_legsComm (e : z ⟶ F.obj X) :
    LegsComm (unitSquare e) (F.idOver e) (𝟙 (𝟙 z)) (F.mapId X).inv := by
  simp [LegsComm, unitSquare, idOver]

/-- A composite of three squares is their pasting. -/
theorem compOver₃_legsComm {u : z ⟶ w} {v : w ⟶ x} {r : x ⟶ y} {p : X ⟶ Y} {q : Y ⟶ Z}
    {o : Z ⟶ W} (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q)
    (l : r ≫ e₃ ≅ e'' ≫ F.map o) :
    LegsComm (sqVPaste n (sqVPaste m l)) (F.compOver n (F.compOver m l)) (𝟙 _)
      (F.mapComp₃ p q o).inv := by
  have h := ((LegsComm.refl n).sqVPaste (compOver_legsComm (F := F) m l)).comp
    (compOver_legsComm (F := F) n (F.compOver m l))
  refine LegsComm.of_eq h ?_ ?_
  · simp
  · simp [Pseudofunctor.mapComp₃]

/-- Commuting pastings of two squares give a cell over a cell. -/
theorem of_legsComm {w' : D} {Y' : A} {u : z ⟶ w} {v : w ⟶ x} {u' : z ⟶ w'}
    {v' : w' ⟶ x} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    {d : w' ⟶ F.obj Y'} {n : u ≫ e' ≅ e ≫ F.map f} {m : v ≫ e'' ≅ e' ≫ F.map g}
    {n' : u' ≫ d ≅ e ≫ F.map f'} {m' : v' ≫ e'' ≅ d ≫ F.map g'} {t : u ≫ v ⟶ u' ≫ v'}
    {t' : F.map f ≫ F.map g ⟶ F.map f' ≫ F.map g'} {s : f ≫ g ⟶ f' ≫ g'}
    (h : LegsComm (sqVPaste n m) (sqVPaste n' m') t t')
    (ht : t' = (F.mapComp f g).inv ≫ F.map₂ s ≫ (F.mapComp f' g').hom) :
    F.OverCell (F.compOver n m) (F.compOver n' m') t s := by
  have h₁ := (LegsComm.inv (Iso.refl _) (F.mapComp f g).symm (compOver_legsComm n m)).comp
    (h.comp (compOver_legsComm n' m'))
  refine LegsComm.of_eq h₁ ?_ ?_ <;> simp [ht]

/-- A commuting pasting of two squares and a unit square give a cell over a cell to an
identity. -/
theorem of_legsComm_id {u : z ⟶ w} {v : w ⟶ z} {f : X ⟶ Y} {g : Y ⟶ X}
    {n : u ≫ e' ≅ e ≫ F.map f} {m : v ≫ e ≅ e' ≫ F.map g} {t : u ≫ v ⟶ 𝟙 z}
    {t' : F.map f ≫ F.map g ⟶ 𝟙 (F.obj X)} {s : f ≫ g ⟶ 𝟙 X}
    (h : LegsComm (sqVPaste n m) (unitSquare e) t t')
    (ht : t' = (F.mapComp f g).inv ≫ F.map₂ s ≫ (F.mapId X).hom) :
    F.OverCell (F.compOver n m) (F.idOver e) t s := by
  have h₁ := (LegsComm.inv (Iso.refl _) (F.mapComp f g).symm (compOver_legsComm n m)).comp
    (h.comp (idOver_legsComm e))
  refine LegsComm.of_eq h₁ ?_ ?_ <;> simp [ht]

/-- A commuting unit square and pasting of two squares give a cell over a cell from an
identity. -/
theorem of_legsComm_id' {u : z ⟶ w} {v : w ⟶ z} {f : X ⟶ Y} {g : Y ⟶ X}
    {n : u ≫ e' ≅ e ≫ F.map f} {m : v ≫ e ≅ e' ≫ F.map g} {t : 𝟙 z ⟶ u ≫ v}
    {t' : 𝟙 (F.obj X) ⟶ F.map f ≫ F.map g} {s : 𝟙 X ⟶ f ≫ g}
    (h : LegsComm (unitSquare e) (sqVPaste n m) t t')
    (ht : t' = (F.mapId X).inv ≫ F.map₂ s ≫ (F.mapComp f g).hom) :
    F.OverCell (F.idOver e) (F.compOver n m) t s := by
  have h₁ := (LegsComm.inv (Iso.refl _) (F.mapId X).symm (idOver_legsComm e)).comp
    (h.comp (compOver_legsComm n m))
  refine LegsComm.of_eq h₁ ?_ ?_ <;> simp [ht]

end CategoryTheory.Pseudofunctor.OverCell

namespace CategoryTheory.Pseudofunctor

/-- The image of a square under the identity is the square. -/
theorem id_mapSquare {D : Type u₂} [Bicategory.{w₂, v₂} D] {a a' b b' : D} {u : a ⟶ b}
    {u' : a' ⟶ b'} {x : a ⟶ a'} {y : b ⟶ b'} (σ : u ≫ y ≅ x ≫ u') :
    (Pseudofunctor.id D).mapSquare σ = σ := by
  ext
  change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
  simp

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} {H : MonoidalHomomorphismData U U'}

/-- A square closes a cube with an identity square. -/
theorem overSquare_cube {z w : M'} {X Y : M} {u : z ⟶ w} {p : X ⟶ Y} {e : z ⟶ H.obj X}
    {e' : w ⟶ H.obj Y} (n : u ≫ e' ≅ e ≫ H.map p) :
    SquareComm (pasteNat n.symm (rhoFace (ρ_ e')))
      (pasteNat (rhoFace (ρ_ e)) ((SymBicatGeneral.idMTD H).naturality p).symm) n.hom (idNat
          (H.map p)).hom :=
  core_squareCube n _ (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

/-- An identity over the unit comparison closes a cube with itself. -/
theorem unitOver_cube :
    SquareComm (pasteNat (idNat (𝟙 U'.unit)) (rhoFace (λ_ H.ι.hom)))
      (pasteNat (rhoFace (λ_ H.ι.hom)) ((SymBicatGeneral.idMTD H).naturality (𝟙 U.unit)).symm)
      (H.toPseudofunctor.idOver H.ι.hom).hom (H.toPseudofunctor.idOver H.ι.hom).hom :=
  core_idCube_left H.ι.hom (H.mapId U.unit) _
    (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

/-- Tensored identity squares are naturality squares of `χ`, through the unit ends. -/
theorem tensorSquare_idNat_squareComm {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y') :
    SquareComm (H.tensorSquare (idNat (H.map f)) (idNat (H.map g)))
      (tensorComparisonNat H.χ.hom f g) (H.unitEnd X Y).hom (H.unitEnd X' Y').hom := by
  have e : (S'.tensorNat (idNat (H.map f)) (idNat (H.map g))).hom = _ :=
    SymBicatGeneral.tensorNat_unitor S' (H.map f) (H.map g) _ _ rfl rfl
  exact core_idNatCube (S'.tensorIdIso (H.obj X) (H.obj Y)) (S'.tensorIdIso (H.obj X') (H.obj Y'))
    _ e (tensorComparisonNat H.χ.hom f g)

/-- The image of a square under the tensor with an object on the left. -/
theorem core_sectR_mapSquare {c a a' b b' : M'} {u : a ⟶ b} {u' : a' ⟶ b'} {x : a ⟶ a'}
    {y : b ⟶ b'} (σ : u ≫ y ≅ x ≫ u') :
    ((Bicategory.Prod.sectR c M').toPseudofunctor.comp S'.tensor).mapSquare σ =
      S'.tensorNat (idNat (𝟙 c)) σ := by
  refine (Pseudofunctor.mapSquare_comp _ _ σ).trans ?_
  show _ = S'.tensor.mapSquare (Iso.prod (idNat (𝟙 c)) σ :
    ((𝟙 c ×ₘ u) ≫ (𝟙 c ×ₘ y) : (c, a) ⟶ (c, b')) ≅
      (𝟙 c ×ₘ x) ≫ (𝟙 c ×ₘ u'))
  refine congrArg S'.tensor.mapSquare (Iso.ext (Prod.ext ?_ ?_))
  · change (ρ_ (𝟙 c)).hom ≫ 𝟙 (𝟙 c) ≫ (ρ_ (𝟙 c)).inv = _
    simp [idNat]
  · change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
    simp

/-- The image of a square under the tensor with an object on the right. -/
theorem core_sectL_mapSquare {c a a' b b' : M'} {u : a ⟶ b} {u' : a' ⟶ b'} {x : a ⟶ a'}
    {y : b ⟶ b'} (σ : u ≫ y ≅ x ≫ u') :
    ((Bicategory.Prod.sectL M' c).toPseudofunctor.comp S'.tensor).mapSquare σ =
      S'.tensorNat σ (idNat (𝟙 c)) := by
  refine (Pseudofunctor.mapSquare_comp _ _ σ).trans ?_
  show _ = S'.tensor.mapSquare (Iso.prod σ (idNat (𝟙 c)) :
    ((u ×ₘ 𝟙 c) ≫ (y ×ₘ 𝟙 c) : (a, c) ⟶ (b', c)) ≅
      (x ×ₘ 𝟙 c) ≫ (u' ×ₘ 𝟙 c))
  refine congrArg S'.tensor.mapSquare (Iso.ext (Prod.ext ?_ ?_))
  · change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
    simp
  · change (λ_ (𝟙 c)).hom ≫ 𝟙 (𝟙 c) ≫ (λ_ (𝟙 c)).inv = _
    simp [idNat, unitors_equal]

variable {P₁ P₁' P₂ P₂' P₃ P₃' : M'} {A₁ A₁' A₂ A₂' A₃ A₃' : M}
  {u₁ : P₁ ⟶ P₁'} {u₂ : P₂ ⟶ P₂'} {u₃ : P₃ ⟶ P₃'} {p₁ : A₁ ⟶ A₁'} {p₂ : A₂ ⟶ A₂'}
  {p₃ : A₃ ⟶ A₃'} {e₁ : P₁ ⟶ H.obj A₁} {e₁' : P₁' ⟶ H.obj A₁'} {e₂ : P₂ ⟶ H.obj A₂}
  {e₂' : P₂' ⟶ H.obj A₂'} {e₃ : P₃ ⟶ H.obj A₃} {e₃' : P₃' ⟶ H.obj A₃'}
  (n₁ : u₁ ≫ e₁' ≅ e₁ ≫ H.map p₁) (n₂ : u₂ ≫ e₂' ≅ e₂ ≫ H.map p₂)
  (n₃ : u₃ ≫ e₃' ≅ e₃ ≫ H.map p₃)

/-- Two tensored squares close a cube with a naturality square of `χ`. -/
theorem tensorPair_cube :
    SquareComm
      (pasteNat (S'.tensorNat n₁.symm n₂.symm)
        (rhoFace (Iso.refl (S'.tensorHom e₁' e₂' ≫ H.χApp A₁' A₂'))))
      (pasteNat (rhoFace (Iso.refl (S'.tensorHom e₁ e₂ ≫ H.χApp A₁ A₂)))
        ((SymBicatGeneral.idMTD H).naturality (S.tensorHom p₁ p₂)).symm)
      (H.tensorSquare n₁ n₂).hom (tensorComparisonNat H.χ.hom p₁ p₂).hom :=
  ((SymBicatGeneral.idMTD H).tensorSquareCube (overSquare_cube n₁) (overSquare_cube
      n₂)).congr_cube
    (eR := Iso.refl _) (eR' := H.unitEnd A₁' A₂') (eL := Iso.refl _) (eL' := H.unitEnd A₁ A₂)
    (endFace_unitEnd_squareComm e₁' e₂') (endFace_unitEnd_squareComm e₁ e₂) (SquareComm.refl _)
    (tensorSquare_idNat_squareComm p₁ p₂)

/-- The naturality cells of the associator lie over those of the associator. -/
theorem overCell_assocNat :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (H.tensorSquare n₁ n₂) n₃)
        (H.ωSquareAt e₁' e₂' e₃'))
      (H.toPseudofunctor.compOver (H.ωSquareAt e₁ e₂ e₃)
        (H.tensorSquare n₁ (H.tensorSquare n₂ n₃)))
      (S'.assocNat u₁ u₂ u₃).hom (S.assocNat p₁ p₂ p₃).hom := by
  refine Pseudofunctor.OverCell.of_legsComm ?_ rfl
  refine LegsComm.of_cubes (λ_ (𝟙 _))
    (SquareComm.stack ((SymBicatGeneral.idMTD H).tensorSquareCube (tensorPair_cube n₁ n₂)
        (overSquare_cube n₃))
      (ωSquareAt_cube e₁' e₂' e₃'))
    (SquareComm.stack (ωSquareAt_cube e₁ e₂ e₃)
      ((SymBicatGeneral.idMTD H).tensorSquareCube (overSquare_cube n₁) (tensorPair_cube n₂ n₃)))
    (t' := (H.mapComp _ _).inv ≫ H.map₂ (S.assocNat p₁ p₂ p₃).hom ≫ (H.mapComp _ _).hom)
    (S'.assocNat_squareComm n₁.symm n₂.symm n₃.symm) ?_ ?_
  · exact (SquareComm.inv _ _ ((SymBicatGeneral.idMTD H).naturality_symm_mapComp _ _)).comp <|
      ((SymBicatGeneral.idMTD H).naturality_symm_map₂ _).comp (((SymBicatGeneral.idMTD
          H)).naturality_symm_mapComp _ _)
  · have hω : SquareComm
        (pasteNat (pasteNat (S'.tensorNat (tensorComparisonNat H.χ.hom p₁ p₂) (idNat (H.map p₃)))
          (tensorComparisonNat H.χ.hom (S.tensorHom p₁ p₂) p₃))
          (H.mapSquare (S.assocNat p₁ p₂ p₃)))
        (pasteNat (S'.assocNat (H.map p₁) (H.map p₂) (H.map p₃))
          (pasteNat (S'.tensorNat (idNat (H.map p₁)) (tensorComparisonNat H.χ.hom p₂ p₃))
            (tensorComparisonNat H.χ.hom p₁ (S.tensorHom p₂ p₃))))
        (H.ωSquare A₁ A₂ A₃).symm.hom (H.ωSquare A₁' A₂' A₃').symm.hom :=
      (SquareComm.associator_hom _ _ _).comp (H.ω_naturality p₁ p₂ p₃)
    have hn := SquareComm.inv (S'.assocNat (H.map p₁) (H.map p₂) (H.map p₃)).symm
      (H.mapSquare (S.assocNat p₁ p₂ p₃)).symm
      (SquareComm.transpose _ _ _ _ (H.ωSquare A₁ A₂ A₃).symm (H.ωSquare A₁' A₂' A₃').symm hω)
    refine LegsComm.of_squareComm_symm ?_
    rw [sqVPaste_symm, sqVPaste_symm]
    exact hn

/-- The naturality cells of the left unitor lie over those of the left unitor. -/
theorem overCell_lNat :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver H.ι.hom) n₁) (γSquareAt e₁'))
      (H.toPseudofunctor.compOver (γSquareAt e₁) n₁)
      (U'.lNat u₁).hom (U.lNat p₁).hom := by
  refine Pseudofunctor.OverCell.of_legsComm ?_ rfl
  refine LegsComm.of_cubes (λ_ (𝟙 _))
    (SquareComm.stack ((SymBicatGeneral.idMTD H).tensorSquareCube unitOver_cube (overSquare_cube
        n₁))
      (γSquareAt_cube e₁'))
    (SquareComm.stack (γSquareAt_cube e₁) (overSquare_cube n₁))
    ?_ ?_ ?_ (s' := (U'.lNat (H.map p₁)).hom)
    (t' := (H.mapComp _ _).inv ≫ H.map₂ (U.lNat p₁).hom ≫ (H.mapComp _ _).hom)
  · have h := U'.leftUnitor.hom.naturality_squareComm n₁.symm
    rw [core_sectR_mapSquare, Pseudofunctor.id_mapSquare] at h
    exact h
  · exact (SquareComm.inv _ _ ((SymBicatGeneral.idMTD H).naturality_symm_mapComp _ _)).comp <|
      ((SymBicatGeneral.idMTD H).naturality_symm_map₂ _).comp (((SymBicatGeneral.idMTD
          H)).naturality_symm_mapComp _ _)
  · exact LegsComm.of_eq (core_prismLegs _ (tensorComparisonNat H.χ.hom (𝟙 U.unit) p₁)
      (H.mapSquare (U.lNat p₁)) (U'.lNat (H.map p₁)) (H.γ A₁) (H.γ A₁') (H.γ_naturality p₁)) rfl
      (by simp [Pseudofunctor.mapSquare])

/-- The naturality cells of the right unitor lie over those of the right unitor. -/
theorem overCell_rNat :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare n₁ (H.toPseudofunctor.idOver H.ι.hom)) (δEndSquareAt e₁'))
      (H.toPseudofunctor.compOver (δEndSquareAt e₁) n₁)
      (U'.rNat u₁).hom (U.rNat p₁).hom := by
  refine Pseudofunctor.OverCell.of_legsComm ?_ rfl
  refine LegsComm.of_cubes (λ_ (𝟙 _))
    (SquareComm.stack ((SymBicatGeneral.idMTD H).tensorSquareCube (overSquare_cube n₁)
        unitOver_cube)
      (δEndSquareAt_cube e₁'))
    (SquareComm.stack (δEndSquareAt_cube e₁) (overSquare_cube n₁))
    ?_ ?_ ?_ (s' := (U'.rNat (H.map p₁)).hom)
    (t' := (H.mapComp _ _).inv ≫ H.map₂ (U.rNat p₁).hom ≫ (H.mapComp _ _).hom)
  · have h := U'.rightUnitor.hom.naturality_squareComm n₁.symm
    rw [core_sectL_mapSquare, Pseudofunctor.id_mapSquare] at h
    exact h
  · exact (SquareComm.inv _ _ ((SymBicatGeneral.idMTD H).naturality_symm_mapComp _ _)).comp <|
      ((SymBicatGeneral.idMTD H).naturality_symm_map₂ _).comp (((SymBicatGeneral.idMTD
          H)).naturality_symm_mapComp _ _)
  · refine LegsComm.of_eq (core_prismLegs _ (tensorComparisonNat H.χ.hom p₁ (𝟙 U.unit))
      (H.mapSquare (U.rNat p₁)) (U'.rNat (H.map p₁)) (H.δ A₁).symm (H.δ A₁').symm ?_) rfl
      (by simp [Pseudofunctor.mapSquare])
    rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi (_ ◁ (H.δ A₁').hom),
      whiskerLeft_hom_inv_assoc, reassoc_of% (H.δ_naturality p₁), hom_inv_whiskerRight,
      Category.comp_id]
    rfl

/-- The counit of the right unitor lies over the counit of the right unitor. -/
theorem overCell_rCounit :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver (δSquareAt e₁) (δEndSquareAt e₁))
      (H.toPseudofunctor.idOver e₁) (U'.rCounitIso P₁).hom (U.rCounitIso A₁).hom := by
  have h : LegsComm (sqVPaste (δSquareAt e₁) (δEndSquareAt e₁)) (H.toPseudofunctor.idOver e₁)
      (U'.rCounitIso P₁).hom
      ((H.mapComp (U.rInvApp A₁) (U.rApp A₁)).inv ≫ H.map₂ (U.rCounitIso A₁).hom) :=
    LegsComm.of_cubes (λ_ (𝟙 _)) (SquareComm.stack (δSquareAt_cube e₁) (δEndSquareAt_cube e₁))
      (idOver_cube e₁) (U'.rightUnitor.counit.hom.as.naturality e₁)
      ((SquareComm.inv _ _ ((SymBicatGeneral.idMTD H).naturality_symm_mapComp _ _)).comp
        ((SymBicatGeneral.idMTD H).naturality_symm_map₂ _))
      (H.δSquare_sqVPaste A₁)
  refine LegsComm.of_eq ((LegsComm.inv (Iso.refl _) (H.mapComp _ _).symm
    (Pseudofunctor.OverCell.compOver_legsComm _ _)).comp h) ?_ ?_ <;> simp

end

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

/-- The pentagonator lies over the pentagonator. -/
theorem overCell_pentagonator (hH : H.HTA1 MB MB') {P Q R T : M'} {A B C E : M}
    (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B) (e₃ : R ⟶ H.obj C) (e₄ : T ⟶ H.obj E) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.ωSquareAt e₁ e₂ e₃) (H.toPseudofunctor.idOver e₄))
        (H.toPseudofunctor.compOver (H.ωSquareAt e₁ (H.tensorEnd e₂ e₃) e₄)
          (H.tensorSquare (H.toPseudofunctor.idOver e₁) (H.ωSquareAt e₂ e₃ e₄))))
      (H.toPseudofunctor.compOver (H.ωSquareAt (H.tensorEnd e₁ e₂) e₃ e₄)
        (H.ωSquareAt e₁ e₂ (H.tensorEnd e₃ e₄)))
      (MB'.pentagonator.app P Q R T).hom (MB.pentagonator.app A B C E).hom := by
  have h := ((LegsComm.inv (Iso.refl _) (H.mapComp₃ _ _ _).symm
    (Pseudofunctor.OverCell.compOver₃_legsComm _ _ _)).comp
      (pentagonAt_legsComm hH e₁ e₂ e₃ e₄)).comp
    (Pseudofunctor.OverCell.compOver_legsComm _ _)
  refine LegsComm.of_eq h ?_ ?_ <;> simp

/-- The middle 2-unitor lies over the middle 2-unitor. -/
theorem overCell_middle (hH : H.HTA2 MB MB') {P Q : M'} {A B : M}
    (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (δSquareAt e₁) (H.toPseudofunctor.idOver e₂))
        (H.toPseudofunctor.compOver (H.ωSquareAt e₁ H.ι.hom e₂)
          (H.tensorSquare (H.toPseudofunctor.idOver e₁) (γSquareAt e₂))))
      (H.toPseudofunctor.idOver (H.tensorEnd e₁ e₂))
      (MB'.twoUnitors.μFig P Q).hom (MB.twoUnitors.μFig A B).hom := by
  have h := ((LegsComm.inv (Iso.refl _) (H.mapComp₃ _ _ _).symm
    (Pseudofunctor.OverCell.compOver₃_legsComm _ _ _)).comp (middleAt_legsComm hH e₁ e₂)).comp
    (Pseudofunctor.OverCell.idOver_legsComm _)
  refine LegsComm.of_eq h ?_ ?_ <;> simp

end CategoryTheory.Bicategory.MonoidalHomomorphismData
