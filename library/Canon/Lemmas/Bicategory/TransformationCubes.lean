/-
The axioms of a monoidal transformation as cubes of squares.
-/
import Canon.Lemmas.Bicategory.CompositeEnds
import Canon.Lemmas.Bicategory.CompositeTransformationAssoc
import Canon.Lemmas.Bicategory.CompositeUnitSquares

/-!
# The axioms of a monoidal transformation as cubes

A cube of squares is a pair of pasted squares whose two ends are joined by a third and a fourth
square, compatibly in the sense of `SquareComm`.

* `SquareComm.pasteNat_cube`: two cubes with a common face paste to a cube.
* `SquareComm.congr_cube`: a cube transports along 2-cells between the ends of its faces.
* `Pseudofunctor.StrongTrans.naturality_cube`: the naturality squares of a transformation around
  an invertible square form a cube.
* `MonoidalTransformationData.AssocCube` and `mbta1_iff_assocCube`: the axiom (MBTA1) says that
  the associativity squares of the two homomorphisms close a cube.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Core

variable {C : Type*} [Bicategory C]

namespace SquareComm

/-- Two cubes with a common face `N₁` paste to a cube. -/
theorem pasteNat_cube {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : C}
    {a : a₀ ⟶ a₁} {r : a₁ ⟶ a₂} {l : a₀ ⟶ c₀} {n : c₀ ⟶ a₂} {r₂ : a₂ ⟶ b₀}
    {l₂ : c₀ ⟶ d₀} {n₂ : d₀ ⟶ b₀}
    {a' : b₁ ⟶ b₂} {r' : b₂ ⟶ c₁} {l' : b₁ ⟶ c₂} {n' : c₂ ⟶ c₁} {r₂' : c₁ ⟶ d₁}
    {l₂' : c₂ ⟶ d₂} {n₂' : d₂ ⟶ d₁}
    {m : a₀ ⟶ b₁} {m₁ : a₁ ⟶ b₂} {m₂ : a₂ ⟶ c₁} {m₃ : c₀ ⟶ c₂} {k : b₀ ⟶ d₁} {k₂ : d₀ ⟶ d₂}
    {A : m ≫ a' ≅ a ≫ m₁} {R₁ : m₁ ≫ r' ≅ r ≫ m₂} {L₁ : m ≫ l' ≅ l ≫ m₃}
    {N₁ : m₃ ≫ n' ≅ n ≫ m₂} {R₂ : m₂ ≫ r₂' ≅ r₂ ≫ k} {L₂ : m₃ ≫ l₂' ≅ l₂ ≫ k₂}
    {N₂ : k₂ ≫ n₂' ≅ n₂ ≫ k} {w₁ : a ≫ r ≅ l ≫ n} {w₁' : a' ≫ r' ≅ l' ≫ n'}
    {w₂ : n ≫ r₂ ≅ l₂ ≫ n₂} {w₂' : n' ≫ r₂' ≅ l₂' ≫ n₂'}
    (h₁ : SquareComm (pasteNat A R₁) (pasteNat L₁ N₁) w₁.hom w₁'.hom)
    (h₂ : SquareComm (pasteNat N₁ R₂) (pasteNat L₂ N₂) w₂.hom w₂'.hom) :
    SquareComm (pasteNat A (pasteNat R₁ R₂)) (pasteNat (pasteNat L₁ L₂) N₂)
      (pasteNat w₁ w₂).hom (pasteNat w₁' w₂').hom :=
  (associator_inv _ _ _).comp <| (h₁.whiskerRight _).comp <|
    (associator_hom _ _ _).comp <| (h₂.whiskerLeft _).comp (associator_inv _ _ _)

/-- A square conjugate to another one is given by the 2-cells between the ends. -/
theorem hom_eq {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {w : u ≫ x' ≅ x ≫ v} {W : u ≫ y' ≅ y ≫ v} {e : x ≅ y} {e' : x' ≅ y'}
    (h : SquareComm w W e.hom e'.hom) : W.hom = u ◁ e'.inv ≫ w.hom ≫ e.hom ▷ v := by
  unfold SquareComm at h
  rw [← h, whiskerLeft_inv_hom_assoc]

/-- A cube transports along invertible 2-cells between the ends of its faces. -/
theorem congr_cube {a₀ a₁ a₂ b₁ b₂ c₀ c₁ c₂ : C}
    {a : a₀ ⟶ a₁} {r s : a₁ ⟶ a₂} {l p : a₀ ⟶ c₀} {n : c₀ ⟶ a₂}
    {a' : b₁ ⟶ b₂} {r' s' : b₂ ⟶ c₁} {l' p' : b₁ ⟶ c₂} {n' : c₂ ⟶ c₁}
    {m : a₀ ⟶ b₁} {m₁ : a₁ ⟶ b₂} {m₂ : a₂ ⟶ c₁} {m₃ : c₀ ⟶ c₂}
    {A : m ≫ a' ≅ a ≫ m₁} {R : m₁ ≫ r' ≅ r ≫ m₂} {R' : m₁ ≫ s' ≅ s ≫ m₂}
    {L : m ≫ l' ≅ l ≫ m₃} {L' : m ≫ p' ≅ p ≫ m₃} {N : m₃ ≫ n' ≅ n ≫ m₂}
    {w : a ≫ r ≅ l ≫ n} {w' : a' ≫ r' ≅ l' ≫ n'} {W : a ≫ s ≅ p ≫ n}
    {W' : a' ≫ s' ≅ p' ≫ n'} {eR : r ≅ s} {eR' : r' ≅ s'} {eL : l ≅ p} {eL' : l' ≅ p'}
    (h : SquareComm (pasteNat A R) (pasteNat L N) w.hom w'.hom)
    (hR : SquareComm R R' eR.hom eR'.hom) (hL : SquareComm L L' eL.hom eL'.hom)
    (hw : SquareComm w W eL.hom eR.hom) (hw' : SquareComm w' W' eL'.hom eR'.hom) :
    SquareComm (pasteNat A R') (pasteNat L' N) W.hom W'.hom := by
  rw [hw.hom_eq, hw'.hom_eq]
  exact ((SquareComm.inv eR eR' hR).whiskerLeft A).comp (h.comp (hL.whiskerRight N))

/-- Equal squares commute along identities. -/
theorem of_eq {a b a' b' : C} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {n m : u ≫ x' ≅ x ≫ v} (h : n.hom = m.hom) : SquareComm n m (𝟙 x) (𝟙 x') := by
  simp [SquareComm, h]

end SquareComm

/-- The inverse of a tensor of squares is the tensor of the inverses. -/
theorem TensorAssociator.tensorNat_symm (T : TensorAssociator C) {a b a' b' c d c' d' : C}
    {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'}
    {y : c ⟶ d} {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    (T.tensorNat σ τ).symm = T.tensorNat σ.symm τ.symm := by
  ext
  simp [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso]

/-- The prism of (MBTA1) commutes exactly when the two associativity squares close a cube. -/
theorem assocAxiomPrism_iff_cube {O₀ O₄ O₅ O₆ O₇ O₈ R₁ R₂ R₃ V₂ V₃ W₁ : C} {m₃ : O₀ ⟶ O₅}
    {c₂ : O₅ ⟶ O₆} {χ₂' : O₆ ⟶ O₇} {h₂ : O₇ ⟶ O₈} {a₁ : O₀ ⟶ R₁} {d₁ : R₁ ⟶ R₂}
    {χ₁'' : R₂ ⟶ R₃} {k : R₃ ⟶ O₈} {c₁ : O₀ ⟶ V₂} {m₁₂ : V₂ ⟶ O₆} {χ₁' : V₂ ⟶ V₃}
    {n : V₃ ⟶ O₇} {h₁ : V₃ ⟶ R₃} {a₂ : O₅ ⟶ O₄} {d₂ : O₄ ⟶ W₁} {χ₂'' : W₁ ⟶ O₈}
    {m₃' : R₁ ⟶ O₄} {m₂₃ : R₂ ⟶ W₁}
    (E₁ : m₃ ≫ c₂ ≅ c₁ ≫ m₁₂) (P' : m₁₂ ≫ χ₂' ≅ χ₁' ≫ n) (N : h₁ ≫ k ≅ n ≫ h₂)
    (ω₁ : c₁ ≫ χ₁' ≫ h₁ ≅ a₁ ≫ d₁ ≫ χ₁'') (ω₂ : c₂ ≫ χ₂' ≫ h₂ ≅ a₂ ≫ d₂ ≫ χ₂'')
    (A : m₃ ≫ a₂ ≅ a₁ ≫ m₃') (E₂ : m₃' ≫ d₂ ≅ d₁ ≫ m₂₃) (P'' : m₂₃ ≫ χ₂'' ≅ χ₁'' ≫ k) :
    SymBicatGeneral.AssocAxiomPrism E₁ P' N ω₁ ω₂ A E₂ P'' ↔
      SquareComm (pasteNat A (pasteNat E₂ P'')) (pasteNat (pasteNat E₁ P') N.symm)
        (ω₁.symm ≪≫ (α_ _ _ _).symm).hom (ω₂.symm ≪≫ (α_ _ _ _).symm).hom := by
  unfold SymBicatGeneral.AssocAxiomPrism SquareComm
  rw [← cancel_epi (m₃ ◁ ω₂.hom),
    ← cancel_mono ((α_ _ _ _).hom ▷ k ≫ ω₁.hom ▷ k ≫ (α_ _ _ _).hom ≫ a₁ ◁ (α_ _ _ _).hom)]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_hom_inv_assoc,
    inv_hom_whiskerRight_assoc]
  constructor
  · intro h
    exact (by bicategory : _ = _) |>.trans (h.trans (by bicategory))
  · intro h
    exact (by bicategory : _ = _) |>.trans (h.trans (by bicategory))

/-- The prism of (MBTA2) and of (MBTA3) commutes exactly when the two unit squares close a
cube. -/
theorem unitAxiomPrism_iff_cube {P₀ Q₀ P₁ P₂ X₁ X₂ Y₁ Y₂ : C} {a₁ : P₀ ⟶ P₁} {m : P₁ ⟶ P₂}
    {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂} {n : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂} {k : Y₁ ⟶ Y₂}
    {t : P₀ ⟶ Q₀} {a₂ : Q₀ ⟶ P₂} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂} (P : m ≫ χ₂ ≅ χ₁ ≫ n)
    (N : h₁ ≫ k ≅ n ≫ h₂) (g₁ : a₁ ≫ χ₁ ≫ h₁ ≅ l₁) (g₂ : a₂ ≫ χ₂ ≫ h₂ ≅ l₂)
    (L : t ≫ l₂ ≅ l₁ ≫ k) (μ : a₁ ≫ m ≅ t ≫ a₂) :
    SymBicatGeneral.UnitAxiomPrism P N g₁ g₂ L μ ↔
      SquareComm (pasteNat L (idNat k)) (pasteNat (pasteNat μ.symm P) N.symm)
        (ρ_ l₁ ≪≫ g₁.symm ≪≫ (α_ _ _ _).symm).hom
        (ρ_ l₂ ≪≫ g₂.symm ≪≫ (α_ _ _ _).symm).hom := by
  unfold SymBicatGeneral.UnitAxiomPrism SquareComm
  rw [← cancel_epi ((α_ a₁ m (χ₂ ≫ h₂)).inv ≫ μ.hom ▷ (χ₂ ≫ h₂) ≫ (α_ t a₂ (χ₂ ≫ h₂)).hom ≫
      t ◁ g₂.hom ≫ t ◁ (ρ_ l₂).inv),
    ← cancel_mono ((α_ a₁ χ₁ h₁).hom ▷ k ≫ g₁.hom ▷ k ≫ L.inv)]
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_assoc]
  refine Iff.of_eq (congrArg₂ Eq ?_ ?_)
  · calc _ = 𝟙 _ ⊗≫ (μ.hom ≫ μ.inv) ▷ (χ₂ ≫ h₂) ⊗≫ a₁ ◁ P.hom ▷ h₂ ⊗≫ a₁ ◁ χ₁ ◁ N.inv ⊗≫
          g₁.hom ▷ k ⊗≫ L.inv := by
          rw [Iso.hom_inv_id]; bicategory
      _ = _ := by bicategory
  · calc _ = 𝟙 _ ⊗≫ μ.hom ▷ (χ₂ ≫ h₂) ⊗≫ t ◁ g₂.hom ⊗≫ L.hom ⊗≫ (g₁.inv ≫ g₁.hom) ▷ k ⊗≫
          L.inv := by
          calc _ = 𝟙 _ ⊗≫ μ.hom ▷ (χ₂ ≫ h₂) ⊗≫ t ◁ g₂.hom ⊗≫ (L.hom ≫ L.inv) := by
                rw [Iso.hom_inv_id]; bicategory
            _ = _ := by rw [Iso.inv_hom_id]; bicategory
      _ = _ := by bicategory

end Core

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : B ⥤ᵖ C} (η : StrongTrans F G)

/-- The inverse naturality squares are natural in the 1-cell. -/
theorem naturality_symm_map₂ {a b : B} {f g : a ⟶ b} (φ : f ⟶ g) :
    SquareComm (η.naturality f).symm (η.naturality g).symm (F.map₂ φ) (G.map₂ φ) := by
  unfold SquareComm
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi (η.naturality f).hom,
    ← reassoc_of% η.naturality_naturality φ, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

/-- The inverse naturality square at a composite is the pasting of the two inverse squares. -/
theorem naturality_symm_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    SquareComm (η.naturality (f ≫ g)).symm
      (pasteNat (η.naturality f).symm (η.naturality g).symm)
      (F.mapComp f g).hom (G.mapComp f g).hom := by
  unfold SquareComm
  rw [Iso.symm_hom, ← cancel_epi (η.naturality (f ≫ g)).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, η.naturality_comp]
  simp [pasteNat]

/-- The inverse naturality square at an identity is the identity square. -/
theorem naturality_symm_mapId (a : B) :
    SquareComm (η.naturality (𝟙 a)).symm (idNat (η.app a)) (F.mapId a).hom (G.mapId a).hom := by
  unfold SquareComm
  rw [Iso.symm_hom, ← cancel_epi (η.naturality (𝟙 a)).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, η.naturality_id]
  simp [idNat]

/-- The naturality squares at the four sides of an invertible square form a cube with its two
images. -/
theorem naturality_cube {a b c d : B} {p : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d}
    (σ : p ≫ x' ≅ x ≫ q) :
    SquareComm (pasteNat (η.naturality p).symm (η.naturality x').symm)
      (pasteNat (η.naturality x).symm (η.naturality q).symm)
      (F.mapSquare σ).hom (G.mapSquare σ).hom :=
  (SquareComm.inv (F.mapComp p x') (G.mapComp p x') (η.naturality_symm_mapComp p x')).comp <|
    (η.naturality_symm_map₂ σ.hom).comp (η.naturality_symm_mapComp x q)

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.MonoidalTransformationData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ : MonoidalHomomorphismData U U'} (θ : MonoidalTransformationData H₁ H₂)

/-- The face of the cube of (MBTA1) between the ends `(χ ⊗ 1) ≫ χ`. -/
abbrev faceLeft (A B C : M) :=
  pasteNat (S'.tensorNat (θ.tensorMod A B) (idNat (θ.app C))) (θ.tensorMod (S.tensorObj A B) C)

/-- The face of the cube of (MBTA1) between the ends `(1 ⊗ χ) ≫ χ`. -/
abbrev faceRight (A B C : M) :=
  pasteNat (S'.tensorNat (idNat (θ.app A)) (θ.tensorMod B C)) (θ.tensorMod A (S.tensorObj B C))

/-- The associativity squares of the two homomorphisms close a cube with `θ`. -/
def AssocCube : Prop :=
  ∀ A B C : M, SquareComm (pasteNat (S'.assocNat (θ.app A) (θ.app B) (θ.app C)) (θ.faceRight A B C))
    (pasteNat (θ.faceLeft A B C) (θ.naturality (S.assocApp A B C)).symm)
    (H₁.ωSquare A B C).hom (H₂.ωSquare A B C).hom

/-- (MBTA1) says that the associativity squares close a cube. -/
theorem mbta1_iff_assocCube : θ.MBTA1 ↔ θ.AssocCube :=
  forall₃_congr fun A B C =>
    (SymBicatGeneral.mbta1_iff_prism θ A B C).trans (assocAxiomPrism_iff_cube _ _ _ _ _ _ _ _)

/-- The left unit squares of the two homomorphisms close a cube with `θ`. -/
def LeftUnitCube : Prop :=
  ∀ A : M, SquareComm (pasteNat (U'.lNat (θ.app A)) (idNat (θ.app A)))
    (pasteNat (pasteNat (SymBicatGeneral.unitSquareL θ A).symm (θ.tensorMod U.unit A))
      (θ.naturality (U.lApp A)).symm)
    (H₁.γSquare A).hom (H₂.γSquare A).hom

/-- (MBTA2) says that the left unit squares close a cube. -/
theorem mbta2_iff_leftUnitCube : θ.MBTA2 ↔ θ.LeftUnitCube :=
  forall_congr' fun A =>
    (SymBicatGeneral.mbta2_iff_prism θ A).trans (unitAxiomPrism_iff_cube _ _ _ _ _ _)

/-- The right unit squares of the two homomorphisms close a cube with `θ`. -/
def RightUnitCube : Prop :=
  ∀ A : M, SquareComm (pasteNat (U'.rNat (θ.app A)) (idNat (θ.app A)))
    (pasteNat (pasteNat (SymBicatGeneral.unitSquareR θ A).symm (θ.tensorMod A U.unit))
      (θ.naturality (U.rApp A)).symm)
    (H₁.δEndSquare A).hom (H₂.δEndSquare A).hom

/-- (MBTA3) says that the right unit squares close a cube. -/
theorem mbta3_iff_rightUnitCube : θ.MBTA3 ↔ θ.RightUnitCube :=
  forall_congr' fun A =>
    (SymBicatGeneral.mbta3_iff_prism θ A).trans (unitAxiomPrism_iff_cube _ _ _ _ _ _)

end CategoryTheory.Bicategory.MonoidalTransformationData
