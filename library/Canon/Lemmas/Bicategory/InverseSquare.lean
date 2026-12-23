/-
Squares with inverted ends.
-/
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.Bicategory.MateSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Module.PrismCancel

/-!
# Squares with inverted ends

Let `n : u ≫ x' ≅ x ≫ v` be a square and let the units `η : 𝟙 ≅ x ≫ y`, `η' : 𝟙 ≅ x' ≫ y'` invert
its ends. When `x` is an equivalence there is exactly one square `Z : v ≫ y' ≅ y ≫ u` whose pasting
with `n` is, along the units, the identity square of `u`. This square respects the two pastings,
the 2-cells between legs, the modification laws and pseudofunctors.

* `CategoryTheory.Bicategory.IsInverseSquare`: the condition on `Z`.
* `CategoryTheory.Bicategory.IsInverseSquare.exists_of_isEquivalence`: existence.
* `CategoryTheory.Bicategory.IsInverseSquare.paste`,
  `CategoryTheory.Bicategory.IsInverseSquare.vPaste`: pastings.
* `CategoryTheory.Bicategory.IsInverseSquare.legs`,
  `CategoryTheory.Bicategory.IsInverseSquare.cube`: cells between legs and modification laws.
* `CategoryTheory.Bicategory.IsInverseSquare.map`,
  `CategoryTheory.Bicategory.isInverseSquare_naturality`: pseudofunctors and transformations.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d p q r s : B}

/-- The square `Z` inverts the ends of the square `n` along the units `η` and `η'`. -/
def IsInverseSquare {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p}
    (η : 𝟙 a ≅ x ≫ y) (η' : 𝟙 p ≅ x' ≫ y') (n : u ≫ x' ≅ x ≫ v) (Z : v ≫ y' ≅ y ≫ u) : Prop :=
  SquareComm (idNat u) (pasteNat n Z) η.hom η'.hom

/-- The unit of a composite of two 1-cells with units. -/
def pasteUnit {x : a ⟶ b} {y : b ⟶ a} {z : b ⟶ c} {w : c ⟶ b} (η : 𝟙 a ≅ x ≫ y)
    (ζ : 𝟙 b ≅ z ≫ w) : 𝟙 a ≅ (x ≫ z) ≫ w ≫ y :=
  η ≪≫ whiskerLeftIso x ((λ_ y).symm ≪≫ whiskerRightIso ζ y ≪≫ α_ z w y) ≪≫
    (α_ x z (w ≫ y)).symm

namespace IsInverseSquare

variable {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p}
  {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {n : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u}

/-- The inverse square whiskered by the inverted end. -/
theorem whiskerLeft_hom (h : IsInverseSquare η η' n Z) :
    x ◁ Z.hom = (α_ x v y').inv ≫ n.inv ▷ y' ≫ (α_ u x' y').hom ≫ u ◁ η'.inv ≫ (idNat u).hom ≫
      η.hom ▷ u ≫ (α_ x y u).hom := by
  unfold IsInverseSquare SquareComm at h
  rw [← reassoc_of% h]
  simp [pasteNat]

/-- A square whose ends are equivalences has an inverse square. -/
theorem exists_of_isEquivalence (hx : IsEquivalence x) (η : 𝟙 a ≅ x ≫ y) (η' : 𝟙 p ≅ x' ≫ y')
    (n : u ≫ x' ≅ x ≫ v) : ∃ Z, IsInverseSquare η η' n Z := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hx
  let P := (Equivalence.mkOfAdjointifyCounit i j).precompEquivalence p
  let T : x ≫ v ≫ y' ≅ x ≫ y ≫ u := (α_ x v y').symm ≪≫ whiskerRightIso n.symm y' ≪≫
    α_ u x' y' ≪≫ whiskerLeftIso u η'.symm ≪≫ idNat u ≪≫ whiskerRightIso η u ≪≫ α_ x y u
  refine ⟨P.fullyFaithfulFunctor.preimageIso T, ?_⟩
  have hZ : x ◁ (P.fullyFaithfulFunctor.preimageIso T).hom = T.hom :=
    P.fullyFaithfulFunctor.map_preimage T.hom
  simp [IsInverseSquare, SquareComm, pasteNat, T] at hZ ⊢
  simp [hZ]

/-- Inverse squares are unique. -/
theorem unique (hx : IsEquivalence x) {Z' : v ≫ y' ≅ y ≫ u} (h : IsInverseSquare η η' n Z)
    (h' : IsInverseSquare η η' n Z') : Z = Z' :=
  Iso.ext (hx.whiskerLeft_injective (h.whiskerLeft_hom.trans h'.whiskerLeft_hom.symm))

/-- The inverse of squares pasted along a leg is the pasting of the inverses in the other
order. -/
theorem paste {z' : q ⟶ s} {z : b ⟶ c} {w₀ : c ⟶ s} {w : c ⟶ b} {w' : s ⟶ q}
    {ζ : 𝟙 b ≅ z ≫ w} {ζ' : 𝟙 q ≅ z' ≫ w'} {m : v ≫ z' ≅ z ≫ w₀} {W : w₀ ≫ w' ≅ w ≫ v}
    (h : IsInverseSquare η η' n Z) (h' : IsInverseSquare ζ ζ' m W) :
    IsInverseSquare (pasteUnit η ζ) (pasteUnit η' ζ') (pasteNat n m) (pasteNat W Z) := by
  have h₁ := (((SquareComm.leftUnitor_inv Z).comp (SquareComm.whiskerRight h' Z)).comp
    (SquareComm.associator_hom m W Z)).whiskerLeft n
  have h₂ := SquareComm.comp h (h₁.comp (SquareComm.associator_inv n m (pasteNat W Z)))
  simpa [IsInverseSquare, pasteUnit] using h₂

/-- The inverse of squares pasted along an end. -/
theorem vPaste {u₂ : p ⟶ r} {x'' : r ⟶ s} {v₂ : q ⟶ s} {y'' : s ⟶ r} {η'' : 𝟙 r ≅ x'' ≫ y''}
    {m : u₂ ≫ x'' ≅ x' ≫ v₂} {W : v₂ ≫ y'' ≅ y' ≫ u₂}
    (h : IsInverseSquare η η' n Z) (h' : IsInverseSquare η' η'' m W) :
    IsInverseSquare η η'' (sqVPaste n m) (sqVPaste Z W) := by
  have e : sqVPaste (idNat u) (idNat u₂) = idNat (u ≫ u₂) := by
    ext
    simp only [sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  have h₁ := SquareComm.sqVPaste h h'
  rw [e, ← pasteNat_sqVPaste] at h₁
  exact h₁

/-- Changing the ends along isomorphisms changes the inverse square along them. -/
theorem conj {x₂ : a ⟶ b} {x₂' : p ⟶ q} {y₂ : b ⟶ a} {y₂' : q ⟶ p}
    (h : IsInverseSquare η η' n Z) (e : x ≅ x₂) (e' : x' ≅ x₂') (f : y ≅ y₂) (f' : y' ≅ y₂')
    {ξ : 𝟙 a ≅ x₂ ≫ y₂} {ξ' : 𝟙 p ≅ x₂' ≫ y₂'}
    (hξ : η.hom ≫ e.hom ▷ y ≫ x₂ ◁ f.hom = ξ.hom)
    (hξ' : η'.hom ≫ e'.hom ▷ y' ≫ x₂' ◁ f'.hom = ξ'.hom) :
    IsInverseSquare ξ ξ' (conjSquare n e e') (conjSquare Z f f') := by
  have h₁ := SquareComm.comp h (((conjSquare_squareComm n e e').whiskerRight Z).comp
    ((conjSquare_squareComm Z f f').whiskerLeft (conjSquare n e e')))
  rw [hξ, hξ'] at h₁
  exact h₁

/-- 2-cells between legs commute, with sides exchanged, with inverse squares. -/
theorem legs {u₂ : a ⟶ p} {v₂ : b ⟶ q} {n₂ : u₂ ≫ x' ≅ x ≫ v₂} {Z₂ : v₂ ≫ y' ≅ y ≫ u₂}
    {σ : u ⟶ u₂} {τ : v ⟶ v₂} (hx : IsEquivalence x) (h : IsInverseSquare η η' n Z)
    (h₂ : IsInverseSquare η η' n₂ Z₂) (hl : LegsComm n n₂ σ τ) : LegsComm Z Z₂ τ σ := by
  refine hx.whiskerLeft_injective ?_
  have hn : n.inv ≫ σ ▷ x' = x ◁ τ ≫ n₂.inv := by
    unfold LegsComm at hl
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hl]
    simp
  simp only [Bicategory.whiskerLeft_comp, h.whiskerLeft_hom, h₂.whiskerLeft_hom]
  simp only [idNat, Iso.trans_hom, Iso.symm_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ n.inv ▷ y' ⊗≫ u ◁ η'.inv ⊗≫
          (η.hom ▷ u ≫ (x ≫ y) ◁ σ) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ n.inv ▷ y' ⊗≫ (u ◁ η'.inv ≫ σ ▷ 𝟙 p) ⊗≫ η.hom ▷ u₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (n.inv ≫ σ ▷ x') ▷ y' ⊗≫ u₂ ◁ η'.inv ⊗≫ η.hom ▷ u₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hn]; bicategory

end IsInverseSquare

/-- A modification law between two squares gives one between their inverses, the squares of the
inverted ends being inverse to those of the ends. -/
theorem IsInverseSquare.cube {a' b' p' q' : B}
    {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p}
    {u₁ : a' ⟶ p'} {x₁' : p' ⟶ q'} {x₁ : a' ⟶ b'} {v₁ : b' ⟶ q'} {y₁ : b' ⟶ a'} {y₁' : q' ⟶ p'}
    {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {η₁ : 𝟙 a' ≅ x₁ ≫ y₁} {η₁' : 𝟙 p' ≅ x₁' ≫ y₁'}
    {n : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u} {n₁ : u₁ ≫ x₁' ≅ x₁ ≫ v₁}
    {Z₁ : v₁ ≫ y₁' ≅ y₁ ≫ u₁}
    {fa : a ⟶ a'} {fb : b ⟶ b'} {fp : p ⟶ p'} {fq : q ⟶ q'}
    {Nu : fa ≫ u₁ ≅ u ≫ fp} {Nx' : fp ≫ x₁' ≅ x' ≫ fq} {Nx : fa ≫ x₁ ≅ x ≫ fb}
    {Nv : fb ≫ v₁ ≅ v ≫ fq} {My : fb ≫ y₁ ≅ y ≫ fa} {My' : fq ≫ y₁' ≅ y' ≫ fp}
    (hx : IsEquivalence x) (hZ : IsInverseSquare η η' n Z) (hZ₁ : IsInverseSquare η₁ η₁' n₁ Z₁)
    (hη : SquareComm (idNat fa) (pasteNat Nx My) η.hom η₁.hom)
    (hη' : SquareComm (idNat fp) (pasteNat Nx' My') η'.hom η₁'.hom)
    (h : SquareComm (pasteNat Nu Nx') (pasteNat Nx Nv) n.hom n₁.hom) :
    SquareComm (pasteNat Nv My') (pasteNat My Nu) Z.hom Z₁.hom := by
  refine SquareComm.of_isEquivalence_whiskerLeft hx Nx ?_
  have hn : SquareComm (pasteNat Nx Nv) (pasteNat Nu Nx') n.inv n₁.inv :=
    SquareComm.inv n n₁ h
  have h₁ := (SquareComm.associator_inv Nx Nv My').comp <|
    (hn.whiskerRight My').comp <| (SquareComm.associator_hom Nu Nx' My').comp <|
    ((SquareComm.inv η' η₁' hη').whiskerLeft Nu).comp <|
    (SquareComm.rightUnitor_hom Nu).comp <| (SquareComm.leftUnitor_inv Nu).comp <|
    (hη.whiskerRight Nu).comp <| SquareComm.associator_hom Nx My Nu
  rw [hZ.whiskerLeft_hom, hZ₁.whiskerLeft_hom]
  simpa [idNat] using h₁

/-- The units of pasted ends commute with pasted squares. -/
theorem IsInverseSquare.pasteUnit_squareComm {a' b' c' : B} {x : a ⟶ b} {y : b ⟶ a}
    {z : b ⟶ c} {w : c ⟶ b} {x₁ : a' ⟶ b'} {y₁ : b' ⟶ a'} {z₁ : b' ⟶ c'} {w₁ : c' ⟶ b'}
    {η : 𝟙 a ≅ x ≫ y} {η₁ : 𝟙 a' ≅ x₁ ≫ y₁} {ζ : 𝟙 b ≅ z ≫ w} {ζ₁ : 𝟙 b' ≅ z₁ ≫ w₁}
    {fa : a ⟶ a'} {fb : b ⟶ b'} {fc : c ⟶ c'} {Nx : fa ≫ x₁ ≅ x ≫ fb}
    {My : fb ≫ y₁ ≅ y ≫ fa} {Nz : fb ≫ z₁ ≅ z ≫ fc} {Mw : fc ≫ w₁ ≅ w ≫ fb}
    (hη : SquareComm (idNat fa) (pasteNat Nx My) η.hom η₁.hom)
    (hζ : SquareComm (idNat fb) (pasteNat Nz Mw) ζ.hom ζ₁.hom) :
    SquareComm (idNat fa) (pasteNat (pasteNat Nx Nz) (pasteNat Mw My)) (pasteUnit η ζ).hom
      (pasteUnit η₁ ζ₁).hom :=
  IsInverseSquare.paste hη hζ

/-- Pseudofunctors carry inverse squares to inverse squares. -/
theorem IsInverseSquare.map {D : Type u₁} [Bicategory.{w₁, v₁} D] (T : B ⥤ᵖ D)
    {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p}
    {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {n : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u}
    (h : IsInverseSquare η η' n Z) :
    IsInverseSquare (T.mapUnitIso η) (T.mapUnitIso η') (T.mapSquare n) (T.mapSquare Z) := by
  have h₁ := (SquareComm.inv _ _ (SquareComm.mapId_hom T u)).comp
    ((SquareComm.map T h).comp (SquareComm.mapComp_hom T n Z))
  exact h₁

/-- The squares of a transformation at two composable 1-cells with a unit are inverse to each
other. -/
theorem isInverseSquare_naturality {D : Type u₁} [Bicategory.{w₁, v₁} D] {S T : B ⥤ᵖ D}
    (θ : S ⟶ T) {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 a ≅ l ≫ r) :
    IsInverseSquare (S.mapUnitIso η) (T.mapUnitIso η) (θ.naturality l).symm
      (θ.naturality r).symm := by
  have h₁ : LegsComm (θ.naturality (𝟙 a)) (θ.naturality (l ≫ r)) (S.map₂ η.hom) (T.map₂ η.hom) :=
    θ.naturality_naturality η.hom
  have h₂ : LegsComm (sqVPaste (θ.naturality l) (θ.naturality r)) (θ.naturality (l ≫ r))
      (S.mapComp l r).inv (T.mapComp l r).inv := θ.naturality_sqVPaste l r
  have h₀ : LegsComm (θ.naturality (𝟙 a)) (λ_ (θ.app a) ≪≫ (ρ_ (θ.app a)).symm) (S.mapId a).hom (T.mapId a).hom := by
    have h := θ.naturality_id a
    unfold LegsComm
    simp [h]
  have h := SquareComm.of_legsComm ((h₀.inv (S.mapId a) (T.mapId a)).comp
    (h₁.comp (h₂.inv (S.mapComp l r).symm (T.mapComp l r).symm)))
  rw [sqVPaste_symm] at h
  exact h

end CategoryTheory.Bicategory
