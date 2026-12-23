/-
The morphisms at reordered tetrahedra.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.OneFour

/-!
# Exchanging neighbouring vertices of a tetrahedron

Exchanging two neighbouring vertices reverses their edge, changes the sign of the tetrahedron and
reverses the triangles that contain both.  A triangle with its first two vertices exchanged
carries the nested dual of the old product; one with its last two vertices exchanged carries that
dual with its first object carried round to the end.  With these identifications the morphism at
the new tetrahedron is the old one with the two reversed strands bent round.

## Main results

* `DefectTQFT.NeutralBraiding.rotate`, `DefectTQFT.NeutralBraiding.unrotate`: carrying the first
  object of a neutral product round, and back, inverse to each other.
* `DefectTQFT.NeutralBraiding.tetraNeg_swap01`, `DefectTQFT.NeutralBraiding.tetraNeg_swap12`,
  `DefectTQFT.NeutralBraiding.tetraNeg_swap23`: the three exchanges.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- The unit has the trivial half-braiding. -/
theorem β_unit (h1 : N.mem (𝟙_ C)) (Y : C) :
    (N.β (𝟙_ C) h1 Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv := by
  set b := (N.β (𝟙_ C) h1 Y).hom with hb
  have h := N.hexagon_reverse (𝟙_ C) (𝟙_ C) h1 h1 Y
  have hn := N.natural_left (N.tensor_mem h1 h1) h1 (λ_ (𝟙_ C)).hom Y
  have e : (N.β (𝟙_ C ⊗ 𝟙_ C) (N.tensor_mem h1 h1) Y).hom =
      (λ_ (𝟙_ C)).hom ▷ Y ≫ b ≫ Y ◁ (λ_ (𝟙_ C)).inv := by
    rw [← Category.assoc, hn]; simp
  rw [e, ← hb] at h
  have h2 : 𝟙 _ ⊗≫ b ⊗≫ 𝟙 (Y ⊗ 𝟙_ C) = (𝟙 _ ⊗≫ b ⊗≫ 𝟙 (𝟙_ C ⊗ Y) ⊗≫ b : 𝟙_ C ⊗ Y ⟶ _) := by
    have := congrArg (fun f => (λ_ (𝟙_ C ⊗ Y)).inv ≫ f ≫ (ρ_ (Y ⊗ 𝟙_ C)).hom) h
    simp only [monoidalComp] at this ⊢
    refine (?_ : _ = _).trans (this.trans ?_) <;> monoidal
  rw [hb] at h2 ⊢
  generalize N.β (𝟙_ C) h1 Y = i at h2 ⊢
  have h3 : i.hom ≫ 𝟙 _ = i.hom ≫ ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ i.hom := by
    refine (?_ : _ = _).trans (h2.trans ?_) <;> simp [monoidalComp]
  rw [cancel_epi] at h3
  calc i.hom = ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ (((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ i.hom) := by simp
    _ = _ := by rw [← h3, Category.comp_id]

/-- A pair evaluated after its first member has passed an object may be evaluated after the
second has been moved back past it. -/
theorem β_turn (h1 : N.mem (𝟙_ C)) {P P' : C} (hP : N.mem P) (hP' : N.mem P')
    (ev : P ⊗ P' ⟶ 𝟙_ C) (Y : C) :
    (N.β P hP Y).hom ▷ P' ≫ (α_ Y P P').hom ≫ Y ◁ ev ≫ (ρ_ Y).hom =
      (α_ P Y P').hom ≫ P ◁ (N.β P' hP' Y).inv ≫ (α_ P P' Y).inv ≫ ev ▷ Y ≫ (λ_ Y).hom := by
  have hn := N.natural_left (N.tensor_mem hP hP') h1 ev Y
  rw [N.β_unit h1] at hn
  calc (N.β P hP Y).hom ▷ P' ≫ (α_ Y P P').hom ≫ Y ◁ ev ≫ (ρ_ Y).hom
      = 𝟙 _ ⊗≫ P ◁ ((N.β P' hP' Y).inv ≫ (N.β P' hP' Y).hom) ⊗≫ (N.β P hP Y).hom ▷ P' ⊗≫
          Y ◁ ev ⊗≫ 𝟙 Y := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (N.β P' hP' Y).inv ⊗≫
          ((N.β (P ⊗ P') (N.tensor_mem hP hP') Y).hom ≫ Y ◁ ev) ⊗≫ 𝟙 Y := by
        rw [N.β_tensor_left P P' hP hP' (N.tensor_mem hP hP') Y]; monoidal
    _ = _ := by rw [← hn]; monoidal

/-- The nested pairing of a triangle with the triangle of the reversed edges. -/
def evTriangle {a a' b b' c c' : C} (eva : a ⊗ a' ⟶ 𝟙_ C) (evb : b ⊗ b' ⟶ 𝟙_ C)
    (evc : c ⊗ c' ⟶ 𝟙_ C) : triangle a b c ⊗ triangle c' b' a' ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ (a ⊗ b) ◁ evc ▷ (b' ⊗ a') ⊗≫ a ◁ evb ▷ a' ⊗≫ eva

/-- The nested copairing of a triangle of reversed edges with the triangle. -/
def coevTriangle {a a' b b' c c' : C} (cva : 𝟙_ C ⟶ a' ⊗ a) (cvb : 𝟙_ C ⟶ b' ⊗ b)
    (cvc : 𝟙_ C ⟶ c' ⊗ c) : 𝟙_ C ⟶ triangle c' b' a' ⊗ triangle a b c :=
  cvc ⊗≫ c' ◁ cvb ▷ c ⊗≫ (c' ⊗ b') ◁ cva ▷ (b ⊗ c) ⊗≫ 𝟙 _

/-- The half-braiding of a member with the unit is trivial. -/
theorem β_unit_right (P : C) (hP : N.mem P) :
    (N.β P hP (𝟙_ C)).hom = (ρ_ P).hom ≫ (λ_ P).inv := by
  set b := (N.β P hP (𝟙_ C)).hom with hb
  have h := N.hexagon_forward P hP (𝟙_ C) (𝟙_ C)
  have hn := N.natural_right P hP (λ_ (𝟙_ C)).hom
  have e : (N.β P hP (𝟙_ C ⊗ 𝟙_ C)).hom =
      P ◁ (λ_ (𝟙_ C)).hom ≫ b ≫ (λ_ (𝟙_ C)).inv ▷ P := by
    rw [← Category.assoc, hn]; simp
  rw [e, ← hb] at h
  have h2 : 𝟙 _ ⊗≫ b ⊗≫ 𝟙 (𝟙_ C ⊗ P) = (𝟙 _ ⊗≫ b ⊗≫ 𝟙 (P ⊗ 𝟙_ C) ⊗≫ b : P ⊗ 𝟙_ C ⟶ _) := by
    have := congrArg (fun f => (ρ_ (P ⊗ 𝟙_ C)).inv ≫ (α_ P (𝟙_ C) (𝟙_ C)).hom ≫
      (α_ P (𝟙_ C) (𝟙_ C)).inv ≫ f ≫ (λ_ (𝟙_ C ⊗ P)).hom) h
    simp only [monoidalComp] at this ⊢
    refine (?_ : _ = _).trans (this.trans ?_) <;> monoidal
  rw [hb] at h2 ⊢
  generalize N.β P hP (𝟙_ C) = i at h2 ⊢
  have h3 : i.hom ≫ 𝟙 _ = i.hom ≫ ((λ_ P).hom ≫ (ρ_ P).inv) ≫ i.hom := by
    refine (?_ : _ = _).trans (h2.trans ?_) <;> simp [monoidalComp]
  rw [cancel_epi] at h3
  calc i.hom = ((ρ_ P).hom ≫ (λ_ P).inv) ≫ (((λ_ P).hom ≫ (ρ_ P).inv) ≫ i.hom) := by simp
    _ = _ := by rw [← h3, Category.comp_id]

/-- A coevaluated pair is passed by moving through one member and back through the other. -/
theorem β_coev {x x' : C} (cv : 𝟙_ C ⟶ x ⊗ x') (P : C) (hP : N.mem P) :
    (ρ_ P).inv ≫ P ◁ cv ≫ (α_ P x x').inv ≫ (N.β P hP x).hom ▷ x' ≫ (α_ x P x').hom =
      (λ_ P).inv ≫ cv ▷ P ≫ (α_ x x' P).hom ≫ x ◁ (N.β P hP x').inv := by
  have hn := N.natural_right P hP cv
  rw [N.β_unit_right P hP] at hn
  calc (ρ_ P).inv ≫ P ◁ cv ≫ (α_ P x x').inv ≫ (N.β P hP x).hom ▷ x' ≫ (α_ x P x').hom
      = 𝟙 _ ⊗≫ P ◁ cv ⊗≫ (N.β P hP x).hom ▷ x' ⊗≫
          x ◁ ((N.β P hP x').hom ≫ (N.β P hP x').inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (P ◁ cv ≫ (N.β P hP (x ⊗ x')).hom) ⊗≫ x ◁ (N.β P hP x').inv ⊗≫ 𝟙 _ := by
        rw [N.β_tensor_right P hP x x']; monoidal
    _ = _ := by rw [hn]; monoidal

/-- Moving back past an object is moving past its partner between a copairing and a pairing. -/
theorem β_mate {x x' : C} (cv : 𝟙_ C ⟶ x ⊗ x') (evL : x' ⊗ x ⟶ 𝟙_ C)
    (z : (𝟙 x' ⊗≫ x' ◁ cv ⊗≫ evL ▷ x' ⊗≫ 𝟙 x') = 𝟙 x') (P : C) (hP : N.mem P) :
    x' ◁ ((ρ_ P).inv ≫ P ◁ cv ≫ (α_ P x x').inv ≫ (N.β P hP x).hom ▷ x' ≫ (α_ x P x').hom) ≫
        (α_ x' x (P ⊗ x')).inv ≫ evL ▷ (P ⊗ x') ≫ (λ_ (P ⊗ x')).hom = (N.β P hP x').inv := by
  calc _ = 𝟙 _ ⊗≫ x' ◁ ((ρ_ P).inv ≫ P ◁ cv ≫ (α_ P x x').inv ≫ (N.β P hP x).hom ▷ x' ≫
          (α_ x P x').hom) ⊗≫ evL ▷ (P ⊗ x') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ x' ◁ cv ▷ P ⊗≫ ((x' ⊗ x) ◁ (N.β P hP x').inv ≫ evL ▷ (P ⊗ x')) ⊗≫ 𝟙 _ := by
        rw [N.β_coev cv P hP]; monoidal
    _ = 𝟙 _ ⊗≫ x' ◁ cv ▷ P ⊗≫ (evL ▷ (x' ⊗ P) ≫ 𝟙_ C ◁ (N.β P hP x').inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 x' ⊗≫ x' ◁ cv ⊗≫ evL ▷ x' ⊗≫ 𝟙 x') ▷ P ⊗≫ (N.β P hP x').inv ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [z]; monoidal

/-- A member may pass a paired object or be moved back past its partner. -/
theorem β_ev {x x' : C} (ev : x ⊗ x' ⟶ 𝟙_ C) (P : C) (hP : N.mem P) :
    x ◁ (N.β P hP x').hom ≫ (α_ x x' P).inv ≫ ev ▷ P ≫ (λ_ P).hom =
      (α_ x P x').inv ≫ (N.β P hP x).inv ▷ x' ≫ (α_ P x x').hom ≫ P ◁ ev ≫ (ρ_ P).hom := by
  have hn := N.natural_right P hP ev
  rw [N.β_unit_right P hP] at hn
  calc x ◁ (N.β P hP x').hom ≫ (α_ x x' P).inv ≫ ev ▷ P ≫ (λ_ P).hom
      = 𝟙 _ ⊗≫ ((N.β P hP x).inv ≫ (N.β P hP x).hom) ▷ x' ⊗≫ x ◁ (N.β P hP x').hom ⊗≫
          ev ▷ P ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (N.β P hP x).inv ▷ x' ⊗≫ ((N.β P hP (x ⊗ x')).hom ≫ ev ▷ P) ⊗≫ 𝟙 _ := by
        rw [N.β_tensor_right P hP x x']; monoidal
    _ = _ := by rw [← hn]; monoidal

/-- A pairing of two members is passed by moving both. -/
theorem β_pair (h1 : N.mem (𝟙_ C)) {P P' : C} (hP : N.mem P) (hP' : N.mem P')
    (ev : P ⊗ P' ⟶ 𝟙_ C) (Y : C) :
    P ◁ (N.β P' hP' Y).hom ≫ (α_ P Y P').inv ≫ (N.β P hP Y).hom ▷ P' ≫ (α_ Y P P').hom ≫
        Y ◁ ev ≫ (ρ_ Y).hom = (α_ P P' Y).inv ≫ ev ▷ Y ≫ (λ_ Y).hom := by
  rw [N.β_turn h1 hP hP' ev Y]
  simp [← MonoidalCategory.whiskerLeft_comp_assoc]

section Rotate

variable {x x' : C} (cv : 𝟙_ C ⟶ x ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C) (cvL : 𝟙_ C ⟶ x' ⊗ x)
  (evL : x' ⊗ x ⟶ 𝟙_ C)

/-- The first object of a neutral product is carried round to the end. -/
def rotate (B : C) (hR : N.mem (x' ⊗ B)) : x' ⊗ B ⟶ B ⊗ x' :=
  𝟙 _ ⊗≫ (x' ⊗ B) ◁ cv ⊗≫ (N.β (x' ⊗ B) hR x).hom ▷ x' ⊗≫ ev ▷ (B ⊗ x') ⊗≫ 𝟙 _

/-- The last object of a neutral product is carried round to the front. -/
def unrotate (B : C) (hQ : N.mem (B ⊗ x')) : B ⊗ x' ⟶ x' ⊗ B :=
  𝟙 _ ⊗≫ cvL ▷ (B ⊗ x') ⊗≫ x' ◁ (N.β (B ⊗ x') hQ x).inv ⊗≫ (x' ⊗ B) ◁ evL ⊗≫ 𝟙 _

variable {cv ev cvL evL}

/-- Carrying round is natural. -/
theorem rotate_natural {B B' : C} (h : B ⟶ B') (hR : N.mem (x' ⊗ B)) (hR' : N.mem (x' ⊗ B')) :
    x' ◁ h ≫ N.rotate cv ev B' hR' = N.rotate cv ev B hR ≫ h ▷ x' := by
  calc x' ◁ h ≫ N.rotate cv ev B' hR'
      = 𝟙 _ ⊗≫ ((x' ◁ h) ▷ 𝟙_ C ≫ (x' ⊗ B') ◁ cv) ⊗≫ (N.β (x' ⊗ B') hR' x).hom ▷ x' ⊗≫
          ev ▷ (B' ⊗ x') ⊗≫ 𝟙 _ := by simp [rotate]; monoidal
    _ = 𝟙 _ ⊗≫ (x' ⊗ B) ◁ cv ⊗≫ ((x' ◁ h) ▷ x ≫ (N.β (x' ⊗ B') hR' x).hom) ▷ x' ⊗≫
          ev ▷ (B' ⊗ x') ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (x' ⊗ B) ◁ cv ⊗≫ (N.β (x' ⊗ B) hR x).hom ▷ x' ⊗≫
          ((x ⊗ x') ◁ (h ▷ x') ≫ ev ▷ (B' ⊗ x')) ⊗≫ 𝟙 _ := by
        rw [N.natural_left hR hR' (x' ◁ h) x]; monoidal
    _ = _ := by rw [whisker_exchange]; simp [rotate]; monoidal

/-- Carrying back and pairing is moving back and pairing on the other side. -/
theorem unrotate_ev (zL : (𝟙 x ⊗≫ x ◁ cvL ⊗≫ ev ▷ x ⊗≫ 𝟙 x) = 𝟙 x) (B : C)
    (hQ : N.mem (B ⊗ x')) :
    x ◁ N.unrotate cvL evL B hQ ≫ (α_ x x' B).inv ≫ ev ▷ B ≫ (λ_ B).hom =
      (N.β (B ⊗ x') hQ x).inv ≫ (α_ B x' x).hom ≫ B ◁ evL ≫ (ρ_ B).hom := by
  let G : x ⊗ (B ⊗ x') ⟶ B :=
    (N.β (B ⊗ x') hQ x).inv ≫ (α_ B x' x).hom ≫ B ◁ evL ≫ (ρ_ B).hom
  calc _ = 𝟙 _ ⊗≫ x ◁ cvL ▷ (B ⊗ x') ⊗≫ ((x ⊗ x') ◁ G ≫ ev ▷ B) ⊗≫ 𝟙 B := by
        simp [unrotate, G]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x ⊗≫ x ◁ cvL ⊗≫ ev ▷ x ⊗≫ 𝟙 x) ▷ (B ⊗ x') ⊗≫ G ⊗≫ 𝟙 B := by
        rw [whisker_exchange]; monoidal
    _ = G := by rw [zL]; monoidal

/-- Carrying round and back. -/
theorem unrotate_rotate (zL : (𝟙 x ⊗≫ x ◁ cvL ⊗≫ ev ▷ x ⊗≫ 𝟙 x) = 𝟙 x)
    (z : (𝟙 x' ⊗≫ x' ◁ cv ⊗≫ evL ▷ x' ⊗≫ 𝟙 x') = 𝟙 x') (B : C) (hR : N.mem (x' ⊗ B))
    (hQ : N.mem (B ⊗ x')) :
    N.unrotate cvL evL B hQ ≫ N.rotate cv ev B hR = 𝟙 (B ⊗ x') := by
  set u := N.unrotate cvL evL B hQ with hu
  have hG := N.unrotate_ev zL B hQ (ev := ev) (evL := evL)
  rw [← hu] at hG
  calc u ≫ N.rotate cv ev B hR
      = 𝟙 _ ⊗≫ (u ▷ 𝟙_ C ≫ (x' ⊗ B) ◁ cv) ⊗≫ (N.β (x' ⊗ B) hR x).hom ▷ x' ⊗≫
          ev ▷ (B ⊗ x') ⊗≫ 𝟙 _ := by simp [rotate]; monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ x') ◁ cv ⊗≫ (u ▷ x ≫ (N.β (x' ⊗ B) hR x).hom) ▷ x' ⊗≫
          ev ▷ (B ⊗ x') ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ x') ◁ cv ⊗≫ (N.β (B ⊗ x') hQ x).hom ▷ x' ⊗≫
          (x ◁ u ≫ (α_ x x' B).inv ≫ ev ▷ B ≫ (λ_ B).hom) ▷ x' ⊗≫ 𝟙 _ := by
        rw [N.natural_left hQ hR u x]; monoidal
    _ = 𝟙 _ ⊗≫ (B ⊗ x') ◁ cv ⊗≫
          ((N.β (B ⊗ x') hQ x).hom ≫ (N.β (B ⊗ x') hQ x).inv) ▷ x' ⊗≫
          B ◁ evL ▷ x' ⊗≫ 𝟙 _ := by rw [hG]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (𝟙 x' ⊗≫ x' ◁ cv ⊗≫ evL ▷ x' ⊗≫ 𝟙 x') ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
    _ = _ := by rw [z]; monoidal

/-- Carrying back and round. -/
theorem rotate_unrotate (zL : (𝟙 x' ⊗≫ cvL ▷ x' ⊗≫ x' ◁ ev ⊗≫ 𝟙 x') = 𝟙 x')
    (z : (𝟙 x ⊗≫ cv ▷ x ⊗≫ x ◁ evL ⊗≫ 𝟙 x) = 𝟙 x) (B : C) (hR : N.mem (x' ⊗ B))
    (hQ : N.mem (B ⊗ x')) :
    N.rotate cv ev B hR ≫ N.unrotate cvL evL B hQ = 𝟙 (x' ⊗ B) := by
  set r := N.rotate cv ev B hR with hr
  let G : (x' ⊗ B) ⊗ x ⟶ B := 𝟙 _ ⊗≫ (N.β (x' ⊗ B) hR x).hom ⊗≫ ev ▷ B ⊗≫ 𝟙 B
  have hG : (𝟙 _ ⊗≫ r ▷ x ⊗≫ B ◁ evL ⊗≫ 𝟙 B : (x' ⊗ B) ⊗ x ⟶ B) = G := by
    calc _ = 𝟙 _ ⊗≫ (x' ⊗ B) ◁ cv ▷ x ⊗≫ (G ▷ (x' ⊗ x) ≫ B ◁ evL) ⊗≫ 𝟙 B := by
          simp [hr, rotate, G]; monoidal
      _ = 𝟙 _ ⊗≫ (x' ⊗ B) ◁ (𝟙 x ⊗≫ cv ▷ x ⊗≫ x ◁ evL ⊗≫ 𝟙 x) ⊗≫ G ⊗≫ 𝟙 B := by
          rw [← whisker_exchange]; monoidal
      _ = G := by rw [z]; monoidal
  have hinv : x ◁ r ≫ (N.β (B ⊗ x') hQ x).inv = (N.β (x' ⊗ B) hR x).inv ≫ r ▷ x := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left hR hQ r x).symm
  calc r ≫ N.unrotate cvL evL B hQ
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ r ≫ cvL ▷ (B ⊗ x')) ⊗≫ x' ◁ (N.β (B ⊗ x') hQ x).inv ⊗≫
          (x' ⊗ B) ◁ evL ⊗≫ 𝟙 _ := by simp [unrotate]; monoidal
    _ = 𝟙 _ ⊗≫ cvL ▷ (x' ⊗ B) ⊗≫ x' ◁ (x ◁ r ≫ (N.β (B ⊗ x') hQ x).inv) ⊗≫
          (x' ⊗ B) ◁ evL ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ cvL ▷ (x' ⊗ B) ⊗≫ x' ◁ (N.β (x' ⊗ B) hR x).inv ⊗≫
          x' ◁ (𝟙 ((x' ⊗ B) ⊗ x) ⊗≫ r ▷ x ⊗≫ B ◁ evL ⊗≫ 𝟙 B) ⊗≫ 𝟙 _ := by
        rw [hinv]; monoidal
    _ = 𝟙 _ ⊗≫ cvL ▷ (x' ⊗ B) ⊗≫
          x' ◁ ((N.β (x' ⊗ B) hR x).inv ≫ (N.β (x' ⊗ B) hR x).hom) ⊗≫
          x' ◁ ev ▷ B ⊗≫ 𝟙 _ := by rw [hG]; dsimp [G]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 x' ⊗≫ cvL ▷ x' ⊗≫ x' ◁ ev ⊗≫ 𝟙 x') ▷ B ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = _ := by rw [zL]; monoidal

/-- Carrying round a product whose last factor is neutral. -/
theorem rotate_tensor_right {A P : C} (hR : N.mem (x' ⊗ A)) (hP : N.mem P)
    (h : N.mem (x' ⊗ (A ⊗ P))) :
    N.rotate cv ev (A ⊗ P) h =
      (α_ x' A P).inv ≫ N.rotate cv ev A hR ▷ P ≫ (α_ A x' P).hom ≫
        A ◁ (N.β P hP x').inv ≫ (α_ A P x').inv := by
  have hn := N.natural_left h (N.tensor_mem hR hP) (α_ x' A P).inv x
  calc N.rotate cv ev (A ⊗ P) h
      = 𝟙 _ ⊗≫ (x' ⊗ (A ⊗ P)) ◁ cv ⊗≫
          ((N.β (x' ⊗ (A ⊗ P)) h x).hom ≫ x ◁ (α_ x' A P).inv) ▷ x' ⊗≫
          ev ▷ ((A ⊗ P) ⊗ x') ⊗≫ 𝟙 _ := by simp [rotate]; monoidal
    _ = 𝟙 _ ⊗≫ (x' ⊗ A) ◁ ((ρ_ P).inv ≫ P ◁ cv ≫ (α_ P x x').inv ≫ (N.β P hP x).hom ▷ x' ≫
          (α_ x P x').hom) ⊗≫ (N.β (x' ⊗ A) hR x).hom ▷ (P ⊗ x') ⊗≫
          ev ▷ ((A ⊗ P) ⊗ x') ⊗≫ 𝟙 _ := by
        rw [← hn, N.β_tensor_left (x' ⊗ A) P hR hP (N.tensor_mem hR hP)]; monoidal
    _ = 𝟙 _ ⊗≫ (x' ⊗ A) ◁ cv ▷ P ⊗≫
          (((x' ⊗ A) ⊗ x) ◁ (N.β P hP x').inv ≫ (N.β (x' ⊗ A) hR x).hom ▷ (P ⊗ x')) ⊗≫
          ev ▷ ((A ⊗ P) ⊗ x') ⊗≫ 𝟙 _ := by rw [N.β_coev cv P hP]; monoidal
    _ = 𝟙 _ ⊗≫ (x' ⊗ A) ◁ cv ▷ P ⊗≫ (N.β (x' ⊗ A) hR x).hom ▷ (x' ⊗ P) ⊗≫
          ((x ⊗ x') ◁ (A ◁ (N.β P hP x').inv) ≫ ev ▷ (A ⊗ (P ⊗ x'))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; simp [rotate]; monoidal

/-- Carrying round a product whose first factor is neutral. -/
theorem rotate_tensor_left {P A : C} (hP : N.mem P) (hR : N.mem (x' ⊗ A))
    (h : N.mem (x' ⊗ (P ⊗ A))) :
    N.rotate cv ev (P ⊗ A) h =
      (α_ x' P A).inv ≫ (N.β P hP x').inv ▷ A ≫ (α_ P x' A).hom ≫
        P ◁ N.rotate cv ev A hR ≫ (α_ P A x').inv := by
  let i : x' ⊗ (P ⊗ A) ⟶ P ⊗ (x' ⊗ A) :=
    (α_ x' P A).inv ≫ (N.β P hP x').inv ▷ A ≫ (α_ P x' A).hom
  let i' : P ⊗ (x' ⊗ A) ⟶ x' ⊗ (P ⊗ A) :=
    (α_ P x' A).inv ≫ (N.β P hP x').hom ▷ A ≫ (α_ x' P A).hom
  have hi : i ≫ i' = 𝟙 _ := by simp [i, i']
  have hn := N.natural_left (N.tensor_mem hP hR) h i' x
  have he := N.natural_right P hP ev
  rw [N.β_unit_right P hP] at he
  calc N.rotate cv ev (P ⊗ A) h
      = 𝟙 _ ⊗≫ (((i ≫ i') ▷ 𝟙_ C) ≫ (x' ⊗ (P ⊗ A)) ◁ cv) ⊗≫
          (N.β (x' ⊗ (P ⊗ A)) h x).hom ▷ x' ⊗≫ ev ▷ ((P ⊗ A) ⊗ x') ⊗≫ 𝟙 _ := by
        rw [hi]; simp [rotate]; monoidal
    _ = 𝟙 _ ⊗≫ i ⊗≫ (P ⊗ (x' ⊗ A)) ◁ cv ⊗≫
          (i' ▷ x ≫ (N.β (x' ⊗ (P ⊗ A)) h x).hom) ▷ x' ⊗≫ ev ▷ ((P ⊗ A) ⊗ x') ⊗≫ 𝟙 _ := by
        rw [comp_whiskerRight, Category.assoc, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ i ⊗≫ P ◁ ((x' ⊗ A) ◁ cv ⊗≫ (N.β (x' ⊗ A) hR x).hom ▷ x' ⊗≫
            𝟙 (x ⊗ x' ⊗ (A ⊗ x'))) ⊗≫
          ((N.β P hP (x ⊗ x')).hom ≫ ev ▷ P) ▷ (A ⊗ x') ⊗≫ 𝟙 _ := by
        rw [hn, N.β_tensor_left P (x' ⊗ A) hP hR (N.tensor_mem hP hR),
          N.β_tensor_right P hP x x']
        simp [i']; monoidal
    _ = _ := by rw [← he]; simp [rotate, i]; monoidal

end Rotate

variable {x01 x01' x02 x02' x03 x03' x12 x12' x13 x13' x23 x23' : C}

/-- **Exchanging the first two vertices.**  The negative tetrahedron `1023` is the tetrahedron
`0123` with the strands of the two reversed triangles bent round. -/
theorem tetraNeg_swap01 (h1 : N.mem (𝟙_ C))
    (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (cv01L : 𝟙_ C ⟶ x01' ⊗ x01) (cv02 : 𝟙_ C ⟶ x02 ⊗ x02')
    (ev02L : x02' ⊗ x02 ⟶ 𝟙_ C) (cv03 : 𝟙_ C ⟶ x03 ⊗ x03') (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv13L : 𝟙_ C ⟶ x13' ⊗ x13)
    (z01 : (𝟙 x01' ⊗≫ cv01L ▷ x01' ⊗≫ x01' ◁ ev01 ⊗≫ 𝟙 x01') = 𝟙 x01')
    (z02 : (𝟙 x02 ⊗≫ cv02 ▷ x02 ⊗≫ x02 ◁ ev02L ⊗≫ 𝟙 x02) = 𝟙 x02)
    (z13 : (𝟙 x13' ⊗≫ cv13L ▷ x13' ⊗≫ x13' ◁ ev13 ⊗≫ 𝟙 x13') = 𝟙 x13')
    (h012 : N.mem (triangle x02' x01 x12)) (h012' : N.mem (triangle x12' x01' x02)) :
    (𝟙 _ ⊗≫ coevTriangle cv03 cv01L cv13L ▷ (triangle x13' x12 x23 ⊗ triangle x12' x01' x02) ⊗≫
        triangle x13' x01' x03 ◁
          N.tetra x03' x01 x12 x23 ev13 cv02 h012 ▷ triangle x12' x01' x02 ⊗≫
        (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) ◁ evTriangle ev02L ev01 ev12 ⊗≫
        𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23)) =
      N.tetraNeg x13' x01' x02 x23 ev12 cv03 h012' := by
  have hturn := N.β_turn h1 h012 h012' (evTriangle ev02L ev01 ev12) x23
  calc _ = 𝟙 _ ⊗≫
        coevTriangle cv03 cv01L cv13L ▷ (triangle x13' x12 x23 ⊗ triangle x12' x01' x02) ⊗≫
        (triangle x13' x01' x03 ⊗ (x03' ⊗ x01)) ◁
          (ev13 ▷ ((x12 ⊗ x23) ⊗ triangle x12' x01' x02)) ⊗≫
        (triangle x13' x01' x03 ⊗ x03') ◁ cv02 ▷ (((x01 ⊗ x12) ⊗ x23) ⊗ triangle x12' x01' x02) ⊗≫
        (triangle x13' x01' x03 ⊗ (x03' ⊗ x02)) ◁
          ((N.β _ h012 x23).hom ▷ triangle x12' x01' x02 ≫ (α_ _ _ _).hom ≫
            x23 ◁ evTriangle ev02L ev01 ev12 ≫ (ρ_ x23).hom) ⊗≫
        𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by
          simp [tetra, merge, insert]; monoidal
    _ = 𝟙 _ ⊗≫ coevTriangle cv03 cv01L cv13L ▷ (triangle x13' x12 x23 ⊗ triangle x12' x01' x02) ⊗≫
        (triangle x13' x01' x03 ⊗ (x03' ⊗ x01)) ◁
          (ev13 ▷ ((x12 ⊗ x23) ⊗ triangle x12' x01' x02)) ⊗≫
        (triangle x13' x01' x03 ⊗ x03') ◁ cv02 ▷ (((x01 ⊗ x12) ⊗ x23) ⊗ triangle x12' x01' x02) ⊗≫
        (triangle x13' x01' x03 ⊗ (x03' ⊗ x02)) ◁
          ((α_ _ _ _).hom ≫ triangle x02' x01 x12 ◁ (N.β _ h012' x23).inv ≫ (α_ _ _ _).inv ≫
            evTriangle ev02L ev01 ev12 ▷ x23 ≫ (λ_ x23).hom) ⊗≫
        𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by rw [hturn]
    _ = 𝟙 _ ⊗≫ cv13L ▷ (x13' ⊗ (x12 ⊗ x23) ⊗ triangle x12' x01' x02) ⊗≫
        x13' ◁ (cv01L ▷ (x13 ⊗ (x13' ⊗ (x12 ⊗ x23) ⊗ triangle x12' x01' x02)) ≫
          (x01' ⊗ x01) ◁ (𝟙 (x13 ⊗ (x13' ⊗ (x12 ⊗ x23) ⊗ triangle x12' x01' x02)) ⊗≫
            ev13 ▷ ((x12 ⊗ x23) ⊗ triangle x12' x01' x02) ⊗≫
            x12 ◁ (N.β _ h012' x23).inv ⊗≫ ev12 ▷ ((x01' ⊗ x02) ⊗ x23) ⊗≫
            𝟙 (x01' ⊗ (x02 ⊗ x23)))) ⊗≫
        (x13' ⊗ x01') ◁ ev01 ▷ (x02 ⊗ x23) ⊗≫
        (x13' ⊗ x01') ◁ (cv03 ▷ (x02 ⊗ x23)) ⊗≫
        (triangle x13' x01' x03 ⊗ x03') ◁ (𝟙 x02 ⊗≫ cv02 ▷ x02 ⊗≫ x02 ◁ ev02L ⊗≫ 𝟙 x02) ▷ x23 ⊗≫
        𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by
          let Q := triangle x12' x01' x02
          let g : ((x01 ⊗ x12) ⊗ x23) ⊗ Q ⟶ x02 ⊗ x23 :=
            𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ (N.β Q h012' x23).inv ⊗≫ x01 ◁ ev12 ▷ ((x01' ⊗ x02) ⊗ x23) ⊗≫
              ev01 ▷ (x02 ⊗ x23) ⊗≫ 𝟙 (x02 ⊗ x23)
          let f : (x01 ⊗ x13) ⊗ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q) ⟶ x02 ⊗ x23 :=
            𝟙 _ ⊗≫ x01 ◁ ev13 ▷ ((x12 ⊗ x23) ⊗ Q) ⊗≫ g
          calc _ = 𝟙 _ ⊗≫ cv13L ▷ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q) ⊗≫
              x13' ◁ cv01L ▷ (x13 ⊗ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q)) ⊗≫
              (x13' ⊗ x01') ◁ cv03 ▷ ((x01 ⊗ x13) ⊗ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q)) ⊗≫
              (triangle x13' x01' x03 ⊗ (x03' ⊗ x01)) ◁ (ev13 ▷ ((x12 ⊗ x23) ⊗ Q)) ⊗≫
              (triangle x13' x01' x03 ⊗ x03') ◁ (cv02 ▷ (((x01 ⊗ x12) ⊗ x23) ⊗ Q) ≫
                (x02 ⊗ x02') ◁ g) ⊗≫
              (triangle x13' x01' x03 ⊗ (x03' ⊗ x02)) ◁ ev02L ▷ x23 ⊗≫
              𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by
                simp [Q, g, coevTriangle, evTriangle]; monoidal
            _ = 𝟙 _ ⊗≫ cv13L ▷ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q) ⊗≫
              x13' ◁ cv01L ▷ (x13 ⊗ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q)) ⊗≫
              (x13' ⊗ x01') ◁ cv03 ▷ ((x01 ⊗ x13) ⊗ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q)) ⊗≫
              (triangle x13' x01' x03 ⊗ (x03' ⊗ x01)) ◁ (ev13 ▷ ((x12 ⊗ x23) ⊗ Q)) ⊗≫
              (triangle x13' x01' x03 ⊗ x03') ◁ (𝟙_ C ◁ g ≫ cv02 ▷ (x02 ⊗ x23)) ⊗≫
              (triangle x13' x01' x03 ⊗ (x03' ⊗ x02)) ◁ ev02L ▷ x23 ⊗≫
              𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by rw [whisker_exchange]
            _ = 𝟙 _ ⊗≫ cv13L ▷ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q) ⊗≫
              x13' ◁ cv01L ▷ (x13 ⊗ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q)) ⊗≫
              (x13' ⊗ x01') ◁ (cv03 ▷ ((x01 ⊗ x13) ⊗ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q)) ≫
                (x03 ⊗ x03') ◁ f) ⊗≫
              (triangle x13' x01' x03 ⊗ x03') ◁ cv02 ▷ (x02 ⊗ x23) ⊗≫
              (triangle x13' x01' x03 ⊗ (x03' ⊗ x02)) ◁ ev02L ▷ x23 ⊗≫
              𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by simp [f]; monoidal
            _ = 𝟙 _ ⊗≫ cv13L ▷ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q) ⊗≫
              x13' ◁ cv01L ▷ (x13 ⊗ ((x13' ⊗ (x12 ⊗ x23)) ⊗ Q)) ⊗≫
              (x13' ⊗ x01') ◁ (𝟙_ C ◁ f ≫ cv03 ▷ (x02 ⊗ x23)) ⊗≫
              (triangle x13' x01' x03 ⊗ x03') ◁ cv02 ▷ (x02 ⊗ x23) ⊗≫
              (triangle x13' x01' x03 ⊗ (x03' ⊗ x02)) ◁ ev02L ▷ x23 ⊗≫
              𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by rw [whisker_exchange]
            _ = _ := by simp [f, g, Q]; monoidal
    _ = 𝟙 _ ⊗≫ cv13L ▷ (x13' ⊗ (x12 ⊗ x23) ⊗ triangle x12' x01' x02) ⊗≫
        x13' ◁ (𝟙_ C ◁ (𝟙 (x13 ⊗ (x13' ⊗ (x12 ⊗ x23) ⊗ triangle x12' x01' x02)) ⊗≫
            ev13 ▷ ((x12 ⊗ x23) ⊗ triangle x12' x01' x02) ⊗≫
            x12 ◁ (N.β _ h012' x23).inv ⊗≫ ev12 ▷ ((x01' ⊗ x02) ⊗ x23) ⊗≫
            𝟙 (x01' ⊗ (x02 ⊗ x23))) ≫
          cv01L ▷ (x01' ⊗ (x02 ⊗ x23))) ⊗≫
        (x13' ⊗ x01') ◁ ev01 ▷ (x02 ⊗ x23) ⊗≫
        (x13' ⊗ x01') ◁ (cv03 ▷ (x02 ⊗ x23)) ⊗≫
        (triangle x13' x01' x03 ⊗ x03') ◁ 𝟙 x02 ▷ x23 ⊗≫
        𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by
          rw [z02, whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 x13' ⊗≫ cv13L ▷ x13' ⊗≫ x13' ◁ ev13 ⊗≫ 𝟙 x13') ▷
          ((x12 ⊗ x23) ⊗ triangle x12' x01' x02) ⊗≫
        x13' ◁ N.uninsert ev12 (x01' ⊗ x02) x23 h012' ⊗≫
        x13' ◁ (𝟙 x01' ⊗≫ cv01L ▷ x01' ⊗≫ x01' ◁ ev01 ⊗≫ 𝟙 x01') ▷ (x02 ⊗ x23) ⊗≫
        split cv03 (x13' ⊗ x01') (x02 ⊗ x23) ⊗≫
        𝟙 (triangle x13' x01' x03 ⊗ triangle x03' x02 x23) := by
          simp [uninsert, split]; monoidal
    _ = _ := by rw [z01, z13]; simp [tetraNeg]; monoidal

/-- The middle of the exchange of the last two vertices: between the triangles with their first
object carried in front it is the pairing of `03`, the copairing of `12` and a move back past the
reversed last edge. -/
theorem swap23_middle (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev02L : x02' ⊗ x02 ⟶ 𝟙_ C)
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv13L : 𝟙_ C ⟶ x13' ⊗ x13) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev23L : x23' ⊗ x23 ⟶ 𝟙_ C)
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ ev02L ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cv13L ⊗≫ ev13 ▷ x13 ⊗≫ 𝟙 x13) = 𝟙 x13)
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ ev23L ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (h012 : N.mem (triangle x02' x01 x12)) :
    (𝟙 _ ⊗≫ (triangle x23' x02' x03 ⊗ triangle x03' x01 x13) ◁ coevTriangle cv23 cv12 cv13L ⊗≫
        triangle x23' x02' x03 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 ▷
          triangle x23' x12' x13 ⊗≫
        evTriangle ev23L ev02L ev03 ▷ (triangle x02' x01 x12 ⊗ triangle x23' x12' x13) ⊗≫
        𝟙 (triangle x02' x01 x12 ⊗ triangle x23' x12' x13) :
      triangle x23' x02' x03 ⊗ triangle x03' x01 x13 ⟶
        triangle x02' x01 x12 ⊗ triangle x23' x12' x13) =
      𝟙 _ ⊗≫ x23' ◁ (𝟙 ((x02' ⊗ x03) ⊗ triangle x03' x01 x13) ⊗≫ x02' ◁ ev03 ▷ (x01 ⊗ x13) ⊗≫
          (x02' ⊗ x01) ◁ cv12 ▷ x13 ⊗≫ 𝟙 (triangle x02' x01 x12 ⊗ (x12' ⊗ x13))) ⊗≫
        (N.β _ h012 x23').inv ▷ (x12' ⊗ x13) ⊗≫
        𝟙 (triangle x02' x01 x12 ⊗ triangle x23' x12' x13) := by
  let k : x13 ⟶ x12 ⊗ (x23 ⊗ (x23' ⊗ (x12' ⊗ x13))) :=
    𝟙 _ ⊗≫ cv12 ▷ x13 ⊗≫ x12 ◁ cv23 ▷ (x12' ⊗ x13) ⊗≫ 𝟙 _
  let P := triangle x02' x01 x12
  let R := triangle x23' x12' x13
  let m : x01 ⊗ x13 ⟶ x02 ⊗ (x23 ⊗ (P ⊗ R)) :=
    𝟙 _ ⊗≫ x01 ◁ k ⊗≫ cv02 ▷ (((x01 ⊗ x12) ⊗ x23) ⊗ R) ⊗≫
      x02 ◁ (N.β P h012 x23).hom ▷ R ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ (triangle x23' x02' x03 ⊗ triangle x03' x01 x13) ◁ cv13L ⊗≫
        (triangle x23' x02' x03 ⊗ (x03' ⊗ x01)) ◁
          ((x13 ⊗ x13') ◁ k ≫ ev13 ▷ (x12 ⊗ (x23 ⊗ (x23' ⊗ (x12' ⊗ x13))))) ⊗≫
        (triangle x23' x02' x03 ⊗ x03') ◁ cv02 ▷ (((x01 ⊗ x12) ⊗ x23) ⊗ R) ⊗≫
        (triangle x23' x02' x03 ⊗ (x03' ⊗ x02)) ◁ (N.β P h012 x23).hom ▷ R ⊗≫
        evTriangle ev23L ev02L ev03 ▷ (P ⊗ R) ⊗≫ 𝟙 (P ⊗ R) := by
          simp [tetra, merge, insert, coevTriangle, k, P, R]; monoidal
    _ = 𝟙 _ ⊗≫ (triangle x23' x02' x03 ⊗ (x03' ⊗ x01)) ◁
          (𝟙 x13 ⊗≫ x13 ◁ cv13L ⊗≫ ev13 ▷ x13 ⊗≫ 𝟙 x13) ⊗≫
        (x23' ⊗ x02') ◁ ((x03 ⊗ x03') ◁ m ≫ ev03 ▷ (x02 ⊗ (x23 ⊗ (P ⊗ R)))) ⊗≫
        x23' ◁ ev02L ▷ (x23 ⊗ (P ⊗ R)) ⊗≫ ev23L ▷ (P ⊗ R) ⊗≫ 𝟙 (P ⊗ R) := by
          rw [whisker_exchange (C := C) ev13 k]
          simp [evTriangle, m, P, R]; monoidal
    _ = 𝟙 _ ⊗≫ (x23' ⊗ x02') ◁ ev03 ▷ (x01 ⊗ x13) ⊗≫ (x23' ⊗ x02' ⊗ x01) ◁ k ⊗≫
        (x23' ⊗ x02') ◁ cv02 ▷ (((x01 ⊗ x12) ⊗ x23) ⊗ R) ⊗≫
        x23' ◁ (((x02' ⊗ x02) ◁ ((N.β P h012 x23).hom ▷ R)) ≫ ev02L ▷ ((x23 ⊗ P) ⊗ R)) ⊗≫
        ev23L ▷ (P ⊗ R) ⊗≫ 𝟙 (P ⊗ R) := by
          rw [z13, whisker_exchange]; simp [m, P, R]; monoidal
    _ = 𝟙 _ ⊗≫ (x23' ⊗ x02') ◁ ev03 ▷ (x01 ⊗ x13) ⊗≫ (x23' ⊗ x02' ⊗ x01) ◁ k ⊗≫
        x23' ◁ (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ ev02L ▷ x02' ⊗≫ 𝟙 x02') ▷
          (((x01 ⊗ x12) ⊗ x23) ⊗ R) ⊗≫
        x23' ◁ (N.β P h012 x23).hom ▷ R ⊗≫
        ev23L ▷ (P ⊗ R) ⊗≫ 𝟙 (P ⊗ R) := by
          rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ x23' ◁ (𝟙 ((x02' ⊗ x03) ⊗ triangle x03' x01 x13) ⊗≫
          x02' ◁ ev03 ▷ (x01 ⊗ x13) ⊗≫
          (x02' ⊗ x01) ◁ cv12 ▷ x13 ⊗≫ 𝟙 (P ⊗ (x12' ⊗ x13))) ⊗≫
        (x23' ◁ ((ρ_ P).inv ≫ P ◁ cv23 ≫ (α_ _ _ _).inv ≫ (N.β P h012 x23).hom ▷ x23' ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ ev23L ▷ (P ⊗ x23') ≫ (λ_ (P ⊗ x23')).hom) ▷ (x12' ⊗ x13) ⊗≫
        𝟙 (P ⊗ R) := by
          rw [z02]; simp [k, P, R]; monoidal
    _ = _ := by
          rw [N.β_mate cv23 ev23L z23 P h012]

/-- **Exchanging the last two vertices.**  The negative tetrahedron `0132` is the tetrahedron
`0123` with the strands of the two reversed triangles bent round and their reversed last edge
carried round. -/
theorem tetraNeg_swap23 (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev02L : x02' ⊗ x02 ⟶ 𝟙_ C)
    (ev03 : x03 ⊗ x03' ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12') (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (cv13L : 𝟙_ C ⟶ x13' ⊗ x13) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23') (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C)
    (cv23L : 𝟙_ C ⟶ x23' ⊗ x23) (ev23L : x23' ⊗ x23 ⟶ 𝟙_ C)
    (z02 : (𝟙 x02' ⊗≫ x02' ◁ cv02 ⊗≫ ev02L ▷ x02' ⊗≫ 𝟙 x02') = 𝟙 x02')
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cv13L ⊗≫ ev13 ▷ x13 ⊗≫ 𝟙 x13) = 𝟙 x13)
    (z23 : (𝟙 x23' ⊗≫ x23' ◁ cv23 ⊗≫ ev23L ▷ x23' ⊗≫ 𝟙 x23') = 𝟙 x23')
    (z23' : (𝟙 x23 ⊗≫ x23 ◁ cv23L ⊗≫ ev23 ▷ x23 ⊗≫ 𝟙 x23) = 𝟙 x23)
    (h012 : N.mem (triangle x02' x01 x12)) (h013 : N.mem (triangle x03' x01 x13))
    (hR : N.mem (x23' ⊗ (x02' ⊗ x03))) (hQ : N.mem ((x02' ⊗ x03) ⊗ x23'))
    (hR' : N.mem (x23' ⊗ (x12' ⊗ x13)))
    (hU : N.mem (x23' ⊗ ((x02' ⊗ x03) ⊗ triangle x03' x01 x13)))
    (hU' : N.mem (x23' ⊗ (triangle x02' x01 x12 ⊗ (x12' ⊗ x13)))) :
    (𝟙 _ ⊗≫ N.unrotate cv23L ev23L (x02' ⊗ x03) hQ ▷ triangle x03' x01 x13 ⊗≫
        (triangle x23' x02' x03 ⊗ triangle x03' x01 x13) ◁ coevTriangle cv23 cv12 cv13L ⊗≫
        triangle x23' x02' x03 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 ▷
          triangle x23' x12' x13 ⊗≫
        evTriangle ev23L ev02L ev03 ▷ (triangle x02' x01 x12 ⊗ triangle x23' x12' x13) ⊗≫
        triangle x02' x01 x12 ◁ N.rotate cv23 ev23 (x12' ⊗ x13) hR' ⊗≫
        𝟙 (triangle x02' x01 x12 ⊗ triangle x12' x13 x23')) =
      N.tetraNeg x02' x01 x13 x23' ev03 cv12 h013 := by
  let P := triangle x02' x01 x12
  let h : (x02' ⊗ x03) ⊗ triangle x03' x01 x13 ⟶ P ⊗ (x12' ⊗ x13) :=
    𝟙 _ ⊗≫ x02' ◁ ev03 ▷ (x01 ⊗ x13) ⊗≫ (x02' ⊗ x01) ◁ cv12 ▷ x13 ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ N.unrotate cv23L ev23L (x02' ⊗ x03) hQ ▷ triangle x03' x01 x13 ⊗≫
        (𝟙 _ ⊗≫ (triangle x23' x02' x03 ⊗ triangle x03' x01 x13) ◁ coevTriangle cv23 cv12 cv13L ⊗≫
          triangle x23' x02' x03 ◁ N.tetra x03' x01 x12 x23 ev13 cv02 h012 ▷
            triangle x23' x12' x13 ⊗≫
          evTriangle ev23L ev02L ev03 ▷ (P ⊗ triangle x23' x12' x13) ⊗≫
          𝟙 (P ⊗ triangle x23' x12' x13) :
          triangle x23' x02' x03 ⊗ triangle x03' x01 x13 ⟶ P ⊗ triangle x23' x12' x13) ⊗≫
        P ◁ N.rotate cv23 ev23 (x12' ⊗ x13) hR' ⊗≫
        𝟙 (P ⊗ triangle x12' x13 x23') := by monoidal
    _ = 𝟙 _ ⊗≫ N.unrotate cv23L ev23L (x02' ⊗ x03) hQ ▷ triangle x03' x01 x13 ⊗≫
        (x23' ◁ h ≫ N.rotate cv23 ev23 (P ⊗ (x12' ⊗ x13)) hU') ⊗≫
        𝟙 (P ⊗ triangle x12' x13 x23') := by
          rw [N.swap23_middle cv02 ev02L ev03 cv12 ev13 cv13L cv23 ev23L z02 z13 z23 h012,
            N.rotate_tensor_left h012 hR' hU']
          simp [h, P]; monoidal
    _ = 𝟙 _ ⊗≫ (N.unrotate cv23L ev23L (x02' ⊗ x03) hQ ≫
          N.rotate cv23 ev23 (x02' ⊗ x03) hR) ▷ triangle x03' x01 x13 ⊗≫
        (x02' ⊗ x03) ◁ (N.β _ h013 x23').inv ⊗≫ h ▷ x23' ⊗≫
        𝟙 (P ⊗ triangle x12' x13 x23') := by
          rw [N.rotate_natural h hU hU', N.rotate_tensor_right hR h013 hU]
          monoidal
    _ = _ := by
          rw [N.unrotate_rotate z23' z23]
          simp [tetraNeg, uninsert, split, h, P]; monoidal

/-- The triangle `012` paired with its reordering `021`. -/
def evSwapped (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (ev02L : x02' ⊗ x02 ⟶ 𝟙_ C)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (cv12L : 𝟙_ C ⟶ x12' ⊗ x12) (ev12L : x12' ⊗ x12 ⟶ 𝟙_ C)
    (hQ : N.mem ((x01' ⊗ x02) ⊗ x12')) :
    triangle x02' x01 x12 ⊗ ((x01' ⊗ x02) ⊗ x12') ⟶ 𝟙_ C :=
  triangle x02' x01 x12 ◁ N.unrotate cv12L ev12L (x01' ⊗ x02) hQ ≫
    evTriangle ev02L ev01 ev12

/-- **Exchanging the middle vertices.**  The negative tetrahedron `0213` is the tetrahedron
`0123` with the strands of the two reversed triangles bent round to the right, one over the
other. -/
theorem tetraNeg_swap12 (h1 : N.mem (𝟙_ C)) (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C)
    (cv02 : 𝟙_ C ⟶ x02 ⊗ x02') (ev02L : x02' ⊗ x02 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (cv12L : 𝟙_ C ⟶ x12' ⊗ x12) (ev12L : x12' ⊗ x12 ⟶ 𝟙_ C)
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C) (cv13L : 𝟙_ C ⟶ x13' ⊗ x13) (cv23 : 𝟙_ C ⟶ x23 ⊗ x23')
    (z02 : (𝟙 x02 ⊗≫ cv02 ▷ x02 ⊗≫ x02 ◁ ev02L ⊗≫ 𝟙 x02) = 𝟙 x02)
    (z12 : (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ ev12L ▷ x12' ⊗≫ 𝟙 x12') = 𝟙 x12')
    (z12' : (𝟙 x12 ⊗≫ x12 ◁ cv12L ⊗≫ ev12 ▷ x12 ⊗≫ 𝟙 x12) = 𝟙 x12)
    (z13 : (𝟙 x13 ⊗≫ x13 ◁ cv13L ⊗≫ ev13 ▷ x13 ⊗≫ 𝟙 x13) = 𝟙 x13)
    (h012 : N.mem (triangle x02' x01 x12)) (hQ : N.mem ((x01' ⊗ x02) ⊗ x12'))
    (h021 : N.mem (triangle x01' x02 x12')) :
    (𝟙 _ ⊗≫ triangle x03' x01 x13 ◁ (α_ x01' x02 x12').inv ⊗≫
        (triangle x03' x01 x13 ⊗ ((x01' ⊗ x02) ⊗ x12')) ◁ coevTriangle cv23 cv12 cv13L ⊗≫
        triangle x03' x01 x13 ◁ (N.β _ hQ (triangle x13' x12 x23)).hom ▷
          triangle x23' x12' x13 ⊗≫
        N.tetra x03' x01 x12 x23 ev13 cv02 h012 ▷
          (((x01' ⊗ x02) ⊗ x12') ⊗ triangle x23' x12' x13) ⊗≫
        triangle x03' x02 x23 ◁ N.evSwapped ev01 ev02L ev12 cv12L ev12L hQ ▷
          triangle x23' x12' x13 ⊗≫
        𝟙 (triangle x03' x02 x23 ⊗ triangle x23' x12' x13)) =
      N.tetraNeg x03' x02 x12' x13 ev01 cv23 h021 := by
  let Q := (x01' ⊗ x02) ⊗ x12'
  let P := triangle x02' x01 x12
  let L := triangle x23' x12' x13
  let ε := N.evSwapped ev01 ev02L ev12 cv12L ev12L hQ
  have hα : x13 ◁ (α_ x01' x02 x12').inv ≫ (N.β Q hQ x13).inv =
      (N.β _ h021 x13).inv ≫ (α_ x01' x02 x12').inv ▷ x13 := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left h021 hQ (α_ x01' x02 x12').inv x13).symm
  let k : x13 ⟶ x12 ⊗ (x23 ⊗ (x23' ⊗ (x12' ⊗ x13))) :=
    𝟙 _ ⊗≫ cv12 ▷ x13 ⊗≫ x12 ◁ cv23 ▷ (x12' ⊗ x13) ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ triangle x03' x01 x13 ◁ (α_ x01' x02 x12').inv ⊗≫
        (triangle x03' x01 x13 ⊗ Q) ◁ cv13L ⊗≫
        (x03' ⊗ x01 ⊗ x13) ◁ ((Q ⊗ x13') ◁ k ≫
          (N.β Q hQ x13').hom ▷ (x12 ⊗ (x23 ⊗ L))) ⊗≫
        (triangle x03' x01 x13 ⊗ x13') ◁ (N.β Q hQ (x12 ⊗ x23)).hom ▷ L ⊗≫
        (x03' ⊗ x01) ◁ ev13 ▷ ((x12 ⊗ x23) ⊗ (Q ⊗ L)) ⊗≫
        x03' ◁ cv02 ▷ (((x01 ⊗ x12) ⊗ x23) ⊗ (Q ⊗ L)) ⊗≫
        (x03' ⊗ x02) ◁ (N.β P h012 x23).hom ▷ (Q ⊗ L) ⊗≫
        (x03' ⊗ x02 ⊗ x23) ◁ ε ▷ L ⊗≫ 𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [N.β_tensor_right Q hQ x13' (x12 ⊗ x23)]
          simp [tetra, merge, insert, coevTriangle, k, Q, P, L, ε]; monoidal
    _ = 𝟙 _ ⊗≫ triangle x03' x01 x13 ◁ (α_ x01' x02 x12').inv ⊗≫
        (triangle x03' x01 x13 ⊗ Q) ◁ cv13L ⊗≫
        (x03' ⊗ x01) ◁ (x13 ◁ (N.β Q hQ x13').hom ≫ (α_ _ _ _).inv) ▷ x13 ⊗≫
        (x03' ⊗ x01) ◁ ((x13 ⊗ x13') ◁ (Q ◁ k ⊗≫ (N.β Q hQ (x12 ⊗ x23)).hom ▷ L ⊗≫
            𝟙 ((x12 ⊗ x23) ⊗ (Q ⊗ L))) ≫
          ev13 ▷ ((x12 ⊗ x23) ⊗ (Q ⊗ L))) ⊗≫
        x03' ◁ cv02 ▷ (((x01 ⊗ x12) ⊗ x23) ⊗ (Q ⊗ L)) ⊗≫
        (x03' ⊗ x02) ◁ (N.β P h012 x23).hom ▷ (Q ⊗ L) ⊗≫
        (x03' ⊗ x02 ⊗ x23) ◁ ε ▷ L ⊗≫ 𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ triangle x03' x01 x13 ◁ (α_ x01' x02 x12').inv ⊗≫
        (triangle x03' x01 x13 ⊗ Q) ◁ cv13L ⊗≫
        (x03' ⊗ x01) ◁ (x13 ◁ (N.β Q hQ x13').hom ≫ (α_ _ _ _).inv ≫ ev13 ▷ Q ≫
          (λ_ Q).hom) ▷ x13 ⊗≫
        (x03' ⊗ x01) ◁ Q ◁ k ⊗≫
        (x03' ⊗ x01) ◁ (N.β Q hQ x12).hom ▷ (x23 ⊗ L) ⊗≫
        x03' ◁ (cv02 ▷ ((x01 ⊗ x12) ⊗ (Q ⊗ (x23 ⊗ L))) ≫
          (x02 ⊗ x02') ◁ ((x01 ⊗ x12) ◁ (𝟙 _ ⊗≫ (N.β Q hQ x23).hom ▷ L ⊗≫
            𝟙 (x23 ⊗ (Q ⊗ L))))) ⊗≫
        (x03' ⊗ x02) ◁ (N.β P h012 x23).hom ▷ (Q ⊗ L) ⊗≫
        (x03' ⊗ x02 ⊗ x23) ◁ ε ▷ L ⊗≫ 𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [whisker_exchange ev13, ← whisker_exchange cv02,
            N.β_tensor_right Q hQ x12 x23]
          monoidal
    _ = 𝟙 _ ⊗≫ triangle x03' x01 x13 ◁ (α_ x01' x02 x12').inv ⊗≫
        (triangle x03' x01 x13 ⊗ Q) ◁ cv13L ⊗≫
        (x03' ⊗ x01) ◁ ((α_ x13 Q x13').inv ≫ (N.β Q hQ x13).inv ▷ x13' ≫ (α_ _ _ _).hom ≫
          Q ◁ ev13 ≫ (ρ_ Q).hom) ▷ x13 ⊗≫
        (x03' ⊗ x01) ◁ Q ◁ k ⊗≫
        (x03' ⊗ x01) ◁ (N.β Q hQ x12).hom ▷ (x23 ⊗ L) ⊗≫
        x03' ◁ cv02 ▷ ((x01 ⊗ x12) ⊗ (Q ⊗ (x23 ⊗ L))) ⊗≫
        (x03' ⊗ x02) ◁ (P ◁ (N.β Q hQ x23).hom ≫ (α_ _ _ _).inv ≫
          (N.β P h012 x23).hom ▷ Q ≫ (α_ _ _ _).hom ≫ x23 ◁ ε ≫ (ρ_ x23).hom) ▷ L ⊗≫
        𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [← N.β_ev ev13 Q hQ]; simp [P]; monoidal
    _ = 𝟙 _ ⊗≫ (x03' ⊗ x01) ◁ (x13 ◁ (α_ x01' x02 x12').inv ≫ (N.β Q hQ x13).inv) ⊗≫
        (x03' ⊗ x01 ⊗ Q) ◁ (𝟙 x13 ⊗≫ x13 ◁ cv13L ⊗≫ ev13 ▷ x13 ⊗≫ 𝟙 x13) ⊗≫
        (x03' ⊗ x01) ◁ Q ◁ k ⊗≫
        (x03' ⊗ x01) ◁ (N.β Q hQ x12).hom ▷ (x23 ⊗ L) ⊗≫
        x03' ◁ cv02 ▷ ((x01 ⊗ x12) ⊗ (Q ⊗ (x23 ⊗ L))) ⊗≫
        (x03' ⊗ x02) ◁ ((α_ P Q x23).inv ≫ ε ▷ x23 ≫ (λ_ x23).hom) ▷ L ⊗≫
        𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [N.β_pair h1 h012 hQ ε x23]
          have e : ((x13 ⊗ Q) ◁ cv13L) ≫ (N.β Q hQ x13).inv ▷ (x13' ⊗ x13) =
              (N.β Q hQ x13).inv ▷ 𝟙_ C ≫ (Q ⊗ x13) ◁ cv13L := whisker_exchange _ _
          calc _ = 𝟙 _ ⊗≫ triangle x03' x01 x13 ◁ (α_ x01' x02 x12').inv ⊗≫
                (x03' ⊗ x01) ◁ (((x13 ⊗ Q) ◁ cv13L) ≫ (N.β Q hQ x13).inv ▷ (x13' ⊗ x13)) ⊗≫
                (x03' ⊗ x01 ⊗ Q) ◁ ev13 ▷ x13 ⊗≫
                (x03' ⊗ x01) ◁ Q ◁ k ⊗≫
                (x03' ⊗ x01) ◁ (N.β Q hQ x12).hom ▷ (x23 ⊗ L) ⊗≫
                x03' ◁ cv02 ▷ ((x01 ⊗ x12) ⊗ (Q ⊗ (x23 ⊗ L))) ⊗≫
                (x03' ⊗ x02) ◁ ((α_ P Q x23).inv ≫ ε ▷ x23 ≫ (λ_ x23).hom) ▷ L ⊗≫
                𝟙 (triangle x03' x02 x23 ⊗ L) := by monoidal
            _ = _ := by rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ (x03' ⊗ x01) ◁ ((N.β _ h021 x13).inv ≫ (α_ x01' x02 x12').inv ▷ x13) ⊗≫
        (x03' ⊗ x01) ◁ Q ◁ k ⊗≫
        x03' ◁ cv02 ▷ (x01 ⊗ ((Q ⊗ x12) ⊗ (x23 ⊗ L))) ⊗≫
        (x03' ⊗ x02 ⊗ (x02' ⊗ x01)) ◁ ((N.β Q hQ x12).hom ≫
          (x12 ◁ N.unrotate cv12L ev12L (x01' ⊗ x02) hQ ≫ (α_ _ _ _).inv ≫
            ev12 ▷ (x01' ⊗ x02) ≫ (λ_ _).hom)) ▷ (x23 ⊗ L) ⊗≫
        (x03' ⊗ x02 ⊗ x02') ◁ ev01 ▷ (x02 ⊗ (x23 ⊗ L)) ⊗≫
        (x03' ⊗ x02) ◁ ev02L ▷ (x23 ⊗ L) ⊗≫ 𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [z13, hα]
          have e : cv02 ▷ (x01 ⊗ ((Q ⊗ x12) ⊗ (x23 ⊗ L))) ≫
              (x02 ⊗ x02') ◁ (x01 ◁ (N.β Q hQ x12).hom ▷ (x23 ⊗ L) ⊗≫
                𝟙 (((x01 ⊗ x12) ⊗ Q) ⊗ (x23 ⊗ L))) =
              𝟙_ C ◁ (x01 ◁ (N.β Q hQ x12).hom ▷ (x23 ⊗ L) ⊗≫
                𝟙 (((x01 ⊗ x12) ⊗ Q) ⊗ (x23 ⊗ L))) ≫
              cv02 ▷ (((x01 ⊗ x12) ⊗ Q) ⊗ (x23 ⊗ L)) := (whisker_exchange _ _).symm
          calc _ = 𝟙 _ ⊗≫ (x03' ⊗ x01) ◁ ((N.β _ h021 x13).inv ≫
                  (α_ x01' x02 x12').inv ▷ x13) ⊗≫
                (x03' ⊗ x01) ◁ Q ◁ k ⊗≫
                x03' ◁ (𝟙_ C ◁ (x01 ◁ (N.β Q hQ x12).hom ▷ (x23 ⊗ L) ⊗≫
                    𝟙 (((x01 ⊗ x12) ⊗ Q) ⊗ (x23 ⊗ L))) ≫
                  cv02 ▷ (((x01 ⊗ x12) ⊗ Q) ⊗ (x23 ⊗ L))) ⊗≫
                (x03' ⊗ x02) ◁ ε ▷ (x23 ⊗ L) ⊗≫ 𝟙 (triangle x03' x02 x23 ⊗ L) := by
                  simp [P]; monoidal
            _ = _ := by
                  rw [← e]; simp [ε, evSwapped, evTriangle]; monoidal
    _ = 𝟙 _ ⊗≫ (x03' ⊗ x01) ◁ (N.β _ h021 x13).inv ⊗≫
        (x03' ⊗ x01 ⊗ (x01' ⊗ x02) ⊗ x12') ◁ k ⊗≫
        x03' ◁ (cv02 ▷ (x01 ⊗ ((Q ⊗ x12) ⊗ (x23 ⊗ L))) ≫
          (x02 ⊗ x02') ◁ (𝟙 _ ⊗≫ (x01 ⊗ (x01' ⊗ x02)) ◁ ev12L ▷ (x23 ⊗ L) ⊗≫
            ev01 ▷ (x02 ⊗ (x23 ⊗ L)) ⊗≫ 𝟙 (x02 ⊗ (x23 ⊗ L)))) ⊗≫
        (x03' ⊗ x02) ◁ ev02L ▷ (x23 ⊗ L) ⊗≫ 𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [N.unrotate_ev z12' (x01' ⊗ x02) hQ, Iso.hom_inv_id_assoc]
          simp [Q]; monoidal
    _ = 𝟙 _ ⊗≫ (x03' ⊗ x01) ◁ (N.β _ h021 x13).inv ⊗≫
        (x03' ⊗ x01 ⊗ (x01' ⊗ x02)) ◁ (x12' ◁ cv12 ▷ x13) ⊗≫
        (x03' ⊗ x01 ⊗ (x01' ⊗ x02)) ◁ ((x12' ⊗ x12) ◁ (cv23 ▷ (x12' ⊗ x13)) ≫
          ev12L ▷ ((x23 ⊗ x23') ⊗ (x12' ⊗ x13))) ⊗≫
        x03' ◁ ev01 ▷ (x02 ⊗ (x23 ⊗ L)) ⊗≫
        x03' ◁ (𝟙 x02 ⊗≫ cv02 ▷ x02 ⊗≫ x02 ◁ ev02L ⊗≫ 𝟙 x02) ▷ (x23 ⊗ L) ⊗≫
        𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [← whisker_exchange cv02]; simp [k, Q, L]; monoidal
    _ = 𝟙 _ ⊗≫ (x03' ⊗ x01) ◁ (N.β _ h021 x13).inv ⊗≫
        (x03' ⊗ x01 ⊗ (x01' ⊗ x02)) ◁ (𝟙 x12' ⊗≫ x12' ◁ cv12 ⊗≫ ev12L ▷ x12' ⊗≫ 𝟙 x12') ▷ x13 ⊗≫
        x03' ◁ ((x01 ⊗ x01') ◁ (x02 ◁ cv23 ▷ (x12' ⊗ x13)) ≫
          ev01 ▷ (x02 ⊗ ((x23 ⊗ x23') ⊗ (x12' ⊗ x13)))) ⊗≫
        𝟙 (triangle x03' x02 x23 ⊗ L) := by
          rw [z02, whisker_exchange]; simp [L]; monoidal
    _ = _ := by
          rw [z12, whisker_exchange]
          simp [tetraNeg, uninsert, split, L]; monoidal

end DefectTQFT.NeutralBraiding
