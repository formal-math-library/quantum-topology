/-
Triangles followed by squares, and cancelling squares over images of 1-morphisms.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.OverTransformation
import Canon.Lemmas.Bicategory.UnitTriangle

/-!
# Triangles and squares over images of 1-morphisms

A triangle `q ≅ a₁ ≫ a₂` followed by a square at `a₂` is a square at `q`. If the last leg is an
equivalence, every square at `q` arises in this way from a given square at `a₂`.

* `CategoryTheory.Bicategory.trianglePaste`: a triangle followed by a square.
* `CategoryTheory.Bicategory.legsComm_trianglePaste`: a prism at the triangles and a cube at the
  squares give a cube.
* `CategoryTheory.Pseudofunctor.OverCell.cancel_left`,
  `CategoryTheory.Pseudofunctor.OverCell.cancel_right`: a common factor that is an equivalence
  cancels from a cell over a cell.
* `CategoryTheory.Pseudofunctor.exists_overCell_compOver`: the second factor of a square over a
  composite, from the first one.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A square pasted below two squares cancels from a relation whose 2-cells between the legs are
whiskered with the legs of that square, if its second leg is an equivalence. -/
theorem LegsComm.cancel_right {a a' b b' c c' : B} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {u u₂ : a ⟶ b} {v v₂ : a' ⟶ b'} {p : b ⟶ c} {q : b' ⟶ c'} {n : u ≫ y ≅ x ≫ v}
    {m : u₂ ≫ y ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂} (F : p ≫ z ≅ y ≫ q) (hq : IsEquivalence q)
    (h : LegsComm (Bicategory.sqVPaste n F) (Bicategory.sqVPaste m F) (s ▷ p) (t ▷ q)) :
    LegsComm n m s t := by
  obtain ⟨q', ⟨i⟩, -⟩ := hq
  refine eq_of_whiskerRight i.symm ?_
  unfold LegsComm at h
  rw [← cancel_epi ((α_ u p z).hom ≫ u ◁ F.hom ≫ (α_ u y q).inv), ← cancel_mono (α_ x v₂ q).hom]
  calc
    _ = 𝟙 _ ⊗≫ (u ◁ F.hom ≫ s ▷ (y ≫ q)) ⊗≫ m.hom ▷ q ⊗≫ 𝟙 _ := by bicategory
    _ = s ▷ p ▷ z ≫ (Bicategory.sqVPaste m F).hom := by
      rw [whisker_exchange]
      simp only [Bicategory.sqVPaste, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.symm_hom]
      bicategory
    _ = _ := by
      rw [h]
      simp only [Bicategory.sqVPaste, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.symm_hom]
      bicategory

/-- A cube read on the pairs of squares between two of its parallel edges. -/
theorem LegsComm.of_cube {a b c d a' b' c' d' : B} {m : a ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'}
    {k : d ⟶ d'} {P : c ⟶ a} {P' : c' ⟶ a'} {Q : a ⟶ b} {Q' : a' ⟶ b'} {R : c ⟶ d}
    {R' : c' ⟶ d'} {S : d ⟶ b} {S' : d' ⟶ b'} {L₁ : u ≫ P' ≅ P ≫ m} {L₂ : m ≫ Q' ≅ Q ≫ v}
    {R₁ : u ≫ R' ≅ R ≫ k} {R₂ : k ≫ S' ≅ S ≫ v} {w : P ≫ Q ≅ R ≫ S} {w' : P' ≫ Q' ≅ R' ≫ S'}
    (h : SquareComm (Bicategory.pasteNat L₁ L₂) (Bicategory.pasteNat R₁ R₂) w.hom w'.hom) :
    LegsComm (Bicategory.sqVPaste L₁ w'.symm) (Bicategory.sqVPaste w.symm R₂) R₁.hom L₂.hom := by
  unfold SquareComm at h
  unfold LegsComm
  rw [← cancel_epi ((α_ u R' S').inv), ← cancel_epi (u ◁ w'.hom), ← cancel_mono (α_ P Q v).inv,
    ← cancel_mono (w.hom ▷ v)]
  simpa [Bicategory.pasteNat, Bicategory.sqVPaste] using h

section Triangle

variable {o₁ o₂ o₃ k₂ k₃ : B} {a₁ : o₁ ⟶ o₂} {a₂ : o₂ ⟶ o₃} {q : o₁ ⟶ o₃} {c₂ : o₂ ⟶ k₂}
  {c₃ : o₃ ⟶ k₃} {κ : k₂ ⟶ k₃}

/-- A triangle followed by a square. -/
abbrev trianglePaste (t : q ≅ a₁ ≫ a₂) (n : a₂ ≫ c₃ ≅ c₂ ≫ κ) : q ≫ c₃ ≅ (a₁ ≫ c₂) ≫ κ :=
  whiskerRightIso t c₃ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso a₁ n ≪≫ (α_ _ _ _).symm

/-- If its last leg is an equivalence, a square is a triangle followed by a given square. -/
theorem exists_trianglePaste_eq (hc : IsEquivalence c₃) (n : a₂ ≫ c₃ ≅ c₂ ≫ κ)
    (m : q ≫ c₃ ≅ (a₁ ≫ c₂) ≫ κ) : ∃ t : q ≅ a₁ ≫ a₂, trianglePaste t n = m := by
  obtain ⟨c, ⟨η⟩, ⟨ε⟩⟩ := hc
  let E := (Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence o₁
  let i : q ≫ c₃ ≅ (a₁ ≫ a₂) ≫ c₃ :=
    m ≪≫ (α_ _ _ _ ≪≫ whiskerLeftIso a₁ n.symm ≪≫ (α_ _ _ _).symm)
  have hi : (E.fullyFaithfulFunctor.preimageIso i).hom ▷ c₃ = i.hom :=
    E.fullyFaithfulFunctor.map_preimage i.hom
  refine ⟨E.fullyFaithfulFunctor.preimageIso i, Iso.ext ?_⟩
  simp only [trianglePaste, Iso.trans_hom, whiskerRightIso_hom, hi]
  simp [i]

variable {p₁ p₂ p₃ l₂ l₃ : B} {b₁ : p₁ ⟶ p₂} {b₂ : p₂ ⟶ p₃} {r : p₁ ⟶ p₃} {f₁ : o₁ ⟶ p₁}
  {f₂ : o₂ ⟶ p₂} {f₃ : o₃ ⟶ p₃} {d₂ : p₂ ⟶ l₂} {d₃ : p₃ ⟶ l₃} {l : l₂ ⟶ l₃} {g₂ : k₂ ⟶ l₂}
  {g₃ : k₃ ⟶ l₃} {t : a₁ ≫ a₂ ≅ q} {t' : b₁ ≫ b₂ ≅ r} {s₁ : a₁ ≫ f₂ ≅ f₁ ≫ b₁}
  {s₂ : a₂ ≫ f₃ ≅ f₂ ≫ b₂} {s : q ≫ f₃ ≅ f₁ ≫ r} {n : a₂ ≫ c₃ ≅ c₂ ≫ κ} {n' : b₂ ≫ d₃ ≅ d₂ ≫ l}
  {w₂ : f₂ ≫ d₂ ≅ c₂ ≫ g₂} {w₃ : f₃ ≫ d₃ ≅ c₃ ≫ g₃} {z : κ ≫ g₃ ⟶ g₂ ≫ l}

/-- A prism at two triangles and a cube at the squares after them give a cube. -/
theorem legsComm_trianglePaste (h₁ : LegsComm (sqVPaste s₁ s₂) s t.hom t'.hom)
    (h₂ : LegsComm (sqVPaste n w₃) (sqVPaste w₂ n') s₂.hom z) :
    LegsComm (sqVPaste (trianglePaste t.symm n) w₃)
      (sqVPaste (pasteNat s₁.symm w₂) (trianglePaste t'.symm n')) s.hom z := by
  unfold LegsComm at *
  have h₁' : s.hom ≫ f₁ ◁ t'.inv = t.inv ▷ f₃ ≫ (sqVPaste s₁ s₂).hom := by
    rw [← cancel_epi (t.hom ▷ f₃), reassoc_of% h₁]
    simp
  calc
    _ = 𝟙 _ ⊗≫ (s.hom ≫ f₁ ◁ t'.inv) ▷ d₃ ⊗≫ f₁ ◁ b₁ ◁ n'.hom ⊗≫ s₁.inv ▷ (d₂ ≫ l) ⊗≫
          a₁ ◁ w₂.hom ▷ l ⊗≫ 𝟙 _ := by
      simp only [sqVPaste, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ t.inv ▷ (f₃ ≫ d₃) ⊗≫ a₁ ◁ s₂.hom ▷ d₃ ⊗≫
          (s₁.hom ▷ (b₂ ≫ d₃) ≫ (f₁ ≫ b₁) ◁ n'.hom) ⊗≫ s₁.inv ▷ (d₂ ≫ l) ⊗≫
          a₁ ◁ w₂.hom ▷ l ⊗≫ 𝟙 _ := by
      rw [h₁']
      simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ t.inv ▷ (f₃ ≫ d₃) ⊗≫ a₁ ◁ s₂.hom ▷ d₃ ⊗≫ a₁ ◁ f₂ ◁ n'.hom ⊗≫
          (s₁.hom ≫ s₁.inv) ▷ (d₂ ≫ l) ⊗≫ a₁ ◁ w₂.hom ▷ l ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ t.inv ▷ (f₃ ≫ d₃) ⊗≫ a₁ ◁ (s₂.hom ▷ d₃ ≫ (sqVPaste w₂ n').hom) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ (t.inv ▷ (f₃ ≫ d₃) ≫ (a₁ ≫ a₂) ◁ w₃.hom) ⊗≫ a₁ ◁ n.hom ▷ g₃ ⊗≫
          a₁ ◁ c₂ ◁ z ⊗≫ 𝟙 _ := by
      rw [h₂]
      simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory

end Triangle

/-- Pasting a triangle and a square, up to the leg between them, with a square. -/
theorem pasteNat_trianglePaste {o₁ o₂ o₃ k₂ k₃ l₂ l₃ : B} {a₁ : o₁ ⟶ o₂} {a₂ : o₂ ⟶ o₃}
    {q : o₁ ⟶ o₃} {c₂ : o₂ ⟶ k₂} {c₃ : o₃ ⟶ k₃} {κ : k₂ ⟶ k₃} {e : o₁ ⟶ k₂} {d₂ : k₂ ⟶ l₂}
    {d₃ : k₃ ⟶ l₃} {l : l₂ ⟶ l₃} (t : q ≅ a₁ ≫ a₂) (n : a₂ ≫ c₃ ≅ c₂ ≫ κ) (c : a₁ ≫ c₂ ≅ e)
    (n' : κ ≫ d₃ ≅ d₂ ≫ l) :
    pasteNat (trianglePaste t n ≪≫ whiskerRightIso c κ) n' = trianglePaste t (pasteNat n n') ≪≫
      whiskerRightIso ((α_ a₁ c₂ d₂).symm ≪≫ whiskerRightIso c d₂) l := by
  ext
  simp only [trianglePaste, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ t.hom ▷ (c₃ ≫ d₃) ⊗≫ a₁ ◁ n.hom ▷ d₃ ⊗≫ (c.hom ▷ (κ ≫ d₃) ≫ e ◁ n'.hom) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- Changing the common leg of two squares does not change their pasting. -/
theorem sqVPaste_conj {a a' b b' c c' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'}
    {x : a ⟶ a'} {y y₂ : b ⟶ b'} {z : c ⟶ c'} (e : y ≅ y₂) (σ : u ≫ y₂ ≅ x ≫ u')
    (τ : v ≫ z ≅ y₂ ≫ v') :
    sqVPaste (whiskerLeftIso u e ≪≫ σ) (τ ≪≫ whiskerRightIso e.symm v') = sqVPaste σ τ := by
  ext
  simp [sqVPaste]

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {K : D ⥤ᵖ B}

/-- A pseudofunctor carries a triangle followed by a square to one. -/
theorem mapSquare_trianglePaste (K : D ⥤ᵖ B) {o₁ o₂ o₃ k₂ k₃ : D} {a₁ : o₁ ⟶ o₂} {a₂ : o₂ ⟶ o₃}
    {q : o₁ ⟶ o₃} {c₂ : o₂ ⟶ k₂} {c₃ : o₃ ⟶ k₃} {κ : k₂ ⟶ k₃} (t : q ≅ a₁ ≫ a₂)
    (n : a₂ ≫ c₃ ≅ c₂ ≫ κ) :
    K.mapSquare (trianglePaste t n) =
      trianglePaste (K.map₂Iso t ≪≫ K.mapComp a₁ a₂) (K.mapSquare n) ≪≫
        whiskerRightIso (K.mapComp a₁ c₂).symm (K.map κ) := by
  ext
  simp only [trianglePaste, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, K.map₂_whisker_left, K.map₂_whisker_right,
    SymBicatComp.core_map₂_associator_inv]
  simp

variable {n₀ n₁ n₂ n₃ : B} {m₀ m₁ m₂ m₃ : D} {x₀ : n₀ ⟶ K.obj m₀} {x₁ : n₁ ⟶ K.obj m₁}
  {x₂ : n₂ ⟶ K.obj m₂} {x₃ : n₃ ⟶ K.obj m₃} {p p' : n₀ ⟶ n₁} {q q' : n₁ ⟶ n₂} {r : n₂ ⟶ n₃}
  {y y' : m₀ ⟶ m₁} {z z' : m₁ ⟶ m₂} {w : m₂ ⟶ m₃} {P : p ≫ x₁ ≅ x₀ ≫ K.map y}
  {P' : p' ≫ x₁ ≅ x₀ ≫ K.map y'} {Q : q ≫ x₂ ≅ x₁ ≫ K.map z} {Q' : q' ≫ x₂ ≅ x₁ ≫ K.map z'}

/-- A cell from a composite over one, with the composition constraint in place. -/
theorem overCell_of_compOver_iff {r : n₀ ⟶ n₂} {w : m₀ ⟶ m₂} {R : r ≫ x₂ ≅ x₀ ≫ K.map w}
    {s : p ≫ q ⟶ r} {t : y ≫ z ⟶ w} : K.OverCell (K.compOver P Q) R s t ↔
      LegsComm (sqVPaste P Q) R s ((K.mapComp y z).inv ≫ K.map₂ t) := by
  simp [OverCell, compOver, LegsComm]

/-- A cell between composites over one, with the composition constraints in place. -/
theorem overCell_compOver_compOver_iff {n₁' : B} {m₁' : D} {x₁' : n₁' ⟶ K.obj m₁'}
    {p' : n₀ ⟶ n₁'} {q' : n₁' ⟶ n₂} {y' : m₀ ⟶ m₁'} {z' : m₁' ⟶ m₂}
    {P' : p' ≫ x₁' ≅ x₀ ≫ K.map y'} {Q' : q' ≫ x₂ ≅ x₁' ≫ K.map z'} {s : p ≫ q ⟶ p' ≫ q'}
    {t : y ≫ z ⟶ y' ≫ z'} : K.OverCell (K.compOver P Q) (K.compOver P' Q') s t ↔
      LegsComm (sqVPaste P Q) (sqVPaste P' Q') s
        ((K.mapComp y z).inv ≫ K.map₂ t ≫ (K.mapComp y' z').hom) := by
  rw [overCell_of_compOver_iff]
  unfold LegsComm compOver
  rw [← cancel_mono (x₀ ◁ (K.mapComp y' z').hom)]
  simp

/-- A cell from three factors to two over one, with the composition constraints in place. -/
theorem overCell_compOver₃_iff {R : r ≫ x₃ ≅ x₂ ≫ K.map w} {n₁' : B} {m₁' : D}
    {x₁' : n₁' ⟶ K.obj m₁'} {p' : n₀ ⟶ n₁'} {q' : n₁' ⟶ n₃} {y' : m₀ ⟶ m₁'} {z' : m₁' ⟶ m₃}
    {P' : p' ≫ x₁' ≅ x₀ ≫ K.map y'} {Q' : q' ≫ x₃ ≅ x₁' ≫ K.map z'}
    {s : p ≫ q ≫ r ⟶ p' ≫ q'} {t : y ≫ z ≫ w ⟶ y' ≫ z'} :
    K.OverCell (K.compOver P (K.compOver Q R)) (K.compOver P' Q') s t ↔
      LegsComm (sqVPaste P (sqVPaste Q R)) (sqVPaste P' Q') s
        ((K.mapComp₃ y z w).inv ≫ K.map₂ t ≫ (K.mapComp y' z').hom) := by
  rw [overCell_compOver_compOver_iff]
  have h := (LegsComm.refl P).sqVPaste (OverCell.compOver_legsComm Q R)
  unfold LegsComm at h ⊢
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp] at h
  rw [h]
  simp [Pseudofunctor.mapComp₃]

/-- A common second factor whose image is an equivalence cancels from a cell over a cell. -/
theorem OverCell.cancel_right (hz : Bicategory.IsEquivalence (K.map z)) {s : p ⟶ p'} {t : y ⟶ y'}
    (h : K.OverCell (K.compOver P Q) (K.compOver P' Q) (s ▷ q) (t ▷ z)) : K.OverCell P P' s t :=
  LegsComm.cancel_right Q hz
    ((overCell_compOver_compOver_iff.1 h).of_eq rfl (by simp [K.map₂_whisker_right]))

/-- A common first factor that is an equivalence cancels from a cell over a cell. -/
theorem OverCell.cancel_left (hp : Bicategory.IsEquivalence p) {s : q ⟶ q'} {t : z ⟶ z'}
    (h : K.OverCell (K.compOver P Q) (K.compOver P Q') (p ◁ s) (y ◁ t)) : K.OverCell Q Q' s t := by
  obtain ⟨_, -, ⟨e⟩⟩ := hp
  exact LegsComm.cancel_left P e
    ((overCell_compOver_compOver_iff.1 h).of_eq rfl (by simp [K.map₂_whisker_left]))

/-- If the first factor of a composite is an equivalence, there is a square over the second factor
for which given 2-morphisms lie over one another. -/
theorem exists_overCell_compOver (hp : Bicategory.IsEquivalence p) (P : p ≫ x₁ ≅ x₀ ≫ K.map y)
    {r : n₀ ⟶ n₂} {w : m₀ ⟶ m₂} (R : r ≫ x₂ ≅ x₀ ≫ K.map w) (s : p ≫ q ≅ r) (t : y ≫ z ≅ w) :
    ∃ Q : q ≫ x₂ ≅ x₁ ≫ K.map z, K.OverCell (K.compOver P Q) R s.hom t.hom := by
  let i : p ≫ q ≫ x₂ ≅ p ≫ x₁ ≫ K.map z := (α_ _ _ _).symm ≪≫ whiskerRightIso s x₂ ≪≫ R ≪≫
    whiskerLeftIso x₀ ((K.map₂Iso t).symm ≪≫ K.mapComp y z) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso P.symm _ ≪≫ α_ _ _ _
  obtain ⟨Q, hQ⟩ := SymBicatGeneral.exists_whiskerLeftIso_eq hp i
  have e : x₀ ◁ K.map₂ t.inv ≫ x₀ ◁ K.map₂ t.hom = 𝟙 _ :=
    whiskerLeft_inv_hom x₀ (K.map₂Iso t)
  refine ⟨Q, overCell_of_compOver_iff.2 ?_⟩
  simp [LegsComm, sqVPaste, hQ, i, e]

section Transformation

variable {E : Type u₃} [Bicategory.{w₃, v₃} E] {S : E ⥤ᵖ B} {T : E ⥤ᵖ D} (η : S ⟶ T.comp K)
  {a b c d : E}

/-- The values at a 2-morphism lie over one another. -/
theorem overCell_naturality_map₂ {f g : a ⟶ b} (σ : f ⟶ g) :
    K.OverCell (η.naturality f) (η.naturality g) (S.map₂ σ) (T.map₂ σ) :=
  η.naturality_naturality σ

/-- The values at a square lie over one another. -/
theorem overCell_naturality_mapSquare {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c} {k : c ⟶ d}
    (σ : f ≫ g ≅ h ≫ k) : K.OverCell (K.compOver (η.naturality f) (η.naturality g))
      (K.compOver (η.naturality h) (η.naturality k)) (S.mapSquare σ).hom (T.mapSquare σ).hom :=
  (OverCell.inv (overCell_naturality_comp η f g)).comp
    ((overCell_naturality_map₂ η σ.hom).comp (overCell_naturality_comp η h k))

end Transformation

end CategoryTheory.Pseudofunctor
