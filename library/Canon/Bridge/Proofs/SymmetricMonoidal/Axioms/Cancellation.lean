/-
Cancellations of mutually inverse cells across pseudonatural transformations and prisms.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Axioms.Monoidal

/-!
# Cancellation in prisms

A pseudonatural transformation carries a cancellation `f ≫ g ⟶ 𝟙` of its source to that of its
target, and the two unit prisms of a monoidal bicategory, read with inverse right unitors, reduce to
such cancellations.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace Canon.Bridge

/-- A pseudonatural transformation respects cancellations. -/
theorem strongTrans_cancel {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
    {F G : B ⥤ᵖ C} (σ : F ⟶ G) {x y : B} {f : x ⟶ y} {g : y ⟶ x} (θ : f ≫ g ⟶ 𝟙 x) :
    𝟙 (F.map f ≫ F.map g ≫ σ.app x) ⊗≫ F.map f ◁ (σ.naturality g).hom ⊗≫
      (σ.naturality f).hom ▷ G.map g ⊗≫
      σ.app x ◁ ((G.mapComp f g).inv ≫ G.map₂ θ ≫ (G.mapId x).hom) ⊗≫ 𝟙 (σ.app x) =
    𝟙 (F.map f ≫ F.map g ≫ σ.app x) ⊗≫
      ((F.mapComp f g).inv ≫ F.map₂ θ ≫ (F.mapId x).hom) ▷ σ.app x ⊗≫ 𝟙 (σ.app x) := by
  have hc := σ.naturality_comp f g
  have hn := σ.naturality_naturality θ
  have hi := σ.naturality_id x
  have e : σ.app x ◁ (G.mapComp f g).hom ≫ σ.app x ◁ (G.mapComp f g).inv = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id]
  calc
    _ = 𝟙 _ ⊗≫ (((F.mapComp f g).inv ≫ (F.mapComp f g).hom) ▷ σ.app x ≫
          (α_ (F.map f) (F.map g) (σ.app x)).hom ≫ F.map f ◁ (σ.naturality g).hom ≫
          (α_ (F.map f) (σ.app y) (G.map g)).inv ≫ (σ.naturality f).hom ▷ G.map g ≫
          (α_ (σ.app x) (G.map f) (G.map g)).hom) ⊗≫
        σ.app x ◁ ((G.mapComp f g).inv ≫ G.map₂ θ ≫ (G.mapId x).hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
    _ = 𝟙 _ ⊗≫ ((F.mapComp f g).inv ▷ σ.app x ≫ (σ.naturality (f ≫ g)).hom ≫
          (σ.app x ◁ (G.mapComp f g).hom ≫ σ.app x ◁ (G.mapComp f g).inv) ≫
          σ.app x ◁ G.map₂ θ ≫ σ.app x ◁ (G.mapId x).hom) ⊗≫ 𝟙 _ := by
      rw [comp_whiskerRight, Category.assoc, ← hc]
      bicategory
    _ = 𝟙 _ ⊗≫ ((F.mapComp f g).inv ▷ σ.app x ≫ F.map₂ θ ▷ σ.app x ≫
          (σ.naturality (𝟙 x)).hom ≫ σ.app x ◁ (G.mapId x).hom) ⊗≫ 𝟙 _ := by
      rw [e, Category.id_comp, reassoc_of% hn]
    _ = _ := by
      rw [hi]; bicategory


/-- The first unit equation in general position: a prism followed by the square of the inverse
right unitor and a cancellation. -/
theorem prism_cancel {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ x₂ x₃ x₄ y₁ z : B}
    {s : x₀ ⟶ x₁} {u₂ : x₁ ⟶ x₂} {u₃ : x₂ ⟶ x₃} {u₄ : x₃ ⟶ x₄} {u₅ : x₄ ⟶ z} {a' : x₁ ⟶ y₁}
    {p : y₁ ⟶ x₄} {rr : y₁ ⟶ z} {t : x₀ ⟶ z} {s' : z ⟶ y₁} {v : x₃ ⟶ z} {v' : x₂ ⟶ x₀}
    {r' : x₁ ⟶ x₀}
    (E : u₄ ≫ u₅ ≅ v) (π : u₂ ≫ u₃ ≫ u₄ ⟶ a' ≫ p) (μ : p ≫ u₅ ⟶ rr)
    (n : u₃ ≫ v ⟶ v' ≫ t) (m : u₂ ≫ v' ⟶ r') (N : r' ≫ t ⟶ a' ≫ rr)
    (N' : s ≫ a' ⟶ t ≫ s') (c' : s' ≫ rr ⟶ 𝟙 z) (c : s ≫ r' ⟶ 𝟙 x₀)
    (h : 𝟙 (u₂ ≫ u₃ ≫ v) ⊗≫ (u₂ ≫ u₃) ◁ E.inv ⊗≫ π ▷ u₅ ⊗≫ a' ◁ μ ⊗≫ 𝟙 (a' ≫ rr) =
      𝟙 (u₂ ≫ u₃ ≫ v) ⊗≫ u₂ ◁ n ⊗≫ m ▷ t ⊗≫ N ⊗≫ 𝟙 (a' ≫ rr))
    (key : 𝟙 (s ≫ r' ≫ t) ⊗≫ s ◁ N ⊗≫ N' ▷ rr ⊗≫ t ◁ c' ⊗≫ 𝟙 t =
      𝟙 (s ≫ r' ≫ t) ⊗≫ c ▷ t ⊗≫ 𝟙 t) :
    𝟙 (s ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ s ◁ π ▷ u₅ ⊗≫ N' ▷ (p ≫ u₅) ⊗≫ t ◁ (s' ◁ μ ≫ c') ⊗≫ 𝟙 t =
      𝟙 (s ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ s ◁ u₂ ◁ u₃ ◁ E.hom ⊗≫ s ◁ u₂ ◁ n ⊗≫
        (s ◁ m ≫ c) ▷ t ⊗≫ 𝟙 t := by
  have h' : 𝟙 (u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ π ▷ u₅ ⊗≫ a' ◁ μ ⊗≫ 𝟙 (a' ≫ rr) =
      𝟙 (u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ (u₂ ≫ u₃) ◁ E.hom ⊗≫ u₂ ◁ n ⊗≫ m ▷ t ⊗≫ N ⊗≫
        𝟙 (a' ≫ rr) := by
    calc
      _ = 𝟙 (u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ (u₂ ≫ u₃) ◁ (E.hom ≫ E.inv) ⊗≫ π ▷ u₅ ⊗≫ a' ◁ μ ⊗≫
          𝟙 (a' ≫ rr) := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 (u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ (u₂ ≫ u₃) ◁ E.hom ⊗≫
          (𝟙 (u₂ ≫ u₃ ≫ v) ⊗≫ (u₂ ≫ u₃) ◁ E.inv ⊗≫ π ▷ u₅ ⊗≫ a' ◁ μ ⊗≫ 𝟙 (a' ≫ rr)) ⊗≫
          𝟙 (a' ≫ rr) := by bicategory
      _ = _ := by
        rw [h]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ s ◁ π ▷ u₅ ⊗≫ (N' ▷ (p ≫ u₅) ≫ (t ≫ s') ◁ μ) ⊗≫ t ◁ c' ⊗≫ 𝟙 t := by
      bicategory
    _ = 𝟙 _ ⊗≫ s ◁ (𝟙 (u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ π ▷ u₅ ⊗≫ a' ◁ μ ⊗≫ 𝟙 (a' ≫ rr)) ⊗≫
        N' ▷ rr ⊗≫ t ◁ c' ⊗≫ 𝟙 t := by
      rw [← Bicategory.whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ s ◁ (u₂ ≫ u₃) ◁ E.hom ⊗≫ s ◁ u₂ ◁ n ⊗≫ s ◁ m ▷ t ⊗≫
        (𝟙 (s ≫ r' ≫ t) ⊗≫ s ◁ N ⊗≫ N' ▷ rr ⊗≫ t ◁ c' ⊗≫ 𝟙 t) ⊗≫ 𝟙 t := by
      rw [h']; bicategory
    _ = _ := by
      rw [key]; bicategory

/-- The second unit equation in general position. -/
theorem prism_cancel_inv {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ x₂ x₃ y₂ y₃ z : B}
    {u₁ : x₀ ⟶ x₁} {u₂ : x₁ ⟶ x₂} {u₃ : x₂ ⟶ x₃} {u₄ : x₃ ⟶ z} {t : x₀ ⟶ z} {k : x₂ ⟶ x₀}
    {r' : x₁ ⟶ x₀} {w₂ : x₁ ⟶ y₂} {w₃ : y₂ ⟶ y₃} {w₄ : y₃ ⟶ x₃} {v : y₃ ⟶ z} {p : x₀ ⟶ y₂}
    {q : y₂ ⟶ x₀} {p' : z ⟶ y₃}
    (N : k ≫ t ≅ u₃ ≫ u₄) (μ : u₂ ≫ k ≅ r') (π : w₂ ≫ w₃ ≫ w₄ ≅ u₂ ≫ u₃)
    (E : w₄ ≫ u₄ ≅ v) (n : q ≫ t ≅ w₃ ≫ v) (P : w₂ ≫ q ≅ r') (R : u₁ ≫ w₂ ⟶ p)
    (n' : p ≫ w₃ ⟶ t ≫ p') (c' : p' ≫ v ⟶ 𝟙 z) (cq : p ≫ q ⟶ 𝟙 x₀) (c : u₁ ≫ r' ⟶ 𝟙 x₀)
    (h : 𝟙 (w₂ ≫ w₃ ≫ v) ⊗≫ (w₂ ≫ w₃) ◁ E.inv ⊗≫ π.hom ▷ u₄ ⊗≫ 𝟙 (u₂ ≫ u₃ ≫ u₄) =
      𝟙 (w₂ ≫ w₃ ≫ v) ⊗≫ w₂ ◁ n.inv ⊗≫ P.hom ▷ t ⊗≫ μ.inv ▷ t ⊗≫ u₂ ◁ N.hom ⊗≫
        𝟙 (u₂ ≫ u₃ ≫ u₄))
    (key₂ : 𝟙 (p ≫ q ≫ t) ⊗≫ p ◁ n.hom ⊗≫ n' ▷ v ⊗≫ t ◁ c' ⊗≫ 𝟙 t =
      𝟙 (p ≫ q ≫ t) ⊗≫ cq ▷ t ⊗≫ 𝟙 t)
    (key₃ : u₁ ◁ P.inv ≫ (α_ u₁ w₂ q).inv ≫ R ▷ q ≫ cq = c) :
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫ u₁ ◁ u₂ ◁ N.inv ⊗≫ (u₁ ◁ μ.hom ≫ c) ▷ t ⊗≫ 𝟙 t =
      𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫ u₁ ◁ π.inv ▷ u₄ ⊗≫ R ▷ (w₃ ≫ w₄ ≫ u₄) ⊗≫
        n' ▷ (w₄ ≫ u₄) ⊗≫ t ◁ (p' ◁ E.hom ≫ c') ⊗≫ 𝟙 t := by
  let Y := 𝟙 ((u₂ ≫ u₃) ≫ u₄) ⊗≫ u₂ ◁ N.inv ⊗≫ μ.hom ▷ t ⊗≫ P.inv ▷ t ⊗≫ w₂ ◁ n.hom ⊗≫
    (w₂ ≫ w₃) ◁ E.inv ⊗≫ 𝟙 ((w₂ ≫ w₃ ≫ w₄) ≫ u₄)
  have hY : Y ≫ π.hom ▷ u₄ = 𝟙 _ := by
    calc
      _ = 𝟙 ((u₂ ≫ u₃) ≫ u₄) ⊗≫ u₂ ◁ N.inv ⊗≫ μ.hom ▷ t ⊗≫ P.inv ▷ t ⊗≫ w₂ ◁ n.hom ⊗≫
          (𝟙 (w₂ ≫ w₃ ≫ v) ⊗≫ (w₂ ≫ w₃) ◁ E.inv ⊗≫ π.hom ▷ u₄ ⊗≫ 𝟙 (u₂ ≫ u₃ ≫ u₄)) ⊗≫
          𝟙 ((u₂ ≫ u₃) ≫ u₄) := by
        simp only [Y]; bicategory
      _ = 𝟙 ((u₂ ≫ u₃) ≫ u₄) ⊗≫ u₂ ◁ N.inv ⊗≫ μ.hom ▷ t ⊗≫ P.inv ▷ t ⊗≫
          w₂ ◁ (n.hom ≫ n.inv) ⊗≫ P.hom ▷ t ⊗≫ μ.inv ▷ t ⊗≫ u₂ ◁ N.hom ⊗≫
          𝟙 ((u₂ ≫ u₃) ≫ u₄) := by
        rw [h]; bicategory
      _ = 𝟙 ((u₂ ≫ u₃) ≫ u₄) ⊗≫ u₂ ◁ N.inv ⊗≫ μ.hom ▷ t ⊗≫ (P.inv ≫ P.hom) ▷ t ⊗≫
          μ.inv ▷ t ⊗≫ u₂ ◁ N.hom ⊗≫ 𝟙 ((u₂ ≫ u₃) ≫ u₄) := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 ((u₂ ≫ u₃) ≫ u₄) ⊗≫ u₂ ◁ N.inv ⊗≫ (μ.hom ≫ μ.inv) ▷ t ⊗≫
          u₂ ◁ N.hom ⊗≫ 𝟙 ((u₂ ≫ u₃) ≫ u₄) := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 ((u₂ ≫ u₃) ≫ u₄) ⊗≫ u₂ ◁ (N.inv ≫ N.hom) ⊗≫ 𝟙 ((u₂ ≫ u₃) ≫ u₄) := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]; bicategory
  have hπ : π.inv ▷ u₄ = Y := by
    rw [← cancel_mono (π.hom ▷ u₄), hY, inv_hom_whiskerRight]
  symm
  rw [hπ]
  calc
    _ = 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫ u₁ ◁ u₂ ◁ N.inv ⊗≫ u₁ ◁ μ.hom ▷ t ⊗≫ u₁ ◁ P.inv ▷ t ⊗≫
        (u₁ ≫ w₂) ◁ n.hom ⊗≫ (u₁ ≫ w₂ ≫ w₃) ◁ E.inv ⊗≫ R ▷ (w₃ ≫ w₄ ≫ u₄) ⊗≫
        (n' ▷ (w₄ ≫ u₄) ≫ (t ≫ p') ◁ E.hom) ⊗≫ t ◁ c' ⊗≫ 𝟙 t := by
      simp only [Y]; bicategory
    _ = 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫ u₁ ◁ u₂ ◁ N.inv ⊗≫ u₁ ◁ μ.hom ▷ t ⊗≫ u₁ ◁ P.inv ▷ t ⊗≫
        (u₁ ≫ w₂) ◁ n.hom ⊗≫ (u₁ ≫ w₂) ◁ w₃ ◁ E.inv ⊗≫
        (R ▷ (w₃ ≫ w₄ ≫ u₄) ≫ p ◁ (w₃ ◁ E.hom)) ⊗≫ n' ▷ v ⊗≫ t ◁ c' ⊗≫ 𝟙 t := by
      rw [← Bicategory.whisker_exchange]; bicategory
    _ = 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫ u₁ ◁ u₂ ◁ N.inv ⊗≫ u₁ ◁ μ.hom ▷ t ⊗≫ u₁ ◁ P.inv ▷ t ⊗≫
        (u₁ ≫ w₂) ◁ n.hom ⊗≫ (u₁ ≫ w₂) ◁ w₃ ◁ (E.inv ≫ E.hom) ⊗≫
        R ▷ (w₃ ≫ v) ⊗≫ n' ▷ v ⊗≫ t ◁ c' ⊗≫ 𝟙 t := by
      rw [← Bicategory.whisker_exchange]; bicategory
    _ = 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫ u₁ ◁ u₂ ◁ N.inv ⊗≫ u₁ ◁ μ.hom ▷ t ⊗≫ u₁ ◁ P.inv ▷ t ⊗≫
        ((u₁ ≫ w₂) ◁ n.hom ≫ R ▷ (w₃ ≫ v)) ⊗≫ n' ▷ v ⊗≫ t ◁ c' ⊗≫ 𝟙 t := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫ u₁ ◁ u₂ ◁ N.inv ⊗≫ u₁ ◁ μ.hom ▷ t ⊗≫ u₁ ◁ P.inv ▷ t ⊗≫
        R ▷ (q ≫ t) ⊗≫ (𝟙 (p ≫ q ≫ t) ⊗≫ p ◁ n.hom ⊗≫ n' ▷ v ⊗≫ t ◁ c' ⊗≫ 𝟙 t) ⊗≫ 𝟙 t := by
      rw [Bicategory.whisker_exchange]; bicategory
    _ = 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ⊗≫ u₁ ◁ u₂ ◁ N.inv ⊗≫ u₁ ◁ μ.hom ▷ t ⊗≫
        (u₁ ◁ P.inv ≫ (α_ u₁ w₂ q).inv ≫ R ▷ q ≫ cq) ▷ t ⊗≫ 𝟙 t := by
      rw [key₂]; bicategory
    _ = _ := by
      rw [key₃]; bicategory

end Canon.Bridge
