/-
Fibre products of corepresented left fibrations give pushouts of classical algebras.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ClassicalPoints
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Fibre products of corepresented left fibrations

Let three left fibrations over `A` and their fibre product have strongly initial vertices, and
let `F ⊣ G` be an adjunction to the nerve of a category.  The values of `F` at the corepresenting
objects form a pushout square: maps out of them are classes of points, points of a fibre product
lift classes, and loops in the fibres over images of `G` are trivial.

## Main results

* `InfinityCat.Adjunction.isPushout_of_isPullback`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.NerveEdge

noncomputable section

namespace InfinityCat

section Components

variable {P P₁ P₂ P₃ : SSet.{u}} {p₁ : P ⟶ P₁} {p₂ : P ⟶ P₂} {r₁ : P₁ ⟶ P₃} {r₂ : P₂ ⟶ P₃}
  (sq : IsPullback p₁ p₂ r₁ r₂)

include sq

/-- A fibre product has a simplex with given compatible components. -/
theorem exists_simplex_of_isPullback {n : ℕ} (a : P₁ _⦋n⦌) (b : P₂ _⦋n⦌)
    (h : r₁.app _ a = r₂.app _ b) : ∃ s, p₁.app _ s = a ∧ p₂.app _ s = b := by
  refine ⟨SSet.yonedaEquiv (sq.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h])), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]

/-- Simplices of a fibre product with the same components are equal. -/
theorem simplex_ext_of_isPullback {n : ℕ} {s t : P _⦋n⦌} (h₁ : p₁.app _ s = p₁.app _ t)
    (h₂ : p₂.app _ s = p₂.app _ t) : s = t := by
  refine SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]

/-- A fibre product has an edge with given compatible components. -/
theorem exists_edge_of_isPullback {x y : P _⦋0⦌} (a : Edge (p₁.app _ x) (p₁.app _ y))
    (b : Edge (p₂.app _ x) (p₂.app _ y)) (h : r₁.app _ a.edge = r₂.app _ b.edge) :
    ∃ e : Edge x y, p₁.app _ e.edge = a.edge ∧ p₂.app _ e.edge = b.edge := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_simplex_of_isPullback sq a.edge b.edge h
  refine ⟨Edge.mk s (simplex_ext_of_isPullback sq ?_ ?_) (simplex_ext_of_isPullback sq ?_ ?_),
    hs₁, hs₂⟩
  · rw [δ_naturality_apply, hs₁, a.src_eq]
  · rw [δ_naturality_apply, hs₂, b.src_eq]
  · rw [δ_naturality_apply, hs₁, a.tgt_eq]
  · rw [δ_naturality_apply, hs₂, b.tgt_eq]

end Components

namespace Adjunction

variable {C : Type (u + 1)} [Category.{u} C] {A : SSet.{u + 1}} {hA : SSet.Quasicategory A}
  {hN : SSet.Quasicategory (nerve C : SSet.{u + 1})}
  {F : A ⟶ nerve C} {G : (nerve C : SSet.{u + 1}) ⟶ A}
  (adj : Adjunction (C := ⟨A, hA⟩) (D := ⟨nerve C, hN⟩) (InducedCategory.homMk F)
    (InducedCategory.homMk G))

/-- The map carried by an edge from an initial vertex is natural in the left fibration. -/
theorem pointHom_natural {P P' : SSet.{u + 1}} (r : P ⟶ P') (q' : P' ⟶ A) {c : P _⦋0⦌}
    {c' : P' _⦋0⦌} (hc' : IsStronglyInitial c') (l : Edge c' (r.app _ c)) {y : P _⦋0⦌}
    (a : Edge c y) (a' : Edge c' (r.app _ y)) {b : (nerve C) _⦋0⦌}
    (hy : q'.app _ (r.app _ y) = G.app _ b) :
    adj.pointHom q' a' hy = hom ((l.map q').map F) ≫ adj.pointHom (r ≫ q') a hy := by
  obtain ⟨t⟩ := hc'.nonempty_compStruct l (a.map r) a'
  rw [adj.pointHom_comp q' t hy]
  rfl

include adj in
/-- **Fibre products give pushouts.**  For a fibre product of left fibrations over `A`, all four
corepresented by initial vertices, the left adjoint takes the corepresenting objects to a pushout
square. -/
theorem isPushout_of_isPullback {P P₁ P₂ P₃ : SSet.{u + 1}} {p₁ : P ⟶ P₁} {p₂ : P ⟶ P₂}
    {r₁ : P₁ ⟶ P₃} {r₂ : P₂ ⟶ P₃} (sq : IsPullback p₁ p₂ r₁ r₂) (q : P₃ ⟶ A)
    (hr₁ : leftFibrations r₁) (hq : leftFibrations q)
    (hq₂ : leftFibrations (r₂ ≫ q)) (hq₀ : leftFibrations (p₁ ≫ r₁ ≫ q))
    {c : P _⦋0⦌} {c₁ : P₁ _⦋0⦌} {c₂ : P₂ _⦋0⦌} {c₃ : P₃ _⦋0⦌} (hc : IsStronglyInitial c)
    (hc₁ : IsStronglyInitial c₁) (hc₂ : IsStronglyInitial c₂) (hc₃ : IsStronglyInitial c₃)
    (l₁ : Edge c₃ (r₁.app _ c₁)) (l₂ : Edge c₃ (r₂.app _ c₂)) (m₁ : Edge c₁ (p₁.app _ c))
    (m₂ : Edge c₂ (p₂.app _ c)) :
    IsPushout (hom ((l₁.map q).map F)) (hom ((l₂.map q).map F))
      (hom ((m₁.map (r₁ ≫ q)).map F))
      (hom ((m₂.map (r₂ ≫ q)).map F) ≫ eqToHom (congrArg (fun z => obj (F.app _ (q.app _ z)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) c).symm)) := by
  have hw : r₁.app _ (p₁.app _ c) = r₂.app _ (p₂.app _ c) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) c
  -- a point of the fibre product carries maps compatible with those of its components
  have nat₁ : ∀ {y : P _⦋0⦌} (a : Edge c y) (a₁ : Edge c₁ (p₁.app _ y)) {b : (nerve C) _⦋0⦌}
      (hy : (p₁ ≫ r₁ ≫ q).app _ y = G.app _ b),
      adj.pointHom (r₁ ≫ q) a₁ hy =
        hom ((m₁.map (r₁ ≫ q)).map F) ≫ adj.pointHom (p₁ ≫ r₁ ≫ q) a hy :=
    fun a a₁ _ hy => adj.pointHom_natural p₁ (r₁ ≫ q) hc₁ m₁ a a₁ hy
  have nat₂ : ∀ {y : P _⦋0⦌} (a : Edge c y) (a₂ : Edge c₂ (p₂.app _ y)) {b : (nerve C) _⦋0⦌}
      (hy : (p₁ ≫ r₁ ≫ q).app _ y = G.app _ b) (hy₂ : (r₂ ≫ q).app _ (p₂.app _ y) = G.app _ b),
      adj.pointHom (r₂ ≫ q) a₂ hy₂ =
        (hom ((m₂.map (r₂ ≫ q)).map F) ≫ eqToHom (congrArg
          (fun z => obj (F.app _ (q.app _ z))) hw.symm)) ≫
            adj.pointHom (p₁ ≫ r₁ ≫ q) a hy := by
    intro y a a₂ b hy hy₂
    refine ((adj.pointHom_natural p₂ (r₂ ≫ q) hc₂ m₂ a a₂ hy₂).trans ?_).trans
      (Category.assoc _ _ _).symm
    refine congrArg (hom ((m₂.map (r₂ ≫ q)).map F) ≫ ·) ?_
    refine (congrArg (· ≫ adj.counitHom b) ?_).trans (Category.assoc _ _ _)
    refine (hom_congr (((a.map (p₂ ≫ r₂ ≫ q)).map F).ofEq rfl (congrArg (F.app _) hy₂))
      (((a.map (p₁ ≫ r₁ ≫ q)).map F).ofEq rfl (congrArg (F.app _) hy))
      (congrArg (fun z => F.app _ (q.app _ z)) hw.symm) rfl ?_).trans ?_
    · exact congrArg (fun φ : P ⟶ A => F.app _ (φ.app _ a.edge))
        (show p₂ ≫ r₂ ≫ q = p₁ ≫ r₁ ≫ q from (sq.w_assoc q).symm)
    · exact congrArg (eqToHom _ ≫ ·) (Category.comp_id _)
  have comm : hom ((l₁.map q).map F) ≫ hom ((m₁.map (r₁ ≫ q)).map F) =
      hom ((l₂.map q).map F) ≫ hom ((m₂.map (r₂ ≫ q)).map F) ≫
        eqToHom (congrArg (fun z => obj (F.app _ (q.app _ z))) hw.symm) := by
    obtain ⟨a⟩ := hc₃.nonempty_edge (r₁.app _ (p₁.app _ c))
    obtain ⟨t₁⟩ := hc₃.nonempty_compStruct l₁ (m₁.map r₁) a
    obtain ⟨t₂⟩ := hc₃.nonempty_compStruct l₂ (m₂.map r₂) (a.ofEq rfl hw)
    refine (hom_comp ((t₁.map q).map F)).trans (Eq.trans ?_
      ((congrArg (· ≫ eqToHom _) (hom_comp ((t₂.map q).map F)).symm).trans (Category.assoc _ _ _)))
    refine (hom_congr ((a.map q).map F) (((a.ofEq rfl hw).map q).map F) rfl
      (congrArg (fun z => F.app _ (q.app _ z)) hw) rfl).trans ?_
    exact Category.id_comp _
  have hq₁ : leftFibrations (r₁ ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hr₁ hq
  have := hr₁.innerFibration
  have key : ∀ (X : C) (f : obj (F.app _ ((r₁ ≫ q).app _ c₁)) ⟶ X)
      (g : obj (F.app _ ((r₂ ≫ q).app _ c₂)) ⟶ X),
      hom ((l₁.map q).map F) ≫ f = hom ((l₂.map q).map F) ≫ g →
        ∃! m : obj (F.app _ ((p₁ ≫ r₁ ≫ q).app _ c)) ⟶ X,
          hom ((m₁.map (r₁ ≫ q)).map F) ≫ m = f ∧
            (hom ((m₂.map (r₂ ≫ q)).map F) ≫
              eqToHom (congrArg (fun z => obj (F.app _ (q.app _ z))) hw.symm)) ≫ m = g := by
    intro X f g hfg
    obtain ⟨b, rfl⟩ : ∃ b : (nerve C : SSet.{u + 1}) _⦋0⦌, obj b = X :=
      ⟨nerveEquiv.symm X, nerveEquiv.apply_symm_apply _⟩
    -- existence: lift compatible points to a point of the fibre product
    obtain ⟨y₁, hy₁, a₁, ha₁⟩ := adj.exists_pointHom_eq hq₁ hc₁ f
    obtain ⟨y₂, hy₂, a₂, ha₂⟩ := adj.exists_pointHom_eq hq₂ hc₂ g
    obtain ⟨e₁⟩ := hc₃.nonempty_edge (r₁.app _ y₁)
    obtain ⟨e₂⟩ := hc₃.nonempty_edge (r₂.app _ y₂)
    have heq : adj.pointHom q e₁ hy₁ = adj.pointHom q e₂ hy₂ := by
      rw [adj.pointHom_natural r₁ q hc₃ l₁ a₁ e₁ hy₁, ha₁,
        adj.pointHom_natural r₂ q hc₃ l₂ a₂ e₂ hy₂, ha₂, hfg]
    obtain ⟨w, hw'⟩ := adj.exists_edge_of_pointHom_eq hq hc₃ e₁ e₂ hy₁ hy₂ heq
    obtain ⟨y₁', d, hy₁', hd⟩ := hr₁.exists_edge_lift y₁ w
    have hd' : (r₁ ≫ q).app _ d.edge = A.σ 0 (G.app _ b) := (congrArg (q.app _) hd).trans hw'
    have hy₁'' : (r₁ ≫ q).app _ y₁' = G.app _ b := (congrArg (q.app _) hy₁').trans hy₂
    obtain ⟨y, hp₁, hp₂⟩ := exists_simplex_of_isPullback sq y₁' y₂ hy₁'
    obtain ⟨a⟩ := hc.nonempty_edge y
    subst hp₁ hp₂
    have hy : (p₁ ≫ r₁ ≫ q).app _ y = G.app _ b := hy₁''
    obtain ⟨a₁'⟩ := hc₁.nonempty_edge (p₁.app _ y)
    refine ⟨adj.pointHom (p₁ ≫ r₁ ≫ q) a hy, ⟨?_, ?_⟩, ?_⟩
    · rw [← nat₁ a a₁' hy, ← ha₁]
      exact (adj.pointHom_eq_of_vertical (r₁ ≫ q) hc₁ a₁ a₁' d hy₁ hy₁'' hd').symm
    · rw [← nat₂ a a₂ hy hy₂, ha₂]
    -- uniqueness: points with the same components are joined in the fibre product
    · rintro m ⟨hm₁, hm₂⟩
      obtain ⟨z, hz, a', ha'⟩ := adj.exists_pointHom_eq hq₀ hc m
      rw [← ha']
      have hz₂ : (r₂ ≫ q).app _ (p₂.app _ z) = G.app _ b :=
        (congrArg (q.app _) (ConcreteCategory.congr_hom
          (NatTrans.congr_app sq.w (op ⦋0⦌)) z).symm).trans hz
      obtain ⟨a₁''⟩ := hc₁.nonempty_edge (p₁.app _ z)
      obtain ⟨a₂''⟩ := hc₂.nonempty_edge (p₂.app _ z)
      obtain ⟨w₁, hw₁⟩ := adj.exists_edge_of_pointHom_eq hq₁ hc₁ a₁'' a₁' hz hy₁'' (by
        rw [nat₁ a' a₁'' hz, ha', hm₁, ← ha₁]
        exact adj.pointHom_eq_of_vertical (r₁ ≫ q) hc₁ a₁ a₁' d hy₁ hy₁'' hd')
      obtain ⟨w₂, hw₂⟩ := adj.exists_edge_of_pointHom_eq hq₂ hc₂ a₂'' a₂ hz₂ hy₂ (by
        rw [nat₂ a' a₂'' hz hz₂, ha', hm₂, ha₂])
      have e₀ : r₁.app _ (p₁.app _ z) = r₂.app _ (p₂.app _ z) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) z
      let u : Edge (r₁.app _ (p₁.app _ z)) (r₁.app _ (p₁.app _ y)) :=
        (w₂.map r₂).ofEq e₀.symm hy₁'.symm
      obtain ⟨t⟩ := adj.nonempty_compStruct_of_vertical (q := q) hq hc₃ (w₁.map r₁) u
        hz hy₁'' hw₁ hw₂
      obtain ⟨k, hk, ⟨T⟩⟩ := exists_compStruct_over (q := r₁) w₁ (Edge.id (p₁.app _ y))
        (h := u) (t.ofEq rfl (by rw [Edge.map_id]) rfl)
      obtain ⟨W, hW₁, -⟩ := exists_edge_of_isPullback sq k w₂ hk
      refine adj.pointHom_eq_of_vertical (p₁ ≫ r₁ ≫ q) hc a' a W hz hy ?_
      exact (congrArg (fun s => (r₁ ≫ q).app _ s) hW₁).trans
        ((congrArg (q.app _) hk).trans hw₂)
  exact ⟨⟨comm⟩, ⟨Limits.PushoutCocone.IsColimit.mk comm
    (fun s => (key s.pt s.inl s.inr s.condition).choose)
    (fun s => (key s.pt s.inl s.inr s.condition).choose_spec.1.1)
    (fun s => (key s.pt s.inl s.inr s.condition).choose_spec.1.2)
    (fun s m h₁ h₂ => (key s.pt s.inl s.inr s.condition).choose_spec.2 m ⟨h₁, h₂⟩)⟩⟩

end Adjunction

end InfinityCat
