import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Sifted
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Sifted colimits of spaces commute with finite products

Let `g₀` and `g 0, …, g (n - 1)` be functors to spaces and `α s` transformations from `g₀` to
`g s`, and let a cocone of sifted shape go to colimit cocones under all of them. The product of
the `g s` is a functor which carries the cocone to a colimit cocone, as the product preserves
colimits in each variable, and the `α s` give a transformation to it. So if the values of `g₀`
at the diagram are products of those of the `g s`, the same holds at the colimit.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.11.

## Main results

* `InfinityCat.exists_isLimit_fan_of_isSifted`: the product functor.
* `InfinityCat.nonempty_isLimit_fan_apex`: products pass to sifted colimits.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Limits Opposite SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat

open MapEdge (component cls)

variable {T K : SSet.{u + 1}}

/-- The component of a composite of transformations is the composite of the components. -/
theorem homotopyHom_component_comp {X : SSet.{u + 1}} [Quasicategory X] {f g j : T ⟶ X}
    {a b c : T ⊗ Δ[1] ⟶ X} {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g}
    {b₁ : ι₁ ≫ b = j} {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = j}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) (t : T _⦋0⦌) :
    homotopyHom (component a a₀ a₁ t) ≫ homotopyHom (component b b₀ b₁ t) =
      homotopyHom (component c c₀ c₁ t) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := c₀) (c₁ := c₁) h₂ h₀ h₁ t
  exact Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated

open SpacesProduct in
/-- A product of finitely many functors to spaces carries a cocone of sifted shape to a colimit
cocone when all of them do, and receives a transformation from a functor with transformations to
all of them. -/
theorem exists_isLimit_fan_of_isSifted (hK : SSet.IsSifted_o K) {k : K ⊗ Δ[1] ⟶ T}
    {x : T _⦋0⦌} {g₀ : T ⟶ kanComplexNerve.{u}} :
    ∀ (n : ℕ) (g : Fin n → (T ⟶ kanComplexNerve.{u}))
      (_ : ∀ s, IsColimitCocone (k ≫ g s) ((g s).app _ x))
      (α : Fin n → (T ⊗ Δ[1] ⟶ kanComplexNerve.{u})) (α₀ : ∀ s, ι₀ ≫ α s = g₀)
      (α₁ : ∀ s, ι₁ ≫ α s = g s),
      ∃ (G : T ⟶ kanComplexNerve.{u}) (θ : T ⊗ Δ[1] ⟶ kanComplexNerve.{u})
        (θ₀ : ι₀ ≫ θ = g₀) (θ₁ : ι₁ ≫ θ = G),
        IsColimitCocone (k ≫ G) (G.app _ x) ∧
          ∀ t : T _⦋0⦌, ∃ π : ∀ s, homotopyObj (G.app _ t) ⟶ homotopyObj ((g s).app _ t),
            Nonempty (IsLimit (Fan.mk _ π)) ∧
              ∀ s, homotopyHom (component θ θ₀ θ₁ t) ≫ π s =
                homotopyHom (component (α s) (α₀ s) (α₁ s) t) := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  intro n
  induction n with
  | zero =>
    intro g _ α α₀ α₁
    let P : kanComplexNerve.{u} _⦋0⦌ := CoherentNerve.vertexOf pointKan.{u}
    have θ₀ : ι₀ ≫ g₀ ▷ Δ[1] ≫ toPointHomotopy = g₀ :=
      (ι₀_comp_assoc g₀ _).trans ((congrArg (g₀ ≫ ·) ι₀_toPointHomotopy).trans
        (Category.comp_id _))
    have θ₁ : ι₁ ≫ g₀ ▷ Δ[1] ≫ toPointHomotopy = SSet.const P :=
      (ι₁_comp_assoc g₀ _).trans ((congrArg (g₀ ≫ ·) ι₁_toPointHomotopy).trans (comp_const _ _))
    refine ⟨SSet.const P, g₀ ▷ Δ[1] ≫ toPointHomotopy, θ₀, θ₁, ?_, fun t => ?_⟩
    · rw [comp_const, SSet.const_app_vertex]
      exact isColimitCocone_iff_isColimitCylinder.2 (hK.isColimitCylinder_const P)
    · obtain ⟨ht⟩ := nonempty_isTerminal_point.{u}
      have hP : homotopyObj ((SSet.const P : T ⟶ kanComplexNerve.{u}).app _ t) = homotopyObj P :=
        congrArg homotopyObj (SSet.const_app_vertex P t)
      refine ⟨fun s => s.elim0, ⟨IsLimit.mk
        (fun s => ht.from _ ≫ eqToHom hP.symm) (fun _ j => j.as.elim0) fun s m _ => ?_⟩,
        fun s => s.elim0⟩
      exact (cancel_mono (eqToHom hP)).1 (ht.hom_ext _ _)
  | succ n ih =>
    intro g hg α α₀ α₁
    obtain ⟨G, θ, θ₀, θ₁, hG, hπ⟩ := ih (fun s => g s.succ) (fun s => hg s.succ)
      (fun s => α s.succ) (fun s => α₀ s.succ) (fun s => α₁ s.succ)
    let G' : T ⟶ kanComplexNerve.{u} := lift (g 0) G ≫ map
    let D : T ⊗ Δ[1] ⟶ kanComplexNerve.{u} := g₀ ▷ Δ[1] ≫ diagonal
    let M : T ⊗ Δ[1] ⟶ kanComplexNerve.{u} := lift (α 0) θ ≫ map
    have D₀ : ι₀ ≫ D = g₀ :=
      (ι₀_comp_assoc g₀ _).trans ((congrArg (g₀ ≫ ·) ι₀_diagonal).trans (Category.comp_id _))
    have D₁ : ι₁ ≫ D = lift g₀ g₀ ≫ map :=
      (ι₁_comp_assoc g₀ _).trans ((congrArg (g₀ ≫ ·) ι₁_diagonal).trans (by
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]))
    have M₀ : ι₀ ≫ M = lift g₀ g₀ ≫ map := by
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, α₀, θ₀]
    have M₁ : ι₁ ≫ M = G' := by
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, α₁, θ₁]
    obtain ⟨θ', θ₀', θ₁', hθ⟩ := MapEdge.exists_cls_eq (cls D D₀ D₁ ≫ cls M M₀ M₁)
    refine ⟨G', θ', θ₀', θ₁', ?_, fun t => ?_⟩
    · have h₀ : ι₁ ≫ k ≫ g 0 = SSet.const ((g 0).app _ x) := (hg 0).1
      have h₁ : ι₁ ≫ k ≫ G = SSet.const (G.app _ x) := hG.1
      refine isColimitCocone_iff_isColimitCylinder.2 ?_
      have e : k ≫ G' = lift (k ≫ g 0) (k ≫ G) ≫ map := by
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
      rw [e]
      have hfst : SSet.IsColimitCylinder
          ((k ≫ g 0) ≫ lift (𝟙 _) (SSet.const (G.app _ x)) ≫ map)
          (map.app _ ((g 0).app _ x, G.app _ x)) := by
        rw [lift_id_const_comp_map]
        refine isColimitCocone_iff_isColimitCylinder.1 ?_
        have e₁ := (congrArg (fun φ => φ.app (op ⦋0⦌) ((g 0).app _ x))
          (lift_id_const_comp_map (G.app _ x))).symm
        have e₂ := congrArg (fun z => map.app (op ⦋0⦌) ((g 0).app _ x, z))
          (SSet.const_app_vertex (G.app _ x) ((g 0).app _ x))
        exact cast (congrArg (IsColimitCocone _) (e₁.trans e₂))
          (isColimitCocone_tensorRight _ (hg 0))
      have hsnd : ∀ z, SSet.IsColimitCylinder
          ((k ≫ G) ≫ lift (SSet.const z) (𝟙 _) ≫ map) (map.app _ (z, G.app _ x)) := fun z => by
        rw [lift_const_id_comp_map]
        refine isColimitCocone_iff_isColimitCylinder.1 ?_
        have e₁ := (congrArg (fun φ => φ.app (op ⦋0⦌) (G.app _ x))
          (lift_const_id_comp_map z)).symm
        have e₂ := congrArg (fun z' => map.app (op ⦋0⦌) (z', G.app _ x))
          (SSet.const_app_vertex z (G.app _ x))
        exact cast (congrArg (IsColimitCocone _) (e₁.trans e₂))
          (isColimitCocone_tensorLeft _ hG)
      exact hK.isColimitCylinder_lift map h₀ h₁ hfst fun a => hsnd _
    · obtain ⟨π, ⟨hlim⟩, hπθ⟩ := hπ t
      obtain ⟨π₁, π₂, ⟨hlim'⟩, hpair⟩ := exists_isLimit_binaryFan ((g 0).app _ t) (G.app _ t)
      let F := extendFan (f := fun s => homotopyObj ((g s).app _ t)) (Fan.mk _ π)
        (BinaryFan.mk π₁ π₂)
      let L := extendFanIsLimit (fun s => homotopyObj ((g s).app _ t)) hlim hlim'
      have hd : (component D D₀ D₁ t).edge =
          diagonal.app (op ⦋1⦌) (kanComplexNerve.{u}.σ 0 (g₀.app _ t),
            stdSimplex.objMk₁ 1) := by
        refine (TwoCells.component_eq_app D t).trans (congrArg (diagonal.app (op ⦋1⦌))
          (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
        refine (NatTrans.naturality_apply g₀ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op t).trans ?_
        exact congrArg (fun f => kanComplexNerve.{u}.map (Quiver.Hom.op f) (g₀.app _ t))
          (SimplexCategory.isTerminalZero.hom_ext _ _)
      have hp := hpair (g₀.app _ t) (component (α 0) (α₀ 0) (α₁ 0) t) (component θ θ₀ θ₁ t)
        (component D D₀ D₁ t) (component M M₀ M₁ t) hd rfl
      have hc := homotopyHom_component_comp hθ.symm t
      refine ⟨fun s => F.π.app ⟨s⟩, ⟨L⟩, fun s => ?_⟩
      refine (congrArg (· ≫ F.π.app ⟨s⟩) hc.symm).trans ((Category.assoc _ _ _).trans ?_)
      refine Fin.cases hp.1 (fun i => ?_) s
      refine Eq.trans ?_ (hπθ i)
      refine Eq.trans ?_ (congrArg (· ≫ π i) hp.2)
      simp only [Category.assoc]
      rfl

/-- An edge of a quasicategory is invertible exactly when its class is an isomorphism. -/
theorem isInvertibleEdge_iff_isIso {X : SSet.{u + 1}} [Quasicategory X] {a b : X _⦋0⦌}
    (e : SSet.Edge a b) : IsInvertibleEdge e ↔ IsIso (homotopyHom e) := by
  refine ⟨fun ⟨g, l, ⟨s⟩, ⟨t⟩⟩ => (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    (SSet.isInvertibleEdge_of_left_right _ s t), fun h => ?_⟩
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e h
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- If the values of a functor at a sifted diagram are products of those of finitely many others,
by given transformations, then its value at a colimit which all of them preserve is one as
well. -/
theorem nonempty_isLimit_fan_apex (hK : SSet.IsSifted_o K) {k : K ⊗ Δ[1] ⟶ T} {x : T _⦋0⦌}
    (hx : ι₁ ≫ k = SSet.const x) {g₀ : T ⟶ kanComplexNerve.{u}}
    (hg₀ : IsColimitCocone (k ≫ g₀) (g₀.app _ x)) {n : ℕ}
    (g : Fin n → (T ⟶ kanComplexNerve.{u}))
    (hg : ∀ s, IsColimitCocone (k ≫ g s) ((g s).app _ x))
    (α : Fin n → (T ⊗ Δ[1] ⟶ kanComplexNerve.{u})) (α₀ : ∀ s, ι₀ ≫ α s = g₀)
    (α₁ : ∀ s, ι₁ ≫ α s = g s)
    (hprod : ∀ a : K _⦋0⦌, Nonempty (IsLimit (Fan.mk _ fun s =>
      homotopyHom (component (α s) (α₀ s) (α₁ s) ((ι₀ ≫ k).app _ a))))) :
    Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (component (α s) (α₀ s) (α₁ s) x))) := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨G, θ, θ₀, θ₁, hG, hπ⟩ := exists_isLimit_fan_of_isSifted hK n g hg α α₀ α₁
  have hiso : IsIso (homotopyHom (component θ θ₀ θ₁ x)) := by
    refine (isInvertibleEdge_iff_isIso _).1 ?_
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      (IsColimitCocone.isInvertibleEdge_component θ hx ?_ ?_ fun a => ?_)
    · rw [θ₀]
      exact hg₀
    · rw [θ₁]
      exact hG
    · obtain ⟨π, ⟨L⟩, hπθ⟩ := hπ ((ι₀ ≫ k).app _ a)
      obtain ⟨L₀⟩ := hprod a
      refine isInvertibleEdge_of_edge_eq (f := component θ θ₀ θ₁ ((ι₀ ≫ k).app _ a)) rfl
        ((isInvertibleEdge_iff_isIso _).2 ?_)
      refine ⟨⟨L₀.lift (Fan.mk _ π), L₀.hom_ext fun ⟨s⟩ => ?_, L.hom_ext fun ⟨s⟩ => ?_⟩⟩
      · rw [Category.assoc, L₀.fac, Category.id_comp]
        exact hπθ s
      · rw [Category.assoc, Category.id_comp]
        exact (congrArg (L₀.lift (Fan.mk _ π) ≫ ·) (hπθ s)).trans (L₀.fac _ ⟨s⟩)
  obtain ⟨π, ⟨L⟩, hπθ⟩ := hπ x
  exact ⟨L.ofIsoLimit (Cone.ext (asIso (homotopyHom (component θ θ₀ θ₁ x))).symm fun ⟨s⟩ =>
    ((congrArg (_ ≫ ·) (hπθ s).symm).trans (IsIso.inv_hom_id_assoc _ _)).symm)⟩

end InfinityCat

end
