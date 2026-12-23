import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowProducts

/-!
# Families into the values of corepresented functors

Let transformations `α s` lead from `g₀` to functors `g s`, let `η₀ : c ⟶ g₀ r` and
`η s : c ⟶ g s (x s)` be universal arrows, and let edges `l s : x s ⟶ r` carry the `η s` to the
composites of `η₀` with the transformations.  Then families of arrows out of `r` into `z` are
tuples of families out of the `x s` exactly when families of arrows out of `c` into `g₀ z` are
tuples of families into the `g s z`.

See more: Lurie, *Higher topos theory*, proof of Proposition 5.5.8.10.

## Main results

* `InfinityCat.bijective_constCls_comp_iff`
* `InfinityCat.exists_edge_carrying`: such edges exist.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits

noncomputable section

namespace InfinityCat

open MapEdge (component)

variable {B S : SSet.{u}} [Quasicategory B] [Quasicategory S]

omit [Quasicategory B] in
/-- The classes of the families of arrows exhaust the morphisms of constant maps. -/
theorem exists_mapSpaceCls_eq {D : SSet.{u}} [Quasicategory D] {M : SSet.{u}} {x y : D _⦋0⦌}
    (w : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom M D))
      (MapEdge.mapVertex (SSet.const x)) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const y))) :
    ∃ ψ : M ⟶ SSet.mapSpace D x y, MapSpace.cls ψ = w := by
  obtain ⟨h, h₀, h₁, rfl⟩ := MapEdge.exists_cls_eq w
  obtain ⟨ψ, rfl⟩ := MapSpace.exists_family_eq h h₀ h₁
  exact ⟨ψ, rfl⟩

omit [Quasicategory B] in
/-- A transformation is natural on families of arrows. -/
theorem constCls_component_comp_imageCls {g₀ g₁ : B ⟶ S} (α : B ⊗ Δ[1] ⟶ S)
    (α₀ : ι₀ ≫ α = g₀) (α₁ : ι₁ ≫ α = g₁) {M : SSet.{u}} {d z : B _⦋0⦌}
    (ψ : M ⟶ SSet.mapSpace B d z) :
    constCls M (component α α₀ α₁ d) ≫ imageCls g₁ ψ =
      imageCls g₀ ψ ≫ constCls M (component α α₀ α₁ z) := by
  have hc : ∀ t : B _⦋0⦌, (SSet.const t : M ⟶ B) ▷ Δ[1] ≫ α =
      constEdge M (component α α₀ α₁ t) := fun t => by
    rw [constEdge]
    change _ = snd M Δ[1] ≫ SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ α))
    rw [Equiv.symm_apply_apply, ← Category.assoc]
    refine congrArg (· ≫ α) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp
  let φ : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ S := MapSpace.family ψ ▷ Δ[1] ≫ α
  refine (MapEdge.cls_square φ (MapSpace.family ψ ≫ g₀) (constEdge M (component α α₀ α₁ z))
    (constEdge M (component α α₀ α₁ d)) (MapSpace.family ψ ≫ g₁)
    _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_).symm
  · rw [ι₀_comp_assoc, α₀]
  · rw [← comp_whiskerRight_assoc, MapSpace.ι₁_family, hc]
  · rw [← comp_whiskerRight_assoc, MapSpace.ι₀_family, hc]
  · rw [ι₁_comp_assoc, α₁]

variable {I : Type v} {g₀ : B ⟶ S} {g : I → (B ⟶ S)} (α : I → (B ⊗ Δ[1] ⟶ S))
  (α₀ : ∀ s, ι₀ ≫ α s = g₀) (α₁ : ∀ s, ι₁ ≫ α s = g s) {c : S _⦋0⦌} {r : B _⦋0⦌}
  {x : I → B _⦋0⦌}

/-- Edges that carry universal arrows to the composites of one with the transformations exist. -/
theorem exists_edge_carrying (η₀ : SSet.Edge c (g₀.app _ r))
    {η : ∀ s, SSet.Edge c ((g s).app _ (x s))} (hη : ∀ s, IsUniversalArrow (g s) (η s)) :
    ∃ l : ∀ s, SSet.Edge (x s) r, ∀ (s : I) (M : SSet.{u}),
      edgeCls (η s) M ≫ constCls M ((l s).map (g s)) =
        edgeCls η₀ M ≫ constCls M (component (α s) (α₀ s) (α₁ s) r) := by
  have key : ∀ s, ∃ l : SSet.Edge (x s) r, ∀ M : SSet.{u},
      edgeCls (η s) M ≫ constCls M (l.map (g s)) =
        edgeCls η₀ M ≫ constCls M (component (α s) (α₀ s) (α₁ s) r) := fun s => by
    obtain ⟨q, hq⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk η₀.toTruncated ≫
      Truncated.HomotopyCategory.homMk (component (α s) (α₀ s) (α₁ s) r).toTruncated)
    obtain ⟨c₀⟩ := (TwoCells.nonempty_compStruct_iff η₀ (component (α s) (α₀ s) (α₁ s) r) q).2 hq.symm
    obtain ⟨l, ⟨c₁⟩⟩ := (hη s).exists_compStruct q
    exact ⟨l, fun M => (edgeCls_comp c₁).trans (edgeCls_comp c₀).symm⟩
  choose l hl using key
  exact ⟨l, hl⟩

/-- Families out of `r` are tuples of families out of the `x s` exactly when families into
`g₀ z` are tuples of families into the `g s z`. -/
theorem bijective_constCls_comp_iff {η₀ : SSet.Edge c (g₀.app _ r)}
    (hη₀ : IsUniversalArrow g₀ η₀) {η : ∀ s, SSet.Edge c ((g s).app _ (x s))}
    (hη : ∀ s, IsUniversalArrow (g s) (η s)) {l : ∀ s, SSet.Edge (x s) r}
    (hl : ∀ (s : I) (M : SSet.{u}), edgeCls (η s) M ≫ constCls M ((l s).map (g s)) =
      edgeCls η₀ M ≫ constCls M (component (α s) (α₀ s) (α₁ s) r)) (M : SSet.{u}) (z : B _⦋0⦌) :
    (Function.Bijective fun (m : Truncated.HomotopyCategory.mk
          (V := (truncation 2).obj (SimplicialCategory.sHom M B))
          (MapEdge.mapVertex (SSet.const r)) ⟶
        Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z))) (s : I) =>
        constCls M (l s) ≫ m) ↔
      Function.Bijective fun (w : Truncated.HomotopyCategory.mk
          (V := (truncation 2).obj (SimplicialCategory.sHom M S))
          (MapEdge.mapVertex (SSet.const c)) ⟶
        Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const (g₀.app _ z)))) (s : I) =>
        w ≫ constCls M (component (α s) (α₀ s) (α₁ s) z) := by
  choose rep hrep using fun (d : B _⦋0⦌) (m : Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj (SimplicialCategory.sHom M B))
      (MapEdge.mapVertex (SSet.const d)) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const z))) => exists_mapSpaceCls_eq m
  have hbij : ∀ {G : B ⟶ S} {d : B _⦋0⦌} {e : SSet.Edge c (G.app _ d)}, IsUniversalArrow G e →
      Function.Bijective fun m => edgeCls e M ≫ imageCls G (rep d m) := fun {G d e} he => by
    refine ⟨fun m m' h => ?_, fun w => ?_⟩
    · rw [← hrep d m, ← hrep d m']
      exact ((he.exists_transport M z).1 _ _).1 h
    · obtain ⟨ψ, hψ⟩ := (he.exists_transport M z).2 w
      refine ⟨MapSpace.cls ψ, Eq.trans ?_ hψ⟩
      exact ((he.exists_transport M z).1 _ _).2 (hrep d _)
  have hsq : (fun (w : Truncated.HomotopyCategory.mk
          (V := (truncation 2).obj (SimplicialCategory.sHom M S))
          (MapEdge.mapVertex (SSet.const c)) ⟶
        Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const (g₀.app _ z)))) (s : I) =>
        w ≫ constCls M (component (α s) (α₀ s) (α₁ s) z)) ∘
        (fun m => edgeCls η₀ M ≫ imageCls g₀ (rep r m)) =
      (fun (v : ∀ s, _) (s : I) => edgeCls (η s) M ≫ imageCls (g s) (rep (x s) (v s))) ∘
        fun m s => constCls M (l s) ≫ m := by
    funext m s
    have himg := imageCls_comp (g s) (l s) (ψ := rep r m) (χ := rep (x s) (constCls M (l s) ≫ m))
      (by rw [hrep, hrep]; rfl)
    change (edgeCls η₀ M ≫ imageCls g₀ (rep r m)) ≫ _ = edgeCls (η s) M ≫ imageCls (g s) _
    rw [← himg, Category.assoc, ← constCls_component_comp_imageCls, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ _) (hl s M).symm
  have hT : Function.Bijective fun (v : ∀ s, _) (s : I) =>
      edgeCls (η s) M ≫ imageCls (g s) (rep (x s) (v s)) :=
    Function.Bijective.piMap fun s => hbij (hη s)
  rw [← hT.of_comp_iff' (fun m s => constCls M (l s) ≫ m), ← hsq,
    Function.Bijective.of_comp_iff _ (hbij hη₀)]

omit [Quasicategory B] in
/-- The degenerate edge is a universal arrow to the identity. -/
theorem isUniversalArrow_id (c : S _⦋0⦌) :
    IsUniversalArrow (𝟙 S) (d := c) (SSet.Edge.id c) := fun y => by
  refine ⟨𝟙 _, (isComparisonMap_iff _).2 ?_, (InfinityCat.MapSpace.isHomotopyEquivalence_iff _).2
    ⟨𝟙 _, by rw [Category.comp_id], by rw [Category.comp_id]⟩⟩
  refine (congrArg (· ≫ _) (edgeCls_id _)).trans ((Category.id_comp _).trans ?_)
  simp only [imageCls, Category.comp_id]
  rfl

end InfinityCat

end
