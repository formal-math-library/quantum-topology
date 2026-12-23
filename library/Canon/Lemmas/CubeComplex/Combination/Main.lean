/-
Combination by exact covers.
-/
import Canon.Lemmas.CubeComplex.Combination.Cores
import Canon.Lemmas.CubeComplex.Combination.Nodes

/-!
# Combination by exact covers

In a word-hyperbolic group acting properly and cofinitely on a median graph, a convex cocompact
subgroup splitting over an acylindrical tree with convex cocompact edge stabilisers has separable
quasiconvex subgroups when its node stabilisers do. The nodes see common cores on their edges,
so exact covers of these cores give compatible families.

## Main results

* `CubeComplex.Agol.hasCombinations_of_exactCovers`
-/

open MulAction CubeComplex.HalfspaceSystem

universe u

namespace CubeComplex.Agol

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}
  [Finite (orbitRel.Quotient G V)]

/-- **Combination.** Given exact covers of core families, having separable quasiconvex subgroups
admits combinations. -/
theorem hasCombinations_of_exactCovers
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hG : Group.IsWordHyperbolic G)
    (hexact : ∀ {G' V' P' α' : Type u} [Group G'] [MulAction G' V'] [MulAction G' P']
      [MulAction G' α'] {X' : HalfspaceSystem V' P'} {C' : α' → Set V'},
      ExactCover.IsCoreFamily G' X' C' → ExactCover.HasExactCovers (G := G') X' C') :
    HasCombinations X (fun H : Subgroup G => Group.HasSeparableQuasiconvexSubgroups H) := by
  refine hasCombinations_of_compatible hstep hnext hstab hG
    fun H hH α _ T _ hadj _ hquot hloc hnode hedge hacyl D hD hDi => ?_
  have : Nonempty V := ⟨hH.choose_spec.1.some⟩
  have := hquot
  obtain ⟨Y, C, hYh, hY, hCh, hC⟩ :=
    exists_cores hstep hnext H hadj hloc (fun a => (hnode a).2) hedge
  have hmem : ∀ {a : α} {x : H}, (x : G) ∈ stabilizerIn H a → x ∈ stabilizer H a :=
    fun {a x} ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy
  refine ExactCover.exists_compatible_of_cores (G := H) (X := X) (T := T) (Y := Y) (C := C)
    (fun h _ _ _ hs => hstep (h : G) hs) hnext
    (fun v => ((hstab v).preimage Subtype.val_injective.injOn).subset fun h hh => hh)
    hadj hloc hYh (fun a b hab => ?_) hCh (fun a => ?_)
    (fun a => Group.IsWordHyperbolic.of_mulEquiv (stabilizerInEquiv H a).symm
      ((hnode a).2.isWordHyperbolic hstep hnext hstab hG))
    (fun a => (hnode a).1.of_mulEquiv ((hnode a).2.isWordHyperbolic hstep hnext hstab hG)
      (stabilizerInEquiv H a).symm)
    (fun a b c hab hac hbc => ?_) hexact hD hDi
  · obtain ⟨h₁, h₂, h₃, h₄, F, hF, hcov⟩ := hY a b hab
    refine ⟨h₁, h₂, h₃, h₄, F, hF, fun v hv => ?_⟩
    obtain ⟨g, ⟨⟨x, hx, rfl⟩, hxb⟩, hgv⟩ := hcov v hv
    exact ⟨x, ⟨hx, hmem hxb⟩, hgv⟩
  · obtain ⟨h₁, h₂, F, hF, hcov⟩ := hC a
    refine ⟨h₁, h₂, F, hF, fun v hv => ?_⟩
    obtain ⟨g, ⟨x, hx, rfl⟩, hgv⟩ := hcov v hv
    exact ⟨x, hx, hgv⟩
  · refine Set.Finite.of_finite_image ((hacyl a b c hab hac hbc).subset ?_)
      H.subtype_injective.injOn
    rintro _ ⟨x, ⟨⟨ha, hb⟩, hc⟩, rfl⟩
    exact ⟨⟨⟨x, ha, rfl⟩, x, hb, rfl⟩, x, hc, rfl⟩

end CubeComplex.Agol
