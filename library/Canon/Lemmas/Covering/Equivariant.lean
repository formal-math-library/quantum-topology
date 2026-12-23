/-
Equivariant maps between quotient covering maps.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions

/-!
# Equivariant maps between quotient covering maps

Lemmas on Mathlib's `IsQuotientCoveringMap`: the acting group may be replaced along an
isomorphism; a finite group acting freely on a Hausdorff space gives a quotient covering map;
the first projection of a product with a discrete group is one; and an equivariant map over the
base between two quotient covering maps for the same group is a bijection, and a homeomorphism
when it is continuous.
-/

open Topology

namespace IsQuotientCoveringMap

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X} {G : Type*} [Group G] [MulAction G E] [MulAction G E']

/-- A quotient covering map for a group `G` is one for any group `H` isomorphic to `G`, acting
through the isomorphism. -/
theorem comp_mulEquiv (hp : IsQuotientCoveringMap p G) {H : Type*} [Group H] (ψ : H ≃* G) :
    @IsQuotientCoveringMap E X _ _ p H _ (MulAction.compHom E ψ.toMonoidHom) := by
  let _ : MulAction H E := MulAction.compHom E ψ.toMonoidHom
  have hsmul : ∀ (h : H) (e : E), h • e = ψ h • e := fun _ _ => rfl
  refine
    { toIsQuotientMap := hp.toIsQuotientMap
      continuous_const_smul := fun h => by
        simpa only [hsmul] using hp.toContinuousConstSMul.continuous_const_smul (ψ h)
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
        rw [hp.apply_eq_iff_mem_orbit]
        constructor
        · rintro ⟨g, rfl⟩
          exact ⟨ψ.symm g, by simp [hsmul]⟩
        · rintro ⟨h, rfl⟩
          exact ⟨ψ h, rfl⟩
      disjoint := fun e => by
        obtain ⟨U, hU, hdisj⟩ := hp.disjoint e
        refine ⟨U, hU, fun h hh => ?_⟩
        have := hdisj (ψ h) (by simpa only [hsmul] using hh)
        exact ψ.injective (by simpa using this) }

/-- A finite group acting freely and continuously on a Hausdorff space, together with a quotient
map whose fibres are the orbits, is a quotient covering map. -/
theorem of_free_finite [Finite G] [T2Space E] [ContinuousConstSMul G E]
    (hq : IsQuotientMap p) (horbit : ∀ {e₁ e₂ : E}, p e₁ = p e₂ ↔ e₁ ∈ MulAction.orbit G e₂)
    (hfree : ∀ (g : G) (e : E), g • e = e → g = 1) : IsQuotientCoveringMap p G where
  __ := hq
  apply_eq_iff_mem_orbit := horbit
  disjoint e := by
    have hN : ∀ g : G, ∃ N ∈ 𝓝 e, g ≠ 1 → ∀ x ∈ N, g • x ∉ N := by
      intro g
      by_cases hg : g = 1
      · exact ⟨Set.univ, Filter.univ_mem, fun h => absurd hg h⟩
      · obtain ⟨V, W, hV, hW, hVW⟩ :=
          t2_separation_nhds fun h : e = g • e => hg (hfree g e h.symm)
        refine ⟨V ∩ (g • ·) ⁻¹' W, Filter.inter_mem hV
          ((continuous_const_smul g).continuousAt.preimage_mem_nhds hW), fun _ x hx hgx => ?_⟩
        exact Set.disjoint_left.mp hVW hgx.1 hx.2
    choose N hN hN' using hN
    refine ⟨⋂ g, N g, Filter.iInter_mem.mpr hN, fun g hg => ?_⟩
    by_contra hg1
    obtain ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := hg
    exact hN' g hg1 u (Set.mem_iInter.mp hu g) (Set.mem_iInter.mp hgu g)

/-- The action of the group of a quotient covering map is free. -/
theorem eq_one_of_smul_eq (hp : IsQuotientCoveringMap p G) {g : G} {e : E} (h : g • e = e) :
    g = 1 :=
  isCancelSMul_iff_eq_one_of_smul_eq.mp hp.isCancelSMul g e h

/-- A map between the total spaces of two quotient covering maps for the same group, which
commutes with the group and with the projections, is a bijection. -/
theorem bijective_of_equivariant (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) {φ : E → E'} (hφG : ∀ (g : G) (e : E), φ (g • e) = g • φ e)
    (hφp : ∀ e : E, p' (φ e) = p e) : Function.Bijective φ := by
  constructor
  · intro e₁ e₂ h
    have h12 : p e₁ = p e₂ := by rw [← hφp e₁, ← hφp e₂, h]
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp h12
    have hg : g = 1 := hp'.eq_one_of_smul_eq (e := φ e₂) (by rw [← hφG, h])
    subst hg
    exact one_smul G e₂
  · intro e'
    obtain ⟨e, he⟩ := hp.surjective (p' e')
    obtain ⟨g, hg⟩ := hp'.apply_eq_iff_mem_orbit.mp (show p' e' = p' (φ e) by rw [hφp, he])
    exact ⟨g • e, by rw [hφG]; exact hg⟩

/-- A continuous map between the total spaces of two quotient covering maps for the same group,
which commutes with the group and with the projections, is a homeomorphism. -/
theorem isHomeomorph_of_equivariant (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G) {φ : E → E'} (hφ : Continuous φ)
    (hφG : ∀ (g : G) (e : E), φ (g • e) = g • φ e) (hφp : ∀ e : E, p' (φ e) = p e) :
    IsHomeomorph φ := by
  have hcomp : p' ∘ φ = p := funext hφp
  have hloc : IsLocalHomeomorph φ :=
    IsLocalHomeomorph.of_comp (hcomp ▸ hp.isCoveringMap.isLocalHomeomorph)
      hp'.isCoveringMap.isLocalHomeomorph hφ
  exact ⟨hφ, hloc.isOpenMap, hp.bijective_of_equivariant hp' hφG hφp⟩

/-- The right action of a monoid `G` on a product `X × G` by multiplication on the second
factor: `op g • (x, h) = (x, h * g)`. -/
@[reducible]
def prodRightMulAction (X G : Type*) [Monoid G] : MulAction Gᵐᵒᵖ (X × G) where
  smul g p := (p.1, p.2 * g.unop)
  one_smul p := Prod.ext rfl (mul_one p.2)
  mul_smul g h p := Prod.ext rfl (by
    change p.2 * (g * h).unop = p.2 * h.unop * g.unop
    rw [MulOpposite.unop_mul, mul_assoc])

/-- The first projection of `X × G`, the group `G` carrying the discrete topology, is the
quotient covering map for the right action of `G` on the second factor. -/
theorem fst_prodRightMulAction (X G : Type*) [TopologicalSpace X] [Group G] :
    @IsQuotientCoveringMap (X × G) X (@instTopologicalSpaceProd X G _ ⊥) _ Prod.fst Gᵐᵒᵖ _
      (prodRightMulAction X G) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let _ := prodRightMulAction X G
  have hsmul : ∀ (g : Gᵐᵒᵖ) (p : X × G), g • p = (p.1, p.2 * g.unop) := fun _ _ => rfl
  refine ⟨isOpenMap_fst.isQuotientMap continuous_fst Prod.fst_surjective, ⟨fun g => ?_⟩, ?_, ?_⟩
  · exact continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := fun h : G => h * g.unop)).comp continuous_snd)
  · intro e₁ e₂
    constructor
    · intro h
      refine ⟨MulOpposite.op (e₂.2⁻¹ * e₁.2), ?_⟩
      change (MulOpposite.op (e₂.2⁻¹ * e₁.2) : Gᵐᵒᵖ) • e₂ = e₁
      rw [hsmul]
      exact Prod.ext h.symm (by simp)
    · rintro ⟨g, rfl⟩
      rfl
  · intro e
    refine ⟨Prod.snd ⁻¹' {e.2}, ((isOpen_discrete _).preimage continuous_snd).mem_nhds rfl, ?_⟩
    rintro g ⟨_, ⟨p, hp, rfl⟩, hgp⟩
    have h1 : p.2 = e.2 := hp
    have h2 : p.2 * g.unop = e.2 := hgp
    rw [← h1] at h2
    exact MulOpposite.unop_injective (mul_eq_left.mp h2)

end IsQuotientCoveringMap
