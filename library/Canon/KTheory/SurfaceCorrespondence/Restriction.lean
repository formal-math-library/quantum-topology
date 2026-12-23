/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.SurfaceCorrespondence.Connection
import Canon.KTheory.TwistingPower.Power

/-!
# The correspondence of flat connections of a surface

The first outgoing holonomy of a flat connection of a surface is determined by the relation of the
surface, so restriction to the boundary makes the flat connections of
`Canon.KTheory.SurfaceCorrespondence.Connection` a correspondence between those of the incoming and
those of the outgoing circles.

## Main definitions

* `KTheory.ConjugationTwisting.SurfaceConnection.inHom`: the restriction of gauge transformations to
  the incoming circles.
* `KTheory.ConjugationTwisting.SurfaceConnection.inMap`: the restriction to the incoming circles.
* `KTheory.ConjugationTwisting.SurfaceConnection.outMap`: the restriction to the outgoing circles.
-/

noncomputable section

namespace KTheory.ConjugationTwisting.SurfaceConnection

section holonomy

variable {G : Type*} [Group G] {g p m : ℕ}

instance [TopologicalSpace G] [CompactSpace G] : CompactSpace (Conjugation G) :=
  inferInstanceAs (CompactSpace G)

instance [TopologicalSpace G] [T2Space G] : T2Space (SurfaceConnection G g p m) :=
  inferInstanceAs (T2Space ((SurfaceSlot g p m → G) × (Fin m → G)))

/-- The holonomy of the first outgoing circle `d₀`, fixed by the relation
`∏ [a_i, b_i] · ∏ c_j⁻¹ · d₀ · ∏ δ_k d_k δ_k⁻¹ = 1`. -/
def headHolonomy (x : SurfaceConnection G g p m) : G :=
  ((List.ofFn fun i : Fin g =>
      x.transport (.inl (.inl i)) * x.transport (.inl (.inr i)) *
        (x.transport (.inl (.inl i)))⁻¹ * (x.transport (.inl (.inr i)))⁻¹).prod *
    (List.ofFn fun j : Fin p => (x.transport (.inr (.inl j)))⁻¹).prod)⁻¹ *
  ((List.ofFn fun k : Fin m => x.transport (.inr (.inr k)) * x.tailHolonomy k *
      (x.transport (.inr (.inr k)))⁻¹).prod)⁻¹

/-- The relation of the surface. -/
theorem relation (x : SurfaceConnection G g p m) :
    (List.ofFn fun i : Fin g =>
        x.transport (.inl (.inl i)) * x.transport (.inl (.inr i)) *
          (x.transport (.inl (.inl i)))⁻¹ * (x.transport (.inl (.inr i)))⁻¹).prod *
      (List.ofFn fun j : Fin p => (x.transport (.inr (.inl j)))⁻¹).prod * x.headHolonomy *
      (List.ofFn fun k : Fin m => x.transport (.inr (.inr k)) * x.tailHolonomy k *
        (x.transport (.inr (.inr k)))⁻¹).prod = 1 := by
  rw [headHolonomy]
  group

/-- The gauge transformation at the base point conjugates the first holonomy. -/
theorem headHolonomy_smul (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m) :
    (u • x).headHolonomy = u 0 * x.headHolonomy * (u 0)⁻¹ := by
  have ht : ∀ s, (u • x).transport s = u 0 * x.transport s * (u (slotEnd s))⁻¹ := fun _ => rfl
  have hd : ∀ k, (u • x).tailHolonomy k = u k.succ * x.tailHolonomy k * (u k.succ)⁻¹ := fun _ => rfl
  change _ = MulAut.conj (u 0) x.headHolonomy
  simp only [headHolonomy, map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def, ht,
    hd, MulAut.conj_apply, slotEnd, Sum.elim_inl, Sum.elim_inr]
  congr 4
  funext k
  group

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Continuity of the first outgoing holonomy. -/
theorem continuous_headHolonomy :
    Continuous (headHolonomy : SurfaceConnection G g p m → G) := by
  have ht : ∀ s, Continuous fun x : SurfaceConnection G g p m => x.transport s := fun s =>
    (continuous_apply s).comp continuous_fst
  have hd : ∀ k, Continuous fun x : SurfaceConnection G g p m => x.tailHolonomy k := fun k =>
    (continuous_apply k).comp continuous_snd
  unfold headHolonomy
  simp only [List.ofFn_eq_map]
  refine (((continuous_list_prod _ fun i _ => ?_).mul
    (continuous_list_prod _ fun j _ => ?_)).inv).mul
    (continuous_list_prod _ fun k _ => ?_).inv <;> fun_prop

end holonomy

variable (G : Type*) [Group G] [TopologicalSpace G]

variable (p m : ℕ) in
/-- **The restriction of gauge transformations to the incoming circles.**  Those of
`SurfaceConnection` are given at the base points of the outgoing circles, those of the incoming
circles being used up: the incoming circles are transported to the first base point, whose value
acts on each of them. With a base point inside the surface and one on every circle, as in the
source, restriction is the projection to the incoming circles; the parallel transports to these
circles carry it to `inHom`, naturally in the gauge transformations
(`QuantisationTheory.SurfacePresentation.BasedConnection.exists_inMap_reduce`).

See more: teleman-five-lectures-tft p.11
Convention: as in `SurfaceConnection` the transports to the incoming circles are gauged to one, and a gauge transformation that keeps them so has at every incoming circle its value at the first base point; with free transports the restriction is the projection to the incoming circles. -/
abbrev inHom : (Fin (m + 1) → G) →ₜ* (Fin p → G) :=
  powerHom G fun _ => 0

variable [IsTopologicalGroup G] (g p m : ℕ)

/-- **The restriction `π₋` to the incoming circles** of the flat connections of a surface of genus
`g` with `p` incoming and `m + 1` outgoing circles: a connection goes to its holonomies around
them. For connections with a base point inside the surface and one on every circle, as in the
source, this is their restriction to the incoming circles, up to a natural gauge transformation
there (`QuantisationTheory.SurfacePresentation.BasedConnection.exists_inMap_reduce`). On an actual
surface, all components together, the values are the parallel transports around its incoming
circles, along fixed paths from the base points
(`KTheory.ConjugationTwisting.SurfaceType.exists_parallelTransport`).

See more: teleman-five-lectures-tft p.11
Convention: it is a map to `(G/G)^p` over the restriction `inHom` of gauge transformations. -/
def inMap : EquivariantMap (Fin (m + 1) → G) (SurfaceConnection G g p m)
    (Along (inHom G p m) (Fin p → Conjugation G)) :=
  ⟨⟨fun x j => Conjugation.mk (x.transport (.inr (.inl j))),
    continuous_pi fun _ => (continuous_apply _).comp continuous_fst⟩, fun _ _ => rfl⟩

/-- **The restriction `π₊` to the outgoing circles** of the flat connections of a surface of genus
`g` with `p` incoming and `m + 1` outgoing circles: a connection goes to its holonomies around
them, the first of which is determined by the relation of the surface. For connections with a base
point inside the surface and one on every circle, as in the source, these are exactly their
holonomies around the outgoing circles
(`QuantisationTheory.SurfacePresentation.BasedConnection.outMap_reduce`). On an actual surface, all
components together, the values are the parallel transports around its outgoing circles
(`KTheory.ConjugationTwisting.SurfaceType.exists_parallelTransport`).

See more: teleman-five-lectures-tft p.11 -/
def outMap : EquivariantMap (Fin (m + 1) → G) (SurfaceConnection G g p m)
    (Fin (m + 1) → Conjugation G) :=
  ⟨⟨fun x => Fin.cons (Conjugation.mk x.headHolonomy) fun k => Conjugation.mk (x.tailHolonomy k),
    Continuous.finCons (continuous_headHolonomy (G := G)) continuous_snd⟩,
    fun u x => funext fun i => by
      induction i using Fin.cases with
      | zero => exact congrArg Conjugation.mk (headHolonomy_smul u x)
      | succ k => rfl⟩

end KTheory.ConjugationTwisting.SurfaceConnection

end
