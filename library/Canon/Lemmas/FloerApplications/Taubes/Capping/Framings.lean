/-
Framings of a linear map, carried to another one with the same kernel and cokernel.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockBorder
import Canon.Lemmas.FloerApplications.Taubes.Signs.Readings
import Canon.Lemmas.InstantonFloer.RelSignSubspace
import Canon.Lemmas.Supplements.DeterminantLine.ComparedOrientations

/-!
# Framings carried to a smaller space

Let linear maps `F` and `G` carry the unknowns and right-hand sides of the linear map `D'` to those
of `D`, and let solutions of `D` come from `D'` if their right-hand sides do.  Then framings of `D`
whose vectors come from `D'` are framings of `D'`, with the same relative signs.

## Main definition

* `FarFloer.Taubes.IsRestriction F G D' D`: the linear maps `F` and `G` carry `D'` to `D`.

## Main results

* `FarFloer.Taubes.IsRestriction.isFraming_transport`: framings.
* `FarFloer.Taubes.IsRestriction.relSign_transport`: relative signs.
* `FarFloer.Taubes.IsRestriction.exists_equiv_ray`: the framings of `D` are the orientations of the
  determinant line of `D'`.
-/

open FarFloer.Signs (carryBorder)
open Supplements.DeterminantLine
open Module (Ray)
open Set
open SingularInstanton (Border relSign relSign_eq_of_le relSign_negRow)

noncomputable section

namespace FarFloer.Taubes

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']

/-- The linear maps `F` and `G` carry `D'` to `D`, and solutions of `D` come from `D'` if their
right-hand sides do. -/
structure IsRestriction (F : U' →ₗ[ℝ] U) (G : T' →ₗ[ℝ] T) (D' : U' → T') (D : U → T)
    (U0' : Submodule ℝ U') (T0' : Submodule ℝ T') (U0 : Submodule ℝ U) (T0 : Submodule ℝ T) :
    Prop where
  injOn : InjOn F U0'
  injOn' : InjOn G T0'
  mapsTo : MapsTo F U0' U0
  mapsTo' : MapsTo G T0' T0
  comm {u : U'} : u ∈ U0' → D (F u) = G (D' u)
  mem {u : U'} {g : T'} : u ∈ U0' → g ∈ T0' → G (D' u) = G g → D' u ∈ T0'
  exists_eq {u : U} {g : T'} : u ∈ U0 → g ∈ T0' → D u = G g → ∃ v ∈ U0', F v = u

variable {F : U' →ₗ[ℝ] U} {G : T' →ₗ[ℝ] T} {D' : U' → T'} {D : U → T} {U0' : Submodule ℝ U'}
  {T0' : Submodule ℝ T'} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {b c : Border U T} {e : T → T'}

namespace IsRestriction

variable (h : IsRestriction F G D' D U0' T0' U0 T0)
include h

/-- A framing of `D` on the images of the spaces of `D'`. -/
private theorem isFraming_map (hb : b.IsFraming D U0 T0 Q0) (he : ∀ j, b.ψ j ∈ T0'.map G) :
    b.IsFraming D (U0'.map F) (T0'.map G) Q0 := by
  have hU : U0'.map F ≤ U0 := Submodule.map_le_iff_le_comap.2 h.mapsTo
  refine ⟨he, hb.2.1, fun u hu v hv => hb.2.2.1 u (hU hu) v (hU hv),
    fun a u hu => hb.2.2.2.1 a u (hU hu), fun w hw y => ?_⟩
  obtain ⟨x, ⟨hx, hx'⟩, h1⟩ :=
    hb.2.2.2.2 w (Submodule.map_le_iff_le_comap.2 h.mapsTo' hw) y
  refine ⟨x, ⟨?_, hx'⟩, fun z hz => h1 z ⟨hU hz.1, hz.2⟩⟩
  have h2 : D x.1 ∈ T0'.map G := by
    rw [eq_sub_of_add_eq (congrArg Prod.fst hx' : D x.1 + ∑ j, x.2 j • b.ψ j = w)]
    exact sub_mem hw (sum_mem fun j _ => Submodule.smul_mem _ _ (he j))
  obtain ⟨g, hg, hg'⟩ := h2
  exact h.exists_eq hx hg hg'.symm

private theorem isIdentification (Q0 : Set (U → ℝ)) :
    IsIdentification F G U0' T0' ((fun q u => q (F u)) '' Q0) (U0'.map F : Set U)
      (T0'.map G : Set T) Q0 :=
  ⟨h.injOn.bijOn_image, h.injOn'.bijOn_image, rfl⟩

private theorem comm_and (u : U') (hu : u ∈ U0') :
    D (F u) = G (D' u) ∧ (G (D' u) ∈ (T0'.map G : Set T) → D' u ∈ T0') :=
  ⟨h.comm hu, fun ⟨_, hg, hg'⟩ => h.mem hu hg hg'.symm⟩

omit h in
private theorem isReading_transport (he : ∀ j, e (b.ψ j) ∈ T0' ∧ G (e (b.ψ j)) = b.ψ j) :
    IsReading F G (carryBorder e F b) b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact ⟨Q, congrArg (Sigma.mk m) (congrArg (Sigma.mk n) (congrArg (·, _)
    (funext fun j => (he j).2.symm))), fun _ => rfl⟩

/-- **Framings whose vectors come from the restriction** frame it. -/
theorem isFraming_transport (hb : b.IsFraming D U0 T0 Q0)
    (he : ∀ j, e (b.ψ j) ∈ T0' ∧ G (e (b.ψ j)) = b.ψ j) :
    (carryBorder e F b).IsFraming D' U0' T0' ((fun q u => q (F u)) '' Q0) :=
  (isReading_transport he).isFraming (h.isIdentification Q0) h.comm_and (fun j => (he j).1)
    (h.isFraming_map hb fun j => ⟨_, he j⟩)

/-- **Relative signs** on the restriction. -/
theorem relSign_transport (hb : b.IsFraming D U0 T0 Q0)
    (he : ∀ j, e (b.ψ j) ∈ T0' ∧ G (e (b.ψ j)) = b.ψ j) (hc : c.IsFraming D U0 T0 Q0)
    (he' : ∀ j, e (c.ψ j) ∈ T0' ∧ G (e (c.ψ j)) = c.ψ j) :
    relSign D' U0' T0' ((fun q u => q (F u)) '' Q0) (carryBorder e F b) (carryBorder e F c) =
      relSign D U0 T0 Q0 b c := by
  have hb' := h.isFraming_map hb fun j => ⟨_, he j⟩
  have hc' := h.isFraming_map hc fun j => ⟨_, he' j⟩
  rw [← (isReading_transport he).relSign_eq (h.isIdentification Q0) h.comm_and
    (isReading_transport he') (h.isFraming_transport hb he) (h.isFraming_transport hc he') hb' hc']
  exact relSign_eq_of_le (Submodule.map_le_iff_le_comap.2 h.mapsTo)
    (Submodule.map_le_iff_le_comap.2 h.mapsTo') hb hb' hc hc'

/-- **The framings of `D` whose vectors come from the restriction `D'`**, up to relative sign one,
are the orientations of the determinant line of `D'`. -/
theorem exists_equiv_ray (hD' : IsLinearMap ℝ fun u : U0' => D' u) (hD : D 0 = 0)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) {K : Border U T → Prop}
    (hK : ∀ b, K b → b.IsFraming D U0 T0 Q0 ∧ ∀ j, e (b.ψ j) ∈ T0' ∧ G (e (b.ψ j)) = b.ψ j)
    (hb : K b) {i : Fin b.n} (hb' : K (b.negRow i)) :
    ∃ E : (Quot fun b c : {b // K b} => relSign D U0 T0 Q0 b.1 c.1 = 1) ≃ Ray ℝ (Line hD' T0'),
      ∀ b o, IsInducedBy (carryBorder e F b.1) o ↔ E (Quot.mk _ b) = o := by
  have hf (b : {b // K b}) := h.isFraming_transport (hK b b.2).1 (hK b b.2).2
  have hf' (b : {b // K b}) : (carryBorder e F b.1).IsFraming D' U0' T0' univ :=
    ⟨(hf b).1, fun _ => trivial, (hf b).2.2⟩
  choose ρ hρ using fun b => exists_isInducedBy (hD := hD') (hf' b)
  have h1 (b c : {b // K b}) (ε : ℤˣ) : ρ c = ε • ρ b ↔ relSign D U0 T0 Q0 b.1 c.1 = ε := by
    rw [← h.relSign_transport (hK b b.2).1 (hK b b.2).2 (hK c c.2).1 (hK c c.2).2,
      ← isInducedBy_smul_iff (hf b) (hf c) (hρ b)]
    exact ⟨fun h => h ▸ hρ c, fun h => (hρ c).unique (hf c) h⟩
  let E : (Quot fun b c : {b // K b} => relSign D U0 T0 Q0 b.1 c.1 = 1) → Ray ℝ (Line hD' T0') :=
    Quot.lift ρ fun b c h => by rw [(h1 b c 1).2 h, one_smul]
  refine ⟨.ofBijective E ⟨fun x y => ?_, fun o => ?_⟩, fun b o => ?_⟩
  · induction x using Quot.inductionOn
    induction y using Quot.inductionOn
    exact fun h => Quot.sound ((h1 _ _ 1).1 (by rw [one_smul]; exact h.symm))
  · obtain ⟨ε, hε, -⟩ := existsUnique_smul_eq (hf' ⟨b, hb⟩) (ρ ⟨b, hb⟩) o
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨.mk _ ⟨b, hb⟩, (one_smul _ _).symm.trans hε⟩
    · have h2 := (h1 ⟨_, hb'⟩ ⟨b, hb⟩ (-1)).2
        (relSign_negRow (hK b hb).1 hQ U0.zero_mem T0.zero_mem hD i)
      rw [h2, smul_smul, Int.units_mul_self, one_smul] at hε
      exact ⟨.mk _ ⟨_, hb'⟩, hε⟩
  · exact ⟨fun h => (hρ b).unique (hf b) h, fun h => h ▸ hρ b⟩

end IsRestriction

end FarFloer.Taubes
