/-
The Coxeter relations of the exchanges pass from tubes in space to every tube.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Carried
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Space
import Canon.Lemmas.Kirby.UnknotSurgeryGroup
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube

/-!
# The relations of the exchanges for every tube

The transports along an isotopy that carries one tube to another intertwine the braid cobordisms
and the cobordisms `⌣ ∘ ⌢`.  So the Coxeter relations of the exchanges of parallels pass from the
one tube to the other, and from the tubes in space to all tubes of the 3-sphere.

## Main results

* `StatementNotions.ExchangeRelations.of_carried`: the relations along an isotopy.
* `StatementNotions.exchangeRelations_of_space`: the relations from tubes in space.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna Lasagna.Shape

noncomputable section

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace StatementNotions

variable {m : ℕ} {L L' : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L} {T' : Knot.Tube L'}
  {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
  (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
  (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w))
  {c : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The maps of the cable of one tube, carried to that of the other. -/
def carriedMap (c : (Fin m → ℕ) × (Fin m → ℕ)) :
    (∀ d, Module.End R (A.space (cable T c) d)) ≃+* ∀ d, Module.End R (A.space (cable T' c) d) :=
  RingEquiv.piCongrRight fun d => (A.transport Ξ (preserves_of_isotopicRefl hi) _ _
    (isMappedTo_cable hT c) d).conjRingEquiv

variable {A}

/-- Diagrams with intertwined maps act by carried maps. -/
theorem eq_carriedMap {E : Diagram (fun _ : Unit => cable T c) (cable T c)}
    {E' : Diagram (fun _ : Unit => cable T' c) (cable T' c)}
    {f : ∀ d, Module.End R (A.space (cable T c) d)}
    {f' : ∀ d, Module.End R (A.space (cable T' c) d)}
    (hf : ActsBy A E f) (hf' : ActsBy A E' f')
    (h : A.totalMap E' ∘ₗ (A.cableTransport hi hT c).toLinearMap =
      (A.cableTransport hi hT c).toLinearMap ∘ₗ A.totalMap E) :
    f' = carriedMap A hi hT c f := by
  funext d
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (A.transport Ξ (preserves_of_isotopicRefl hi) _ _
    (isMappedTo_cable hT c) d).surjective v
  refine DirectSum.of_injective (β := fun p => A.space (cable T' c) p) d ?_
  have h1 := LinearMap.congr_fun h (DirectSum.of (fun p => A.space (cable T c) p) d v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, A.totalMap_of, hf, LinearEquiv.coe_coe,
    Theory.cableTransport, Theory.transportSum_of, Theory.transportSum_of, A.totalMap_of, hf'] at h1
  refine h1.trans (congrArg _ ?_)
  simp [carriedMap]

variable (A)

/-- The maps of `⌣ ∘ ⌢` are carried. -/
theorem IsCapCupMap.exists_carried {i : Fin m} {f' : ∀ d, Module.End R (A.space (cable T' c) d)}
    (h : IsCapCupMap A T' i f') : ∃ f, IsCapCupMap A T i f ∧ f' = carriedMap A hi hT c f := by
  obtain ⟨E', f', hE', hf'⟩ := h
  rename_i c
  obtain ⟨E, hE⟩ := exists_capCupDiagram T c i
  obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.degree_eq N d
  exact ⟨f, ⟨E, f, hE, hf⟩, eq_carriedMap hi hT hf hf'
    (IsCapCup.totalMap_comp_cableTransport A hi hT hE hE')⟩

/-- The maps of braids are carried. -/
theorem IsBraidMap.exists_carried {σ : CablePerm c}
    {g' : ∀ d, Module.End R (A.space (cable T' c) d)} (h : IsBraidMap A T' σ g') :
    ∃ g, IsBraidMap A T σ g ∧ g' = carriedMap A hi hT c g := by
  obtain ⟨b, E', rfl, hE', hg'⟩ := h
  obtain ⟨E, hE, hcomp⟩ := A.exists_isBraid_comp_transportSum hi hT hE'
  obtain ⟨g, hg⟩ := exists_actsBy A E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath N d
  exact ⟨g, ⟨b, E, rfl, hE, hg⟩, eq_carriedMap hi hT hg hg' hcomp⟩

include hi hT in
/-- **The relations of the exchanges are carried** from one tube to the other. -/
theorem ExchangeRelations.of_carried (h : ExchangeRelations A T) : ExchangeRelations A T' where
  mul_self hf := by
    obtain ⟨f, hf₀, rfl⟩ := hf.exists_carried A hi hT
    rw [← map_mul, h.mul_self hf₀, map_add]
  braid_comm a b ha hb hσ hσ' hf hg := by
    obtain ⟨f, hf₀, rfl⟩ := hf.exists_carried A hi hT
    obtain ⟨g, hg₀, rfl⟩ := hg.exists_carried A hi hT
    rw [← map_mul, ← map_mul, h.braid_comm a b ha hb hσ hσ' hf₀ hg₀]
  comm hij hf hg := by
    obtain ⟨f, hf₀, rfl⟩ := hf.exists_carried A hi hT
    obtain ⟨g, hg₀, rfl⟩ := hg.exists_carried A hi hT
    rw [← map_mul, ← map_mul, h.comm hij hf₀ hg₀]
  braid_fst a b hab hb hf hg := by
    obtain ⟨f, hf₀, rfl⟩ := hf.exists_carried A hi hT
    obtain ⟨g, hg₀, rfl⟩ := hg.exists_carried A hi hT
    have := congrArg (carriedMap A hi hT _) (h.braid_fst a b hab hb hf₀ hg₀)
    simpa only [map_mul, map_sub, map_one] using this
  braid_snd a b hab hb hf hg := by
    obtain ⟨f, hf₀, rfl⟩ := hf.exists_carried A hi hT
    obtain ⟨g, hg₀, rfl⟩ := hg.exists_carried A hi hT
    have := congrArg (carriedMap A hi hT _) (h.braid_snd a b hab hb hf₀ hg₀)
    simpa only [map_mul, map_sub, map_one] using this

/-- **The relations of the exchanges for every tube** follow from those for the tubes in space. -/
theorem exchangeRelations_of_space
    (h : ∀ (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T₀ : Knot.Tube L₀),
      ExchangeRelations A T₀.toSphere) (T : Knot.Tube L) : ExchangeRelations A T := by
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨ε, ⟨L', T', Ξ, hΞ, hmod, hT⟩, T₀, hT₀⟩ :=
    (hev.and (CableBraid.Winding.eventually_exists_spaceTube hgen hW)).exists
  refine ExchangeRelations.of_carried A hΞ.symm (T := T₀.toSphere) (fun j t w hw => ?_) (h _ T₀)
  have e : T₀.toSphere j (t, w) = Ξ (T j (t, w)) := by
    rw [hT j t w hw, hmod.2]
    exact congrArg Knot.stereoInv (hT₀ j (t, w))
  rw [e, Ξ.symm_apply_apply]

end StatementNotions

end
