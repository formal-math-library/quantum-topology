/-
The bound for two like parallels from the two saddles at a crossing.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Operators
import Canon.Lasagna.SphereProduct.Proofs.CapCup.DotPassage
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FiniteDimension
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LikeDots
import Canon.Lemmas.StatementNotions.StrandExchange.LikeBound

/-!
# Two like parallels and two saddles

A saddle joins two like parallels, and its map does not see their exchange.  A second saddle joins
the two parallels, one of them reversed, out of a circle that bounds a disc apart from the others.
If the kernel of the first map lies, after the reversal, in the image of the second one, the part of
the homology on which the exchange is `-1` is no bigger than the homology of the circle and the
others modulo the dot on the circle.

## Main results

* `StatementNotions.strandDot_eq_dotMap`: the dot on a strand by any dotted cylinder.
* `StatementNotions.finrank_eigenspace_permMap_le`: the bound.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Module
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ}

/-- **The dot on a strand** of a cable is the map of every cylinder over the cable dotted over the
strand. -/
theorem strandDot_eq_dotMap {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {l : (Fin m → ℕ) × (Fin m → ℕ)}
    (hI : A.IgnoresFraming (cable T l)) (a : Strand l) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {C : Diagram (fun _ : Unit => cable T l) (cable T l)}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
    (hc : C.surface.carrier = (cable T l).cone r)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T l) (cable T l)}
    (hF : C.IsDottedOn F)
    (h0 : ∃ t : ℝ, 0 < t ∧ ∃ u, (F.ball none).toFun 0 = t • (T a.1 (u, a.point) : E4))
    {p : ℤ × ℤ} (x : A.space roundUnknot p) : A.strandDot T a x = A.dotMap F x := by
  obtain ⟨I, hIb, hS, hI', ⟨ρ, hρ, t, ht⟩, -⟩ := (Shape.exists_strandDotting T a).choose_spec
  have hcar := (Shape.isPlaced_cable T l).carrier_eq
  have hcone : I.surface.carrier = (cable T l).cone (1 / 2) := by
    ext y
    rw [hS.carrier_eq, Shape.mem_carrier_strands]
    constructor
    · rintro ⟨b, ρ, hρ, t, rfl⟩
      exact ⟨_, hcar ▸ ⟨b, t, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨q, hq, ρ, hρ, rfl⟩
      rw [hcar] at hq
      obtain ⟨b, t, rfl⟩ := hq
      exact ⟨b, ρ, hρ, t, rfl⟩
  obtain ⟨s, hs, u, hu⟩ := h0
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine dotMap_eq_of_cylinders A hI h2 hr (fun q _ => hIb q) hb hcone hc hI' hF
    (W := range fun u : ℝ => T a.1 (u, a.point)) ?_ ?_ ⟨ρ, h2.1.trans hρ.1, _, ⟨t, rfl⟩, ht⟩
      ⟨s, hs, _, ⟨u, rfl⟩, hu⟩ x
  · exact isPreconnected_range ((T.contMDiff a.1).continuous.comp (by fun_prop))
  · rintro _ ⟨u, rfl⟩
    exact hcar ▸ ⟨a, u, rfl⟩

/-- **The bound for two like parallels from two saddles.**  Let `E₁` be a diagram out of the cable
whose map does not see the exchange of the two like strands `a` and `b`, let `Θ` be an isomorphism
to the homology of a link `K'` that carries the dot on `a` to a multiple of a dot on `K'`, and let
the kernel of the map of `E₁` lie, after `Θ`, in the image of that of a diagram `E₂` out of the link
`Z`.  If the surface of `E₂` joins the dotted point of `K'` to a component of `Z`, the part of the
homology on which the exchange is `-1` is no bigger than the homology of `Z` modulo the dot on this
component. -/
theorem finrank_eigenspace_permMap_le {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    {L : Knot.Link (𝓡 3) E3 m} {T : Knot.Tube L} {l : (Fin m → ℕ) × (Fin m → ℕ)}
    (hfac : ∀ l, A.FactorsThroughSymmetricGroups T.toSphere l) {a b : Strand l}
    (hab : a ≠ b) (h₁ : a.1 = b.1) (hd : a.direction = b.direction)
    {π : CablePerm l} (hπ : ∀ c, π.onStrands c = Equiv.swap a b c)
    {J : SphereLink} {E₁ : Diagram (fun _ : Unit => cable T.toSphere l) J}
    (hE₁ : ∀ v, A.totalMap E₁ (A.permMap (hfac l) π v) = A.totalMap E₁ v) {K' : SphereLink}
    (Θ : (⨁ p, A.space (cable T.toSphere l) p) ≃ₗ[k] ⨁ p, A.space K' p)
    {s' : ℝ} (hs' : s' ∈ Ioo (0 : ℝ) 1) {C' : Diagram (fun _ : Unit => K') K'}
    (hbC' : ∀ p ∈ closedBall (0 : E4) 1, (C'.ball ()).toFun p = s' • p)
    (hcC' : C'.surface.carrier = K'.cone s')
    {F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'}
    (hF' : C'.IsDottedOn F') {q' : sphere (0 : E4) 1} (hq' : q' ∈ K'.carrier)
    (h0' : ∃ t : ℝ, 0 < t ∧ (F'.ball none).toFun 0 = t • (q' : E4)) {σ : k} (hσ : σ ≠ 0)
    (hΘ : ∀ v, Θ (A.strandDot T.toSphere a x v) = σ • A.dotMap F' x (Θ v))
    {Z : SphereLink} {E₂ : Diagram (fun _ : Unit => Z) K'}
    (hex : ∀ v, A.totalMap E₁ v = 0 → Θ v ∈ LinearMap.range (A.totalMap E₂))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E₂.ball ()).toFun p = r • p)
    (hin : ∃ δ > (0 : ℝ), ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc r (r + δ),
      t • (p : E4) ∈ E₂.surface.carrier ↔ p ∈ Z.carrier)
    (hout : ∃ δ > (0 : ℝ), ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc (1 - δ) 1,
      t • (p : E4) ∈ E₂.surface.carrier ↔ p ∈ K'.carrier)
    {P : Set E4} (hP : IsPreconnected P) (hPE : P ⊆ E₂.surface.carrier \ E₂.surface.boundary)
    {q : sphere (0 : E4) 1} (hq : q ∈ Z.carrier)
    (hqP : ∀ᶠ t in 𝓝[>] r, t • (q : E4) ∈ P) (hqP' : ∀ᶠ t in 𝓝[<] (1 : ℝ), t • (q' : E4) ∈ P)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => Z) Z}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = Z.cone s)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => Z) Z} (hF : C.IsDottedOn F)
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q : E4)) :
    finrank k (End.eigenspace (A.permMap (hfac l) π) (-1)) ≤
      finrank k ((⨁ p, A.space Z p) ⧸ LinearMap.range (A.dotMap F x)) := by
  have := hA.finiteDimensional_space (cable T.toSphere l)
  have := hA.finiteDimensional_space Z
  have hslide := totalMap_comp_dotMap_of_collars (hA.ignoresFraming Z) (hA.ignoresFraming K') hr hb
    hin hout hP hPE hq hq' hqP hqP' hs hs' hbC hbC' hcC hcC' hF hF' h0 h0' Even.zero x
  have hππ : π * π = 1 := CablePerm.ext_onStrands fun e => by
    rw [CablePerm.onStrands_mul, hπ, hπ, Equiv.swap_apply_self, CablePerm.onStrands_one]
  refine finrank_eigenspace_le_of_saddles (s := A.permMap (hfac l) π)
    (x := A.strandDot T.toSphere a x) (x' := A.strandDot T.toSphere b x) (β := A.totalMap E₁)
    (e := Θ.symm.toLinearMap ∘ₗ A.totalMap E₂) (y := A.dotMap F x) (c := σ) (fun v => ?_)
    (fun v => LinearMap.congr_fun (A.strandDot_strandDot hA.hasUnlinkValues a x x) v) (fun v => ?_)
    (permMap_strandDot_add hA hx T hfac hab h₁ hd hπ) hE₁ (fun v hv => ?_) hσ fun v => ?_
  · rw [← Theory.permMap_mul_apply hfac, hππ, Theory.permMap_one hfac, End.one_apply]
  · rw [Theory.permMap_strandDot hfac _ _ Even.zero x, hπ, Equiv.swap_apply_left]
  · obtain ⟨w, hw⟩ := hex v hv
    exact ⟨w, by simp [hw]⟩
  · apply Θ.injective
    have h := LinearMap.congr_fun hslide v
    have h' := hΘ (Θ.symm (A.totalMap E₂ v))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h h' ⊢
    rw [h', map_smul, LinearEquiv.apply_symm_apply, h]

end StatementNotions

end
