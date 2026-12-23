/-
The curves near a holomorphic curve are one smooth family if the structures may be moved.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.JetTemplates
import Canon.Lemmas.BareCurves.MapFamily.ChartExists

/-!
# Charts for moved structures

The linearised equation of a holomorphic curve is onto if the almost complex structure may also be
moved by finitely many fields of endomorphisms.  So there is a chart of the curves near it.

## Main results

* `BareCurves.exists_isChart_movedField`: charts exist for moved structures.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {i : M → X} {u : BareMap (range i)} {J' : P → EndoField E X} {e : P} {O : Set u.carrier}

/-- **Charts for moved structures.**  The curves near a holomorphic curve `u` are one smooth family,
for structures that may be moved by finitely many fields of endomorphisms.  On `u` these fields are
not zero only at points of `O`, an open set of points that `u` passes once. -/
theorem exists_isChart_movedField (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : IsSmoothFamily J' e) (hσ : σ.IsTamed (J' e)) (hu : u.IsHolomorphic fun _ => J' e)
    (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
    (hO' : ∀ p ∈ O, ∀ q, u.toFun q = u.toFun p → q = p) :
    ∃ (N : ℕ) (R : Fin N → EndoField E X) (d : ℕ) (r : ℝ) (y : (Fin d → ℝ) → P × (Fin N → ℝ))
      (v : (Fin d → ℝ) → BareMap (range i))
      (θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier), IsTemplate (range i) R ∧
        (∀ p ∉ O, ∀ᶠ x in 𝓝 (u.toFun p), ∀ j, R j x = 0) ∧
        IsChart i u (fun (x : P × (Fin N → ℝ)) _ => movedField R (J' (e + x.1)) x.2) r y v θ := by
  -- the curve passes through each window once
  let D (q : u.carrier) : Set u.carrier := connectedComponentIn O q
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hD (q) : IsOpen (D q) := hO.connectedComponentIn
  let W (q : u.carrier) : Set X := (u.toFun '' (D q)ᶜ)ᶜ
  have hWu (q) : u.toFun ⁻¹' W q = D q := by
    ext p
    refine ⟨fun h => by_contra fun hp => h ⟨p, hp, rfl⟩, fun h => ?_⟩
    rintro ⟨p', hp', hpp⟩
    exact hp' (hO' p (connectedComponentIn_subset _ _ h) p' hpp ▸ h)
  have hqD (q) (hq : q ∈ O) : q ∈ D q := mem_connectedComponentIn hq
  have hW (q) (hq : q ∈ O) : connectedComponentIn (u.toFun ⁻¹' W q) q = D q := by
    rw [hWu, isPreconnected_connectedComponentIn.connectedComponentIn (hqD q hq)]
  have hJ0 : IsAlmostComplexStructure (J' e) := by
    obtain ⟨V, hV, h, -⟩ := hJ
    exact h e (mem_of_mem_nhds hV)
  obtain ⟨N, q, R, hR, hRj⟩ := exists_templates (P := P) (m := 0) (B := ∅) hi isCompact_univ
    (fun Q _ => ⟨injective_of_subsingleton Q, fun k => k.elim0⟩) (fun _ => hJ0)
    (fun _ => .of_forall fun _ => rfl) (fun _ _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hσ h) hu hO
      hne hc (W := W) fun q hq =>
      ⟨(((hD q).isClosed_compl.isCompact.image u.continuous_toFun).isClosed.isOpen_compl),
        (hWu q).ge (hqD q hq), fun p hp p' hp' h => (hO' p
          (connectedComponentIn_subset _ _ ((hW q hq).le hp)) p' h.symm).symm⟩
  choose K hK hKW hRK using fun j => (hR j).2.2
  have hJ' : IsSmoothFamily (fun x => J' (e + x)) 0 := .comp (J' := J') (g := fun x => e + x)
    (by simpa using hJ) univ_mem (by fun_prop)
  obtain ⟨h3, h4, -⟩ := hRj (fun _ _ => 1) (fun j p hp => by
    rw [hW _ (hR j).1, indicator_of_mem ((hWu _).le hp), Pi.one_apply]) (fun x _ => J' (e + x))
      (by simp) ⟨fun _ => hJ', fun _ => .of_forall fun _ => rfl⟩
  simp only [mul_one] at h3 h4
  let J₁ (x : P × (Fin N → ℝ)) (_ : u.carrier) : EndoField E X := movedField R (J' (e + x.1)) x.2
  have h5 : J₁ 0 = fun _ => J' e := funext fun _ => by simp [J₁, movedField_zero]
  have h6 : ∀ᶠ x in 𝓝 0, ∀ p, IsSmoothFamily (fun x => J₁ x p) x := by
    rcases isEmpty_or_nonempty u.carrier with hu | ⟨⟨p⟩⟩
    · exact .of_forall fun _ p => isEmptyElim p
    · obtain ⟨U, hU, h6, h7⟩ := h3.1 p
      filter_upwards [eventually_mem_nhds_iff.2 hU] with x hx _ using ⟨U, hx, h6, h7⟩
  obtain ⟨d, r, y, v, θ, h⟩ := exists_isChart (J' := J₁) hi h6 h3 (h5 ▸ fun _ => hσ) (h5 ▸ hu) h4
  refine ⟨N, R, d, r, y, v, θ, ⟨fun j => (hR j).2.1, ⋃ j, K j, isCompact_iUnion hK,
    disjoint_iUnion_left.2 fun j => disjoint_left.2 fun x hx => (hKW j hx).2,
      fun j x hx => hRK j x fun h => hx (mem_iUnion.2 ⟨j, h⟩)⟩, fun p hp => ?_, h⟩
  refine eventually_all.2 fun j => ?_
  have h7 : u.toFun p ∉ K j := fun h =>
    hp (connectedComponentIn_subset _ _ ((hWu _).le (hKW j h).1))
  exact mem_of_superset ((hK j).isClosed.isOpen_compl.mem_nhds h7) fun x hx => hRK j x hx

end BareCurves
