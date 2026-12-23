/-
Coverings determined by the permutations of a fibre.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.FibreIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.SubgroupCover

/-!
# Coverings and permutations of a fibre

Let the fibre over one point be labelled by a set `S`.  A connected covering is determined by the
permutations of `S` along the loops at the point, up to a unique isomorphism that keeps the labels,
and every homomorphism of the fundamental group to the permutations of `S` comes from a covering.

## Main results

* `IsCoveringMap.exists_homeomorph_of_monodromy`: the isomorphism.
* `exists_isCoveringMap_monodromy_eq`: the covering.
-/

open Set Topology Function

universe u v

namespace IsCoveringMap

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X}

/-- A covering is connected when the loops at one point act transitively on the fibre. -/
theorem pathConnectedSpace_of_monodromy [PathConnectedSpace X] (cov : IsCoveringMap p) {x : X}
    (e : p ⁻¹' {x}) (h : ∀ e', ∃ γ : FundamentalGroup X x, cov.monodromy γ e = e') :
    PathConnectedSpace E := by
  have key : ∀ a : E, Joined (e : E) a := fun a => by
    let δ : Path.Homotopic.Quotient (p a) x := .mk (PathConnectedSpace.somePath _ _)
    obtain ⟨γ, hγ⟩ := h (cov.monodromy δ ⟨a, rfl⟩)
    have h1 : Joined (e : E) (cov.monodromy γ e) := ⟨(cov.liftPathQuotient γ e).out⟩
    have h2 : Joined a (cov.monodromy δ ⟨a, rfl⟩) := ⟨(cov.liftPathQuotient δ ⟨a, rfl⟩).out⟩
    exact (hγ ▸ h1).trans h2.symm
  exact ⟨⟨e⟩, fun a b => (key a).symm.trans (key b)⟩

variable [PathConnectedSpace E] [LocallyPathConnectedSpace E]

/-- A connected covering maps to another one when every loop that fixes a point of the first
covering fixes the chosen point of the second. -/
theorem existsUnique_map_of_monodromy (cov : IsCoveringMap p) (cov' : IsCoveringMap p') {x : X}
    {e : p ⁻¹' {x}} {e' : p' ⁻¹' {x}}
    (h : ∀ γ : FundamentalGroup X x, cov.monodromy γ e = e → cov'.monodromy γ e' = e') :
    ∃! F : C(E, E'), F e = e' ∧ p' ∘ F = p := by
  obtain ⟨e, rfl⟩ := e
  obtain ⟨e', he'⟩ := e'
  refine cov'.existsUnique_continuousMap_lifts_of_range_le (f := ⟨p, cov.continuous⟩) he' ?_
  rintro _ ⟨γ, rfl⟩
  have h1 := h (FundamentalGroup.map ⟨p, cov.continuous⟩ e γ) (cov.monodromy_map γ)
  set δ : Path.Homotopic.Quotient (p e) (p e) := FundamentalGroup.map ⟨p, cov.continuous⟩ e γ
  suffices h2 : ∀ m : p' ⁻¹' {p e}, m = ⟨e', he'⟩ → ∀ l : Path.Homotopic.Quotient e' m.1,
      l.map ⟨p', cov'.continuous⟩ = δ.cast he' m.2 →
        ∃ l' : FundamentalGroup E' e',
          FundamentalGroup.mapOfEq ⟨p', cov'.continuous⟩ he' l' = δ from
    h2 _ h1 _ (cov'.map_liftPathQuotient δ ⟨e', he'⟩)
  rintro _ rfl l hl
  refine ⟨l, (FundamentalGroup.mapOfEq_apply ..).trans ?_⟩
  exact (congrArg (fun q : Path.Homotopic.Quotient (p' e') (p' e') =>
    q.cast (Eq.symm he') (Eq.symm he')) hl).trans
      ((Path.Homotopic.Quotient.cast_cast ..).trans (Path.Homotopic.Quotient.cast_rfl_rfl _))

variable [PathConnectedSpace E'] [LocallyPathConnectedSpace E']

/-- **Coverings with the same permutations are isomorphic.**  The fibres over `x` of two connected
coverings are labelled by `S`, and every loop permutes the labels in the same way. -/
theorem exists_homeomorph_of_monodromy (cov : IsCoveringMap p) (cov' : IsCoveringMap p') {x : X}
    {S : Type*} [Nonempty S] (ε : S ≃ p ⁻¹' {x}) (ε' : S ≃ p' ⁻¹' {x})
    (h : ∀ (γ : FundamentalGroup X x) (s : S),
      ε.symm (cov.monodromy γ (ε s)) = ε'.symm (cov'.monodromy γ (ε' s))) :
    ∃ F : E ≃ₜ E', (∀ a, p' (F a) = p a) ∧ ∀ s, F (ε s) = ε' s := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨F, ⟨hF, hFp⟩, -⟩ := cov.existsUnique_map_of_monodromy cov' (e := ε s₀) (e' := ε' s₀)
    fun γ hγ => by rw [← ε'.symm_apply_eq, ← h, hγ, ε.symm_apply_apply]
  obtain ⟨G, ⟨hG, hGp⟩, -⟩ := cov'.existsUnique_map_of_monodromy cov (e := ε' s₀) (e' := ε s₀)
    fun γ hγ => by rw [← ε.symm_apply_eq, h, hγ, ε'.symm_apply_apply]
  have hGF : G.comp F = ContinuousMap.id E :=
    (cov.existsUnique_map_of_monodromy cov (e := ε s₀) (e' := ε s₀) fun _ => id).unique
      ⟨by simp [hF, hG], by rw [ContinuousMap.coe_comp, ← comp_assoc, hGp, hFp]⟩ ⟨rfl, rfl⟩
  have hFG : F.comp G = ContinuousMap.id E' :=
    (cov'.existsUnique_map_of_monodromy cov' (e := ε' s₀) (e' := ε' s₀) fun _ => id).unique
      ⟨by simp [hF, hG], by rw [ContinuousMap.coe_comp, ← comp_assoc, hFp, hGp]⟩ ⟨rfl, rfl⟩
  refine ⟨⟨⟨F, G, DFunLike.congr_fun hGF, DFunLike.congr_fun hFG⟩, F.continuous, G.continuous⟩,
    congrFun hFp, fun s => ?_⟩
  -- the point with the label `s` is reached from the first by a loop
  obtain ⟨γ, hγ⟩ := cov.exists_monodromy_apply_eq (ε s₀) (ε s)
  have hγ' : cov'.monodromy γ (ε' s₀) = ε' s := by
    rw [← ε'.symm_apply_eq, ← h γ s₀, hγ, ε.symm_apply_apply]
  have h1 := cov.map_monodromy cov' F.continuous (congrFun hFp) γ (ε s₀)
  rw [hγ] at h1
  rw [← hγ']
  refine h1.trans (congrArg (fun e => (cov'.monodromy γ e : E')) (Subtype.ext hF))

end IsCoveringMap

/-- **The covering with given permutations.** -/
theorem exists_isCoveringMap_monodromy_eq {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) (x : X) {S : Type v}
    [Nonempty S] (ρ : FundamentalGroup X x →* Equiv.Perm S) :
    ∃ (Y : Type (max u v)) (_ : TopologicalSpace Y) (π : Y → X) (hπ : IsCoveringMap π)
      (ε : S ≃ π ⁻¹' {x}), ∀ γ s, hπ.monodromy γ (ε s) = ε (ρ γ s) := by
  classical
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      ((MulEquiv.inv' (Equiv.Perm S)).toMonoidHom.comp ρ) hX
  have := hp.toContinuousConstSMul
  obtain ⟨s₀⟩ := ‹Nonempty S›
  set H := MulAction.stabilizer (Equiv.Perm S) s₀ with hH
  let π : MulAction.orbitRel.Quotient H E → X := Quotient.lift p fun a b h => by
    obtain ⟨k, hk⟩ := MulAction.orbitRel_apply.1 h
    change (k : Equiv.Perm S) • b = a at hk
    rw [← hk, hp.map_smul]
  let q : E → MulAction.orbitRel.Quotient H E := Quotient.mk _
  have : ContinuousConstSMul H E := ⟨fun k => continuous_const_smul (k : Equiv.Perm S)⟩
  have hqo : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  have hqH : ∀ {a b}, q a = q b ↔ a ∈ MulAction.orbit H b :=
    fun {a b} => Quotient.eq''.trans MulAction.orbitRel_apply
  have hπ : IsCoveringMap π :=
    FloerTheory.BorderedUniqueness.isCoveringMap_of_orbits hp hqo hqH fun a => rfl
  -- the orbit of `g • e` has the label `g⁻¹ s₀`
  have hlabel : ∀ g h : Equiv.Perm S, q (g • (e : E)) = q (h • (e : E)) ↔ g⁻¹ s₀ = h⁻¹ s₀ := by
    intro g h
    rw [hqH]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : ((k : Equiv.Perm S) * h) • (e : E) = g • (e : E) := by rw [mul_smul]; exact hk
      rw [← hp.isCancelSMul.right_cancel _ _ _ hk', mul_inv_rev, Equiv.Perm.mul_apply]
      exact congrArg _ (Equiv.Perm.inv_eq_iff_eq.2 (MulAction.mem_stabilizer_iff.1 k.2).symm)
    · intro hs
      refine ⟨⟨g * h⁻¹, ?_⟩, ?_⟩
      · show g (h⁻¹ s₀) = s₀
        rw [← hs, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      · show (g * h⁻¹) • h • (e : E) = g • (e : E)
        rw [smul_smul, inv_mul_cancel_right]
  let ε : S → π ⁻¹' {x} := fun s => ⟨q (Equiv.swap s₀ s • (e : E)), by
    show p _ ∈ ({x} : Set X)
    rw [hp.map_smul]
    exact e.2⟩
  have hε : ∀ g : Equiv.Perm S, q (g • (e : E)) = ε (g⁻¹ s₀) := fun g => by
    rw [hlabel]
    simp
  have hbij : Bijective ε := by
    refine ⟨fun s t h => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have := (hlabel _ _).1 (congrArg Subtype.val h)
      simpa using this
    · obtain ⟨a, rfl⟩ := hqo.surjective y
      obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 ((show p a = x from hy).trans e.2.symm)
      exact ⟨g⁻¹ s₀, Subtype.ext (hε g).symm⟩
  refine ⟨_, inferInstance, π, hπ, Equiv.ofBijective ε hbij, fun γ s => Subtype.ext ?_⟩
  have h1 := hp.isCoveringMap.map_monodromy hπ hqo.continuous (fun _ => rfl) γ
    ⟨Equiv.swap s₀ s • (e : E), (hp.map_smul _).trans e.2⟩
  refine h1.symm.trans ?_
  rw [hp.monodromy_smul, ← hp.unop_fundamentalGroupToMulOpposite_smul, he, smul_smul, hε]
  simp
