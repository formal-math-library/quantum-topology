import Canon.Lemmas.Bordism.Torus.ProductComap
import Canon.Lemmas.Bordism.Torus.StructuredRestrict

/-!
# Structures and cells along partial charts

A smooth map `k` that has a smooth left inverse on an open part of a submanifold `M'` and maps it
into a manifold with a structure gives a structure on all of `M'`, once a continuous map of `M'`
into that part that keeps the tangent spaces is chosen.  Where the latter map is the identity the
structure is pulled back along `k`, so cells over that part correspond up to paths.

## Main definitions

* `HigherBord.StructuredSubset.pullChart`: the structure on `M'`.

## Main results

* `HigherBord.StructuredSubset.piZero_mk_cell_pullChart`: the cells correspond.
-/

noncomputable section

open Bundle Set Function
open scoped ContDiff

namespace HigherBord.StructuredSubset

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n a b : ℕ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V']

/-- An open part of a submanifold is a submanifold. -/
theorem isSubmanifold_inter_open {M : Set V'} (hM : IsSubmanifold n M) {O : Set V'}
    (hO : IsOpen O) : IsSubmanifold n (M ∩ O) := fun v hv => by
  obtain ⟨c, G, hc, hG⟩ := hM v hv.1
  exact ⟨c, G, hc, hG.inter_open hO hv.2⟩

/-- The total space point of a structure restricted to an open set, on vectors given in the
vector space. -/
theorem total_restrict_mk (N : StructuredSubset F E n V) {O : Set V} (hO : IsOpen O) {w x : V}
    (hw : w ∈ (N.restrict O hO).carrier) (hw' : w ∈ N.carrier)
    (u : tangentSpace (N.restrict O hO).carrier w) (hx : x ∈ tangentSpace N.carrier w)
    (hu : (u : V) = x) : (N.restrict O hO).total ⟨w, hw⟩ u = N.total ⟨w, hw'⟩ ⟨x, hx⟩ :=
  N.total_restrict hO (v := ⟨w, hw⟩) (u := u) (u' := ⟨x, hx⟩) hu.symm

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (N : StructuredSubset F E n V)
  {M' : Set V'} (hM' : IsSubmanifold n M') {k : V' → V} (hk : ContDiff ℝ ∞ k) {g : V → V'}
  (hg : ContDiff ℝ ∞ g) {O : Set V'} (hO : IsOpen O) (hkM : MapsTo k (M' ∩ O) N.carrier)
  (hgk : LeftInvOn g k (M' ∩ O)) {ψ : V' → V'} (hψc : Continuous ψ)
  (hψ : ∀ v ∈ M', ψ v ∈ M' ∩ O) (hψt : ∀ v ∈ M', tangentSpace M' (ψ v) = tangentSpace M' v)

/-- **The structure pulled back along a partial chart**, extended by a map into its domain. -/
def pullChart : StructuredSubset F E n V' :=
  N.comap hM' (g := k ∘ ψ) (L := fun v => fderiv ℝ k (ψ v))
    (fun v hv => hkM (hψ v hv))
    (fun v hv u hu => fderiv_mem_tangentSpace_of_mapsTo (isSubmanifold_inter_open hM' hO) (hψ v hv)
      (hk.differentiable (by simp) _) hkM
      (by rw [tangentSpace_inter_of_isOpen hO (hψ v hv).2, hψt v hv]; exact hu))
    (fun v hv u hu h => by
      have := fderiv_fderiv_eq_self (isSubmanifold_inter_open hM' hO) (hψ v hv) (u := u)
        (hk.differentiable (by simp) _) (hg.differentiable (by simp) _) hgk
        (by rw [tangentSpace_inter_of_isOpen hO (hψ v hv).2, hψt v hv]; exact hu)
      rw [← this, h, map_zero])
    (hk.continuous.comp hψc).continuousOn
    ((hk.continuous_fderiv (by simp)).comp hψc).continuousOn

/-- Where the map into the domain is the identity, the structure is the pullback along the
chart. -/
theorem total_pullChart {w : V'} (hw : w ∈ M') (hψw : ψ w = w) (u : tangentSpace M' w)
    (hkw : k w ∈ N.carrier) (hx : fderiv ℝ k w u ∈ tangentSpace N.carrier (k w)) :
    (N.pullChart hM' hk hg hO hkM hgk hψc hψ hψt).total ⟨w, hw⟩ u =
      N.total ⟨k w, hkw⟩ ⟨fderiv ℝ k w u, hx⟩ :=
  N.total_congr (v := ⟨k (ψ w), hkM (hψ w hw)⟩) (congrArg k hψw)
    (show fderiv ℝ k (ψ w) u = fderiv ℝ k w u by rw [hψw])

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The restrictions to open sets that a partial chart identifies have cells in one path
component, where the map into the domain is the identity. -/
theorem piZero_mk_cell_restrict_pullChart {O₁ : Set V'} (hO₁ : IsOpen O₁)
    (hψO : EqOn ψ id (M' ∩ O₁)) {O₂ : Set V} (hO₂ : IsOpen O₂)
    (hkO : MapsTo k (M' ∩ O₁) (N.carrier ∩ O₂)) (hgO : MapsTo g (N.carrier ∩ O₂) (M' ∩ O₁))
    (hkg : LeftInvOn k g (N.carrier ∩ O₂)) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {f' : V' → Fin (1 + 1) → ℝ} (hf' : ContDiff ℝ ∞ f') (hff' : EqOn (f ∘ k) f' (M' ∩ O₁))
    {I : Cuts a b} (hD : (N.restrict O₂ hO₂).Fits f I)
    (hT : ((N.pullChart hM' hk hg hO hkM hgk hψc hψ hψt).restrict O₁ hO₁).Fits f' I) :
    SSet.π₀.mk (((N.pullChart hM' hk hg hO hkM hgk hψc hψ hψt).restrict O₁ hO₁).cell f' hf' I hT) =
      SSet.π₀.mk ((N.restrict O₂ hO₂).cell f hf I hD) := by
  have hsub : ∀ v ∈ M' ∩ O₁, v ∈ M' ∩ O := fun v hv => by
    have := hψ v hv.1
    rwa [hψO hv] at this
  refine piZero_mk_cell_eq_of_transport _ _ (g := k) (h := g) hk hg hkO hgO
    (fun v hv => hgk (hsub v hv)) hkg ?_ hf' hf hff' hT
  intro v u u' hu'
  have hu : (u : V') ∈ tangentSpace M' (v : V') :=
    (tangentSpace_inter_of_isOpen hO₁ v.2.2 : tangentSpace (M' ∩ O₁) (v : V') = _) ▸ u.2
  have hkv : k (v : V') ∈ N.carrier := hkM (hsub _ v.2)
  have hx : fderiv ℝ k (v : V') u ∈ tangentSpace N.carrier (k (v : V')) := by
    refine fderiv_mem_tangentSpace_of_mapsTo (isSubmanifold_inter_open hM' hO) (hsub _ v.2)
      (hk.differentiable (by simp) _) hkM ?_
    rw [tangentSpace_inter_of_isOpen hO (hsub _ v.2).2]
    exact hu
  refine (total_restrict_mk N hO₂ _ hkv u' hx hu').trans ?_
  refine ((N.total_pullChart hM' hk hg hO hkM hgk hψc hψ hψt v.2.1 (hψO v.2)
      ⟨u, hu⟩ hkv hx).symm.trans ?_)
  exact (total_restrict_mk _ hO₁ v.2 v.2.1 u hu rfl).symm

/-- **Cells over the domain of a partial chart correspond**, up to paths. -/
theorem piZero_mk_cell_pullChart {O₁ : Set V'} (hO₁ : IsOpen O₁) (hψO : EqOn ψ id (M' ∩ O₁))
    {O₂ : Set V} (hO₂ : IsOpen O₂) (hkO : MapsTo k (M' ∩ O₁) (N.carrier ∩ O₂))
    (hgO : MapsTo g (N.carrier ∩ O₂) (M' ∩ O₁)) (hkg : LeftInvOn k g (N.carrier ∩ O₂))
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {f' : V' → Fin (1 + 1) → ℝ}
    (hf' : ContDiff ℝ ∞ f') (hff' : EqOn (f ∘ k) f' (M' ∩ O₁)) {I : Cuts a b}
    {K₁ : Set V'} (hK₁ : IsClosed K₁) (hKO₁ : K₁ ⊆ O₁)
    (hbox₁ : ∀ v ∈ M', I.InBox (f' v) → v ∈ K₁)
    {K₂ : Set V} (hK₂ : IsClosed K₂) (hKO₂ : K₂ ⊆ O₂)
    (hbox₂ : ∀ v ∈ N.carrier, I.InBox (f v) → v ∈ K₂)
    (h : N.Fits f I) (h' : (N.pullChart hM' hk hg hO hkM hgk hψc hψ hψt).Fits f' I) :
    SSet.π₀.mk ((N.pullChart hM' hk hg hO hkM hgk hψc hψ hψt).cell f' hf' I h') =
      SSet.π₀.mk (N.cell f hf I h) := by
  have hT := h'.restrict hO₁ hK₁ hKO₁ hbox₁
  have hD := h.restrict hO₂ hK₂ hKO₂ hbox₂
  rw [← cell_restrict _ hf' hO₁ h' hT fun x hx hb => hKO₁ (hbox₁ x hx hb),
    ← N.cell_restrict hf hO₂ h hD fun z hz hb => hKO₂ (hbox₂ z hz hb)]
  exact N.piZero_mk_cell_restrict_pullChart hM' hk hg hO hkM hgk hψc hψ hψt hO₁ hψO hO₂ hkO hgO
    hkg hf hf' hff' hD hT

end HigherBord.StructuredSubset
