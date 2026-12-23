/-
Paths of perturbations that are generic down to a level, with their labels.
-/
import Canon.Lemmas.BareCurves.PathLevel.Copies
import Canon.Lemmas.BareCurves.PathLevel.Marks

/-!
# Stages of a path

A path of perturbations becomes generic level by level.  At each stage labels give the structures
near the solutions that must stay: those at the ends, and the crossings.

## Main definitions

* `BareCurves.IsRepeated`: each branch is repeated.
* `BareCurves.IsStage`: the stages.

## Main results

* `BareCurves.IsFixed.change`: changes that keep a fixed solution.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Repeated

variable {N N' N'' : ℕ} {c : Fin N' → Fin N} {c' : Fin N'' → Fin N'}

/-- The map `c` takes each value **equally often**. -/
def IsRepeated (c : Fin N' → Fin N) : Prop :=
  ∃ (m : ℕ) (e : Fin N' ≃ Fin N × Fin m), ∀ k, (e k).1 = c k

theorem isRepeated_cast (h : N' = N) : IsRepeated (Fin.cast h) :=
  ⟨1, (finCongr h).trans (Equiv.prodUnique _ _).symm, fun _ => rfl⟩

theorem IsRepeated.comp (h : IsRepeated c) (h' : IsRepeated c') : IsRepeated (c ∘ c') := by
  obtain ⟨m, e, he⟩ := h
  obtain ⟨m', e', he'⟩ := h'
  refine ⟨m * m', e'.trans (((e.prodCongr (.refl _)).trans (.prodAssoc _ _ _)).trans
    (.prodCongr (.refl _) finProdFinEquiv)), fun k => ?_⟩
  rw [comp_apply, ← he', ← he]
  rfl

/-- Each order of the values comes from an order. -/
theorem IsRepeated.exists_perm (h : IsRepeated c) (π : Equiv.Perm (Fin N)) :
    ∃ π' : Equiv.Perm (Fin N'), ∀ k, c (π' k) = π (c k) := by
  obtain ⟨m, e, he⟩ := h
  exact ⟨copiesPerm e π, fun k => by rw [← he, apply_copiesPerm, he]⟩

end Repeated

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **A change that keeps a fixed solution.**  Near it the branches of `Γ'` are those of `Γ`, as far
as these belong to `Q`, and then they belong to `Q'`. -/
theorem IsFixed.change {O : Set X} {Γ Γ' : Family σ J J₀ (range i)}
    {Q : ℝ × BareMap (range i) → Fin Γ.number → Prop}
    {Q' : ℝ × BareMap (range i) → Fin Γ'.number → Prop} {t : ℝ} {u : BareMap (range i)}
    (h : IsFixed closes O Γ Q t u) {c : Fin Γ'.number → Fin Γ.number} (hc : IsRepeated c)
    (hsol : ∀ k, u.IsHolomorphic (Γ'.branch t u k) → u.IsHolomorphic (Γ.branch t u (c k)))
    (hb : ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (t, u), ∀ k, Q q (c k) →
      ∀ J₁ : EndoField E X, (∀ p, ∀ x ∈ connectedComponent (q.2.toFun p),
        Γ.branch q.1 q.2 (c k) p x = J₁ x) → Q' q k ∧
          ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p), Γ'.branch q.1 q.2 k p x = J₁ x) :
    IsFixed closes O Γ' Q' t u := by
  obtain ⟨himm, N, R, a, hR, ha, ⟨G, hG, huG, hGq⟩, h⟩ := h
  let := mapTopology σ J (range i)
  obtain ⟨G', hG', h'G, huG'⟩ := mem_nhds_iff.1 hb
  refine ⟨himm, N, R, fun k => a (c k), hR, fun k => ha _, ⟨G ∩ G', hG.inter h'G, ⟨huG, huG'⟩,
    fun q hq => ?_⟩, fun k hk => h _ (hsol k hk)⟩
  obtain ⟨π, hπ⟩ := hGq q hq.1
  obtain ⟨π', hπ'⟩ := hc.exists_perm π
  refine ⟨π', fun k hk => hG' hq.2 _ ?_ _ ?_⟩
  all_goals rw [hπ']
  exacts [(hπ _ (hsol k hk)).1, (hπ _ (hsol k hk)).2]

/-- Fixed solutions stay where each branch is repeated. -/
theorem IsFixed.copies {O : Set X} {Γ Γ' : Family σ J J₀ (range i)}
    {Q : ℝ × BareMap (range i) → Fin Γ.number → Prop}
    {Q' : ℝ × BareMap (range i) → Fin Γ'.number → Prop} {t : ℝ} {u : BareMap (range i)}
    (h : IsFixed closes O Γ Q t u) {c : Fin Γ'.number → Fin Γ.number} (hc : IsRepeated c)
    (hb : ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (t, u), ∀ k,
      Γ'.branch q.1 q.2 k = Γ.branch q.1 q.2 (c k) ∧ (Q q (c k) → Q' q k)) :
    IsFixed closes O Γ' Q' t u := by
  let := mapTopology σ J (range i)
  refine h.change hc (fun k hk => ?_) (hb.mono fun q hq k hk J₁ hJ₁ => ⟨(hq k).2 hk, ?_⟩)
  · rwa [← (hb.self_of_nhds k).1]
  · rwa [(hq k).1]

/-- A fixed solution is injective off the threefold. -/
theorem IsFixed.eq_or_mem {O : Set X} {Γ : Family σ J J₀ (range i)}
    {Q : ℝ × BareMap (range i) → Fin Γ.number → Prop} {t : ℝ} {u : BareMap (range i)}
    (h : IsFixed closes O Γ Q t u) {k : Fin Γ.number} (hk : u.IsHolomorphic (Γ.branch t u k))
    {p q : u.carrier} (hpq : u.toFun p = u.toFun q) : p = q ∨ u.toFun p ∈ range i := by
  obtain ⟨-, N, R, c, -, -, -, h⟩ := h
  rcases (h k hk).2.2.2 with h | ⟨w, -, ⟨⟨-, x, hx, y, hy, -, h, -⟩, -⟩ | ⟨h, -⟩⟩
  · exact .inl (h.2.1 hpq)
  · refine ((h p q).1 hpq).imp_right fun h1 => u.mapsTo_boundary ?_
    rcases Sym2.eq_iff.1 h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hx, hy]
  · exact .inl (h.1 hpq)

variable (closes) in
/-- **A stage** of a path of perturbations with the labels `D`: the path is generic for the curves
with Euler characteristic at least `m`, and the labels give it near the solutions that must stay,
those at the ends and the crossings.  For each level there are labels near the clean solutions that
do not depend on the point of the domain. -/
structure IsStage (O : Set X)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)) (n : ℤ) (K : Set X)
    (Γ : Family σ J J₀ (range i)) {N : ℕ} (R : Fin N → EndoField E X)
    (D : Labels σ J (range i) Γ.number (Fin N → ℝ)) (m : ℤ) : Prop where
  isWindowed : IsWindowed (range i) O R fun _ => univ
  label_eq : ∀ t u k p q, D.label t u k p = D.label t u k q
  exists_bound : ∃ B, ∀ t u k p, ‖D.label t u k p‖ ≤ B
  exists_support : ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ t u k p, ∀ x ∉ C, Γ.branch t u k p x = J₀ t x
  isClean : ∀ t ∈ ({0, 1} : Set ℝ), ∀ u ∈ Γ.solutions 𝒜 n t,
    IsClean E u ∧ IsFixed closes O Γ (Γ.IsLabelledAt R D) t u
  isFixed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, ¬ IsClean E u →
    IsFlat J₀ i K t ∧ IsFixed closes O Γ (Γ.IsLabelledAt R D) t u
  finite : {t ∈ Icc (0 : ℝ) 1 | ∃ u ∈ Γ.solutions 𝒜 m t, ¬ IsClean E u}.Finite
  exists_isGivenBy : ∀ m' ≥ m, ∃ (ρ : ℝ → BareMap (range i) → ℝ) (N' : ℕ)
    (R' : Fin N' → EndoField E X) (W : Fin N' → Set X)
    (D' : Labels σ J (range i) Γ.number (Fin N' → ℝ)), IsMapContinuous σ J (range i) ρ ∧
      Γ.IsGivenBy O ρ R' W D' ∧
      (∀ t u, 0 < ρ t u → ∀ k p q, D'.label t u k p = D'.label t u k q) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, eulerCharacteristic u.carrier = m' →
        IsClean E u → 0 < ρ t u ∨ IsFixed closes O Γ (fun _ _ => True) t u

end BareCurves
