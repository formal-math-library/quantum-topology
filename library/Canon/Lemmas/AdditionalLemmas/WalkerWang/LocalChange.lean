/-
Operators that act at some sites of a Walker–Wang model.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Operators

/-!
# Operators that act at some sites

An operator that takes one state of some sites to another one and acts nowhere else commutes with
the terms of the Hamiltonian away from these sites.

## Main definitions

* `AdditionalLemmas.WalkerWang.changeAt`: the operator that changes the state of some sites.

## Main results

* `AdditionalLemmas.WalkerWang.commute_changeAt_vertexProj`
* `AdditionalLemmas.WalkerWang.commute_changeAt_plaquetteOp`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.Doubling

namespace AdditionalLemmas.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}} {S S' : Finset (E ⊕ V)}
  {k₀ k c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {p : P} {v : V}

/-- The operator that takes the state `k₀` of the sites in `S` to the state `k`, kills all other
states of these sites, and acts at no other site. -/
noncomputable def changeAt (S : Finset (E ⊕ V)) (k₀ k : (x : E ⊕ V) → T.SiteBasis Γ x) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun c' c => if (∀ x ∈ S, c' x = k x) ∧ c = S.piecewise k₀ c' then 1 else 0)

/-- The amplitudes after a change at some sites. -/
theorem changeAt_apply (Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    changeAt S k₀ k Ω c' = if ∀ x ∈ S, c' x = k x then Ω (S.piecewise k₀ c') else 0 := by
  rw [changeAt, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs
  · simp
  · simp

/-- Changes at disjoint sets of sites are one change at their union. -/
theorem changeAt_mul_changeAt (h : Disjoint S S') :
    changeAt S k₀ k * changeAt S' k₀ k = changeAt (S ∪ S') k₀ k := by
  refine ContinuousLinearMap.ext fun Ω => PiLp.ext fun c => ?_
  have hS : S'.piecewise k₀ (S.piecewise k₀ c) = (S ∪ S').piecewise k₀ c := by
    ext x
    by_cases h₁ : x ∈ S <;> by_cases h₂ : x ∈ S' <;> simp [h₁, h₂]
  have h' : (∀ x ∈ S', S.piecewise k₀ c x = k x) ↔ ∀ x ∈ S', c x = k x :=
    forall₂_congr fun x hx => by
      rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 h hx)]
  rw [mul_apply_eq_comp, changeAt_apply, changeAt_apply, changeAt_apply, hS, ← ite_and]
  exact if_congr ((and_congr_right' h').trans Finset.forall_mem_union.symm) rfl rfl

/-- The sites of `S` are away from the vertex `v`: it is none of them, and neither is an edge that
ends there. -/
def IsAwayFrom (Γ : CombinatorialMapB D V E F) (S : Finset (E ⊕ V)) (v : V) : Prop :=
  Sum.inr v ∉ S ∧ ∀ d, Γ.vert d = v → Sum.inl (Γ.edge d) ∉ S

omit [DecidableEq D] [Fintype V] [Fintype E] in
/-- The label of an edge that is not in `S` does not depend on the sites in `S`. -/
theorem dartLabel_piecewise {d : D} (h : Sum.inl (Γ.edge d) ∉ S) :
    T.dartLabel Γ (S.piecewise k c) d = T.dartLabel Γ c d := by
  rw [dartLabel, dartLabel, Finset.piecewise_eq_of_notMem _ _ _ h]

omit [DecidableEq D] [Fintype V] [Fintype E] in
/-- What a configuration shows at a vertex away from `S` does not depend on the sites in `S`. -/
theorem localConfig_piecewise (h : IsAwayFrom Γ S v) :
    localConfig Γ b.1 (S.piecewise k c) v = localConfig Γ b.1 c v :=
  Prod.ext (funext fun d => dartLabel_piecewise (by rw [b.2.1]; exact h.2 _ d.2))
    (Finset.piecewise_eq_of_notMem _ _ _ h.1)

/-- The entries of a string operator do not depend on the state of the sites away from its curve, if
this is the same before and after. -/
theorem entries_loopOp_piecewise (h : ∀ v ∈ L.plaquetteVertices p, IsAwayFrom Γ S v) (s : M)
    (hS : ∀ x ∈ S, c' x = c x) :
    entries (L.loopOp T B b p s) (S.piecewise k c') (S.piecewise k c) =
      entries (L.loopOp T B b p s) c' c := by
  have hstart : Γ.vert (L.start p).1 ∈ L.plaquetteVertices p :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨_, L.mem_loop_iff_iterate.2 ⟨0, rfl⟩, rfl⟩)
  have hlab {c} : T.dartLabel Γ (S.piecewise k c) (b.1 (Γ.edge (L.start p).1)) =
      T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) :=
    dartLabel_piecewise (by rw [b.2.1]; exact (h _ hstart).2 _ rfl)
  simp only [entries, PlaquetteCurves.loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply, hlab]
  refine if_congr (and_congr (forall₂_congr fun e _ => ?_) (forall₂_congr fun v _ => ?_))
    (Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ =>
      if_congr (forall₄_congr fun w r hr hroot => ?_) rfl rfl) rfl
  · by_cases he : Sum.inl (Γ.edge (b.1 e)) ∈ S
    · rw [dartLabel, dartLabel, dartLabel, dartLabel, hS _ he, Finset.piecewise_eq_of_mem _ _ _ he,
        Finset.piecewise_eq_of_mem _ _ _ he]
      simp
    · rw [dartLabel_piecewise he, dartLabel_piecewise he]
  · by_cases hv : Sum.inr v ∈ S
    · rw [hS _ hv, Finset.piecewise_eq_of_mem _ _ _ hv, Finset.piecewise_eq_of_mem _ _ _ hv]
      simp
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hv, Finset.piecewise_eq_of_notMem _ _ _ hv]
  · have hw : Γ.vert r ∈ L.plaquetteVertices p := hr ▸ w.2
    simp only [isStateAt_iff_localConfig_eq b.2 L.trivalent hroot, localConfig_piecewise (h _ hw)]

/-- The same for the operator of a two-cell. -/
theorem entries_plaquetteOp_piecewise (h : ∀ v ∈ L.plaquetteVertices p, IsAwayFrom Γ S v)
    (hS : ∀ x ∈ S, c' x = c x) :
    entries (L.plaquetteOp T B b p) (S.piecewise k c') (S.piecewise k c) =
      entries (L.plaquetteOp T B b p) c' c := by
  have key s := entries_loopOp_piecewise (T := T) (B := B) (b := b) (k := k) h s hS
  simp only [entries] at key
  simp only [entries, PlaquetteCurves.plaquetteOp, map_smul, map_sum, Matrix.smul_apply,
    Matrix.sum_apply, key]

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The state of an edge is given by its label along the branching. -/
theorem apply_inl_eq_of_dartLabel_eq {e : E}
    (h : T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) : c' (Sum.inl e) = c (Sum.inl e) := by
  classical
  refine Subtype.ext (funext fun ⟨d, hd⟩ => ?_)
  subst hd
  change T.dartLabel Γ c' d = T.dartLabel Γ c d
  by_cases hd : b.1 (Γ.edge d) = d
  · rwa [hd] at h
  · rw [b.2.dir_edge_eq_flip hd, dartLabel_flip, dartLabel_flip] at h
    rw [← T.dual_dual (T.dartLabel Γ c' d), h, T.dual_dual]

/-- The operator of a two-cell leaves the sites away from its curve as they are. -/
theorem eq_of_entries_plaquetteOp_ne_zero (h : ∀ v ∈ L.plaquetteVertices p, IsAwayFrom Γ S v)
    (h0 : entries (L.plaquetteOp T B b p) c' c ≠ 0) {x : E ⊕ V} (hx : x ∈ S) : c' x = c x := by
  obtain ⟨h₁, h₂, -⟩ := conditions_of_plaquetteOp_ne_zero L B b h0
  rcases x with e | v
  · refine apply_inl_eq_of_dartLabel_eq (h₁ e fun y hy _ he => ?_)
    exact (h _ (List.mem_toFinset.2 (List.mem_map.2 ⟨y, hy, rfl⟩))).2 y.1 rfl (he ▸ hx)
  · exact h₂ v fun hv => (h v hv).1 hx

/-- **An operator commutes with the terms of the two-cells that are away from the sites at which it
acts.** -/
theorem commute_changeAt_plaquetteOp (h : ∀ v ∈ L.plaquetteVertices p, IsAwayFrom Γ S v) :
    Commute (changeAt S k₀ k) (L.plaquetteOp T B b p) := by
  have hpw {c k k' : (x : E ⊕ V) → T.SiteBasis Γ x} :
      S.piecewise k (S.piecewise k' c) = S.piecewise k c := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  have hself {c k : (x : E ⊕ V) → T.SiteBasis Γ x} (h : ∀ x ∈ S, c x = k x) :
      S.piecewise k c = c := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx, h]
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  rw [map_mul, map_mul]
  refine Matrix.ext fun c' c => ?_
  have hiff (j : (x : E ⊕ V) → T.SiteBasis Γ x) : ((∀ x ∈ S, j x = k x) ∧ c = S.piecewise k₀ j) ↔
      (∀ x ∈ S, c x = k₀ x) ∧ j = S.piecewise k c := by
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx, by rw [hpw, hself h]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx, by rw [hpw, hself h]⟩
  set A := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (L.plaquetteOp T B b p) with hA
  have hL : ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (changeAt S k₀ k) * A) c' c =
      if ∀ x ∈ S, c' x = k x then A (S.piecewise k₀ c') c else 0 := by
    rw [changeAt, StarAlgEquiv.symm_apply_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, ite_and, ite_mul, one_mul, zero_mul]
    split_ifs
    · simp
    · simp
  have hR : (A * (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (changeAt S k₀ k)) c' c =
      if ∀ x ∈ S, c x = k₀ x then A c' (S.piecewise k c) else 0 := by
    rw [changeAt, StarAlgEquiv.symm_apply_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_congr rfl fun j _ => congrArg (A c' j * ·) (if_congr (hiff j) rfl rfl)]
    simp only [ite_and, mul_ite, mul_one, mul_zero]
    split_ifs
    · simp
    · simp
  rw [hL, hR]
  have h₀ {c' c} (hA0 : A c' c ≠ 0) x (hx : x ∈ S) : c' x = c x :=
    eq_of_entries_plaquetteOp_ne_zero h hA0 hx
  by_cases hc' : ∀ x ∈ S, c' x = k x <;> by_cases hc : ∀ x ∈ S, c x = k₀ x
  · rw [if_pos hc', if_pos hc]
    have h := entries_plaquetteOp_piecewise (T := T) (B := B) (b := b) (k := k) (c := c)
      (c' := S.piecewise k₀ c') h fun x hx => by rw [hc x hx, Finset.piecewise_eq_of_mem _ _ _ hx]
    rw [hpw, hself hc'] at h
    exact h.symm
  · rw [if_pos hc', if_neg hc]
    by_contra hA0
    exact hc fun x hx => (h₀ hA0 x hx).symm.trans (Finset.piecewise_eq_of_mem _ _ _ hx)
  · rw [if_neg hc', if_pos hc]
    by_contra hA0
    exact hc' fun x hx => (h₀ (Ne.symm hA0) x hx).trans (Finset.piecewise_eq_of_mem _ _ _ hx)
  · rw [if_neg hc', if_neg hc]

/-- An operator commutes with the term of a vertex if this does not distinguish the two states. -/
theorem commute_changeAt_vertexProj (h : ∀ c : (x : E ⊕ V) → T.SiteBasis Γ x,
    (∀ x ∈ S, c x = k x) →
      (T.IsAdmissibleAt Γ b.1 (S.piecewise k₀ c) v ↔ T.IsAdmissibleAt Γ b.1 c v)) :
    Commute (changeAt S k₀ k) (T.vertexProj Γ b v) := by
  refine Commute.map (f := Matrix.toEuclideanCLM (𝕜 := ℂ)) ?_
  ext c' c
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, mul_comm]
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun h0 => ?_)
  obtain ⟨⟨hc', rfl⟩, -⟩ := ite_ne_right_iff.1 h0
  exact if_congr (h c' hc') rfl rfl

omit [Fintype V] [Fintype E] in
/-- Whether a configuration is admissible at a vertex does not depend on the sites away from it. -/
theorem isAdmissibleAt_piecewise_iff (hΓ : Γ.IsTrivalent) (h : IsAwayFrom Γ S v) :
    T.IsAdmissibleAt Γ b.1 (S.piecewise k c) v ↔ T.IsAdmissibleAt Γ b.1 c v := by
  rw [isAdmissibleAt_iff_exists_stateConfig b.2 hΓ, isAdmissibleAt_iff_exists_stateConfig b.2 hΓ,
    localConfig_piecewise h]

end AdditionalLemmas.WalkerWang
