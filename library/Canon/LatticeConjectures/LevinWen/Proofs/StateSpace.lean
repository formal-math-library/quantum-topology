/-
The space of families of vertex states.
-/
import Canon.LatticeConjectures.LevinWen.Witnesses.Compression
import Canon.Lemmas.LatticeConjectures.LevinWen.General.DisjointCommute
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Locality
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Vacuum
import Canon.Lemmas.LatticeConjectures.Quantum.SupportEntries
import Canon.Lemmas.FusionTheory.Vacuum

/-!
# The space of families of vertex states

The configurations that are admissible at every vertex are the families of vertex states that
agree on every edge. An operator of the model with support in `A` becomes an operator on families
of states that acts on the vertices at `A` alone.

## Main definitions

* `LatticeConjectures.LevinWenNet.configOf`: the configuration of a family of states.
* `LatticeConjectures.LevinWenNet.embed`: the embedding of the admissible configurations.
* `LatticeConjectures.LevinWenNet.liftMatrix`: a local operator on the families of states.

## Main results

* `LatticeConjectures.LevinWenNet.loopNet_apply_eq_net_univ`: strings with the vacuum
  outside a region have the same entries there as on the whole map.
* `LatticeConjectures.LevinWenNet.conjTranspose_embed_mul_embed`: the embedding followed
  by its adjoint is the projection onto the admissible configurations.
* `LatticeConjectures.LevinWenNet.loopNet_mul_embed`: a string along a face acts on the embedded
  configurations as `B_p^s`.
* `LatticeConjectures.LevinWenNet.netPlaquette_mul_embed`: so do the plaquette operators.
* `LatticeConjectures.LevinWenNet.isLocalOn_liftMatrix`: a lifted operator acts on the vertices
  at its sites alone.
* `LatticeConjectures.LevinWenNet.conjTranspose_embed_mul_liftMatrix_mul_embed`: on the
  admissible configurations it is the operator itself.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB
open scoped Matrix

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- Agreement on some edges can be decided. -/
instance instDecidableAgreesOn (gl : Finset D) (y : V → State T) :
    Decidable (AgreesOn T Γ dir gl y) := by
  unfold AgreesOn
  infer_instance

/-- The configuration of a family of states: an edge has the label that the state at its tail
shows, a vertex the register of its state. -/
def configOf (y : V → State T) : (x : E ⊕ V) → T.SiteBasis Γ x
  | Sum.inl e => ⟨fun d => if d.1 = dir e then stateLabel Γ dir (y (Γ.vert (dir e))) (dir e) else
      if Γ.flip d.1 = dir e then T.dual (stateLabel Γ dir (y (Γ.vert (dir e))) (dir e)) else T.one,
    by
      rintro ⟨d, hd⟩
      dsimp only
      rw [Γ.flip_flip]
      by_cases h1 : d = dir e
      · subst h1
        simp [Γ.flip_ne]
      · by_cases h2 : Γ.flip d = dir e
        · simp [h1, h2, T.dual_dual]
        · simp [h1, h2, BasicTest.dual_one]⟩
  | Sum.inr v => stateSite (y v)

variable {T Γ dir}

/-- The vertex register of the configuration of a family of states. -/
theorem configOf_vertex (y : V → State T) (v : V) :
    configOf T Γ dir y (Sum.inr v) = stateSite (y v) :=
  rfl

/-- The label along the branching of the configuration of a family of states. -/
theorem dartLabel_configOf (hdir : Γ.IsBranching dir) (y : V → State T) (e : E) :
    T.dartLabel Γ (configOf T Γ dir y) (dir e) = stateLabel Γ dir (y (Γ.vert (dir e))) (dir e) := by
  rw [FullRegister.dartLabel_eq T Γ _ (dir e) (hdir.1 e)]
  simp [configOf]

section Config

variable (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
include hΓ hdir

omit hΓ in
/-- A family of states that agrees on every edge shows, at each vertex, the local configuration
of its configuration. -/
theorem localConfig_configOf {y : V → State T} (hy : AgreesOn T Γ dir Finset.univ y)
    (v : V) : localConfig Γ dir (configOf T Γ dir y) v = stateConfig Γ dir v (y v) := by
  refine Prod.ext (funext fun ⟨d, hd⟩ => ?_) rfl
  subst hd
  change T.dartLabel Γ (configOf T Γ dir y) (dir (Γ.edge d)) = stateLabel Γ dir (y (Γ.vert d)) d
  rw [dartLabel_configOf hdir]
  by_cases h : dir (Γ.edge d) = d
  · rw [h]
  · rw [hdir.dir_edge_eq_flip h]
    exact hy d (Finset.mem_univ d)

/-- The configuration of a family of states that agrees on every edge is admissible. -/
theorem isAdmissibleAt_configOf {y : V → State T} (hy : AgreesOn T Γ dir Finset.univ y)
    (v : V) : T.IsAdmissibleAt Γ dir (configOf T Γ dir y) v :=
  (isAdmissibleAt_iff_exists_stateConfig hdir hΓ _ v).2 ⟨_, localConfig_configOf hdir hy v⟩

/-- A family of states that agrees on every edge is the family of its configuration. -/
theorem stateOf_configOf {y : V → State T} (hy : AgreesOn T Γ dir Finset.univ y) :
    stateOf T Γ dir (configOf T Γ dir y) = y :=
  funext fun v => stateConfig_injective hdir hΓ v
    ((localConfig_eq_stateConfig_stateOf hΓ hdir (isAdmissibleAt_configOf hΓ hdir hy v)).symm.trans
      (localConfig_configOf hdir hy v))

/-- The states of an admissible configuration agree on every edge. -/
theorem agreesOn_stateOf {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v, T.IsAdmissibleAt Γ dir c v) :
    AgreesOn T Γ dir Finset.univ (stateOf T Γ dir c) := fun d _ => by
  rw [stateLabel_stateOf hΓ hdir (hc _), stateLabel_stateOf hΓ hdir (hc _), Γ.edge_flip_apply]

/-- An admissible configuration is the configuration of its states. -/
theorem configOf_stateOf {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v, T.IsAdmissibleAt Γ dir c v) : configOf T Γ dir (stateOf T Γ dir c) = c :=
  localConfig_injective hdir (funext fun v =>
    (localConfig_configOf hdir (agreesOn_stateOf hΓ hdir hc) v).trans
      (localConfig_eq_stateConfig_stateOf hΓ hdir (hc v)).symm)

end Config

/-- A bond of vacuum strings that fits is the unit bond and keeps the label. -/
theorem eq_unitBond_of_edgeFits {x x' : M} {m : Bond T} (h : EdgeFits T T.one T.one x x' m) :
    m = unitBond T x ∧ x' = x := by
  obtain ⟨j, k⟩ := m
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  obtain ⟨rfl, hj⟩ := eq_unit_left h1 h3
  obtain ⟨rfl, hk⟩ := eq_unit_right h2 h5
  have hx : x' = x := (h4.trans hk).symm
  rw [hx]
  exact ⟨rfl, rfl⟩

section Vacuum

variable (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
include hΓ hdir

omit hΓ hdir in
/-- A dart with vacuum strings on both sides has the unit bond of its label, which it keeps, in a
non-zero vertex factor. -/
theorem eq_unitBond_of_bondFits {σ : D → M} {g : Bond T} {x' x : State T} {d : D}
    (hd : σ d = T.one) (hd' : σ (Γ.rot.symm d) = T.one) (h : BondFits Γ dir σ g x' x d) :
    g = unitBond T (stateLabel Γ dir x d) ∧ stateLabel Γ dir x' d = stateLabel Γ dir x d := by
  refine eq_unitBond_of_edgeFits ?_
  unfold BondFits leftCorner rightCorner at h
  split_ifs at h <;> simpa only [hd, hd'] using h

variable [Fintype V] [DecidableEq V]

omit hΓ hdir in
/-- An entry of a loop net as one sum over the bonds, whatever the states outside the region. -/
theorem loopNet_apply_eq_sum {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl) (σ : D → M)
    (y' y : V → State T) :
    loopNet T Γ dir W gl σ y' y = ∑ g : D → Bond T,
      if (∀ v, v ∉ W → y' v = y v) ∧ (∀ d ∈ gl, g (Γ.flip d) = g d) ∧
          (∀ d ∈ freeDarts Γ W gl, ∃ x, g d = unitBond T x) ∧
          (∀ d, Γ.vert d ∉ W → g d = unitBond T T.one) then
        ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
          rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r))
      else 0 := by
  classical
  by_cases hW : ∀ v, v ∉ W → y' v = y v
  · rw [loopNet_apply W σ hR.vert_mem hW]
    refine Finset.sum_congr rfl fun g _ => if_congr ?_ rfl rfl
    simp only [freeDarts, Finset.mem_filter, Finset.mem_univ, true_and, and_imp,
      iff_true_intro hW]
  · rw [loopNet, Matrix.sum_apply, Finset.sum_eq_zero fun β _ => ?_]
    · exact (Finset.sum_eq_zero fun g _ => if_neg fun h => hW h.1).symm
    · split_ifs
      · rw [net, Matrix.of_apply, if_neg hW]
      · rfl

/-- Between families of states that agree on every edge, strings with the vacuum outside a
region and beside its free darts have the same entries on the region as on the whole map. -/
theorem loopNet_apply_eq_net_univ {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    {σ : D → M} (hout : ∀ d, Γ.vert d ∉ W → σ d = T.one)
    (hfree : ∀ d ∈ freeDarts Γ W gl, σ d = T.one ∧ σ (Γ.rot.symm d) = T.one)
    {y' y : V → State T} (hy : AgreesOn T Γ dir Finset.univ y) (β₀ : D → Bond T) :
    loopNet T Γ dir W gl σ y' y = net T Γ dir Finset.univ Finset.univ σ β₀ y' y := by
  classical
  -- darts that are not glued have vacuum strings on both sides
  have hvac : ∀ d, d ∉ gl → σ d = T.one ∧ σ (Γ.rot.symm d) = T.one := fun d hd => by
    by_cases hW : Γ.vert d ∈ W
    · exact hfree d (Finset.mem_filter.2 ⟨Finset.mem_univ _, hW, hd⟩)
    · exact ⟨hout d hW, hout _ (by rwa [← vert_rot_apply Γ, Equiv.apply_symm_apply])⟩
  have hroot : ∀ g : D → Bond T, (∀ d, d ∉ gl →
      g d = unitBond T (stateLabel Γ dir (y (Γ.vert d)) d)) →
      ∀ r, Γ.IsRoot dir r → Γ.vert r ∉ W →
        rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r)) =
          if y' (Γ.vert r) = y (Γ.vert r) then 1 else 0 := fun g hg r hr hrW =>
    rootMatrix_unitBond hdir hΓ hr (fun d hd => hout d (hd ▸ hrW)) fun d hd => by
      rw [hg d fun hgl => hrW (hd ▸ hR.vert_mem d hgl), hd]
  rw [loopNet_apply_eq_sum hR, net, Matrix.of_apply,
    if_pos fun v hv => absurd (Finset.mem_univ v) hv]
  simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, and_true, forall_const,
    implies_true]
  -- the roots outside the region
  have hsplit : ∀ g : D → Bond T,
      (∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
        rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r))) =
      (∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
        rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r))) *
      ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∉ W),
        rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r)) := fun g => by
    rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.prod_filter_mul_prod_filter_not]
  have hinside : ∀ g g' : D → Bond T, (∀ d, Γ.vert d ∈ W → g d = g' d) →
      (∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
        rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r))) =
      ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
        rootMatrix T Γ dir σ g' r (y' (Γ.vert r)) (y (Γ.vert r)) := fun g g' h =>
    Finset.prod_congr rfl fun r hr => by
      rw [rootMatrix_congr (g' := g') (fun _ _ => rfl)
        fun d hd => h d (hd ▸ (Finset.mem_filter.1 hr).2.2)]
  refine Finset.sum_bij_ne_zero
    (fun g _ _ d => if Γ.vert d ∈ W then g d else unitBond T (stateLabel Γ dir (y (Γ.vert d)) d))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro g₁ _ h₁ g₂ _ h₂ heq
    rw [ite_ne_right_iff] at h₁ h₂
    funext d
    by_cases hd : Γ.vert d ∈ W
    · simpa [hd] using congrFun heq d
    · rw [h₁.1.2.2.2 d hd, h₂.1.2.2.2 d hd]
  · intro g _ hg
    rw [ite_ne_right_iff] at hg
    obtain ⟨hglue, hg⟩ := hg
    have hfit : ∀ d, BondFits Γ dir σ (g d) (y' (Γ.vert d)) (y (Γ.vert d)) d := fun d =>
      bondFits_of_term_ne_zero (W := Finset.univ) hdir hΓ (by simpa using hg) (Finset.mem_univ _)
    rw [hsplit g] at hg
    obtain ⟨hin, hout'⟩ := mul_ne_zero_iff.1 hg
    have hunit : ∀ d, d ∉ gl → g d = unitBond T (stateLabel Γ dir (y (Γ.vert d)) d) := fun d hd =>
      (eq_unitBond_of_bondFits (hvac d hd).1 (hvac d hd).2 (hfit d)).1
    have hW : ∀ v, v ∉ W → y' v = y v := by
      intro v hv
      obtain ⟨r, ⟨rfl, hr⟩, -⟩ := hdir.existsUnique_isRoot hΓ v
      by_contra hne
      exact Finset.prod_ne_zero_iff.1 hout' r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hv⟩)
        (by rw [hroot g hunit r hr hv, if_neg hne])
    refine ⟨fun d => if Γ.vert d ∈ W then g d else unitBond T T.one, Finset.mem_univ _, ?_,
      funext fun d => ?_⟩
    · rw [if_pos, hinside _ g fun d hd => if_pos hd]
      · exact hin
      · refine ⟨hW, fun d hd => ?_, fun d hd => ?_, fun d hd => if_neg hd⟩
        · dsimp only
          rw [if_pos (hR.vert_mem _ (hR.flip_mem d hd)), if_pos (hR.vert_mem d hd), hglue]
        · obtain ⟨-, hdW, hdgl⟩ := Finset.mem_filter.1 hd
          exact ⟨_, (if_pos hdW).trans (hunit d hdgl)⟩
    · by_cases hd : Γ.vert d ∈ W
      · simp [hd]
      · simp only [hd, if_false]
        exact (hunit d fun h => hd (hR.vert_mem d h)).symm
  · intro g _ hg
    rw [ite_ne_right_iff] at hg
    obtain ⟨⟨hW, hglue, hfr, hout'⟩, hne⟩ := hg
    rw [if_pos ⟨hW, hglue, hfr, hout'⟩]
    set g' : D → Bond T := fun d =>
      if Γ.vert d ∈ W then g d else unitBond T (stateLabel Γ dir (y (Γ.vert d)) d) with hg'
    have hg'unit : ∀ d, d ∉ gl → g' d = unitBond T (stateLabel Γ dir (y (Γ.vert d)) d) := by
      intro d hd
      by_cases hdW : Γ.vert d ∈ W
      · have h := bondFits_of_term_ne_zero hdir hΓ hne hdW
        rw [hg']
        simp only [hdW, if_true]
        exact (eq_unitBond_of_bondFits (hvac d hd).1 (hvac d hd).2 h).1
      · simp [hg', hdW]
    have hflip : ∀ d, g' (Γ.flip d) = g' d := by
      intro d
      by_cases hd : d ∈ gl
      · simp only [hg', hR.vert_mem d hd, hR.vert_mem _ (hR.flip_mem d hd), if_true, hglue d hd]
      · have hd' : Γ.flip d ∉ gl := fun h => hd (Γ.flip_flip d ▸ hR.flip_mem _ h)
        rw [hg'unit d hd, hg'unit _ hd', hy d (Finset.mem_univ d)]
    rw [if_pos hflip, hsplit g',
      hinside g g' fun d hd => (show g' d = g d from if_pos hd).symm,
      Finset.prod_eq_one (s := Finset.univ.filter fun r => Γ.IsRoot dir r ∧ Γ.vert r ∉ W)
        fun r hr => by
          obtain ⟨-, hr', hrW⟩ := Finset.mem_filter.1 hr
          rw [hroot g' hg'unit r hr' hrW, if_pos (hW _ hrW)], mul_one]

/-- Strings with the vacuum beside the free darts keep the agreement on every edge. -/
theorem agreesOn_of_loopNet_ne_zero {W : Finset V} {gl : Finset D} (hR : IsRegion Γ W gl)
    {σ : D → M}
    (hfree : ∀ d ∈ freeDarts Γ W gl, σ d = T.one ∧ σ (Γ.rot.symm d) = T.one)
    {y' y : V → State T} (h : loopNet T Γ dir W gl σ y' y ≠ 0)
    (hy : AgreesOn T Γ dir Finset.univ y) : AgreesOn T Γ dir Finset.univ y' := by
  classical
  rw [loopNet, Matrix.sum_apply] at h
  obtain ⟨β, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with hβ
  · rw [net, Matrix.of_apply] at h
    split_ifs at h with hW
    · obtain ⟨g, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at h with hg
      · have hfit := fun d (hd : Γ.vert d ∈ W) => bondFits_of_term_ne_zero hdir hΓ h hd
        have hkeep : ∀ d, d ∉ gl →
            stateLabel Γ dir (y' (Γ.vert d)) d = stateLabel Γ dir (y (Γ.vert d)) d := by
          intro d hd
          by_cases hdW : Γ.vert d ∈ W
          · have hv := hfree d (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdW, hd⟩)
            exact (eq_unitBond_of_bondFits hv.1 hv.2 (hfit d hdW)).2
          · rw [hW _ hdW]
        intro d _
        by_cases hd : d ∈ gl
        · have e1 : stateLabel Γ dir (y' (Γ.vert d)) d = (g d).2.2.2.1 :=
            (hfit d (hR.vert_mem d hd)).2.2.2.2.symm
          have e2 : stateLabel Γ dir (y' (Γ.vert (Γ.flip d))) (Γ.flip d) =
              (g (Γ.flip d)).2.2.2.1 :=
            (hfit _ (hR.vert_mem _ (hR.flip_mem d hd))).2.2.2.2.symm
          rw [e1, e2, hg.1 d hd]
        · have hd' : Γ.flip d ∉ gl := fun h => hd (Γ.flip_flip d ▸ hR.flip_mem _ h)
          rw [hkeep d hd, hkeep _ hd', hy d (Finset.mem_univ d)]
      · exact absurd rfl h
    · exact absurd rfl h
  · exact absurd rfl h

end Vacuum

section Embedding

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (T Γ dir) in
/-- The embedding of the configurations admissible at every vertex into the families of
states. -/
noncomputable def embed : Matrix (V → State T) ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ :=
  Matrix.of fun y c => if AgreesOn T Γ dir Finset.univ y ∧ configOf T Γ dir y = c then 1 else 0

variable (T Γ dir) in
/-- The projection onto the configurations admissible at every vertex. -/
noncomputable def admissibleProj :
    Matrix ((x : E ⊕ V) → T.SiteBasis Γ x) ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ :=
  Matrix.diagonal fun c => if ∀ v, T.IsAdmissibleAt Γ dir c v then 1 else 0

variable (T Γ dir) in
/-- An operator on configurations as an operator on families of states that changes the states
in `I` alone. -/
noncomputable def liftMatrix (I : Finset V)
    (O : Matrix ((x : E ⊕ V) → T.SiteBasis Γ x) ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ) :
    Matrix (V → State T) (V → State T) ℂ :=
  Matrix.of fun y' y =>
    if ∀ v, v ∉ I → y' v = y v then O (configOf T Γ dir y') (configOf T Γ dir y) else 0

variable (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
include hΓ hdir

/-- The entries of the embedding. -/
theorem embed_apply (y : V → State T) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    embed T Γ dir y c =
      if (∀ v, T.IsAdmissibleAt Γ dir c v) ∧ stateOf T Γ dir c = y then 1 else 0 := by
  rw [embed, Matrix.of_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨hy, rfl⟩
    exact ⟨isAdmissibleAt_configOf hΓ hdir hy, stateOf_configOf hΓ hdir hy⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨agreesOn_stateOf hΓ hdir hc, configOf_stateOf hΓ hdir hc⟩

/-- Two entries of the embedding sum up to one entry of a product. -/
theorem mul_embed_apply {n : Type*} (A : Matrix n (V → State T) ℂ) (i : n)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (A * embed T Γ dir) i c =
      if ∀ v, T.IsAdmissibleAt Γ dir c v then A i (stateOf T Γ dir c) else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [embed_apply hΓ hdir]
  by_cases hc : ∀ v, T.IsAdmissibleAt Γ dir c v
  · rw [if_pos hc, Finset.sum_eq_single (stateOf T Γ dir c)]
    · rw [if_pos ⟨hc, rfl⟩, mul_one]
    · exact fun y _ hy => by rw [if_neg fun h => hy h.2.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp [hc]

/-- An entry of a product from the left with the adjoint of the embedding. -/
theorem conjTranspose_embed_mul_apply {n : Type*} (A : Matrix (V → State T) n ℂ)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (i : n) :
    ((embed T Γ dir)ᴴ * A) c i =
      if ∀ v, T.IsAdmissibleAt Γ dir c v then A (stateOf T Γ dir c) i else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, embed_apply hΓ hdir]
  by_cases hc : ∀ v, T.IsAdmissibleAt Γ dir c v
  · rw [if_pos hc, Finset.sum_eq_single (stateOf T Γ dir c)]
    · rw [if_pos ⟨hc, rfl⟩, star_one, one_mul]
    · exact fun y _ hy => by rw [if_neg fun h => hy h.2.symm, star_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp [hc]

/-- The embedding is isometric on the admissible configurations. -/
theorem conjTranspose_embed_mul_embed :
    (embed T Γ dir)ᴴ * embed T Γ dir = admissibleProj T Γ dir := by
  ext c' c
  rw [conjTranspose_embed_mul_apply hΓ hdir, embed_apply hΓ hdir, admissibleProj,
    Matrix.diagonal_apply]
  by_cases hc' : ∀ v, T.IsAdmissibleAt Γ dir c' v
  · by_cases hcc : c' = c
    · subst hcc
      simp [hc']
    · rw [if_pos hc', if_neg hcc, if_neg]
      rintro ⟨hc, h⟩
      refine hcc ?_
      rw [← configOf_stateOf hΓ hdir hc', ← configOf_stateOf hΓ hdir hc, h]
  · simp [hc']

/-- The image of the embedding: the families that agree on every edge. -/
theorem embed_mul_conjTranspose_embed :
    embed T Γ dir * (embed T Γ dir)ᴴ =
      Matrix.diagonal fun y => if AgreesOn T Γ dir Finset.univ y then 1 else 0 := by
  classical
  ext y' y
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.conjTranspose_apply, embed, Matrix.of_apply]
  by_cases hy' : AgreesOn T Γ dir Finset.univ y'
  · rw [Finset.sum_eq_single (configOf T Γ dir y')]
    · by_cases hyy : y' = y
      · subst hyy
        simp [hy']
      · rw [if_pos ⟨hy', rfl⟩, one_mul, if_neg hyy, if_neg, star_zero]
        rintro ⟨hy, h⟩
        exact hyy (by rw [← stateOf_configOf hΓ hdir hy', ← stateOf_configOf hΓ hdir hy, h])
    · exact fun c _ hc => by rw [if_neg fun h => hc h.2.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp [hy']

/-- Loops of a face inside a region act on the embedded configurations as `B_p^s`. -/
theorem loopNet_mul_embed [DecidableEq F] {H : Finset F} {p : F} (hp : p ∈ H) (s : M) :
    loopNet T Γ dir (regionVerts Γ H) (regionDarts Γ H) (faceLabel T Γ p s) * embed T Γ dir =
      embed T Γ dir * (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.loopOp Γ dir p s) *
        admissibleProj T Γ dir := by
  classical
  have hR := isRegion_of_faces Γ H
  have hout : ∀ d, Γ.vert d ∉ regionVerts Γ H → faceLabel T Γ p s d = T.one := fun d hd =>
    if_neg fun h => hd (Finset.mem_image.2
      ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h]; exact hp⟩, rfl⟩)
  have hfree : ∀ d ∈ freeDarts Γ (regionVerts Γ H) (regionDarts Γ H),
      faceLabel T Γ p s d = T.one ∧ faceLabel T Γ p s (Γ.rot.symm d) = T.one := fun d hd => by
    have hgl := (Finset.mem_filter.1 hd).2.2
    exact ⟨if_neg fun h => hgl (mem_regionDarts_of_mem Γ hp (Or.inl h)),
      if_neg fun h => hgl (mem_regionDarts_of_mem Γ hp (Or.inr h))⟩
  ext y' c
  rw [mul_embed_apply hΓ hdir, admissibleProj, Matrix.mul_diagonal, Matrix.mul_apply]
  by_cases hc : ∀ v, T.IsAdmissibleAt Γ dir c v
  · rw [if_pos hc, if_pos hc, mul_one]
    by_cases hy' : AgreesOn T Γ dir Finset.univ y'
    · rw [Finset.sum_eq_single (configOf T Γ dir y')]
      · rw [embed, Matrix.of_apply, if_pos ⟨hy', rfl⟩, one_mul,
          loopOp_apply_eq_net hΓ hdir p s (isAdmissibleAt_configOf hΓ hdir hy') hc fun _ =>
            unitBond T T.one, stateOf_configOf hΓ hdir hy',
          loopNet_apply_eq_net_univ hΓ hdir hR hout hfree (agreesOn_stateOf hΓ hdir hc)]
      · intro c' _ hc'
        rw [embed, Matrix.of_apply, if_neg fun h => hc' h.2.symm, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun c' _ => by
        rw [embed, Matrix.of_apply, if_neg fun h => hy' h.1, zero_mul]]
      exact by_contra fun h => hy' (agreesOn_of_loopNet_ne_zero hΓ hdir hR hfree h
        (agreesOn_stateOf hΓ hdir hc))
  · simp [hc]

/-- The plaquette operator of a face inside a region acts on the embedded configurations as
`B_p`. -/
theorem netPlaquette_mul_embed [DecidableEq F] {H : Finset F} {p : F} (hp : p ∈ H)
    (b : {dir : E → D // Γ.IsBranching dir}) (hb : b.1 = dir) :
    netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H) p * embed T Γ dir =
      embed T Γ dir * (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) *
        admissibleProj T Γ dir := by
  subst hb
  rw [netPlaquette, plaquetteOp, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, loopNet_mul_embed hΓ hdir hp]

variable {O : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {A : Set (E ⊕ V)}

omit hΓ in
/-- The lift of an operator with support in `A` is an operator on the states in `I` alone, for
`I` containing the vertices and the ends of the edges in `A`. -/
theorem liftMatrix_apply_congr (hO : Quantum.support O ⊆ A) {I : Finset V}
    (hE : ∀ d, Sum.inl (Γ.edge d) ∈ A → Γ.vert d ∈ I) (hV : ∀ v, Sum.inr v ∈ A → v ∈ I)
    {y' y z' z : V → State T} (h' : ∀ v ∈ I, y' v = z' v) (h : ∀ v ∈ I, y v = z v)
    (hy : ∀ v, v ∉ I → y' v = y v) (hz : ∀ v, v ∉ I → z' v = z v) :
    liftMatrix T Γ dir I ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O) y' y =
      liftMatrix T Γ dir I ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O) z' z := by
  classical
  rw [liftMatrix, Matrix.of_apply, Matrix.of_apply, if_pos hy, if_pos hz]
  have hedge : ∀ (e : E) (w w' : V → State T), w (Γ.vert (dir e)) = w' (Γ.vert (dir e)) →
      configOf T Γ dir w (Sum.inl e) = configOf T Γ dir w' (Sum.inl e) := fun e w w' hw =>
    Subtype.ext (funext fun d => by simp only [configOf, hw])
  have hcongr : ∀ (w w' : V → State T), (∀ v ∈ I, w v = w' v) →
      ∀ i ∈ A, configOf T Γ dir w i = configOf T Γ dir w' i := by
    rintro w w' hw (e | v) hi
    · exact hedge e w w' (hw _ (hE _ ((hdir.1 e).symm ▸ hi)))
    · rw [configOf_vertex, configOf_vertex, hw v (hV v hi)]
  by_cases hdiff : ∀ i, i ∉ A → configOf T Γ dir y' i = configOf T Γ dir y i
  · refine entry_congr_of_support_subset hO (hcongr _ _ h') (hcongr _ _ h) hdiff ?_
    rintro (e | v) hi
    · by_cases he : Γ.vert (dir e) ∈ I
      · rw [hedge e z' y' (h' _ he).symm, hdiff _ hi, hedge e y z (h _ he)]
      · exact hedge e z' z (hz _ he)
    · by_cases hv : v ∈ I
      · rw [configOf_vertex, configOf_vertex, ← h' v hv, ← h v hv]
        exact hdiff _ hi
      · rw [configOf_vertex, configOf_vertex, hz v hv]
  · push Not at hdiff
    obtain ⟨i, hi, hne⟩ := hdiff
    rw [entry_eq_zero_of_support_subset hO hi hne,
      entry_eq_zero_of_support_subset hO hi ?_]
    rcases i with e | v
    · by_cases he : Γ.vert (dir e) ∈ I
      · rwa [hedge e z' y' (h' _ he).symm, hedge e z y (h _ he).symm]
      · exact absurd (hedge e y' y (hy _ he)) hne
    · by_cases hv : v ∈ I
      · rwa [configOf_vertex, configOf_vertex, ← h' v hv, ← h v hv]
      · exact absurd (by rw [configOf_vertex, configOf_vertex, hy v hv]) hne

/-- Between admissible configurations the lift of an operator with support in `A` is the
operator. -/
theorem conjTranspose_embed_mul_liftMatrix_mul_embed (hO : Quantum.support O ⊆ A) {I : Finset V}
    (hE : ∀ d, Sum.inl (Γ.edge d) ∈ A → Γ.vert d ∈ I) (hV : ∀ v, Sum.inr v ∈ A → v ∈ I) :
    (embed T Γ dir)ᴴ * liftMatrix T Γ dir I ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O) *
        embed T Γ dir =
      admissibleProj T Γ dir * (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O *
        admissibleProj T Γ dir := by
  classical
  ext c' c
  rw [mul_embed_apply hΓ hdir, conjTranspose_embed_mul_apply hΓ hdir, admissibleProj,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hc : ∀ v, T.IsAdmissibleAt Γ dir c v
  · by_cases hc' : ∀ v, T.IsAdmissibleAt Γ dir c' v
    · rw [if_pos hc, if_pos hc, if_pos hc', if_pos hc', one_mul, mul_one, liftMatrix,
        Matrix.of_apply, configOf_stateOf hΓ hdir hc', configOf_stateOf hΓ hdir hc]
      by_cases hagree : ∀ v, v ∉ I → stateOf T Γ dir c' v = stateOf T Γ dir c v
      · rw [if_pos hagree]
      · rw [if_neg hagree]
        push Not at hagree
        obtain ⟨v, hv, hne⟩ := hagree
        by_contra h0
        refine hne (stateConfig_injective hdir hΓ v ?_)
        rw [← localConfig_eq_stateConfig_stateOf hΓ hdir (hc' v),
          ← localConfig_eq_stateConfig_stateOf hΓ hdir (hc v)]
        have hsite : ∀ i, i ∉ A → c' i = c i := fun i hi =>
          by_contra fun h => h0 (entry_eq_zero_of_support_subset hO hi h).symm
        refine Prod.ext (funext fun ⟨d, hd⟩ => ?_) (hsite _ fun h => hv (hV v h))
        subst hd
        change T.dartLabel Γ c' (dir (Γ.edge d)) = T.dartLabel Γ c (dir (Γ.edge d))
        rw [FullRegister.dartLabel_eq T Γ c' _ (hdir.1 _),
          FullRegister.dartLabel_eq T Γ c _ (hdir.1 _), hsite _ fun h => hv (hE d h)]
    · simp [hc']
  · simp [hc]

omit hΓ in
/-- The lift of an operator with support in `A` acts on the states in `I` alone. -/
theorem isLocalOn_liftMatrix (hO : Quantum.support O ⊆ A) {I : Finset V}
    (hE : ∀ d, Sum.inl (Γ.edge d) ∈ A → Γ.vert d ∈ I) (hV : ∀ v, Sum.inr v ∈ A → v ∈ I) :
    IsLocalOn I (liftMatrix T Γ dir I ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O)) := by
  refine ⟨fun y' y h v hv => ?_, fun y' y z' z h hy hz =>
    liftMatrix_apply_congr hdir hO hE hV (fun v hv => (h v hv).1) (fun v hv => (h v hv).2) hz hy⟩
  rw [liftMatrix, Matrix.of_apply] at h
  split_ifs at h with hagree
  · exact hagree v hv
  · exact absurd rfl h

end Embedding

end LatticeConjectures.LevinWenNet
