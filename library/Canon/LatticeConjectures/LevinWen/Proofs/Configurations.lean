/-
Configurations of the Levin–Wen model of a pointed fusion theory: labellings and gauge moves.
-/
import Canon.Lemmas.LatticeConjectures.LevinWen.Gauge
import Canon.Lemmas.LatticeConjectures.Pointed.Group
import Canon.FusionTheory.LevinWen.Witnesses.Bridge
import Canon.Lemmas.CombinatorialMap.Trivalent

/-!
# Configurations of the pointed Levin–Wen model

For a pointed fusion theory with group of labels `M` a configuration of the Levin–Wen model is a
labelling `l : D → M` of the darts with inverse labels on the two darts of each edge; the vertices
are blank. It is admissible at the vertex of `d` exactly when `l d * l (rot² d) * l (rot d) = 1`.
A function `g : F → M` moves the labelling to `d ↦ g (face d) * l d * (g (face (flip d)))⁻¹`;
this preserves admissibility at every vertex.

## Main definitions

* `LatticeConjectures.Pointed.configOf`: the configuration of a labelling.
* `LatticeConjectures.Pointed.gaugeConfig`: the gauge transform of a configuration.
-/

namespace LatticeConjectures.Pointed

open FusionTheory

section Vertex

variable {G D V E F : Type*} [Group G] [Finite D] {Γ : CombinatorialMapB D V E F}

/-- At a trivalent vertex the clockwise product of the labels is trivial at each of the three
darts as soon as it is at one of them. -/
theorem vertex_prod_eq_one_of_vert_eq (hΓ : Γ.IsTrivalent) (l : D → G) {r d : D}
    (hd : Γ.vert d = Γ.vert r) (h : l r * l (Γ.rot (Γ.rot r)) * l (Γ.rot r) = 1) :
    l d * l (Γ.rot (Γ.rot d)) * l (Γ.rot d) = 1 := by
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl
  · exact h
  · simp only [hΓ.rot_rot_rot]
    rw [mul_assoc]
    exact mul_eq_one_comm.mp h
  · simp only [hΓ.rot_rot_rot]
    rw [mul_assoc] at h
    exact mul_eq_one_comm.mp h

/-- A gauge transformation keeps the clockwise product at a vertex of a trivalent map trivial or
non-trivial. -/
theorem gauge_vertex_prod_eq_one_iff (hΓ : Γ.IsTrivalent) (g : F → G) (l : D → G) (d : D) :
    gauge Γ g l d * gauge Γ g l (Γ.rot (Γ.rot d)) * gauge Γ g l (Γ.rot d) = 1 ↔
      l d * l (Γ.rot (Γ.rot d)) * l (Γ.rot d) = 1 := by
  have h : gauge Γ g l d * gauge Γ g l (Γ.rot (Γ.rot d)) * gauge Γ g l (Γ.rot d) =
      g (Γ.face d) * (l d * l (Γ.rot (Γ.rot d)) * l (Γ.rot d)) * (g (Γ.face d))⁻¹ := by
    simp only [gauge, face_flip_rot_rot hΓ, hΓ.rot_rot_rot]
    group
  rw [h, conj_eq_one_iff]

end Vertex

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Finite D]
  {T : FusionTheory M} (Γ : CombinatorialMapB D V E F)

/-- The configuration with blank vertices and the labels `l` on the darts. -/
def configOf (l : D → M) (hl : ∀ d, l (Γ.flip d) = T.dual (l d)) :
    (x : E ⊕ V) → T.SiteBasis Γ x
  | Sum.inl _ => ⟨fun d => l d.1, fun d => hl d.1⟩
  | Sum.inr _ => none

variable [Group M] (hV : ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0)

include hV

/-- The two darts of an edge carry labels inverse to each other. -/
theorem dartLabel_flip (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.dartLabel Γ c (Γ.flip d) = (T.dartLabel Γ c d)⁻¹ := by
  cases nonempty_fintype D
  rw [FullRegister.dartLabel_flip, dual_eq hV]

/-- A configuration of a pointed theory is determined by the labels of its darts. -/
theorem config_ext {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : ∀ d, T.dartLabel Γ c d = T.dartLabel Γ c' d) : c = c' := by
  cases nonempty_fintype D
  exact FullRegister.config_ext T Γ h fun v =>
    (vertex_eq_none hV _).trans (vertex_eq_none hV _).symm

/-- The configuration obtained by moving the labels by a function on the faces. -/
def gaugeConfig (g : F → M) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (x : E ⊕ V) → T.SiteBasis Γ x :=
  configOf Γ (gauge Γ g (T.dartLabel Γ c)) fun d => by
    rw [dual_eq hV]
    simp [gauge, Γ.flip_flip, dartLabel_flip Γ hV c, mul_assoc]

/-- The dart labels of a moved configuration. -/
theorem dartLabel_gaugeConfig (g : F → M) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.dartLabel Γ (gaugeConfig Γ hV g c) d = gauge Γ g (T.dartLabel Γ c) d :=
  rfl

/-- The constant function one moves no configuration. -/
theorem gaugeConfig_one (c : (x : E ⊕ V) → T.SiteBasis Γ x) : gaugeConfig Γ hV 1 c = c :=
  config_ext Γ hV fun d => by rw [dartLabel_gaugeConfig, gauge_one]

/-- Moving by `h` and then by `g` is moving by `g * h`. -/
theorem gaugeConfig_gaugeConfig (g h : F → M) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    gaugeConfig Γ hV g (gaugeConfig Γ hV h c) = gaugeConfig Γ hV (g * h) c :=
  config_ext Γ hV fun d => by
    rw [dartLabel_gaugeConfig, dartLabel_gaugeConfig,
      show T.dartLabel Γ (gaugeConfig Γ hV h c) = gauge Γ h (T.dartLabel Γ c) from rfl,
      ← gauge_mul]

variable [DecidableEq D] {dir : E → D}

/-- On a trivalent map with a branching a configuration of a pointed theory is admissible at the
vertex of a dart exactly when the clockwise product of the labels there is trivial. -/
theorem isAdmissibleAt_iff (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.IsAdmissibleAt Γ dir c (Γ.vert d) ↔
      T.dartLabel Γ c d * T.dartLabel Γ c (Γ.rot (Γ.rot d)) * T.dartLabel Γ c (Γ.rot d) = 1 := by
  cases nonempty_fintype D
  obtain ⟨r, ⟨hv, hr⟩, huniq⟩ := FullRegister.existsUnique_isRoot Γ dir hΓ hdir (Γ.vert d)
  rw [← hv] at huniq ⊢
  have hadm : T.IsAdmissibleAt Γ dir c (Γ.vert r) ↔
      Nonempty (T.V (T.stateLabels Γ dir c r).1 (T.stateLabels Γ dir c r).2.1
        (T.stateLabels Γ dir c r).2.2) := by
    constructor
    · intro h
      obtain ⟨x, hx, -⟩ := h r rfl (Or.inl hr)
      rw [← hx]
      exact ⟨x.2.2.2⟩
    · rintro ⟨ψ⟩ r' hr' hroot
      obtain rfl : r' = r := huniq r' ⟨hr', hroot.resolve_right fun hno => hno r rfl hr⟩
      refine ⟨⟨_, _, _, ψ⟩, rfl, ?_⟩
      rw [vertex_eq_none hV (c (Sum.inr (Γ.vert r')))]
      exact (hV _ _ _).trans (if_pos (mul_eq_of_V hV ψ))
  rw [hadm, nonempty_V_iff hV]
  refine Iff.trans ?_ ⟨vertex_prod_eq_one_of_vert_eq hΓ _ hv.symm,
    vertex_prod_eq_one_of_vert_eq hΓ _ hv⟩
  unfold FusionTheory.stateLabels
  split_ifs
  · dsimp only
    rw [dual_eq hV, dual_eq hV, ← mul_inv_rev, inv_eq_iff_mul_eq_one,
      mul_assoc (T.dartLabel Γ c r)]
    exact ⟨fun h => mul_eq_one_comm.mp h, fun h => mul_eq_one_comm.mp h⟩
  · dsimp only
    rw [dual_eq hV, eq_inv_iff_mul_eq_one, mul_assoc (T.dartLabel Γ c r)]
    exact ⟨fun h => mul_eq_one_comm.mp h, fun h => mul_eq_one_comm.mp h⟩

/-- A gauge transformation keeps a configuration admissible at every vertex at which it was
admissible. -/
theorem isAdmissibleAt_gaugeConfig (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (g : F → M)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    T.IsAdmissibleAt Γ dir (gaugeConfig Γ hV g c) v ↔ T.IsAdmissibleAt Γ dir c v := by
  obtain ⟨d, rfl⟩ := Γ.vert_surjective v
  rw [isAdmissibleAt_iff Γ hV hΓ hdir, isAdmissibleAt_iff Γ hV hΓ hdir]
  exact gauge_vertex_prod_eq_one_iff hΓ g _ d

/-- A configuration of a pointed theory is admissible at every vertex exactly when its labelling
is flat. -/
theorem forall_isAdmissibleAt_iff (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (∀ v, T.IsAdmissibleAt Γ dir c v) ↔ IsCrossingFlat Γ (T.dartLabel Γ c) := by
  refine ⟨fun h => ⟨dartLabel_flip Γ hV c, fun d =>
    (isAdmissibleAt_iff Γ hV hΓ hdir c d).1 (h _)⟩, fun h v => ?_⟩
  obtain ⟨d, rfl⟩ := Γ.vert_surjective v
  exact (isAdmissibleAt_iff Γ hV hΓ hdir c d).2 (h.vertex d)

end LatticeConjectures.Pointed
