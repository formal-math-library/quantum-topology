/-
Tests for pairs of point excitations in Walker–Wang models.
-/
import Canon.FusionTheory.Nondegenerate.Sanity
import Canon.Lemmas.FurtherTheorems.WalkerWang.Excitations
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEnergy
import Canon.Lemmas.FurtherTheorems.WalkerWang.PrismStrings
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimPath
import Canon.Lemmas.FurtherNotions.BoundaryStrings.BridgeFlip
import Canon.Lemmas.FurtherNotions.BoundaryStrings.DefectEnergy
import Canon.Lemmas.FurtherNotions.BoundaryStrings.SignDefects
import Canon.Lemmas.FurtherNotions.BoundaryStrings.StringSource
import Canon.Lemmas.FurtherNotions.BoundaryStrings.VertexTerms
import Canon.FurtherTheorems.WalkerWang.Sanity
import Canon.FurtherNotions.BoundaryStrings.Excitations
import Canon.FurtherNotions.BoundaryStrings.StringPath.Sanity
import Canon.Lemmas.FurtherTheorems.WalkerWang.StringEnds
import Canon.Lemmas.AdditionalLemmas.WalkerWang.SeparateSites
import Canon.FurtherNotions.BoundaryStrings.SurfacePath.Sanity
import Canon.Lemmas.FurtherTheorems.WalkerWang.ExcitedVertices
import Canon.Lemmas.FurtherTheorems.WalkerWang.OneString
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimEnergy
import Canon.Lemmas.FurtherNotions.BoundaryStrings.DeconfinedPairs
import Canon.Lemmas.FurtherNotions.BoundaryStrings.ToricStrings

/-!
# Tests for point excitations of Walker–Wang models

* The strings through a triangle of a prism lead from one vertex to another. A closed string round
  the triangle does not, and neither does one that is cut open at a vertex.
* The string of an operator that makes a pair starts at both vertices, with dual labels. If all
  edges at a vertex are empty but one, then the label of this edge is that of the string that starts
  there.
* An operator that makes excitations keeps ground states apart and leads out of the ground space. It
  commutes neither with the terms of the excited vertices nor with those of the two-cells there. No
  part of the ground state is left: if a multiple of the identity is added to the operator, then it
  makes no pair. Neither does an operator that violates the term of one vertex alone.
* In a lattice with a ground state an open string makes excitations at its ends and nowhere else.
  The sum of two strings with different ends or with different labels makes no pair.
* In the toric code and in the semion model `B_v = -1` at the two vertices and `B_v = 1` at all
  others. A defect is never alone.
* An operator that makes a deconfined pair changes no other excitation. The energy of the pair is
  bounded by the number of the terms at its two vertices.
* In a closed manifold no operator makes a deconfined pair in the model of a modular category. Every
  open string of the toric code makes one, and no string of the semion model does. This holds for a
  short string in a prism as well, which commutes with the Hamiltonian except at its ends in both.
* The strings just above the surface make deconfined pairs, whatever the theory is. In a solid torus
  their ends can be as far apart as one likes.
* In the toric code the product of the operators `σ^x` along an open path makes a deconfined pair of
  vertex defects. It is an eigenstate, and its energy exceeds that of the ground states by the
  number of the terms at the two ends.
* Reversing the label on the bridge of a dumbbell commutes with the Hamiltonian except at the two
  ends of the bridge.
* Two operators that act near one vertex each and violate it make no pair.
* On a disc with a long rim, a string round the rim makes a deconfined pair in the toric code, but
  not in the semion model. The energy of the pair is bounded for all lengths of the string in the
  toric code, while in the semion model it grows with the length.
-/

namespace FurtherNotions.BoundaryStrings.ExcitationsSanity

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FurtherTheorems.WalkerWang
  FurtherNotions.WalkerWang

universe u

section Paths

open Prism

/-- Two strings through a triangle of the prism lead from one vertex to another. -/
theorem isOpenPath_through : through.IsOpenPath ∧ inAndOut.IsOpenPath := by
  constructor <;> constructor <;> decide +kernel

/-- A closed string leads nowhere. -/
theorem not_isOpenPath_triangle : ¬ triangle.IsOpenPath := fun h => h.1 rfl

/-- A string that comes back to the vertex from which it comes leads nowhere. -/
theorem not_isOpenPath_openTriangle : ¬ openTriangle.IsOpenPath := fun h => h.2 (by decide +kernel)

end Paths

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F P Q : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
  {b : {dir : E → D // Γ.IsBranching dir}}
  {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {u v : V}
  {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}

section Excitations

/-- In the configuration `c` a string with the label `s` starts at the vertex `v`: `c` comes from a
configuration that is admissible at `v` by fusing the string into one of the edges there that are no
loops. The labels of this edge are read away from `v`. -/
def StartsAt (T : FusionTheory M) (Γ : CombinatorialMapB D V E F)
    (b : {dir : E → D // Γ.IsBranching dir}) (s : M) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (v : V) :
    Prop :=
  ∃ d c₀, Γ.vert d = v ∧ Γ.vert (Γ.flip d) ≠ v ∧ T.IsAdmissibleAt Γ b.1 c₀ v ∧
    (∀ x, x ≠ Sum.inl (Γ.edge d) → c x = c₀ x) ∧
      Nonempty (T.V s (T.dartLabel Γ c₀ d) (T.dartLabel Γ c d))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The trivial string does not violate the vertex at which it starts. -/
theorem isAdmissibleAt_of_startsAt_one {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : StartsAt T Γ b T.one c v) : T.IsAdmissibleAt Γ b.1 c v := by
  obtain ⟨d, c₀, -, -, h₀, h, ⟨ψ⟩⟩ := h
  rwa [eq_of_dartLabel_eq h (T.vacuum_left _ _ ψ).symm]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- If all edges at a vertex but one are empty, then the label of this one is that of the string. -/
theorem eq_dartLabel_of_startsAt (B : T.Braiding) (hΓ : Γ.IsTrivalent) {s : M}
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {d : D} (h : StartsAt T Γ b s c (Γ.vert d))
    (hc : ∀ d', Γ.vert d' = Γ.vert d → d' ≠ d → T.dartLabel Γ c d' = T.one) :
    s = T.dartLabel Γ c d :=
  eq_dartLabel_of_config B hΓ h hc

/-- **The string starts at both vertices**, with dual labels, in the state that the operator makes
of a ground state. -/
theorem exists_startsAt (h : CreatesExcitations L T B b W u v) :
    ∃ t, ∀ Ω ∈ L.groundSpace T B b, ∀ c, W Ω c ≠ 0 →
      StartsAt T Γ b t c u ∧ StartsAt T Γ b (T.dual t) c v := by
  obtain ⟨⟨n, K, i, C, s, a, -, hC, he, hW⟩, -⟩ := h
  have key {Ω} (hΩ : Ω ∈ L.groundSpace T B b) {c} (hc : W Ω c ≠ 0) :
      StartsAt T Γ b s c C.source ∧ StartsAt T Γ b (T.dual s) c C.target :=
    C.exists_config_of_op_apply_ne_zero hC.1 hC.2 (vertexProj_of_mem_groundSpace hΩ) fun h =>
      hc (by rw [hW Ω hΩ, PiLp.smul_apply, h, smul_zero])
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 he
  · exact ⟨s, fun Ω hΩ c hc => key hΩ hc⟩
  · exact ⟨T.dual s, fun Ω hΩ c hc => by simpa only [T.dual_dual] using (key hΩ hc).symm⟩

/-- The two excitations are at different vertices. -/
theorem ne_of_createsExcitations (h : CreatesExcitations L T B b W u v) : u ≠ v := by
  obtain ⟨⟨n, K, i, C, s, a, -, hC, he, -⟩, -⟩ := h
  rintro rfl
  exact hC.2 (Sym2.mk_isDiag_iff.1 (he ▸ Sym2.mk_isDiag_iff.2 rfl))

/-- An operator that makes excitations keeps ground states apart. -/
theorem injOn_groundSpace (h : CreatesExcitations L T B b W u v) :
    Set.InjOn W (L.groundSpace T B b) := by
  intro x hx y hy hxy
  by_contra hne
  refine (h.vertexProj_ne_iff (sub_mem hx hy) (sub_ne_zero.2 hne) u).2 (Or.inl rfl) ?_
  rw [map_sub, hxy, sub_self, map_zero]

/-- It leads out of the ground space. -/
theorem apply_notMem_groundSpace (h : CreatesExcitations L T B b W u v)
    (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) : W Ω ∉ L.groundSpace T B b :=
  fun hW => (h.vertexProj_ne_iff hΩ h0 u).2 (Or.inl rfl) (vertexProj_of_mem_groundSpace hW u)

/-- It commutes neither with the terms of the two vertices nor with those of the two-cells that pass
them. -/
theorem not_commute_vertexProj (h : CreatesExcitations L T B b W u v)
    (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) {w : V} (hw : w = u ∨ w = v) :
    ¬ Commute W (T.vertexProj Γ b w) ∧
      ∀ p, w ∈ L.plaquetteVertices p → ¬ Commute W (L.plaquetteOp T B b p) :=
  ⟨fun h' => (h.vertexProj_ne_iff hΩ h0 w).2 hw (vertexProj_apply_eq_of_commute h' hΩ),
    fun p hp => not_commute_plaquetteOp hp (plaquetteOp_of_mem_groundSpace hΩ p)
      ((h.vertexProj_ne_iff hΩ h0 w).2 hw)⟩

/-- It leaves no part of the state in which all edges at one of the two vertices are empty. -/
theorem emptyPart_apply_eq_zero (h : CreatesExcitations L T B b W u v)
    (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) {w : V} (hw : w = u ∨ w = v) :
    emptyPart Γ T w (W Ω) = 0 := by
  obtain ⟨s, hs⟩ := exists_startsAt h
  have key {t : M} (ht : ∀ c, W Ω c ≠ 0 → StartsAt T Γ b t c w) : emptyPart Γ T w (W Ω) = 0 := by
    obtain ⟨d, rfl⟩ := Γ.vert_surjective w
    refine PiLp.ext fun c => ?_
    rw [emptyPart_apply]
    refine ite_eq_right_iff.2 fun hc => by_contra fun hc0 => (h.vertexProj_ne_iff hΩ h0 _).2 hw
      (vertexProj_eq_self_of_forall fun c' hc' => ?_)
    obtain rfl := (eq_dartLabel_of_startsAt B L.trivalent (ht c hc0) fun d' hd _ => hc d' hd).trans
      (hc d rfl)
    exact isAdmissibleAt_of_startsAt_one (ht c' hc')
  replace hs := hs Ω hΩ
  obtain rfl | rfl := hw
  exacts [key fun c hc => (hs c hc).1, key fun c hc => (hs c hc).2]

/-- **Eigenstates.** If it makes an eigenstate of the vertex terms, as the strings of the toric code
do, then `B_v = -1` at the two vertices and `B_v = 1` elsewhere. -/
theorem vertexProj_apply_of_eigenvector (h : CreatesExcitations L T B b W u v)
    (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0)
    (hW : ∀ w, ∃ μ : ℂ, T.vertexProj Γ b w (W Ω) = μ • W Ω) (w : V) :
    T.vertexProj Γ b w (W Ω) = if w = u ∨ w = v then 0 else W Ω := by
  split_ifs with hw
  · obtain ⟨μ, hμ⟩ := hW w
    have h₁ : T.vertexProj Γ b w (T.vertexProj Γ b w (W Ω)) = T.vertexProj Γ b w (W Ω) := by
      ext c
      simp +contextual [FusionTheory.vertexProj, Matrix.mulVec_diagonal]
    rw [hμ, map_smul, hμ] at h₁
    refine hμ.trans (smul_eq_zero.2 (Or.inl (by_contra fun hμ0 =>
      (h.vertexProj_ne_iff hΩ h0 w).2 hw ?_)))
    exact hμ.trans (smul_right_injective _ hμ0 h₁)
  · exact not_not.1 (mt (h.vertexProj_ne_iff hΩ h0 w).1 hw)

/-- **Doing nothing with some amplitude makes no pair**: if a multiple of the identity is added to
an operator that makes a pair of excitations, then a part of the ground state is left. -/
theorem not_createsExcitations_smul_one_add (h : CreatesExcitations L T B b W u v)
    (hL : ∀ d, L.HasPassage d) (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false →
      y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0)
    {a : ℂ} (ha : a ≠ 0) (u' v' : V) : ¬ CreatesExcitations L T B b (a • 1 + W) u' v' := by
  intro h'
  have hadm := vertexProj_of_mem_groundSpace hΩ
  have hu : u' = u ∨ u' = v := (h.vertexProj_ne_iff hΩ h0 u').1 fun hw =>
    (h'.vertexProj_ne_iff hΩ h0 u').2 (Or.inl rfl) (by
      rw [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, hadm, hw])
  have h₁ := emptyPart_apply_eq_zero h' hΩ h0 (Or.inl rfl)
  rw [add_apply, map_add, emptyPart_apply_eq_zero h hΩ h0 hu, add_zero, smul_apply,
    map_smul, one_apply_eq_self, smul_eq_zero] at h₁
  exact emptyPart_ne_zero B b hL once hadm (fun p _ => plaquetteOp_of_mem_groundSpace hΩ p) h0
    (h₁.resolve_left ha)

/-- A factor does not matter. -/
theorem createsExcitations_smul_iff {a : ℂ} (ha : a ≠ 0) :
    CreatesExcitations L T B b (a • W) u v ↔ CreatesExcitations L T B b W u v := by
  have key {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {a : ℂ} (ha : a ≠ 0)
      (h : CreatesExcitations L T B b W u v) : CreatesExcitations L T B b (a • W) u v := by
    obtain ⟨⟨n, K, i, C, s, c, hK, hC, he, hW⟩, h⟩ := h
    refine ⟨⟨n, K, i, C, s, a * c, hK, hC, he, fun Ω hΩ => by
      rw [smul_apply, hW Ω hΩ, smul_smul]⟩, fun Ω hΩ h0 w => ?_⟩
    rw [smul_apply, map_smul, (smul_right_injective _ ha).ne_iff]
    exact h Ω hΩ h0 w
  refine ⟨fun h => ?_, key ha⟩
  have h := key (inv_ne_zero ha) h
  rwa [inv_smul_smul₀ ha] at h

/-- Only the ground states matter. -/
theorem createsExcitations_congr {W' : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (h : ∀ Ω ∈ L.groundSpace T B b, W Ω = W' Ω) :
    CreatesExcitations L T B b W u v ↔ CreatesExcitations L T B b W' u v := by
  have key {W W' : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
      (h : ∀ Ω ∈ L.groundSpace T B b, W Ω = W' Ω) (hW : CreatesExcitations L T B b W u v) :
      CreatesExcitations L T B b W' u v := by
    obtain ⟨⟨n, K, i, C, s, a, hK, hC, he, hW⟩, h'⟩ := hW
    exact ⟨⟨n, K, i, C, s, a, hK, hC, he, fun Ω hΩ => (h Ω hΩ).symm.trans (hW Ω hΩ)⟩,
      fun Ω hΩ h0 w => by rw [← h Ω hΩ, h' Ω hΩ h0 w]⟩
  exact ⟨key h, key fun Ω hΩ => (h Ω hΩ).symm⟩

/-- The order of the vertices does not matter. -/
theorem createsExcitations_comm :
    CreatesExcitations L T B b W u v ↔ CreatesExcitations L T B b W v u := by
  simp only [CreatesExcitations, Sym2.eq_swap (a := u), or_comm (a := _ = u)]

/-- In a lattice with a ground state it makes only one pair. -/
theorem mk_eq_mk_of_createsExcitations {u' v' : V} (h : CreatesExcitations L T B b W u v)
    (h' : CreatesExcitations L T B b W u' v') (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) :
    s(u, v) = s(u', v') := by
  have key w := (h.vertexProj_ne_iff hΩ h0 w).symm.trans (h'.vertexProj_ne_iff hΩ h0 w)
  have hne := ne_of_createsExcitations h
  obtain rfl | rfl := (key u).1 (Or.inl rfl) <;> obtain rfl | rfl := (key v).1 (Or.inr rfl) <;>
    simp_all [Sym2.eq_swap]

/-- **One excitation alone is no pair**: an operator that violates the term of a single vertex makes
no pair of excitations. -/
theorem not_createsExcitations_of_forall_iff (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0) {z : V}
    (hW : ∀ w, T.vertexProj Γ b w (W Ω) ≠ W Ω ↔ w = z) : ¬ CreatesExcitations L T B b W u v :=
  fun h => ne_of_createsExcitations h
    (((hW u).1 ((h.vertexProj_ne_iff hΩ h0 u).2 (Or.inl rfl))).trans
      ((hW v).1 ((h.vertexProj_ne_iff hΩ h0 v).2 (Or.inr rfl))).symm)

/-- **An open string makes excitations at its ends and nowhere else**, in a lattice with a ground
state. -/
theorem createsExcitations_op_iff {K : PlaquetteCurves Γ Q} {C : StringPath K} {i : P → Q}
    (hK : ∃ f, IsSubsystem i L K f)
    (hL : ∀ d, L.HasPassage d) (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false →
      y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0)
    (hC : C.IsOpenPath) {s : M} (hs : s ≠ T.one) :
    CreatesExcitations L T B b (C.op T B b s) u v ↔ s(u, v) = s(C.source, C.target) :=
  C.createsExcitations_op_iff hK hL once hΩ h0 hC hs

/-- **Two strings with different ends make no pair**: the sum of their operators violates the vertex
terms at all four ends. -/
theorem not_createsExcitations_add {K : PlaquetteCurves Γ Q} {C C' : StringPath K} {i : P → Q}
    (hK : ∃ f, IsSubsystem i L K f)
    (hL : ∀ d, L.HasPassage d) (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false →
      y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0)
    (hC : C.IsOpenPath) (hC' : C'.IsOpenPath) {s : M} (hs : s ≠ T.one)
    (h : Disjoint ({C.source, C.target} : Finset V) {C'.source, C'.target}) :
    ¬ CreatesExcitations L T B b (C.op T B b s + C'.op T B b s) u v := by
  have key {A A' : StringPath K} (hA : A.IsOpenPath) {w : V} (hw : w = A.source ∨ w = A.target)
      (hw' : w ≠ A'.source ∧ w ≠ A'.target) :
      T.vertexProj Γ b w (A.op T B b s Ω + A'.op T B b s Ω) ≠
        A.op T B b s Ω + A'.op T B b s Ω := by
    rw [map_add, vertexProj_apply_eq_of_commute (A'.commute_op_vertexProj T B b s hw'.1 hw'.2) hΩ]
    exact fun h => ((A.createsExcitations_op hK hL once hA hs).vertexProj_ne_iff hΩ h0 w).2 hw
      (add_right_cancel h)
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
    Finset.mem_singleton, not_or] at h
  intro hW
  have hW := hW.vertexProj_ne_iff hΩ h0
  have h₁ := (hW _).1 (key hC (Or.inl rfl) h.1)
  have h₂ := (hW _).1 (key hC (Or.inr rfl) h.2)
  have h₃ := (hW C'.source).1 <| by
    rw [add_apply, add_comm]
    exact key hC' (Or.inl rfl) ⟨Ne.symm h.1.1, Ne.symm h.2.1⟩
  obtain h₁ | h₁ := h₁ <;> obtain h₂ | h₂ := h₂ <;> obtain h₃ | h₃ := h₃ <;> first
    | exact hC.2 (h₁.trans h₂.symm)
    | exact h.1.1 (h₁.trans h₃.symm)
    | exact h.2.1 (h₂.trans h₃.symm)

/-- **Two strings with different labels make no pair** along the same path. -/
theorem not_createsExcitations_add_label {K : PlaquetteCurves Γ Q} {C : StringPath K}
    (hL : ∀ d, L.HasPassage d) (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false →
      y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0)
    (hC : C.IsOpenPath) {s t : M} (hs : s ≠ T.one) (ht : t ≠ T.one) (hst : s ≠ t) :
    ¬ CreatesExcitations L T B b (C.op T B b s + C.op T B b t) C.source C.target := by
  intro h
  obtain ⟨r, h⟩ := exists_startsAt h
  have hadm := vertexProj_of_mem_groundSpace hΩ
  have hv : C.source = Γ.vert (Γ.flip C.start.1) := C.source_eq
  have key {s t : M} (hs : s ≠ T.one) (hst : s ≠ t)
      (h : ∀ c, (C.op T B b s Ω + C.op T B b t Ω) c ≠ 0 → StartsAt T Γ b r c C.source) : r = s := by
    obtain ⟨c, hc, he⟩ := C.exists_config_op_source (s := s) (B := B) hC.1 hC.2 hs hadm
      (emptyPart_ne_zero B b hL once hadm (fun p _ => plaquetteOp_of_mem_groundSpace hΩ p) h0)
    have hlab {r : M} (h : StartsAt T Γ b r c C.source) :
        r = T.dartLabel Γ c (Γ.flip C.start.1) := by
      rw [hv] at h he
      exact eq_dartLabel_of_startsAt B K.trivalent h he
    have h₁ := hlab (C.exists_config_of_op_apply_ne_zero hC.1 hC.2 hadm hc).1
    have h₂ : C.op T B b t Ω c = 0 := by
      by_contra h₂
      exact hst (h₁.trans (hlab (C.exists_config_of_op_apply_ne_zero hC.1 hC.2 hadm h₂).1).symm)
    exact (hlab (h c (by simpa [h₂] using hc))).trans h₁.symm
  have h' c hc := (h Ω hΩ c hc).1
  exact hst ((key hs hst h').symm.trans
    (key ht hst.symm fun c hc => h' c (by rwa [add_comm] at hc)))

end Excitations

section Sign

variable {D V E F P : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
  (b : {dir : E → D // Γ.IsBranching dir}) (w : Bool)
  {W : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x) →L[ℂ]
    EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x)} {u v : V}
  {x : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory w).SiteBasis Γ x)}

omit [DecidableEq D] [Fintype E] [DecidableEq E] in
/-- The product of the labels at all vertices is `1`, as each edge has two ends. -/
theorem prod_prod_vert (l : E → ℤˣ) : ∏ v, ∏ d with Γ.vert d = v, l (Γ.edge d) = 1 := by
  rw [Finset.prod_fiberwise]
  exact Finset.prod_involution (fun d _ => Γ.flip d) (fun d _ => by
    rw [Γ.edge_flip_apply, Int.units_mul_self]) (fun d _ _ => Γ.flip_ne d)
      (fun d _ => Finset.mem_univ _) fun d _ => Γ.flip_flip d

/-- **A vertex defect is never alone**: a state cannot violate the term of one vertex only. -/
theorem vertexProj_eq_of_forall_ne (hΓ : Γ.IsTrivalent)
    (h : ∀ v, v ≠ u → (signTheory w).vertexProj Γ b v x = x) :
    (signTheory w).vertexProj Γ b u x = x := by
  refine (vertexProj_eq_self_iff w hΓ b u).2 fun l hl => ?_
  rw [← prod_prod_vert (Γ := Γ) l]
  exact (Fintype.prod_eq_single u fun v hv =>
    (vertexProj_eq_self_iff w hΓ b v).1 (h v hv) l hl).symm

/-- **Vertex defects of the toric code and of the semion model**: in the state that an operator with
a pair of excitations makes of a ground state, `B_v = -1` at the two vertices and `B_v = 1` at all
others. -/
theorem vertexProj_apply_signTheory
    (h : CreatesExcitations L (signTheory w) (signBraiding w) b W u v)
    (hx : x ∈ L.groundSpace (signTheory w) (signBraiding w) b) (h0 : x ≠ 0) : W x ≠ 0 ∧
      ∀ z, (signTheory w).vertexProj Γ b z (W x) = if z = u ∨ z = v then 0 else W x :=
  h.vertexProj_apply_signTheory hx h0

/-- **The products of operators `σ^x`**: if reversing the labels of some edges makes a pair of
excitations, then these edges form a path between the two vertices and closed strings: an odd number
of them ends at each of the two vertices and an even number at each other vertex. -/
theorem prod_vert_of_createsExcitations
    (hx : x ∈ L.groundSpace (signTheory w) (signBraiding w) b) (h0 : x ≠ 0) {ε : E → ℤˣ}
    (h : CreatesExcitations L (signTheory w) (signBraiding w) b (edgeFlip w ε) u v) (z : V) :
    ∏ d with Γ.vert d = z, ε (Γ.edge d) = if z = u ∨ z = v then -1 else 1 := by
  have h₁ := (vertexProj_edgeFlip w ε L.trivalent b (vertexProj_of_mem_groundSpace hx z)).symm.trans
    ((vertexProj_apply_signTheory b w h hx h0).2 z)
  have hne : edgeFlip w ε x ≠ 0 := (edgeFlip_eq_zero_iff w ε).not.2 h0
  by_cases hz : z = u ∨ z = v
  · rw [if_pos hz, ite_eq_right_iff] at h₁
    rw [if_pos hz, ← Int.units_ne_iff_eq_neg]
    exact fun h => hne (h₁ h)
  · rw [if_neg hz, ite_eq_left_iff] at h₁
    rw [if_neg hz]
    exact by_contra fun h => hne (h₁ h).symm

end Sign

section Deconfined

variable {X : Type*} [TopologicalSpace X] {S : LatticeIn L X}

/-- An operator that makes a ground state of a ground state, such as `0` or `1`, makes no deconfined
pair. -/
theorem not_createsDeconfinedExcitations_of_apply_mem (hΩ : Ω ∈ L.groundSpace T B b) (h0 : Ω ≠ 0)
    (hW : W Ω ∈ L.groundSpace T B b) : ¬ CreatesDeconfinedExcitations L T B b W u v S :=
  fun h => apply_notMem_groundSpace h.2.1 hΩ h0 hW

/-- **Other excitations stay as they are**: an operator that makes a deconfined pair changes no
value of the term of another vertex, on excited states too. -/
theorem vertexProj_apply_of_createsDeconfinedExcitations
    (h : CreatesDeconfinedExcitations L T B b W u v S) {w : V} (hu : w ≠ u) (hv : w ≠ v) {μ : ℂ}
    (hΩ : T.vertexProj Γ b w Ω = μ • Ω) : T.vertexProj Γ b w (W Ω) = μ • W Ω := by
  have h := DFunLike.congr_fun (h.1.vertexProj w hu hv).eq Ω
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, hΩ, map_smul, eq_comm] at h

/-- A deconfined pair violates no terms but those at its two vertices. -/
theorem apply_eq_of_createsDeconfinedExcitations (h : CreatesDeconfinedExcitations L T B b W u v S)
    (hΩ : Ω ∈ L.groundSpace T B b) :
    (∀ w, w ≠ u → w ≠ v → T.vertexProj Γ b w (W Ω) = W Ω) ∧
      ∀ p, u ∉ L.plaquetteVertices p → v ∉ L.plaquetteVertices p →
        L.plaquetteOp T B b p (W Ω) = W Ω := by
  refine ⟨fun w hw hw' => vertexProj_apply_eq_of_commute (h.1.vertexProj w hw hw') hΩ,
    fun p hp hp' => ?_⟩
  have h' := DFunLike.congr_fun (h.1.plaquetteOp p hp hp').eq Ω
  rw [mul_apply_eq_comp, mul_apply_eq_comp, plaquetteOp_of_mem_groundSpace hΩ] at h'
  exact h'.symm

/-- The order of the vertices does not matter. -/
theorem createsDeconfinedExcitations_comm : CreatesDeconfinedExcitations L T B b W u v S ↔
    CreatesDeconfinedExcitations L T B b W v u S := by
  have key {u v : V} (h : CreatesDeconfinedExcitations L T B b W u v S) :
      CreatesDeconfinedExcitations L T B b W v u S :=
    ⟨⟨fun w hv hu => h.1.vertexProj w hu hv, fun p hv hu => h.1.plaquetteOp p hu hv⟩,
      createsExcitations_comm.1 h.2.1, by
        simpa only [LaysDeconfinedString, Sym2.eq_swap (a := v)] using h.2.2⟩
  exact ⟨key, key⟩

/-- A factor does not matter. -/
theorem createsDeconfinedExcitations_smul_iff {a : ℂ} (ha : a ≠ 0) :
    CreatesDeconfinedExcitations L T B b (a • W) u v S ↔
      CreatesDeconfinedExcitations L T B b W u v S := by
  have key {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {a : ℂ} (ha : a ≠ 0)
      (h : CreatesDeconfinedExcitations L T B b W u v S) :
      CreatesDeconfinedExcitations L T B b (a • W) u v S := by
    obtain ⟨h₁, h₂, n, K, i, C, w, s, c, hC, hC', he, hs, hW⟩ := h
    exact ⟨⟨fun w hu hv => (h₁.vertexProj w hu hv).smul_left a,
      fun p hu hv => (h₁.plaquetteOp p hu hv).smul_left a⟩, (createsExcitations_smul_iff ha).2 h₂,
      n, K, i, C, w, s, a * c, hC, hC', he, hs, fun Ω hΩ => by
        rw [smul_apply, hW Ω hΩ, smul_smul]⟩
  refine ⟨fun h => ?_, key ha⟩
  have h := key (inv_ne_zero ha) h
  rwa [inv_smul_smul₀ ha] at h

variable [Fintype P]

/-- **The energy of a deconfined pair** is at most the number of the terms at its two vertices,
however far apart these are. -/
theorem inner_hamiltonian_le (h : CommutesExceptAt L T B b W u v)
    (hΩ : Ω ∈ L.groundSpace T B b) : (inner ℂ (W Ω) (L.hamiltonian T B b (W Ω))).re ≤
      ((2 + {p | u ∈ L.plaquetteVertices p ∨ v ∈ L.plaquetteVertices p}.ncard : ℝ) -
        (Fintype.card V + Fintype.card P)) * ‖W Ω‖ ^ 2 :=
  FurtherTheorems.WalkerWang.inner_hamiltonian_le L B b h.vertexProj
    (fun p hp => h.plaquetteOp p (fun h => hp (Or.inl h)) fun h => hp (Or.inr h)) hΩ

/-- **A deconfined pair of vertex defects is an eigenstate.** If `B_v = -1` at the two vertices, as
in the toric code, then its energy exceeds that of the ground states by the number of the terms at
the two vertices. So it does not depend on their distance. -/
theorem hamiltonian_apply_eq (h : CreatesDeconfinedExcitations L T B b W u v S)
    (hΩ : Ω ∈ L.groundSpace T B b) (hu : T.vertexProj Γ b u (W Ω) = 0)
    (hv : T.vertexProj Γ b v (W Ω) = 0) :
    L.hamiltonian T B b (W Ω) =
      ((2 + {p | u ∈ L.plaquetteVertices p ∨ v ∈ L.plaquetteVertices p}.ncard : ℂ) -
        (Fintype.card V + Fintype.card P)) • W Ω :=
  FurtherNotions.BoundaryStrings.hamiltonian_apply_eq (ne_of_createsExcitations h.2.1)
    h.1.vertexProj h.1.plaquetteOp hΩ hu hv

end Deconfined

section Closed

variable {D : Type} {V E F P Q X : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype P] [TopologicalSpace X] {Γ : CombinatorialMapB D V E F}
  {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}} {S : LatticeIn L X}
  (hS : S.outside = ∅)
include hS

/-- **All excitations of a modular model are confined in a closed manifold**: no operator makes a
deconfined pair, as there is no boundary surface on which it could lie. -/
theorem not_createsDeconfinedExcitations_of_outside_eq_empty {M : Type} [Fintype M] [DecidableEq M]
    {T : FusionTheory M} {B : T.Braiding} (hB : B.IsNondegenerate) {u v : V}
    (W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ¬ CreatesDeconfinedExcitations L T B b W u v S := fun h => by
  obtain ⟨g, -, hg⟩ := h.exists_mem_outside hB (Or.inl rfl)
  exact Set.notMem_empty _ (hS ▸ hg)

/-- **In a closed manifold** every open string of the toric code makes a deconfined pair, and no
string of the semion model does, however short it is. -/
theorem createsDeconfinedExcitations_sign_iff {K : PlaquetteCurves Γ Q} {i : P → Q}
    (C : BulkPath L K i) (hC : C.IsOpenPath) (w : Bool) :
    CreatesDeconfinedExcitations L (signTheory w) (signBraiding w) b
      (C.op _ (signBraiding w) b (-1)) C.source C.target S ↔ w = false := by
  cases w
  · exact iff_of_true (C.createsDeconfinedExcitations_op S hC (by decide)
      ((FurtherTheorems.WalkerWang.Sanity.isTransparent_signBraiding false).2 rfl)) rfl
  · exact iff_of_false (not_createsDeconfinedExcitations_of_outside_eq_empty hS
      (FusionTheory.NondegenerateTest.isNondegenerate_semion FusionTheory.semionBraiding) _)
        (by decide)

end Closed

section Short

open Prism

set_option synthInstance.maxSize 4000 in
/-- **A short string in one three-cell.** In a prism the string `inOnly` threads no face, and every
face passes one of its ends. So its operator commutes with the Hamiltonian except at its ends in
every model. But its pair is deconfined in the toric code only, not in the semion model. -/
theorem createsDeconfinedExcitations_inOnly_iff :
    ∃ S : LatticeIn faces faces.cellulatedSpace, ∀ (w : Bool)
      (b : {dir : Fin 9 → Fin 18 // graph.IsBranching dir}),
        CommutesExceptAt faces (signTheory w) (signBraiding w) b
          (inOnly.op _ (signBraiding w) b (-1)) inOnly.source inOnly.target ∧
        (CreatesDeconfinedExcitations faces (signTheory w) (signBraiding w) b
          (inOnly.op _ (signBraiding w) b (-1)) inOnly.source inOnly.target S ↔ w = false) := by
  obtain ⟨S, hS⟩ := exists_latticeIn isCellulation_faces once_faces
  obtain ⟨C, hC, -⟩ := FurtherTheorems.WalkerWang.Sanity.exists_inOnly
  refine ⟨S, fun w b => ⟨⟨fun v hv hv' => inOnly.commute_op_vertexProj _ _ b (-1) hv hv',
    fun p hp hp' => ?_⟩, ?_⟩⟩
  · rw [mem_plaquetteVertices] at hp hp'
    have key : ∀ p, (∃ x, faceAt x = p ∧ graph.vert x.1 = inOnly.source) ∨
        ∃ x, faceAt x = p ∧ graph.vert x.1 = inOnly.target := by decide +kernel
    exact ((key p).elim hp hp').elim
  · rw [← hC]
    exact createsDeconfinedExcitations_sign_iff hS C
      (hC ▸ ⟨by decide +kernel, by decide +kernel⟩) w

end Short

section Surface

/-- **The strings just above the surface make deconfined pairs**, for every theory and every label
other than the unit. -/
theorem createsDeconfinedExcitations_surfacePath {X : Type*} [TopologicalSpace X]
    {S : LatticeIn L X} {K : PlaquetteCurves Γ Q} {i : P → Q} {q : Q} (C : SurfacePath S K i q)
    (hC : C.IsOpenPath) {s : M} (hs : s ≠ T.one) :
    CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target S :=
  ⟨C.commutesExceptAt_op S.once,
    C.createsExcitations_op (C.isAbove.imp fun _ h => h.1) S.hasPassage S.once hC hs⟩

open LongTorus

/-- At most six two-cells of a long solid torus pass a vertex. -/
theorem ncard_plaquettes_torus_le {n : ℕ} (v : ZMod (n + 3) × Bool × Bool) :
    {p | v ∈ (TorusLattice.curves n).plaquetteVertices p}.ncard ≤ 6 := by
  refine (Set.ncard_le_ncard (t := ((({v.1, v.1 - 1} : Finset (ZMod (n + 3))) ×ˢ Finset.univ :
    Finset (ZMod (n + 3) × Fin 3)) : Set _)) fun p hp => ?_).trans ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    obtain ⟨m, rfl⟩ := (TorusLattice.curves n).mem_loop_iff_iterate.1 hx
    obtain ⟨r, hr, h⟩ := row_of_iterate m p
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
    rw [h, Finset.mem_insert, Finset.mem_singleton]
    obtain rfl | rfl := hr
    · exact Or.inl (by rw [Int.cast_zero, add_zero]; rfl)
    · exact Or.inr (by rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]; rfl)
  · rw [Set.ncard_coe_finset, Finset.card_product]
    exact Nat.mul_le_mul_right 3 Finset.card_le_two

/-- **In a solid torus their ends can be as far apart as one likes**, with at most twelve two-cells
there, which bound the energy. -/
theorem exists_createsDeconfinedExcitations_torus {M : Type} [Fintype M] [DecidableEq M]
    {T : FusionTheory M} (B : T.Braiding) {s : M} (hs : s ≠ T.one) {l : ℕ} (hl : l ≠ 0)
    (b : {dir : _ // (hexagons (2 * l)).IsBranching dir}) :
    ∃ W u v, CreatesDeconfinedExcitations (TorusLattice.curves (2 * l)) T B b W u v
        (TorusLattice.lattice (2 * l)) ∧
      {p | u ∈ (TorusLattice.curves (2 * l)).plaquetteVertices p ∨
        v ∈ (TorusLattice.curves (2 * l)).plaquetteVertices p}.ncard ≤ 12 ∧
      ∀ γ, (hexagons (2 * l)).IsPath γ u v → l < γ.length := by
  obtain ⟨C, -, hC⟩ := SurfacePathTest.exists_long_path hl
  refine ⟨_, _, _, createsDeconfinedExcitations_surfacePath C ⟨fun h => ?_, fun h =>
    absurd (hC [] h) (Nat.not_lt_zero _)⟩ hs, (Set.ncard_union_le _ _).trans (add_le_add
      (ncard_plaquettes_torus_le _) (ncard_plaquettes_torus_le _)), hC⟩
  have := hC [(hexagons (2 * l)).flip C.start.1]
    ⟨C.source_eq.symm, by rw [C.target_eq, h, (hexagons (2 * l)).flip_flip]; rfl⟩
  exact hl (Nat.lt_one_iff.1 this)

end Surface

section Toric

variable {D V E F P Q X : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [TopologicalSpace X] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
  {K : PlaquetteCurves Γ Q} {i : P → Q} (S : LatticeIn L X) (C : BulkPath L K i)
  (hC : C.IsOpenPath) (b : {dir : E → D // Γ.IsBranching dir})
include S hC

/-- **The string operators of the source**: in the toric code the product of the operators `σ^x` of
the edges along an open path makes a deconfined pair at the two ends of the path. -/
theorem createsDeconfinedExcitations_edgeFlip : CreatesDeconfinedExcitations L (signTheory false)
    (signBraiding false) b (edgeFlip false (pathSign C.toStringPath (-1))) C.source C.target S := by
  obtain ⟨-, h, n, K', i', C', w, s, a, hC', hne, he, hs, hW⟩ :=
    C.createsDeconfinedExcitations_op (b := b) S hC (s := (-1 : ℤˣ)) (by decide)
      ((FurtherTheorems.WalkerWang.Sanity.isTransparent_signBraiding false).2 rfl)
  have hflip {Ω} (hΩ : ∀ v, (signTheory false).vertexProj Γ b v Ω = Ω) :=
    (C.op_toric_apply (b := b) (s := -1) hC.1 fun v _ => hΩ v).symm
  refine ⟨(commutesExceptAt_edgeFlip_iff S.once).2 fun v hv hv' => by_contra fun hodd => ?_,
    (createsExcitations_congr fun _ hΩ => hflip (vertexProj_of_mem_groundSpace hΩ)).2 h,
    n, K', i', C', w, s, a, hC', hne, he, hs, fun Ω hΩ =>
      (hflip (vertexProj_of_mem_groundSpace hΩ)).trans (hW Ω hΩ)⟩
  -- an odd number of edges of the path at `v` would violate `v`
  let x : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory false).SiteBasis Γ x) :=
    EuclideanSpace.single (signConfig false 1) 1
  have hx v : (signTheory false).vertexProj Γ b v x = x :=
    vertexProj_eq_self_of_forall fun c hc => by
      obtain rfl : c = signConfig false 1 :=
        by_contra fun h => hc ((PiLp.single_apply ..).trans (if_neg h))
      exact (isAdmissibleAt_signConfig_iff false L.trivalent b 1 v).2 (by simp)
  have h₁ := vertexProj_edgeFlip false (pathSign C.toStringPath (-1)) L.trivalent b (hx v)
  have h₂ := DFunLike.congr_fun (C.commute_op_vertexProj _ (signBraiding false) b (-1) hv hv').eq x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hx, ← hflip hx, h₁, if_neg hodd] at h₂
  exact (PiLp.single_eq_zero_iff ..).not.2 one_ne_zero ((edgeFlip_eq_zero_iff false _).1 h₂)

/-- **These defects are exact eigenstates**, and their energy exceeds that of the ground states by
the number of the terms at the two ends. -/
theorem hamiltonian_edgeFlip_apply [Fintype P]
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory false).SiteBasis Γ x)}
    (hΩ : Ω ∈ L.groundSpace (signTheory false) (signBraiding false) b) :
    let x := edgeFlip false (pathSign C.toStringPath (-1)) Ω
    L.hamiltonian (signTheory false) (signBraiding false) b x =
      ((2 + {p | C.source ∈ L.plaquetteVertices p ∨ C.target ∈ L.plaquetteVertices p}.ncard : ℂ) -
        (Fintype.card V + Fintype.card P)) • x := by
  obtain rfl | h0 := eq_or_ne Ω 0
  · simp
  have h := createsDeconfinedExcitations_edgeFlip S C hC b
  have hv := (vertexProj_apply_signTheory b false h.2.1 hΩ h0).2
  exact hamiltonian_apply_eq h hΩ ((hv _).trans (if_pos (.inl rfl)))
    ((hv _).trans (if_pos (.inr rfl)))

end Toric

section Bridge

open CombinatorialMapB.Dumbbell

/-- **Reversing the label of a bridge** commutes with the Hamiltonian except at the two ends of the
bridge. With only one of them excepted it does not. -/
theorem commutesExceptAt_bridgeFlip_iff (w : Bool) (u v : Fin 2) :
    CommutesExceptAt (ofSystem loopSystem) (signTheory w) (signBraiding w) dumbbellBranching
      (bridgeFlip w) u v ↔ u ≠ v := by
  have hp : ∀ p, 0 ∈ (ofSystem loopSystem).plaquetteVertices p := fun p =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨_,
      (ofSystem loopSystem).mem_loop_iff_iterate.2 ⟨0, rfl⟩, rfl⟩)
  constructor
  · rintro h rfl
    obtain ⟨Ω, hΩ, h0⟩ := exists_groundState_ne_zero (signBraiding w) loopSystem dumbbellBranching
      (l := [0]) (by decide) (List.pairwise_singleton _ _)
    obtain ⟨z, hz⟩ : ∃ z, z ≠ u := exists_ne u
    exact vertexProj_bridgeFlip_ne w z (vertexProj_of_mem_groundSpace hΩ z) h0
      (vertexProj_apply_eq_of_commute (h.vertexProj z hz hz) hΩ)
  · refine fun huv => ⟨fun z hz hz' => by omega, fun p hu hv => ?_⟩
    have hu : u ≠ 0 := fun h => hu (h ▸ hp p)
    have hv : v ≠ 0 := fun h => hv (h ▸ hp p)
    omega

end Bridge

section Tadpoles

open AdditionalLemmas.WalkerWang AdditionalLemmas.WalkerWang.LinkedGraph FusionTheory

/-- **Two vertex defects that no string joins.** Two operators make a loop of Fibonacci anyons with
a tail near each of two vertices. They violate the terms of these two vertices alone. But they leave
the two links between the vertices as they are, so they make no pair. -/
theorem not_createsExcitations_tadpoles (B : fibonacci.Braiding) :
    (∀ Ω ∈ cells.groundSpace fibonacci B branching, Ω ≠ 0 → ∀ v,
      fibonacci.vertexProj graph branching v ((tadpole false * tadpole true) Ω) ≠
        (tadpole false * tadpole true) Ω ↔ v = 0 ∨ v = 5) ∧
      ¬ CreatesExcitations cells fibonacci B branching (tadpole false * tadpole true) 0 5 := by
  refine ⟨fun Ω hΩ h0 => vertexProj_tadpoles_ne_iff hΩ h0, ?_⟩
  rintro ⟨⟨n, K, i, C, s, a, -, hC, he, hW⟩, -⟩
  obtain ⟨Ω, hΩ, h0⟩ := exists_groundState fibonacci B
  exact tadpoles_apply_ne_smul_op C hC.1 he s a hΩ h0 (hW Ω hΩ)

end Tadpoles

section Rim

open Rim

variable (l : ℕ)

/-- A string round the rim of a disc makes excitations at its ends. -/
theorem createsExcitations_rim (w : Bool) : CreatesExcitations (cells (l + 1)) (signTheory w)
    (signBraiding w) (branching (l + 1))
    ((bulkPath l).op _ (signBraiding w) (branching (l + 1)) (-1)) (bulkPath l).source
    (bulkPath l).target :=
  (bulkPath l).createsExcitations_op (bulkPath l).isSubsystem (isCellulation_cells (n := l + 1)).1
    (fun p x hx y hy _ _ he => eq_of_edge_eq (n := l + 1) p (x := x) (y := y) hx hy he)
    (ends_path l) (by decide +revert)

/-- In the toric code the string commutes with the Hamiltonian except at its ends. -/
theorem commutesExceptAt_rim : CommutesExceptAt (cells (l + 1)) (signTheory false)
    (signBraiding false) (branching (l + 1))
    ((bulkPath l).op _ (signBraiding false) (branching (l + 1)) (-1))
    (bulkPath l).source (bulkPath l).target :=
  (bulkPath l).commutesExceptAt_op
    (fun p x hx y hy _ _ he => eq_of_edge_eq (n := l + 1) p (x := x) (y := y) hx hy he)
    ((FurtherTheorems.WalkerWang.Sanity.isTransparent_signBraiding false).2 rfl)

variable {l} in
/-- In the semion model the string commutes with the Hamiltonian not only at its ends. -/
theorem commutesExceptAt_rim_iff (hl : 0 < l) (w : Bool) : CommutesExceptAt (cells (l + 1))
    (signTheory w) (signBraiding w) (branching (l + 1))
    ((bulkPath l).op _ (signBraiding w) (branching (l + 1)) (-1)) (bulkPath l).source
    (bulkPath l).target ↔ w = false :=
  ((bulkPath l).commutesExceptAt_op_iff
    (fun p x hx y hy _ _ he => eq_of_edge_eq (n := l + 1) p (x := x) (y := y) hx hy he)
    (ends_path l) (by decide +revert) ⟨_, some_mem_threaded hl⟩).trans
      (FurtherTheorems.WalkerWang.Sanity.isTransparent_signBraiding w)

variable {l} in
/-- **A string round the rim of a disc** threads squares: its ends are deconfined in the toric code,
but not in the semion model. -/
theorem createsDeconfinedExcitations_rim_iff {X : Type*} [TopologicalSpace X]
    (S : LatticeIn (cells (l + 1)) X) (hl : 0 < l) (w : Bool) : CreatesDeconfinedExcitations
    (cells (l + 1)) (signTheory w) (signBraiding w) (branching (l + 1))
    ((bulkPath l).op _ (signBraiding w) (branching (l + 1)) (-1)) (bulkPath l).source
    (bulkPath l).target ↔ w = false :=
  ((bulkPath l).createsDeconfinedExcitations_op_iff S (ends_path l) (by decide +revert)
    ⟨_, some_mem_threaded hl⟩).trans (FurtherTheorems.WalkerWang.Sanity.isTransparent_signBraiding w)

/-- **The energy of the excitations** is bounded for all lengths of the string in the toric code. In
the semion model it grows with the length. -/
theorem exists_energy_rim_le_iff (w : Bool) : (∃ c : ℝ, ∀ l,
    ∀ Ω ∈ (cells (l + 1)).groundSpace (signTheory w) (signBraiding w) (branching (l + 1)),
      let x := (bulkPath l).op _ (signBraiding w) (branching (l + 1)) (-1) Ω
      (inner ℂ x ((cells (l + 1)).hamiltonian _ (signBraiding w) (branching (l + 1)) x)).re ≤
        (c - (Fintype.card (ZMod (l + 1 + 3) × Bool) + Fintype.card (Option (ZMod (l + 1 + 3))))) *
          ‖x‖ ^ 2) ↔ w = false := by
  constructor
  · rintro ⟨c, hc⟩
    by_contra hw
    obtain rfl : w = true := by simpa using hw
    obtain ⟨l, Ω, hΩ, h⟩ := exists_lt_energy (s := (-1 : ℤˣ)) (B := signBraiding true) (by decide)
      (fun l _ hΩ _ hp => (bulkPath l).plaquetteOp_op_eq_zero
        (fun p x hx y hy _ _ he => eq_of_edge_eq (n := l + 1) p (x := x) (y := y) hx hy he)
        (FusionTheory.NondegenerateTest.isNondegenerate_semion FusionTheory.semionBraiding)
        (by decide) hΩ hp) c
    exact h.not_ge (hc l Ω hΩ)
  · rintro rfl
    refine ⟨2 + (3 + 3), fun l Ω hΩ => (inner_hamiltonian_le (commutesExceptAt_rim l) hΩ).trans ?_⟩
    gcongr
    exact_mod_cast (Set.ncard_union_le _ _).trans
      (add_le_add (ncard_cells_le _ _) (ncard_cells_le _ _))

end Rim

end FurtherNotions.BoundaryStrings.ExcitationsSanity
