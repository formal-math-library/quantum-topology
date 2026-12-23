/-
The Dijkgraaf–Witten state space of the `2`-sphere is one-dimensional.
-/
import Canon.Lemmas.FiniteGauge.CylinderCount
import Canon.Lemmas.FiniteGauge.StateSumWeight
import Canon.Lemmas.FiniteGauge.TransgressionSphere
import Canon.Lemmas.Triangulation.SimplexBoundary

/-!
# The state space of the `2`-sphere

The image of the Dijkgraaf–Witten state sum of a triangulated cylinder over the boundary of the
`3`-simplex, a triangulation of the `2`-sphere, has dimension one, for every finite group and
every `3`-cocycle: the sphere carries one bundle up to isomorphism, and its automorphisms, the
constant functions to the group, act trivially on its line.

## Main results

* `TriangulationB.Orientation.sum_sign_eq_zero`: the signs of the triangles of an oriented
  triangulated surface add up to zero.
* `FiniteGauge.PrincipalBundleB.transgressionPhase_movePoints_const`: the transgression phase
  between points with the trivial colouring and the same points moved by a constant is `1`.
* `TriangulationB.Cylinder.finrank_range_stateSum_eq_one`: the image of the state sum has
  dimension one over a triangulation on which every flat colouring is a gauge transform of the
  trivial one and the edges connect the vertices.
* `TriangulationB.simplexBoundaryB.exists_flatColouring_eq_inv_mul`,
  `TriangulationB.simplexBoundaryB.exists_forall_eq_of_edge`: the boundary of the `3`-simplex is
  such a triangulation.
* `TriangulationB.Cylinder.finrank_range_stateSum_of_faces_iff`,
  `TriangulationB.Cylinder.finrank_range_stateSum_simplexBoundary`: the state space of the
  `2`-sphere has dimension one.
-/

universe u v

open MulOpposite Simplicial

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X}

/-- The signs of the triangles of an oriented triangulated surface add up to zero: the constant
function `1` on the ordered triangles is the coboundary of the constant function `1` on the
ordered edges. -/
theorem Orientation.sum_sign_eq_zero (o : T.Orientation 2) :
    ∑ s : T.Simplex 2, ((o.sign s : ℤˣ) : ℤ) = 0 := by
  have h := o.sum_zsmul_singularCoboundary (A := ℤ) (d := 1) (fun _ => 1)
  simpa [AlgebraicTopology.singularCoboundary_one_apply] using h

end TriangulationB

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The weight of the prism over a singular triangle between a choice of points and the same
choice moved by a constant `g`, when the transports along the edges `01` and `12` of the
triangle are trivial: `ω (g, 1, 1) * ω (1, g, 1)⁻¹ * ω (1, 1, g)`. -/
theorem prismWeight_movePoints_const (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (S : ∀ x, P.proj ⁻¹' {x}) (g : Γ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌)
    (h01 : P.transport S (SingularSimplex.vertexPath σ 0 1) = 1)
    (h12 : P.transport S (SingularSimplex.vertexPath σ 1 2) = 1) :
    P.prismWeight ω S (P.movePoints S fun _ => g) σ = ω g 1 1 * (ω 1 g 1)⁻¹ * ω 1 1 g := by
  have hd : ∀ x, P.gaugeDiff S (P.movePoints S fun _ => g) x = g := fun x =>
    (P.gaugeDiff_eq_iff S _ x g).2 rfl
  have ht : ∀ {x y : X} (γ : Path x y),
      P.transport (P.movePoints S fun _ => g) γ = g⁻¹ * P.transport S γ * g := fun γ =>
    P.transport_smul S (fun _ => g) γ
  unfold prismWeight
  rw [hd, hd, hd, ht, ht, h01, h12, mul_one, inv_mul_cancel]

/-- **The transgression phase of a constant move.**  Over a space with an oriented
triangulation, let `S` be a choice of a point in every fibre of a principal bundle for which
the colouring of the bundle is trivial.  Then the transgression phase between `S` and `S` moved
by a constant `g` is `1`: every prism has the same weight, and the signs of the triangles add
up to zero. -/
theorem transgressionPhase_movePoints_const (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) (S : ∀ x, P.proj ⁻¹' {x})
    (hS : ∀ e : T.Simplex 1, P.colouring T (P.vertexPoints T S) e = 1) (g : Γ) :
    P.transgressionPhase ω o S (P.movePoints S fun _ => g) = 1 := by
  have hw : ∀ s : T.Simplex 2, P.prismWeight ω S (P.movePoints S fun _ => g) s.toSSet =
      ω g 1 1 * (ω 1 g 1)⁻¹ * ω 1 1 g := fun s =>
    P.prismWeight_movePoints_const ω S g s.toSSet
      ((P.colouring_edge_eq_transport T S s 0 1 (by decide)).symm.trans (hS _))
      ((P.colouring_edge_eq_transport T S s 1 2 (by decide)).symm.trans (hS _))
  unfold transgressionPhase
  rw [finprod_congr fun s => by rw [hw s], finprod_eq_prod_of_fintype]
  have h := map_prod (zpowersHom Circle (ω g 1 1 * (ω 1 g 1)⁻¹ * ω 1 1 g))
    (fun s : T.Simplex 2 => Multiplicative.ofAdd ((o.sign s : ℤˣ) : ℤ)) Finset.univ
  rw [← ofAdd_sum, o.sum_sign_eq_zero] at h
  exact h.symm.trans (zpow_zero _)

end PrincipalBundleB

end FiniteGauge

namespace TriangulationB

namespace Cylinder

open FiniteGauge FiniteGauge.PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- **A one-dimensional state space.**  Let `T` be a triangulation without simplices of
dimension greater than `2`, oriented by `o`, such that every flat colouring of `T` is a gauge
transform `h_a⁻¹ * h_b` of the trivial one and every function on the vertices that takes the
same value at the two ends of every edge is constant.  Then for every triangulated cylinder `C`
over `T` with an orientation `ε`, every finite group `Γ` and every circle-valued `3`-cocycle
`ω` of `Γ`, the image of the state sum of `C` has dimension one. -/
theorem finrank_range_stateSum_eq_one [Finite Γ] {T : TriangulationB X} {o : T.Orientation 2}
    (hT : ∀ s ∈ T.faces, s.card ≤ 3)
    (h1 : ∀ γ : T.FlatColouring Γ, ∃ h : Fin T.numVertices → Γ,
      ∀ e : T.Simplex 1, γ e = (h (e.vertex 0))⁻¹ * h (e.vertex 1))
    (h2 : ∀ k : Fin T.numVertices → Γ, (∀ e : T.Simplex 1, k (e.vertex 0) = k (e.vertex 1)) →
      ∃ g, ∀ i, k i = g)
    (C : T.Cylinder) (ε : C.Orientation o) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    Module.finrank ℂ (LinearMap.range (C.stateSum ε ω)) = 1 := by
  classical
  let γ₁ : T.FlatColouring Γ := ⟨fun _ => 1, fun _ => mul_one 1⟩
  obtain ⟨P, t₀, hP⟩ := exists_colouring_eq T γ₁
  have hZ := C.stateSum_apply_colouring hT ε hω
  have hrange := (isIdempotentElem_and_range_of_apply_colouring hω o _ hZ).2
  have hA : Finite (∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :=
    haveI := fun i => P.finite_fiber (T.toHomeomorph (T.complex.vertex i))
    inferInstance
  set S₀ := P.extendPoints T t₀ with hS₀
  have hS₀v : P.vertexPoints T S₀ = t₀ := P.vertexPoints_extendPoints T t₀
  have hcol₀ : ∀ e : T.Simplex 1, P.colouring T (P.vertexPoints T S₀) e = 1 := fun e => by
    rw [hS₀v, hP]
  -- the phase from points with the trivial colouring to `t₀` is `1`
  have hphase : ∀ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
      P.colouring T t' = γ₁ → P.framingPhase ω o t' t₀ = 1 := by
    intro t' ht'
    have hk : ∀ i, ∃ k : Γ, (t' i : P.TotalSpace) = op k • (t₀ i : P.TotalSpace) := fun i => by
      obtain ⟨g, hg⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
        ((t' i).2.trans (t₀ i).2.symm)
      exact ⟨unop g, by rw [op_unop]; exact hg.symm⟩
    choose k hk using hk
    have hedge : ∀ e : T.Simplex 1, k (e.vertex 0) = k (e.vertex 1) := by
      intro e
      have h := P.colouring_smul T t₀ t' k hk e
      rw [ht', hP] at h
      change (1 : Γ) = (k (e.vertex 0))⁻¹ * 1 * k (e.vertex 1) at h
      rw [mul_one] at h
      exact inv_mul_eq_one.mp h.symm
    obtain ⟨g, hg⟩ := h2 k hedge
    unfold framingPhase
    rw [P.transgressionPhase_congr ω o (S₁ := P.movePoints S₀ fun _ => g) (S₁' := S₀) ?_
        (fun _ => rfl),
      P.transgressionPhase_symm hω, P.transgressionPhase_movePoints_const ω o S₀ hcol₀ g, inv_one]
    intro i
    apply Subtype.ext
    have e1 : (P.extendPoints T t' (T.toHomeomorph (T.complex.vertex i)) : P.TotalSpace) = t' i :=
      congrArg Subtype.val (congrFun (P.vertexPoints_extendPoints T t') i)
    have e2 : (S₀ (T.toHomeomorph (T.complex.vertex i)) : P.TotalSpace) = t₀ i :=
      congrArg Subtype.val (congrFun hS₀v i)
    rw [e1, hk i, hg i]
    change _ = op g • (S₀ _ : P.TotalSpace)
    rw [e2]
  -- the image of the indicator function of the trivial colouring does not vanish there
  let δ : T.FlatColouring Γ → ℂ := fun γ => if γ = γ₁ then 1 else 0
  have hne : C.stateSum ε ω δ γ₁ ≠ 0 := by
    have hcard : (Nat.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← hP, hZ]
    refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero hcard)) ?_
    have hterm : ∀ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
        (P.framingPhase ω o t' t₀ : ℂ) * δ (P.colouring T t') =
          if P.colouring T t' = γ₁ then 1 else 0 := by
      intro t'
      by_cases h : P.colouring T t' = γ₁
      · rw [hphase t' h]
        simp [δ, h]
      · simp [δ, h]
    have := Fintype.ofFinite (∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)})
    rw [finsum_congr hterm, finsum_eq_sum_of_fintype, Finset.sum_boole, Nat.cast_ne_zero]
    exact Finset.card_ne_zero.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
  -- a function of the image that vanishes at the trivial colouring vanishes
  have hzero : ∀ f ∈ LinearMap.range (C.stateSum ε ω), f γ₁ = 0 → f = 0 := by
    intro f hf hf0
    have hf' := (Set.ext_iff.mp hrange f).mp hf
    funext γ
    obtain ⟨h, hh⟩ := h1 γ
    let t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)} := fun i =>
      ⟨op (h i) • (t₀ i : P.TotalSpace), (P.isQuotientCoveringMap.map_smul _).trans (t₀ i).2⟩
    have hγ : P.colouring T t' = γ := FlatColouring.ext' fun e => by
      rw [P.colouring_smul T t₀ t' h (fun _ => rfl) e, hP, hh e]
      change (h (e.vertex 0))⁻¹ * 1 * h (e.vertex 1) = _
      rw [mul_one]
    have key := hf' P S₀ (P.extendPoints T t')
    rw [P.vertexPoints_extendPoints, hS₀v, hγ, hP, hf0, mul_zero] at key
    exact key
  rw [finrank_eq_one_iff']
  refine ⟨⟨C.stateSum ε ω δ, LinearMap.mem_range_self _ _⟩, fun h => hne ?_, fun w => ?_⟩
  · rw [show C.stateSum ε ω δ = 0 from congrArg Subtype.val h]
    rfl
  · refine ⟨w.1 γ₁ / C.stateSum ε ω δ γ₁, Subtype.ext ?_⟩
    have hmem : (w.1 γ₁ / C.stateSum ε ω δ γ₁) • C.stateSum ε ω δ - w.1 ∈
        LinearMap.range (C.stateSum ε ω) :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)) w.2
    have h0 := hzero _ hmem (by
      change (w.1 γ₁ / C.stateSum ε ω δ γ₁) * C.stateSum ε ω δ γ₁ - w.1 γ₁ = 0
      rw [div_mul_cancel₀ _ hne, sub_self])
    exact sub_eq_zero.mp h0

end Cylinder

end TriangulationB

namespace TriangulationB

namespace simplexBoundaryB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]
  {K : AbstractSimplicialComplex (Fin 4)}
  (hK : ∀ s : Finset (Fin 4), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
  (e : K.stdRealization ≃ₜ X)

include hK in
/-- Two vertices of the boundary of the `3`-simplex span an edge. -/
theorem pair_mem_faces_of_lt {a b : Fin 4} (h : a < b) : {a, b} ∈ K.faces :=
  (hK _).2 ⟨Finset.insert_nonempty _ _, fun h' => by
    have h4 := congrArg Finset.card h'
    rw [Finset.card_pair h.ne, Finset.card_univ, Fintype.card_fin] at h4
    exact absurd h4 (by decide)⟩

/-- Three vertices `a < b < c` are three. -/
theorem card_triple_of_lt {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset (Fin 4)).card = 3 :=
  Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩

include hK in
/-- Three vertices of the boundary of the `3`-simplex span a triangle. -/
theorem triple_mem_faces_of_lt {a b c : Fin 4} (hab : a < b) (hbc : b < c) :
    {a, b, c} ∈ K.faces :=
  (hK _).2 ⟨Finset.insert_nonempty _ _, fun h' => by
    have h4 := congrArg Finset.card h'
    rw [card_triple_of_lt hab hbc, Finset.card_univ, Fintype.card_fin] at h4
    exact absurd h4 (by decide)⟩

include hK in
/-- **The boundary of the `3`-simplex is combinatorially simply connected**: every flat
colouring `γ` of it is a gauge transform of the trivial one, `γ_ab = h_a⁻¹ * h_b` for a function
`h` on the vertices (the colours of the edges from the vertex `0`). -/
theorem exists_flatColouring_eq_inv_mul (γ : (TriangulationB.ofHomeomorph K e).FlatColouring Γ) :
    ∃ h : Fin 4 → Γ, ∀ t : (TriangulationB.ofHomeomorph K e).Simplex 1,
      γ t = (h (t.vertex 0))⁻¹ * h (t.vertex 1) := by
  classical
  let h : Fin 4 → Γ := fun a =>
    if ha : (0 : Fin 4) < a then
      γ ⟨{0, a}, pair_mem_faces_of_lt hK ha, Finset.card_pair ha.ne⟩
    else 1
  refine ⟨h, fun t => ?_⟩
  have hlt : t.vertex 0 < t.vertex 1 := t.vertex.strictMono (by decide)
  have ht : t.1 = {t.vertex 0, t.vertex 1} := by
    have h2 := Finset.image_orderEmbOfFin_univ t.1 t.2.2
    rw [← h2, show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl, Finset.image_insert,
      Finset.image_singleton]
    rfl
  by_cases h0 : (0 : Fin 4) < t.vertex 0
  · have h1 : (0 : Fin 4) < t.vertex 1 := h0.trans hlt
    let s : (TriangulationB.ofHomeomorph K e).Simplex 2 :=
      ⟨{0, t.vertex 0, t.vertex 1}, triple_mem_faces_of_lt hK h0 hlt, card_triple_of_lt h0 hlt⟩
    have hmono : StrictMono ![(0 : Fin 4), t.vertex 0, t.vertex 1] := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      · exact h0
      · exact hlt
    have hmem : ∀ i, ![(0 : Fin 4), t.vertex 0, t.vertex 1] i ∈ s.1 := by
      intro i
      change ![(0 : Fin 4), t.vertex 0, t.vertex 1] i ∈
        ({0, t.vertex 0, t.vertex 1} : Finset (Fin 4))
      fin_cases i <;> simp
    have hv : ∀ i, s.vertex i = ![(0 : Fin 4), t.vertex 0, t.vertex 1] i := fun i =>
      (congrFun (Finset.orderEmbOfFin_unique s.2.2 hmem hmono) i).symm
    have hv0 : s.vertex 0 = 0 := hv 0
    have hv1 : s.vertex 1 = t.vertex 0 := hv 1
    have hv2 : s.vertex 2 = t.vertex 1 := hv 2
    have hflat := γ.2 s
    have e01 : s.edge 0 1 (by decide) =
        ⟨{0, t.vertex 0}, pair_mem_faces_of_lt hK h0, Finset.card_pair h0.ne⟩ :=
      Subtype.ext (by
        change ({s.vertex 0, s.vertex 1} : Finset (Fin 4)) = _
        rw [hv0, hv1])
    have e12 : s.edge 1 2 (by decide) = t :=
      Subtype.ext (by
        change ({s.vertex 1, s.vertex 2} : Finset (Fin 4)) = _
        rw [hv1, hv2, ht])
    have e02 : s.edge 0 2 (by decide) =
        ⟨{0, t.vertex 1}, pair_mem_faces_of_lt hK h1, Finset.card_pair h1.ne⟩ :=
      Subtype.ext (by
        change ({s.vertex 0, s.vertex 2} : Finset (Fin 4)) = _
        rw [hv0, hv2])
    rw [e01, e12, e02] at hflat
    change γ t = (h (t.vertex 0))⁻¹ * h (t.vertex 1)
    rw [show h (t.vertex 0) = γ ⟨{0, t.vertex 0}, pair_mem_faces_of_lt hK h0,
        Finset.card_pair h0.ne⟩ from dif_pos h0,
      show h (t.vertex 1) = γ ⟨{0, t.vertex 1}, pair_mem_faces_of_lt hK h1,
        Finset.card_pair h1.ne⟩ from dif_pos h1, ← hflat, inv_mul_cancel_left]
  · have h0' : t.vertex 0 = 0 := le_antisymm (not_lt.mp h0) (Fin.zero_le _)
    have h1 : (0 : Fin 4) < t.vertex 1 := h0' ▸ hlt
    have et : t = ⟨{0, t.vertex 1}, pair_mem_faces_of_lt hK h1, Finset.card_pair h1.ne⟩ :=
      Subtype.ext (by rw [ht, h0'])
    rw [show h (t.vertex 0) = 1 from dif_neg h0,
      show h (t.vertex 1) = γ ⟨{0, t.vertex 1}, pair_mem_faces_of_lt hK h1,
        Finset.card_pair h1.ne⟩ from dif_pos h1, inv_one, one_mul]
    exact congrArg _ et

include hK in
/-- **The boundary of the `3`-simplex is connected**: a function on its vertices that takes the
same value at the two ends of every edge is constant. -/
theorem exists_forall_eq_of_edge {A : Type*} (k : Fin 4 → A)
    (hk : ∀ t : (TriangulationB.ofHomeomorph K e).Simplex 1, k (t.vertex 0) = k (t.vertex 1)) :
    ∃ g, ∀ i, k i = g := by
  refine ⟨k 0, fun i => ?_⟩
  by_cases hi : (0 : Fin 4) < i
  · let t : (TriangulationB.ofHomeomorph K e).Simplex 1 :=
      ⟨{0, i}, pair_mem_faces_of_lt hK hi, Finset.card_pair hi.ne⟩
    obtain ⟨v0, v1⟩ := t.vertex_eq_of_eq_pair hi rfl
    have h := hk t
    rw [v0, v1] at h
    exact h.symm
  · rw [le_antisymm (not_lt.mp hi) (Fin.zero_le _)]

end simplexBoundaryB

namespace Cylinder

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- **The state space of the `2`-sphere is one-dimensional.**  Let the space `X` be triangulated
by the boundary of the `3`-simplex: the complex on four vertices whose faces are the nonempty
proper sets of vertices, with a homeomorphism from its realisation onto `X`.  For every
orientation `o` of this triangulation, every triangulated cylinder `C` over it with an
orientation `ε`, every finite group `Γ` and every circle-valued `3`-cocycle `ω` of `Γ`, the
image of the state sum of `C` has dimension one. -/
theorem finrank_range_stateSum_of_faces_iff [Finite Γ] {K : AbstractSimplicialComplex (Fin 4)}
    (hK : ∀ s : Finset (Fin 4), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) {o : (TriangulationB.ofHomeomorph K e).Orientation 2}
    (C : (TriangulationB.ofHomeomorph K e).Cylinder) (ε : C.Orientation o)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) :
    Module.finrank ℂ (LinearMap.range (C.stateSum ε ω)) = 1 := by
  refine finrank_range_stateSum_eq_one (fun s hs => ?_)
    (simplexBoundaryB.exists_flatColouring_eq_inv_mul hK e)
    (simplexBoundaryB.exists_forall_eq_of_edge hK e) C ε hω
  have h : s.card < (Finset.univ : Finset (Fin 4)).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.2 ((hK s).1 hs).2)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact Nat.lt_succ_iff.1 h

/-- **The state space of the `2`-sphere is one-dimensional.**  For the boundary of the
`3`-simplex with any orientation `o`, every triangulated cylinder `C` over it with an
orientation `ε`, every finite group `Γ` and every circle-valued `3`-cocycle `ω` of `Γ`, the
image of the state sum of `C` has dimension one. -/
theorem finrank_range_stateSum_simplexBoundary [Finite Γ]
    {o : (TriangulationB.simplexBoundaryB 2).Orientation 2}
    (C : (TriangulationB.simplexBoundaryB 2).Cylinder) (ε : C.Orientation o)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) :
    Module.finrank ℂ (LinearMap.range (C.stateSum ε ω)) = 1 :=
  finrank_range_stateSum_of_faces_iff (K := AbstractSimplicialComplex.simplexBoundaryB 2)
    (fun _ => Iff.rfl) (Homeomorph.refl _) C ε hω

end Cylinder

end TriangulationB
