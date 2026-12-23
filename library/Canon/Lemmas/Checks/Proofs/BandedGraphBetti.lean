/-
The first Betti number of a banded graph onto which a disc with holes retracts.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Fills
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Plane

/-!
# The cycles of a banded graph

An open disc with `g` holes retracts by deformation onto a banded graph.  Logarithms of the
powers of `z - p i`, with one point `p i` for each hole, exist on the discs and strips of the
graph and differ by integers at the ends of the strips.  These integers, modulo those that come
from the vertices, are the exponents; so the graph has `g` independent cycles.

## Main results

* `Checks.BandedGraph.forall_iff_of_edges`: the graph is connected;
* `Checks.BandedGraph.card_edges_add_one`: edges and vertices give the first Betti number `g`.
-/

noncomputable section

open Set Function Complex ContinuousLog Standardisation Standardisation.Extraction
open scoped Topology Real Manifold ContDiff

namespace Checks.BandedGraph

/-- An open disc with `g` holes is the plane less `g` points. -/
theorem exists_homeomorph_compl_range (g : ℕ) :
    ∃ P : Fin g → ℂ, Injective P ∧
      Nonempty (interior (Manifold3.discWithHoles g) ≃ₜ ((range P)ᶜ : Set ℂ)) := by
  classical
  have hP : Injective fun i : Fin g => ((i : ℕ) : ℂ) := fun i j hij => Fin.ext (by simpa using hij)
  refine ⟨_, hP, ?_⟩
  set P : Fin g → ℂ := fun i => ((i : ℕ) : ℂ)
  set U : TopologicalSpace.Opens ℂ := ⟨(range P)ᶜ, (finite_range P).isClosed.isOpen_compl⟩
  set D : TopologicalSpace.Opens ℂ := ⟨interior (Manifold3.discWithHoles g), isOpen_interior⟩
  have hU : Surface.IsOfType U 0 0 (g + 1) := by
    have h1 := Surface.isOfType_complex.compl_finset (Finset.univ.image P)
    rw [Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin,
      Nat.add_comm] at h1
    refine h1.of_homeomorph (Homeomorph.setCongr (s := {z | z ∉ Finset.univ.image P}) ?_)
    ext z
    simp [U]
  obtain ⟨Φ, -⟩ := Surface.exists_diffeomorph_of_isOfType_punctured
    (PlanarDomain.planeOrientation.restrictOpens D) (PlanarDomain.planeOrientation.restrictOpens U)
    (Checks.Handlebody.isOfType_interior_discWithHoles g) hU
  exact ⟨Φ.toHomeomorph⟩

/-- The coordinate avoids the points. -/
theorem sub_ne_zero_of_range {F : Type*} {g : ℕ} {P : Fin g → ℂ} {E : F → ℂ}
    (hEr : range E = (range P)ᶜ) (x : F) (i : Fin g) : E x - P i ≠ 0 := fun h => by
  have hx : E x ∈ (range P)ᶜ := hEr ▸ mem_range_self x
  exact hx ⟨i, (sub_eq_zero.1 h).symm⟩

section Coordinate

variable {F : Type*} [TopologicalSpace F] {g : ℕ} {P : Fin g → ℂ} {E : F → ℂ}

/-- The inverse of the coordinate is continuous off the points. -/
theorem continuousOn_invFun [Nonempty F] (hEe : Topology.IsEmbedding E)
    (hEr : range E = (range P)ᶜ) : ContinuousOn (invFun E) (range P)ᶜ := by
  rw [← hEr, hEe.toIsInducing.continuousOn_iff]
  refine continuousOn_id.congr ?_
  rintro _ ⟨x, rfl⟩
  simp only [comp_apply, leftInverse_invFun hEe.injective x, id]

/-- The powers are continuous on the surface. -/
theorem continuous_prod_zpow (hEe : Topology.IsEmbedding E) (hEr : range E = (range P)ᶜ)
    (n : Fin g → ℤ) : Continuous fun x => ∏ i, (E x - P i) ^ n i :=
  continuous_finsetProd _ fun i _ => (hEe.continuous.sub continuous_const).zpow₀ _ fun x =>
    Or.inl (sub_ne_zero_of_range hEr x i)

end Coordinate

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE}

/-- **The graph is connected**: a property of vertices which every edge carries from one end to
the other holds for all vertices or for none. -/
theorem forall_iff_of_edges (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) {p : Fin nV → Prop}
    (hp : ∀ e, p (G.ends e false) ↔ p (G.ends e true)) (v w : Fin nV) : p v ↔ p w := by
  obtain ⟨P, -, ⟨h₀⟩⟩ := exists_homeomorph_compl_range g
  obtain ⟨h₁⟩ := hF
  have := (h₁.trans h₀).symm.t2Space
  have hU : IsPreconnected ((range P)ᶜ : Set ℂ) :=
    ((countable_range P).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
  have := Subtype.preconnectedSpace hU
  have : PreconnectedSpace F :=
    (h₁.trans h₀).symm.surjective.denseRange.preconnectedSpace (h₁.trans h₀).symm.continuous
  obtain ⟨r, hr, ⟨H⟩⟩ := hG
  refine iff_of_isPreconnected_support G ?_ p hp v w
  have hrange : r '' univ = G.support := by
    rw [image_univ]
    exact Subset.antisymm (range_subset_iff.2 hr) fun x hx => ⟨x, (H.fst_eq_snd hx).symm⟩
  rw [← hrange]
  exact isPreconnected_univ.image _ r.continuous.continuousOn

/-- The powers of the `z - p i` have logarithms on the discs and strips of the graph that agree at
the beginnings of the strips and differ at their ends by `c` turns. -/
def HasJumps (G : Skein.StripGraph F nV nE) (P : Fin g → ℂ) (E : F → ℂ) (c : Fin nE → ℤ)
    (n : Fin g → ℤ) : Prop :=
  ∃ (ψ : Fin nV → F → ℂ) (χ : Fin nE → ℝ × ℝ → ℂ),
    (∀ v, ContinuousOn (ψ v) (G.disc v)) ∧
    (∀ v, ∀ x ∈ G.disc v, ∏ i, (E x - P i) ^ n i = exp (ψ v x)) ∧
    (∀ j, ContinuousOn (χ j) (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
    (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∏ i, (E (G.strip j q) - P i) ^ n i = exp (χ j q)) ∧
    ∀ j b, ∀ s ∈ Icc (-1 : ℝ) 1, χ j (endRe b, s) =
      ψ (G.ends j b) (G.strip j (endRe b, s)) + ((if b then c j else 0 : ℤ) : ℂ) * (2 * π * I)

variable {P : Fin g → ℂ} {E : F → ℂ}

/-- The exponents with given jumps form a group. -/
def jumpGroup (G : Skein.StripGraph F nV nE) (hE : ∀ x i, E x - P i ≠ 0) :
    AddSubgroup ((Fin nE → ℤ) × (Fin g → ℤ)) where
  carrier := {x | HasJumps G P E x.1 x.2}
  zero_mem' := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => continuousOn_const, fun _ _ _ => by simp,
    fun _ => continuousOn_const, fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩
  add_mem' := by
    rintro ⟨c, n⟩ ⟨c', n'⟩ ⟨ψ, χ, h1, h2, h3, h4, h5⟩ ⟨ψ', χ', h1', h2', h3', h4', h5'⟩
    have hmul : ∀ x, ∏ i, (E x - P i) ^ (n + n') i =
        (∏ i, (E x - P i) ^ n i) * ∏ i, (E x - P i) ^ n' i := fun x => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hE x i) _ _
    refine ⟨fun v x => ψ v x + ψ' v x, fun j q => χ j q + χ' j q, fun v => (h1 v).add (h1' v),
      fun v x hx => ?_, fun j => (h3 j).add (h3' j), fun j q hq => ?_, fun j b s hs => ?_⟩
    · rw [exp_add, ← h2 v x hx, ← h2' v x hx]
      exact hmul x
    · rw [exp_add, ← h4 j q hq, ← h4' j q hq]
      exact hmul _
    · simp only [h5 j b s hs, h5' j b s hs]
      cases b
      · simp
      · simp
        ring
  neg_mem' := by
    rintro ⟨c, n⟩ ⟨ψ, χ, h1, h2, h3, h4, h5⟩
    refine ⟨fun v x => -ψ v x, fun j q => -χ j q, fun v => (h1 v).neg, fun v x hx => ?_,
      fun j => (h3 j).neg, fun j q hq => ?_, fun j b s hs => ?_⟩
    · rw [exp_neg, ← h2 v x hx, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_neg _ _
    · rw [exp_neg, ← h4 j q hq, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_neg _ _
    · simp only [h5 j b s hs]
      cases b
      · simp
      · simp
        ring

/-- Without jumps there are no exponents. -/
theorem eq_zero_of_hasJumps_zero [T2Space F] [Nonempty F] (hP : Injective P)
    (hEe : Topology.IsEmbedding E) (hEr : range E = (range P)ᶜ)
    (hG : Topology.IsDeformationRetract G.support) {n : Fin g → ℤ} (h : HasJumps G P E 0 n) :
    n = 0 := by
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨Φ, hΦ, hΦv, hΦs⟩ := exists_continuousOn_support G ψ χ h1 h3
    fun j b s hs => by simpa using h5 j b s hs
  have hlog : HasLogOn (fun x => ∏ i, (E x - P i) ^ n i) G.support := by
    refine ⟨Φ, hΦ, fun x hx => ?_⟩
    rcases hx with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · rw [hΦv k hk]
      exact h2 k x hk
    · obtain ⟨q, hq, rfl⟩ := hk
      rw [hΦs k q hq]
      exact h4 k q hq
  refine eq_zero_of_hasLogOn_prod hP (((hasLogOn_univ_of_isDeformationRetract hG
    (continuous_prod_zpow hEe hEr n) (fun x => Finset.prod_ne_zero_iff.2 fun i _ =>
      zpow_ne_zero _ (sub_ne_zero_of_range hEr x i)) hlog).comp
      (continuousOn_invFun hEe hEr) (mapsTo_univ _ _)).congr ?_)
  rw [← hEr]
  rintro _ ⟨x, rfl⟩
  simp only [leftInverse_invFun hEe.injective x]

/-- The graph is compact. -/
theorem isCompact_support (G : Skein.StripGraph F nV nE) : IsCompact G.support := by
  refine (isCompact_iUnion fun v => ?_).union (isCompact_iUnion fun e =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (G.contMDiffOn_strip e).continuousOn)
  obtain ⟨e⟩ := G.disc_homeomorph v
  have := isCompact_iff_compactSpace.1
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- Every choice of jumps has exponents. -/
theorem exists_exponents [T2Space F] [Nonempty F] (hP : Injective P)
    (hEe : Topology.IsEmbedding E) (hEr : range E = (range P)ᶜ)
    (hG : Topology.IsDeformationRetract G.support) (c : Fin nE → ℤ) :
    ∃ n, HasJumps G P E c n := by
  obtain ⟨Φ, hΦ, hΦv, hΦs⟩ := exists_continuousOn_support G (fun _ _ => (1 : ℂ))
    (fun j q => exp (-(c j : ℂ) * (2 * π * q.1 * I))) (fun _ => continuousOn_const)
    (fun j => by fun_prop) fun j b s _ => by
      cases b
      · simp [endRe]
      · have h := exp_int_mul_two_pi_mul_I (-c j)
        push_cast at h
        simpa [endRe] using h
  obtain ⟨r, hr, ⟨H⟩⟩ := hG
  have hfix : ∀ x ∈ G.support, r x = x := fun x hx => (H.fst_eq_snd hx).symm
  have hinv : ∀ x, invFun E (E x) = x := leftInverse_invFun hEe.injective
  have hΦ0 : ∀ x ∈ G.support, Φ x ≠ 0 := fun x hx => by
    rcases hx with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · rw [hΦv k hk]
      exact one_ne_zero
    · obtain ⟨q, hq, rfl⟩ := hk
      rw [hΦs k q hq]
      exact exp_ne_zero _
  obtain ⟨n, Λ, hΛ, hn⟩ := exists_zpow_hasLogOn_of_finite hP
    ((isCompact_support G).image hEe.continuous)
    (disjoint_compl_left.mono_left ((image_subset_range _ _).trans hEr.le))
    (f := fun z => Φ (r (invFun E z)))
    (hΦ.comp (r.continuous.comp_continuousOn (continuousOn_invFun hEe hEr)) fun z _ => hr _)
    fun z _ => hΦ0 _ (hr _)
  have hdisc : ∀ v, G.disc v ⊆ G.support := fun v x hx => Or.inl (mem_iUnion.2 ⟨v, hx⟩)
  have hstrip : ∀ j, MapsTo (G.strip j) (Icc 0 1 ×ˢ Icc (-1) 1) G.support := fun j q hq =>
    Or.inr (mem_iUnion.2 ⟨j, q, hq, rfl⟩)
  have key : ∀ x ∈ G.support, Φ x * ∏ i, (E x - P i) ^ n i = exp (Λ (E x)) := fun x hx => by
    have := hn (E x) (mem_image_of_mem E hx)
    simpa only [hinv, hfix x hx] using this
  refine ⟨n, fun _ x => Λ (E x), fun j q => Λ (E (G.strip j q)) + c j * (2 * π * q.1 * I),
    fun v => hΛ.comp hEe.continuous.continuousOn fun x hx => mem_image_of_mem E (hdisc v hx),
    fun v x hx => ?_, fun j => ?_, fun j q hq => ?_, fun j b s hs => ?_⟩
  · rw [← key x (hdisc v hx), hΦv v hx, one_mul]
  · exact (hΛ.comp (hEe.continuous.comp_continuousOn (G.contMDiffOn_strip j).continuousOn)
      fun q hq => mem_image_of_mem E (hstrip j hq)).add (by fun_prop)
  · rw [exp_add, ← key _ (hstrip j hq), hΦs j q hq, mul_right_comm, ← exp_add]
    simp
  · cases b <;> simp [endRe]

/-- The disc of a vertex is connected. -/
theorem isPreconnected_disc (G : Skein.StripGraph F nV nE) (v : Fin nV) :
    IsPreconnected (G.disc v) := by
  obtain ⟨e⟩ := G.disc_homeomorph v
  have := Subtype.preconnectedSpace
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  have : PreconnectedSpace (G.disc v) :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 this

/-- The end of a strip lies in the disc of its vertex. -/
theorem strip_mem_disc (G : Skein.StripGraph F nV nE) (j : Fin nE) (b : Bool) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : G.strip j (endRe b, s) ∈ G.disc (G.ends j b) :=
  ((G.strip_inter_disc j (G.ends j b)).ge ⟨b, rfl, s, hs, rfl⟩).2

/-- Every choice of exponents has jumps. -/
theorem exists_jumps (hEe : Topology.IsEmbedding E) (hEr : range E = (range P)ᶜ)
    (G : Skein.StripGraph F nV nE) (n : Fin g → ℤ) : ∃ c, HasJumps G P E c n := by
  have hc := continuous_prod_zpow hEe hEr n
  have h0 : ∀ x, ∏ i, (E x - P i) ^ n i ≠ 0 := fun x => Finset.prod_ne_zero_iff.2 fun i _ =>
    zpow_ne_zero _ (sub_ne_zero_of_range hEr x i)
  have hψ : ∀ v, HasLogOn (fun x => ∏ i, (E x - P i) ^ n i) (G.disc v) := fun v => by
    obtain ⟨e⟩ := G.disc_homeomorph v
    exact hasLogOn_of_homeomorph_closedBall e hc.continuousOn fun x _ => h0 x
  have hχ : ∀ j, HasLogOn (fun q => ∏ i, (E (G.strip j q) - P i) ^ n i)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j =>
    hasLogOn_of_isCompact_convex (isCompact_Icc.prod isCompact_Icc)
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))
      (hc.comp_continuousOn (G.contMDiffOn_strip j).continuousOn) fun q _ => h0 _
  choose ψ hψc hψf using hψ
  choose χ hχc hχf using hχ
  have hd : ∀ j b, ∃ d : ℤ, ∀ s ∈ Icc (-1 : ℝ) 1, χ j (endRe b, s) =
      ψ (G.ends j b) (G.strip j (endRe b, s)) + d * (2 * π * I) := fun j b => by
    have hseg : MapsTo (fun t : ℝ => (endRe b, t)) (Icc (-1) 1) (Icc 0 1 ×ˢ Icc (-1) 1) :=
      fun t ht => ⟨endRe_mem b, ht⟩
    refine exists_int_of_exp_eq isPreconnected_Icc ((hχc j).comp (by fun_prop) hseg)
      ((hψc (G.ends j b)).comp ((G.contMDiffOn_strip j).continuousOn.comp (by fun_prop) hseg)
        fun t ht => strip_mem_disc G j b ht) (fun t ht => ?_) (x₀ := (0 : ℝ)) (by simp)
    rw [← hχf j _ (hseg ht)]
    exact hψf _ _ (strip_mem_disc G j b ht)
  choose d hd using hd
  refine ⟨fun j => d j true - d j false, ψ, fun j q => χ j q - d j false * (2 * π * I), hψc, hψf,
    fun j => (hχc j).sub continuousOn_const, fun j q hq => ?_, fun j b s hs => ?_⟩
  · rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one]
    exact hχf j q hq
  · simp only [hd j b s hs]
    cases b
    · simp
    · simp
      ring

/-- The difference of the integers at the two ends of each edge. -/
def coboundary (G : Skein.StripGraph F nV nE) : (Fin nV → ℤ) →ₗ[ℤ] (Fin nE → ℤ) :=
  LinearMap.pi fun e => LinearMap.proj (R := ℤ) (φ := fun _ : Fin nV => ℤ) (G.ends e true) -
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin nV => ℤ) (G.ends e false)

/-- Jumps without exponents come from the vertices. -/
theorem hasJumps_zero_iff (G : Skein.StripGraph F nV nE) (c : Fin nE → ℤ) :
    HasJumps G P E c 0 ↔ c ∈ LinearMap.range (coboundary G) := by
  constructor
  · rintro ⟨ψ, χ, h1, h2, h3, h4, h5⟩
    have hm : ∀ v, ∃ m : ℤ, ∀ x ∈ G.disc v, ψ v x = 0 + m * (2 * π * I) := fun v => by
      obtain ⟨e⟩ := G.disc_homeomorph v
      exact exists_int_of_exp_eq (ψ := fun _ => 0) (isPreconnected_disc G v) (h1 v)
        continuousOn_const (fun x hx => by rw [← h2 v x hx]; simp)
        (e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩).2
    have hk : ∀ j, ∃ k : ℤ, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        χ j q = 0 + k * (2 * π * I) := fun j =>
      exists_int_of_exp_eq (ψ := fun _ => 0) (isPreconnected_Icc.prod isPreconnected_Icc) (h3 j)
        continuousOn_const (fun x hx => by rw [← h4 j x hx]; simp) (x₀ := (0, 0)) (by simp)
    choose m hm using hm
    choose k hk using hk
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have key : ∀ j b, k j = m (G.ends j b) + if b then c j else 0 := fun j b => by
      have h := h5 j b 0 (by simp)
      rw [hk j _ ⟨endRe_mem b, by simp⟩, hm _ _ (strip_mem_disc G j b (by simp)), zero_add,
        zero_add, ← add_mul] at h
      exact_mod_cast mul_right_cancel₀ h2pi h
    refine ⟨-m, funext fun j => ?_⟩
    have h0 := key j false
    have h1 := key j true
    simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
    simp [coboundary]
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨fun v _ => -(m v : ℂ) * (2 * π * I), fun j _ => -(m (G.ends j false) : ℂ) * (2 * π * I),
      fun _ => continuousOn_const, fun v x _ => ?_, fun _ => continuousOn_const, fun j q _ => ?_,
      fun j b s _ => ?_⟩
    · have := exp_int_mul_two_pi_mul_I (-m v)
      push_cast at this
      simpa using this.symm
    · have := exp_int_mul_two_pi_mul_I (-m (G.ends j false))
      push_cast at this
      simpa using this.symm
    · cases b
      · simp
      · simp [coboundary]
        ring

/-- **The first Betti number.**  A banded graph onto which an open disc with `g` holes retracts by
deformation has `g` independent cycles. -/
theorem card_edges_add_one (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (hG : Topology.IsDeformationRetract G.support) : nE + 1 = nV + g := by
  classical
  have hconn := fun (p : Fin nV → Prop) hp v w => forall_iff_of_edges hF hG (p := p) hp v w
  obtain ⟨P, hP, ⟨h₀⟩⟩ := exists_homeomorph_compl_range g
  obtain ⟨h₁⟩ := hF
  set h := h₁.trans h₀
  have := h.symm.t2Space
  have hEe : Topology.IsEmbedding fun x => (h x : ℂ) :=
    Topology.IsEmbedding.subtypeVal.comp h.isEmbedding
  have hEr : range (fun x => (h x : ℂ)) = (range P)ᶜ := by
    rw [range_comp' Subtype.val h, h.surjective.range_eq, image_univ, Subtype.range_val]
  have : Nonempty F := by
    obtain ⟨z, hz⟩ := (finite_range P).infinite_compl.nonempty
    exact ⟨h.symm ⟨z, hz⟩⟩
  let W : Submodule ℤ ((Fin nE → ℤ) × (Fin g → ℤ)) :=
    AddSubgroup.toIntSubmodule (jumpGroup G (sub_ne_zero_of_range hEr))
  let p₁ : W →ₗ[ℤ] (Fin nE → ℤ) := (LinearMap.fst ℤ _ _).comp W.subtype
  let p₂ : W →ₗ[ℤ] (Fin g → ℤ) := (LinearMap.snd ℤ _ _).comp W.subtype
  have hp₁ : Injective p₁ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨c, n⟩, hx⟩ (hc : c = 0)
    subst hc
    obtain rfl := eq_zero_of_hasJumps_zero hP hEe hEr hG hx
    rfl
  have e1 : Module.finrank ℤ W = nE := by
    rw [(LinearEquiv.ofBijective p₁ ⟨hp₁, fun c => by
      obtain ⟨n, hn⟩ := exists_exponents hP hEe hEr hG c
      exact ⟨⟨(c, n), hn⟩, rfl⟩⟩).finrank_eq, Module.finrank_fin_fun]
  have e2 : Module.finrank ℤ (LinearMap.range p₂) = g := by
    rw [LinearMap.range_eq_top.2 fun n => by
      obtain ⟨c, hc⟩ := exists_jumps hEe hEr G n
      exact ⟨⟨(c, n), hc⟩, rfl⟩, finrank_top, Module.finrank_fin_fun]
  have e3 : Module.finrank ℤ (LinearMap.ker p₂) =
      Module.finrank ℤ (LinearMap.range (coboundary G)) := by
    rw [← LinearMap.finrank_range_of_inj (f := p₁.comp (LinearMap.ker p₂).subtype)
      (hp₁.comp Subtype.coe_injective)]
    refine congrArg (fun M : Submodule ℤ (Fin nE → ℤ) => Module.finrank ℤ M) (Submodule.ext ?_)
    intro c
    constructor
    · rintro ⟨⟨⟨⟨c', n⟩, hx⟩, hn⟩, rfl⟩
      obtain rfl : n = 0 := hn
      exact (hasJumps_zero_iff G c').1 hx
    · intro hc
      exact ⟨⟨⟨(c, 0), (hasJumps_zero_iff G c).2 hc⟩, rfl⟩, rfl⟩
  have e4 : Module.finrank ℤ (LinearMap.ker (coboundary G)) = 1 := by
    obtain ⟨r, hr, -⟩ := hG
    obtain ⟨v₀⟩ : Nonempty (Fin nV) := by
      obtain ⟨x⟩ := ‹Nonempty F›
      rcases hr x with h | h <;> obtain ⟨k, -⟩ := mem_iUnion.1 h
      exacts [⟨k⟩, ⟨G.ends k false⟩]
    let cst : ℤ →ₗ[ℤ] (Fin nV → ℤ) := LinearMap.pi fun _ => LinearMap.id
    have hci : Injective cst := fun a b hab => congrFun hab v₀
    have : LinearMap.ker (coboundary G) = LinearMap.range cst := by
      ext m
      rw [LinearMap.mem_ker]
      constructor
      · intro hm
        refine ⟨m v₀, funext fun v => ?_⟩
        refine ((hconn (fun v => m v₀ = m v) (fun e => ?_) v₀ v).1 rfl)
        have h0 : m (G.ends e true) - m (G.ends e false) = 0 := congrFun hm e
        rw [sub_eq_zero.1 h0]
      · rintro ⟨a, rfl⟩
        funext e
        simp [coboundary, cst]
    rw [this, LinearMap.finrank_range_of_inj hci, Module.finrank_self]
  have r1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker p₂)
  rw [p₂.quotKerEquivRange.finrank_eq] at r1
  have r2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (coboundary G))
  rw [(coboundary G).quotKerEquivRange.finrank_eq, Module.finrank_fin_fun] at r2
  omega

end Checks.BandedGraph

end
