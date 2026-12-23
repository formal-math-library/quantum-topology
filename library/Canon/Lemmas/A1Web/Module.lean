/-
The A1-web space: its relations, its universal property, and the webs without ends.
-/
import Canon.Lemmas.A1Web.Basic
import Canon.Lemmas.SurfaceDiagram.Bracket

/-!
# The A1-web space

The relations of the A1-web space `Skein.A1WebSpace R A B` in the form in which they are used,
and the linear maps out of it.

## Main results

* `Skein.A1WebSpace.Web.isLoopErasure_iff`: the closed curve that is erased is a connected
  component of the web and passes through no crossing.
* `Skein.A1WebSpace.mk_eq_of_isotopic`, `Skein.A1WebSpace.mk_eq_of_isCrossingTriple`,
  `Skein.A1WebSpace.mk_eq_of_isLoopErasure`: the relations between the classes of webs.
* `Skein.A1WebSpace.exists_linearMap`: a function on the webs that respects isotopy and the two
  relations extends to a linear map on the A1-web space.
* `Skein.A1WebSpace.exists_linearMap_one`, `Skein.A1WebSpace.exists_linearMap_ite`: two linear
  forms, for units with `A + A⁻¹ = 1` and with `A² + A⁻² = 0`.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Skein.A1WebSpace

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

namespace Web

/-- **The closed curve that is erased is a component.**  On a Hausdorff surface the web `W'` is
the web `W` with a trivial loop erased exactly when a connected component of `W` bounds a disc,
passes through no crossing of `W`, and `W'` consists of the other components of `W` with the
same marked corners: the curve meets no other part of the web. -/
theorem isLoopErasure_iff [T2Space F] {W W' : Web B} :
    W.IsLoopErasure W' ↔ ∃ p ∈ W.carrier,
      Surface.BoundsDisk (connectedComponentIn W.carrier p) ∧
      Disjoint (connectedComponentIn W.carrier p) {q | IsCrossingAt W.carrier q (W.mark q)} ∧
      W'.carrier = W.carrier \ connectedComponentIn W.carrier p ∧ W'.mark = W.mark := by
  constructor
  · rintro ⟨C, hC, hCK, hK', hm⟩
    have hsc := hC.isSimpleClosedCurve
    obtain ⟨p, hp⟩ := hsc.isConnected.nonempty
    have hcomp : connectedComponentIn W.carrier p = C := by
      have hu : W.carrier = C ∪ W'.carrier := by rw [hK', union_sdiff_cancel hCK]
      rw [hu]
      exact connectedComponentIn_union_left hsc.isConnected.isPreconnected
        hsc.isCompact.isClosed W'.isCompact_carrier.isClosed
        (by rw [hK']; exact disjoint_sdiff_right) hp
    refine ⟨p, hCK hp, hcomp ▸ hC, ?_, hcomp ▸ hK', hm⟩
    rw [hcomp]
    refine disjoint_left.2 fun q hq hcr => ?_
    have hq' : q ∉ W'.carrier := by
      rw [hK']
      exact fun h => h.2 hq
    have h1 := W'.mark_eq fun h => hq' h.mem
    rw [hm] at h1
    exact IsCrossingAt.ne_false hcr h1
  · rintro ⟨p, -, hC, -, hK', hm⟩
    exact ⟨_, hC, connectedComponentIn_subset _ _, hK', hm⟩

/-- For webs in `(F, ∅)` on a Hausdorff surface, erasing a trivial loop is removing from the
link diagram a component without crossings that bounds a disc. -/
theorem isLoopErasure_iff_toClosedDiagram [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    {W W' : Web (∅ : Set F)} :
    W.IsLoopErasure W' ↔
      IsLoopRemovalOf Surface.BoundsDisk W.toClosedDiagram W'.toClosedDiagram :=
  isLoopErasure_iff

/-- The point `(2, 0)` of the first axis lies on the rim of the closed disc in which the
smoothings take place, and on both standard smoothings: there they are the cross. -/
theorem rimPoint_mem :
    (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ smoothingDisc ∩ (smoothingA ∩ smoothingB) := by
  have hn : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp
  have hball : (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_ball, dist_zero_right, hn]
    exact lt_irrefl 2
  refine ⟨?_, (mem_smoothingA_iff_of_notMem_ball hball).2 (Or.inr ?_),
    (mem_smoothingB_iff_of_notMem_ball hball).2 (Or.inr ?_)⟩
  · show _ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    rw [Metric.mem_closedBall, dist_zero_right, hn]
  · simp
  · simp

/-- The three webs of a crossing triple are not empty. -/
theorem IsCrossingTriple.nonempty {W WA WB : Web B} (h : W.IsCrossingTriple WA WB) :
    W.carrier.Nonempty ∧ WA.carrier.Nonempty ∧ WB.carrier.Nonempty := by
  obtain ⟨p, e, -, hp, hp0, hball, hW, -, hA, hB, -⟩ := h
  have key : ∀ (K : Set F) (S : Set (EuclideanSpace ℝ (Fin 2))),
      e '' (K ∩ e.source) = S ∩ e.target → (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ S →
      K.Nonempty := by
    intro K S hK hS
    have h0 : (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ e '' (K ∩ e.source) := by
      rw [hK]
      exact ⟨hS, hball rimPoint_mem.1⟩
    obtain ⟨q, hq, -⟩ := h0
    exact ⟨q, hq.1⟩
  exact ⟨key _ _ hW (Or.inr (by simp)), key _ _ hA rimPoint_mem.2.1, key _ _ hB rimPoint_mem.2.2⟩

end Web

/-- The isotopy class of an A1-web. -/
def WebClass.mk (W : Web B) : WebClass B :=
  Quot.mk Web.Isotopic W

/-- The generator of the free module on the isotopy classes of webs given by a web. -/
noncomputable def Web.single (R : Type*) [Ring R] (W : Web B) : WebClass B →₀ R :=
  Finsupp.single (WebClass.mk W) 1

section Space

variable [IsManifold (𝓡∂ 2) ∞ F] (R : Type*) [Ring R] (A : Rˣ)

/-- Isotopic webs have the same class in the A1-web space. -/
theorem mk_eq_of_isotopic {W W' : Web B} (h : W.Isotopic W') : mk R A W = mk R A W' := by
  unfold mk
  rw [Quot.sound h]

/-- **The crossing relation**: the class of a web is `A` times the class of its first smoothing
plus `A⁻¹` times the class of its second smoothing. -/
theorem mk_eq_of_isCrossingTriple {W WA WB : Web B} (h : W.IsCrossingTriple WA WB) :
    mk R A W = (A : R) • mk R A WA + ((A⁻¹ : Rˣ) : R) • mk R A WB := by
  have hmem : W.single R - (A : R) • WA.single R - ((A⁻¹ : Rˣ) : R) • WB.single R ∈
      Submodule.span R (relators R A B) :=
    Submodule.subset_span (Or.inl ⟨W, WA, WB, h, rfl⟩)
  have h0 : (Submodule.span R (relators R A B)).mkQ _ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- **The trivial-loop relation**: erasing a trivial loop from a web multiplies its class by
`-(A² + A⁻²)`. -/
theorem mk_eq_of_isLoopErasure {W W' : Web B} (h : W.IsLoopErasure W') :
    mk R A W = (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • mk R A W' := by
  have hmem : W.single R +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • W'.single R ∈
      Submodule.span R (relators R A B) :=
    Submodule.subset_span (Or.inr ⟨W, W', h, rfl⟩)
  have h0 : (Submodule.span R (relators R A B)).mkQ _ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [map_add, map_smul, add_eq_zero_iff_eq_neg, ← neg_smul] at h0
  exact h0

/-- The classes of the webs span the A1-web space. -/
theorem span_range_mk : Submodule.span R (Set.range (mk R A (B := B))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (Submodule.span R (relators R A B)) x
  induction y using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single c r =>
    induction c using Quot.ind with
    | _ W =>
    have h : r • mk R A W =
        Submodule.Quotient.mk (Finsupp.single (WebClass.mk W) r) := by
      have h1 := map_smul (Submodule.span R (relators R A B)).mkQ r (W.single R)
      unfold Web.single at h1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h1
      exact h1.symm
    have h' := Submodule.smul_mem (Submodule.span R (Set.range (mk R A (B := B)))) r
      (Submodule.subset_span ⟨W, rfl⟩)
    rw [h] at h'
    exact h'

/-- **The universal property of the A1-web space.**  A function on the webs with values in an
`R`-module which takes the same value on isotopic webs and satisfies the crossing relation and
the trivial-loop relation extends to a linear map on the A1-web space. -/
theorem exists_linearMap {M : Type*} [AddCommGroup M] [Module R M] (g : Web B → M)
    (hiso : ∀ W W' : Web B, W.Isotopic W' → g W = g W')
    (hcross : ∀ W WA WB : Web B, W.IsCrossingTriple WA WB →
      g W = (A : R) • g WA + ((A⁻¹ : Rˣ) : R) • g WB)
    (hloop : ∀ W W' : Web B, W.IsLoopErasure W' →
      g W = (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • g W') :
    ∃ φ : A1WebSpace R A B →ₗ[R] M, ∀ W, φ (mk R A W) = g W := by
  let gq : WebClass B → M := Quot.lift g hiso
  let ψ : (WebClass B →₀ R) →ₗ[R] M := Finsupp.linearCombination R gq
  have hψ : ∀ W : Web B, ψ (W.single R) = g W := fun W => by
    change Finsupp.linearCombination R gq (Finsupp.single (WebClass.mk W) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hker : Submodule.span R (relators R A B) ≤ LinearMap.ker ψ := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨W, WA, WB, h, rfl⟩ | ⟨W, W', h, rfl⟩)
    · have h1 : ψ (W.single R - (A : R) • WA.single R - ((A⁻¹ : Rˣ) : R) • WB.single R) = 0 := by
        rw [map_sub, map_sub, map_smul, map_smul, hψ, hψ, hψ, hcross W WA WB h]
        abel
      exact h1
    · have h1 : ψ (W.single R +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • W'.single R) = 0 := by
        rw [map_add, map_smul, hψ, hψ, hloop W W' h, neg_smul, neg_add_cancel]
      exact h1
  refine ⟨Submodule.liftQ _ ψ hker, fun W => ?_⟩
  have h := Submodule.liftQ_apply (Submodule.span R (relators R A B)) ψ (W.single R)
    (h := hker)
  rw [hψ] at h
  exact h

/-- A linear form for units with `A + A⁻¹ = 1`: it takes the value `1` on the class of every
web.  For such a unit `-(A² + A⁻²) = 1`. -/
theorem exists_linearMap_one (h : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ φ : A1WebSpace R A B →ₗ[R] R, ∀ W, φ (mk R A W) = 1 := by
  refine exists_linearMap R A (fun _ => (1 : R)) (fun _ _ _ => rfl) (fun _ _ _ _ => ?_)
    fun _ _ _ => ?_
  · rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, h]
  · have h4 : ((A : R) + ((A⁻¹ : Rˣ) : R)) * ((A : R) + ((A⁻¹ : Rˣ) : R)) = 1 := by
      rw [h, mul_one]
    rw [mul_add, add_mul, add_mul, Units.mul_inv, Units.inv_mul] at h4
    have h5 : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) =
        (A : R) * (A : R) + 1 + (1 + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) - 1 - 1 := by
      abel
    rw [h5, h4, smul_eq_mul, mul_one]
    abel

open Classical in
/-- A linear form for units with `A² + A⁻² = 0`, on a surface without marked points: it takes the
value `1` on the class of the empty web and the value `0` on the class of every other web.  For
such a unit a trivial loop is worth zero. -/
theorem exists_linearMap_ite (h : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = 0) :
    ∃ φ : A1WebSpace R A (∅ : Set F) →ₗ[R] R,
      ∀ W, φ (mk R A W) = if W.carrier = ∅ then 1 else 0 := by
  refine exists_linearMap R A (fun W : Web (∅ : Set F) => if W.carrier = ∅ then (1 : R) else 0)
    (fun W W' hi => ?_) (fun W WA WB ht => ?_) fun W W' hl => ?_
  · obtain ⟨Φ, -, -, -, him, -⟩ := hi
    have hiff : W.carrier = ∅ ↔ W'.carrier = ∅ := by
      rw [← him, image_eq_empty]
    simp only [hiff]
  · have h3 := Web.IsCrossingTriple.nonempty ht
    simp only [h3.1.ne_empty, h3.2.1.ne_empty, h3.2.2.ne_empty, if_false, smul_zero, add_zero]
  · obtain ⟨C, hC, hCK, -, -⟩ := hl
    have hne : W.carrier ≠ ∅ :=
      (hC.isSimpleClosedCurve.isConnected.nonempty.mono hCK).ne_empty
    rw [h, neg_zero, zero_smul, if_neg hne]

end Space

end Skein.A1WebSpace
