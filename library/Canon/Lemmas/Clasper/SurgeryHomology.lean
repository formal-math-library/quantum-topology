/-
Surgery on a connected allowable graph clasper does not change whether the first homology of a
3-manifold is trivial.
-/
import Canon.Clasper.YSurgery
import Canon.Lemmas.Clasper.CoreWindingSlots
import Canon.Lemmas.Clasper.CoreWindingClasp
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.NodeSweep
import Canon.Lemmas.Clasper.SurgeryAlgebra
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Manifold3.SurgeryFactor
import Canon.Lemmas.FundamentalGroup.Abelianization

/-!
# Surgery on a graph clasper and the first homology

Let `G` be a connected allowable graph clasper in a path-connected oriented 3-manifold `M`, and
let `N` be a result of surgery on `G`.  Then the abelianised fundamental group of `M` is trivial
if and only if that of `N` is: this is
`Clasper.GraphClasper.IsSurgeryResult.subsingleton_abelianization_iff`.

The framed link of `G` has two components for each edge, one at each end.  The fundamental
group of its complement maps onto the fundamental groups of `M` and of `N`; a homomorphism to a
commutative group factors through the group of `M` exactly when it kills the meridians, and
through the group of `N` exactly when it kills the parallels.  The argument compares the two
conditions:

* for a component `x` at a node there is a winding number `I x` around it, a homomorphism to
  the integers which is `1` on the meridian of `x`, `0` on the other meridians, `±1` on the
  parallel of the component at the other end of the edge of `x`, and `0` on the other parallels
  (`Clasper.IsAtlas.exists_winding_hom`): the components at a node are pairwise unlinked, each
  with the framing `0`, and the two components of an edge are clasped;
* the parallel of a component at a node is null-homotopic in `M`, and is freely homotopic to a
  meridian of the other component of its edge once the components at the nodes are filled in
  (`Clasper.IsAtlas.exists_homotopic_parallel_meridian`);
* in a connected clasper with a node and without disk-leaves the edge of a leaf ends at a node
  (`Clasper.exists_node_of_connected_incidenceGraph`).

The rest is the algebra of `Clasper.SurgeryAlgebra`.
-/

open scoped Manifold ContDiff
open FundamentalGroup

namespace Clasper

/-! ### The degrees of the winding function along the curves of the standard model -/

/-- The winding function along a closed curve of the model space that does not meet the core,
as a self-map of the circle. -/
theorem exists_coreWinding_comp {c : Circle → ℝ × ℂ} (hc : Continuous c)
    (hcore : ∀ (z : Circle) (t : ℝ), c z ≠ stdTube (t, 0)) :
    ∃ f : C(Circle, Circle), ∀ z, f z = coreWinding (c z) :=
  ⟨⟨fun z => coreWinding (c z), continuous_coreWinding_comp hc hcore⟩, fun _ => rfl⟩

/-- The degree of the pointwise product of two self-maps of the circle is the sum of the
degrees. -/
theorem degree_eq_add_of_forall_mul {f f₁ f₂ : C(Circle, Circle)}
    (h : ∀ z, f z = f₁ z * f₂ z) :
    Circle.degree f = Circle.degree f₁ + Circle.degree f₂ := by
  have h1 := Circle.degree_zpow_mul_zpow f₁ f₂ 1 1
  have h2 : f = ⟨fun z => f₁ z ^ (1 : ℤ) * f₂ z ^ (1 : ℤ),
      ((continuous_zpow 1).comp f₁.continuous).mul ((continuous_zpow 1).comp f₂.continuous)⟩ :=
    ContinuousMap.ext fun z => by simp [h z]
  rw [h2, h1]
  ring

/-- The unit solid torus at a slot does not meet the core of the standard solid torus off its
own core. -/
theorem slotRot_stdTube_ne_core (n : Fin 3) (t t' : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) (hw0 : w ≠ 0) :
    slotRot n (stdTube (t, w)) ≠ stdTube (t', 0) := by
  by_cases hn : n = 0
  · subst hn
    rw [slotRot_zero_apply]
    intro h
    have hre : -40 < w.re := by
      have := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1
      linarith
    exact hw0 (exists_int_of_stdTube_eq hre (by simp) h).1
  · have h := slotRot_stdTube_ne_of_ne hn t t' (w := w) (w' := 0) (by linarith) (by simp)
    rwa [slotRot_zero_apply] at h

/-- **The degrees of the winding function along the meridians.**  A self-map of the circle
which is the product of the winding function along the meridian of the unit solid torus at the
slot `n`, if `P` holds, and of the winding function along the meridian of the other solid torus
of the edge, if `Q` holds, has degree `1` if `P` holds and `n = 0`, and degree `0` otherwise. -/
theorem degree_eq_of_meridian_model (n : Fin 3) (b : Bool) (P Q : Prop) [Decidable P]
    [Decidable Q] (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = (if P then coreWinding (slotRot n (stdTube (0, z))) else 1) *
      (if Q then coreWinding (stdFlip b (stdTube (0, z))) else 1)) :
    Circle.degree f = if P ∧ n = 0 then 1 else 0 := by
  have hA : ∃ fA : C(Circle, Circle),
      (∀ z : Circle, fA z = if P then coreWinding (slotRot n (stdTube (0, z))) else 1) ∧
        Circle.degree fA = if P ∧ n = 0 then 1 else 0 := by
    by_cases hP : P
    · obtain ⟨g, hg⟩ := exists_coreWinding_comp
        (c := fun z : Circle => slotRot n (stdTube (0, (z : ℂ))))
        ((contDiff_slotRot n).continuous.comp (contDiff_stdTube.continuous.comp (by fun_prop)))
        (fun z t => slotRot_stdTube_ne_core n 0 t (Circle.norm_coe z).le z.coe_ne_zero)
      refine ⟨g, fun z => by rw [hg, if_pos hP], ?_⟩
      by_cases hn : n = 0
      · subst hn
        rw [if_pos ⟨hP, rfl⟩]
        refine degree_coreWinding_meridian (r := 1) one_pos le_rfl g fun z => ?_
        rw [hg, slotRot_zero_apply]
        simp
      · rw [if_neg fun h => hn h.2]
        exact degree_coreWinding_slotRot_meridian hn g hg
    · exact ⟨ContinuousMap.const _ 1, fun z => by rw [if_neg hP]; rfl,
        by rw [if_neg fun h => hP h.1]; exact Circle.degree_const 1⟩
  have hB : ∃ fB : C(Circle, Circle),
      (∀ z : Circle, fB z = if Q then coreWinding (stdFlip b (stdTube (0, z))) else 1) ∧
        Circle.degree fB = 0 := by
    by_cases hQ : Q
    · obtain ⟨g, hg⟩ := exists_coreWinding_comp
        (c := fun z : Circle => stdFlip b (stdTube (0, (z : ℂ))))
        ((continuous_stdFlip b).comp (contDiff_stdTube.continuous.comp (by fun_prop)))
        (fun z t => (stdTube_ne_stdFlip_stdTube b t 0 (by simp)
          (by rw [Circle.norm_coe]; norm_num)).symm)
      exact ⟨g, fun z => by rw [hg, if_pos hQ], degree_coreWinding_stdFlip_meridian b g hg⟩
    · exact ⟨ContinuousMap.const _ 1, fun z => by rw [if_neg hQ]; rfl, Circle.degree_const 1⟩
  obtain ⟨fA, hfA, dA⟩ := hA
  obtain ⟨fB, hfB, dB⟩ := hB
  rw [degree_eq_add_of_forall_mul (f₁ := fA) (f₂ := fB) fun z => by rw [hf, hfA, hfB], dA, dB,
    add_zero]

/-- **The degrees of the winding function along the parallels.**  A self-map of the circle
which is the product of the winding function along the parallel of the unit solid torus at the
slot `n`, if `P` holds, and of the winding function along the parallel of the other solid torus
of the edge with the twist `b`, if `Q` holds, has degree `0` unless `Q` holds, and then degree
`1` if the band is turned over and `-1` if not. -/
theorem degree_eq_of_parallel_model (n : Fin 3) (b : Bool) (P Q : Prop) [Decidable P]
    [Decidable Q] (f : C(Circle, Circle))
    (hf : ∀ z : Circle,
      f z = (if P then coreWinding (slotRot n (stdTube ((z : ℂ).arg, 1))) else 1) *
        (if Q then coreWinding (stdFlip b (stdTube ((z : ℂ).arg, 1))) else 1)) :
    Circle.degree f = if Q then (if b then 1 else -1) else 0 := by
  have hA : ∃ fA : C(Circle, Circle),
      (∀ z : Circle, fA z =
        if P then coreWinding (slotRot n (stdTube ((z : ℂ).arg, 1))) else 1) ∧
        Circle.degree fA = 0 := by
    by_cases hP : P
    · obtain ⟨g, hg⟩ := exists_coreWinding_comp
        (c := fun z : Circle => slotRot n (stdTube ((z : ℂ).arg, 1)))
        ((contDiff_slotRot n).continuous.comp
          (continuous_stdTube_arg continuous_id continuous_const))
        (fun z t => slotRot_stdTube_ne_core n _ t (by simp) one_ne_zero)
      refine ⟨g, fun z => by rw [hg, if_pos hP], ?_⟩
      by_cases hn : n = 0
      · subst hn
        have h1 : g = ContinuousMap.const _ 1 := ContinuousMap.ext fun z => by
          rw [hg, slotRot_zero_apply]
          exact coreWinding_stdTube_of_re_pos _ (by simp)
        rw [h1]
        exact Circle.degree_const 1
      · exact degree_coreWinding_slotRot_parallel hn g hg
    · exact ⟨ContinuousMap.const _ 1, fun z => by rw [if_neg hP]; rfl, Circle.degree_const 1⟩
  have hB : ∃ fB : C(Circle, Circle),
      (∀ z : Circle, fB z =
        if Q then coreWinding (stdFlip b (stdTube ((z : ℂ).arg, 1))) else 1) ∧
        Circle.degree fB = if Q then (if b then 1 else -1) else 0 := by
    by_cases hQ : Q
    · obtain ⟨g, hg⟩ := exists_coreWinding_comp
        (c := fun z : Circle => stdFlip b (stdTube ((z : ℂ).arg, 1)))
        ((continuous_stdFlip b).comp (continuous_stdTube_arg continuous_id continuous_const))
        (fun z t => (stdTube_ne_stdFlip_stdTube b t _ (by simp) (by simp)).symm)
      exact ⟨g, fun z => by rw [hg, if_pos hQ],
        by rw [if_pos hQ]; exact degree_coreWinding_stdFlip_parallel b g hg⟩
    · exact ⟨ContinuousMap.const _ 1, fun z => by rw [if_neg hQ]; rfl,
        by rw [if_neg hQ]; exact Circle.degree_const 1⟩
  obtain ⟨fA, hfA, dA⟩ := hA
  obtain ⟨fB, hfB, dB⟩ := hB
  rw [degree_eq_add_of_forall_mul (f₁ := fA) (f₂ := fB) fun z => by rw [hf, hfA, hfB], dA, dB,
    zero_add]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- A place lies at the node `v` at the slot `k` exactly when its constituent is `v` and its
slot is `k`. -/
theorem eq_node_place_iff (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (v : Fin nn) (k : Fin 3) :
    (endConstituent x = Sum.inr (Sum.inr v) ∧ endSlot x - k = 0) ↔
      x = Sum.inr (Sum.inr (v, k)) := by
  rcases x with l | d | ⟨v', k'⟩
  · simp [endConstituent]
  · simp [endConstituent]
  · simp [endConstituent, endSlot, sub_eq_zero]

/-- A place other than `x₀` lies on the edge of `x₀` exactly when it is the other end of that
edge. -/
theorem ne_and_edge_eq_iff (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (x x₀ : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (x ≠ x₀ ∧ (ends x).1 = (ends x₀).1) ↔ ends x = ((ends x₀).1, !(ends x₀).2) := by
  constructor
  · rintro ⟨hne, h1⟩
    have h2 : (ends x).2 ≠ (ends x₀).2 := fun h2 => hne (ends.injective (Prod.ext h1 h2))
    refine Prod.ext h1 ?_
    show (ends x).2 = !(ends x₀).2
    cases h3 : (ends x).2 <;> cases h4 : (ends x₀).2 <;> simp_all
  · intro h
    refine ⟨fun hx => ?_, by rw [h]⟩
    rw [hx] at h
    have h2 : (ends x₀).2 = !(ends x₀).2 := congrArg Prod.snd h
    cases h4 : (ends x₀).2 <;> rw [h4] at h2 <;> exact absurd h2 (by decide)

/-- **The winding number around a node component.**  Let the solid tori of a tube around a link
be those of the framed link of a graph clasper with an atlas of star charts.  For a place
`(v, k)` at a node there is a homomorphism from the fundamental group of the complement of the
link to the integers which takes the value `1` on the meridian of the component at `(v, k)`,
the value `0` on the other meridians, the value `-1`, or `1` if the band is turned over, on the
parallel of the component at the other end of the edge at `(v, k)`, and the value `0` on the
other parallels. -/
theorem IsAtlas.exists_winding_hom
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (v : Fin nn) (k : Fin 3) (b : L.complementOf Finset.univ) :
    ∃ I : FundamentalGroup (L.complementOf Finset.univ) b →* Multiplicative ℤ,
      ∀ (g : FundamentalGroup (L.complementOf Finset.univ) b)
        (ℓ : C(Circle, L.complementOf Finset.univ)), RepresentsLoop g ℓ → ∀ j : Fin c,
        ((∀ z : Circle, (ℓ z : M) = T j (0, z)) → I g = Multiplicative.ofAdd
          (if e j = ends (Sum.inr (Sum.inr (v, k))) then (1 : ℤ) else 0)) ∧
        ((∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → I g = Multiplicative.ofAdd
          (if e j = ((ends (Sum.inr (Sum.inr (v, k)))).1, !(ends (Sum.inr (Sum.inr (v, k)))).2)
            then (if twist (ends (Sum.inr (Sum.inr (v, k)))).1 then (1 : ℤ) else -1)
            else 0)) := by
  obtain ⟨Φ, hΦc, hΦ⟩ := h.exists_nodeWinding v k
  set x₀ : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := Sum.inr (Sum.inr (v, k)) with hx₀
  have hcore : ∀ p : L.complementOf Finset.univ, (p : M) ∈
      (Set.range fun t : ℝ => χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, 0))))ᶜ := by
    rintro p ⟨t, ht⟩
    have h1 := hT (e.symm (ends x₀)) x₀ t 0 (by simp) (by simp)
    have h2 : L (e.symm (ends x₀)) t = (p : M) := by
      rw [← T.core, h1]
      exact ht
    exact (L.mem_complementOf Finset.univ p).1 p.2 _ (Finset.mem_univ _) t h2
  let d : C(L.complementOf Finset.univ, Circle) :=
    ⟨fun p => Φ p, hΦc.comp_continuous continuous_subtype_val hcore⟩
  refine ⟨(Circle.fundamentalGroupEquiv (d b)).toMonoidHom.comp (FundamentalGroup.map d b),
    fun g ℓ hg j => ?_⟩
  have hI : ((Circle.fundamentalGroupEquiv (d b)).toMonoidHom.comp
      (FundamentalGroup.map d b)) g = Multiplicative.ofAdd (Circle.degree (d.comp ℓ)) :=
    (Circle.representsLoop_iff (d.comp ℓ) _).1 (hg.map d)
  rw [hI]
  set x' := ends.symm (e j) with hx'
  have hej : e j = ends x' := by simp [hx']
  have hP : (endConstituent x' = Sum.inr (Sum.inr v) ∧ endSlot x' - k = 0) ↔ e j = ends x₀ := by
    rw [eq_node_place_iff, hej, ends.apply_eq_iff_eq]
  have hQ : (x' ≠ x₀ ∧ (ends x').1 = (ends x₀).1) ↔ e j = ((ends x₀).1, !(ends x₀).2) := by
    rw [ne_and_edge_eq_iff, hej]
  constructor
  · intro hℓ
    congr 1
    rw [degree_eq_of_meridian_model (endSlot x' - k) (twist (ends x').1)
      (endConstituent x' = Sum.inr (Sum.inr v)) (x' ≠ x₀ ∧ (ends x').1 = (ends x₀).1)
      (d.comp ℓ) fun z => ?_]
    · exact if_congr hP rfl rfl
    · show Φ (ℓ z) = _
      rw [hℓ z, hT j x' 0 z hej (Circle.norm_coe z).le]
      exact hΦ x' 0 z (Circle.norm_coe z).le
  · intro hℓ
    congr 1
    rw [degree_eq_of_parallel_model (endSlot x' - k) (twist (ends x').1)
      (endConstituent x' = Sum.inr (Sum.inr v)) (x' ≠ x₀ ∧ (ends x').1 = (ends x₀).1)
      (d.comp ℓ) fun z => ?_]
    · by_cases hq : e j = ((ends x₀).1, !(ends x₀).2)
      · rw [if_pos hq, if_pos (hQ.2 hq), (hQ.2 hq).2]
      · rw [if_neg hq, if_neg fun h => hq (hQ.1 h)]
    · show Φ (ℓ z) = _
      rw [hℓ z, hT j x' _ 1 hej (by simp)]
      exact hΦ x' _ 1 (by simp)

/-! ### Closed curves that contract in the manifold -/

omit [IsManifold (𝓡 3) ∞ M] in
/-- A closed curve in the complement of no component of a link which extends to a continuous
family of closed curves of the manifold ending with a constant curve is null-homotopic. -/
theorem nullhomotopic_complementOf_empty {c : ℕ} {L : Knot.Link (𝓡 3) M c}
    {ℓ : C(Circle, L.complementOf ∅)} {H : unitInterval × Circle → M} (hH : Continuous H)
    (h0 : ∀ z, H (0, z) = ℓ z) (h1 : ∀ z, H (1, z) = H (1, 1)) : ℓ.Nullhomotopic := by
  have hmem : ∀ p : M, p ∈ L.complementOf ∅ := fun p =>
    (L.mem_complementOf ∅ p).2 fun i hi => absurd hi (Finset.notMem_empty i)
  exact ⟨⟨H (1, 1), hmem _⟩, ⟨{
    toFun := fun p => ⟨H p, hmem _⟩
    continuous_toFun := Continuous.subtype_mk hH _
    map_zero_left := fun z => Subtype.ext (h0 z)
    map_one_left := fun z => Subtype.ext (h1 z) }⟩⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The parallels `z ↦ T i (arg z, 1)` and `z ↦ T i (arg z, -1)` of a solid torus of a tube
around a link are freely homotopic in the complement of every set of components. -/
theorem homotopic_parallel_neg {c : ℕ} {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L)
    (S : Finset (Fin c)) (i : Fin c) {ℓ ℓ' : C(Circle, L.complementOf S)}
    (hℓ : ∀ z : Circle, (ℓ z : M) = T i ((z : ℂ).arg, 1))
    (hℓ' : ∀ z : Circle, (ℓ' z : M) = T i ((z : ℂ).arg, -1)) : ℓ.Homotopic ℓ' := by
  have hc : Continuous fun p : unitInterval × Circle =>
      T i (((p.2 : Circle) : ℂ).arg, Complex.exp ((Real.pi * (p.1 : ℝ) : ℝ) * Complex.I)) := by
    have h := (T.continuous_apply_int_mul_arg i 1).comp
      (f := fun p : unitInterval × Circle =>
        (p.2, Complex.exp ((Real.pi * (p.1 : ℝ) : ℝ) * Complex.I))) (by fun_prop)
    refine h.congr fun p => ?_
    simp
  exact ⟨{
    toFun := fun p => ⟨T i (((p.2 : Circle) : ℂ).arg,
      Complex.exp ((Real.pi * (p.1 : ℝ) : ℝ) * Complex.I)),
      T.apply_mem_complementOf_of_ne_zero S i _ (Complex.exp_ne_zero _)⟩
    continuous_toFun := Continuous.subtype_mk hc _
    map_zero_left := fun z => Subtype.ext (by simp [hℓ z])
    map_one_left := fun z => Subtype.ext (by simp [hℓ' z, Complex.exp_pi_mul_I]) }⟩

/-- The domain of the star chart of a node is star-shaped about the origin. -/
theorem smul_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) {a : ℝ} (h0 : 0 ≤ a)
    (h1 : a ≤ 1) : a • p ∈ nodeDomain := by
  have hcyl : ∀ q : ℝ × ℂ, |q.1| < 1 → ‖q.2‖ < 3 → a • q ∈ nodeDomain := by
    intro q hq1 hq2
    left
    refine ⟨?_, ?_⟩
    · show |a * q.1| < 1
      rw [abs_mul, abs_of_nonneg h0]
      nlinarith [abs_nonneg q.1]
    · show ‖a • q.2‖ < 3
      rw [norm_smul, Real.norm_of_nonneg h0]
      nlinarith [norm_nonneg q.2]
  rcases hp with ⟨hp1, hp2⟩ | hp
  · exact hcyl p hp1 hp2
  · obtain ⟨k, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
    rcases h0.eq_or_lt with rfl | ha
    · rw [zero_smul]
      left
      refine ⟨?_, ?_⟩
      · show |(0 : ℝ)| < 1
        simp
      · show ‖(0 : ℂ)‖ < 3
        simp
    · right
      obtain ⟨q1, q2, q3, q4⟩ := hq
      rw [abs_lt] at q1 q4
      refine Set.mem_iUnion.2 ⟨k, a • q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · show |a * q.1| < 1
        rw [abs_lt]
        constructor <;> nlinarith
      · show 0 < (a • q.2).re
        rw [Complex.smul_re, smul_eq_mul]
        positivity
      · show (a • q.2).re < 7 / 2
        rw [Complex.smul_re, smul_eq_mul]
        nlinarith
      · show |(a • q.2).im| < 11 / 5
        rw [Complex.smul_im, smul_eq_mul, abs_lt]
        constructor <;> nlinarith
      · exact Prod.ext rfl (by simp [slotRot]; ring)


/-! ### The first homology of the result of surgery -/

/-- **Meridians, parallels and winding numbers of the framed link of a clasper.**  Let the
solid tori of a tube around a link in a path-connected 3-manifold be those of the framed link of
a graph clasper with an atlas of star charts, without disk-leaves, with a node and with a
connected incidence graph.  Then the fundamental group of the complement of the link contains
representatives `m j` of the meridians and `l j` of the parallels of the components, and for
every component `x` at a node there is a homomorphism `I x` to the integers with
`I x (m j) = 1` for `j = x` and `0` otherwise, and `I x (l j) = ±1` for the component `j` at
the other end of the edge of `x` and `0` otherwise; and every component which is not at a node
has its partner at a node. -/
theorem IsAtlas.exists_winding_data [PathConnectedSpace M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (b : L.complementOf Finset.univ) :
    ∃ (N : Finset (Fin c)) (partner : Fin c → Fin c)
      (m l : Fin c → FundamentalGroup (L.complementOf Finset.univ) b)
      (I : Fin c → FundamentalGroup (L.complementOf Finset.univ) b →* Multiplicative ℤ)
      (τ : Fin c → ℤˣ),
      (∀ j, RepresentsLoop (m j) (T.meridianOf Finset.univ j)) ∧
      (∀ j, ∃ ℓ : C(Circle, L.complementOf Finset.univ),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) ∧ RepresentsLoop (l j) ℓ) ∧
      (∀ j, partner (partner j) = j) ∧ (∀ y, y ∉ N → partner y ∈ N) ∧
      (∀ x ∈ N, ∀ j, I x (m j) =
        Multiplicative.ofAdd (if j = x then ((1 : ℤˣ) : ℤ) else 0)) ∧
      (∀ x ∈ N, ∀ j, I x (l j) =
        Multiplicative.ofAdd (if j = partner x then ((τ x : ℤˣ) : ℤ) else 0)) ∧
      (∀ j, j ∈ N ↔ ∃ v k, e j = ends (Sum.inr (Sum.inr (v, k)))) ∧
      ∀ j, e (partner j) = ((e j).1, !(e j).2) := by
  classical
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  have hm : ∀ j, ∃ g : FundamentalGroup (L.complementOf Finset.univ) b,
      RepresentsLoop g (T.meridianOf Finset.univ j) := fun j => exists_representsLoop b _
  choose m hm using hm
  have hpar : ∀ j, ∃ ℓ : C(Circle, L.complementOf Finset.univ),
      ∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1) := fun j =>
    Manifold3.exists_parallel_complementOf_univ T j one_ne_zero
  choose par hpar using hpar
  have hl : ∀ j, ∃ g : FundamentalGroup (L.complementOf Finset.univ) b,
      RepresentsLoop g (par j) := fun j => exists_representsLoop b _
  choose l hl using hl
  let N : Finset (Fin c) :=
    Finset.univ.filter fun j => ∃ v k, e j = ends (Sum.inr (Sum.inr (v, k)))
  have hN : ∀ j, j ∈ N ↔ ∃ v k, e j = ends (Sum.inr (Sum.inr (v, k))) := fun j => by
    simp [N]
  let partner : Fin c → Fin c := fun j => e.symm ((e j).1, !(e j).2)
  have hep : ∀ j, e (partner j) = ((e j).1, !(e j).2) := fun j => by simp [partner]
  have hpartner : ∀ j, partner (partner j) = j := fun j => by
    apply e.injective
    rw [hep, hep]
    simp
  have hNp : ∀ y, y ∉ N → partner y ∈ N := by
    intro y hy
    rcases hply : ends.symm (e y) with l₀ | d | ⟨v, k⟩
    · have hey : e y = ends (Sum.inl l₀) := by rw [← hply]; simp
      have h1 : (ends (ends.symm (e (partner y)))).1 = (ends (Sum.inl l₀)).1 := by
        rw [Equiv.apply_symm_apply, hep, hey]
      have h2 : ends.symm (e (partner y)) ≠ Sum.inl l₀ := by
        intro h2
        have h3 : e (partner y) = e y := by rw [hey, ← h2]; simp
        rw [hep] at h3
        have h4 : (!(e y).2) = (e y).2 := congrArg Prod.snd h3
        cases h5 : (e y).2 <;> rw [h5] at h4 <;> exact absurd h4 (by decide)
      obtain ⟨v, k, hvk⟩ := exists_node_of_connected_incidenceGraph hcon hd hn l₀ h1 h2
      exact (hN _).2 ⟨v, k, by rw [← hvk]; simp⟩
    · exact (hd ▸ d).elim0
    · exact absurd ((hN y).2 ⟨v, k, by rw [← hply]; simp⟩) hy
  let τ : Fin c → ℤˣ := fun j => if twist (e j).1 then 1 else -1
  have hI : ∀ x, ∃ I : FundamentalGroup (L.complementOf Finset.univ) b →* Multiplicative ℤ,
      x ∈ N → (∀ j, I (m j) = Multiplicative.ofAdd (if j = x then ((1 : ℤˣ) : ℤ) else 0)) ∧
        ∀ j, I (l j) = Multiplicative.ofAdd (if j = partner x then ((τ x : ℤˣ) : ℤ) else 0) := by
    intro x
    by_cases hx : x ∈ N
    · obtain ⟨v, k, hvk⟩ := (hN x).1 hx
      obtain ⟨I, hI⟩ := h.exists_winding_hom T e hT v k b
      refine ⟨I, fun _ => ⟨fun j => ?_, fun j => ?_⟩⟩
      · rw [(hI (m j) _ (hm j) j).1 fun z => rfl, ← hvk]
        congr 1
        exact if_congr e.apply_eq_iff_eq (by simp) rfl
      · rw [(hI (l j) _ (hl j) j).2 (hpar j), ← hvk, ← hep x]
        congr 1
        by_cases hj : j = partner x
        · rw [if_pos (congrArg e hj), if_pos hj]
          show _ = ((if twist (e x).1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ)
          split_ifs <;> simp
        · rw [if_neg fun h => hj (e.injective h), if_neg hj]
    · exact ⟨1, fun h' => absurd h' hx⟩
  choose I hI using hI
  exact ⟨N, partner, m, l, I, τ, hm, fun j => ⟨par j, hpar j, hl j⟩, hpartner, hNp,
    fun x hx => (hI x hx).1, fun x hx => (hI x hx).2, hN, hep⟩

/-- **Homomorphisms that kill the parallels are trivial** when the first homology of the
manifold is trivial.  Let the solid tori of a tube around a link in a path-connected 3-manifold
be those of the framed link of a graph clasper with an atlas of star charts, without
disk-leaves, with a node and with a connected incidence graph.  If the abelianised fundamental
group of the manifold is trivial, then a homomorphism from the fundamental group of the
complement of the link to a commutative group that kills the parallel `z ↦ T j (arg z, 1)` of
every component is trivial. -/
theorem IsAtlas.eq_one_of_killsLoop_parallel [PathConnectedSpace M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (b : L.complementOf Finset.univ) (x : M)
    (hM : Subsingleton (Abelianization (FundamentalGroup M x))) {A : Type*} [CommGroup A]
    (ψ : FundamentalGroup (L.complementOf Finset.univ) b →* A)
    (hψ : ∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
      (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop ψ ℓ) : ψ = 1 := by
  classical
  obtain ⟨N, partner, m, l, I, τ, hm, hl, hpartner, hNp, hIm, hIl, hN, hep⟩ :=
    h.exists_winding_data hcon hd hn T e hT b
  let S : Finset (Fin c) := Nᶜ
  have hS : ∀ j, j ∈ S ↔ j ∉ N := fun j => Finset.mem_compl
  have hmS : ∀ j, RepresentsLoop
      (FundamentalGroup.map (L.inclusionOf (Finset.subset_univ S)) b (m j))
      (T.meridianOf S j) := fun j => (hm j).map (L.inclusionOf (Finset.subset_univ S))
  refine SurgeryAlgebra.eq_one_of_forall_parallel N partner m l I (fun _ => 1) τ
    (FundamentalGroup.map (L.inclusionOf (Finset.subset_univ S)) b)
    (FundamentalGroup.map (L.inclusionOf (Finset.empty_subset S))
      (L.inclusionOf (Finset.subset_univ S) b)) hpartner hIm hIl ?_ ?_ ?_ ?_ ψ ?_
  · intro ψ' hψ'
    exact T.exists_monoidHom_comp_map_inclusionOf (Finset.subset_univ S) ψ' fun i _ hi =>
      KillsLoop.of_representsLoop (hm i) (hψ' i (by_contra fun h' => hi ((hS i).2 h')))
  · intro ψ₁ hψ₁
    exact T.exists_monoidHom_comp_map_inclusionOf (Finset.empty_subset S) ψ₁ fun i hi _ =>
      KillsLoop.of_representsLoop (hmS i) (hψ₁ i ((hS i).1 hi))
  · intro φ
    have hQ : Subsingleton (Abelianization (FundamentalGroup (L.complementOf ∅)
        (L.inclusionOf (Finset.empty_subset S) (L.inclusionOf (Finset.subset_univ S) b)))) := by
      let Ψ : L.complementOf ∅ ≃ₜ M :=
        (Homeomorph.setCongr L.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
      rw [subsingleton_abelianization_iff_of_homeomorph Ψ]
      exact subsingleton_abelianization_of_pathConnectedSpace hM _
    exact Abelianization.eq_one_of_subsingleton φ
  · intro ψ₁ y hy hly
    obtain ⟨v, k, hvk⟩ := (hN _).1 (hNp y hy)
    obtain ⟨lam, mu, hlam, hmu, hhom⟩ :=
      h.exists_homotopic_parallel_meridian T e hT v k S fun j hj => by
        rcases hplj : ends.symm (e j) with l₀ | d | ⟨v', k'⟩
        · exact ⟨l₀, by rw [← hplj]; simp⟩
        · exact (hd ▸ d).elim0
        · exact absurd ((hN j).2 ⟨v', k', by rw [← hplj]; simp⟩) ((hS j).1 hj)
    obtain ⟨par, hpar, hlpar⟩ := hl (partner y)
    have h1 : KillsLoop ψ₁ ((L.inclusionOf (Finset.subset_univ S)).comp par) :=
      KillsLoop.of_representsLoop (hlpar.map _) hly
    have h2 : ((L.inclusionOf (Finset.subset_univ S)).comp par).Homotopic lam :=
      homotopic_parallel_neg T S (partner y) (fun z => hpar z) fun z => by
        rw [hlam z, ← hvk, Equiv.symm_apply_apply]
    have h3 : KillsLoop ψ₁ mu := (h1.of_homotopic h2).of_homotopic hhom
    have hy' : e.symm ((ends (Sum.inr (Sum.inr (v, k)))).1,
        !(ends (Sum.inr (Sum.inr (v, k)))).2) = y := by
      rw [← hvk, ← hep, hpartner, Equiv.symm_apply_apply]
    rw [hy'] at hmu
    exact Manifold3.killsLoop_meridianOf_of_coe_eq T y h3 hmu _ (hmS y)
  · intro j
    obtain ⟨par, hpar, hlpar⟩ := hl j
    exact hψ j par hpar _ hlpar

/-- **The first homology of the manifold is trivial if the parallels generate.**  Let the solid
tori of a tube around a link in a path-connected 3-manifold be those of the framed link of a
graph clasper with an atlas of star charts, without disk-leaves, with a node and with a
connected incidence graph.  If every homomorphism from the fundamental group of the complement
of the link to the abelianised fundamental group of the manifold that kills the parallel
`z ↦ T j (arg z, 1)` of every component is trivial, then the abelianised fundamental group of
the manifold is trivial. -/
theorem IsAtlas.subsingleton_abelianization_of_forall [PathConnectedSpace M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
    (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (b : L.complementOf Finset.univ) (x : M)
    (H : ∀ ψ : FundamentalGroup (L.complementOf Finset.univ) b →*
        Abelianization (FundamentalGroup (L.complementOf ∅)
          (L.inclusionOf (Finset.empty_subset Finset.univ) b)),
      (∀ (j : Fin c) (ℓ : C(Circle, L.complementOf Finset.univ)),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop ψ ℓ) → ψ = 1) :
    Subsingleton (Abelianization (FundamentalGroup M x)) := by
  classical
  obtain ⟨N, partner, m, l, I, τ, hm, hl, hpartner, hNp, hIm, hIl, hN, hep⟩ :=
    h.exists_winding_data hcon hd hn T e hT b
  have key : (Abelianization.of : FundamentalGroup (L.complementOf ∅)
      (L.inclusionOf (Finset.empty_subset Finset.univ) b) →* _) = 1 := by
    refine SurgeryAlgebra.eq_one_of_forall_meridian N partner m l I (fun _ => 1) τ
      (FundamentalGroup.map (L.inclusionOf (Finset.empty_subset Finset.univ)) b) hpartner hNp
      hIm hIl (T.map_inclusionOf_surjective (Finset.empty_subset _) b) ?_ ?_ ?_
      Abelianization.of
    · intro j
      have h1 : RepresentsLoop
          (FundamentalGroup.map (L.inclusionOf (Finset.empty_subset Finset.univ)) b (m j))
          (T.meridianOf ∅ j) := (hm j).map _
      exact h1.eq_one_iff_nullhomotopic.2 (nullhomotopic_complementOf_empty
        (H := fun p => T j (0, ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)))
        ((T.continuous j).comp (by fun_prop)) (fun z => by simp [T.coe_meridianOf])
        (fun z => by simp))
    · intro j hj
      obtain ⟨v, k, hvk⟩ := (hN j).1 hj
      obtain ⟨par, hpar, hlpar⟩ := hl j
      have h1 : RepresentsLoop
          (FundamentalGroup.map (L.inclusionOf (Finset.empty_subset Finset.univ)) b (l j))
          ((L.inclusionOf (Finset.empty_subset Finset.univ)).comp par) := hlpar.map _
      refine h1.eq_one_iff_nullhomotopic.2 (nullhomotopic_complementOf_empty
        (H := fun p => χ (Sum.inr (Sum.inr v))
          ((1 - (p.1 : ℝ)) • slotRot k (stdTube (((p.2 : Circle) : ℂ).arg, 1)))) ?_ ?_ ?_)
      · have hχ : ContinuousOn (χ (Sum.inr (Sum.inr v))) nodeDomain :=
          (h.1 (Sum.inr (Sum.inr v))).continuousOn
        refine hχ.comp_continuous ?_ fun p => ?_
        · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            ((contDiff_slotRot k).continuous.comp
              (continuous_stdTube_arg continuous_snd continuous_const))
        · have hmem : slotRot k (stdTube (((p.2 : Circle) : ℂ).arg, 1)) ∈ nodeDomain :=
            slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
              (Sum.inr (Sum.inr (v, k))) _ (by simp)
          exact smul_mem_nodeDomain hmem (sub_nonneg.2 p.1.2.2) (by linarith [p.1.2.1])
      · intro z
        show χ (Sum.inr (Sum.inr v)) ((1 - ((0 : unitInterval) : ℝ)) •
          slotRot k (stdTube (((z : Circle) : ℂ).arg, 1))) = (par z : M)
        rw [hpar z, hT j _ _ 1 hvk (by simp)]
        simp [endConstituent, endSlot]
      · intro z
        simp
    · intro ψ hψ
      refine H ψ fun j ℓ hℓ => ?_
      obtain ⟨par, hpar, hlpar⟩ := hl j
      have h1 : ℓ = par := ContinuousMap.ext fun z => Subtype.ext ((hℓ z).trans (hpar z).symm)
      rw [h1]
      exact KillsLoop.of_representsLoop hlpar (hψ j)
  have hQ : Subsingleton (Abelianization (FundamentalGroup (L.complementOf ∅)
      (L.inclusionOf (Finset.empty_subset Finset.univ) b))) := by
    refine ⟨fun a a' => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective a'
    exact (DFunLike.congr_fun key g).trans (DFunLike.congr_fun key g').symm
  let Ψ : L.complementOf ∅ ≃ₜ M :=
    (Homeomorph.setCongr L.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  exact subsingleton_abelianization_of_pathConnectedSpace
    ((subsingleton_abelianization_iff_of_homeomorph Ψ _).1 hQ) x

namespace GraphClasper

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **Surgery on a connected allowable graph clasper does not change whether the first homology
is trivial.**  Let `G` be a connected allowable graph clasper in a path-connected oriented
3-manifold `M`, and let the oriented 3-manifold `N` be a result of surgery on `G`.  Then the
abelianised fundamental group of `M` is trivial if and only if that of `N` is. -/
theorem IsSurgeryResult.subsingleton_abelianization_iff [PathConnectedSpace M]
    {G : GraphClasper o γ} {oN : Manifold.Orientation (𝓡 3) N} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) (hr : G.IsSurgeryResult oN) (x : M) (y : N) :
    Subsingleton (Abelianization (FundamentalGroup M x)) ↔
      Subsingleton (Abelianization (FundamentalGroup N y)) := by
  obtain ⟨U, κ, ⟨ends, twist, χ, hat, -, hκ⟩, c, e, L, T, hTκ, hs⟩ := hr
  have hcon : (incidenceGraph ends).Connected := hat.connected_incidenceGraph hc
  have hn : 0 < G.numNodes := by
    obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨i, -⟩ := ha.2 p hp
    exact i.pos
  have hT : ∀ (j : Fin c) (x : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3)
      (t : ℝ) (w : ℂ), e j = ends x → ‖w‖ ≤ 1 →
      T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
    intro j x t w hj hw
    rw [hTκ j, hj]
    exact hκ x t w hw
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  obtain ⟨b⟩ : Nonempty (L.complementOf Finset.univ) := inferInstance
  have hpcN : PathConnectedSpace N := hs.pathConnectedSpace
  obtain ⟨ε, hεs, hεk, hεf⟩ := hs.exists_continuousMap_complementOf_factor
  constructor
  · intro hM
    have key : ∀ g' : FundamentalGroup N (ε b),
        (Abelianization.of g' : Abelianization (FundamentalGroup N (ε b))) = 1 := by
      intro g'
      obtain ⟨g, rfl⟩ := hεs b g'
      have h1 := hat.eq_one_of_killsLoop_parallel hcon ha.1 hn T e hT b x hM
        ((Abelianization.of : FundamentalGroup N (ε b) →* _).comp (FundamentalGroup.map ε b))
        fun j ℓ hℓ g hg => by
          rw [MonoidHom.comp_apply, hεk j 1 one_ne_zero ℓ hℓ b g hg, map_one]
      exact DFunLike.congr_fun h1 g
    have hNb : Subsingleton (Abelianization (FundamentalGroup N (ε b))) := by
      refine ⟨fun a a' => ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective a'
      exact (key g).trans (key g').symm
    exact subsingleton_abelianization_of_pathConnectedSpace hNb y
  · intro hN'
    have hNb : Subsingleton (Abelianization (FundamentalGroup N (ε b))) :=
      subsingleton_abelianization_of_pathConnectedSpace hN' _
    refine hat.subsingleton_abelianization_of_forall hcon ha.1 hn T e hT b x fun ψ hψ => ?_
    obtain ⟨ψ', hψ'⟩ := hεf b ψ hψ
    rw [← hψ', Abelianization.eq_one_of_subsingleton ψ', MonoidHom.one_comp]

end GraphClasper

end Clasper
