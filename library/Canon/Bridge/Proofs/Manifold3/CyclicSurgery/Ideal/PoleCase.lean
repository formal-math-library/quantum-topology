/-
An ideal point at which one slope has regular trace and another has a pole.
-/
import Canon.Bridge.Proofs.CharacterVariety.Curve
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Ideal.PoleSurface
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.NoFibre
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.PeripheralAction
import Canon.Lemmas.Manifold3.CyclicSurgery.Seminorm.CurveNorm

/-!
# A detected slope

Let a group `G` lie over the fundamental group of an irreducible manifold bounded by one torus
with kernel of exponent two, with a lattice in `G` over the torus.  At an ideal point of a curve
of characters of `G` at which the trace of the primitive `r` is regular and some trace of the
lattice has a pole, the multiples of `r` are all the vectors of regular trace, so the surface of
the action has slope `r`; it is no fibre, as commutators move every vertex.

## Main result

* `Manifold3.CyclicSurgery.exists_essentialSystem_of_pole`
-/

open Set AlgebraicSet CharacterVariety
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.CyclicSurgery

/-- The vectors of regular trace are the multiples of a primitive one when some trace has a
pole. -/
theorem exists_eq_mul_of_curveTrace_mem {G : Type*} [Group G]
    {C : Curve (characterCoordinateRing G)} {x : Place ℂ C.functionField}
    (ι : Multiplicative (ℤ × ℤ) →* G) {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    (hreg : curveTrace C (ι (.ofAdd r)) ∈ x.ring)
    (hpole : ∃ v, curveTrace C (ι (.ofAdd v)) ∉ x.ring) {v : ℤ × ℤ}
    (hv : curveTrace C (ι (.ofAdd v)) ∈ x.ring) : ∃ n : ℤ, v = (n * r.1, n * r.2) := by
  obtain ⟨φ, hφ⟩ := x.exists_addMonoidHom_abs_eq_poleOrder
    (t := fun v => curveTrace C (ι (.ofAdd v)))
    (by rw [ofAdd_zero, map_one, curveTrace_one])
    (fun a b => by
      simp only [curveTrace_mul, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg])
  have hzero : ∀ w, curveTrace C (ι (.ofAdd w)) ∈ x.ring → φ w = 0 := fun w hw =>
    abs_eq_zero.1 ((hφ w).symm.trans (x.poleOrder_eq_zero_iff.2 hw))
  have hlin : ∀ w : ℤ × ℤ, φ w = w.1 * φ (1, 0) + w.2 * φ (0, 1) := fun w => by
    conv_lhs => rw [show w = w.1 • ((1 : ℤ), (0 : ℤ)) + w.2 • ((0 : ℤ), (1 : ℤ)) by simp]
    rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
  have e₁ := (hlin r).symm.trans (hzero r hreg)
  have e₂ := (hlin v).symm.trans (hzero v hv)
  have hdet : v.1 * r.2 - v.2 * r.1 = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := hpole
    refine hw (x.poleOrder_eq_zero_iff.1 ((hφ w).trans ?_))
    have ha : φ (1, 0) = 0 := (mul_eq_zero.1 (show (v.1 * r.2 - v.2 * r.1) * φ (1, 0) = 0 by
      linear_combination r.2 * e₂ - v.2 * e₁)).resolve_left hne
    have hb : φ (0, 1) = 0 := (mul_eq_zero.1 (show (v.1 * r.2 - v.2 * r.1) * φ (0, 1) = 0 by
      linear_combination v.1 * e₁ - r.1 * e₂)).resolve_left hne
    rw [hlin, ha, hb]
    simp
  obtain ⟨p, q, hpq⟩ := hr
  refine ⟨p * v.1 + q * v.2, Prod.ext ?_ ?_⟩
  · linear_combination (-v.1) * hpq + q * hdet
  · linear_combination (-v.2) * hpq - p * hdet

/-- The trace of an element is regular when an element conjugate to its inverse image fixes a
vertex. -/
theorem curveTrace_mem_of_fixed {G Γ : Type*} [Group G] [Group Γ]
    {C : Curve (characterCoordinateRing G)} {x : Place ℂ C.functionField}
    {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField} (h : IsLift D y C x)
    (π : G →* Γ) (hπ : Function.Surjective π) (hker : ∀ z ∈ π.ker, z ^ 2 = 1)
    (act : Γ →* Equiv.Perm (BruhatTitsB.Vertex y.ring D.functionField))
    (hact : ∀ g v, act (π g) v = curveTautologicalRep D g • v) {g₀ : G} {γ : Γ}
    (hγ : IsConj (π g₀)⁻¹ γ) {u : BruhatTitsB.Vertex y.ring D.functionField}
    (hu : act γ u = u) : curveTrace C g₀ ∈ x.ring := by
  obtain ⟨g, hg⟩ := hπ γ⁻¹
  have hgu : curveTautologicalRep D g • u = u := by
    rw [← hact, hg, map_inv, Equiv.Perm.inv_eq_iff_eq, hu]
  have hgreg : curveTrace C g ∈ x.ring := (trace_mem_iff h g).1
    (BruhatTitsB.mem_of_mem_range_algebraMap _
      ((BruhatTitsB.Vertex.exists_smul_eq_iff _).1 ⟨u, hgu⟩))
  obtain ⟨c, hc⟩ := isConj_iff.1 hγ
  have hsq := curveTrace_sq_eq h π hπ hker (g := g₀) (g' := g) (isConj_iff.2 ⟨c, by
    rw [hg, ← hc, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]⟩)
  by_contra hn
  have h0 : curveTrace C g₀ ≠ 0 := fun e => hn (e ▸ x.ring.zero_mem)
  apply hn
  rw [show curveTrace C g₀ = curveTrace C g ^ 2 * (curveTrace C g₀)⁻¹ by rw [hsq]; field_simp]
  exact x.ring.mul_mem _ _ (pow_mem hgreg 2) ((x.ring.mem_or_inv_mem _).resolve_left hn)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **A detected slope.** At an ideal point at which the trace of `r` is regular and some trace of
the lattice has a pole, there is an essential system that meets the torus in curves of slope `r`
and is no fibre. -/
theorem exists_essentialSystem_of_pole (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (T : BoundaryTori M 1) {G : Type*} [Group G] [Group.FG G]
    (π : G →* FundamentalGroup M (T.torus 0 (1, 1))) (hπ : Function.Surjective π)
    (hker : ∀ z ∈ π.ker, z ^ 2 = 1) (ι : Multiplicative (ℤ × ℤ) →* G)
    (hperiph : ∀ (a : FundamentalGroup (Circle × Circle) (1, 1)) (v : ℤ × ℤ),
      FundamentalGroup.torusEquiv 1 1 a = (Multiplicative.ofAdd v.1, Multiplicative.ofAdd v.2) →
      IsConj (π (ι (.ofAdd v)))⁻¹
        (FundamentalGroup.map ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ (1, 1) a))
    {C : Curve (characterCoordinateRing G)}
    (hcomm : ∃ g h : G, curveTrace C (g * h * g⁻¹ * h⁻¹) ≠ 2)
    {x : Place ℂ C.functionField} (hx : C.IsIdealPoint x) {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    (hreg : curveTrace C (ι (.ofAdd r)) ∈ x.ring)
    (hpole : ∃ v, curveTrace C (ι (.ofAdd v)) ∉ x.ring) :
    ∃ S : Set M, IsEssentialSystem S ∧ ∃ p : S, (p : M) ∈ range (T.torus 0) ∧
      (∀ f : C(Circle, Circle × Circle), Function.Injective f → (∀ z, T.torus 0 (f z) ∈ S) →
        f.Homotopic ⟨fun z => (z ^ r.1, z ^ r.2), by fun_prop⟩ ∨
          f.Homotopic ⟨fun z => (z ^ (-r.1), z ^ (-r.2)), by fun_prop⟩) ∧
      ∀ N : Subgroup (FundamentalGroup M p), ∀ _ : N.Normal,
        IsCyclic (FundamentalGroup M p ⧸ N) →
        ¬ N ≤ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S (p : M), M))
          ⟨p, mem_connectedComponentIn p.2⟩).range := by
  obtain ⟨D, y, h⟩ := exists_isLift_of_isIdealPoint C x hx
  obtain ⟨act, hact, hadj, hinv, hfix⟩ := exists_action_of_isLift h π hπ hker
  let _ : MulAction (FundamentalGroup M (T.torus 0 (1, 1)))
      (BruhatTitsB.Vertex y.ring D.functionField) := MulAction.compHom _ act
  refine exists_essentialSystem_of_action hM hirr T
    (G := BruhatTitsB.tree y.ring D.functionField) BruhatTitsB.tree_isTree
    (fun γ u w huw => hadj γ u w huw) (fun γ u w huw hw => absurd ((show act γ u = w from hw).symm ▸ huw) (hinv γ u)) hfix
    (fun a ha => ?_) (fun N hN hcyc u => exists_moved_of_isCyclic_quotient h hcomm π act hact N u)
  obtain ⟨u, hu⟩ := ha
  let v : ℤ × ℤ := ((FundamentalGroup.torusEquiv 1 1 a).1.toAdd,
    (FundamentalGroup.torusEquiv 1 1 a).2.toAdd)
  obtain ⟨n, hn⟩ := exists_eq_mul_of_curveTrace_mem ι hr hreg hpole (v := v)
    (curveTrace_mem_of_fixed h π hπ hker act hact (hperiph a v rfl) hu)
  exact ⟨n, Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst hn))
    (Multiplicative.toAdd.injective (congrArg Prod.snd hn))⟩

end Manifold3.CyclicSurgery
