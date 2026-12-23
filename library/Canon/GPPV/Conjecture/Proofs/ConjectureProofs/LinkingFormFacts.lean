import Canon.Bridge.Proofs.Kirby.LinkingPresentation
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Setup
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Manifold3.RationalHomologySphere
import Canon.WRT.Proofs

/-!
# The linking form of a rational homology sphere

On the first homology of a rational homology sphere the linking form has exactly one value at
every pair of classes; any rational lift of it is additive, symmetric and nondegenerate modulo
`ℤ`.  For a surgery presentation the linking matrix computes it; in particular a class `t` with
`2 t = 0` and `lk (t, t) = 1/2` comes from a sublink `T` all whose row sums are even and whose
total linking `∑_{i, j ∈ T} A i j` is `2` modulo `4`.

## Main statements

* `ConjectureProofs.GPPV.exists_linkingForm`: existence of the lift.
* `ConjectureProofs.GPPV.exists_presentation_lk`: the formula in the linking matrix.
* `ConjectureProofs.GPPV.exists_sublink_of_lk_self_eq_half`: the sublink.
-/

open AlgebraicTopology Finset Metric Matrix
open scoped Manifold ContDiff

noncomputable section

namespace ConjectureProofs.GPPV

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A closed connected oriented 3-manifold is the result of surgery on a framed link. -/
theorem exists_isSurgery_of_connected [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M o := by
  let B : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace B.carrier := inferInstanceAs (ConnectedSpace M)
  obtain ⟨t, ⟨n, L, hL, -⟩, -⟩ :=
    ((WRT.isLinkValue_eq_of_kirbyEquivalent_proved 1 1 (Or.inl rfl)).2.2.2 B).1
  exact ⟨n, L, hL⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Every class of a rational homology sphere is a torsion class. -/
theorem mem_torsion (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) (y : (H1 M)) :
    y ∈ AddCommGroup.torsion (H1 M) := by
  have : Finite (H1 M) := hM.2.2.2.2.2
  exact isOfFinAddOrder_of_finite y

/-- A surgery presentation presents the first homology by its linking matrix, which is
nonsingular, and computes every lift of the linking form. -/
theorem exists_presentation_lk (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Kirby.IsSurgery L M o) :
    ∃ φ : (Fin m → ℤ) →+ (H1 M), Function.Surjective φ ∧
      (∀ x, φ x = 0 ↔ ∃ u, L.toLink.linkingMatrix L.framing *ᵥ u = x) ∧
      (L.toLink.linkingMatrix L.framing).det ≠ 0 ∧
      ∀ lk : (H1 M) → (H1 M) → ℚ,
        (∀ y z x, Manifold.IsLinkingValue o y z x ↔ x = (lk y z : AddCircle (1 : ℚ))) →
        ∀ (x y w : Fin m → ℤ) (k : ℤ), k ≠ 0 →
          L.toLink.linkingMatrix L.framing *ᵥ w = k • y →
          (lk (φ x) (φ y) : AddCircle (1 : ℚ)) =
            ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)) := by
  let B : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace B.carrier := hM.2.2.2.2.1
  obtain ⟨φ, l, hφ, hker, hlv, -, -, hval⟩ :=
    Kirby.IsSurgery.exists_linkingPresentation_closedOriented (B := B) h
  refine ⟨φ, hφ, hker, ?_, fun lk hlk x y w k hk hw => ?_⟩
  · have : Finite (H1 M) := hM.2.2.2.2.2
    exact (Matrix.det_ne_zero_iff_finite_of_presentation _ φ hφ hker).2 this
  · rw [← hval ⟨φ x, mem_torsion hM _⟩ ⟨φ y, mem_torsion hM _⟩ x y w k rfl rfl hk hw]
    exact ((hlk _ _ _).1 (hlv ⟨φ x, mem_torsion hM _⟩ ⟨φ y, mem_torsion hM _⟩)).symm

/-- **The linking form of a rational homology sphere.**  It has exactly one value at every pair
of classes, and a rational lift is additive, symmetric and nondegenerate modulo `ℤ`. -/
theorem exists_linkingForm (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ lk : (H1 M) → (H1 M) → ℚ,
      (∀ y z x, Manifold.IsLinkingValue o y z x ↔ x = (lk y z : AddCircle (1 : ℚ))) ∧
      (∀ y y' z, (lk (y + y') z : AddCircle (1 : ℚ)) = lk y z + lk y' z) ∧
      (∀ y z, (lk y z : AddCircle (1 : ℚ)) = lk z y) ∧
      ∀ y, (∀ z, (lk y z : AddCircle (1 : ℚ)) = 0) → y = 0 := by
  let B : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace B.carrier := hM.2.2.2.2.1
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨m, L, hL⟩ := exists_isSurgery_of_connected o
  obtain ⟨φ, l, -, -, hlv, hsymm, hnd, -⟩ :=
    Kirby.IsSurgery.exists_linkingPresentation_closedOriented (B := B) hL
  choose lk hlk using fun y z : (H1 M) =>
    QuotientAddGroup.mk_surjective (l ⟨y, mem_torsion hM y⟩ ⟨z, mem_torsion hM z⟩)
  have hl : ∀ y z, (lk y z : AddCircle (1 : ℚ)) = l ⟨y, mem_torsion hM y⟩ ⟨z, mem_torsion hM z⟩ :=
    hlk
  refine ⟨lk, fun y z x => ⟨fun h => ?_, fun h => ?_⟩, fun y y' z => ?_, fun y z => ?_,
    fun y hy => ?_⟩
  · rw [hl]; exact h.unique (hlv ⟨y, mem_torsion hM y⟩ ⟨z, mem_torsion hM z⟩)
  · rw [h, hl]; exact hlv ⟨y, mem_torsion hM y⟩ ⟨z, mem_torsion hM z⟩
  · rw [hl, hl, hl, ← AddMonoidHom.add_apply, ← map_add]; rfl
  · rw [hl, hl, hsymm]
  · have := hnd ⟨y, mem_torsion hM y⟩ fun b => by
      have hb := hy b.1
      rw [hl] at hb
      exact hb
    exact congrArg Subtype.val this

/-- A class `t` with `2 t = 0` and `lk (t, t) = 1/2` gives a sublink `T` of the surgery link
whose row sums are even and whose total linking is `2` modulo `4`. -/
theorem exists_sublink_of_lk_self_eq_half (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Kirby.IsSurgery L M o) {lk : (H1 M) → (H1 M) → ℚ}
    (hlk : ∀ y z x, Manifold.IsLinkingValue o y z x ↔ x = (lk y z : AddCircle (1 : ℚ)))
    {t : (H1 M)} (ht : t + t = 0)
    (hhalf : (lk t t : AddCircle (1 : ℚ)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) :
    ∃ T : Finset (Fin m),
      (∀ i, Even (∑ j ∈ T, L.toLink.linkingMatrix L.framing i j)) ∧
        (∑ i ∈ T, ∑ j ∈ T, L.toLink.linkingMatrix L.framing i j) % 4 = 2 := by
  obtain ⟨φ, hφ, hker, -, hval⟩ := exists_presentation_lk hM h
  set A := L.toLink.linkingMatrix L.framing with hA
  obtain ⟨x, rfl⟩ := hφ t
  obtain ⟨w, hw⟩ := (hker (x + x)).1 (by rw [map_add, ht])
  have hw2 : A *ᵥ w = (2 : ℤ) • x := by rw [hw, two_smul]
  have hval' := hval lk hlk x x w 2 two_ne_zero hw2
  rw [hhalf] at hval'
  -- the parity of `x ⬝ w`
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hval')
  have hodd : x ⬝ᵥ w = -2 * n - 1 := by
    rw [zsmul_one] at hn
    push_cast at hn
    exact_mod_cast show ((x ⬝ᵥ w : ℤ) : ℚ) = -2 * n - 1 by linarith
  let ε : Fin m → ℤ := fun i => w i % 2
  let z : Fin m → ℤ := fun i => w i / 2
  have hε : w = ε + (2 : ℤ) • z := funext fun i => by
    simp only [ε, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
  classical
  let T := Finset.univ.filter fun i => ε i = 1
  have hsum : ∀ f : Fin m → ℤ, f ⬝ᵥ ε = ∑ j ∈ T, f j := fun f => by
    rw [dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ε i = 0 ∨ ε i = 1 := by simp only [ε]; omega
    rcases this with e | e <;> simp [e]
  have hrow : A *ᵥ ε = (2 : ℤ) • (x - A *ᵥ z) := by
    rw [smul_sub, ← hw2, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, eq_sub_of_add_eq hε.symm]
  refine ⟨T, fun i => ?_, ?_⟩
  · rw [← hsum (A i)]
    exact ⟨(x - A *ᵥ z) i, by
      have := congrFun hrow i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      show (A *ᵥ ε) i = _
      rw [this, two_mul]⟩
  · have hq : ∑ i ∈ T, ∑ j ∈ T, A i j = (A *ᵥ ε) ⬝ᵥ ε := by
      rw [hsum]
      exact Finset.sum_congr rfl fun i _ => (hsum (A i)).symm
    have hsymA : (A *ᵥ z) ⬝ᵥ ε = (A *ᵥ ε) ⬝ᵥ z := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (L.toLink.linkingMatrix_isSymm L.framing).eq]
    have hxε : x ⬝ᵥ ε = -2 * n - 1 - 2 * (x ⬝ᵥ z) := by
      have : x ⬝ᵥ w = x ⬝ᵥ ε + 2 * (x ⬝ᵥ z) := by
        rw [hε, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
    rw [hq, hrow, smul_dotProduct, sub_dotProduct, hsymA, hrow, smul_dotProduct, sub_dotProduct,
      smul_eq_mul, smul_eq_mul, hxε]
    omega

end ConjectureProofs.GPPV
