import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Conjugation

lemma conj_chi (b a : ZMod n) : (starRingEnd ℂ) (chi n b a) = chi n (-b) a := by
  rw [chi, chi, mul_neg, AddChar.map_neg_eq_conj]

omit [NeZero n] in
lemma bp_reverse (Y : ExtendedSurface) (i : Y.boundaryIndex) : bp Y.reverse i = bp Y i := by
  show Y.param i (stdPLCircle.reflect (vtx 0)) = Y.param i (vtx 0)
  rw [reflect_vtx0]

omit [NeZero n] in
lemma marks_reverse (Y : ExtendedSurface) : marks Y.reverse = marks Y := by
  ext x
  exact ⟨fun ⟨i, hi⟩ => ⟨i, (bp_reverse Y i).symm.trans hi⟩,
    fun ⟨i, hi⟩ => ⟨i, (bp_reverse Y i).trans hi⟩⟩

omit [NeZero n] in
lemma paramC_reverse (h1 : SurfTop) (Y : ExtendedSurface) (i : Y.boundaryIndex) :
    paramC Y.reverse i = (paramC Y i).comp reflC :=
  ContinuousMap.ext fun t =>
    (paramC_apply h1 Y.reverse i t).trans (paramC_apply h1 Y i (reflC t)).symm

omit [NeZero n] in
lemma hol_reverse (h1 : SurfTop) (h2 : LoopReflect (ZMod n)) (Y : ExtendedSurface)
    (i : Y.boundaryIndex) (ρ : Coc (ZMod n) Y.carrier) :
    hol Y.reverse i ρ = - hol Y i ρ := by
  show ev (pull (paramC Y.reverse i) ρ) stdLoop = -ev (pull (paramC Y i) ρ) stdLoop
  rw [paramC_reverse h1]
  exact h2 (pull (paramC Y i) ρ)

lemma conj_wt (h1 : SurfTop) (Y : LES n) (g : Y.toExtendedSurface.carrier → ZMod n) :
    (starRingEnd ℂ) (wt n Y g) = wt n Y.reverse g := by
  have := (h1 Y.toExtendedSurface).2.2.2.1
  let _ : Fintype Y.toExtendedSurface.boundaryIndex := Fintype.ofFinite _
  let _ : Fintype Y.reverse.toExtendedSurface.boundaryIndex :=
    (inferInstance : Fintype Y.toExtendedSurface.boundaryIndex)
  unfold wt
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [conj_chi]
  exact congrArg (fun y => chi n (-(Y.label i).2) (g y)) (bp_reverse _ i).symm

omit [NeZero n] in
/-- the normalised sum only depends on the set of marked points -/
lemma avgP_congr {X : Type} [TopologicalSpace X] {P P' : Set X} (h : P = P')
    (F : Coc (ZMod n) X → ℂ) : avgP P F = avgP P' F := by
  subst h; rfl

/-- a function of V is determined by its values on representatives of the bundle classes -/
lemma eq_zero_of_out {Y : LES n} {φ : Coc (ZMod n) Y.toExtendedSurface.carrier → ℂ}
    (hφ : φ ∈ Vsp n Y)
    (h : ∀ x : Bun (ZMod n) Y.toExtendedSurface.carrier (marks Y.toExtendedSurface),
      φ (Quotient.out x) = 0) : φ = 0 := by
  funext ρ
  set x : Bun (ZMod n) Y.toExtendedSurface.carrier (marks Y.toExtendedSurface) :=
    QuotientAddGroup.mk ρ
  have hx : (QuotientAddGroup.mk (Quotient.out x) : Bun (ZMod n) _ _) = QuotientAddGroup.mk ρ :=
    QuotientAddGroup.out_eq' x
  obtain ⟨g, -, hg⟩ := AddSubgroup.mem_map.1 (QuotientAddGroup.eq.1 hx)
  have hρ : ρ = Quotient.out x + cob g := by rw [hg]; abel
  rw [hρ, hφ.equiv, h x, mul_zero]; rfl

end Conjugation

namespace Conjugation
theorem conjMem (h1 : SurfTop) (h2 : LoopReflect (ZMod n)) : ConjMem n := by
  intro Y φ
  constructor
  · intro hφ
    refine ⟨fun (ρ : Coc (ZMod n) Y.toExtendedSurface.carrier) g => ?_,
      fun (ρ : Coc (ZMod n) Y.toExtendedSurface.carrier) (i : Y.toExtendedSurface.boundaryIndex)
        hi => ?_⟩
    · exact (congrArg (starRingEnd ℂ) (hφ.equiv ρ g)).trans
        ((map_mul _ _ _).trans (congrArg (· * _) (conj_wt n h1 Y g)))
    · show (starRingEnd ℂ) (φ ρ) = 0
      rw [hφ.supp ρ i ?_, map_zero]
      intro h
      exact hi ((hol_reverse n h1 h2 _ i ρ).trans (congrArg Neg.neg h))
  · intro hφ
    refine ⟨fun ρ g => ?_, fun ρ i hi => ?_⟩
    · have h : (starRingEnd ℂ) (φ (ρ + cob g)) = wt n Y.reverse g * (starRingEnd ℂ) (φ ρ) :=
        hφ.equiv ρ g
      have h' := congrArg (starRingEnd ℂ) h
      rw [Complex.conj_conj, map_mul, Complex.conj_conj, ← conj_wt n h1,
        Complex.conj_conj] at h'
      exact h'
    · have h : (starRingEnd ℂ) (φ ρ) = 0 := hφ.supp ρ i fun h => hi ?_
      · exact (map_eq_zero _).1 h
      · have h3 : -hol Y.toExtendedSurface i ρ = -(Y.label i).1 :=
          (hol_reverse n h1 h2 Y.toExtendedSurface i ρ).symm.trans h
        exact neg_inj.1 h3
end Conjugation

omit [NeZero n] in
theorem avgRev : AvgRev n := fun Y F => Conjugation.avgP_congr n (Conjugation.marks_reverse Y) F

namespace Conjugation
theorem avgPos (h3 : BunFinite (ZMod n)) : AvgPos n := by
  intro Y φ hφ h0
  obtain ⟨hB, hG⟩ := h3 Y.toExtendedSurface
  let _ : Fintype (Bun (ZMod n) Y.toExtendedSurface.carrier (marks Y.toExtendedSurface)) :=
    Fintype.ofFinite _
  have hc : (Nat.card (Gam (ZMod n) (marks Y.toExtendedSurface)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [avg, avgP, finsum_eq_sum_of_fintype, mul_eq_zero] at h0
  have hsum := h0.resolve_left (inv_ne_zero hc)
  simp only [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero] at hsum
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg _).1 hsum
  exact eq_zero_of_out n hφ fun x => Complex.normSq_eq_zero.1 (hterm x (Finset.mem_univ x))

end Conjugation

end DijkgraafWitten
