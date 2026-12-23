import Canon.Lemmas.CobordismSingularities.Structured.ProductTop
import Canon.Lemmas.CobordismSingularities.Structured.ProductWalls

/-!
# The wall along the free boundary of a product with smoothed fibres

Along the free boundary of a product of a manifold with free boundary with smoothed fibres the
wall is the boundary plus the moved fibres.  It identifies the fibres over the boundary.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.isWallMap_productTopWall`: this is an
  identification of a wall.
-/

open CategoryTheory Bundle HigherBord Function

open scoped ContDiff

namespace CobordismSingularities

variable {n k l : ℕ}

/-- Sums of a sequence at the slots of a manifold with free boundary and a moved sequence that
leaves them free determine both. -/
theorem wallSlotEmb_add_shiftInf_inj {v v' p p' : ℕ → ℝ} (hp : ∀ q, p (bodySlot k q) = 0)
    (hp' : ∀ q, p' (bodySlot k q) = 0)
    (h : wallSlotEmb k v + shiftInf 0 p = wallSlotEmb k v' + shiftInf 0 p') :
    v = v' ∧ p = p' :=
  (isProductPlacing_wall k).eq_of_sum_eq hp hp' (by
    simpa only [wallSlotEmb_eq_extend, shiftInf_zero_eq_extend] using h)

/-- The coordinates of the stratum of the greatest codimension are the slots of a free
boundary. -/
theorem mem_stratumCoords_top_iff {p : ℕ} :
    p ∈ stratumCoords (k + 1) (k + 1) ↔ ∃ q, wallSlot k (q + 1) = p := by
  constructor
  · rintro (h | ⟨hp, a, ha⟩)
    · omega
    · rcases a with _ | a
      · omega
      · refine ⟨a, ?_⟩
        simp only [wallSlot, bodySlot]
        omega
  · rintro ⟨q, rfl⟩
    refine Or.inr ⟨Nat.succ_le_succ (Nat.le_add_right _ _), q + 1, ?_⟩
    have := bodySlot_sub_add_one k q
    simp only [wallSlot] at *
    omega

/-- The part in the coordinates of the greatest codimension of a sum of a boundary at the slots
and a moved sequence that leaves them free is the boundary. -/
theorem indicator_stratumCoords_top {v p : ℕ → ℝ} (hv : v 0 = 0)
    (hp : ∀ q, p (bodySlot k q) = 0) :
    (stratumCoords (k + 1) (k + 1)).indicator (wallSlotEmb k v + shiftInf 0 p) =
      wallSlotEmb k v := by
  classical
  funext i
  by_cases hi : ∃ q, wallSlot k q = i
  · obtain ⟨q, rfl⟩ := hi
    cases q with
    | zero =>
      rw [Set.indicator_of_notMem, wallSlotEmb_apply, hv]
      rintro h
      obtain ⟨q, hq⟩ := mem_stratumCoords_top_iff.1 h
      exact Nat.succ_ne_zero _ (wallSlot_injective k hq)
    | succ q =>
      rw [Set.indicator_of_mem (mem_stratumCoords_top_iff.2 ⟨q, rfl⟩), Pi.add_apply]
      show _ + p (bodySlot k q) = _
      rw [hp, add_zero]
  · rw [Set.indicator_of_notMem fun h => hi ((mem_stratumCoords_top_iff.1 h).imp'
      (fun q => q + 1) fun _ => id)]
    exact (extend_apply' v (0 : ℕ → ℝ) i hi).symm

namespace StructuredSingularityDatum

variable (X : StructuredSingularityDatum n (k + 1)) {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l} (hS : X.IsSmoothing β S) {L : Type}

include hS in
/-- A moved vector of a fibre comes from a vector of the fibre at its base point. -/
theorem IsSmoothing.exists_link_of_mem {j : Fin (k + 1)} {s : ExtSimplex l} {e p : PointVector}
    (h : ((s, e), p) ∈ S j) :
    ∃ zE ∈ X.link (Fin.last k) j, zE.1.2.2.proj = (β s).proj ∧ zE.1.1 = e := by
  obtain ⟨σ, hσ, -⟩ := hS.1 j
  rw [hσ] at h
  obtain ⟨q, ⟨zE, hE, hEq⟩, he⟩ := h
  have h1 : q = (s, e) := congrArg Prod.fst he
  subst h1
  exact ⟨zE, hE, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩

include hS in
/-- The wall along the free boundary is the boundary plus the moved fibres. -/
theorem isWallMap_productTopWall
    (H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l))
    (h0 : ∀ z ∈ H, z.1.1.1 0 = 0 ∧ z.1.2.1 0 = 0)
    (hfin : ∃ N, ∀ z ∈ H, ∀ i, N ≤ i → z.1.1.1 i = 0 ∧ z.1.2.1 i = 0) (j : Fin (k + 1)) :
    IsWallMap (k + 1) k
      (X.toStructuredShape.wallDomain (Fin.last k) j (X.productTop β H))
      (productTopWall S ((fun z => z.1) '' H) j) := by
  classical
  obtain ⟨σ, hσ, hσc, hσi, hσ0, hσs⟩ := hS.1 j
  have hD : ∀ p ∈ X.toStructuredShape.wallDomain (Fin.last k) j (X.productTop β H),
      ∃ z ∈ H, p.1 = productVector (wallSlotEmb k) z.1 0 ∧
        (p.1.1.2.2, p.2) ∈ X.smoothingDomain β j := by
    rintro _ ⟨zS, ⟨z, hz, h1, h2⟩, zE, hE, hpr, rfl⟩
    refine ⟨z, hz, h1, zE, hE, Prod.ext ?_ rfl⟩
    show zE.1.2.2.proj = (β zS.1.1.2.2).proj
    rw [hpr, h2, h1]
    rfl
  let ι : FamilyVector n l × PointVector → PointVector := fun p =>
    (p.1.1.1 + shiftInf 0 (σ (p.1.1.2.2, p.2)).1, p.1.2.1 + shiftInf 0 (σ (p.1.1.2.2, p.2)).2)
  have hsrc : Continuous fun p : FamilyVector n l × PointVector => (p.1.1.2.2, p.2) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
      continuous_snd
  have hsh : Continuous (shiftInf (0 : ℝ)) := by
    rw [shiftInf_zero_eq_extend]
    exact continuous_extend_zero Nat.succ
  have hadd : ∀ (v : ℕ → ℝ), v + (0 : PointVector).1 = v := add_zero
  refine ⟨ι, ?_, ?_, ?_, ?_, ?_, fun x e => ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨q, ⟨z, hz, rfl⟩, p, hp, h1, h2⟩
      obtain ⟨zE, hE, hpr, hEe⟩ := hS.exists_link_of_mem X hp
      refine ⟨w.1, ⟨(w.1.1, ⟨(β z.1.1.2.2).proj, (β z.1.1.2.2).basis.repr.symm z.2.snd⟩),
        ⟨z, hz, h1, rfl⟩, zE, hE, hpr, Prod.ext rfl hEe.symm⟩, Prod.ext rfl ?_⟩
      have hs : σ (z.1.1.2.2, w.1.2) = p := by
        rw [hσ] at hp
        obtain ⟨q, -, he⟩ := hp
        have e1 : q = (z.1.1.2.2, w.1.2) := congrArg Prod.fst he
        exact e1 ▸ congrArg Prod.snd he
      have hsp : w.1.1.1.2.2 = z.1.1.2.2 := by rw [h1]; rfl
      show ι w.1 = w.2
      simp only [ι, hsp, hs]
      rw [h2, h1]
      exact Prod.ext (congrArg (· + _) (hadd _)) (congrArg (· + _) (hadd _))
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨z, hz, h1, hd⟩ := hD p hp
      have hsp : p.1.1.2.2 = z.1.1.2.2 := by rw [h1]; rfl
      refine ⟨z.1, ⟨z, hz, rfl⟩, σ (p.1.1.2.2, p.2), ?_, h1, ?_⟩
      · rw [hσ]
        exact ⟨_, hd, Prod.ext (Prod.ext hsp rfl) rfl⟩
      · show ι p = _
        simp only [ι]
        rw [h1]
        exact Prod.ext (congrArg (· + _) (hadd _)) (congrArg (· + _) (hadd _))
  · have hc := hσc.comp hsrc.continuousOn fun p hp => (hD p hp).choose_spec.2.2
    exact ((continuous_fst.comp (continuous_fst.comp continuous_fst)).continuousOn.add
      (hsh.comp_continuousOn' (continuous_fst.comp_continuousOn' hc))).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn.add
        (hsh.comp_continuousOn' (continuous_snd.comp_continuousOn' hc)))
  · intro p hp q hq he
    obtain ⟨z, -, h1, hd⟩ := hD p hp
    obtain ⟨z', -, h1', hd'⟩ := hD q hq
    have a1 : ∀ p : FamilyVector n l × PointVector, ∀ z : FamilyVector (n - (k + 1) + 1) l,
        p.1 = productVector (wallSlotEmb k) z 0 →
        p.1.1.1 = wallSlotEmb k z.1.1 ∧ p.1.2.1 = wallSlotEmb k z.2.1 := fun p z h => by
      rw [h]; exact ⟨add_zero _, add_zero _⟩
    obtain ⟨v1, v2⟩ := a1 p z.1 h1
    obtain ⟨w1, w2⟩ := a1 q z'.1 h1'
    have e1 : (ι p).1 = (ι q).1 := congrArg (fun x => x.1.1) he
    have e2 : (ι p).2 = (ι q).2 := congrArg (fun x => x.1.2) he
    simp only [ι] at e1 e2
    rw [v1, w1] at e1
    rw [v2, w2] at e2
    obtain ⟨f1, g1⟩ := wallSlotEmb_add_shiftInf_inj (fun i => (hσ0 _ hd i).1)
      (fun i => (hσ0 _ hd' i).1) e1
    obtain ⟨f2, g2⟩ := wallSlotEmb_add_shiftInf_inj (fun i => (hσ0 _ hd i).2)
      (fun i => (hσ0 _ hd' i).2) e2
    have ht : p.1.1.2 = q.1.1.2 := congrArg (fun x => x.2.1) he
    have hd0 := hσi hd hd' (Prod.ext (congrArg Prod.snd ht :) (Prod.ext g1 g2))
    refine Prod.ext (Prod.ext (Prod.ext ?_ ht) (Prod.ext ?_ (congrArg (fun x => x.2.2) he :)))
      (congrArg Prod.snd hd0 :)
    · rw [v1, w1, f1]
    · rw [v2, w2, f2]
  · intro p hp
    obtain ⟨z, hz, h1, hd⟩ := hD p hp
    have hr : radialCoord (k + 1) k = 0 := by simp [radialCoord]
    have v1 : p.1.1.1 = wallSlotEmb k z.1.1.1 := by rw [h1]; exact add_zero _
    have v2 : p.1.2.1 = wallSlotEmb k z.1.2.1 := by rw [h1]; exact add_zero _
    simp only [ι, v1, v2, hr]
    refine ⟨indicator_stratumCoords_top (h0 z hz).1 fun i => (hσ0 _ hd i).1,
      indicator_stratumCoords_top (h0 z hz).2 fun i => (hσ0 _ hd i).2, ?_, ?_⟩
    · show wallSlotEmb k z.1.1.1 0 + 0 = 0
      rw [← wallSlot_zero k, wallSlotEmb_apply, (h0 z hz).1, add_zero]
    · show wallSlotEmb k z.1.2.1 0 + 0 = 0
      rw [← wallSlot_zero k, wallSlotEmb_apply, (h0 z hz).2, add_zero]
  · intro p hp q hq e1 e2
    obtain ⟨U, -, hU, r, r', Ψ, -, hr⟩ := hσs p.1.1.2.2
    obtain ⟨a, u, ha, hσp⟩ := hr _ (hD p hp).choose_spec.2.2 hU
    obtain ⟨b, v, hb, hσq⟩ := hr _ (hD q hq).choose_spec.2.2 (e1 ▸ hU)
    have hab : a = b := extendZero_injective r
      ((congrArg Prod.fst ha).symm.trans (e2.trans (congrArg Prod.fst hb)))
    show p.1.1.1 + shiftInf 0 (σ (p.1.1.2.2, p.2)).1 =
      q.1.1.1 + shiftInf 0 (σ (q.1.1.2.2, q.2)).1
    rw [hσp, hσq, hab, e1]
  · obtain ⟨U, -, hU, r, r', Ψ, -, hr⟩ := hσs x.2.2
    let res : (ℕ → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun v i => v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let put : (Fin r' → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun v => shiftInf 0 (extendZero r' v)
        map_add' := fun u v => funext fun p => by
          cases p with
          | zero => simp [shiftInf]
          | succ p => by_cases hp : p < r' <;> simp [shiftInf, extendZero, hp]
        map_smul' := fun a v => funext fun p => by
          cases p with
          | zero => simp [shiftInf]
          | succ p => by_cases hp : p < r' <;> simp [shiftInf, extendZero, hp] }
    refine ⟨(LinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ)).comp
        (LinearMap.fst ℝ ((ℕ → ℝ) × (Fin n → ℝ)) (ℕ → ℝ)) +
      (put.comp ((fderiv ℝ (Ψ x.2.2) (res e)).toLinearMap.comp res)).comp
        (LinearMap.snd ℝ ((ℕ → ℝ) × (Fin n → ℝ)) (ℕ → ℝ)), fun p hp hx he => ?_⟩
    obtain ⟨a, u, ha, hσp⟩ := hr _ (hD p hp).choose_spec.2.2 (by rw [hx]; exact hU)
    have hres : ∀ w : Fin r → ℝ, res (extendZero r w) = w := fun w => funext fun i => by
      simp [res, extendZero]
    have h2 : p.2 = (extendZero r a, extendZero r u) := ha
    have he' : extendZero r a = e := by rw [← he, h2]
    show p.1.2.1 + shiftInf 0 (σ (p.1.1.2.2, p.2)).2 =
      p.1.2.1 + put (fderiv ℝ (Ψ x.2.2) (res e) (res p.2.2))
    rw [hσp, h2, ← he', hres, hres, hx]
    rfl
  · intro p₀ hp₀
    obtain ⟨N, hN⟩ := hfin
    obtain ⟨U, hU, hU0, r, r', Ψ, ⟨hΨ, hΨc⟩, hr⟩ := hσs p₀.1.1.2.2
    set N' : ℕ := (Finset.range N).sup fun q => wallSlot k q + 1 with hN'
    let R : ℕ := max N' (r' + 1)
    let A : (Fin r' → ℝ) →L[ℝ] (Fin R → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun v i => shiftInf 0 (extendZero r' v) i
        map_add' := fun u v => funext fun ⟨p, _⟩ => by
          cases p with
          | zero => simp [shiftInf]
          | succ p => by_cases hp : p < r' <;> simp [shiftInf, extendZero, hp]
        map_smul' := fun a v => funext fun ⟨p, _⟩ => by
          cases p with
          | zero => simp [shiftInf]
          | succ p => by_cases hp : p < r' <;> simp [shiftInf, extendZero, hp] }
    let cst : TotalInf n l → Fin R → ℝ := fun x i => x.1 i
    have hcst : Continuous cst := continuous_pi fun i => (continuous_apply _).comp continuous_fst
    have hs : Continuous fun x : TotalInf n l => x.2.2 := continuous_snd.comp continuous_snd
    refine ⟨(fun x => x.2.2) ⁻¹' U, hU.preimage hs, hU0, r, R,
      fun x e => cst x + A (Ψ x.2.2 e),
      IsSmoothFamily.const_add_comp (Ψ := fun x : TotalInf n l => Ψ x.2.2)
        ⟨fun x hx => hΨ _ hx, fun q => (hΨc q).comp
          (f := fun p : TotalInf n l × (Fin r → ℝ) => (p.1.2.2, p.2))
          ((hs.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp⟩
        hcst.continuousOn A, ?_⟩
    intro p hp hpU hv0
    obtain ⟨z, hz, h1, hd⟩ := hD p hp
    obtain ⟨a, u, ha, hσp⟩ := hr _ hd hpU
    refine ⟨a, u, ha, ?_⟩
    have hd' : fderiv ℝ (fun e => cst p.1.1 + A (Ψ p.1.1.2.2 e)) a u =
        A (fderiv ℝ (Ψ p.1.1.2.2) a u) :=
      congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) => L u)
        ((A.hasFDerivAt.comp a
          (((hΨ _ hpU).differentiable (by simp)) a).hasFDerivAt).const_add (cst p.1.1)).fderiv
    have hlift : ∀ w i, R ≤ i → shiftInf 0 (extendZero r' w) i = 0 := fun w i hi => by
      cases i with
      | zero => rfl
      | succ i =>
        simp only [shiftInf, extendZero]
        exact dif_neg fun h => absurd hi (by simp only [R]; omega)
    have hslot : ∀ i, R ≤ i → p.1.1.1 i = 0 := fun i hi => by
      rw [h1]
      show wallSlotEmb k z.1.1.1 i + 0 = 0
      rw [add_zero]
      by_cases hh : ∃ q, wallSlot k q = i
      · obtain ⟨q, rfl⟩ := hh
        rw [wallSlotEmb_apply]
        refine (hN z hz q (not_lt.1 fun hq => ?_)).1
        have := Finset.le_sup (f := fun q => wallSlot k q + 1) (Finset.mem_range.2 hq)
        simp only [R, ← hN'] at hi this
        omega
      · exact extend_apply' _ _ _ hh
    rw [hd']
    simp only [ι, hσp]
    refine Prod.ext ?_ ?_
    · refine (extendZero_restrict ?_).symm.trans (congrArg (extendZero R) (funext fun i => rfl))
      intro i hi
      simp [hslot i hi, hlift _ i hi]
    · rw [show p.1.2.1 = 0 from congrArg Prod.fst hv0, zero_add]
      exact (extendZero_restrict (hlift _)).symm

end StructuredSingularityDatum

end CobordismSingularities
