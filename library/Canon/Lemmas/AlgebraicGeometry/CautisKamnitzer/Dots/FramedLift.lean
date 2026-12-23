/-
Flat lifts of framed submodules to dual numbers.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Bundle
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Basic

/-!
# Flat lifts of framed submodules to dual numbers

A submodule over dual numbers lifts one over the ring flatly when it reduces onto it and contains
`ε w` only if it reduces to a submodule containing the reduction of `w`.  Flat lifts of framed
submodules are framed by the same frames, and preimages under deformations `z - q` of `z` keep flat
lifts.  These make the deformed correspondences of caps.

## Main results

* `Submodule.IsFlatLift`, `Submodule.IsFlatLift.isFramed`, `Submodule.IsFlatLift.sup_span`
* `CautisKamnitzer.isFlatLift_comap_shift_sub`
-/

noncomputable section

open DualNumber TrivSqZeroExt Matrix

namespace Submodule

variable {D : Type} [CommRing D] [Algebra ℂ D] {ι κ : Type}

/-- The reduction of a vector. -/
abbrev fstVec (v : ι → D[ε]) : ι → D := (fstHom ℂ D D).toRingHom ∘ v

/-- A vector reducing to zero is a multiple of `ε`. -/
theorem exists_eq_eps_smul {v : ι → D[ε]} (hv : fstVec v = 0) :
    v = (ε : D[ε]) • fun p => inl (TrivSqZeroExt.snd (v p)) := by
  funext p
  have h : TrivSqZeroExt.fst (v p) = 0 := congrFun hv p
  ext <;> simp [h]

/-- A multiple of `ε` reduces to zero. -/
theorem fstVec_eps_smul (w : ι → D[ε]) : fstVec ((ε : D[ε]) • w) = 0 :=
  funext fun p => by simp [fstVec]

theorem fstVec_inl (v : ι → D) : fstVec (fun p => (inl (v p) : D[ε])) = v :=
  funext fun p => by simp [fstVec]

/-- The submodule `P` over dual numbers **lifts** `P₀` flatly. -/
structure IsFlatLift (P : Submodule D[ε] (ι → D[ε])) (P₀ : Submodule D (ι → D)) : Prop where
  fst_mem : ∀ v ∈ P, fstVec v ∈ P₀
  exists_lift : ∀ v ∈ P₀, ∃ u ∈ P, fstVec u = v
  mem_of_eps_smul : ∀ w, (ε : D[ε]) • w ∈ P → fstVec w ∈ P₀

namespace IsFlatLift

variable {P : Submodule D[ε] (ι → D[ε])} {P₀ : Submodule D (ι → D)}

/-- A flat lift reduces onto the submodule. -/
theorem coordMap_fst (h : IsFlatLift P P₀) : coordMap (fstHom ℂ D D).toRingHom P = P₀ := by
  refine le_antisymm (span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact h.fst_mem u hu
  · obtain ⟨u, hu, rfl⟩ := h.exists_lift v hv
    exact comp_mem_coordMap hu

/-- A framed submodule lifts its reduction flatly. -/
theorem of_isFrameMatrix [Fintype κ] [DecidableEq κ] {s : κ → ι} {M : Matrix ι κ D[ε]}
    (hM : P.IsFrameMatrix s M) : IsFlatLift P (coordMap (fstHom ℂ D D).toRingHom P) := by
  have hM₀ := hM.coordMap (fstHom ℂ D D).toRingHom
  refine ⟨fun v hv => comp_mem_coordMap hv, fun v hv => ?_, fun w hw => hM₀.mem_iff.2 ?_⟩
  · refine ⟨M *ᵥ fun l => inl ((v ∘ s) l), hM.mulVec_mem _, ?_⟩
    refine Eq.trans (funext fun p => RingHom.map_mulVec _ M _ p) ?_
    rw [show (fstHom ℂ D D).toRingHom ∘ (fun l => (inl ((v ∘ s) l) : D[ε])) = v ∘ s from
      fstVec_inl _]
    exact hM₀.mem_iff.1 hv
  · have h0 : fstVec (M *ᵥ (w ∘ s) - w) = 0 := funext fun p => by
      have h1 := congrFun (hM.mem_iff.1 hw) p
      rw [show ((ε : D[ε]) • w) ∘ s = (ε : D[ε]) • (w ∘ s) from rfl, mulVec_smul, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h1
      have h2 := congrArg TrivSqZeroExt.snd h1
      simp only [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, one_mul,
        zero_add] at h2
      show TrivSqZeroExt.fst ((M *ᵥ (w ∘ s)) p - w p) = 0
      rw [TrivSqZeroExt.fst_sub, h2, sub_self]
    refine Eq.trans ?_ (funext fun p => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (congrFun h0 p)))
    exact funext fun p => (RingHom.map_mulVec _ M _ p).symm

/-- **A flat lift of a framed submodule is framed by the same frame.** -/
theorem isFramed [Fintype κ] [DecidableEq κ] (h : IsFlatLift P P₀) {s : κ → ι}
    (hs : P₀.IsFramed s) : P.IsFramed s := by
  obtain ⟨M₀, hM₀⟩ := hs
  choose u hu hu' using fun b => h.exists_lift _ (hM₀.col_mem b)
  let M : Matrix ι κ D[ε] := fun p b => u b p
  have hmap : M.map (fstHom ℂ D D) = M₀ := by
    ext p b
    exact congrFun (hu' b) p
  have hdet : IsUnit (M.submatrix s id).det := by
    refine isUnit_iff_isUnit_fst.2 ?_
    have h1 : (fstHom ℂ D D).toRingHom (M.submatrix s id).det = 1 := by
      rw [RingHom.map_det]
      show ((M.map (fstHom ℂ D D)).submatrix s id).det = 1
      rw [hmap, hM₀.1, det_one]
    exact (show TrivSqZeroExt.fst (M.submatrix s id).det = 1 from h1) ▸ isUnit_one
  have hmem (v : κ → D[ε]) : M *ᵥ v ∈ P := by
    rw [mulVec_eq_sum]
    exact sum_mem fun b _ => smul_of_tower_mem P _ (hu b)
  let M' := M * (M.submatrix s id)⁻¹
  have hM' : M'.submatrix s id = 1 := by
    rw [Matrix.submatrix_mul _ _ s id id Function.bijective_id, submatrix_id_id,
      mul_nonsing_inv _ hdet]
  have hmem' (v : κ → D[ε]) : M' *ᵥ v ∈ P := by
    rw [← mulVec_mulVec]
    exact hmem _
  refine ⟨M', hM', le_antisymm (fun y hy => ⟨y ∘ s, ?_⟩) ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hmem' v
  · set z := y - M' *ᵥ (y ∘ s)
    have hz : z ∈ P := sub_mem hy (hmem' _)
    have hzs : z ∘ s = 0 := by
      have : (M' *ᵥ (y ∘ s)) ∘ s = y ∘ s := by
        show M'.submatrix s id *ᵥ (y ∘ s) = _
        rw [hM', one_mulVec]
      funext l
      exact sub_eq_zero.2 (congrFun this l).symm
    have h0 : fstVec z = 0 := hM₀.eq_zero_of_comp (h.fst_mem z hz) (funext fun l => by
      exact (congrArg (fstHom ℂ D D) (congrFun hzs l)).trans (map_zero _))
    have hw := h.mem_of_eps_smul _ (exists_eq_eps_smul h0 ▸ hz)
    rw [fstVec_inl] at hw
    have h2 : (fun p => TrivSqZeroExt.snd (z p)) = 0 := hM₀.eq_zero_of_comp hw (funext fun l => by
      exact (congrArg TrivSqZeroExt.snd (congrFun hzs l)).trans TrivSqZeroExt.snd_zero)
    have : z = 0 := by
      refine funext fun p => TrivSqZeroExt.ext (congrFun h0 p) (congrFun h2 p)
    exact (sub_eq_zero.1 this).symm

/-- A line through a vector outside, read by a form, keeps flat lifts. -/
theorem sup_span [Fintype ι] (h : IsFlatLift P P₀) {x : ι → D[ε]} {c : ι → D}
    (hc : c ⬝ᵥ fstVec x = 1) (hk : ∀ y ∈ P₀, c ⬝ᵥ y = 0) :
    IsFlatLift (P ⊔ span D[ε] {x}) (P₀ ⊔ span D {fstVec x}) := by
  have hred (m : ι → D[ε]) (r : D[ε]) : fstVec (m + r • x) = fstVec m + TrivSqZeroExt.fst r • fstVec x :=
    funext fun p => by simp [fstVec]
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun w hw => ?_⟩
  · obtain ⟨m, hm, z, hz, rfl⟩ := mem_sup.1 hv
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hz
    rw [hred]
    exact add_mem (mem_sup_left (h.fst_mem m hm))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  · obtain ⟨m₀, hm₀, z, hz, rfl⟩ := mem_sup.1 hv
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hz
    obtain ⟨m, hm, rfl⟩ := h.exists_lift m₀ hm₀
    exact ⟨m + (inl r : D[ε]) • x, add_mem (mem_sup_left hm)
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _))), by rw [hred, fst_inl]⟩
  · obtain ⟨m, hm, z, hz, hsum⟩ := mem_sup.1 hw
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hz
    have h0 := congrArg (fun v => c ⬝ᵥ fstVec v) hsum
    simp only [hred, fstVec_eps_smul, dotProduct_add, hk _ (h.fst_mem m hm), dotProduct_smul, hc,
      smul_eq_mul, mul_one, zero_add, dotProduct_zero] at h0
    have hr : r • x = (ε : D[ε]) • ((inl (TrivSqZeroExt.snd r) : D[ε]) • x) := by
      rw [smul_smul]
      congr 1
      ext <;> simp [h0]
    have hm' : (ε : D[ε]) • (w - (inl (TrivSqZeroExt.snd r) : D[ε]) • x) ∈ P := by
      rw [smul_sub, ← hsum, ← hr, add_sub_cancel_right]
      exact hm
    have := h.mem_of_eps_smul _ hm'
    rw [show fstVec w = fstVec (w - (inl (TrivSqZeroExt.snd r) : D[ε]) • x) + TrivSqZeroExt.snd r • fstVec x from
      funext fun p => by simp [fstVec]]
    exact add_mem (mem_sup_left this) (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))

end IsFlatLift

end Submodule

namespace CautisKamnitzer

open Submodule

variable {D : Type} [CommRing D] [Algebra ℂ D] {N : ℕ}
  {P : Submodule D[ε] (Fin 2 × Fin N → D[ε])} {P₀ : Submodule D (Fin 2 × Fin N → D)}

/-- **Preimages under a deformation of `z` keep flat lifts**, when the submodule and the preimage
lie in the image of `z`. -/
theorem isFlatLift_comap_shift_sub (hP : IsFlatLift P P₀) {q : D[ε]} (hq : TrivSqZeroExt.fst q = 0)
    (hN : 0 < N) (hPr : P ≤ LinearMap.range (shift D[ε] N))
    (hPr₀ : P₀.comap (shift D N) ≤ LinearMap.range (shift D N)) :
    IsFlatLift (P.comap (shift D[ε] N - q • LinearMap.id (R := D[ε]) (M := Fin 2 × Fin N → D[ε]))) (P₀.comap (shift D N)) := by
  have hq' : (ε : D[ε]) * q = 0 := by ext <;> simp [hq]
  have happ (v : Fin 2 × Fin N → D[ε]) :
      (shift D[ε] N - q • LinearMap.id (R := D[ε]) (M := Fin 2 × Fin N → D[ε])) v = shift D[ε] N v - q • v := rfl
  have hred (v : Fin 2 × Fin N → D[ε]) :
      fstVec (shift D[ε] N v - q • v) = shift D N (fstVec v) := by
    rw [fstVec, ← shift_comp]
    exact funext fun p => by simp [hq]
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun w hw => ?_⟩
  · rw [mem_comap, happ] at hv
    exact mem_comap.2 (hred v ▸ hP.fst_mem _ hv)
  · obtain ⟨m, hm, hm'⟩ := hP.exists_lift _ (mem_comap.1 hv)
    let u₀ : Fin 2 × Fin N → D[ε] := fun p => inl (v p)
    set r := m - (shift D[ε] N u₀ - q • u₀)
    have hr : fstVec r = 0 := by
      have h1 := hred u₀
      rw [show fstVec u₀ = v from fstVec_inl v] at h1
      funext p
      show (fstHom ℂ D D).toRingHom (m p - (shift D[ε] N u₀ - q • u₀) p) = 0
      rw [map_sub]
      exact sub_eq_zero.2 ((congrFun hm' p).trans (congrFun h1 p).symm)
    have htop : (fun p => (inl (TrivSqZeroExt.snd (r p)) : D[ε])) ∈ LinearMap.range (shift D[ε] N) := by
      refine (mem_range_shift_iff hN).2 fun b => ?_
      show inl (TrivSqZeroExt.snd (r (b, _))) = 0
      rw [show r (b, ⟨N - 1, by omega⟩) = 0 from ?_, TrivSqZeroExt.snd_zero, inl_zero]
      show m _ - (shift D[ε] N u₀ _ - q * u₀ _) = 0
      rw [(mem_range_shift_iff hN).1 (hPr hm) b,
        shift_apply_of_le _ _ _ (show N ≤ N - 1 + 1 by omega),
        show u₀ (b, ⟨N - 1, by omega⟩) = 0 from
          (congrArg inl ((mem_range_shift_iff hN).1 (hPr₀ hv) b)).trans (inl_zero _)]
      simp
    obtain ⟨u', hu'⟩ := htop
    refine ⟨u₀ + (ε : D[ε]) • u', ?_, ?_⟩
    · rw [mem_comap, happ, map_add, map_smul, hu', ← exists_eq_eps_smul hr, smul_add, smul_smul,
        mul_comm q, hq', zero_smul, add_zero]
      have : shift D[ε] N u₀ + r - q • u₀ = m := by
        show shift D[ε] N u₀ + (m - (shift D[ε] N u₀ - q • u₀)) - q • u₀ = m
        abel
      rwa [this]
    · exact funext fun p => by simp [fstVec, u₀]
  · rw [mem_comap, happ, map_smul, smul_smul, mul_comm q, hq', zero_smul, sub_zero] at hw
    refine mem_comap.2 ?_
    have := hP.mem_of_eps_smul _ hw
    rwa [fstVec, shift_comp] at this

end CautisKamnitzer

end
