/-
Vectors over the vertices of the developed tetrahedra of complete shapes.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.IdealVectors
import Canon.Lemmas.SpineCalculus.OneLoop.CuspPotential
import Canon.Lemmas.SpineCalculus.OneLoop.NullVectors
import Canon.Lemmas.SpineCalculus.OneLoop.VertexLift

/-!
# Vector lifts of the ideal vertices

A developing map puts the ideal vertices of every tetrahedron on the sphere at infinity.  At a
complete shape they lift to vectors of `ℂ²` that the pairing matrices of the faces carry to each
other up to sign: the squared lengths are fixed by the potential on the truncation triangles.

## Main results

* `SpineCalculus.OneLoop.exists_vectorLift`: the lifts, with the shapes as their pair products.
* `SpineCalculus.OneLoop.exists_vertexLift`: the same as a lift of the vertices with these shapes.
-/

noncomputable section

open Finset Matrix
open TuraevViro TuraevViro.GluedTetrahedra Canon.IdealTetrahedron
open scoped MatrixGroups OnePoint

namespace SpineCalculus.OneLoop

/-- Vectors with the same point at infinity are proportional. -/
theorem exists_smul_of_vecPoint_eq {v w : Fin 2 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : vecPoint v = vecPoint w) : ∃ k : ℂ, k ≠ 0 ∧ v = k • w := by
  by_cases h1 : v 1 = 0
  · have h2 : w 1 = 0 := by
      by_contra h2
      simp [vecPoint, h1, h2] at h
    have v0 : v 0 ≠ 0 := fun e => hv (funext (Fin.forall_fin_two.2 ⟨e, h1⟩))
    have w0 : w 0 ≠ 0 := fun e => hw (funext (Fin.forall_fin_two.2 ⟨e, h2⟩))
    exact ⟨v 0 / w 0, div_ne_zero v0 w0, funext (Fin.forall_fin_two.2
      ⟨by simp [w0], by simp [h1, h2]⟩)⟩
  · have h2 : w 1 ≠ 0 := fun h2 => by simp [vecPoint, h1, h2] at h
    simp only [vecPoint, if_neg h1, if_neg h2, OnePoint.coe_eq_coe] at h
    refine ⟨v 1 / w 1, div_ne_zero h1 h2, funext (Fin.forall_fin_two.2 ⟨?_, by simp [h2]⟩)⟩
    rw [div_eq_div_iff h1 h2] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h

/-- Scaling a side vector only sees the square of the factor at its vertex. -/
theorem sideVec_smul {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (u v w : Fin 2 → ℂ) :
    sideVec (a • u) (b • v) (c • w) = sideVec u v w / a ^ 2 := by
  simp only [sideVec, brk, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- In an even order, the product of the determinants of the first and of the last two standard
vertices is the side of the parameter of the first two. -/
theorem brk_mul_brk_standardVector (z : ℂ) {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = 1) :
    brk (standardVector z (π 0)) (standardVector z (π 1)) *
        brk (standardVector z (π 2)) (standardVector z (π 3)) =
      sideVector z (pairIndex (π 0) (π 1)) := by
  have key : ∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 →
      (π 0, π 1, π 2, π 3, pairIndex (π 0) (π 1)) ∈
        [((0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4), (0 : Fin 3)),
          (1, 0, 3, 2, 0), (2, 3, 0, 1, 0), (3, 2, 1, 0, 0),
          (0, 2, 3, 1, 1), (2, 0, 1, 3, 1), (3, 1, 0, 2, 1), (1, 3, 2, 0, 1),
          (0, 3, 1, 2, 2), (3, 0, 2, 1, 2), (1, 2, 0, 3, 2), (2, 1, 3, 0, 2)] := by
    decide +kernel
  have h := key π hπ
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
  · obtain ⟨e0, e1, e2, e3, ej⟩ := h
    rw [ej, e0, e1, e2, e3]
    simp [standardVector, brk, sideVector]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **Vector lifts of the ideal vertices**: at a complete shape with developing holonomy `ρ` the
vertices lift to vectors carried into each other up to sign by the matrices of the faces, and the
products of their determinants at opposite edges are proportional to the sides `1 - z`, `z`,
`-1`. -/
theorem exists_vectorLift (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ) :
    ∃ (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
      (w : T.Tet → Fin 4 → Fin 2 → ℂ) (A : T.Face → SL(2, ℂ)),
      (∀ f, (A f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f)) ∧
      (∀ t a b, a ≠ b → brk (w t a) (w t b) ≠ 0) ∧
      (∀ f b, b ≠ (T.side (f, false)).2 →
        (A f : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w (T.side (f, false)).1 b =
            w (T.side (f, true)).1 (T.perm f b) ∨
          (A f : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w (T.side (f, false)).1 b =
            -w (T.side (f, true)).1 (T.perm f b)) ∧
      ∀ t, ∃ κ : ℂ, κ ≠ 0 ∧
        brk (w t 0) (w t 1) * brk (w t 2) (w t 3) = κ * sideVector (z t) 0 ∧
        brk (w t 0) (w t 2) * brk (w t 3) (w t 1) = κ * sideVector (z t) 1 ∧
        brk (w t 0) (w t 3) * brk (w t 1) (w t 2) = κ * sideVector (z t) 2 := by
  classical
  obtain ⟨μ, hμ, hglue⟩ := exists_cuspPotential hz
  obtain ⟨hne, γ, g, hg⟩ := hdev
  choose A hA hpt using hg
  have hv (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) :
      brk (standardVector (z t) a) (standardVector (z t) b) ≠ 0 :=
    vecDet_standardVector_ne_zero (hne t).1 (hne t).2 hab
  let R : T.Tet → Fin 4 → ℂ := fun t a =>
    ∏ c ∈ univ.erase a, brk (standardVector (z t) a) (standardVector (z t) c)
  have hR (t : T.Tet) (a : Fin 4) : R t a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c hc => hv t (Finset.ne_of_mem_erase hc).symm
  choose s hs using fun t a => IsAlgClosed.exists_pow_nat_eq (R t a * μ t a)⁻¹ two_pos
  have hs0 (t : T.Tet) (a : Fin 4) : s t a ≠ 0 := fun e => by
    simpa [e, hR, hμ] using (hs t a).symm
  let w : T.Tet → Fin 4 → Fin 2 → ℂ := fun t a =>
    s t a • ((g t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ standardVector (z t) a)
  have hbrk (t : T.Tet) (a b : Fin 4) :
      brk (w t a) (w t b) =
        s t a * s t b * brk (standardVector (z t) a) (standardVector (z t) b) := by
    rw [← brk_mulVec (standardVector (z t) a) (standardVector (z t) b) (g t)]
    simp only [w, brk, Pi.smul_apply, smul_eq_mul]
    ring
  have hw0 (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) : brk (w t a) (w t b) ≠ 0 := by
    rw [hbrk]
    exact mul_ne_zero (mul_ne_zero (hs0 t a) (hs0 t b)) (hv t hab)
  -- the sides of the truncation triangles are the vectors of the potential
  have hside (t : T.Tet) {π : Equiv.Perm (Fin 4)} (hπ : Equiv.Perm.sign π = 1) :
      sideVec (w t (π 0)) (w t (π 2)) (w t (π 3)) =
        μ t (π 0) * sideVector (z t) (pairIndex (π 0) (π 1)) := by
    have hset : ∀ π : Equiv.Perm (Fin 4),
        univ.erase (π 0) = ({π 1, π 2, π 3} : Finset (Fin 4)) := by decide +kernel
    have hπne {i j : Fin 4} (h : i ≠ j) : π i ≠ π j := π.injective.ne h
    have h2 := hv t (hπne (i := 0) (j := 2) (by decide))
    have h3 := hv t (hπne (i := 0) (j := 3) (by decide))
    have h1 := hv t (hπne (i := 0) (j := 1) (by decide))
    rw [show sideVec (w t (π 0)) (w t (π 2)) (w t (π 3)) = _ from
      sideVec_smul (hs0 t _) (hs0 t _) (hs0 t _) _ _ _, sideVec_mulVec, hs,
      ← brk_mul_brk_standardVector _ hπ, sideVec]
    simp only [R, hset π]
    rw [Finset.prod_insert (by simp [hπne (i := 1) (j := 2) (by decide),
        hπne (i := 1) (j := 3) (by decide)]),
      Finset.prod_insert (by simp [hπne (i := 2) (j := 3) (by decide)]), Finset.prod_singleton]
    have := hμ t (π 0)
    field_simp
  refine ⟨γ, w, A, hA, fun t a b => hw0 t, fun f b hb => ?_, fun t =>
    ⟨∏ a, s t a, Finset.prod_ne_zero_iff.2 fun a _ => hs0 t a, ?_, ?_, ?_⟩⟩
  · set t := (T.side (f, false)).1
    set o := (T.side (f, false)).2
    set t' := (T.side (f, true)).1
    set o' := (T.side (f, true)).2
    -- proportional vectors at glued vertices
    have hk : ∀ c, c ≠ o → ∃ k : ℂ, k ≠ 0 ∧
        (A f : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w t c = k • w t' (T.perm f c) := by
      intro c hc
      have hne0 : ∀ t c, w t c ≠ 0 := fun t c => by
        obtain ⟨d, hd⟩ := exists_ne c
        exact ne_zero_of_brk_ne_zero (hw0 t hd.symm)
      have hstd : ∀ t c, standardVector (z t) c ≠ 0 := fun t c => by
        obtain ⟨d, hd⟩ := exists_ne c
        exact ne_zero_of_brk_ne_zero (hv t hd.symm)
      have e := hpt f c hc
      rw [← vecPoint_standardVector, ← vecPoint_standardVector,
        moebiusAtInfinity_vecPoint _ (hstd _ _), moebiusAtInfinity_vecPoint _ (hstd _ _),
        ← vecPoint_smul (hs0 t c), ← vecPoint_smul (hs0 t' (T.perm f c))
          (((g t' : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ _),
        Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ← mulVec_smul] at e
      refine exists_smul_of_vecPoint_eq (fun h => hne0 t c ?_) (hne0 _ _) e
      have h' := congrArg (((A f)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).mulVec h
      rwa [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mulVec, mulVec_zero] at h'
    have find : ∀ a d : Fin 4, a ≠ d →
        ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = d := by decide +kernel
    obtain ⟨π, hπ, hπ0, hπ1⟩ := find b o hb
    have hne2 : π 2 ≠ o := hπ1 ▸ π.injective.ne (by decide)
    have hne3 : π 3 ≠ o := hπ1 ▸ π.injective.ne (by decide)
    obtain ⟨k, hk0, hkb⟩ := hk b hb
    obtain ⟨k₂, hk2, hk2'⟩ := hk _ hne2
    obtain ⟨k₃, hk3, hk3'⟩ := hk _ hne3
    have hS := hside t hπ
    have hπ' : Equiv.Perm.sign (T.perm f * π * Equiv.swap 2 3) = 1 := by
      simp [Equiv.Perm.sign_mul, (isOrientedIdeal_of_isCompleteShape hz).2 f, hπ,
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    have hS' := hside t' hπ'
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 4) ≠ 2 by decide)
        (show (0 : Fin 4) ≠ 3 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 2 by decide)
        (show (1 : Fin 4) ≠ 3 by decide), hπ0, hπ1] at hS hS'
    have hpot := hglue t b o (Ne.symm hb)
    rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at hpot
    rw [show T.perm f o = o' from T.perm_apex f, hpot, sideVec_swap] at hS'
    rw [← sideVec_mulVec _ _ _ (A f), hkb, hk2', hk3', sideVec_smul hk0 hk2 hk3] at hS
    rw [← hS, neg_inj] at hS'
    have hne' : sideVec (w t' (T.perm f b)) (w t' (T.perm f (π 2))) (w t' (T.perm f (π 3))) ≠ 0 :=
      div_ne_zero (hw0 t' ((T.perm f).injective.ne (π.injective.ne (by decide))))
        (mul_ne_zero (hw0 t' ((T.perm f).injective.ne (hπ0 ▸ π.injective.ne (by decide))))
          (hw0 t' ((T.perm f).injective.ne (hπ0 ▸ π.injective.ne (by decide)))))
    rw [eq_div_iff (pow_ne_zero 2 hk0), mul_eq_left₀ hne'] at hS'
    rcases sq_eq_one_iff.1 hS' with rfl | rfl
    · exact .inl (hkb.trans (one_smul ℂ _))
    · exact .inr (hkb.trans (by rw [neg_smul, one_smul]))
  all_goals simp only [hbrk, Fin.prod_univ_four]
  · simp [standardVector, brk, sideVector]
    ring
  · simp [standardVector, brk, sideVector]
    ring
  · simp [standardVector, brk, sideVector]
    ring

/-- A complete shape with developing holonomy `ρ` has a lift of its vertices with that shape
whose matrices give `ρ` on the loops through the faces. -/
theorem exists_vertexLift (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ) :
    ∃ (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (V : VertexLift T), V.HasShape z ∧
      ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
        ρ (T.crossingLoop γ f) := by
  obtain ⟨γ, w, A, hA, hne, hAw, hshape⟩ := exists_vectorLift hz hdev
  refine ⟨γ, ⟨w, A, hne, hAw⟩, fun t j => ?_, hA⟩
  obtain ⟨κ, -, h0, h1, h2⟩ := hshape t
  fin_cases j <;> simp [VertexLift.pairProd, h0, h1, h2, sideVector]
  ring

end SpineCalculus.OneLoop

end
