import Canon.FiniteTypeFoundations.Cobordism.Category
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.FirstTerms
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutReduction
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses

/-!
# The value of the identities

The linking matrix of a cobordism whose two ends agree on homology joins each arc to the one of
the same number, so its values differ from the identity only by diagrams with vertices. A value
of the identity is idempotent when the values compose and are unique, so then it is the identity.

## Main results

* `FiniteTypeFoundations.sPart_tGenus`.
* `FiniteTypeFoundations.sPart_of_isSurgeryValue`.
* `FiniteTypeFoundations.isLMOValue_identity`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord

variable {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- The struts of the product are the product of the struts, for finitely many factors. -/
theorem sPart_prod {S ι : Type} (s : Finset ι) (x : ι → JacobiSeries ℚ S) :
    JacobiSeries.sPart ℚ S (∏ i ∈ s, x i) = ∏ i ∈ s, JacobiSeries.sPart ℚ S (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact sPart_eq_one_of_substantial (JacobiSeries.one_mem_substantial _)
      GradedCompletion.component_zero_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, LMOExamples.sPart_mul, ih]

/-- The identity is the product of the identities of the handles. -/
theorem prod_recolour_id (g : ℕ) :
    ∏ i : Fin g, JacobiSeries.recolour ℚ (Sum.map (fun _ => i) fun _ => i) (TsA.id ℚ 1).1 =
      (TsA.id ℚ g).1 := by
  let a : Fin g → DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g) 1 := fun i =>
    ⟨DiagramSpace.strut ℚ (Sum.inl i) (Sum.inr i), DiagramSpace.strut_mem_degreePart _ _⟩
  have hprod : ∀ s : Finset (Fin g),
      GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 (∑ i ∈ s, a i)) =
        ∏ i ∈ s, GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 (a i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, map_zero, GradedCompletion.exp_zero]
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, ← ih]
      exact JacobiSeries.exp_ofHomogeneous_add _ _ _ (by rw [Finset.sum_insert hb]; rfl)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) ((hprod Finset.univ).symm.trans ?_)
  · rw [TsA.id, JacobiSeries.recolour_exp_ofHomogeneous]
    refine congrArg (fun b => GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 b))
      (Subtype.ext ?_)
    simp [a, DiagramSpace.recolour_strut]
  · rw [TsA.id]
    refine congrArg (fun b => GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 b))
      (Subtype.ext ?_)
    simp [a]

variable (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
include hA hΦ

/-- **The struts of `T_g`** are those of the identity. -/
theorem sPart_tGenus (g : ℕ) : JacobiSeries.sPart ℚ _ (tGenus Φ g) = (TsA.id ℚ g).1 := by
  let e : Fin 2 ≃ ArcIndex 1 1 :=
    ⟨![Sum.inl 0, Sum.inr 0], Sum.elim (fun _ => 0) fun _ => 1, by decide, by decide⟩
  have hm : (swapMatrix 1).submatrix e e = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, swapMatrix]
  have hT := IsGaussianAlong.recolour (L := swapMatrix 1) (id : Empty → Empty) e
    (by rw [hm]; exact FirstTerms.isGaussianAlong_tSeries hA hΦ)
  rw [JacobiSeries.recolour_recolour_apply] at hT
  have hT' : JacobiSeries.sPart ℚ _ (tSeries Φ) = (TsA.id ℚ 1).1 := by
    refine sPart_eq_id ((congrArg (fun u => IsGaussianAlong (swapMatrix 1)
      (JacobiSeries.recolour ℚ u (tSeries Φ))) (funext fun x => ?_)).mp hT)
      (FirstTerms.component_zero_tSeries Φ hΦ.component_zero)
    rcases x with x | x <;> simp [e, Fin.eq_zero x]
  rw [tGenus, sPart_prod, ← prod_recolour_id]
  exact Finset.prod_congr rfl fun i _ => by rw [LMOExamples.sPart_recolour, hT']

omit hA in
/-- **The struts of a surgery value** are those of the Schur complement of its linking numbers. -/
theorem sPart_of_isSurgeryValue {k : ℕ} {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    {Lk : Matrix (Fin k) (Fin k) ℤ} {u : JacobiSeries ℚ (ArcIndex g f)}
    {U W : Matrix (ArcIndex g f) (ArcIndex g f) ℚ} {C : Matrix (ArcIndex g f) (Fin k) ℚ}
    (hc : D.closed = Sum.isRight) (hU : U.IsSymm) (hLk : Lk.IsSymm)
    (h1 : ∀ x y, TangleSpace.chordCount ℚ (skeletonKinds D.closed) x y
      ((D.integralNu Φ Sum.isRight).1 1) =
        (if x = y then (1 / 2 : ℚ) else 1) * fromBlocks U C Cᵀ (Lk.map (↑)) x y)
    (hW : U - C * (Lk.map ((↑) : ℤ → ℚ))⁻¹ * Cᵀ = W) (hu : IsSurgeryValue Φ D Lk u) :
    JacobiSeries.sPart ℚ _ u = JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • W) := by
  have h0 := FirstTerms.component_zero_of_isSurgeryValue hΦ.component_zero hu
  have hZ := D.isComulSquare_withNu hΦ.component_zero hΦ.comul_component
    fun y => D.numMinima y + if Sum.isRight y then 1 else 0
  have hval := IsSurgeryValue.eq hc hu ⟨hu.1, _, isSymmetrizedLift_canonicalLift _ _,
    isGaussianAlong_link hZ hU hLk D.closed h1, rfl⟩
  let e : ArcIndex g f ⊕ Fin k ≃ Empty ⊕ (Fin k ⊕ ArcIndex g f) :=
    ((Equiv.sumComm _ _).trans (Equiv.emptySum Empty _).symm)
  have hpart : IsGaussianAlong (fromBlocks (Lk.map ((↑) : ℤ → ℚ)) Cᵀ Cᵀᵀ U)
      (JacobiSeries.recolour ℚ e (ofOpenSeries (ArcIndex g f ⊕ Fin k)
        (canonicalLift (D.withNu Φ fun y => D.numMinima y + if Sum.isRight y then 1 else 0)))) := by
    refine (congrArg (fun M => IsGaussianAlong M _) ?_).mp
      (isGaussianAlong_canonicalLift_part hZ (hU.fromBlocks rfl (hLk.map _)) D.closed h1 e)
    ext (a | a) (b | b) <;> rfl
  have hint := CompositeIntegral.isGaussianAlong_integral hpart
  rw [transpose_transpose, hW, JacobiSeries.recolour_recolour_apply] at hint
  refine sPart_eq_of_isGaussianAlong ?_ h0
  rw [hval, map_mul, JacobiSeries.recolour_recolour_apply]
  refine (congrArg₂ (fun x y => IsGaussianAlong W (x * y)) ?_ ?_).mp
    (hint.recolour_inl_mul (JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ Lk)))
  · rw [JacobiSeries.recolour_recolour_apply]
    exact congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun x => x.elim)
  · have hr := gaussianIntegralAlong_recolour (L := Lk.map ((↑) : ℤ → ℚ))
      (Sum.inr : ArcIndex g f → Empty ⊕ ArcIndex g f) (Equiv.refl (Fin k))
      (by rw [Equiv.coe_refl, submatrix_id_id]; exact isGaussianAlong_link hZ hU hLk D.closed h1)
    rw [Equiv.coe_refl, submatrix_id_id] at hr
    rw [← hr]
    refine congrArg (fun f => gaussianIntegralAlong _ (JacobiSeries.recolour ℚ f _))
      (funext fun x => ?_)
    rcases x with x | x <;> rfl

omit hA hΦ in
/-- The linking matrix of a tangle presenting a cobordism whose two ends agree on homology joins
each arc to the one of the same number. -/
theorem eq_swap_of_presents {M : Cobordism g g}
    (hM : firstHomologyMap M.top = firstHomologyMap M.bottom) {T : BottomTopTangle g g}
    (h : T.Presents M) (hT : T.toCobordism.IsHomologyCube)
    {L : Matrix (ArcIndex g g) (ArcIndex g g) ℤ} (hL : T.IsLinkingMatrix L) :
    L = fun a b => if a = Sum.swap b then 1 else 0 := by
  have hswap : ∀ b : ArcIndex g g, M.longitudeClass b = M.meridianClass (Sum.swap b) := by
    rintro (i | i)
    · exact LinearMap.congr_fun hM _
    · exact (LinearMap.congr_fun hM _).symm
  ext a b
  refine sub_eq_zero.1
    (h.meridianClass_independent hT (fun c => L c b - if c = Sum.swap b then 1 else 0) ?_ a)
  rw [Finset.sum_congr rfl fun c _ => sub_zsmul _ (L c b) _, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, add_neg_eq_zero, ← hL.classes h b, hswap b,
    Finset.sum_eq_single_of_mem (Sum.swap b) (Finset.mem_univ _)
      fun c _ hc => by rw [if_neg hc, zero_zsmul], if_pos rfl, one_zsmul]

/-- **A value of a cobordism whose two ends agree on homology differs from the identity only by
diagrams with vertices.** -/
theorem sub_id_mem_iFilter_of_isLMOValue (hlink : ReadsLinking Φ) {M₀ : Cobordism g g}
    (hM₀ : firstHomologyMap M₀.top = firstHomologyMap M₀.bottom) {w v : NonAssocWord Unit}
    {z : TsA ℚ g g} (hz : IsLMOValue Φ w v (CobordismClass.mk M₀) z) :
    z.1 - (TsA.id ℚ g).1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
  obtain ⟨-, M, u, t, hM, ⟨T, hTM, hcube, k, S, Lk, D, hS, hL, hD, -, -, hu⟩, ht, rfl⟩ := hz
  have hTI := hTM.of_equivalent (Cobordism.equivalent_of_mk_eq hM)
  obtain ⟨U, C, hU, h1, hW⟩ := hlink T S Lk D hS.2 hL hD
  obtain ⟨L, hTL, -⟩ := T.existsUnique_isLinkingMatrix hcube
  have hsymm : Lk.IsSymm := by
    obtain ⟨-, G, -, hG, -⟩ := hu
    exact IsSymm.ext fun i j => by simpa using hG.1.apply i j
  have hdet : Lk.det ≠ 0 := fun h => hu.1 (by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl,
      ← RingHom.map_det, h, map_zero])
  have hswap : L.map ((↑) : ℤ → ℚ) = swapMatrix g := by
    rw [eq_swap_of_presents hM₀ hTI hcube hTL]
    ext (a | a) (b | b) <;> simp [Matrix.map, swapMatrix, one_apply]
  have hus : JacobiSeries.sPart ℚ _ u.1 = JacobiSeries.sPart ℚ _ (TsA.id ℚ g).1 := by
    refine (sPart_of_isSurgeryValue hΦ (closed_of_presents hD) (hU.map _) hsymm
      (C := C.map (↑)) (fun a b => (h1 a b).trans ?_) ((hW L hcube hdet hTL).symm.trans hswap)
      hu).trans ?_
    · rcases a with a | a <;> rcases b with b | b <;> rfl
    · rw [← expStruts_swapMatrix, sPart_expStruts]
  have hts : JacobiSeries.sPart ℚ _ t.1 = JacobiSeries.sPart ℚ _ (TsA.id ℚ g).1 := by
    rw [ht, sPart_tGenus hA hΦ, ← expStruts_swapMatrix, sPart_expStruts]
  obtain ⟨p, rfl⟩ : ∃ p, u = TsA.id ℚ g + p := ⟨u - TsA.id ℚ g, by abel⟩
  obtain ⟨q, rfl⟩ : ∃ q, t = TsA.id ℚ g + q := ⟨t - TsA.id ℚ g, by abel⟩
  have hp : p.1 ∈ JacobiSeries.iFilter ℚ _ 1 := by simpa using sub_mem_iFilter_one hus
  have hq : q.1 ∈ JacobiSeries.iFilter ℚ _ 1 := by simpa using sub_mem_iFilter_one hts
  rw [TsA.add_comp, TsA.comp_add, TsA.comp_add, TsA.id_comp, TsA.id_comp, TsA.comp_id,
    show (TsA.id ℚ g + q + (p + TsA.comp p q)).1 - (TsA.id ℚ g).1 =
      q.1 + (p.1 + (TsA.comp p q).1) by simp only [Submodule.coe_add]; abel]
  have h0 : q.1 ∈ JacobiSeries.iFilter ℚ _ 0 := by simp [JacobiSeries.iFilter]
  have hpq : (TsA.comp p q).1 ∈ JacobiSeries.iFilter ℚ (ArcIndex g g) (1 + 0) :=
    TsA.iFilter_comp hp h0
  exact add_mem hq (add_mem hp hpq)

/-- **The identities have the identities as values**, once values exist, compose and are
unique. -/
theorem isLMOValue_identity (hlink : ReadsLinking Φ)
    (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y))
    {w : NonAssocWord Unit} (hw : w.length = g) :
    IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g) := by
  let c : LagrangianClass g g :=
    LagrangianClass.mk (Cobordism.identity g) (Cobordism.isLagrangian_identity g)
  have hc : c.1 = CobordismClass.mk (Cobordism.identity g) := rfl
  obtain ⟨z, hz⟩ := hex hw hw c
  have hzz : TsA.comp z z = z := by
    refine huniq hw hw c _ _ ?_ hz
    have h := hcomp hw hw hw c c z z hz hz
    rwa [show (LagrangianClass.comp c c).1 = c.1 from CobordismClass.identity_comp c.1] at h
  rw [hc] at hz
  rwa [TsA.eq_id_of_comp_self hzz (sub_id_mem_iFilter_of_isLMOValue hA hΦ hlink
    (Cobordism.firstHomologyMap_identity_ends g).2.2 hz)] at hz

end FiniteTypeFoundations

end
