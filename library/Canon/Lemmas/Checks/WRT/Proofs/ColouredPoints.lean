/-
Coloured banded points and the idempotents of their colours.
-/
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.Descent
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointedSurface
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SurjectiveAction

/-!
# Coloured points and idempotents

The space `V_p` of a surface with banded points is built by dividing out the 3-manifolds whose
tangle turns back at a cable.  In place of that one may put in an idempotent of the skein algebra:
the polynomial in the loops round the points which projects to the scalars of the colours.  The
combinations of 3-manifolds that are zero in `V_p` are those that no test manifold can tell from
zero with this idempotent between the two pieces.

## Main results

* `Checks.ColouredPoints.exists_central`: the idempotent.
* `Checks.ColouredPoints.exists_idempotent`: the two constructions agree.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Polynomial Set WRT

noncomputable section

namespace Checks.ColouredPoints

open FurtherNotions.JointFaithful FurtherNotions.MarkedPoints FurtherNotions.PointAction
open PointFilling (Test testEval testEval_single testValue)
open QuantumRep (evenColours mem_colours mem_evenColours mem_evenColours_iff_mirror_not_mem
  mul_mem_radical_left mul_mem_radical_right peripheralValue peripheralValue_mirror punctured
  radical)
open Skein (SkeinModule SkeinAlgebra FramedLink)

variable {p : ℕ} {A : ℂˣ}

/-- The scalars of the colours up to `p - 2`, or up to `p / 2 - 2` for even `p`, are scalars of
colours of the theory `V_p`. -/
theorem peripheralValue_mem_image (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {k : ℕ}
    (hk : k + 2 ≤ if Odd p then p else p / 2) :
    peripheralValue (A : ℂ) k ∈ peripheralValue (A : ℂ) '' theoryColours p := by
  split_ifs at hk with h
  · rw [theoryColours, if_neg (Nat.not_even_iff_odd.2 h)]
    by_cases h1 : k ∈ evenColours p
    · exact mem_image_of_mem _ h1
    · refine ⟨p - 2 - k, ?_, peripheralValue_mirror hA.pow_eq_one hk⟩
      by_contra h2
      exact h1 ((mem_evenColours_iff_mirror_not_mem h (mem_colours.2 hk)).2 h2)
  · rw [theoryColours, if_pos (Nat.not_odd_iff_even.1 h)]
    exact mem_image_of_mem _ (mem_colours.2 hk)

/-- Among the colours of one parity up to `p - 2`, or up to `p / 2 - 2` for even `p`, different
ones have different scalars. -/
theorem peripheralValue_ne (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {k c : ℕ} (hkc : k < c)
    (hpar : Even k ↔ Even c) (hc : c + 2 ≤ if Odd p then p else p / 2) :
    peripheralValue (A : ℂ) k ≠ peripheralValue (A : ℂ) c := by
  intro h
  split_ifs at hc with hp
  · have hmem : ∀ {j : ℕ}, Even j → j ≤ c → j ∈ theoryColours p := fun {j} hj hjc => by
      rw [theoryColours, if_neg (Nat.not_even_iff_odd.2 hp)]
      exact mem_evenColours.2 ⟨hj, by omega⟩
    by_cases he : Even c
    · exact hkc.ne (injOn_peripheralValue hA (hmem (hpar.2 he) hkc.le) (hmem he le_rfl) h)
    · have hmem' : ∀ {j : ℕ}, ¬ Even j → j ≤ c → p - 2 - j ∈ theoryColours p := fun {j} hj hjc => by
        rw [theoryColours, if_neg (Nat.not_even_iff_odd.2 hp)]
        refine mem_evenColours.2 ⟨?_, by omega⟩
        rw [Nat.sub_sub]
        rw [Nat.odd_iff] at hp
        rw [Nat.not_even_iff] at hj
        rw [Nat.even_iff]
        omega
      have h1 := injOn_peripheralValue hA (hmem' (fun hk => he (hpar.1 hk)) hkc.le)
        (hmem' he le_rfl) ?_
      · omega
      · rw [peripheralValue_mirror hA.pow_eq_one (by omega),
          peripheralValue_mirror hA.pow_eq_one (by omega), h]
  · have hmem : ∀ {j : ℕ}, j ≤ c → j ∈ theoryColours p := fun {j} hjc => by
      rw [theoryColours, if_pos (Nat.not_odd_iff_even.1 hp)]
      exact mem_colours.2 (by omega)
    exact hkc.ne (injOn_peripheralValue hA (hmem hkc.le) (hmem le_rfl) h)

variable {S : ExtendedSurface} {P : BandedPoints S} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

/-- The action of the skein algebra as a homomorphism of algebras. -/
def actionHom (P : BandedPoints S) :
    SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A →ₐ[ℂ]
      Module.End ℂ (PointStateSpace p A P) :=
  AlgHom.ofLinearMap (markedMap P hp hA) (markedMap_one P hp hA) (markedMap_mul P hp hA)

/-- **The idempotents of the colours.**  For colours of the theory there is a central skein which
acts on the space of the surface with coloured banded points as the identity, and which a small loop
round each point multiplies by the scalar of the colour, modulo the radical. -/
theorem exists_central {g : ℕ} (hS : Surface.IsOfType S.surface.carrier g 0 0)
    (hc : ∀ i, P.colour i + 2 ≤ if Odd p then p else p / 2) :
    ∃ e : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A,
      markedMap P hp hA e = 1 ∧
      ∀ i, (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) -
        algebraMap ℂ _ (peripheralValue (A : ℂ) (P.colour i))) * e ∈
          radical (markedOrientation P) A := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  suffices h : ∀ s : Finset (Fin P.count),
      ∃ e : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A,
        actionHom hp hA P e = 1 ∧
        ∀ i ∈ s, (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) -
          algebraMap ℂ _ (peripheralValue (A : ℂ) (P.colour i))) * e ∈
            radical (markedOrientation P) A by
    obtain ⟨e, he, h⟩ := h Finset.univ
    exact ⟨e, he, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, map_one _, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | insert i s hi ih =>
    obtain ⟨e, he, h⟩ := ih
    obtain ⟨k, hk, hkc⟩ := peripheralValue_mem_image hA' (hc i)
    obtain ⟨f, hf⟩ : ∃ f, f = Lagrange.basis (theoryColours p) (peripheralValue (A : ℂ)) k :=
      ⟨_, rfl⟩
    have hcen := fun j => Subalgebra.mem_center_iff.1 (pointClass_mem_center S.surface.orientation
      A hS (finite_markedPoints P) (P.interval j 0))
    refine ⟨aeval (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0)) f * e,
      ?_, fun j hj => ?_⟩
    · have h1 : actionHom hp hA P (pointClass S.surface.orientation A (markedPoints P)
          (P.interval i 0)) = algebraMap ℂ _ (peripheralValue (A : ℂ) (P.colour i)) :=
        (markedMap_pointClass hp hA hS i fun h4 => by
          have := hc i
          subst h4
          rw [if_neg (by decide)] at this
          omega).trans (Algebra.algebraMap_eq_smul_one _).symm
      rw [map_mul, he, mul_one, ← Polynomial.aeval_algHom_apply, h1,
        Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, ← hkc, hf,
        Lagrange.eval_basis_self (injOn_peripheralValue hA') hk, map_one]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · have h1 : (X - C (peripheralValue (A : ℂ) (P.colour j))) * f =
            C (Lagrange.nodalWeight (theoryColours p) (peripheralValue (A : ℂ)) k) *
              Lagrange.nodal (theoryColours p) (peripheralValue (A : ℂ)) := by
          rw [hf, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hk,
            ← Lagrange.nodal_erase_eq_nodal_div hk, Lagrange.nodal_eq_mul_nodal_erase hk, hkc]
          ring
        rw [← mul_assoc]
        refine mul_mem_radical_right e ?_
        have h2 := congrArg (aeval (pointClass S.surface.orientation A (markedPoints P)
          (P.interval j 0))) h1
        rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, aeval_C] at h2
        rw [h2]
        exact mul_mem_radical_left _ (aeval_nodal_mem_radical S.surface.orientation hS
          (finite_markedPoints P) hp hA' ⟨j, rfl⟩)
      · rw [sub_mul, ← mul_assoc, ← hcen j, mul_assoc, ← Algebra.left_comm, ← mul_sub, ← sub_mul]
        exact mul_mem_radical_left _ (h j hj)

/-- **Turnbacks are killed.**  A skein which a small loop round each point multiplies by the scalar
of the colour, modulo the radical, has pairing zero with the 3-manifolds with a turnback. -/
theorem markedPairing_eq_zero_of_hasTurnback [ConnectedSpace S.surface.carrier]
    (hc : ∀ i, P.colour i + 2 ≤ if Odd p then p else p / 2)
    {e : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A}
    (he : ∀ i, (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) -
      algebraMap ℂ _ (peripheralValue (A : ℂ) (P.colour i))) * e ∈ radical (markedOrientation P) A)
    {F : PointFilling P} (hF : F.HasTurnback) (t : Test P) : markedPairing hp hA t F e = 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨g, hS⟩ := exists_isOfType S.surface
  have hP : (markedPoints P).Nonempty := by
    obtain ⟨i, -⟩ := hF
    exact ⟨_, i, rfl⟩
  have hup : ∀ {n : Fin P.count → ℕ}, (∀ i, n i ≤ P.colour i ∧ (Even (n i) ↔ Even (P.colour i))) →
      ∀ {j}, 2 ≤ n j → (∀ i, update n j (n j - 2) i ≤ P.colour i ∧
        (Even (update n j (n j - 2) i) ↔ Even (P.colour i))) ∧ update n j (n j - 2) ≠ P.colour := by
    intro n hn j hj
    refine ⟨fun i => ?_, fun h => ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · rw [update_self, ← (hn i).2, Nat.even_sub hj]
        exact ⟨(Nat.sub_le _ _).trans (hn i).1, by simp⟩
      · rw [update_of_ne hij]
        exact hn i
    · have h1 := congrFun h j
      rw [update_self] at h1
      have := (hn j).1
      omega
  -- fewer strands
  have key : ∀ n : Fin P.count → ℕ, (∀ i, n i ≤ P.colour i ∧ (Even (n i) ↔ Even (P.colour i))) →
      n ≠ P.colour → ∀ (t : Test { P with colour := n }) F, markedPairing hp hA t F e = 0 := by
    intro n hn hne
    induction hm : ∑ i, n i using Nat.strong_induction_on generalizing n with
    | h m ih =>
      subst hm
      intro t F
      obtain ⟨i, hi⟩ := ne_iff.1 hne
      have hlt : n i < P.colour i := lt_of_le_of_ne (hn i).1 hi
      refine markedPairing_eq_zero_of_ne (P := { P with colour := n }) hp hA hS hP t
        (fun F hF => pairing_eq_zero_of_hasTurnback hp hA hF (fun j hj t' F' => ?_) t)
        (i := i) (fun h4 => ?_) (peripheralValue_ne hA' hlt (hn i).2 (hc i)) (he i) F
      · have hj' : 2 ≤ n j := hj
        obtain ⟨h1, h2⟩ := hup hn hj'
        refine ih _ (Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩) _ h1 h2 rfl t' F'
        · rcases eq_or_ne i j with rfl | hij
          exacts [(update_self i (n i - 2) n).trans_le (Nat.sub_le _ 2), (update_of_ne hij _ _).le]
        · rw [update_self]
          omega
      · have := hc i
        subst h4
        rw [if_neg (by decide)] at this
        change n i ≤ 1
        omega
  refine pairing_eq_zero_of_hasTurnback hp hA hF (fun j hj t' F' => ?_) t
  obtain ⟨h1, h2⟩ := hup (fun i => ⟨le_rfl, Iff.rfl⟩) hj
  exact key _ h1 h2 t' F'

/-- **The operator of a skein** beside the straight strands, on the formal combinations of
3-manifolds with tangles before turnbacks are divided out. -/
theorem exists_rawOperator (hA' : IsPrimitiveRoot (A : ℂ) (2 * p))
    (x : SkeinModule (offOrientation P) ℂ A) :
    ∃ f : Module.End ℂ (RawSpace p A P),
      toState p A P ∘ₗ f = pointMap hp hA P x ∘ₗ toState p A P ∧
      ∀ F, ∃ a : PointFilling P →₀ ℂ, f (rawMk p A F) = toRaw p A P a ∧
        ∀ t, testEval p A t a = pairing hp hA t F x := by
  induction x using SkeinModule.induction_on with
  | hmk L =>
    have h1 := FramedLink.coe_map_prodMap_id (o := S.surface.orientation.restrictOpens _)
      contMDiff_subtype_val Subtype.val_injective (S.surface.orientation.restrictOpens_preserves
        (punctured (intervalSet P))) L
    have hL : IsThrough P P (FurtherNotions.QuantumAction.cylinder S).toBordismB
        (offSqueeze P '' L ∪ P.strands) := by
      have h2 := isThrough_squeeze_union (Q := P) (K := L.map (Prod.map Subtype.val id))
        fun y hy => by
          obtain ⟨q, -, rfl⟩ := (Set.ext_iff.1 h1 y).1 hy
          exact fun h => q.1.2 (subset_closure (cableSet_subset_intervalSet P h))
      have h3 : FurtherNotions.QuantumAction.squeeze S.surface ''
          (L.map (Prod.map Subtype.val id) : FramedLink _ (S.surface.carrier × ℝ)) =
            offSqueeze P '' L := (congrArg _ h1).trans (image_image _ _ _)
      exact h3 ▸ h2
    refine ⟨throughMap hp hA' hL, toState_comp_throughMap hp hA hA' L hL, fun F => ?_⟩
    obtain ⟨X, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1
      (FurtherNotions.QuantumAction.cylinder S)
    have hX := hL.isTangle hj
    refine ⟨Finsupp.single ⟨F.1, X, _, hX⟩ 1, throughMap_rawMk hp hA' hL hX hj rfl, fun t => ?_⟩
    exact (testEval_single t _ 1).trans ((one_mul _).trans (pairing_mk hp hA t L hX hj rfl).symm)
  | hadd x y hx hy =>
    obtain ⟨f, hf, hf'⟩ := hx
    obtain ⟨g, hg, hg'⟩ := hy
    refine ⟨f + g, by rw [LinearMap.comp_add, hf, hg, map_add, LinearMap.add_comp], fun F => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hf' F
    obtain ⟨b, hb, hb'⟩ := hg' F
    exact ⟨a + b, by rw [LinearMap.add_apply, ha, hb, map_add], fun t => by
      rw [map_add, map_add, ha', hb']⟩
  | hsmul c x hx =>
    obtain ⟨f, hf, hf'⟩ := hx
    refine ⟨c • f, by rw [LinearMap.comp_smul, hf, map_smul, LinearMap.smul_comp], fun F => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hf' F
    exact ⟨c • a, by rw [LinearMap.smul_apply, ha, map_smul], fun t => by
      rw [map_smul, map_smul, ha']⟩

/-- The value of a linear map on a combination of 3-manifolds with tangles. -/
theorem sum_smul_map_rawMk {V : Type*} [AddCommGroup V] [Module ℂ V] (T : RawSpace p A P →ₗ[ℂ] V)
    (a : PointFilling P →₀ ℂ) : (a.sum fun F c => c • T (rawMk p A F)) = T (toRaw p A P a) := by
  conv_rhs => rw [← a.sum_single, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun F _ => by rw [toRaw_single, map_smul]

/-- **The coloured banded points are the points with the idempotents of the colours inserted.**
For colours of the theory there is a skein `e` of the thickened surface without the centres of the
points, which acts as the identity and which a small loop round each point multiplies by the scalar
of the colour, modulo the radical.  A combination of 3-manifolds with tangles is zero if and only if
the values of all its gluings with test manifolds vanish, with `e` between the two pieces. -/
theorem exists_idempotent {g : ℕ} (hS : Surface.IsOfType S.surface.carrier g 0 0)
    (hc : ∀ i, P.colour i + 2 ≤ if Odd p then p else p / 2) :
    ∃ e : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A,
      markedMap P hp hA e = 1 ∧
      (∀ i, (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) -
        algebraMap ℂ _ (peripheralValue (A : ℂ) (P.colour i))) * e ∈
          radical (markedOrientation P) A) ∧
      ∀ a : PointFilling P →₀ ℂ, (a.sum fun F c => c • PointStateSpace.mk p A F) = 0 ↔
        ∀ t : Test P, (a.sum fun F c => c * markedPairing hp hA t F e) = 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  have := hS.connectedSpace
  obtain ⟨e, he, h⟩ := exists_central hp hA hS hc
  obtain ⟨f, hf, hf'⟩ := exists_rawOperator hp hA hA' ((offEquiv P A).symm e)
  have h1 : toState p A P ∘ₗ f = toState p A P := by
    rw [hf]
    exact congrArg (· ∘ₗ toState p A P) he
  -- the test of the image under the operator is the pairing with the skein
  have h2 : ∀ t : Test P, ∃ φ : RawSpace p A P →ₗ[ℂ] ℂ,
      ∀ b, φ (toRaw p A P b) = testEval p A t b :=
    fun t => ⟨(pointKernel p A P).liftQ (testEval p A t) fun b hb =>
      (toRaw_eq_zero_iff hp hA').1 ((Submodule.Quotient.mk_eq_zero _).2 hb) t, fun b => rfl⟩
  choose φ hφ using h2
  have h3 : ∀ t F, φ t (f (rawMk p A F)) = markedPairing hp hA t F e := fun t F => by
    obtain ⟨b, hb, hb'⟩ := hf' F
    rw [hb, hφ, hb' t]
    rfl
  refine ⟨e, he, h, fun a => ?_⟩
  have h5 : ∀ t, (a.sum fun F c => c * markedPairing hp hA t F e) = φ t (f (toRaw p A P a)) :=
    fun t => by
      rw [← LinearMap.comp_apply, ← sum_smul_map_rawMk]
      exact Finset.sum_congr rfl fun F _ => congrArg (a F * ·) (h3 t F).symm
  have h6 : (a.sum fun F c => c • PointStateSpace.mk p A F) = toState p A P (toRaw p A P a) :=
    sum_smul_map_rawMk (toState p A P) a
  simp only [h6, h5]
  constructor
  · intro h0 t
    have h7 : a ∈ pointKernel p A P ⊔ turnbackSpan P := (Submodule.Quotient.mk_eq_zero _).1 h0
    have h8 : pointKernel p A P ⊔ turnbackSpan P ≤
        LinearMap.ker (φ t ∘ₗ f ∘ₗ toRaw p A P) := by
      refine sup_le (fun b hb => ?_) ((Finsupp.supported_eq_span_single ℂ _).trans_le
        (Submodule.span_le.2 ?_))
      · have h9 : toRaw p A P b = 0 := (Submodule.Quotient.mk_eq_zero _).2 hb
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, h9, map_zero, map_zero]
      · rintro _ ⟨F, hF, rfl⟩
        exact (h3 t F).trans (markedPairing_eq_zero_of_hasTurnback hp hA hc h hF t)
    exact h8 h7
  · intro h0
    rw [← h1, LinearMap.comp_apply]
    obtain ⟨b, hb⟩ := surjective_toRaw (f (toRaw p A P a))
    rw [← hb, (toRaw_eq_zero_iff hp hA').2 fun t => by rw [← hφ, hb, h0], map_zero]

end Checks.ColouredPoints
