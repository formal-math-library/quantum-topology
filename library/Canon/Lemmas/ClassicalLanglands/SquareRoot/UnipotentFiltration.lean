/-
The filtration of a comodule of a solvable group by the invariants of its unipotent part.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.Unicity.DimBound
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Trace

/-!
# The invariant filtration of a comodule

Let `N` be a subgroup of `G = Spec H` all of whose rational points are unipotent and `B` a
subgroup that normalises it, both reduced and given by their ideals, over an algebraically closed
field. By Kolchin's theorem every non-zero finite-dimensional comodule has a non-zero vector fixed
by `N`, so it has a finite filtration by subspaces stable under `B` on whose steps `N` acts
trivially. Only the rational points are used: on a reduced subgroup they separate functions.

## Main results

* `Module.End.exists_fixed_of_forall_isNilpotent_sub_one`: Kolchin's theorem.
* `RightComodule.exists_invariantFiltration`: the filtration.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace Module.End

variable {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Nontrivial V]

/-- Kolchin's theorem: a monoid of unipotent endomorphisms has a common fixed vector. -/
theorem exists_fixed_of_forall_isNilpotent_sub_one {G : Type*} [Monoid G]
    (ρ : G →* Module.End k V) (hu : ∀ g, IsNilpotent (ρ g - 1)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let A := Algebra.adjoin k (Set.range ρ)
  have : IsArtinian A V := isArtinian_of_tower k inferInstance
  obtain ⟨W, hW, -⟩ := (IsAtomic.eq_bot_or_exists_atom_le (⊤ : Submodule A V)).resolve_left top_ne_bot
  have hsimple : IsSimpleModule A W := isSimpleModule_iff_isAtom.mpr hW
  have : FiniteDimensional k W := FiniteDimensional.finiteDimensional_submodule (W.restrictScalars k)
  -- `U` is `W` as a subspace over `k`, with its own structure of a `k`-module
  let U : Submodule k V := W.restrictScalars k
  have hU : ∀ (x : A), ∀ v ∈ U, (x : Module.End k V) v ∈ U := fun x v hv ↦ W.smul_mem x hv
  let φ : A →ₐ[k] Module.End k U :=
    { toFun := fun x ↦ (x : Module.End k V).restrict (hU x)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : Nontrivial U := (Submodule.nontrivial_iff_ne_bot.mpr hW.1 : Nontrivial W)
  let r : G → A := fun g ↦ ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩
  have hr : ∀ g h, r (g * h) = r g * r h := fun g h ↦ Subtype.ext (map_mul ρ g h)
  have hnil : ∀ g, IsNilpotent (φ (r g) - (1 : Module.End k U)) := fun g ↦ by
    obtain ⟨n, hn⟩ := hu g
    refine ⟨n, LinearMap.ext fun w ↦ Subtype.ext ?_⟩
    have key : ∀ m : ℕ, ((((φ (r g) - (1 : Module.End k U)) ^ m) w : U) : V) =
        ((ρ g - 1) ^ m) (w : V) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
        rfl
    rw [key, hn]
    rfl
  have htr : ∀ g, LinearMap.trace k U (φ (r g)) = LinearMap.trace k U 1 := fun g ↦ by
    have := (LinearMap.isNilpotent_trace_of_isNilpotent (hnil g)).eq_zero
    rwa [map_sub, sub_eq_zero] at this
  have hspan : ∀ g, ∀ x : A, LinearMap.trace k U ((φ (r g) - (1 : Module.End k U)) * φ x) = 0 := by
    intro g
    have hcl : Submonoid.closure (Set.range ρ) = MonoidHom.mrange ρ :=
      le_antisymm (Submonoid.closure_le.mpr fun a ⟨b, hb⟩ ↦ ⟨b, hb⟩)
        fun a ⟨b, hb⟩ ↦ Submonoid.subset_closure ⟨b, hb⟩
    rintro ⟨x, hx⟩
    have hx' : x ∈ Submodule.span k (Set.range ρ) := by
      have h : x ∈ Subalgebra.toSubmodule A := hx
      rwa [Algebra.adjoin_eq_span, hcl, MonoidHom.coe_mrange] at h
    let L : A →ₗ[k] k :=
      LinearMap.trace k U ∘ₗ LinearMap.mulLeft k (φ (r g) - (1 : Module.End k U)) ∘ₗ φ.toLinearMap
    have hle : Submodule.span k (Set.range ρ) ≤ (LinearMap.ker L).map A.val.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h, rfl⟩
      refine ⟨r h, ?_, rfl⟩
      show LinearMap.trace k U ((φ (r g) - (1 : Module.End k U)) * φ (r h)) = 0
      rw [sub_mul, one_mul, map_sub, ← map_mul, ← hr, htr, htr, sub_self]
    obtain ⟨y, hy, hyx⟩ := hle hx'
    have hyx' : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hyx' ▸ hy
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : U)
  refine ⟨w₀, fun h ↦ hw₀ (Subtype.ext h), fun g ↦ ?_⟩
  have hzero : (φ (r g) - 1) w₀ = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ ↦ ?_
    let f : W →ₗ[k] W :=
      { toFun := fun w ↦ (⟨(ξ.smulRight w₀ ⟨w, w.2⟩ : U), (ξ.smulRight w₀ ⟨w, w.2⟩ : U).2⟩ : W)
        map_add' := fun a b ↦ Subtype.ext (congrArg Subtype.val
          (map_add (ξ.smulRight w₀) (⟨a, a.2⟩ : U) ⟨b, b.2⟩))
        map_smul' := fun c a ↦ Subtype.ext (congrArg Subtype.val
          (map_smul (ξ.smulRight w₀) c (⟨a, a.2⟩ : U))) }
    obtain ⟨x, hx⟩ := Unicity.exists_smul_eq_of_isSimpleModule k (R := A) (M := W) f
    have h := hspan g x
    rw [show φ x = ξ.smulRight w₀ from LinearMap.ext fun w ↦ Subtype.ext
      (congrArg Subtype.val (hx ⟨w, w.2⟩)).symm] at h
    have : (φ (r g) - 1) * ξ.smulRight w₀ = ξ.smulRight ((φ (r g) - 1) w₀) :=
      LinearMap.ext fun w ↦ by simp [Module.End.mul_apply]
    rwa [this, LinearMap.trace_smulRight] at h
  exact congrArg Subtype.val (sub_eq_zero.mp hzero)

end Module.End

namespace RightComodule

open HopfAlgebra

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {V : Type*} [AddCommGroup V] [Module k V] (P : RightComodule k H V)

/-- The action of a rational point on a comodule. -/
def pointAction : WithConv (H →ₐ[k] k) →* Module.End k V where
  toFun g := P.convAction (toConv g.ofConv.toLinearMap)
  map_one' := map_one P.convAction
  map_mul' g h := map_mul P.convAction (toConv g.ofConv.toLinearMap) (toConv h.ofConv.toLinearMap)

/-- A linear form of the action of a point is the value of a matrix element. -/
theorem apply_pointAction (g : WithConv (H →ₐ[k] k)) (ξ : Module.Dual k V) (v : V) :
    ξ (P.pointAction g v) = g.ofConv (P.matrixElement ξ v) := by
  show ξ (P.convAction (toConv g.ofConv.toLinearMap) v) = _
  rw [convAction_apply, matrixElement]
  induction P.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [mul_comm]

/-- A point whose translation is locally unipotent acts unipotently on every finite-dimensional
comodule. -/
theorem isNilpotent_pointAction_sub_one [FiniteDimensional k V] (g : WithConv (H →ₐ[k] k))
    (hg : IsUnipotentPoint k g.ofConv) : IsNilpotent (P.pointAction g - 1) := by
  set T := (rightTranslation k g.ofConv).toLinearMap - 1
  have hT : formTranslate k H (toConv g.ofConv.toLinearMap) =
      (rightTranslation k g.ofConv).toLinearMap := by
    refine LinearMap.ext fun f ↦ ?_
    show TensorProduct.rid k H (g.ofConv.toLinearMap.lTensor H (comul f)) = _
    simp only [rightTranslation, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp
  have hint : ∀ n v, P.coact (((P.pointAction g - 1) ^ n) v) = (T ^ n).lTensor V (P.coact v) := by
    intro n
    induction n with
    | zero => intro v; simp [Module.End.one_eq_id]
    | succ n ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
        map_sub]
      show P.coact (P.convAction _ _) - _ = _
      rw [P.coact_convAction, hT, ih, Module.End.mul_eq_comp, LinearMap.lTensor_comp,
        LinearMap.comp_apply, LinearMap.lTensor_sub, LinearMap.sub_apply, Module.End.one_eq_id,
        LinearMap.lTensor_id, LinearMap.id_apply]
  have hloc : ∀ z : V ⊗[k] H, ∃ n, (T ^ n).lTensor V z = 0 := by
    intro z
    have mono : ∀ {m n : ℕ}, m ≤ n → ∀ y, (T ^ m).lTensor V y = 0 → (T ^ n).lTensor V y = 0 := by
      intro m n hmn y hy
      rw [← Nat.sub_add_cancel hmn, pow_add, Module.End.mul_eq_comp, LinearMap.lTensor_comp,
        LinearMap.comp_apply, hy, map_zero]
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a b =>
      obtain ⟨n, hn⟩ := hg b
      exact ⟨n, by rw [LinearMap.lTensor_tmul, hn, TensorProduct.tmul_zero]⟩
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨max m n, by
        rw [map_add, mono (le_max_left m n) a hm, mono (le_max_right m n) b hn, add_zero]⟩
  refine Module.End.isNilpotent_iff_of_finite.mpr fun v ↦ ?_
  obtain ⟨n, hn⟩ := hloc (P.coact v)
  refine ⟨n, ?_⟩
  have := congrArg (fun z ↦ TensorProduct.rid k V ((counit (R := k) (A := H)).lTensor V z))
    ((hint n v).trans hn)
  simpa only [P.rid_lTensor_counit_coact, map_zero] using this

variable [IsAlgClosed k]

/-- On a reduced subgroup of finite type the rational points separate the functions. -/
theorem mem_of_forall_algHom_apply_eq_zero {I : Ideal H} [IsReduced (H ⧸ I)]
    [Algebra.FiniteType k H] {c : H}
    (h : ∀ g : H →ₐ[k] k, (∀ a ∈ I, g a = 0) → g c = 0) : c ∈ I := by
  have : Algebra.FiniteType k (H ⧸ I) :=
    ‹Algebra.FiniteType k H›.of_surjective (Ideal.Quotient.mkₐ k I)
      Ideal.Quotient.mk_surjective
  have : IsJacobsonRing (H ⧸ I) := isJacobsonRing_of_finiteType (A := k)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hj : Ideal.Quotient.mk I c ∈ Ideal.jacobson (⊥ : Ideal (H ⧸ I)) := by
    refine Ideal.mem_sInf.mpr ?_
    rintro M ⟨-, hM⟩
    let _ : Field ((H ⧸ I) ⧸ M) := Ideal.Quotient.field M
    have : Algebra.FiniteType k ((H ⧸ I) ⧸ M) :=
      ‹Algebra.FiniteType k (H ⧸ I)›.of_surjective (Ideal.Quotient.mkₐ k M)
        Ideal.Quotient.mk_surjective
    have : Module.Finite k ((H ⧸ I) ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
    have hbij : Function.Bijective (algebraMap k ((H ⧸ I) ⧸ M)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : k ≃ₐ[k] (H ⧸ I) ⧸ M := AlgEquiv.ofBijective (Algebra.ofId k _) hbij
    let g : H →ₐ[k] k := e.symm.toAlgHom.comp
      ((Ideal.Quotient.mkₐ k M).comp (Ideal.Quotient.mkₐ k I))
    have hg := h g fun a ha ↦ by
      simp [g, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (map_eq_zero_iff e.symm e.symm.injective).mp hg
  rw [IsJacobsonRing.out' (R := H ⧸ I) ⊥ (Ideal.isRadical_bot_iff.mpr inferInstance)]
    at hj
  exact Ideal.mem_bot.mp hj

/-- If the points of a reduced subgroup `B` map a subspace into itself, its matrix elements against
the forms vanishing on the subspace vanish on `B`. -/
theorem matrixElement_mem_of_forall_pointAction_mem {J : Ideal H} [IsReduced (H ⧸ J)]
    [Algebra.FiniteType k H] {W : Submodule k V}
    (hW : ∀ g : WithConv (H →ₐ[k] k), (∀ a ∈ J, g.ofConv a = 0) → ∀ v ∈ W, P.pointAction g v ∈ W)
    {v : V} (hv : v ∈ W) {ξ : Module.Dual k V} (hξ : ∀ w ∈ W, ξ w = 0) :
    P.matrixElement ξ v ∈ J := by
  refine mem_of_forall_algHom_apply_eq_zero (k := k) fun g hg ↦ ?_
  rw [← show ξ (P.pointAction (toConv g) v) = g (P.matrixElement ξ v) from
    P.apply_pointAction (toConv g) ξ v]
  exact hξ _ (hW (toConv g) hg v hv)

/-- A finite-dimensional comodule has an increasing filtration from zero to everything by
subspaces stable under `B`, on each step of which the normal subgroup `N` with unipotent points
acts trivially. -/
theorem exists_invariantFiltration [FiniteDimensional k V] [Algebra.FiniteType k H]
    {I J : Ideal H} [IsReduced (H ⧸ I)] [IsReduced (H ⧸ J)]
    (hI : ∀ g : H →ₐ[k] k, (∀ a ∈ I, g a = 0) → IsUnipotentPoint k g)
    (hone : ∀ a ∈ I, counit (R := k) a = 0)
    (hmul : ∀ g h : WithConv (H →ₐ[k] k), (∀ a ∈ I, g.ofConv a = 0) → (∀ a ∈ I, h.ofConv a = 0) →
      ∀ a ∈ I, (g * h).ofConv a = 0)
    (hnormal : ∀ g h : WithConv (H →ₐ[k] k), (∀ a ∈ J, g.ofConv a = 0) →
      (∀ a ∈ I, h.ofConv a = 0) → ∃ h', (∀ a ∈ I, h'.ofConv a = 0) ∧ h * g = g * h') :
    ∃ (n : ℕ) (W : ℕ → Submodule k V), W 0 = ⊥ ∧ W n = ⊤ ∧ (∀ i, W i ≤ W (i + 1)) ∧
      (∀ i, ∀ v ∈ W i, ∀ ξ : Module.Dual k V, (∀ w ∈ W i, ξ w = 0) →
        P.matrixElement ξ v ∈ J) ∧
      ∀ i, ∀ v ∈ W (i + 1), ∀ ξ : Module.Dual k V, (∀ w ∈ W i, ξ w = 0) →
        P.matrixElement ξ v - algebraMap k H (ξ v) ∈ I := by
  let N : Submonoid (WithConv (H →ₐ[k] k)) :=
    { carrier := {g | ∀ a ∈ I, g.ofConv a = 0}
      one_mem' := fun a ha ↦ by
        show algebraMap k k (counit a) = 0
        simp [hone a ha]
      mul_mem' := fun {g h} hg hh ↦ hmul g h hg hh }
  let next : Submodule k V → Submodule k V := fun U ↦
    ⨅ g : N, U.comap (P.pointAction g - 1)
  let W : ℕ → Submodule k V := fun i ↦ next^[i] ⊥
  have hWsucc : ∀ i, W (i + 1) = next (W i) := fun i ↦ Function.iterate_succ_apply' next i ⊥
  have hmem : ∀ {i v}, v ∈ W (i + 1) ↔ ∀ g ∈ N, P.pointAction g v - v ∈ W i := by
    intro i v
    simp [hWsucc, next, Submodule.mem_iInf]
  have hN : ∀ i, ∀ g ∈ N, ∀ v ∈ W i, P.pointAction g v - v ∈ W i := by
    intro i
    induction i with
    | zero =>
      intro g _ v hv
      rw [show v = 0 from (Submodule.mem_bot k).mp hv, map_zero, sub_zero]
      exact Submodule.zero_mem _
    | succ i ih =>
      intro g hg v hv
      refine hmem.mpr fun h hh ↦ ?_
      rw [map_sub, sub_sub_sub_comm]
      have h1 : P.pointAction h (P.pointAction g v) - P.pointAction g v ∈ W i := by
        have := hmem.mp hv (h * g) (N.mul_mem hh hg)
        rw [map_mul, Module.End.mul_apply] at this
        simpa using (W i).sub_mem this (hmem.mp hv g hg)
      exact (W i).sub_mem h1 (hmem.mp hv h hh)
  have hmono : ∀ i, W i ≤ W (i + 1) := fun i v hv ↦ hmem.mpr fun g hg ↦ hN i g hg v hv
  have hB : ∀ i, ∀ g : WithConv (H →ₐ[k] k), (∀ a ∈ J, g.ofConv a = 0) →
      ∀ v ∈ W i, P.pointAction g v ∈ W i := by
    intro i
    induction i with
    | zero =>
      intro g _ v hv
      rw [show v = 0 from (Submodule.mem_bot k).mp hv, map_zero]
      exact Submodule.zero_mem _
    | succ i ih =>
      intro g hg v hv
      refine hmem.mpr fun h hh ↦ ?_
      obtain ⟨h', hh', hcomm⟩ := hnormal g h hg hh
      rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, ← map_sub]
      exact ih g hg _ (hmem.mp hv h' hh')
  have hgrow : ∀ i, W i ≠ ⊤ → W i < W (i + 1) := by
    intro i hi
    refine lt_of_le_of_ne (hmono i) fun heq ↦ ?_
    have : Nontrivial (V ⧸ W i) := Submodule.Quotient.nontrivial_iff.mpr hi
    have hstab : ∀ g : N, W i ≤ (W i).comap (P.pointAction g) := fun g v hv ↦ by
      simpa using (W i).add_mem (hN i g g.2 v hv) hv
    let ρ : N →* Module.End k (V ⧸ W i) :=
      { toFun := fun g ↦ (W i).mapQ (W i) (P.pointAction g) (hstab g)
        map_one' := by
          refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
          simp
        map_mul' := fun g h ↦ by
          refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
          simp [map_mul, Module.End.mul_apply] }
    obtain ⟨q, hq0, hq⟩ := Module.End.exists_fixed_of_forall_isNilpotent_sub_one ρ fun g ↦ by
      obtain ⟨n, hn⟩ := P.isNilpotent_pointAction_sub_one g.1 (hI _ g.2)
      refine ⟨n, Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)⟩
      have key : ∀ (m : ℕ) (v : V), ((ρ g - 1) ^ m) (Submodule.Quotient.mk v) =
          Submodule.Quotient.mk (((P.pointAction g - 1) ^ m) v) := by
        intro m
        induction m with
        | zero => intro v; rfl
        | succ m ihm =>
          intro v
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihm]
          rfl
      simpa [hn] using key n v
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    refine hq0 ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
    rw [heq]
    refine hmem.mpr fun g hg ↦ ?_
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hq ⟨g, hg⟩
  have hrank : ∀ i, W i = ⊤ ∨ i ≤ Module.finrank k (W i) := by
    intro i
    induction i with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ i ih =>
      rcases eq_or_ne (W i) ⊤ with h | h
      · exact Or.inl (top_le_iff.mp (h ▸ hmono i))
      · exact Or.inr (Nat.succ_le_of_lt ((ih.resolve_left h).trans_lt
          (Submodule.finrank_lt_finrank_of_lt (hgrow i h))))
  refine ⟨Module.finrank k V + 1, W, rfl, (hrank _).resolve_right fun h ↦ ?_, hmono,
    fun i v hv ξ hξ ↦ P.matrixElement_mem_of_forall_pointAction_mem (hB i) hv hξ,
    fun i v hv ξ hξ ↦ ?_⟩
  · have := Submodule.finrank_le (W (Module.finrank k V + 1))
    omega
  · refine mem_of_forall_algHom_apply_eq_zero (k := k) fun g hg ↦ ?_
    have h := hξ _ (hmem.mp hv (toConv g) hg)
    rw [map_sub, P.apply_pointAction] at h
    simpa using h

end RightComodule
