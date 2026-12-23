/-
The root decomposition of a triangular frame.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.DecompositionOfTriples
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Reflection
import Canon.Lemmas.RootDatum.HighestWeight.Semisimple

/-!
# The root decomposition of a triangular frame

Let a triangular frame of a based root datum generate `Lie G` with the torus.  Read in the adjoint
representation, a vector of non-zero weight lies in the triangular span, so its weight is a sum of
simple roots or of their negatives; the reflections of the simple triples shorten such a sum, so
it is a root and its space is a line.  The reflections carry the simple triples to triples at all
roots.

## Main results

* `HopfAlgebra.TriangularFrame.exists_root_of_weight`: weights are roots, with lines.
* `HopfAlgebra.TriangularFrame.nonempty_rootDecomposition`: the root decomposition.
-/

noncomputable section

open RootPairing Set

universe u v

namespace RootPairing.Base.WeightRep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  [P.IsReduced] {k : Type*} [Field k] {b : P.Base} {V : Type*} [AddCommGroup V]
  [Module k V] (ρ : WeightRep k b V)

/-- An element of the triangular span whose shift is a sum of copies of one simple root is a
multiple of its raising operator. -/
theorem mem_span_e_of_forall_eq {i : b.support} {w : List b.support} (hw : w ≠ [])
    (hall : ∀ j ∈ w, j = i) {φ : Module.End k V} (hφ : φ ∈ ρ.triangular)
    (hd : φ ∈ ρ.shift (b.rootSum w)) : φ ∈ Submodule.span k {ρ.e i} := by
  classical
  refine (Submodule.span_le.2 ?_) (ρ.mem_span_raiseBracket_of_mem_shift hw hφ hd)
  rintro _ ⟨a, u, rfl, hau⟩
  have hmem : ∀ j ∈ a :: u, j = i := fun j hj => hall j (List.count_pos_iff.1
    (b.count_eq_of_rootSum_eq hau j ▸ List.count_pos_iff.2 hj))
  obtain rfl := hmem a List.mem_cons_self
  by_cases hu : u = []
  · subst hu; exact Submodule.mem_span_singleton_self _
  · rw [ρ.raiseBracket_eq_zero_of_forall_eq hu (fun j hj => hmem j (List.mem_cons_of_mem _ hj))]
    exact zero_mem _

omit [Fintype ι] [P.IsReduced] in
/-- A non-zero operator has at most one shift. -/
theorem shift_unique {φ : Module.End k V} (hφ : φ ≠ 0) {c d : X} (hc : φ ∈ ρ.shift c)
    (hd : φ ∈ ρ.shift d) : c = d := by
  by_contra hne
  exact hφ (Submodule.disjoint_def.1 (ρ.iSupIndep_shift d) φ hd
    (Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hne hc)))

omit [Fintype ι] [P.IsReduced] in
/-- A non-zero element of the triangular span of pure non-zero shift has a sum of simple roots,
or the negative of one, for its shift. -/
theorem exists_rootSum_of_mem_triangular {φ : Module.End k V} (hφ : φ ∈ ρ.triangular)
    (hφ0 : φ ≠ 0) {d : X} (hd0 : d ≠ 0) (hd : φ ∈ ρ.shift d) :
    ∃ w : List b.support, w ≠ [] ∧ (d = b.rootSum w ∨ d = -b.rootSum w) := by
  by_contra hno
  push Not at hno
  refine hφ0 (Submodule.disjoint_def.1 (ρ.iSupIndep_shift d) φ hd ?_)
  refine (sup_le (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
    (Submodule.span_le.2 ?_) : ρ.triangular ≤ _) hφ
  · rintro _ ⟨⟨a, u⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (hno (a :: u) (List.cons_ne_nil a u)).1.symm (ρ.raiseBracket_mem_shift a u))
  · rintro _ ⟨a, rfl⟩
    exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem hd0.symm
      (ρ.coweightOp_mem_shift a))
  · rintro _ ⟨⟨a, u⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (hno (a :: u) (List.cons_ne_nil a u)).2.symm
      ((ρ.shift_opposite _).le (ρ.opposite.raiseBracket_mem_shift a u)))

end RootPairing.Base.WeightRep

namespace HopfAlgebra.TriangularFrame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {ι : Type v} {Y : Type u} [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {R : RootDatum ι X Y} {b : R.Base} (F : TriangularFrame φ b)

omit [IsAlgClosed k] in
/-- In the adjoint representation a weight vector shifts by its weight. -/
theorem lieAction_mem_shift {μ : X} {v : PointDerivation k H}
    (hv : ∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l μ • v) :
    (adjointComodule k H).lieAction v ∈ (F.weightRep (adjointComodule k H)).shift μ :=
  (F.weightRep (adjointComodule k H)).mem_shift.2 fun ν x hx =>
    (adjointComodule k H).mem_weightSpace_of_forall_torusLie fun l => by
      rw [lieAction_torusLie_apply _ l (hv l) hx, map_add]

omit [IsAlgClosed k] in
/-- The adjoint representation is faithful on non-zero weights. -/
theorem eq_zero_of_lieAction_eq_zero {μ : X} (hμ : μ ≠ 0) {v : PointDerivation k H}
    (hv : ∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l μ • v)
    (h : (adjointComodule k H).lieAction v = 0) : v = 0 := by
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hμ
  have h0 : ⁅v, torusLie φ l⁆ = 0 :=
    (lieAction_adjointComodule v (torusLie φ l)).symm.trans (LinearMap.congr_fun h _)
  rw [← lie_skew, hv, neg_eq_zero, smul_eq_zero] at h0
  exact h0.resolve_left fun h1 => hl (h1.trans (map_zero l).symm)

omit [IsAlgClosed k] in
/-- A vector of non-zero weight acts in the triangular span. -/
theorem lieAction_mem_triangular {μ : X} (hμ : μ ≠ 0) {v : PointDerivation k H}
    (hv : ∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l μ • v) :
    (adjointComodule k H).lieAction v ∈
      (F.weightRep (adjointComodule k H)).triangular := by
  set ρ := F.weightRep (adjointComodule k H) with hρ
  set A := (adjointComodule k H).lieAction with hA
  set T : Submodule k (Module.End k (adjointComodule k H)) :=
    Submodule.map A.toLinearMap (LinearMap.range (torusLieHom φ)) with hT
  have htorus : ∀ l, ∀ y ∈ ρ.lieAlgebra, ⁅A (torusLie φ l), y⁆ ∈ ρ.lieAlgebra := by
    intro l y hy
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [show ρ.e i = A (F.e i) from rfl, ← LieHom.map_lie, F.lie_torus_e, map_smul]
        exact SMulMemClass.smul_mem _ (ρ.e_mem_lieAlgebra i)
      · rw [show ρ.f i = A (F.f i) from rfl, ← LieHom.map_lie, F.lie_torus_f, map_smul]
        exact SMulMemClass.smul_mem _ (ρ.f_mem_lieAlgebra i)
    | zero => rw [lie_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz
    | smul c y _ hy => rw [lie_smul]; exact SMulMemClass.smul_mem _ hy
    | lie y z hy' hz' hy hz =>
      rw [leibniz_lie]
      exact add_mem (ρ.lieAlgebra.lie_mem hy hz') (ρ.lieAlgebra.lie_mem hy' hz)
  have hall : ∀ ξ, A ξ ∈ ρ.lieAlgebra.toSubmodule ⊔ T := by
    intro ξ
    induction ξ using F.induction with
    | ht l => exact Submodule.mem_sup_right ⟨torusLie φ l, ⟨l, rfl⟩, rfl⟩
    | he i => exact Submodule.mem_sup_left (ρ.e_mem_lieAlgebra i)
    | hf i => exact Submodule.mem_sup_left (ρ.f_mem_lieAlgebra i)
    | h0 => rw [map_zero]; exact zero_mem _
    | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
    | hsmul c x hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    | hlie x y hx hy =>
      obtain ⟨a, ha, _, ⟨_, ⟨l, rfl⟩, rfl⟩, hx'⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a', ha', _, ⟨_, ⟨m, rfl⟩, rfl⟩, hy'⟩ := Submodule.mem_sup.1 hy
      rw [LieHom.map_lie, ← hx', ← hy', LieHom.coe_toLinearMap, torusLieHom_apply,
        torusLieHom_apply, add_lie, lie_add, lie_add, ← lie_skew a (A (torusLie φ m)),
        ← LieHom.map_lie, lie_torusLie_torusLie, map_zero, add_zero]
      exact Submodule.mem_sup_left (add_mem (add_mem (ρ.lieAlgebra.lie_mem ha ha')
        (neg_mem (htorus m a ha))) (htorus l a' ha'))
  let S : Set (Module.End k (adjointComodule k H)) :=
    {t | t ∈ ρ.triangular ∧ ∃ c, t ∈ ρ.shift c} ∪ (T : Set _)
  have hsub : ρ.lieAlgebra.toSubmodule ⊔ T ≤ Submodule.span k S := by
    refine sup_le (ρ.lieSpan_le_triangular.trans (ρ.triangular_le_iSup_shift.trans ?_))
      fun t ht => Submodule.subset_span (.inr ht)
    exact iSup_le fun c t ht => Submodule.subset_span (.inl ⟨ht.1, c, ht.2⟩)
  have hTshift : ∀ t ∈ T, t ∈ ρ.shift 0 := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact F.lieAction_mem_shift (μ := 0) fun m => by
      rw [torusLieHom_apply, lie_torusLie_torusLie, map_zero, zero_smul]
  refine (Submodule.span_le.2 ?_) (ρ.mem_span_of_mem_shift (T := S) (fun t ht => ?_)
    (hsub (hall v)) (F.lieAction_mem_shift hv))
  · rintro t ⟨⟨ht, -⟩ | ht, hμt⟩
    · exact ht
    · by_contra h
      exact hμ (ρ.shift_unique (fun h0 => h (by rw [h0]; exact zero_mem _)) hμt (hTshift t ht))
  · rcases ht with ⟨-, h⟩ | h
    exacts [h, ⟨0, hTshift t h⟩]

variable [Finite ι] [R.IsReduced]

include F in
/-- **A weight of the torus other than zero is a root and its space is a line.** -/
theorem exists_root_of_weight {μ : X} (hμ : μ ≠ 0) {v : PointDerivation k H} (hv0 : v ≠ 0)
    (hv : ∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l μ • v) :
    ∃ j, R.root j = μ ∧ ∀ v' : PointDerivation k H,
      (∀ l : X →+ k, ⁅torusLie φ l, v'⁆ = l μ • v') → v' ∈ Submodule.span k {v} := by
  have := Fintype.ofFinite ι
  set ρ := F.weightRep (adjointComodule k H) with hρ
  have hne : ∀ {γ : X} {x : PointDerivation k H}, γ ≠ 0 → x ≠ 0 →
      (∀ l : X →+ k, ⁅torusLie φ l, x⁆ = l γ • x) → (adjointComodule k H).lieAction x ≠ 0 :=
    fun hγ hx0 hx h => hx0 (eq_zero_of_lieAction_eq_zero hγ hx h)
  obtain ⟨w, hw, hμw⟩ := ρ.exists_rootSum_of_mem_triangular (F.lieAction_mem_triangular hμ hv)
    (hne hμ hv0 hv) hμ (F.lieAction_mem_shift hv)
  induction h : w.length using Nat.strong_induction_on generalizing w μ v with
  | _ n ih =>
    subst h
    -- a weight that is a multiple of a simple root
    have hbase : ∀ (σ : Base.WeightRep k b (adjointComodule k H)) (i : b.support)
        (u : List b.support) (γ : X), u ≠ [] → (∀ j ∈ u, j = i) → σ.triangular = ρ.triangular →
        (∀ x, (∀ l : X →+ k, ⁅torusLie φ l, x⁆ = l μ • x) →
          (adjointComodule k H).lieAction x ∈ σ.shift (b.rootSum u)) →
        σ.e i ∈ ρ.shift γ →
        μ = γ ∧ ∀ v' : PointDerivation k H, (∀ l : X →+ k, ⁅torusLie φ l, v'⁆ = l μ • v') →
          v' ∈ Submodule.span k {v} := by
      intro σ i u γ hu hall htri hsh he
      have key : ∀ x, (∀ l : X →+ k, ⁅torusLie φ l, x⁆ = l μ • x) →
          ∃ c : k, c • σ.e i = (adjointComodule k H).lieAction x := fun x hx =>
        Submodule.mem_span_singleton.1 (σ.mem_span_e_of_forall_eq hu hall
          (htri ▸ F.lieAction_mem_triangular hμ hx) (hsh x hx))
      obtain ⟨c, hc⟩ := key v hv
      have hc0 : c ≠ 0 := fun h => hne hμ hv0 hv (by rw [← hc, h, zero_smul])
      refine ⟨ρ.shift_unique (hne hμ hv0 hv) (F.lieAction_mem_shift hv)
        (hc ▸ Submodule.smul_mem _ c he), fun v' hv' => ?_⟩
      obtain ⟨c', hc'⟩ := key v' hv'
      refine Submodule.mem_span_singleton.2 ⟨c' / c, (sub_eq_zero.1
        (eq_zero_of_lieAction_eq_zero (φ := φ) hμ (fun l => ?_) ?_)).symm⟩
      · rw [lie_sub, lie_smul, hv, hv', smul_sub, smul_comm]
      · rw [map_sub, map_smul, ← hc, ← hc', smul_smul, div_mul_cancel₀ _ hc0, sub_self]
    obtain ⟨i, hi⟩ := b.exists_pos_coroot'_rootSum hw
    obtain ⟨A, hinj, -, -, hA⟩ := exists_reflection (φ := φ) (α := R.root i) (e := F.e i)
      (f := F.f i) (c := corootMap k R i) (fun l => F.lie_torus_e l i)
      (fun l => by rw [F.lie_torus_f, map_neg])
      (by rw [corootMap_apply, root_coroot'_eq_pairing, pairing_same]; norm_num)
      (by rw [F.lie_e_f, if_pos rfl])
    have hzμ : corootMap k R i μ = (R.coroot' i μ : k) := corootMap_apply ..
    set μ' := μ - R.coroot' i μ • R.root i with hμ'
    have hμ'0 : μ' ≠ 0 := fun h0 => hμ (by
      have h2 := congrArg (R.coroot' i) h0
      rw [hμ', map_sub, map_zsmul, root_coroot'_eq_pairing, pairing_same, map_zero,
        smul_eq_mul] at h2
      rw [hμ', show R.coroot' i μ = 0 by omega, zero_smul, sub_zero] at h0
      exact h0)
    have hAv0 : A v ≠ 0 := (map_ne_zero_iff A hinj).2 hv0
    obtain ⟨u, hu, hμu⟩ := ρ.exists_rootSum_of_mem_triangular
      (F.lieAction_mem_triangular hμ'0 (hA hzμ hv)) (hne hμ'0 hAv0 (hA hzμ hv)) hμ'0
      (F.lieAction_mem_shift (hA hzμ hv))
    by_cases hneg : R.reflection i (b.rootSum w) = -b.rootSum u
    · have hall := b.forall_mem_eq_of_reflection_rootSum hneg
      rcases hμw with hμw | hμw
      · obtain ⟨hj, hl⟩ := hbase ρ i w (R.root i) hw hall rfl
          (fun x hx => hμw ▸ F.lieAction_mem_shift hx) (ρ.e_mem_shift i)
        exact ⟨i, hj.symm, hl⟩
      · obtain ⟨hj, hl⟩ := hbase ρ.opposite i w (-R.root i) hw hall ρ.triangular_opposite
          (fun x hx => by rw [ρ.shift_opposite, ← hμw]; exact F.lieAction_mem_shift hx)
          (ρ.f_mem_shift i)
        exact ⟨R.reflectionPerm i i, by
          rw [root_reflectionPerm, reflection_apply_self, hj], hl⟩
    -- otherwise the reflected weight is a shorter sum
    have hlt : u.length < w.length := by
      have hval : ∀ {x y : X}, x = y →
          R.toLinearMap x b.flip.twoRho = R.toLinearMap y b.flip.twoRho := fun h => by rw [h]
      rw [reflection_apply] at hneg
      rcases hμw with hμw | hμw <;> rcases hμu with hμu | hμu
      · have h3 := hval (hμ'.symm.trans hμu)
        simp only [hμw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          Base.rootSum_height, b.toLinearMap_root_twoRho_flip i.2, smul_eq_mul] at h3
        omega
      · exact absurd (hμw ▸ hμ'.symm.trans hμu) hneg
      · refine absurd ?_ hneg
        have h3 := hμ'.symm.trans hμu
        rw [hμw, map_neg] at h3
        rw [← h3]
        module
      · have h3 := hval (hμ'.symm.trans hμu)
        simp only [hμw, map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.neg_apply,
          LinearMap.smul_apply, Base.rootSum_height, b.toLinearMap_root_twoRho_flip i.2,
          smul_eq_mul] at h3
        omega
    obtain ⟨j, hj, hl⟩ := ih u.length hlt hμ'0 hAv0 (hA hzμ hv) u hu hμu rfl
    refine ⟨R.reflectionPerm i j, ?_, fun v' hv' => ?_⟩
    · rw [root_reflectionPerm, reflection_apply, hj, hμ', map_sub, map_zsmul,
        root_coroot'_eq_pairing, pairing_same, smul_eq_mul]
      module
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hl (A v') (hA hzμ hv'))
      exact Submodule.mem_span_singleton.2 ⟨a, hinj (by rw [map_smul]; exact ha)⟩

include F in
/-- **A triangular frame gives a root decomposition.** -/
theorem nonempty_rootDecomposition : Nonempty (RootDecomposition φ R) := by
  have := Fintype.ofFinite ι
  have hval : ∀ j, corootMap k R j (R.root j) = 2 := fun j => by
    rw [corootMap_apply, root_coroot'_eq_pairing, pairing_same]; norm_num
  have hτ : ∀ j, torusLie φ (corootMap k R j) ≠ 0 := fun j h => by
    have h0 := torusLieHom_injective φ F.surjective (a₁ := corootMap k R j) (a₂ := 0)
      (by rw [map_zero]; exact h)
    simpa [h0] using hval j
  have hdata : ∀ j, ∃ e f : PointDerivation k H, e ≠ 0 ∧ f ≠ 0 ∧
      (∀ l : X →+ k, ⁅torusLie φ l, e⁆ = l (R.root j) • e) ∧
      (∀ l : X →+ k, ⁅torusLie φ l, f⁆ = l (-R.root j) • f) ∧
      ⁅e, f⁆ = torusLie φ (corootMap k R j) := by
    intro j
    induction j using b.induction_reflect with
    | h₀ j h =>
      obtain ⟨e, f, he0, hf0, he, hf, hef⟩ := h
      refine ⟨f, e, hf0, he0, fun l => ?_, fun l => ?_, ?_⟩
      · rw [root_reflectionPerm, reflection_apply_self, hf]
      · rw [root_reflectionPerm, reflection_apply_self, neg_neg, he]
      · rw [← lie_skew, hef, ← torusLieHom_apply, ← map_neg, torusLieHom_apply]
        congr 1
        ext x
        simp [corootMap_apply, RootPairing.coroot', RootPairing.coroot_reflectionPerm]
    | h₁ j hj =>
      have hb : ⁅F.e ⟨j, hj⟩, F.f ⟨j, hj⟩⁆ = torusLie φ (corootMap k R j) :=
        (F.lie_e_f _ _).trans (if_pos rfl)
      exact ⟨_, _, fun h => hτ j (by rw [← hb, h, zero_lie]),
        fun h => hτ j (by rw [← hb, h, lie_zero]), fun l => F.lie_torus_e l ⟨j, hj⟩,
        fun l => by rw [F.lie_torus_f l ⟨j, hj⟩, map_neg], hb⟩
    | h₂ j i h hi =>
      obtain ⟨e, f, he0, -, he, hf, hef⟩ := h
      obtain ⟨e', f', he0', he', hf', hef'⟩ := exists_reflected_triple (φ := φ)
        (α := R.root i) (β := R.root j) (e := F.e ⟨i, hi⟩) (f := F.f ⟨i, hi⟩)
        (c := corootMap k R i) (fun l => F.lie_torus_e l ⟨i, hi⟩)
        (fun l => by rw [F.lie_torus_f l ⟨i, hi⟩, map_neg]) (hval i)
        ((F.lie_e_f _ _).trans (if_pos rfl)) (z := R.coroot' i (R.root j)) (corootMap_apply ..)
        he0 he hf hef
      have hc : corootMap k R j - corootMap k R j (R.root i) • corootMap k R i =
          corootMap k R (R.reflectionPerm i j) := by
        ext x
        simp [corootMap_apply, RootPairing.coroot', RootPairing.coroot_reflectionPerm,
          RootPairing.coreflection_apply]
      rw [hc] at hef'
      have hr : R.root (R.reflectionPerm i j) = R.root j - R.coroot' i (R.root j) • R.root i := by
        rw [root_reflectionPerm, reflection_apply]
      exact ⟨e', f', he0', fun h => hτ _ (by rw [← hef', h, lie_zero]),
        hr ▸ he', hr ▸ hf', hef'⟩
  choose e f he0 hf0 he hf hef using hdata
  have hline : ∀ j, ∀ v : PointDerivation k H,
      (∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l (R.root j) • v) → v ∈ Submodule.span k {e j} :=
    fun j v hv => (F.exists_root_of_weight (R.ne_zero j) (he0 j) (he j)).choose_spec.2 v hv
  refine RootDecomposition.nonempty_of_triples F.surjective e f he0 hf0 he hf hef hline
    (Submodule.eq_top_iff'.2 fun ξ => ?_)
  set S := LinearMap.range (torusLieHom φ) ⊔ Submodule.span k (range e) with hS
  have hmemS : ∀ {μ : X} {v : PointDerivation k H}, μ ≠ 0 →
      (∀ l : X →+ k, ⁅torusLie φ l, v⁆ = l μ • v) → v ∈ S := by
    intro μ v hμ hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    obtain ⟨j, rfl, -⟩ := F.exists_root_of_weight hμ hv0 hv
    exact Submodule.mem_sup_right
      (Submodule.span_mono (singleton_subset_iff.2 (mem_range_self j)) (hline j v hv))
  have hgen : ∀ i j, ⁅e i, e j⁆ ∈ S := fun i j => by
    by_cases h0 : R.root i + R.root j = 0
    · have hj : R.root j = -R.root i := eq_neg_of_add_eq_zero_right h0
      obtain ⟨-, -, hspan⟩ := F.exists_root_of_weight (neg_ne_zero.2 (R.ne_zero i)) (hf0 i) (hf i)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hspan (e j) (hj ▸ he j))
      rw [← ha, lie_smul, hef]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_left ⟨_, rfl⟩)
    · exact hmemS h0 fun l => by
        rw [leibniz_lie, he, he, smul_lie, lie_smul, map_add, add_smul]
  induction ξ using F.induction with
  | ht l => exact Submodule.mem_sup_left ⟨l, rfl⟩
  | he i => exact hmemS (R.ne_zero i) fun l => F.lie_torus_e l i
  | hf i => exact hmemS (neg_ne_zero.2 (R.ne_zero i)) fun l => by rw [F.lie_torus_f, map_neg]
  | h0 => exact zero_mem _
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul c x hx => exact Submodule.smul_mem _ c hx
  | hlie x y hx hy =>
    obtain ⟨_, ⟨l, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨_, ⟨m, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hy
    have htor : ∀ l : X →+ k, ∀ s ∈ Submodule.span k (range e), ⁅torusLieHom φ l, s⁆ ∈ S :=
      fun l => by
        intro s hs
        induction hs using Submodule.span_induction with
        | mem s hs =>
          obtain ⟨i, rfl⟩ := hs
          rw [torusLieHom_apply, he]
          exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
        | zero => simp
        | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
        | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
    have hee : ∀ s ∈ Submodule.span k (range e), ∀ t ∈ Submodule.span k (range e),
        ⁅s, t⁆ ∈ S := by
      intro s hs t ht
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨i, rfl⟩ := hs
        induction ht using Submodule.span_induction with
        | mem t ht => obtain ⟨j, rfl⟩ := ht; exact hgen i j
        | zero => simp
        | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
        | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
      | zero => simp
      | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
      | smul c a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ c ha
    rw [add_lie, lie_add, lie_add, torusLieHom_apply, torusLieHom_apply, lie_torusLie_torusLie,
      zero_add, ← lie_skew s (torusLie φ m)]
    exact add_mem (htor l t ht) (add_mem (neg_mem (htor m s hs)) (hee s hs t ht))

end HopfAlgebra.TriangularFrame
