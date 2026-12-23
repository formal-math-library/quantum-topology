import Canon.Lemmas.ClassicalLanglands.Holonomic.GoodFiltration
import Canon.RingTheory.WeylAlgebra.Holonomic

/-!
# Modules over the presented Weyl algebra as Weyl actions

A module over `WeylAlgebra k (Fin n)` gives a `WeylAction`, and it is holonomic in the sense of
`WeylAlgebra.IsHolonomic` exactly when some filtration of the action has growth `n`.
-/

noncomputable section

namespace WeylAction

variable {k : Type*} [Field k] {n : ℕ}

section Algebra

variable (k n) in
/-- The canonical generators of the Weyl algebra satisfy the relations of `WeylAction`. -/
theorem weylAlgebra_relations :
    (∀ i j : Fin n, (WeylAlgebra.X i * WeylAlgebra.X j : WeylAlgebra k (Fin n)) =
        WeylAlgebra.X j * WeylAlgebra.X i) ∧
    (∀ i j : Fin n, (WeylAlgebra.D i * WeylAlgebra.D j : WeylAlgebra k (Fin n)) =
        WeylAlgebra.D j * WeylAlgebra.D i) ∧
    ∀ i j : Fin n, (WeylAlgebra.D i * WeylAlgebra.X j : WeylAlgebra k (Fin n)) =
        WeylAlgebra.X j * WeylAlgebra.D i + if i = j then 1 else 0 := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa only [map_mul, WeylAlgebra.X] using
      RingQuot.mkAlgHom_rel k (WeylAlgebra.Rel.XX (R := k) i j)
  · simpa only [map_mul, WeylAlgebra.D] using
      RingQuot.mkAlgHom_rel k (WeylAlgebra.Rel.DD (R := k) i j)
  · split_ifs with h
    · subst h
      simpa only [map_mul, map_add, map_one, WeylAlgebra.X, WeylAlgebra.D] using
        RingQuot.mkAlgHom_rel k (WeylAlgebra.Rel.DXSelf (R := k) i)
    · simpa only [map_mul, add_zero, WeylAlgebra.X, WeylAlgebra.D] using
        RingQuot.mkAlgHom_rel k (WeylAlgebra.Rel.DX (R := k) i j h)

variable (M : Type*) [AddCommGroup M] [Module k M] [Module (WeylAlgebra k (Fin n)) M]
  [IsScalarTower k (WeylAlgebra k (Fin n)) M]

/-- The action of the generators of the presented Weyl algebra on a module. -/
def ofModule : WeylAction k n M where
  X i := Algebra.lsmul k k M (WeylAlgebra.X i : WeylAlgebra k (Fin n))
  D i := Algebra.lsmul k k M (WeylAlgebra.D i : WeylAlgebra k (Fin n))
  commute_X i j := Commute.map ((weylAlgebra_relations k n).1 i j) _
  commute_D i j := Commute.map ((weylAlgebra_relations k n).2.1 i j) _
  commutator i j := by
    rw [← map_mul, ← map_mul, ← map_sub, (weylAlgebra_relations k n).2.2, add_sub_cancel_left]
    split_ifs
    exacts [map_one _, map_zero _]

/-- Every element of the Weyl algebra lies in some step of the Bernstein filtration. -/
theorem exists_mem_bernsteinFiltration (a : WeylAlgebra k (Fin n)) :
    ∃ p, a ∈ WeylAlgebra.bernsteinFiltration k (Fin n) p := by
  set S := Submodule.span k (insert (1 : WeylAlgebra k (Fin n))
    (Set.range WeylAlgebra.X ∪ Set.range WeylAlgebra.D))
  have hone : (1 : Submodule k (WeylAlgebra k (Fin n))) ≤ S :=
    Submodule.one_le.2 (Submodule.subset_span (Set.mem_insert _ _))
  have hmono : ∀ {a b : ℕ}, a ≤ b → S ^ a ≤ S ^ b := fun h => pow_le_pow_right' hone h
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k (Fin n)) a
  induction b using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨0, ?_⟩
    rw [AlgHom.commutes, WeylAlgebra.bernsteinFiltration, pow_zero]
    exact Submodule.algebraMap_mem r
  | grade1 x =>
    refine ⟨1, ?_⟩
    rw [WeylAlgebra.bernsteinFiltration, pow_one]
    refine Submodule.subset_span (Set.mem_insert_of_mem _ ?_)
    rcases x with i | i
    exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]
  | add x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by
      rw [map_add]
      exact add_mem (hmono (Nat.le_add_right p q) hp) (hmono (Nat.le_add_left q p) hq)⟩
  | mul x y hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by
      rw [map_mul, WeylAlgebra.bernsteinFiltration, pow_add]
      exact Submodule.mul_mem_mul hp hq⟩

variable {M}

/-- Any filtration of the action absorbs the Bernstein filtration of the algebra. -/
theorem IsFiltration.smul_mem {F : ℕ → Submodule k M}
    (hF : (ofModule (k := k) (n := n) M).IsFiltration F) :
    ∀ (p j : ℕ), ∀ a ∈ WeylAlgebra.bernsteinFiltration k (Fin n) p, ∀ m ∈ F j,
      a • m ∈ F (j + p) := by
  intro p
  induction p with
  | zero =>
    intro j a ha m hm
    rw [WeylAlgebra.bernsteinFiltration, pow_zero, Submodule.mem_one] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ r hm
  | succ p ih =>
    intro j a ha m hm
    rw [WeylAlgebra.bernsteinFiltration, pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
    · rw [mul_smul, show j + (p + 1) = j + 1 + p by omega]
      refine ih _ x hx _ ?_
      induction hy using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [one_smul]; exact hF.mono j.le_succ hm
        · exact hF.X_mem i j m hm
        · exact hF.D_mem i j m hm
      | zero => rw [zero_smul]; exact zero_mem _
      | add y z _ _ hy hz => rw [add_smul]; exact add_mem hy hz
      | smul r y _ hy => rw [smul_assoc]; exact Submodule.smul_mem _ r hy
    · rw [add_smul]; exact add_mem hx hy

/-- The steps of the Bernstein filtration applied to finitely many generators are a filtration of
the module. -/
theorem isFiltration_span {S : Finset M}
    (hS : Submodule.span (WeylAlgebra k (Fin n)) (S : Set M) = ⊤)
    (hfin : ∀ p, Module.Finite k (Submodule.span k (Set.image2 (· • ·)
      (WeylAlgebra.bernsteinFiltration k (Fin n) p : Set (WeylAlgebra k (Fin n))) (S : Set M)))) :
    (ofModule (k := k) (n := n) M).IsFiltration fun p => Submodule.span k (Set.image2 (· • ·)
      (WeylAlgebra.bernsteinFiltration k (Fin n) p : Set (WeylAlgebra k (Fin n))) (S : Set M)) := by
  set G : ℕ → Submodule k M := fun p => Submodule.span k (Set.image2 (· • ·)
    (WeylAlgebra.bernsteinFiltration k (Fin n) p : Set (WeylAlgebra k (Fin n))) (S : Set M))
  set T := Submodule.span k (insert (1 : WeylAlgebra k (Fin n))
    (Set.range WeylAlgebra.X ∪ Set.range WeylAlgebra.D))
  have hone : (1 : Submodule k (WeylAlgebra k (Fin n))) ≤ T :=
    Submodule.one_le.2 (Submodule.subset_span (Set.mem_insert _ _))
  have hstep : ∀ (p : ℕ) (g : WeylAlgebra k (Fin n)), g ∈ T → ∀ m ∈ G p, g • m ∈ G (p + 1) := by
    intro p g hg m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, s, hs, rfl⟩ := hx
      refine Submodule.subset_span ⟨g * a, ?_, s, hs, mul_smul g a s⟩
      rw [SetLike.mem_coe, WeylAlgebra.bernsteinFiltration, pow_succ']
      exact Submodule.mul_mem_mul hg ha
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx
  have hmono : Monotone G := fun a b h =>
    Submodule.span_mono (Set.image2_subset_right (pow_le_pow_right' hone h))
  refine ⟨hmono, hfin,
    fun i p m hm => hstep p _ (Submodule.subset_span (Or.inr (Or.inl ⟨i, rfl⟩))) m hm,
    fun i p m hm => hstep p _ (Submodule.subset_span (Or.inr (Or.inr ⟨i, rfl⟩))) m hm,
    fun m => ?_⟩
  have hm : m ∈ Submodule.span (WeylAlgebra k (Fin n)) (S : Set M) := hS ▸ Submodule.mem_top
  obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hm
  choose p hp using fun s => exists_mem_bernsteinFiltration (f s)
  exact ⟨S.sup p, Submodule.sum_mem _ fun s hs =>
    hmono (Finset.le_sup hs) (Submodule.subset_span ⟨f s, hp s, s, hs, rfl⟩)⟩

/-- The two notions of holonomicity agree. -/
theorem isHolonomic_ofModule_iff [CharZero k] :
    (ofModule (k := k) (n := n) M).IsHolonomic ↔ WeylAlgebra.IsHolonomic k (Fin n) M := by
  constructor
  · intro h
    refine ⟨?_, fun S => ?_⟩
    · obtain ⟨r, v, hv⟩ := h.exists_generators
      refine ⟨Submodule.fg_def.2 ⟨Set.range v, Set.finite_range v, eq_top_iff.2 fun m _ => ?_⟩⟩
      obtain ⟨p, rfl⟩ := hv m
      set N := (Submodule.span (WeylAlgebra k (Fin n)) (Set.range v)).restrictScalars k
      have hN : (ofModule (k := k) (n := n) M).IsInvariant N :=
        ⟨fun i x hx => Submodule.smul_mem (Submodule.span (WeylAlgebra k (Fin n)) (Set.range v)) _ hx,
         fun i x hx => Submodule.smul_mem (Submodule.span (WeylAlgebra k (Fin n)) (Set.range v)) _ hx⟩
      change (ofModule (k := k) (n := n) M).combination v p ∈ N
      rw [combination_apply]
      exact Submodule.sum_mem _ fun a _ => hN.op_mem _ (Submodule.subset_span ⟨a, rfl⟩)
    · obtain ⟨F, c, hF, hc⟩ := h
      choose J hJ using hF.exhaustive
      set K := S.sup J
      refine ⟨c * (K + 1) ^ n, fun p => ?_⟩
      have := hF.finite (K + p)
      refine (Submodule.rank_mono (Submodule.span_le.2 ?_)).trans ?_ (b := Module.rank k (F (K + p)))
      · rintro _ ⟨a, ha, m, hm, rfl⟩
        exact hF.smul_mem p K a ha m (hF.mono (Finset.le_sup hm) (hJ m))
      · rw [← Module.finrank_eq_rank, Nat.cast_le, Fintype.card_fin, mul_assoc, ← mul_pow]
        exact (hc _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) n))
  · rintro ⟨hfin, hrank⟩
    obtain ⟨S, hS⟩ := hfin.fg_top
    obtain ⟨c, hc⟩ := hrank S
    refine ⟨_, c, isFiltration_span hS fun p =>
      Module.rank_lt_aleph0_iff.1 ((hc p).trans_lt Cardinal.natCast_lt_aleph0), fun p => ?_⟩
    have h := hc p
    rw [Fintype.card_fin] at h
    exact Module.finrank_le_of_rank_le h

end Algebra

end WeylAction
