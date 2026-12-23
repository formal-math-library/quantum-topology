import Canon.AlgebraicGeometry.AbelianVariety.CrystallineSite
import Mathlib.RingTheory.DividedPowers.SubDPIdeal

/-!
# The first crystalline cohomology of a point

The thickenings `Spec k → Spec W(k)/pⁿ` are cofinal among the affine thickenings over `Spec k`, and
the maps `W(k)/pⁿ⁺¹ → W(k)/pⁿ` are onto: so `H¹_crys(Spec k/W(k)) = 0`.

## Main results

* `ComplementaryLemmas.Crystalline.subsingleton_cohomologyOne_tensorUnit`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Ideal

noncomputable section

namespace ComplementaryLemmas.Crystalline

open Thickening

attribute [local instance] residueAlgebra

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- The truncated Witt vectors `W(k)/pⁿ⁺¹`. -/
abbrev Truncated (n : ℕ) : Type u := WittVector p k ⧸ span {(p : WittVector p k) ^ (n + 1)}

/-- The map `W(k)/pⁿ⁺¹ → k`. -/
def truncatedProj (n : ℕ) : Truncated p k n →ₐ[WittVector p k] k :=
  Ideal.Quotient.liftₐ _ (Algebra.ofId (WittVector p k) k) fun _ ha =>
    algebraMap_eq_zero p k ((span_singleton_le_span_singleton.2
      (dvd_pow_self _ n.succ_ne_zero)) ha)

/-- The divided powers of `(p) ⊆ W(k)` pass to `W(k)/pⁿ⁺¹`. -/
theorem isSubDPIdeal (n : ℕ) : (dividedPowers p k).IsSubDPIdeal
    (RingHom.ker (Ideal.Quotient.mk (span {(p : WittVector p k) ^ (n + 1)})) ⊓
      span {(p : WittVector p k)}) := by
  refine ⟨inf_le_right, fun m hm x hx => ⟨?_, (dividedPowers p k).dpow_mem hm hx.2⟩⟩
  have h := hx.1
  rw [Ideal.mk_ker] at h ⊢
  obtain ⟨y, rfl⟩ := mem_span_singleton'.1 h
  obtain ⟨b, hb⟩ := mem_span_singleton'.1
    ((dividedPowers p k).dpow_mem hm (mem_span_singleton_self (p : WittVector p k)))
  rw [pow_succ, ← mul_assoc, (dividedPowers p k).dpow_mul (mem_span_singleton_self _), ← hb]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  exact mem_span_singleton.2 ⟨(y * (p : WittVector p k) ^ n) ^ m * y * b, by ring⟩

omit [PerfectRing k p] in
theorem surjective_truncatedProj (n : ℕ) : Function.Surjective (truncatedProj p k n) := fun c =>
  ⟨Ideal.Quotient.mk _ (WittVector.teichmuller p c), WittVector.teichmuller_coeff_zero p c⟩

theorem ker_truncatedProj (n : ℕ) : RingHom.ker (truncatedProj p k n) =
    (span {(p : WittVector p k)}).map
      (Ideal.Quotient.mk (span {(p : WittVector p k) ^ (n + 1)})) := by
  refine le_antisymm (fun x hx => ?_) (map_le_iff_le_comap.2 fun x hx =>
    algebraMap_eq_zero p k hx)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact mem_map_of_mem _ (WittVector.mem_span_p_iff_coeff_zero_eq_zero x |>.2 hx)

omit [CharP k p] [PerfectRing k p] in
theorem natCast_pow_truncated (n : ℕ) : (p : Truncated p k n) ^ (n + 1) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (span {(p : WittVector p k) ^ (n + 1)})), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)

/-- The thickening `Spec k → Spec W(k)/pⁿ⁺¹` of the point. -/
def truncated (n : ℕ) : Thickening p (Over.mk (𝟙 (Spec (.of k)))) where
  residue := k
  point := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k k))) (Category.comp_id _)
  toPDThickening :=
    { carrier := Truncated p k n
      θ := truncatedProj p k n
      dpow := DividedPowers.Quotient.OfSurjective.dividedPowers (dividedPowers p k)
        Ideal.Quotient.mk_surjective (ker_truncatedProj p k n) (isSubDPIdeal p k n)
      isPDThickening := by
        refine ⟨surjective_truncatedProj p k n, fun a m _ => ?_⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change DividedPowers.Quotient.OfSurjective.dpow _ _ m (Ideal.Quotient.mk _ (a * p)) =
          Ideal.Quotient.mk _ (a ^ m * dividedPowers p k m p)
        rw [DividedPowers.Quotient.OfSurjective.dpow_apply' _ (isSubDPIdeal p k n)
          (mul_mem_left _ _ (mem_span_singleton_self _)),
          (dividedPowers p k).dpow_mul (mem_span_singleton_self _)] }
  isNilpotent := ⟨n + 1, natCast_pow_truncated p k n⟩

variable {p k}

/-- The map from a thickening of the point, on which `pⁿ⁺¹ = 0`, to `Spec W(k)/pⁿ⁺¹`. -/
def fromTruncated {T : Thickening p (Over.mk (𝟙 (Spec (.of k))))} {n : ℕ}
    (h : (p : T.sections) ^ (n + 1) = 0) : truncated p k n ⟶ T :=
  show Hom (truncated p k n) T from
  { map := Ideal.Quotient.liftₐ _ (Algebra.ofId (WittVector p k) T.sections) fun a ha => by
      obtain ⟨b, rfl⟩ := mem_span_singleton'.1 ha
      rw [map_mul, map_pow, map_natCast, h, mul_zero]
    residueMap := Algebra.ofId k T.residue
    comm x := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact T.toPDThickening.θ.commutes x
    isDPMorphism := by
      refine ⟨map_le_iff_le_comap.2 fun x hx => ?_, fun {m} x hx => ?_⟩
      · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact (T.toPDThickening.θ.commutes x).trans (algebraMap_eq_zero p T.residue
          ((WittVector.mem_span_p_iff_coeff_zero_eq_zero x).2 hx))
      · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hx' := (WittVector.mem_span_p_iff_coeff_zero_eq_zero x).2 hx
        obtain ⟨b, rfl⟩ := mem_span_singleton'.1 hx'
        have hT := T.toPDThickening.isPDThickening.2 (algebraMap _ _ b) m (by
          rw [← map_mul, RingHom.mem_ker, AlgHom.commutes]
          exact algebraMap_eq_zero p T.residue hx')
        rw [← map_mul] at hT
        refine hT.trans ?_
        change _ = Ideal.Quotient.liftₐ _ (Algebra.ofId (WittVector p k) T.sections) _
          (DividedPowers.Quotient.OfSurjective.dpow _ _ m (Ideal.Quotient.mk _ (b * p)))
        rw [DividedPowers.Quotient.OfSurjective.dpow_apply' _ (isSubDPIdeal p k n) hx',
          (dividedPowers p k).dpow_mul (mem_span_singleton_self _), ← map_pow, ← map_mul]
        rfl
    point_comp := by
      refine Eq.trans ?_ ((left_comp_hom T).symm.trans (Category.comp_id _))
      exact (Spec.map_comp _ _).symm.trans
        (congrArg (fun r => Spec.map (CommRingCat.ofHom r)) (RingHom.ext fun _ => rfl)) }

/-- There is at most one map from a thickening of the point to `Spec W(k)/pⁿ⁺¹`. -/
theorem truncated_hom_ext {T : Thickening p (Over.mk (𝟙 (Spec (.of k))))} {n : ℕ}
    (u v : truncated p k n ⟶ T) : u = v := by
  refine Hom.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun c => ?_)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ((Hom.map u).commutes x).trans ((Hom.map v).commutes x).symm
  · exact ((Hom.residueMap u).commutes c).trans ((Hom.residueMap v).commutes c).symm

/-- The inclusion of `Spec W(k)/pⁿ⁺¹` in `Spec W(k)/pⁿ⁺²`. -/
def transition (n : ℕ) : truncated p k (n + 1) ⟶ truncated p k n :=
  fromTruncated (pow_eq_zero_of_le (Nat.le_succ _) (natCast_pow_truncated p k n))

theorem surjective_transition (n : ℕ) :
    Function.Surjective (sectionsHom (transition (p := p) (k := k) n)) := fun x => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ x, rfl⟩

variable (p k)

/-- The first crystalline cohomology of a point vanishes. -/
theorem subsingleton_cohomologyOne_point :
    Subsingleton (CohomologyOne p (Over.mk (𝟙 (Spec (.of k))))) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.mkQ_surjective _ c
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have hf' : ∀ {T T' T'' : Thickening p (Over.mk (𝟙 (Spec (.of k))))} (u : T ⟶ T') (v : T' ⟶ T''),
    f T T'' (u ≫ v) = sectionsHom v (f T T' u) + f T' T'' v := fun u v => hf _ _ _ u v
  let g (n : ℕ) : (truncated p k n).sections := Nat.rec 0
    (fun n a => (surjective_transition n (f _ _ (transition n) + a)).choose) n
  have hg (n : ℕ) : sectionsHom (transition n) (g (n + 1)) = f _ _ (transition n) + g n :=
    (surjective_transition n (f _ _ (transition n) + g n)).choose_spec
  let G (T : Thickening p (Over.mk (𝟙 (Spec (.of k))))) (n : ℕ)
      (h : (p : T.sections) ^ (n + 1) = 0) : T.sections :=
    sectionsHom (fromTruncated h) (g n) - f _ _ (fromTruncated h)
  have hG (T : Thickening p (Over.mk (𝟙 (Spec (.of k))))) (n : ℕ)
      (h : (p : T.sections) ^ (n + 1) = 0) (h' : (p : T.sections) ^ (n + 1 + 1) = 0) :
      G T (n + 1) h' = G T n h := by
    have : fromTruncated h' = transition n ≫ fromTruncated h := truncated_hom_ext _ _
    change sectionsHom (fromTruncated h') (g (n + 1)) - f _ _ (fromTruncated h') = _
    rw [this, hf']
    change sectionsHom (fromTruncated h) (sectionsHom (transition n) (g (n + 1))) - _ = _
    rw [hg, map_add]
    change _ = sectionsHom (fromTruncated h) (g n) - f _ _ (fromTruncated h)
    abel
  have hG' (T : Thickening p (Over.mk (𝟙 (Spec (.of k))))) (n m : ℕ) (hnm : n ≤ m)
      (h : (p : T.sections) ^ (n + 1) = 0) (h' : (p : T.sections) ^ (m + 1) = 0) :
      G T m h' = G T n h := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have := pow_eq_zero_of_le (Nat.succ_le_succ hm) h
      rw [hG T m this h', ih]
  have hT (T : Thickening p (Over.mk (𝟙 (Spec (.of k))))) : ∃ n, (p : T.sections) ^ (n + 1) = 0 :=
    T.isNilpotent.imp fun n hn => pow_eq_zero_of_le n.le_succ hn
  refine ⟨fun T => G T _ (hT T).choose_spec, funext fun T => funext fun T' => funext fun v => ?_⟩
  let N := max (hT T).choose (hT T').choose
  have h := pow_eq_zero_of_le (Nat.succ_le_succ (le_max_left _ _ : _ ≤ N)) (hT T).choose_spec
  have h' := pow_eq_zero_of_le (Nat.succ_le_succ (le_max_right _ _ : _ ≤ N)) (hT T').choose_spec
  change sectionsHom v (G T _ (hT T).choose_spec) - G T' _ (hT T').choose_spec = f T T' v
  rw [← hG' T _ N (le_max_left _ _) (hT T).choose_spec h,
    ← hG' T' _ N (le_max_right _ _) (hT T').choose_spec h']
  have hv : fromTruncated h' = fromTruncated h ≫ v := truncated_hom_ext _ _
  change sectionsHom v (sectionsHom (fromTruncated h) (g N) - f _ _ (fromTruncated h)) -
    (sectionsHom (fromTruncated h') (g N) - f _ _ (fromTruncated h')) = _
  rw [hv, hf', map_sub]
  change sectionsHom v (sectionsHom (fromTruncated h) (g N)) - _ -
    (sectionsHom v (sectionsHom (fromTruncated h) (g N)) - _) = _
  abel

end ComplementaryLemmas.Crystalline
