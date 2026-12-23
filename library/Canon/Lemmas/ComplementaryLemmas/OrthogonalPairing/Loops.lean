import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct
import Canon.Lemmas.FurtherTheory.StolzTeichner.Comparison
import Canon.Lemmas.FurtherTheory.StolzTeichner.StableClass
import Canon.Lemmas.FurtherNotions.GradedCommutativity

/-!
# Products of loops under a bimorphism of orthogonal spectra

A bimorphism `b : (X, Y) → Z` sends two loops `p : Iᵈ → X_n` and `q : Iᵉ → Y_m` to the loop
`(s, t) ↦ b(p(s), q(t))` in `Z_{n+m}`. This product respects homotopies and concatenations. The
suspension of `q` gives the suspension of the product, and that of `p` gives it up to the sign
`(-1)ˡ`, where `l = e - m` is the degree of `q`.

## Main results

* `ComplementaryLemmas.OrthogonalPairing.naiveClass_pairLoop_stabilize_left`: the sign of the suspension of
  the first factor.
-/

open CategoryTheory Topology OrthogonalSpectrum
open FurtherTheory FurtherTheory.StableConjugation FurtherNotions.StableSign
open scoped unitInterval Matrix

noncomputable section

namespace ComplementaryLemmas.OrthogonalPairing

variable {X Y Z : OrthogonalSpectrum.{0}} {d e n m : ℕ} {l r : ℤ}

/-- The product of two continuous maps from a compact Hausdorff space is continuous. -/
theorem continuous_map (b : Bimorphism X Y Z) {K : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {k : ℕ} (h : n + m = k) {f : K → X.X n} {g : K → Y.X m} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => b.map n m k h (f x) (g x) :=
  b.continuous_map n m k h (i := CompHaus.of K) ⟨fun x => (f x, g x), hf.prodMk hg⟩

theorem map_heq (b : Bimorphism X Y Z) {k k' : ℕ} (e : k = k') (h : n + m = k) (h' : n + m = k')
    (x : X.X n) (y : Y.X m) : HEq (b.map n m k h x y) (b.map n m k' h' x y) := by
  subst e
  rfl

/-- The product `(s, t) ↦ b(p(s), q(t))` of two loops under a bimorphism `b`. -/
def pairLoop (b : Bimorphism X Y Z) (p : GenLoop (Fin d) (X.X n) (X.base n))
    (q : GenLoop (Fin e) (Y.X m) (Y.base m)) :
    GenLoop (Fin (d + e)) (Z.X (n + m)) (Z.base (n + m)) :=
  ⟨⟨fun t => b.map n m (n + m) rfl (p fun i => t (Fin.castAdd e i))
      (q fun j => t (Fin.natAdd d j)),
    continuous_map b rfl (p.1.continuous.comp (continuous_pi fun i => continuous_apply _))
      (q.1.continuous.comp (continuous_pi fun j => continuous_apply _))⟩,
    fun t ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left i =>
        exact (congrArg (b.map n m _ rfl · _) (p.2 _ ⟨i, hi⟩)).trans
          (b.map_base n m _ rfl (X.base n) _).1
      | right j =>
        exact (congrArg (b.map n m _ rfl _ ·) (q.2 _ ⟨j, hi⟩)).trans
          (b.map_base n m _ rfl _ (Y.base m)).2⟩

theorem pairLoop_transAt_left (b : Bimorphism X Y Z) (p p' : GenLoop (Fin d) (X.X n) (X.base n))
    (q : GenLoop (Fin e) (Y.X m) (Y.base m)) (i : Fin d) :
    pairLoop b (GenLoop.transAt i p p') q =
      GenLoop.transAt (Fin.castAdd e i) (pairLoop b p q) (pairLoop b p' q) := by
  refine GenLoop.ext _ _ fun t => ?_
  have h1 (v : I) : (fun j => Function.update t (Fin.castAdd e i) v (Fin.castAdd e j)) =
      Function.update (fun j => t (Fin.castAdd e j)) i v :=
    Function.update_comp_eq_of_injective t (Fin.castAdd_injective d e) i v
  have h2 (v : I) : (fun j => Function.update t (Fin.castAdd e i) v (Fin.natAdd d j)) =
      fun j => t (Fin.natAdd d j) :=
    funext fun j => Function.update_of_ne (castAdd_ne_natAdd i j).symm _ _
  change b.map n m (n + m) rfl (GenLoop.transAt i p p' fun j => t (Fin.castAdd e j)) _ = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · change _ = b.map n m (n + m) rfl (p _) (q _)
    rw [h1, h2]
  · change _ = b.map n m (n + m) rfl (p' _) (q _)
    rw [h1, h2]

theorem pairLoop_transAt_right (b : Bimorphism X Y Z) (p : GenLoop (Fin d) (X.X n) (X.base n))
    (q q' : GenLoop (Fin e) (Y.X m) (Y.base m)) (j : Fin e) :
    pairLoop b p (GenLoop.transAt j q q') =
      GenLoop.transAt (Fin.natAdd d j) (pairLoop b p q) (pairLoop b p q') := by
  refine GenLoop.ext _ _ fun t => ?_
  have h1 (v : I) : (fun i => Function.update t (Fin.natAdd d j) v (Fin.castAdd e i)) =
      fun i => t (Fin.castAdd e i) :=
    funext fun i => Function.update_of_ne (castAdd_ne_natAdd i j) _ _
  have h2 (v : I) : (fun i => Function.update t (Fin.natAdd d j) v (Fin.natAdd d i)) =
      Function.update (fun i => t (Fin.natAdd d i)) j v :=
    Function.update_comp_eq_of_injective t (Fin.natAdd_injective e d) j v
  change b.map n m (n + m) rfl _ (GenLoop.transAt j q q' fun i => t (Fin.natAdd d i)) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with h
  · change _ = b.map n m (n + m) rfl (p _) (q _)
    rw [h1, h2]
  · change _ = b.map n m (n + m) rfl (p _) (q' _)
    rw [h1, h2]

theorem pairLoop_homotopic (b : Bimorphism X Y Z) {p p' : GenLoop (Fin d) (X.X n) (X.base n)}
    {q q' : GenLoop (Fin e) (Y.X m) (Y.base m)} (hp : GenLoop.Homotopic p p')
    (hq : GenLoop.Homotopic q q') : GenLoop.Homotopic (pairLoop b p q) (pairLoop b p' q') := by
  obtain ⟨H⟩ := hp
  obtain ⟨K⟩ := hq
  exact ⟨{
    toFun := fun z => b.map n m (n + m) rfl (H (z.1, fun i => z.2 (Fin.castAdd e i)))
      (K (z.1, fun i => z.2 (Fin.natAdd d i)))
    continuous_toFun := continuous_map b rfl
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply (Fin.castAdd e i)).comp continuous_snd)))
      (K.continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply (Fin.natAdd d i)).comp continuous_snd)))
    map_zero_left := fun t => congrArg₂ (b.map n m (n + m) rfl) (H.apply_zero _) (K.apply_zero _)
    map_one_left := fun t => congrArg₂ (b.map n m (n + m) rfl) (H.apply_one _) (K.apply_one _)
    prop' := fun s t ht => ((pairLoop b
      ⟨⟨fun x => H (s, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        fun x hx => (H.eq_fst s hx).trans (p.2 x hx)⟩
      ⟨⟨fun x => K (s, x), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        fun x hx => (K.eq_fst s hx).trans (q.2 x hx)⟩).2 t ht).trans
          ((pairLoop b p q).2 t ht).symm }⟩

/-- The product with the suspension of the second factor is the suspension of the product. -/
theorem pairLoop_stabilize_right (b : Bimorphism X Y Z) (p : GenLoop (Fin d) (X.X n) (X.base n))
    (q : GenLoop (Fin e) (Y.X m) (Y.base m)) :
    pairLoop b p (stabilize Y q) = stabilize Z (pairLoop b p q) :=
  GenLoop.ext _ _ fun _ => b.map_σ_right n m 1 (m + 1) (n + m) (n + m + 1) rfl rfl rfl rfl _ _ _

/-- The cycle that moves the last of `a + c + 1` coordinates before the `c` coordinates in front of
it. -/
def lastCycle (a c : ℕ) : Equiv.Perm (Fin (a + c + 1)) :=
  Fin.cycleIcc ⟨a, by omega⟩ (Fin.last (a + c))

theorem sign_lastCycle (a c : ℕ) : (lastCycle a c).sign = (-1) ^ c := by
  rw [lastCycle, Fin.sign_cycleIcc_of_le (Fin.le_last _)]
  simp

theorem lastCycle_last (a c : ℕ) : lastCycle a c (Fin.last (a + c)) = ⟨a, by omega⟩ :=
  Fin.cycleIcc_of_last (Fin.le_last _)

theorem lastCycle_left {a : ℕ} (c : ℕ) (i : Fin a) :
    lastCycle a c (Fin.castAdd c i).castSucc = (Fin.castAdd c i).castSucc := by
  have h := congrFun (Fin.cycleIcc_comp_succAbove (⟨a, by omega⟩ : Fin (a + c + 1))
    (Fin.last (a + c)) (Fin.le_last _)) (Fin.castAdd c i)
  rw [Function.comp_apply, Fin.succAbove_last] at h
  exact h.trans (Fin.succAbove_of_castSucc_lt _ _ i.2)

theorem lastCycle_right (a : ℕ) {c : ℕ} (j : Fin c) :
    lastCycle a c (Fin.natAdd a j).castSucc = (Fin.natAdd a j).succ := by
  have h := congrFun (Fin.cycleIcc_comp_succAbove (⟨a, by omega⟩ : Fin (a + c + 1))
    (Fin.last (a + c)) (Fin.le_last _)) (Fin.natAdd a j)
  rw [Function.comp_apply, Fin.succAbove_last] at h
  exact h.trans (Fin.succAbove_of_le_castSucc _ _ (Nat.le_add_right a j))

/-- The permutation matrix that moves the last coordinate back. -/
theorem permMatrix_lastCycle_mulVec (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin 1 → ℝ) :
    Equiv.Perm.permMatrix ℝ (lastCycle n m).symm *ᵥ (Fin.append (Fin.append a b) c) =
      Fin.append (Fin.append a c) b ∘ Fin.cast (Nat.add_right_comm n m 1) := by
  rw [Matrix.permMatrix_mulVec]
  funext i
  obtain ⟨i, rfl⟩ := (lastCycle n m).surjective i
  rw [Function.comp_apply, Equiv.symm_apply_apply, Function.comp_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [lastCycle_last]
    exact (Fin.append_right (Fin.append a b) c 0).trans ((Fin.append_left _ b (Fin.last n)).trans
      (Fin.append_right a c 0)).symm
  | cast i =>
    refine (Fin.append_left (Fin.append a b) c i).trans ?_
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, lastCycle_left]
      exact ((Fin.append_left _ b (Fin.castAdd 1 i)).trans (Fin.append_left a c i)).symm
    | right j =>
      rw [Fin.append_right, lastCycle_right]
      refine ((congrArg (Fin.append (Fin.append a c) b) (Fin.ext ?_)).trans
        (Fin.append_right (Fin.append a c) b j)).symm
      exact (Nat.add_right_comm n 1 j).symm

/-- The suspension of the first factor suspends the product, up to the sign `(-1)ˡ` on classes, for
a second factor of degree `l`. -/
theorem naiveClass_pairLoop_stabilize_left (b : Bimorphism X Y Z)
    (hl : (e : ℤ) = l + m) (hr : ((d + e : ℕ) : ℤ) = r + (n + m : ℕ))
    (hm : (-r).toNat + 2 ≤ n + m) (p : GenLoop (Fin d) (X.X n) (X.base n))
    (q : GenLoop (Fin e) (Y.X m) (Y.base m)) :
    Z.naiveClass r (by omega) (by omega) ⟦pairLoop b (stabilize X p) q⟧ =
      l.negOnePow • Z.naiveClass r hr hm ⟦pairLoop b p q⟧ := by
  let C : Matrix.orthogonalGroup (Fin (n + m + 1)) ℝ :=
    ⟨Equiv.Perm.permMatrix ℝ (lastCycle n m).symm, permMatrix_mem_orthogonalGroup _⟩
  let s : GenLoop (Fin (d + e + 1)) (Z.X (n + m + 1)) (Z.base (n + m + 1)) :=
    stabilize Z (pairLoop b p q)
  let s' : GenLoop (Fin (d + e + 1)) (Z.X (n + m + 1)) (Z.base (n + m + 1)) :=
    ⟨⟨fun t => Z.act _ C (s t), (Z.continuous_act _).comp
      (continuous_const.prodMk s.1.continuous)⟩,
      fun t ht => (congrArg (Z.act _ C) (s.2 t ht)).trans (Z.act_base _ C)⟩
  let s'' : GenLoop (Fin (d + e + 1)) (Z.X (n + m + 1)) (Z.base (n + m + 1)) :=
    ⟨⟨fun t => s' (t ∘ lastCycle d e), s'.1.continuous.comp (continuous_pi fun k =>
      continuous_apply (lastCycle d e k))⟩, fun t ⟨k, hk⟩ =>
        s'.2 _ ⟨(lastCycle d e).symm k, by simpa using hk⟩⟩
  have h1 : Z.naiveClass r (by omega) (by omega) ⟦s'⟧ =
      Equiv.Perm.sign (lastCycle n m).symm • Z.naiveClass r (by omega) (by omega) ⟦s⟧ :=
    naiveClass_act_perm Z r (by omega) (by omega) _ C rfl s s' fun _ => rfl
  have h2 : Z.naiveClass r (by omega) (by omega) ⟦s''⟧ =
      (lastCycle d e).sign • Z.naiveClass r (by omega) (by omega) ⟦s'⟧ :=
    naiveClass_comp_perm Z r (by omega) (by omega) _ s' s'' fun _ => rfl
  have h3 : Z.naiveClass r (by omega) (by omega) ⟦pairLoop b (stabilize X p) q⟧ =
      Z.naiveClass r (by omega) (by omega) ⟦s''⟧ := by
    refine naiveClass_congr (Nat.add_right_comm d 1 e) (Nat.add_right_comm n 1 m) _ s'' fun t => ?_
    refine (map_heq b (Nat.add_right_comm n 1 m) rfl (Nat.add_right_comm n 1 m) _ _).trans
      (heq_of_eq ?_)
    refine (b.map_σ_left n m 1 (n + 1) (n + m) (n + m + 1) rfl _ rfl rfl C
      (fun u v w => permMatrix_lastCycle_mulVec u v w) _ _ _).trans (congrArg (Z.act _ C) ?_)
    refine congrArg₂ (Z.σ (n + m) 1 (n + m + 1) rfl) (congrArg₂ (b.map n m (n + m) rfl)
      (congrArg p (funext fun i => congrArg t ?_)) (congrArg q (funext fun j => congrArg t ?_)))
      (congrArg (fun i => SymmetricSpectrum.circleCoord.1 (t i)) (lastCycle_last d e).symm)
    · exact (lastCycle_left e i).symm
    · exact (Fin.ext (Nat.add_right_comm d 1 j)).trans (lastCycle_right d j).symm
  rw [h3, h2, h1, Equiv.Perm.sign_symm, sign_lastCycle, sign_lastCycle,
    naiveClass_stabilize Z r hr hm, smul_smul]
  refine congrArg (· • _) ?_
  rw [← zpow_natCast, hl, zpow_add, zpow_natCast, mul_assoc, Int.units_mul_self, mul_one]
  rfl

end ComplementaryLemmas.OrthogonalPairing
