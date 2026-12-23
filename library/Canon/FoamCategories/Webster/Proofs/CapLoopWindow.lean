import Canon.FoamCategories.Webster.Proofs.CapFrame
import Canon.Lemmas.FloerLinks.Webster.CapCoherencePass
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Dots and crossings of a window acting on diagrams modulo a right ideal

For a span `K` of Stendhal diagrams that is stable under products from the right, the dots and
crossings of some black strands in given positions act from the right on the diagrams modulo `K`.
On the classes of diagrams with given labels at the bottom in these positions they satisfy the
relations of the Khovanov–Lauda–Rouquier algebra, as operators of strands in places `0, 1, 2, …`.
With the places read from the other end and the crossings of equal labels negated the relations
stay the same.

## Main definitions

* `FloerLinks.Webster.Stendhal.rightAct`: the action from the right on diagrams modulo a span.
* `FloerLinks.Webster.Stendhal.windowOps`: the operators of strands in given positions.

## Main statements

* `FloerLinks.Webster.Stendhal.isKLR_windowOps`: they satisfy the relations.
* `FloerLinks.Webster.StrandOps.IsKLR.mirror`: so do the operators read from the other end.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open KLRAlgebra

variable {I : Type*} {k : Type*} [CommRing k] {N : Type*} [AddCommGroup N] [Module k N]

/-- The reflection of the places `0, …, n`. -/
def mirrorPlace (n c : ℕ) : ℕ := if c ≤ n then n - c else c

/-- The reflection of a place among `0, …, n`. -/
theorem mirrorPlace_of_le {n c : ℕ} (h : c ≤ n) : mirrorPlace n c = n - c := if_pos h

/-- Reflecting twice does nothing. -/
theorem mirrorPlace_mirrorPlace (n c : ℕ) : mirrorPlace n (mirrorPlace n c) = c := by
  simp only [mirrorPlace]
  split_ifs <;> omega

/-- The reflection takes an exchange of neighbours to one. -/
theorem mirrorPlace_swap {n a c : ℕ} (h : a + c + 1 = n) (r : ℕ) :
    Equiv.swap a (a + 1) (mirrorPlace n r) = mirrorPlace n (Equiv.swap c (c + 1) r) := by
  simp only [mirrorPlace, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The operators read from the other end of the places `0, …, n`, with `Ts` in the place of the
crossings. -/
def StrandOps.mirror (O : StrandOps I k N) (n : ℕ) (Ts : ℕ → Module.End k N) :
    StrandOps I k N where
  state L := O.state (L ∘ mirrorPlace n)
  ev := O.ev.comp (MvPolynomial.rename (mirrorPlace n))
  T a := Ts (n - 1 - a)

/-- The sign of a crossing read from the other end. -/
def crossSign (k : Type*) [CommRing k] (i j : I) : k :=
  open Classical in if i = j then -1 else 1

/-- The correction of the braid relation is symmetrical in its outer strands. -/
theorem divDiff_swap_outer {R : Type*} [CommRing R] [Algebra k R] (p : MvPolynomial (Fin 2) k)
    (x y z : R) : divDiff p 1 z y x = divDiff p 1 x y z := by
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show m 0 - 1 - (m 0 - 1 - j) = j by omega]
  ring

/-- The relations read from the other end. -/
theorem StrandOps.IsKLR.mirror {Q : I → I → MvPolynomial (Fin 2) k} {O : StrandOps I k N}
    {m n lo : ℕ} (h : O.IsKLR Q 0 m)
    (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    (hm : m ≤ n) (hlo : n - m ≤ lo) (Ts : ℕ → Module.End k N)
    (hT : ∀ a < m, ∀ L, ∀ v ∈ O.state L, Ts a v = crossSign k (L a) (L (a + 1)) • O.T a v)
    (hTc : ∀ a b, a + 1 < b → b < m → Commute (Ts a) (Ts b))
    (hTd : ∀ a b, a < m → b ≠ a → b ≠ a + 1 → Commute (Ts a) (O.ev (MvPolynomial.X b))) :
    (O.mirror n Ts).IsKLR Q lo n := by
  have hX : ∀ c ≤ n, (O.mirror n Ts).ev (MvPolynomial.X c) =
      O.ev (MvPolynomial.X (n - c)) := fun c hc => by
    simp [StrandOps.mirror, mirrorPlace_of_le hc]
  have hidx : ∀ a, lo ≤ a → a < n → ∃ c, c < m ∧ n - 1 - a = c ∧ n - a = c + 1 ∧
      n - (a + 1) = c ∧ a + c + 1 = n := fun a ha ha' =>
    ⟨n - 1 - a, by omega, rfl, by omega, by omega, by omega⟩
  have hlab : ∀ (L : ℕ → I) a, a ≤ n → (L ∘ mirrorPlace n) (n - a) = L a := fun L a ha => by
    rw [Function.comp_apply, mirrorPlace_of_le (by omega), show n - (n - a) = a by omega]
  refine
    { ev_mem := fun f L v hv => h.ev_mem _ _ v hv
      T_mem := ?_
      T_comm := ?_
      T_dot := ?_
      dot_T_eq := ?_
      dot_T_ne := ?_
      T_sq_eq := ?_
      T_sq_ne := ?_
      braid := ?_
      braid_corr := ?_ }
  · intro a ha ha' L v hv
    obtain ⟨c, hc, e1, e2, e3, e4⟩ := hidx a ha ha'
    show Ts (n - 1 - a) v ∈ O.state _
    rw [e1, hT c hc _ v hv, show (L ∘ Equiv.swap a (a + 1)) ∘ mirrorPlace n =
      (L ∘ mirrorPlace n) ∘ Equiv.swap c (c + 1) from
        funext fun r => congrArg L (mirrorPlace_swap e4 r)]
    exact Submodule.smul_mem _ _ (h.T_mem c (Nat.zero_le _) hc _ v hv)
  · intro a b ha hab hb
    exact (hTc (n - 1 - b) (n - 1 - a) (by omega) (by omega)).symm
  · intro a b ha ha' h1 h2
    show Commute (Ts (n - 1 - a)) (O.ev (MvPolynomial.rename (mirrorPlace n) (MvPolynomial.X b)))
    rw [MvPolynomial.rename_X]
    refine hTd _ _ (by omega) ?_ ?_ <;> simp only [mirrorPlace] <;> split_ifs <;> omega
  · intro a ha ha' L heq v hv
    obtain ⟨c, hc, e1, e2, e3, e4⟩ := hidx a ha ha'
    have l0 := hlab L a (by omega)
    have l1 := hlab L (a + 1) (by omega)
    rw [e2] at l0
    rw [e3] at l1
    have hT' : ∀ u ∈ O.state (L ∘ mirrorPlace n), (O.mirror n Ts).T a u = -O.T c u := fun u hu => by
      show Ts (n - 1 - a) u = _
      rw [e1, hT c hc _ u hu, l0, l1, crossSign, if_pos heq.symm, neg_one_smul]
    have hd := h.dot_T_eq c (Nat.zero_le _) hc _ (l1.trans (heq.symm.trans l0.symm)) v hv
    have hm' := fun f => h.ev_mem f _ v hv
    rw [hX a (by omega), hX (a + 1) (by omega), e2, e3, hT' v hv, hT' _ (hm' _), hT' _ (hm' _),
      map_neg, map_neg, hd.1, hd.2]
    constructor <;> abel
  · intro a ha ha' L hne v hv
    obtain ⟨c, hc, e1, e2, e3, e4⟩ := hidx a ha ha'
    have l0 := hlab L a (by omega)
    have l1 := hlab L (a + 1) (by omega)
    rw [e2] at l0
    rw [e3] at l1
    have hT' : ∀ u ∈ O.state (L ∘ mirrorPlace n), (O.mirror n Ts).T a u = O.T c u := fun u hu => by
      show Ts (n - 1 - a) u = _
      rw [e1, hT c hc _ u hu, l0, l1, crossSign, if_neg (Ne.symm hne), one_smul]
    have hd := h.dot_T_ne c (Nat.zero_le _) hc _ (by rw [l0, l1]; exact Ne.symm hne) v hv
    have hm' := fun f => h.ev_mem f _ v hv
    rw [hX a (by omega), hX (a + 1) (by omega), e2, e3, hT' v hv, hT' _ (hm' _), hT' _ (hm' _)]
    exact ⟨hd.2, hd.1⟩
  · intro a ha ha' L heq v hv
    obtain ⟨c, hc, e1, e2, e3, e4⟩ := hidx a ha ha'
    have l0 := hlab L a (by omega)
    have l1 := hlab L (a + 1) (by omega)
    rw [e2] at l0
    rw [e3] at l1
    have hl : (L ∘ mirrorPlace n) c = (L ∘ mirrorPlace n) (c + 1) := by rw [l0, l1]; exact heq.symm
    show Ts (n - 1 - a) (Ts (n - 1 - a) v) = 0
    rw [e1, hT c hc _ v hv, map_smul, hT c hc _ _ (h.T_mem_of_eq (Nat.zero_le _) hc hl hv),
      h.T_sq_eq c (Nat.zero_le _) hc _ hl v hv]
    simp
  · intro a ha ha' L hne v hv
    obtain ⟨c, hc, e1, e2, e3, e4⟩ := hidx a ha ha'
    have l0 := hlab L a (by omega)
    have l1 := hlab L (a + 1) (by omega)
    rw [e2] at l0
    rw [e3] at l1
    have hl : (L ∘ mirrorPlace n) c ≠ (L ∘ mirrorPlace n) (c + 1) := by
      rw [l0, l1]; exact Ne.symm hne
    show Ts (n - 1 - a) (Ts (n - 1 - a) v) = O.ev (MvPolynomial.rename (mirrorPlace n) _) v
    rw [e1, hT c hc _ v hv, map_smul, hT c hc _ _ (h.T_mem c (Nat.zero_le _) hc _ v hv),
      h.T_sq_ne c (Nat.zero_le _) hc _ hl v hv, l0, l1]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at l0 l1 ⊢
    rw [l0, l1, crossSign, if_neg (Ne.symm hne), crossSign, if_neg hne, one_smul, one_smul,
      map_evalTwo (MvPolynomial.rename (mirrorPlace n) :
        MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k), map_one, MvPolynomial.rename_X,
      MvPolynomial.rename_X,
      mirrorPlace_of_le (by omega), mirrorPlace_of_le (by omega), e2, e3, hQ (L a) (L (a + 1)),
      evalTwo_rename_swap]
  all_goals
    intro a ha ha'
    obtain ⟨c, hc, e1, e2, e3, e4⟩ := hidx (a + 1) (by omega) ha'
    have hs : ∀ (L : ℕ → I) (v : N), v ∈ O.state (L ∘ mirrorPlace n) →
        (O.mirror n Ts).T a ((O.mirror n Ts).T (a + 1) ((O.mirror n Ts).T a v)) =
          (crossSign k (L (a + 1)) (L a) * crossSign k (L (a + 2)) (L a) *
            crossSign k (L (a + 2)) (L (a + 1))) • O.T (c + 1) (O.T c (O.T (c + 1) v)) ∧
        (O.mirror n Ts).T (a + 1) ((O.mirror n Ts).T a ((O.mirror n Ts).T (a + 1) v)) =
          (crossSign k (L (a + 1)) (L a) * crossSign k (L (a + 2)) (L a) *
            crossSign k (L (a + 2)) (L (a + 1))) • O.T c (O.T (c + 1) (O.T c v)) := by
      intro L v hv
      have hc1 : c + 1 < m := by omega
      have m1 := fun u (hu : u ∈ O.state (L ∘ mirrorPlace n)) =>
        h.T_mem c (Nat.zero_le _) hc _ u hu
      have l0 := hlab L a (by omega)
      have l1 := hlab L (a + 1) (by omega)
      have l2 := hlab L (a + 2) (by omega)
      rw [show n - a = c + 2 by omega] at l0
      rw [show n - (a + 1) = c + 1 by omega] at l1
      rw [show n - (a + 2) = c by omega] at l2
      have g1 := h.T_mem (c + 1) (Nat.zero_le _) hc1 _ v hv
      have g2 := h.T_mem c (Nat.zero_le _) hc _ _ g1
      have f1 := h.T_mem c (Nat.zero_le _) hc _ v hv
      have f2 := h.T_mem (c + 1) (Nat.zero_le _) hc1 _ _ f1
      simp only [StrandOps.mirror, show n - 1 - a = c + 1 by omega,
        show n - 1 - (a + 1) = c by omega]
      rw [hT (c + 1) hc1 _ v hv, map_smul, hT c hc _ _ g1, map_smul, map_smul,
        hT (c + 1) hc1 _ _ g2, hT c hc _ v hv, map_smul, hT (c + 1) hc1 _ _ f1, map_smul, map_smul,
        hT c hc _ _ f2]
      have s1 : Equiv.swap (c + 1) (c + 1 + 1) c = c :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have s2 : Equiv.swap c (c + 1) (c + 1 + 1) = c + 1 + 1 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      simp only [Function.comp_apply, s1, s2, Equiv.swap_apply_left, Equiv.swap_apply_right,
        show c + 2 = c + 1 + 1 from rfl] at l0 l1 l2 ⊢
      simp only [l0, l1, l2, smul_smul]
      constructor <;> congr 1 <;> ring
  · intro L hb v hv
    have hv' : v ∈ O.state (L ∘ mirrorPlace n) := hv
    rw [(hs L v hv').1, (hs L v hv').2]
    congr 1
    refine (h.braid c (Nat.zero_le _) (by omega) _ ?_ v hv').symm
    have l0 := hlab L a (by omega)
    have l1 := hlab L (a + 1) (by omega)
    have l2 := hlab L (a + 2) (by omega)
    rw [show n - a = c + 2 by omega] at l0
    rw [show n - (a + 1) = c + 1 by omega] at l1
    rw [show n - (a + 2) = c by omega] at l2
    rw [l0, l1, l2]
    exact fun hh => hb ⟨hh.1.symm, fun h' => hh.2 (hh.1.trans h')⟩
  · intro L h02 h01 v hv
    have hv' : v ∈ O.state (L ∘ mirrorPlace n) := hv
    have l0 := hlab L a (by omega)
    have l1 := hlab L (a + 1) (by omega)
    have l2 := hlab L (a + 2) (by omega)
    rw [show n - a = c + 2 by omega] at l0
    rw [show n - (a + 1) = c + 1 by omega] at l1
    rw [show n - (a + 2) = c by omega] at l2
    have hb := h.braid_corr c (Nat.zero_le _) (by omega) _ (by rw [l2, l0, h02])
      (by rw [l2, l1, ← h02]; exact h01) v hv'
    rw [l2, l1] at hb
    rw [(hs L v hv').1, (hs L v hv').2, hb, ← h02]
    simp only [crossSign, if_true, if_neg h01, if_neg (Ne.symm h01), one_mul, mul_one,
      neg_one_smul, neg_add_rev]
    show _ = _ + O.ev (MvPolynomial.rename (mirrorPlace n) _) v
    rw [map_divDiff (MvPolynomial.rename (mirrorPlace n) :
        MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k), map_one, MvPolynomial.rename_X,
      MvPolynomial.rename_X, MvPolynomial.rename_X, mirrorPlace_of_le (by omega),
      mirrorPlace_of_le (by omega), mirrorPlace_of_le (by omega),
      show n - a = c + 2 by omega, show n - (a + 1) = c + 1 by omega,
      show n - (a + 2) = c by omega, divDiff_swap_outer]
    abel

end FloerLinks.Webster

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

open StendhalAlgebra (e x tau)
open FloerLinks.Webster (StrandOps crossSign)
open MulOpposite

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {ℓ : ℕ} {Λ : Fin ℓ → I → ℕ} {M : I →₀ ℕ}

section Act

variable (K : Submodule k (StendhalAlgebra P Λ M)) (hK : ∀ y ∈ K, ∀ z, y * z ∈ K)

/-- The action from the right on diagrams modulo a span stable from the right. -/
def rightAct : (StendhalAlgebra P Λ M)ᵐᵒᵖ →ₐ[k] Module.End k (StendhalAlgebra P Λ M ⧸ K) where
  toFun a := K.mapQ K (LinearMap.mulRight k a.unop) fun y hy => hK y hy _
  map_one' := by ext; simp
  map_mul' a b := Submodule.linearMap_qext _ (LinearMap.ext fun y => by
    show Submodule.Quotient.mk (y * (b.unop * a.unop)) = Submodule.Quotient.mk (y * b.unop * a.unop)
    rw [mul_assoc])
  map_zero' := by ext; simp
  map_add' a b := Submodule.linearMap_qext _ (LinearMap.ext fun y => by
    show Submodule.Quotient.mk (y * (a.unop + b.unop)) =
      (Submodule.Quotient.mk (y * a.unop + y * b.unop) : StendhalAlgebra P Λ M ⧸ K)
    rw [mul_add])
  commutes' r := Submodule.linearMap_qext _ (LinearMap.ext fun y => by
    show Submodule.Quotient.mk (y * algebraMap k (StendhalAlgebra P Λ M) r) =
      Submodule.Quotient.mk (r • y)
    rw [Algebra.smul_def, Algebra.commutes])

/-- The action on a class. -/
@[simp]
theorem rightAct_mk (a : (StendhalAlgebra P Λ M)ᵐᵒᵖ) (y : StendhalAlgebra P Λ M) :
    rightAct K hK a (Submodule.Quotient.mk y) = Submodule.Quotient.mk (y * a.unop) :=
  rfl

open scoped IsMulCommutative in
/-- The dots in the positions `pos c`, `c ≤ n`, as an algebra map. -/
def dotHom (pos : ℕ → ℕ) (n : ℕ) : MvPolynomial ℕ k →ₐ[k] StendhalAlgebra P Λ M :=
  haveI := Algebra.isMulCommutative_adjoin k (s := Set.range (x P Λ M))
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact StendhalAlgebra.x_mul_x P Λ a b)
  (Algebra.adjoin k (Set.range (x P Λ M))).val.comp (MvPolynomial.aeval fun c =>
    if c ≤ n then ⟨x P Λ M (pos c), Algebra.subset_adjoin ⟨_, rfl⟩⟩ else 0)

/-- A dot of the window. -/
theorem dotHom_X (pos : ℕ → ℕ) {n c : ℕ} (h : c ≤ n) :
    dotHom (P := P) (Λ := Λ) (M := M) pos n (MvPolynomial.X c) = x P Λ M (pos c) := by
  simp [dotHom, h]

/-- A dot beyond the window is zero. -/
theorem dotHom_X_of_lt (pos : ℕ → ℕ) {n c : ℕ} (h : n < c) :
    dotHom (P := P) (Λ := Λ) (M := M) pos n (MvPolynomial.X c) = 0 := by
  simp [dotHom, Nat.not_le.2 h]

/-- The polynomials in the dots commute with what commutes with the dots. -/
theorem commute_dotHom (pos : ℕ → ℕ) (n : ℕ) {y : StendhalAlgebra P Λ M}
    (hy : ∀ c ≤ n, Commute y (x P Λ M (pos c))) (f : MvPolynomial ℕ k) :
    Commute y (dotHom pos n f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact (Algebra.commutes r y).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p c hp =>
    rw [map_mul]
    refine hp.mul_right ?_
    rcases le_or_gt c n with h | h
    · rw [dotHom_X _ h]; exact hy c h
    · rw [dotHom_X_of_lt _ h]; exact Commute.zero_right _

end Act

/-- The triples that have the labels `L` in the positions `pos c`, `c ≤ n`, red strands in the
positions `reds` and `c₀` red strands on the left of the position `q₀`. -/
def Reads (pos : ℕ → ℕ) (n : ℕ) (reds : Set ℕ) (q₀ c₀ : ℕ) (L : ℕ → I) (w : Triple M ℓ) : Prop :=
  (∀ c ≤ n, w.1[pos c]? = some (some (L c))) ∧ (∀ q ∈ reds, w.1[q]? = some none) ∧
    redCount (w.1.take q₀) = c₀

variable (P Λ) in
/-- The sum of the vertical strands of the triples in a set. -/
def sumIdem (A : Set (Triple M ℓ)) : StendhalAlgebra P Λ M :=
  open Classical in ∑ w ∈ Finset.univ.filter (· ∈ A), e P Λ w

/-- A triple of the set absorbs the sum. -/
theorem e_mul_sumIdem {A : Set (Triple M ℓ)} {w : Triple M ℓ} (hw : w ∈ A) :
    e P Λ w * sumIdem P Λ A = e P Λ w := by
  classical
  rw [sumIdem, Finset.mul_sum, Finset.sum_eq_single w]
  · exact StendhalAlgebra.e_mul_self P Λ w
  · exact fun u _ hu => StendhalAlgebra.e_mul_of_ne P Λ (Ne.symm hu)
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩) h

/-- Elements are compared below each triple of the set. -/
theorem sumIdem_mul_congr {A : Set (Triple M ℓ)} {a b : StendhalAlgebra P Λ M}
    (h : ∀ w ∈ A, e P Λ w * a = e P Λ w * b) : sumIdem P Λ A * a = sumIdem P Λ A * b := by
  classical
  rw [sumIdem, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => h w (Finset.mem_filter.1 hw).2

/-- The sum commutes with the dots. -/
theorem commute_sumIdem_x (A : Set (Triple M ℓ)) (b : ℕ) :
    Commute (sumIdem P Λ A) (x P Λ M b) :=
  Commute.sum_left _ _ _ fun w _ => (StendhalAlgebra.x_mul_e P Λ b w).symm

/-- The sum commutes with the crossings that keep the set. -/
theorem commute_sumIdem_tau {A : Set (Triple M ℓ)} {b : ℕ} (h : ∀ w ∈ A, w.swap b ∈ A) :
    Commute (sumIdem P Λ A) (tau P Λ M b) := by
  classical
  show _ * _ = _ * _
  rw [sumIdem, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_nbij' (fun w => w.swap b) (fun w => w.swap b) ?_ ?_ ?_ ?_ ?_
  all_goals intro w hw
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  · exact h w hw
  · exact h w hw
  · exact Triple.swap_swap w b
  · exact Triple.swap_swap w b
  · exact e_mul_tau b w

variable {pos : ℕ → ℕ} {n lo top β : ℕ} {reds : Set ℕ} {q₀ c₀ : ℕ} {L L' : ℕ → I}

variable (K : Submodule k (StendhalAlgebra P Λ M)) (hK : ∀ y ∈ K, ∀ z, y * z ∈ K)

/-- The classes of the diagrams with these bottoms. -/
def readState (pos : ℕ → ℕ) (n : ℕ) (reds : Set ℕ) (q₀ c₀ : ℕ) (L : ℕ → I) :
    Submodule k (StendhalAlgebra P Λ M ⧸ K) :=
  LinearMap.eqLocus (rightAct K hK (op (sumIdem P Λ {w | Reads pos n reds q₀ c₀ L w}))) 1

variable {K hK} {v : StendhalAlgebra P Λ M ⧸ K}

/-- Elements that agree below these triples agree on these classes. -/
theorem rightAct_congr (hv : v ∈ readState K hK pos n reds q₀ c₀ L) {a b : StendhalAlgebra P Λ M}
    (h : ∀ w, Reads pos n reds q₀ c₀ L w → e P Λ w * a = e P Λ w * b) :
    rightAct K hK (op a) v = rightAct K hK (op b) v := by
  have hv' : rightAct K hK (op (sumIdem P Λ {w | Reads pos n reds q₀ c₀ L w})) v = v := hv
  conv_lhs => rw [← hv']
  conv_rhs => rw [← hv']
  rw [← Module.End.mul_apply, ← map_mul, ← op_mul,
    sumIdem_mul_congr (A := {w | Reads pos n reds q₀ c₀ L w}) h, op_mul, map_mul,
    Module.End.mul_apply]

/-- Elements that carry these triples to triples of another kind. -/
theorem rightAct_mem_readState {pos' : ℕ → ℕ} {n' : ℕ} {reds' : Set ℕ} {q₀' c₀' : ℕ}
    (hv : v ∈ readState K hK pos n reds q₀ c₀ L) {a : StendhalAlgebra P Λ M}
    (h : ∀ w, Reads pos n reds q₀ c₀ L w →
      ∃ z w', Reads pos' n' reds' q₀' c₀' L' w' ∧ e P Λ w * a = z * e P Λ w') :
    rightAct K hK (op a) v ∈ readState K hK pos' n' reds' q₀' c₀' L' := by
  show rightAct K hK _ (rightAct K hK (op a) v) = rightAct K hK (op a) v
  rw [← Module.End.mul_apply, ← map_mul, ← op_mul]
  refine rightAct_congr hv fun w hw => ?_
  obtain ⟨z, w', hw', he⟩ := h w hw
  rw [← mul_assoc, he, mul_assoc, e_mul_sumIdem (show w' ∈ {w | Reads _ _ _ _ _ _ w} from hw')]

/-- The positions of a window: the crossings `lo, …, top - 1` are of neighbours, from `β`. -/
structure IsWindow (pos : ℕ → ℕ) (n : ℕ) (reds : Set ℕ) (q₀ β lo top : ℕ) : Prop where
  top_le : top ≤ n
  pos_eq : ∀ a, lo ≤ a → a < top → pos a = β + a ∧ pos (a + 1) = β + (a + 1)
  inj : ∀ c c', c ≤ n → c' ≤ n → pos c = pos c' → c = c'
  notMem : ∀ c ≤ n, pos c ∉ reds
  le_start : q₀ ≤ β + lo

/-- Exchanging two neighbours of a window. -/
theorem Reads.swap (hW : IsWindow pos n reds q₀ β lo top) {w : Triple M ℓ}
    (hw : Reads pos n reds q₀ c₀ L w) {a : ℕ} (ha : lo ≤ a) (ha' : a < top) :
    Reads pos n reds q₀ c₀ (L ∘ Equiv.swap a (a + 1)) (w.swap (β + a)) := by
  have htn := hW.top_le
  obtain ⟨p0, p1⟩ := hW.pos_eq a ha ha'
  have h0 : w.1[β + a]? = some (some (L a)) := p0 ▸ hw.1 a (by omega)
  have h1 : w.1[β + a + 1]? = some (some (L (a + 1))) := by
    have := hw.1 (a + 1) (by omega)
    rwa [p1, ← Nat.add_assoc] at this
  obtain ⟨hlo, hhi⟩ : (KLR.swapAt w.1 (β + a))[β + a]? = some (some (L (a + 1))) ∧
      (KLR.swapAt w.1 (β + a))[β + a + 1]? = some (some (L a)) := by
    rcases KLR.swapAt_getElem?_self w.1 (β + a) with ⟨g0, g1⟩ | ⟨-, g⟩
    · exact ⟨g0.trans h1, g1.trans h0⟩
    · rw [h1] at g; simp at g
  refine ⟨fun c hc => ?_, fun q hq => ?_, ?_⟩
  · show (KLR.swapAt w.1 (β + a))[pos c]? = _
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with e0 e1
    · rw [e0, p0, hlo]
    · rw [e1, p1, ← Nat.add_assoc, hhi]
    · rw [KLR.swapAt_getElem? _
        (fun e => e0 (hW.inj c a hc (by omega) (e.trans p0.symm)))
        (fun e => e1 (hW.inj c (a + 1) hc (by omega) (by rw [p1, e, Nat.add_assoc]))), hw.1 c hc]
  · show (KLR.swapAt w.1 (β + a))[q]? = _
    have n0 : q ≠ β + a := fun e => hW.notMem a (by omega) (by rw [p0, ← e]; exact hq)
    have n1 : q ≠ β + a + 1 := fun e =>
      hW.notMem (a + 1) (by omega) (by rw [p1, ← Nat.add_assoc, ← e]; exact hq)
    rw [KLR.swapAt_getElem? _ n0 n1, hw.2.1 q hq]
  · have hq : q₀ ≤ β + a := hW.le_start.trans (by omega)
    show redCount ((KLR.swapAt w.1 (β + a)).take q₀) = c₀
    rw [show (KLR.swapAt w.1 (β + a)).take q₀ = w.1.take q₀ from List.ext_getElem? fun r => by
      rcases lt_or_ge r q₀ with hr | hr
      · rw [List.getElem?_take_of_lt hr, List.getElem?_take_of_lt hr,
          KLR.swapAt_getElem? _ (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]]
    exact hw.2.2

/-- Two neighbours of a window split a triple. -/
theorem Reads.exists_split (hW : IsWindow pos n reds q₀ β lo top) {w : Triple M ℓ}
    (hw : Reads pos n reds q₀ c₀ L w) {a : ℕ} (ha : lo ≤ a) (ha' : a < top) :
    ∃ l₁ l₂, w.1 = l₁ ++ some (L a) :: some (L (a + 1)) :: l₂ ∧ β + a = l₁.length := by
  have htn := hW.top_le
  have h0 := (hW.pos_eq a ha ha').1 ▸ hw.1 a (by omega)
  have h1 := (hW.pos_eq a ha ha').2 ▸ hw.1 (a + 1) (by omega)
  obtain ⟨hl0, g0⟩ := List.getElem?_eq_some_iff.1 h0
  obtain ⟨hl1, g1⟩ := List.getElem?_eq_some_iff.1 h1
  simp only [← Nat.add_assoc] at hl1 g1
  refine ⟨w.1.take (β + a), w.1.drop (β + a + 2), ?_, by rw [List.length_take]; omega⟩
  rw [← g0, ← g1, ← List.drop_eq_getElem_cons hl1, ← List.drop_eq_getElem_cons hl0,
    List.take_append_drop]

variable (K hK) in
/-- The operators of the strands in the positions `pos c`, on the classes in `st` with the labels
at the bottom, the crossings in the positions `β + a`. -/
def windowOps (st : Submodule k (StendhalAlgebra P Λ M ⧸ K)) (pos : ℕ → ℕ) (n : ℕ)
    (reds : Set ℕ) (q₀ c₀ β : ℕ) : StrandOps I k (StendhalAlgebra P Λ M ⧸ K) where
  state L := readState K hK pos n reds q₀ c₀ L ⊓ st
  ev := (rightAct K hK).comp ((dotHom pos n).toOpposite fun f g => by
    show _ * _ = _ * _
    rw [← map_mul, mul_comm, map_mul])
  T a := rightAct K hK (op (tau P Λ M (β + a)))

/-- The action of a polynomial in the dots. -/
theorem windowOps_ev {st : Submodule k (StendhalAlgebra P Λ M ⧸ K)} (f : MvPolynomial ℕ k) :
    (windowOps K hK st pos n reds q₀ c₀ β).ev f = rightAct K hK (op (dotHom pos n f)) :=
  rfl

/-- The vertical strands pass the polynomials in the dots. -/
theorem e_mul_dotHom (w : Triple M ℓ) (f : MvPolynomial ℕ k) :
    e P Λ w * dotHom pos n f = dotHom pos n f * e P Λ w :=
  (commute_dotHom pos n (fun c _ => (StendhalAlgebra.x_mul_e P Λ (pos c) w).symm) f).eq

/-- Two forms of the value of a polynomial at two commuting elements. -/
theorem evalTwo_eq_evalPair {A : Type*} [Ring A] [Algebra k A] (p : MvPolynomial (Fin 2) k)
    (a b : A) : KLRAlgebra.evalTwo p 1 a b = KLR.evalPair p a b := by
  simp [KLRAlgebra.evalTwo, KLR.evalPair]

/-- Two forms of the correction of the braid relation. -/
theorem divDiff_eq_dividedDiff {A : Type*} [Ring A] [Algebra k A] (p : MvPolynomial (Fin 2) k)
    (a b c : A) : KLRAlgebra.divDiff p 1 a b c = KLR.dividedDiff p a b c := by
  simp [KLRAlgebra.divDiff, KLR.dividedDiff, Finset.sum_mul]

/-- The operators of a window satisfy the relations. -/
theorem isKLR_windowOps (hW : IsWindow pos n reds q₀ β lo top)
    {st : Submodule k (StendhalAlgebra P Λ M ⧸ K)}
    (hx : ∀ c ≤ n, ∀ v ∈ st, rightAct K hK (op (x P Λ M (pos c))) v ∈ st)
    (ht : ∀ a, lo ≤ a → a < top → ∀ v ∈ st, rightAct K hK (op (tau P Λ M (β + a))) v ∈ st) :
    (windowOps K hK st pos n reds q₀ c₀ β).IsKLR P.Q lo top := by
  classical
  have htn := hW.top_le
  have hX : ∀ c ≤ n, (windowOps K hK st pos n reds q₀ c₀ β).ev (MvPolynomial.X c) =
      rightAct K hK (op (x P Λ M (pos c))) := fun c hc => by rw [windowOps_ev, dotHom_X _ hc]
  have hmul : ∀ (a b : StendhalAlgebra P Λ M) (v : StendhalAlgebra P Λ M ⧸ K),
      rightAct K hK (op a) (rightAct K hK (op b) v) = rightAct K hK (op (b * a)) v :=
    fun a b v => by rw [op_mul, map_mul, Module.End.mul_apply]
  refine
    { ev_mem := ?_
      T_mem := ?_
      T_comm := ?_
      T_dot := ?_
      dot_T_eq := ?_
      dot_T_ne := ?_
      T_sq_eq := ?_
      T_sq_ne := ?_
      braid := ?_
      braid_corr := ?_ }
  · intro f L v hv
    refine Submodule.mem_inf.2 ⟨rightAct_mem_readState hv.1 fun w hw =>
      ⟨_, w, hw, e_mul_dotHom w f⟩, ?_⟩
    induction f using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ hv.2
    | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hp hq
    | mul_X p c hp =>
      rw [mul_comm, map_mul, Module.End.mul_apply]
      rcases le_or_gt c n with h | h
      · rw [hX c h]; exact hx c h _ hp
      · rw [windowOps_ev, dotHom_X_of_lt _ h, op_zero, map_zero]; exact Submodule.zero_mem _
  · intro a ha ha' L v hv
    exact Submodule.mem_inf.2 ⟨rightAct_mem_readState hv.1 fun w hw =>
      ⟨_, _, hw.swap hW ha ha', e_mul_tau _ _⟩, ht a ha ha' _ hv.2⟩
  · intro a b _ hab _
    exact (Commute.op (StendhalAlgebra.tau_mul_tau P Λ
      (show β + a + 1 < β + b by omega))).map (rightAct K hK)
  · intro a b ha ha' h1 h2
    rcases le_or_gt b n with hb | hb
    · rw [hX b hb]
      refine (Commute.op (StendhalAlgebra.tau_mul_x P Λ ?_ ?_)).map (rightAct K hK)
      · exact fun e => h1 (hW.inj b a hb (by omega) (e.trans (hW.pos_eq a ha ha').1.symm))
      · exact fun e => h2 (hW.inj b (a + 1) hb (by omega)
          (by rw [e, (hW.pos_eq a ha ha').2, Nat.add_assoc]))
    · rw [windowOps_ev, dotHom_X_of_lt _ hb, op_zero, map_zero]
      exact Commute.zero_right _
  all_goals intro a ha ha'
  all_goals
    obtain ⟨p0, p1⟩ := hW.pos_eq a ha (by omega)
    rw [← Nat.add_assoc] at p1
  · intro L hL v hv
    have key : ∀ w, Reads pos n reds q₀ c₀ L w →
        e P Λ w * (tau P Λ M (β + a) * x P Λ M (β + a) -
          x P Λ M (β + a + 1) * tau P Λ M (β + a)) = e P Λ w ∧
        e P Λ w * (x P Λ M (β + a) * tau P Λ M (β + a) -
          tau P Λ M (β + a) * x P Λ M (β + a + 1)) = e P Λ w := fun w hw => by
      obtain ⟨l₁, l₂, hsp, hlen⟩ := hw.exists_split hW ha ha'
      have hsw : w.swap (β + a) = w := Triple.ext (by
        rw [Triple.swap_val_append hsp hlen, hsp, hL])
      have c1 := StendhalAlgebra.tau_mul_x_left P Λ hsp hlen
      have c2 := StendhalAlgebra.x_mul_tau_left P Λ hsp hlen
      have et : ∀ b, e P Λ w * x P Λ M b = x P Λ M b * e P Λ w := fun b =>
        (StendhalAlgebra.x_mul_e P Λ b w).symm
      have ett : e P Λ w * tau P Λ M (β + a) = tau P Λ M (β + a) * e P Λ w := by
        rw [e_mul_tau, hsw]
      rw [if_pos ⟨by rw [hL], by simp⟩] at c1 c2
      constructor
      · conv_rhs => rw [← c1]
        simp only [mul_sub, sub_mul, ← mul_assoc, ett, et]
        simp only [mul_assoc, ett, et]
      · conv_rhs => rw [← c2]
        simp only [mul_sub, sub_mul, ← mul_assoc, ett, et]
        simp only [mul_assoc, ett, et]
    rw [hX a (by omega), hX (a + 1) (by omega), p0, p1]
    simp only [windowOps, hmul]
    constructor
    · rw [← sub_eq_iff_eq_add', ← LinearMap.sub_apply, ← map_sub, ← op_sub]
      refine (rightAct_congr hv.1 (b := 1) fun w hw => ?_).trans (by simp)
      rw [(key w hw).1, mul_one]
    · rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, ← LinearMap.sub_apply, ← map_sub, ← op_sub]
      refine Eq.trans (by simp) (rightAct_congr hv.1 (a := 1) fun w hw => ?_)
      rw [(key w hw).2, mul_one]
  · intro L hL v hv
    have key : ∀ w, Reads pos n reds q₀ c₀ L w →
        e P Λ w * (tau P Λ M (β + a) * x P Λ M (β + a) -
          x P Λ M (β + a + 1) * tau P Λ M (β + a)) = 0 ∧
        e P Λ w * (x P Λ M (β + a) * tau P Λ M (β + a) -
          tau P Λ M (β + a) * x P Λ M (β + a + 1)) = 0 := fun w hw => by
      obtain ⟨l₁, l₂, hsp, hlen⟩ := (hw.swap hW ha ha').exists_split hW ha ha'
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hsp
      have c1 := StendhalAlgebra.tau_mul_x_left P Λ hsp hlen
      have c2 := StendhalAlgebra.x_mul_tau_left P Λ hsp hlen
      have et : ∀ b u, e P Λ u * x P Λ M b = x P Λ M b * e P Λ u := fun b u =>
        (StendhalAlgebra.x_mul_e P Λ b u).symm
      have hn : ¬((some (L (a + 1)) : Option I) = some (L a) ∧ some (L (a + 1)) ≠ none) :=
        fun hh => hL (Option.some_injective _ hh.1).symm
      rw [if_neg hn] at c1 c2
      constructor
      · rw [← c1]
        simp only [mul_sub, sub_mul, ← mul_assoc, e_mul_tau, et]
        simp only [mul_assoc, e_mul_tau, et]
      · rw [← c2]
        simp only [mul_sub, sub_mul, ← mul_assoc, e_mul_tau, et]
        simp only [mul_assoc, e_mul_tau, et]
    rw [hX a (by omega), hX (a + 1) (by omega), p0, p1]
    simp only [windowOps, hmul]
    constructor
    · rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← op_sub]
      exact (rightAct_congr hv.1 (b := 0) fun w hw => by rw [(key w hw).1, mul_zero]).trans
        (by simp)
    · rw [eq_comm, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← op_sub]
      exact (rightAct_congr hv.1 (b := 0) fun w hw => by rw [(key w hw).2, mul_zero]).trans
        (by simp)
  · intro L hL v hv
    simp only [windowOps, hmul]
    refine (rightAct_congr hv.1 (b := 0) fun w hw => ?_).trans (by simp)
    obtain ⟨l₁, l₂, hsp, hlen⟩ := hw.exists_split hW ha ha'
    rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_tau, Triple.swap_swap, ← mul_assoc,
      StendhalAlgebra.tau_sq_black P Λ hsp hlen, hL, P.Q_self, KLR.evalPair_zero, zero_mul,
      mul_zero]
  · intro L hL v hv
    simp only [windowOps, hmul, AlgHom.comp_apply]
    refine rightAct_congr hv.1 fun w hw => ?_
    obtain ⟨l₁, l₂, hsp, hlen⟩ := hw.exists_split hW ha ha'
    rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_tau, Triple.swap_swap, ← mul_assoc,
      StendhalAlgebra.tau_sq_black P Λ hsp hlen, e_mul_dotHom, KLRAlgebra.map_evalTwo, map_one,
      dotHom_X _ (by omega), dotHom_X _ (by omega), p0, p1, evalTwo_eq_evalPair]
  all_goals
    have hba : ∀ L (w : Triple M ℓ), Reads pos n reds q₀ c₀ L w →
        ∃ l₁ l₂ w', w'.1 = l₁ ++ some (L (a + 2)) :: some (L (a + 1)) :: some (L a) :: l₂ ∧
          β + a = l₁.length ∧ (L a = L (a + 2) → w' = w) ∧
          e P Λ w * (tau P Λ M (β + a) * tau P Λ M (β + a + 1) * tau P Λ M (β + a) -
              tau P Λ M (β + a + 1) * tau P Λ M (β + a) * tau P Λ M (β + a + 1)) =
            (tau P Λ M (β + a) * tau P Λ M (β + a + 1) * tau P Λ M (β + a) -
              tau P Λ M (β + a + 1) * tau P Λ M (β + a) * tau P Λ M (β + a + 1)) * e P Λ w' := by
      intro L w hw
      obtain ⟨l₁, l₂, hsp, hlen⟩ := hw.exists_split hW ha (by omega)
      have h2 := hw.1 (a + 2) (by omega)
      rw [(hW.pos_eq (a + 1) (by omega) ha').2, show β + (a + 1 + 1) = β + a + 2 by omega, hsp,
        hlen] at h2
      obtain ⟨l₂, rfl⟩ : ∃ l₃, l₂ = some (L (a + 2)) :: l₃ := by
        rcases l₂ with _ | ⟨o, l₃⟩
        · simp at h2
        · exact ⟨l₃, by simp at h2; rw [h2]⟩
      set q := β + a with hq
      refine ⟨l₁, l₂, ((w.swap q).swap (q + 1)).swap q, ?_, hlen, fun h02 => Triple.ext ?_, ?_⟩
      · refine Triple.swap_val_append (q := some (L (a + 2))) (p := some (L (a + 1))) ?_ hlen
        have := Triple.swap_val_append (w := w.swap q) (l₁ := l₁ ++ [some (L (a + 1))])
          (l₂ := l₂) (p := some (L a)) (q := some (L (a + 2))) (a := q + 1)
          (by rw [Triple.swap_val_append hsp hlen]; simp) (by simp [hlen])
        rw [this]; simp
      · rw [hsp]
        refine (Triple.swap_val_append (q := some (L (a + 2))) (p := some (L (a + 1))) ?_
          hlen).trans (by rw [h02])
        have := Triple.swap_val_append (w := w.swap q) (l₁ := l₁ ++ [some (L (a + 1))])
          (l₂ := l₂) (p := some (L a)) (q := some (L (a + 2))) (a := q + 1)
          (by rw [Triple.swap_val_append hsp hlen]; simp) (by simp [hlen])
        rw [this]; simp [h02]
      · have e3 : ((w.swap (q + 1)).swap q).swap (q + 1) = ((w.swap q).swap (q + 1)).swap q := by
          refine Triple.ext ?_
          have s1 : (w.swap q).1 = _ := Triple.swap_val_append hsp hlen
          have s2 := Triple.swap_val_append (w := w.swap q) (l₁ := l₁ ++ [some (L (a + 1))])
            (l₂ := l₂) (p := some (L a)) (q := some (L (a + 2))) (a := q + 1)
            (by rw [s1]; simp) (by simp [hlen])
          have s3 := Triple.swap_val_append (w := (w.swap q).swap (q + 1)) (l₁ := l₁)
            (l₂ := some (L a) :: l₂) (p := some (L (a + 1))) (q := some (L (a + 2))) (a := q)
            (by rw [s2]; simp) hlen
          have t1 := Triple.swap_val_append (w := w) (l₁ := l₁ ++ [some (L a)])
            (l₂ := l₂) (p := some (L (a + 1))) (q := some (L (a + 2))) (a := q + 1)
            (by rw [hsp]; simp) (by simp [hlen])
          have t2 := Triple.swap_val_append (w := w.swap (q + 1)) (l₁ := l₁)
            (l₂ := some (L (a + 1)) :: l₂) (p := some (L a)) (q := some (L (a + 2))) (a := q)
            (by rw [t1]; simp) hlen
          rw [s3, Triple.swap_val_append (l₁ := l₁ ++ [some (L (a + 2))]) (l₂ := l₂)
            (p := some (L a)) (q := some (L (a + 1))) (a := q + 1) (by rw [t2]; simp)
            (by simp [hlen])]
          simp
        simp only [mul_sub, sub_mul, ← mul_assoc, e_mul_tau]
        simp only [mul_assoc, e_mul_tau, e3]
  · intro L hb v hv
    simp only [windowOps, hmul, ← Nat.add_assoc]
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← op_sub]
    refine (rightAct_congr hv.1 (b := 0) fun w hw => ?_).trans (by simp)
    obtain ⟨l₁, l₂, w', hsp, hlen, -, he⟩ := hba L w hw
    rw [he, StendhalAlgebra.braid_black P Λ hsp hlen, mul_zero]
    split_ifs with h20
    · have h01 : L a = L (a + 1) := by_contra fun h01 => hb ⟨h20.symm, h01⟩
      rw [h20, ← h01, P.Q_self, KLR.dividedDiff_zero, zero_mul]
    · rfl
  · intro L h02 h01 v hv
    simp only [windowOps, hmul, ← Nat.add_assoc, AlgHom.comp_apply]
    rw [← sub_eq_iff_eq_add', ← LinearMap.sub_apply, ← map_sub, ← op_sub]
    refine rightAct_congr hv.1 fun w hw => ?_
    obtain ⟨l₁, l₂, w', hsp, hlen, hw', he⟩ := hba L w hw
    rw [he, StendhalAlgebra.braid_black P Λ hsp hlen, if_pos h02.symm, hw' h02,
      e_mul_dotHom, KLRAlgebra.map_divDiff, map_one, dotHom_X _ (by omega), dotHom_X _ (by omega),
      dotHom_X _ (by omega), p0, p1, (hW.pos_eq (a + 1) (by omega) ha').2,
      show β + (a + 1 + 1) = β + a + 2 by omega, divDiff_eq_dividedDiff, h02]

end FloerLinks.Webster.Stendhal

end
