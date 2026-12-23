import Canon.Lemmas.ComplementaryLemmas.OrthogonalPairing.GradedModule

/-!
# Symmetry of the pairing of homotopy groups

Let two bimorphisms `b : (X, Y) → Z` and `c : (Y, X) → Z` of orthogonal spectra agree up to the
order of the coordinates: `b(x, y) = c(y, x)` up to the exchange of the two blocks. Then the
pairings `π_kX × π_lY → π_{k+l}Z` and `π_lY × π_kX → π_{l+k}Z` agree up to the sign `(-1)ᵏˡ`.

## Main results

* `ComplementaryLemmas.OrthogonalPairing.mk_homotopyPairing_comm`: the symmetry of the pairing.
* `ComplementaryLemmas.OrthogonalPairing.mk_pairing_comm`: the images of the homotopy groups under two
  commuting maps of ring spectra commute up to sign.
* `ComplementaryLemmas.OrthogonalPairing.mk_pairing_comm_of_odd`: they commute if the first ring spectrum
  has no homotopy groups of odd degree.
-/

open CategoryTheory OrthogonalSpectrum FurtherNotions FurtherNotions.StableSign
open FurtherTheory FurtherTheory.StableConjugation
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.OrthogonalPairing

variable {X Y Z : OrthogonalSpectrum.{0}} {d e n m : ℕ} {k l : ℤ}

/-- The exchange of the first `a` and the last `b` of `a + b` coordinates. -/
def blockExchange (a b : ℕ) : Equiv.Perm (Fin (a + b)) :=
  finAddFlip.trans (finCongr (Nat.add_comm b a))

/-- The exchange of blocks of `a` and `b` coordinates has the sign `(-1)ᵃᵇ`. -/
theorem sign_blockExchange (a b : ℕ) :
    (blockExchange a b).sign = ((a * b : ℕ) : ℤ).negOnePow :=
  (TopologicalWedge.sign_finAddFlip a b).trans (zpow_natCast _ _).symm

/-- The products of two loops in the two orders, for bimorphisms that agree up to the order of the
coordinates. -/
theorem naiveClass_pairLoop_comm (b : Bimorphism X Y Z) (c : Bimorphism Y X Z)
    (h : ∀ n m k (h : n + m = k) (h' : m + n = k) x y,
      b.map n m k h x y = Z.act k (blockSwap n m k h) (c.map m n k h' y x))
    (hd : ((d + e : ℕ) : ℤ) = k + (n + m : ℕ)) (hn : (-k).toNat + 2 ≤ n + m)
    (p : GenLoop (Fin d) (X.X n) (X.base n)) (q : GenLoop (Fin e) (Y.X m) (Y.base m)) :
    Z.naiveClass k hd hn ⟦pairLoop b p q⟧ = ((n * m + d * e : ℕ) : ℤ).negOnePow •
      Z.naiveClass k (by omega) (by omega) ⟦pairLoop c q p⟧ := by
  let C := blockSwap n m (n + m) rfl
  let r : GenLoop (Fin (d + e)) (Z.X (n + m)) (Z.base (n + m)) :=
    ⟨⟨fun t => Z.act (n + m) C⁻¹ (pairLoop b p q t), (Z.continuous_act _).comp
      (continuous_const.prodMk (pairLoop b p q).1.continuous)⟩,
      fun t ht => (congrArg (Z.act _ C⁻¹) ((pairLoop b p q).2 t ht)).trans (Z.act_base _ _)⟩
  let r' : GenLoop (Fin (d + e)) (Z.X (n + m)) (Z.base (n + m)) :=
    ⟨⟨fun t => r (t ∘ blockExchange d e), r.1.continuous.comp (continuous_pi fun i =>
      continuous_apply (blockExchange d e i))⟩, fun t ⟨i, hi⟩ =>
        r.2 _ ⟨(blockExchange d e).symm i, by simpa using hi⟩⟩
  have hr (t) : r t = c.map m n (n + m) (Nat.add_comm m n) (q fun j => t (Fin.natAdd d j))
      (p fun i => t (Fin.castAdd e i)) := by
    refine (congrArg (Z.act _ C⁻¹) (h n m _ rfl (Nat.add_comm m n) _ _)).trans ?_
    rw [← Z.act_mul, inv_mul_cancel, Z.act_one]
  have h1 := naiveClass_act_perm Z k hd hn (blockExchange n m) C rfl r (pairLoop b p q) fun t => by
    change _ = Z.act _ C (Z.act _ C⁻¹ _)
    rw [← Z.act_mul, mul_inv_cancel, Z.act_one]
  have h2 := naiveClass_comp_perm Z k hd hn (blockExchange d e) r r' fun _ => rfl
  have h3 : Z.naiveClass k hd hn ⟦r'⟧ =
      Z.naiveClass k (by omega) (by omega) ⟦pairLoop c q p⟧ := by
    refine naiveClass_congr (Nat.add_comm d e) (Nat.add_comm n m) r' _ fun t => ?_
    refine (heq_of_eq ((hr _).trans ?_)).trans
      (map_heq c (Nat.add_comm n m) (Nat.add_comm m n) rfl _ _)
    exact congrArg₂ (c.map m n (n + m) _)
      (congrArg q (funext fun j => congrArg t (finAddFlip_apply_natAdd j d)))
      (congrArg p (funext fun i => congrArg t (finAddFlip_apply_castAdd i e)))
  rw [h1, ← h3, h2, sign_blockExchange, sign_blockExchange, smul_smul, ← Int.negOnePow_add]
  refine congrArg (· • _) ((Int.negOnePow_eq_iff _ _).2 ⟨-(d * e), ?_⟩)
  push_cast
  ring

/-- **Symmetry of the pairing of homotopy groups.** For bimorphisms with `b(x, y) = c(y, x)`, up to
the exchange of the two blocks of coordinates, the pairings agree up to the sign `(-1)ᵏˡ`. -/
theorem mk_homotopyPairing_comm (b : Bimorphism X Y Z) (c : Bimorphism Y X Z)
    (h : ∀ n m k (h : n + m = k) (h' : m + n = k) x y,
      b.map n m k h x y = Z.act k (blockSwap n m k h) (c.map m n k h' y x))
    (x : X.naiveHomotopyGroup k) (y : Y.naiveHomotopyGroup l) :
    GradedMonoid.mk (A := fun k => Z.naiveHomotopyGroup k) (k + l) (homotopyPairing b k l x y) =
      GradedMonoid.mk (l + k) ((k * l).negOnePow • homotopyPairing c l k y x) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
  rw [homotopyPairing_naiveClass, homotopyPairing_naiveClass, naiveClass_pairLoop_comm b c h,
    smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  refine (mk_naiveClass (add_comm k l) _ _ _ _).trans
    (congrArg (fun u : ℤˣ => GradedMonoid.mk (l + k) (u • _)) ?_)
  refine (Int.negOnePow_eq_iff _ _).2 ⟨n * l + n * m, ?_⟩
  push_cast
  rw [hd, he]
  ring

/-- The images of the homotopy groups under two maps `f` and `g` of ring spectra commute up to the
sign `(-1)ᵏˡ`, if `f` and `g` commute: `f(x)g(y) = g(y)f(x)`, up to the exchange of the two blocks
of coordinates. -/
theorem mk_pairing_comm {E Y R : OrthogonalRing} (f : E ⟶ R) (g : Y ⟶ R)
    (h : ∀ n m k (h : n + m = k) (h' : m + n = k) x y, R.μ n m k h (f.f n x) (g.f m y) =
      R.act k (blockSwap n m k h) (R.μ m n k h' (g.f m y) (f.f n x)))
    (x : HomotopyPiece E k) (y : HomotopyPiece Y l) :
    GradedMonoid.mk (A := HomotopyPiece R) (k + l)
        (HomotopyPiece.pairing R k l (naiveMap f.toHom k x) (naiveMap g.toHom l y)) =
      GradedMonoid.mk (l + k) ((k * l).negOnePow •
        HomotopyPiece.pairing R l k (naiveMap g.toHom l y) (naiveMap f.toHom k x)) := by
  rw [← homotopyPairing_productPairing, ← homotopyPairing_productPairing]
  exact mk_homotopyPairing_comm (productPairing f g) (productPairing g f) h x y

/-- If `E` has no homotopy groups of odd degree, then for commuting maps `f : E → R` and `g : Y → R`
of ring spectra the images of the homotopy groups commute without a sign. -/
theorem mk_pairing_comm_of_odd {E Y R : OrthogonalRing} (f : E ⟶ R) (g : Y ⟶ R)
    (h : ∀ n m k (h : n + m = k) (h' : m + n = k) x y, R.μ n m k h (f.f n x) (g.f m y) =
      R.act k (blockSwap n m k h) (R.μ m n k h' (g.f m y) (f.f n x)))
    (hE : ∀ k, Odd k → Subsingleton (HomotopyPiece E k)) (x : HomotopyPiece E k)
    (y : HomotopyPiece Y l) :
    GradedMonoid.mk (A := HomotopyPiece R) (k + l)
        (HomotopyPiece.pairing R k l (naiveMap f.toHom k x) (naiveMap g.toHom l y)) =
      GradedMonoid.mk (l + k)
        (HomotopyPiece.pairing R l k (naiveMap g.toHom l y) (naiveMap f.toHom k x)) := by
  rw [mk_pairing_comm f g h]
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even _ (hk.mul_right l), one_smul]
  · have := hE k hk
    have h0 : naiveMap f.toHom k x = 0 :=
      (congrArg (naiveMap f.toHom k) (Subsingleton.elim x 0)).trans (map_zero _)
    have h1 : HomotopyPiece.pairing R l k (naiveMap g.toHom l y) (naiveMap f.toHom k x) = 0 :=
      (congrArg _ h0).trans (map_zero _)
    rw [h1, smul_zero]

end ComplementaryLemmas.OrthogonalPairing
