import Canon.Lemmas.BMW.MinusTower

/-!
# The last strand of the Birman–Wenzl–Murakami algebras `BWMAlgebra`

Relations between the generators of two neighbouring indices that follow from the defining ones,
and the decomposition of the algebra on `n + 2` strands along its last strand.

## Main definitions

* `BWMAlgebra.ι`: the standard map from the algebra on `n` strands to the one on `n + 1` strands.
* `BWMAlgebra.gLast`, `BWMAlgebra.gLastInv`, `BWMAlgebra.eLast`: the last crossing generator of
  the algebra on `n + 2` strands, its inverse and the last cup over a cap.
* `BWMAlgebra.lastSpan`: the span of the products `u * c * v`, where `u` and `v` come from the
  algebra on `n + 1` strands and `c` is `1`, the last crossing generator or the last cup over a
  cap.

## Main results

* `BWMAlgebra.g_mul_e_mul_g_of_dist` and the lemmas around it: words in the generators of two
  neighbouring indices, rewritten with the generator of the larger index in the middle.
* `BWMAlgebra.mem_lastSpan`: the span is the whole algebra on `n + 2` strands;
  `BWMAlgebra.induction_last` is the induction principle that follows.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

section Neighbours

variable {n : ℕ} (i j : Fin (n - 1)) (h : Nat.dist i.val j.val = 1)
include h

/-- The braid relation for two neighbouring indices, in either order. -/
theorem g_mul_g_mul_g_of_dist :
    (g lam δ z i : BWMAlgebra R lam δ z n) * g lam δ z j * g lam δ z i =
      g lam δ z j * g lam δ z i * g lam δ z j := by
  rcases le_total i.val j.val with hij | hij
  · exact (relations lam δ z).braid i j (by rw [Nat.dist_eq_sub_of_le hij] at h; omega)
  · exact ((relations lam δ z).braid j i
      (by rw [Nat.dist_eq_sub_of_le_right hij] at h; omega)).symm

/-- For neighbours, `g j * e i * e j = (g i)⁻¹ * e j`. -/
theorem g_mul_e_mul_e_of_dist :
    (g lam δ z j : BWMAlgebra R lam δ z n) * e lam δ z i * e lam δ z j =
      ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) * e lam δ z j := by
  have h1 := (relations lam δ z).g_g_e i j h
  have h2 := (relations lam δ z).e_e_e j i (by rwa [Nat.dist_comm])
  rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, h1, h2]

/-- For neighbours, `e j * e i * g j = e j * (g i)⁻¹`. -/
theorem e_mul_e_mul_g_of_dist :
    e lam δ z j * e lam δ z i * (g lam δ z j : BWMAlgebra R lam δ z n) =
      e lam δ z j * ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) := by
  have h1 := (relations lam δ z).e_g_g i j h
  have h2 := (relations lam δ z).e_e_e j i (by rwa [Nat.dist_comm])
  rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, ← mul_assoc (e lam δ z i), h1,
    ← mul_assoc, h2]

/-- For neighbours, `g j * e i * g j = (g i)⁻¹ * e j * (g i)⁻¹`. -/
theorem g_mul_e_mul_g_of_dist :
    (g lam δ z j : BWMAlgebra R lam δ z n) * e lam δ z i * g lam δ z j =
      ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) * e lam δ z j *
        ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) := by
  have h1 := (relations lam δ z).g_g_e i j h
  have h3 : (g lam δ z j : BWMAlgebra R lam δ z n) * e lam δ z i =
      ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) * (e lam δ z j * e lam δ z i) := by
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, h1]
  rw [h3, mul_assoc, e_mul_e_mul_g_of_dist lam δ z i j h, mul_assoc]

/-- For neighbours, `g j * g i * (g j)⁻¹ = (g i)⁻¹ * g j * g i`. -/
theorem g_mul_g_mul_inv_of_dist :
    (g lam δ z j : BWMAlgebra R lam δ z n) * g lam δ z i *
        ((g lam δ z j)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) =
      ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) * g lam δ z j * g lam δ z i := by
  rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, Units.eq_inv_mul_iff_mul_eq,
    ← mul_assoc, ← mul_assoc, g_mul_g_mul_g_of_dist lam δ z i j h]

/-- For neighbours, `(g j)⁻¹ * g i * g j = g i * g j * (g i)⁻¹`. -/
theorem inv_mul_g_mul_g_of_dist :
    (((g lam δ z j)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n) * g lam δ z i *
        g lam δ z j =
      g lam δ z i * g lam δ z j * ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) := by
  rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, Units.inv_mul_eq_iff_eq_mul,
    ← mul_assoc, ← mul_assoc, g_mul_g_mul_g_of_dist lam δ z i j h]

/-- For neighbours, `e i * (g j)⁻¹ = e i * e j * g i`. -/
theorem e_mul_inv_of_dist :
    e lam δ z i * (((g lam δ z j)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n) =
      e lam δ z i * e lam δ z j * g lam δ z i := by
  have h1 := (relations lam δ z).e_g_g j i (by rwa [Nat.dist_comm])
  have h2 := (relations lam δ z).e_e_e i j h
  rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, ← mul_assoc (e lam δ z j), h1,
    ← mul_assoc, h2]

/-- For neighbours, `(g j)⁻¹ * e i = g i * e j * e i`. -/
theorem inv_mul_e_of_dist :
    (((g lam δ z j)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n) * e lam δ z i =
      g lam δ z i * e lam δ z j * e lam δ z i := by
  have h1 := (relations lam δ z).g_g_e j i (by rwa [Nat.dist_comm])
  have h2 := (relations lam δ z).e_e_e i j h
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, h1, h2]

/-- For neighbours, `g j * e i * (g j)⁻¹ = (g i)⁻¹ * e j * g i`. -/
theorem g_mul_e_mul_inv_of_dist :
    (g lam δ z j : BWMAlgebra R lam δ z n) * e lam δ z i *
        ((g lam δ z j)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) =
      ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) * e lam δ z j * g lam δ z i := by
  have h1 := (relations lam δ z).g_g_e i j h
  have h2 := (relations lam δ z).e_e_e j i (by rwa [Nat.dist_comm])
  have h3 : (g lam δ z j : BWMAlgebra R lam δ z n) * e lam δ z i =
      ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) * (e lam δ z j * e lam δ z i) := by
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, h1]
  rw [h3, mul_assoc, mul_assoc, e_mul_inv_of_dist lam δ z i j h, ← mul_assoc (e lam δ z j),
    ← mul_assoc (e lam δ z j), h2, mul_assoc]

/-- For neighbours, `(g j)⁻¹ * e i * g j = g i * e j * (g i)⁻¹`. -/
theorem inv_mul_e_mul_g_of_dist :
    (((g lam δ z j)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n) * e lam δ z i *
        g lam δ z j =
      g lam δ z i * e lam δ z j * ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) := by
  have h1 := (relations lam δ z).e_g_g i j h
  have h2 := (relations lam δ z).e_e_e j i (by rwa [Nat.dist_comm])
  have h3 : e lam δ z i * (g lam δ z j : BWMAlgebra R lam δ z n) =
      e lam δ z i * e lam δ z j * ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) := by
    rw [Units.eq_mul_inv_iff_mul_eq, h1]
  rw [inv_mul_e_of_dist lam δ z i j h, mul_assoc, h3, ← mul_assoc, ← mul_assoc,
    mul_assoc (g lam δ z i : BWMAlgebra R lam δ z n), mul_assoc
      (g lam δ z i : BWMAlgebra R lam δ z n), h2]

/-- For neighbours, `e j` is the conjugate of `e i` by `g i * g j`. -/
theorem e_eq_conj_of_dist :
    e lam δ z j = (g lam δ z i : BWMAlgebra R lam δ z n) * g lam δ z j * e lam δ z i *
      ((g lam δ z j)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) *
        ((g lam δ z i)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) := by
  have h1 := (relations lam δ z).g_g_e i j h
  have h2 := (relations lam δ z).e_g_g j i (by rwa [Nat.dist_comm])
  rw [h1, ← h2, Units.mul_inv_cancel_right, Units.mul_inv_cancel_right]

end Neighbours

section LastStrand

/-- The standard maps of the tower compose. -/
theorem incl_incl {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : BWMAlgebra R lam δ z l) :
    incl lam δ z h₂ (incl lam δ z h₁ x) = incl lam δ z (h₁.trans h₂) x := by
  have h : (incl lam δ z h₂).comp (incl lam δ z h₁) = incl lam δ z (h₁.trans h₂) :=
    algHom_ext
      (fun i => by rw [AlgHom.comp_apply, incl_g, incl_g, incl_g]; rfl)
      (fun i => by rw [AlgHom.comp_apply, incl_e, incl_e, incl_e]; rfl)
  exact DFunLike.congr_fun h x

variable {lam δ z} in
/-- The standard map from the algebra on `n` strands to the algebra on `n + 1` strands. -/
abbrev ι {n : ℕ} : BWMAlgebra R lam δ z n →ₐ[R] BWMAlgebra R lam δ z (n + 1) :=
  incl lam δ z (Nat.le_succ n)

/-- The last crossing generator of the algebra on `n + 2` strands, as an element. -/
abbrev gLast (n : ℕ) : BWMAlgebra R lam δ z (n + 2) :=
  ((g lam δ z (Fin.last n) : (BWMAlgebra R lam δ z (n + 2))ˣ) : BWMAlgebra R lam δ z (n + 2))

/-- The inverse of the last crossing generator of the algebra on `n + 2` strands. -/
abbrev gLastInv (n : ℕ) : BWMAlgebra R lam δ z (n + 2) :=
  (((g lam δ z (Fin.last n))⁻¹ : (BWMAlgebra R lam δ z (n + 2))ˣ) : BWMAlgebra R lam δ z (n + 2))

/-- The last cup over a cap of the algebra on `n + 2` strands. -/
abbrev eLast (n : ℕ) : BWMAlgebra R lam δ z (n + 2) :=
  e lam δ z (Fin.last n)

/-- The image of the algebra on `n` strands in the algebra on `n + 2` strands commutes with the
last crossing generator and with the last cup over a cap. -/
theorem commute_incl_last (n : ℕ) (x : BWMAlgebra R lam δ z n) :
    Commute (incl lam δ z (Nat.le_add_right n 2) x) (gLast lam δ z n) ∧
      Commute (incl lam δ z (Nat.le_add_right n 2) x) (eLast lam δ z n) := by
  have hi : ∀ i : Fin (n - 1),
      (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i).val + 2 ≤
        (Fin.last n : Fin (n + 2 - 1)).val := by
    intro i
    have := i.2
    simp only [Fin.val_castLE, Fin.val_last]
    omega
  have hd : ∀ i : Fin (n - 1),
      2 ≤ Nat.dist (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i).val
        (Fin.last n : Fin (n + 2 - 1)).val := by
    intro i
    rw [Nat.dist_eq_sub_of_le (by have := hi i; omega)]
    have := hi i
    omega
  have hr := relations lam δ z (R := R) (n := n + 2)
  induction x using induction with
  | halg r =>
    rw [AlgHom.commutes]
    exact ⟨Algebra.commute_algebraMap_left r _, Algebra.commute_algebraMap_left r _⟩
  | hg i =>
    rw [incl_g]
    exact ⟨hr.g_comm _ _ (hi i), hr.g_e_comm _ _ (hd i)⟩
  | hginv i =>
    rw [incl_g_inv]
    have h1 : Commute ((g lam δ z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i) :
        (BWMAlgebra R lam δ z (n + 2))ˣ) : BWMAlgebra R lam δ z (n + 2)) (gLast lam δ z n) :=
      hr.g_comm _ _ (hi i)
    have h2 : Commute ((g lam δ z (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n 2) 1) i) :
        (BWMAlgebra R lam δ z (n + 2))ˣ) : BWMAlgebra R lam δ z (n + 2)) (eLast lam δ z n) :=
      hr.g_e_comm _ _ (hd i)
    exact ⟨h1.units_inv_left, h2.units_inv_left⟩
  | he i =>
    rw [incl_e]
    exact ⟨(hr.g_e_comm _ _ (by rw [Nat.dist_comm]; exact hd i)).symm, hr.e_comm _ _ (hi i)⟩
  | hadd x y hx hy =>
    rw [map_add]
    exact ⟨hx.1.add_left hy.1, hx.2.add_left hy.2⟩
  | hmul x y hx hy =>
    rw [map_mul]
    exact ⟨hx.1.mul_left hy.1, hx.2.mul_left hy.2⟩

/-- The image of the algebra on `n` strands commutes with the last crossing generator on
`n + 2` strands. -/
theorem incl_incl_mul_gLast (n : ℕ) (x : BWMAlgebra R lam δ z n) :
    ι (ι x) * gLast lam δ z n = gLast lam δ z n * ι (ι x) := by
  rw [incl_incl]
  exact (commute_incl_last lam δ z n x).1.eq

/-- The image of the algebra on `n` strands commutes with the inverse of the last crossing
generator on `n + 2` strands. -/
theorem incl_incl_mul_gLastInv (n : ℕ) (x : BWMAlgebra R lam δ z n) :
    ι (ι x) * gLastInv lam δ z n = gLastInv lam δ z n * ι (ι x) := by
  rw [incl_incl]
  exact (commute_incl_last lam δ z n x).1.units_inv_right.eq

/-- The image of the algebra on `n` strands commutes with the last cup over a cap on `n + 2`
strands. -/
theorem incl_incl_mul_eLast (n : ℕ) (x : BWMAlgebra R lam δ z n) :
    ι (ι x) * eLast lam δ z n = eLast lam δ z n * ι (ι x) := by
  rw [incl_incl]
  exact (commute_incl_last lam δ z n x).2.eq

/-- The inverse of the last crossing generator, by the skein relation. -/
theorem gLastInv_eq (n : ℕ) :
    gLastInv lam δ z n = gLast lam δ z n - z • (eLast lam δ z n - 1) :=
  g_inv_eq lam δ z _

/-- The inverse of the last crossing generator untwists the last cup over a cap by `λ`. -/
theorem gLastInv_mul_eLast (n : ℕ) :
    gLastInv lam δ z n * eLast lam δ z n = (lam : R) • eLast lam δ z n := by
  rw [Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, (relations lam δ z).g_mul_e, smul_smul,
    Units.mul_inv, one_smul]

/-- The square of the inverse of the last crossing generator, in terms of `1` and the last two
generators. -/
theorem gLastInv_mul_gLastInv (n : ℕ) :
    gLastInv lam δ z n * gLastInv lam δ z n =
      (1 + z * z) • (1 : BWMAlgebra R lam δ z (n + 2)) + z • gLast lam δ z n -
        (z * lam + z * z) • eLast lam δ z n := by
  have h1 : gLastInv lam δ z n * gLastInv lam δ z n =
      gLastInv lam δ z n * (gLast lam δ z n - z • (eLast lam δ z n - 1)) := by
    rw [← gLastInv_eq]
  rw [h1, mul_sub, mul_smul_comm, mul_sub, mul_one, Units.inv_mul, gLastInv_mul_eLast,
    gLastInv_eq]
  module

/-- The last index on `n + 3` strands and the image of the last index on `n + 2` strands are
neighbours. -/
theorem dist_castLE_last (n : ℕ) :
    Nat.dist (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1 + 1)) 1)
      (Fin.last n : Fin (n + 1 + 1 - 1))).val (Fin.last (n + 1) : Fin (n + 1 + 2 - 1)).val = 1 := by
  simp only [Fin.val_castLE, Fin.val_last]
  rw [Nat.dist_eq_sub_of_le (Nat.le_succ n)]
  omega

section LastTwo

variable (n : ℕ)

/-- The braid relation between the last two crossing generators. -/
theorem gLast_mul_incl_gLast_mul_gLast :
    gLast lam δ z (n + 1) * ι (gLast lam δ z n) * gLast lam δ z (n + 1) =
      ι (gLast lam δ z n) * gLast lam δ z (n + 1) * ι (gLast lam δ z n) := by
  simpa only [incl_g] using g_mul_g_mul_g_of_dist lam δ z _ _
    ((Nat.dist_comm _ _).trans (dist_castLE_last n))

/-- `g' * g * e' = e * e'` for the last two indices, `g'`, `e'` the last generators. -/
theorem gLast_mul_incl_gLast_mul_eLast :
    gLast lam δ z (n + 1) * ι (gLast lam δ z n) * eLast lam δ z (n + 1) =
      ι (eLast lam δ z n) * eLast lam δ z (n + 1) := by
  simpa only [incl_g, incl_e] using (relations lam δ z).g_g_e _ _
    ((Nat.dist_comm _ _).trans (dist_castLE_last n))

/-- `e' * g * g' = e' * e` for the last two indices, `g'`, `e'` the last generators. -/
theorem eLast_mul_incl_gLast_mul_gLast :
    eLast lam δ z (n + 1) * ι (gLast lam δ z n) * gLast lam δ z (n + 1) =
      eLast lam δ z (n + 1) * ι (eLast lam δ z n) := by
  simpa only [incl_g, incl_e] using (relations lam δ z).e_g_g _ _
    ((Nat.dist_comm _ _).trans (dist_castLE_last n))

/-- `e' * g * e' = λ e'` for the last two indices, `e'` the last generator. -/
theorem eLast_mul_incl_gLast_mul_eLast :
    eLast lam δ z (n + 1) * ι (gLast lam δ z n) * eLast lam δ z (n + 1) =
      (lam : R) • eLast lam δ z (n + 1) := by
  simpa only [incl_g] using (relations lam δ z).e_g_e _ _
    ((Nat.dist_comm _ _).trans (dist_castLE_last n))

/-- `g' * e * g' = g⁻¹ * e' * g⁻¹` for the last two indices, `g'`, `e'` the last generators. -/
theorem gLast_mul_incl_eLast_mul_gLast :
    gLast lam δ z (n + 1) * ι (eLast lam δ z n) * gLast lam δ z (n + 1) =
      ι (gLastInv lam δ z n) * eLast lam δ z (n + 1) * ι (gLastInv lam δ z n) := by
  simpa only [incl_g_inv, incl_e] using g_mul_e_mul_g_of_dist lam δ z _ _ (dist_castLE_last n)

/-- `g' * e * e' = g⁻¹ * e'` for the last two indices, `g'`, `e'` the last generators. -/
theorem gLast_mul_incl_eLast_mul_eLast :
    gLast lam δ z (n + 1) * ι (eLast lam δ z n) * eLast lam δ z (n + 1) =
      ι (gLastInv lam δ z n) * eLast lam δ z (n + 1) := by
  simpa only [incl_g_inv, incl_e] using g_mul_e_mul_e_of_dist lam δ z _ _ (dist_castLE_last n)

/-- `e' * e * g' = e' * g⁻¹` for the last two indices, `g'`, `e'` the last generators. -/
theorem eLast_mul_incl_eLast_mul_gLast :
    eLast lam δ z (n + 1) * ι (eLast lam δ z n) * gLast lam δ z (n + 1) =
      eLast lam δ z (n + 1) * ι (gLastInv lam δ z n) := by
  simpa only [incl_g_inv, incl_e] using e_mul_e_mul_g_of_dist lam δ z _ _ (dist_castLE_last n)

/-- `e' * e * e' = e'` for the last two indices, `e'` the last generator. -/
theorem eLast_mul_incl_eLast_mul_eLast :
    eLast lam δ z (n + 1) * ι (eLast lam δ z n) * eLast lam δ z (n + 1) =
      eLast lam δ z (n + 1) := by
  simpa only [incl_e] using (relations lam δ z).e_e_e _ _
    ((Nat.dist_comm _ _).trans (dist_castLE_last n))

/-- `g' * g * g'⁻¹ = g⁻¹ * g' * g` for the last two indices, `g'` the last generator. -/
theorem gLast_mul_incl_gLast_mul_gLastInv :
    gLast lam δ z (n + 1) * ι (gLast lam δ z n) * gLastInv lam δ z (n + 1) =
      ι (gLastInv lam δ z n) * gLast lam δ z (n + 1) * ι (gLast lam δ z n) := by
  simpa only [incl_g, incl_g_inv] using
    g_mul_g_mul_inv_of_dist lam δ z _ _ (dist_castLE_last n)

/-- `g' * e * g'⁻¹ = g⁻¹ * e' * g` for the last two indices, `g'`, `e'` the last generators. -/
theorem gLast_mul_incl_eLast_mul_gLastInv :
    gLast lam δ z (n + 1) * ι (eLast lam δ z n) * gLastInv lam δ z (n + 1) =
      ι (gLastInv lam δ z n) * eLast lam δ z (n + 1) * ι (gLast lam δ z n) := by
  simpa only [incl_g, incl_g_inv, incl_e] using
    g_mul_e_mul_inv_of_dist lam δ z _ _ (dist_castLE_last n)

/-- `g'⁻¹ * g * g' = g * g' * g⁻¹` for the last two indices, `g'` the last generator. -/
theorem gLastInv_mul_incl_gLast_mul_gLast :
    gLastInv lam δ z (n + 1) * ι (gLast lam δ z n) * gLast lam δ z (n + 1) =
      ι (gLast lam δ z n) * gLast lam δ z (n + 1) * ι (gLastInv lam δ z n) := by
  simpa only [incl_g, incl_g_inv] using
    inv_mul_g_mul_g_of_dist lam δ z _ _ (dist_castLE_last n)

/-- `g'⁻¹ * e * g' = g * e' * g⁻¹` for the last two indices, `g'`, `e'` the last generators. -/
theorem gLastInv_mul_incl_eLast_mul_gLast :
    gLastInv lam δ z (n + 1) * ι (eLast lam δ z n) * gLast lam δ z (n + 1) =
      ι (gLast lam δ z n) * eLast lam δ z (n + 1) * ι (gLastInv lam δ z n) := by
  simpa only [incl_g, incl_g_inv, incl_e] using
    inv_mul_e_mul_g_of_dist lam δ z _ _ (dist_castLE_last n)

/-- The last cup over a cap is the conjugate of the one before it by the product of the last two
crossing generators. -/
theorem eLast_eq_conj :
    eLast lam δ z (n + 1) = ι (gLast lam δ z n) * gLast lam δ z (n + 1) * ι (eLast lam δ z n) *
      gLastInv lam δ z (n + 1) * ι (gLastInv lam δ z n) := by
  simpa only [incl_g, incl_g_inv, incl_e] using
    e_eq_conj_of_dist lam δ z _ _ (dist_castLE_last n)

end LastTwo

section Span

/-- The submodule of the algebra on `n + 2` strands spanned by the products `u * c * v`, where
`u` and `v` come from the algebra on `n + 1` strands and `c` is `1`, the last crossing generator
or the last cup over a cap. -/
def lastSpan (n : ℕ) : Submodule R (BWMAlgebra R lam δ z (n + 2)) :=
  Submodule.span R {x | ∃ (u v : BWMAlgebra R lam δ z (n + 1)) (c : BWMAlgebra R lam δ z (n + 2)),
    (c = 1 ∨ c = gLast lam δ z n ∨ c = eLast lam δ z n) ∧ x = ι u * c * ι v}

variable {lam δ z}

/-- A product `u * c * v` of the spanning set lies in the span. -/
theorem mul_mul_mem_lastSpan {n : ℕ} (u v : BWMAlgebra R lam δ z (n + 1))
    {c : BWMAlgebra R lam δ z (n + 2)}
    (hc : c = 1 ∨ c = gLast lam δ z n ∨ c = eLast lam δ z n) :
    ι u * c * ι v ∈ lastSpan lam δ z n :=
  Submodule.subset_span ⟨u, v, c, hc, rfl⟩

/-- The element `1` and the last two generators lie in the span. -/
theorem mem_lastSpan_of_mid {n : ℕ} {c : BWMAlgebra R lam δ z (n + 2)}
    (hc : c = 1 ∨ c = gLast lam δ z n ∨ c = eLast lam δ z n) : c ∈ lastSpan lam δ z n := by
  have h := mul_mul_mem_lastSpan (1 : BWMAlgebra R lam δ z (n + 1)) 1 hc
  rwa [map_one, one_mul, mul_one] at h

/-- The span is stable under left multiplication by the image of the algebra on `n + 1`
strands. -/
theorem incl_mul_mem_lastSpan {n : ℕ} (w : BWMAlgebra R lam δ z (n + 1))
    {s : BWMAlgebra R lam δ z (n + 2)} (hs : s ∈ lastSpan lam δ z n) :
    ι w * s ∈ lastSpan lam δ z n := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, c, hc, rfl⟩ := hx
    rw [← mul_assoc, ← mul_assoc, ← map_mul]
    exact mul_mul_mem_lastSpan _ _ hc
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- The span is stable under right multiplication by the image of the algebra on `n + 1`
strands. -/
theorem mul_incl_mem_lastSpan {n : ℕ} (w : BWMAlgebra R lam δ z (n + 1))
    {s : BWMAlgebra R lam δ z (n + 2)} (hs : s ∈ lastSpan lam δ z n) :
    s * ι w ∈ lastSpan lam δ z n := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, c, hc, rfl⟩ := hx
    rw [mul_assoc, ← map_mul]
    exact mul_mul_mem_lastSpan _ _ hc
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- A product of two of the last generators is a combination of `1` and the last generators. -/
theorem last_mul_last_mem {n : ℕ} {X Y : BWMAlgebra R lam δ z (n + 2)}
    (hX : X = gLast lam δ z n ∨ X = eLast lam δ z n)
    (hY : Y = gLast lam δ z n ∨ Y = eLast lam δ z n) : X * Y ∈ lastSpan lam δ z n := by
  have h1 : (1 : BWMAlgebra R lam δ z (n + 2)) ∈ lastSpan lam δ z n :=
    mem_lastSpan_of_mid (Or.inl rfl)
  have hg : gLast lam δ z n ∈ lastSpan lam δ z n := mem_lastSpan_of_mid (Or.inr (Or.inl rfl))
  have he : eLast lam δ z n ∈ lastSpan lam δ z n := mem_lastSpan_of_mid (Or.inr (Or.inr rfl))
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · rw [gLast, g_mul_g]
    exact add_mem (sub_mem h1 (Submodule.smul_mem _ _ hg)) (Submodule.smul_mem _ _ he)
  · rw [gLast, eLast, (relations lam δ z).g_mul_e]
    exact Submodule.smul_mem _ _ he
  · rw [gLast, eLast, (relations lam δ z).e_mul_g]
    exact Submodule.smul_mem _ _ he
  · rw [eLast, (relations lam δ z).e_mul_e]
    exact Submodule.smul_mem _ _ he

/-- Between two of the last generators on `n + 3` strands, the image of `1` or of a last
generator on `n + 2` strands can be removed, by the relations between neighbours. -/
theorem last_mul_incl_mid_mul_last_mem {n : ℕ} {c : BWMAlgebra R lam δ z (n + 2)}
    (hc : c = 1 ∨ c = gLast lam δ z n ∨ c = eLast lam δ z n)
    {X Y : BWMAlgebra R lam δ z (n + 1 + 2)}
    (hX : X = gLast lam δ z (n + 1) ∨ X = eLast lam δ z (n + 1))
    (hY : Y = gLast lam δ z (n + 1) ∨ Y = eLast lam δ z (n + 1)) :
    X * ι c * Y ∈ lastSpan lam δ z (n + 1) := by
  have hL : eLast lam δ z (n + 1) ∈ lastSpan lam δ z (n + 1) :=
    mem_lastSpan_of_mid (Or.inr (Or.inr rfl))
  rcases hc with rfl | rfl | rfl
  · rw [map_one, mul_one]
    exact last_mul_last_mem hX hY
  · rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · rw [gLast_mul_incl_gLast_mul_gLast]
      exact mul_mul_mem_lastSpan _ _ (Or.inr (Or.inl rfl))
    · rw [gLast_mul_incl_gLast_mul_eLast]
      exact incl_mul_mem_lastSpan _ hL
    · rw [eLast_mul_incl_gLast_mul_gLast]
      exact mul_incl_mem_lastSpan _ hL
    · rw [eLast_mul_incl_gLast_mul_eLast]
      exact Submodule.smul_mem _ _ hL
  · rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · rw [gLast_mul_incl_eLast_mul_gLast]
      exact mul_mul_mem_lastSpan _ _ (Or.inr (Or.inr rfl))
    · rw [gLast_mul_incl_eLast_mul_eLast]
      exact incl_mul_mem_lastSpan _ hL
    · rw [eLast_mul_incl_eLast_mul_gLast]
      exact mul_incl_mem_lastSpan _ hL
    · rw [eLast_mul_incl_eLast_mul_eLast]
      exact hL

/-- Two elements `X`, `Y` of the algebra on `n + 3` strands that commute with the image of the
algebra on `n + 1` strands pass through the outer factors of a product `u * c * v` whose outer
factors come from there: `X * (u * c * v) * Y = u * (X * c * Y) * v`. -/
theorem mul_incl_mul_mul {n : ℕ} {X Y : BWMAlgebra R lam δ z (n + 1 + 2)}
    (hX : ∀ p : BWMAlgebra R lam δ z (n + 1), ι (ι p) * X = X * ι (ι p))
    (hY : ∀ p : BWMAlgebra R lam δ z (n + 1), ι (ι p) * Y = Y * ι (ι p))
    (u v : BWMAlgebra R lam δ z (n + 1)) (c : BWMAlgebra R lam δ z (n + 2)) :
    X * ι (ι u * c * ι v) * Y = ι (ι u) * (X * ι c * Y) * ι (ι v) := by
  rw [map_mul, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc X, ← hX, hY]
  simp only [mul_assoc]

/-- Between two of the last generators on `n + 3` strands, the image of an element that lies
in the span on `n + 2` strands can be moved out. -/
theorem last_mul_incl_mul_last_mem_of_mem {n : ℕ} {u : BWMAlgebra R lam δ z (n + 2)}
    (hu : u ∈ lastSpan lam δ z n) {X Y : BWMAlgebra R lam δ z (n + 1 + 2)}
    (hX : X = gLast lam δ z (n + 1) ∨ X = eLast lam δ z (n + 1))
    (hY : Y = gLast lam δ z (n + 1) ∨ Y = eLast lam δ z (n + 1)) :
    X * ι u * Y ∈ lastSpan lam δ z (n + 1) := by
  have hcomm : ∀ W : BWMAlgebra R lam δ z (n + 1 + 2),
      (W = gLast lam δ z (n + 1) ∨ W = eLast lam δ z (n + 1)) →
        ∀ p : BWMAlgebra R lam δ z (n + 1), ι (ι p) * W = W * ι (ι p) := by
    intro W hW p
    rcases hW with rfl | rfl
    · exact incl_incl_mul_gLast lam δ z (n + 1) p
    · exact incl_incl_mul_eLast lam δ z (n + 1) p
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, c, hc, rfl⟩ := hx
    rw [mul_incl_mul_mul (hcomm X hX) (hcomm Y hY)]
    exact mul_incl_mem_lastSpan _
      (incl_mul_mem_lastSpan _ (last_mul_incl_mid_mul_last_mem hc hX hY))
  | zero => rw [map_zero, mul_zero, zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, mul_add, add_mul]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

/-- Between two of the last generators on two strands, a scalar can be moved out. -/
theorem last_mul_incl_mul_last_mem_zero (u : BWMAlgebra R lam δ z (0 + 1))
    {X Y : BWMAlgebra R lam δ z (0 + 2)}
    (hX : X = gLast lam δ z 0 ∨ X = eLast lam δ z 0)
    (hY : Y = gLast lam δ z 0 ∨ Y = eLast lam δ z 0) :
    X * ι u * Y ∈ lastSpan lam δ z 0 := by
  obtain ⟨r, rfl⟩ := algebraMap_surjective_of_le_one lam δ z (le_refl 1) u
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  exact Submodule.smul_mem _ r (last_mul_last_mem hX hY)

/-- If the images of the algebra on `n + 1` strands can be moved out from between two of the last
generators, then the span is the whole algebra on `n + 2` strands. -/
theorem mem_lastSpan_of_forall {n : ℕ}
    (F : ∀ (u : BWMAlgebra R lam δ z (n + 1)) (X Y : BWMAlgebra R lam δ z (n + 2)),
      (X = gLast lam δ z n ∨ X = eLast lam δ z n) → (Y = gLast lam δ z n ∨ Y = eLast lam δ z n) →
        X * ι u * Y ∈ lastSpan lam δ z n)
    (x : BWMAlgebra R lam δ z (n + 2)) : x ∈ lastSpan lam δ z n := by
  have h1 : (1 : BWMAlgebra R lam δ z (n + 2)) ∈ lastSpan lam δ z n :=
    mem_lastSpan_of_mid (Or.inl rfl)
  -- left multiplication by one of the last generators preserves the span
  have hlast : ∀ X : BWMAlgebra R lam δ z (n + 2),
      (X = gLast lam δ z n ∨ X = eLast lam δ z n) →
      ∀ s ∈ lastSpan lam δ z n, X * s ∈ lastSpan lam δ z n := by
    intro X hX s hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, v, c, hc, rfl⟩ := hy
      rcases hc with rfl | hc
      · have h := mul_mul_mem_lastSpan (1 : BWMAlgebra R lam δ z (n + 1)) (u * v)
          (c := X) (Or.inr hX)
        rw [map_one, one_mul, map_mul] at h
        rwa [mul_one]
      · rw [← mul_assoc, ← mul_assoc]
        exact mul_incl_mem_lastSpan _ (F u X c hX hc)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y y' _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  -- every generator on `n + 2` strands is a last generator or comes from `n + 1` strands
  have hgen : ∀ i : Fin (n + 2 - 1), i = Fin.last n ∨
      ∃ j : Fin (n + 1 - 1), i = Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1)) 1) j := by
    intro i
    rcases Nat.lt_or_ge i.val n with h | h
    · exact Or.inr ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · refine Or.inl (Fin.ext ?_)
      have := i.2
      simp only [Fin.val_last]
      omega
  have hg : ∀ i : Fin (n + 2 - 1), ∀ s ∈ lastSpan lam δ z n,
      (g lam δ z i : BWMAlgebra R lam δ z (n + 2)) * s ∈ lastSpan lam δ z n := by
    intro i s hs
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact hlast _ (Or.inl rfl) s hs
    · rw [← incl_g lam δ z (Nat.le_succ (n + 1)) j]
      exact incl_mul_mem_lastSpan _ hs
  have he : ∀ i : Fin (n + 2 - 1), ∀ s ∈ lastSpan lam δ z n,
      (e lam δ z i : BWMAlgebra R lam δ z (n + 2)) * s ∈ lastSpan lam δ z n := by
    intro i s hs
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact hlast _ (Or.inr rfl) s hs
    · rw [← incl_e lam δ z (Nat.le_succ (n + 1)) j]
      exact incl_mul_mem_lastSpan _ hs
  have key : ∀ s ∈ lastSpan lam δ z n, x * s ∈ lastSpan lam δ z n := by
    induction x using induction with
    | halg r =>
      intro s hs
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hs
    | hg i => exact hg i
    | hginv i =>
      intro s hs
      rw [g_inv_eq, sub_mul, smul_mul_assoc, sub_mul, one_mul]
      exact sub_mem (hg i s hs) (Submodule.smul_mem _ _ (sub_mem (he i s hs) hs))
    | he i => exact he i
    | hadd x y hx hy =>
      intro s hs
      rw [add_mul]
      exact add_mem (hx s hs) (hy s hs)
    | hmul x y hx hy =>
      intro s hs
      rw [mul_assoc]
      exact hx _ (hy s hs)
  have := key 1 h1
  rwa [mul_one] at this

variable (lam δ z)

/-- Every element of the algebra on `n + 2` strands is a combination of products `u * c * v`,
where `u` and `v` come from the algebra on `n + 1` strands and `c` is `1`, the last crossing
generator or the last cup over a cap. -/
theorem mem_lastSpan (n : ℕ) (x : BWMAlgebra R lam δ z (n + 2)) : x ∈ lastSpan lam δ z n := by
  induction n with
  | zero =>
    exact mem_lastSpan_of_forall (fun u X Y hX hY => last_mul_incl_mul_last_mem_zero u hX hY) x
  | succ n ih =>
    exact mem_lastSpan_of_forall
      (fun u X Y hX hY => last_mul_incl_mul_last_mem_of_mem (ih u) hX hY) x

/-- Induction along the last strand: a property of the elements of the algebra on `n + 2`
strands that holds for the products `u * c * v`, with `u` and `v` from the algebra on `n + 1`
strands and `c` one of `1`, the last crossing generator and the last cup over a cap, and is
preserved by sums and scalar multiples, holds for every element. -/
theorem induction_last {n : ℕ} {C : BWMAlgebra R lam δ z (n + 2) → Prop}
    (hone : ∀ u v : BWMAlgebra R lam δ z (n + 1), C (ι u * ι v))
    (hg : ∀ u v : BWMAlgebra R lam δ z (n + 1), C (ι u * gLast lam δ z n * ι v))
    (he : ∀ u v : BWMAlgebra R lam δ z (n + 1), C (ι u * eLast lam δ z n * ι v))
    (hadd : ∀ x y, C x → C y → C (x + y)) (hsmul : ∀ (r : R) x, C x → C (r • x))
    (x : BWMAlgebra R lam δ z (n + 2)) : C x := by
  have hx := mem_lastSpan lam δ z n x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, v, c, hc | hc | hc, rfl⟩ := hy
    · rw [hc, mul_one]
      exact hone u v
    · rw [hc]
      exact hg u v
    · rw [hc]
      exact he u v
  | zero =>
    have h := hsmul 0 _ (hone 1 1)
    rwa [zero_smul] at h
  | add y y' _ _ hy hy' => exact hadd _ _ hy hy'
  | smul r y _ hy => exact hsmul r _ hy

end Span

end LastStrand

end BWMAlgebra
