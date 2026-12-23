import Canon.Lemmas.BMW.Basic

/-!
# The tower of Birman–Murakami–Wenzl algebras

`BMWAlgebraB.incl` is the standard map `BMW_m → BMW_n` for `m ≤ n`, which sends each generator to
the generator with the same index.  It is given by the universal property of the presentation,
`BMWAlgebraB.lift` in `Canon.Lemmas.BMW.Basic`.
-/

namespace BMWAlgebraB

variable {R : Type*} [CommRing R] (a z : Rˣ) {n : ℕ}

/-- The standard map from the Birman–Murakami–Wenzl algebra on `m` strands to the one on
`n ≥ m` strands: the algebra map sending each generator `g i` to the generator `g i` and each
`e i` to `e i`, with the same index.

See more: goodman-hauschild-affine-bmw p.16
See more: goodman-hauschild-affine-bmw p.15
See more: goodman-hauschild-affine-bmw p.16
Convention: plus form `g + g⁻¹ = z (1 + e)` with units `a`, `z` (`BMWAlgebraB`); over a ring with `j * j = -1` it is the source's minus form for `λ = -j * a`, `-j * z` as `z`, `δ = -delta a z`, generators `j • g i`, `-e i`; any `m ≤ n` is allowed (the source's `ι`: `n = m + 1`), also `m ≤ 1` (scalars). -/
def incl {m n : ℕ} (h : m ≤ n) : BMWAlgebraB R a z m →ₐ[R] BMWAlgebraB R a z n :=
  lift a z (fun i => g a z (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (fun i => e a z (Fin.castLE (Nat.sub_le_sub_right h 1) i))
    (fun _ => skein a z _) (fun _ _ hij => g_braid a z _ _ hij)
    (fun _ _ hij => g_comm a z _ _ hij) (fun _ _ hij => e_e_e a z _ _ hij)
    (fun _ _ hij => g_g_e a z _ _ hij) (fun _ _ hij => e_g_g a z _ _ hij)
    (fun _ => g_mul_e a z _) (fun _ => e_mul_g a z _) (fun _ _ hij => e_g_e a z _ _ hij)

end BMWAlgebraB
