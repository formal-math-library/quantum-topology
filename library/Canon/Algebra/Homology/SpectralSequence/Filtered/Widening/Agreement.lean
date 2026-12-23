import Canon.Algebra.Homology.SpectralSequence.Filtered

open CategoryTheory

open scoped DirectSum

universe u

noncomputable section

namespace ChainComplex.Filtration

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)

/-- The standard `D¹_{p,q} = H_{p+q}(F_pA)`: the homology of the subcomplex `F_pA` in total
degree `p + q`, as defined by May–Ponto.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 483.
See more: May, A primer on spectral sequences, §3, after (3.1). -/
abbrev printedD (p q : ℤ) : ModuleCat.{u} R :=
  (F.subcomplex p).homology (p + q)

/-- The standard `E¹_{p,q} = H_{p+q}(E⁰_pA)`: the homology of `E⁰_pA = F_pA/F_{p-1}A` in total
degree `p + q`, as defined by May–Ponto.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 483.
See more: May, A primer on spectral sequences, §3, after (3.1). -/
abbrev printedE (p q : ℤ) : ModuleCat.{u} R :=
  (F.gr p).homology (p + q)

/-- The short exact sequence `0 → F_{p-1}A → F_pA → E⁰_pA → 0` of chain complexes
(inclusion `i`, quotient map `j`), whose long exact homology sequence gives `i_*`, `j_*`, `k_*`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 483.
See more: May, A primer on spectral sequences, (3.1). -/
theorem printed_shortExact (p : ℤ) : (F.shortComplex p).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
        ((Submodule.range_inclusion _ _ (F.mono (by omega : p - 1 ≤ p) n)).trans
          (Submodule.ker_mkQ _).symm)
      mono_f := (ModuleCat.mono_iff_injective _).2
        (Submodule.inclusion_injective (F.mono (by omega : p - 1 ≤ p) n))
      epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }

/-- The standard `i_* : H_n(F_{p-1}A) → H_n(F_pA)`, induced by the inclusion; in the bigrading
it goes from `D¹_{p-1,q+1}` to `D¹_{p,q}` (`n = p + q`). This is the first of May–Ponto's
maps `i_*`, `j_*`, `k_*` of the long exact homology sequence.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 483.
See more: May, A primer on spectral sequences, §3, after (3.1). -/
def printedI (p n : ℤ) : (F.subcomplex (p - 1)).homology n ⟶ (F.subcomplex p).homology n :=
  HomologicalComplex.homologyMap (F.incl (by omega : p - 1 ≤ p)) n

/-- The map `j_* : H_n(F_pA) → H_n(E⁰_pA)`, induced by the quotient map; in the bigrading
it goes from `D¹_{p,q}` to `E¹_{p,q}` (`n = p + q`). This is the second of May–Ponto's
maps `i_*`, `j_*`, `k_*` of the long exact homology sequence.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 483.
See more: May, A primer on spectral sequences, §3, after (3.1). -/
def printedJ (p n : ℤ) : (F.subcomplex p).homology n ⟶ (F.gr p).homology n :=
  HomologicalComplex.homologyMap (F.π p) n

/-- The map `k_* : H_n(E⁰_pA) → H_{n-1}(F_{p-1}A)`, the connecting map of the long exact
sequence (Mathlib's `ShortComplex.ShortExact.δ`, with no sign); in the bigrading it goes from
`E¹_{p,q}` to `D¹_{p-1,q}` (`n = p + q`). This is the third of May–Ponto's maps `i_*`,
`j_*`, `k_*`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 483.
See more: May, A primer on spectral sequences, §3, after (3.1). -/
def printedK (p n : ℤ) : (F.gr p).homology n ⟶ (F.subcomplex (p - 1)).homology (n - 1) :=
  (F.printed_shortExact p).δ n (n - 1) (Int.sub_add_cancel n 1)

/-- The summand `D_{p,q}` of the standard bigrading is the printed `D¹_{p,q} = H_{p+q}(F_pA)`:
the inclusion of the summand at `(p, p + q)` is a linear isomorphism onto `D_{p,q}`. -/
def standardBigradingEquivD (p q : ℤ) :
    F.printedD p q ≃ₗ[R] F.standardBigrading.gradeD (p, q) :=
  LinearEquiv.ofInjective (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, p + q))
    (DirectSum.of_injective (β := fun z : ℤ × ℤ => ((F.subcomplex z.1).homology z.2 : Type u))
      (p, p + q))

/-- The summand `E_{p,q}` of the standard bigrading is the printed `E¹_{p,q} = H_{p+q}(E⁰_pA)`:
the inclusion of the summand at `(p, p + q)` is a linear isomorphism onto `E_{p,q}`. -/
def standardBigradingEquivE (p q : ℤ) :
    F.printedE p q ≃ₗ[R] F.standardBigrading.gradeE (p, q) :=
  LinearEquiv.ofInjective (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, p + q))
    (DirectSum.of_injective (β := fun z : ℤ × ℤ => ((F.gr z.1).homology z.2 : Type u))
      (p, p + q))

/-- The isomorphism `D¹_{p,q} ≅ D_{p,q}` is the inclusion of the summand at `(p, p + q)`. -/
theorem standardBigradingEquivD_apply (p q : ℤ) (x : F.printedD p q) :
    (F.standardBigradingEquivD p q x : F.exactCouple.D) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u))
        (p, p + q) x :=
  rfl

/-- The isomorphism `E¹_{p,q} ≅ E_{p,q}` is the inclusion of the summand at `(p, p + q)`. -/
theorem standardBigradingEquivE_apply (p q : ℤ) (x : F.printedE p q) :
    (F.standardBigradingEquivE p q x : F.exactCouple.E) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, p + q) x :=
  rfl

/-- `i` is the printed `i_*` on summands: it sends `x ∈ H_n(F_{p-1}A)` at `(p-1, n)` to
`i_*x ∈ H_n(F_pA)` at `(p, n)`. -/
theorem exactCouple_i_eq_printedI (p n : ℤ) (x : (F.subcomplex (p - 1)).homology n) :
    F.exactCouple.i.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p - 1, n) x) =
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, n)
      ((F.printedI p n).hom x) := by
  erw [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.lequivCongrLeft_lof (R := R)
      (M := fun z : ℤ × ℤ => ((F.subcomplex z.1).homology z.2 : Type u))
      (e := ⟨fun x => (x.1 + 1, x.2), fun x => (x.1 - 1, x.2),
        fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
        fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩)
      (k := (p, n)) rfl x x rfl,
    DirectSum.lmap_lof]
  rfl

/-- `j` is the printed `j_*` on summands: it sends `x ∈ H_n(F_pA)` at `(p, n)` to
`j_*x ∈ H_n(E⁰_pA)` at `(p, n)`. -/
theorem exactCouple_j_eq_printedJ (p n : ℤ) (x : (F.subcomplex p).homology n) :
    F.exactCouple.j.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, n) x) =
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, n)
      ((F.printedJ p n).hom x) :=
  DirectSum.lmap_lof _ _ _

/-- `k` is the printed `k_*` on summands: it sends `x ∈ H_n(E⁰_pA)` at `(p, n)` to the
connecting image `k_*x = δx ∈ H_{n-1}(F_{p-1}A)` at `(p-1, n-1)`, with no sign. -/
theorem exactCouple_k_eq_printedK (p n : ℤ) (x : (F.gr p).homology n) :
    F.exactCouple.k.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, n) x) =
    DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u))
      (p - 1, n - 1) ((F.printedK p n).hom x) := by
  erw [ModuleCat.hom_ofHom, LinearMap.comp_apply, DirectSum.lmap_lof, LinearEquiv.coe_coe,
    DirectSum.lequivCongrLeft_symm_lof]
  rfl

/-- The exact couple of a filtered complex, read in the standard bigrading, is the printed
`⟨D¹, E¹; i_*, j_*, k_*⟩`: for all `p`, `q`, `D_{p,q}` and `E_{p,q}` are the summands
`D¹_{p,q} = H_{p+q}(F_pA)` and `E¹_{p,q} = H_{p+q}(E⁰_pA)` at `(p, n) = (p, p + q)` (through
the isomorphisms `standardBigradingEquivD`, `standardBigradingEquivE`), `i`, `j`, `k` have
bidegrees `(1, -1)`, `(0, 0)`, `(-1, 0)`, and on summands they are `i_*`, `j_*` and the unsigned
connecting map `k_*`. -/
theorem standardBigrading_eq_printed (p q : ℤ) :
    (∀ x : F.printedD p q, (F.standardBigradingEquivD p q x : F.exactCouple.D) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u))
        (p, p + q) x) ∧
    (∀ x : F.printedE p q, (F.standardBigradingEquivE p q x : F.exactCouple.E) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, p + q) x) ∧
    (F.standardBigrading.gradeD (p, q)).map F.exactCouple.i.hom ≤
      F.standardBigrading.gradeD ((p, q) + (1, -1)) ∧
    (F.standardBigrading.gradeD (p, q)).map F.exactCouple.j.hom ≤
      F.standardBigrading.gradeE ((p, q) + (0, 0)) ∧
    (F.standardBigrading.gradeE (p, q)).map F.exactCouple.k.hom ≤
      F.standardBigrading.gradeD ((p, q) + (-1, 0)) ∧
    (∀ x : (F.subcomplex (p - 1)).homology (p + q), F.exactCouple.i.hom (DirectSum.lof R
      (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p - 1, p + q) x) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u))
        (p, p + q) ((F.printedI p (p + q)).hom x)) ∧
    (∀ x : F.printedD p q, F.exactCouple.j.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.subcomplex z.1).homology z.2 : Type u)) (p, p + q) x) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, p + q)
        ((F.printedJ p (p + q)).hom x)) ∧
    (∀ x : F.printedE p q, F.exactCouple.k.hom (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((F.gr z.1).homology z.2 : Type u)) (p, p + q) x) =
      DirectSum.lof R (ℤ × ℤ) (fun z => ((F.subcomplex z.1).homology z.2 : Type u))
        (p - 1, p + q - 1) ((F.printedK p (p + q)).hom x)) :=
  ⟨F.standardBigradingEquivD_apply p q, F.standardBigradingEquivE_apply p q,
    F.standardBigrading.map_i (p, q), F.standardBigrading.map_j (p, q),
    F.standardBigrading.map_k (p, q), F.exactCouple_i_eq_printedI p (p + q),
    F.exactCouple_j_eq_printedJ p (p + q), F.exactCouple_k_eq_printedK p (p + q)⟩

end ChainComplex.Filtration
