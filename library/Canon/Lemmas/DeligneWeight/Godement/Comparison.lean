/-
Singular cohomology and Godement's resolution of the constants.
-/
import Canon.Lemmas.DeligneWeight.Algebra.ExactRows
import Canon.Lemmas.DeligneWeight.Godement.Singular

/-!
# Singular cohomology as the cohomology of the constant presheaf

Let `S` be the complex of the presheaves of singular cochains of a space.  Over each open set `W`
the complex `RΓ(W, S)` of the sections of the Godement resolutions has the singular cohomology of
`W`, and also the cohomology of the sections of the Godement resolution of the constant presheaf.

## Main definitions

* `ComparisonTheorems.DeligneWeight.SectionsOver A W`: the complex `RΓ(W, A)`, with the differential
  `ComparisonTheorems.DeligneWeight.sectionsD`.

## Main results

* `ComparisonTheorems.DeligneWeight.exists_eq_germs_add_sectionsD`,
  `ComparisonTheorems.DeligneWeight.mem_singularCoboundaries_of_sectionsD`: the singular cochains of `W`
  compute the cohomology of `RΓ(W, S)`.
* `ComparisonTheorems.DeligneWeight.exists_eq_constantGerms_add_sectionsD`,
  `ComparisonTheorems.DeligneWeight.exists_godementCoboundary_eq_of_sectionsD`: so does the resolution of
  the constants.
-/

open AlgebraicTopology CategoryTheory FarTopology.CochainSheaf Opposite TopologicalSpace

noncomputable section

namespace ComparisonTheorems.DeligneWeight

variable {X : TopCat.{0}} {A : ℕ → RationalPresheaf X} (d : ∀ q, A q ⟶ A (q + 1)) (W : Opens X)

/-- The families with one section over `W` of each Godement resolution, that is the complex
`RΓ(W, A)`. -/
abbrev SectionsOver (A : ℕ → RationalPresheaf X) (W : Opens X) : Type :=
  ∀ b q : ℕ, (godement (A q) (b + 1)).obj (op W)

variable (A) in
/-- The part of the differential of `RΓ(W, A)` that comes from the resolutions. -/
def rowD (b q : ℕ) :
    (godement (A q) (b + 1)).obj (op W) →+ (godement (A q) (b + 2)).obj (op W) :=
  ((-1 : ℚ) ^ q • ((godementCoboundary (A q) (b + 1)).app (op W)).hom).toAddMonoidHom

/-- The part of the differential of `RΓ(W, A)` that comes from the coefficients. -/
def columnD (b q : ℕ) :
    (godement (A q) (b + 1)).obj (op W) →+ (godement (A (q + 1)) (b + 1)).obj (op W) :=
  ((godementMap (d q) (b + 1)).app (op W)).hom.toAddMonoidHom

/-- The differential of `RΓ(W, A)`. -/
def sectionsD : SectionsOver A W →+ SectionsOver A W :=
  totalD (rowD A W) (columnD d W)

/-- Over the whole space this is the coboundary of `DerivedSections`. -/
theorem sectionsD_top (x : DerivedSections A) :
    sectionsD d ⊤ x = DerivedSections.coboundary d x := by
  funext b q
  refine (add_comm _ _).trans (congrArg₂ (· + ·) (by cases q <;> rfl) ?_)
  cases b with
  | zero => exact (smul_zero (A := (godement (A q) 1).obj (op ⊤)) ((-1 : ℚ) ^ q)).symm
  | succ b => rfl

variable {d W}

/-- The differentials of the resolutions are differentials. -/
theorem rowD_rowD (b q : ℕ) (x : (godement (A q) (b + 1)).obj (op W)) :
    rowD A W (b + 1) q (rowD A W b q x) = 0 := by
  have h : (godementCoboundary (A q) (b + 2)).app (op W)
      ((godementCoboundary (A q) (b + 1)).app (op W) x) = 0 :=
    congrArg (fun φ => φ.app (op W) x) (godementCoboundary_comp (A q) (b + 1))
  change (-1 : ℚ) ^ q • (godementCoboundary (A q) (b + 2)).app (op W) ((-1 : ℚ) ^ q •
    (godementCoboundary (A q) (b + 1)).app (op W) x) = 0
  rw [map_smul, h, smul_zero, smul_zero]

/-- The differentials of the coefficients are differentials. -/
theorem columnD_columnD (hd : ∀ q, d q ≫ d (q + 1) = 0) (b q : ℕ)
    (x : (godement (A q) (b + 1)).obj (op W)) :
    columnD d W b (q + 1) (columnD d W b q x) = 0 :=
  congrArg (fun φ => φ.app (op W) x) ((godementMap_comp (d q) (d (q + 1)) (b + 1)).symm.trans
    ((congrArg (godementMap · (b + 1)) (hd q)).trans (godementMap_zero (b + 1))))

/-- The two differentials anticommute. -/
theorem rowD_columnD (b q : ℕ) (x : (godement (A q) (b + 1)).obj (op W)) :
    rowD A W b (q + 1) (columnD d W b q x) + columnD d W (b + 1) q (rowD A W b q x) = 0 := by
  have h : (godementCoboundary (A (q + 1)) (b + 1)).app (op W)
      ((godementMap (d q) (b + 1)).app (op W) x) = (godementMap (d q) (b + 2)).app (op W)
        ((godementCoboundary (A q) (b + 1)).app (op W) x) :=
    congrArg (fun φ => φ.app (op W) x) (godementMap_comp_godementCoboundary (d q) (b + 1))
  change (-1 : ℚ) ^ (q + 1) • (godementCoboundary (A (q + 1)) (b + 1)).app (op W)
    ((godementMap (d q) (b + 1)).app (op W) x) + (godementMap (d q) (b + 2)).app (op W)
      ((-1 : ℚ) ^ q • (godementCoboundary (A q) (b + 1)).app (op W) x) = 0
  rw [h, map_smul, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- The rows are exact if the resolutions are exact on sections. -/
theorem exists_rowD_eq (hA : ∀ q, HasPrimitives (A q) 0) (b q : ℕ)
    (x : (godement (A q) (b + 2)).obj (op W)) (hx : rowD A W (b + 1) q x = 0) :
    ∃ y, rowD A W b q y = x := by
  have hq : (-1 : ℚ) ^ q * (-1 : ℚ) ^ q = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  obtain ⟨s, hs⟩ := (hA q).of_zero (b + 1) W x
    ((smul_eq_zero_iff_right (pow_ne_zero q (neg_ne_zero.2 (one_ne_zero (α := ℚ))))).1 hx)
  refine ⟨(-1 : ℚ) ^ q • (godement (A q) (b + 1)).map (homOfLE le_top).op s, ?_⟩
  change (-1 : ℚ) ^ q • (godementCoboundary (A q) (b + 1)).app (op W) ((-1 : ℚ) ^ q •
    (godement (A q) (b + 1)).map (homOfLE le_top).op s) = x
  rw [map_smul, hs, smul_smul, hq, one_smul]

/-- The columns are exact where the coefficients are exact on stalks. -/
theorem exists_columnD_eq {q : ℕ} (h : IsStalkExact (d q) (d (q + 1))) (b : ℕ)
    (x : (godement (A (q + 1)) (b + 1)).obj (op W)) (hx : columnD d W b (q + 1) x = 0) :
    ∃ y, columnD d W b q y = x :=
  (h.godementMap b).exists_discontinuousMap_eq hx

section Singular

variable {n : ℕ}

section Paracompact

variable [T2Space X] (hX : ∀ V : Opens X, ParacompactSpace V)

include hX

/-- **The singular cochains of `W` compute the cohomology of `RΓ(W, S)`, surjectivity**: each
cocycle is cohomologous to the germs of a singular cocycle. -/
theorem exists_eq_germs_add_sectionsD {x : SectionsOver (cochainPresheaf ℚ X) W}
    (hx : ∀ b q, b + q ≠ n → x b q = 0) (hd : sectionsD (cochainPresheafD ℚ X) W x = 0) :
    ∃ (a : singularCochain W ℚ n) (u : SectionsOver (cochainPresheaf ℚ X) W),
      singularCoboundary ℚ W ℚ n a = 0 ∧ (∀ b q, b + q + 1 ≠ n → u b q = 0) ∧
        x = Pi.single 0 (Pi.single n (cochainGerms W a)) +
          sectionsD (cochainPresheafD ℚ X) W u := by
  have hp q := hasPrimitives_cochainPresheaf hX q
  obtain ⟨z, u, hz, hz', hu, rfl⟩ := exists_eq_single_add_totalD rowD_rowD
    (columnD_columnD (cochainPresheafD_comp X)) rowD_columnD (exists_rowD_eq hp) hx hd
  obtain ⟨c, hc : cochainGerms W (cochainRes ℚ le_top c) = z⟩ := hp n W z
    ((smul_eq_zero_iff_right (pow_ne_zero n (neg_ne_zero.2 (one_ne_zero (α := ℚ))))).1 hz)
  obtain ⟨a, ha, hac⟩ := exists_cochainGerms_eq hX
    ((cochainGerms_singularCoboundary (cochainRes ℚ le_top c)).trans ((congrArg _ hc).trans hz'))
  exact ⟨a, u, ha, hu, by rw [hac, hc]; rfl⟩

/-- **The singular cochains of `W` compute the cohomology of `RΓ(W, S)`, injectivity**: a singular
cocycle whose germs are a coboundary is a coboundary. -/
theorem mem_singularCoboundaries_of_sectionsD {a : singularCochain W ℚ n}
    (ha : singularCoboundary ℚ W ℚ n a = 0) {u : SectionsOver (cochainPresheaf ℚ X) W}
    (hu : ∀ b q, b + q + 1 ≠ n → u b q = 0)
    (h : Pi.single 0 (Pi.single n (cochainGerms W a)) = sectionsD (cochainPresheafD ℚ X) W u) :
    a ∈ singularCoboundariesB ℚ W ℚ n := by
  have hp q := hasPrimitives_cochainPresheaf hX q
  cases n with
  | zero =>
    have hu0 : u = 0 := funext fun b => funext fun q => hu b q (by omega)
    rw [hu0, map_zero] at h
    refine mem_singularCoboundaries_of_germs ha ?_
    have := congrFun (congrFun h 0) 0
    rwa [Pi.single_eq_same, Pi.single_eq_same] at this
  | succ n =>
    obtain ⟨z, hz, hz'⟩ := exists_eq_of_single_eq_totalD rowD_rowD
      (columnD_columnD (cochainPresheafD_comp X)) rowD_columnD (exists_rowD_eq hp)
        (fun b q hbq => hu b q (by omega)) h
    obtain ⟨c, hc : cochainGerms W (cochainRes ℚ le_top c) = z⟩ := hp n W z
      ((smul_eq_zero_iff_right (pow_ne_zero n (neg_ne_zero.2 (one_ne_zero (α := ℚ))))).1 hz)
    have hac : a - singularCoboundary ℚ W ℚ n (cochainRes ℚ le_top c) ∈
        singularCoboundariesB ℚ W ℚ (n + 1) := by
      refine mem_singularCoboundaries_of_germs ?_ ?_
      · rw [map_sub, ha, singularCoboundary_sq_apply, sub_zero]
      · rw [map_sub, cochainGerms_singularCoboundary, hc]
        exact sub_eq_zero.2 hz'.symm
    exact (Submodule.sub_mem_iff_left _ (mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩)).1 hac

end Paracompact

section LocallyContractible

variable (hX : LocallyContractibleSpace X)

/-- The constants as cochains, on Godement's resolutions over an open set. -/
abbrev constantGerms (W : Opens X) : (godement (constantPresheaf X) (n + 1)).obj (op W) →ₗ[ℚ]
    (godement (cochainPresheaf ℚ X 0) (n + 1)).obj (op W) :=
  ((godementMap (constantPresheafHom ℚ X) (n + 1)).app (op W)).hom

/-- The constants are a part of the cochains. -/
theorem constantGerms_injective (W : Opens X) :
    Function.Injective (constantGerms (n := n) W) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨r, rfl⟩ :=
    ((isStalkExact_zero_constantPresheafHom X).godementMap n).exists_discontinuousMap_eq hs
  exact congrArg (fun φ : _ ⟶ godement (constantPresheaf X) (n + 1) => φ.app (op W) r)
    (godementMap_zero (F := constantPresheaf X) (n + 1))

/-- The constants commute with the coboundaries of the resolutions. -/
theorem godementCoboundary_constantGerms (s : (godement (constantPresheaf X) (n + 1)).obj (op W)) :
    (godementCoboundary (cochainPresheaf ℚ X 0) (n + 1)).app (op W) (constantGerms W s) =
      constantGerms W ((godementCoboundary (constantPresheaf X) (n + 1)).app (op W) s) :=
  congrArg (fun φ => φ.app (op W) s)
    (godementMap_comp_godementCoboundary (constantPresheafHom ℚ X) (n + 1))

include hX

/-- **Godement's resolution of the constants computes the cohomology of `RΓ(W, S)`, surjectivity**:
each cocycle is cohomologous to one of the resolution of the constants. -/
theorem exists_eq_constantGerms_add_sectionsD {x : SectionsOver (cochainPresheaf ℚ X) W}
    (hx : ∀ b q, b + q ≠ n → x b q = 0) (hd : sectionsD (cochainPresheafD ℚ X) W x = 0) :
    ∃ (s : (godement (constantPresheaf X) (n + 1)).obj (op W))
      (u : SectionsOver (cochainPresheaf ℚ X) W),
      (godementCoboundary (constantPresheaf X) (n + 1)).app (op W) s = 0 ∧
        (∀ b q, b + q + 1 ≠ n → u b q = 0) ∧
          x = Pi.single n (Pi.single 0 (constantGerms W s)) +
            sectionsD (cochainPresheafD ℚ X) W u := by
  obtain ⟨z, u, hz, hz', hu, rfl⟩ := exists_eq_single_add_totalD' rowD_rowD
    (columnD_columnD (cochainPresheafD_comp X)) rowD_columnD
    (fun b q => exists_columnD_eq (isStalkExact_cochainPresheafD hX q) b) hx hd
  obtain ⟨s, rfl⟩ :=
    ((isStalkExact_constantPresheafHom hX).godementMap n).exists_discontinuousMap_eq hz
  refine ⟨s, u, constantGerms_injective W ?_, hu, rfl⟩
  rw [← godementCoboundary_constantGerms, map_zero]
  exact (one_smul ℚ _).symm.trans hz'

/-- **Godement's resolution of the constants computes the cohomology of `RΓ(W, S)`, injectivity**: a
cocycle of the resolution that is a coboundary of `RΓ(W, S)` is one of the resolution. -/
theorem exists_godementCoboundary_eq_of_sectionsD
    {s : (godement (constantPresheaf X) (n + 2)).obj (op W)}
    {u : SectionsOver (cochainPresheaf ℚ X) W} (hu : ∀ b q, b + q ≠ n → u b q = 0)
    (h : Pi.single (n + 1) (Pi.single 0 (constantGerms W s)) =
      sectionsD (cochainPresheafD ℚ X) W u) :
    ∃ r, (godementCoboundary (constantPresheaf X) (n + 1)).app (op W) r = s := by
  obtain ⟨z, hz, hz'⟩ := exists_eq_of_single_eq_totalD' rowD_rowD
    (columnD_columnD (cochainPresheafD_comp X)) rowD_columnD
    (fun b q => exists_columnD_eq (isStalkExact_cochainPresheafD hX q) b) hu h
  obtain ⟨r, rfl⟩ :=
    ((isStalkExact_constantPresheafHom hX).godementMap n).exists_discontinuousMap_eq hz
  refine ⟨r, constantGerms_injective W ?_⟩
  rw [← godementCoboundary_constantGerms]
  exact (one_smul ℚ _).symm.trans hz'

end LocallyContractible

end Singular

end ComparisonTheorems.DeligneWeight
