import Canon.Algebra.Homology.SpectralSequence.Filtered.Homology
import Mathlib.Data.ZMod.Basic

open CategoryTheory

namespace FilteredHomologyExample

/-- The number of cells of `X = ℝP² ∨ S¹` in dimension `n`: one in dimension `0` (`v`), two in
dimension `1` (`a`, `b`), one in dimension `2` (`e`), none elsewhere. -/
def cellCount (n : ℤ) : ℕ :=
  if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 1 else 0

/-- The incidence number of the `(n+1)`-cells on the `t`-th `n`-cell: `2` for the `2`-cell `e`
on the `1`-cell `a` (`t = 0`), and `0` otherwise. -/
def coeff (n : ℤ) (t : ℕ) : ℤ :=
  if n = 1 ∧ t = 0 then 2 else 0

/-- The cellular chain group `C_n(X; ℤ) = ℤ^{cells of dimension n}`. -/
abbrev cell (n : ℤ) : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ (Fin (cellCount n) → ℤ)

/-- The cellular boundary `C_{n+1}(X) → C_n(X)`: the `t`-th coordinate of `d x` is the
incidence number `coeff n t` times the sum of the coordinates of `x`. -/
def bdry (n : ℤ) : (Fin (cellCount (n + 1)) → ℤ) →ₗ[ℤ] (Fin (cellCount n) → ℤ) where
  toFun x t := coeff n t * ∑ j, x j
  map_add' x y := by
    funext t
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' r x := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- The boundary squares to zero: no two consecutive incidence numbers are both nonzero. -/
theorem bdry_comp (n : ℤ) : bdry n ∘ₗ bdry (n + 1) = 0 := by
  refine LinearMap.ext fun x => funext fun t => ?_
  show coeff n t * ∑ j : Fin (cellCount (n + 1)),
    coeff (n + 1) j * ∑ i : Fin (cellCount (n + 1 + 1)), x i = 0
  by_cases h : n = 1
  · have h0 : ∀ j : Fin (cellCount (n + 1)), coeff (n + 1) j = 0 := fun j => if_neg (by omega)
    simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero]
  · rw [show coeff n t = 0 from if_neg (by omega), zero_mul]

/-- The cellular chain complex of `X = ℝP² ∨ S¹`: `ℤe → ℤa ⊕ ℤb → ℤv` in degrees `2, 1, 0`,
with `d e = 2a`, `d a = d b = 0`. -/
def chains : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  ChainComplex.of cell (fun n => ModuleCat.ofHom (bdry n))
    (fun n => ModuleCat.hom_ext (bdry_comp n))

/-- The coefficient of a chain of degree `n` on its `t`-th cell. -/
def coord (n : ℤ) (t : Fin (cellCount n)) : chains.X n →ₗ[ℤ] ℤ :=
  LinearMap.proj t

/-- Two chains of the same degree with the same coefficients are equal. -/
theorem ext_coord {n : ℤ} {x y : chains.X n} (h : ∀ t, coord n t x = coord n t y) : x = y :=
  funext h

/-- The boundary `C_2(X) → C_1(X)` on coordinates: `(d y)_t = coeff 1 t · Σ_j y_j`. -/
theorem coord_d_two_one (y : chains.X 2) (t : Fin (cellCount 1)) :
    coord 1 t ((chains.d 2 1).hom y) = coeff 1 t * ∑ j, coord 2 j y := by
  have e : chains.d 2 1 = ModuleCat.ofHom (bdry 1) :=
    ChainComplex.of_d cell (fun n => ModuleCat.ofHom (bdry n)) 1
  rw [e]
  rfl

/-- The boundary out of degree `1` vanishes: `d a = d b = 0`. -/
theorem d_one_zero : chains.d 1 0 = 0 := by
  have e : chains.d 1 0 = ModuleCat.ofHom (bdry 0) :=
    ChainComplex.of_d cell (fun n => ModuleCat.ofHom (bdry n)) 0
  rw [e]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ext_coord fun t => ?_)
  show coeff 0 t * _ = 0
  rw [show coeff 0 t = 0 from if_neg (by omega), zero_mul]

/-- The chains of the subcomplex `ℝP¹ ⊆ X` in degree `n`: those supported on the cells `v`
(degree `0`) and `a` (degree `1`, index `0`). -/
def rp1Chains (n : ℤ) : Submodule ℤ (chains.X n) where
  carrier := {x | ∀ t : Fin (cellCount n), ¬ (n = 0 ∨ (n = 1 ∧ (t : ℕ) = 0)) → coord n t x = 0}
  add_mem' {x y} hx hy t ht := by rw [map_add, hx t ht, hy t ht, add_zero]
  zero_mem' t _ := map_zero (coord n t)
  smul_mem' r x hx t ht := by rw [map_smul, hx t ht, smul_zero]

/-- The boundary `d : C_i(X) → C_j(X)` always lands in the chains of `ℝP¹`: its only nonzero
value is `d e = 2a`. -/
theorem d_mem_rp1Chains (i j : ℤ) (x : chains.X i) : (chains.d i j).hom x ∈ rp1Chains j := by
  by_cases hij : j + 1 = i
  · subst hij
    have e : chains.d (j + 1) j = ModuleCat.ofHom (bdry j) :=
      ChainComplex.of_d cell (fun n => ModuleCat.ofHom (bdry n)) j
    intro t ht
    rw [e]
    show coeff j t * _ = 0
    rw [show coeff j t = 0 from if_neg fun h => ht (Or.inr h), zero_mul]
  · rw [chains.shape i j hij]
    exact (rp1Chains j).zero_mem

/-- The filtration of `C_*(X)` by CW subcomplexes: `F_p = 0` for `p < 0`, `F_0 = C_*(ℝP¹)`,
`F_p = C_*(X)` for `p ≥ 1`. -/
def filt : chains.Filtration where
  piece p n := if p < 0 then ⊥ else if p = 0 then rp1Chains n else ⊤
  mono p q h n := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  map_d p i j x hx := by
    by_cases h1 : p < 0
    · have hx' : x ∈ (if p < 0 then ⊥ else if p = 0 then rp1Chains i else ⊤ :
          Submodule ℤ (chains.X i)) := hx
      rw [if_pos h1, Submodule.mem_bot] at hx'
      show _ ∈ (if p < 0 then ⊥ else if p = 0 then rp1Chains j else ⊤ :
        Submodule ℤ (chains.X j))
      rw [if_pos h1, hx', map_zero]
      exact Submodule.zero_mem _
    · show _ ∈ (if p < 0 then ⊥ else if p = 0 then rp1Chains j else ⊤ :
        Submodule ℤ (chains.X j))
      rw [if_neg h1]
      by_cases h2 : p = 0
      · rw [if_pos h2]
        exact d_mem_rp1Chains i j x
      · rw [if_neg h2]
        exact Submodule.mem_top

/-- The piece `F_0C_n` is the chains of `ℝP¹` in degree `n`. -/
theorem filt_piece_zero (n : ℤ) : filt.piece 0 n = rp1Chains n := by
  show (if (0 : ℤ) < 0 then ⊥ else if (0 : ℤ) = 0 then rp1Chains n else ⊤ :
    Submodule ℤ (chains.X n)) = rp1Chains n
  rw [if_neg (lt_irrefl 0), if_pos rfl]

/-- The index of the `1`-cell `a`. -/
def idxA : Fin (cellCount 1) := ⟨0, by decide⟩

/-- The index of the `1`-cell `b`. -/
def idxB : Fin (cellCount 1) := ⟨1, by decide⟩

/-- The `1`-chain `a`. -/
def chainA : chains.X 1 := fun t => if (t : ℕ) = 0 then 1 else 0

/-- The `1`-chain `b`. -/
def chainB : chains.X 1 := fun t => if (t : ℕ) = 1 then 1 else 0

/-- The `2`-chain `e`. -/
def chainE : chains.X 2 := fun _ => 1

/-- `a` is a chain of `ℝP¹`. -/
theorem chainA_mem : chainA ∈ filt.piece 0 1 := by
  rw [filt_piece_zero]
  intro t ht
  exact if_neg fun h => ht (Or.inr ⟨rfl, h⟩)

/-- The inclusion `ι : F_0C → C` in degree `1` sends the chain `2a` of `ℝP¹` to the chain `2a`
of `X`.
Catalogue: ht-def-filtration-on-homology. -/
theorem filt_ι_two_chainA :
    ((filt.ι 0).f 1).hom ⟨(2 : ℤ) • chainA, Submodule.smul_mem _ _ chainA_mem⟩ =
      (2 : ℤ) • chainA :=
  rfl

/-- A class of `H_1(ℝP¹)` pushed to `H_1(X)`, tested by a functional `l` on `C_1(X)` that kills
the boundaries: the value is `l` of the underlying cycle. -/
theorem eval_homologyMap (T : ModuleCat.{0} ℤ) (l : chains.X 1 ⟶ T)
    (hl : chains.d 2 1 ≫ l = 0) :
    (filt.subcomplex 0).homologyπ 1 ≫ HomologicalComplex.homologyMap (filt.ι 0) 1 ≫
      chains.homologyι 1 ≫ chains.descOpcycles l 2 (by simp) hl =
    (filt.subcomplex 0).iCycles 1 ≫ (filt.ι 0).f 1 ≫ l := by
  simp only [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles,
    HomologicalComplex.cyclesMap_i_assoc]

/-- The image `F_0H_1(X)` of `H_1(ℝP¹) → H_1(X)` is neither `0` nor all of `H_1(X)`: it
contains the nonzero class of `a` (of order `2`) and misses the class of `b`.
Catalogue: ht-def-filtration-on-homology. -/
theorem homologyFiltration_piece_proper :
    filt.homologyFiltration.piece 0 1 ≠ ⊥ ∧ filt.homologyFiltration.piece 0 1 ≠ ⊤ := by
  let S := filt.subcomplex 0
  constructor
  ·
    intro hbot
    let l : chains.X 1 ⟶ ModuleCat.of ℤ (ZMod 2) := ModuleCat.ofHom
      ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ coord 1 idxA)
    have hl : chains.d 2 1 ≫ l = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      show ((coord 1 idxA ((chains.d 2 1).hom y) : ℤ) : ZMod 2) = 0
      rw [coord_d_two_one, show coeff 1 (idxA : ℕ) = 2 from rfl, Int.cast_mul,
        show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    let k : ModuleCat.of ℤ ℤ ⟶ S.X 1 :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ ⟨chainA, chainA_mem⟩)
    have hk : k ≫ S.d 1 0 = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun r => Subtype.ext ?_)
      show (chains.d 1 0).hom _ = 0
      rw [d_one_zero]
      rfl
    let c := S.liftCycles k 0 (by simp) hk
    have hmem : (HomologicalComplex.homologyMap (filt.ι 0) 1).hom ((S.homologyπ 1).hom (c.hom 1))
        ∈ filt.homologyFiltration.piece 0 1 := LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    have h : (chains.descOpcycles l 2 (by simp) hl).hom ((chains.homologyι 1).hom
        ((HomologicalComplex.homologyMap (filt.ι 0) 1).hom ((S.homologyπ 1).hom (c.hom 1)))) =
        l.hom (((filt.ι 0).f 1).hom ((S.iCycles 1).hom (c.hom 1))) :=
      congrArg (fun φ => ModuleCat.Hom.hom φ (c.hom 1)) (eval_homologyMap _ l hl)
    rw [hmem, map_zero, map_zero] at h
    have hc : (S.iCycles 1).hom (c.hom 1) = ⟨chainA, chainA_mem⟩ :=
      (congrArg (fun φ => ModuleCat.Hom.hom φ (1 : ℤ)) (S.liftCycles_i k 0 (by simp) hk)).trans
        (one_smul ℤ _)
    rw [hc] at h
    exact zero_ne_one (h.trans (rfl : _ = (1 : ZMod 2)))
  ·
    intro htop
    let l : chains.X 1 ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (coord 1 idxB)
    have hl : chains.d 2 1 ≫ l = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      show coord 1 idxB ((chains.d 2 1).hom y) = 0
      rw [coord_d_two_one, show coeff 1 (idxB : ℕ) = 0 from rfl, zero_mul]
    let kB : ModuleCat.of ℤ ℤ ⟶ chains.X 1 :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ chainB)
    have hkB : kB ≫ chains.d 1 0 = 0 := by rw [d_one_zero, Limits.comp_zero]
    let zB := chains.liftCycles kB 0 (by simp) hkB
    have hw : (chains.homologyπ 1).hom (zB.hom 1) ∈ filt.homologyFiltration.piece 0 1 := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨h, hh⟩ := LinearMap.mem_range.1 hw
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (S.homologyπ 1)).1 inferInstance h
    have h1 : (chains.descOpcycles l 2 (by simp) hl).hom ((chains.homologyι 1).hom
        ((HomologicalComplex.homologyMap (filt.ι 0) 1).hom ((S.homologyπ 1).hom z))) =
        l.hom (((filt.ι 0).f 1).hom ((S.iCycles 1).hom z)) :=
      congrArg (fun φ => ModuleCat.Hom.hom φ z) (eval_homologyMap _ l hl)
    have h2 : zB ≫ chains.homologyπ 1 ≫ chains.homologyι 1 ≫
        chains.descOpcycles l 2 (by simp) hl = kB ≫ l := by
      simp only [zB, HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles,
        HomologicalComplex.liftCycles_i_assoc]
    have h3 : (chains.descOpcycles l 2 (by simp) hl).hom ((chains.homologyι 1).hom
        ((chains.homologyπ 1).hom (zB.hom 1))) = l.hom (kB.hom 1) :=
      congrArg (fun φ => ModuleCat.Hom.hom φ (1 : ℤ)) h2
    rw [← hh, h1] at h3
    have h4 : ((S.iCycles 1).hom z).1 ∈ rp1Chains 1 := by
      rw [← filt_piece_zero]
      exact ((S.iCycles 1).hom z).2
    have h5 : l.hom (((filt.ι 0).f 1).hom ((S.iCycles 1).hom z)) = 0 :=
      h4 idxB (by decide)
    rw [h5] at h3
    exact zero_ne_one (h3.trans (rfl : _ = (1 : ℤ)))

/-- `H_1(ℝP¹) → H_1(X)`, the map `H_1(F_0C) → H_1(C)` induced by the inclusion `ι`, is not
injective: the class of the cycle `2a` is nonzero in `H_1(ℝP¹) = ℤ` (there are no `2`-cells in
`ℝP¹`) and dies in `H_1(X)`, since `2a = d e`.
Catalogue: ht-def-filtration-on-homology. -/
theorem homologyMap_ι_not_injective :
    ¬ Function.Injective (HomologicalComplex.homologyMap (filt.ι 0) 1).hom := by
  intro hinj
  let S := filt.subcomplex 0
  have h2a : (2 : ℤ) • chainA ∈ filt.piece 0 1 := Submodule.smul_mem _ _ chainA_mem
  let k : ModuleCat.of ℤ ℤ ⟶ S.X 1 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ ⟨(2 : ℤ) • chainA, h2a⟩)
  have hk : k ≫ S.d 1 0 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r => Subtype.ext ?_)
    show (chains.d 1 0).hom _ = 0
    rw [d_one_zero]
    rfl
  let kE : ModuleCat.of ℤ ℤ ⟶ chains.X 2 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ chainE)
  have hbd : k ≫ (filt.ι 0).f 1 = kE ≫ chains.d 2 1 := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring (ext_coord fun t => ?_))
    show coord 1 t ((1 : ℤ) • (2 : ℤ) • chainA) = coord 1 t ((chains.d 2 1).hom ((1 : ℤ) • chainE))
    rw [coord_d_two_one]
    have hc : (Finset.univ : Finset (Fin (cellCount 2))).card = 1 := rfl
    show (1 : ℤ) * (2 * (if (t : ℕ) = 0 then 1 else 0)) =
      coeff 1 t * ∑ _j : Fin (cellCount 2), (1 : ℤ) * 1
    rw [Finset.sum_const, hc, one_smul, mul_one, one_mul]
    by_cases ht : (t : ℕ) = 0
    · rw [if_pos ht, show coeff 1 t = 2 from if_pos ⟨rfl, ht⟩]
    · rw [if_neg ht, show coeff 1 t = 0 from if_neg fun h => ht h.2, mul_zero, zero_mul]
  have hzero : S.liftCycles k 0 (by simp) hk ≫ S.homologyπ 1 ≫
      HomologicalComplex.homologyMap (filt.ι 0) 1 = 0 := by
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
    exact chains.liftCycles_homologyπ_eq_zero_of_boundary _ 0 (by simp) kE hbd
  let μ : S.X 1 ⟶ ModuleCat.of ℤ ℤ :=
    ModuleCat.ofHom (coord 1 idxA ∘ₗ (filt.piece 0 1).subtype)
  have hμ : S.d 2 1 ≫ μ = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have hy : y.1 ∈ rp1Chains 2 := by
      rw [← filt_piece_zero]
      exact y.2
    have hy0 : y = 0 := Subtype.ext (ext_coord fun t => hy t (by omega))
    rw [hy0, map_zero, map_zero]
  have hval : S.liftCycles k 0 (by simp) hk ≫ S.homologyπ 1 ≫ S.homologyι 1 ≫
      S.descOpcycles μ 2 (by simp) hμ = k ≫ μ := by
    simp only [HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles,
      HomologicalComplex.liftCycles_i_assoc]
  have hx : (S.homologyπ 1).hom ((S.liftCycles k 0 (by simp) hk).hom 1) = 0 :=
    hinj ((congrArg (fun φ => ModuleCat.Hom.hom φ (1 : ℤ)) hzero).trans (map_zero _).symm)
  have h : (S.descOpcycles μ 2 (by simp) hμ).hom ((S.homologyι 1).hom
      ((S.homologyπ 1).hom ((S.liftCycles k 0 (by simp) hk).hom 1))) = μ.hom (k.hom 1) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ (1 : ℤ)) hval
  rw [hx, map_zero, map_zero] at h
  have h2 : μ.hom (k.hom 1) = 2 := rfl
  rw [h2] at h
  exact two_ne_zero h.symm

end FilteredHomologyExample
