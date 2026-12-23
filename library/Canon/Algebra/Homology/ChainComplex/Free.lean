import Canon.Algebra.Homology.ChainComplex.Basic
import Canon.Algebra.Homology.SpectralSequence.Filtered
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

universe u v

open CategoryTheory Limits ZeroObject

namespace ChainComplex

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- A chain mapping of degree `n` from `K` to `L`: maps `f_p : K_p → L_q` (`q = p + n`) with
`∂' ∘ f = (-1)ⁿ f ∘ ∂`. For `n = 0` these are the chain maps.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Friedman, Singular intersection homology (2019 manuscript), Appendix A.1.4; Boardman, Graded
Algebra; Lurie, Kerodon.
Catalogue: ht-def-chain-map-2. -/
structure DegreeHom (K L : ChainComplex V ℤ) (n : ℤ) where
  /-- The component `K_p → L_q`, `q = p + n`. -/
  v (p q : ℤ) (h : p + n = q) : K.X p ⟶ L.X q
  /-- The sign rule `∂' ∘ f = (-1)ⁿ f ∘ ∂`. -/
  comm (p q p' q' : ℤ) (h : p + n = q) (h' : p' + n = q') :
    v p q h ≫ L.d q q' = n.negOnePow • (K.d p p' ≫ v p' q' h')

namespace DegreeHom

variable {K L : ChainComplex V ℤ} {n : ℤ}

/-- A chain mapping of degree `0` as a chain map `K ⟶ L` (Mathlib's `HomologicalComplex.Hom`):
for `n = 0` the sign rule is `∂' ∘ f = f ∘ ∂`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Friedman, Singular intersection homology (2019 manuscript), Appendix A.1.4; Boardman, Graded
Algebra; Lurie, Kerodon.
Catalogue: ht-def-chain-map-2. -/
def toHom (f : K.DegreeHom L 0) : K ⟶ L where
  f p := f.v p p (add_zero p)
  comm' p p' _ := by
    rw [f.comm p p p' p' (add_zero p) (add_zero p'), Int.negOnePow_zero, one_smul]

/-- The map `f_* : H_p(K) → H_q(L)` (`q = p + n`) induced on homology by a chain mapping of
degree `n`: `f_p`, with `(-1)ⁿ f_{p+1}` and `(-1)ⁿ f_{p-1}`, is a morphism of the short complexes
`K_{p+1} → K_p → K_{p-1}` and `L_{q+1} → L_q → L_{q-1}`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Friedman, Singular intersection homology (2019 manuscript), Appendix A.1.4; Boardman, Graded
Algebra; Lurie, Kerodon.
Catalogue: ht-def-chain-map-2. -/
noncomputable def homologyMap [CategoryWithHomology V] (f : K.DegreeHom L n) (p q : ℤ)
    (h : p + n = q) : K.homology p ⟶ L.homology q :=
  ShortComplex.homologyMap ((K.isoSc' (p + 1) p (p - 1)
      ((ComplexShape.down ℤ).prev_eq' rfl)
      ((ComplexShape.down ℤ).next_eq' (sub_add_cancel p 1))).hom ≫
    (ShortComplex.Hom.mk (S₁ := K.sc' (p + 1) p (p - 1)) (S₂ := L.sc' (q + 1) q (q - 1))
      (n.negOnePow • f.v (p + 1) (q + 1) (by omega)) (f.v p q h)
      (n.negOnePow • f.v (p - 1) (q - 1) (by omega))
      (by
        have e : (n.negOnePow • f.v (p + 1) (q + 1) (by omega)) ≫ L.d (q + 1) q =
            K.d (p + 1) p ≫ f.v p q h := by
          rw [Linear.units_smul_comp, f.comm (p + 1) (q + 1) p q (by omega) h, smul_smul,
            Int.units_mul_self, one_smul]
        exact e)
      (by
        have e : f.v p q h ≫ L.d q (q - 1) =
            K.d p (p - 1) ≫ (n.negOnePow • f.v (p - 1) (q - 1) (by omega)) := by
          rw [f.comm p q (p - 1) (q - 1) h (by omega), Linear.comp_units_smul]
        exact e)) ≫
    (L.isoSc' (q + 1) q (q - 1)
      ((ComplexShape.down ℤ).prev_eq' rfl)
      ((ComplexShape.down ℤ).next_eq' (sub_add_cancel q 1))).inv)

end DegreeHom

/-- The mapping cone `K^f` of a chain mapping `f` of degree `n`: `K^f_i = K_{i-n-1} ⊕ L_i`,
with `∂^f(a, b) = ((-1)^{n+1} ∂a, f a + ∂'b)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes, arXiv:1205.3024,
Definition 7.21; Lück, A Basic Introduction to Surgery Theory, Definition 2.6; Friedman, Singular
intersection homology (2019 manuscript).
Catalogue: ht-con-mapping-cone-2. -/
noncomputable def DegreeHom.mappingCone [HasBinaryBiproducts V] {K L : ChainComplex V ℤ} {n : ℤ}
    (f : K.DegreeHom L n) : ChainComplex V ℤ where
  X i := K.X (i - n - 1) ⊞ L.X i
  d i j := if h : i = j + 1 then
      biprod.desc (biprod.lift ((n + 1).negOnePow • K.d (i - n - 1) (j - n - 1))
        (f.v (i - n - 1) j (by omega))) (biprod.lift 0 (L.d i j))
    else 0
  shape i j h := dif_neg fun h' => h (by simp only [ComplexShape.down_Rel]; omega)
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.down_Rel] at hij hjk
    subst hij hjk
    rw [dif_pos rfl, dif_pos rfl]
    ext <;> simp only [Int.negOnePow_succ, Units.neg_smul, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, biprod.lift_desc, Preadditive.neg_comp, Linear.units_smul_comp,
      Preadditive.add_comp, Category.assoc, biprod.lift_fst, biprod.lift_snd, Preadditive.comp_neg,
      Linear.comp_units_smul, HomologicalComplex.d_comp_d, smul_zero, neg_zero, comp_zero,
      add_zero, zero_comp, zero_add, neg_add_cancel,
      f.comm (k + 1 + 1 - n - 1) (k + 1) (k + 1 - n - 1) k (by omega) (by omega)]

namespace DegreeHom.mappingCone

variable [HasBinaryBiproducts V] {K L : ChainComplex V ℤ} {n : ℤ}

/-- The inclusion `L ⟶ K^f`, `b ↦ (0, b)`: the first map of `0 → L → K^f → K → 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes, arXiv:1205.3024,
Definition 7.21; Lück, A Basic Introduction to Surgery Theory, Definition 2.6; Friedman, Singular
intersection homology (2019 manuscript).
Catalogue: ht-con-mapping-cone-2. -/
noncomputable def inr (f : K.DegreeHom L n) : L ⟶ f.mappingCone where
  f _ := biprod.inr
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst hij
    simp only [DegreeHom.mappingCone, ↓reduceDIte]
    ext <;> simp only [biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd, Category.assoc,
      BinaryBicone.inr_fst, BinaryBicone.inr_snd, comp_zero, Category.comp_id]

/-- The projection `K^f → K`, `(a, b) ↦ a`, a chain mapping of degree `-(n + 1)`: the second map
of `0 → L → K^f → K → 0`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes, arXiv:1205.3024,
Definition 7.21; Lück, A Basic Introduction to Surgery Theory, Definition 2.6; Friedman, Singular
intersection homology (2019 manuscript).
Catalogue: ht-con-mapping-cone-2. -/
noncomputable def fst (f : K.DegreeHom L n) : f.mappingCone.DegreeHom K (-(n + 1)) where
  v p q h := biprod.fst ≫ (K.XIsoOfEq (by omega : p - n - 1 = q)).hom
  comm p q p' q' h h' := by
    subst h h'
    by_cases hp : p = p' + 1
    · subst hp
      rw [Int.negOnePow_neg, ← inv_smul_eq_iff, ← Linear.comp_units_smul, Int.units_inv_eq_self]
      simp only [DegreeHom.mappingCone, ↓reduceDIte]
      apply biprod.hom_ext' <;> simp only [Linear.comp_units_smul, Category.assoc,
        HomologicalComplex.XIsoOfEq_hom_comp_d, BinaryBicone.inl_fst_assoc,
        BinaryBicone.inr_fst_assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        biprod.lift_fst_assoc, Linear.units_smul_comp, HomologicalComplex.d_comp_XIsoOfEq_hom,
        zero_comp, smul_zero]
    · have hq : K.d (p + -(n + 1)) (p' + -(n + 1)) = 0 :=
        K.shape _ _ (by simp only [ComplexShape.down_Rel]; omega)
      have hd : f.mappingCone.d p p' = 0 := dif_neg hp
      rw [hd, zero_comp, smul_zero]
      simp only [hq, comp_zero]

end DegreeHom.mappingCone

end ChainComplex

/-- The suspension `ΣN` of a graded object: `(ΣN)_{n+1} = N_n`, i.e. `(ΣN)_n = N_{n-1}`; its
`k`-fold iterate is the degree shift `Σ_k`. It is Mathlib's shift by `-1` of graded objects with
shift step `1`.
See more: May, A Concise Course in Algebraic Topology, p. 133, proof of the Künneth corollary.
Catalogue: ht-def-suspension-of-a-graded-module. -/
abbrev CategoryTheory.GradedObject.suspension (C : Type u) [Category.{v} C] :
    GradedObject ℤ C ⥤ GradedObject ℤ C :=
  shiftFunctor (GradedObjectWithShift (1 : ℤ) C) (-1 : ℤ)

namespace ChainComplex.Filtration

variable {R : Type u} [CommRing R] {A : ChainComplex (ModuleCat.{u} R) ℤ} (F : A.Filtration)

/-- The filtration of the cycles `Z(A)` induced by a filtration of `A`:
`F_pZ_n = Z_n(A) ∩ F_pA_n`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 494.
See more: May, A primer on spectral sequences, §7, proof of Theorem 3.2.
Catalogue: ht-def-induced-filtration-on-the-cycles-and-boundaries-of-a-filtere. -/
noncomputable def cycleFiltration : GradedModule.Filtration R (fun n => A.cycleSubmodule n) where
  piece p n := (F.piece p n).comap (A.cycleSubmodule n).subtype
  mono _ _ h n := Submodule.comap_mono (F.mono h n)

/-- The filtration of the boundaries `B(A)` induced by a filtration of `A`:
`F_pB_n = B_n(A) ∩ F_pA_n`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 494.
See more: May, A primer on spectral sequences, §7, proof of Theorem 3.2.
Catalogue: ht-def-induced-filtration-on-the-cycles-and-boundaries-of-a-filtere. -/
noncomputable def boundaryFiltration :
    GradedModule.Filtration R (fun n => A.boundarySubmodule n) where
  piece p n := (F.piece p n).comap (A.boundarySubmodule n).subtype
  mono _ _ h n := Submodule.comap_mono (F.mono h n)

end ChainComplex.Filtration

namespace ChainComplex

/-- The cyclic cell `M(g)` for a generator `g` of order `m` in degree `n` (`m = 0`: infinite order):
`ℤ` in degree `n` alone if `m = 0`, and `ℤ --m--> ℤ` in degrees `n + 1 → n` if `m ≠ 0`.
It is `Σ_n C(ℤ/m)` up to reindexing.
See more: Møller, From singular chains to Alexander duality, Chapter 5 §1, Example 5.1 and Proposition
5.2; Miller, Lectures on Algebraic Topology.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 481.
See more: May, A primer on spectral sequences, Example 2.3; Møller, From singular chains to Alexander
Duality.
Catalogue: ht-con-minimal-chain-complex. -/
noncomputable def cyclicCell (n : ℤ) : ℕ → ChainComplex (ModuleCat.{0} ℤ) ℤ
  | 0 => HomologicalComplex.double (0 : (0 : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ℤ)
      (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl)
  | m + 1 => HomologicalComplex.double (((m + 1 : ℕ) : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))
      (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl)

/-- The standard free resolution `C(π)` of the cyclic group `π = ℤ/m` (`m = 0`: `π = ℤ`): `ℤ`
in degree `0` if `π = ℤ`, and `ℤ --m--> ℤ` in degrees `1 → 0` otherwise.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 481.
See more: May, A primer on spectral sequences, Example 2.3; Møller, From singular chains to Alexander
Duality.
Catalogue: ht-con-standard-free-resolution-of-a-cyclic-abelian-group. -/
noncomputable abbrev cyclicResolution (m : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  cyclicCell 0 m

/-- The chain map `M(g) → C` sending the degree-`n` generator to a cycle `ξ` and, for `m ≠ 0`,
the degree-`(n+1)` generator to a chain `η` with `∂η = mξ`.
See more: Møller, From singular chains to Alexander duality, Chapter 5 §1, Example 5.1 and Proposition
5.2; Miller, Lectures on Algebraic Topology.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 481.
See more: May, A primer on spectral sequences, Example 2.3; Møller, From singular chains to Alexander
Duality.
Catalogue: ht-con-minimal-chain-complex. -/
noncomputable def cyclicCell.desc {C : ChainComplex (ModuleCat.{0} ℤ) ℤ} (n : ℤ) :
    (m : ℕ) → (ξ : C.X n) → (η : C.X (n + 1)) → ξ ∈ C.cycleSubmodule n →
      (C.d (n + 1) n).hom η = m • ξ → (cyclicCell n m ⟶ C)
  | 0, ξ, _, hξ, _ => HomologicalComplex.mkHomFromDouble
      (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl) (by omega) 0
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ ξ)) (by simp only [zero_comp]) fun k hk => by
        obtain rfl := (ComplexShape.down ℤ).next_eq' hk
        ext
        simpa only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.map_smulₛₗ, eq_intCast,
          Int.cast_one, ModuleCat.hom_zero, LinearMap.zero_apply, isUnit_one, IsUnit.smul_eq_zero,
          HomologicalComplex.cycleSubmodule, LinearMap.mem_ker] using hξ
  | m + 1, ξ, η, hξ, hη => HomologicalComplex.mkHomFromDouble
      (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl) (by omega)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ η))
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ ξ)) (by
        refine ModuleCat.hom_ext (LinearMap.ext_ring (R := ℤ) ?_)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
          LinearMap.toSpanSingleton_apply, ModuleCat.hom_zsmul, ModuleCat.hom_id,
          LinearMap.smul_apply, LinearMap.id_apply]
        simp only [LinearMap.map_smulₛₗ, eq_intCast, Int.cast_one, hη]
        rw [← Nat.cast_smul_eq_nsmul ℤ, @one_smul ℤ _ _ (C.X n).isModule.toMulAction, smul_eq_mul,
          mul_one]) fun k hk => by
        obtain rfl := (ComplexShape.down ℤ).next_eq' hk
        ext
        simpa only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.map_smulₛₗ, eq_intCast,
          Int.cast_one, ModuleCat.hom_zero, LinearMap.zero_apply, isUnit_one, IsUnit.smul_eq_zero,
          HomologicalComplex.cycleSubmodule, LinearMap.mem_ker] using hξ

/-- A cyclic model of a chain complex `C` of abelian groups: a splitting of each `H_n(C)` into
finitely many cyclic summands, given by cycles `ξ_i` representing generators of order `k_i`
(`0` for infinite order) and chains `η_i` with `∂η_i = k_iξ_i`. `cycle n` spans `H_n(C)` and
its relations are exactly the multiples of the `k_i`, so `H_n(C) ≅ ⊕_i ℤ/k_i`.
See more: Møller, From singular chains to Alexander duality, Chapter 5 §1, Example 5.1 and Proposition
5.2; Miller, Lectures on Algebraic Topology.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 481.
See more: May, A primer on spectral sequences, Example 2.3; Møller, From singular chains to Alexander
Duality.
Catalogue: ht-con-minimal-chain-complex. -/
structure CyclicModel (C : ChainComplex (ModuleCat.{0} ℤ) ℤ) where
  /-- The cyclic summands of `H_n(C)`. -/
  ι : ℤ → Type
  /-- `H_n(C)` is finitely generated: finitely many summands in each degree. -/
  finite : ∀ n, Finite (ι n)
  /-- The order `k_i` of the generator (`0`: infinite order). -/
  ord : ∀ n, ι n → ℕ
  /-- The cycle `ξ_i` representing the generator `g_i`. -/
  cycle : ∀ n, ι n → C.X n
  /-- The chain `η_i` with `∂η_i = k_iξ_i` (not used when `k_i = 0`). -/
  chain : ∀ n, ι n → C.X (n + 1)
  /-- Each `ξ_i` is a cycle: `∂ξ_i = 0`. -/
  cycle_mem : ∀ n i, cycle n i ∈ C.cycleSubmodule n
  /-- The chain `η_i` bounds `k_i` times the cycle: `∂η_i = k_iξ_i`. -/
  d_chain : ∀ n i, (C.d (n + 1) n).hom (chain n i) = ord n i • cycle n i
  /-- Every cycle is homologous to a combination of the `ξ_i`. -/
  span : ∀ n, ∀ z ∈ C.cycleSubmodule n,
    ∃ a : ι n →₀ ℤ, z - Finsupp.linearCombination ℤ (cycle n) a ∈ C.boundarySubmodule n
  /-- A combination of the `ξ_i` that is a boundary has `k_i ∣ a_i`. -/
  indep : ∀ n (a : ι n →₀ ℤ), Finsupp.linearCombination ℤ (cycle n) a ∈ C.boundarySubmodule n →
    ∀ i, (ord n i : ℤ) ∣ a i

namespace CyclicModel

variable {C : ChainComplex (ModuleCat.{0} ℤ) ℤ} (M : C.CyclicModel)

/-- The minimal complex `M = ⊕_i M(g_i)` (May–Ponto's `C' = ⊕ Σ_n C(π)`).
See more: Møller, From singular chains to Alexander duality, Chapter 5 §1, Example 5.1 and Proposition
5.2; Miller, Lectures on Algebraic Topology.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 481.
See more: May, A primer on spectral sequences, Example 2.3; Miller, Lectures on Algebraic Topology;
Møller, From singular chains to Alexander Duality.
Catalogue: ht-con-minimal-chain-complex. -/
noncomputable abbrev complex : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
  ∐ fun x : Σ n, M.ι n => cyclicCell x.1 (M.ord x.1 x.2)

/-- The chain map `σ : M → C` sending the generators of `M(g_i)` to `ξ_i` and `η_i`.
See more: Møller, From singular chains to Alexander duality, Chapter 5 §1, Example 5.1 and Proposition
5.2; Miller, Lectures on Algebraic Topology.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 481.
See more: May, A primer on spectral sequences, Example 2.3; Møller, From singular chains to Alexander
Duality.
Catalogue: ht-con-minimal-chain-complex. -/
noncomputable def map : (∐ fun x : Σ n, M.ι n => cyclicCell x.1 (M.ord x.1 x.2)) ⟶ C :=
  Sigma.desc fun x => cyclicCell.desc x.1 (M.ord x.1 x.2) (M.cycle x.1 x.2) (M.chain x.1 x.2)
    (M.cycle_mem x.1 x.2) (M.d_chain x.1 x.2)

end CyclicModel

end ChainComplex
