/-
Tests of the representation ring of `SL_n` and its set of irreducible classes.
-/
import Canon.AlgebraicGroup.RepresentationRing
import Canon.AlgebraicGroup.RepresentationRingSL
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.KazhdanWenzl.FullColumns
import Canon.Lemmas.KazhdanWenzl.IsTensor
import Canon.Lemmas.KazhdanWenzl.PieriTransfer
import Canon.Lemmas.KazhdanWenzl.WordColumn
import Canon.Lemmas.KazhdanWenzl.WordGrothendieck
import Canon.Lemmas.KazhdanWenzl.WordPieriLR
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.Lemmas.KazhdanWenzl.YoungChains
import Canon.QuantumGroup.OqSL.Sanity
import Canon.QuantumGroup.OqSL.VectorComodule.Sanity

/-!
# Tests of the representation ring of `SL_n`

* The ring is the representation ring of the coordinate ring `O_1(SL_n)`
  (`eq_representationRing`); it is commutative (`mul_comm`) and the dimension is a homomorphism
  to `ℤ` (`dim`), positive on the irreducible classes (`dim_pos`).
* Two representations have one class only if they are isomorphic (`mk_eq_mk_iff`), and the
  irreducible classes form a basis over `ℤ` with non-negative structure constants
  (`exists_basis`); `1` is among them and `0`, `-1` and `2` are not (`one_mem`, `zero_not_mem`,
  `neg_one_not_mem`, `two_not_mem`).
* The classes of the Young diagrams are irreducible and multiply by the Littlewood–Richardson
  rule (`young_mem`, `young_mul`).
* For `n = 1` the group is trivial and `1` is the only irreducible class (`eq_singleton_one`);
  for `n ≥ 2` the class of the vector representation is another one, of dimension `n`
  (`vector_mem`, `exists_ne_one`), and for `n = 2` its square is the sum of `1` and an
  irreducible class of dimension `3`, the Clebsch–Gordan rule (`vector_sq`,
  `exists_dim_three`).
* For `n = 2` the irreducible classes are exactly the `V i`, `i ≥ 0`, one of each dimension
  `i + 1` (`mem_iff_exists_V`, `dim_V`), with `V i * V j = ∑ V (i + j - 2 l)`, the sum over
  `l ≤ min i j` (`V_mul_V`), and a dual of an irreducible representation has the same class, so
  the involution of the based ring is the identity (`cls_dual`).
-/

namespace AlgebraicGroup.SLn.Sanity

open CategoryTheory MonoidalCategory QuantumGroup HeckeAlgebraB.ContentRep KazhdanWenzl
open scoped TensorProduct

variable {n : ℕ}

/-- The coordinate ring of `SL_n` as a commutative ring. -/
noncomputable local instance instCommRingCoordinateRing : CommRing (OqSL ℂ 1 n).1 :=
  { (inferInstance : Ring (OqSL ℂ 1 n).1) with mul_comm := OqSL.Sanity.mul_comm_of_one }

/-- The representations of `SL_n` over `ℂ` form a semisimple tensor category. -/
theorem isTensor_and_isSemisimple :
    TensorCat.IsTensor ℂ (Rep n) ∧ TensorCat.IsSemisimple (Rep n) :=
  ⟨OqSL.isTensor 1 _, OqSL.isSemisimple_fdComod 1 _ (admissible_sq_of_sq_eq_one 1 (one_pow 2))⟩

/-- The representation ring of `SL_n` is the representation ring of the algebraic group with
the coordinate ring `O_1(SL_n)`. -/
theorem eq_representationRing :
    SLn.RepresentationRing n = AlgebraicGroup.RepresentationRing ℂ (OqSL ℂ 1 n).1 :=
  rfl

/-- The class of a representation in the ring. -/
noncomputable def cls (M : Rep n) : SLn.RepresentationRing n :=
  TensorCat.GrothendieckRing.mk M

/-- The ring is commutative. -/
theorem mul_comm (x y : SLn.RepresentationRing n) : x * y = y * x :=
  FDComod.grothendieckRing_mul_comm (fun a b => _root_.mul_comm a b) x y

/-- Two representations have the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {M N : Rep n} : cls M = cls N ↔ Nonempty (M ≅ N) := by
  obtain ⟨_, _⟩ := isTensor_and_isSemisimple (n := n)
  exact ⟨fun h => TensorCat.GrothendieckRing.nonempty_iso_of_mk_eq ℂ h,
    fun ⟨e⟩ => TensorCat.GrothendieckRing.mk_eq_of_iso e⟩

/-- The dimension, the value of a character at the identity matrix. -/
noncomputable def dim : SLn.RepresentationRing n →+* ℤ :=
  FDComod.finrankHom

/-- The dimension of a class is the dimension of the representation. -/
theorem dim_mk (M : Rep n) : dim (cls M) = Module.finrank ℂ M :=
  FDComod.finrankHom_mk M

/-- An element is an irreducible class exactly when it is the class of an irreducible
representation. -/
theorem mem_iff (x : SLn.RepresentationRing n) :
    x ∈ irreducibleClasses n ↔ ∃ M : Rep n, Simple M ∧ x = cls M :=
  Iff.rfl

/-- An irreducible class has positive dimension. -/
theorem dim_pos {x : SLn.RepresentationRing n} (hx : x ∈ irreducibleClasses n) : 0 < dim x := by
  obtain ⟨M, hM, rfl⟩ := (mem_iff x).1 hx
  rw [dim_mk]
  have := FDComod.finrank_ne_zero_of_simple M
  omega

/-- The irreducible classes form a basis over `ℤ`, and products of its members have non-negative
coordinates. -/
theorem exists_basis : ∃ b : Module.Basis (TensorCat.SimpleClass (Rep n)) ℤ
    (SLn.RepresentationRing n), Set.range b = irreducibleClasses n ∧ IsZPlusRing b := by
  obtain ⟨_, _⟩ := isTensor_and_isSemisimple (n := n)
  obtain ⟨b, hb⟩ := TensorCat.GrothendieckRing.exists_basis_range_eq_simpleClasses ℂ (C := Rep n)
  exact ⟨b, hb, TensorCat.GrothendieckRing.isZPlusRing_of_range_eq ℂ (C := Rep n) b hb⟩

/-- The class of the trivial representation is an irreducible class. -/
theorem one_mem : (1 : SLn.RepresentationRing n) ∈ irreducibleClasses n :=
  (mem_iff _).2 ⟨𝟙_ (Rep n), FDComod.simple_of_finrank_eq_one _ FDComod.finrank_tensorUnit,
    TensorCat.GrothendieckRing.mk_unit.symm⟩

/-- Zero is no irreducible class. -/
theorem zero_not_mem : (0 : SLn.RepresentationRing n) ∉ irreducibleClasses n := fun h => by
  simpa using dim_pos h

/-- Minus the trivial class is no irreducible class. -/
theorem neg_one_not_mem : (-1 : SLn.RepresentationRing n) ∉ irreducibleClasses n := fun h => by
  simpa using dim_pos h

/-- Twice the trivial class is no irreducible class. -/
theorem two_not_mem : (2 : SLn.RepresentationRing n) ∉ irreducibleClasses n := by
  intro h
  obtain ⟨b, hb, -⟩ := exists_basis (n := n)
  obtain ⟨a, ha⟩ : (2 : SLn.RepresentationRing n) ∈ Set.range b := hb ▸ h
  obtain ⟨c, hc⟩ : (1 : SLn.RepresentationRing n) ∈ Set.range b := hb ▸ one_mem
  have h2 : b a = (2 : ℤ) • b c := by rw [ha, hc, zsmul_eq_mul, mul_one, Int.cast_ofNat]
  have h1 := congrArg (fun x => b.repr x a) h2
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.smul_apply,
    smul_eq_mul] at h1
  omega

/-- The objects of the Young diagrams with at most `n` rows and `m` boxes. -/
noncomputable def young {m : ℕ} (l : YDn n m) : Rep n :=
  (OqSL.wordPieri (1 : ℂˣ) n (admissible_sq_of_sq_eq_one 1 (one_pow 2))).T m l

/-- The classes of the Young diagrams with at most `n` rows are irreducible. -/
theorem young_mem {m : ℕ} (l : YDn n m) : cls (young l) ∈ irreducibleClasses n := by
  obtain ⟨_, _⟩ := isTensor_and_isSemisimple (n := n)
  exact (mem_iff _).2 ⟨_, (OqSL.wordPieri (1 : ℂˣ) n _).simple_T m l, rfl⟩

/-- The classes of two Young diagrams multiply by the Littlewood–Richardson rule. -/
theorem young_mul {a b : ℕ} (l : YDn n a) (μ : YDn n b) :
    cls (young l) * cls (young μ) =
      ∑ ν : YDn n (a + b), lrNumber l.1 μ.1 ν.1 • cls (young ν) :=
  (TensorCat.GrothendieckRing.mk_tensor _ _).symm.trans
    (OqSL.mk_wordPieri_tensor 1 (admissible_sq_of_sq_eq_one 1 (one_pow 2)) l μ)

/-- The class of the vector representation is irreducible, of dimension `n`. -/
theorem vector_mem [NeZero n] :
    cls (OqSL.vectorComodule (1 : ℂˣ) n) ∈ irreducibleClasses n ∧
      dim (cls (OqSL.vectorComodule (1 : ℂˣ) n)) = n :=
  ⟨(mem_iff _).2 ⟨_, OqSL.VectorComoduleSanity.simple_one n, rfl⟩,
    by rw [dim_mk, OqSL.VectorComoduleSanity.finrank_vectorComodule]⟩

/-- For `n ≥ 2` some irreducible class is not the identity. -/
theorem exists_ne_one (hn : 2 ≤ n) : ∃ x ∈ irreducibleClasses n, x ≠ 1 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨_, (vector_mem (n := n)).1, fun h => ?_⟩
  have h1 := (vector_mem (n := n)).2
  rw [h, map_one] at h1
  omega

/-- A diagram with two boxes has the second box below or right of the first. -/
theorem cells_eq_of_card_eq_two {μ : YoungDiagram} (h : μ.card = 2) :
    μ.cells = {(0, 0), (1, 0)} ∨ μ.cells = {(0, 0), (0, 1)} := by
  have hlt : ∀ c ∈ μ, c.1 < 2 ∧ c.2 < 2 := fun c hc =>
    ⟨h ▸ YoungDiagram.fst_lt_card_of_mem (i := c.1) (j := c.2) hc,
      h ▸ YoungDiagram.snd_lt_card_of_mem (i := c.1) (j := c.2) hc⟩
  obtain ⟨c, d, hcd, hcd'⟩ := Finset.card_eq_two.1 h
  have hc : c ∈ μ := (YoungDiagram.mem_cells _).1 (by simp [hcd'])
  have hd : d ∈ μ := (YoungDiagram.mem_cells _).1 (by simp [hcd'])
  have h0 : ((0, 0) : ℕ × ℕ) ∈ μ.cells :=
    (YoungDiagram.mem_cells _).2 (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc)
  have h11 : ((1, 1) : ℕ × ℕ) ∈ μ → False := fun h1 => by
    have h10 : ((1, 0) : ℕ × ℕ) ∈ μ.cells :=
      (YoungDiagram.mem_cells _).2 (μ.up_left_mem le_rfl (Nat.zero_le _) h1)
    have h01 : ((0, 1) : ℕ × ℕ) ∈ μ.cells :=
      (YoungDiagram.mem_cells _).2 (μ.up_left_mem (Nat.zero_le _) le_rfl h1)
    rw [hcd'] at h0 h10 h01
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h10 h01
    grind
  rw [hcd'] at h0
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨d₁, d₂⟩ := d
  obtain ⟨hb₁, hb₂⟩ : c₁ < 2 ∧ c₂ < 2 := hlt (c₁, c₂) hc
  obtain ⟨hb₃, hb₄⟩ : d₁ < 2 ∧ d₂ < 2 := hlt (d₁, d₂) hd
  interval_cases c₁ <;> interval_cases c₂ <;> interval_cases d₁ <;> interval_cases d₂ <;>
    simp_all [Finset.pair_comm]

/-- The Clebsch–Gordan rule: for `n = 2` the square of the class of the vector representation is
the sum of `1` and an irreducible class of dimension `3`. -/
theorem vector_sq : ∃ x ∈ irreducibleClasses 2, dim x = 3 ∧
    cls (OqSL.vectorComodule (1 : ℂˣ) 2) * cls (OqSL.vectorComodule (1 : ℂˣ) 2) = 1 + x := by
  classical
  obtain ⟨_, _⟩ := isTensor_and_isSemisimple (n := 2)
  let P := OqSL.wordPieri (1 : ℂˣ) 2 (admissible_sq_of_sq_eq_one 1 (one_pow 2))
  have hc : ∀ l : YDn 2 1, l.1.cells = {(0, 0)} := fun l => by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 l.2.1
    have h0 : ((0, 0) : ℕ × ℕ) ∈ l.1.cells := (YoungDiagram.mem_cells _).2
      (l.1.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2)
        ((YoungDiagram.mem_cells _).1 (by simp [hc])))
    rw [hc, Finset.mem_singleton] at h0
    rw [hc, h0]
  have hu1 : ∀ l l' : YDn 2 1, l = l' := fun l l' =>
    Subtype.ext (YoungDiagram.ext ((hc l).trans (hc l').symm))
  have hX : ∃ l : YDn 2 1, cls (OqSL.vectorComodule (1 : ℂˣ) 2) = cls (P.T 1 l) := by
    have h := P.mk_tensor_right P.root
    rw [TensorCat.GrothendieckRing.mk_tensor, TensorCat.GrothendieckRing.mk_eq_of_iso P.unitIso,
      TensorCat.GrothendieckRing.mk_unit, one_mul] at h
    by_cases hne : Nonempty {j // YDn.edge 2 0 P.root j}
    · obtain ⟨j⟩ := hne
      have : Unique {j // YDn.edge 2 0 P.root j} :=
        ⟨⟨j⟩, fun j' => Subtype.ext (hu1 _ _)⟩
      exact ⟨j.1, by rw [Fintype.sum_subsingleton _ j] at h; exact h⟩
    · exfalso
      have : IsEmpty {j // YDn.edge 2 0 P.root j} := not_nonempty_iff.1 hne
      rw [Fintype.sum_empty] at h
      have h1 : cls (OqSL.vectorComodule (1 : ℂˣ) 2) = 0 := h
      exact zero_not_mem (h1 ▸ (vector_mem (n := 2)).1)
  obtain ⟨l, hl⟩ := hX
  have hsum : cls (OqSL.vectorComodule (1 : ℂˣ) 2) * cls (OqSL.vectorComodule (1 : ℂˣ) 2) =
      ∑ j : YDn 2 2, cls (P.T 2 j) := by
    conv_lhs => arg 1; rw [hl]
    refine ((TensorCat.GrothendieckRing.mk_tensor _ _).symm.trans (P.mk_tensor_right l)).trans ?_
    have hedge : ∀ j : YDn 2 2, YDn.edge 2 1 l j := fun j => by
      rw [YDn.edge, ← YoungDiagram.cells_subset_iff, hc l, Finset.singleton_subset_iff]
      rcases cells_eq_of_card_eq_two j.2.1 with h | h <;> simp [h]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hedge) _ _ fun j => rfl
  obtain ⟨e⟩ := OqSL.nonempty_iso_wordPieri_addColumn (1 : ℂˣ)
    (admissible_sq_of_sq_eq_one 1 (one_pow 2)) P.root
  have hcol : cls (P.T 2 P.root.addColumn) = 1 :=
    (TensorCat.GrothendieckRing.mk_eq_of_iso (e ≪≫ P.unitIso)).trans
      TensorCat.GrothendieckRing.mk_unit
  have hd := congrArg dim hsum
  rw [map_mul, (vector_mem (n := 2)).2, map_sum, ← Finset.add_sum_erase _ _
    (Finset.mem_univ P.root.addColumn), hcol, map_one] at hd
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P.root.addColumn), hcol] at hsum
  have hcard : ∀ i ∈ Finset.univ.erase P.root.addColumn,
      ∀ j ∈ Finset.univ.erase P.root.addColumn, i = j := by
    intro i hi j hj
    have hi' := Finset.ne_of_mem_erase hi
    have hj' := Finset.ne_of_mem_erase hj
    have hdiff : ∀ i : YDn 2 2, i ≠ P.root.addColumn → i.1.cells ≠ P.root.addColumn.1.cells :=
      fun i hi h => hi (Subtype.ext (YoungDiagram.ext h))
    have h1 := hdiff i hi'
    have h2 := hdiff j hj'
    apply Subtype.ext
    apply YoungDiagram.ext
    rcases cells_eq_of_card_eq_two i.2.1 with h | h <;>
      rcases cells_eq_of_card_eq_two j.2.1 with h' | h' <;>
      rcases cells_eq_of_card_eq_two P.root.addColumn.2.1 with h'' | h'' <;>
      simp_all
  obtain ⟨i, hi⟩ : (Finset.univ.erase P.root.addColumn).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hd
    norm_num at hd
  have hs : Finset.univ.erase P.root.addColumn = {i} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => hcard j hj i hi⟩
  rw [hs, Finset.sum_singleton] at hd hsum
  refine ⟨cls (P.T 2 i), young_mem i, ?_, hsum⟩
  push_cast at hd
  linarith

/-- For `n = 2` an irreducible representation of dimension `3` exists. -/
theorem exists_dim_three : ∃ x ∈ irreducibleClasses 2, FDComod.finrankHom x = 3 :=
  let ⟨x, hx, h3, _⟩ := vector_sq
  ⟨x, hx, h3⟩

/-- In `O_1(SL_1)` every element is a scalar, its counit. -/
theorem eq_counit_smul_one (a : (OqSL ℂ 1 1).1) :
    a = Coalgebra.counit (R := ℂ) a • 1 := by
  have hx : (OqSL.x 0 0 : (OqSL ℂ 1 1).1) = 1 := by
    have h : qdet (1 : ℂˣ) (OqSL.x : Fin 1 → Fin 1 → (OqSL ℂ 1 1).1) = 1 := OqSL.qdet_x
    rwa [QuantumDeterminant.Sanity.qdet_one] at h
  have hle : Algebra.adjoin ℂ
      (Set.range fun p : Fin 1 × Fin 1 => (OqSL.x p.1 p.2 : (OqSL ℂ 1 1).1)) ≤ ⊥ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact ⟨1, by simp [hx]⟩
  obtain ⟨c, hc⟩ : a ∈ (⊥ : Subalgebra ℂ (OqSL ℂ 1 1).1) :=
    hle (by rw [OqSL.adjoin_range_x]; exact Algebra.mem_top)
  have hc' : a = algebraMap ℂ (OqSL ℂ 1 1).1 c := hc.symm
  rw [hc', Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]

/-- For `n = 1` the group is trivial: `1` is the only irreducible class. -/
theorem eq_singleton_one : irreducibleClasses 1 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 one_mem)
  intro x hx
  obtain ⟨M, hM, rfl⟩ := (mem_iff x).1 hx
  have : TensorCat.IsTensor ℂ (Rep 1) := OqSL.isTensor 1 _
  have hcoact : ∀ v : M, M.coact v = v ⊗ₜ[ℂ] 1 := fun v => by
    have hid : (LinearMap.id : (OqSL ℂ 1 1).1 →ₗ[ℂ] (OqSL ℂ 1 1).1) =
        LinearMap.toSpanSingleton ℂ (OqSL ℂ 1 1).1 1 ∘ₗ Coalgebra.counit :=
      LinearMap.ext eq_counit_smul_one
    have h1 : M.coact v = (LinearMap.id : (OqSL ℂ 1 1).1 →ₗ[ℂ] (OqSL ℂ 1 1).1).lTensor M
        (M.coact v) := by rw [LinearMap.lTensor_id]; rfl
    have h2 : (Coalgebra.counit (R := ℂ)).lTensor M (M.coact v) = v ⊗ₜ[ℂ] 1 :=
      LinearMap.congr_fun M.counit v
    rw [h1, hid, LinearMap.lTensor_comp, LinearMap.comp_apply, h2, LinearMap.lTensor_tmul,
      LinearMap.toSpanSingleton_apply, one_smul]
  obtain ⟨v, hv⟩ : ∃ v : M, v ≠ 0 := by
    have := FDComod.finrank_ne_zero_of_simple M
    have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    exact exists_ne 0
  let f : 𝟙_ (Rep 1) ⟶ M := FDComod.ofHom (LinearMap.toSpanSingleton ℂ M v) (by
    refine LinearMap.ext_ring ?_
    have h1 : (𝟙_ (Rep 1)).coact (1 : ℂ) = (1 : ℂ) ⊗ₜ[ℂ] (1 : (OqSL ℂ 1 1).1) :=
      FDComod.unitObj_coact_apply 1
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, hcoact]
    erw [h1, LinearMap.rTensor_tmul]
    exact congrArg (· ⊗ₜ[ℂ] (1 : (OqSL ℂ 1 1).1)) (one_smul ℂ v).symm)
  have hf : f ≠ 0 := fun h => hv (by
    have h1 := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h) (1 : ℂ)
    exact (one_smul ℂ v).symm.trans h1)
  have : Simple (𝟙_ (Rep 1)) := FDComod.simple_of_finrank_eq_one _ FDComod.finrank_tensorUnit
  have := isIso_of_hom_simple hf
  exact (TensorCat.GrothendieckRing.mk_eq_of_iso (asIso f).symm).trans
    TensorCat.GrothendieckRing.mk_unit

/-- A representation and a right dual of it have the same dimension. -/
theorem finrank_dual (M D : Rep n) [ExactPairing M D] :
    Module.finrank ℂ D = Module.finrank ℂ M := by
  let b := Module.finBasis ℂ M
  have hc := FDComod.isComatrix_coeff M b
  let p : ExactPairing (FDComod.ofMatrix (FDComod.coeff M b) hc)
      (FDComod.ofMatrix (fun i j => HopfAlgebra.antipode ℂ (FDComod.coeff M b j i))
        hc.transpose_antipode) :=
    FDComod.exactPairingOfMatrix _ _ hc hc.transpose_antipode hc.sum_mul_antipode
      hc.sum_antipode_mul
  have e : D ≅ FDComod.ofMatrix (fun i j => HopfAlgebra.antipode ℂ (FDComod.coeff M b j i))
      hc.transpose_antipode :=
    rightDualIso (inferInstance : ExactPairing M D)
      (exactPairingCongrLeft (FDComod.isoOfMatrix M b))
  rw [FDComod.finrank_eq_of_iso e]
  exact Module.finrank_fin_fun ℂ

/-- The class of the one-row diagram with `j` cells in the representation ring of `SL_2`: the
`j`-th symmetric power of the vector representation. -/
noncomputable def V (j : ℕ) : SLn.RepresentationRing 2 :=
  cls (young (YDn.rowLabel 2 one_le_two j))

/-- The diagram with two equal first columns removed has the same class. -/
theorem cls_young_addColumn {m : ℕ} (l : YDn 2 m) :
    cls (young l.addColumn) = cls (young l) := by
  obtain ⟨e⟩ := OqSL.nonempty_iso_wordPieri_addColumn (1 : ℂˣ)
    (admissible_sq_of_sq_eq_one 1 (one_pow 2)) l
  exact TensorCat.GrothendieckRing.mk_eq_of_iso e

/-- The class of a diagram depends on the diagram alone. -/
theorem cls_young_congr {m m' : ℕ} {l : YDn n m} {l' : YDn n m'} (h : l.1 = l'.1) :
    cls (young l) = cls (young l') := by
  obtain rfl : m = m' := by rw [← l.2.1, h, l'.2.1]
  obtain rfl : l = l' := Subtype.ext h
  rfl

/-- `V 0` is the identity. -/
theorem V_zero : V 0 = 1 := by
  have h := (OqSL.wordPieri (1 : ℂˣ) 2 (admissible_sq_of_sq_eq_one 1 (one_pow 2))).root_unique
    (YDn.rowLabel 2 one_le_two 0)
  exact (TensorCat.GrothendieckRing.mk_eq_of_iso (eqToIso (congrArg _ h) ≪≫
    (OqSL.wordPieri (1 : ℂˣ) 2 _).unitIso)).trans TensorCat.GrothendieckRing.mk_unit

/-- Every `V j` is an irreducible class. -/
theorem V_mem (j : ℕ) : V j ∈ irreducibleClasses 2 := young_mem _

/-- The class of a diagram with at most two rows is that of a row. -/
theorem exists_cls_young_eq_V {m : ℕ} (l : YDn 2 m) : ∃ j, cls (young l) = V j := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : 0 < l.1.rowLen (2 - 1)
    · obtain ⟨m', l', hm, hl, -⟩ := YDn.exists_addColumn_eq l h
      obtain ⟨j, hj⟩ := ih m' (by omega) l'
      exact ⟨j, (cls_young_congr hl.symm).trans ((cls_young_addColumn l').trans hj)⟩
    · refine ⟨m, cls_young_congr (YoungDiagram.eq_of_le_of_card_le (fun x hx => ?_) ?_)⟩
      · obtain ⟨a, b⟩ := x
        have h1 : a = 0 := by
          by_contra ha
          have h2 : ((1, 0) : ℕ × ℕ) ∈ l.1 := l.1.up_left_mem (by omega) (Nat.zero_le _) hx
          exact h (YoungDiagram.mem_iff_lt_rowLen.1 h2)
        subst h1
        exact mem_rowDiagram.2
          ⟨rfl, l.2.1 ▸ YoungDiagram.snd_lt_card_of_mem hx⟩
      · change (rowDiagram m).card ≤ _
        rw [card_rowDiagram, l.2.1]

/-- Tensoring with the vector representation: `V (j + 1) * V 1 = V (j + 2) + V j`. -/
theorem V_mul_vector (j : ℕ) :
    V (j + 1) * cls (OqSL.vectorComodule (1 : ℂˣ) 2) = V (j + 2) + V j := by
  classical
  obtain ⟨_, _⟩ := isTensor_and_isSemisimple (n := 2)
  let P := OqSL.wordPieri (1 : ℂˣ) 2 (admissible_sq_of_sq_eq_one 1 (one_pow 2))
  let r : YDn 2 (j + 2) := YDn.rowLabel 2 one_le_two (j + 2)
  let q : YDn 2 (j + 2) := YDn.rowHookLabel 2 le_rfl j
  have hrq : r ≠ q := fun h => by
    have h1 : ((1, 0) : ℕ × ℕ) ∈ q.1 := mem_rowHook.2 (Or.inr rfl)
    rw [← h] at h1
    exact Nat.one_ne_zero (mem_rowDiagram.1 h1).1
  have hq : q.1 = (YDn.rowLabel 2 one_le_two j).addColumn.1 := by
    apply YoungDiagram.eq_of_le_of_card_le
    · intro x hx
      rw [YDn.val_addColumn, YoungDiagram.mem_addColumn_iff_of_colLen_zero_le
        (YDn.rowLabel 2 one_le_two j).2.2]
      obtain ⟨a, b⟩ := x
      rcases mem_rowHook.1 hx with ⟨h1, h2⟩ | h1
      · simp only at h1 h2 ⊢
        refine ⟨by omega, ?_⟩
        rcases b with _ | b
        · exact Or.inl rfl
        · exact Or.inr (mem_rowDiagram.2 ⟨h1, by simp only; omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact ⟨one_lt_two, Or.inl rfl⟩
    · rw [(YDn.rowLabel 2 one_le_two j).addColumn.2.1, q.2.1]
  have hedge : ∀ i : YDn 2 (j + 2), YDn.edge 2 (j + 1) (YDn.rowLabel 2 one_le_two (j + 1)) i ↔
      i ∈ ({r, q} : Finset (YDn 2 (j + 2))) := fun i => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases eq_of_rowDiagram_le h i.2.1 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact rowDiagram_le_succ (j + 1)
      · exact rowDiagram_le_rowHook j
  refine ((TensorCat.GrothendieckRing.mk_tensor _ _).symm.trans
    (P.mk_tensor_right (YDn.rowLabel 2 one_le_two (j + 1)))).trans ?_
  refine (Finset.sum_subtype ({r, q} : Finset (YDn 2 (j + 2))) (fun i => (hedge i).symm)
    (fun i => cls (P.T (j + 2) i))).symm.trans ?_
  rw [Finset.sum_pair hrq]
  exact congrArg₂ (· + ·) rfl ((cls_young_congr hq).trans (cls_young_addColumn _))

/-- `V 1` is the class of the vector representation. -/
theorem vector_eq_V : cls (OqSL.vectorComodule (1 : ℂˣ) 2) = V 1 := by
  classical
  obtain ⟨_, _⟩ := isTensor_and_isSemisimple (n := 2)
  let P := OqSL.wordPieri (1 : ℂˣ) 2 (admissible_sq_of_sq_eq_one 1 (one_pow 2))
  have h1 := P.mk_tensor_right P.root
  rw [TensorCat.GrothendieckRing.mk_tensor, TensorCat.GrothendieckRing.mk_eq_of_iso P.unitIso,
    TensorCat.GrothendieckRing.mk_unit, one_mul] at h1
  have hu : ∀ i : YDn 2 1, i = YDn.rowLabel 2 one_le_two 1 := fun i =>
    Subtype.ext ((eq_colDiagram_one i.2.1).trans (eq_colDiagram_one (card_rowDiagram 1)).symm)
  have hedge : YDn.edge 2 0 P.root (YDn.rowLabel 2 one_le_two 1) := fun x hx => by
    have h0 : x ∈ P.root.1.cells := hx
    rw [Finset.card_eq_zero.1 (show P.root.1.cells.card = 0 from P.root.2.1)] at h0
    exact absurd h0 (Finset.notMem_empty x)
  have : Unique {i // YDn.edge 2 0 P.root i} :=
    ⟨⟨⟨_, hedge⟩⟩, fun i => Subtype.ext (hu _)⟩
  rw [Fintype.sum_unique] at h1
  exact h1.trans (cls_young_congr (congrArg Subtype.val (hu _)))

/-- `V j` has dimension `j + 1`. -/
theorem dim_V (j : ℕ) : dim (V j) = j + 1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · rw [V_zero, map_one]; rfl
    · rw [← vector_eq_V, (vector_mem (n := 2)).2]; rfl
    · have h := congrArg dim (V_mul_vector j)
      rw [map_mul, map_add, ih (j + 1) (by omega), ih j (by omega), (vector_mem (n := 2)).2] at h
      push_cast at h ⊢
      linarith

/-- For `n = 2` the irreducible classes are exactly the classes `V j`. -/
theorem mem_iff_exists_V (x : SLn.RepresentationRing 2) :
    x ∈ irreducibleClasses 2 ↔ ∃ j, x = V j := by
  refine ⟨fun hx => ?_, fun ⟨j, hj⟩ => hj ▸ V_mem j⟩
  obtain ⟨M, hM, rfl⟩ := (mem_iff x).1 hx
  obtain ⟨m, l, ⟨e⟩⟩ := OqSL.exists_iso_wordPieri_of_simple (1 : ℂˣ) 2
    (admissible_sq_of_sq_eq_one 1 (one_pow 2)) M hM
  obtain ⟨j, hj⟩ := exists_cls_young_eq_V l
  exact ⟨j, (TensorCat.GrothendieckRing.mk_eq_of_iso e).trans hj⟩

/-- The Clebsch–Gordan rule for `i ≤ j`. -/
theorem V_mul_V_of_le : ∀ i j : ℕ, i ≤ j →
    V i * V j = ∑ l ∈ Finset.range (i + 1), V (i + j - 2 * l) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro j hij
    rcases i with _ | _ | i
    · simp [V_zero]
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [mul_comm, ← vector_eq_V, V_mul_vector, Finset.sum_range_succ, Finset.sum_range_one]
      congr 1 <;> congr 1 <;> omega
    · have h1 : V (i + 2) * V j = V (i + 1) * V j * V 1 - V i * V j := by
        have h := congrArg (· * V j) (V_mul_vector i)
        simp only [add_mul] at h
        rw [mul_comm (V (i + 1) * V j), ← mul_assoc, mul_comm (V 1), ← vector_eq_V, h,
          add_sub_cancel_right]
      have hstep : ∀ l ∈ Finset.range (i + 2), V (i + 1 + j - 2 * l) * V 1 =
          V (i + 2 + j - 2 * l) + V (i + j - 2 * l) := fun l hl => by
        rw [Finset.mem_range] at hl
        obtain ⟨t, ht⟩ : ∃ t, i + 1 + j - 2 * l = t + 1 := ⟨i + j - 2 * l, by omega⟩
        rw [ht, ← vector_eq_V, V_mul_vector]
        congr 1 <;> congr 1 <;> omega
      rw [h1, ih (i + 1) (by omega) j (by omega), Finset.sum_mul, Finset.sum_congr rfl hstep,
        Finset.sum_add_distrib, ih i (by omega) j (by omega), Finset.sum_range_succ _ (i + 1 + 1),
        Finset.sum_range_succ (fun l => V (i + j - 2 * l)) (i + 1), ← add_assoc,
        add_right_comm, add_sub_cancel_right]
      congr 2
      omega

/-- **The Clebsch–Gordan rule.** In the representation ring of `SL_2` the product of `V i` and
`V j` is the sum of the classes `V (i + j - 2 l)` for `l ≤ min i j`. -/
theorem V_mul_V (i j : ℕ) :
    V i * V j = ∑ l ∈ Finset.range (min i j + 1), V (i + j - 2 * l) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, V_mul_V_of_le i j h]
  · rw [min_eq_right h, mul_comm, V_mul_V_of_le j i h, add_comm j i]

/-- For `n = 2` an irreducible representation and a dual of it have the same class: the
involution of the based ring fixes every member of its basis. -/
theorem cls_dual (M D : Rep 2) [Simple M] [ExactPairing M D] : cls D = cls M := by
  obtain ⟨_, _⟩ := isTensor_and_isSemisimple (n := 2)
  have hD : Simple D := TensorCat.IsMultitensor.simple_of_exactPairing ℂ M D
  obtain ⟨i, hi⟩ := (mem_iff_exists_V _).1 ((mem_iff _).2 ⟨D, hD, rfl⟩)
  obtain ⟨j, hj⟩ := (mem_iff_exists_V _).1 ((mem_iff _).2 ⟨M, ‹_›, rfl⟩)
  have h1 := dim_mk D
  have h2 := dim_mk M
  rw [hi, dim_V] at h1
  rw [hj, dim_V] at h2
  have := finrank_dual M D
  rw [hi, hj, show i = j by omega]

end AlgebraicGroup.SLn.Sanity
