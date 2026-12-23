/-
The number of killed classes of each degree of a graded module over `F₂[U]`.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaHomology
import Mathlib.GroupTheory.Index

/-!
# The killed count of a graded module

For a graded module over `F₂[U]` the killed count in degree `x` is the number of classes of degree
`x` killed by `U` times the number of classes of degree `x - 1` modulo multiples of `U`.  It moves
with a graded isomorphism.  For the homology of a complex with `U` onto it is the number of classes
of degree `x` of the homology of the part killed by `U`, the hat homology.

## Main definitions

* `FarFloer.Cosmetic.killedCount`: the count.
* `FarFloer.Cosmetic.killedCycles`, `FarFloer.Cosmetic.killedClasses`: the hat homology of a
  degree.

## Main results

* `FarFloer.Cosmetic.killedCount_add_of_equiv`: it moves with an isomorphism.
* `FarFloer.Cosmetic.killedCount_homologyPiece`: for a complex with `U` onto.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial

namespace FarFloer.Cosmetic

open KnotFloer.SurgeryFormula

section Module

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W]
  [Module (ZMod 2)[X] W]

variable (V) in
/-- Multiplication by the variable. -/
def mulX : V →+ V :=
  DistribSMul.toAddMonoidHom V (Polynomial.X : (ZMod 2)[X])

/-- The value of the multiplication by the variable. -/
theorem mulX_apply (v : V) : mulX V v = (Polynomial.X : (ZMod 2)[X]) • v :=
  rfl

/-- The classes of degree `x` killed by `U`. -/
def killedPieceAt (P : ℤ → AddSubgroup V) (x : ℤ) : AddSubgroup V :=
  P x ⊓ (mulX V).ker

/-- The multiples by `U` of the classes of degree `x + 1`. -/
def multiplesAt (P : ℤ → AddSubgroup V) (x : ℤ) : AddSubgroup V :=
  (P (x + 1)).map (mulX V)

/-- The killed count in degree `x`: the classes of degree `x` killed by `U`, times the classes of
degree `x - 1` modulo the multiples of `U`. -/
def killedCount (P : ℤ → AddSubgroup V) (x : ℤ) : ℕ :=
  Nat.card (killedPieceAt P x) * (multiplesAt P x).relIndex (P (x - 1))

/-- **A graded isomorphism moves the killed count by its shift.** -/
theorem killedCount_add_of_equiv {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}
    (φ : V ≃ₗ[(ZMod 2)[X]] W) {c : ℤ} (hφ : ∀ k v, v ∈ P k ↔ φ v ∈ Q (k + c)) (x : ℤ) :
    killedCount Q (x + c) = killedCount P x := by
  let e : V →+ W := φ.toAddEquiv.toAddMonoidHom
  have he : Function.Injective e := φ.injective
  have hX : ∀ v, mulX W (e v) = e (mulX V v) := fun v => (map_smul φ _ v).symm
  have hP : ∀ k, Q (k + c) = (P k).map e := fun k => by
    ext w
    simp only [AddSubgroup.mem_map]
    refine ⟨fun hw => ⟨φ.symm w, (hφ k _).2 (by rwa [φ.apply_symm_apply]),
      φ.apply_symm_apply w⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact (hφ k v).1 hv
  have hker : killedPieceAt Q (x + c) = (killedPieceAt P x).map e := by
    rw [killedPieceAt, killedPieceAt, hP]
    ext w
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h0⟩
      rw [hX] at h0
      exact ⟨v, ⟨hv, he (h0.trans (map_zero e).symm)⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h0⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, by rw [hX, h0, map_zero]⟩
  have hmul : multiplesAt Q (x + c) = (multiplesAt P x).map e := by
    rw [multiplesAt, multiplesAt, show x + c + 1 = x + 1 + c by ring, hP, AddSubgroup.map_map,
      AddSubgroup.map_map]
    congr 1
    exact AddMonoidHom.ext hX
  rw [killedCount, killedCount, hker, hmul, show x + c - 1 = x - 1 + c by ring, hP,
    AddSubgroup.relIndex_map_map_of_injective _ _ he,
    ← Nat.card_congr ((killedPieceAt P x).equivMapOfInjective e he).toEquiv]

end Module

section Complex

variable {B : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}

variable (U δ gr) in
/-- The cycles of degree `x` killed by `U`. -/
def killedCycles (x : ℤ) : Submodule (ZMod 2) (B →₀ ZMod 2) :=
  supported (ZMod 2) (ZMod 2) {b | gr b = x} ⊓ LinearMap.ker U ⊓ LinearMap.ker δ

variable (U δ) in
/-- The boundaries of the chains killed by `U`. -/
abbrev killedBounds : Submodule (ZMod 2) (B →₀ ZMod 2) :=
  (LinearMap.ker U).map δ

variable (U δ gr) in
/-- The homology in degree `x` of the part killed by `U`. -/
abbrev killedClasses (x : ℤ) : Type _ :=
  killedCycles U δ gr x ⧸ ((killedBounds U δ).comap (killedCycles U δ gr x).subtype :
    Submodule (ZMod 2) (killedCycles U δ gr x))

/-- The conditions on a cycle of degree `x` killed by `U`. -/
theorem mem_killedCycles {x : ℤ} {z : B →₀ ZMod 2} :
    z ∈ killedCycles U δ gr x ↔
      z ∈ supported (ZMod 2) (ZMod 2) {b | gr b = x} ∧ U z = 0 ∧ δ z = 0 := by
  simp only [killedCycles, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

/-- **The killed count of a complex with `U` onto** is the number of classes of that degree of the
homology of the part killed by `U`. -/
theorem killedCount_homologyPiece (hP : IsPlusComplex U δ gr) (x : ℤ) :
    killedCount (homologyPiece U δ gr) x = Nat.card (killedClasses U δ gr x) := by
  classical
  have hc := hP.commute
  have hUd : ∀ v, U (δ v) = δ (U v) := fun v => LinearMap.congr_fun hc.eq v
  have hdeg : ∀ {a b : ℤ} {v : B →₀ ZMod 2}, v ∈ supported (ZMod 2) (ZMod 2) {p | gr p = a} →
      a = b → v ∈ supported (ZMod 2) (ZMod 2) {p | gr p = b} := fun h e => e ▸ h
  set Z := killedCycles U δ gr x with hZ
  -- the inclusion into the classes of the complex
  have hcyc : ∀ z : Z, δ z.1 = 0 := fun z => (mem_killedCycles.1 z.2).2.2
  let i₀ : Z →+ polynomialHomology U δ :=
    AddMonoidHom.mk' (fun z => cycleClass hc z.1 (hcyc z))
      fun a b => FloerAnalysis.PolynomialHomology.cycleClass_add hc _ _ _ _
  have hle : ((killedBounds U δ).comap Z.subtype).toAddSubgroup ≤ i₀.ker := by
    rintro z ⟨u, -, hu⟩
    exact (cycleClass_eq_zero hc (hv := hcyc z)).2 ⟨u, hu⟩
  let i : killedClasses U δ gr x →+ polynomialHomology U δ := QuotientAddGroup.lift _ i₀ hle
  have hi : ∀ z : Z, i (Submodule.Quotient.mk z) = cycleClass hc z.1 (hcyc z) := fun _ => rfl
  have hrange : i.range = killedPieceAt (homologyPiece U δ gr) x := by
    ext a
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨hs, hU, -⟩ := mem_killedCycles.1 z.2
      refine ⟨hi z ▸ cycleClass_mem_piece hc hs, ?_⟩
      show (Polynomial.X : (ZMod 2)[X]) • i _ = 0
      rw [hi, FloerAnalysis.PolynomialHomology.X_smul_cycleClass, cycleClass_eq_zero, hU]
      exact zero_mem _
    · rintro ⟨ha, h0⟩
      replace h0 : (Polynomial.X : (ZMod 2)[X]) • a = 0 := h0
      obtain ⟨z₀, hz₀, hs, rfl⟩ := exists_of_mem_piece hc ha
      rw [FloerAnalysis.PolynomialHomology.X_smul_cycleClass, cycleClass_eq_zero] at h0
      obtain ⟨e, he, hde⟩ := exists_homogeneous_preimage hP.differential_homogeneous
        (apply_mem_supported hP.U_homogeneous hs) (e := x - 1) (by ring) h0
      obtain ⟨e', he', hUe⟩ := exists_homogeneous_preimage hP.U_homogeneous he
        (e := x + 1) (by ring) (hP.surjective e)
      have hmem : z₀ - δ e' ∈ Z := mem_killedCycles.2
        ⟨sub_mem hs (hdeg (apply_mem_supported hP.differential_homogeneous he') (by ring)),
          by rw [map_sub, hUd, hUe, hde, sub_self], by rw [map_sub, hz₀, hP.sq_zero, sub_zero]⟩
      exact ⟨Submodule.Quotient.mk ⟨_, hmem⟩,
        cycleClass_eq hc (hv := hcyc ⟨_, hmem⟩) ⟨-e', by rw [map_neg, sub_sub_cancel_left]⟩⟩
  -- the connecting map on the classes of degree one lower
  choose cyc hcycd hcycs hcycc using fun a : homologyPiece U δ gr (x - 1) =>
    exists_of_mem_piece hc a.2
  choose lift hlifts hliftU using fun a : homologyPiece U δ gr (x - 1) =>
    exists_homogeneous_preimage hP.U_homogeneous (hcycs a) (e := x + 1) (by ring)
      (hP.surjective (cyc a))
  have hdmem : ∀ w ∈ supported (ZMod 2) (ZMod 2) {b | gr b = x + 1}, δ (U w) = 0 → δ w ∈ Z :=
    fun w hw h => mem_killedCycles.2
      ⟨hdeg (apply_mem_supported hP.differential_homogeneous hw) (by ring),
        by rw [hUd, h], hP.sq_zero w⟩
  let conn : ∀ w ∈ supported (ZMod 2) (ZMod 2) {b | gr b = x + 1}, δ (U w) = 0 →
      killedClasses U δ gr x := fun w hw h => Submodule.Quotient.mk ⟨δ w, hdmem w hw h⟩
  have hconn : ∀ w w' hw hw' h h', U w - U w' ∈ LinearMap.range δ →
      conn w hw h = conn w' hw' h' := by
    rintro w w' hw hw' h h' ⟨e, he⟩
    obtain ⟨l, rfl⟩ := hP.surjective e
    refine (Submodule.Quotient.eq _).2 ⟨w - w' - δ l, ?_, ?_⟩
    · show U (w - w' - δ l) = 0
      rw [map_sub, map_sub, hUd, he, sub_self]
    · show δ (w - w' - δ l) = δ w - δ w'
      rw [map_sub, map_sub, hP.sq_zero, sub_zero]
  have hliftd : ∀ a, δ (U (lift a)) = 0 := fun a => by rw [hliftU, hcycd]
  let k : homologyPiece U δ gr (x - 1) →+ killedClasses U δ gr x :=
    AddMonoidHom.mk' (fun a => conn (lift a) (hlifts a) (hliftd a)) fun a b => by
      have h2 : δ (U (lift a + lift b)) = 0 := by
        rw [map_add, map_add, hliftd, hliftd, add_zero]
      have h3 : δ (cyc a + cyc b) = 0 := by rw [map_add, hcycd, hcycd, add_zero]
      have h4 : cycleClass hc (cyc (a + b)) (hcycd _) = cycleClass hc (cyc a + cyc b) h3 := by
        rw [FloerAnalysis.PolynomialHomology.cycleClass_add hc _ _ (hcycd a) (hcycd b), hcycc,
          hcycc, hcycc]
        rfl
      have h5 : U (lift (a + b)) - U (lift a + lift b) ∈ LinearMap.range δ := by
        rw [map_add, hliftU, hliftU, hliftU]
        exact FloerAnalysis.PolynomialHomology.sub_mem_range hc h4
      exact (hconn _ _ (hlifts _) (add_mem (hlifts a) (hlifts b)) (hliftd _) h2 h5).trans
        (congrArg Submodule.Quotient.mk (Subtype.ext (map_add δ (lift a) (lift b))))
  have hk_ker : k.ker = (multiplesAt (homologyPiece U δ gr) x).addSubgroupOf
      (homologyPiece U δ gr (x - 1)) := by
    ext a
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, multiplesAt, AddSubgroup.mem_map]
    constructor
    · intro h
      obtain ⟨u, hu, hdu⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
      replace hu : U u = 0 := hu
      replace hdu : δ u = δ (lift a) := hdu
      have hd' : δ (u.filter (gr · = x + 1)) = δ (lift a) := by
        rw [← filter_apply hP.differential_homogeneous, hdu, add_neg_cancel_right]
        exact filter_eq_of_mem_supported
          (hdeg (apply_mem_supported hP.differential_homogeneous (hlifts a)) (by ring))
      refine ⟨cycleClass hc (lift a - u.filter (gr · = x + 1))
          (by rw [map_sub, hd', sub_self]),
        cycleClass_mem_piece hc (sub_mem (hlifts a) (filter_mem_degree u _)), ?_⟩
      rw [mulX_apply, FloerAnalysis.PolynomialHomology.X_smul_cycleClass, ← hcycc a]
      refine cycleClass_eq hc ?_
      rw [map_sub, ← filter_apply hP.U_homogeneous, hu, Finsupp.filter_zero, sub_zero, hliftU,
        sub_self]
      exact zero_mem _
    · rintro ⟨b, hb, hba⟩
      obtain ⟨y, hy, hys, rfl⟩ := exists_of_mem_piece hc hb
      replace hba : (Polynomial.X : (ZMod 2)[X]) • cycleClass hc y hy = a := hba
      rw [FloerAnalysis.PolynomialHomology.X_smul_cycleClass, ← hcycc a] at hba
      refine (hconn _ y (hlifts _) hys (hliftd a) (by rw [← hUd, hy, map_zero]) ?_).trans ?_
      · rw [hliftU]
        exact neg_sub (U y) (cyc a) ▸ neg_mem
          (FloerAnalysis.PolynomialHomology.sub_mem_range hc hba)
      · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨0, map_zero U, (map_zero δ).trans hy.symm⟩
  have hexact : i.ker = k.range := by
    ext c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨hs, hU, -⟩ := mem_killedCycles.1 z.2
    rw [AddMonoidHom.mem_ker, hi, cycleClass_eq_zero]
    constructor
    · intro hr
      obtain ⟨w, hw, hwz⟩ := exists_homogeneous_preimage hP.differential_homogeneous hs
        (e := x + 1) (by ring) hr
      have hUw : δ (U w) = 0 := by rw [← hUd, hwz, hU]
      let a : homologyPiece U δ gr (x - 1) := ⟨cycleClass hc (U w) hUw,
        cycleClass_mem_piece hc (hdeg (apply_mem_supported hP.U_homogeneous hw) (by ring))⟩
      refine ⟨a, (hconn _ w (hlifts a) hw (hliftd a) hUw ?_).trans
        (congrArg _ (Subtype.ext hwz))⟩
      rw [hliftU]
      exact FloerAnalysis.PolynomialHomology.sub_mem_range hc (hw := hUw) (hcycc a)
    · rintro ⟨a, ha⟩
      obtain ⟨u, -, hu⟩ := (Submodule.Quotient.eq _).1 ha
      replace hu : δ u = δ (lift a) - z.1 := hu
      exact ⟨lift a - u, by rw [map_sub, hu, sub_sub_cancel]⟩
  rw [← i.ker.card_mul_index, AddSubgroup.index_ker, hexact, ← AddSubgroup.index_ker, hk_ker,
    hrange, killedCount, AddSubgroup.relIndex, mul_comm]

end Complex

end FarFloer.Cosmetic

end
