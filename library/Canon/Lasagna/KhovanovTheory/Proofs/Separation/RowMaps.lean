/-
The maps of dots, bare annuli and braids on the rows of cables, and their classes.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Rows
import Canon.Lasagna.SphereProduct.Proofs.Shapes.DottedAnnuli
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Operators
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler

/-!
# Maps of rows

A dot on a strand raises the quantum degree of a class of a cable by `2`, a bare annulus and a
braid keep it.  In the cabled homology a braid does not move a class, a bare annulus kills it and
a dotted annulus keeps it, and the part of bidegree `(0, j)` is made of the classes of the rows.

## Main results

* `Lasagna.Theory.strandDot_mem_cableRow`, `Lasagna.Theory.bareMap_mem_cableRow`,
  `Lasagna.Theory.totalMap_mem_cableRow`: the rows, with the versions `_lof_mem_range` for every
  bidegree.
* `Lasagna.CabledHomology.cableClass_totalMap`,
  `Lasagna.CabledHomology.cableClass_bareMap`, `Lasagna.CabledHomology.cableClass_strandDot_bareMap`:
  the classes.
* `Lasagna.CabledHomology.gradedPiece_eq_iSup`: the part of bidegree `(0, j)`.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set AlgebraicTopology

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

variable {R : Type} [CommRing R] {N m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {j : ℤ}

/-- A dot takes one from the Euler characteristic of a surface which is compact and of finite
homology type. -/
theorem eulerCharacteristic_eq_sub_one_of_isDottedOn {K K' : SphereLink}
    {D : Diagram (fun _ : Unit => K) K'}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K'} (h : D.IsDottedOn E)
    (hD : IsCompact D.surface.carrier) (hfin : ∃ n, IsHomologyFinite D.surface.carrier n) :
    eulerCharacteristic E.surface.carrier = eulerCharacteristic D.surface.carrier - 1 := by
  obtain ⟨S, _, _, _, _, _, _, f, _, hf, -, -, -, -, -, hc, -⟩ :=
    E.surface.exists_parametrization'
  exact eulerCharacteristic_sdiff_flatDisc (E.ball none) hD
    (hc ▸ (isCompact_range hf.continuous).isClosed) hfin h.inter
    (h.inter.superset.trans inter_subset_right) h.carrier

/-- An identity layer with a dot has Euler characteristic `-1`. -/
theorem eulerCharacteristic_strandDotting
    {I : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hS : I.surface.HasShape T (Shape.strands k (Shape.constPath k) (Icc (1 / 2) 1)))
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) (cable T k)}
    (h : I.IsDottedOn E) : eulerCharacteristic E.surface.carrier = -1 := by
  have hI : tubeSheets T (fun a : Strand k => a.1) (fun _ r => r) (fun a _ => a.point) (1 / 2) 1 =
      I.surface.carrier := by
    rw [hS.carrier_eq]
    ext x
    rw [Shape.mem_carrier_strands]
    exact ⟨fun ⟨a, t, r, hr, e⟩ => ⟨a, r, hr, t, e⟩, fun ⟨a, r, hr, t, e⟩ => ⟨a, t, r, hr, e⟩⟩
  obtain ⟨hc, hfin, hχ⟩ := tubeSheets_euler T (fun a : Strand k => a.1) (fun _ r => r)
    (fun a _ => a.point) (show (1 / 2 : ℝ) ≤ 1 by norm_num) (fun _ => continuous_id)
    (fun _ => continuous_const) (fun _ r hr => show 0 < r by linarith [hr.1])
    fun a a' r _ r' _ he hi hw => ⟨Strand.point_injective hi hw, he⟩
  rw [hI] at hc hfin hχ
  rw [eulerCharacteristic_eq_sub_one_of_isDottedOn h hc hfin, hχ]
  rfl

namespace Theory

/-- A class of bidegree `d` lies in the range of that bidegree, of any name. -/
theorem lof_mem_range_lof {A : Theory.{0} R N} {p d : ℤ × ℤ} (h : p = d)
    (w : A.space (cable T k) p) :
    DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) p w ∈
      LinearMap.range (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) d) := by
  subst h
  exact LinearMap.mem_range_self _ _

/-- **A dot raises the quantum degree** by `2`. -/
theorem strandDot_lof_mem_range {A : Theory.{0} R 2} (a : Strand k)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    A.strandDot T a x (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) d v) ∈
      LinearMap.range
        (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) (d + (0, 2))) := by
  obtain ⟨I, -, hS, hF, -, -⟩ := (Shape.exists_strandDotting T a).choose_spec
  rw [DirectSum.lof_eq_of, strandDot, dotMap_of, ← DirectSum.lof_eq_of R]
  refine lof_mem_range_lof ?_ _
  rw [Surface.degree, eulerCharacteristic_strandDotting hS hF, Fintype.sum_option]
  ext <;> simp <;> ring

/-- **A dot raises the row** by `2`. -/
theorem strandDot_mem_cableRow {A : Theory.{0} R 2} (a : Strand k)
    (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) {v : ⨁ d, A.space (cable T k) d}
    (hv : v ∈ A.cableRow T k j) : A.strandDot T a x v ∈ A.cableRow T k (j + 2) := by
  obtain ⟨u, rfl⟩ := hv
  have h := strandDot_lof_mem_range a x (0, j) u
  rw [show ((0, j) + (0, 2) : ℤ × ℤ) = (0, j + 2) by simp] at h
  exact h

variable {A : Theory.{0} R N}

/-- **A bare annulus keeps the bidegree.** -/
theorem bareMap_lof_mem_range (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    A.bareMap T k i (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) d v) ∈
      LinearMap.range
        (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T (addPair k i)) q) d) := by
  obtain ⟨D, hb, hS⟩ := Shape.exists_roundLayer T k i
  rw [← A.totalMap_eq_bareMap_of_roundShape D hb hS, DirectSum.lof_eq_of, totalMap_of,
    ← DirectSum.lof_eq_of R]
  refine lof_mem_range_lof ?_ _
  rw [Surface.degree, hS.carrier_eq, Shape.carrier_roundShape, (annuli_euler T k i).2.2]
  simp

/-- **A bare annulus keeps the row.** -/
theorem bareMap_mem_cableRow {v : ⨁ d, A.space (cable T k) d} (hv : v ∈ A.cableRow T k j) :
    A.bareMap T k i v ∈ A.cableRow T (addPair k i) j := by
  obtain ⟨u, rfl⟩ := hv
  exact bareMap_lof_mem_range (0, j) u

/-- **A braid keeps the bidegree.** -/
theorem totalMap_lof_mem_range {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    A.totalMap E (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) d v) ∈
      LinearMap.range (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) d) := by
  rw [DirectSum.lof_eq_of, totalMap_of, ← DirectSum.lof_eq_of R]
  refine lof_mem_range_lof ?_ _
  rw [Surface.degree, hE.eulerCharacteristic_eq]
  simp

/-- **A braid keeps the row.** -/
theorem totalMap_mem_cableRow {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b)
    {v : ⨁ d, A.space (cable T k) d} (hv : v ∈ A.cableRow T k j) :
    A.totalMap E v ∈ A.cableRow T k j := by
  obtain ⟨u, rfl⟩ := hv
  exact totalMap_lof_mem_range hE (0, j) u

end Theory

namespace CabledHomology

variable {A : Theory.{0} R N} {α : Fin m → ℤ}

/-- **A braid does not move a class.** -/
theorem cableClass_totalMap (k : Multiplicity α) {b : CableBraid k.1}
    {E : Diagram (fun _ : Unit => cable T k.1) (cable T k.1)} (hE : E.IsBraid T b) :
    cableClass A T k ∘ₗ A.totalMap E = cableClass A T k := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  simp only [← DirectSum.lof_eq_of R, cableClass_lof]
  refine ((Submodule.Quotient.eq (Submodule.span R (cabledRelators A T α))).2
    (Submodule.subset_span (Or.inl ⟨k, b, E, d, v, hE, rfl⟩))).symm

/-- The class of a value of a dotted diagram between cables. -/
theorem cableClass_dotMap {k l : Multiplicity α}
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1) (cable T l.1))
    {p : ℤ × ℤ} (x : A.space roundUnknot p) (d : ℤ × ℤ) (v : A.space (cable T k.1) d) :
    cableClass A T l (A.dotMap E x (DirectSum.of (fun q => A.space (cable T k.1) q) d v)) =
      mk l.1 l.2 (E.surface.degree N fun b : Option Unit => b.elim p fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim p fun _ => d) fun b => match b with
          | none => x
          | some () => v) := by
  rw [Theory.dotMap_of, ← DirectSum.lof_eq_of R]
  exact cableClass_lof A T l _ _

/-- **A bare annulus kills a class.** -/
theorem cableClass_bareMap (hN : 2 ≤ N) (k : Multiplicity α) (i : Fin m) :
    cableClass A T (k.addPair i) ∘ₗ A.bareMap T k.1 i = 0 := by
  obtain ⟨D, hb, hS⟩ := Shape.exists_roundLayer T k.1 i
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k.1 i
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hU : (U.surface.degree N fun e : Empty => e.elim) = (0, 1 - (N : ℤ)) := by
    rw [Surface.degree, hUc, DotSlide.eulerCharacteristic_flatDisc]
    simp
  have key : ∀ (P : ℤ × ℤ) (u : A.space roundUnknot P), P = (0, 1 - (N : ℤ)) → ∀ d v,
      cableClass A T (k.addPair i)
        (A.dotMap E u (DirectSum.of (fun q => A.space (cable T k.1) q) d v)) = 0 := by
    rintro P u rfl d v
    exact (cableClass_dotMap (l := k.addPair i) E u d v).trans
      ((Submodule.Quotient.mk_eq_zero (Submodule.span R (cabledRelators A T α))).2
        (Submodule.subset_span (Or.inr (Or.inr
          ⟨k, i, E, 1 - (N : ℤ), u, d, v, by omega, hE, rfl⟩))))
  have hmap : A.bareMap T k.1 i = A.dotMap E (A.evaluate U (fun e : Empty => e.elim)
      fun e => e.elim) :=
    (A.totalMap_eq_bareMap_of_roundShape D hb hS).symm.trans
      (A.dotMap_disc_eq_totalMap (hE.isDottedOn hb hS).1 hUc hUf hUn).symm
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  exact (congrArg (cableClass A T (k.addPair i)) (LinearMap.congr_fun hmap _)).trans
    (key _ _ hU d v)

/-- **A dotted annulus keeps a class.** -/
theorem cableClass_strandDot_bareMap (k : Multiplicity α) (i : Fin m)
    {x : A.space roundUnknot (0, (N : ℤ) - 1)} (hx : A.IsDot x) :
    cableClass A T (k.addPair i) ∘ₗ
        (A.strandDot T (Strand.newPos k.1 i) x ∘ₗ A.bareMap T k.1 i) = cableClass A T k := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k.1 i
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  refine (congrArg (cableClass A T (k.addPair i)) (LinearMap.congr_fun
    (A.dotMap_eq_strandDot_comp_bareMap hE Even.zero x).symm _)).trans
    ((cableClass_dotMap (l := k.addPair i) E x d v).trans ?_)
  rw [LinearMap.comp_apply, cableClass_lof]
  exact ((Submodule.Quotient.eq (Submodule.span R (cabledRelators A T α))).2
    (Submodule.subset_span (Or.inr (Or.inl ⟨k, i, E, x, d, v, hx, hE, rfl⟩)))).symm

/-- **The part of bidegree `(0, j)`** is spanned by the classes of the rows `j + n` of the cables
with `n` strands. -/
theorem gradedPiece_eq_iSup {A : Theory.{0} R 2} (j : ℤ) :
    gradedPiece A T α (0, j) = ⨆ k : Multiplicity α,
      (A.cableRow T k.1 (j + ∑ i, ((k.1.1 i : ℤ) + k.1.2 i))).map (cableClass A T k) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun k => ?_)
  · rintro _ ⟨k, hk, d, v, hd, rfl⟩
    obtain rfl : d = (0, j + ∑ i, ((k.1 i : ℤ) + k.2 i)) := by
      rw [Prod.ext_iff] at hd ⊢
      simp only [Prod.fst_add, Prod.snd_add] at hd
      constructor <;> push_cast at hd <;> simp <;> linarith [hd.1, hd.2]
    exact Submodule.mem_iSup_of_mem ⟨k, hk⟩
      ⟨_, LinearMap.mem_range_self _ v, cableClass_lof A T ⟨k, hk⟩ _ v⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨k.1, k.2, _, v, ?_, cableClass_lof A T k _ v⟩
    ext <;> simp <;> ring

end CabledHomology

end Lasagna

end
