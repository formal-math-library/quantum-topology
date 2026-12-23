import Canon.Lemmas.AdditionalLemmas.FramedCurves.Basic
import Canon.Lemmas.Supplements.FramedPoints.Components

/-!
# Framed points as crossings of curves

A framed object of the one-dimensional bordism category is joined by a path to finitely many
copies of any curve that crosses its box once.

## Main results

* `AdditionalLemmas.FramedCurves.exists_π₀_mk_tuple`: copies of a curve that crosses once are joined by
  a path to unit boxes.
* `AdditionalLemmas.FramedCurves.exists_forall_π₀_mk_eq`: every object is joined by a path to copies of
  all such curves.
-/

open Bundle CategoryTheory HigherBord HigherCat Supplements.FramedPoints Matrix Opposite
open scoped ContDiff Simplicial

noncomputable section

namespace AdditionalLemmas.FramedCurves

variable {r : ℕ} {I : IntSimplex 0 0} {h : ℝ × (Fin (0 + 1) → ℝ) → ℝ} {ι : Type*} [Finite ι]
  {V : Fin 1 → Set ℝ} {hV : ∀ β, IsCut I h (V β)} {hd : Pairwise (Function.onFun Disjoint V)}
  {p : ι → Fin r → ℝ} {hp : Function.Injective p} {f : ι → ℝ} {hf : ∀ i, f i ≠ 0}

/-- The curve `t = h x` takes the value that it has at `y` nowhere else, and this value lies in the
box. -/
structure CrossesAt (I : IntSimplex 0 0) (h : ℝ × (Fin (0 + 1) → ℝ) → ℝ) (U : Set ℝ) (y : ℝ) :
    Prop where
  mem : y ∈ U
  mem_box : (fun _ => h (y, (ExtSimplex.vertex 0).1), ExtSimplex.vertex 0) ∈
    boxFamily fun _ : Fin 1 => I
  eq_of_eq : ∀ x ∈ U, h (x, (ExtSimplex.vertex 0).1) = h (y, (ExtSimplex.vertex 0).1) → x = y

/-- Copies of a curve that crosses the box once are joined by a path to unit boxes. -/
theorem exists_π₀_mk_tuple {y : ℝ} (hy : CrossesAt I h (V 0) y)
    (a : ι → GeneralLinearGroup (Fin 1) ℝ)
    (ha : ∀ i, f i = (a i : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
      deriv (fun x => h (x, (ExtSimplex.vertex 0).1)) y) :
    ∃ q : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (zeroIndex 1))) _⦋0⦌,
      q.1 = (fun _ => IntSimplex.unitFamily 0 0,
        fun _ => ⋃ i, strand (extendZero (r + 1) (Fin.snoc (p i) y)) (a i)) ∧
      SSet.π₀.mk (X := ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (zeroIndex 1)))
        (tuple hV hd hp hf) = SSet.π₀.mk q := by
  obtain ⟨⟨R, hT⟩, -⟩ := (tuple hV hd hp hf).2
  obtain ⟨σ, hI, hG⟩ := hT 0
  obtain ⟨G, hG'⟩ := exists_framed σ
  have hgraph : (framed σ.toPBordSimplex G).graphInf = ⋃ i, curve I h (V 0) (p i) (f i) :=
    hG'.trans hG
  have hobj : tuple hV hd hp hf = object (framed σ.toPBordSimplex G) := by
    refine Subtype.ext (Prod.ext hI.symm (funext fun j => ?_))
    obtain rfl := Subsingleton.elim 0 j
    exact hgraph.symm
  have hc : (fun _ => h (y, (ExtSimplex.vertex 0).1), ExtSimplex.vertex 0) ∈ boxFamily σ.I :=
    hI ▸ hy.mem_box
  have key (x : σ.M) (hx : (x : Total R 1 0).2.1 = fun _ => h (y, (ExtSimplex.vertex 0).1)) :
      ∃ i, extendZero R (x : Total R 1 0).1 = extendZero (r + 1) (Fin.snoc (p i) y) ∧
        G x = a i := by
    let v := (boxEquiv σ.toPBordSimplex x).symm fun _ => 1
    have hv : v.1.2 = fun _ => 1 := (boxEquiv σ.toPBordSimplex x).apply_symm_apply fun _ => 1
    obtain ⟨i, x', hx', w, h1, h2, h3, h4, h5⟩ := Set.mem_iUnion.1
      (hgraph.subset (mem_graphInf_framed.2 ⟨x, v, v.2, rfl⟩))
    have hs : (x : Total R 1 0).2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    simp only [Total.toInf, hs] at h1 h2 h4 h5
    obtain rfl := hy.eq_of_eq x' hx' (congrFun (h2.symm.trans hx) 0)
    have h6 : deriv (fun x => h (x, (ExtSimplex.vertex 0).1)) x' * w = 1 :=
      (congrFun (congrArg Prod.snd h4) 0).symm.trans (congrFun hv 0)
    have h7 : (G x : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = f i * w := by
      have h8 := congrArg (fun z : TotalSpace (EuclideanSpace ℝ (Fin 1))
        (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) => (z.2 : EuclideanSpace ℝ (Fin 1)) 0) h5
      simpa [hv, mulVec, dotProduct] using h8
    refine ⟨i, h1, Units.ext (Matrix.ext fun j j' => ?_)⟩
    obtain rfl := Subsingleton.elim 0 j
    obtain rfl := Subsingleton.elim 0 j'
    rw [h7, ha, mul_assoc, h6, mul_one]
  obtain ⟨ρ, -, -, h3, h4⟩ := exists_edge σ.toPBordSimplex G hc
  refine ⟨object (ρ.spatial fun _ => 1), Prod.ext h3 (funext fun _ =>
    (ρ.graphInf_spatial _).trans (h4.trans (subset_antisymm (Set.iUnion_subset fun x => ?_)
      (Set.iUnion_subset fun i => ?_)))), hobj ▸ π₀_mk_object σ.toPBordSimplex G hc h3
        (funext fun _ => (ρ.graphInf_spatial _).trans h4)⟩
  · obtain ⟨i, h1, h2⟩ := key x.1 x.2
    rw [h1, h2]
    exact Set.subset_iUnion (fun i => strand (extendZero (r + 1) (Fin.snoc (p i) y)) (a i)) i
  · let z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0 :=
      (((extendZero (r + 1) (Fin.snoc (p i) y), fun _ => h (y, (ExtSimplex.vertex 0).1),
        ExtSimplex.vertex 0), (extendZero (r + 1) (Fin.snoc 0 0), fun _ =>
          deriv (fun x => h (x, (ExtSimplex.vertex 0).1)) y * 0)),
            ⟨PUnit.unit, WithLp.toLp 2 fun _ => f i * 0⟩)
    have hz : z ∈ curve I h (V 0) (p i) (f i) :=
      ⟨y, hy.mem, 0, rfl, rfl, hy.mem_box, rfl, rfl⟩
    obtain ⟨x, _, _, hx⟩ := mem_graphInf_framed.1 (hgraph.superset (Set.mem_iUnion.2 ⟨i, hz⟩))
    have h1 : extendZero (r + 1) (Fin.snoc (p i) y) = extendZero R (x : Total R 1 0).1 :=
      congrArg (fun z => z.1.1.1) hx
    replace hx : (x : Total R 1 0).2.1 = fun _ => h (y, (ExtSimplex.vertex 0).1) :=
      (congrArg (fun z => z.1.1.2.1) hx).symm
    obtain ⟨j, h2, h3⟩ := key x hx
    have h4 : i = j := hp (by
      simpa using congrArg Fin.init (extendZero_injective (r + 1) (h1.trans h2)))
    rw [h1, h4, ← h3]
    exact Set.subset_iUnion (fun x : {x : σ.M // (x : Total R 1 0).2.1 = fun _ =>
      h (y, (ExtSimplex.vertex 0).1)} => strand (extendZero R (x.1 : Total R 1 0).1) (G x.1))
        ⟨x, hx⟩

/-- Lines are cut transversally by every interval. -/
theorem isCut_fst (a b : ℝ) (hab : a < b) : IsCut (.const 0 0 a b hab) Prod.fst Set.univ where
  contDiff := contDiff_fst
  isOpen := isOpen_univ
  bounded := ⟨max |a| |b|, fun _ _ _ hx => abs_le_max_abs_abs (hx 0).1.le (hx 0).2.le⟩
  mem_of_mem_closure _ _ _ _ := trivial
  deriv_ne_zero _ x _ _ _ _ := by simp

/-- Lines cross every interval once. -/
theorem crossesAt_fst {a b y : ℝ} (hab : a < b) (hy : y ∈ Set.Ioo a b) :
    CrossesAt (.const 0 0 a b hab) Prod.fst Set.univ y :=
  ⟨trivial, fun _ => hy, fun _ _ h => h⟩

/-- **Every framed object is joined by a path to copies of every curve that crosses the box
once.** -/
theorem exists_forall_π₀_mk_eq
    (q : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (zeroIndex 1))) _⦋0⦌) :
    ∃ (r : ℕ) (ι : Type) (_ : Finite ι) (p : ι → Fin r → ℝ) (a : ι → ℝ),
      Function.Injective p ∧ (∀ i, a i ≠ 0) ∧
      ∀ {I : IntSimplex 0 0} {h : ℝ × (Fin (0 + 1) → ℝ) → ℝ} {V : Fin 1 → Set ℝ}
        (hV : ∀ β, IsCut I h (V β)) (hd : Pairwise (Function.onFun Disjoint V))
        (hp : Function.Injective p) {f : ι → ℝ} (hf : ∀ i, f i ≠ 0) {y : ℝ},
        CrossesAt I h (V 0) y →
        (∀ i, f i = a i * deriv (fun x => h (x, (ExtSimplex.vertex 0).1)) y) →
        SSet.π₀.mk q = SSet.π₀.mk (X := ((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (zeroIndex 1)))
          (tuple hV hd hp hf) := by
  obtain ⟨r, ι, _, p, a, q', hp, hI, hG, h⟩ := exists_unitBoxes q
  have ha (i : ι) : (a i : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 0 := by
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 (a i).isUnit
    rw [Matrix.det_fin_one] at h1
    exact h1.ne_zero
  refine ⟨r, ι, inferInstance, p, _, hp, ha, fun hV hd hp f hf y hy hfy => ?_⟩
  have hab : -(|y| + 1) < |y| + 1 := by linarith [abs_nonneg y]
  have hy' := abs_lt.1 (lt_add_one |y|)
  obtain ⟨q₁, h1, h2⟩ := exists_π₀_mk_tuple (hV := hV) (hd := hd) (hp := hp) (hf := hf) hy a hfy
  have key (z : ℝ) (hz : z ∈ Set.Ioo (-(|y| + 1)) (|y| + 1)) :=
    exists_π₀_mk_tuple (hV := fun _ => isCut_fst _ _ hab) (hd := Subsingleton.pairwise) (hp := hp)
      (hf := ha) (crossesAt_fst hab hz) a (by simp)
  obtain ⟨q₂, h3, h4⟩ := key y hy'
  obtain ⟨q₃, h5, h6⟩ := key 0 ⟨by linarith, by linarith⟩
  obtain rfl : q₁ = q₂ := Subtype.ext (h1.trans h3.symm)
  obtain rfl : q' = q₃ := by
    refine Subtype.ext (Eq.trans (b := (_, _)) (Prod.ext hI (hG.trans (funext fun _ =>
      Set.iUnion_congr fun i => ?_))) h5.symm)
    rw [extendZero_succ _ (Fin.snoc_last _ _)]
    simp
  exact h.trans (h6.symm.trans (h4.trans h2.symm))

end AdditionalLemmas.FramedCurves
