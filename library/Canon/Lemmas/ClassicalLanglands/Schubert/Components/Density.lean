import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.Irreducible
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.ClassicalLanglands.Schubert.Components.Families
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.SimpleVertex
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.ArcGenerators

/-!
# Dense components of the intersections of two orbits

Let `y` be dominant. An irreducible component of `S_y ∩ Gr^l` is stable under the integral points of
the torus and of the positive roots. If its points have integral parameters along a simple root, the
integral points of the opposite root keep almost all of them in `S_y`, so they preserve its closure.
If this holds for all simple roots, the component is dense in `Gr^l`.

## Main results

* `HopfAlgebra.CellDatum.loopSMul_torusArcs_mem`: stability under the torus.
* `HopfAlgebra.CellDatum.loopSMul_x_opp_mem_closure`: negative simple roots.
* `HopfAlgebra.CellDatum.arcClasses_subset_closure`: density.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory LaurentSeries
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  [D.P.IsReduced] [Infinite k]

/-- The negative root point of a simple root normalises the points of the other positive roots. -/
theorem x_opp_unipotentRest {j : ι} (hj : j ∈ b.support) (r : LaurentSeries k)
    {u : LoopGroup k H k} (hu : u ∈ D.unipotentRest b j) :
    D.x (D.opp j) r * u * (D.x (D.opp j) r)⁻¹ ∈ D.unipotentRest b j := by
  let := D.P.indexNeg
  refine (Subgroup.closure_le ((D.unipotentRest b j).comap
    (MulAut.conj (D.x (D.opp j) r)).toMonoidHom)).2 ?_ hu
  rintro _ ⟨i, hi, hij, s, rfl⟩
  change D.x (D.opp j) r * D.x i s * (D.x (D.opp j) r)⁻¹ ∈ D.unipotentRest b j
  have hcomm := D.exists_commutator D.exists_addMonoidHom_ne_zero
    (show i ≠ D.opp (D.opp j) by rwa [opp_opp]) r s
  suffices D.x (D.opp j) r * D.x i s * (D.x (D.opp j) r)⁻¹ * (D.x i s)⁻¹ ∈
      D.unipotentRest b j by
    simpa using mul_mem this (Subgroup.subset_closure ⟨i, hi, hij, s, rfl⟩ :
      D.x i s ∈ D.unipotentRest b j)
  refine (Subgroup.closure_le _).2 ?_ hcomm
  rintro _ ⟨l, p, q, c, -, hq, hl, rfl⟩
  obtain ⟨hpos, hlj⟩ := D.isPos_of_root_eq_zsmul_add b hq hi hj hij (z := -p)
    (by rw [hl]; simp [opp])
  exact Subgroup.subset_closure ⟨l, hpos, hlj, _, rfl⟩

/-- A negative simple root point without polar part keeps a loop of the orbit of a dominant
cocharacter `y` with integral parameter in the orbit, unless the constant terms multiply to `-1`. -/
theorem x_opp_mul_mem_semiOrbit {j : ι} (hj : j ∈ b.support) {y : Y} (hy : b.IsDominantCoweight y)
    {r s : LaurentSeries k} (hr : r ∈ degreeGE (k := k) 0) (hs : s ∈ degreeGE (k := k) 0)
    (h0 : 1 + r.coeff 0 * s.coeff 0 ≠ 0) {g : LoopGroup k H k} (hg : g ∈ D.simpleCoset b j y s) :
    D.x (D.opp j) r * g ∈ D.semiOrbit b y := by
  obtain ⟨u, hu, c, hc, rfl⟩ := hg
  obtain ⟨u', hu', c', hc', h⟩ := D.x_opp_mul_tpow b hj hy hr hs (one_mem _) h0
  rw [mul_one] at h
  refine ⟨_, mul_mem (D.unipotentRest_le b j (D.x_opp_unipotentRest b hj r hu))
    (D.unipotentGE_le_loopUnipotent b 0 hu'), _, mul_mem hc' hc, ?_⟩
  calc D.x (D.opp j) r * (u * D.x j s * D.tpow (ofAdd y) * c) =
      D.x (D.opp j) r * u * (D.x (D.opp j) r)⁻¹ *
        (D.x (D.opp j) r * D.x j s * D.tpow (ofAdd y)) * c := by group
    _ = _ := by rw [h]; group

end HopfAlgebra.CellDatum

namespace HopfAlgebra.CellDatum

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι Y : Type*}
  {X : Type u} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- Constants as series. -/
theorem algebraMap_eq_C (c : k) : algebraMap k (LaurentSeries k) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply']
  simp

/-- The translates of a point by the multiples of a root point depend continuously on the scalar. -/
theorem continuous_x_smul (i : ι) (r : LaurentSeries k)
    (z : (loopQuotient k H).obj (CommAlgCat.of k k)) :
    Continuous fun s : (lineFunctor k).obj (CommAlgCat.of k k) =>
      loopSMul (D.x i (algebraMap k (LaurentSeries k) s * r) : LoopGroup k H k) z := by
  have h := continuous_loopSMul_family (k := k) (F := lineFunctor k)
    (fun R s => D.x i (HahnSeries.C (show R from s) *
      mapCoeffAlgHom (Algebra.ofId k R) r : LaurentSeries R)) (fun {R S} φ s => ?_) z
  · convert h using 4 with s
    rw [show Algebra.ofId k k = AlgHom.id k k from Subsingleton.elim _ _]
    exact congrArg₂ (· * ·) (algebraMap_eq_C _) (HahnSeries.ext (funext fun j => rfl))
  · refine (D.map_x (mapCoeffAlgHom φ.hom) i _).trans (congrArg (D.x i) ?_)
    rw [map_mul]
    refine congrArg₂ (· * ·) (HahnSeries.ext (funext fun j => ?_))
      (HahnSeries.ext (funext fun j => ?_))
    · rw [coeff_mapCoeffAlgHom, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
        HahnSeries.coeff_single]
      split_ifs
      · rfl
      · exact map_zero _
    · simp only [coeff_mapCoeffAlgHom]
      exact φ.hom.commutes _

/-- The loop of the torus given by an arc of the group with functions `k[X]`. -/
def torusLoop {R : CommAlgCat.{u} k}
    (a : (arcGroupFunctor k (AddMonoidAlgebra k X) ⋙ forget GrpCat).obj R) : LoopGroup k H R :=
  D.tor ((ofPowerSeriesAlgHom k R : PowerSeries R →* LaurentSeries R).comp
    (((show ArcGroup k (AddMonoidAlgebra k X) R from a).val.ofConv :
      AddMonoidAlgebra k X →* PowerSeries R).comp (AddMonoidAlgebra.of k X)))

/-- These loops are natural in the algebra. -/
theorem loopBaseChange_torusLoop {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (a : (arcGroupFunctor k (AddMonoidAlgebra k X) ⋙ forget GrpCat).obj R) :
    loopBaseChange φ (D.torusLoop a) =
      D.torusLoop ((arcGroupFunctor k (AddMonoidAlgebra k X) ⋙ forget GrpCat).map φ a) := by
  refine (D.map_tor (mapCoeffAlgHom φ.hom) _).trans (congrArg D.tor (MonoidHom.ext fun x => ?_))
  refine HahnSeries.ext (funext fun j => ?_)
  change φ.hom ((HahnSeries.ofPowerSeries ℤ R _).coeff j) = (HahnSeries.ofPowerSeries ℤ S _).coeff j
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact map_zero _
  · rfl

/-- They are the integral points of the torus. -/
theorem exists_torusLoop_eq {g : LoopGroup k H k} (hg : g ∈ D.torusArcs) :
    ∃ a, D.torusLoop (R := CommAlgCat.of k k) a = g := by
  obtain ⟨t, ht, rfl⟩ := hg
  choose f hf using fun x => mem_degreeGE_zero_iff.1 (ht x)
  have hinj : Function.Injective (ofPowerSeriesAlgHom k k) := HahnSeries.ofPowerSeries_injective
  let f' : Multiplicative X →* PowerSeries k := ⟨⟨f, hinj (by rw [hf, map_one, map_one])⟩,
    fun x y => hinj (by rw [hf, map_mul, map_mul, hf, hf])⟩
  refine ⟨(Points.ofAlgHom k _ (AddMonoidAlgebra.lift k _ _ f') :
    ArcGroup k (AddMonoidAlgebra k X) k), congrArg D.tor (MonoidHom.ext fun x => ?_)⟩
  refine Eq.trans (congrArg (ofPowerSeriesAlgHom k k) ?_) (hf x)
  exact AddMonoidAlgebra.lift_of f' x

theorem torusLoop_mem_torusArcs
    (a : (arcGroupFunctor k (AddMonoidAlgebra k X) ⋙ forget GrpCat).obj (CommAlgCat.of k k)) :
    D.torusLoop a ∈ D.torusArcs :=
  ⟨_, fun _ => mem_degreeGE_zero_iff.2 ⟨_, rfl⟩, rfl⟩

/-- The classes of the orbit of `t^l` under the arcs. -/
def arcClasses (l : Y) : Set ((loopQuotient k H).obj (CommAlgCat.of k k)) :=
  {z | ∃ g ∈ (ArcGroup.toLoopGroup k H k).range,
    loopQuotientPoint k H (CommAlgCat.of k k) (g * D.tpow (ofAdd l)) = z}

theorem loopSMul_mem_arcClasses {l : Y} {g : LoopGroup k H k}
    (hg : g ∈ (ArcGroup.toLoopGroup k H k).range)
    {z : (loopQuotient k H).obj (CommAlgCat.of k k)} (hz : z ∈ D.arcClasses l) :
    loopSMul g z ∈ D.arcClasses l := by
  obtain ⟨h, hh, rfl⟩ := hz
  exact ⟨g * h, mul_mem hg hh, by rw [loopSMul_point_ground, mul_assoc]⟩

variable (b : D.P.Base) [Infinite k] [D.P.IsReduced]

omit [Infinite k] in
theorem finite_setOf_one_add_mul_eq_zero (c : k) : {s : k | 1 + s * c = 0}.Finite := by
  refine (Set.finite_singleton (-c⁻¹)).subset fun s (hs : 1 + s * c = 0) => ?_
  have hc : c ≠ 0 := fun h => by simp [h] at hs
  refine mul_right_cancel₀ hc ?_
  rw [neg_mul, inv_mul_cancel₀ hc]
  linear_combination hs

omit [Infinite k] in
theorem coeff_algebraMap_mul (s : k) (r : LaurentSeries k) (n : ℤ) :
    (algebraMap k (LaurentSeries k) s * r).coeff n = s * r.coeff n := by
  rw [algebraMap_eq_C, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

/-- A component of `S_y ∩ Gr^l`, `y` dominant, whose parameter along a simple root `j` is integral
is moved into its closure by the integral points of the root `-j`. -/
theorem loopSMul_x_opp_mem_closure {y l : Y} (hy : b.IsDominantCoweight y)
    (hS : IsLocallyClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b y))
    {Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hZ : Maximal (fun s => IsIrreducible s ∧ s ⊆
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b y ∩ D.arcClasses l) Z)
    {j : ι} (hj : j ∈ b.support)
    (hint : ∀ z ∈ Z, ∃ s ∈ degreeGE (k := k) 0, ∃ g ∈ D.simpleCoset b j y s,
      loopQuotientPoint k H (CommAlgCat.of k k) g = z)
    {r : LaurentSeries k} (hr : r ∈ degreeGE (k := k) 0)
    {z : (loopQuotient k H).obj (CommAlgCat.of k k)} (hz : z ∈ Z) :
    loopSMul (D.x (D.opp j) r : LoopGroup k H k) z ∈ closure Z := by
  obtain ⟨U, C, hU, hC, hUC⟩ := hS
  have hsr : ∀ s : k, algebraMap k (LaurentSeries k) s * r ∈ degreeGE (k := k) 0 :=
    fun s => algebraMap_mul_mem_degreeGE s hr
  let f : (lineFunctor k).obj (CommAlgCat.of k k) → (loopQuotient k H).obj (CommAlgCat.of k k) →
      (loopQuotient k H).obj (CommAlgCat.of k k) :=
    fun s z => loopSMul (D.x (D.opp j) (algebraMap k (LaurentSeries k) s * r) : LoopGroup k H k) z
  have hY : IsIrreducible (Set.image2 f Set.univ Z) :=
    isIrreducible_univ_line.image2 hZ.1.1 (fun z _ => D.continuous_x_smul _ r z)
      fun s _ => continuous_loopSMul _
  -- the translates stay in the arc orbit and in the closure of the semi-infinite orbit
  have hsub : Set.image2 f Set.univ Z ⊆ D.arcClasses l ∩ C := by
    rintro _ ⟨s, -, z, hz, rfl⟩
    refine ⟨D.loopSMul_mem_arcClasses (D.loopRoot_le_range le_rfl (D.x_mem_loopRoot (hsr s)))
      (hZ.1.2 hz).2, ?_⟩
    obtain ⟨a, ha, g, hg, rfl⟩ := hint z hz
    have hCs : IsClosed {s : (lineFunctor k).obj (CommAlgCat.of k k) |
        f s (loopQuotientPoint k H (CommAlgCat.of k k) g) ∈ C} :=
      hC.preimage (D.continuous_x_smul _ r _)
    rcases finite_or_eq_univ_of_isClosed_line hCs with h | h
    swap
    · exact h.ge (Set.mem_univ s)
    have hfin := finite_setOf_one_add_mul_eq_zero (r.coeff 0 * a.coeff 0)
    have hall : ∀ s : k, s ∉ {s : k | 1 + s * (r.coeff 0 * a.coeff 0) = 0} →
        f s (loopQuotientPoint k H (CommAlgCat.of k k) g) ∈ C := fun s h0 => by
      refine (hUC.subset ⟨_, D.x_opp_mul_mem_semiOrbit b hj hy (hsr s) ha ?_ hg, ?_⟩).2
      · rwa [coeff_algebraMap_mul, mul_assoc]
      · exact (loopSMul_point_ground _ _).symm
    exact absurd ((Set.Finite.union (α := k) h hfin).subset fun s _ =>
      (em (s ∈ {s : k | 1 + s * (r.coeff 0 * a.coeff 0) = 0})).elim Or.inr fun h0 =>
        Or.inl (hall s h0)) (Set.infinite_univ (α := k)).not_finite
  have hZY : Z ⊆ Set.image2 f Set.univ Z := fun z hz => ⟨(0 : k), trivial, z, hz, by
    change loopSMul (D.x _ (algebraMap k (LaurentSeries k) 0 * r) : LoopGroup k H k) z = z
    rw [map_zero, zero_mul, D.x_zero, loopSMul_one]⟩
  have hZU : Z ⊆ U := fun z hz => (hUC.subset (hZ.1.2 hz).1).1
  have hmem : Set.image2 f Set.univ Z ∩ U ⊆ Z := by
    refine hZ.2 ⟨⟨hZ.1.1.1.mono (Set.subset_inter hZY hZU), ?_⟩, ?_⟩ (Set.subset_inter hZY hZU)
    · rintro V W hV hW ⟨v, ⟨hv, hvU⟩, hvV⟩ ⟨w, ⟨hw, hwU⟩, hwW⟩
      obtain ⟨x, hx, ⟨hxU, hxV⟩, -, hxW⟩ := hY.2 _ _ (hU.inter hV) (hU.inter hW)
        ⟨v, hv, hvU, hvV⟩ ⟨w, hw, hwU, hwW⟩
      exact ⟨x, ⟨hx, hxU⟩, hxV, hxW⟩
    · exact fun x hx => ⟨hUC ▸ ⟨hx.2, (hsub hx.1).2⟩, (hsub hx.1).1⟩
  refine closure_mono hmem (mem_closure_iff.2 fun V hV hv => ?_)
  obtain ⟨x, hx, hxV, hxU⟩ := hY.2 _ _ hV hU ⟨_, ⟨(1 : k), trivial, z, hz, by
    change loopSMul (D.x _ (algebraMap k (LaurentSeries k) 1 * r) : LoopGroup k H k) z = _
    rw [map_one, one_mul]⟩, hv⟩
    ⟨z, hZY hz, hZU hz⟩
  exact ⟨x, hxV, hx, hxU⟩

variable [IsAlgClosed k] [CharZero k] [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X]

omit [Infinite k] [D.P.IsReduced] [Finite ι] in
/-- The integral points of the torus preserve a component of `S_y ∩ Gr^l`. -/
theorem loopSMul_torusArcs_mem {y l : Y} {Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hZ : Maximal (fun s => IsIrreducible s ∧ s ⊆
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b y ∩ D.arcClasses l) Z)
    {t : LoopGroup k H k} (ht : t ∈ D.torusArcs)
    {z : (loopQuotient k H).obj (CommAlgCat.of k k)} (hz : z ∈ Z) :
    loopSMul (R := CommAlgCat.of k k) t z ∈ Z := by
  have : IsDomain (AddMonoidAlgebra k X) := by
    have : UniqueSums X :=
      (Module.Free.chooseBasis ℤ _).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    exact NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
    AddMonoidAlgebra.finiteType_iff_group_fg.2 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have : Algebra.Smooth k (AddMonoidAlgebra k X) := HopfAlgebra.smooth_of_charZero
  obtain ⟨a, rfl⟩ := D.exists_torusLoop_eq ht
  obtain ⟨a₀, ha₀⟩ := D.exists_torusLoop_eq (one_mem D.torusArcs)
  refine loopSMul_mem_of_maximal hZ (isIrreducible_univ_arcPoints (k := k)
    (H := AddMonoidAlgebra k X)) (η := fun a => D.torusLoop a)
    (continuous_loopSMul_family (fun R a => D.torusLoop a) fun φ a =>
      D.loopBaseChange_torusLoop φ a) (fun a z hz => ⟨?_, ?_⟩) ha₀ a hz
  · obtain ⟨⟨g, hg, rfl⟩, -⟩ := hz
    exact ⟨_, D.torusArcs_mul_mem_semiOrbit b (D.torusLoop_mem_torusArcs a) hg,
      (loopSMul_point_ground _ _).symm⟩
  · exact D.loopSMul_mem_arcClasses (D.torusArcs_le_range (D.torusLoop_mem_torusArcs a)) hz.2

/-- A component of `S_y ∩ Gr^l`, `y` dominant, with integral parameters along all simple roots is
dense in `Gr^l`. -/
theorem arcClasses_subset_closure {y l : Y} (hy : b.IsDominantCoweight y)
    (hS : IsLocallyClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b y))
    {Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hZ : Maximal (fun s => IsIrreducible s ∧ s ⊆
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b y ∩ D.arcClasses l) Z)
    (hint : ∀ j ∈ b.support, ∀ z ∈ Z, ∃ s ∈ degreeGE (k := k) 0, ∃ g ∈ D.simpleCoset b j y s,
      loopQuotientPoint k H (CommAlgCat.of k k) g = z) : D.arcClasses l ⊆ closure Z := by
  have hcl : ∀ g : LoopGroup k H k, (∀ z ∈ Z, loopSMul (R := CommAlgCat.of k k) g z ∈ closure Z) →
      ∀ z ∈ closure Z, loopSMul (R := CommAlgCat.of k k) g z ∈ closure Z := fun g hg z hz => by
    simpa using map_mem_closure (continuous_loopSMul g) hz hg
  have hgen : ∀ i, (b.IsPos i ∨ ∃ j ∈ b.support, i = D.opp j) → ∀ r ∈ degreeGE (k := k) 0,
      ∀ z ∈ closure Z, loopSMul (R := CommAlgCat.of k k) (D.x i r) z ∈ closure Z := by
    intro i hi r hr
    refine hcl _ fun z hz => ?_
    rcases hi with hi | ⟨j, hj, rfl⟩
    · have h := loopSMul_mem_of_maximal hZ (isIrreducible_univ_line (k := k))
        (η := fun s => D.x i (algebraMap k (LaurentSeries k) s * r)) (D.continuous_x_smul i r)
        (fun s z hz => ⟨?_, ?_⟩) (a₀ := (0 : k))
        (by rw [map_zero, zero_mul, D.x_zero]) (1 : k) hz
      · rw [map_one, one_mul] at h
        exact subset_closure h
      · obtain ⟨⟨g, hg, rfl⟩, -⟩ := hz
        exact ⟨_, D.mul_mem_semiOrbit_left b (D.x_mem_loopUnipotent b hi _) hg,
          (loopSMul_point_ground _ _).symm⟩
      · exact D.loopSMul_mem_arcClasses (D.loopRoot_le_range le_rfl
          (D.x_mem_loopRoot (algebraMap_mul_mem_degreeGE _ hr))) hz.2
    · exact D.loopSMul_x_opp_mem_closure b hy hS hZ hj (hint j hj) hr hz
  have hall : ∀ g ∈ (ArcGroup.toLoopGroup k H k).range, ∀ z ∈ closure Z,
      loopSMul (R := CommAlgCat.of k k) g z ∈ closure Z := by
    intro g hg
    rw [D.range_eq_closure b] at hg
    induction hg using Subgroup.closure_induction'' with
    | mem g hg =>
      rcases hg with hg | ⟨i, hi, r, hr, rfl⟩
      · exact hcl _ fun z hz => subset_closure (D.loopSMul_torusArcs_mem b hZ hg hz)
      · exact hgen i hi r hr
    | inv_mem g hg =>
      rcases hg with hg | ⟨i, hi, r, hr, rfl⟩
      · exact hcl _ fun z hz => subset_closure (D.loopSMul_torusArcs_mem b hZ (inv_mem hg) hz)
      · rw [D.x_inv]
        exact hgen i hi _ (neg_mem hr)
    | one => exact fun z hz => by rwa [loopSMul_one]
    | mul g g' _ _ hg hg' => exact fun z hz => by rw [← loopSMul_mul]; exact hg _ (hg' z hz)
  obtain ⟨z, hz⟩ := hZ.1.1.1
  obtain ⟨g, hg, rfl⟩ := (hZ.1.2 hz).2
  rintro _ ⟨h, hh, rfl⟩
  have := hall (h * g⁻¹) (mul_mem hh (inv_mem hg)) _ (subset_closure hz)
  rwa [loopSMul_point_ground, ← mul_assoc, inv_mul_cancel_right] at this

end HopfAlgebra.CellDatum
