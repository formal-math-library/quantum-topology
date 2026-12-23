import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartTwist
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Preimage

/-!
# The system of functions of chart data over an affine open of the target

Let `g : Y ⟶ X` be a morphism to a separated scheme over a ring, with projective chart data on
`Y` over the ring, and `V` an affine open of `X`. The rings of functions on the intersections of
the charts with the preimage of `V` form a system of `Γ(X, V)`-modules with chart ratios.

## Main definitions

* `AlgebraicGeometry.ProjectiveChartData.system`: the system.
* `AlgebraicGeometry.ProjectiveChartData.chartRatios`: its ratios.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.ProjectiveChartData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} {g : Y ⟶ X} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t) (g) (V : X.Opens)

/-- The intersection of the charts of a set with the preimage of an open. -/
abbrev preimageChart (S : Finset D.index) : Y.Opens :=
  S.inf D.chart ⊓ g ⁻¹ᵁ V

/-- The functions on an intersection of charts with the preimage of `V`, as a ring map. -/
abbrev fromBase (S : Finset D.index) : Γ(X, V) →+* Γ(Y, D.preimageChart g V S) :=
  (g.appLE V (D.preimageChart g V S) inf_le_right).hom

/-- The functions on an intersection of charts with the preimage of `V`, as a module. -/
def systemObj (S : Finset D.index) : ModuleCat.{u} Γ(X, V) :=
  (ModuleCat.restrictScalars (D.fromBase g V S)).obj
    (ModuleCat.of Γ(Y, D.preimageChart g V S) Γ(Y, D.preimageChart g V S))

/-- The inclusion of the preimage charts of a larger set. -/
theorem preimageChart_anti {S T : Finset D.index} (h : S ⊆ T) :
    D.preimageChart g V T ≤ D.preimageChart g V S :=
  inf_le_inf_right _ (Finset.inf_mono h)

/-- Restriction to the preimage charts of a larger set. -/
abbrev restrictChart {S T : Finset D.index} (h : S ⊆ T) :
    Γ(Y, D.preimageChart g V S) →+* Γ(Y, D.preimageChart g V T) :=
  (Y.presheaf.map (homOfLE (D.preimageChart_anti g V h)).op).hom

theorem restrictChart_fromBase {S T : Finset D.index} (h : S ⊆ T) (b : Γ(X, V)) :
    D.restrictChart g V h (D.fromBase g V S b) = D.fromBase g V T b := by
  simp only [restrictChart, fromBase]
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

/-- The system of functions on the intersections of the charts with the preimage of `V`. -/
def system : Finset D.index ⥤ ModuleCat.{u} Γ(X, V) where
  obj S := D.systemObj g V S
  map {S T} h := ModuleCat.ofHom (X := D.systemObj g V S) (Y := D.systemObj g V T)
    { toFun := fun x ↦ D.restrictChart g V h.le x
      map_add' := fun x y ↦ map_add (D.restrictChart g V h.le) x y
      map_smul' := fun b (x : Γ(Y, D.preimageChart g V S)) ↦ by
        show D.restrictChart g V h.le (D.fromBase g V S b * x) =
          D.fromBase g V T b * D.restrictChart g V h.le x
        rw [map_mul, restrictChart_fromBase] }
  map_id S := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    show (Y.presheaf.map (homOfLE _).op).hom (x : Γ(Y, D.preimageChart g V S)) = x
    rw [show (homOfLE (D.preimageChart_anti g V (le_refl S))) = 𝟙 _ from Subsingleton.elim _ _,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {S T R} h h' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    show (Y.presheaf.map (homOfLE _).op).hom (x : Γ(Y, D.preimageChart g V S)) =
      Y.presheaf.map (homOfLE _).op (Y.presheaf.map (homOfLE _).op
        (x : Γ(Y, D.preimageChart g V S)))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- The ratio of `k` to `j` on the intersection of a set of charts with the preimage of `V`. -/
def chartRatio [DecidableEq D.index] (S : Finset D.index) (j k : D.index) :
    Γ(Y, D.preimageChart g V S) :=
  if hj : j ∈ S then
    Y.presheaf.map (homOfLE ((inf_le_left : D.preimageChart g V S ≤ _).trans
      (Finset.inf_le hj))).op (D.ratio j k)
  else 0

instance systemModule (S : Finset D.index) :
    Module Γ(Y, D.preimageChart g V S) ((D.system g V).obj S) :=
  inferInstanceAs (Module Γ(Y, D.preimageChart g V S) Γ(Y, D.preimageChart g V S))

variable [DecidableEq D.index]

theorem restrictChart_chartRatio {S T : Finset D.index} (h : S ⊆ T) {j : D.index} (hj : j ∈ S)
    (k : D.index) :
    D.restrictChart g V h (D.chartRatio g V S j k) = D.chartRatio g V T j k := by
  rw [chartRatio, chartRatio, dif_pos hj, dif_pos (h hj), restrictChart,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

theorem chartRatio_self {S : Finset D.index} {j : D.index} (hj : j ∈ S) :
    D.chartRatio g V S j j = 1 := by
  rw [chartRatio, dif_pos hj, D.ratio_self, map_one]

theorem chartRatio_mul {S : Finset D.index} {j l : D.index} (k : D.index) (hj : j ∈ S)
    (hl : l ∈ S) :
    D.chartRatio g V S j l * D.chartRatio g V S l k = D.chartRatio g V S j k := by
  have hle : D.preimageChart g V S ≤ D.chart j ⊓ D.chart l :=
    le_inf (inf_le_left.trans (Finset.inf_le hj)) (inf_le_left.trans (Finset.inf_le hl))
  have h := congrArg (Y.presheaf.map (homOfLE hle).op) (D.ratio_mul j l k)
  simp only [map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    homOfLE_comp] at h
  simp only [chartRatio, dif_pos hj, dif_pos hl]
  exact h

variable {g V}

/-- Over one chart, the preimage charts of a set are cut out by the product of its ratios. -/
theorem basicOpen_prod_chartRatio {S : Finset D.index} {j : D.index} (hj : j ∈ S) :
    Y.basicOpen (∏ l ∈ S, D.chartRatio g V {j} j l) = D.preimageChart g V S := by
  ext x
  constructor
  · intro hx
    have hxT := Y.basicOpen_le _ hx
    refine ⟨?_, hxT.2⟩
    rw [SetLike.mem_coe, Scheme.mem_basicOpen _ _ _ hxT, map_prod, IsUnit.prod_iff] at hx
    show x ∈ S.inf D.chart
    rw [← SetLike.mem_coe, Opens.coe_finset_inf]
    simp only [Finset.inf_set_eq_iInter, Set.mem_iInter]
    intro l hl
    have h : x ∈ Y.basicOpen (D.chartRatio g V {j} j l) := (Scheme.mem_basicOpen _ _ _ hxT).mpr (hx l hl)
    rw [chartRatio, dif_pos (Finset.mem_singleton_self j), Scheme.basicOpen_res,
      D.basicOpen_ratio] at h
    exact h.2.2
  · intro hx
    have hxS : x ∈ S.inf D.chart := hx.1
    rw [← SetLike.mem_coe, Opens.coe_finset_inf] at hxS
    simp only [Finset.inf_set_eq_iInter, Set.mem_iInter] at hxS
    have hxT : x ∈ D.preimageChart g V {j} := ⟨by simpa using hxS j hj, hx.2⟩
    rw [SetLike.mem_coe, Scheme.mem_basicOpen _ _ _ hxT, map_prod, IsUnit.prod_iff]
    intro l hl
    rw [← Scheme.mem_basicOpen _ _ _ hxT, chartRatio, dif_pos (Finset.mem_singleton_self j),
      Scheme.basicOpen_res, D.basicOpen_ratio]
    exact ⟨hxT, hxS j hj, hxS l hl⟩

variable (s : X ⟶ Spec (.of A)) [IsSeparated s] (hV : IsAffineOpen V) (hs : g ≫ s = t)
include s hV

omit [DecidableEq D.index] in
theorem isAffineOpen_preimageChart_singleton (j : D.index) :
    IsAffineOpen (D.preimageChart g V {j}) := by
  rw [preimageChart, Finset.inf_singleton]
  exact (isAffineOpen_inf_preimage_and_closure_eq_top s g (D.isAffineOpen_chart j) hV).1

include hs in
/-- The functions on a chart over `V` are generated by those of `V` and the ratios. -/
theorem closure_fromBase_chartRatio (j : D.index) :
    Subring.closure (Set.range (D.fromBase g V {j}) ∪
      Set.range (D.chartRatio g V {j} j)) = ⊤ := by
  subst hs
  have hle : D.preimageChart g V {j} ≤ D.chart j ⊓ g ⁻¹ᵁ V :=
    inf_le_inf_right _ (Finset.inf_le (Finset.mem_singleton_self j))
  have hge : D.chart j ⊓ g ⁻¹ᵁ V ≤ D.preimageChart g V {j} :=
    inf_le_inf_right _ (Finset.le_inf fun i hi ↦ (Finset.mem_singleton.mp hi) ▸ le_rfl)
  have hsurj : Function.Surjective (Y.presheaf.map (homOfLE hle).op) := fun x =>
    ⟨Y.presheaf.map (homOfLE hge).op x, by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp,
        show homOfLE (le_refl (D.preimageChart g V {j})) = 𝟙 _ from Subsingleton.elim _ _,
        op_id, CategoryTheory.Functor.map_id]
      rfl⟩
  rw [eq_top_iff, ← Subring.closure_eq_top_of_surjective _ hsurj
    (isAffineOpen_inf_preimage_and_closure_eq_top s g (D.isAffineOpen_chart j) hV).2 subset_rfl,
    Subring.closure_le]
  rw [Set.image_union]
  refine Set.union_subset ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine range_subset_of_closure_eq_top ((Y.presheaf.map (homOfLE
      (hle.trans inf_le_left)).op).hom) (D.closure_eq_top j) ?_ ⟨x, ?_⟩
    · rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩)
      · refine Subring.subset_closure (.inl ⟨baseHom s V a, ?_⟩)
        simp only [baseHom, fromBase, ← ConcreteCategory.comp_apply, Category.assoc,
          Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
      · refine Subring.subset_closure (.inr ⟨k, ?_⟩)
        rw [chartRatio, dif_pos (Finset.mem_singleton_self j)]
    · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine Subring.subset_closure (.inl ⟨x, ?_⟩)
    simp only [fromBase, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

variable (g V) in
/-- The ratios of the system of functions. -/
def chartRatios : GradedCech.ChartRatios (D.system g V) where
  ring S := Γ(Y, D.preimageChart g V S)
  module S := D.systemModule g V S
  smulCommClass S := ⟨fun (r : Γ(Y, D.preimageChart g V S)) b
      (x : Γ(Y, D.preimageChart g V S)) ↦ by
    show r * (D.fromBase g V S b * x) = D.fromBase g V S b * (r * x)
    ring⟩
  ratio S j k := D.chartRatio g V S j k
  ratio_self hj := D.chartRatio_self g V hj
  ratio_mul k hj hl := D.chartRatio_mul g V k hj hl
  res_smul {S T} h {j} hj k (x : Γ(Y, D.preimageChart g V S)) := by
    show D.restrictChart g V h (D.chartRatio g V S j k * x) =
      D.chartRatio g V T j k * D.restrictChart g V h x
    rw [map_mul, restrictChart_chartRatio D g V h hj]
  exists_res_eq {S j} hj (x : Γ(Y, D.preimageChart g V S)) := by
    let h := Finset.singleton_subset_iff.2 hj
    let P := ∏ l ∈ S, D.chartRatio g V {j} j l
    let : Algebra Γ(Y, D.preimageChart g V {j}) Γ(Y, D.preimageChart g V S) :=
      (D.restrictChart g V h).toAlgebra
    have : IsLocalization.Away P Γ(Y, D.preimageChart g V S) :=
      (D.isAffineOpen_preimageChart_singleton s hV j).isLocalization_of_eq_basicOpen P
        (homOfLE (D.preimageChart_anti g V h)) (D.basicOpen_prod_chartRatio hj).symm
    obtain ⟨r, a, ha⟩ := IsLocalization.Away.surj P x
    refine ⟨r, a, ?_⟩
    show D.restrictChart g V h a = (∏ l ∈ S, D.chartRatio g V S j l) ^ r * x
    rw [show D.restrictChart g V h a = x * D.restrictChart g V h P ^ r from ha.symm, mul_comm,
      map_prod]
    simp_rw [restrictChart_chartRatio D g V h (Finset.mem_singleton_self j)]
  exists_smul_eq_zero {S j} hj (y : Γ(Y, D.preimageChart g V {j})) hy := by
    let h := Finset.singleton_subset_iff.2 hj
    let P := ∏ l ∈ S, D.chartRatio g V {j} j l
    let : Algebra Γ(Y, D.preimageChart g V {j}) Γ(Y, D.preimageChart g V S) :=
      (D.restrictChart g V h).toAlgebra
    have : IsLocalization.Away P Γ(Y, D.preimageChart g V S) :=
      (D.isAffineOpen_preimageChart_singleton s hV j).isLocalization_of_eq_basicOpen P
        (homOfLE (D.preimageChart_anti g V h)) (D.basicOpen_prod_chartRatio hj).symm
    obtain ⟨⟨_, r, rfl⟩, hr⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers P)
      Γ(Y, D.preimageChart g V S) y).mp hy
    exact ⟨r, hr⟩
  exists_generators j := by
    refine ⟨1, fun _ ↦ (1 : Γ(Y, D.preimageChart g V {j})), fun p hone hmul ↦ ?_⟩
    let K : Subring Γ(Y, D.preimageChart g V {j}) :=
      { carrier := {r | ∀ z : Γ(Y, D.preimageChart g V {j}), z ∈ p → (r * z : _) ∈ p}
        mul_mem' := fun {a b} ha hb z hz ↦ by rw [mul_assoc]; exact ha _ (hb z hz)
        one_mem' := fun z hz ↦ by rw [one_mul]; exact hz
        add_mem' := fun {a b} ha hb z hz ↦ by rw [add_mul]; exact p.add_mem (ha z hz) (hb z hz)
        zero_mem' := fun z hz ↦ by rw [zero_mul]; exact p.zero_mem
        neg_mem' := fun {a} ha z hz ↦ by rw [neg_mul]; exact p.neg_mem (ha z hz) }
    have hK : Set.range (D.fromBase g V {j}) ∪ Set.range (D.chartRatio g V {j} j) ⊆ K := by
      rintro _ (⟨b, rfl⟩ | ⟨k, rfl⟩) z hz
      · exact p.smul_mem b hz
      · exact hmul k z hz
    have hKtop := (D.closure_fromBase_chartRatio s hV hs j).ge.trans (Subring.closure_le.mpr hK)
    refine eq_top_iff.mpr fun (z : Γ(Y, D.preimageChart g V {j})) _ ↦ ?_
    have h := hKtop (Subring.mem_top z) 1 (hone 0)
    rwa [mul_one] at h

end AlgebraicGeometry.ProjectiveChartData
