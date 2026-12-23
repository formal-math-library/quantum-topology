/-
Invertibility of a transformation at a collar-gluing.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarConstancyEdge
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.RelativeTensor
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks

/-!
# Transformations of excisive functors at collar-gluings

A transformation of excisive functors on `B`-manifolds that is invertible at the two pieces and
at the collar of a collar-gluing is invertible at the glued manifold: a disc-like subset of the
interval is a disjoint union of intervals, each isotopy equivalent to one of the three.

## Main results

* `InfinityCat.isEquivalenceEdge_track_of_edge_end`
* `BManifold.isEquivalenceEdge_track_of_isCollarGluing`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set
open FactorizationHomology.IntervalOp (Fam Disc IsIsotopyEquivalence)

noncomputable section

namespace InfinityCat

/-- Between maps that send an edge to invertible edges, a transformation that is invertible at the
end of the edge is invertible at its start. -/
theorem isEquivalenceEdge_track_of_edge_end {K X : SSet.{1}} [Quasicategory X]
    (h : K ⊗ Δ[1] ⟶ X) (a : K _⦋1⦌)
    (h₀ : IsEquivalenceEdge_o (Edge.mk' ((ι₀ ≫ h).app _ a)))
    (h₁ : IsEquivalenceEdge_o (Edge.mk' ((ι₁ ≫ h).app _ a)))
    (hs : IsEquivalenceEdge_o (Edge.mk' (track h (K.δ 0 a)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (K.δ 1 a))) := by
  obtain ⟨T, T', hT₂, hT₀, hT'₂, hT'₀, hTT'⟩ := exists_triangles_of_edge h a
  rw [yonedaEquiv_component_eq_track] at hT₀ hT'₂
  have hlong := (Canon.isEquivalenceEdge_triangle T (hT₀.symm ▸ hs)).1 (hT₂.symm ▸ h₀)
  exact hT'₂ ▸ (Canon.isEquivalenceEdge_triangle T' (hT'₀.symm ▸ h₁)).2 (hTT' ▸ hlong)

end InfinityCat

namespace FactorizationHomology.IntervalOp

/-- An interval contained in another one with the same end points of the whole interval is isotopy
equivalent to it. -/
theorem IsBasic.isIsotopyEquivalence {J I S : Set ℝ} (hI : IntervalOp.IsBasic J I)
    (hS : IntervalOp.IsBasic J S)
    (h : I ⊆ S) (he : ∀ x ∈ S, IsLeast J x ∨ IsGreatest J x → x ∈ I) :
    IsIsotopyEquivalence J I S :=
  ⟨1, fun _ => I, fun _ => S, fun _ => ⟨hI, hS, h, he⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, (iUnion_const I).symm, (iUnion_const S).symm⟩

end FactorizationHomology.IntervalOp

namespace BManifold

open FactorizationHomology.IntervalOp (isBasic_Icc_iff)

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [hq : IsSymmetricMonoidal q]
  {F G : mfldTensor B P ⟶ V} {h : mfldTensor B P ⊗ Δ[1] ⟶ V}
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌} {f : C(Points M, ℝ)}
  {T : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P}
  {d : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}

/-- A disc-like subset as an object of their category. -/
abbrev discOf {U : Set ℝ} (hU : FactorizationHomology.IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) U) :
    Disc.{0} (Icc (-1 : ℝ) 1) :=
  ULift.up ⟨U, hU⟩

/-- The value of an algebra on one disc-like subset. -/
abbrev valueAt (T : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P)
    {U : Set ℝ} (hU : FactorizationHomology.IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) U) :
    (mfldTensor B P) _⦋0⦌ :=
  T.app _ (nerveEquiv.symm ((Disc.single (Icc (-1 : ℝ) 1)).obj (discOf hU)))

/-- The source of the edge of a morphism of families is the value at its source. -/
theorem δ_one_app_mk₁ {X Y : Fam.{0} (Icc (-1 : ℝ) 1)} (g : X ⟶ Y) :
    (mfldTensor B P).δ 1 (T.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      T.app (op ⦋0⦌) (nerveEquiv.symm X) := by
  refine (δ_naturality_apply T 1 _).symm.trans (congrArg (T.app (op ⦋0⦌)) ?_)
  exact ComposableArrows.ext₀ rfl

/-- The target of the edge of a morphism of families is the value at its target. -/
theorem δ_zero_app_mk₁ {X Y : Fam.{0} (Icc (-1 : ℝ) 1)} (g : X ⟶ Y) :
    (mfldTensor B P).δ 0 (T.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      T.app (op ⦋0⦌) (nerveEquiv.symm Y) := by
  refine (δ_naturality_apply T 0 _).symm.trans (congrArg (T.app (op ⦋0⦌)) ?_)
  exact ComposableArrows.ext₀ rfl

variable [IsManifoldProperty P] [Quasicategory snglrNerve]

/-- A transformation of excisive functors that is invertible at the pieces and at the collar of a
collar-gluing is invertible at the values of its algebra on intervals. -/
theorem isEquivalenceEdge_track_valueAt_isBasic [Quasicategory V] (hf : IsCollarGluing M f)
    (hd : IsCollarAlgebra M f T d)
    (H : ∀ {S : Set ℝ} (hS : FactorizationHomology.IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) S),
      S = Ico (-1) 1 ∨ S = Ioc (-1) 1 ∨ S = Ioo (-1) 1 →
        IsEquivalenceEdge_o (Edge.mk' (track h (valueAt T hS))))
    {I : Set ℝ} (hI : FactorizationHomology.IntervalOp.IsBasic (Icc (-1 : ℝ) 1) I) :
    IsEquivalenceEdge_o (Edge.mk' (track h (valueAt T hI.isDiscLike))) := by
  obtain ⟨S, hS, hsub, hend, hSeq⟩ : ∃ S,
      FactorizationHomology.IntervalOp.IsBasic (Icc (-1 : ℝ) 1) S ∧ I ⊆ S ∧
      (∀ x ∈ S, IsLeast (Icc (-1 : ℝ) 1) x ∨ IsGreatest (Icc (-1 : ℝ) 1) x → x ∈ I) ∧
      (S = Ico (-1) 1 ∨ S = Ioc (-1) 1 ∨ S = Ioo (-1) 1) := by
    have hl : ∀ x, IsLeast (Icc (-1 : ℝ) 1) x ∨ IsGreatest (Icc (-1 : ℝ) 1) x → x = -1 ∨ x = 1 := by
      rintro x (hx | hx)
      · exact Or.inl (hx.unique (isLeast_Icc (by norm_num)))
      · exact Or.inr (hx.unique (isGreatest_Icc (by norm_num)))
    rcases isBasic_Icc_iff.1 hI with ⟨a, ha, ha', rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ |
      ⟨b, hb, hb', rfl⟩
    · refine ⟨Ico (-1) 1, isBasic_Icc_iff.2 (Or.inl ⟨1, by norm_num, le_rfl, rfl⟩),
        Ico_subset_Ico le_rfl ha', fun x hx hx' => ?_, Or.inl rfl⟩
      rcases hl x hx' with rfl | rfl
      · exact ⟨le_rfl, ha⟩
      · exact absurd hx.2 (lt_irrefl _)
    · refine ⟨Ioo (-1) 1, isBasic_Icc_iff.2 (Or.inr (Or.inl ⟨-1, 1, le_rfl, by norm_num, le_rfl,
        rfl⟩)), Ioo_subset_Ioo ha hb, fun x hx hx' => ?_, Or.inr (Or.inr rfl)⟩
      rcases hl x hx' with rfl | rfl
      · exact absurd hx.1 (lt_irrefl _)
      · exact absurd hx.2 (lt_irrefl _)
    · refine ⟨Ioc (-1) 1, isBasic_Icc_iff.2 (Or.inr (Or.inr ⟨-1, le_rfl, by norm_num, rfl⟩)),
        Ioc_subset_Ioc hb le_rfl, fun x hx hx' => ?_, Or.inr (Or.inl rfl)⟩
      rcases hl x hx' with rfl | rfl
      · exact absurd hx.1 (lt_irrefl _)
      · exact ⟨hb', le_rfl⟩
  have hiso := hI.isIsotopyEquivalence hS hsub hend
  have he := isInvertibleEdge_map_inclEdge hf hd I S hiso
  let a := (FactorizationHomology.IntervalOp.inclEdge.{0} hiso.isDiscLike_left
    hiso.isDiscLike_right hiso.subset).map T
  have ha : ∀ F : mfldTensor B P ⟶ V, IsEquivalenceEdge_o (Edge.mk' (F.app _ a.edge)) := fun F =>
    SSet.isEquivalenceEdge_of_edge_eq (e := a.map F) rfl
      ((isInvertibleEdge_iff_isEquivalenceEdge _).1 (he.map F))
  have h₁ : (mfldTensor B P).δ 0 a.edge = valueAt T hS.isDiscLike := a.tgt_eq
  have h₀ : (mfldTensor B P).δ 1 a.edge = valueAt T hI.isDiscLike := a.src_eq
  rw [← h₀]
  exact isEquivalenceEdge_track_of_edge_end h a.edge (ha _) (ha _) (h₁.symm ▸ H _ hSeq)

variable [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]

/-- A transformation of excisive functors that is invertible at the two pieces and at the collar
of a collar-gluing is invertible at the glued manifold. -/
theorem isEquivalenceEdge_track_of_isCollarGluing (hF : IsExcisive B q F) (hG : IsExcisive B q G)
    (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    (hf : IsCollarGluing M f) (hd : IsCollarAlgebra M f T d)
    (H : ∀ {S : Set ℝ} (hS : FactorizationHomology.IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) S),
      S = Ico (-1) 1 ∨ S = Ioc (-1) 1 ∨ S = Ioo (-1) 1 →
        IsEquivalenceEdge_o (Edge.mk' (track h (valueAt T hS)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h M.1)) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hproj : ∀ {m : SimplexCategoryᵒᵖ} (x : (FactorizationHomology.IntervalOp.{0}
      (Icc (-1 : ℝ) 1)).1.obj m), (mfldTensor.proj B P).app m (T.app m x) =
        (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).2.app m x := fun x =>
    congrArg (fun φ : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ NFin.{1} =>
      φ.app _ x) hd.2.1
  have hcc : ∀ {X Y : Fam.{0} (Icc (-1 : ℝ) 1)} (g : X ⟶ Y),
      (∀ j, Y.mem j = ⋃ i, ⋃ (_ : g.down.1 i = some j), X.mem i) →
        IsCoCartesianEdge (mfldTensor.proj B P) (T.app _ (ComposableArrows.mk₁ g)) := fun g hg =>
    isCoCartesianEdge_of_isExhaustive _
      (hd.2.2.2.2.2.1 _ ((Fam.isCoCartesianEdge_mk₁_iff g).2 hg))
  -- at the values on disc-like subsets
  have hval : ∀ U : Disc.{0} (Icc (-1 : ℝ) 1),
      IsEquivalenceEdge_o (Edge.mk' (track h (valueAt T U.down.2))) := by
    rintro ⟨⟨U, hU⟩⟩
    obtain ⟨k, I, hI, hdisj, rfl⟩ := id hU
    let X : Fam.{0} (Icc (-1 : ℝ) 1) := Fam.of fun i => ⟨I i, (hI i).isDiscLike⟩
    let g : X ⟶ (Disc.single (Icc (-1 : ℝ) 1)).obj (discOf hU) :=
      Fam.homMk (fun _ => some (0 : Fin 1))
        ⟨fun i i' _ _ _ hne => hdisj hne, fun i _ _ => subset_iUnion I i⟩
    have hg : IsCoCartesianEdge (mfldTensor.proj B P) (T.app _ (ComposableArrows.mk₁ g)) :=
      hcc g fun j => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact iUnion_congr fun i => Set.ext fun x =>
          ⟨fun hx => mem_iUnion.2 ⟨rfl, hx⟩, fun hx => (mem_iUnion.1 hx).2⟩
    have hX : IsEquivalenceEdge_o (Edge.mk' (track h (T.app _ (nerveEquiv.symm X)))) := by
      refine isEquivalenceEdge_track_of_forall_rho hb _
        ((hproj _).trans (ComposableArrows.ext₀ rfl)) fun i => ?_
      let r : X ⟶ (Disc.single (Icc (-1 : ℝ) 1)).obj (discOf (hI i).isDiscLike) :=
        Fam.homMk (fun j => if j = i then some (0 : Fin 1) else none)
          ⟨fun j j' _ hj hj' hne => hdisj hne,
            fun j _ hj => by
              by_cases e : j = i
              · exact e ▸ subset_rfl
              · simp [e] at hj⟩
      have hr : IsCoCartesianEdge (mfldTensor.proj B P) (T.app _ (ComposableArrows.mk₁ r)) :=
        hcc r fun j => by
          obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          refine subset_antisymm (subset_iUnion_of_subset i ?_) (iUnion₂_subset fun l hl => ?_)
          · exact subset_iUnion_of_subset (if_pos rfl) subset_rfl
          · obtain rfl : l = i := by
              by_contra e
              exact absurd ((if_neg e).symm.trans hl) (by simp)
            exact subset_rfl
      refine ⟨T.app _ (ComposableArrows.mk₁ r), ?_, (hproj _).trans ?_, h₀.symm ▸ hF.1.2 _ hr,
        h₁.symm ▸ hG.1.2 _ hr, ?_⟩
      · exact δ_one_app_mk₁ r
      · exact nerveMap_app_mk₁ (Fam.index (Icc (-1 : ℝ) 1)) r
      · refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) ?_).symm
          (isEquivalenceEdge_track_valueAt_isBasic hf hd H (hI i))
        exact δ_zero_app_mk₁ r
    have hend := isEquivalenceEdge_track_of_isCoCartesianEdge hin hb _ (h₀.symm ▸ hF.1.2 _ hg)
      (h₁.symm ▸ hG.1.2 _ hg) (SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
        (congrArg (track h) (δ_one_app_mk₁ g).symm) hX)
    exact SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (congrArg (track h) (δ_zero_app_mk₁ g)) hend
  -- the two colimit cocones
  obtain ⟨E₀, hE₀⟩ := hF.2 M f hf T d hd
  obtain ⟨E₁, hE₁⟩ := hG.2 M f hf T d hd
  obtain ⟨k₀, x₀, hk₀, hx₀, hc₀⟩ :=
    FactorizationHomology.Bridge.isColimitCocone_containsEnds_of_isRelativeTensorProduct hE₀
  obtain ⟨k₁, x₁, hk₁, hx₁, hc₁⟩ :=
    FactorizationHomology.Bridge.isColimitCocone_containsEnds_of_isRelativeTensorProduct hE₁
  let c := (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι
  have hcι₁ : ι₁ ≫ c = SSet.const M.1 := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, altSliceOver.ι₁_cocone, const_comp, comp_const]
    rfl
  have hvertex : ∀ (K : mfldTensor B P ⟶ V) (k : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
      (underlying q : SSet.{1})) (x : (underlying q : SSet.{1}) _⦋0⦌),
      k ≫ (underlying q).ι = c ≫ K → ι₁ ≫ k = SSet.const x → x.1 = K.app _ M.1 := by
    intro K k x hk hx
    let u₀ : (nerve (Disc.{0} (Icc (-1 : ℝ) 1))) _⦋0⦌ :=
      nerveEquiv.symm ⟨⟨∅, FactorizationHomology.IntervalOp.isDiscLike_empty _⟩⟩
    have e := congrArg (fun t => (t ≫ (underlying q).ι).app (op ⦋0⦌) u₀) hx
    rw [Category.assoc, hk, ← Category.assoc, hcι₁] at e
    simpa using e.symm
  let J := nerveMap Disc.containsEnds.{0}.ι
  refine isEquivalenceEdge_track_of_isColimitCocone hb (J ▷ Δ[1] ≫ c) ?_
    ((vertex_mem_fibre_iff _ _ _).1 M.2) ?_ hc₀ hc₁ ?_ ?_ ?_ ?_ fun a => ?_
  · have hu : (underlying (mfldTensor.proj B P)).ι ≫ mfldTensor.proj B P =
        SSet.const (NFin.pt.{1} 1) := fibre_ι_comp _ _
    rw [Category.assoc, Category.assoc, Category.assoc, hu, comp_const, comp_const, comp_const]
  · rw [ι₁_comp_assoc, hcι₁, comp_const]
  · rw [Category.assoc, hk₀, h₀]
    simp only [c, J, Category.assoc]
  · rw [Category.assoc, hk₁, h₁]
    simp only [c, J, Category.assoc]
  · rw [h₀]; exact hvertex F k₀ x₀ (hk₀.trans (by simp only [c, Category.assoc])) hx₀
  · rw [h₁]; exact hvertex G k₁ x₁ (hk₁.trans (by simp only [c, Category.assoc])) hx₁
  · obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective a
    refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) ?_)
      (hval U.obj)
    rw [ι₀_comp_assoc, ι₀_comp_assoc, ← Category.assoc ι₀, altSliceOver.ι₀_cocone]
    exact (congrArg (fun φ : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ mfldTensor B P =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm U.obj)) hd.2.2.1).symm

end BManifold

end
