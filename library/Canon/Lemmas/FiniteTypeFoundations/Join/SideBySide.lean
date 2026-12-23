import Canon.Lemmas.FiniteTypeFoundations.Join.GluingBridge
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin
import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.StrandChord.GluePull

/-!
# Lifts side by side

Placing two open diagrams side by side commutes with the symmetrisation, and on series of chord
diagrams it is the product of the two series moved to disjoint strands. So lifts placed side by
side are lifts, and among diagrams with coloured legs they are the product of the two lifts.

## Main definitions and results

* `FiniteTypeFoundations.sideSeries`: two series of open diagrams side by side.
* `FiniteTypeFoundations.isSymmetrizedLift_sideSeries`: it gives lifts.
* `FiniteTypeFoundations.ofOpenSeries_sideSeries`: it is the product of the two.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram StrandChord

variable {X Y Z : Type}

/-- The stacking of the permuted parts. -/
theorem iso_stack_permLegs_sumCongr {κ : X → SiteKind} (D E : TangleDiagram X)
    (π : Equiv.Perm D.L) (τ : Equiv.Perm E.L) :
    TangleDiagram.Iso κ ((D.stack E).permLegs (Equiv.sumCongr π τ))
      ((D.permLegs π).stack (E.permLegs τ)) := by
  refine TangleDiagram.Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _
  change ((D.legs t).map π).map Sum.inl ++ ((E.legs t).map τ).map Sum.inr =
    ((D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr).map (Equiv.sumCongr π τ)
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  rfl

/-- The site of a leg of the first diagram. -/
theorem site_stack_inl (D E : TangleDiagram X) (l : D.L) :
    (D.stack E).site (Sum.inl l) = D.site l :=
  (D.stack E).site_eq_of_mem
    (List.mem_append_left _ (List.mem_map.2 ⟨l, D.mem_legs_site l, rfl⟩))

/-- The site of a leg of the second diagram. -/
theorem site_stack_inr (D E : TangleDiagram X) (l : E.L) :
    (D.stack E).site (Sum.inr l) = E.site l :=
  (D.stack E).site_eq_of_mem
    (List.mem_append_right _ (List.mem_map.2 ⟨l, E.mem_legs_site l, rfl⟩))

/-- Intervals and colours without link relations stack. -/
theorem interval_or_asterisk {closed : X → Bool} (h : ∀ x, closed x = false) (x : X) :
    skeletonKinds closed x = SiteKind.interval ∨ skeletonKinds closed x = SiteKind.asterisk :=
  Or.inl (by simp [skeletonKinds, h x])

variable [Fintype X] [DecidableEq X]

/-- **Symmetrisation of two diagrams on disjoint sets of colours.** -/
theorem intervalEquiv_stack_of_disjoint (D E : TangleDiagram X)
    (h : ∀ s, D.legs s = [] ∨ E.legs s = []) :
    intervalEquiv (TangleSpace.of ℚ (fun _ : X => SiteKind.asterisk) (D.stack E)) =
      TangleSpace.stack ℚ (skeletonKinds fun _ : X => false) (interval_or_asterisk fun _ => rfl)
        (intervalEquiv (TangleSpace.of ℚ _ D)) (intervalEquiv (TangleSpace.of ℚ _ E)) := by
  classical
  have hnum : ∀ s, (((D.stack E).numLegs s).factorial : ℚ)⁻¹ =
      ((D.numLegs s).factorial : ℚ)⁻¹ * ((E.numLegs s).factorial : ℚ)⁻¹ := fun s => by
    change ((((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr :
      List (D.L ⊕ E.L))).length.factorial : ℚ)⁻¹ = _
    simp only [TangleDiagram.numLegs]
    rcases h s with h' | h' <;> simp [h']
  have hperm : ∑ π ∈ legPerms (D.stack E) (Finset.univ : Finset X).toList,
      TangleSpace.of ℚ (skeletonKinds fun _ : X => false) ((D.stack E).permLegs π.symm) =
      ∑ q ∈ legPerms D (Finset.univ : Finset X).toList ×ˢ legPerms E (Finset.univ : Finset X).toList,
        TangleSpace.stack ℚ (skeletonKinds fun _ : X => false) (interval_or_asterisk fun _ => rfl)
          (TangleSpace.of ℚ _ (D.permLegs q.1.symm)) (TangleSpace.of ℚ _ (E.permLegs q.2.symm)) := by
    refine (Finset.sum_bij (fun q _ => Equiv.sumCongr q.1 q.2) (fun q hq => ?_) ?_ ?_ ?_).symm
    · rw [Finset.mem_product] at hq
      refine mem_legPerms.mpr fun x => ⟨?_, fun hx => absurd (Finset.mem_toList.mpr
        (Finset.mem_univ _)) hx⟩
      rcases x with x | x
      · exact (site_stack_inl D E _).trans
          (((mem_legPerms.mp hq.1 x).1).trans (site_stack_inl D E x).symm)
      · exact (site_stack_inr D E _).trans
          (((mem_legPerms.mp hq.2 x).1).trans (site_stack_inr D E x).symm)
    · intro a _ b _ hab
      exact Prod.ext (Equiv.ext fun x => Sum.inl_injective (Equiv.congr_fun hab (Sum.inl x)))
        (Equiv.ext fun x => Sum.inr_injective (Equiv.congr_fun hab (Sum.inr x)))
    · intro π hπ
      have hπ' := fun x => (mem_legPerms.mp hπ x).1
      have hmaps : Set.MapsTo π (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨x, rfl⟩
        have hs := hπ' (Sum.inl x)
        rcases hc : π (Sum.inl x) with y | y
        · exact ⟨y, rfl⟩
        · replace hs : E.site y = D.site x := ((site_stack_inr D E y).symm.trans
            ((congrArg (D.stack E).site hc).symm.trans hs)).trans (site_stack_inl D E x)
          have hy := E.mem_legs_site y
          have hx := D.mem_legs_site x
          rw [hs] at hy
          rcases h (D.site x) with h' | h'
          · rw [h'] at hx; cases hx
          · rw [h'] at hy; cases hy
      obtain ⟨⟨σ, τ⟩, rfl⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
      refine ⟨(σ, τ), Finset.mem_product.mpr ⟨mem_legPerms.mpr fun x => ⟨?_, fun hx =>
        absurd (Finset.mem_toList.mpr (Finset.mem_univ _)) hx⟩, mem_legPerms.mpr fun x => ⟨?_,
          fun hx => absurd (Finset.mem_toList.mpr (Finset.mem_univ _)) hx⟩⟩, rfl⟩
      · exact (site_stack_inl D E (σ x)).symm.trans ((hπ' (Sum.inl x)).trans (site_stack_inl D E x))
      · exact (site_stack_inr D E (τ x)).symm.trans ((hπ' (Sum.inr x)).trans (site_stack_inr D E x))
    · intro q _
      refine (TangleSpace.stack_of_of _ _ _ _ _).trans ?_
      refine (TangleSpace.of_iso (k := ℚ) (iso_stack_permLegs_sumCongr
        (κ := skeletonKinds fun _ : X => false) D E q.1.symm q.2.symm)).trans ?_
      refine congrArg (fun π => TangleSpace.of ℚ (skeletonKinds fun _ : X => false)
        ((D.stack E).permLegs π)) (Equiv.ext fun x => ?_)
      rcases x with x | x <;> rfl
  rw [intervalEquiv_of, intervalEquiv_of, intervalEquiv_of, hperm, Finset.prod_congr rfl
    (fun s _ => hnum s), Finset.prod_mul_distrib, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, mul_comm, Finset.sum_product, map_sum]
  simp only [map_sum, LinearMap.sum_apply]
  exact congrArg _ Finset.sum_comm

variable [Fintype Y] [DecidableEq Y]

/-- The pieces that move `Y` into a larger set of components along `e`. -/
def embedPieces (e : Y → X) (x : X) : List Y :=
  (Finset.univ.filter fun y => e y = x).toList

omit [Fintype X] [DecidableEq Y] in
theorem isJoining_embedPieces (e : Y → X) :
    IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : X => false)
      (embedPieces e) :=
  ⟨⟨fun x => Finset.nodup_toList _, fun x x' hne y hy hy' => hne (by
      simp only [embedPieces, Finset.mem_toList, Finset.mem_filter] at hy hy'
      exact hy.2.symm.trans hy'.2),
    fun y => ⟨e y, by simp [embedPieces]⟩⟩,
    fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩

variable {e : Y → X} (he : Function.Injective e)
include he

omit [Fintype X] in
theorem embedPieces_apply (y : Y) : embedPieces e (e y) = [y] := by
  rw [embedPieces, show (Finset.univ.filter fun z => e z = e y) = {y} from
    Finset.ext fun z => by simp [he.eq_iff]]
  exact Finset.toList_singleton y

/-- **Symmetrisation commutes with adding components.** -/
theorem intervalEquiv_join_embedPieces (D : TangleDiagram Y) :
    intervalEquiv (TangleSpace.of ℚ (fun _ : X => SiteKind.asterisk)
        (D.join (embedPieces e) (isJoining_embedPieces e).toIsCutting)) =
      joinSpace ℚ (isJoining_embedPieces e) (intervalEquiv (TangleSpace.of ℚ _ D)) := by
  classical
  set J := D.join (embedPieces e) (isJoining_embedPieces e).toIsCutting with hJ
  have hsite : ∀ l : D.L, J.site l = e (D.site l) := fun l => J.site_eq_of_mem
    (List.mem_flatMap.mpr ⟨_, by rw [embedPieces_apply he]; exact List.mem_singleton_self _,
      D.mem_legs_site l⟩)
  have hlegs : ∀ y, J.numLegs (e y) = D.numLegs y := fun y => by
    change (((embedPieces e (e y)).flatMap D.legs)).length = (D.legs y).length
    rw [embedPieces_apply he]
    simp
  have hzero : ∀ x, x ∉ Finset.univ.image e → ((J.numLegs x).factorial : ℚ)⁻¹ = 1 := fun x hx => by
    have : embedPieces e x = [] := by
      rw [embedPieces, Finset.toList_eq_nil, Finset.filter_eq_empty_iff]
      exact fun y _ hy => hx (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
    change ((((embedPieces e x).flatMap D.legs)).length.factorial : ℚ)⁻¹ = 1
    rw [this]
    simp
  have hperms : legPerms J (Finset.univ : Finset X).toList =
      legPerms D (Finset.univ : Finset Y).toList := Finset.ext fun (π : Equiv.Perm D.L) => by
    refine mem_legPerms.trans (Iff.trans ?_ mem_legPerms.symm)
    refine forall_congr' fun l => and_congr ?_ ?_
    · exact (iff_of_eq (congrArg₂ (· = ·) (hsite (π l)) (hsite l))).trans he.eq_iff
    · exact iff_of_true (fun hx => absurd (Finset.mem_toList.mpr (Finset.mem_univ _)) hx)
        (fun hx => absurd (Finset.mem_toList.mpr (Finset.mem_univ _)) hx)
  rw [intervalEquiv_of, intervalEquiv_of, map_smul, map_sum, hperms,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)) (fun x _ hx => hzero x hx),
    Finset.prod_image he.injOn]
  simp only [hlegs, joinSpace_of]
  refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := (D.permLegs π.symm).join (embedPieces e) (isJoining_embedPieces e).toIsCutting)
    (E := J.permLegs (Equiv.symm (π : Equiv.Perm D.L))) (Equiv.refl D.V) (Equiv.refl D.L)
    (fun a => ?_) fun x => SiteKind.SameLegs.of_eq _ ?_)
  · rcases a with a | a <;>
      · simp only [TangleDiagram.join, TangleDiagram.permLegs, J]
        have hid : ∀ z : D.V × Fin 3 ⊕ D.L, ((Equiv.refl D.V).prodCongr
            (Equiv.refl (Fin 3))).sumCongr (Equiv.refl D.L) z = z := fun z => by
          rcases z <;> rfl
        exact (congrArg D.graph.pair (hid _)).trans (hid _).symm
  · change ((embedPieces e x).flatMap D.legs).map π.symm =
      ((embedPieces e x).flatMap fun y => (D.legs y).map π.symm).map id
    rw [List.map_id]
    exact List.map_flatMap

omit [Fintype X] in
/-- A chord series moved to more strands is the series with components added. -/
theorem chordsToJacobi_pull_embed {R : Type*} [CommRing R] {f : X → Option Y} (hf : ∀ x y, f x = some y ↔ e y = x)
    [Fintype X] (a : ChordAlgebra R Y) :
    chordsToJacobi R (fun _ : X => false) (ChordAlgebra.pull R f a) =
      joinSpace R (isJoining_embedPieces e) (chordsToJacobi R (fun _ => false) a) := by
  rw [ChordAlgebra.pull_eq_glue_of_injective hf]
  refine chordsToJacobi_glue (fun a b hab => he (Prod.mk.inj hab).1) _ (fun x y hy => ?_)
    (fun x => ⟨_, SiteKind.SameLegs.refl _ _, ?_⟩) R a
  · simp only [embedPieces, Finset.mem_toList, Finset.mem_filter] at hy
    exact hy.2
  · have : (embedPieces e x).length ≤ 1 := by
      rw [embedPieces, Finset.length_toList, Finset.card_le_one]
      intro u hu v hv
      simp only [Finset.mem_filter] at hu hv
      exact he (hu.2.trans hv.2.symm)
    match embedPieces e x, this with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _

omit he

variable [Fintype Z] [DecidableEq Z]

/-- Two open diagrams side by side. -/
def sideSpace :
    TangleSpace ℚ (fun _ : Y => SiteKind.asterisk) →ₗ[ℚ]
      TangleSpace ℚ (fun _ : Z => SiteKind.asterisk) →ₗ[ℚ]
        TangleSpace ℚ (fun _ : Y ⊕ Z => SiteKind.asterisk) :=
  ((TangleSpace.stack ℚ (skeletonKinds fun _ : Y ⊕ Z => false)
      (interval_or_asterisk fun _ => rfl)).compl₁₂
    ((joinSpace ℚ (isJoining_embedPieces (Sum.inl : Y → Y ⊕ Z))).comp intervalEquiv.toLinearMap)
    ((joinSpace ℚ (isJoining_embedPieces (Sum.inr : Z → Y ⊕ Z))).comp
      intervalEquiv.toLinearMap)).compr₂ intervalEquiv.symm.toLinearMap

/-- Two diagrams side by side, as one open diagram. -/
theorem sideSpace_of (D : TangleDiagram Y) (E : TangleDiagram Z) :
    sideSpace (TangleSpace.of ℚ _ D) (TangleSpace.of ℚ _ E) =
      TangleSpace.of ℚ (fun _ : Y ⊕ Z => SiteKind.asterisk)
        ((D.join _ (isJoining_embedPieces (Sum.inl : Y → Y ⊕ Z)).toIsCutting).stack
          (E.join _ (isJoining_embedPieces (Sum.inr : Z → Y ⊕ Z)).toIsCutting)) := by
  change intervalEquiv.symm _ = _
  rw [LinearEquiv.symm_apply_eq, intervalEquiv_stack_of_disjoint,
    intervalEquiv_join_embedPieces Sum.inl_injective,
    intervalEquiv_join_embedPieces Sum.inr_injective]
  · rfl
  rintro (y | z)
  · exact Or.inr (List.flatMap_eq_nil_iff.mpr fun z hz => by
      simp [embedPieces] at hz)
  · exact Or.inl (List.flatMap_eq_nil_iff.mpr fun y hy => by
      simp [embedPieces] at hy)

/-- Side by side, among diagrams with coloured legs, is the product. -/
theorem ofOpenSpace_sideSpace (x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk))
    (y : TangleSpace ℚ (fun _ : Z => SiteKind.asterisk)) :
    ofOpenSpace (Y ⊕ Z) (sideSpace x y) =
      DiagramSpace.recolour ℚ Sum.inl (ofOpenSpace Y x) *
        DiagramSpace.recolour ℚ Sum.inr (ofOpenSpace Z y) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_mul_assoc]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb, mul_add]
    | hsmul r a ha => simp only [map_smul, ha, mul_smul_comm]
    | hof E =>
      rw [sideSpace_of, ofOpenSpace_of, ofOpenSpace_of, ofOpenSpace_of,
        DiagramSpace.recolour_of, DiagramSpace.recolour_of, DiagramSpace.of_mul_of]
      refine congrArg (DiagramSpace.of ℚ (D.graph.sum E.graph)) (funext fun l => ?_)
      rcases l with l | l
      · refine (site_stack_inl _ _ l).trans (TangleDiagram.site_eq_of_mem _ ?_)
        exact List.mem_flatMap.mpr
          ⟨_, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩),
            D.mem_legs_site l⟩
      · refine (site_stack_inr _ _ l).trans (TangleDiagram.site_eq_of_mem _ ?_)
        exact List.mem_flatMap.mpr
          ⟨_, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩),
            E.mem_legs_site l⟩

theorem intervalEquiv_mem_degreePart {d : ℕ}
    {x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk) d) :
    intervalEquiv x ∈ TangleSpace.degreePart ℚ (skeletonKinds fun _ : Y => false) d :=
  symmetrization_mem_span (l := (Finset.univ : Finset Y).toList)
    (κ := fun _ : Y => SiteKind.asterisk) (κ' := skeletonKinds fun _ : Y => false)
    (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
    (P := fun D => D.degree = d) (fun _ _ _ h _ => h) hx

/-- Side by side adds degrees. -/
theorem sideSpace_mem_degreePart {i j : ℕ} {x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk)}
    (hx : x ∈ TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk) i)
    {y : TangleSpace ℚ (fun _ : Z => SiteKind.asterisk)}
    (hy : y ∈ TangleSpace.degreePart ℚ (fun _ : Z => SiteKind.asterisk) j) :
    sideSpace x y ∈ TangleSpace.degreePart ℚ (fun _ : Y ⊕ Z => SiteKind.asterisk) (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, rfl, rfl⟩ := hy
      rw [sideSpace_of]
      exact Submodule.subset_span ⟨_, TangleDiagram.degree_stack _ _, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

/-- Two series of open diagrams side by side. -/
def sideSeries (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk)))
    (H : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Z => SiteKind.asterisk))) :
    GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y ⊕ Z => SiteKind.asterisk)) :=
  ⟨fun d => ∑ q ∈ Finset.antidiagonal d, sideSpace (G.1 q.1) (H.1 q.2), fun _ =>
    Submodule.sum_mem _ fun q hq => Finset.mem_antidiagonal.mp hq ▸
      sideSpace_mem_degreePart (G.2 q.1) (H.2 q.2)⟩

/-- **Series side by side are multiplied.** -/
theorem ofOpenSeries_sideSeries
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk)))
    (H : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Z => SiteKind.asterisk))) :
    ofOpenSeries (Y ⊕ Z) (sideSeries G H) =
      JacobiSeries.recolour ℚ Sum.inl (ofOpenSeries Y G) *
        JacobiSeries.recolour ℚ Sum.inr (ofOpenSeries Z H) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofOpenSeries, GradedCompletion.component_mul, sideSeries, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ofOpenSpace_sideSpace, JacobiSeries.recolour, JacobiSeries.recolour,
    GradedCompletion.component_map, GradedCompletion.component_map, component_ofOpenSeries,
    component_ofOpenSeries]

variable {R : Type*} [CommRing R] (closedY : Y → Bool) (closedZ : Z → Bool)

/-- Diagrams on two skeletons placed on the disjoint union. -/
def besideClosed :
    TangleSpace R (skeletonKinds closedY) →ₗ[R] TangleSpace R (skeletonKinds closedZ) →ₗ[R]
      TangleSpace R (skeletonKinds (Sum.elim closedY closedZ)) :=
  (TangleSpace.beside R (skeletonKinds closedY) (skeletonKinds closedZ)
    (fun s => by cases h : closedY s <;> simp [skeletonKinds, h])
    (fun s => by cases h : closedZ s <;> simp [skeletonKinds, h])).compr₂
    (TangleSpace.closeStrands R (Sum.elim (skeletonKinds closedY) (skeletonKinds closedZ))
      (skeletonKinds (Sum.elim closedY closedZ)) (fun s => Or.inl (by rcases s <;> rfl)))

/-- Closing two diagrams side by side is closing them and placing them side by side. -/
theorem closeStrands_stack_embed (u : TangleSpace R (skeletonKinds fun _ : Y => false))
    (v : TangleSpace R (skeletonKinds fun _ : Z => false)) :
    TangleSpace.closeStrands R (skeletonKinds fun _ : Y ⊕ Z => false)
        (skeletonKinds (Sum.elim closedY closedZ))
        (fun x => by cases h : Sum.elim closedY closedZ x <;> simp [skeletonKinds, h])
        (TangleSpace.stack R (skeletonKinds fun _ : Y ⊕ Z => false)
          (interval_or_asterisk fun _ => rfl)
          (joinSpace R (isJoining_embedPieces (Sum.inl : Y → Y ⊕ Z)) u)
          (joinSpace R (isJoining_embedPieces (Sum.inr : Z → Y ⊕ Z)) v)) =
      besideClosed closedY closedZ
        (TangleSpace.closeStrands R _ (skeletonKinds closedY)
          (fun x => by cases h : closedY x <;> simp [skeletonKinds, h]) u)
        (TangleSpace.closeStrands R _ (skeletonKinds closedZ)
          (fun x => by cases h : closedZ x <;> simp [skeletonKinds, h]) v) := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof D =>
    induction v using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
    | hof E =>
      rw [joinSpace_of, joinSpace_of, TangleSpace.stack_of_of, TangleSpace.closeStrands_of,
        TangleSpace.closeStrands_of, TangleSpace.closeStrands_of, besideClosed,
        LinearMap.compr₂_apply, TangleSpace.beside_of_of, TangleSpace.closeStrands_of]
      refine TangleSpace.of_iso (TangleDiagram.Iso.of_same rfl (fun x => ?_) _ _ _ _ _ _ _ _)
      rcases x with y | z
      · have hz : embedPieces (Sum.inr : Z → Y ⊕ Z) (Sum.inl y) = [] := by simp [embedPieces]
        simp [TangleDiagram.join, inlPieces, inrPieces, embedPieces_apply Sum.inl_injective, hz]
        rfl
      · have hy : embedPieces (Sum.inl : Y → Y ⊕ Z) (Sum.inr z) = [] := by simp [embedPieces]
        simp [TangleDiagram.join, inlPieces, inrPieces, embedPieces_apply Sum.inr_injective, hy]
        rfl

omit [Fintype X] in
/-- Reading chord diagrams on a skeleton is reading them on intervals and closing. -/
theorem closeStrands_chordsToJacobi (closed : X → Bool) (a : ChordAlgebra R X) :
    TangleSpace.closeStrands R (skeletonKinds fun _ : X => false) (skeletonKinds closed)
        (fun x => by cases h : closed x <;> simp [skeletonKinds, h])
        (chordsToJacobi R (fun _ => false) a) = chordsToJacobi R closed a := by
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of r D => simp only [map_smul, chordsToJacobi_of, TangleSpace.closeStrands_of]

/-- Disjoint stacking is symmetric. -/
theorem stack_joinSpace_comm (u : TangleSpace R (skeletonKinds fun _ : Y => false))
    (v : TangleSpace R (skeletonKinds fun _ : Z => false)) :
    TangleSpace.stack R (skeletonKinds fun _ : Y ⊕ Z => false) (interval_or_asterisk fun _ => rfl)
        (joinSpace R (isJoining_embedPieces (Sum.inr : Z → Y ⊕ Z)) v)
        (joinSpace R (isJoining_embedPieces (Sum.inl : Y → Y ⊕ Z)) u) =
      TangleSpace.stack R (skeletonKinds fun _ : Y ⊕ Z => false) (interval_or_asterisk fun _ => rfl)
        (joinSpace R (isJoining_embedPieces (Sum.inl : Y → Y ⊕ Z)) u)
        (joinSpace R (isJoining_embedPieces (Sum.inr : Z → Y ⊕ Z)) v) := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof D =>
    induction v using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
    | hof E =>
      rw [joinSpace_of, joinSpace_of]
      refine TangleSpace.stack_of_of_comm_of_disjoint R _ _ _ _ ?_
      rintro (y | z)
      · exact Or.inl (List.flatMap_eq_nil_iff.mpr fun z hz => by simp [embedPieces] at hz)
      · exact Or.inr (List.flatMap_eq_nil_iff.mpr fun y hy => by simp [embedPieces] at hy)

/-- **Lifts side by side lift the product on disjoint strands.** -/
theorem isSymmetrizedLift_sideSeries {a : CompletedChordAlgebra ℚ Y}
    {b : CompletedChordAlgebra ℚ Z}
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk))}
    {H : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Z => SiteKind.asterisk))}
    (hG : IsSymmetrizedLift closedY (completedChordsToJacobi ℚ closedY a) G)
    (hH : IsSymmetrizedLift closedZ (completedChordsToJacobi ℚ closedZ b) H) :
    IsSymmetrizedLift (Sum.elim closedY closedZ)
      (completedChordsToJacobi ℚ (Sum.elim closedY closedZ)
        (CompletedChordAlgebra.pull ℚ (Sum.elim some fun _ => none) a *
          CompletedChordAlgebra.pull ℚ (Sum.elim (fun _ => none) some) b))
      (sideSeries G H) := by
  intro d
  rw [completedChordsToJacobi_apply, GradedCompletion.component_mul, map_sum, sideSeries, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull,
    ← closeStrands_chordsToJacobi,
    chordsToJacobi_mul ℚ (interval_or_asterisk fun _ => rfl),
    chordsToJacobi_pull_embed (Sum.inl_injective) (fun x y => by rcases x <;> simp [eq_comm]),
    chordsToJacobi_pull_embed (Sum.inr_injective) (fun x y => by rcases x <;> simp [eq_comm]),
    stack_joinSpace_comm, closeStrands_stack_embed, closeStrands_chordsToJacobi,
    closeStrands_chordsToJacobi, ← completedChordsToJacobi_apply, ← completedChordsToJacobi_apply,
    ← hG q.1, ← hH q.2]
  change TangleSpace.closeStrands ℚ (skeletonKinds fun _ : Y ⊕ Z => false) _
    (fun x => by cases h : Sum.elim closedY closedZ x <;> simp [skeletonKinds, h])
    (intervalEquiv (intervalEquiv.symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact closeStrands_stack_embed closedY closedZ _ _

end FiniteTypeFoundations

end
