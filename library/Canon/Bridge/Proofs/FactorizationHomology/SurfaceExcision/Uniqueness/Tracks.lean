/-
Tracks of transformations over finite pointed sets along coCartesian edges.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.ColimitComparison
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.Transformations
import Canon.Bridge.Proofs.InfinityCat.Segal.FibreInvertible
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Tracks along coCartesian edges

A transformation over a base between two maps that send an edge to coCartesian edges is
invertible at the end of the edge as soon as it is at its start.  Over finite pointed sets, if
the maps send edges over the projections of `⟨n⟩` to the points to coCartesian edges, it is
invertible at their start as soon as it is at all of their ends, and at the vertex of a cocone
that they send to colimit cocones as soon as it is on the diagram.

## Main results

* `InfinityCat.isEquivalenceEdge_track_of_isCoCartesianEdge`
* `InfinityCat.isEquivalenceEdge_track_of_forall_rho`
* `InfinityCat.isEquivalenceEdge_track_of_isColimitCocone`
* `InfinityCat.isEquivalenceEdge_of_areNaturallyEquivalentOver_const`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

noncomputable section

variable {B X : SSet.{u}}

/-- The track at a vertex is the component of the transformation there. -/
theorem yonedaEquiv_component_eq_track (h : B ⊗ Δ[1] ⟶ X) (v : B _⦋0⦌) :
    yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ h) = track h v := by
  rw [component_eq_app_σ]
  exact congrArg (h.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

/-- A transformation over a base lies over the degenerate edges. -/
theorem app_track_of_comp_eq {S : SSet.{u}} {q : X ⟶ S} {h : B ⊗ Δ[1] ⟶ X} {f : B ⟶ S}
    (hb : h ≫ q = fst _ _ ≫ f) (v : B _⦋0⦌) :
    q.app _ (track h v) = S.σ 0 (f.app _ v) :=
  (congrArg (fun k : B ⊗ Δ[1] ⟶ S => k.app _ (B.σ 0 v, stdSimplex.objMk₁ 1)) hb).trans
    (σ_naturality_apply f 0 v)

/-- Between maps that send an edge to coCartesian edges, a transformation over the base that is
invertible at the start of the edge is invertible at its end. -/
theorem isEquivalenceEdge_track_of_isCoCartesianEdge {C : Type u} [Category.{0} C]
    {q : X ⟶ nerve C} (hq : InnerFibration q) {h : B ⊗ Δ[1] ⟶ X} {f : B ⟶ nerve C}
    (hb : h ≫ q = fst _ _ ≫ f) (a : B _⦋1⦌)
    (h₀ : IsCoCartesianEdge q ((ι₀ ≫ h).app _ a)) (h₁ : IsCoCartesianEdge q ((ι₁ ≫ h).app _ a))
    (hs : IsEquivalenceEdge_o (Edge.mk' (track h (B.δ 1 a)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (B.δ 0 a))) := by
  obtain ⟨T, T', hT₂, hT₀, hT'₂, hT'₀, hTT'⟩ := exists_triangles_of_edge h a
  rw [yonedaEquiv_component_eq_track] at hT₀ hT'₂
  have hlong : IsCoCartesianEdge q (X.δ 1 T) := hTT' ▸ IsCoCartesianEdge.comp_triangle hq T'
    (hT'₂ ▸ isCoCartesianEdge_of_isEquivalenceEdge hq hs) (hT'₀ ▸ h₁)
  exact (hT₀ ▸ IsCoCartesianEdge.of_triangle hq T (hT₂ ▸ h₀) hlong).isEquivalenceEdge_of_degenerate
    hq (app_track_of_comp_eq hb _)

variable {q : X ⟶ NFin.{u}}

/-- Between maps to a symmetric monoidal infinity-category that send edges over all projections
from `⟨n⟩` to coCartesian edges, a transformation over finite pointed sets that is invertible at
their ends is invertible at their start. -/
theorem isEquivalenceEdge_track_of_forall_rho [hq : IsSymmetricMonoidal q] {h : B ⊗ Δ[1] ⟶ X}
    {f : B ⟶ NFin.{u}} (hb : h ≫ q = fst _ _ ≫ f) {n : ℕ} (x : B _⦋0⦌)
    (hx : f.app _ x = NFin.pt n)
    (H : ∀ i : Fin n, ∃ r : B _⦋1⦌, B.δ 1 r = x ∧ f.app _ r = (NFin.rho n i).edge ∧
      IsCoCartesianEdge q ((ι₀ ≫ h).app _ r) ∧ IsCoCartesianEdge q ((ι₁ ≫ h).app _ r) ∧
      IsEquivalenceEdge_o (Edge.mk' (track h (B.δ 0 r)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h x)) := by
  have hin := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration q
  have hmem : track h x ∈ (fibre q (NFin.pt n)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt.{u} n) _).2
      ⟨SimplexCategory.σ 0, ((app_track_of_comp_eq hb x).trans (congrArg (NFin.{u}.σ 0) hx)).symm⟩
  rw [← isInvertibleEdge_iff_isEquivalenceEdge]
  refine isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' (⟨_, hmem⟩ : (fibre q (NFin.pt.{u} n) : SSet.{u}) _⦋1⦌)).map
      (fibre q (NFin.pt n)).ι) rfl ((isInvertibleEdge_of_forall_rho _ fun i => ?_).map _)
  obtain ⟨r, hr, hrf, h₀, h₁, hi⟩ := H i
  obtain ⟨T, T', hT₂, hT₀, hT'₂, hT'₀, hTT'⟩ := exists_triangles_of_edge h r
  rw [yonedaEquiv_component_eq_track] at hT₀ hT'₂
  refine ⟨T', hT'₂.trans (congrArg (track h) hr), hT'₀ ▸ h₁, ?_, ?_⟩
  · rw [hT'₀]
    exact (congrArg (fun k : B ⊗ Δ[1] ⟶ NFin.{u} => (ι₁ ≫ k).app _ r) hb).trans
      ((congrArg (fun k : B ⟶ NFin.{u} => k.app _ r) (ι₁_fst_assoc B f)).trans hrf)
  · exact hTT' ▸ IsCoCartesianEdge.comp_triangle hin T (hT₂ ▸ h₀)
      (hT₀ ▸ isCoCartesianEdge_of_isEquivalenceEdge hin hi)

/-- On a constant diagram a transformation is its component. -/
theorem const_whiskerRight_comp_track (v : B _⦋0⦌) (h : B ⊗ Δ[1] ⟶ X) {A : SSet.{u}} :
    (const v : A ⟶ B) ▷ Δ[1] ≫ h = snd A Δ[1] ≫ yonedaEquiv.symm (track h v) := by
  rw [← yonedaEquiv_component_eq_track, Equiv.symm_apply_apply, ← Category.assoc]
  rfl

/-- Tracks of a transformation restricted along a map. -/
theorem track_whiskerRight_comp {A : SSet.{u}} (c : A ⟶ B) (h : B ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) :
    track (c ▷ Δ[1] ≫ h) a = track h (c.app _ a) :=
  congrArg (fun z => h.app _ (z, stdSimplex.objMk₁ 1)) (σ_naturality_apply c 0 a)

/-- The track of a transformation starts at the value of its start. -/
theorem δ_one_track (h : B ⊗ Δ[1] ⟶ X) (v : B _⦋0⦌) :
    X.δ 1 (track h v) = (ι₀ ≫ h).app _ v :=
  (δ_naturality_apply h 1 _).symm.trans (congrArg (h.app _)
    (Prod.ext (δ_comp_σ_succ_apply (0 : Fin 1) v) (by
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i
      rfl)))

/-- The track of a transformation ends at the value of its end. -/
theorem δ_zero_track (h : B ⊗ Δ[1] ⟶ X) (v : B _⦋0⦌) :
    X.δ 0 (track h v) = (ι₁ ≫ h).app _ v :=
  (δ_naturality_apply h 0 _).symm.trans (congrArg (h.app _)
    (Prod.ext (δ_comp_σ_self_apply (0 : Fin 1) v) (by
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i
      rfl)))

/-- An edge that is naturally equivalent to a constant one is invertible. -/
theorem isEquivalenceEdge_of_areNaturallyEquivalentOver_const [Quasicategory X] {S : SSet.{u}}
    {p : X ⟶ S} (e : X _⦋1⦌) (w : X _⦋0⦌)
    (he : AreNaturallyEquivalentOver p (yonedaEquiv.symm e) (const w)) :
    IsEquivalenceEdge_o (Edge.mk' e) := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := he.exists_invertibleTransformation
  let id₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  obtain ⟨T, T', hT₂, hT₀, hT'₂, hT'₀, hTT'⟩ := exists_triangles_of_edge H id₁
  rw [yonedaEquiv_component_eq_track] at hT₀ hT'₂
  have hi := (isInvertibleTransformation_iff_edges H).1 hH
  have hd : IsEquivalenceEdge_o (Edge.mk' (X.δ 0 T')) := by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_σ w)
    rw [hT'₀, h₁]
    exact (const_app_one_eq_σ w id₁).symm
  have hl : IsEquivalenceEdge_o (Edge.mk' (X.δ 1 T')) :=
    (Canon.isEquivalenceEdge_triangle_left T'
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) hT'₂.symm (hi _))).1 hd
  have h₂ := (Canon.isEquivalenceEdge_triangle T
    (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) hT₀.symm (hi _))).2 (hTT' ▸ hl)
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (X.δ 2 T)) ?_ h₂
  rw [hT₂, h₀]
  exact yonedaEquiv.apply_symm_apply e

/-- A transformation over finite pointed sets that is invertible on a diagram is invertible at
the vertex of a cocone that both of its ends send to colimit cocones. -/
theorem isEquivalenceEdge_track_of_isColimitCocone [hq : IsSymmetricMonoidal q] {h : B ⊗ Δ[1] ⟶ X}
    {f : B ⟶ NFin.{u}} (hb : h ≫ q = fst _ _ ≫ f) {K : SSet.{u}} (c : K ⊗ Δ[1] ⟶ B) {v : B _⦋0⦌}
    (hcf : c ≫ f = const (NFin.pt 1)) (hv : f.app _ v = NFin.pt 1) (hc : ι₁ ≫ c = const v)
    {k₀ k₁ : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})} {x₀ x₁ : (underlying q : SSet.{u}) _⦋0⦌}
    (hk₀ : IsColimitCocone k₀ x₀) (hk₁ : IsColimitCocone k₁ x₁)
    (e₀ : k₀ ≫ (underlying q).ι = c ≫ ι₀ ≫ h) (e₁ : k₁ ≫ (underlying q).ι = c ≫ ι₁ ≫ h)
    (hx₀ : x₀.1 = (ι₀ ≫ h).app _ v) (hx₁ : x₁.1 = (ι₁ ≫ h).app _ v)
    (H : ∀ a, IsEquivalenceEdge_o (Edge.mk' (track h ((ι₀ ≫ c).app _ a)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h v)) := by
  have hin := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration q
  have hLq : (c ▷ Δ[1] ≫ h) ≫ q = const (NFin.pt 1) := by
    rw [Category.assoc, hb, whiskerRight_fst_assoc, hcf, SSet.comp_const]
  let L : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (underlying q : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre q _ _ hLq)
  have hLι : L ≫ (underlying q).ι = c ▷ Δ[1] ≫ h := Subcomplex.lift_ι _ _
  have hL₀ : ι₀ ≫ L = k₀ :=
    (cancel_mono (underlying q).ι).1 (by rw [Category.assoc, hLι, ι₀_comp_assoc, e₀])
  have hL₁ : ι₁ ≫ L = k₁ :=
    (cancel_mono (underlying q).ι).1 (by rw [Category.assoc, hLι, ι₁_comp_assoc, e₁])
  rw [← hL₀] at hk₀
  rw [← hL₁] at hk₁
  have hmem : track h v ∈ (fibre q (NFin.pt 1)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt.{u} 1) _).2 ⟨SimplexCategory.σ 0,
      ((app_track_of_comp_eq hb _).trans (congrArg (NFin.{u}.σ 0) hv)).symm⟩
  let e : Edge x₀ x₁ := Edge.mk (X := (underlying q : SSet.{u})) ⟨_, hmem⟩
    (Subtype.ext ((δ_one_track h _).trans hx₀.symm))
    (Subtype.ext ((δ_zero_track h _).trans hx₁.symm))
  have htop : ι₁ ▷ Δ[1] ≫ L = snd _ _ ≫ yonedaEquiv.symm e.edge := by
    refine (cancel_mono (underlying q).ι).1 ?_
    rw [Category.assoc, hLι, ← comp_whiskerRight_assoc, hc, const_whiskerRight_comp_track,
      Category.assoc, yonedaEquiv_symm_comp]
    rfl
  have hstart : IsInvertibleTransformation (ι₀ ▷ Δ[1] ≫ L) := by
    refine (isInvertibleTransformation_iff_edges _).2 fun a => ?_
    rw [← isInvertibleEdge_iff_isEquivalenceEdge]
    refine IsCoCartesianFibration.isInvertibleEdge_fibre hq.isCoCartesianFibration _
      (isCoCartesianEdge_of_isEquivalenceEdge hin ?_)
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (H a)
    exact ((congrArg (fun k => track k a) (show (ι₀ ▷ Δ[1] ≫ L) ≫ (underlying q).ι =
        (ι₀ ≫ c) ▷ Δ[1] ≫ h by rw [Category.assoc, hLι, comp_whiskerRight_assoc])).trans
      (track_whiskerRight_comp _ _ _)).symm
  have he := IsColimitCocone.isInvertibleEdge_of_transformation L hk₀ hk₁ hstart e htop
  exact (isInvertibleEdge_iff_isEquivalenceEdge _).1
    (isInvertibleEdge_of_edge_eq (f := e.map (underlying q).ι) rfl (he.map _))

end

end InfinityCat
