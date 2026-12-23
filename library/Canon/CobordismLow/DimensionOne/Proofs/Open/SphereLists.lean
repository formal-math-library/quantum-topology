import Canon.CobordismLow.DimensionOne.Proofs.Open.Criterion
import Canon.CobordismLow.DimensionOne.Proofs.Open.GluedSphere
import Canon.CobordismLow.DimensionOne.Proofs.Open.ToLists

/-!
# The lists over the boundary of a simplex

When the lists of a sphere of open bordisms bound in the groupoid of families, the crossings of the
family at the first vertex are carried to every boundary point: along the filling to a vertex of a
face, then along the sections of the crossings.  This does not depend on the face, depends
continuously on the point, and carries lists to lists.

## Main definitions

* `CobordismLow.DimensionOne.spherePt`: a crossing carried to a point of a face.

## Main results

* `CobordismLow.DimensionOne.spherePt_eq_of_facePoint_eq`: it does not depend on the face.
* `CobordismLow.DimensionOne.exists_sphereName`: it depends continuously on the boundary point.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism

namespace CobordismLow.DimensionOne

variable {d : Index} {l : ℕ} {σ : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}
  {τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len)}

variable (σ τ) in
/-- A crossing at the first vertex carried to a point of a face. -/
noncomputable def spherePt (i : Fin (l + 2)) (t : Canon.TopologicalSimplex l)
    (p : Lists.Pt (d.2.unop 0).len) : Lists.Pt (d.2.unop 0).len :=
  transportPt (k := fun i ↦ (d.2.unop i).len) (sphereFace σ i).family (sphereFace σ i).str
    (stdSimplex.vertex 0) t
    (Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE (Fin.zero_le
      ((SimplexCategory.δ i).toOrderHom 0)))) p)

variable (w : σ ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ)

include w in
/-- The arrows of a face are those of the filling. -/
theorem crossingArrows_sphereFace (i : Fin (l + 2)) :
    crossingArrows (k := fun i ↦ (d.2.unop i).len) (hasNoCompactPiece_sphereFace σ i)
        (sphereFace σ i).str =
      (simplexFunctor τ).whiskerLeft (SimplexCategory.δ i).toOrderHom.monotone.functor := by
  change (toListBord.app d).app (op ⦋l⦌) (SSet.yonedaEquiv (SSet.boundary.ι i ≫ σ)) = _
  have h : SSet.boundary.ι i ≫ σ ≫ toListBord.app d = SSet.stdSimplex.δ i ≫ τ :=
    (congrArg (SSet.boundary.ι i ≫ ·) w).trans (SSet.boundary.ι_ι_assoc i τ)
  rw [← SSet.yonedaEquiv_comp, Category.assoc, h]
  exact SSet.stdSimplex.yonedaEquiv_δ_comp _ _

include w in
/-- The family at a vertex of a face is that of the filling. -/
theorem crossingFamily_vertex (i : Fin (l + 2)) (u : Fin (l + 1)) :
    crossingFamily (k := fun i ↦ (d.2.unop i).len) (hasNoCompactPiece_sphereFace σ i)
        (sphereFace σ i).str (stdSimplex.vertex u) =
      (simplexFunctor τ).obj ((SimplexCategory.δ i).toOrderHom u) :=
  Functor.congr_obj (crossingArrows_sphereFace w i) u

include w in
/-- The arrow of the filling to a vertex of a face is carried from the first vertex of the face. -/
theorem toFun_map_vertex (i : Fin (l + 2)) (u : Fin (l + 1)) {p : Lists.Pt (d.2.unop 0).len}
    (hp : p ∈ ((simplexFunctor τ).obj 0).points) :
    Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE (Fin.zero_le
      ((SimplexCategory.δ i).toOrderHom u)))) p = spherePt σ τ i (stdSimplex.vertex u) p := by
  have hle : (SimplexCategory.δ i).toOrderHom 0 ≤ (SimplexCategory.δ i).toOrderHom u :=
    (SimplexCategory.δ i).toOrderHom.monotone (Fin.zero_le u)
  rw [show homOfLE (Fin.zero_le ((SimplexCategory.δ i).toOrderHom u)) =
    homOfLE (Fin.zero_le _) ≫ homOfLE hle from Subsingleton.elim _ _, Functor.map_comp,
    Lists.Family.toFun_comp _ _ hp]
  have h := Functor.congr_hom (crossingArrows_sphereFace w i)
    (homOfLE (Fin.zero_le u) : (0 : Fin (l + 1)) ⟶ u)
  set p' := Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE (Fin.zero_le
    ((SimplexCategory.δ i).toOrderHom 0)))) p
  have h' := congrArg (fun f ↦ Lists.Family.Hom.toFun f p') h
  refine Eq.trans ?_ h'.symm
  rw [Lists.Family.toFun_eqToHom_comp]
  rfl

include w in
/-- The crossings of the first vertex go to crossings at the first vertex of a face. -/
theorem isCrossing_map_vertex_zero (i : Fin (l + 2)) {p : Lists.Pt (d.2.unop 0).len}
    (hp : p ∈ ((simplexFunctor τ).obj 0).points) :
    IsCrossing (k := fun i ↦ (d.2.unop i).len) (sphereFace σ i).family (sphereFace σ i).str
      (stdSimplex.vertex 0) (Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE
        (Fin.zero_le ((SimplexCategory.δ i).toOrderHom 0)))) p) := by
  refine (mem_points_crossingFamily (hasNoCompactPiece_sphereFace σ i) _ _).1 ?_
  rw [crossingFamily_vertex w i 0]
  exact Lists.Family.Hom.map_point _ hp

include w in
/-- A carried crossing is a crossing. -/
theorem isCrossing_spherePt (i : Fin (l + 2)) (t : Canon.TopologicalSimplex l)
    {p : Lists.Pt (d.2.unop 0).len} (hp : p ∈ ((simplexFunctor τ).obj 0).points) :
    IsCrossing (k := fun i ↦ (d.2.unop i).len) (sphereFace σ i).family (sphereFace σ i).str t
      (spherePt σ τ i t p) := by
  exact (isCrossing_map_vertex_zero w i hp).transportPt

/-- A carried crossing has the level and sign of the crossing. -/
theorem spherePt_mark (i : Fin (l + 2)) (t : Canon.TopologicalSimplex l)
    (p : Lists.Pt (d.2.unop 0).len) : (spherePt σ τ i t p).1 = p.1 :=
  (transportPt_mark (k := fun i ↦ (d.2.unop i).len) _).trans (Lists.Family.Hom.mark_eq _ p)

include w in
/-- Carrying takes lists to lists. -/
theorem map_spherePt_mem_lists (i : Fin (l + 2)) (t : Canon.TopologicalSimplex l) {β : Fin d.1}
    {c : List (Lists.Pt (d.2.unop 0).len)} (hc : c ∈ ((simplexFunctor τ).obj 0).lists β) :
    c.map (spherePt σ τ i t) ∈ (crossingFamily (k := fun i ↦ (d.2.unop i).len)
      (hasNoCompactPiece_sphereFace σ i) (sphereFace σ i).str t).lists β := by
  have h : c.map (Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE (Fin.zero_le
      ((SimplexCategory.δ i).toOrderHom 0))))) ∈ (crossingFamily (k := fun i ↦ (d.2.unop i).len)
        (hasNoCompactPiece_sphereFace σ i) (sphereFace σ i).str (stdSimplex.vertex 0)).lists β := by
    rw [crossingFamily_vertex w i 0]
    exact Lists.Family.Hom.map_mem _ hc
  have h' := map_transportPt_mem_lists (hasNoCompactPiece_sphereFace σ i) _ _ t h
  rw [List.map_map] at h'
  exact h'

include w in
/-- Every crossing of a face is a carried one. -/
theorem exists_spherePt_eq (i : Fin (l + 2)) (t : Canon.TopologicalSimplex l)
    {q : Lists.Pt (d.2.unop 0).len}
    (hq : IsCrossing (k := fun i ↦ (d.2.unop i).len) (sphereFace σ i).family (sphereFace σ i).str
      t q) : ∃ p ∈ ((simplexFunctor τ).obj 0).points, spherePt σ τ i t p = q := by
  have h₀ := (mem_points_crossingFamily (hasNoCompactPiece_sphereFace σ i) _ _).2
    (hq.transportPt (t := stdSimplex.vertex 0))
  rw [crossingFamily_vertex w i 0] at h₀
  obtain ⟨p, hp, hpq⟩ := Lists.Family.Hom.exists_point_eq
    ((simplexFunctor τ).map (homOfLE (Fin.zero_le ((SimplexCategory.δ i).toOrderHom 0)))) h₀
  refine ⟨p, hp, ?_⟩
  unfold spherePt
  rw [hpq]
  exact (hq.transportPt_trans t).trans (transportPt_self (k := fun i ↦ (d.2.unop i).len) q)

include w in
/-- Distinct crossings are carried to distinct ones. -/
theorem injOn_spherePt (i : Fin (l + 2)) (t : Canon.TopologicalSimplex l) :
    InjOn (spherePt σ τ i t) ((simplexFunctor τ).obj 0).points := by
  intro p hp q hq e
  refine Lists.Family.Hom.injOn ((simplexFunctor τ).map (homOfLE (Fin.zero_le
    ((SimplexCategory.δ i).toOrderHom 0)))) hp hq ?_
  have hp' := isCrossing_map_vertex_zero w i hp
  have hq' := isCrossing_map_vertex_zero w i hq
  have h := congrArg (transportPt (k := fun i ↦ (d.2.unop i).len) (sphereFace σ i).family
    (sphereFace σ i).str t (stdSimplex.vertex 0)) e
  exact ((hp'.transportPt_trans _).trans
    (transportPt_self (k := fun i ↦ (d.2.unop i).len) _)).symm.trans
      (h.trans ((hq'.transportPt_trans _).trans
        (transportPt_self (k := fun i ↦ (d.2.unop i).len) _)))

include w in
/-- The sections of a face go through the carried crossings. -/
theorem transportPt_spherePt (i : Fin (l + 2)) (t t' : Canon.TopologicalSimplex l)
    {p : Lists.Pt (d.2.unop 0).len} (hp : p ∈ ((simplexFunctor τ).obj 0).points) :
    transportPt (k := fun i ↦ (d.2.unop i).len) (sphereFace σ i).family (sphereFace σ i).str t t'
      (spherePt σ τ i t p) = spherePt σ τ i t' p := by
  exact (isCrossing_map_vertex_zero w i hp).transportPt_trans t'

include w in
/-- A carried crossing over a common simplex of two faces depends only on that simplex. -/
theorem spherePt_map (i : Fin (l + 2)) {q : ℕ} (g : (⦋q⦌ : SimplexCategory) ⟶ ⦋l⦌)
    (c : Canon.TopologicalSimplex q) {p : Lists.Pt (d.2.unop 0).len}
    (hp : p ∈ ((simplexFunctor τ).obj 0).points) :
    spherePt σ τ i (Canon.TopologicalSimplex.map g c) p =
      transportPt (k := fun i ↦ (d.2.unop i).len)
        ((sphereFace σ i).reindex some (fun _ ↦ OrderHom.id) g).family
        ((sphereFace σ i).reindex some (fun _ ↦ OrderHom.id) g).str (stdSimplex.vertex 0) c
        (Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE (Fin.zero_le
          ((g ≫ SimplexCategory.δ i).toOrderHom 0)))) p) := by
  set P := Lists.Family.Hom.toFun ((simplexFunctor τ).map (homOfLE (Fin.zero_le
    ((g ≫ SimplexCategory.δ i).toOrderHom 0)))) p
  have hP : P = spherePt σ τ i (stdSimplex.vertex (g.toOrderHom 0)) p :=
    toFun_map_vertex w i (g.toOrderHom 0) hp
  have hid : ∀ x : Lists.Pt (d.2.unop 0).len, Lists.oldCrossing OrderHom.id x = x := fun _ ↦ rfl
  have hc : IsCrossing (k := fun i ↦ (d.2.unop i).len)
      ((sphereFace σ i).reindex some (fun _ ↦ OrderHom.id) g).family
      ((sphereFace σ i).reindex some (fun _ ↦ OrderHom.id) g).str (stdSimplex.vertex 0) P := by
    have hs := isCrossing_spherePt w i (stdSimplex.vertex (g.toOrderHom 0)) hp
    refine (isCrossing_reindex_iff _ _ _ _ _ _ _).2 ⟨?_, ?_⟩ <;> rw [map_vertex, hid, hP]
    · exact hs
    · rw [hs.crossingLab_eq]
      rfl
  have h := oldCrossing_transportPt (sphereFace σ i).family (sphereFace σ i).str some
    (fun _ ↦ OrderHom.id) g (stdSimplex.vertex 0) c hc
  rw [map_vertex, hid, hid] at h
  refine Eq.trans ?_ h.symm
  rw [hP, transportPt_spherePt w i _ _ hp]

include w in
/-- A carried crossing does not depend on the face. -/
theorem spherePt_eq_of_facePoint_eq {i j : Fin (l + 2)} {a b : Canon.TopologicalSimplex l}
    (h : facePoint i a = facePoint j b) {p : Lists.Pt (d.2.unop 0).len}
    (hp : p ∈ ((simplexFunctor τ).obj 0).points) : spherePt σ τ i a p = spherePt σ τ j b p := by
  obtain ⟨q, c, g, g', hg, rfl, rfl⟩ := exists_common_point h
  rw [spherePt_map w i g c hp, spherePt_map w j g' c hp]
  exact congrArg₂
    (fun (X : StructuredFamily (framingStructure 1) d.1 (fun i ↦ (d.2.unop i).len) ⦋q⦌)
      (f : (⦋q⦌ : SimplexCategory) ⟶ ⦋l + 1⦌) ↦
        transportPt X.family X.str (stdSimplex.vertex 0) c (Lists.Family.Hom.toFun
          ((simplexFunctor τ).map (homOfLE (Fin.zero_le (f.toOrderHom 0)))) p))
    (reindex_sphereFace_eq σ hg) hg

include w in
/-- A carried crossing depends continuously on the boundary point. -/
theorem exists_sphereName {p : Lists.Pt (d.2.unop 0).len}
    (hp : p ∈ ((simplexFunctor τ).obj 0).points) :
    ∃ x : C(BoundaryPoints (l + 1), Lists.Name),
      ∀ i t, spherePt σ τ i t p = (p.1, x (facePoint i t)) := by
  choose fi ft hft using exists_facePoint_eq (l := l)
  let x : BoundaryPoints (l + 1) → Lists.Name := fun s ↦ (spherePt σ τ (fi s) (ft s) p).2
  have hx : ∀ i t, x (facePoint i t) = (spherePt σ τ i t p).2 := fun i t ↦
    congrArg Prod.snd (spherePt_eq_of_facePoint_eq w (hft _) hp)
  have hface : ∀ i, Continuous fun t ↦ (spherePt σ τ i t p).2 := fun i ↦ by
    have hv := isCrossing_spherePt w i (stdSimplex.vertex 0) hp
    refine (continuous_fst.comp (continuous_fst.comp
      (continuous_crossingPos_transportPt hv))).congr fun t ↦ ?_
    change (transportPt (k := fun i ↦ (d.2.unop i).len) _ _ _ t (spherePt σ τ i _ p)).2 = _
    rw [transportPt_spherePt w i _ _ hp]
  have hc : Continuous x := by
    refine (locallyFinite_of_finite fun i : Fin (l + 2) ↦ range (facePoint (l := l) i)).continuous
      (iUnion_eq_univ_iff.2 fun s ↦ ?_) isClosed_range_facePoint fun i ↦ ?_
    · exact ⟨fi s, ft s, hft s⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((hface i).comp (isEmbedding_facePoint i).toHomeomorph.symm.continuous).congr
        fun y ↦ ?_
      change _ = x y
      rw [show (y : BoundaryPoints (l + 1)) = facePoint i
          ((isEmbedding_facePoint i).toHomeomorph.symm y) from
        (congrArg Subtype.val ((isEmbedding_facePoint i).toHomeomorph.apply_symm_apply y)).symm, hx]
      rfl
  exact ⟨⟨x, hc⟩, fun i t ↦ Prod.ext (spherePt_mark i t p) (hx i t).symm⟩

end CobordismLow.DimensionOne
