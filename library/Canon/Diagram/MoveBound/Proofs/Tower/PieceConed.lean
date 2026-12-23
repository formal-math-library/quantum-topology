/-
A triangulated piece with a map into a hyperbolic manifold as a coned lift.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceSections
import Canon.Lemmas.LowDimensionalTopology.Tower.ConedComplex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A coned piece

A triangulated piece of space with marked connected parts, coned over each part, with a map into a
hyperbolic manifold that carries each part into its cusp, lifts of the vertices and bounded edges,
gives a coned lift in barycentric coordinates.

## Main definitions

* `LowDimensionalTopology.Tower.IsConedPiece`: the coordinates and the lift.

## Main results

* `LowDimensionalTopology.Tower.exists_conedPiece`: they exist.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

variable {X : Type u} [TopologicalSpace X]

/-- **A coned piece**: barycentric coordinates of the triangulation `T` of `Q` coned over the parts
`comp`, and a coned lift over the map `jQ` in them. -/
structure IsConedPiece {S : CompleteStructure X} {k : ℕ} (C : CuspSystem S k) (q₀ : UpperHalfSpace)
    (R : ℝ) (Q : Set (EuclideanSpace ℝ (Fin 3))) (T : Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (jQ : C(↥Q, X)) (comp : Fin k → Set (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (vtx : Fin n → EuclideanSpace ℝ (Fin 3)) (a : Fin k → Fin n)
    (bary : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ) (j : (Fin n → ℝ) → X)
    (σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace)
    (z : Finset (Fin n) → Fin n → Fin 4 → ℝ) : Prop where
  /-- The lift. -/
  lift : IsConedLift C q₀ R K A a j σ z
  /-- A simplex is marked once. -/
  unique : ∀ s ∈ K.faces, Disjoint s A → ∀ c ∈ A, ∀ d ∈ A,
    insert c s ∈ K.faces → insert d s ∈ K.faces → c = d
  /-- The vertices are different points. -/
  injOn_vtx : InjOn vtx {i | i ∉ A}
  /-- The faces off the cone vertices are the simplices. -/
  faces_iff : ∀ s, Disjoint s A → (s ∈ K.faces ↔ s.image vtx ∈ T)
  /-- The coned ones are those in the parts. -/
  cone_iff : ∀ s ∈ K.faces, Disjoint s A → ∀ i, insert (a i) s ∈ K.faces ↔
    convexHull ℝ (s.image vtx : Set (EuclideanSpace ℝ (Fin 3))) ⊆ comp i
  /-- The coordinates are continuous. -/
  continuousOn_bary : ContinuousOn bary Q
  /-- They have a piece for each simplex. -/
  pieces_bary : HasPiecesOn T.card bary Q
  /-- They are a bijection onto the part without cusps. -/
  bijOn_bary : BijOn bary Q (K.stdRealization ∩ {x | ∀ c ∈ A, x c = 0})
  /-- They are barycentric. -/
  sum_bary : ∀ x ∈ Q, ∑ i, bary x i • vtx i = x
  /-- The faces are the simplices. -/
  mem_closedFace_iff : ∀ s ∈ K.faces, Disjoint s A → ∀ x ∈ Q,
    (bary x ∈ closedFace s ↔ x ∈ convexHull ℝ (s.image vtx : Set (EuclideanSpace ℝ (Fin 3))))
  /-- The parts are the coned faces. -/
  mem_comp_iff : ∀ i, ∀ x ∈ Q, x ∈ comp i ↔
    ∃ s ∈ K.faces, Disjoint s A ∧ insert (a i) s ∈ K.faces ∧ bary x ∈ closedFace s
  /-- Every simplex is a face. -/
  exists_face : ∀ s' ∈ T, ∃ s ∈ K.faces, Disjoint s A ∧ s.image vtx = s'
  /-- The map in coordinates. -/
  continuousOn_map : ContinuousOn j (K.stdRealization ∩ {x | ∀ c ∈ A, x c = 0})
  /-- It is `jQ`. -/
  map_bary : ∀ x : Q, j (bary x.1) = jQ x

variable {S : CompleteStructure X} {k : ℕ} {C : CuspSystem S k} {q₀ : UpperHalfSpace}

/-- **The coned piece of a triangulation.** -/
theorem exists_conedPiece {Q : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset (EuclideanSpace
    ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s →
        (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩ convexHull ℝ (u
        : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hQ : Q = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) (comp : Fin k →
        Set (EuclideanSpace ℝ (Fin 3)))
    (hdisj : Pairwise fun i i' => Disjoint (comp i) (comp i'))
    (hcomp : ∀ i, ∀ x ∈ comp i, ∃ s ∈ T,
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ comp i ∧
          x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hconn : ∀ i, IsPreconnected (comp i)) (jQ : C(↥Q, X))
    (hregion : ∀ i (y : Q), y.1 ∈ comp i → jQ y ∈ S.proj '' highPart (C.g i) 1)
    (x : Q → UpperHalfSpace) (hx : ∀ v, S.proj (x v) = jQ v) {D : ℝ} (hD : 0 ≤ D)
    (hedge : ∀ s ∈ T, ∀ (u v : Q) (γ : Path u v),
      (∀ t, (γ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
      ∃ e : S.Γ, (∃ G : Path (x u) (e.1 (x v)), ∀ t, S.proj (G t) = jQ (γ t)) ∧
        dist (e.1 q₀) q₀ ≤ D)
    (b : Fin k → Q) (hbv : ∀ i, ∃ s ∈ T, (b i).1 ∈ s) (hbc : ∀ i, (b i).1 ∈ comp i)
    (δ₀ : Fin k → S.Γ) (hroot : ∀ i, x (b i) ∈ (δ₀ i).1 '' highPart (C.g i) 1)
    (hδ₀ : ∀ i, dist ((δ₀ i).1 q₀) q₀ ≤ D) :
    ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) (vtx : Fin n →
        (EuclideanSpace ℝ (Fin 3)))
      (a : Fin k → Fin n) (bary : (EuclideanSpace ℝ (Fin 3)) → Fin n → ℝ) (j : (Fin n → ℝ) → X)
      (σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace)
      (z : Finset (Fin n) → Fin n → Fin 4 → ℝ),
      n ≤ 4 * T.card + k ∧
      IsConedPiece C q₀ ((n + 2) * D) Q T jQ comp K A vtx a bary j σ z := by
  classical
  obtain ⟨n, K, A, vtx, a, bary, hn, ha, hA, hvi, hcard, huniq, hfaces, hins, hbc', hbp, hbij,
    hsum, hequiv, hcompiff⟩ :=
    exists_conedComplex (fun s hs => ⟨(hT s hs).1, (hT s hs).2.2⟩) hint comp hdisj hcomp
  rw [← hQ] at hbc' hbp hbij hsum hequiv hcompiff
  replace hfaces : ∀ s, Disjoint s A → (s ∈ K.faces ↔ s.image vtx ∈ T) := fun s hd => by
    convert hfaces s hd
  replace hins : ∀ s ∈ K.faces, Disjoint s A → ∀ i, insert (a i) s ∈ K.faces ↔
      convexHull ℝ (s.image vtx : Set (EuclideanSpace ℝ (Fin 3))) ⊆ comp i := fun s hs hd i => by
    convert hins s hs hd i
  replace hequiv : ∀ s ∈ K.faces, Disjoint s A → ∀ x ∈ Q,
      (bary x ∈ closedFace s ↔ x ∈ convexHull ℝ (s.image vtx : Set (EuclideanSpace ℝ (Fin 3)))) :=
          fun s hs hd x hx => by
    convert hequiv s hs hd x hx
  set P₀ := K.stdRealization ∩ {y | ∀ c ∈ A, y c = 0}
  have hnA : ∀ {s : Finset (Fin n)}, Disjoint s A → ∀ {i}, i ∈ s → i ∉ A :=
    fun {_} hd {_} hi hiA => Finset.disjoint_left.1 hd hi hiA
  have hP₀ : ∀ {s}, s ∈ K.faces → Disjoint s A → closedFace s ⊆ P₀ := fun hs hd y hy =>
    ⟨closedFace_subset_realization K hs hy, fun c hc => hy.2 c fun h => hnA hd h hc⟩
  -- the inverse of the coordinates
  let back : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin 3)) := fun y => ∑ i, y i • vtx i
  have hback : ∀ y ∈ P₀, back y ∈ Q ∧ bary (back y) = y := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn hy
    refine ⟨?_, ?_⟩ <;> simp only [back, hsum w hw]
    exact hw
  have hbackc : Continuous back := by fun_prop
  obtain ⟨x₀, -⟩ := S.proj_surj (S.proj q₀)
  let j : (Fin n → ℝ) → X := fun y =>
    if h : back y ∈ Q then jQ ⟨back y, h⟩ else S.proj x₀
  have hjc : ContinuousOn j P₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (jQ.continuous.comp ((hbackc.comp continuous_subtype_val).subtype_mk
      fun y : P₀ => (hback y.1 y.2).1)).congr fun y => ?_
    simp [j, Set.domRestrict, (hback y.1 y.2).1]
  have hjback : ∀ y : Q, j (bary y.1) = jQ y := fun y => by
    have h : back (bary y.1) = y.1 := hsum y.1 y.2
    simp only [j, h, y.2, dif_pos]
  -- lifts of the vertices
  have hsingle : ∀ v, v ∉ A → Pi.single v (1 : ℝ) ∈ P₀ := fun v hv =>
    hP₀ (K.singleton_mem v) (Finset.disjoint_singleton_left.2 hv)
      (single_mem_closedFace (Finset.mem_singleton_self v))
  have hbv' : ∀ v, back (Pi.single v 1) = vtx v := fun v => by
    simp only [back]
    rw [Finset.sum_eq_single v (fun i _ hi => by simp [hi]) (by simp)]
    simp
  let xv : Fin n → UpperHalfSpace := fun v => if h : vtx v ∈ Q then x ⟨vtx v, h⟩ else q₀
  have hvQ : ∀ v, v ∉ A → vtx v ∈ Q := fun v hv => hbv' v ▸ (hback _ (hsingle v hv)).1
  have hjv : ∀ v (hv : v ∉ A), j (Pi.single v 1) = jQ ⟨vtx v, hvQ v hv⟩ := fun v hv => by
    simp only [j, hbv', hvQ v hv, dif_pos]
  have hxv : ∀ v, v ∉ A → S.proj (xv v) = j (Pi.single v 1) := fun v hv => by
    simp only [xv, dif_pos (hvQ v hv), hx, hjv v hv]
  have hhull : ∀ {s}, s ∈ K.faces → Disjoint s A → ∀ y ∈ closedFace s,
      back y ∈ convexHull ℝ (s.image vtx : Set (EuclideanSpace ℝ (Fin 3))) := fun {s} hs hd y hy =>
    (hequiv s hs hd _ (hback y (hP₀ hs hd hy)).1).1 ((hback y (hP₀ hs hd hy)).2.symm ▸ hy)
  have hedge' : ∀ s ∈ K.faces, Disjoint s A → ∀ f : (Fin n → ℝ) → UpperHalfSpace,
      ContinuousOn f (closedFace s) → (∀ y ∈ closedFace s, S.proj (f y) = j y) → ∀ v ∈ s, ∀ w ∈ s,
        ∀ d : S.Γ, f (Pi.single v 1) = xv v → f (Pi.single w 1) = d.1 (xv w) →
          dist (d.1 q₀) q₀ ≤ D := by
    intro s hs hd f hfc hfp v hv w hw d hfv hfw
    let seg : C(unitInterval, Fin n → ℝ) :=
      ⟨fun t => (1 - (t : ℝ)) • Pi.single v 1 + (t : ℝ) • Pi.single w 1, by fun_prop⟩
    have hseg : ∀ t, seg t ∈ closedFace s := fun t =>
      convex_closedFace s (single_mem_closedFace hv) (single_mem_closedFace hw)
        (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    let γ : Path (⟨vtx v, hvQ v (hnA hd hv)⟩ : Q) ⟨vtx w, hvQ w (hnA hd hw)⟩ :=
      { toFun := fun t => ⟨back (seg t), (hback _ (hP₀ hs hd (hseg t))).1⟩
        continuous_toFun := (hbackc.comp seg.continuous).subtype_mk _
        source' := Subtype.ext (by simp [seg, hbv'])
        target' := Subtype.ext (by simp [seg, hbv']) }
    obtain ⟨e, ⟨G, hG⟩, he⟩ := hedge _ ((hfaces s hd).1 hs) _ _ γ fun t => hhull hs hd _ (hseg t)
    have hLc : Continuous fun t => f (seg t) := hfc.comp_continuous seg.continuous hseg
    have h0 : f (seg 0) = G 0 := by
      rw [show seg 0 = Pi.single v 1 by simp [seg], hfv, G.source]
      simp only [xv, dif_pos (hvQ v (hnA hd hv))]
    have heq := congrFun (S.proj_isCoveringMap.eq_of_comp_eq hLc G.continuous
      (funext fun t => by
        show S.proj (f (seg t)) = S.proj (G t)
        rw [hfp _ (hseg t), hG]
        simp only [j, (hback _ (hP₀ hs hd (hseg t))).1, dif_pos]
        rfl) 0 h0) 1
    simp only [G.target] at heq
    rw [show seg 1 = Pi.single w 1 by simp [seg], hfw] at heq
    simp only [xv, dif_pos (hvQ w (hnA hd hw))] at heq
    suffices hde : d = e by rw [hde]; exact he
    refine (inv_mul_eq_one.1 (Subtype.ext (S.free _ (e⁻¹ * d).2 (x ⟨vtx w, hvQ w (hnA hd hw)⟩)
      ?_))).symm
    rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, heq]
    exact e.1.symm_apply_apply _
  -- the roots
  have hr : ∀ i, ∃ r, r ∉ A ∧ vtx r = (b i).1 ∧ insert (a i) {r} ∈ K.faces := by
    intro i
    obtain ⟨s, hs, hsb⟩ := hbv i
    have hsing : ({(b i).1} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ T :=
      (hT s hs).2.2.2 _ (Finset.singleton_subset_iff.2 hsb) (Finset.singleton_nonempty _)
    obtain ⟨u, hu, hud, huc, hub⟩ := (hcompiff i (b i).1 (b i).2).1 (hbc i)
    have hmem := (hequiv u hu hud _ (b i).2).1 hub
    have hbs : (b i).1 ∈ convexHull ℝ (({(b i).1} : Finset (EuclideanSpace ℝ (Fin 3))) : Set
        (EuclideanSpace ℝ (Fin 3))) :=
      subset_convexHull ℝ _ (by simp)
    have hi : (b i).1 ∈ u.image vtx := by
      have h := hint _ hsing _ ((hfaces u hud).1 hu) ⟨hbs, hmem⟩
      by_contra hn
      rw [Finset.coe_singleton, singleton_inter_eq_empty.2 (by simpa using hn),
        convexHull_empty] at h
      exact h
    obtain ⟨r, hr, hrb⟩ := Finset.mem_image.1 hi
    exact ⟨r, hnA hud hr, hrb, (K.isRelLowerSet_faces huc).2
      (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 hr)) (Finset.insert_nonempty _
          _)⟩
  choose r hrA hrb hrc using hr
  have hregion' : ∀ i, ∀ s ∈ K.faces, Disjoint s A → insert (a i) s ∈ K.faces →
      MapsTo j (closedFace s) (S.proj '' highPart (C.g i) 1) := fun i s hs hd hi y hy => by
    have hb := hback y (hP₀ hs hd hy)
    simp only [j, hb.1, dif_pos]
    exact hregion i _ ((hins s hs hd i).1 hi (hhull hs hd y hy))
  have hconn' : ∀ i, IsPreconnected
      (⋃ s ∈ {s | s ∈ K.faces ∧ Disjoint s A ∧ insert (a i) s ∈ K.faces}, closedFace s) := by
    intro i
    have hsub : comp i ⊆ Q := fun y hy => by
      obtain ⟨s, hs, -, hys⟩ := hcomp i y hy
      rw [hQ]
      exact mem_biUnion hs hys
    convert (hconn i).image bary (hbc'.mono hsub) using 1
    refine Subset.antisymm (iUnion₂_subset fun s ⟨hs, hd, hi⟩ y hy => ?_) ?_
    · exact ⟨back y, (hins s hs hd i).1 hi (hhull hs hd y hy), (hback y (hP₀ hs hd hy)).2⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨s, hs, hd, hi, hys⟩ := (hcompiff i y (hsub hy)).1 hy
      exact mem_biUnion (x := s) ⟨hs, hd, hi⟩ hys
  have hroot' : ∀ i, xv (r i) ∈ (δ₀ i).1 '' highPart (C.g i) 1 := fun i => by
    simp only [xv, dif_pos (hvQ _ (hrA i))]
    rw [show (⟨vtx (r i), hvQ _ (hrA i)⟩ : Q) = b i from Subtype.ext (hrb i)]
    exact hroot i
  obtain ⟨σ, z, hl, -⟩ := exists_conedLift hA ha hcard (fun s hs hd => hjc.mono (hP₀ hs hd)) xv hxv
    hD hedge' hregion' hconn' r (fun i => ⟨hrA i, hrc i⟩) δ₀ hroot' hδ₀
  refine ⟨n, K, A, vtx, a, bary, j, σ, z, hn.trans ?_, hl, huniq, hvi, hfaces, hins, hbc', hbp,
    hbij, hsum, hequiv, hcompiff, fun s' hs' => ?_, hjc, hjback⟩
  · refine Nat.add_le_add_right ((le_of_eq (by congr!)).trans (Finset.card_biUnion_le (s :=
      T) (t := id) |>.trans ?_)) _
    rw [mul_comm]
    exact ((Finset.sum_le_card_nsmul _ _ 4 fun s hs => (hT s hs).2.1).trans_eq (smul_eq_mul _ _))
  · -- a simplex is the image of the vertices in its hull
    let s : Finset (Fin n) := Finset.univ.filter fun i => i ∉ A ∧ vtx i ∈ s'
    have hd : Disjoint s A := Finset.disjoint_left.2 fun i hi => (Finset.mem_filter.1 hi).2.1
    have himg : s.image vtx = s' := by
      refine Finset.Subset.antisymm (fun y hy => ?_) fun y hy => ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
        exact (Finset.mem_filter.1 hi).2.2
      · have hsing : ({y} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ T :=
          (hT s' hs').2.2.2 _ (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty _)
        have hyQ : y ∈ Q := hQ ▸ mem_biUnion hsing (subset_convexHull ℝ _ (by simp))
        obtain ⟨hyK, hyA⟩ := hbij.mapsTo hyQ
        obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hyK
        obtain ⟨v, hv⟩ : ∃ v, bary y v ≠ 0 := by
          by_contra! h
          simpa [h] using hyu.1.2
        have hne : (u \ A).Nonempty :=
          ⟨v, Finset.mem_sdiff.2 ⟨mem_of_mem_closedFace_of_ne_zero hyu hv, fun h => hv (hyA v h)⟩⟩
        have hu' := (K.isRelLowerSet_faces hu).2 Finset.sdiff_subset hne
        have hyu' : bary y ∈ closedFace (u \ A) := ⟨hyu.1, fun i hi => by
          by_cases hiA : i ∈ A
          · exact hyA i hiA
          · exact hyu.2 i fun h => hi (Finset.mem_sdiff.2 ⟨h, hiA⟩)⟩
        have hmem := (hequiv _ hu' Finset.sdiff_disjoint y hyQ).1 hyu'
        have hy' : y ∈ (u \ A).image vtx := by
          have h := hint _ hsing _ ((hfaces _ Finset.sdiff_disjoint).1 hu')
            ⟨subset_convexHull ℝ _ (by simp), hmem⟩
          by_contra hn
          rw [Finset.coe_singleton, singleton_inter_eq_empty.2 (by simpa using hn),
            convexHull_empty] at h
          exact h
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy'
        exact Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hi).2, hy⟩)
    exact ⟨s, (hfaces s hd).2 (by rw [himg]; exact hs'), hd, himg⟩

end LowDimensionalTopology.Tower

end
