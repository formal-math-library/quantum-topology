/-
The ribbon graph of a drawing of the dual graph on a thickened surface in a bordism.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Exists
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Graph
import Canon.Lemmas.RibbonDiagram.DrawnParts

/-!
# The graph of a wall in a bordism

A drawing of the graph dual to a triangulation of a surface, thickened in a bordism, is a ribbon
graph of decorated cobordisms, with the product and the coproduct at the triangles.

## Main results

* `FieldTheoryResults.RTDefect.exists_triangle_of_end`: every end of an edge is at one triangle.
* `FieldTheoryResults.RTDefect.exists_graph_of_drawing`: the graph of a drawing.
* `FieldTheoryResults.RTDefect.exists_isWallGraph`: the graph in the bordism.
-/

open Set Filter Topology DefectTQFT.RTDefect TriangulationB
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsDualGraphDrawing IsWallGraph)
open CategoryTheory MonoidalCategory MonObj ComonObj DGGPR
open RibbonGraphB (level outward unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- An equality of arrows after composing with identifications at both sides. -/
theorem arrowMk_conj_eqToHom {D : Type*} [Category D] {X Y X' Y' : D} (f : X ⟶ Y) (h : X' = X)
    (h' : Y = Y') : Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h
  subst h'
  simp

/-- A member of the first of two related lists is related to one of the second. -/
theorem exists_of_forall₂_mem {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha
      exact ⟨b, by simp [hb], hR⟩

variable {F : BordismB.ClosedOrientedManifold 2} {T : TriangulationB F.carrier}

/-- A signed triangle is a triangle. -/
theorem isTriangle_of_hasTriangleSign {a b c : Fin T.numVertices} {σ : ℤˣ}
    (h : HasTriangleSign T a b c σ) : T.IsTriangle a b c :=
  isTriangle_of_listing h.2.2.1 h.2.2.2.1

/-- **Every end of an edge is at one triangle**: at the head (`b`) it is the outer edge of a
positive triangle or one of the two short edges of a negative one, at the tail the other way
round. -/
theorem exists_triangle_of_end (hT : T.IsOfClass (𝓡 2) 1) {i j : Fin T.numVertices} (hij : i < j)
    (he : ({i, j} : Finset _) ∈ T.faces) (b : Bool) :
    ∃ x y z σ, HasTriangleSign T x y z σ ∧
      ((i = x ∧ j = z ∧ σ = if b then 1 else -1) ∨
        ((i = y ∧ j = z ∨ i = x ∧ j = y) ∧ σ = if b then -1 else 1)) := by
  obtain ⟨k, -, hk⟩ := exists_third hT F.orientation hij.ne he
  obtain ⟨ht, hs, -⟩ := hk b
  rcases lt_or_gt_of_ne ht.ne_bc with hjk | hkj
  · exact ⟨i, j, k b, _, ⟨hij, hjk, hs⟩, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩⟩
  rcases lt_or_gt_of_ne ht.ne_ac with hik | hki
  · refine ⟨i, k b, j, _, ⟨hik, hkj, hs.swap⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩
    cases b <;> simp
  · have ht' : T.IsTriangle j (k b) i := ⟨ht.ne_bc, ht.ne_ab.symm, ht.ne_ac.symm, by
      convert ht.mem using 1
      ext
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto⟩
    exact ⟨k b, i, j, _, ⟨hki, hij, (hs.rotate hT ht).rotate hT ht'⟩,
      Or.inr ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {Φ : F.carrier × ℝ → W.carrier}

/-- **A drawing of the dual graph on a thickened surface is a ribbon graph of the bordism**,
with the ribbons along its curves and the product and the coproduct on its squares, all whose edges
are directed upwards. -/
theorem exists_graph_of_drawing (hT : T.IsOfClass (𝓡 2) 1) (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (hΦ : IsThickening W.orientation Φ) {square : _} {core : _}
    (hdr : IsDualGraphDrawing T square core) (A : C) [FrobeniusObj A] :
    ∃ G : CobordismGraph (S := S) (S' := S') W,
      G.figure.1 = {z | ∃ i j, i < j ∧ ({i, j} : Finset (Fin T.numVertices)) ∈ T.faces ∧
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = ⟨Φ (core i j s, 0),
            a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j r, 0)) s 1,
            b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j s, r)) 0 1 +
              c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j r, 0)) s 1, A⟩} ∧
      G.figure.2 = {w | ∃ i j l σ, HasTriangleSign T i j l σ ∧
        IsSameCoupon (fun q : unitSquare => Φ (square i j l q, 0)) w.1 ∧
          w.2 = if σ = 1 then Arrow.mk Δ[A] else Arrow.mk μ[A]} ∧
      ∀ c, G.diagram.couponRow c = ([(A, true)], [(A, true), (A, true)], Arrow.mk Δ[A]) ∨
        G.diagram.couponRow c = ([(A, true), (A, true)], [(A, true)], Arrow.mk μ[A]) := by
  obtain ⟨hsq, hcore, hdisj, hoff, hpos, hneg⟩ := id hdr
  obtain ⟨nE, ⟨emE⟩⟩ := Finite.exists_equiv_fin (OrderedEdge T)
  obtain ⟨nN, ⟨emN⟩⟩ := Finite.exists_equiv_fin (OrderedTriangle T)
  choose σ hσ using fun t : OrderedTriangle T => exists_hasSimplexSign hT t.2.1 (o := F.orientation)
  have hsign : ∀ t, HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (σ t) :=
    fun t => ⟨t.2.2.1, t.2.2.2, hσ t⟩
  let ac : OrderedTriangle T → OrderedEdge T := fun t => ⟨(t.1.1, t.1.2.2), t.2.2.1.trans t.2.2.2,
    pair_mem_faces t.2.1 (Or.inl rfl) (Or.inr (Or.inr rfl))⟩
  let bc : OrderedTriangle T → OrderedEdge T := fun t => ⟨(t.1.2.1, t.1.2.2), t.2.2.2,
    pair_mem_faces t.2.1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))⟩
  let ab : OrderedTriangle T → OrderedEdge T := fun t => ⟨(t.1.1, t.1.2.1), t.2.2.1,
    pair_mem_faces t.2.1 (Or.inl rfl) (Or.inr (Or.inl rfl))⟩
  let ends : OrderedTriangle T → Bool → List (OrderedEdge T × Bool) := fun t top =>
    if σ t = 1 then (if top then [(bc t, false), (ab t, false)] else [(ac t, true)])
    else (if top then [(ac t, false)] else [(bc t, true), (ab t, true)])
  let cv : Fin nE → ℝ → F.carrier := fun r => core (emE.symm r).1.1 (emE.symm r).1.2
  let sq : Fin nN → ℝ × ℝ → F.carrier := fun c =>
    square (emN.symm c).1.1 (emN.symm c).1.2.1 (emN.symm c).1.2.2
  let legs : Fin nN → Bool → List (Fin nE × Bool) := fun c top =>
    (ends (emN.symm c) top).map fun p => (emE p.1, p.2)
  -- every leg is attached, in order
  have hatt : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun p x => p.2 = !top ∧ x ∈ Ioo (0 : ℝ) 1 ∧
        IsAttachedAt (cv p.1) (sq c) (level p.2) x top)
        (legs c top) xs := by
    intro c top
    set t := emN.symm c with ht
    simp only [legs, List.forall₂_map_left_iff, cv, sq, ← ht, Equiv.symm_apply_apply, ends]
    rcases Int.units_eq_one_or (σ t) with h | h
    · obtain ⟨x, y, z, hx, hy, hz, hyz, h1, h2, h3⟩ := hpos _ _ _ (h ▸ hsign t)
      cases top <;> simp only [h, if_true, Bool.false_eq_true, if_false]
      · refine ⟨[x], by simp [List.sortedLT_iff_pairwise], by simpa using hx, ?_⟩
        exact .cons ⟨rfl, hx, by simpa [level] using h1⟩ .nil
      · refine ⟨[y, z], by simpa [List.sortedLT_iff_pairwise] using hyz,
          by simpa using And.intro hy hz, ?_⟩
        exact .cons ⟨rfl, hy, by simpa [level] using h2⟩
          (.cons ⟨rfl, hz, by simpa [level] using h3⟩ .nil)
    · obtain ⟨x, y, z, hx, hy, hz, hyz, h1, h2, h3⟩ := hneg _ _ _ (h ▸ hsign t)
      cases top <;> simp only [h, if_true, Bool.false_eq_true, if_false,
        show ¬ ((-1 : ℤˣ) = 1) by decide]
      · refine ⟨[y, z], by simpa [List.sortedLT_iff_pairwise] using hyz,
          by simpa using And.intro hy hz, ?_⟩
        exact .cons ⟨rfl, hy, by simpa [level] using h2⟩
          (.cons ⟨rfl, hz, by simpa [level] using h3⟩ .nil)
      · refine ⟨[x], by simp [List.sortedLT_iff_pairwise], by simpa using hx, ?_⟩
        exact .cons ⟨rfl, hx, by simpa [level] using h1⟩ .nil
  have hleg : ∀ c top p, p ∈ legs c top → p.2 = !top ∧ ∃ x ∈ Ioo (0 : ℝ) 1,
      IsAttachedAt (cv p.1) (sq c) (level p.2) x top := fun c top p hp => by
    obtain ⟨xs, -, -, hall⟩ := hatt c top
    obtain ⟨x, -, h1, hx, h2⟩ := exists_of_forall₂_mem hall hp
    exact ⟨h1, x, hx, h2⟩
  have hbase : ∀ {x : ℝ} (top : Bool), x ∈ Ioo (0 : ℝ) 1 → (x, level top) ∈ unitSquare :=
    fun top hx => ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  have hsqi := fun c => hsq _ _ _ _ (hsign (emN.symm c))
  have hsqinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, sq c q = sq c' q' →
      c = c' ∧ q = q' := by
    intro c c' q hq q' hq' he
    have h1 := (hsqi c).2.2.1 (mem_image_of_mem _ hq)
    have h2 := (hsqi c').2.2.1 (mem_image_of_mem _ hq')
    change sq c q ∈ _ at h1
    rw [he] at h1
    have hc : c = c' :=
      emN.symm.injective (OrderedTriangle.ext_vertices (eq_of_mem_openFace h1 h2))
    exact ⟨hc, (hsqi c).2.1 hq hq' (he.trans (by rw [hc]))⟩
  -- every end of an edge is a leg
  have hend : ∀ r b, ∃ c top, (r, b) ∈ legs c top := by
    intro r b
    obtain ⟨x, y, z, s, hxyz, hcase⟩ :=
      exists_triangle_of_end hT (emE.symm r).2.1 (emE.symm r).2.2 b
    set t : OrderedTriangle T :=
      ⟨(x, y, z), isTriangle_of_hasTriangleSign hxyz, hxyz.1, hxyz.2.1⟩
    have hst : s = σ t := hasSimplexSign_inj hT t.2.1 hxyz.2.2 (hσ t)
    rw [hst] at hcase
    suffices ∃ top, (emE.symm r, b) ∈ ends t top by
      obtain ⟨top, h⟩ := this
      exact ⟨emN t, top, List.mem_map.2 ⟨_, by rwa [Equiv.symm_apply_apply], by simp⟩⟩
    have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    rcases hcase with ⟨hi, hj, hs⟩ | ⟨hij, hs⟩
    · have hr : emE.symm r = ac t := Subtype.ext (Prod.ext hi hj)
      refine ⟨!b, ?_⟩
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;>
        simp [ends, hs, hr, hne]
    · refine ⟨!b, ?_⟩
      rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hr : emE.symm r = bc t := Subtype.ext (Prod.ext hi hj)
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;>
          simp [ends, hs, hr, hne]
      · have hr : emE.symm r = ab t := Subtype.ext (Prod.ext hi hj)
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;>
          simp [ends, hs, hr, hne]
  have habbc : ∀ t b, (bc t, b) ≠ (ab t, b) := fun t b h =>
    t.2.2.1.ne' (congrArg (fun p : OrderedEdge T × Bool => p.1.1.1) h)
  let Γ : RibbonGraphB :=
    { ribbons := nE
      coupons := nN
      dir := fun _ => true
      annular := fun _ => false
      legs := legs
      legs_nodup := fun c top => by
        refine List.Nodup.map (fun p q h => ?_) ?_
        · exact Prod.ext (emE.injective (congrArg Prod.fst h))
            (congrArg (fun u : Fin nE × Bool => u.2) h)
        · simp only [ends]
          split_ifs <;> simp [habbc]
      legs_disjoint := fun c top c' top' hne p hp hp' => by
        obtain ⟨h1, x, hx, h2, -⟩ := hleg c top p hp
        obtain ⟨h1', x', hx', h2', -⟩ := hleg c' top' p hp'
        obtain rfl : top = top' := Bool.not_inj_iff.1 (h1.symm.trans h1')
        exact hne (Prod.ext (hsqinj c c' _ (hbase _ hx) _ (hbase _ hx') (h2.symm.trans h2')).1 rfl)
      annular_not_leg := fun r e c top h => by simp at h }
  have hcolour : ∀ c top, Γ.baseColour (fun _ => A) c top =
      RibbonGraphB.tensorList ((ends (emN.symm c) top).map fun _ => A) := fun c top => by
    unfold RibbonGraphB.baseColour
    refine congrArg RibbonGraphB.tensorList ?_
    rw [show (ends (emN.symm c) top).map (fun _ => A) = (legs c top).map fun _ => A from
      (List.map_map (g := fun _ => A)).symm]
    refine List.map_congr_left fun p hp => ?_
    have h1 := (hleg c top p hp).1
    simp [RibbonGraphB.legColour, RibbonGraphB.upward, Γ, h1]
  have h1 : ∀ c, σ (emN.symm c) = 1 → Γ.baseColour (fun _ => A) c false = A ∧
      A ⊗ A = Γ.baseColour (fun _ => A) c true := fun c h => by
    simp [hcolour, ends, h, RibbonGraphB.tensorList]
  have h2 : ∀ c, σ (emN.symm c) ≠ 1 → Γ.baseColour (fun _ => A) c false = A ⊗ A ∧
      A = Γ.baseColour (fun _ => A) c true := fun c h => by
    simp [hcolour, ends, h, RibbonGraphB.tensorList]
  let col : Γ.Colouring C :=
    { ribbon := fun _ => A
      coupon := fun c => if h : σ (emN.symm c) = 1 then
          eqToHom (h1 c h).1 ≫ Δ[A] ≫ eqToHom (h1 c h).2
        else eqToHom (h2 c h).1 ≫ μ[A] ≫ eqToHom (h2 c h).2 }
  have hcoupon : ∀ c, Arrow.mk (col.coupon c) =
      if σ (emN.symm c) = 1 then Arrow.mk Δ[A] else Arrow.mk μ[A] := fun c => by
    by_cases h : σ (emN.symm c) = 1
    · simp only [col, dif_pos h, if_pos h]
      exact arrowMk_conj_eqToHom _ _ _
    · simp only [col, dif_neg h, if_neg h]
      exact arrowMk_conj_eqToHom _ _ _
  have hcv := fun r => hcore _ _ (emE.symm r).2.1 (emE.symm r).2.2
  let P : FlatGraph F C :=
    { graph := Γ
      colouring := col
      curve := cv
      square := sq
      dir_eq := fun _ => rfl
      annular_eq := fun _ => rfl
      curve_smooth := fun r => (hcv r).1
      curve_regular := fun r => (hcv r).2.2.1
      square_smooth := fun c => (hsqi c).1
      square_positive := fun c => (hsqi c).2.2.2
      curve_injective := fun r r' s hs s' hs' h => by
        obtain ⟨h1, h2⟩ := hdisj _ _ _ _ (emE.symm r).2.1 (emE.symm r').2.1 (emE.symm r).2.2
          (emE.symm r').2.2 s hs s' hs' h
        obtain rfl : r = r' := emE.symm.injective (Subtype.ext (Prod.ext h1 h2))
        exact ⟨rfl, (hcv r).2.1 hs hs' h⟩
      square_injective := hsqinj
      curve_square := fun r c s hs q hq h => by
        obtain ⟨b, rfl⟩ : ∃ b, s = level b := by
          rcases hoff _ _ _ _ _ _ (emE.symm r).2.1 (emE.symm r).2.2 (hsign (emN.symm c)) s hs
            ⟨q, hq, h.symm⟩ with rfl | rfl
          · exact ⟨false, by simp [level]⟩
          · exact ⟨true, by simp [level]⟩
        obtain ⟨c', top, hmem⟩ := hend r b
        obtain ⟨-, x, hx, hx', -⟩ := hleg c' top _ hmem
        obtain ⟨rfl, rfl⟩ := hsqinj c' c _ (hbase top hx) q hq (hx'.symm.trans h)
        exact ⟨b, top, hmem, rfl, rfl⟩
      legs_attached := fun c top => by
        obtain ⟨xs, hsort, hxs, hall⟩ := hatt c top
        exact ⟨xs, hsort, hxs, hall.imp fun _ _ h => ⟨h.1, h.2.2⟩⟩
      attached := hend }
  obtain ⟨G, hG, hrow⟩ := P.exists_thickenedGraph_legs hS hS' hΦ
  refine ⟨G, ?_, ?_, fun c => ?_⟩
  · rw [hG]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨_, _, (emE.symm r).2.1, (emE.symm r).2.2, s, hs, a, ha, b, hb, c, rfl⟩
    · rintro ⟨i, j, hij, he, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨r, hr⟩ := emE.symm.surjective ⟨(i, j), hij, he⟩
      obtain rfl : (emE.symm r).1.1 = i := by rw [hr]
      obtain rfl : (emE.symm r).1.2 = j := by rw [hr]
      exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · rw [hG]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨c, hw, hsame⟩
      exact ⟨_, _, _, _, hsign (emN.symm c), hsame, hw.trans (hcoupon c)⟩
    · rintro ⟨i, j, l, s, hijl, hsame, hw⟩
      obtain ⟨c, hc⟩ := emN.symm.surjective
        ⟨(i, j, l), isTriangle_of_hasTriangleSign hijl, hijl.1, hijl.2.1⟩
      obtain rfl : (emN.symm c).1.1 = i := by rw [hc]
      obtain rfl : (emN.symm c).1.2.1 = j := by rw [hc]
      obtain rfl : (emN.symm c).1.2.2 = l := by rw [hc]
      obtain rfl : s = σ (emN.symm c) :=
        hasSimplexSign_inj hT (emN.symm c).2.1 hijl.2.2 (hσ _)
      exact ⟨c, hw.trans (hcoupon c).symm, hsame⟩
  · obtain ⟨c', harr, hlegs⟩ := hrow c
    have hl : ∀ top, G.diagram.legRow c top = (ends (emN.symm c') top).map fun _ => (A, true) :=
      fun top => by
        refine (hlegs top).trans (Eq.trans (List.map_congr_left fun p hp => ?_)
          (List.map_map (g := fun _ => (A, true))))
        have h1 := (hleg c' top p hp).1
        simp [P, col, Γ, RibbonGraphB.upward, h1]
    have ha : Arrow.mk (G.diagram.colouring.coupon c) = _ := harr.trans (hcoupon c')
    by_cases h : σ (emN.symm c') = 1
    · exact Or.inl (Prod.ext ((hl false).trans (by simp [ends, h])) (Prod.ext
        ((hl true).trans (by simp [ends, h])) (ha.trans (if_pos h))))
    · exact Or.inr (Prod.ext ((hl false).trans (by simp [ends, h])) (Prod.ext
        ((hl true).trans (by simp [ends, h])) (ha.trans (if_neg h))))

/-- The graph of a drawing is a wall graph. -/
theorem exists_isWallGraph (hT : T.IsOfClass (𝓡 2) 1) (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (hΦ : IsThickening W.orientation Φ) {square : _} {core : _}
    (hdr : IsDualGraphDrawing T square core) (A : C) [FrobeniusObj A] :
    ∃ G : CobordismGraph (S := S) (S' := S') W, IsWallGraph A W.orientation Φ T G.figure := by
  obtain ⟨G, h₁, h₂, -⟩ := exists_graph_of_drawing hT hS hS' hΦ hdr A
  exact ⟨G, hΦ, square, core, hdr, h₁, h₂⟩

end FieldTheoryResults.RTDefect

end
