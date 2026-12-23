/-
Potentials on the curves of a torus with two punctures which do not separate.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BandCurves
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CrossingLabels

/-!
# Potentials on the curves which do not separate

Label the pairs of disjoint essential curves of a torus with two punctures by elements of a group,
so that the labels cancel round triangles and round pentagons.  Two curves which are disjoint,
isotopic or cross once get the product of the labels over a curve near both.  These labels cancel
along the elementary changes of paths of maximal cut systems, and the paths with given ends differ
by such changes. So the labels are the differences of a function on the curves which do not
separate.

## Main definitions

* `AdditionalLemmas.Lego.cutCurve`: the curve of a cut system.
* `AdditionalLemmas.Lego.linkLabel`: the label of two curves over a third one.
* `AdditionalLemmas.Lego.IsPentagonal`: labels which cancel round pentagons.

## Main results

* `AdditionalLemmas.Lego.prod_linkLabel_face`: the elementary changes.
* `AdditionalLemmas.Lego.exists_potential_cutVertex`: the function.
-/

noncomputable section

open Set Surface Topology SimpleGraph
open BordismPresentation.CurveComplex BordismPresentation.FlagWalks Published2.Links.TwoComplex
open Canon (SimpleClosedCurve ManifoldOrientation CutVertex IsAnnularBand IsCompactlyIsotopicToId)
open scoped Manifold ContDiff

namespace AdditionalLemmas.Lego

section Lists

variable {V Γ : Type*} [Group Γ]

/-- The labels along a list which is cut at a vertex. -/
theorem prod_zipWith_append (θ : V → V → Γ) (a : V) (w : List V) : ∀ u : List V,
    ((u ++ a :: w).zipWith θ (u ++ a :: w).tail).prod =
      ((u ++ [a]).zipWith θ (u ++ [a]).tail).prod * ((a :: w).zipWith θ (a :: w).tail).prod
  | [] => by simp
  | [c] => by simp
  | c :: d :: u => by
    have := prod_zipWith_append θ a w (d :: u)
    simp only [List.cons_append, List.tail_cons, List.zipWith_cons_cons, List.prod_cons] at this ⊢
    rw [this, mul_assoc]

/-- A piece of a list may be replaced by one with the same ends and the same product of labels. -/
theorem prod_zipWith_congr (θ : V → V → Γ) {s t : List V} (hh : s.head? = t.head?)
    (hl : s.getLast? = t.getLast?) (hs : s ≠ [])
    (h : (s.zipWith θ s.tail).prod = (t.zipWith θ t.tail).prod) (u v : List V) :
    ((u ++ s ++ v).zipWith θ (u ++ s ++ v).tail).prod =
      ((u ++ t ++ v).zipWith θ (u ++ t ++ v).tail).prod := by
  have key : ∀ {a b : V} {s : List V}, s.head? = some a → s.getLast? = some b →
      ((u ++ s ++ v).zipWith θ (u ++ s ++ v).tail).prod =
        ((u ++ [a]).zipWith θ (u ++ [a]).tail).prod *
          ((s.zipWith θ s.tail).prod * ((b :: v).zipWith θ (b :: v).tail).prod) := by
    intro a b s hs hs'
    obtain ⟨s₁, rfl⟩ := List.head?_eq_some_iff.1 hs
    obtain ⟨s₂, hs₂⟩ := List.getLast?_eq_some_iff.1 hs'
    rw [List.append_assoc, List.cons_append, prod_zipWith_append θ a (s₁ ++ v) u,
      ← List.cons_append, hs₂, ← prod_zipWith_append θ b v s₂, List.append_assoc,
      List.singleton_append]
  rw [key (List.head?_eq_some_head hs) (List.getLast?_eq_some_getLast hs),
    key (hh ▸ List.head?_eq_some_head hs) (hl ▸ List.getLast?_eq_some_getLast hs), h]

end Lists

variable {P : Finset (standard 1)} {Γ : Type*} [Group Γ]

/-- The curve of a cut system of one curve does not separate. -/
theorem isConnected_compl_curve {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (x : CutVertex 1 F) :
    IsConnected (x.curve 0).rangeᶜ :=
  (show ⋃ i, (x.curve i).range = (x.curve 0).range from ciSup_unique) ▸ x.isCutSystem.2

/-- The curve of a cut system of a torus with two punctures. -/
def cutCurve [CompactSpace (standard 1)] (hP : P.card = 2) (x : CutVertex 1 (puncturedTorus P)) :
    {C : Set (puncturedTorus P) // IsEssentialCurve C} :=
  ⟨(x.curve 0).range, isEssentialCurve_of_isConnected_compl (isOfType_standard_iff.2 rfl) hP
    (x.curve 0).isSimpleClosedCurve_range (isConnected_compl_curve x)⟩

variable [CompactSpace (standard 1)] [ConnectedSpace (puncturedTorus P)]
  {L : {C : Set (puncturedTorus P) // IsEssentialCurve C} →
    {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ}
  {X Y Z D : {C : Set (puncturedTorus P) // IsEssentialCurve C}}

open Classical in
/-- The label of two curves: the product of the labels over a curve near both. -/
def linkLabel (L : {C : Set (puncturedTorus P) // IsEssentialCurve C} →
    {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ)
    (X Y : {C : Set (puncturedTorus P) // IsEssentialCurve C}) : Γ :=
  if h : ∃ D, Near (curveGraph (puncturedTorus P)) (classOf X) (classOf D) ∧
    Near (curveGraph (puncturedTorus P)) (classOf D) (classOf Y) then
    nearLabel L X h.choose * nearLabel L h.choose Y else 1

/-- The label of two curves with near classes. -/
theorem linkLabel_of_near (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    (h : Near (curveGraph (puncturedTorus P)) (classOf X) (classOf Y)) :
    linkLabel L X Y = nearLabel L X Y := by
  have h' : ∃ D, Near (curveGraph (puncturedTorus P)) (classOf X) (classOf D) ∧
    Near (curveGraph (puncturedTorus P)) (classOf D) (classOf Y) := ⟨Y, h, .refl _⟩
  rw [linkLabel, dif_pos h']
  exact nearLabel_mul hL h'.choose_spec.1 h'.choose_spec.2 h

/-- The label of two curves which cross once. -/
theorem linkLabel_of_meetsOnce (hP : P.card = 2)
    (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    {x y : SimpleClosedCurve (𝓡 2) (puncturedTorus P)} (hxy : x.MeetsOnce y) (hX : X.1 = x.range)
    (hY : Y.1 = y.range) (hXD : Near (curveGraph (puncturedTorus P)) (classOf X) (classOf D))
    (hDY : Near (curveGraph (puncturedTorus P)) (classOf D) (classOf Y)) :
    linkLabel L X Y = nearLabel L X D * nearLabel L D Y := by
  have h' : ∃ D, Near (curveGraph (puncturedTorus P)) (classOf X) (classOf D) ∧
    Near (curveGraph (puncturedTorus P)) (classOf D) (classOf Y) := ⟨D, hXD, hDY⟩
  rw [linkLabel, dif_pos h']
  exact nearLabel_mul_eq hP hL hxy hX hY h'.choose_spec.1 h'.choose_spec.2 hXD hDY

omit [ConnectedSpace (puncturedTorus P)] in
/-- Curves which differ by an isotopy with compact support have one class. -/
theorem classOf_eq_of_image (hP : P.card = 2) {x y : CutVertex 1 (puncturedTorus P)}
    {h : puncturedTorus P → puncturedTorus P} (hh : IsCompactlyIsotopicToId (𝓡 2) h)
    {σ : Equiv.Perm (Fin 1)} (him : ∀ i, h '' (x.curve i).range = (y.curve (σ i)).range) :
    classOf (cutCurve hP x) = classOf (cutCurve hP y) := by
  refine (EssentialCurveClass.mk_eq_mk_iff _ _).2 ?_
  have := isotopicB_image hh (x.curve 0).range
  rwa [him 0, Subsingleton.elim (σ 0) 0] at this

omit [ConnectedSpace (puncturedTorus P)] in
/-- Neutral steps lead to near curves. -/
theorem near_of_isNeutralStep (hP : P.card = 2) {x y : CutVertex 1 (puncturedTorus P)}
    (h : x.IsNeutralStep y) :
    Near (curveGraph (puncturedTorus P)) (classOf (cutCurve hP x)) (classOf (cutCurve hP y)) := by
  rcases h with ⟨h, σ, hh, him⟩ | ⟨i, σ, hd, -⟩
  · exact .inl (classOf_eq_of_image hP hh him)
  · rw [Subsingleton.elim i 0, Subsingleton.elim (σ 0) 0] at hd
    exact near_classOf (literalGraph_adj_of_disjoint hd)

/-- The label of a step is the product of the labels over any curve near both ends. -/
theorem linkLabel_of_isStep (hP : P.card = 2) (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    {x y : CutVertex 1 (puncturedTorus P)} (h : x.IsStep y)
    (hXD : Near (curveGraph (puncturedTorus P)) (classOf (cutCurve hP x)) (classOf D))
    (hDY : Near (curveGraph (puncturedTorus P)) (classOf D) (classOf (cutCurve hP y))) :
    linkLabel L (cutCurve hP x) (cutCurve hP y) =
      nearLabel L (cutCurve hP x) D * nearLabel L D (cutCurve hP y) := by
  rcases h with h | ⟨i, h, -⟩
  · have hn := near_of_isNeutralStep hP h
    rw [linkLabel_of_near hL hn, nearLabel_mul hL hXD hDY hn]
  · rw [Subsingleton.elim i 0] at h
    exact linkLabel_of_meetsOnce hP hL h rfl rfl hXD hDY

omit [ConnectedSpace (puncturedTorus P)] in
/-- Some curve is near both ends of a step. -/
theorem exists_near_of_isStep (hP : P.card = 2) {x y : CutVertex 1 (puncturedTorus P)}
    (h : x.IsStep y) : ∃ D : {C : Set (puncturedTorus P) // IsEssentialCurve C},
      Near (curveGraph (puncturedTorus P)) (classOf (cutCurve hP x)) (classOf D) ∧
        Near (curveGraph (puncturedTorus P)) (classOf D) (classOf (cutCurve hP y)) := by
  rcases h with h | ⟨i, h, -⟩
  · exact ⟨_, .refl _, near_of_isNeutralStep hP h⟩
  · rw [Subsingleton.elim i 0] at h
    obtain ⟨W, hW, hWxy, -⟩ := exists_ring hP h isCompact_empty (empty_disjoint _)
    obtain ⟨h1, h2⟩ := disjoint_union_right.1 hWxy
    exact ⟨⟨W, hW⟩, near_classOf (literalGraph_adj_of_disjoint h1.symm),
      near_classOf (literalGraph_adj_of_disjoint h2)⟩

/-- **Pentagons.**  The labels cancel round pentagons: two disjoint curves which are not isotopic, a
third one which crosses each of them once, and a curve off the third and each of the first two. -/
def IsPentagonal (L : {C : Set (puncturedTorus P) // IsEssentialCurve C} →
    {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ) : Prop :=
  ∀ (x y z : SimpleClosedCurve (𝓡 2) (puncturedTorus P)), Disjoint x.range y.range →
    x.MeetsOnce z → y.MeetsOnce z → ∀ X Y Z : {C : Set (puncturedTorus P) // IsEssentialCurve C},
      X.1 = x.range → Y.1 = y.range → Z.1 = z.range → classOf X ≠ classOf Y →
        ∃ D E : {C : Set (puncturedTorus P) // IsEssentialCurve C}, Disjoint X.1 D.1 ∧
          Disjoint D.1 Z.1 ∧ Disjoint Y.1 E.1 ∧ Disjoint E.1 Z.1 ∧
            L X Y * (L Y E * L E Z) = L X D * L D Z

/-- **Elementary changes keep the labels.** -/
theorem prod_linkLabel_face (hP : P.card = 2) (hL : IsCocycle (curveComplex (puncturedTorus P)) L)
    (hp : IsPentagonal L) {s t : List (CutVertex 1 (puncturedTorus P))} (h : CutVertex.Face s t) :
    (s.zipWith (fun x y => linkLabel L (cutCurve hP x) (cutCurve hP y)) s.tail).prod =
      (t.zipWith (fun x y => linkLabel L (cutCurve hP x) (cutCurve hP y)) t.tail).prod := by
  cases h with
  | backtrack h h' =>
    obtain ⟨D, h1, h2⟩ := exists_near_of_isStep hP h
    simp only [List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
      List.prod_nil, mul_one]
    rw [linkLabel_of_isStep hP hL h h1 h2, linkLabel_of_isStep hP hL h' h2.symm h1.symm, mul_assoc,
      ← mul_assoc (nearLabel L D _), nearLabel_mul_symm hL h2, one_mul, nearLabel_mul_symm hL h1]
  | neutral h h' h'' =>
    have := near_of_isNeutralStep hP h
    have h2 := near_of_isNeutralStep hP h'
    have h3 := near_of_isNeutralStep hP h''
    simp only [List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
      List.prod_nil, mul_one]
    rw [linkLabel_of_near hL this, linkLabel_of_near hL h2, linkLabel_of_near hL h3,
      nearLabel_mul hL this h2 h3]
  | trivial =>
    simp only [List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
      List.prod_nil, mul_one]
    rw [linkLabel_of_near hL (.refl _), nearLabel_self hL]
  | @transport x y x' y' h σ hh hx hy hs hs' =>
    have ex := classOf_eq_of_image hP hh hx
    have ey := classOf_eq_of_image hP hh hy
    obtain ⟨D, h1, h2⟩ := exists_near_of_isStep hP (.inr hs)
    have h1' := h1
    have h2' := h2
    rw [ex] at h1'
    rw [ey] at h2'
    simp only [List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
      List.prod_nil, mul_one]
    rw [linkLabel_of_near hL (.inl ex), linkLabel_of_near hL (.inl ey),
      linkLabel_of_isStep hP hL (.inr hs) h1 h2, linkLabel_of_isStep hP hL (.inr hs') h1' h2',
      mul_assoc, nearLabel_mul hL h2 (.inl ey) h2', ← mul_assoc, nearLabel_mul hL (.inl ex) h1' h1]
  | @triangle x y z i e ε h hxy hyz hxz he her hh him =>
    obtain rfl := Subsingleton.elim i 0
    -- a curve off the first two curves is isotopic to one off the third
    obtain ⟨W, hW, hWxy, -⟩ := exists_ring hP hxy.1 isCompact_empty (empty_disjoint _)
    obtain ⟨hWx, hWy⟩ := disjoint_union_right.1 hWxy
    obtain ⟨Φ, hΦ, hΦ', h0, rfl, hK⟩ := id hh
    let G := (Canon.Band.twistHomeomorph he ε).trans (Φ 1).toHomeomorph
    have hG : ∀ A, G '' A = Φ 1 '' (Canon.Band.twist e ε '' A) := fun A =>
      image_comp (Φ 1) (Canon.Band.twist e ε) A
    have hWG : IsotopicB W (G '' W) := by
      rw [hG]
      exact (isotopicB_twist he hW.1.isCompact (fun t ht =>
        disjoint_left.1 hWy ht (her ▸ mem_range_self t)) ε).trans (isotopicB_image hh _)
    have hD : classOf ⟨W, hW⟩ = classOf ⟨G '' W, hW.image G⟩ :=
      (EssentialCurveClass.mk_eq_mk_iff _ _).2 hWG
    have h1 : Near (curveGraph (puncturedTorus P)) (classOf (cutCurve hP x)) (classOf ⟨W, hW⟩) :=
      near_classOf (literalGraph_adj_of_disjoint hWx.symm)
    have h2 : Near (curveGraph (puncturedTorus P)) (classOf ⟨W, hW⟩) (classOf (cutCurve hP y)) :=
      near_classOf (literalGraph_adj_of_disjoint hWy)
    have h3 : Near (curveGraph (puncturedTorus P)) (classOf ⟨W, hW⟩) (classOf (cutCurve hP z)) := by
      rw [hD]
      refine near_classOf (literalGraph_adj_of_disjoint ?_)
      change Disjoint (G '' W) (z.curve 0).range
      rw [← him, ← hG]
      exact (disjoint_image_iff G.injective).2 hWx
    simp only [List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
      List.prod_nil, mul_one]
    rw [linkLabel_of_isStep hP hL (.inr ⟨0, hxy⟩) h1 h2, linkLabel_of_isStep hP hL (.inr ⟨0, hyz⟩)
      h2.symm h3, linkLabel_of_isStep hP hL (.inr ⟨0, hxz⟩) h1 h3, mul_assoc,
      ← mul_assoc (nearLabel L ⟨W, hW⟩ _), nearLabel_mul_symm hL h2, one_mul]
  | @slide x y z i hxy hyz hxz =>
    obtain rfl := Subsingleton.elim i 0
    simp only [List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
      List.prod_nil, mul_one]
    by_cases hcl : classOf (cutCurve hP x) = classOf (cutCurve hP y)
    · obtain ⟨D, h1, h2⟩ := exists_near_of_isStep hP (.inr ⟨0, hxz⟩)
      have h1' := h1
      rw [hcl] at h1'
      rw [linkLabel_of_near hL (.inl hcl), linkLabel_of_isStep hP hL (.inr ⟨0, hyz⟩) h1' h2,
        linkLabel_of_isStep hP hL (.inr ⟨0, hxz⟩) h1 h2, ← mul_assoc,
        nearLabel_mul hL (.inl hcl) h1' h1]
    · obtain ⟨D, E, hXD, hDZ, hYE, hEZ, h⟩ := hp _ _ _ hxy.1 hxz.1 hyz.1 (cutCurve hP x)
        (cutCurve hP y) (cutCurve hP z) rfl rfl rfl hcl
      have hn : ∀ {A B : {C : Set (puncturedTorus P) // IsEssentialCurve C}}, Disjoint A.1 B.1 →
          Near (curveGraph (puncturedTorus P)) (classOf A) (classOf B) := fun h =>
        near_classOf (literalGraph_adj_of_disjoint h)
      rw [linkLabel_of_near hL (hn hxy.1),
        linkLabel_of_isStep hP hL (.inr ⟨0, hyz⟩) (hn hYE) (hn hEZ),
        linkLabel_of_isStep hP hL (.inr ⟨0, hxz⟩) (hn hXD) (hn hDZ), nearLabel_eq hL hXD,
        nearLabel_eq hL hDZ, nearLabel_eq hL hYE, nearLabel_eq hL hEZ, nearLabel_eq hL hxy.1, h]
  | square i j hij => exact absurd (Subsingleton.elim i j) hij

/-- **A potential on the curves which do not separate.**  The labels of steps are the differences of
a function. -/
theorem exists_potential_cutVertex (hP : P.card = 2)
    (hL : IsCocycle (curveComplex (puncturedTorus P)) L) (hp : IsPentagonal L) :
    ∃ k : CutVertex 1 (puncturedTorus P) → Γ, ∀ x y, x.IsStep y →
      linkLabel L (cutCurve hP x) (cutCurve hP y) = (k x)⁻¹ * k y := by
  rcases isEmpty_or_nonempty (CutVertex 1 (puncturedTorus P)) with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 1, fun x => (h.false x).elim⟩
  let o : ManifoldOrientation (𝓡 2) (puncturedTorus P) :=
    Manifold.Orientation.toOther ((standardOrientation 1).restrictOpens (puncturedTorus P))
  let θ : CutVertex 1 (puncturedTorus P) → CutVertex 1 (puncturedTorus P) → Γ := fun x y =>
    linkLabel L (cutCurve hP x) (cutCurve hP y)
  have hθ : ∀ {p q}, CutVertex.IsHomotopic p q →
      (p.zipWith θ p.tail).prod = (q.zipWith θ q.tail).prod := fun h => by
    induction h with
    | rel p q h =>
      obtain ⟨u, v, s, t, hst, rfl, rfl, -⟩ := h
      obtain ⟨hh, hl, hs, -⟩ := hst.ends
      exact prod_zipWith_congr θ hh hl hs (prod_linkLabel_face hP hL hp hst) u v
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  choose p hpath hhead hlast using CutVertex.exists_isPath o x₀
  refine ⟨fun x => ((p x).zipWith θ (p x).tail).prod, fun x y hxy => ?_⟩
  have h := CutVertex.IsPathBetween.append ⟨hpath x, hhead x, hlast x⟩
    (q := [x, y]) ⟨List.isChain_pair.2 hxy, rfl, rfl⟩
  have := hθ (CutVertex.isHomotopic o h.1 (hpath y) (h.2.1.trans (hhead y).symm)
    (h.2.2.trans (hlast y).symm))
  obtain ⟨s, hs⟩ := List.getLast?_eq_some_iff.1 (hlast x)
  rw [List.tail_cons, hs, List.append_assoc, List.singleton_append,
    prod_zipWith_append θ x [y] s] at this
  dsimp only
  rw [← this, hs, inv_mul_cancel_left]
  simp [θ]

end AdditionalLemmas.Lego
