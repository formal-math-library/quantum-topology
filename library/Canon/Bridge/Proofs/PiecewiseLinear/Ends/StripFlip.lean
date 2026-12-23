/-
A level out of normal form has a step.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.DiscStar
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Euler
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Induction
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarClasses
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Strip

/-!
# A level out of normal form has a step

The piece to push out of a triangle at the vertex is changed in sign in a derived subdivision, at
one centre after another in the order in which it is peeled.  Each change but the last keeps the
regions, and so does the last unless it is at a vertex inside the disc, where it is a saddle.

## Main definitions and results

* `Canon.Ends.IsPieceCentres`: centres with the signs which the piece needs.
* `Canon.Ends.pushed`: the values when part of the piece has changed.
* `Canon.Ends.hasStep`: the step.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop} {s L : Finset E}
  {c : Finset E → E}

open Classical in
/-- Centres at which inside the triangle the sign of the piece is that of the faces with all
vertices of that sign, and outside of those with one. -/
structure IsPieceCentres (K : SimplicialComplex ℝ E) (P : E → ℝ) (s L : Finset E)
    (c : Finset E → E) : Prop where
  centre : IsCentreMap K c
  ne_zero : ∀ t ∈ K.faces, vertexMap K P (c t) ≠ 0
  sign : ∀ t ∈ K.faces, ∀ l ∈ L, ((0 < vertexMap K P (c t) ↔ 0 < P l) ↔
    if (t : Set E) ⊆ convexHull ℝ (s : Set E) then ∀ y ∈ t, (0 < P y ↔ 0 < P l)
    else ∃ y ∈ t, (0 < P y ↔ 0 < P l))

/-- The values at the centres when the piece has changed its sign outside `C`. -/
def pushed (K : SimplicialComplex ℝ E) (P : E → ℝ) (c : Finset E → E)
    (F C : Finset (Finset E)) : E → ℝ :=
  negOn ((F \ C).image c) fun z ↦ vertexMap K P z

omit [LinearOrder E] in
/-- Centres as needed exist. -/
theorem exists_pieceCentres (hP : ∀ t ∈ K.faces, ∀ w ∈ t, P w ≠ 0)
    (hsign : ∀ x ∈ L, ∀ y ∈ L, (0 < P x ↔ 0 < P y)) (hL : L.Nonempty) :
    ∃ c, IsPieceCentres K P s L c := by
  classical
  obtain ⟨l, hl⟩ := hL
  have key : ∀ t : Finset E, ∃ a, t ∈ K.faces → a ∈ t ∧ ((0 < P a ↔ 0 < P l) ↔
      if (t : Set E) ⊆ convexHull ℝ (s : Set E) then ∀ y ∈ t, (0 < P y ↔ 0 < P l)
      else ∃ y ∈ t, (0 < P y ↔ 0 < P l)) := by
    intro t
    by_cases ht : t ∈ K.faces
    swap
    · exact ⟨0, fun h ↦ absurd h ht⟩
    obtain ⟨y₀, hy₀⟩ := K.nonempty_of_mem_faces ht
    split_ifs with htA
    · by_cases hall : ∀ y ∈ t, (0 < P y ↔ 0 < P l)
      · exact ⟨y₀, fun _ ↦ ⟨hy₀, iff_of_true (hall y₀ hy₀) hall⟩⟩
      · obtain ⟨y, hy, hyl⟩ := not_forall₂.1 hall
        exact ⟨y, fun _ ↦ ⟨hy, iff_of_false hyl fun h' ↦ hyl (h' y hy)⟩⟩
    · by_cases hex : ∃ y ∈ t, (0 < P y ↔ 0 < P l)
      · obtain ⟨y, hy, hyl⟩ := hex
        exact ⟨y, fun _ ↦ ⟨hy, iff_of_true hyl ⟨y, hy, hyl⟩⟩⟩
      · exact ⟨y₀, fun _ ↦ ⟨hy₀, iff_of_false (fun h' ↦ hex ⟨y₀, hy₀, h'⟩) hex⟩⟩
  choose a ha using key
  obtain ⟨c, hc, hsc⟩ := exists_centres K P (fun t ht ↦ (ha t ht).1)
    fun t ht ↦ hP t ht _ (ha t ht).1
  refine ⟨c, hc, fun t ht ↦ (hsc t ht).1, fun t ht m hm ↦ ?_⟩
  simp only [hsign m hm l hl]
  rw [(hsc t ht).2]
  convert (ha t ht).2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Changed on one more centre. -/
theorem negOn_image_sdiff_erase {F C : Finset (Finset E)} {Q : E → ℝ} {τ : Finset E}
    (hinj : InjOn c F) (hC : C ⊆ F) (hτ : τ ∈ C) :
    negOn ((F \ C.erase τ).image c) Q = changedSign (negOn ((F \ C).image c) Q) (c τ) := by
  have hnot : c τ ∉ (F \ C).image c := fun h ↦ by
    obtain ⟨t, ht, he⟩ := Finset.mem_image.1 h
    obtain ⟨htF, htC⟩ := Finset.mem_sdiff.1 ht
    exact htC (hinj htF (hC hτ) he ▸ hτ)
  rw [Finset.sdiff_erase (hC hτ), Finset.image_insert]
  funext z
  rcases eq_or_ne z (c τ) with rfl | hz
  · simp [negOn, changedSign, hnot]
  · simp only [negOn, changedSign, Function.update_of_ne hz]
    exact if_congr (Finset.mem_insert.trans (or_iff_right hz)) rfl rfl

variable [FiniteDimensional ℝ E]

namespace IsStrip

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
  (hst : IsStrip K₀ K v P h.finite s L) (hpc : IsPieceCentres K P s L c)
  {C : Finset (Finset E)} {τ t : Finset E} {l : E}

/-- The simplices of the piece. -/
abbrev pieceFaces (_ : IsStrip K₀ K v P h.finite s L) : Finset (Finset E) :=
  (simplices (sideTriangles h.finite v (s.erase v))).filter (· ⊆ L)

include hK₀ hst

/-- The faces of the piece. -/
theorem mem_pieceFaces :
    t ∈ pieceFaces h hst ↔
      t ∈ K.faces ∧ (t : Set E) ⊆ convexHull ℝ (s : Set E) ∧ t ⊆ L := by
  rw [Finset.mem_filter, h.mem_simplices_sideTriangles hK₀ hst.mem hst.vertex_mem hst.card_eq,
    and_assoc]

/-- A face in the triangle but not in the piece with a vertex of it has one of the other sign. -/
theorem exists_other_sign (ht : t ∈ K.faces) (htA : (t : Set E) ⊆ convexHull ℝ (s : Set E))
    (htL : t ∉ pieceFaces h hst) {x : E} (hxt : x ∈ t) (hxL : x ∈ L) (hl : l ∈ L) :
    ∃ y ∈ t, y ∉ L ∧ ¬ (0 < P y ↔ 0 < P l) := by
  obtain ⟨y, hyt, hyL⟩ : ∃ y ∈ t, y ∉ L := by
    by_contra! hall
    exact htL ((mem_pieceFaces hK₀ h hst).2 ⟨ht, htA, hall⟩)
  exact ⟨y, hyt, hyL, fun hy ↦
    hyL (hst.closed t ht htA x hxt hxL y hyt ((hst.sign x hxL l hl).trans hy.symm))⟩

include hpc

/-- The sign at a centre when part of the piece has changed. -/
theorem pushed_sign (hC : C ⊆ pieceFaces h hst) (ht : t ∈ K.faces) (hl : l ∈ L) :
    pushed K P c (pieceFaces h hst) C (c t) ≠ 0 ∧
      ((0 < pushed K P c (pieceFaces h hst) C (c t) ↔ 0 < P l) ↔
        t ∈ C ∨ t ∉ pieceFaces h hst ∧ (0 < vertexMap K P (c t) ↔ 0 < P l)) := by
  have hmem : c t ∈ (pieceFaces h hst \ C).image c ↔ t ∈ pieceFaces h hst \ C := by
    refine ⟨fun h' ↦ ?_, Finset.mem_image_of_mem c⟩
    obtain ⟨r, hr, he⟩ := Finset.mem_image.1 h'
    exact hpc.centre.injOn ((mem_pieceFaces hK₀ h hst).1 (Finset.mem_sdiff.1 hr).1).1 ht he ▸ hr
  have hne := hpc.ne_zero t ht
  refine ⟨?_, ?_⟩
  · simp only [pushed, negOn]
    split_ifs
    exacts [neg_ne_zero.2 hne, hne]
  have hF : t ∈ pieceFaces h hst → (0 < vertexMap K P (c t) ↔ 0 < P l) := fun htF ↦ by
    obtain ⟨-, htA, htL⟩ := (mem_pieceFaces hK₀ h hst).1 htF
    rw [hpc.sign t ht l hl, if_pos htA]
    exact fun y hy ↦ hst.sign y (htL hy) l hl
  rw [pushed, negOn_pos_iff (P := fun z ↦ vertexMap K P z) hne, hmem, Finset.mem_sdiff]
  by_cases htC : t ∈ C
  · simp [hC htC, htC, hF (hC htC)]
  by_cases htF : t ∈ pieceFaces h hst
  · simp [htF, htC, hF htF]
    grind
  · simp only [htF, htC, false_or, false_and, not_false_eq_true, true_and]
    grind

/-- The other side at a centre of the piece. -/
theorem otherSide_pushed (hC : C ⊆ pieceFaces h hst) (hτ : τ ∈ C) :
    otherSide h.finite c (pushed K P c (pieceFaces h hst) C) τ =
      discStar (sideTriangles h.finite v (s.erase v)) C τ := by
  classical
  obtain ⟨hτK, hτA, hτL⟩ := (mem_pieceFaces hK₀ h hst).1 (hC hτ)
  obtain ⟨l, hl⟩ := K.nonempty_of_mem_faces hτK
  have hlL := hτL hl
  have hτsign := ((pushed_sign hK₀ h hst hpc hC hτK hlL).2).2 (.inl hτ)
  ext t
  rw [mem_otherSide, mem_discStar,
    h.mem_simplices_sideTriangles hK₀ hst.mem hst.vertex_mem hst.card_eq]
  constructor
  · rintro ⟨ht, htτ, hcomp, hsign⟩
    have hno : ¬ (0 < pushed K P c (pieceFaces h hst) C (c t) ↔ 0 < P l) := fun h' ↦
      hsign (h'.trans hτsign.symm)
    rw [(pushed_sign hK₀ h hst hpc hC ht hlL).2] at hno
    have htC : t ∉ C := fun h' ↦ hno (.inl h')
    refine ⟨⟨ht, ?_⟩, htτ, hcomp, htC⟩
    by_cases htF : t ∈ pieceFaces h hst
    · exact ((mem_pieceFaces hK₀ h hst).1 htF).2.1
    rcases hcomp with hτt | htτ'
    · by_contra htA
      refine hno (.inr ⟨htF, ?_⟩)
      rw [hpc.sign t ht l hlL, if_neg htA]
      exact ⟨l, hτt hl, Iff.rfl⟩
    · exact (Finset.coe_subset.2 htτ').trans hτA
  · rintro ⟨⟨ht, htA⟩, htτ, hcomp, htC⟩
    refine ⟨ht, htτ, hcomp, fun hsign ↦ ?_⟩
    have h' := ((pushed_sign hK₀ h hst hpc hC ht hlL).2).1 (hsign.trans hτsign)
    obtain ⟨htF, hP'⟩ := h'.resolve_left htC
    rcases hcomp with hτt | htτ'
    · obtain ⟨y, hy, -, hyl⟩ := exists_other_sign hK₀ h hst ht htA htF (hτt hl) hlL hlL
      rw [hpc.sign t ht l hlL, if_pos htA] at hP'
      exact hyl (hP' y hy)
    · exact htF ((mem_pieceFaces hK₀ h hst).2 ⟨ht, htA, htτ'.trans hτL⟩)

/-- A centre of the piece is neither the vertex nor on the base. -/
theorem centre_mem (hτ : τ ∈ pieceFaces h hst) :
    τ ∈ K.faces ∧ c τ ≠ v ∧ c τ ∉ baseSet K₀ v := by
  obtain ⟨hτK, -, hτL⟩ := (mem_pieceFaces hK₀ h hst).1 hτ
  obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hτK
  refine ⟨hτK, fun he ↦ ?_, fun hb ↦ hst.notMem_baseSet x (hτL hx)
    (convexHull_subset_baseSet h.subdivision hτK (hpc.centre τ hτK) hb
      (subset_convexHull ℝ _ hx))⟩
  have hvK := h.vertex_mem hK₀.vertex_mem
  obtain rfl := hpc.centre.injOn hτK hvK (he.trans (hpc.centre.apply_singleton hvK).symm)
  exact hst.ne_vertex (hτL (Finset.mem_singleton_self v))

end IsStrip

/-- The regions of a level and its Euler characteristic, with the level connected. -/
structure IsSameLevel (K₀ K : SimplicialComplex ℝ E) (v : E) (P : E → ℝ) (pos : Prop)
    (hK : K.faces.Finite) (K' : SimplicialComplex ℝ E) (Q : E → ℝ) (hK' : K'.faces.Finite) :
    Prop where
  signed : IsSignedSubdivision K₀ K' v Q pos
  regions : SameRegions K₀ K v P K' Q
  eulerChar_eq : eulerChar (levelSurface K' Q hK') = eulerChar (levelSurface K P hK)
  isConnected : TriangleSurface.IsConnected (levelSurface K' Q hK')

namespace IsStrip

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
  (hst : IsStrip K₀ K v P h.finite s L) (hpc : IsPieceCentres K P s L c)
  {C : Finset (Finset E)} {τ : Finset E}
include hK₀ hst

/-- A change at a centre of the piece with a disc on the other side keeps the regions. -/
theorem flip (hC : C ⊆ pieceFaces h hst) (hτ : τ ∈ C)
    (hlink : HasLinkCount (discStar (sideTriangles h.finite v (s.erase v)) C τ) 0)
    (hown : ∃ t ∈ K.faces, t ≠ τ ∧ Comparable τ t ∧ ∀ l ∈ L,
      (t ∈ C ∨ t ∉ pieceFaces h hst ∧ (0 < vertexMap K P (c t) ↔ 0 < P l)))
    (hg : IsSameLevel K₀ K v P pos h.finite (derived K c hpc.centre)
      (pushed K P c (pieceFaces h hst) C) (finite_derived h.finite)) :
    IsSameLevel K₀ K v P pos h.finite (derived K c hpc.centre)
      (pushed K P c (pieceFaces h hst) (C.erase τ)) (finite_derived h.finite) := by
  obtain ⟨hτK, hτv, hτb⟩ := centre_mem hK₀ h hst hpc (hC hτ)
  rw [← otherSide_pushed hK₀ h hst hpc hC hτ] at hlink
  obtain ⟨hne, hconn, hχ⟩ := hlink
  obtain ⟨t, ht, htτ, hcomp, htsign⟩ := hown
  obtain ⟨l, hl⟩ := hst.nonempty
  obtain ⟨hR, hE, hcon⟩ := sameRegions_of_flip hK₀ hg.signed hτK hτv hτb hne hconn hχ
    ⟨t, ht, htτ, hcomp, ((pushed_sign hK₀ h hst hpc hC ht hl).2.2 (htsign l hl)).trans
      ((pushed_sign hK₀ h hst hpc hC hτK hl).2.2 (.inl hτ)).symm⟩
  rw [show pushed K P c (pieceFaces h hst) (C.erase τ) =
      changedSign (pushed K P c (pieceFaces h hst) C) (c τ) from negOn_image_sdiff_erase
    (hpc.centre.injOn.mono fun x hx ↦ ((mem_pieceFaces hK₀ h hst).1 hx).1) hC hτ]
  exact ⟨hg.signed.changedSign hτv hτb, hg.regions.trans hR, hE.trans hg.eulerChar_eq,
    hcon hg.isConnected⟩

/-- A last vertex has a tetrahedron on the side of the piece. -/
theorem exists_own_tetrahedron {a : E} (ha : {a} ∈ pieceFaces h hst) :
    ∃ q ∈ K.faces, q ≠ {a} ∧ a ∈ q ∧ ¬ (q : Set E) ⊆ convexHull ℝ (s : Set E) := by
  obtain ⟨q, hq, haq⟩ := hK₀.exists_topFace h.subdivision h.finite
    ((mem_pieceFaces hK₀ h hst).1 ha).1
  obtain ⟨hqK, hq4⟩ := (mem_topFaces h.finite).1 hq
  refine ⟨q, hqK, fun he ↦ by simp [he] at hq4, Finset.singleton_subset_iff.1 haq, fun hqA ↦ ?_⟩
  have := card_le_of_subset_convexHull h.subdivision hst.mem hqK hqA
  have := hst.card_eq
  omega

include hpc in
/-- At a last vertex inside the disc there is a saddle. -/
theorem isSaddle {a : E} (ha : {a} ∈ pieceFaces h hst)
    (hrim : a ∉ vertices (boundary (sideTriangles h.finite v (s.erase v))))
    (hg : IsSameLevel K₀ K v P pos h.finite (derived K c hpc.centre)
      (pushed K P c (pieceFaces h hst) {{a}}) (finite_derived h.finite)) :
    IsSaddle K₀ (derived K c hpc.centre) v (pushed K P c (pieceFaces h hst) {{a}})
      (finite_derived h.finite) (c {a}) := by
  classical
  set D := sideTriangles h.finite v (s.erase v)
  set Q := pushed K P c (pieceFaces h hst) {{a}}
  have hC : ({{a}} : Finset (Finset E)) ⊆ pieceFaces h hst := Finset.singleton_subset_iff.2 ha
  have hT : IsDisc D :=
    (h.isDisc_sideTriangles hK₀ (hK₀.erase_mem_edges hst.mem hst.vertex_mem hst.card_eq)).1
  obtain ⟨haK, hav, hab⟩ := centre_mem hK₀ h hst hpc ha
  have hca : c {a} = a := hpc.centre.apply_singleton haK
  have hav' : a ≠ v := fun e ↦ hav (hca.trans e)
  have hab' : a ∉ baseSet K₀ v := fun e ↦ hab (hca.symm ▸ e)
  have haA := ((mem_pieceFaces hK₀ h hst).1 ha).2.1
  have haL : a ∈ L := Finset.singleton_subset_iff.1 ((mem_pieceFaces hK₀ h hst).1 ha).2.2
  obtain ⟨hR, hpure⟩ := h.isInteriorStar hK₀ haK hav' hab'
  have haV : a ∈ vertices D := by
    obtain ⟨-, t, ht, hat⟩ := mem_simplices.1 (Finset.mem_filter.1 ha).1
    exact mem_vertices.2 ⟨t, ht, Finset.singleton_subset_iff.1 hat⟩
  have hlink := discStar_last hT haV
  rw [if_neg hrim, ← otherSide_pushed hK₀ h hst hpc hC (Finset.mem_singleton_self _)] at hlink
  obtain ⟨hne, hconn, hχ⟩ := hlink
  set X := otherSide h.finite c (changedSign Q (c {a})) {a}
  have hsa := (pushed_sign hK₀ h hst hpc hC haK haL).2.2 (.inl (Finset.mem_singleton_self _))
  -- the faces on the side of the piece leave the triangle
  have hX : ∀ t, t ∈ X ↔ t ∈ K.faces ∧ a ∈ t ∧ ¬ (t : Set E) ⊆ convexHull ℝ (s : Set E) := by
    intro t
    constructor
    · intro ht
      obtain ⟨htK, hta, hcomp, hsign⟩ := mem_otherSide.1 ht
      have hat : a ∈ t := hcomp.elim Finset.singleton_subset_iff.1 fun h' ↦ absurd
        ((Finset.subset_singleton_iff.1 h').resolve_left (K.nonempty_of_mem_faces htK).ne_empty) hta
      have hne' : c t ≠ c {a} := fun e ↦ hta (hpc.centre.injOn htK haK e)
      simp only [changedSign, ne_eq, hne', not_false_eq_true, Function.update_of_ne,
        Function.update_self, neg_pos] at hsign
      have h0 := (pushed_sign hK₀ h hst hpc hC haK haL).1
      have h1 : 0 < Q (c t) ↔ 0 < P a := by
        rcases lt_or_gt_of_ne h0 with h' | h' <;> grind
      obtain ⟨htF, hP'⟩ := ((pushed_sign hK₀ h hst hpc hC htK haL).2.1 h1).resolve_left
        (by simpa using hta)
      refine ⟨htK, hat, fun htA ↦ ?_⟩
      rw [hpc.sign t htK a haL, if_pos htA] at hP'
      obtain ⟨y, hy, -, hyl⟩ := exists_other_sign hK₀ h hst htK htA htF hat haL haL
      exact hyl (hP' y hy)
    · rintro ⟨htK, hat, htA⟩
      have hta : t ≠ {a} := fun e ↦ htA (e ▸ haA)
      refine exists_opposite_changedSign hg.signed haK htK hta
        (.inl (Finset.singleton_subset_iff.2 hat))
        (((pushed_sign hK₀ h hst hpc hC htK haL).2.2 (.inr ⟨fun h' ↦
          htA ((mem_pieceFaces hK₀ h hst).1 h').2.1, ?_⟩)).trans hsa.symm)
      rw [hpc.sign t htK a haL, if_neg htA]
      exact ⟨a, hat, Iff.rfl⟩
  have hqX : ∀ q ∈ starTets h.finite a, q ∈ X := fun q hq ↦ by
    obtain ⟨⟨hqK, hq4⟩, haq⟩ := mem_starTets.1 hq
    refine (hX q).2 ⟨hqK, haq, fun hqA ↦ ?_⟩
    have := card_le_of_subset_convexHull h.subdivision hst.mem hqK hqA
    have := hst.card_eq
    omega
  set T := D.filter (a ∈ ·)
  have hmemT : ∀ t ∈ T, t.card = 3 ∧ a ∈ t ∧ ∃ q ∈ starTets h.finite a, t ⊆ q := fun t ht ↦ by
    obtain ⟨htD, hat⟩ := Finset.mem_filter.1 ht
    exact ⟨hT.card_eq t htD, hat, hpure t (h.sideTriangle_subset htD).1 hat⟩
  obtain ⟨t₀, ht₀, hat₀⟩ := mem_vertices.1 haV
  obtain ⟨q₁, hq₁, q₂, hq₂, hall⟩ := hR.exists_two_classes (T := T)
    ⟨t₀, Finset.mem_filter.2 ⟨ht₀, hat₀⟩⟩ hmemT (fun e he2 hae ⟨t, ht, het⟩ ↦ by
      have heD : e ∈ edges D := mem_edges.2 ⟨he2, t, (Finset.mem_filter.1 ht).1, het⟩
      have : T.filter (e ⊆ ·) = D.filter (e ⊆ ·) := by
        rw [Finset.filter_filter]
        exact Finset.filter_congr fun r _ ↦ ⟨And.right, fun h' ↦ ⟨h' hae, h'⟩⟩
      rw [this]
      exact degree_eq_two hT.degree_le (mem_interior_of_mem heD hae hrim))
    fun t ht t' ht' ↦ by
      refine Relation.ReflTransGen.mono (fun p p' hp ↦ ?_) _ _
        (hT.star_connected a t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
          t' (Finset.mem_filter.1 ht').1 (Finset.mem_filter.1 ht').2)
      obtain ⟨hpD, hp'D, e, he, hae, hep, hep'⟩ := hp
      exact ⟨Finset.mem_filter.2 ⟨hpD, hep hae⟩, Finset.mem_filter.2 ⟨hp'D, hep' hae⟩, e,
        (mem_edges.1 he).1, hae, hep, hep'⟩
  -- two tetrahedra next to each other are on one side
  have hstep : ∀ q q', OffAdj (starTets h.finite a) T a q q' → Relation.ReflTransGen
      (fun x y ↦ x ∈ X ∧ y ∈ X ∧ Comparable x y) q q' := by
    rintro q q' ⟨hq, hq', t, ht3, hat, htT, htq, htq'⟩
    have htK : t ∈ K.faces :=
      K.down_closed (mem_starTets.1 hq).1.1 htq (Finset.card_pos.1 (by omega))
    have htX : t ∈ X := (hX t).2 ⟨htK, hat, fun htA ↦ by
      obtain ⟨-, τ, hτ, htτ⟩ := mem_simplices.1
        ((h.mem_simplices_sideTriangles hK₀ hst.mem hst.vertex_mem hst.card_eq).2 ⟨htK, htA⟩)
      obtain rfl := Finset.eq_of_subset_of_card_le htτ (by rw [hT.card_eq τ hτ, ht3])
      exact htT (Finset.mem_filter.2 ⟨hτ, hat⟩)⟩
    exact (Relation.ReflTransGen.single ⟨hqX q hq, htX, .inr htq⟩).tail
      ⟨htX, hqX q' hq', .inl htq'⟩
  refine isSaddle_of_circle (hK := h.finite) hK₀ hg.signed haK hav hab hne hconn hχ
    ⟨q₁, hqX q₁ hq₁⟩ ⟨{q₁, q₂},
      Finset.insert_subset (hqX q₁ hq₁) (Finset.singleton_subset_iff.2 (hqX q₂ hq₂)),
      Finset.card_le_two, fun t ht ↦ ?_⟩
  obtain ⟨htK, hat, -⟩ := (hX t).1 ht
  obtain ⟨q, hq, htq⟩ := hpure t htK hat
  have hfirst : Relation.ReflTransGen (fun x y ↦ x ∈ X ∧ y ∈ X ∧ Comparable x y) t q :=
    .single ⟨ht, hqX q hq, .inl htq⟩
  rcases hall q hq with h' | h'
  · exact ⟨q₁, by simp, hfirst.trans (h'.lift' id hstep)⟩
  · exact ⟨q₂, by simp, hfirst.trans (h'.lift' id hstep)⟩

include hpc in
/-- Peeling leads from the whole piece to a step. -/
theorem step_of_isPeelable (hC : C ⊆ pieceFaces h hst)
    (hp : IsPeelable (sideTriangles h.finite v (s.erase v)) C)
    (hg : IsSameLevel K₀ K v P pos h.finite (derived K c hpc.centre)
      (pushed K P c (pieceFaces h hst) C) (finite_derived h.finite)) :
    IsSameLevel K₀ K v P pos h.finite (derived K c hpc.centre)
        (pushed K P c (pieceFaces h hst) ∅) (finite_derived h.finite) ∨
      ∃ Q u, IsSameLevel K₀ K v P pos h.finite (derived K c hpc.centre) Q
          (finite_derived h.finite) ∧
        IsSaddle K₀ (derived K c hpc.centre) v Q (finite_derived h.finite) u ∧
        changedSign Q u = pushed K P c (pieceFaces h hst) ∅ := by
  classical
  induction C using Finset.strongInduction with
  | _ C ih =>
  set D := sideTriangles h.finite v (s.erase v)
  have hT : IsDisc D :=
    (h.isDisc_sideTriangles hK₀ (hK₀.erase_mem_edges hst.mem hst.vertex_mem hst.card_eq)).1
  rcases hp.exists_move hT with ⟨a, rfl⟩ | ⟨τ, σ, hτ, hσ, hτσ, hfree, hkind, hp'⟩
  · have ha := hC (Finset.mem_singleton_self {a})
    have herase : ({{a}} : Finset (Finset E)).erase {a} = ∅ := by simp
    by_cases hrim : a ∈ vertices (boundary D)
    · refine .inl ?_
      obtain ⟨q, hqK, hqa, haq, hqA⟩ := exists_own_tetrahedron hK₀ h hst ha
      have haL : a ∈ L := Finset.singleton_subset_iff.1 ((mem_pieceFaces hK₀ h hst).1 ha).2.2
      have := flip hK₀ h hst hpc hC (Finset.mem_singleton_self _) (by
          have := discStar_last hT (vertices_boundary_subset hrim)
          rwa [if_pos hrim] at this)
        ⟨q, hqK, hqa, .inl (Finset.singleton_subset_iff.2 haq), fun l hl ↦ .inr ⟨fun h' ↦
          hqA ((mem_pieceFaces hK₀ h hst).1 h').2.1, by
            rw [hpc.sign q hqK l hl, if_neg hqA]
            exact ⟨a, haq, hst.sign a haL l hl⟩⟩⟩ hg
      rwa [herase] at this
    · refine .inr ⟨_, c {a}, hg, isSaddle hK₀ h hst hpc ha hrim hg, ?_⟩
      rw [← herase]
      exact (negOn_image_sdiff_erase
        (hpc.centre.injOn.mono fun x hx ↦ ((mem_pieceFaces hK₀ h hst).1 hx).1) hC
        (Finset.mem_singleton_self _)).symm
  have hne : τ ≠ σ := fun e ↦ by
    subst e
    rcases hkind with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega
  have hK : ∀ {x}, x ∈ C → x ∈ K.faces := fun hx ↦ ((mem_pieceFaces hK₀ h hst).1 (hC hx)).1
  obtain ⟨hl₁, hl₂⟩ := discStar_move hT hp.toIsProperSubcomplex hτ hσ hτσ hfree hkind
  have h₁ := flip hK₀ h hst hpc hC hτ hl₁
    ⟨σ, hK hσ, hne.symm, .inl hτσ, fun _ _ ↦ .inl hσ⟩ hg
  obtain ⟨x, hxσ, hxτ⟩ := Finset.exists_of_ssubset (hτσ.ssubset_of_ne hne)
  have hx := hp.toIsProperSubcomplex.singleton_mem hσ hxσ
  have hxne : ({x} : Finset E) ≠ σ := fun e ↦ by
    rcases hkind with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> simp [← e] at h2
  have hxne' : ({x} : Finset E) ≠ τ := fun e ↦ hxτ (e ▸ Finset.mem_singleton_self x)
  have h₂ := flip hK₀ h hst hpc ((Finset.erase_subset τ C).trans hC)
    (Finset.mem_erase.2 ⟨hne.symm, hσ⟩) hl₂
    ⟨{x}, hK hx, hxne, .inr (Finset.singleton_subset_iff.2 hxσ),
      fun _ _ ↦ .inl (Finset.mem_erase.2 ⟨hxne', hx⟩)⟩ h₁
  rw [show (C.erase τ).erase σ = C \ {τ, σ} by ext; simp; tauto] at h₂
  refine ih (C \ {τ, σ}) ?_ (Finset.sdiff_subset.trans hC) hp' h₂
  exact Finset.sdiff_ssubset (by simp [Finset.insert_subset_iff, hτ, hσ])
    (Finset.insert_nonempty _ _)

end IsStrip

/-- Out of normal form there is a step. -/
theorem hasStep (K₀ : SimplicialComplex ℝ E) (v : E) : HasStep K₀ v := by
  intro hK₀ K P pos h hconn hn
  classical
  obtain ⟨s, L, hst⟩ := exists_strip hK₀ h hn
  obtain ⟨c, hpc⟩ := exists_pieceCentres (s := s) h.ne_zero hst.sign hst.nonempty
  set K' := derived K c hpc.centre
  set F := IsStrip.pieceFaces h hst
  have h' : IsSignedSubdivision K₀ K' v (fun z ↦ vertexMap K P z) pos :=
    h.derived hK₀.vertex_mem hpc.centre hpc.ne_zero
  have hstart : pushed K P c F F = fun z ↦ vertexMap K P z := by
    funext z
    simp [pushed, negOn]
  have hlevel : levelSet K' (fun z ↦ vertexMap K P z) = levelSet K P :=
    levelSet_derived hpc.centre P
  have hg : IsSameLevel K₀ K v P pos h.finite K' (pushed K P c F F) (finite_derived h.finite) := by
    rw [hstart]
    exact ⟨h', sameRegions_derived hpc.centre P,
      (hlevel ▸ hasPLEulerChar_levelSet hK₀ h').unique (hasPLEulerChar_levelSet hK₀ h),
      (isConnected_levelSurface_iff hK₀ h').2
        (hlevel ▸ (isConnected_levelSurface_iff hK₀ h).1 hconn)⟩
  obtain ⟨l, hl⟩ := hst.nonempty
  have hweight : weight K₀ K' v (pushed K P c F ∅) hK₀.finite (finite_derived h.finite) <
      weight K₀ K v P hK₀.finite h.finite := by
    refine hst.weight_derived_lt hK₀ h
      (fun t ht ↦ (IsStrip.pushed_sign hK₀ h hst hpc (Finset.empty_subset _) ht hl).1)
      (fun t ht htA ↦ ?_) _
    obtain ⟨h0, hiff⟩ := IsStrip.pushed_sign hK₀ h hst hpc (Finset.empty_subset F) ht hl
    have hneg : ∀ y ∈ t, 0 < negOn L P y ↔ (y ∈ L ↔ ¬ 0 < P y) := fun y hy ↦
      negOn_pos_iff (h.ne_zero t ht y hy)
    by_cases htF : t ∈ F
    · obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces ht
      have hyL := ((IsStrip.mem_pieceFaces hK₀ h hst).1 htF).2.2 hy
      have := hst.sign y hyL l hl
      refine ⟨y, hy, ?_⟩
      rw [hneg y hy]
      simp only [Finset.notMem_empty, false_or] at hiff
      grind
    simp only [Finset.notMem_empty, false_or] at hiff
    -- a vertex off the piece with the sign of the centre
    suffices hy : ∃ y ∈ t, y ∉ L ∧ ((0 < P y ↔ 0 < P l) ↔ (0 < vertexMap K P (c t) ↔ 0 < P l)) by
      obtain ⟨y, hyt, hyL, hy⟩ := hy
      refine ⟨y, hyt, ?_⟩
      rw [hneg y hyt]
      grind
    by_cases hdis : Disjoint t L
    · by_cases htA' : (t : Set E) ⊆ convexHull ℝ (s : Set E)
      · by_cases hall : ∀ y ∈ t, (0 < P y ↔ 0 < P l)
        · obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces ht
          exact ⟨y, hy, Finset.disjoint_left.1 hdis hy, iff_of_true (hall y hy)
            (by rw [hpc.sign t ht l hl, if_pos htA']; exact hall)⟩
        · obtain ⟨y, hy, hyl⟩ := not_forall₂.1 hall
          refine ⟨y, hy, Finset.disjoint_left.1 hdis hy, iff_of_false hyl ?_⟩
          rw [hpc.sign t ht l hl, if_pos htA']
          exact fun h' ↦ hyl (h' y hy)
      · by_cases hex : ∃ y ∈ t, (0 < P y ↔ 0 < P l)
        · obtain ⟨y, hy, hyl⟩ := hex
          exact ⟨y, hy, Finset.disjoint_left.1 hdis hy, iff_of_true hyl
            (by rw [hpc.sign t ht l hl, if_neg htA']; exact ⟨y, hy, hyl⟩)⟩
        · obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces ht
          exact ⟨y, hy, Finset.disjoint_left.1 hdis hy, iff_of_false (fun h' ↦ hex ⟨y, hy, h'⟩)
            (by rw [hpc.sign t ht l hl, if_neg htA']; exact hex)⟩
    · have htA' := htA.resolve_right hdis
      obtain ⟨x, hxt, hxL⟩ := Finset.not_disjoint_iff.1 hdis
      obtain ⟨y, hy, hyL, hyl⟩ := IsStrip.exists_other_sign hK₀ h hst ht htA' htF hxt hxL hl
      refine ⟨y, hy, hyL, iff_of_false hyl ?_⟩
      rw [hpc.sign t ht l hl, if_pos htA']
      exact fun h' ↦ hyl (h' y hy)
  rcases IsStrip.step_of_isPeelable hK₀ h hst hpc (Finset.Subset.refl F) hst.peelable hg with
    hend | ⟨Q, u, hQ, hsaddle, heq⟩
  · exact ⟨K', _, hend.signed, hend.regions, hend.eulerChar_eq, hend.isConnected, .inl hweight⟩
  · exact ⟨K', Q, hQ.signed, hQ.regions, hQ.eulerChar_eq, hQ.isConnected,
      .inr ⟨u, hsaddle, heq ▸ hweight⟩⟩

end Canon.Ends
