/-
Triangulations of glued labelled bordisms.
-/
import Canon.Lemmas.DefectTQFT.Bord.Gluing
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.Bord.Suspension
import Canon.Lemmas.DefectTQFT.SmoothBord.Cylinder
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoTriangulation

/-!
# Triangulations of glued bordisms

Bordisms that triangulate labelled stratified bordisms are glued to one that triangulates the glued
stratified bordism, with a cylinder between the two.

## Main results

* `OrientedStratified.Stratification.HasTopCoordinates.map_isIsoAt`: isomorphisms of stratified
  manifolds carry topological coordinates along.
* `DefectTQFT.Prebordism.IsTriangulation.comp`: gluing.
-/

open Filter Topology SignedModel
open scoped Manifold

universe u v

namespace OrientedStratified.Stratification

/-- A map that is near a point an isomorphism of stratified manifolds carries topological
coordinates of the strata along. -/
theorem HasTopCoordinates.map_isIsoAt {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {C : ∀ j, Set (Fin j → ℝ)} {d j : ℕ} {S : Stratification C d X} {S' : Stratification C d Y}
    {σ : ℤˣ} {q : X → Fin j → ℝ} {x : X} (h : S.HasTopCoordinates j σ q x) {f : X → Y}
    (hf : S.IsIsoAt S' f x) {q' : Y → Fin j → ℝ} (hq : ∀ᶠ y in 𝓝 x, q' (f y) = q y) :
    S'.HasTopCoordinates j σ q' (f x) := by
  obtain ⟨hx, d, hd, hxd, g, hg, hqg⟩ := h
  obtain ⟨φ, hφ, e, he, e', he', hxe, hm, heq⟩ := hf.2 j hx
  have hx' : f x ∈ S'.stratum j := (mem_stratum_iff hf.1.self_of_nhds j).2 hx
  have hφx : φ ⟨x, hx⟩ = ⟨f x, hx'⟩ := Subtype.ext hφ.self_of_nhds
  have hex : e' ⟨f x, hx'⟩ = e ⟨x, hx⟩ := by rw [← hφx]; exact heq hxe
  have hsrc : (⟨f x, hx'⟩ : S'.stratum j) ∈ e'.source := hφx ▸ hm hxe
  have htgt : e' ⟨f x, hx'⟩ ∈ e.target := hex ▸ e.map_source hxe
  have hsymm : e.symm (e' ⟨f x, hx'⟩) = ⟨x, hx⟩ := by rw [hex, e.left_inv hxe]
  refine ⟨hx', e' ≫ₕ (e.symm ≫ₕ d), (S'.strataAtlas j).trans_mem he'
    ((S.strataAtlas j).compatible e he d hd), ⟨hsrc, htgt, ?_⟩, g, ?_, ?_⟩
  · show e.symm (e' ⟨f x, hx'⟩) ∈ d.source
    rwa [hsymm]
  · show HasLocalDegree (σ * (d (e.symm (e' ⟨f x, hx'⟩))).1) g (d (e.symm (e' ⟨f x, hx'⟩))).2
    rwa [hsymm]
  · have hψ : Tendsto (fun y => e.symm (e' y)) (𝓝 ⟨f x, hx'⟩) (𝓝 ⟨x, hx⟩) := by
      have := (e.symm.continuousAt htgt).comp (e'.continuousAt hsrc)
      rwa [ContinuousAt, Function.comp_apply, hsymm] at this
    filter_upwards [hψ.eventually hqg, hψ.eventually hφ,
      hψ.eventually (continuous_subtype_val.continuousAt.eventually hq),
      (e'.isOpen_inter_preimage e.open_target).mem_nhds ⟨hsrc, htgt⟩] with y h1 h2 h3 h4
    have hy : φ (e.symm (e' y)) = y := e'.injOn (hm (e.map_target h4.2)) h4.1
      ((heq (e.map_target h4.2)).trans (e.right_inv h4.2))
    rw [hy] at h2
    show q' y = g (d (e.symm (e' y))).2
    rw [← h1, ← h3, h2]

end OrientedStratified.Stratification

namespace DefectTQFT

open OrientedStratified

namespace StratifiedComplex

variable {n c c' : ℕ} {L : Fin (n + 1) → Type v}

/-- If two subcomplexes cover a complex, then homeomorphisms of their realisations with two spaces
join to one of the whole realisation with the space glued along the common points. -/
theorem exists_homeomorph_gluedSpace {P₁ P₂ P : StratifiedComplex L c} (s₁ : Sub P₁ P)
    (s₂ : Sub P₂ P) (cover : P.faces ⊆ P₁.faces ∪ P₂.faces) {X₁ X₂ Y : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (h₁ : P₁.Space ≃ₜ X₁) (h₂ : P₂.Space ≃ₜ X₂) {a : Y → X₁} {b : Y → X₂}
    (seam : ∀ y, (h₁.symm (a y)).1 = (h₂.symm (b y)).1)
    (meet : ∀ x z, x.1 = z.1 → ∃ y, h₁ x = a y ∧ h₂ z = b y) :
    ∃ h : P.Space ≃ₜ GluedSpace a b, (∀ x, (h.symm (GluedSpace.inl a b x)).1 = (h₁.symm x).1) ∧
      ∀ x, (h.symm (GluedSpace.inr a b x)).1 = (h₂.symm x).1 := by
  have := h₁.compactSpace
  have := h₂.compactSpace
  let e : GluedSpace a b ≃ₜ P.Space := GluedSpace.homeomorphOfCover
    (f := s₁.point ∘ h₁.symm) (g := s₂.point ∘ h₂.symm) (fun y => Subtype.ext (seam y))
    (s₁.continuous_point.comp h₁.symm.continuous) (s₂.continuous_point.comp h₂.symm.continuous)
    (s₁.injective_point.comp h₁.symm.injective) (s₂.injective_point.comp h₂.symm.injective)
    (fun x z h => by
      obtain ⟨y, hx, hz⟩ := meet (h₁.symm x) (h₂.symm z) (congrArg Subtype.val h)
      exact ⟨y, by simpa using hx, by simpa using hz⟩)
    (Set.eq_univ_of_forall fun x => by
      rcases exists_point_of_cover s₁ s₂ cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨h₁ y, by simp⟩
      · exact Or.inr ⟨h₂ y, by simp⟩)
  exact ⟨e.symm, fun _ => rfl, fun _ => rfl⟩

/-- The points of the image of a simplex come from points of the simplex. -/
theorem exists_eq_markPoint {P : StratifiedComplex L c} {N : StratifiedComplex L c'} {r : ℕ → ℕ}
    {t : Finset ℕ} (ht : t ∈ N.faces) (hr : Set.InjOn r t) {x : P.Space}
    (hx : P.support x.1 = t.image r) : ∃ y : N.Space, x.1 = markPoint r N.vertexFinset y.1 := by
  obtain ⟨hx', hsum⟩ := eq_markPoint_of_support x (hx ▸ x.2.2.2.1) hx.le hr
  have hy : (fun v => if v ∈ t then x.1 (r v) else 0) ∈ N.points := by
    refine mem_points_of_mem_faces ht (fun v => ?_) (fun v hv => if_neg hv) ?_
    · split_ifs
      exacts [x.2.1 _, le_rfl]
    · rw [← hsum]
      exact Finset.sum_congr rfl fun v hv => if_pos hv
  refine ⟨⟨_, hy⟩, hx'.trans ?_⟩
  rw [markPoint_eq_of_subset (subset_vertexFinset ht) fun v _ hv => if_neg hv]
  funext p
  exact Finset.sum_congr rfl fun v hv => (if_pos (Finset.mem_filter.1 hv).1).symm

/-- Two points with the same coordinates, one of each part, come from a point of the common
simplices. -/
theorem MeetAlong.exists_markPoint {P Q : StratifiedComplex L c} {N : StratifiedComplex L c'}
    {r : ℕ → ℕ} (h : MeetAlong P Q N.faces r) (x : P.Space) (z : Q.Space) (hxz : x.1 = z.1) :
    ∃ y : N.Space, x.1 = markPoint r N.vertexFinset y.1 := by
  have hsupp : P.support x.1 = Q.support z.1 := by
    ext v
    rw [← ne_zero_iff_mem_support x, ← ne_zero_iff_mem_support z, hxz]
  obtain ⟨t, ht, hts, hinj⟩ := h.exists_image _ x.2.2.2.1 (hsupp ▸ z.2.2.2.1)
  exact exists_eq_markPoint ht hinj hts.symm

/-- A point of a complex that comes from a point of its end with the same label lies in no simplex
that is top in its stratum. -/
theorem not_isTop_support {P : StratifiedComplex L c} {N : StratifiedComplex L (c + 1)} {r : ℕ → ℕ}
    {x : P.Space} {y : N.Space} (hxy : x.1 = markPoint r N.vertexFinset y.1)
    (hl : P.labelAt x = N.labelAt y) : ¬ P.IsTop (P.support x.1) := by
  rintro ⟨w, hw, hc⟩
  have hsub : P.support x.1 ⊆ (N.support y.1).image r := fun v hv => by
    have hv' := (ne_zero_iff_mem_support x v).2 hv
    rw [hxy, markPoint] at hv'
    obtain ⟨u, hu, hu'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
    exact Finset.mem_image.2 ⟨u, (ne_zero_iff_mem_support y u).1 hu', (Finset.mem_filter.1 hu).2⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := N.card_le (hl.symm.trans hw)
  omega

section Cover

variable {d : ℕ} {C : ∀ j, Set (Fin j → ℝ)} {X₁ X₂ X : Type u} [TopologicalSpace X₁]
  [TopologicalSpace X₂] [TopologicalSpace X] {S₁ : Stratification C d X₁}
  {S₂ : Stratification C d X₂} {S : Stratification C d X} {k₁ : X₁ → Σ i, L i}
  {k₂ : X₂ → Σ i, L i} {k : X → Σ i, L i} {P₁ P₂ P : StratifiedComplex L c}

/-- A homeomorphism is a triangulation at the points of a subcomplex that triangulates a part. -/
theorem IsLabelledTriangulation.of_sub {f₁ : P₁.Space ≃ₜ X₁}
    (h₁ : P₁.IsLabelledTriangulation S₁ k₁ f₁) (s₁ : Sub P₁ P) {f : P.Space ≃ₜ X} {i₁ : X₁ → X}
    (e₁ : ∀ x, (f.symm (i₁ x)).1 = (f₁.symm x).1) (l₁ : ∀ x, k (i₁ x) = k₁ x)
    (iso₁ : ∀ x, P₁.IsTop (P₁.support x.1) → S₁.IsIsoAt S i₁ (f₁ x)) (x : P₁.Space) :
    P.labelAt (s₁.point x) = some (k (f (s₁.point x))) ∧
      ∀ {j s} (hs : s.card = j + 1), P.IsTop s → P.support (s₁.point x).1 = s →
        S.HasTopCoordinates j (P.orient s) (fun y => simplexCoords hs (f.symm y).1)
          (f (s₁.point x)) := by
  have hf : f (s₁.point x) = i₁ (f₁ x) := by
    rw [← f.eq_symm_apply]
    exact Subtype.ext (by rw [e₁, f₁.symm_apply_apply]; rfl)
  refine ⟨by rw [s₁.labelAt_point, h₁.labelAt_eq, hf, l₁], fun {j s} hs hT hx => ?_⟩
  have hx' : P₁.support x.1 = s := (s₁.support_point x).symm.trans hx
  have hP : P₁.IsTop s := (s₁.isTop_iff (hx' ▸ x.2.2.2.1)).1 hT
  rw [s₁.orient_eq s hP, hf]
  exact (h₁.hasTopCoordinates hs hP hx').map_isIsoAt (iso₁ x (hx'.symm ▸ hP))
    (Eventually.of_forall fun z => congrArg _ (e₁ z))

/-- A complex covered by two subcomplexes that triangulate two labelled manifolds triangulates a
manifold in which these lie. -/
theorem isLabelledTriangulation_of_cover (s₁ : Sub P₁ P) (s₂ : Sub P₂ P)
    (cover : P.faces ⊆ P₁.faces ∪ P₂.faces) {f₁ : P₁.Space ≃ₜ X₁} {f₂ : P₂.Space ≃ₜ X₂}
    (h₁ : P₁.IsLabelledTriangulation S₁ k₁ f₁) (h₂ : P₂.IsLabelledTriangulation S₂ k₂ f₂)
    {f : P.Space ≃ₜ X} {i₁ : X₁ → X} {i₂ : X₂ → X} (e₁ : ∀ x, (f.symm (i₁ x)).1 = (f₁.symm x).1)
    (e₂ : ∀ x, (f.symm (i₂ x)).1 = (f₂.symm x).1) (l₁ : ∀ x, k (i₁ x) = k₁ x)
    (l₂ : ∀ x, k (i₂ x) = k₂ x)
    (iso₁ : ∀ x, P₁.IsTop (P₁.support x.1) → S₁.IsIsoAt S i₁ (f₁ x))
    (iso₂ : ∀ x, P₂.IsTop (P₂.support x.1) → S₂.IsIsoAt S i₂ (f₂ x)) :
    P.IsLabelledTriangulation S k f where
  labelAt_eq x := by
    rcases exists_point_of_cover s₁ s₂ cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [(h₁.of_sub s₁ e₁ l₁ iso₁ y).1, (h₂.of_sub s₂ e₂ l₂ iso₂ y).1]
  hasTopCoordinates hs hT x hx := by
    rcases exists_point_of_cover s₁ s₂ cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [(h₁.of_sub s₁ e₁ l₁ iso₁ y).2 hs hT hx, (h₂.of_sub s₂ e₂ l₂ iso₂ y).2 hs hT hx]

end Cover

variable {m : ℕ} {X Y Z : LabelledClosed.{u} (Σ i, L i) m}

/-- Complexes that triangulate two labelled bordisms and meet along their common end have a union
that triangulates the glued bordism. -/
theorem exists_isLabelledTriangulation_union {P Q : StratifiedComplex L c}
    {N : StratifiedComplex L (c + 1)} {r : ℕ → ℕ} (hPQ : MeetAlong P Q N.faces r)
    {b : N.Space ≃ₜ Y.carrier} (hb : N.IsLabelledTriangulation Y.strat Y.label b)
    {B : LabelledBord X Y} {B' : LabelledBord Y Z} {f : P.Space ≃ₜ B.carrier}
    {g : Q.Space ≃ₜ B'.carrier} (hf : P.IsLabelledTriangulation B.strat B.label f)
    (hg : Q.IsLabelledTriangulation B'.strat B'.label g)
    (hout : ∀ x, (f.symm (B.outCollar.toFun (b x, halfLineZero))).1 =
      markPoint r N.vertexFinset x.1)
    (hin : ∀ x, (g.symm (B'.inCollar.toFun (b x, halfLineZero))).1 =
      markPoint r N.vertexFinset x.1) :
    ∃ h : (P.union Q).Space ≃ₜ (B.comp B').carrier,
      (P.union Q).IsLabelledTriangulation (B.comp B').strat (B.comp B').label h ∧
        (∀ x, (h.symm (GluedSpace.inl _ _ x)).1 = (f.symm x).1) ∧
        ∀ x, (h.symm (GluedSpace.inr _ _ x)).1 = (g.symm x).1 := by
  have s₁ := Sub.union_left P Q
  have s₂ := Sub.union_right hPQ.label_eq hPQ.orient_eq
  obtain ⟨h, h₁, h₂⟩ : ∃ h : (P.union Q).Space ≃ₜ (B.comp B').carrier,
      (∀ x, (h.symm (GluedSpace.inl _ _ x)).1 = (f.symm x).1) ∧
        ∀ x, (h.symm (GluedSpace.inr _ _ x)).1 = (g.symm x).1 :=
    exists_homeomorph_gluedSpace s₁ s₂ (faces_union _ _).subset f g
      (fun y => by
        obtain ⟨x, rfl⟩ := b.surjective y
        exact (hout x).trans (hin x).symm)
      fun x z hxz => by
        obtain ⟨y, hy⟩ := hPQ.exists_markPoint x z hxz
        exact ⟨b y, (f.symm_apply_eq.1 (Subtype.ext ((hout y).trans hy.symm))).symm,
          (g.symm_apply_eq.1 (Subtype.ext ((hin y).trans (hy.symm.trans hxz)))).symm⟩
  refine ⟨h, isLabelledTriangulation_of_cover s₁ s₂ (faces_union _ _).subset hf hg h₁ h₂
    (fun _ => rfl) (fun _ => rfl) (fun y hy => (Gluing.isOrientedIsoAt_inl B.toBord B'.toBord _
      ?_).2) fun y hy => (Gluing.isOrientedIsoAt_inr B.toBord B'.toBord _ ?_).2, h₁, h₂⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := b.surjective z
    refine not_isTop_support (r := r) (x := y) (y := x) ?_ ?_ hy
    · rw [← hout x]
      exact congrArg Subtype.val (f.symm_apply_eq.2 hz).symm
    · rw [hf.labelAt_eq, hb.labelAt_eq, ← hz]
      exact congrArg some (B.label_out _)
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := b.surjective z
    refine not_isTop_support (r := r) (x := y) (y := x) ?_ ?_ hy
    · rw [← hin x]
      exact congrArg Subtype.val (g.symm_apply_eq.2 hz).symm
    · rw [hg.labelAt_eq, hb.labelAt_eq, ← hz]
      exact congrArg some (B'.label_in _)

end StratifiedComplex

namespace Prebordism

open StratifiedComplex

variable {n m : ℕ} {D : DefectData.{v} n} {M N P : DefectObj D}
  {X Y Z : LabelledClosed.{u} (Σ i, D.Label i) m}

/-- A bordism with renamed vertices triangulates the same labelled stratified bordism. -/
theorem IsTriangulation.exists_map {W : Prebordism M N} (hW : W.HasEnds) {B : LabelledBord X Y}
    (hB : ∀ x, x ∈ B.strat.stratum (B.label x).1) {a : M.complex.Space ≃ₜ X.carrier}
    {b : N.complex.Space ≃ₜ Y.carrier}
    {f : W.complex.Space ≃ₜ B.carrier} (hf : W.IsTriangulation B a b f) {r : ℕ → ℕ}
    (hr : Set.InjOn r W.complex.vertices) :
    ∃ g : (W.complex.map r).Space ≃ₜ B.carrier,
      (W.complex.map r).IsLabelledTriangulation B.strat B.label g ∧
      (∀ x, (g.symm (B.inCollar.toFun (a x, halfLineZero))).1 =
        markPoint (fun v => r (W.inMap v)) M.complex.vertexFinset x.1) ∧
      ∀ x, (g.symm (B.outCollar.toFun (b x, halfLineZero))).1 =
        markPoint (fun v => r (W.outMap v)) N.complex.vertexFinset x.1 := by
  obtain ⟨e, he⟩ := exists_iso_map W.complex hr
  exact ⟨_, hf.toIsLabelledTriangulation.trans_iso (fun x => ⟨_, rfl, hB x⟩) e.symm,
    fun x => (he _).trans ((congrArg _ (hf.symm_in x)).trans (markPoint_markPoint fun v hv _ =>
      mem_vertexFinset.2 (inMap_mem_vertices hW (mem_vertexFinset.1 hv)))),
    fun x => (he _).trans ((congrArg _ (hf.symm_out x)).trans (markPoint_markPoint fun v hv _ =>
      mem_vertexFinset.2 (outMap_mem_vertices hW (mem_vertexFinset.1 hv))))⟩

/-- Bordisms that triangulate two labelled stratified bordisms are glued to one that triangulates
these two with a cylinder glued between them. -/
theorem IsTriangulation.comp {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) {B : LabelledBord X Y} (hB : ∀ x, x ∈ B.strat.stratum (B.label x).1)
    {B' : LabelledBord Y Z} (hB' : ∀ x, x ∈ B'.strat.stratum (B'.label x).1)
    (hY : ∀ x, x ∈ (LabelledBord.cylinder Y).strat.stratum ((LabelledBord.cylinder Y).label x).1)
    {a : M.complex.Space ≃ₜ X.carrier} {b : N.complex.Space ≃ₜ Y.carrier}
    {c : P.complex.Space ≃ₜ Z.carrier}
    (hb : IsLabelledTriangulation N.complex Y.strat Y.label b)
    {f : W.complex.Space ≃ₜ B.carrier} {g : V.complex.Space ≃ₜ B'.carrier}
    (hf : W.IsTriangulation B a b f) (hg : V.IsTriangulation B' b c g) :
    ∃ h, (W.comp V).IsTriangulation ((B.comp (.cylinder Y)).comp B') a c h := by
  obtain ⟨k, hk⟩ := exists_isTriangulation_cylinder hb
  obtain ⟨f', hf', fin, fout⟩ := hf.exists_map hW hB (injOn_three _)
  obtain ⟨g', hg', gin, gout⟩ := hg.exists_map hV hB' (injOn_three_add_two _)
  obtain ⟨k', hk', kin, kout⟩ := hk.exists_map (hasEnds_cylinder N) hY (injOn_collarMap hW hV)
  obtain ⟨h, hh, hl, hr⟩ := exists_isLabelledTriangulation_union (meet_left hW hV) hb hf' hk' fout
    fun x => (kin x).trans (markPoint_congr (fun v _ => by
      show collarMap W V (3 * v) = _
      rw [collarMap_low W V (Nat.mul_mod_right 3 v), Nat.mul_div_cancel_left v three_pos]) _)
  obtain ⟨h', hh', hl', hr'⟩ := exists_isLabelledTriangulation_union (meet_right hW hV) hb hh hg'
    (fun x => ((hr _).trans (kout x)).trans (markPoint_congr (fun v _ => by
      show collarMap W V (3 * v + 2) = _
      rw [collarMap_high W V (show (3 * v + 2) % 3 = 2 by omega),
        show (3 * v + 2) / 3 = v by omega]) _)) gin
  exact ⟨h', hh', fun x => (hl' _).trans ((hl _).trans (fin x)), fun x => (hr' _).trans (gout x)⟩

end Prebordism

end DefectTQFT
