/-
Homeomorphisms that agree on the walls with one that keeps labels and orientations.
-/
import Canon.Lemmas.DefectTQFT.Bord.FacetDegree
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Bord.Tetrahedra
import Canon.Lemmas.DefectTQFT.Bord.TopIsoComp
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.OrientedStratified.OrientationClosed

/-!
# Homeomorphisms that agree on the walls

Two homeomorphisms of triangulated three-manifolds that agree on a surface and take nearby points to
the same side of it map the parts into which the surface cuts the manifold in the same way.  If the
surface contains the walls, they keep the same labels.  At a triangle of the surface their quotient
extends by the identity to the other side, so it keeps the orientation there and hence everywhere.

## Main result

* `DefectTQFT.StratifiedComplex.IsTopIso.of_eqOn`
-/

open Set Topology Filter SignedModel OrientedStratified MaximalAtlas
open scoped Manifold

universe u

namespace DefectTQFT.StratifiedComplex

section Iso

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}
  {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']

/-- An embedding is an isomorphism of oriented manifolds at a point inside a top simplex if it has
in the coordinates of the simplices the local degree that their signs ask for. -/
theorem isIsoAt_of_hasLocalDegree {f : Z → P.Space} {f' : Z' → Q.Space}
    {a : MaximalAtlas (degreeGroupoid (fullSpace k)) Z}
    {b : MaximalAtlas (degreeGroupoid (fullSpace k)) Z'} (ha : ∀ e ∈ a.charts, P.IsOriented f e)
    (hb : ∀ e ∈ b.charts, Q.IsOriented f' e) {φ : Z → Z'} (hφ : Continuous φ) (hi : φ.Injective)
    {z : Z} {s t : Finset ℕ} (hs : s.card = k + 1) (ht : t.card = k + 1) (hsP : P.IsTop s)
    (htQ : Q.IsTop t) (hzs : P.support (f z).1 = s) (hzt : Q.support (f' (φ z)).1 = t)
    {F : (Fin k → ℝ) → Fin k → ℝ}
    (hF : HasLocalDegree (P.orient s * Q.orient t) F (simplexCoords hs (f z).1))
    (hFφ : ∀ᶠ y in 𝓝 z, simplexCoords ht (f' (φ y)).1 = F (simplexCoords hs (f y).1)) :
    a.IsIsoAt b φ z := by
  obtain ⟨e, he, hze⟩ := a.exists_mem_source z
  obtain ⟨e', he', hze'⟩ := b.exists_mem_source (φ z)
  obtain ⟨g, hg, hgy⟩ := ha e he hs hsP z hze hzs (by simp [fullSpace])
  obtain ⟨g', hg', hgy'⟩ := hb e' he' ht htQ (φ z) hze' hzt (by simp [fullSpace])
  obtain ⟨U, hU, hzU, hc, hinj⟩ := exists_readIn hφ hi hze hze'
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hc hinj hzU
  have hR : ∀ᶠ y in 𝓝 z, readIn e e' (e z).1 φ (e y).2 = (e' (φ y)).2 := by
    filter_upwards [eventually_fst_eq hze] with y hy
    rw [readIn, ← hy.2]
    exact congrArg (fun w => ((e' (φ w)).2 : Fin k → ℝ)) (e.left_inv hy.1)
  rw [isIsoAt_iff_hasLocalDegree he hze he' hze' isOpen_univ trivial hφ.continuousOn hi.injOn]
  rw [hgy.self_of_nhds] at hF
  rw [← hR.self_of_nhds] at hg'
  have h := ((hg.comp hF).congr (eventuallyEq_of_chart hze (by simp [fullSpace]) (by
    filter_upwards [hR, hgy, hFφ, hφ.continuousAt.eventually hgy'] with y h1 h2 h3 h4
    rw [Function.comp_apply, ← h2, ← h3, h4, ← h1]
    rfl))).unique (hτ.comp hg')
  convert hτ using 1
  have key : ∀ o p σ σ' τ : ℤˣ, o * σ * (o * p) = τ * (p * σ') → σ * σ' = τ := by decide
  exact key _ _ _ _ _ h

end Iso

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0} {A : Set (Finset ℕ)}
  {g : P.Space ≃ₜ P.Space}

/-- The points outside a subcomplex form an open set. -/
theorem IsSurfaceComplex.isOpen_notMem (hA : P.IsSurfaceComplex A) :
    IsOpen {x : P.Space | P.support x.1 ∉ A} :=
  isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [eventually_support_subset x] with y hy hyA
    exact hx (hA.mem_of_subset _ hyA _ hy (nonempty_of_mem_faces x.2.2.2.1))

/-- A homeomorphism that keeps the sides of a surface keeps the tetrahedra near its triangles. -/
theorem IsSurfaceComplex.eventually_support_eq (hA : P.IsSurfaceComplex A)
    (hside : SameSides {x : P.Space | P.support x.1 ∈ A} id g) {f s : Finset ℕ} (hf : f ∈ A)
    (hf3 : f.card = 3) (hs4 : s.card = 4) {x : P.Space} (hx : P.support x.1 = f) :
    ∀ᶠ y in 𝓝 x, P.support y.1 = s → P.support (g y).1 = s := by
  have hsA : ∀ y : P.Space, P.support y.1 = s → P.support y.1 ∉ A := fun y hy hyA => by
    have := hA.card_le_three _ hyA
    rw [hy] at this
    omega
  filter_upwards [hside x (show P.support x.1 ∈ A from hx.symm ▸ hf) {y | f ⊆ P.support y.1}
    (mem_of_superset (eventually_support_subset x) fun y hy => hx ▸ hy),
    eventually_support_subset x] with y hy hxy hys
  -- the support does not change in the open star of the triangle, off the surface
  have h4 : ∀ z ∈ {y : P.Space | f ⊆ P.support y.1} \ id '' {x : P.Space | P.support x.1 ∈ A},
      (P.support z.1).card = 4 := fun z hz => by
    have h1 := card_le_four z.2.2.2.1
    have h2 := Finset.card_lt_card (hz.1.ssubset_of_ne fun h =>
      hz.2 ⟨z, show P.support z.1 ∈ A from h ▸ hf, rfl⟩)
    omega
  have h := isPreconnected_connectedComponentIn.induction₂
    (fun z w : P.Space => P.support z.1 = P.support w.1) (fun z hz => nhdsWithin_le_nhds (by
      filter_upwards [eventually_support_subset z] with w hw
      exact Finset.eq_of_subset_of_card_le hw
        (h4 z (connectedComponentIn_subset _ _ hz) ▸ card_le_four w.2.2.2.1)))
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (hy (hsA y hys))
    (mem_connectedComponentIn ⟨hx ▸ hxy, fun ⟨w, hw, hwy⟩ => hsA y hys ((show w = y from hwy) ▸ hw)⟩)
  exact h.trans hys

/-- A homeomorphism that keeps the sides of a surface keeps the parts into which it cuts the
manifold. -/
theorem IsSurfaceComplex.apply_mem_connectedComponentIn (hA : P.IsSurfaceComplex A)
    (hP : ∀ x : P.Space, ∃ Φ : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ Φ.source)
    (heq : ∀ x, P.support x.1 ∈ A → g x = x)
    (hside : SameSides {x : P.Space | P.support x.1 ∈ A} id g) {x : P.Space}
    (hx : P.support x.1 ∉ A) : g x ∈ connectedComponentIn {y : P.Space | P.support y.1 ∉ A} x := by
  obtain ⟨f, hf, -, s, hs, -, hfs, hsC⟩ := hA.exists_tetrahedron hP hx
  obtain ⟨z, hz⟩ := exists_support_eq (hA.subset_faces hf)
  obtain ⟨y, hys, hy⟩ := ((frequently_support_eq hs (hz.trans_subset hfs)).and_eventually
    (hside z (show P.support z.1 ∈ A from hz.symm ▸ hf) univ univ_mem)).exists
  have hyC := hsC y hys
  rw [image_id, ← compl_eq_univ_sdiff] at hy
  have hgy : g y ∈ connectedComponentIn {y : P.Space | P.support y.1 ∉ A} y :=
    hy (connectedComponentIn_subset _ _ hyC)
  rw [connectedComponentIn_eq hyC]
  have h := (isPreconnected_connectedComponentIn (F := {y : P.Space | P.support y.1 ∉ A})
    (x := y)).image g g.continuous.continuousOn
  have h1 := h.subset_connectedComponentIn (F := {y : P.Space | P.support y.1 ∉ A})
    (mem_image_of_mem g (mem_connectedComponentIn (connectedComponentIn_subset _ _ hyC))) (by
      rintro _ ⟨w, hw, rfl⟩ hwA
      exact connectedComponentIn_subset _ _ hw (by rwa [← g.injective (heq _ hwA)]))
  rw [connectedComponentIn_eq hgy]
  refine h1 (mem_image_of_mem g ?_)
  rw [← connectedComponentIn_eq hyC]
  exact mem_connectedComponentIn hx

/-- The parts into which a subset that contains the walls cuts a complex have one label. -/
theorem labelAt_eq_of_mem_connectedComponentIn (hF : P.Frontier)
    (hwalls : ∀ x ∈ P.walls, P.support x.1 ∈ A) {x y : P.Space} (hx : P.support x.1 ∉ A)
    (hy : y ∈ connectedComponentIn {y : P.Space | P.support y.1 ∉ A} x) :
    P.labelAt y = P.labelAt x := by
  refine isPreconnected_connectedComponentIn.induction₂ (fun y z => P.labelAt y = P.labelAt z)
    (fun y hy => nhdsWithin_le_nhds ?_) (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hy
    (mem_connectedComponentIn hx)
  filter_upwards [eventually_support_subset y] with z hz
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mem_faces.1 y.2.2.2.1)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mem_faces.1 z.2.2.2.1)
  obtain rfl | h := hF hb hz ha
  · simp only [labelAt, ha, hb]
  · exact absurd (hwalls y ⟨a, ha, (h.trans_le (Fin.le_last _)).ne⟩)
      (connectedComponentIn_subset _ _ hy)

/-- A tetrahedron is top in its stratum. -/
theorem isTop_tetrahedron {s : Finset ℕ} (hs : s ∈ P.faces) (h : s.card = 4) : P.IsTop s := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
  have := P.card_le hx
  exact ⟨x, hx, by omega⟩

/-- **Orientations in the parts between the walls.**  A homeomorphism of a three-manifold keeps
labels and orientations if it is the identity of a surface that contains the walls and keeps the
sides of it. -/
theorem IsTopIso.of_eqOn_id (hF : P.Frontier) (hA : P.IsSurfaceComplex A)
    (hwalls : ∀ x ∈ P.walls, P.support x.1 ∈ A)
    (hP : ∀ x : P.Space, ∃ Φ : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ Φ.source)
    (hO : ∀ x : P.indexSet 3, P.support x.1.1 ∉ A →
      ∃ e : OpenPartialHomeomorph (P.indexSet 3) (SignedModel (fullSpace 3)),
        x ∈ e.source ∧ P.IsOriented Subtype.val e)
    (heq : ∀ x, P.support x.1 ∈ A → g x = x)
    (hside : SameSides {x : P.Space | P.support x.1 ∈ A} id g) : IsTopIso g := by
  let O : Set P.Space := {x | P.support x.1 ∉ A}
  have hO' : IsOpen O := hA.isOpen_notMem
  have hg : ∀ x ∈ O, g x ∈ connectedComponentIn O x := fun x hx =>
    hA.apply_mem_connectedComponentIn hP heq hside hx
  have hidx : O ⊆ P.indexSet 3 := fun x hx => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
    exact ⟨y, hy, by_contra fun h => hx (hwalls x ⟨y, hy, fun h' => h (congrArg Fin.val h')⟩)⟩
  have hpart : P.IsPart (3 + 0) (Subtype.val : O → P.Space) := by
    refine ⟨fun z => hidx z.2, IsEmbedding.inclusion hidx, ?_⟩
    exact (range_inclusion hidx).symm ▸ hO'.preimage continuous_subtype_val
  have hcharts : ∀ z : O, ∃ e : OpenPartialHomeomorph O (SignedModel (fullSpace 3)),
      z ∈ e.source ∧ P.IsOriented Subtype.val e := fun z => by
    obtain ⟨e, he, heP⟩ := hO ⟨z, hidx z.2⟩ z.2
    have : Nonempty O := ⟨z⟩
    exact ⟨hpart.isOpenEmbedding.toOpenPartialHomeomorph _ ≫ₕ e, ⟨trivial, he⟩,
      heP.comp_isOpenEmbedding hpart.isOpenEmbedding⟩
  let a := orientedAtlas rfl hpart hcharts
  let k : O → O := fun z => ⟨g z, connectedComponentIn_subset _ _ (hg z z.2)⟩
  have hk : Continuous k := (g.continuous.comp continuous_subtype_val).subtype_mk _
  have hki : k.Injective := fun z w h => Subtype.ext (g.injective (congrArg Subtype.val h))
  have ha : ∀ e ∈ a.charts, P.IsOriented Subtype.val e := fun e he =>
    (mem_orientedAtlas rfl hpart hcharts).1 he
  have hT : IsClopen {z | a.IsIsoAt a k z} :=
    ⟨isClosed_iff_frequently.2 fun z hz => isIsoAt_of_frequently hk hki hz,
      isOpen_iff_mem_nhds.2 fun z ⟨e, he, e', he', hz, h⟩ =>
        mem_of_superset (e.open_source.mem_nhds hz) fun y hy => ⟨e, he, e', he', hy, h⟩⟩
  have hiso : ∀ z, a.IsIsoAt a k z := fun z => by
    obtain ⟨f, hf, hf3, s, hs, hs4, hfs, hsC⟩ := hA.exists_tetrahedron hP z.2
    obtain ⟨x, hx⟩ := exists_support_eq (hA.subset_faces hf)
    obtain ⟨w, hw, hws⟩ := Finset.exists_eq_insert_iff.2 ⟨hfs, by omega⟩
    have hgs := hA.eventually_support_eq hside hf hf3 hs4 hx
    obtain ⟨F, hF1, hFg⟩ := exists_hasLocalDegree_of_facet g.continuous g.injective
      (show s.card = 3 + 1 from hs4) hs hw hws hx
      (Eventually.of_forall fun y hy => heq y (hy.symm ▸ hf)) hgs
    obtain ⟨y, hys, hy1, hy2⟩ := ((frequently_support_eq hs (hx.trans_subset hfs)).and_eventually
      (hF1.and hgs)).exists
    obtain ⟨y, hyz, rfl⟩ := connectedComponentIn_eq_image z.2 ▸ hsC y hys
    have hsT := isTop_tetrahedron hs hs4
    refine hT.connectedComponent_subset (x := y) (isIsoAt_of_hasLocalDegree ha ha hk hki hs4 hs4 hsT
      hsT hys (hy2 hys) (F := F) (by rw [Int.units_mul_self]; exact hy1 hys) ?_) ?_
    · filter_upwards [hpart.eventually_support_eq (hys.symm ▸ hsT)] with w hw
      exact hFg w (hw.trans hys)
    · exact connectedComponent_eq hyz ▸ mem_connectedComponent
  refine ⟨fun x => ?_, fun {j s t} hs ht hsP htP x hx hgx => ?_⟩
  · by_cases hxA : P.support x.1 ∈ A
    · rw [heq x hxA]
    · exact labelAt_eq_of_mem_connectedComponentIn hF hwalls hxA (hg x hxA)
  by_cases hsA : s ∈ A
  · obtain rfl : s = t := by rw [← hx, ← hgx, heq x (hx.symm ▸ hsA)]
    refine ⟨id, ?_, Eventually.of_forall fun y hy => by rw [heq y (hy.symm ▸ hsA)]; rfl⟩
    rw [Int.units_mul_self]
    exact hasLocalDegree_id _
  · have hxO : x ∈ O := fun h => hsA (hx ▸ h)
    obtain rfl : j = 3 := by
      obtain ⟨y, hy, hy3⟩ := hidx hxO
      obtain ⟨y', hy', hc⟩ := id hsP
      rw [labelAt, hx, hy'] at hy
      obtain rfl := Option.some_inj.1 hy
      omega
    obtain ⟨e, he, hxe⟩ := a.exists_mem_source ⟨x, hxO⟩
    exact exists_hasLocalDegree_of_isOriented hpart (ha e he) (g := g)
      (isOriented_of_isIsoAt le_rfl he fun z _ =>
        ⟨O, inferInstance, a, Subtype.val, k, ha, hiso z, .rfl⟩) hxe hs ht hsP htP hx hgx

/-- **Homeomorphisms that agree on the walls.**  A homeomorphism of three-manifolds keeps labels and
orientations if on a surface that contains the walls it agrees with one that does so, and takes
nearby points to the same side. -/
theorem IsTopIso.of_eqOn {g e : P.Space ≃ₜ Q.Space} (hF : P.Frontier) (hg : IsTopIso g)
    (hA : P.IsSurfaceComplex A) (hwalls : ∀ x ∈ P.walls, P.support x.1 ∈ A)
    (hP : ∀ x : P.Space, ∃ Φ : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ Φ.source)
    (hO : ∀ x : P.indexSet 3, P.support x.1.1 ∉ A →
      ∃ c : OpenPartialHomeomorph (P.indexSet 3) (SignedModel (fullSpace 3)),
        x ∈ c.source ∧ P.IsOriented Subtype.val c)
    (heq : ∀ x, P.support x.1 ∈ A → e x = g x)
    (hside : SameSides {x : P.Space | P.support x.1 ∈ A} g e) : IsTopIso e := by
  have h : IsTopIso (e.trans g.symm) := .of_eqOn_id hF hA hwalls hP hO
    (fun x hx => (congrArg g.symm (heq x hx)).trans (g.symm_apply_apply x)) fun x hx U hU => by
      filter_upwards [hside x hx _ (g.isOpenMap.image_mem_nhds hU), hU] with y hy hyU hyA
      have h := hy hyA
      rw [← image_sdiff g.injective, ← g.image_connectedComponentIn (mem_sdiff_of_mem hyU hyA)] at h
      obtain ⟨w, hw, hwy⟩ := h
      rw [image_id]
      exact ((congrArg g.symm hwy).symm.trans (g.symm_apply_apply w)).symm ▸ hw
  have h1 := h.trans hg
  rwa [show (e.trans g.symm).trans g = e from Homeomorph.ext fun x => g.apply_symm_apply _] at h1

end DefectTQFT.StratifiedComplex
