import Canon.Lemmas.BordismPresentation.StringNet.Chain.EdgeLayout
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Link
import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.MoveExistence

/-!
# Drawn moves between the choices on a layout

A first side moves across a chord between two vertices of its face, and an edge with two ends and
two faces turns by being erased in the one chart glued from those of its faces. So all choices
are joined on a layout whose faces have distinct vertices, at least three.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

section Polygons

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- With three parts to a side every face is a convex polygon in which any two corners of the
face span a diagonal. -/
theorem exists_polygons_three : ∃ pos : D × Fin 3 → ℂ,
    (∀ f, IsPolygon (faceParts M 3 f) (nextPart (nextDart M)) pos) ∧
    ∀ x y, M.face x = M.face y → x ≠ y →
      IsDiagonal (faceParts M 3 (M.face x)) pos (x, 0) (y, 0) := by
  classical
  let base : {b : F → D // ∀ f, M.face (b f) = f} :=
    ⟨Function.surjInv M.face_surjective, Function.surjInv_eq M.face_surjective⟩
  let n : F → ℕ := fun f => (_root_.StringNet.walk M (base.1 f)).length
  let k₀ : D → ℕ := fun d => (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d
  let k : D × Fin 3 → ℕ := fun a => 3 * k₀ a.1 + a.2.1
  have hk₀ : ∀ f, IsNumbering {d | M.face d = f} (nextDart M) k₀ (n f) :=
    isNumbering_walk M base
  have hk : ∀ f, IsNumbering (faceParts M 3 f) (nextPart (nextDart M)) k (3 * n f) := fun f =>
    (hk₀ f).subdivide (by norm_num)
  have hn : ∀ f, 0 < n f := fun f => length_walk_pos (base := base) f
  refine ⟨parabola k, fun f => (hk f).isPolygon_parabola (Set.toFinite _)
    (by have := hn f; omega), fun x y hxy hne => ?_⟩
  have hne' : k₀ x ≠ k₀ y := fun e =>
    hne ((hk₀ (M.face x)).bijOn.injOn (show M.face x = M.face x from rfl) hxy.symm e)
  have hx : k₀ x < n (M.face x) := (hk₀ (M.face x)).bijOn.mapsTo rfl
  have hy : k₀ y < n (M.face x) := (hk₀ (M.face x)).bijOn.mapsTo hxy.symm
  -- three times a number is no neighbour of three times another one
  have hmod : ∀ i, i < n (M.face x) → (3 * i + 1) % (3 * n (M.face x)) = 3 * i + 1 :=
    fun i hi => Nat.mod_eq_of_lt (by omega)
  refine (hk _).isDiagonal_parabola (mem_faceParts.2 rfl) (mem_faceParts.2 hxy.symm) ?_ ?_ ?_
  · simp only [k]; simpa using hne'
  · simp only [k, Fin.val_zero, add_zero]; rw [hmod _ hx]; omega
  · simp only [k, Fin.val_zero, add_zero]; rw [hmod _ hy]; omega

/-- Faces of at least three sides are convex polygons with straight sides. -/
theorem exists_polygons_one (h : ∀ d, nextDart M (nextDart M d) ≠ d) : ∃ pos : D × Fin 1 → ℂ,
    ∀ f, IsPolygon (faceParts M 1 f) (nextPart (nextDart M)) pos := by
  classical
  let base : {b : F → D // ∀ f, M.face (b f) = f} :=
    ⟨Function.surjInv M.face_surjective, Function.surjInv_eq M.face_surjective⟩
  let n : F → ℕ := fun f => (_root_.StringNet.walk M (base.1 f)).length
  let k₀ : D → ℕ := fun d => (_root_.StringNet.walk M (base.1 (M.face d))).idxOf d
  have hk₀ : ∀ f, IsNumbering {d | M.face d = f} (nextDart M) k₀ (n f) :=
    isNumbering_walk M base
  refine ⟨parabola fun a => 1 * k₀ a.1 + a.2.1, fun f =>
    ((hk₀ f).subdivide one_pos).isPolygon_parabola (Set.toFinite _) ?_⟩
  by_contra hlt
  have hpos : 0 < n f := length_walk_pos (base := base) f
  have hb : base.1 f ∈ {d | M.face d = f} := base.2 f
  have h1 : nextDart M (base.1 f) ∈ {d | M.face d = f} := (hk₀ f).mapsTo hb
  have h0 : k₀ (base.1 f) < n f := (hk₀ f).bijOn.mapsTo hb
  refine h _ ((hk₀ f).bijOn.injOn ((hk₀ f).mapsTo h1) hb ?_)
  rw [(hk₀ f).step _ h1, (hk₀ f).step _ hb]
  obtain hn | hn : n f = 1 ∨ n f = 2 := by omega
  · rw [hn] at h0 ⊢; omega
  · rw [hn] at h0 ⊢; omega

end Polygons

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {q : ℕ}

/-- Two corners of a face at different vertices can be joined by a drawn edge. -/
theorem Layout.exists_chord (L : Layout σ M q) {x y : D} (hf : M.face x = M.face y)
    (hv : M.vert x ≠ M.vert y) :
    ∃ (V₂ E₂ F₂ : Type t) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂)
      (_ : M₂.IsEdgeErasure M Sum.inl (Sum.inr false)) (L₂ : Layout σ M₂ 3),
      M₂.flip (Sum.inr false) = Sum.inr true ∧ nextDart M₂ (Sum.inr false) = Sum.inl y ∧
        nextDart M₂ (Sum.inr true) = Sum.inl x ∧
        ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, L₂.path (Sum.inl a) t = L.path a t := by
  obtain ⟨V₂, E₂, F₂, M₂, h, hflip, hnext, hnext'⟩ := M.exists_isEdgeErasure_inl hf hv
  obtain ⟨pos, hP, hD⟩ := exists_polygons_three M
  obtain ⟨L', e, hL'⟩ := L.exists_recharge (by norm_num) pos hP
  have hs : (startCorner h L'.parts_pos).1 = x := Sum.inl_injective (by
    rw [ι_startCorner h L'.parts_pos, hflip]; exact hnext')
  have he : (endCorner h L'.parts_pos).1 = y := Sum.inl_injective (by
    rw [ι_endCorner h L'.parts_pos]; exact hnext)
  have hd : IsDiagonal (faceParts M 3 (h.faceMap (M₂.face (Sum.inr false)))) L'.pos
      (startCorner h L'.parts_pos) (endCorner h L'.parts_pos) := by
    rw [e, show startCorner h L'.parts_pos = (x, 0) from Prod.ext hs rfl,
      show endCorner h L'.parts_pos = (y, 0) from Prod.ext he rfl,
      show h.faceMap (M₂.face (Sum.inr false)) = M.face x from
        (face_startCorner h L'.parts_pos).symm.trans (congrArg M.face hs)]
    exact hD x y hf fun e => hv (congrArg M.vert e)
  obtain ⟨L₂, -, -, hp⟩ := L'.exists_split h hd
  exact ⟨V₂, E₂, F₂, M₂, h, L₂, hflip, hnext, hnext', fun a t ht => (hp a t).trans (hL' a t ht)⟩

/-- Two choices of first sides that differ in one face, where the two first sides start at different
vertices, both match one choice on the map with a drawn chord, named by one or the other dart. -/
theorem Layout.exists_compatible (L : Layout σ M q) (o : _root_.StringNet.Orientation M)
    [DecidableEq F] {base base₁ : {b : F → D // ∀ f, M.face (b f) = f}} {g : F} {y : D}
    (h₁ : base₁.1 = Function.update base.1 g y) (hv : M.vert (base.1 g) ≠ M.vert y) :
    ∃ (V₂ E₂ F₂ : Type t) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂)
      (o₂ : _root_.StringNet.Orientation M₂) (base₂ : {b : F₂ → D ⊕ Bool // ∀ f, M₂.face (b f) = f})
      (L₂ : Layout σ M₂ 3),
      _root_.StringNet.EraseCompatible M₂ M Sum.inl (Sum.inr false) o₂ o base₂.1 base₁.1 ∧
      _root_.StringNet.EraseCompatible M₂ M Sum.inl (M₂.flip (Sum.inr false)) o₂ o base₂.1 base.1 ∧
      ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, L₂.path (Sum.inl a) t = L.path a t := by
  classical
  have hy : M.face y = g := by
    have h2 := base₁.2 g
    rwa [h₁, Function.update_self] at h2
  obtain ⟨V₂, E₂, F₂, M₂, h, L₂, hflip, hnext, hnext', hpath⟩ :=
    L.exists_chord ((base.2 g).trans hy.symm) hv
  have hc : (_root_.StringNet.exists_next_eq h).choose = y :=
    h.injective ((_root_.StringNet.exists_next_eq h).choose_spec.trans hnext)
  have hc' : (_root_.StringNet.exists_next_eq h.symm).choose = base.1 g :=
    h.injective ((_root_.StringNet.exists_next_eq h.symm).choose_spec.trans (hflip.symm ▸ hnext'))
  have hg : h.faceMap (M₂.face (Sum.inr false)) = g := by
    rw [← _root_.StringNet.face_choose_next h, hc, hy]
  have hg' : h.symm.faceMap (M₂.face (M₂.flip (Sum.inr false))) = g := by
    rw [← _root_.StringNet.face_choose_next h.symm, hc', base.2]
  let o₂ := extendOrientation h hflip o
  have H := _root_.StringNet.eraseCompatible_split_merged h base₁.2 o₂
  have H' := _root_.StringNet.eraseCompatible_split_merged h.symm base.2 o₂
  have e₁ : _root_.StringNet.mergedFirstSide h base₁.1 = base₁.1 := funext fun f => by
    rw [_root_.StringNet.mergedFirstSide]
    split_ifs with hf
    · rw [hf, hg, h₁, Function.update_self, hc]
    · rfl
  have e : _root_.StringNet.mergedFirstSide h.symm base.1 = base.1 := funext fun f => by
    rw [_root_.StringNet.mergedFirstSide]
    split_ifs with hf
    · rw [hf, hg', hc']
    · rfl
  have eb : _root_.StringNet.splitFirstSide h.symm base.1 =
      _root_.StringNet.splitFirstSide h base₁.1 := funext fun f => by
    obtain ⟨z, rfl⟩ := M₂.face_surjective f
    simp only [_root_.StringNet.splitFirstSide, M₂.flip_flip]
    by_cases ha : M₂.face z = M₂.face (Sum.inr false)
    · rw [ha, if_neg h.face_ne, if_pos rfl, if_pos rfl]
    by_cases hb : M₂.face z = M₂.face (M₂.flip (Sum.inr false))
    · rw [hb, if_pos rfl, if_neg h.face_ne.symm, if_pos rfl]
    rw [if_neg hb, if_neg ha, if_neg ha, if_neg hb]
    obtain ⟨a, rfl⟩ : ∃ a, Sum.inl a = z := by
      rcases z with a | (_ | _)
      · exact ⟨a, rfl⟩
      · exact absurd rfl ha
      · exact absurd (congrArg M₂.face hflip.symm) hb
    rw [h.faceMap_face, h.symm.faceMap_face, h₁, Function.update_of_ne ?_]
    intro e
    rw [← hg, ← h.faceMap_face, h.faceMap_eq_iff] at e
    rcases e with e | ⟨e | e, -⟩
    · exact ha e
    · exact ha e
    · exact hb e
  rw [e₁] at H
  rw [e, eb] at H'
  exact ⟨V₂, E₂, F₂, M₂, o₂, ⟨_, _root_.StringNet.face_splitFirstSide h base₁.2⟩, L₂, H, H', hpath⟩

/-- A first side moves to a corner at another vertex of the face. -/
theorem Layout.isJoined_update (L : Layout σ M q) (o : _root_.StringNet.Orientation M)
    [DecidableEq F] (base base₁ : {b : F → D // ∀ f, M.face (b f) = f}) {g : F} {y : D}
    (h₁ : base₁.1 = Function.update base.1 g y) (hv : M.vert (base.1 g) ≠ M.vert y) :
    IsJoined (L.drawing o base) (L.drawing o base₁) := by
  obtain ⟨V₂, E₂, F₂, M₂, o₂, base₂, L₂, H, H', hpath⟩ := L.exists_compatible o h₁ hv
  have hE := fun b => extends_of_arc_eq (Δ := (L.drawing o b).decomposition)
    (Δ' := (L₂.drawing o₂ base₂).decomposition) (ι := Sum.inl) fun x t ht =>
      (L.drawing_arc o b x ht).trans ((hpath x t ht).symm.trans (L₂.drawing_arc o₂ base₂ _ ht).symm)
  have h1 : IsJoined (L₂.drawing o₂ base₂) (L.drawing o base₁) := .rel _ _ (.inr
    ⟨_, _, H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.2, hE base₁⟩)
  have h2 : IsJoined (L₂.drawing o₂ base₂) (L.drawing o base) := .rel _ _ (.inr
    ⟨_, _, H'.1, H'.2.1, H'.2.2.1, H'.2.2.2.1, H'.2.2.2.2.2, hE base⟩)
  exact h2.symm.trans h1

/-- A first side moves anywhere in a face of three vertices. -/
theorem Layout.isJoined_firstSide (L : Layout σ M q) (o : _root_.StringNet.Orientation M)
    [DecidableEq F] (base base₁ : {b : F → D // ∀ f, M.face (b f) = f}) {g : F} {y : D}
    (h₁ : base₁.1 = Function.update base.1 g y)
    (h : M.vert (base.1 g) ≠ M.vert y ∨ base.1 g = y ∨
      ∃ z, M.face z = g ∧ M.vert (base.1 g) ≠ M.vert z ∧ M.vert z ≠ M.vert y) :
    IsJoined (L.drawing o base) (L.drawing o base₁) := by
  rcases h with h | h | ⟨z, hz, hv, hv'⟩
  · exact L.isJoined_update o base base₁ h₁ h
  · obtain rfl : base = base₁ := Subtype.ext (by rw [h₁, ← h, Function.update_eq_self])
    exact .refl _
  let bz : {b : F → D // ∀ f, M.face (b f) = f} := ⟨Function.update base.1 g z, fun f => by
    by_cases hf : f = g
    · rw [hf, Function.update_self, hz]
    · rw [Function.update_of_ne hf, base.2]⟩
  exact (L.isJoined_update o base bz rfl hv).trans (L.isJoined_update o bz base₁ (g := g) (y := y)
    (by simp [bz, h₁]) (by simpa [bz] using hv'))

/-- In a map with straight faces of distinct vertices an edge has two ends and two faces. -/
theorem isRegular_of_injOn (hinj : ∀ f, InjOn M.vert {d | M.face d = f})
    (h3 : ∀ d, nextDart M (nextDart M d) ≠ d) (a : D) :
    M.vert a ≠ M.vert (M.flip a) ∧ M.face a ≠ M.face (M.flip a) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← vert_nextDart] at e
    have h1 : a = nextDart M a := hinj _ (show M.face a = M.face a from rfl) (face_nextDart M a) e
    exact h3 a (h1 ▸ h1.symm)
  · have h1 : nextDart M a = M.flip a :=
      hinj _ (face_nextDart M a) (show M.face (M.flip a) = M.face a from e.symm) (vert_nextDart M a)
    have h2 : nextDart M (M.flip a) = a :=
      hinj _ ((face_nextDart M _).trans e.symm) (show M.face a = M.face a from rfl)
        ((vert_nextDart M _).trans (by rw [M.flip_flip]))
    exact h3 a (by rw [h1, h2])

/-- All choices are joined on a layout whose faces have distinct vertices, at least three. -/
theorem Layout.isFree [T2Space S] (L : Layout σ M q) (hinj : ∀ f, InjOn M.vert {d | M.face d = f})
    (h3 : ∀ d, nextDart M (nextDart M d) ≠ d) : L.IsFree := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hbase : ∀ o base base₁, IsJoined (L.drawing o base) (L.drawing o base₁) := by
    intro o base base₁
    induction hn : {f | base.1 f ≠ base₁.1 f}.ncard using Nat.strong_induction_on generalizing base
      with
    | _ n ih =>
      by_cases h : ∀ f, base.1 f = base₁.1 f
      · obtain rfl : base = base₁ := Subtype.ext (funext h)
        exact .refl _
      obtain ⟨g, hg⟩ := not_forall.1 h
      let b : {b : F → D // ∀ f, M.face (b f) = f} :=
        ⟨Function.update base.1 g (base₁.1 g), fun f => by
          by_cases hf : f = g
          · rw [hf, Function.update_self, base₁.2]
          · rw [Function.update_of_ne hf, base.2]⟩
      refine (L.isJoined_update o base b rfl fun e =>
        hg (hinj g (base.2 g) (base₁.2 g) e)).trans (ih _ ?_ b rfl)
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun f hf => ?_, fun hsub => hsub hg (by simp [b])⟩
      by_cases hfg : f = g
      · exact absurd (by simp [b, hfg]) hf
      · simpa [b, Function.update_of_ne hfg] using hf
  intro o base o' base'
  refine IsJoined.trans ?_ (hbase o' base base')
  induction hn : {x | o.1 x ≠ o'.1 x}.ncard using Nat.strong_induction_on generalizing o with
  | _ n ih =>
    by_cases h : ∀ x, o.1 x = o'.1 x
    · obtain rfl : o = o' := Subtype.ext (funext h)
      exact .refl _
    obtain ⟨a, ha⟩ := not_forall.1 h
    let o₂ : _root_.StringNet.Orientation M :=
      ⟨fun x => if x = a ∨ x = M.flip a then o'.1 x else o.1 x, fun x => by
        beta_reduce
        by_cases hx : x = a ∨ x = M.flip a
        · rw [if_pos hx, if_pos (by rcases hx with rfl | rfl <;> simp [M.flip_flip]), o'.2]
        · rw [if_neg hx, if_neg (fun h1 => hx ?_), o.2]
          rcases h1 with h1 | h1 <;>
            [(right; rw [← M.flip_flip x, h1]); (left; exact M.flip.injective h1)]⟩
    -- erase the edge of `a`: both orientations become one
    obtain ⟨hva, hfa⟩ := isRegular_of_injOn hinj h3 a
    obtain ⟨D', V', E', F', hfin, M', ι, he⟩ := M.exists_isEdgeErasure hva hfa
    obtain ⟨pos, hP, hD⟩ := exists_polygons_three M'
    have hq : 0 < 3 := by norm_num
    have hne : M'.vert (startCorner he hq).1 ≠ M'.vert (endCorner he hq).1 := by
      rw [Ne, he.vert_eq_iff, ι_startCorner he, ι_endCorner he, vert_nextDart, vert_nextDart,
        M.flip_flip]
      exact hva
    have hd : IsDiagonal (faceParts M' 3 (he.faceMap (M.face a))) pos (startCorner he hq)
        (endCorner he hq) := by
      rw [← face_startCorner he hq]
      exact hD _ _ ((face_startCorner he hq).trans (face_endCorner he hq).symm)
        fun e => hne (congrArg M'.vert e)
    obtain ⟨L', -, hL'⟩ := L.exists_merge he hq pos hP hd
    let b' : {b : F' → D' // ∀ f, M'.face (b f) = f} :=
      ⟨_, _root_.StringNet.face_mergedFirstSide he
        (base' := Function.surjInv M'.face_surjective) (Function.surjInv_eq _)⟩
    have hb' : b'.1 (he.faceMap (M.face a)) = (_root_.StringNet.exists_next_eq he).choose :=
      if_pos rfl
    have h1 := isJoined_eraseEdge (L := L) (L' := L') he o b' hb' hL'
    have h2 := isJoined_eraseEdge (L := L) (L' := L') he o₂ b' hb' hL'
    have hres : _root_.StringNet.restrictOrientation he o =
        _root_.StringNet.restrictOrientation he o₂ := Subtype.ext (funext fun x => by
      show o.1 (ι x) = o₂.1 (ι x)
      exact (if_neg (not_or.2 ⟨he.ne_left x, he.ne_right x⟩)).symm)
    rw [hres] at h1
    refine ((hbase o base _).trans (h1.trans h2.symm)).trans
      ((hbase o₂ _ base).trans (ih _ ?_ o₂ rfl))
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun hsub => hsub ha (if_pos (Or.inl rfl))⟩
    change (if _ then _ else _) ≠ _ at hx
    by_cases h4 : x = a ∨ x = M.flip a
    · exact absurd (if_pos h4) hx
    · rwa [if_neg h4] at hx

end BordismPresentation.StringNets
