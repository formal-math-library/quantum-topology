/-
The surface covered by a lifted triangulation is determined by the lifted triangulation.
-/
import Canon.FareySet.IdealTriangulation

/-!
# Uniqueness of the surface under a lifted triangulation

The last field of `FareySet.IdealTriangulation` asks for a space with an ideal triangulation
whose corners are the corners of the lifted faces modulo the group.  Such a space is unique: two
of them have the same number of faces and are homeomorphic, by a homeomorphism which respects the
faces and the indexed edges.

* `Surface.rotateTriangle`: the rotation of the ideal triangle which moves the vertex `k` to the
  vertex `k + r`.
* `Surface.IdealRealization.rotateHomeomorph`: a bijection of faces which respects two side
  labellings after a rotation of each face induces a homeomorphism of the glued spaces.
* `FareySet.exists_homeomorph_of_corner_maps`: two triangulated spaces of which the same
  labelling of the pairs of cusps is the lift are homeomorphic, faces onto faces and edges onto
  edges.
-/

open Topology

namespace Surface

variable {F F' E : Type*}

/-- The rotation of the ideal triangle which moves the vertex `k` to the vertex `k + r`: the
coordinate `i` of the image is the coordinate `i - r` of the point. -/
def rotateTriangle (r : Fin 3) : idealTriangle ≃ₜ idealTriangle where
  toFun x := ⟨fun i => (x : Fin 3 → ℝ) (i - r), by
    obtain ⟨⟨h0, hs⟩, h1⟩ := x.2
    refine ⟨⟨fun i => h0 _, ?_⟩, fun i => h1 _⟩
    rw [← hs]
    exact Equiv.sum_comp (Equiv.subRight r) (x : Fin 3 → ℝ)⟩
  invFun x := ⟨fun i => (x : Fin 3 → ℝ) (i + r), by
    obtain ⟨⟨h0, hs⟩, h1⟩ := x.2
    refine ⟨⟨fun i => h0 _, ?_⟩, fun i => h1 _⟩
    rw [← hs]
    exact Equiv.sum_comp (Equiv.addRight r) (x : Fin 3 → ℝ)⟩
  left_inv x := by
    ext i
    show (x : Fin 3 → ℝ) (i + r - r) = (x : Fin 3 → ℝ) i
    rw [add_sub_cancel_right]
  right_inv x := by
    ext i
    show (x : Fin 3 → ℝ) (i - r + r) = (x : Fin 3 → ℝ) i
    rw [sub_add_cancel]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val

/-- The coordinates of the image of a point under a rotation. -/
@[simp]
theorem rotateTriangle_apply (r : Fin 3) (x : idealTriangle) (i : Fin 3) :
    (rotateTriangle r x : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) (i - r) :=
  rfl

/-- The coordinates of the image of a point under the inverse of a rotation. -/
@[simp]
theorem rotateTriangle_symm_apply (r : Fin 3) (x : idealTriangle) (i : Fin 3) :
    ((rotateTriangle r).symm x : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) (i + r) :=
  rfl

/-- The inverse of the rotation by `r` is the rotation by `-r`. -/
theorem rotateTriangle_neg (r : Fin 3) (x : idealTriangle) :
    rotateTriangle (-r) x = (rotateTriangle r).symm x := by
  ext i
  rw [rotateTriangle_apply, rotateTriangle_symm_apply, sub_neg_eq_add]

/-- Points glued for a side labelling go to points glued for a second one, under a map of the
faces which respects the labels after a rotation of each face. -/
theorem SideGlued.rotateImage {side : F → Fin 3 → E} {side' : F' → Fin 3 → E} (φ : F → F')
    (hφ : Function.Injective φ) (r : F → Fin 3)
    (h : ∀ f k, side' (φ f) (k + r f) = side f k) {p q : (_ : F) × idealTriangle}
    (hpq : SideGlued side p q) :
    SideGlued side' ⟨φ p.1, rotateTriangle (r p.1) p.2⟩
      ⟨φ q.1, rotateTriangle (r q.1) q.2⟩ := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := hpq
  have e0 : ∀ k r : Fin 3, k + r + 2 - r = k + 2 := by decide
  have e1 : ∀ k r : Fin 3, k + r + 1 - r = k + 1 := by decide
  refine ⟨k + r p.1, l + r q.1, fun e => hne ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := Prod.mk.inj e
    have hpq1 : p.1 = q.1 := hφ a
    rw [hpq1] at b
    exact Prod.ext hpq1 (add_right_cancel b)
  · show side' (φ p.1) (k + r p.1) = side' (φ q.1) (l + r q.1)
    rw [h, h]
    exact hs
  · show (rotateTriangle (r p.1) p.2 : Fin 3 → ℝ) (k + r p.1 + 2) = 0
    rw [rotateTriangle_apply, e0]
    exact hp
  · show (rotateTriangle (r q.1) q.2 : Fin 3 → ℝ) (l + r q.1 + 2) = 0
    rw [rotateTriangle_apply, e0]
    exact hq
  · show (rotateTriangle (r q.1) q.2 : Fin 3 → ℝ) (l + r q.1) =
      (rotateTriangle (r p.1) p.2 : Fin 3 → ℝ) (k + r p.1 + 1)
    rw [rotateTriangle_apply, rotateTriangle_apply, e1, add_sub_cancel_right]
    exact h1
  · show (rotateTriangle (r q.1) q.2 : Fin 3 → ℝ) (l + r q.1 + 1) =
      (rotateTriangle (r p.1) p.2 : Fin 3 → ℝ) (k + r p.1)
    rw [rotateTriangle_apply, rotateTriangle_apply, e1, add_sub_cancel_right]
    exact h2

/-- A bijection `φ` of faces which respects two side labellings after a rotation of each face,
the side `k` of the face `f` having the label of the side `k + r f` of the face `φ f`, induces a
homeomorphism between the glued spaces: the point of the triangle `f` goes to its image under
the rotation by `r f` in the triangle `φ f`. -/
def IdealRealization.rotateHomeomorph {side : F → Fin 3 → E} {side' : F' → Fin 3 → E}
    (φ : F ≃ F') (r : F → Fin 3) (h : ∀ f k, side' (φ f) (k + r f) = side f k) :
    IdealRealization side ≃ₜ IdealRealization side' where
  toFun := IdealRealization.lift
    (fun f x => IdealRealization.mk side' (φ f) (rotateTriangle (r f) x))
    fun _ _ hpq => Quot.sound (hpq.rotateImage φ φ.injective r h)
  invFun := IdealRealization.lift
    (fun f' x => IdealRealization.mk side (φ.symm f') (rotateTriangle (-r (φ.symm f')) x))
    fun _ _ hpq => Quot.sound (hpq.rotateImage φ.symm φ.symm.injective
      (fun f' => -r (φ.symm f')) fun f' k => by
        have := h (φ.symm f') (k + -r (φ.symm f'))
        rw [Equiv.apply_symm_apply, neg_add_cancel_right] at this
        exact this.symm)
  left_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk side (φ.symm (φ f))
      (rotateTriangle (-r (φ.symm (φ f))) (rotateTriangle (r f) x)) =
        IdealRealization.mk side f x
    rw [Equiv.symm_apply_apply, rotateTriangle_neg, Homeomorph.symm_apply_apply]
  right_inv := by
    rintro ⟨f', x⟩
    change IdealRealization.mk side' (φ (φ.symm f'))
      (rotateTriangle (r (φ.symm f')) (rotateTriangle (-r (φ.symm f')) x)) =
        IdealRealization.mk side' f' x
    rw [Equiv.apply_symm_apply, rotateTriangle_neg, Homeomorph.apply_symm_apply]
  continuous_toFun := IdealRealization.continuous_lift _ fun f =>
    (IdealRealization.continuous_mk side' (φ f)).comp (rotateTriangle (r f)).continuous
  continuous_invFun := IdealRealization.continuous_lift _ fun f' =>
    (IdealRealization.continuous_mk side (φ.symm f')).comp
      (rotateTriangle (-r (φ.symm f'))).continuous

/-- The homeomorphism induced by a bijection of faces with rotations, on a point of a
triangle. -/
@[simp]
theorem IdealRealization.rotateHomeomorph_mk {side : F → Fin 3 → E} {side' : F' → Fin 3 → E}
    (φ : F ≃ F') (r : F → Fin 3) (h : ∀ f k, side' (φ f) (k + r f) = side f k) (f : F)
    (x : idealTriangle) :
    IdealRealization.rotateHomeomorph φ r h (IdealRealization.mk side f x) =
      IdealRealization.mk side' (φ f) (rotateTriangle (r f) x) :=
  rfl

end Surface

namespace FareySet

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The next corner of a lifted face is a corner. -/
theorem IdealTriangulation.IsCorner.rotate {label : Sym2 C → Option ι} {v x y : C}
    (h : IsCorner label v x y) :
    IsCorner label x y v :=
  ⟨h.1.cyclic_left, h.2.2.1, h.2.2.2, h.2.1⟩

/-- **The surface under a lifted triangulation is unique.**  Let `T₀` on `S`, through the corner
map `π`, and `T₀'` on `S'`, through `π'`, be two triangulated spaces of which the same labelling
of the pairs of cusps is the lift, in the sense of the four clauses of
`FareySet.IdealTriangulation.HasCornerMap`.  Then they have the same number of faces, and
there is a homeomorphism from `S` onto `S'` which maps the face under a lifted corner onto the
face under the same corner, and every edge onto the edge of the same index. -/
theorem exists_homeomorph_of_corner_maps {label : Sym2 C → Option ι}
    {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (T₀' : Surface.IdealTriangulation S' (Fin n') ι)
    (π : C × C × C → Fin n × Fin 3) (π' : C × C × C → Fin n' × Fin 3)
    (h1 : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h1' : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀'.side (π' (v, x, y)).1 (π' (v, x, y)).2))
    (h2' : ∀ v x y : C, IsCorner label v x y →
      π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1))
    (h3' : ∀ c : Fin n' × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π' (v, x, y) = c)
    (h4' : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) :
    n = n' ∧ ∃ Φ : S ≃ₜ S',
      (∀ v x y : C, IsCorner label v x y →
        Φ '' T₀.faceSet (π (v, x, y)).1 = T₀'.faceSet (π' (v, x, y)).1) ∧
      ∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i := by
  -- the two corner maps have the same fibres on corners
  have key : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ π' (v, x, y) = π' (v', x', y')) :=
    fun v x y v' x' y' h h' => (h4 v x y v' x' y' h h').trans (h4' v x y v' x' y' h h').symm
  choose cv cx cy hc hπc using h3
  choose cv' cx' cy' hc' hπc' using h3'
  -- the bijection of the corners of the faces
  let e : Fin n × Fin 3 → Fin n' × Fin 3 := fun c => π' (cv c, cx c, cy c)
  let e' : Fin n' × Fin 3 → Fin n × Fin 3 := fun c => π (cv' c, cx' c, cy' c)
  have he : ∀ v x y, IsCorner label v x y → e (π (v, x, y)) = π' (v, x, y) := fun v x y h =>
    (key _ _ _ v x y (hc _) h).mp (hπc _)
  have he' : ∀ v x y, IsCorner label v x y → e' (π' (v, x, y)) = π (v, x, y) := fun v x y h =>
    (key _ _ _ v x y (hc' _) h).mpr (hπc' _)
  have hee' : ∀ c, e' (e c) = c := fun c => (he' _ _ _ (hc c)).trans (hπc c)
  have he'e : ∀ c, e (e' c) = c := fun c => (he _ _ _ (hc' c)).trans (hπc' c)
  let ε : Fin n × Fin 3 ≃ Fin n' × Fin 3 := ⟨e, e', hee', he'e⟩
  have hrot : ∀ c : Fin n × Fin 3, e (c.1, c.2 + 1) = ((e c).1, (e c).2 + 1) := by
    intro c
    have h := hc c
    calc e (c.1, c.2 + 1) = e (π (cx c, cy c, cv c)) := by rw [h2 _ _ _ h, hπc]
      _ = π' (cx c, cy c, cv c) := he _ _ _ h.rotate
      _ = ((e c).1, (e c).2 + 1) := h2' _ _ _ h
  have hside : ∀ c : Fin n × Fin 3, T₀'.side (e c).1 (e c).2 = T₀.side c.1 c.2 := by
    intro c
    have a := h1 _ _ _ (hc c)
    rw [hπc] at a
    exact Option.some_injective _ ((h1' _ _ _ (hc c)).symm.trans a)
  have hn : n = n' := by
    have := Fintype.card_congr ε
    simpa using this
  -- the bijection of the faces and the rotations
  let r : Fin n → Fin 3 := fun f => (e (f, 0)).2
  have hfk : ∀ (f : Fin n) (k : Fin 3), e (f, k) = ((e (f, 0)).1, k + r f) := by
    intro f k
    have a1 : e (f, 1) = ((e (f, 0)).1, 1 + r f) := by
      have := hrot (f, 0)
      rw [zero_add] at this
      rw [this, add_comm]
    have a2 : e (f, 2) = ((e (f, 0)).1, 2 + r f) := by
      have := hrot (f, 1)
      rw [show ((1 : Fin 3) + 1) = 2 from rfl, a1] at this
      rw [this, add_right_comm]
      rfl
    fin_cases k
    · show e (f, 0) = ((e (f, 0)).1, 0 + r f)
      rw [zero_add]
    · exact a1
    · exact a2
  let φ₀ : Fin n → Fin n' := fun f => (e (f, 0)).1
  have hφinj : Function.Injective φ₀ := by
    intro f f' hff
    have a : e (f, 0) = e (f', r f - r f') := by
      rw [hfk f 0, hfk f' (r f - r f'), zero_add, sub_add_cancel]
      exact Prod.ext hff rfl
    exact (Prod.mk.inj (ε.injective a)).1
  have hφsurj : Function.Surjective φ₀ := by
    intro f'
    refine ⟨(e' (f', 0)).1, ?_⟩
    have a := he'e (f', 0)
    rw [show e' (f', 0) = ((e' (f', 0)).1, (e' (f', 0)).2) from rfl, hfk] at a
    exact (Prod.mk.inj a).1
  let φ : Fin n ≃ Fin n' := Equiv.ofBijective φ₀ ⟨hφinj, hφsurj⟩
  have hφside : ∀ f k, T₀'.side (φ f) (k + r f) = T₀.side f k := by
    intro f k
    have a := hside (f, k)
    rw [hfk] at a
    exact a
  -- the homeomorphism
  let Ψ : S ≃ₜ S' := T₀.toHomeomorph.symm.trans
    ((Surface.IdealRealization.rotateHomeomorph φ r hφside).trans T₀'.toHomeomorph)
  have hΨ : ∀ (f : Fin n) (x : Surface.idealTriangle),
      Ψ (T₀.faceMap f x) = T₀'.faceMap (φ f) (Surface.rotateTriangle (r f) x) := by
    intro f x
    show T₀'.toHomeomorph (Surface.IdealRealization.rotateHomeomorph φ r hφside
      (T₀.toHomeomorph.symm (T₀.toHomeomorph (Surface.IdealRealization.mk T₀.side f x)))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have e0 : ∀ k r : Fin 3, k + r + 2 - r = k + 2 := by decide
  have e1 : ∀ k r : Fin 3, k - r + 2 + r = k + 2 := by decide
  refine ⟨hn, Ψ, ?_, ?_⟩
  · intro v x y h
    have hface : (π' (v, x, y)).1 = φ (π (v, x, y)).1 := by
      rw [← he v x y h, show π (v, x, y) = ((π (v, x, y)).1, (π (v, x, y)).2) from rfl, hfk]
      rfl
    rw [hface]
    ext s
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨Surface.rotateTriangle (r _) z, (hΨ _ z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨T₀.faceMap (π (v, x, y)).1 ((Surface.rotateTriangle (r (π (v, x, y)).1)).symm z),
        ⟨_, rfl⟩, ?_⟩
      rw [hΨ, Homeomorph.apply_symm_apply]
  · intro i
    ext s
    constructor
    · rintro ⟨_, ⟨f, k, z, hi, hz, rfl⟩, rfl⟩
      refine ⟨φ f, k + r f, Surface.rotateTriangle (r f) z, ?_, ?_, (hΨ f z).symm⟩
      · rw [hφside]
        exact hi
      · rw [Surface.rotateTriangle_apply, e0]
        exact hz
    · rintro ⟨f', k', z, hi, hz, rfl⟩
      refine ⟨T₀.faceMap (φ.symm f') ((Surface.rotateTriangle (r (φ.symm f'))).symm z),
        ⟨φ.symm f', k' - r (φ.symm f'), _, ?_, ?_, rfl⟩, ?_⟩
      · have a := hφside (φ.symm f') (k' - r (φ.symm f'))
        rw [Equiv.apply_symm_apply, sub_add_cancel] at a
        rw [← a]
        exact hi
      · rw [Surface.rotateTriangle_symm_apply, e1]
        exact hz
      · rw [hΨ, Homeomorph.apply_symm_apply, Equiv.apply_symm_apply]

end FareySet
