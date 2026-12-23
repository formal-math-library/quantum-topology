/-
The coordinates of a framed local system for the opposite orientation of the surface.
-/
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.FockGoncharov.FlagSymmetry
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MTriangulation
import Canon.Lemmas.Links2.AffineFlags.Minors

/-!
# The opposite orientation gives the inverse coordinates

An ideal triangulation orders the corners of its faces counterclockwise.  Read clockwise, as in
`Surface.IdealTriangulation.mirrored`, the same faces give every framed local system the inverse
coordinates, because the vertex function of three flags is inverted when two of them are exchanged,
and the edge function of four flags when the third corners of the two triangles are exchanged.

## Main statements

* `ComplementaryLemmas.SpecialAtlas.vertexCoordinate_exchange`,
  `ComplementaryLemmas.SpecialAtlas.edgeCoordinate_exchange`: the two functions of flags.
* `ComplementaryLemmas.SpecialAtlas.mirrorVertex`: the vertices of the two `m`-triangulations.
* `ComplementaryLemmas.SpecialAtlas.hasInnerCoordinates_mirrored_iff`: the coordinates are inverted.
-/

open Cluster Filter FockGoncharov HigherTeichmuller Matrix Surface Topology
open Surface.IdealTriangulation (mirror mirror_apply mirror_mirror)
open GarsideBaxter.DonaldsonThomas (faceWeight_lt sum_faceWeight)
open Published2.AffineFlags (wedgeMinor_eq_rowsDet)
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.SpecialAtlas

/-! ### Exchanging flags -/

section Flags

variable {K : Type*} [Field K] {m : ℕ}

/-- The exchange of the first two of three blocks of a minor. -/
theorem wedgeMinor_exchange (x : Fin 3 → Fin m → Fin m → K) (a : Fin 3 → ℕ) :
    wedgeMinor (fun i => x (Equiv.swap 0 1 i)) (fun i => a (Equiv.swap 0 1 i)) =
      (-1) ^ (a 0 * a 1) * wedgeMinor x a := by
  have hsum : ∑ i, a (Equiv.swap 0 1 i) = ∑ i, a i := Equiv.sum_comp (Equiv.swap 0 1) a
  by_cases h : ∑ i, a i = m
  · have h3 : a 0 + a 1 + a 2 = m := by rw [← h, Fin.sum_univ_three]
    rw [wedgeMinor_eq_rowsDet _ _ h, wedgeMinor_eq_rowsDet _ _ (hsum.trans h)]
    have e := rowsDet_append_comm [] (prefixCols (Matrix.of (x 1))ᵀ (a 1))
      (prefixCols (Matrix.of (x 0))ᵀ (a 0)) (prefixCols (Matrix.of (x 2))ᵀ (a 2)) (by simp; omega)
    simpa [List.ofFn_succ, Equiv.swap_apply_of_ne_of_ne, mul_comm (a 1)] using e
  · simp [wedgeMinor, hsum, h]

/-- Equal scalars cancel from a quotient of two products of three factors. -/
theorem mul_div_mul_of_eq {s₁ s₂ s₃ t₁ t₂ t₃ : K} (h : s₁ * s₂ * s₃ = t₁ * t₂ * t₃)
    (ht : t₁ * t₂ * t₃ ≠ 0) (a b c d e f : K) :
    s₁ * a * (s₂ * b) * (s₃ * c) / (t₁ * d * (t₂ * e) * (t₃ * f)) = a * b * c / (d * e * f) := by
  rw [show s₁ * a * (s₂ * b) * (s₃ * c) = s₁ * s₂ * s₃ * (a * b * c) by ring,
    show t₁ * d * (t₂ * e) * (t₃ * f) = t₁ * t₂ * t₃ * (d * e * f) by ring, h,
    mul_div_mul_left _ _ ht]

/-- **The vertex function is inverted when two flags are exchanged** with their indices. -/
theorem vertexCoordinate_exchange (F : Fin 3 → Flag K m) {a : Fin 3 → ℕ} (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) :
    vertexCoordinate (fun i => F (Equiv.swap 0 1 i)) (fun i => a (Equiv.swap 0 1 i)) =
      (vertexCoordinate F a)⁻¹ := by
  simp only [vertexCoordinate, vertexXRatio]
  set x := fun i => flagFrame (F i) with hx
  have key : ∀ b b' : Fin 3 → ℕ, (∀ i, b' i = b (Equiv.swap 0 1 i)) →
      wedgeMinor (fun i => flagFrame (F (Equiv.swap 0 1 i))) b' =
        (-1) ^ (b 0 * b 1) * wedgeMinor x b := fun b b' h => by
    rw [show b' = fun i => b (Equiv.swap 0 1 i) from funext h, ← wedgeMinor_exchange]
  have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [key (a + Pi.single 0 1 - Pi.single 1 1) _ fun i => by fin_cases i <;> simp [e2],
    key (a + Pi.single 2 1 - Pi.single 0 1) _ fun i => by fin_cases i <;> simp [e2],
    key (a + Pi.single 1 1 - Pi.single 2 1) _ fun i => by fin_cases i <;> simp [e2],
    key (a - Pi.single 0 1 + Pi.single 1 1) _ fun i => by fin_cases i <;> simp [e2],
    key (a - Pi.single 2 1 + Pi.single 0 1) _ fun i => by fin_cases i <;> simp [e2],
    key (a - Pi.single 1 1 + Pi.single 2 1) _ fun i => by fin_cases i <;> simp [e2]]
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, ne_eq, Fin.reduceEq,
    not_false_eq_true, Pi.single_eq_of_ne, add_zero, tsub_zero, hp, hq]
  rw [inv_div, mul_div_mul_of_eq]
  · ring
  · simp only [← pow_add, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  · simp

/-- One vector of the second and one of the fourth frame change places around a block. -/
theorem wedgeMinor_exchange_ends (x : Fin 4 → Fin m → Fin m → K) {a c : ℕ} (h : a + 1 + c = m) :
    wedgeMinor ![x 0, x 3, x 2, x 1] ![a, 0, c, 1] = (-1) ^ c * wedgeMinor x ![a, 1, c, 0] ∧
      wedgeMinor ![x 0, x 3, x 2, x 1] ![a, 1, c, 0] = (-1) ^ c * wedgeMinor x ![a, 0, c, 1] := by
  have h₁ : ∑ i, ![a, 0, c, 1] i = m := by simp [Fin.sum_univ_four]; omega
  have h₂ : ∑ i, ![a, 1, c, 0] i = m := by simp [Fin.sum_univ_four]; omega
  rw [wedgeMinor_eq_rowsDet _ _ h₁, wedgeMinor_eq_rowsDet _ _ h₁, wedgeMinor_eq_rowsDet _ _ h₂,
    wedgeMinor_eq_rowsDet _ _ h₂]
  have e := fun i j => rowsDet_append_comm (prefixCols (Matrix.of (x 0))ᵀ a)
    (prefixCols (Matrix.of (x i))ᵀ c) (prefixCols (Matrix.of (x j))ᵀ 1) [] (by simp; omega)
  have e' := fun i j => rowsDet_append_comm (prefixCols (Matrix.of (x 0))ᵀ a)
    (prefixCols (Matrix.of (x i))ᵀ 1) (prefixCols (Matrix.of (x j))ᵀ c) [] (by simp; omega)
  exact ⟨by simpa [List.ofFn_succ] using e 2 1, by simpa [List.ofFn_succ] using e' 3 2⟩

/-- **The edge function is inverted when the second and the fourth flag are exchanged.** -/
theorem edgeCoordinate_exchange (F : Fin 4 → Flag K m) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    edgeCoordinate ![F 0, F 3, F 2, F 1] a = (edgeCoordinate F a)⁻¹ := by
  simp only [edgeCoordinate, edgeXRatio]
  set x := fun i => flagFrame (F i) with hx
  have hF : (fun i => flagFrame (![F 0, F 3, F 2, F 1] i)) = ![x 0, x 3, x 2, x 1] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨h₁, h₂⟩ := wedgeMinor_exchange_ends x (a := a) (c := m - a - 1) (by omega)
  obtain ⟨h₃, h₄⟩ := wedgeMinor_exchange_ends x (a := a - 1) (c := m - a) (by omega)
  have key : ∀ s t b c d e : K, s * t ≠ 0 →
      s * b * (t * c) / (t * d * (s * e)) = c * b / (e * d) := fun s t b c d e h => by
    rw [show s * b * (t * c) = s * t * (c * b) by ring,
      show t * d * (s * e) = s * t * (e * d) by ring, mul_div_mul_left _ _ h]
  rw [hF, h₁, h₂, h₃, h₄, inv_div]
  exact key _ _ _ _ _ _ (by simp)

/-- The edge function read from the other side of a mirror. -/
theorem edgeCoordinate_reverse (F : Fin 4 → Flag K m) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    edgeCoordinate ![F 2, F 1, F 0, F 3] (m - a) = (edgeCoordinate F a)⁻¹ :=
  (edgeCoordinate_shift ![F 0, F 3, F 2, F 1] ha ham).trans (edgeCoordinate_exchange F ha ham)

end Flags

/-! ### The vertices of the two `m`-triangulations -/

section Vertices

variable {F E : Type*} {m : ℕ}

/-- The vertex of the `m`-triangulation of a face with the weights of two corners exchanged. -/
def flipVertex (p : TriangleVertex m) : TriangleVertex m :=
  ⟨p.z, p.y, p.x, by have := p.valid; omega⟩

/-- The weights of the flipped vertex. -/
theorem faceWeight_flipVertex (p : TriangleVertex m) (i : Fin 3) :
    faceWeight (flipVertex p) i = faceWeight p (Equiv.swap 0 1 i) := by
  fin_cases i <;> rfl

/-- The corner opposite to a side, in the two orders. -/
theorem swap_neg_add_two : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 2) = k + 2 := by decide

/-- The start of a side in one order is its end in the other. -/
theorem swap_neg : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k) = k + 1 := by decide

/-- The end of a side in one order is its start in the other. -/
theorem swap_neg_add_one : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 1) = k := by decide

variable {side side' : F → Fin 3 → E}

/-- Vertices that are glued stay so when the sides are read in the opposite order. -/
theorem vertexGlued_flip (h : ∀ f k, side' f k = side f (-k)) {a b : F × TriangleVertex m}
    (hab : VertexGlued side' m a b) :
    VertexGlued side m (a.1, flipVertex a.2) (b.1, flipVertex b.2) := by
  obtain ⟨k, l, hne, hs, ha, hb, h1, h2⟩ := hab
  refine ⟨-k, -l, fun e => hne ?_, by rw [← h, ← h, hs], ?_, ?_, ?_, ?_⟩
  · simpa using e
  · rw [faceWeight_flipVertex, swap_neg_add_two, ha]
  · rw [faceWeight_flipVertex, swap_neg_add_two, hb]
  · rw [faceWeight_flipVertex, faceWeight_flipVertex, swap_neg, swap_neg_add_one, h2]
  · rw [faceWeight_flipVertex, faceWeight_flipVertex, swap_neg, swap_neg_add_one, h1]

/-- Reading the sides in the opposite order is symmetric. -/
theorem side_eq_neg (h : ∀ f k, side' f k = side f (-k)) (f : F) (k : Fin 3) :
    side f k = side' f (-k) := by
  rw [h, neg_neg]

/-- The vertices of the `m`-triangulations of a triangulated surface and of its mirror image. -/
def mirrorQuot (h : ∀ f k, side' f k = side f (-k)) :
    Quot (VertexGlued side' m) ≃ Quot (VertexGlued side m) where
  toFun := Quot.map (fun a => (a.1, flipVertex a.2)) fun _ _ => vertexGlued_flip h
  invFun := Quot.map (fun a => (a.1, flipVertex a.2)) fun _ _ => vertexGlued_flip (side_eq_neg h)
  left_inv := by rintro ⟨a⟩; rfl
  right_inv := by rintro ⟨a⟩; rfl

/-- A vertex is inner if its mirror image is. -/
theorem inner_of_mirrorQuot (h : ∀ f k, side' f k = side f (-k))
    {v : Quot (VertexGlued side' m)} (hv : ∀ a, Quot.mk _ a = mirrorQuot h v → ∀ k : Fin 3,
      faceWeight a.2 (k + 2) = 0 → ∃ q : F × Fin 3, q ≠ (a.1, k) ∧ side q.1 q.2 = side a.1 k) :
    ∀ a, Quot.mk _ a = v → ∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 →
      ∃ q : F × Fin 3, q ≠ (a.1, k) ∧ side' q.1 q.2 = side' a.1 k := by
  rintro a rfl k hk
  obtain ⟨q, hq, hs⟩ := hv (a.1, flipVertex a.2) rfl (-k)
    (by rw [faceWeight_flipVertex, swap_neg_add_two, hk])
  refine ⟨(q.1, -q.2), fun e => hq ?_, by rw [h, h, neg_neg, hs]⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  exact Prod.ext e₁ (neg_eq_iff_eq_neg.1 e₂)

/-- **The inner vertices** of the `m`-triangulations of a triangulated surface and of its mirror
image. -/
def mirrorVertex (h : ∀ f k, side' f k = side f (-k)) :
    InnerVertex side' m ≃ InnerVertex side m :=
  (mirrorQuot h).subtypeEquiv fun v => ⟨fun hv => inner_of_mirrorQuot (side_eq_neg h)
    (v := mirrorQuot h v) (by rwa [show mirrorQuot (side_eq_neg h) (mirrorQuot h v) = v from
      (mirrorQuot h).symm_apply_apply v]), inner_of_mirrorQuot h⟩

/-- The mirror image of the mirror image of a vertex. -/
theorem mirrorVertex_mirrorVertex (h : ∀ f k, side' f k = side f (-k)) (v : InnerVertex side m) :
    mirrorVertex h (mirrorVertex (side_eq_neg h) v) = v :=
  (mirrorVertex h).apply_symm_apply v

/-- The faces at which a vertex and its mirror image lie. -/
theorem mirrorVertex_eq (h : ∀ f k, side' f k = side f (-k)) {v : InnerVertex side' m} {f : F}
    {p : TriangleVertex m} (hv : v.1 = Quot.mk _ (f, p)) :
    (mirrorVertex h v).1 = Quot.mk _ (f, flipVertex p) :=
  congrArg (mirrorQuot h) hv

end Vertices

/-! ### The coordinates -/

section Coordinates

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L : FramedLocalSystem K m P}

/-- The reflection of the triangle exchanges the neighbourhoods of two corners. -/
theorem tendsto_mirror_corner (i : Fin 3) :
    Tendsto mirror (comap Subtype.val (𝓝 (Pi.single (Equiv.swap 0 1 i) 1 : Fin 3 → ℝ)))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) := by
  refine tendsto_comap_iff.2 ?_
  have hc : Continuous fun x : Fin 3 → ℝ => fun j => x (Equiv.swap 0 1 j) := by fun_prop
  have h := (hc.tendsto (Pi.single (Equiv.swap 0 1 i) 1)).comp
    (tendsto_comap (f := (Subtype.val : idealTriangle → Fin 3 → ℝ)))
  have e : (fun j => (Pi.single (Equiv.swap 0 1 i) 1 : Fin 3 → ℝ) (Equiv.swap 0 1 j)) =
      Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  rw [e] at h
  exact h

/-- The transport along a segment of a face read through the reflection. -/
theorem transport_mirrored (f : F) (y z : idealTriangle) :
    transport L.localSystem ((trianglePath z y).map (T.mirrored.faceC f).continuous) =
      transport L.localSystem ((trianglePath (mirror z) (mirror y)).map (T.faceC f).continuous) :=
  congrArg (transport L.localSystem) (Path.ext (funext fun t => congrArg (T.faceMap f)
    (Subtype.ext (funext fun i => by simp [trianglePath]))))

/-- **The flags at the corners** of a face and of the face read clockwise. -/
theorem isCornerFlag_mirrored_iff {f : F} {i : Fin 3} {y : idealTriangle} {G : Flag K m} :
    IsCornerFlag T.mirrored L f i y G ↔
      IsCornerFlag T L f (Equiv.swap 0 1 i) (mirror y) G := by
  constructor
  · rintro ⟨p, hp, hG⟩
    refine ⟨p, ?_, ((tendsto_mirror_corner i).eventually hG).mono fun z hz => ?_⟩
    · simpa [Function.comp_def] using hp.comp (tendsto_mirror_corner i)
    · rw [transport_mirrored, IdealTriangulation.mirrored_faceMap, mirror_mirror] at hz
      exact hz
  · rintro ⟨p, hp, hG⟩
    have ht := tendsto_mirror_corner (Equiv.swap 0 1 i)
    rw [Equiv.swap_apply_self] at ht
    refine ⟨p, hp.comp ht, (ht.eventually hG).mono fun z hz => ?_⟩
    rw [transport_mirrored]
    exact hz

/-- The reflection takes the midpoint of a side to that of its image. -/
theorem mirror_triangleMid (k : Fin 3) : mirror (triangleMid k) = triangleMid (-k) := by
  have e : ∀ k i : Fin 3, (triangleMid k : Fin 3 → ℝ) i = if i = k + 2 then 0 else 1 / 2 :=
    fun k i => by
      have h : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
      simp only [triangleMid, sideAt, one_div, h]
      split_ifs <;> simp_all
  have h : ∀ k i : Fin 3, Equiv.swap 0 1 i = k + 2 ↔ i = -k + 2 := by decide
  exact Subtype.ext (funext fun i => by rw [mirror_apply, e, e]; simp only [h])

/-- Three flags stay generic when two of them are exchanged. -/
theorem isGenericTriple_exchange {G : Fin 3 → Flag K m} (h : IsGenericTriple G) :
    IsGenericTriple fun i => G (Equiv.swap 0 1 i) := fun a ha => by
  have e := wedgeMinor_exchange (fun i => flagFrame (G i)) fun i => a (Equiv.swap 0 1 i)
  simp only [Equiv.swap_apply_self] at e
  rw [e]
  exact mul_ne_zero (by simp) (h _ ((Equiv.sum_comp (Equiv.swap 0 1) a).trans ha))

/-- The coordinates are inverted in a triangulation whose corners are read clockwise. -/
theorem hasInnerCoordinates_of_mirror (hs : ∀ f k, T'.side f k = T.side f (-k))
    (hc : ∀ f i y G, IsCornerFlag T L f (Equiv.swap 0 1 i) (mirror y) G →
      IsCornerFlag T' L f i y G)
    {x : InnerVertex T.side m → K} (h : HasInnerCoordinates T L x) :
    HasInnerCoordinates T' L fun v => (x (mirrorVertex hs v))⁻¹ := by
  refine ⟨fun f => ?_, fun f g k l hkl hne => ?_⟩
  · obtain ⟨G, hG, hgen, hx⟩ := h.1 f
    refine ⟨fun i => G (Equiv.swap 0 1 i), fun i => hc _ _ _ _ (hG _),
      isGenericTriple_exchange hgen, fun v p hv hp => ?_⟩
    have hp' : ∀ i, faceWeight (flipVertex p) i ≠ 0 := fun i => by
      rw [faceWeight_flipVertex]
      exact hp _
    show (x (mirrorVertex hs v))⁻¹ = _
    rw [hx _ _ (mirrorVertex_eq hs hv) hp', ← vertexCoordinate_exchange G (hp' 0) (hp' 1)]
    congr 1
    funext i
    rw [faceWeight_flipVertex, Equiv.swap_apply_self]
  · obtain ⟨G, h0, h1, h2, h3, hx⟩ := h.2 f g (-k) (-l) (by rw [← hs, ← hs, hkl]) fun e =>
      hne (by simpa using e)
    have e1 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 k = -k + 1 := by decide
    have e2 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (k + 1) = -k := by decide
    have e3 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (k + 2) = -k + 2 := by decide
    refine ⟨![G 2, G 1, G 0, G 3], hc _ _ _ _ ?_, hc _ _ _ _ ?_, hc _ _ _ _ ?_, hc _ _ _ _ ?_,
      fun v p hv hp => ?_⟩
    · rw [e1, mirror_triangleMid]
      exact h2
    · rw [e3, mirror_triangleMid]
      exact h1
    · rw [e2, mirror_triangleMid]
      exact h0
    · rw [e3, mirror_triangleMid]
      exact h3
    · have hsum := sum_faceWeight p k
      have hk := faceWeight_lt p k
      have hk1 := faceWeight_lt p (k + 1)
      show (x (mirrorVertex hs v))⁻¹ = _
      rw [hx _ _ (mirrorVertex_eq hs hv) (by rw [faceWeight_flipVertex, swap_neg_add_two, hp]),
        faceWeight_flipVertex, swap_neg, ← edgeCoordinate_reverse G (by omega) hk1]
      congr 1
      omega

/-- **The opposite orientation gives the inverse coordinates.** -/
theorem hasInnerCoordinates_mirrored_iff {x : InnerVertex T.side m → K} :
    HasInnerCoordinates T.mirrored L
        (fun v => (x (mirrorVertex (side' := T.mirrored.side) T.mirrored_side v))⁻¹) ↔
      HasInnerCoordinates T L x := by
  refine ⟨fun h => ?_, hasInnerCoordinates_of_mirror T.mirrored_side fun f i y G =>
    isCornerFlag_mirrored_iff.2⟩
  have h' := hasInnerCoordinates_of_mirror (T' := T)
    (side_eq_neg T.mirrored_side) (fun f i y G hG => ?_) h
  · simpa only [mirrorVertex_mirrorVertex, inv_inv] using h'
  · simpa using isCornerFlag_mirrored_iff.1 hG

end Coordinates

end ComplementaryLemmas.SpecialAtlas
