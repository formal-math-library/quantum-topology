/-
The triangulation under a lifted triangulation is determined up to a homeomorphism which lifts
to the covering space and respects the cusps.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FareySet.DualTree
import Canon.Lemmas.FareySet.FlipLift
import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.FareySet.LiftedCusp
import Canon.Lemmas.FareySet.SurfaceUnique

/-!
# Rigidity of the triangulation under a lifted triangulation

Let `label` give an index to some pairs of points of a cyclically ordered set `C` on which a
group `G` acts, with the laws of an ideal triangulation.  Let `p : E → S` be the quotient
covering map of an action of `G` on a simply connected space `E`, with a filter `cusp c` on `E`
for every `c` in `C` (the filters of different points are disjoint and
`g • cusp c = cusp (g • c)`), and let `label` be the lift of an ideal triangulation `T₀` of `S`:
a map `π` of corners with the four properties of a lift, and for every corner `(v, x, y)` a
continuous lift of the face under it which tends to `cusp v`, `cusp x`, `cusp y` at its three
vertices.  Let `p' : E' → S'`, `cusp'`, `T₀'`, `π'` be a second such datum for the same `label`.

Then there are homeomorphisms `Φ : S ≃ₜ S'` and `Φ' : E ≃ₜ E'` with `p' ∘ Φ' = Φ ∘ p`, such that
`Φ'` commutes with the action of `G`, `Φ` maps every edge of `T₀` onto the edge of `T₀'` with the
same index and the face under a corner onto the face under the same corner, and `Φ'` maps the
lift of a face of `T₀` with the cusps `v`, `x`, `y` to a map which tends to `cusp' v`, `cusp' x`,
`cusp' y` at the same vertices.

For one covering space (`S' = S`, `p' = p`, `cusp' = cusp`) this says how far the labelling
determines the triangulation of `S`: up to a homeomorphism of `S` with a lift to the covering
space which commutes with the deck transformations and respects the cusps of the lifted faces.

## Main statements

* `FareySet.exists_equiv_rotation_of_corner_maps`: two maps of corners of one labelling differ
  by a bijection of the faces and a rotation of each face.
* `FareySet.exists_homeomorph_faceMap_of_corner_maps`: the homeomorphism between the two
  triangulated spaces, on the characteristic maps of the faces.
* `FareySet.exists_homeomorph_lift_faceMap_of_corner_maps`,
  `FareySet.exists_homeomorph_lift_of_corner_maps`: the rigidity statement above, with and
  without the description of the homeomorphism on the faces.
-/

open Surface Filter Topology

namespace FareySet

open IdealTriangulation

variable {G : Type*} [Group G] {C : Type*} [MulAction G C] [CircularOrder C] [IsFareyAction G C]
  {ι : Type*} {label : Sym2 C → Option ι}

/-- **Two maps of corners differ by a bijection of the faces and rotations.**  Let `π` and `π'`
map the corners of a labelling onto the corners of two families of triangles with sides labelled
by `side` and `side'`, each with the four properties of a lift.  Then there are a bijection `φ`
of the triangles and a rotation `r f` of each triangle such that a corner over the vertex `k` of
`f` lies over the vertex `k + r f` of `φ f`, and the side `k + r f` of `φ f` has the index of the
side `k` of `f`. -/
theorem exists_equiv_rotation_of_corner_maps {n n' : ℕ} {side : Fin n → Fin 3 → ι}
    {side' : Fin n' → Fin 3 → ι} (π : C × C × C → Fin n × Fin 3)
    (π' : C × C × C → Fin n' × Fin 3)
    (h1 : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h1' : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (side' (π' (v, x, y)).1 (π' (v, x, y)).2))
    (h2' : ∀ v x y : C, IsCorner label v x y →
      π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1))
    (h3' : ∀ c : Fin n' × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π' (v, x, y) = c)
    (h4' : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) :
    ∃ (φ : Fin n ≃ Fin n') (r : Fin n → Fin 3),
      (∀ v x y : C, IsCorner label v x y →
        π' (v, x, y) = (φ (π (v, x, y)).1, (π (v, x, y)).2 + r (π (v, x, y)).1)) ∧
      ∀ f k, side' (φ f) (k + r f) = side f k := by
  obtain ⟨c0, hc0, hat, -, -⟩ := exists_section_of_corner_map (G := G) π h1 h2 h3 h4
  -- the second map on the three corners of a face
  have hat' : ∀ A : C × C × C, IsCorner label A.1 A.2.1 A.2.2 → ∀ k,
      π' (cornerAt A k) = ((π' A).1, (π' A).2 + k) := by
    intro A hA
    have step : ∀ k, π' (cornerAt A k) = ((π' A).1, (π' A).2 + k) →
        π' (cornerAt A (k + 1)) = ((π' A).1, (π' A).2 + (k + 1)) := by
      intro k hk
      have hk' : π' ((cornerAt A k).1, (cornerAt A k).2.1, (cornerAt A k).2.2) =
          ((π' A).1, (π' A).2 + k) := hk
      rw [cornerAt_add_one, h2' _ _ _ (isCorner_cornerAt hA k), hk', add_assoc]
    have a0 : π' (cornerAt A 0) = ((π' A).1, (π' A).2 + 0) := by rw [cornerAt_zero, add_zero]
    have a1 : π' (cornerAt A 1) = ((π' A).1, (π' A).2 + 1) := step 0 a0
    have a2 : π' (cornerAt A 2) = ((π' A).1, (π' A).2 + 2) := step 1 a1
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
  let φ₀ : Fin n → Fin n' := fun f => (π' (c0 f)).1
  let r : Fin n → Fin 3 := fun f => (π' (c0 f)).2
  have hπ' : ∀ v x y : C, IsCorner label v x y →
      π' (v, x, y) = (φ₀ (π (v, x, y)).1, (π (v, x, y)).2 + r (π (v, x, y)).1) := by
    intro v x y h
    have hcor := isCorner_cornerAt (hc0 (π (v, x, y)).1) (π (v, x, y)).2
    obtain ⟨g, hg⟩ := (h4 _ _ _ v x y hcor h).1 (hat _ _)
    have e1 : π' (v, x, y) = π' (cornerAt (c0 (π (v, x, y)).1) (π (v, x, y)).2) :=
      ((h4' _ _ _ v x y hcor h).2 ⟨g, hg⟩).symm
    rw [e1, hat' _ (hc0 _), add_comm]
  have hπ0 : ∀ f k, π' (cornerAt (c0 f) k) = (φ₀ f, k + r f) := by
    intro f k
    rw [hat' _ (hc0 f), add_comm]
  have hφside : ∀ f k, side' (φ₀ f) (k + r f) = side f k := by
    intro f k
    have hcor := isCorner_cornerAt (hc0 f) k
    have a := h1 _ _ _ hcor
    have a' := h1' _ _ _ hcor
    rw [show π ((cornerAt (c0 f) k).1, (cornerAt (c0 f) k).2.1, (cornerAt (c0 f) k).2.2) =
      (f, k) from hat f k] at a
    rw [show π' ((cornerAt (c0 f) k).1, (cornerAt (c0 f) k).2.1, (cornerAt (c0 f) k).2.2) =
      (φ₀ f, k + r f) from hπ0 f k] at a'
    exact Option.some_injective _ (a'.symm.trans a)
  have hinj : Function.Injective φ₀ := by
    intro f f' hff
    have hA := isCorner_cornerAt (hc0 f) 0
    have hB := isCorner_cornerAt (hc0 f') (r f - r f')
    have e : π' (cornerAt (c0 f) 0) = π' (cornerAt (c0 f') (r f - r f')) := by
      rw [hπ0, hπ0, zero_add, sub_add_cancel, hff]
    obtain ⟨g, hg⟩ := (h4' _ _ _ _ _ _ hA hB).1 e
    have e2 : π (cornerAt (c0 f) 0) = π (cornerAt (c0 f') (r f - r f')) :=
      (h4 _ _ _ _ _ _ hA hB).2 ⟨g, hg⟩
    rw [hat, hat] at e2
    exact (Prod.mk.inj e2).1
  have hsurj : Function.Surjective φ₀ := by
    intro f'
    obtain ⟨v, x, y, h, hc⟩ := h3' (f', 0)
    refine ⟨(π (v, x, y)).1, ?_⟩
    have := hπ' v x y h
    rw [hc] at this
    exact (Prod.mk.inj this).1.symm
  exact ⟨Equiv.ofBijective φ₀ ⟨hinj, hsurj⟩, r, hπ', hφside⟩

/-- **The homeomorphism between two triangulated spaces under one labelling.**  Let `T₀` on `S`,
through the map `π` of corners, and `T₀'` on `S'`, through `π'`, be two triangulated spaces of
which the same labelling is the lift.  Then there are a bijection `φ` of the faces, a rotation
`r f` of each face and a homeomorphism `Φ` from `S` onto `S'` such that a corner over the vertex
`k` of `f` lies over the vertex `k + r f` of `φ f`, the side `k + r f` of `φ f` has the index of
the side `k` of `f`, and `Φ` maps the point `z` of the face `f` to the point of the face `φ f`
obtained from `z` by the rotation. -/
theorem exists_homeomorph_faceMap_of_corner_maps {S S' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] {n n' : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (T₀' : Surface.IdealTriangulation S' (Fin n') ι) (π : C × C × C → Fin n × Fin 3)
    (π' : C × C × C → Fin n' × Fin 3)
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
    ∃ (φ : Fin n ≃ Fin n') (r : Fin n → Fin 3) (Φ : S ≃ₜ S'),
      (∀ v x y : C, IsCorner label v x y →
        π' (v, x, y) = (φ (π (v, x, y)).1, (π (v, x, y)).2 + r (π (v, x, y)).1)) ∧
      (∀ f k, T₀'.side (φ f) (k + r f) = T₀.side f k) ∧
      ∀ (f : Fin n) (z : idealTriangle),
        Φ (T₀.faceMap f z) = T₀'.faceMap (φ f) (rotateTriangle (r f) z) := by
  obtain ⟨φ, r, hπ', hφside⟩ := exists_equiv_rotation_of_corner_maps π π' h1 h2 h3 h4 h1' h2' h3'
    h4'
  refine ⟨φ, r, T₀.toHomeomorph.symm.trans
    ((IdealRealization.rotateHomeomorph φ r hφside).trans T₀'.toHomeomorph), hπ', hφside,
    fun f z => ?_⟩
  change T₀'.toHomeomorph (IdealRealization.rotateHomeomorph φ r hφside
    (T₀.toHomeomorph.symm (T₀.toHomeomorph (IdealRealization.mk T₀.side f z)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The rotation of the ideal triangle by `r` carries the neighbourhoods of the vertex `j` to
the neighbourhoods of the vertex `j + r`. -/
theorem tendsto_rotateTriangle (r j j' : Fin 3) (h : j' = j + r) :
    Tendsto (rotateTriangle r) (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ)))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j') (𝓝 (1 : ℝ))) := by
  subst h
  refine tendsto_comap_iff.2 ?_
  have e : (fun z : idealTriangle => (z : Fin 3 → ℝ) (j + r)) ∘ rotateTriangle r =
      fun z : idealTriangle => (z : Fin 3 → ℝ) j := by
    funext z
    simp only [Function.comp_apply, rotateTriangle_apply, add_sub_cancel_right]
  rw [e]
  exact tendsto_comap

/-! ### A family of lifts of the faces, one for every corner

Let `q : X → Y` be a quotient covering map for an action of `G`, with filters `csp c` as above,
and let `Λ v x y` be, for every corner `(v, x, y)` over the vertex `k` of the face `f`, a
continuous lift through `q` of a map `ψ f` of the ideal triangle which tends to `csp v`, `csp x`,
`csp y` at the vertices `k`, `k + 1`, `k + 2`.  Such a family is determined by the corners: the
three corners of a lifted face have the same lift, the lift of a translate is the translate of
the lift, and the lifts of two lifted faces with a common side agree along it. -/

section Lifts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] {q : X → Y}
  {csp : C → Filter X} {n : ℕ} {side : Fin n → Fin 3 → ι} {π : C × C × C → Fin n × Fin 3}
  {ψ : Fin n → idealTriangle → Y} {Λ : C → C → C → idealTriangle → X}
  (hq : IsQuotientCoveringMap q G)
  (hdis : ∀ c d : C, c ≠ d → Disjoint (csp c) (csp d))
  (hsmul : ∀ (g : G) (c : C), map (fun e : X => g • e) (csp c) = csp (g • c))
  (hΛ : ∀ v x y : C, IsCorner label v x y → Continuous (Λ v x y) ∧
    (∀ z, q (Λ v x y z) = ψ (π (v, x, y)).1 z) ∧
    Tendsto (Λ v x y)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ))) (csp v) ∧
    Tendsto (Λ v x y)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 (1 : ℝ)))
      (csp x) ∧
    Tendsto (Λ v x y)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 (1 : ℝ)))
      (csp y))

include hq hdis hsmul hΛ

/-- The lift at the next corner of a lifted face is the lift at the corner. -/
theorem lift_next_eq
    (h2 : ∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    {v x y : C} (h : IsCorner label v x y) : Λ x y v = Λ v x y := by
  obtain ⟨c1, p1, t1, t2, -⟩ := hΛ v x y h
  obtain ⟨c2, p2, s1, -, s3⟩ := hΛ x y v (isCorner_next h)
  rw [h2 v x y h] at p2 s1 s3
  have e : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have s3' : Tendsto (Λ x y v)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ))) (csp v) := by
    have := s3
    rwa [show ((π (v, x, y)).1, (π (v, x, y)).2 + 1).2 + 2 = (π (v, x, y)).2 from e _] at this
  exact lift_eq_of_tendsto_cusp hq hdis hsmul IsFareyAction.eq_one_of_smul_eq c2 c1
    (fun z => by rw [p2, p1]) (fun e' => sbtw_irrefl_left (e' ▸ h.1)) s3' t1 s1 t2

/-- The lift at a translate of a corner is the translate of the lift at the corner. -/
theorem lift_smul_eq
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (g : G) {v x y : C} (h : IsCorner label v x y) (z : idealTriangle) :
    Λ (g • v) (g • x) (g • y) z = g • Λ v x y z := by
  have hg : IsCorner label (g • v) (g • x) (g • y) := isCorner_smul label_smul g h
  obtain ⟨c1, p1, t1, t2, -⟩ := hΛ v x y h
  obtain ⟨c2, p2, s1, s2, -⟩ := hΛ _ _ _ hg
  have e : π (g • v, g • x, g • y) = π (v, x, y) := ((h4 v x y _ _ _ h hg).2 ⟨g, rfl⟩).symm
  rw [e] at p2 s1 s2
  have hcs := hq.toContinuousConstSMul
  have hmap : ∀ {l : Filter idealTriangle} {c : C}, Tendsto (Λ v x y) l (csp c) →
      Tendsto (fun w => g • Λ v x y w) l (csp (g • c)) := by
    intro l c ht
    rw [← hsmul]
    exact tendsto_map.comp ht
  exact congrFun (lift_eq_of_tendsto_cusp hq hdis hsmul IsFareyAction.eq_one_of_smul_eq
    (L' := fun w => g • Λ v x y w) c2 (c1.const_smul g)
    (fun w => by rw [p2, hq.map_smul, p1])
    (fun e' => sbtw_irrefl_left (e' ▸ hg.1)) s1 (hmap t1) s2 (hmap t2)) z

/-- The lifts at two corners `(P, P', z)` and `(P', P, z')`, whose faces have the side `P P'` in
common, take the same value at the points of that side which are glued in the quotient. -/
theorem lift_adjacent_eq
    (h1 : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2))
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (hψ : ∀ (f f' : Fin n) (k k' : Fin 3) (a b : idealTriangle), (f, k) ≠ (f', k') →
      side f k = side f' k' → (a : Fin 3 → ℝ) (k + 2) = 0 → (b : Fin 3 → ℝ) (k' + 2) = 0 →
      (b : Fin 3 → ℝ) k' = (a : Fin 3 → ℝ) (k + 1) →
      (b : Fin 3 → ℝ) (k' + 1) = (a : Fin 3 → ℝ) k → ψ f a = ψ f' b)
    {P P' z z' : C} (hA : IsCorner label P P' z) (hB : IsCorner label P' P z') :
    ∀ a b : idealTriangle, (a : Fin 3 → ℝ) ((π (P, P', z)).2 + 2) = 0 →
      (b : Fin 3 → ℝ) ((π (P', P, z')).2 + 2) = 0 →
      (b : Fin 3 → ℝ) (π (P', P, z')).2 = (a : Fin 3 → ℝ) ((π (P, P', z)).2 + 1) →
      (b : Fin 3 → ℝ) ((π (P', P, z')).2 + 1) = (a : Fin 3 → ℝ) (π (P, P', z)).2 →
      Λ P P' z a = Λ P' P z' b := by
  obtain ⟨c1, p1, t1, t2, -⟩ := hΛ _ _ _ hA
  obtain ⟨c2, p2, s1, s2, -⟩ := hΛ _ _ _ hB
  have hPP' : P ≠ P' := fun e => sbtw_irrefl_left (e ▸ hA.1)
  have hne : π (P, P', z) ≠ π (P', P, z') := by
    intro e
    obtain ⟨g, hg⟩ := (h4 _ _ _ _ _ _ hA hB).1 e
    exact hPP' (eq_of_smul_eq_of_smul_eq (congrArg Prod.fst hg)
      (congrArg (fun t : C × C × C => t.2.1) hg))
  have hside : side (π (P, P', z)).1 (π (P, P', z)).2 =
      side (π (P', P, z')).1 (π (P', P, z')).2 := by
    have a := h1 _ _ _ hA
    have b := h1 _ _ _ hB
    rw [Sym2.eq_swap] at b
    exact Option.some_injective _ (a.symm.trans b)
  exact lift_eq_of_glued hq hdis hsmul IsFareyAction.eq_one_of_smul_eq c1 c2
    (fun a b ha hb e1 e2 => by
      rw [p1, p2]
      exact hψ _ _ _ _ a b hne hside ha hb e1 e2) hPP' t1 t2 s1 s2

end Lifts

/-- **The triangulation under a labelling is determined up to a homeomorphism which lifts to
the covering space and respects the cusps, with the homeomorphism given on the faces.**  In the
setting of `FareySet.exists_homeomorph_lift_of_corner_maps` below, the homeomorphisms
`Φ : S ≃ₜ S'` and `Φ' : E ≃ₜ E'` come with a bijection `φ` of the faces and a rotation `r f` of
each face such that a corner over the vertex `k` of `f` lies over the vertex `k + r f` of
`φ f`, the side `k + r f` of `φ f` has the index of the side `k` of `f`, and `Φ` maps the point
`z` of the face `f` to the point of the face `φ f` obtained from `z` by the rotation. -/
theorem exists_homeomorph_lift_faceMap_of_corner_maps {S S' E E' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] [TopologicalSpace E] [TopologicalSpace E'] [SimplyConnectedSpace E]
    [SimplyConnectedSpace E'] [MulAction G E] [MulAction G E'] {p : E → S} {p' : E' → S'}
    {cusp : C → Filter E} {cusp' : C → Filter E'}
    (hp : IsQuotientCoveringMap p G)
    (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hsmul : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c))
    (hp' : IsQuotientCoveringMap p' G)
    (hdis' : ∀ c d : C, c ≠ d → Disjoint (cusp' c) (cusp' d))
    (hsmul' : ∀ (g : G) (c : C), map (fun e : E' => g • e) (cusp' c) = cusp' (g • c))
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    {n n' : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (T₀' : Surface.IdealTriangulation S' (Fin n') ι) (π : C × C × C → Fin n × Fin 3)
    (π' : C × C × C → Fin n' × Fin 3)
    (h1 : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h5 : ∀ v x y : C, IsCorner label v x y → ∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ)))
        (cusp v) ∧
      Tendsto L
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 (1 : ℝ)))
        (cusp x) ∧
      Tendsto L
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 (1 : ℝ)))
        (cusp y))
    (h1' : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀'.side (π' (v, x, y)).1 (π' (v, x, y)).2))
    (h2' : ∀ v x y : C, IsCorner label v x y →
      π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1))
    (h3' : ∀ c : Fin n' × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π' (v, x, y) = c)
    (h4' : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h5' : ∀ v x y : C, IsCorner label v x y → ∃ L : idealTriangle → E', Continuous L ∧
      (∀ z, p' (L z) = T₀'.faceMap (π' (v, x, y)).1 z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π' (v, x, y)).2) (𝓝 (1 : ℝ)))
        (cusp' v) ∧
      Tendsto L
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π' (v, x, y)).2 + 1)) (𝓝 (1 : ℝ)))
        (cusp' x) ∧
      Tendsto L
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π' (v, x, y)).2 + 2)) (𝓝 (1 : ℝ)))
        (cusp' y)) :
    ∃ (φ : Fin n ≃ Fin n') (r : Fin n → Fin 3) (Φ : S ≃ₜ S') (Φ' : E ≃ₜ E'),
      (∀ v x y : C, IsCorner label v x y →
        π' (v, x, y) = (φ (π (v, x, y)).1, (π (v, x, y)).2 + r (π (v, x, y)).1)) ∧
      (∀ f k, T₀'.side (φ f) (k + r f) = T₀.side f k) ∧
      (∀ (f : Fin n) (z : idealTriangle),
        Φ (T₀.faceMap f z) = T₀'.faceMap (φ f) (rotateTriangle (r f) z)) ∧
      (∀ e, p' (Φ' e) = Φ (p e)) ∧ (∀ (g : G) (e : E), Φ' (g • e) = g • Φ' e) ∧
      (∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i) ∧
      ∀ v x y : C, IsCorner label v x y →
        Φ '' T₀.faceSet (π (v, x, y)).1 = T₀'.faceSet (π' (v, x, y)).1 ∧
        ∀ L : idealTriangle → E, Continuous L → (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) →
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ)))
            (cusp v) →
          Tendsto L
            (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 (1 : ℝ)))
            (cusp x) →
          Tendsto (fun z => Φ' (L z))
              (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ)))
              (cusp' v) ∧
            Tendsto (fun z => Φ' (L z))
              (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1))
                (𝓝 (1 : ℝ))) (cusp' x) ∧
            Tendsto (fun z => Φ' (L z))
              (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2))
                (𝓝 (1 : ℝ))) (cusp' y) := by
  obtain ⟨φ, r, Φ, hπ', hφside, hΦ⟩ := exists_homeomorph_faceMap_of_corner_maps T₀ T₀' π π' h1 h2
    h3 h4 h1' h2' h3' h4'
  -- the covering spaces are locally path-connected
  have : LocallyPathConnectedSpace (IdealRealization T₀.side) :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot (SideGlued T₀.side)))
  have : LocallyPathConnectedSpace (IdealRealization T₀'.side) :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot (SideGlued T₀'.side)))
  have : LocallyPathConnectedSpace S := T₀.toHomeomorph.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace S' := T₀'.toHomeomorph.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := hp.isCoveringMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E' := hp'.isCoveringMap.locallyPathConnectedSpace
  have hcov' := hp'.isCoveringMap
  -- the lifts of the faces of `T₀`, and the lifts of their images by `Φ`
  have hE : Nonempty E := inferInstance
  have hE' : Nonempty E' := inferInstance
  choose! L hL using h5
  choose! L' hL' using h5'
  let M : C → C → C → idealTriangle → E' := fun v x y z =>
    L' v x y (rotateTriangle (r (π (v, x, y)).1) z)
  have hM : ∀ v x y : C, IsCorner label v x y → Continuous (M v x y) ∧
      (∀ z, p' (M v x y z) = Φ (T₀.faceMap (π (v, x, y)).1 z)) ∧
      Tendsto (M v x y)
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ)))
        (cusp' v) ∧
      Tendsto (M v x y)
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 (1 : ℝ)))
        (cusp' x) ∧
      Tendsto (M v x y)
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 (1 : ℝ)))
        (cusp' y) := by
    intro v x y h
    obtain ⟨c1, p1, t1, t2, t3⟩ := hL' v x y h
    rw [hπ' v x y h] at p1 t1 t2 t3
    refine ⟨c1.comp (rotateTriangle _).continuous, fun z => ?_, ?_, ?_, ?_⟩
    · rw [hΦ]
      exact p1 _
    · exact t1.comp (tendsto_rotateTriangle _ _ _ rfl)
    · exact t2.comp (tendsto_rotateTriangle _ _ _ (add_right_comm _ _ _))
    · exact t3.comp (tendsto_rotateTriangle _ _ _ (add_right_comm _ _ _))
  have hψ : ∀ (f f' : Fin n) (k k' : Fin 3) (a b : idealTriangle), (f, k) ≠ (f', k') →
      T₀.side f k = T₀.side f' k' → (a : Fin 3 → ℝ) (k + 2) = 0 → (b : Fin 3 → ℝ) (k' + 2) = 0 →
      (b : Fin 3 → ℝ) k' = (a : Fin 3 → ℝ) (k + 1) →
      (b : Fin 3 → ℝ) (k' + 1) = (a : Fin 3 → ℝ) k → T₀.faceMap f a = T₀.faceMap f' b :=
    fun f f' k k' a b hne hs ha hb e1 e2 =>
      congrArg T₀.toHomeomorph (Quot.sound ⟨k, k', hne, hs, ha, hb, e1, e2⟩)
  have hψ' : ∀ (f f' : Fin n) (k k' : Fin 3) (a b : idealTriangle), (f, k) ≠ (f', k') →
      T₀.side f k = T₀.side f' k' → (a : Fin 3 → ℝ) (k + 2) = 0 → (b : Fin 3 → ℝ) (k' + 2) = 0 →
      (b : Fin 3 → ℝ) k' = (a : Fin 3 → ℝ) (k + 1) →
      (b : Fin 3 → ℝ) (k' + 1) = (a : Fin 3 → ℝ) k →
      Φ (T₀.faceMap f a) = Φ (T₀.faceMap f' b) :=
    fun f f' k k' a b hne hs ha hb e1 e2 => congrArg Φ (hψ f f' k k' a b hne hs ha hb e1 e2)
  -- the faces of the lifted triangulation, each listed once
  obtain ⟨c0, hc0, -, -, huniq⟩ := exists_section_of_corner_map (G := G) π h1 h2 h3 h4
  let corner : G × Fin n → C × C × C := fun q => q.1 • c0 q.2
  have hc : ∀ q, IsCorner label (corner q).1 (corner q).2.1 (corner q).2.2 := fun q =>
    isCorner_smul label_smul q.1 (hc0 q.2)
  have hinj : ∀ (f g : G × Fin n) (k l : Fin 3),
      cornerAt (corner f) k = cornerAt (corner g) l → f = g := by
    intro f g k l h
    obtain ⟨t, -, ht⟩ := huniq _ _ _ (isCorner_cornerAt (hc f) k)
    have a1 := ht (f.1, f.2, k) rfl
    have a2 := ht (g.1, g.2, l) h.symm
    have a3 : (f.1, f.2, k) = (g.1, g.2, l) := a1.trans a2.symm
    exact Prod.ext (congrArg (fun a : G × Fin n × Fin 3 => a.1) a3)
      (congrArg (fun a : G × Fin n × Fin 3 => a.2.1) a3)
  have hsurj : ∀ v x y : C, IsCorner label v x y →
      ∃ (f : G × Fin n) (k : Fin 3), cornerAt (corner f) k = (v, x, y) := by
    intro v x y h
    obtain ⟨t, ht, -⟩ := huniq v x y h
    exact ⟨(t.1, t.2.1), t.2.2, ht⟩
  -- a base face and the homeomorphism of the covering spaces
  obtain ⟨e⟩ := hE
  obtain ⟨⟨f₀, -⟩, -⟩ := Quot.exists_rep (T₀.toHomeomorph.symm (p e))
  let q₀ : G × Fin n := (1, f₀)
  have h₀ := hc q₀
  have hbase : p (L (corner q₀).1 (corner q₀).2.1 (corner q₀).2.2 IdealRealization.centre) =
      (Φ.symm ∘ p') (M (corner q₀).1 (corner q₀).2.1 (corner q₀).2.2 IdealRealization.centre) := by
    rw [Function.comp_apply, (hM _ _ _ h₀).2.1, Homeomorph.symm_apply_apply, (hL _ _ _ h₀).2.1]
  obtain ⟨Φ', hΦ'p, hΦ'0⟩ := hp.isCoveringMap.exists_homeomorph_of_simplyConnected
    (hcov'.homeomorph_comp Φ.symm) _ _ hbase
  have hΦ' : ∀ e, p' (Φ' e) = Φ (p e) := by
    intro e
    have := congrFun hΦ'p e
    rw [← this]
    exact (Homeomorph.apply_symm_apply _ _).symm
  -- `Φ'` carries the lift of every face to the lift of its image
  let Cl : C × C × C → Prop := fun A => ∀ w, Φ' (L A.1 A.2.1 A.2.2 w) = M A.1 A.2.1 A.2.2 w
  have cl_of_point : ∀ A : C × C × C, IsCorner label A.1 A.2.1 A.2.2 → ∀ a,
      Φ' (L A.1 A.2.1 A.2.2 a) = M A.1 A.2.1 A.2.2 a → Cl A := by
    intro A hA a ha
    have key : (fun w => Φ' (L A.1 A.2.1 A.2.2 w)) = M A.1 A.2.1 A.2.2 := by
      refine hcov'.eq_of_comp_eq (Φ'.continuous.comp (hL _ _ _ hA).1) (hM _ _ _ hA).1
        (funext fun w => ?_) a ha
      rw [Function.comp_apply, Function.comp_apply, hΦ', (hL _ _ _ hA).2.1, (hM _ _ _ hA).2.1]
    exact fun w => congrFun key w
  have cl_next : ∀ A : C × C × C, IsCorner label A.1 A.2.1 A.2.2 → Cl A →
      Cl (A.2.1, A.2.2, A.1) := by
    intro A hA h w
    change Φ' (L A.2.1 A.2.2 A.1 w) = M A.2.1 A.2.2 A.1 w
    rw [lift_next_eq hp hdis hsmul hL h2 hA,
      lift_next_eq (ψ := fun f z => Φ (T₀.faceMap f z)) (Λ := M) hp' hdis' hsmul' hM h2 hA]
    exact h w
  have cl_adj : ∀ P P' z z' : C, IsCorner label P P' z → IsCorner label P' P z' →
      Cl (P', P, z') → Cl (P, P', z) := by
    intro P P' z z' hA hB h
    have hmem : ∀ k : Fin 3, DiagonalExchange.tri k (1 / 2) (1 / 2) 0 ∈ idealTriangle := fun k =>
      DiagonalExchange.tri_mem k (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
        (by norm_num) one_pos
    obtain ⟨a, b, ha2, hb2, e1, e2⟩ : ∃ a b : idealTriangle,
        (a : Fin 3 → ℝ) ((π (P, P', z)).2 + 2) = 0 ∧
        (b : Fin 3 → ℝ) ((π (P', P, z')).2 + 2) = 0 ∧
        (b : Fin 3 → ℝ) (π (P', P, z')).2 = (a : Fin 3 → ℝ) ((π (P, P', z)).2 + 1) ∧
        (b : Fin 3 → ℝ) ((π (P', P, z')).2 + 1) = (a : Fin 3 → ℝ) (π (P, P', z)).2 :=
      ⟨⟨_, hmem (π (P, P', z)).2⟩, ⟨_, hmem (π (P', P, z')).2⟩,
        DiagonalExchange.tri_add_two _ _ _ _, DiagonalExchange.tri_add_two _ _ _ _,
        (DiagonalExchange.tri_self _ _ _ _).trans (DiagonalExchange.tri_add_one _ _ _ _).symm,
        (DiagonalExchange.tri_add_one _ _ _ _).trans (DiagonalExchange.tri_self _ _ _ _).symm⟩
    have eL := lift_adjacent_eq hp hdis hsmul hL h1 h4 hψ hA hB a b ha2 hb2 e1 e2
    have eM := lift_adjacent_eq (ψ := fun f z => Φ (T₀.faceMap f z)) (Λ := M) hp' hdis' hsmul'
      hM h1 h4 hψ' hA hB a b ha2 hb2 e1 e2
    refine cl_of_point (P, P', z) hA a ?_
    change Φ' (L P P' z a) = M P P' z a
    rw [eL, eM]
    exact h b
  have cl_face : ∀ (N : ℕ) (q : G × Fin n), faceRank label corner q₀ q = N →
      ∀ k, Cl (cornerAt (corner q) k) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro q hN
      -- one corner of the face gives the three of them
      have all : ∀ k₀, Cl (cornerAt (corner q) k₀) → ∀ k, Cl (cornerAt (corner q) k) := by
        intro k₀ h0 k
        have step : ∀ j, Cl (cornerAt (corner q) j) → Cl (cornerAt (corner q) (j + 1)) := by
          intro j hj
          rw [cornerAt_add_one]
          exact cl_next _ (isCorner_cornerAt (hc q) j) hj
        rcases Surface.fin_three_cases k₀ k with rfl | rfl | rfl
        · exact h0
        · exact step _ h0
        · have := step _ (step _ h0)
          rwa [add_assoc] at this
      by_cases hq : q = q₀
      · subst hq
        exact all 0 (cl_of_point _ h₀ _ hΦ'0)
      · obtain ⟨g, k, l, hside, hrank⟩ := exists_faceRank_eq_add_one label_eq_none_of_isDiag
          not_crosses finite_crosses exists_crosses hc hinj hsurj hq
        have hg := ih (faceRank label corner q₀ g) (by omega) g rfl l
        have hne : (q, k) ≠ (g, l) := by
          intro e
          have e' : q = g := (Prod.mk.inj e).1
          subst e'
          omega
        obtain ⟨P, P', z, z', eX, eY⟩ :=
          exists_cornerAt_eq_of_cornerSide_eq not_crosses hc hinj hne hside
        have hX := isCorner_cornerAt (hc q) k
        have hY := isCorner_cornerAt (hc g) l
        rw [eX] at hX
        rw [eY] at hY hg
        refine all k ?_
        rw [eX]
        exact cl_adj P P' z z' hX hY hg
  have cl : ∀ v x y : C, IsCorner label v x y → ∀ w, Φ' (L v x y w) = M v x y w := by
    intro v x y h
    obtain ⟨f, k, e⟩ := hsurj v x y h
    have := cl_face _ f rfl k
    rw [e] at this
    exact this
  -- `Φ'` commutes with the deck transformations
  have hcs := hp.toContinuousConstSMul
  have hcs' := hp'.toContinuousConstSMul
  have hequiv : ∀ (g : G) (e : E), Φ' (g • e) = g • Φ' e := by
    intro g
    have key : (fun e => Φ' (g • e)) = fun e => g • Φ' e := by
      refine hcov'.eq_of_comp_eq (Φ'.continuous.comp (continuous_const_smul g))
        (Φ'.continuous.const_smul g) (funext fun e => ?_)
        (L (corner q₀).1 (corner q₀).2.1 (corner q₀).2.2 IdealRealization.centre) ?_
      · rw [Function.comp_apply, Function.comp_apply, hΦ', hp.map_smul, hp'.map_smul, hΦ']
      · rw [← lift_smul_eq hp hdis hsmul hL label_smul h4 g h₀,
          cl _ _ _ (isCorner_smul label_smul g h₀),
          lift_smul_eq (ψ := fun f z => Φ (T₀.faceMap f z)) (Λ := M) hp' hdis' hsmul' hM
            label_smul h4 g h₀, cl _ _ _ h₀]
    exact fun e => congrFun key e
  have e0 : ∀ k r : Fin 3, k + r + 2 - r = k + 2 := by decide
  have e1 : ∀ k r : Fin 3, k - r + 2 + r = k + 2 := by decide
  refine ⟨φ, r, Φ, Φ', hπ', hφside, hΦ, hΦ', hequiv, fun i => ?_, fun v x y h => ⟨?_, ?_⟩⟩
  · -- the edges
    ext s
    constructor
    · rintro ⟨_, ⟨f, k, z, hi, hz, rfl⟩, rfl⟩
      refine ⟨φ f, k + r f, rotateTriangle (r f) z, ?_, ?_, (hΦ f z).symm⟩
      · rw [hφside]
        exact hi
      · rw [rotateTriangle_apply, e0]
        exact hz
    · rintro ⟨f', k', z, hi, hz, rfl⟩
      refine ⟨T₀.faceMap (φ.symm f') ((rotateTriangle (r (φ.symm f'))).symm z),
        ⟨φ.symm f', k' - r (φ.symm f'), _, ?_, ?_, rfl⟩, ?_⟩
      · have a := hφside (φ.symm f') (k' - r (φ.symm f'))
        rw [Equiv.apply_symm_apply, sub_add_cancel] at a
        rw [← a]
        exact hi
      · rw [rotateTriangle_symm_apply, e1]
        exact hz
      · rw [hΦ, Homeomorph.apply_symm_apply, Equiv.apply_symm_apply]
  · -- the faces
    rw [hπ' v x y h]
    ext s
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨rotateTriangle (r _) z, (hΦ _ z).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨T₀.faceMap (π (v, x, y)).1 ((rotateTriangle (r (π (v, x, y)).1)).symm z),
        ⟨_, rfl⟩, ?_⟩
      rw [hΦ, Homeomorph.apply_symm_apply]
  · -- the lifts
    intro Λ₀ c0' p0 t1 t2
    obtain ⟨c1, p1, s1, s2, -⟩ := hL v x y h
    have eΛ : Λ₀ = L v x y := lift_eq_of_tendsto_cusp hp hdis hsmul IsFareyAction.eq_one_of_smul_eq
      c0' c1 (fun z => by rw [p0, p1]) (fun e' => sbtw_irrefl_left (e' ▸ h.1)) t1 s1 t2 s2
    have eM : (fun z => Φ' (Λ₀ z)) = M v x y := by
      rw [eΛ]
      exact funext (cl v x y h)
    rw [eM]
    exact (hM v x y h).2.2

/-- **The triangulation under a labelling is determined up to a homeomorphism which lifts to
the covering space and respects the cusps.**  Let `label` have the laws of an ideal
triangulation on the cyclically ordered set `C` with its action of `G`.  Let `p : E → S` and
`p' : E' → S'` be quotient covering maps for actions of `G` on simply connected spaces, with
filters `cusp c` on `E` and `cusp' c` on `E'` for the points `c` of `C`, pairwise disjoint and
permuted by `G` as the points are.  Let `label` be the lift of the ideal triangulation `T₀` of
`S` through `π`, and of the ideal triangulation `T₀'` of `S'` through `π'`: the four properties of
a map of corners hold, and every corner `(v, x, y)` has a continuous lift of the face under it
which tends to the cusps `v`, `x`, `y` at the vertices of the corner and of the next two.

Then there are homeomorphisms `Φ : S ≃ₜ S'` and `Φ' : E ≃ₜ E'` with `p' ∘ Φ' = Φ ∘ p`, such that
`Φ'` commutes with the action of `G`, `Φ` maps the edge of index `i` of `T₀` onto the edge of
index `i` of `T₀'` and the face of `T₀` under a corner onto the face of `T₀'` under the same
corner, and `Φ'` carries every lift of a face of `T₀` which tends to the cusps `v`, `x`, `y` to a
map which tends to `cusp' v`, `cusp' x`, `cusp' y` at the same vertices. -/
theorem exists_homeomorph_lift_of_corner_maps {S S' E E' : Type*} [TopologicalSpace S]
    [TopologicalSpace S'] [TopologicalSpace E] [TopologicalSpace E'] [SimplyConnectedSpace E]
    [SimplyConnectedSpace E'] [MulAction G E] [MulAction G E'] {p : E → S} {p' : E' → S'}
    {cusp : C → Filter E} {cusp' : C → Filter E'}
    (hp : IsQuotientCoveringMap p G)
    (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hsmul : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c))
    (hp' : IsQuotientCoveringMap p' G)
    (hdis' : ∀ c d : C, c ≠ d → Disjoint (cusp' c) (cusp' d))
    (hsmul' : ∀ (g : G) (c : C), map (fun e : E' => g • e) (cusp' c) = cusp' (g • c))
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    {n n' : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (T₀' : Surface.IdealTriangulation S' (Fin n') ι) (π : C × C × C → Fin n × Fin 3)
    (π' : C × C × C → Fin n' × Fin 3)
    (h1 : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h5 : ∀ v x y : C, IsCorner label v x y → ∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ)))
        (cusp v) ∧
      Tendsto L
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 (1 : ℝ)))
        (cusp x) ∧
      Tendsto L
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 (1 : ℝ)))
        (cusp y))
    (h1' : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀'.side (π' (v, x, y)).1 (π' (v, x, y)).2))
    (h2' : ∀ v x y : C, IsCorner label v x y →
      π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1))
    (h3' : ∀ c : Fin n' × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π' (v, x, y) = c)
    (h4' : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')))
    (h5' : ∀ v x y : C, IsCorner label v x y → ∃ L : idealTriangle → E', Continuous L ∧
      (∀ z, p' (L z) = T₀'.faceMap (π' (v, x, y)).1 z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π' (v, x, y)).2) (𝓝 (1 : ℝ)))
        (cusp' v) ∧
      Tendsto L
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π' (v, x, y)).2 + 1)) (𝓝 (1 : ℝ)))
        (cusp' x) ∧
      Tendsto L
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π' (v, x, y)).2 + 2)) (𝓝 (1 : ℝ)))
        (cusp' y)) :
    ∃ (Φ : S ≃ₜ S') (Φ' : E ≃ₜ E'),
      (∀ e, p' (Φ' e) = Φ (p e)) ∧ (∀ (g : G) (e : E), Φ' (g • e) = g • Φ' e) ∧
      (∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i) ∧
      ∀ v x y : C, IsCorner label v x y →
        Φ '' T₀.faceSet (π (v, x, y)).1 = T₀'.faceSet (π' (v, x, y)).1 ∧
        ∀ L : idealTriangle → E, Continuous L → (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) →
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ)))
            (cusp v) →
          Tendsto L
            (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 (1 : ℝ)))
            (cusp x) →
          Tendsto (fun z => Φ' (L z))
              (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 (1 : ℝ)))
              (cusp' v) ∧
            Tendsto (fun z => Φ' (L z))
              (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1))
                (𝓝 (1 : ℝ))) (cusp' x) ∧
            Tendsto (fun z => Φ' (L z))
              (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2))
                (𝓝 (1 : ℝ))) (cusp' y) := by
  obtain ⟨-, -, Φ, Φ', -, -, -, h⟩ := exists_homeomorph_lift_faceMap_of_corner_maps hp hdis hsmul
    hp' hdis' hsmul' label_smul label_eq_none_of_isDiag not_crosses finite_crosses exists_crosses
    T₀ T₀' π π' h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
  exact ⟨Φ, Φ', h⟩

end FareySet
