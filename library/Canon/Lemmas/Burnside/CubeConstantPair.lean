/-
The part over the two ends of an edge of the realisation of an identity diagram on the cube.
-/
import Canon.Lemmas.Burnside.CubeConstant
import Canon.Lemmas.Burnside.CubeUp
import Canon.Lemmas.HomotopyCoherent.Pullback

/-!
# The identity diagram over the two ends of an edge

Let `c` be a coordinate of the cube `2^n`, let `v` be a vertex whose coordinate `c` is `1`, and
let `w` be the vertex with the coordinate `c` changed to `0`.  The functor `Burnside.Cube.up c`
sends exactly `v` and `w` to `v`.  Hence the restriction to `{v, w}` of the identity diagram of
a pointed space is, up to the names of the points, the restriction along `up c` of the
restriction of the identity diagram to `{v}`, and the parts of the two realisations are
homeomorphic.  A contraction of the realisation of a diagram restricted along `up c` therefore
contracts the part over the two ends of an edge of the realisation of an identity diagram.

## Main results

* `Burnside.Cube.up_obj_eq_iff`: the vertices that `up c` sends to `v`.
* `Burnside.CubePlus.exists_homeomorph_pullback_up_restrictHocolim_constDiagram`: the
  homeomorphism of the two realisations.
* `Burnside.CubePlus.exists_contraction_restrictHocolim_constDiagram_pair_of_pullback_up`: the
  contraction of the part over the two ends of an edge.
-/

universe w

open CategoryTheory HomotopyCoherentDiagram

namespace Burnside

namespace Cube

variable {n : ℕ}

/-- A set with one vertex of the cube is convex. -/
theorem isConvex_singleton (v : Cube n) : IsConvex ({v} : Set (Cube n)) := by
  rintro x y z ⟨f⟩ ⟨g⟩ hx hz
  rw [Set.mem_singleton_iff] at hx hz ⊢
  subst hx
  subst hz
  exact (eq_of_hom f g).symm

/-- Let `v` be a vertex of the cube whose coordinate `c` is `1` and `w` the vertex with the
coordinate `c` changed to `0`.  The functor `up c` sends a vertex to `v` exactly when the vertex
is `v` or `w`. -/
theorem up_obj_eq_iff (c : Fin n) {v w : Cube n} (hv : v.vertex c = true)
    (hw : w.vertex = Function.update v.vertex c false) (z : Cube n) :
    (up c).obj z = v ↔ z = v ∨ z = w := by
  constructor
  · intro h
    by_cases hz : z.vertex c = true
    · exact Or.inl ((up_obj_of_apply_eq_true c hz).symm.trans h)
    · refine Or.inr ?_
      obtain ⟨z⟩ := z
      obtain ⟨w⟩ := w
      refine congrArg Cube.mk ?_
      have hz' : z c = false := by simpa using hz
      have h' : Function.update z c true = v.vertex := congrArg Cube.vertex h
      change w = Function.update v.vertex c false at hw
      rw [hw, ← h', Function.update_idem, ← hz', Function.update_eq_self]
  · rintro (rfl | rfl)
    · exact up_obj_of_apply_eq_true c hv
    · obtain ⟨v⟩ := v
      refine congrArg Cube.mk ?_
      change Function.update z.vertex c true = v
      change v c = true at hv
      rw [hw, Function.update_idem, ← hv, Function.update_eq_self]

end Cube

namespace CubePlus

variable {n : ℕ}

/-- **The identity diagram over the two ends of an edge, as a diagram restricted along `up c`.**
Let `v` be a vertex of the cube whose coordinate `c` is `1` and `w` the vertex with the
coordinate `c` changed to `0`.  The part over `v` and `w` of the realisation of the identity
diagram of a pointed space is homeomorphic, by a homeomorphism that keeps the base points, to
the realisation of the restriction along `up c` of the identity diagram restricted to `{v}`. -/
theorem exists_homeomorph_pullback_up_restrictHocolim_constDiagram {v w : Cube n} (c : Fin n)
    (hv : v.vertex c = true) (hw : w.vertex = Function.update v.vertex c false)
    (hS : IsConvex ({v, w} : Set (Cube n))) (Y : Type w) [TopologicalSpace Y] (y₀ : Y) :
    ∃ e : (Hocolim (extend (((Cube.constDiagram n Y y₀).restrict {v}
        (Cube.isConvex_singleton v)).pullback (Cube.up c)))).right ≃ₜ
        (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right,
      e (Hocolim (extend (((Cube.constDiagram n Y y₀).restrict {v}
        (Cube.isConvex_singleton v)).pullback (Cube.up c)))).pt =
        (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt := by
  have key : ∀ z : Cube n, (Cube.up c).obj z ∈ ({v} : Set (Cube n)) ↔
      z ∈ ({v, w} : Set (Cube n)) := fun z => Cube.up_obj_eq_iff c hv hw z
  let h : ∀ z : Cube n,
      RestrictSpace (fun _ : Cube n => Y) (fun _ => y₀) {v} ((Cube.up c).obj z) ≃ₜ
        RestrictSpace (fun _ : Cube n => Y) (fun _ => y₀) {v, w} z :=
    fun z => Homeomorph.subtype (Homeomorph.refl Y) fun _ => or_congr (key z) Iff.rfl
  have hmap : ∀ {z z' : Cube n} (p : Quiver.Path z z') (t : Fin (p.length - 1) → unitInterval)
      (a : RestrictSpace (fun _ : Cube n => Y) (fun _ => y₀) {v} ((Cube.up c).obj z)),
      ((Cube.constDiagram n Y y₀).restrict {v, w} hS).map p (t, h z a) =
        h z' ((((Cube.constDiagram n Y y₀).restrict {v} (Cube.isConvex_singleton v)).pullback
          (Cube.up c)).map p (t, a)) := by
    intro z z' p t a
    have hlen : ∀ q : Quiver.Path z z', ((Cube.up c).toPrefunctor.mapPath q).length = q.length :=
      HomotopyCoherentDiagram.length_mapPath (Cube.up c)
    refine Subtype.ext ?_
    by_cases hzz : z ∈ ({v, w} : Set (Cube n)) ∧ z' ∈ ({v, w} : Set (Cube n))
    · have h1 := restrictMap_of_mem (Cube.constDiagram n Y y₀) p hzz.1 hzz.2 t (h z a)
      have h2 := restrictMap_of_mem (Cube.constDiagram n Y y₀)
        ((Cube.up c).toPrefunctor.mapPath p) ((key z).2 hzz.1) ((key z').2 hzz.2)
        (fun j => t (Fin.cast (congrArg (· - 1) (hlen p)) j)) a
      exact h1.trans h2.symm
    · have h1 := restrictMap_of_not (Cube.constDiagram n Y y₀) p hzz t (h z a)
      have h2 := restrictMap_of_not (Cube.constDiagram n Y y₀)
        ((Cube.up c).toPrefunctor.mapPath p)
        (fun h' => hzz ⟨(key z).1 h'.1, (key z').1 h'.2⟩)
        (fun j => t (Fin.cast (congrArg (· - 1) (hlen p)) j)) a
      exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm
  exact ⟨hocolimHomeomorph _ _ h (fun z => Subtype.ext rfl) hmap,
    hocolimHomeomorph_pt _ _ h (fun z => Subtype.ext rfl) hmap⟩

/-- **The identity diagram over the two ends of an edge is contractible, from a contraction of
a diagram restricted along `up c`.**  Let `v` be a vertex of the cube whose coordinate `c` is
`1` and `w` the vertex with the coordinate `c` changed to `0`.  If the realisation of the
restriction along `up c` of the identity diagram restricted to `{v}` is contracted to its base
point by a homotopy fixing the base point, then so is the part over `v` and `w` of the
realisation of the identity diagram. -/
theorem exists_contraction_restrictHocolim_constDiagram_pair_of_pullback_up {v w : Cube n}
    (c : Fin n) (hv : v.vertex c = true) (hw : w.vertex = Function.update v.vertex c false)
    (hS : IsConvex ({v, w} : Set (Cube n))) (Y : Type w) [TopologicalSpace Y] (y₀ : Y)
    (hup : ∃ K : C(unitInterval × (Hocolim (extend (((Cube.constDiagram n Y y₀).restrict {v}
          (Cube.isConvex_singleton v)).pullback (Cube.up c)))).right,
        (Hocolim (extend (((Cube.constDiagram n Y y₀).restrict {v}
          (Cube.isConvex_singleton v)).pullback (Cube.up c)))).right),
      (∀ z, K (0, z) = z) ∧
      (∀ z, K (1, z) = (Hocolim (extend (((Cube.constDiagram n Y y₀).restrict {v}
          (Cube.isConvex_singleton v)).pullback (Cube.up c)))).pt) ∧
      ∀ u, K (u, (Hocolim (extend (((Cube.constDiagram n Y y₀).restrict {v}
          (Cube.isConvex_singleton v)).pullback (Cube.up c)))).pt) =
        (Hocolim (extend (((Cube.constDiagram n Y y₀).restrict {v}
          (Cube.isConvex_singleton v)).pullback (Cube.up c)))).pt) :
    ∃ KP : C(unitInterval × (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right,
        (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right),
      (∀ z, KP (0, z) = z) ∧
      (∀ z, KP (1, z) = (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) ∧
      ∀ u, KP (u, (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) =
        (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt := by
  obtain ⟨e, he⟩ := exists_homeomorph_pullback_up_restrictHocolim_constDiagram c hv hw hS Y y₀
  obtain ⟨K, hK0, hK1, hKpt⟩ := hup
  have he' : e.symm (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt =
      (Hocolim (extend (((Cube.constDiagram n Y y₀).restrict {v}
        (Cube.isConvex_singleton v)).pullback (Cube.up c)))).pt := by
    rw [← he, e.symm_apply_apply]
  refine ⟨⟨fun z => e (K (z.1, e.symm z.2)), by fun_prop⟩, fun z => ?_, fun z => ?_, fun u => ?_⟩
  · change e (K (0, e.symm z)) = z
    rw [hK0, e.apply_symm_apply]
  · change e (K (1, e.symm z)) = _
    rw [hK1, he]
  · change e (K (u, e.symm _)) = _
    rw [he', hKpt, he]

end CubePlus

end Burnside
