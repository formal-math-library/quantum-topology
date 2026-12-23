/-
The realisation of a diagram on the cube supported on the two ends of an edge.
-/
import Canon.Lemmas.Burnside.CubeConstant
import Canon.Lemmas.HomotopyCoherent.HocolimRetract
import Canon.Lemmas.HomotopyCoherent.TwoObjects

/-!
# The realisation over the two ends of an edge of the cube

Let `f : v ⟶ w` be a morphism of the cube category `2^n` between two different vertices with no
vertex between them, and let `D` be a homotopy coherent diagram on the cube whose spaces away
from `v` and `w` have one point. Suppose that the map `e` of `f` is a homotopy equivalence in
the strong sense of `Burnside.CubePlus.exists_contraction_hocolim_extend_one`: there are a
pointed map `g` back and pointed homotopies from the identities to `g ∘ e` and to `e ∘ g` that
commute with `e` at every time. Then `D` is a retract, up to a homotopy through strict maps, of
the restriction to `v` and `w` of the identity diagram of the space at `w`. So the homotopy
colimit over `2^n_+` of the extension of `D` is contractible as soon as the one of the restricted
identity diagram is. For `n = 1` the latter is the cone on a space; for larger `n` the homotopy
colimit also sees the vertices below `w`, where both diagrams have one-point spaces.

The same holds for the part over `v` and `w` of the realisation of any diagram `G` on the cube,
if the map of `f` in `G` is such a homotopy equivalence.

## Main results

* `Burnside.CubePlus.exists_contraction_hocolim_extend_of_strictMap`: a diagram on the cube
  that is a retract, up to a homotopy through strict maps, of a diagram with a contractible
  realisation has a contractible realisation.
* `Burnside.CubePlus.exists_contraction_hocolim_extend_edge`: the realisation of a diagram
  supported on the two ends of an edge.
* `Burnside.CubePlus.exists_contraction_restrictHocolim_pair_of_identity`: the part of a realisation
  over the two ends of an edge.
-/

universe w w'

open CategoryTheory HomotopyCoherentDiagram Topology

namespace Burnside

namespace CubePlus

variable {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}

section Retract

variable {X' : Cube n → Type w'} [∀ v, TopologicalSpace (X' v)] {base' : ∀ v, X' v}
  {D : HomotopyCoherentDiagram X base} {P : HomotopyCoherentDiagram X' base'}

/-- **A retract of a diagram on the cube with a contractible realisation.** Let `α : D → P` and
`β : P → D` be strict maps of homotopy coherent diagrams on the cube, and let `φ` be a homotopy
through strict maps of `D`, fixing the base points, from the identity to `β ∘ α`. If the
homotopy colimit over `2^n_+` of the extension of `P` is contracted to its base point by a
homotopy that fixes the base point, then so is the one of the extension of `D`. -/
theorem exists_contraction_hocolim_extend_of_strictMap (α : StrictMap D P) (β : StrictMap P D)
    (φ : ∀ v, C(unitInterval × X v, X v)) (hφ0 : ∀ v a, φ v (0, a) = a)
    (hφ1 : ∀ v a, φ v (1, a) = β.toFun v (α.toFun v a)) (hφpt : ∀ v u, φ v (u, base v) = base v)
    (hφmap : ∀ (u : unitInterval) {x y : Cube n} (p : Quiver.Path x y)
      (t : Fin (p.length - 1) → unitInterval) (a : X x),
      D.map p (t, φ x (u, a)) = φ y (u, D.map p (t, a)))
    (K : C(unitInterval × (Hocolim (extend P)).right, (Hocolim (extend P)).right))
    (hK0 : ∀ z, K (0, z) = z) (hK1 : ∀ z, K (1, z) = (Hocolim (extend P)).pt)
    (hKpt : ∀ u, K (u, (Hocolim (extend P)).pt) = (Hocolim (extend P)).pt) :
    ∃ K' : C(unitInterval × (Hocolim (extend D)).right, (Hocolim (extend D)).right),
      (∀ z, K' (0, z) = z) ∧ (∀ z, K' (1, z) = (Hocolim (extend D)).pt) ∧
        ∀ u, K' (u, (Hocolim (extend D)).pt) = (Hocolim (extend D)).pt := by
  let φ' : ∀ x : CubePlus n, C(unitInterval × Space X x, Space X x) := fun x =>
    match x with
    | vertex v => φ v
    | star => ContinuousMap.snd
  let σ : unitInterval → StrictMap D D := fun u =>
    ⟨fun c => (φ c).comp ((ContinuousMap.const _ u).prodMk (ContinuousMap.id _)),
      fun c => hφpt c u, fun p t a => hφmap u p t a⟩
  have hφ' : ∀ (x : CubePlus n) (u : unitInterval) (a : Space X x),
      φ' x (u, a) = (extendStrictMap (σ u)).toFun x a := by
    intro x u a
    cases x with
    | vertex v => rfl
    | star => rfl
  refine Hocolim.exists_contraction_of_strictMap (extendStrictMap α) (extendStrictMap β) φ'
    (fun x a => ?_) (fun x a => ?_) (fun x u => ?_) (fun u x y p t a => ?_) K hK0 hK1 hKpt
  · cases x with
    | vertex v => exact hφ0 v a
    | star => rfl
  · cases x with
    | vertex v => exact hφ1 v a
    | star => rfl
  · rw [hφ']
    exact (extendStrictMap (σ u)).map_pt x
  · rw [hφ', hφ']
    exact (extendStrictMap (σ u)).map_map p t a

end Retract

section Edge

variable {v w : Cube n} (f : v ⟶ w) (hvw : v ≠ w) (hS : IsConvex ({v, w} : Set (Cube n)))

include hvw in
/-- **The realisation of a diagram supported on the two ends of an edge.** Let `D` be a
homotopy coherent diagram on the cube whose spaces away from the two ends `v` and `w` of an
edge `f : v ⟶ w` have one point. Let `g` be a pointed map from the space at `w` to the space at
`v`, and let `G₀` and `L` be pointed homotopies from the identities of the spaces at `w` and at
`v` to the map of `f` after `g` and to `g` after the map of `f`, which commute with the map of
`f` at every time. Suppose that the part over `v` and `w` of the realisation of the identity
diagram of the space of `D` at `w` is contracted to its base point by a homotopy fixing the base
point. Then the homotopy colimit over `2^n_+` of the extension of `D` is contracted to its base
point by a homotopy fixing the base point. -/
theorem exists_contraction_hocolim_extend_edge (D : HomotopyCoherentDiagram X base)
    (hX : ∀ z, z ≠ v → z ≠ w → Subsingleton (X z))
    (g : C(X w, X v)) (hg : g (base w) = base v) (G₀ : C(unitInterval × X w, X w))
    (L : C(unitInterval × X v, X v)) (hG0 : ∀ y, G₀ (0, y) = y) (hL0 : ∀ a, L (0, a) = a)
    (hG1 : ∀ y, G₀ (1, y) = D.map f.toPath (fun _ => 0, g y))
    (hL1 : ∀ a, L (1, a) = g (D.map f.toPath (fun _ => 0, a)))
    (hGpt : ∀ u, G₀ (u, base w) = base w) (hLpt : ∀ u, L (u, base v) = base v)
    (hcomm : ∀ u a,
      D.map f.toPath (fun _ => 0, L (u, a)) = G₀ (u, D.map f.toPath (fun _ => 0, a)))
    (KP : C(unitInterval × (restrictHocolim (Cube.constDiagram n (X w) (base w)) {v, w} hS).right,
      (restrictHocolim (Cube.constDiagram n (X w) (base w)) {v, w} hS).right))
    (hKP0 : ∀ z, KP (0, z) = z)
    (hKP1 : ∀ z, KP (1, z) = (restrictHocolim (Cube.constDiagram n (X w) (base w)) {v, w} hS).pt)
    (hKPpt : ∀ u, KP (u, (restrictHocolim (Cube.constDiagram n (X w) (base w)) {v, w} hS).pt) =
      (restrictHocolim (Cube.constDiagram n (X w) (base w)) {v, w} hS).pt) :
    ∃ K' : C(unitInterval × (Hocolim (extend D)).right, (Hocolim (extend D)).right),
      (∀ z, K' (0, z) = z) ∧ (∀ z, K' (1, z) = (Hocolim (extend D)).pt) ∧
        ∀ u, K' (u, (Hocolim (extend D)).pt) = (Hocolim (extend D)).pt := by
  obtain ⟨α, β, φ, h0, h1, hpt, hmap⟩ := exists_strictMap_pair (fun _ _ h h' => Cube.eq_of_hom h h')
    D f hvw hS hX g hg G₀ L (Cube.constDiagram n (X w) (base w)) (fun _ _ _ => rfl) hG0 hL0 hG1
    hL1 hGpt hLpt hcomm
  exact exists_contraction_hocolim_extend_of_strictMap α β φ h0 h1 hpt hmap KP hKP0 hKP1 hKPpt

include hvw in
/-- **The part of a realisation over the two ends of an edge.** Let `G` be a homotopy coherent
diagram on the cube and `f : v ⟶ w` an edge. Let `g` be a pointed map from the space at `w` to
the space at `v`, and let `G₀` and `L` be pointed homotopies from the identities of the spaces
at `w` and at `v` to the map of `f` after `g` and to `g` after the map of `f`, which commute
with the map of `f` at every time. Suppose that the part over `v` and `w` of the realisation of
the identity diagram of every pointed space is contracted to its base point by a homotopy
fixing the base point. Then so is the part over `v` and `w` of the realisation of `G`. -/
theorem exists_contraction_restrictHocolim_pair_of_identity (G : HomotopyCoherentDiagram X base)
    (g : C(X w, X v)) (hg : g (base w) = base v) (G₀ : C(unitInterval × X w, X w))
    (L : C(unitInterval × X v, X v)) (hG0 : ∀ y, G₀ (0, y) = y) (hL0 : ∀ a, L (0, a) = a)
    (hG1 : ∀ y, G₀ (1, y) = G.map f.toPath (fun _ => 0, g y))
    (hL1 : ∀ a, L (1, a) = g (G.map f.toPath (fun _ => 0, a)))
    (hGpt : ∀ u, G₀ (u, base w) = base w) (hLpt : ∀ u, L (u, base v) = base v)
    (hcomm : ∀ u a,
      G.map f.toPath (fun _ => 0, L (u, a)) = G₀ (u, G.map f.toPath (fun _ => 0, a)))
    (hid : ∀ (Y : Type w) [TopologicalSpace Y] (y₀ : Y),
      ∃ KP : C(unitInterval × (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right,
          (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).right),
        (∀ z, KP (0, z) = z) ∧
        (∀ z, KP (1, z) = (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) ∧
        ∀ u, KP (u, (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) =
          (restrictHocolim (Cube.constDiagram n Y y₀) {v, w} hS).pt) :
    ∃ K' : C(unitInterval × (restrictHocolim G {v, w} hS).right,
        (restrictHocolim G {v, w} hS).right),
      (∀ z, K' (0, z) = z) ∧ (∀ z, K' (1, z) = (restrictHocolim G {v, w} hS).pt) ∧
        ∀ u, K' (u, (restrictHocolim G {v, w} hS).pt) = (restrictHocolim G {v, w} hS).pt := by
  have hv : v ∈ ({v, w} : Set (Cube n)) := Or.inl rfl
  have hw : w ∈ ({v, w} : Set (Cube n)) := Or.inr rfl
  have hedge : ∀ (a : RestrictSpace X base {v, w} v),
      ((G.restrict {v, w} hS).map f.toPath (fun _ => 0, a)).1 =
        G.map f.toPath (fun _ => 0, a.1) := fun a => restrictMap_of_mem G f.toPath hv hw _ a
  obtain ⟨KP, hKP0, hKP1, hKPpt⟩ :=
    hid (RestrictSpace X base {v, w} w) (RestrictSpace.pt X base {v, w} w)
  exact exists_contraction_hocolim_extend_edge f hvw hS (G.restrict {v, w} hS)
    (fun z hz hz' => ⟨fun a b =>
      (RestrictSpace.eq_pt_of_notMem (fun h => h.elim hz hz') a).trans
        (RestrictSpace.eq_pt_of_notMem (fun h => h.elim hz hz') b).symm⟩)
    ⟨fun b => ⟨g b.1, Or.inl hv⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
    (Subtype.ext hg)
    ⟨fun q => ⟨G₀ (q.1, q.2.1), Or.inl hw⟩, (G₀.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    ⟨fun q => ⟨L (q.1, q.2.1), Or.inl hv⟩, (L.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    (fun y => Subtype.ext (hG0 y.1)) (fun a => Subtype.ext (hL0 a.1))
    (fun y => Subtype.ext ((hG1 y.1).trans (hedge ⟨g y.1, Or.inl hv⟩).symm))
    (fun a => Subtype.ext ((hL1 a.1).trans (congrArg g (hedge a).symm)))
    (fun u => Subtype.ext (hGpt u)) (fun u => Subtype.ext (hLpt u))
    (fun u a => Subtype.ext (((hedge ⟨L (u, a.1), Or.inl hv⟩).trans (hcomm u a.1)).trans
      (congrArg (fun b => G₀ (u, b)) (hedge a).symm)))
    KP hKP0 hKP1 hKPpt

end Edge

end CubePlus

end Burnside
