/-
Levels of the induction over Seifert pieces in space, and the maps that match two of them.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Levels of a Seifert piece

A level is a piece of space with frontier tori together with a central class of infinite order
that runs in every torus, the fibre.  A map of the frontiers of two levels matches them when it
carries the fibre to the fibre, pulls the maps to the circle of the one back to those of the other,
both ways, and the exceptional orders agree.  These three conditions hold for the restriction of a
homeomorphism and are kept by cutting along annuli, whatever map of the annuli is taken.

## Main definitions

* `LowDimensionalTopology.Tower.IsFibreClass`, `LowDimensionalTopology.Tower.fibreOrders`
* `LowDimensionalTopology.Tower.IsSeifertLevel`, `LowDimensionalTopology.Tower.IsSeifertMatched`

## Main results

* `LowDimensionalTopology.Tower.IsFibreClass.exists_image`: a homeomorphism of space matches a level with its
  image.
-/

open Set
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath mapOfEq)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X X' : Set (EuclideanSpace ℝ (Fin 3))}

/-- A class at every point that is carried to itself along every path, so is central, has infinite
order, and at each point of the frontier is that of a simple loop in the frontier. -/
structure IsFibreClass (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) : Prop where
  natural : ∀ (x y : X) (p : Path x y), fundamentalGroupMulEquivOfPath p (h x) = h y
  infinite : ∀ x : X, ¬ IsOfFinOrder (h x)
  exists_loop : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X → ∃ l : Path x x,
    (∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X) ∧ InjOn l {s | (s : ℝ) < 1} ∧
    fromPath (qmk l) = h x

/-- The numbers `k` that are the least positive exponent of some class into the powers of `h`:
for a fibre class the orders of the elements of finite order of the base. -/
def fibreOrders (h : ∀ x : X, FundamentalGroup X x) : Set ℕ :=
  {k | 0 < k ∧ ∃ (x : X) (a : FundamentalGroup X x), a ^ k ∈ Subgroup.zpowers (h x) ∧
    ∀ m, 0 < m → a ^ m ∈ Subgroup.zpowers (h x) → k ≤ m}

/-- A level: a polyhedral irreducible piece of space bounded by tori, with its fibre. -/
structure IsSeifertLevel (t : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) : Prop where
  polyhedron : IsPolyhedronWith t X
  isConnected : IsConnected X
  isIrreducible : Manifold3.IsIrreducible X
  isManifold : TopManifold.IsTopologicalManifold 3 X
  tori : ∀ x ∈ frontier X, Nonempty (connectedComponentIn (frontier X) x ≃ₜ Circle × Circle)
  isFibreClass : IsFibreClass X h

/-- The map `g` of the frontiers matches two levels: it carries fibre to fibre, the maps to the
circle correspond on the frontiers, and the exceptional orders agree. -/
structure IsSeifertMatched (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
    (h' : ∀ x : X', FundamentalGroup X' x)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  continuousOn : ContinuousOn g (frontier X)
  bijOn : BijOn g (frontier X) (frontier X')
  fibre : ∀ (x : X) (x' : X'), (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
    (x' : EuclideanSpace ℝ (Fin 3)) = g x → ∃ (l : Path x x) (l' : Path x' x'),
      (∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ∧
        (l' s : EuclideanSpace ℝ (Fin 3)) = g (l s)) ∧
      fromPath (qmk l) = h x ∧ fromPath (qmk l') = h' x'
  circle_pullback : ∀ F' : C(X', Circle), ∃ F : C(X, Circle), ∀ (x : X) (x' : X'),
    (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X → (x' : EuclideanSpace ℝ (Fin 3)) = g x →
      F x = F' x'
  circle_pushforward : ∀ F : C(X, Circle), ∃ F' : C(X', Circle), ∀ (x : X) (x' : X'),
    (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X → (x' : EuclideanSpace ℝ (Fin 3)) = g x →
      F x = F' x'
  orders : fibreOrders h = fibreOrders h'

/-- **A homeomorphism of space matches a fibre class with its image**: the image is a fibre class,
and every map equal to the homeomorphism on the frontier matches the two. -/
theorem IsFibreClass.exists_image {h : ∀ x : X, FundamentalGroup X x} (hh : IsFibreClass X h)
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : EqOn g H (frontier X)) :
    ∃ h' : ∀ x : (H '' X : Set _), FundamentalGroup (H '' X : Set _) x,
      IsFibreClass (H '' X) h' ∧ IsSeifertMatched X h (H '' X) h' g := by
  let φ : X ≃ₜ ↥(H '' X) := H.image X
  let f : C(X, ↥(H '' X)) := φ
  let fi : C(↥(H '' X), X) := φ.symm
  let h' : ∀ y, FundamentalGroup ↥(H '' X) y := fun y =>
    mapOfEq f (φ.apply_symm_apply y) (h (φ.symm y))
  have hh' : ∀ (y : ↥(H '' X)) (x : X) (e : f x = y), h' y = mapOfEq f e (h x) := fun y x e => by
    obtain rfl : φ.symm y = x := φ.symm_apply_eq.2 e.symm
    rfl
  have hinj : ∀ (x : X) (y : ↥(H '' X)) (e : f x = y), Function.Injective (mapOfEq f e) :=
    fun x y e u v huv => by
      have key : ∀ u, mapOfEq fi (φ.symm_apply_eq.2 e.symm) (mapOfEq f e u) = u := fun u => by
        rw [NormalSurfaces.SeifertClass.mapOfEq_mapOfEq]
        exact (NormalSurfaces.SeifertClass.mapOfEq_congr (f := fi.comp f)
          (g := ContinuousMap.id X) (ContinuousMap.ext φ.symm_apply_apply) _ rfl u).trans
          ((NormalSurfaces.SeifertClass.mapOfEq_rfl (ContinuousMap.id X) u).trans
            (FundamentalGroup.map_id_apply x u))
      rw [← key u, huv, key]
  have hfr : ∀ y ∈ frontier (H '' X), ∃ x ∈ frontier X, H x = y := fun y hy => by
    rwa [← H.image_frontier] at hy
  have hloop : ∀ (x : X) (y : ↥(H '' X)) (e : f x = y),
      (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
      ∃ (l : Path x x) (l' : Path y y), (∀ s, (l s : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ∧
        (l' s : EuclideanSpace ℝ (Fin 3)) = H (l s)) ∧ InjOn l' {s | (s : ℝ) < 1} ∧
        fromPath (qmk l) = h x ∧ fromPath (qmk l') = h' y := fun x y e hx => by
    obtain ⟨l, hl, hsimple, hc⟩ := hh.exists_loop x hx
    refine ⟨l, (l.map f.continuous).cast e.symm e.symm, fun s => ⟨hl s, rfl⟩,
      fun a ha b hb hab => hsimple ha hb (φ.injective hab), hc, ?_⟩
    rw [hh' y x e, FundamentalGroup.mapOfEq_apply, ← hc]
    rfl
  refine ⟨h', ⟨fun y z p => ?_, fun y => ?_, fun y hy => ?_⟩, ?_⟩
  · rw [hh' y _ (φ.apply_symm_apply y), hh' z _ (φ.apply_symm_apply z),
      NormalSurfaces.SeifertClass.mulEquivOfPath_mapOfEq f _ _ (p.map φ.symm.continuous) p
        (fun s => (φ.apply_symm_apply (p s)).symm), hh.natural]
  · exact fun hfin => hh.infinite (φ.symm y) (((hinj _ _ _).isOfFinOrder_iff).1 hfin)
  · obtain ⟨x, hx, hxy⟩ := hfr y hy
    have hxX : x ∈ X := by
      obtain ⟨z, hz, e⟩ := y.2
      rwa [H.injective (hxy.trans e.symm)]
    obtain ⟨l, l', hl, hsimple, -, hc⟩ := hloop ⟨x, hxX⟩ y (Subtype.ext hxy) hx
    refine ⟨l', fun s => ?_, hsimple, hc⟩
    rw [(hl s).2, ← H.image_frontier]
    exact mem_image_of_mem H (hl s).1
  refine ⟨H.continuous.continuousOn.congr hg, ?_, fun x y hx hy => ?_, fun F' => ?_,
    fun F => ?_, ?_⟩
  · rw [← H.image_frontier]
    exact (H.injective.injOn.bijOn_image).congr hg.symm
  · rw [hg hx] at hy
    obtain ⟨l, l', hl, -, hc, hc'⟩ := hloop x y (Subtype.ext hy.symm) hx
    exact ⟨l, l', fun s => ⟨(hl s).1, by rw [(hl s).2, hg (hl s).1]⟩, hc, hc'⟩
  · exact ⟨F'.comp f, fun x y hx hy => congrArg F' (Subtype.ext (hy.trans (hg hx)).symm)⟩
  · refine ⟨F.comp fi, fun x y hx hy => congrArg F ?_⟩
    exact (φ.symm_apply_eq.2 (Subtype.ext (hy.trans (hg hx)))).symm
  · ext k
    constructor
    · rintro ⟨hk, x, a, ha, hmin⟩
      refine ⟨hk, f x, mapOfEq f rfl a, ?_, fun m hm hmem => hmin m hm ?_⟩
      · obtain ⟨j, hj⟩ := ha
        exact ⟨j, by
          simp only at hj ⊢
          rw [hh' _ x rfl, ← map_zpow, ← map_pow, ← hj]⟩
      · obtain ⟨j, hj⟩ := hmem
        exact ⟨j, hinj x (f x) rfl (by rw [map_zpow, map_pow, ← hh' _ x rfl]; exact hj)⟩
    · rintro ⟨hk, y, b, hb, hmin⟩
      have hsurj : Function.Surjective (mapOfEq f (φ.apply_symm_apply y)) := fun b =>
        ⟨mapOfEq fi rfl b, by
          rw [NormalSurfaces.SeifertClass.mapOfEq_mapOfEq]
          exact (NormalSurfaces.SeifertClass.mapOfEq_congr (f := f.comp fi)
            (g := ContinuousMap.id _) (ContinuousMap.ext φ.apply_symm_apply) _ rfl b).trans
            ((NormalSurfaces.SeifertClass.mapOfEq_rfl (ContinuousMap.id _) b).trans
              (FundamentalGroup.map_id_apply y b))⟩
      obtain ⟨a, rfl⟩ := hsurj b
      refine ⟨hk, φ.symm y, a, ?_, fun m hm hmem => hmin m hm ?_⟩
      · obtain ⟨j, hj⟩ := hb
        exact ⟨j, hinj _ _ _ (by rw [map_zpow, map_pow]; exact hj)⟩
      · obtain ⟨j, hj⟩ := hmem
        exact ⟨j, by rw [← map_pow, ← hj, map_zpow]⟩

end LowDimensionalTopology.Tower
