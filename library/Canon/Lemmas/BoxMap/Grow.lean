/-
Growing little boxes to unit boxes: the box map of one little box in every sphere is homotopic
to a homeomorphism.
-/
import Canon.Lemmas.BoxMap.Comp
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.BoxMap.WedgeMap

/-!
# Growing little boxes

A collection of little boxes with at most one box in every unit box, that is, for an injective
source map, is joined to the collection of the full unit boxes by the path on which the two
corners of every box move to the corners of the unit box along straight lines. The affine maps
that identify the unit box with the boxes of this path commute with each other, so the box maps
of the path commute with the box map of the given boxes after relabelling.

For a correspondence whose source and target maps are bijections, this makes the box map
`Φ(e, A) : ⋁_X S^k → ⋁_Y S^k` a homotopy equivalence in a strong sense: there are a
homeomorphism `g` in the other direction and homotopies from the identities to the two
composites which commute with the box map at every time.

## Main definitions

* `BoxMap.Config.grow e hs τ`: the boxes of `e` grown towards the unit boxes, for `τ ∈ [0, 1]`.

## Main results

* `BoxMap.map_induced`: a box map followed by a relabelling of the spheres is a box map.
* `BoxMap.exists_homotopy_induced_unit`: the box map of one little box in every sphere is
  homotopic, by a homotopy that fixes the base point, to the box map of the unit boxes.
* `BoxMap.exists_homotopy_of_bijective`: the homotopies for a correspondence with bijective
  source and target maps.
* `BoxMap.exists_homotopy_of_unique`: the homotopies for a correspondence with one element
  between sets with one element.
-/

universe u v

open unitInterval

namespace BoxMap

variable {k : ℕ} {A : Type*} {X : Type u} {Y : Type v}

namespace Config

variable {s : A → X}

/-- The collection of little boxes `e` for an injective source map, so with at most one box in
every unit box, grown towards the unit boxes: at the parameter `τ` the lower corner of a box is
`(1 - τ)` times its lower corner in `e`, and the upper corner is `(1 - τ)` times its upper
corner in `e` plus `τ` in every coordinate. At `τ = 0` this is `e`, and at `τ = 1` the
collection of the full unit boxes. -/
def grow (e : Config k s) (hs : Function.Injective s) (τ : unitInterval) : Config k s :=
  ofCoord s (fun a j => (1 - (τ : ℝ)) * e.lower a j)
    (fun a j => (1 - (τ : ℝ)) * e.upper a j + τ)
    (fun a j => mul_nonneg (sub_nonneg.2 τ.2.2) (e.lower_nonneg a j))
    (fun a j => by
      have h := e.lower_lt_upper a j
      nlinarith [mul_nonneg τ.2.1 (sub_nonneg.2 (e.upper_le_one a j)),
        mul_nonneg τ.2.1 (e.lower_nonneg a j)])
    (fun a j => by
      nlinarith [mul_nonneg (sub_nonneg.2 τ.2.2) (sub_nonneg.2 (e.upper_le_one a j))])
    fun _ _ hab hab' => absurd (hs hab') hab

/-- At the parameter `τ` the lower corner of a grown box is `1 - τ` times its lower corner in
`e`. -/
theorem grow_lower (e : Config k s) (hs : Function.Injective s) (τ : unitInterval) (a : A)
    (j : Fin k) : (e.grow hs τ).lower a j = (1 - (τ : ℝ)) * e.lower a j :=
  rfl

/-- At the parameter `τ` the upper corner of a grown box is `1 - τ` times its upper corner in
`e`, plus `τ` in every coordinate. -/
theorem grow_upper (e : Config k s) (hs : Function.Injective s) (τ : unitInterval) (a : A)
    (j : Fin k) : (e.grow hs τ).upper a j = (1 - (τ : ℝ)) * e.upper a j + τ :=
  rfl

/-- At the parameter `0` the boxes have not grown. -/
theorem grow_zero (e : Config k s) (hs : Function.Injective s) : e.grow hs 0 = e :=
  ext' (funext fun a => funext fun j => by rw [grow_lower]; simp)
    (funext fun a => funext fun j => by rw [grow_upper]; simp)

/-- At the parameter `1` the boxes are the full unit boxes. -/
theorem grow_one (e : Config k s) (hs : Function.Injective s) : e.grow hs 1 = unit k s hs :=
  ext' (funext fun a => funext fun j => by rw [grow_lower]; simp [unit, ofCoord])
    (funext fun a => funext fun j => by rw [grow_upper]; simp [unit, ofCoord])

/-- The grown boxes depend continuously on the parameter. -/
theorem continuous_grow (e : Config k s) (hs : Function.Injective s) :
    Continuous (e.grow hs) :=
  continuous_iff.2
    ⟨continuous_pi fun _ => continuous_pi fun _ =>
        (continuous_const.sub continuous_subtype_val).mul continuous_const,
      continuous_pi fun _ => continuous_pi fun _ =>
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val⟩

end Config

/-- A disjoint box map followed by the map of wedges that relabels the spheres along a map
`h` of the sets of labels is the disjoint box map of the same boxes for the target map
composed with `h`. -/
theorem map_induced {Z : Type*} [Finite A] (h : Y → Z) (s : A → X) (t : A → Y) (e : Config k s)
    (z : Wedge X k) : Wedge.map h (induced s t e z) = induced s (h ∘ t) e z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    by_cases hex : ∃ a, s a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hp⟩ := hex
      rw [induced_mk_of_mem s t e a p hp, induced_mk_of_mem s (h ∘ t) e a p hp, Wedge.map_mk]
      rfl
    · rw [induced_mk_of_forall_not s t e x p fun a ha hp => hex ⟨a, ha, hp⟩,
        induced_mk_of_forall_not s (h ∘ t) e x p fun a ha hp => hex ⟨a, ha, hp⟩, Wedge.map_base]

/-- **The box map of one little box in every sphere is homotopic to the box map of the unit
boxes.** For a collection `e` of little boxes with finitely many labels and an injective source
map, the disjoint box map of `e` is joined to the disjoint box map of the full unit boxes,
which only relabels the spheres, by a homotopy that fixes the base point: the box maps of the
boxes of `e` grown to the unit boxes. -/
theorem exists_homotopy_induced_unit [Finite A] (s : A → X) (t : A → Y) (e : Config k s)
    (hs : Function.Injective s) :
    ∃ H : C(unitInterval × Wedge X k, Wedge Y k), (∀ z, H (0, z) = induced s t e z) ∧
      (∀ z, H (1, z) = induced s t (Config.unit k s hs) z) ∧
      ∀ u, H (u, Wedge.base) = Wedge.base :=
  ⟨⟨fun q => induced s t (e.grow hs q.1) q.2,
      continuous_induced s t (e.grow hs) (e.continuous_grow hs)⟩,
    fun z => by
      change induced s t (e.grow hs 0) z = _
      rw [Config.grow_zero],
    fun z => by
      change induced s t (e.grow hs 1) z = _
      rw [Config.grow_one e hs],
    fun _ => rfl⟩

/-- **The box map of a bijective correspondence is a homotopy equivalence, compatibly.** Let
`(A, s, t)` be a correspondence from `X` to `Y` with finitely many elements whose source and
target maps are bijections, and let `e` be a collection of little boxes for it: one sub-box of
every unit box. Let `f = Φ(e, A) : ⋁_X S^k → ⋁_Y S^k` be its box map. Then there are a pointed
map `g` from the wedge over `Y` to the wedge over `X` and pointed homotopies `G` and `L` from
the identities of the two wedges to `f ∘ g` and to `g ∘ f` such that `f ∘ L_u = G_u ∘ f` at
every time `u`: the map `g` relabels the spheres by the inverse of the correspondence, and the
homotopies are the box maps of the boxes of `e` grown to the unit boxes. -/
theorem exists_homotopy_of_bijective [Finite A] (s : A → X) (t : A → Y)
    (hs : Function.Bijective s) (ht : Function.Bijective t) (e : Config k s) :
    ∃ (g : C(Wedge Y k, Wedge X k)) (G : C(unitInterval × Wedge Y k, Wedge Y k))
      (L : C(unitInterval × Wedge X k, Wedge X k)), g Wedge.base = Wedge.base ∧
      (∀ y, G (0, y) = y) ∧ (∀ x, L (0, x) = x) ∧ (∀ y, G (1, y) = induced s t e (g y)) ∧
      (∀ x, L (1, x) = g (induced s t e x)) ∧ (∀ u, G (u, Wedge.base) = Wedge.base) ∧
      (∀ u, L (u, Wedge.base) = Wedge.base) ∧
      ∀ u x, induced s t e (L (u, x)) = G (u, induced s t e x) := by
  have hsi : Function.Injective s := hs.injective
  -- the inverse of the correspondence on the labels of the spheres
  let γ : Y → X := fun y => s ((Equiv.ofBijective t ht).symm y)
  have hγ : ∀ a, γ (t a) = s a := fun a =>
    congrArg s ((Equiv.ofBijective t ht).symm_apply_apply a)
  have hγ' : ∀ y, t ((Equiv.ofBijective t ht).symm y) = y :=
    (Equiv.ofBijective t ht).apply_symm_apply
  let g : C(Wedge Y k, Wedge X k) := ⟨Wedge.map γ, Wedge.continuous_map γ⟩
  have hH : Continuous fun q : unitInterval × Wedge X k =>
      induced s t (e.grow hsi (σ q.1)) q.2 :=
    continuous_induced s t (fun u : unitInterval => e.grow hsi (σ u))
      ((Config.continuous_grow e hsi).comp unitInterval.continuous_symm)
  let G : C(unitInterval × Wedge Y k, Wedge Y k) :=
    ⟨fun q => induced s t (e.grow hsi (σ q.1)) (g q.2),
      (hH.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)) :)⟩
  let L : C(unitInterval × Wedge X k, Wedge X k) :=
    ⟨fun q => g (induced s t (e.grow hsi (σ q.1)) q.2), g.continuous.comp hH⟩
  have h1 : ∀ z : Wedge X k, g (induced s t (e.grow hsi (σ 0)) z) = z := by
    intro z
    rw [unitInterval.symm_zero, Config.grow_one e hsi]
    induction z using Wedge.ind with
    | hbase => rfl
    | hmk x p =>
      obtain ⟨a, rfl⟩ := hs.surjective x
      rw [induced_unit s hsi t a p]
      exact congrArg (fun x' => Wedge.mk x' p) (hγ a)
  have h2 : ∀ z : Wedge Y k, induced s t (e.grow hsi (σ 0)) (g z) = z := by
    intro z
    rw [unitInterval.symm_zero, Config.grow_one e hsi]
    induction z using Wedge.ind with
    | hbase => rfl
    | hmk y p =>
      change induced s t _ (Wedge.mk (γ y) p) = _
      rw [show γ y = s ((Equiv.ofBijective t ht).symm y) from rfl,
        induced_unit s hsi t _ p, hγ' y]
  have h3 : ∀ z : Wedge X k, induced s t (e.grow hsi (σ 1)) z = induced s t e z := by
    intro z
    rw [unitInterval.symm_one, Config.grow_zero]
  refine ⟨g, G, L, rfl, h2, h1, fun y => h3 (g y), fun x => congrArg g (h3 x), fun u => rfl,
    fun u => rfl, fun u x => ?_⟩
  change induced s t e (Wedge.map γ (induced s t (e.grow hsi (σ u)) x)) =
    induced s t (e.grow hsi (σ u)) (Wedge.map γ (induced s t e x))
  rw [map_induced, map_induced, ← induced_comp s (γ ∘ t) s t e (e.grow hsi (σ u)) x,
    ← induced_comp s (γ ∘ t) s t (e.grow hsi (σ u)) e x]
  -- a pair of composable labels consists of one label twice
  have hpair : ∀ p : { p : A × A // (γ ∘ t) p.2 = s p.1 }, p.1.1 = p.1.2 := fun p =>
    hsi (p.2.symm.trans (hγ p.1.2))
  have hc : Config.comp (γ ∘ t) e (e.grow hsi (σ u)) =
      Config.comp (γ ∘ t) (e.grow hsi (σ u)) e := by
    refine Config.ext' (funext fun p => funext fun j => ?_) (funext fun p => funext fun j => ?_)
    · change (e.grow hsi (σ u)).lower p.1.2 j +
          ((e.grow hsi (σ u)).upper p.1.2 j - (e.grow hsi (σ u)).lower p.1.2 j) *
            e.lower p.1.1 j =
        e.lower p.1.2 j + (e.upper p.1.2 j - e.lower p.1.2 j) * (e.grow hsi (σ u)).lower p.1.1 j
      rw [hpair p]
      simp only [Config.grow_lower, Config.grow_upper]
      ring
    · change (e.grow hsi (σ u)).lower p.1.2 j +
          ((e.grow hsi (σ u)).upper p.1.2 j - (e.grow hsi (σ u)).lower p.1.2 j) *
            e.upper p.1.1 j =
        e.lower p.1.2 j + (e.upper p.1.2 j - e.lower p.1.2 j) * (e.grow hsi (σ u)).upper p.1.1 j
      rw [hpair p]
      simp only [Config.grow_lower, Config.grow_upper]
      ring
  rw [hc]

/-- **The box map of one little box is a homotopy equivalence, compatibly.** Let `(A, s, t)`
be a correspondence with one element between sets `X` and `Y` with one element each, and let
`e` be a collection of little boxes for it: one sub-box of the unit box. Let
`f = Φ(e, A) : S^k → S^k` be its box map, from the sphere of `X` to the sphere of `Y`. Then
there are a pointed map `g` from the sphere of `Y` to the sphere of `X` and pointed homotopies
`G` and `L` from the identities of the two spheres to `f ∘ g` and to `g ∘ f` such that
`f ∘ L_u = G_u ∘ f` at every time `u`: the homotopies are the box maps of the box of `e`
grown to the unit box. -/
theorem exists_homotopy_of_unique [Unique A] [Unique X] [Unique Y] (s : A → X) (t : A → Y)
    (e : Config k s) :
    ∃ (g : C(Wedge Y k, Wedge X k)) (G : C(unitInterval × Wedge Y k, Wedge Y k))
      (L : C(unitInterval × Wedge X k, Wedge X k)), g Wedge.base = Wedge.base ∧
      (∀ y, G (0, y) = y) ∧ (∀ x, L (0, x) = x) ∧ (∀ y, G (1, y) = induced s t e (g y)) ∧
      (∀ x, L (1, x) = g (induced s t e x)) ∧ (∀ u, G (u, Wedge.base) = Wedge.base) ∧
      (∀ u, L (u, Wedge.base) = Wedge.base) ∧
      ∀ u x, induced s t e (L (u, x)) = G (u, induced s t e x) :=
  exists_homotopy_of_bijective s t
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩ e

end BoxMap
