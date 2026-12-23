import Canon.FurtherTheory.StolzTeichner.CohomologyRing
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The topological category of two objects and a space of maps

Besides the identities, the category has only maps from the first object to the second; they form a
given space `L`. A simplex of the classifying space of the category lies over an interval.

## Main definitions

* `ComplementaryLemmas.Ends L`: the category.
* `ComplementaryLemmas.SuspensionMap L Y`: the maps from the suspension of `L` to `Y`.
* `ComplementaryLemmas.Ends.height E t`: the point of the interval below a point `t` of a simplex.

## Main results

* `ComplementaryLemmas.Ends.map_level`: the simplex with vertices `E` is carried to the interval by the map
  of the vertices.
-/

open CategoryTheory FurtherTheory

noncomputable section

namespace ComplementaryLemmas

/-- The two objects of a topological category whose only maps, besides the identities, are the
points of a space `L`; they go from `source` to `target`. -/
inductive Ends (L : Type) : Type
  | source
  | target

/-- The maps from the suspension of `L` to `Y`: the families of paths between two points of `Y`, one
path for each point of `L`. -/
abbrev SuspensionMap (L Y : Type) [TopologicalSpace L] [TopologicalSpace Y] : Type :=
  {x : MapSpace (L × unitInterval) Y × Y × Y // ∀ f, x.1 (f, 0) = x.2.1 ∧ x.1 (f, 1) = x.2.2}

namespace Ends

variable {L Y : Type}

/-- The maps between the objects. -/
def Hom : Ends L → Ends L → Type
  | source, target => L
  | target, source => PEmpty
  | _, _ => PUnit

instance : Category.{0} (Ends L) where
  Hom := Hom
  id
    | source => PUnit.unit
    | target => PUnit.unit
  comp {x y z} f g := match x, y, z, f, g with
    | source, source, _, _, g => g
    | source, target, target, f, _ => f
    | target, target, _, _, g => g
  id_comp {x y} f := by cases x <;> cases y <;> rfl
  comp_id {x y} f := by cases x <;> cases y <;> first | rfl | exact f.elim
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> first | rfl | exact f.elim | exact g.elim

instance [TopologicalSpace L] : ∀ x y : Ends L, TopologicalSpace (x ⟶ y)
  | source, target => inferInstanceAs (TopologicalSpace L)
  | target, source => inferInstanceAs (TopologicalSpace PEmpty)
  | source, source => inferInstanceAs (TopologicalSpace PUnit)
  | target, target => inferInstanceAs (TopologicalSpace PUnit)

theorem continuous_comp [TopologicalSpace L] : ∀ x y z : Ends L,
    Continuous fun p : (x ⟶ y) × (y ⟶ z) => p.1 ≫ p.2
  | source, source, _ => continuous_snd
  | source, target, target => continuous_fst
  | source, target, source => continuous_of_const fun p => p.2.elim
  | target, target, _ => continuous_snd
  | target, source, _ => continuous_of_const fun p => p.1.elim

theorem eq_target : ∀ {x y : Ends L}, (x ⟶ y) → x = target → y = target
  | target, target, _, _ => rfl
  | target, source, f, _ => f.elim

theorem eq_source : ∀ {x y : Ends L}, (x ⟶ y) → y = source → x = source
  | source, source, _, _ => rfl
  | target, source, f, _ => f.elim

/-- The point of `L` that a map from `source` to `target` is. -/
def point : ∀ {x y : Ends L}, (x ⟶ y) → x = source → y = target → L
  | source, target, f, _, _ => f

theorem hom_ext : ∀ {x y : Ends L} {f g : x ⟶ y},
    (∀ hx hy, point f hx hy = point g hx hy) → f = g
  | source, target, _, _, h => h rfl rfl
  | target, source, f, _, _ => f.elim
  | source, source, _, _, _ => rfl
  | target, target, _, _, _ => rfl

theorem point_comp {w x y z : Ends L} (f : w ⟶ x) (g : x ⟶ y) (k : y ⟶ z) (hx : x = source)
    (hy : y = target) : point (f ≫ g ≫ k) (eq_source f hx) (eq_target k hy) = point g hx hy := by
  subst hx hy
  cases w <;> cases z <;> first | rfl | exact f.elim | exact k.elim

theorem point_comp_eqToHom {x y z : Ends L} (f : x ⟶ y) (e : y = z) (hx : x = source)
    (hz : z = target) : point (f ≫ eqToHom e) hx hz = point f hx (e.trans hz) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

theorem point_eqToHom_comp {x y z : Ends L} (e : x = y) (f : y ⟶ z) (hx : x = source)
    (hz : z = target) : point (eqToHom e ≫ f) hx hz = point f (e.symm.trans hx) hz := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- The value at the height `s` over a map of the category: `h (f, s)` over the points `f` of `L`,
and `p` and `q` over the identities. -/
def value (h : L × unitInterval → Y) (p q : Y) : ∀ {x y : Ends L}, (x ⟶ y) → unitInterval → Y
  | source, target, f, s => h (f, s)
  | target, source, f, _ => f.elim
  | source, source, _, _ => p
  | target, target, _, _ => q

theorem value_comp {h : L × unitInterval → Y} {p q : Y} (h₀ : ∀ f, h (f, 0) = p)
    (h₁ : ∀ f, h (f, 1) = q) {w x y z : Ends L} (f : w ⟶ x) (g : x ⟶ y) (k : y ⟶ z)
    {s : unitInterval} (hx : x = target → s = 1) (hy : y = source → s = 0) :
    value h p q (f ≫ g ≫ k) s = value h p q g s := by
  cases w <;> cases x <;> cases y <;> cases z <;>
    first
    | rfl
    | exact f.elim
    | exact g.elim
    | exact k.elim
    | (obtain rfl := hx rfl; exact h₁ _)
    | (obtain rfl := hy rfl; exact h₀ _)

theorem value_eq_apply {h : L × unitInterval → Y} {p q : Y} {x y : Ends L} (f : x ⟶ y)
    (hx : x = source) (hy : y = target) (s : unitInterval) :
    value h p q f s = h (point f hx hy, s) := by
  subst hx hy
  rfl

theorem value_eq_left {h : L × unitInterval → Y} {p q : Y} {x y : Ends L} (f : x ⟶ y)
    (hy : y = source) (s : unitInterval) : value h p q f s = p := by
  subst hy
  cases x
  · rfl
  · exact f.elim

theorem value_eq_right {h : L × unitInterval → Y} {p q : Y} {x y : Ends L} (f : x ⟶ y)
    (hx : x = target) (s : unitInterval) : value h p q f s = q := by
  subst hx
  cases y
  · exact f.elim
  · rfl

/-- The value depends continuously on the paths, the map and the height. -/
theorem continuous_value [TopologicalSpace L] [TopologicalSpace Y] {K : CompHaus.{0}} :
    ∀ {x y : Ends L} {g : K → (x ⟶ y)} {s : K → unitInterval}, Continuous g → Continuous s →
      Continuous fun z : SuspensionMap L Y × K =>
        value z.1.1.1 z.1.1.2.1 z.1.1.2.2 (g z.2) (s z.2)
  | source, target, g, s, hg, hs =>
    (MapSpace.continuous_iff (f := fun x : SuspensionMap L Y => x.1.1)).1
      (continuous_fst.comp continuous_subtype_val) ⟨fun k => (g k, s k), hg.prodMk hs⟩
  | target, source, g, _, _, _ => continuous_of_const fun z => (g z.2).elim
  | source, source, _, _, _, _ =>
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  | target, target, _, _, _, _ =>
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))

/-- The number `a` for the object `target`, and zero for `source`. -/
def weight (a : ℝ) : Ends L → ℝ
  | source => 0
  | target => a

theorem weight_le {a : ℝ} (ha : 0 ≤ a) : ∀ x : Ends L, 0 ≤ weight a x ∧ weight a x ≤ a
  | source => ⟨le_rfl, ha⟩
  | target => ⟨ha, le_rfl⟩

/-- The sum of the coordinates of a point of a simplex that belong to the object `target`. -/
def height {n : ℕ} (E : Fin (n + 1) → Ends L) (t : stdSimplex ℝ (Fin (n + 1))) : unitInterval :=
  ⟨∑ i, weight (t i) (E i), Finset.sum_nonneg fun i _ => (weight_le (stdSimplex.zero_le t i) _).1,
    (Finset.sum_le_sum fun i _ => (weight_le (stdSimplex.zero_le t i) _).2).trans
      (stdSimplex.sum_eq_one t).le⟩

theorem continuous_height {n : ℕ} (E : Fin (n + 1) → Ends L) : Continuous (height E) := by
  refine .subtype_mk (continuous_finsetSum _ fun i _ => ?_) _
  cases E i
  · exact continuous_const
  · exact (continuous_apply i).comp continuous_subtype_val

theorem height_map {k n : ℕ} (E : Fin (n + 1) → Ends L) (α : Fin (k + 1) → Fin (n + 1))
    (t : stdSimplex ℝ (Fin (k + 1))) : height E (stdSimplex.map α t) = height (E ∘ α) t := by
  refine Subtype.ext ?_
  change ∑ i, weight (FunOnFinite.linearMap ℝ ℝ α ⇑t i) (E i) = ∑ i, weight (t i) (E (α i))
  simp only [FunOnFinite.linearMap_apply_apply]
  rw [← Finset.sum_fiberwise Finset.univ α]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun j hj => show weight (t j) (E (α j)) = weight (t j) (E i) by
    rw [(Finset.mem_filter.1 hj).2]]
  cases E i
  · exact Finset.sum_const_zero.symm
  · rfl

theorem height_eq_one {n : ℕ} {E : Fin (n + 1) → Ends L} (hE : ∀ i, E i = target)
    (t : stdSimplex ℝ (Fin (n + 1))) : height E t = 1 :=
  Subtype.ext ((Finset.sum_congr rfl fun i _ => by rw [hE i]; rfl).trans
    (stdSimplex.sum_eq_one t))

theorem height_eq_zero {n : ℕ} {E : Fin (n + 1) → Ends L} (hE : ∀ i, E i = source)
    (t : stdSimplex ℝ (Fin (n + 1))) : height E t = 0 :=
  Subtype.ext (show ∑ i, weight (t i) (E i) = 0 from
    Finset.sum_eq_zero fun i _ => by rw [hE i]; rfl)

/-- Both objects, in their order. -/
def pairObj : Fin 2 → Ends L
  | 0 => source
  | 1 => target

/-- The number of an object. -/
def level : Ends L → Fin 2
  | source => 0
  | target => 1

theorem level_monotone : ∀ {x y : Ends L}, (x ⟶ y) → level x ≤ level y
  | source, _, _ => Fin.zero_le _
  | target, target, _ => le_rfl
  | target, source, f => f.elim

theorem pairObj_level : ∀ x : Ends L, pairObj (level x) = x
  | source => rfl
  | target => rfl

/-- The point `(1 - s, s)` of the interval. -/
def edge (s : unitInterval) : stdSimplex ℝ (Fin 2) :=
  ⟨![1 - (s : ℝ), s], fun i => by fin_cases i <;> simp [s.2.1, s.2.2], by simp⟩

theorem continuous_edge : Continuous edge :=
  .subtype_mk (continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val) _

theorem edge_zero : edge 0 = stdSimplex.vertex 0 :=
  Subtype.ext (funext fun i => by fin_cases i <;> simp [edge])

theorem edge_one : edge 1 = stdSimplex.vertex 1 :=
  Subtype.ext (funext fun i => by fin_cases i <;> simp [edge])

theorem height_pairObj (s : unitInterval) : height (L := L) pairObj (edge s) = s := by
  refine Subtype.ext ?_
  change ∑ i : Fin 2, weight (edge s i) (pairObj (L := L) i) = s
  rw [Fin.sum_univ_two]
  exact zero_add _

/-- A simplex lies over the interval by its height. -/
theorem map_level {n : ℕ} (E : Fin (n + 1) → Ends L) (t : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map (level ∘ E) t = edge (height E t) := by
  have h₁ : stdSimplex.map (level ∘ E) t 1 = (height E t : ℝ) := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if level (E i) = 1 then t i else 0) = weight (t i) (E i)
    cases E i <;> rfl
  have h₀ : stdSimplex.map (level ∘ E) t 0 = 1 - (height E t : ℝ) := by
    rw [← h₁, eq_sub_iff_add_eq, stdSimplex.add_eq_one]
  exact DFunLike.ext _ _ fun i => by
    fin_cases i
    · exact h₀
    · exact h₁

end Ends

end ComplementaryLemmas
