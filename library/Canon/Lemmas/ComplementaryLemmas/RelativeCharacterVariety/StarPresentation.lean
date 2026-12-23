/-
Presentations of the fundamental groupoid of a simply connected marked surface.
-/
import Canon.Lemmas.ComplementaryLemmas.RelativeCharacterVariety.FreeGroupoidStar
import Canon.Skein.CharacterVariety.Relative.DiscreteModel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Presentations by stars

On a simply connected marked surface the paths from one of finitely many points to each of the
others generate the fundamental groupoid, without relations.
-/

noncomputable section

open Set CategoryTheory Quiver

namespace ComplementaryLemmas.SurfacePresentation

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type u} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} [SimplyConnectedSpace F]

/-- A path class between two points. -/
def somePath (x y : F) : (⟨x⟩ : FundamentalGroupoid F) ⟶ ⟨y⟩ :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y))

open Classical in
/-- The paths from `c` to the other points. -/
def starPaths {V : Finset F} (c v w : V) : Finset ((⟨v⟩ : FundamentalGroupoid F) ⟶ ⟨w⟩) :=
  if v = c ∧ w ≠ c then {somePath v.1 w.1} else ∅

theorem somePath_mem_starPaths {V : Finset F} {c w : V} (h : w ≠ c) :
    somePath c.1 w.1 ∈ starPaths c c w := by
  rw [starPaths, if_pos ⟨rfl, h⟩]
  exact Finset.mem_singleton_self _

theorem eq_of_mem_starPaths {V : Finset F} {c v w : V}
    {β : (⟨v⟩ : FundamentalGroupoid F) ⟶ ⟨w⟩} (h : β ∈ starPaths c v w) :
    v = c ∧ w ≠ c ∧ β = somePath v.1 w.1 := by
  by_cases hv : v = c ∧ w ≠ c
  · rw [starPaths, if_pos hv, Finset.mem_singleton] at h
    exact ⟨hv.1, hv.2, h⟩
  · rw [starPaths, if_neg hv] at h
    exact absurd h (Finset.notMem_empty _)

/-- The star of the paths from `c` to the other points. -/
abbrev StarQuiver {V : Finset F} (c : V) : Type u :=
  PathQuiver V (starPaths c)

/-- The point `c` as a vertex of its star. -/
def centre {V : Finset F} (c : V) : StarQuiver c :=
  c

/-- The edge of the star from `c` to another point. -/
def spoke {V : Finset F} {c : V} (v : StarQuiver c) (h : v ≠ centre c) : centre c ⟶ v :=
  ⟨somePath c.1 (Subtype.val v), somePath_mem_starPaths h⟩

open Classical in
/-- The arrow of the free groupoid on the star from `c` to a point. -/
def ray {V : Finset F} {c : V} (v : StarQuiver c) :
    (FreeGroupoid.of (StarQuiver c)).obj (centre c) ⟶ (FreeGroupoid.of (StarQuiver c)).obj v :=
  if h : v = centre c then eqToHom (congrArg (FreeGroupoid.of (StarQuiver c)).obj h.symm) else
    (FreeGroupoid.of (StarQuiver c)).map (spoke v h)

theorem ray_comp {V : Finset F} {c : V} {v w : StarQuiver c} (β : v ⟶ w) :
    ray v ≫ (FreeGroupoid.of (StarQuiver c)).map β = ray w := by
  obtain rfl : centre c = v := (eq_of_mem_starPaths β.2).1.symm
  obtain ⟨-, hw, hβ⟩ := eq_of_mem_starPaths β.2
  rw [ray, ray, dif_pos rfl, dif_neg (show w ≠ centre c from hw)]
  exact (Category.id_comp _).trans (congrArg (FreeGroupoid.of _).map (Subtype.ext hβ))

/-- The presentation of the fundamental groupoid of a simply connected marked surface by the paths
from one point to the others. -/
def ofStar (V : Finset F) (hV : ∀ a, ∃! v, v ∈ V ∧ v ∈ range (S.edge a)) (c : V) :
    SurfacePresentation S where
  V := V
  existsUnique_mem_edge := hV
  exists_joined x := ⟨c, c.2, PathConnectedSpace.joined _ _⟩
  G := starPaths c
  full := by
    exact ⟨fun {X Y} f => ⟨Groupoid.inv (ray X.as) ≫ ray Y.as,
      Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _⟩⟩
  RL _ _ := ∅
  ker_eq := by
    refine le_antisymm ((Subgroupoid.le_iff _ _).2 fun {v w} f hf => ?_) ?_
    · obtain ⟨h, -⟩ := (Subgroupoid.mem_ker_iff _ _).1 hf
      obtain rfl : v = w := congrArg (fun x => (⟨x⟩ : Quiver.FreeGroupoid (StarQuiver c)))
        (Subtype.ext (congrArg FundamentalGroupoid.as h))
      rw [FreeGroupoidStar.eq_of_star (ray (c := c)) ray_comp f (𝟙 v)]
      exact (Subgroupoid.generatedNormal_isNormal _).wide v
    · rw [Subgroupoid.IsNormal.generatedNormal_le _ (Subgroupoid.ker_isNormal _)]
      simp

end ComplementaryLemmas.SurfacePresentation
