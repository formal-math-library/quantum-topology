import Canon.Bordism.Higher.Interval
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Planar functions

The bisimplicial space of smooth functions `φ` of one real variable `x`, each regarded through the
function `y - φ x` on a rectangle of the plane, with intervals in both coordinates where the
rectangle may be cut. Every morphism of the framed bordism category can be pulled back along such
functions of the plane: the places where `y - φ x ≤ 0` go to its source, those where `1 ≤ y - φ x`
go to its target. So adjunctions between morphisms come from adjunctions between planar functions.

## Main definitions

* `AdditionalLemmas.PlanarSimplex a b l`: smooth families of such functions over the extended
  `l`-simplex, with `a + 1` intervals in the first coordinate and `b + 1` in the second.
* `AdditionalLemmas.PlanarSimplex.IsFall`, `AdditionalLemmas.PlanarSimplex.IsRise`: single steps.
* `AdditionalLemmas.planar`: the space of planar functions, as a functor of the two numbers of intervals.
* `AdditionalLemmas.planarCells`: the same as a bisimplicial space.
-/

open CategoryTheory Opposite HigherBord
open scoped ContDiff

namespace AdditionalLemmas

/-- The open rectangle spanned by two families of intervals. -/
def planarBox {a b l : ℕ} (I : IntSimplex a l) (J : IntSimplex b l) (s : ExtSimplex l) :
    Set (ℝ × ℝ) :=
  Set.Ioo (I.a 0 s) (I.b (Fin.last a) s) ×ˢ Set.Ioo (J.a 0 s) (J.b (Fin.last b) s)

/-- A smooth family of functions `φ s` on the real line, over the extended `l`-simplex, with
intervals in both coordinates of the plane. Over the intervals in the first coordinate `y - φ s x`
has no values between `0` and `1`, at the points `(x, y)` of the rectangle; over those in the second
coordinate the derivative of `φ s` is not zero where the value is between `0` and `1`. -/
@[ext]
structure PlanarSimplex (a b l : ℕ) where
  I : IntSimplex a l
  J : IntSimplex b l
  φ : ExtSimplex l → ℝ → ℝ
  isSmooth : ∃ Φ : (Fin (l + 1) → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ s x, Φ (s.1, x) = φ s x
  first_cut : ∀ s, ∀ z ∈ planarBox I J s, ∀ i, I.a i s ≤ z.1 → z.1 ≤ I.b i s →
    z.2 ≤ φ s z.1 ∨ φ s z.1 + 1 ≤ z.2
  second_cut : ∀ s, ∀ z ∈ planarBox I J s, ∀ j, J.a j s ≤ z.2 → z.2 ≤ J.b j s →
    z.2 ≤ φ s z.1 ∨ φ s z.1 + 1 ≤ z.2 ∨ deriv (φ s) z.1 ≠ 0

namespace PlanarSimplex

variable {a b a' b' l m : ℕ}

/-- Restriction of a family along the map of extended simplices induced by `f`. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (p : PlanarSimplex a b l) : PlanarSimplex a b m where
  I := p.I.spatial f
  J := p.J.spatial f
  φ s := p.φ (ExtSimplex.map f s)
  isSmooth := by
    obtain ⟨Φ, hΦ, h⟩ := p.isSmooth
    exact ⟨fun q => Φ (ExtSimplex.pushforward f q.1, q.2),
      hΦ.comp (((ExtSimplex.pushforward f).contDiff.comp contDiff_fst).prodMk contDiff_snd),
      fun s x => h (ExtSimplex.map f s) x⟩
  first_cut s := p.first_cut (ExtSimplex.map f s)
  second_cut s := p.second_cut (ExtSimplex.map f s)

theorem planarBox_reindex_subset (f : Fin (a' + 1) →o Fin (a + 1)) (g : Fin (b' + 1) →o Fin (b + 1))
    (I : IntSimplex a l) (J : IntSimplex b l) (s : ExtSimplex l) :
    planarBox (I.reindex f) (J.reindex g) s ⊆ planarBox I J s :=
  Set.prod_mono
    (Set.Ioo_subset_Ioo (I.a_mono _ _ (Fin.zero_le _) s) (I.b_mono _ _ (Fin.le_last _) s))
    (Set.Ioo_subset_Ioo (J.a_mono _ _ (Fin.zero_le _) s) (J.b_mono _ _ (Fin.le_last _) s))

/-- Selection of intervals along monotone maps. -/
def reindex (f : Fin (a' + 1) →o Fin (a + 1)) (g : Fin (b' + 1) →o Fin (b + 1))
    (p : PlanarSimplex a b l) : PlanarSimplex a' b' l where
  I := p.I.reindex f
  J := p.J.reindex g
  φ := p.φ
  isSmooth := p.isSmooth
  first_cut s z hz i := p.first_cut s z (planarBox_reindex_subset f g _ _ s hz) (f i)
  second_cut s z hz j := p.second_cut s z (planarBox_reindex_subset f g _ _ s hz) (g j)

/-- A planar function falls from its first interval to its last one: on the way it does not rise,
and `y - φ x` goes from the values below `0` to those above `1`. -/
structure IsFall (p : PlanarSimplex 1 0 0) : Prop where
  first : ∀ s, ∀ z ∈ planarBox p.I p.J s, z.1 ≤ p.I.b 0 s → z.2 ≤ p.φ s z.1
  last : ∀ s, ∀ z ∈ planarBox p.I p.J s, p.I.a 1 s ≤ z.1 → p.φ s z.1 + 1 ≤ z.2
  deriv_nonpos : ∀ s, ∀ z ∈ planarBox p.I p.J s, deriv (p.φ s) z.1 ≤ 0

/-- A planar function rises from its first interval to its last one: on the way it does not fall,
and `y - φ x` goes from the values above `1` to those below `0`. -/
structure IsRise (p : PlanarSimplex 1 0 0) : Prop where
  first : ∀ s, ∀ z ∈ planarBox p.I p.J s, z.1 ≤ p.I.b 0 s → p.φ s z.1 + 1 ≤ z.2
  last : ∀ s, ∀ z ∈ planarBox p.I p.J s, p.I.a 1 s ≤ z.1 → z.2 ≤ p.φ s z.1
  deriv_nonneg : ∀ s, ∀ z ∈ planarBox p.I p.J s, 0 ≤ deriv (p.φ s) z.1

end PlanarSimplex

/-- The space of planar functions, as a functor of the two numbers of intervals. -/
def planar : (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => PlanarSimplex K.unop.1.len K.unop.2.len L.unop.len
      map := fun f => TypeCat.ofHom (PlanarSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact PlanarSimplex.ext (IntSimplex.spatial_id p.I) (IntSimplex.spatial_id p.J)
          (funext fun s => congrArg p.φ (ExtSimplex.map_id s))
      map_comp := fun f g => by
        ext p : 3
        exact PlanarSimplex.ext (IntSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p.I)
          (IntSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p.J)
          (funext fun s => congrArg p.φ
            (ExtSimplex.map_comp g.unop.toOrderHom f.unop.toOrderHom s)) }
  map f :=
    { app := fun L => TypeCat.ofHom
        (PlanarSimplex.reindex f.unop.1.toOrderHom f.unop.2.toOrderHom)
      naturality := fun L L' g => rfl }
  map_id K := rfl
  map_comp f g := rfl

/-- The bisimplicial space of planar functions: the first direction composes along the first
coordinate, the second along the second. -/
def planarCells : SimplicialObject (SimplicialObject SSet.{0}) :=
  Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ planar)

end AdditionalLemmas
