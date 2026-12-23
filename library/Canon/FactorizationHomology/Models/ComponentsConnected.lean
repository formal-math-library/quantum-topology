import Canon.FactorizationHomology.CollarGluing.Sanity
import Canon.FactorizationHomology.Excision
import Canon.FactorizationHomology.Manifold.Sanity
import Canon.Lemmas.FactorizationHomology.Components
import Canon.Lemmas.FactorizationHomology.FinsuppColimit

/-!
# Excision over the connected pieces alone is not ⊗-excision

The diagram of ⊗-excision is indexed by all disc-like open subsets of the interval, the
disjoint unions of basic subintervals included.  Over the single basic subintervals alone the
colimit of the values is a pushout of the values on the two pieces over the value on the
collar.  With values in sets under the cartesian product the two differ: for a commutative
monoid `A` and the two-point manifold cut into its points, the functor `M ↦ (π₀ M →₀ A)` has
the value `A × A`, while the values on the preimages of the single basic subintervals are `A`
over each end and a point over the collar, and their pushout is `A` and `A` joined at zero.

## Main definitions and results

* `FactorizationHomology.twoPoints`, `FactorizationHomology.twoPointsCut`: the two-point
  manifold of dimension `0` and the function with the values `-1` and `1` on it.
* `FactorizationHomology.IsExcisive.connectedIndex n f`: the disc-like sets that are single
  basic subintervals.
* `FactorizationHomology.isEmpty_isColimit_finsupp_components_connected`: over them alone, the
  sets `π₀ (f ⁻¹' J) →₀ A` for the cut two-point manifold do not have `π₀ M →₀ A` as their
  colimit, for non-trivial `A`.
-/

open CategoryTheory Limits

namespace FactorizationHomology

/-- The two-point manifold of dimension `0`. -/
def twoPoints : Mfld.{0} 0 :=
  ⟨TopCat.of Bool, isFinitaryManifold_zero_iff.2 ⟨inferInstanceAs (Finite Bool),
    inferInstanceAs (DiscreteTopology Bool)⟩⟩

/-- The function on the two-point manifold with the value `-1` at one point and `1` at the
other. -/
def twoPointsCut : C(twoPoints, ℝ) :=
  ⟨fun b : Bool => cond b 1 (-1), continuous_of_discreteTopology (α := Bool)⟩

/-- The disc-like sets with finitary preimage that are connected: the single basic
subintervals. -/
def IsExcisive.connectedIndex (n : ℕ) {M : Mfld.{0} n} (f : C(M, ℝ)) :
    ObjectProperty (IsExcisive.DiscLikeIndex n f) :=
  fun X => IsExcisive.IsCollarInterval X.down.1

/-- The value of the cut function at a point of the two-point manifold. -/
theorem twoPointsCut_apply (b : Bool) : twoPointsCut b = cond b 1 (-1) :=
  rfl

/-- The cut function of the two-point manifold takes the value `-1` or the value `1`. -/
theorem twoPointsCut_eq (x : twoPoints) : twoPointsCut x = -1 ∨ twoPointsCut x = 1 := by
  rcases (x : Bool) with _ | _
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The function on the two-point manifold with the values `-1` and `1` is a collar-gluing,
with empty collar. -/
theorem isCollarGluing_twoPointsCut : IsCollarGluing 0 twoPointsCut := by
  have h1 : ∀ x, twoPointsCut x ∈ Set.Icc (-1 : ℝ) 1 := fun x => by
    rcases twoPointsCut_eq x with h | h <;> rw [h] <;> constructor <;> norm_num
  have h0 : IsEmpty (twoPointsCut ⁻¹' {(0 : ℝ)}) :=
    ⟨fun x => by rcases twoPointsCut_eq x.1 with h | h <;> have := x.2 <;>
      rw [Set.mem_preimage, h] at this <;> norm_num at this⟩
  have h2 : IsEmpty (twoPointsCut ⁻¹' Set.Ioo (-1 : ℝ) 1) :=
    ⟨fun x => by rcases twoPointsCut_eq x.1 with h | h <;> have := x.2 <;>
      rw [Set.mem_preimage, h] at this <;> norm_num at this⟩
  exact isCollarGluing_of_homeomorph _ twoPoints.2.isManifold h1 ⟨ChartedSpace.empty _ _⟩
    Homeomorph.empty fun x => h2.elim x

/-- On the two-point manifold, the connected components of two points agree only if the
points do. -/
theorem twoPoints_mk_injective :
    Function.Injective (ConnectedComponents.mk : twoPoints → ConnectedComponents twoPoints) := by
  intro x y h
  have h' := ConnectedComponents.coe_eq_coe.1 h
  have : TotallyDisconnectedSpace twoPoints := inferInstanceAs (TotallyDisconnectedSpace Bool)
  rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h'
  exact Set.singleton_eq_singleton_iff.1 h'

/-- Among the disc-like sets with finitary preimage under the cut function of the two-point
manifold there is a single basic subinterval. -/
theorem nonempty_connectedIndex_twoPointsCut :
    Nonempty (IsExcisive.connectedIndex 0 twoPointsCut).FullSubcategory := by
  have hfin : IsFinitaryManifold 0 (twoPointsCut ⁻¹' Set.Ico (-1 : ℝ) 1) :=
    isFinitaryManifold_zero_iff.2
      ⟨inferInstanceAs (Finite {b : Bool // b ∈ twoPointsCut ⁻¹' Set.Ico (-1 : ℝ) 1}),
        inferInstanceAs (DiscreteTopology {b : Bool // b ∈ twoPointsCut ⁻¹' Set.Ico (-1 : ℝ) 1})⟩
  have hI : IsExcisive.IsCollarInterval (Set.Ico (-1 : ℝ) 1) :=
    Or.inl ⟨1, by norm_num, le_rfl, rfl⟩
  exact ⟨⟨⟨⟨Set.Ico (-1 : ℝ) 1, ⟨1, fun _ => Set.Ico (-1 : ℝ) 1, fun _ => hI,
    fun i j hij => (hij (Subsingleton.elim i j)).elim, (Set.iUnion_const _).symm⟩, hfin⟩⟩, hI⟩⟩

/-- For a non-trivial commutative monoid `A` and the two-point manifold cut into its points,
the sets `π₀ (f ⁻¹' J) →₀ A` over the single basic subintervals `J` do not have the set
`π₀ M →₀ A` as their colimit: every leg lands in the functions supported at one of the two
points, since a basic subinterval does not contain both end points of `[-1, 1]`, and the
function with a non-zero value at both points is not reached. -/
theorem isEmpty_isColimit_finsupp_components_connected (A : Type) [AddCommMonoid A]
    [Nontrivial A] :
    IsEmpty (IsColimit ((Mfld.components 0 ⋙ finsuppFunctor A).mapCocone
      ((IsExcisive.preimageCocone 0 twoPointsCut).whisker
        (IsExcisive.connectedIndex 0 twoPointsCut).ι))) := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc
    (Finsupp.single (ConnectedComponents.mk (false : Bool)) a +
      Finsupp.single (ConnectedComponents.mk (true : Bool)) a)
  have key : ∀ t : Bool, twoPointsCut t ∉ j.obj.down.1 → False := by
    intro t ht
    have hr : ConnectedComponents.mk (t : twoPoints) ∉ Set.range
        ((Mfld.components 0).map ((IsExcisive.preimageCocone 0 twoPointsCut).ι.app j.obj)) := by
      rintro ⟨c₀, hc₀⟩
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c₀
      have hz : z.1 = t := twoPoints_mk_injective hc₀
      exact ht (hz ▸ z.2)
    have h0 := Finsupp.mapDomain_of_notMem_range y _ hr
    have h1 : (Finsupp.single (ConnectedComponents.mk (false : Bool)) a +
        Finsupp.single (ConnectedComponents.mk (true : Bool)) a :
          ConnectedComponents twoPoints →₀ A) (ConnectedComponents.mk (t : twoPoints)) = 0 :=
      hy ▸ h0
    have hne : (ConnectedComponents.mk (false : Bool) : ConnectedComponents twoPoints) ≠
        ConnectedComponents.mk (true : Bool) := fun h =>
      Bool.noConfusion (twoPoints_mk_injective h)
    cases t
    · rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
      have e : (Finsupp.single (ConnectedComponents.mk (true : Bool)) a :
          ConnectedComponents twoPoints →₀ A) (ConnectedComponents.mk (false : Bool)) = 0 :=
        Finsupp.single_eq_of_ne hne
      exact ha ((add_zero a).symm.trans ((congrArg (fun b => a + b) e.symm).trans h1))
    · rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
      have e : (Finsupp.single (ConnectedComponents.mk (false : Bool)) a :
          ConnectedComponents twoPoints →₀ A) (ConnectedComponents.mk (true : Bool)) = 0 :=
        Finsupp.single_eq_of_ne hne.symm
      exact ha ((zero_add a).symm.trans ((congrArg (fun b => b + a) e.symm).trans h1))
  have hj : IsExcisive.IsCollarInterval j.obj.down.1 := j.property
  rcases hj with ⟨a', -, ha', hJ⟩ | ⟨a', b', ha', -, -, hJ⟩ | ⟨b', hb', -, hJ⟩
  · exact key true (by rw [hJ]; exact fun h => absurd h.2 (not_lt.2 ha'))
  · exact key false (by rw [hJ]; exact fun h => absurd h.1 (not_lt.2 ha'))
  · exact key false (by rw [hJ]; exact fun h => absurd h.1 (not_lt.2 hb'))

end FactorizationHomology
