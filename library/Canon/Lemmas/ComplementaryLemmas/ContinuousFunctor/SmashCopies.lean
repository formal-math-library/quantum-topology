import Canon.AlgebraicTopology.Spectrum.Symmetric.GradedHom
import Canon.Lemmas.ComplementaryLemmas.ContinuousFunctor.Copies

/-!
# The wedge of countably many copies of a smash product

The functor of two variables which sends based spaces `K` and `L` to the wedge of countably many
copies of `K ∧ L` carries continuous families of maps of each variable to continuous families.  Its
evaluation map is not jointly continuous in the first variable.

## Main statements

* `ComplementaryLemmas.smashFunctor`: the smash product as a functor of two variables.
* `ComplementaryLemmas.continuous_smashMap_left`, `ComplementaryLemmas.continuous_smashMap_right`: it carries
  continuous families to continuous families.
* `ComplementaryLemmas.not_continuous_smashCopies_eval`: the evaluation of the wedge of copies of `K ∧ L`
  is not jointly continuous. -/

universe u

open CategoryTheory Topology OnePoint PointedTop

noncomputable section

namespace ComplementaryLemmas

/-- The smash product of based spaces as a functor of two variables. -/
def smashFunctor : PointedTop.{u} × PointedTop.{u} ⥤ PointedTop.{u} where
  obj K := K.1.smashProduct K.2
  map f := smashMap f.1 f.2
  map_id _ := Subtype.ext (ContinuousMap.ext fun p => Quot.inductionOn p fun _ => rfl)
  map_comp _ _ := Subtype.ext (ContinuousMap.ext fun p => Quot.inductionOn p fun _ => rfl)

variable {K K' L L' : PointedTop.{u}} {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]

/-- The smash product carries continuous families of maps of the first variable to continuous
families. -/
theorem continuous_smashMap_left {f : T → (K ⟶ K')}
    (hf : Continuous fun p : T × K => (f p.1).1 p.2) :
    Continuous fun p : T × K.smashProduct L => (smashMap (f p.1) (𝟙 L)).1 p.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
    (f := fun p : T × (K × L) => ((f p.1).1 p.2.1, p.2.2)) ?_)
  exact (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- The smash product carries continuous families of maps of the second variable to continuous
families. -/
theorem continuous_smashMap_right {f : T → (L ⟶ L')}
    (hf : Continuous fun p : T × L => (f p.1).1 p.2) :
    Continuous fun p : T × K.smashProduct L => (smashMap (𝟙 K) (f p.1)).1 p.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
    (f := fun p : T × (K × L) => (p.2.1, (f p.1).1 p.2.2)) ?_)
  exact (continuous_fst.comp continuous_snd).prodMk
    (hf.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- The inclusion `x ↦ x ∧ l` of `K` into `K ∧ L`. -/
def smashWith (K : PointedTop.{u}) {L : PointedTop.{u}} (l : L) : K ⟶ K.smashProduct L :=
  ⟨⟨fun x => SmashProduct.mk K.base L.base x l,
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩,
    Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩

open Classical in
/-- For a discrete based space `L` and a point `l` which is not the base point, the retraction of
`K ∧ L` to `K` which sends `x ∧ l` to `x` and the other points to the base point. -/
def smashRetraction (K : PointedTop.{u}) {L : PointedTop.{u}} [DiscreteTopology L] {l : L}
    (hl : l ≠ L.base) : K.smashProduct L ⟶ K :=
  ⟨⟨Quot.lift (fun p : K × L => if p.2 = l then p.1 else K.base) (by
      have key : ∀ p : K × L, p.1 = K.base ∨ p.2 = L.base →
          (if p.2 = l then p.1 else K.base) = K.base := by
        rintro ⟨x, y⟩ (rfl | rfl)
        · exact ite_self _
        · exact if_neg hl.symm
      exact fun p q h => (key p h.1).trans (key q h.2).symm),
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun y => by
      by_cases h : y = l
      · simp only [h, if_true]
        exact continuous_id
      · simp only [h, if_false]
        exact continuous_const)⟩,
    ite_self _⟩

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]

/-- The evaluation map of the functor `K ↦ ⋁ (K ∧ L)` (countably many copies), for a discrete based
space `L` with more than one point, is not jointly continuous, for the product topology, on the
based self-maps of the sphere. -/
theorem not_continuous_smashCopies_eval [DiscreteTopology L] {l : L} (hl : l ≠ L.base) :
    ¬ Continuous fun p : SelfMaps E × copies ((sphereOf E).smashProduct L) =>
      (copiesMap (smashMap (K := sphereOf E) (K' := sphereOf E) p.1 (𝟙 L))).1 p.2 := by
  intro h
  have h' := h.comp (continuous_id.prodMap (copiesMap (smashWith (sphereOf E) l)).1.continuous)
  refine not_continuous_copies_eval E
    (((copiesMap (smashRetraction (sphereOf E) hl)).1.continuous.comp h').congr ?_)
  rintro ⟨f, x, n⟩
  exact congrArg (inCopy n) (if_pos rfl)

end ComplementaryLemmas
