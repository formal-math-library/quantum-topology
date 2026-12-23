import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.SumFamilies
import Canon.Lemmas.FurtherNotions.OneMember
import Canon.Lemmas.FurtherNotions.UnderlyingSpaces.Functor
import Mathlib.Algebra.Order.PUnit

/-!
# Functors on manifolds given by a property

A property of singular manifolds that passes along embeddings gives a functor from manifolds to the
chain `⊥ < 0 < ⊤`, with the value `⊤` where it holds and `0` where it fails.  Under addition the
least element of the chain is absorbing and `0 + ⊤ = ⊤`, so the functor is symmetric monoidal as
soon as a disjoint union has the property only if one of its parts has it.

## Main definitions and results

* `Checks.ExcisionAlone.Weight`: the chain.
* `Checks.ExcisionAlone.theory`: the functor of a property.
* `Checks.ExcisionAlone.isSymMonFunctor_theory`: when it is symmetric monoidal.
-/

open CategoryTheory Opposite Simplicial Topology InfinityCat BManifold
open Topology.SnglrFam (HomSimplex)

noncomputable section

namespace Checks.ExcisionAlone

/-- The chain `⊥ < 0 < ⊤` with an absorbing least element. -/
abbrev Weight : Type 1 := WithBot (WithTop PUnit.{2})

open Classical in
/-- The greatest weight for a true proposition, the weight `0` for a false one. -/
def weight (x : Prop) : Weight := if x then ⊤ else 0

theorem weight_of_true {x : Prop} (h : x) : weight x = ⊤ := if_pos h

theorem weight_of_false {x : Prop} (h : ¬ x) : weight x = 0 := if_neg h

theorem weight_nonneg (x : Prop) : 0 ≤ weight x := by
  by_cases h : x
  · rw [weight_of_true h]; exact le_top
  · rw [weight_of_false h]

theorem weight_mono {x y : Prop} (h : x → y) : weight x ≤ weight y := by
  by_cases hx : x
  · rw [weight_of_true hx, weight_of_true (h hx)]
  · exact weight_of_false hx ▸ weight_nonneg y

section Push

variable {m k : ℕ} {α : Fin m → Option (Fin k)} {x : Fin m → Prop} {b : Fin k} {y : Prop}

theorem push_weight_le (h : ∀ a, α a = some b → x a → y) :
    SumFam.push α (fun a => weight (x a)) b ≤ weight y := by
  by_cases hy : y
  · exact weight_of_true hy ▸ le_top
  · refine (Finset.sum_eq_zero fun a _ => ?_).le.trans (weight_nonneg y)
    split_ifs with ha
    · exact weight_of_false fun h' => hy (h a ha h')
    · rfl

theorem le_push_weight (h : y → ∃ a, α a = some b ∧ x a) :
    weight y ≤ SumFam.push α (fun a => weight (x a)) b := by
  have h₀ : ∀ a ∈ Finset.univ, 0 ≤ if α a = some b then weight (x a) else 0 := fun a _ => by
    split_ifs
    exacts [weight_nonneg _, le_rfl]
  by_cases hy : y
  · obtain ⟨a, ha, hx⟩ := h hy
    refine le_trans ?_ (Finset.single_le_sum h₀ (Finset.mem_univ a))
    rw [if_pos ha, weight_of_true hx]
    exact le_top
  · exact weight_of_false hy ▸ Finset.sum_nonneg h₀

end Push

variable (p : SnglrInfty → Prop) (hp : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → p X → p Y)

/-- The weights of the members of a family of singular manifolds. -/
def weights : SnglrFam ⥤ SumFam Weight where
  obj X := ⟨X.card, fun i => weight (p (X.mem i))⟩
  map f := ⟨f.index, fun b => push_weight_le fun a h => hp (f.map a b h)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

theorem isConstantOnEdges_weights : CoherentNerve.IsConstantOnEdges (weights p hp) :=
  fun _ _ _ => Subtype.ext rfl

/-- The weights of the members, on the coherent nerve. -/
def weightMap : snglrTensorNerve ⟶ nerve (SumFam Weight) where
  app d := TypeCat.ofHom fun S =>
    CoherentNerve.toNerveApp (isConstantOnEdges_weights p hp) d.unop.len S
  naturality _ _ θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (isConstantOnEdges_weights p hp) θ.unop S

theorem weightMap_comp_proj : weightMap p hp ≫ SumFam.proj Weight = snglrTensorNerve.proj :=
  rfl

/-- On chains of embeddings the weights are those of the ordinary functor. -/
theorem ofNerve_comp_weightMap :
    CoherentNerve.ofNerve SnglrFam ≫ weightMap p hp = nerveMap (weights p hp) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun S => ?_
  exact CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_weights p hp) m.unop.len _

/-- The weight of a singular manifold. -/
def weightOf : SnglrInfty ⥤ JoinFam.Fibre Weight 1 where
  obj X := ⟨fun _ => weight (p X)⟩
  map a := ⟨fun _ => weight_mono (hp a)⟩

/-- On families with one member the weights are the weight of the member. -/
theorem nerveMap_single_comp_weightMap :
    nerveMap FurtherNotions.OneMember.single ≫ CoherentNerve.ofNerve SnglrFam ≫ weightMap p hp =
      (nerveMap (weightOf p hp) ≫ (SumFam.fibreIso 1).hom) ≫
        (underlying (SumFam.proj Weight)).ι := by
  rw [ofNerve_comp_weightMap]
  change nerveMap (FurtherNotions.OneMember.single ⋙ weights p hp) =
    nerveMap (weightOf p hp ⋙ SumFam.fibreIncl 1)
  refine congrArg (fun F => nerveMap F) (CategoryTheory.Functor.hext (fun _ => rfl)
    fun _ _ _ => heq_of_eq (Subtype.ext ?_))
  funext i
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)
  [IsManifoldProperty P]

/-- The functor on manifolds given by a property. -/
def theory : mfldTensor B P ⟶ nerve (SumFam Weight) :=
  alongMembers.toBase _ _ _ ≫ weightMap p hp

/-- The functor is symmetric monoidal if a disjoint union has the property only when a part has
it. -/
theorem isSymMonFunctor_theory (hs : ∀ {X Y : SnglrFam} (g : X ⟶ Y), SnglrFam.IsExhaustive g →
    ∀ j, p (Y.mem j) → ∃ i, HomSimplex.index g i = some j ∧ p (X.mem i)) :
    IsSymMonFunctor (mfldTensor.proj B P) (SumFam.proj Weight) (theory p hp B P) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨w, hs', hw, hwc, X, Y, g, hg, hwg⟩ :=
    FurtherNotions.UnderlyingSpaces.exists_isExhaustive_lift B P ((mfldTensor B P).δ 1 e)
      ((mfldTensor.proj B P).app _ e) (SSet.δ_naturality_apply _ 1 e).symm
  refine isCoCartesianEdge_app_of_same_source (isCoCartesianFibration_mfldTensor B P)
    (SumFam.isSymmetricMonoidal_proj Weight).isCoCartesianFibration.1 he hwc hs'.symm hw ?_
  have h : (theory p hp B P).app _ w = ComposableArrows.mk₁ ((weights p hp).map g) :=
    (congrArg ((weightMap p hp).app (op ⦋1⦌)) hwg).trans
      (CoherentNerve.toNerveApp_ofNerve_mk₁ (isConstantOnEdges_weights p hp) g)
  rw [h]
  exact (SumFam.isCoCartesianEdge_iff _).2 fun b => le_push_weight (hs g hg b)

end Checks.ExcisionAlone
