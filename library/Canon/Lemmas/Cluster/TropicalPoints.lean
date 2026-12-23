/-
Tropical points of cluster varieties along paths of mutations.
-/
import Canon.Cluster.DonaldsonThomas
import Canon.Cluster.FeedPoints
import Canon.Cluster.TropicalARun
import Canon.Lemmas.Cluster.MaxPlus

/-!
# Tropical points of cluster varieties along paths of mutations

A cluster transformation carries the points of the cluster tori of a seed with values in a semifield
to those of another seed.  With values in the tropical integers, whose sum is the minimum, the
coordinates change by `Cluster.tropicalARun` and `Cluster.tropicalXRun`.  When the sum is the
maximum they change by the same rules up to the sign of all coordinates.

## Main results

* `Cluster.aPointEquiv_trop`, `Cluster.xPointEquiv_trop`: the minimum.
* `Cluster.aPointEquiv_maxPlus`, `Cluster.xPointEquiv_maxPlus`: the maximum.
-/

open Multiplicative Tropical ClusterAlgebra

namespace Cluster

open RationalFeed ensemblePoints ClusterTransformation

universe u

variable {I : Type u} [Fintype I]

/-- The cluster transformation `c` followed by the mutations of the list, the first one first. -/
noncomputable def RationalFeed.ClusterTransformation.mutateAlong {f : RationalFeed I} :
    {g : RationalFeed I} → ClusterTransformation f g → List I →
      Σ g : RationalFeed I, ClusterTransformation f g
  | g, c, [] => ⟨g, c⟩
  | _, c, k :: ks => mutateAlong (c.mutate k) ks

/-- The cluster transformation of `f` that consists of the mutations of the list, the first one
first. -/
noncomputable def RationalFeed.mutations (f : RationalFeed I) (ks : List I) :
    Σ g : RationalFeed I, ClusterTransformation f g :=
  mutateAlong nil ks

variable [DecidableEq I] {P : Type*} [CoefficientSemifield P] {φ : Multiplicative ℤ →* P}

private theorem mutation_ε (f : RationalFeed I) (k : I) :
    (mutation f k).ε = matrixMutation id f.ε k := by
  ext a b
  simp [mutation, mutationMatrix, matrixMutation]

/-- A map of the tropical integers to a semifield respects the mutations of the points of the
`A`-tori. -/
theorem mutateAPoint_map (hφ : ∀ a b : ℤ, φ (ofAdd (min a b)) = φ (ofAdd a) + φ (ofAdd b))
    (g : RationalFeed I) (k : I) (a : I → ℤ) :
    mutateAPoint g k (fun i => φ (ofAdd (a i))) =
      fun i => φ (ofAdd (tropicalAMutation g.ε k a i)) := by
  have h : ∀ e : I → ℤ, ∏ᶠ j, φ (ofAdd (a j)) ^ (e j).toNat =
      φ (ofAdd (∑ j, max (e j) 0 * a j)) := fun e => by
    rw [finprod_eq_prod_of_fintype, ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Int.toNat_eq_max]
  funext i
  simp only [mutateAPoint, tropicalAMutation, Function.update_apply]
  split_ifs with hi
  · rw [h, h, ofAdd_add, map_mul, hφ, ofAdd_neg, map_inv]
  · rfl

/-- A map of the tropical integers to a semifield respects the mutations of the points of the
`X`-tori. -/
theorem mutateXPoint_map (hφ : ∀ a b : ℤ, φ (ofAdd (min a b)) = φ (ofAdd a) + φ (ofAdd b))
    (g : RationalFeed I) (k : I) (x : I → ℤ) :
    mutateXPoint g k (fun i => φ (ofAdd (x i))) =
      fun i => φ (ofAdd (tropicalXMutation g.ε k x i)) := by
  have h : ∀ m n : ℤ, φ (ofAdd (m * n)) = φ (ofAdd n) ^ m := fun m n => by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul]
  funext i
  simp only [mutateXPoint, tropicalXMutation]
  split_ifs with hi
  · rw [ofAdd_neg, map_inv]
  · rw [sub_eq_add_neg, ofAdd_add, map_mul, ← neg_mul, h, hφ, h, ofAdd_zero, map_one]

/-- A map of the tropical integers to a semifield respects the mutations of a list. -/
theorem aPointEquiv_map (hφ : ∀ a b : ℤ, φ (ofAdd (min a b)) = φ (ofAdd a) + φ (ofAdd b))
    {f : RationalFeed I} (ks : List I) {g : RationalFeed I} (c : ClusterTransformation f g)
    {a b : I → ℤ} (h : aPointEquiv P c (fun i => φ (ofAdd (a i))) = fun i => φ (ofAdd (b i))) :
    aPointEquiv P (mutateAlong c ks).2 (fun i => φ (ofAdd (a i))) =
      fun i => φ (ofAdd (tropicalARun g.ε ks b i)) := by
  induction ks generalizing g b with
  | nil => exact h
  | cons k ks ih =>
    refine (ih (c.mutate k) (b := tropicalAMutation g.ε k b) ?_).trans ?_
    · exact (congrArg (mutateAPoint g k) h).trans (mutateAPoint_map hφ g k b)
    · rw [mutation_ε]
      rfl

/-- A map of the tropical integers to a semifield respects the mutations of a list. -/
theorem xPointEquiv_map (hφ : ∀ a b : ℤ, φ (ofAdd (min a b)) = φ (ofAdd a) + φ (ofAdd b))
    {f : RationalFeed I} (ks : List I) {g : RationalFeed I} (c : ClusterTransformation f g)
    {x y : I → ℤ} (h : xPointEquiv P c (fun i => φ (ofAdd (x i))) = fun i => φ (ofAdd (y i))) :
    xPointEquiv P (mutateAlong c ks).2 (fun i => φ (ofAdd (x i))) =
      fun i => φ (ofAdd (tropicalXRun g.ε ks y i)) := by
  induction ks generalizing g y with
  | nil => exact h
  | cons k ks ih =>
    refine (ih (c.mutate k) (y := tropicalXMutation g.ε k y) ?_).trans ?_
    · exact (congrArg (mutateXPoint g k) h).trans (mutateXPoint_map hφ g k y)
    · rw [mutation_ε]
      rfl

/-- The integers in the tropical semifield with the minimum as sum. -/
def tropHom : Multiplicative ℤ →* Tropical ℤ where
  toFun a := trop a.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The integers, with the sign changed, in the tropical semifield with the maximum as sum. -/
def negMaxPlusHom : Multiplicative ℤ →* Tropical ℤᵒᵈ where
  toFun a := maxPlus (-a.toAdd)
  map_one' := rfl
  map_mul' a b := congrArg maxPlus (neg_add a.toAdd b.toAdd)

theorem negMaxPlusHom_min (a b : ℤ) :
    negMaxPlusHom (ofAdd (min a b)) = negMaxPlusHom (ofAdd a) + negMaxPlusHom (ofAdd b) :=
  (congrArg maxPlus (max_neg_neg a b).symm).trans (maxPlus_add _ _).symm

variable (f : RationalFeed I) (ks : List I)

/-- **Tropical points of the `A`-variety.**  The mutations of a list carry the points of the
`A`-torus with values in the tropical integers, the sum being the minimum, as `tropicalARun`
does. -/
theorem aPointEquiv_trop (a : I → ℤ) :
    aPointEquiv (Tropical ℤ) (f.mutations ks).2 (fun i => trop (a i)) =
      fun i => trop (tropicalARun f.ε ks a i) :=
  aPointEquiv_map (φ := tropHom) (fun a b => (trop_min a b :)) ks nil rfl

/-- With the maximum as sum the points of the `A`-torus follow `tropicalARun` up to the sign of all
coordinates. -/
theorem aPointEquiv_maxPlus (a : I → ℤ) :
    aPointEquiv (Tropical ℤᵒᵈ) (f.mutations ks).2 (fun i => maxPlus (-a i)) =
      fun i => maxPlus (-tropicalARun f.ε ks a i) :=
  aPointEquiv_map negMaxPlusHom_min ks nil rfl

/-- **Tropical points of the cluster Poisson variety.**  The mutations of a list carry the points of
the `X`-torus with values in the tropical integers, the sum being the minimum, as `tropicalXRun`
does. -/
theorem xPointEquiv_trop (x : I → ℤ) :
    xPointEquiv (Tropical ℤ) (f.mutations ks).2 (fun i => trop (x i)) =
      fun i => trop (tropicalXRun f.ε ks x i) :=
  xPointEquiv_map (φ := tropHom) (fun a b => (trop_min a b :)) ks nil rfl

/-- With the maximum as sum the points of the `X`-torus follow `tropicalXRun` up to the sign of all
coordinates. -/
theorem xPointEquiv_maxPlus (x : I → ℤ) :
    xPointEquiv (Tropical ℤᵒᵈ) (f.mutations ks).2 (fun i => maxPlus (-x i)) =
      fun i => maxPlus (-tropicalXRun f.ε ks x i) :=
  xPointEquiv_map negMaxPlusHom_min ks nil rfl

end Cluster
