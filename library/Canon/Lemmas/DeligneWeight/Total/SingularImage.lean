/-
Derived direct images of constants and of singular cochains.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Resolution
import Canon.Lemmas.DeligneWeight.Comparison.SmallSimplices
import Canon.Lemmas.DeligneWeight.Total.MapFunctor

/-!
# Derived direct images of constants and of singular cochains

The derived direct images of the constants along continuous maps are quasi-isomorphic to the direct
images of the singular cochains, for locally contractible metrizable spaces.  Both maps to the
derived direct images of the singular cochains are natural.

## Main definitions

* `FurtherNotions.DeligneWeight.constantsImage G`, `FurtherNotions.DeligneWeight.singularImage G`: the
  derived direct images.
* `FurtherNotions.DeligneWeight.constantsToImage G`: the map from the first to the second.
* `FurtherNotions.DeligneWeight.singularToImage G j`: the map from the singular cochains.

## Main results

* `FurtherNotions.DeligneWeight.isLocalQuasiIso_constantsToImage`,
  `FurtherNotions.DeligneWeight.isLocalQuasiIso_singularToImage`
-/

open AlgebraicTopology CategoryTheory Topology TopologicalSpace

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v

namespace LocalComplex

variable {U U' : Type u} (G : Type v) [AddCommGroup G]

/-- The **pull-back of constants**. -/
abbrev constantsPullBack (f : U' → U) : PullBack f (constants U G) (constants U' G) where
  f := .id G
  f_d _ := rfl
  f_mem ha := mem_constants.2 ⟨(mem_constants.1 ha).1, fun hm ⟨y, hy⟩ =>
    (mem_constants.1 ha).2 hm ⟨f y, hy⟩⟩

variable {G} in
theorem mem_constants_of_neg {V : Set U} {n m : ℤ} (hn : n < 0) {g : G}
    (hg : g ∈ (constants U G).P V n m) (m' : ℤ) : g ∈ (constants U G).P V n m' := by
  rw [show g = 0 from (mem_constants.1 hg).1 hn.ne]
  exact zero_mem _

variable [TopologicalSpace U] [TopologicalSpace U']

/-- The **pull-back of singular cochains** up to those that vanish locally. -/
abbrev locallySingularPullBack (f : C(U', U)) :
    PullBack f (locallySingular U G) (locallySingular U' G) where
  f := (singularPullBack G f).f
  f_d := (singularPullBack G f).f_d
  f_mem {V _ _ _} ha := mem_locallySingular.2 ⟨fun q hq =>
    (congrArg (singularCochainMap ℤ G q f) ((mem_locallySingular.1 ha).1 q hq)).trans (map_zero _),
    fun hm q x hx => by
      obtain ⟨N, hN, h⟩ := (mem_locallySingular.1 ha).2 hm q (f x) hx
      exact ⟨f ⁻¹' N, f.continuous.continuousWithinAt.tendsto_nhdsWithin
        (Set.mapsTo_preimage f V) hN, h.singularCochainMap ℤ f⟩⟩

variable {G}

theorem mem_locallySingular_of_neg {V : Set U} {n m : ℤ} (hn : n < 0)
    {a : ∀ q, singularCochain U G q} (ha : a ∈ (locallySingular U G).P V n m) (m' : ℤ) :
    a ∈ (locallySingular U G).P V n m' := by
  rw [show a = 0 from funext fun q => (mem_locallySingular.1 ha).1 q (by omega)]
  exact zero_mem _

/-- The pull-back of a constant cochain is constant. -/
theorem singularPullBack_constantsToSingular (f : C(U', U)) (g : G) :
    (singularPullBack G f).f ((constantsToSingular U G).f g) = (constantsToSingular U' G).f g := by
  funext q
  cases q with
  | zero => rfl
  | succ q => exact map_zero (singularCochainMap ℤ G (q + 1) f)

end LocalComplex

open LocalComplex

theorem arrow_w_apply {j' j : Arrow TopCat.{u}} (f : j' ⟶ j) (y : j'.left) :
    f.right (j'.hom y) = j.hom (f.left y) :=
  (ConcreteCategory.congr_hom f.w y).symm

variable (G : Type v) [AddCommGroup G]

/-- The derived direct images of the **constants**, with their canonical truncations. -/
def constantsImage : MapFunctor where
  obj j := ((constants j.left G).directImage j.hom).truncate
  map f := ((constantsPullBack G f.left).directImage f.left.hom.continuous
    (arrow_w_apply f)).truncate
  map_comp _ _ _ := rfl

/-- The derived direct images of the **singular cochains**, with their canonical truncations. -/
def singularImage : MapFunctor where
  obj j := ((locallySingular j.left G).directImage j.hom).truncate
  map f := ((locallySingularPullBack G f.left.hom).directImage f.left.hom.continuous
    (arrow_w_apply f)).truncate
  map_comp _ _ _ := rfl

/-- The **constants as singular cochains**, in the derived direct images. -/
def constantsToImage : (constantsImage G).Hom (singularImage G) where
  app j := ((constantsToSingular j.left G).directImage j.hom).truncate
  app_map f w := funext fun b => funext fun x =>
    (singularPullBack_constantsToSingular f.left.hom (w b (f.left ∘ x))).symm

/-- The **singular cochains** as constant Čech cochains. -/
abbrev singularToImage (j : Arrow TopCat.{0}) :
    ((singular j.left G).pushforward j.hom).truncate.Hom ((singularImage G).obj j) where
  f := (locallySingular j.left G).cechConst
  f_d a := ((locallySingular j.left G).cechD_cechConst a).symm
  f_mem h := ((locallySingular j.left G).toDirectImage j.hom).truncate.f_mem
    (((singularToLocally j.left G).pushforward j.hom).truncate.f_mem h)

variable {G} {j : Arrow TopCat.{0}} [MetrizableSpace j.left]

/-- **The derived direct images of the constants** are those of the singular cochains, if the space
is locally contractible. -/
theorem isLocalQuasiIso_constantsToImage (hj : LocallyContractibleSpace j.left) (m : ℤ) :
    ((constantsToImage G).app j).IsLocalQuasiIso m :=
  ((isLocalQuasiIso_constantsToSingular hj).directImage (k := 0)
    (fun _ _ hn _ ha => mem_constants_of_neg hn ha _)
    (fun _ _ hn _ ha => mem_locallySingular_of_neg hn ha _) j.hom.hom.continuous).truncate m

/-- **The direct images of the singular cochains** are their derived direct images. -/
theorem isLocalQuasiIso_singularToImage (m : ℤ) : (singularToImage G j).IsLocalQuasiIso m :=
  ((isLocalQuasiIso_singularToLocally (j := j.hom)
    ((singularToLocally j.left G).pushforward j.hom) fun _ => rfl).truncate m).comp
    (((isFineAlong_of_isOpen j.hom.hom.continuous fun _ _ h =>
      isFine_locallySingular h).isLocalQuasiIso_toDirectImage (k := 0)
        fun _ _ hn _ ha => mem_locallySingular_of_neg hn ha _).truncate m) fun _ => rfl

end FurtherNotions.DeligneWeight
