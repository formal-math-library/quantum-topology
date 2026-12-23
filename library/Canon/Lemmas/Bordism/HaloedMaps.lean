import Canon.Lemmas.Bordism.HaloGermMap

/-!
# The category of haloed manifolds

The maps are smooth maps with germs of local diffeomorphisms of the two halations over them which
respect coorientations and commute with the inclusion of one halation in the other.

## Main definitions

* `HaloMap`: a map of haloed manifolds.
* `HaloCat`: haloed manifolds with the germs of their maps.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

variable {n : ℕ}

/-- A map of haloed manifolds: a smooth map with partial maps of the two halations over it that are
local diffeomorphisms near the manifold, respect coorientations and commute with the inclusions. -/
structure HaloMap (A B : HaloedObject n) : Type 1 where
  base : A.X.M → B.X.M
  low : Option A.halo.low.Y.M → Option B.halo.low.Y.M
  top : Option A.halo.top.Y.M → Option B.halo.top.Y.M
  contMDiff : ContMDiff A.X.I B.X.I ∞ base
  isHaloMapAt_low : ∀ x, IsHaloMapAt A.halo.low B.halo.low low x (base x)
  isHaloMapAt_top : ∀ x, IsHaloMapAt A.halo.top B.halo.top top x (base x)
  incl_comm : ∀ x, ∀ᶠ y in 𝓝 (A.halo.low.emb.toFun x),
    top (germMap A.halo.incl (some y)) = germMap B.halo.incl (low (some y))

namespace HaloMap

variable {A B C : HaloedObject n}

/-- Maps of haloed manifolds count up to germs along the manifold. -/
instance setoid (A B : HaloedObject n) : Setoid (HaloMap A B) where
  r f g := f.base = g.base ∧
    (∀ x, ∀ᶠ y in 𝓝 (A.halo.low.emb.toFun x), f.low (some y) = g.low (some y)) ∧
    ∀ x, ∀ᶠ y in 𝓝 (A.halo.top.emb.toFun x), f.top (some y) = g.top (some y)
  iseqv :=
    { refl := fun _ => ⟨rfl, fun _ => .of_forall fun _ => rfl, fun _ => .of_forall fun _ => rfl⟩
      symm := fun h => ⟨h.1.symm, fun x => (h.2.1 x).mono fun _ => Eq.symm,
        fun x => (h.2.2 x).mono fun _ => Eq.symm⟩
      trans := fun h h' => ⟨h.1.trans h'.1,
        fun x => ((h.2.1 x).and (h'.2.1 x)).mono fun _ hy => hy.1.trans hy.2,
        fun x => ((h.2.2 x).and (h'.2.2 x)).mono fun _ hy => hy.1.trans hy.2⟩ }

/-- The identity of a haloed manifold. -/
def id (A : HaloedObject n) : HaloMap A A where
  base := _root_.id
  low := _root_.id
  top := _root_.id
  contMDiff := contMDiff_id
  isHaloMapAt_low := IsHaloMapAt.refl _
  isHaloMapAt_top := IsHaloMapAt.refl _
  incl_comm _ := .of_forall fun _ => rfl

/-- The composite of two maps of haloed manifolds. -/
def comp (f : HaloMap A B) (g : HaloMap B C) : HaloMap A C where
  base := g.base ∘ f.base
  low := g.low ∘ f.low
  top := g.top ∘ f.top
  contMDiff := g.contMDiff.comp f.contMDiff
  isHaloMapAt_low x := (f.isHaloMapAt_low x).comp (g.isHaloMapAt_low _)
  isHaloMapAt_top x := (f.isHaloMapAt_top x).comp (g.isHaloMapAt_top _)
  incl_comm x := by
    filter_upwards [f.incl_comm x, (f.isHaloMapAt_low x).eventually (g.incl_comm _)]
      with y hy ⟨z, hz, hz'⟩
    rw [Function.comp_apply, Function.comp_apply, hy, hz, hz']

/-- Germs of maps of haloed manifolds compose. -/
theorem comp_congr {f f' : HaloMap A B} {g g' : HaloMap B C} (hf : f ≈ f') (hg : g ≈ g') :
    f.comp g ≈ f'.comp g' := by
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · change g.base ∘ f.base = g'.base ∘ f'.base
    rw [hf.1, hg.1]
  · filter_upwards [hf.2.1 x, (f.isHaloMapAt_low x).eventually (hg.2.1 _)] with y hy ⟨z, hz, hz'⟩
    change g.low (f.low _) = g'.low (f'.low _)
    rw [← hy, hz, hz']
  · filter_upwards [hf.2.2 x, (f.isHaloMapAt_top x).eventually (hg.2.2 _)] with y hy ⟨z, hz, hz'⟩
    change g.top (f.top _) = g'.top (f'.top _)
    rw [← hy, hz, hz']

end HaloMap

/-- Haloed manifolds with the germs of their maps. -/
def HaloCat (n : ℕ) : Type 1 := HaloedObject n

instance : Category.{1} (HaloCat n) where
  Hom A B := Quotient (HaloMap.setoid A B)
  id A := Quotient.mk _ (HaloMap.id A)
  comp := Quotient.map₂ HaloMap.comp fun _ _ hf _ _ hg => HaloMap.comp_congr hf hg
  id_comp := Quotient.ind fun _ => rfl
  comp_id := Quotient.ind fun _ => rfl
  assoc := fun f g h => Quotient.inductionOn₃ f g h fun _ _ _ => rfl

end AdditionalLemmas
