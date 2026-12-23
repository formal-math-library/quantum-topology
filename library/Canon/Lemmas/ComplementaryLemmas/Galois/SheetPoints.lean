import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Maps to a disjoint union of copies of a scheme

A map from `T` to the disjoint union of copies of `X`, one for each element of `σ`, is a map from
`T` to `X` together with a locally constant function from `T` to `σ`: the copy in which the map
runs.

## Main results

* `ComplementaryLemmas.Galois.hom_ext_sheetIndex`: such a map is determined by these two.
* `ComplementaryLemmas.Galois.exists_sheetIndex`: every two of them occur.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComplementaryLemmas.Galois

variable {σ : Type u} {X T : Scheme.{u}}

/-- The map of a disjoint union of copies of `X` to `X` that is the identity on every copy. -/
def fold (σ : Type u) (X : Scheme.{u}) : (∐ fun _ : σ => X) ⟶ X :=
  Sigma.desc fun _ => 𝟙 X

/-- On every copy, `fold` is the identity. -/
@[reassoc (attr := simp)]
theorem ι_fold (i : σ) : Sigma.ι (fun _ : σ => X) i ≫ fold σ X = 𝟙 X :=
  Sigma.ι_desc _ _

/-- The copy of `X` in which a map to the disjoint union runs at a given point. -/
def sheetIndex (f : T ⟶ ∐ fun _ : σ => X) (t : T) : σ :=
  ((sigmaMk fun _ : σ => X).symm (f t)).1

/-- A point goes to the copy of `X` with the index `i` exactly when `sheetIndex` is `i` there. -/
theorem sheetIndex_eq_iff (f : T ⟶ ∐ fun _ : σ => X) (t : T) (i : σ) :
    sheetIndex f t = i ↔ f t ∈ (Sigma.ι (fun _ : σ => X) i).opensRange := by
  obtain ⟨⟨j, x⟩, hx⟩ := (sigmaMk fun _ : σ => X).surjective (f t)
  rw [sheetIndex, ← hx, Homeomorph.symm_apply_apply, sigmaMk_mk]
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨x, rfl⟩
  · rintro ⟨y, hy⟩
    exact (congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).1 hy)).symm

/-- The copy in which a map runs is a locally constant function. -/
theorem isLocallyConstant_sheetIndex (f : T ⟶ ∐ fun _ : σ => X) :
    IsLocallyConstant (sheetIndex f) := by
  refine (IsLocallyConstant.iff_isOpen_fiber).2 fun i => ?_
  have : sheetIndex f ⁻¹' {i} = f ⁻¹' (Sigma.ι (fun _ : σ => X) i).opensRange := by
    ext t
    exact sheetIndex_eq_iff f t i
  rw [this]
  exact (Sigma.ι (fun _ : σ => X) i).opensRange.isOpen.preimage f.continuous

/-- The part of `T` on which a locally constant function has the value `i`. -/
def fiber {c : T → σ} (hc : IsLocallyConstant c) (i : σ) : T.Opens :=
  ⟨c ⁻¹' {i}, hc.isOpen_fiber i⟩

/-- A scheme is the disjoint union of the parts on which a locally constant function is constant. -/
theorem nonempty_isColimit_fiber {c : T → σ} (hc : IsLocallyConstant c) :
    Nonempty (IsColimit (Cofan.mk T fun i => (fiber hc i).ι)) := by
  refine nonempty_isColimit_cofanMk_of _ ?_ ?_
  · refine eq_top_iff.2 fun t _ => ?_
    rw [Opens.mem_iSup]
    exact ⟨c t, by rw [Scheme.Opens.opensRange_ι]; exact rfl⟩
  · intro i j hij
    simp only [Function.onFun, Scheme.Opens.opensRange_ι]
    rw [disjoint_iff, eq_bot_iff]
    rintro t ⟨hi, hj⟩
    exact (hij (Eq.trans (Eq.symm hi) hj)).elim

/-- On the part where it runs in the copy `i`, a map is its composite with `fold` in that copy. -/
theorem fiber_comp (f : T ⟶ ∐ fun _ : σ => X) {c : T → σ} (hc : IsLocallyConstant c)
    (h : sheetIndex f = c) (i : σ) : (fiber hc i).ι ≫ f =
      (fiber hc i).ι ≫ (f ≫ fold σ X) ≫ Sigma.ι (fun _ : σ => X) i := by
  have hr : Set.range ((fiber hc i).ι ≫ f) ⊆ Set.range (Sigma.ι (fun _ : σ => X) i) := by
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    subst h
    exact (sheetIndex_eq_iff f t i).1 ht
  have e := IsOpenImmersion.lift_fac (Sigma.ι (fun _ : σ => X) i) ((fiber hc i).ι ≫ f) hr
  have e' := congrArg (· ≫ fold σ X) e
  simp only [Category.assoc, ι_fold, Category.comp_id] at e'
  rw [Category.assoc, ← Category.assoc f, ← Category.assoc (fiber hc i).ι, ← e', e]

/-- A map to a disjoint union of copies of `X` is determined by its composite with `fold` and by the
copies in which it runs. -/
theorem hom_ext_sheetIndex {f g : T ⟶ ∐ fun _ : σ => X} (h : f ≫ fold σ X = g ≫ fold σ X)
    (hs : sheetIndex f = sheetIndex g) : f = g := by
  obtain ⟨hT⟩ := nonempty_isColimit_fiber (isLocallyConstant_sheetIndex g)
  refine Cofan.IsColimit.hom_ext hT _ _ fun i => ?_
  refine (fiber_comp f _ hs i).trans (Eq.trans ?_ (fiber_comp g _ rfl i).symm)
  rw [h]

/-- For a map to `X` and a locally constant function there is a map to the disjoint union of copies
of `X` that runs in the copies given by the function. -/
theorem exists_sheetIndex (x : T ⟶ X) {c : T → σ} (hc : IsLocallyConstant c) :
    ∃ f : T ⟶ ∐ fun _ : σ => X, f ≫ fold σ X = x ∧ sheetIndex f = c := by
  obtain ⟨hT⟩ := nonempty_isColimit_fiber hc
  let f : T ⟶ ∐ fun _ : σ => X :=
    Cofan.IsColimit.desc hT fun i => (fiber hc i).ι ≫ x ≫ Sigma.ι (fun _ : σ => X) i
  have hf (i : σ) : (fiber hc i).ι ≫ f = (fiber hc i).ι ≫ x ≫ Sigma.ι (fun _ : σ => X) i :=
    Cofan.IsColimit.fac hT _ i
  refine ⟨f, Cofan.IsColimit.hom_ext hT _ _ fun i => ?_, funext fun t => ?_⟩
  · change (fiber hc i).ι ≫ f ≫ fold σ X = (fiber hc i).ι ≫ x
    rw [← Category.assoc, hf, Category.assoc, Category.assoc, ι_fold, Category.comp_id]
  · rw [sheetIndex_eq_iff]
    have := congrArg (fun g => g ⟨t, rfl⟩) (hf (c t))
    exact ⟨_, this.symm⟩

end ComplementaryLemmas.Galois
