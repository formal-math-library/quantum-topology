/-
Composites and inverses of pull-backs of relative classes of complements.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap

/-!
# Pull-backs of classes of complements along composites and inverses

The relation `AlgebraicTopology.relativeCohomology.IsPullbackOn` composes, is reversed by a
continuous inverse of its map, and passes from a composite to its first factor.

## Main results

* `AlgebraicTopology.relativeCohomology.IsPullbackOn.trans`: composites.
* `AlgebraicTopology.relativeCohomology.IsPullbackOn.symm`: inverses.
* `AlgebraicTopology.relativeCohomology.IsPullbackOn.of_comp`: the first factor of a composite.
-/

universe u v w

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Type v} [AddCommGroup A] [Module R A] {P : Set X} {Q : Set Y}
  {U : Set Z} {S : Set ↥Pᶜ} {T : Set ↥Qᶜ} {V : Set ↥Uᶜ} {n : ℕ}
  {c : relativeCohomology R ↥Pᶜ A S n} {c' : relativeCohomology R ↥Qᶜ A T n}
  {c'' : relativeCohomology R ↥Uᶜ A V n}

namespace relativeCohomology

/-- Pull-backs of classes compose. -/
theorem IsPullbackOn.trans {f : X → Y} {g : Y → Z} (h : IsPullbackOn R A n f c c')
    (h' : IsPullbackOn R A n g c' c'') : IsPullbackOn R A n (g ∘ f) c c'' := by
  obtain ⟨ι, hι, hv, hc⟩ := h
  obtain ⟨κ, hκ, hv', hc'⟩ := h'
  refine ⟨κ.comp ι, hκ.comp hι,
    fun x => (hv' (ι x)).trans (congrArg g (hv x)), ?_⟩
  exact (map_map R A n κ ι hκ hι c'' (hκ.comp hι)).symm.trans
    ((congrArg (map R A n ι hι) hc').trans hc)

/-- If `c` is the pull-back of `c'` along `f` and `g` is a continuous inverse of `f` which
carries the complement of `Q` and its distinguished points into those of `P`, then `c'` is the
pull-back of `c` along `g`. -/
theorem IsPullbackOn.symm {f : X → Y} {g : Y → X} (h : IsPullbackOn R A n f c c')
    (hg : Continuous g) (hfg : ∀ y, f (g y) = y) (hgQ : ∀ y, y ∉ Q → g y ∉ P)
    (hgT : ∀ y : ↥Qᶜ, y ∈ T → (⟨g y, hgQ y y.2⟩ : ↥Pᶜ) ∈ S) : IsPullbackOn R A n g c' c := by
  obtain ⟨ι, hι, hv, hc⟩ := h
  let κ : C(↥Qᶜ, ↥Pᶜ) :=
    ⟨fun y => ⟨g y, hgQ y y.2⟩, (hg.comp continuous_subtype_val).subtype_mk _⟩
  have hκ : Set.MapsTo κ T S := fun y hy => hgT y hy
  have hid : ι.comp κ = ContinuousMap.id ↥Qᶜ :=
    ContinuousMap.ext fun y => Subtype.ext ((hv (κ y)).trans (hfg y.1))
  have hi : Set.MapsTo (ContinuousMap.id ↥Qᶜ) T T := fun _ hy => hy
  refine ⟨κ, hκ, fun _ => rfl, ?_⟩
  have hικ : Set.MapsTo (ι.comp κ) T T := fun y hy => hι (hκ hy)
  have e1 := map_map R A n ι κ hι hκ c' hικ
  rw [hc, map_congr R A n hικ hi hid, map_id R A T n hi] at e1
  exact e1

/-- If the pull-back of `c''` along `g` is `c'` and the pull-back of `c''` along `f'` is `c`,
where `f'` is `g ∘ f` outside `P` and `f` carries the complement of `P` and its distinguished
points into those of `Q`, then the pull-back of `c'` along `f` is `c`. -/
theorem IsPullbackOn.of_comp {f : X → Y} {g : Y → Z} {f' : X → Z}
    (h : IsPullbackOn R A n f' c c'') (h' : IsPullbackOn R A n g c' c'')
    (hfg : ∀ x ∉ P, g (f x) = f' x) (hf : Continuous f) (hfQ : ∀ x ∉ P, f x ∉ Q)
    (hfT : ∀ x : ↥Pᶜ, x ∈ S → (⟨f x, hfQ x x.2⟩ : ↥Qᶜ) ∈ T) : IsPullbackOn R A n f c c' := by
  obtain ⟨ι, hι, hv, hc⟩ := h
  obtain ⟨κ, hκ, hv', hc'⟩ := h'
  let φ : C(↥Pᶜ, ↥Qᶜ) :=
    ⟨fun x => ⟨f x, hfQ x x.2⟩, (hf.comp continuous_subtype_val).subtype_mk _⟩
  have hφ : Set.MapsTo φ S T := fun x hx => hfT x hx
  have he : κ.comp φ = ι := ContinuousMap.ext fun x =>
    Subtype.ext ((hv' (φ x)).trans ((hfg x x.2).trans (hv x).symm))
  refine ⟨φ, hφ, fun _ => rfl, ?_⟩
  rw [← hc', map_map R A n κ φ hκ hφ c'' (hκ.comp hφ), map_congr R A n _ hι he, hc]

end relativeCohomology

end AlgebraicTopology
