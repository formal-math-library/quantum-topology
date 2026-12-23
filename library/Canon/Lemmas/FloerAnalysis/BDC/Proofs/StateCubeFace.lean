/-
A complex over the states of a diagram restricted to a subcube indexed by the states of another.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.StateCube

/-!
# A complex over states from one over a larger cube

Let an order embedding send the states of a diagram `E₀` to a convex set of states of `E`, each
change of a crossing to a change of one.  A complex over the states of `E` restricts to one over
the states of `E₀`, with the same complexes at the states and the same maps along edges.  So it
gives the complex over the states that the results on branched double covers use, once its
homology is known at the images of the states of a face of `E₀` and over all of them.

## Main results

* `FloerAnalysis.BDC.hasStateCube_of_embedding`: the complex over the states from the restriction.
-/

open Set Metric Manifold3 Diagram KhovanovB HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CubeComplex

universe u

variable {E₀ E : PD} (ι : E₀.State ↪o E.State) {X : Type} (pos : X → E.State)

/-- The state of a generator over the image of an embedding. -/
def indexPos (x : {x // pos x ∈ range ι}) : E₀.State :=
  x.2.choose

/-- The position of such a generator is the image of its state. -/
theorem apply_indexPos (x : {x // pos x ∈ range ι}) : ι (indexPos ι pos x) = pos x.1 :=
  x.2.choose_spec

/-- The generators over states of the smaller diagram are those over their images. -/
def indexEquiv {S : Set E₀.State} {A : Set E.State} (hA : A = ι '' S) :
    {x : {x // pos x ∈ range ι} // indexPos ι pos x ∈ S} ≃ {x // pos x ∈ A} where
  toFun x := ⟨x.1.1, hA ▸ ⟨_, x.2, apply_indexPos ι pos x.1⟩⟩
  invFun x := ⟨⟨x.1, (show pos x.1 ∈ ι '' S from hA ▸ x.2).imp fun _ => And.right⟩, by
    obtain ⟨s, hs, he⟩ : pos x.1 ∈ ι '' S := hA ▸ x.2
    rwa [ι.injective ((apply_indexPos ι pos _).trans he.symm)]⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {pos} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}

/-- A component between sets of states is one between their images. -/
theorem domLCongr_component_index {S T : Set E₀.State} {A B : Set E.State} (hA : A = ι '' S)
    (hB : B = ι '' T) :
    (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) (indexEquiv ι pos hB)).toLinearMap ∘ₗ
        component (indexPos ι pos) (part pos d (range ι)) S T =
      component pos d A B ∘ₗ
        (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) (indexEquiv ι pos hA)).toLinearMap := by
  refine Counts.ext_entries fun a b => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single]
  rw [component_single_apply, component_single_apply, component_single_apply]
  rfl

/-- The restricted complex does not lower the states. -/
theorem index_mono (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
    (x y : {x // pos x ∈ range ι}) (h : part pos d (range ι) (Finsupp.single x 1) y ≠ 0) :
    indexPos ι pos x ≤ indexPos ι pos y := by
  rw [← ι.le_iff_le, apply_indexPos, apply_indexPos]
  exact hmono _ _ (component_single_apply d x y ▸ h)

/-- **The complex over the states from the restriction.**  Let `D` be a face of `E₀` and the
states of `E₀` a convex subcube of those of `E`.  If a complex over the states of `E` has the
reduced Khovanov groups of `E₀` at the images of the states of the face, naturally on the edges,
and over all these images the hat Heegaard Floer homology of the double covers branched along
`B`, then `D` has a complex over states for `B`. -/
theorem hasStateCube_of_embedding {D : PD} {p : D.Edge}
    {B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (f : PD.FaceMap D E₀) {q : E₀.Dart}
    (hq : ∀ s, E₀.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p))
    [Finite X] [(range ι).OrdConnected] (hd : d ∘ₗ d = 0)
    (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
    (hstep : ∀ (s : E₀.State) (c : E₀.Crossing), s c = false →
      KhovanovPage.height E (ι (Function.update s c true)) = KhovanovPage.height E (ι s) + 1)
    (ψ : ∀ s : D.State, differentialHomology (part pos d {ι (f.ext s)}) ≃ₗ[ZMod 2]
      ({x : ReducedState E₀ (E₀.edgeOf q) // x.1.state = f.ext s} → ZMod 2))
    (hψ : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (hh : KhovanovPage.height E (ι (f.ext (Function.update s c true))) =
          KhovanovPage.height E (ι (f.ext s)) + 1)
        (a : differentialHomology (part pos d {ι (f.ext s)}))
        (y : {y : ReducedState E₀ (E₀.edgeOf q) //
          y.1.state = f.ext (Function.update s c true)}),
        ψ (Function.update s c true)
            (CubePage.edgeMap hmono KhovanovPage.height_strictMono hh hd a) y =
          ∑ x : {x : ReducedState E₀ (E₀.edgeOf q) // x.1.state = f.ext s},
            ψ s a x *
              ((edgeIncidence mulCoeff comulCoeff E₀ (f.cr c) x.1.1 y.1.1 : ℤ) : ZMod 2))
    (hY : ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y]
      (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsDoubleBranchedCover π B →
        IsHatHomology Y (differentialHomology (part pos d (ι '' range f.ext)))) :
    HasStateCube.{u} D p B := by
  have hd' : part pos d (range ι) ∘ₗ part pos d (range ι) = 0 :=
    LinearMap.ext fun u => part_part hmono hd u
  have h1 : ∀ t : E₀.State, ({ι t} : Set E.State) = ι '' {t} := fun t => image_singleton.symm
  let Ψ : ∀ s : D.State,
      differentialHomology (part (indexPos ι pos) (part pos d (range ι)) {f.ext s}) ≃ₗ[ZMod 2]
        ({x : ReducedState E₀ (E₀.edgeOf q) // x.1.state = f.ext s} → ZMod 2) := fun s =>
    (homologyEquivOfEquiv _
      (domLCongr_component_index ι (d := d) (h1 (f.ext s)) (h1 (f.ext s)))).trans (ψ s)
  refine ⟨E₀, f, q, {x // pos x ∈ range ι}, inferInstance, indexPos ι pos, part pos d (range ι),
    hd', index_mono ι hmono, hq, ⟨Ψ, fun s c hc a y => ?_⟩, fun Y _ _ π hπ => ?_⟩
  · have hh : KhovanovPage.height E (ι (f.ext (Function.update s c true))) =
        KhovanovPage.height E (ι (f.ext s)) + 1 := by
      rw [f.ext_update]
      exact hstep _ _ ((f.ext_cr s c).trans hc)
    refine Eq.trans ?_ (hψ s c hc hh (homologyEquivOfEquiv _
      (domLCongr_component_index ι (d := d) (h1 (f.ext s)) (h1 (f.ext s))) a) y)
    refine congrArg (fun t => ψ (Function.update s c true) t y) ?_
    obtain ⟨u, rfl⟩ := homologyMk_surjective _ a
    exact congrArg (homologyMk _) (Subtype.ext (LinearMap.congr_fun
      (domLCongr_component_index ι (h1 (f.ext s)) (h1 (f.ext (Function.update s c true)))) u.1))
  · obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h2, h3, h4, h5, ⟨e⟩⟩ := hY Y π hπ
    exact ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h2, h3, h4, h5,
      ⟨(homologyEquivOfEquiv _
        (domLCongr_component_index ι (d := d) (pos := pos) rfl rfl)).trans e⟩⟩

end FloerAnalysis.BDC
