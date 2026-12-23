import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Comparing two line bundles by one

For invertible modules `M` and `N` the module `M ⊗ N^∨` is invertible, commutes with pullback and
is trivial exactly when `M ≅ N`. So the isomorphisms `μ^*L ≅ p^*L ⊗ q^*L` of `Pic⁰` are the
trivialisations of one line bundle, to which the seesaw theorem applies.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_tensorObj_dual_iso_unit_iff`.
* `AlgebraicGeometry.Scheme.Modules.nonempty_pullback_tensorObj_dual_iso_unit_iff`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands.CurveBridge

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {L M N : X.Modules}

/-- A frame of one member is the constant one. -/
theorem _root_.ClassicalLanglands.CurveBridge.IsFrame.congr_unique {U : X.Opens}
    {e : Fin 1 → Γ(L, U)} (he : IsFrame L e) : IsFrame L fun _ : Fin 1 => e 0 := by
  convert he using 1
  exact funext fun i => congrArg e (Subsingleton.elim 0 i)

/-- A generator is a frame with one member. -/
theorem IsGenerator.isFrame {U : X.Opens} {e : Γ(L, U)} (he : IsGenerator L e) :
    IsFrame L fun _ : Fin 1 => e := fun V h => by
  convert (he V h).comp (Equiv.funUnique (Fin 1) Γ(X, V)).bijective using 1
  funext a
  simp only [frameMap, Function.comp_apply, Equiv.funUnique_apply, Fin.sum_univ_one]
  rfl

/-- An invertible module has frames with one member. -/
theorem IsInvertible.exists_frame (hL : L.IsInvertible) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (e : Fin 1 → Γ(L, U)), IsFrame L e := by
  obtain ⟨U, hx, e, he⟩ := hL.exists_isGenerator x
  exact ⟨U, hx, _, he.isFrame⟩

/-- An invertible module has frames. -/
theorem IsInvertible.hasFrames (hL : L.IsInvertible) : HasFrames L := fun x =>
  let ⟨U, hx, e, he⟩ := hL.exists_frame x
  ⟨U, hx, 1, e, he⟩

/-- A tensor product of invertible modules is invertible. -/
theorem IsInvertible.tensorObj (hM : M.IsInvertible) (hN : N.IsInvertible) :
    IsInvertible (Scheme.Modules.tensorObj M N) := by
  refine isInvertible_of_frames fun x => ?_
  obtain ⟨U, hxU, e, he⟩ := hM.exists_frame x
  obtain ⟨V, hxV, e', he'⟩ := hN.exists_frame x
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, _, (((he.restrict inf_le_left).tmul
    (he'.restrict inf_le_right)).reindex (Equiv.prodUnique (Fin 1) (Fin 1)).symm).congr_unique⟩

/-- The dual of an invertible module is invertible. -/
theorem IsInvertible.dual (hM : M.IsInvertible) : IsInvertible (Scheme.Modules.dual M) := by
  refine isInvertible_of_frames fun x => ?_
  obtain ⟨U, hxU, e, he⟩ := hM.exists_frame x
  exact ⟨U, hxU, _, he.isFrame_dualFrame.congr_unique⟩

/-- `M ⊗ N^∨` is trivial exactly when the invertible modules `M` and `N` are isomorphic. -/
theorem nonempty_tensorObj_dual_iso_unit_iff (hM : M.IsInvertible) (hN : N.IsInvertible) :
    Nonempty (Scheme.Modules.tensorObj M (Scheme.Modules.dual N) ≅
      SheafOfModules.unit X.ringCatSheaf) ↔ Nonempty (M ≅ N) := by
  have := isIso_dualEval (M := N) hN.exists_frame
  refine ⟨fun ⟨φ⟩ => ⟨?_⟩, fun ⟨e⟩ => ⟨tensorMapIso e (Iso.refl _) ≪≫ asIso (dualEval N)⟩⟩
  exact (tensorUnitIso M).symm ≪≫ tensorMapIso (asIso (dualEval N)).symm (Iso.refl M) ≪≫
    tensorAssocOfFrames hN.hasFrames hN.dual.hasFrames hM.hasFrames ≪≫
      tensorMapIso (Iso.refl N) (tensorSwap _ _ ≪≫ φ) ≪≫ tensorSwap _ _ ≪≫ tensorUnitIso N

/-- The pullback of a tensor product of invertible modules. -/
theorem nonempty_pullback_tensorObj_iso {M N : Y.Modules} (g : X ⟶ Y) (hM : M.IsInvertible)
    (hN : N.IsInvertible) :
    Nonempty ((Scheme.Modules.pullback g).obj (Scheme.Modules.tensorObj M N) ≅
      Scheme.Modules.tensorObj ((Scheme.Modules.pullback g).obj M)
        ((Scheme.Modules.pullback g).obj N)) :=
  have := hM.isVectorBundle.isIso_tensorPullback g hN.isVectorBundle
  ⟨asIso (tensorPullback g M N)⟩

/-- The pullback of `M ⊗ N^∨` is trivial exactly when `M` and `N` have isomorphic pullbacks. -/
theorem nonempty_pullback_tensorObj_dual_iso_unit_iff {M N : Y.Modules} (g : X ⟶ Y)
    (hM : M.IsInvertible) (hN : N.IsInvertible) :
    Nonempty ((Scheme.Modules.pullback g).obj
        (Scheme.Modules.tensorObj M (Scheme.Modules.dual N)) ≅
        SheafOfModules.unit X.ringCatSheaf) ↔
      Nonempty ((Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g).obj N) := by
  have := hN.isVectorBundle.isIso_dualPullback g
  obtain ⟨e⟩ := nonempty_pullback_tensorObj_iso g hM hN.dual
  let e' := e ≪≫ tensorMapIso (Iso.refl _) (asIso (dualPullback g N))
  rw [← nonempty_tensorObj_dual_iso_unit_iff (hM.pullback g) (hN.pullback g)]
  exact ⟨fun ⟨φ⟩ => ⟨e'.symm ≪≫ φ⟩, fun ⟨φ⟩ => ⟨e' ≪≫ φ⟩⟩

end AlgebraicGeometry.Scheme.Modules

end
