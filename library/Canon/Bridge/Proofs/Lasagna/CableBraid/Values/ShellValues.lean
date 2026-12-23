/-
Shells of cobordisms with one formal value act alike in gl₂ Khovanov–Rozansky homology.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Values.FormalValues
import Canon.Lasagna.KhovanovTheory.Proofs.CobordismMap
import Canon.Lemmas.Lasagna.ShellLaw

/-!
# Shells of cobordisms with one value

In `gl₂` Khovanov–Rozansky homology a shell of a cobordism acts up to sign by the map of every
movie that presents it.  Such movies have, up to sign, the formal value of the cobordism as their
map of brackets.  So shells of cobordisms with one formal value have maps equal up to one sign.

## Main results

* `BarNatan.exists_sign_homologyMap_of_isFormalValue`;
* `Lasagna.Theory.IsKhRTwo.exists_sign_of_isFormalValue`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold TensorProduct DirectSum

namespace BarNatan

/-- Presenting movies of cobordisms with one formal value induce maps equal up to one sign. -/
theorem exists_sign_homologyMap_of_isFormalValue (so : Lasagna.StateOrders)
    {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
    {S S' : Knot.LinkCobordism F.link G.link} {m m' : Movie X Y}
    {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents F J G S) (hm' : m'.toKnot.Represents F J' G S') {g : _}
    (h : S.toSlab.IsFormalValue F.toDrawing G.toDrawing g)
    (h' : S'.toSlab.IsFormalValue F.toDrawing G.toDrawing g) :
    ∃ ε : ℤˣ, ∀ r, (m'.homologyMap Lasagna.khFunctor so r).hom =
      (ε : ℤ) • (m.homologyMap Lasagna.khFunctor so r).hom := by
  obtain ⟨f, hf, e⟩ := (stepValues_of_readings (so := so) hasReadings).movie m F J G S hm
  obtain ⟨f', hf', e'⟩ := (stepValues_of_readings (so := so) hasReadings).movie m' F J' G S' hm'
  have heq : (Canon.BarNatan.toKobUpToSign ℤ).map (komToUndotted.map (m'.map so)) =
      (Canon.BarNatan.toKobUpToSign ℤ).map (komToUndotted.map (m.map so)) := by
    rw [e, e', hf.eq h, hf'.eq h']
  rw [← projectivization_map_eq_iff, projectivization_quotient_map_eq_iff] at heq
  rcases heq with hH | hH
  · refine ⟨1, fun r => ?_⟩
    rw [Units.val_one, one_smul]
    exact congrArg ModuleCat.Hom.hom
      (congrArg (homology Lasagna.khFunctor r).map (CategoryTheory.Quotient.sound _ hH))
  · refine ⟨-1, fun r => ?_⟩
    rw [Units.val_neg, Units.val_one, neg_one_smul, ← ModuleCat.hom_neg]
    exact congrArg ModuleCat.Hom.hom
      ((congrArg (homology Lasagna.khFunctor r).map (CategoryTheory.Quotient.sound _ hH)).trans
        ((finiteLength (Mat_ (Cob3l 0))).ι ⋙
          (matLift Lasagna.khFunctor).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) r).map_neg)

end BarNatan

namespace Lasagna.Theory

variable {k : Type} [CommRing k] [Module.Flat ℤ k] {A : Theory.{0} k 2}

/-- **Shells of cobordisms with one formal value act alike**: their maps are equal up to one
sign, where they raise the degree alike. -/
theorem IsKhRTwo.exists_sign_of_isFormalValue (hA : A.IsKhRTwo) (so : StateOrders)
    (X Y : DrawnRecord) {K K' : SphereLink} (hK : IsVerticalMirror K X.link)
    (hK' : IsVerticalMirror K' Y.link) {S S' : Knot.LinkCobordism X.link Y.link}
    {E E' : Diagram (fun _ : Unit => K) K'} (hE : E.IsShellOf S) (hE' : E'.IsShellOf S')
    {g : _} (h : S.toSlab.IsFormalValue X.frame.toDrawing Y.frame.toDrawing g)
    (h' : S'.toSlab.IsFormalValue X.frame.toDrawing Y.frame.toDrawing g)
    (hdeg : ∀ p : ℤ × ℤ, E'.surface.degree 2 (fun _ : Unit => p) =
      E.surface.degree 2 fun _ : Unit => p) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ p (x : A.space K p),
      DirectSum.of (fun q => A.space K' q) (E'.surface.degree 2 fun _ : Unit => p)
          (A.evaluate E' (fun _ => p) fun _ => x) =
        s • DirectSum.of (fun q => A.space K' q) (E.surface.degree 2 fun _ : Unit => p)
          (A.evaluate E (fun _ => p) fun _ => x) := by
  obtain ⟨e, he⟩ := hA.shellLaw so
  obtain ⟨m, J, hm, hJ⟩ := DrawnRecord.exists_movie S
  obtain ⟨m', J', hm', hJ'⟩ := DrawnRecord.exists_movie S'
  obtain ⟨ε, hε⟩ := BarNatan.exists_sign_homologyMap_of_isFormalValue so hm hm' h h'
  obtain ⟨s, hs, hsE⟩ := he _ _ _ _ X.shows' Y.shows' K K' hK hK' S S m J E hJ hm (.refl _) hE
  obtain ⟨s', hs', hsE'⟩ :=
    he _ _ _ _ X.shows' Y.shows' K K' hK hK' S' S' m' J' E' hJ' hm' (.refl _) hE'
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have hcases : ((ε : ℤ) : k) = 1 ∨ ((ε : ℤ) : k) = -1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine ⟨s' * ((ε : ℤ) : k) * s, ?_, fun p x => ?_⟩
  · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
      rcases hcases with e' | e' <;> simp [e']
  have key : ∀ q q', q' = q → ∀ (c : k) (y : A.space K' q) (y' : A.space K' q'),
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so Y.diagram h) q'.1
          (e _ Y.frame Y.shows' K' hK' q' y').val =
        c • DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so Y.diagram h) q.1
          (e _ Y.frame Y.shows' K' hK' q y).val →
      DirectSum.of (fun q => A.space K' q) q' y' = c • DirectSum.of (fun q => A.space K' q) q y := by
    intro q q' hq c y y' hy
    subst hq
    rw [← map_smul] at hy
    obtain rfl : y' = c • y := (e _ Y.frame Y.shows' K' hK' _).injective
      (Subtype.ext (by simpa using DirectSum.of_injective _ hy))
    exact map_smul (DirectSum.lof k _ (fun q => A.space K' q) _) c y
  refine key _ _ (hdeg p) _ _ _ ?_
  have aux : ∀ (f : khTotal so X.diagram p.1 →ₗ[ℤ] khTotal so Y.diagram p.1) z,
      ((ε : ℤ) • f).baseChange k z = ((ε : ℤ) : k) • f.baseChange k z := fun f z =>
    (LinearMap.congr_fun (map_zsmul (AddMonoidHom.mk'
      (fun f : khTotal so X.diagram p.1 →ₗ[ℤ] khTotal so Y.diagram p.1 => f.baseChange k)
      LinearMap.baseChange_add) (ε : ℤ) f) z).trans (Int.cast_smul_eq_zsmul k _ _).symm
  rw [hsE' p x, hsE p x, smul_smul, mul_assoc _ s s, hss, mul_one, mul_smul, hε, aux, map_smul]

end Lasagna.Theory

end
