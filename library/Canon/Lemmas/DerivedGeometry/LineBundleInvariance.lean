import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# Line bundles under isomorphisms and pullbacks

A sheaf isomorphic in the homotopy category to a line bundle is a line bundle: it is connective,
and an inverse of the line bundle is an inverse of it. Pullback keeps line bundles, being
symmetric monoidal and keeping the values at dg points.

## Main results

* `DerivedGeometry.Prestack.IsLineBundle.of_iso`, `DerivedGeometry.Prestack.IsLineBundle.pullback`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- A sheaf isomorphic to a line bundle is a line bundle. -/
theorem IsLineBundle.of_iso {L M : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle Y L)
    (i : hoObj M ≅ hoObj L) : IsLineBundle Y M := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := quasicategory_fibre C.proj (NFin.pt 1)
  obtain ⟨hLc, L', hL'c, t, ht, ht₀⟩ := hL
  obtain ⟨_, -, e₀, he₀, hpe₀⟩ := id ht₀
  have hsel := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e₀ he₀
    hpe₀).toIsHomLift
  have htpt := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0)
    (edgeClass C e₀)
  obtain ⟨s, w, r₀, r₁, r, ⟨hr₀, cr₀⟩, ⟨hr₁, cr₁⟩, hr, cr⟩ :=
    exists_isTensorTriple (C := C) M L'
  have hw : IsTensorOf (qcohProj Y) ![M.1, L'.1] w.1 :=
    ⟨s, Fin.forall_fin_two.2 ⟨⟨r₀, cr₀, hr₀⟩, ⟨r₁, cr₁, hr₁⟩⟩, r, cr, hr⟩
  refine ⟨mem_connectiveSheaves_of_iso i hLc, L', hL'c, w.1, hw, ?_⟩
  have := isEquivalence_underlyingToColours (C := C)
  obtain ⟨e₁⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := M) (y := L') hw
    (underlyingColour (C := C) w).2
  obtain ⟨e₂⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := L) (y := L') ht htpt
  let t' : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ :=
    ⟨t, (vertex_mem_fibre_iff C.proj _ t).2
      ((e₀.map C.proj).tgt_eq.symm.trans
        ((congrArg _ hpe₀).trans (NFin.fold.{u + 1} 0).tgt_eq))⟩
  let e : hoObj w ≅ hoObj t' := (underlyingToColours C).preimageIso
    (e₁ ≪≫ MonoidalCategory.whiskerRightIso ((underlyingToColours C).mapIso i) _ ≪≫ e₂.symm)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq e.hom
  obtain ⟨v, hv, hvc, hvt⟩ := IsUnitVertex.of_isInvertibleEdge hC.1 (x := t') (y := w)
    ⟨e₀.edge, hpe₀, he₀, e₀.tgt_eq⟩ (f := f)
    ((InfinityCat.isInvertibleEdge_iff_isIso_class f).2 (hf ▸ e.isIso_hom))
  exact ⟨_, fun i => i.elim0, SSet.Edge.mk v rfl hvt, hvc, hv⟩

/-- A line bundle pulls back to a line bundle. -/
theorem IsLineBundle.pullback {X : Prestack k} (f : X ⟶ Y) {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle Y L) : IsLineBundle X ((underlyingPullback f).app _ L) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hc, L', hc', t, ht, ht₀⟩ := hL
  have hF := isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f
  have hcon : ∀ {M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}, IsConnectiveSheaf Y M →
      IsConnectiveSheaf X ((underlyingPullback f).app _ M) := fun {M} hM x a i hi => by
    have h₀ : ((underlyingPullback f).app (op ⦋0⦌) M).1 =
        (Prestack.pullback f).app (op ⦋0⦌) M.1 := rfl
    have h : (evaluation X x ≫ (Mod _).ι).app _ ((underlyingPullback f).app _ M).1 =
        (evaluation Y ((dgPointsMap f).app _ x) ≫ (Mod _).ι).app _ M.1 := by
      rw [h₀, ← NatTrans.comp_app_apply, pullback_evaluation_ι f x]
    revert a
    rw [h]
    exact fun a => hM _ a i hi
  refine ⟨hcon hc, (underlyingPullback f).app _ L', hcon hc', (Prestack.pullback f).app _ t, ?_,
    (congrArg (fun z => InfinityCat.IsTensorOf (qcohProj X) z _)
      (funext fun i => i.elim0)).mp (ht₀.map hF)⟩
  refine (congrArg (fun z => InfinityCat.IsTensorOf (qcohProj X) z _) ?_).mp (ht.map hF)
  funext i
  fin_cases i <;> rfl

end DerivedGeometry.Prestack

end
