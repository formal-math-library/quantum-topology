import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionComparison
import Canon.Lemmas.DerivedGeometry.PiZeroZero
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Descent along the empty cover of a zero algebra

A derived stack has a contractible space of points over an animated algebra with zero `π₀`, as
this algebra is the empty product.  In the language of sieves, maps into the stack descend to the
empty sieve of the arrows out of such an algebra.

## Main results

* `InfinityCat.LeftLocalization.exists_isStronglyInitial_slice`: the trivial arrow is initial.
* `DerivedGeometry.restricts_empty_of_subsingleton`: descent along the empty cover.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The trivial arrow out of a point is strongly initial among all arrows out of it. -/
theorem exists_isStronglyInitial_slice {B : SSet.{u + 1}} [SSet.Quasicategory B]
    (π : B ⟶ nerve (CommAlgCat.{u} k)) (s : B _⦋0⦌) :
    ∃ c : (slice s) _⦋0⦌, (sliceEnd s).app _ c = s ∧
      (sliceEdge c).edge = (SSet.Edge.id s).edge ∧ IsStronglyInitial c := by
  have := innerFibration_of_quasicategory_nerve π
  have hid : edgeMap π (SSet.Edge.id s) = 𝟙 _ :=
    (congrArg nerve.homEquiv (SSet.Edge.map_id s (𝟙 B ≫ π))).trans (nerve.homEquiv_id _)
  obtain ⟨c, hc, hce, hci⟩ := exists_isStronglyInitial_unitArrows π (SSet.Edge.id s)
    (isCoCartesianEdge_of_isInvertibleEdge inferInstance _ ((InfinityCat.isInvertibleEdge_iff_edge _).1
      (InfinityCat.isInvertibleEdge_id s))) 1
    (by rw [hid]; exact isUnit_one)
    fun T g _ => ⟨g, by simp only [hid, Category.id_comp], fun f hf => by
      simpa only [hid, Category.id_comp] using hf⟩
  refine ⟨c, ?_, hce, fun n σ hσ => ?_⟩
  · exact (sliceEdge c).tgt_eq.symm.trans ((congrArg (B.δ 0) hce).trans (SSet.Edge.id s).tgt_eq)
  · have hall : ∀ a : (slice s) _⦋0⦌, a ∈ unitArrows π ![1] := fun a =>
      ⟨0, by simp only [Matrix.cons_val_fin_one, map_one, isUnit_one]⟩
    obtain ⟨τ, hτ⟩ := hci n (SSet.Subcomplex.lift σ (range_le_fullSubcomplex _ fun y => hall _))
      (Subtype.ext hσ)
    exact ⟨τ ≫ (fullSubcomplex _ _).ι, by rw [reassoc_of% hτ, SSet.Subcomplex.lift_ι]⟩

variable {W : Over (animatedAlgebras k)}

/-- Out of a simplicial set with a strongly initial vertex over a zero algebra, restriction to
one without vertices is a weak equivalence on maps into a derived stack. -/
theorem isWeakEquivalence_precomp_of_isEmpty (hW : IsDerivedStack W) {L E : SSet.{u + 1}}
    [IsEmpty (E _⦋0⦌)] {v : L _⦋0⦌} (hv : IsStronglyInitial v) {g : L ⟶ animatedAlgebras k}
    (hs : Subsingleton (pointRing (animatedAlgebras.piZero k) (𝟙 _) (g.app _ v))) (j : E ⟶ L)
    {f : E ⟶ animatedAlgebras k} (hj : j ≫ g = f) :
    HigherCat.IsWeakEquivalence (mapOver.precomp j hj W.hom) := by
  let Z := g.app _ v
  let σ : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ L := SSet.const v
  let incl : nerve (Discrete (ULift.{u + 1} (Fin 0)))ᵒᵖ ⟶ nerve (ProductShape.{u} 0)ᵒᵖ :=
    nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin 0)))).op
  have : IsEmpty (nerve (Discrete (ULift.{u + 1} (Fin 0)))ᵒᵖ _⦋0⦌) :=
    ⟨fun x => isEmptyElim (x.obj 0).unop.as.down⟩
  obtain ⟨i⟩ := nonempty_hom_of_isEmpty (X := nerve (Discrete (ULift.{u + 1} (Fin 0)))ᵒᵖ) E
  obtain ⟨i'⟩ := nonempty_hom_of_isEmpty (X := E) (nerve (Discrete (ULift.{u + 1} (Fin 0)))ᵒᵖ)
  have : IsIso i := ⟨i', hom_ext_of_isEmpty_vertex _ _, hom_ext_of_isEmpty_vertex _ _⟩
  have hσ : σ ≫ g = SSet.const Z := SSet.const_comp _ _
  have hloc : SSet.IsLocalAlong (emptyProductInclusion Z) W :=
    hW.2.1 0 _ (isProductDiagram_zero (isStronglyFinal_of_subsingleton_piZero hs))
  have hrest : HigherCat.IsWeakEquivalence (mapOver.precomp incl
      (show incl ≫ SSet.const Z = SSet.const Z from SSet.comp_const _ _) W.hom) :=
    CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
      ((SSet.isLocalAlong_iff_restricts _ hW.1).1 hloc) a
        (MorphismProperty.monomorphisms.infer_property a)
  have hi : i ≫ f = SSet.const Z := hom_ext_of_isEmpty_vertex _ _
  refine HigherCat.IsWeakEquivalence.of_comp_right (g := mapOver.precomp i hi W.hom)
    (isWeakEquivalence_precomp_leftAnodyne hW.1 i
      (fun _ _ q _ => HasLiftingProperty.of_left_iso i q) _) ?_
  have e : mapOver.precomp j hj W.hom ≫ mapOver.precomp i hi W.hom =
      mapOver.precomp σ hσ W.hom ≫ mapOver.precomp incl
        (show incl ≫ SSet.const Z = SSet.const Z from SSet.comp_const _ _) W.hom := by
    rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    exact precomp_congr (hom_ext_of_isEmpty_vertex _ _) _ _
  rw [e]
  refine HigherCat.IsWeakEquivalence.comp ?_ hrest
  refine isWeakEquivalence_precomp_of_isStronglyInitial hW.1 σ hσ
    (v := nerveEquiv.symm (op WithTerminal.star)) ?_
    ((SSet.InitialVertex.const_app_zero v _).symm ▸ hv)
  exact fun n τ hτ => nerve_boundary_extension_of_isInitial
    (WithTerminal.starTerminal.op : IsInitial (op (WithTerminal.star : ProductShape.{u} 0))) n τ hτ

/-- **Descent along the empty cover.** Maps into a derived stack descend to the empty sieve of
the arrows out of an animated algebra with zero `π₀`. -/
theorem restricts_empty_of_subsingleton (hW : IsDerivedStack W) (s : (animatedAlgebras k) _⦋0⦌)
    (hs : Subsingleton (pointRing (animatedAlgebras.piZero k) (𝟙 _) s)) :
    Restricts (subι (sliceEnd s) (fullSubcomplex (slice s) ∅)) W := by
  have := animatedAlgebras.quasicategory k
  have := fun {A : SSet.{u + 1}} (g : A ⟶ animatedAlgebras k) ↦ hW.1.kanComplex_mapOver g
  obtain ⟨c, hc, -, hci⟩ := exists_isStronglyInitial_slice (animatedAlgebras.piZero k) s
  let R := fullSubcomplex (slice s) ∅
  have : IsEmpty ((R : SSet.{u + 1}) _⦋0⦌) :=
    ⟨fun a => (vertex_mem_fullSubcomplex_iff a.1).1 a.2⟩
  have : Fibration (restr (subι (sliceEnd s) R) W) := hW.1.fibration_precomp R.ι rfl
  exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := restr (subι (sliceEnd s) R) W)
    (isWeakEquivalence_precomp_of_isEmpty hW hci (g := sliceEnd s) (hc.symm ▸ hs) R.ι _)

end DerivedGeometry
