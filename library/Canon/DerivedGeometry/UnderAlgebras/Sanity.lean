import Canon.DerivedGeometry.EtaleAlgebras
import Canon.DerivedGeometry.UnderAlgebras
import Canon.DerivedGeometry.UnderAlgebras.Slice.Sanity
import Canon.Lemmas.DerivedGeometry.BaseChange.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.AcyclicVertex
import Canon.Lemmas.InfinityCat.ColimitInterchange

/-!
# Tests for `π₀` of the algebras over an animated algebra

An edge `A ⟶ B` of animated algebras is an algebra over `A`, and `π₀` takes it to `π₀ B` with the
structure map that `π₀` makes of the edge. In every dimension the map to algebras over `π₀ A`
forgets to `π₀` of the underlying algebras, so it takes an edge to `π₀` of that edge.

Every algebra over `π₀ A` is `π₀` of an algebra over `A`; the localisations `A[r⁻¹]` are examples.
It is not `π₀` of one alone: over `ℚ` there is an algebra with the same `π₀` as the ground ring and
with `π₁` not zero.
-/

noncomputable section

namespace DerivedGeometry.UnderAlgebrasSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

variable {k : Type u} [CommRing k] {A B : (animatedAlgebras k) _⦋0⦌}

/-- The cylinder on the algebras over `A` is the universal arrow of algebras out of `A`. -/
theorem existsUnique_underCylinder {Z : SSet.{u + 1}} (H : Z ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hH : ι₀ ≫ H = SSet.const A) :
    ∃! f : Z ⟶ animatedAlgebras.algebrasUnder A,
      (f ▷ Δ[1]) ≫ animatedAlgebras.underCylinder A = H :=
  existsUnique_cylinder H hH

/-- The map `π₀ A ⟶ π₀ B` of an edge from `A` to `B`. -/
abbrev piZeroEdge (e : Edge A B) :
    (animatedAlgebras.piZeroChain A).obj (0 : Fin 1) ⟶
      (animatedAlgebras.piZeroChain B).obj (0 : Fin 1) :=
  nerve.homEquiv (e.map (animatedAlgebras.piZero k))

theorem under_mk_homEquiv_congr {D : Type*} [Category D] {x y y' : (nerve D) _⦋0⦌}
    (e : Edge x y) (e' : Edge x y') (h : e.edge = e'.edge) :
    Under.mk (nerve.homEquiv e) = Under.mk (nerve.homEquiv e') := by
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  rw [Edge.ext h]

theorem underCylinder_vertexOfEdge (e : Edge A B) :
    (animatedAlgebras.underCylinder A).app _
        (((animatedAlgebras.algebrasUnder A).σ 0 (vertexOfEdge e),
          yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
          (animatedAlgebras.algebrasUnder A ⊗ Δ[1]) _⦋1⦌) = e.edge := by
  change (yonedaEquiv.symm e.edge).app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = e.edge
  rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

theorem under_mk_componentEdge {X Y : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D]
    (H : X ⊗ Δ[1] ⟶ Y) (P : Y ⟶ nerve D) {a b : Y _⦋0⦌} {q : X ⟶ nerve D}
    (h₀ : ι₀ ≫ H ≫ P = SSet.const (P.app _ a)) (h₁ : ι₁ ≫ H ≫ P = q) (x : X _⦋0⦌) (e : Edge a b)
    (he : H.app _ ((X.σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) : (X ⊗ Δ[1]) _⦋1⦌) =
      e.edge) :
    (Under.mk (nerve.homEquiv (InfinityCat.componentEdge (H ≫ P) h₀ h₁ x) :) :
      Under ((P.app (op ⦋0⦌) a : ComposableArrows D 0).obj (0 : Fin 1))) =
      Under.mk (nerve.homEquiv (e.map P) :
        (P.app (op ⦋0⦌) a : ComposableArrows D 0).obj (0 : Fin 1) ⟶
          (P.app (op ⦋0⦌) b : ComposableArrows D 0).obj (0 : Fin 1)) :=
  under_mk_homEquiv_congr
    ((InfinityCat.componentEdge (H ≫ P) h₀ h₁ x).ofEq (const_app_zero (P.app _ a) x) rfl)
    (e.map P) (by
    change P.app _ (H.app _ _) = P.app _ e.edge
    rw [he])

/-- The structure map of the algebra of an edge is `π₀` of the edge. -/
theorem underObj_vertexOfEdge (e : Edge A B) :
    animatedAlgebras.underObj A (vertexOfEdge e) = Under.mk (piZeroEdge e) := by
  unfold animatedAlgebras.underObj animatedAlgebras.underStructure
  exact under_mk_componentEdge (animatedAlgebras.underCylinder A) (animatedAlgebras.piZero k)
    (by rw [← Category.assoc, animatedAlgebras.ι₀_underCylinder, SSet.const_comp])
    (by rw [← Category.assoc, animatedAlgebras.ι₁_underCylinder])
    (vertexOfEdge e) e (underCylinder_vertexOfEdge e)

theorem piZeroUnder_app_zero (s : (animatedAlgebras.algebrasUnder A) _⦋0⦌) :
    nerveEquiv ((animatedAlgebras.piZeroUnder A).app _ s) =
      (animatedAlgebras.underToAlgebra _).obj (animatedAlgebras.underObj A s) := by
  rw [animatedAlgebras.piZeroUnder, NatTrans.comp_app, ConcreteCategory.comp_apply,
    nerveLift_app_zero]
  rfl

/-- An edge `A ⟶ B` is an algebra over `A` that `π₀` takes to `π₀ B` with the structure map
`π₀ A ⟶ π₀ B` of the edge. -/
theorem exists_piZeroUnder_eq_of_edge (e : Edge A B) :
    ∃ s : (animatedAlgebras.algebrasUnder A) _⦋0⦌,
      letI := (piZeroEdge e).hom.toRingHom.toAlgebra
      nerveEquiv ((animatedAlgebras.piZeroUnder A).app _ s) =
        CommAlgCat.of ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))
          ((animatedAlgebras.piZeroChain B).obj (0 : Fin 1)) :=
  ⟨vertexOfEdge e, (piZeroUnder_app_zero _).trans
    (congrArg (animatedAlgebras.underToAlgebra _).obj (underObj_vertexOfEdge e))⟩

/-- The underlying ring of the image of an algebra over `A` is `π₀` of its algebra. -/
theorem coe_piZeroUnder (s : (animatedAlgebras.algebrasUnder A) _⦋0⦌) :
    ((nerveEquiv ((animatedAlgebras.piZeroUnder A).app _ s) :
        CommAlgCat.{u} ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) : Type u) =
      ((animatedAlgebras.piZeroChain ((altSlice.forget _).app _ s)).obj (0 : Fin 1) : Type u) := by
  rw [piZeroUnder_app_zero]
  rfl

/-- On the underlying sets, the map to algebras over `π₀ A` is `π₀` of the underlying algebras,
on morphisms as on objects. -/
theorem piZeroUnder_comp_forget :
    animatedAlgebras.piZeroUnder A ≫
        nerveMap (CategoryTheory.forget
          (CommAlgCat.{u} ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1)))) =
      altSlice.forget _ ≫ animatedAlgebras.piZero k ≫
        nerveMap (CategoryTheory.forget (CommAlgCat.{u} k)) := by
  have h : nerveLift.{u, u + 1} (animatedAlgebras.underObj A) (animatedAlgebras.underMap A)
        (animatedAlgebras.underMap_id A) (animatedAlgebras.underMap_comp A) ≫
      nerveMap (Under.forget _) = altSlice.forget _ ≫ animatedAlgebras.piZero k := by
    refine hom_ext_of_app_one fun z => ?_
    let e : Edge ((animatedAlgebras.algebrasUnder A).δ 1 z)
        ((animatedAlgebras.algebrasUnder A).δ 0 z) := Edge.mk z rfl rfl
    show (nerveMap _).app _ ((nerveLift.{u, u + 1} _ _ _ _).app _ e.edge) = _
    rw [nerveLift_app_edge]
    refine Eq.trans ?_ ((nerve.mk₁_homEquiv_apply
      (e.map (altSlice.forget _ ≫ animatedAlgebras.piZero k))).trans (ComposableArrows.mk₁_hom _))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [← reassoc_of% h, animatedAlgebras.piZeroUnder, Category.assoc]
  exact congrArg _ rfl

/-- On the étale algebras over `A`, which the source considers, the functor is `π₀` to the étale
algebras over `π₀ A`. -/
theorem piZeroEtale_comp_nerveMap_ι :
    animatedAlgebras.piZeroEtale A ≫ nerveMap (ObjectProperty.ι _) =
      Subcomplex.ι _ ≫ animatedAlgebras.piZeroUnder A :=
  toNerveFull_ι _ _ _

/-- Every map from `π₀ A` to an algebra is, up to isomorphism, `π₀` of an edge out of `A`. -/
theorem exists_piZeroEdge_comp_eq {S : CommAlgCat.{u} k}
    (h : (animatedAlgebras.piZeroChain A).obj (0 : Fin 1) ⟶ S) :
    ∃ (B : (animatedAlgebras k) _⦋0⦌) (e : Edge A B)
      (i : (animatedAlgebras.piZeroChain B).obj (0 : Fin 1) ≅ S), piZeroEdge e ≫ i.hom = h := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  obtain ⟨c, hc⟩ := exists_piZero_ofAlgebraFunctor_iso k
  have key : ∀ b : (nerve (CommAlgCat.{u} k)) _⦋0⦌, b = (animatedAlgebras.piZero k).app _ A →
      ∃ e : Edge A ((animatedAlgebras.ofAlgebraFunctor k).app _ b), IsIso (piZeroEdge e) := by
    rintro _ rfl
    exact ⟨_, animatedAlgebras.isIso_piZero_unit adj A⟩
  obtain ⟨R, e, he⟩ : ∃ (R : CommAlgCat.{u} k) (e : Edge A
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R))),
        IsIso (piZeroEdge e) := ⟨_, key _ (nerveEquiv.symm_apply_apply _)⟩
  let j := asIso (piZeroEdge e)
  let f : R ⟶ S := (c R).inv ≫ j.inv ≫ h
  obtain ⟨d, ⟨σ⟩⟩ := exists_compStruct e (ofAlgebraEdge k f)
  have hd : piZeroEdge e ≫ piZeroEdge (ofAlgebraEdge k f) = piZeroEdge d :=
    nerve.homEquiv_comp (σ.map (animatedAlgebras.piZero k))
  have hf : piZeroEdge (ofAlgebraEdge k f) ≫ (c S).hom = (c R).hom ≫ f := hc f
  refine ⟨_, d, c S, ?_⟩
  rw [← hd, Category.assoc, hf]
  exact (congrArg (piZeroEdge e ≫ ·) ((c R).hom_inv_id_assoc _)).trans (j.hom_inv_id_assoc h)

/-- Every algebra over `π₀ A` is `π₀` of an algebra over `A`. -/
theorem exists_piZeroUnder_iso
    (S : CommAlgCat.{u} ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) :
    ∃ s : (animatedAlgebras.algebrasUnder A) _⦋0⦌,
      Nonempty ((nerveEquiv ((animatedAlgebras.piZeroUnder A).app _ s) :
        CommAlgCat.{u} ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) ≅ S) := by
  let P := (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)
  let : Algebra k S := ((algebraMap P S).comp (algebraMap k P)).toAlgebra
  let h : P ⟶ CommAlgCat.of k S :=
    CommAlgCat.ofHom { algebraMap P S with commutes' := fun _ => rfl }
  obtain ⟨B, e, i, hi⟩ := exists_piZeroEdge_comp_eq h
  obtain ⟨s, hs⟩ := exists_piZeroUnder_eq_of_edge e
  refine ⟨s, ?_⟩
  rw [hs]
  let := (piZeroEdge e).hom.toRingHom.toAlgebra
  exact ⟨CommAlgCat.isoMk (AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso i).toRingEquiv)
    fun r => congrArg (fun g => g.hom r) hi)⟩

/-- **The localisation `A[r⁻¹]`**: for an element `r` of `π₀ A` there is an algebra over `A` that
`π₀` takes to the localisation of `π₀ A` at `r`. -/
theorem exists_isLocalization_piZeroUnder
    (r : (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)) :
    ∃ s : (animatedAlgebras.algebrasUnder A) _⦋0⦌,
      IsLocalization.Away r (nerveEquiv ((animatedAlgebras.piZeroUnder A).app _ s) :
        CommAlgCat.{u} ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))) := by
  obtain ⟨s, ⟨i⟩⟩ := exists_piZeroUnder_iso (A := A) (CommAlgCat.of _ (Localization.Away r))
  exact ⟨s, IsLocalization.isLocalization_of_algEquiv (Submonoid.powers r)
    (CommAlgCat.algEquivOfIso i).symm⟩

/-- `π₀` of the discrete animated algebra of the ground ring is the ground ring. -/
theorem bijective_algebraMap_piZero_ground :
    Function.Bijective (algebraMap k ((animatedAlgebras.piZeroChain
      (animatedAlgebras.ofAlgebra (k := k) k)).obj (0 : Fin 1))) := by
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) k
  refine (Function.Bijective.of_comp_iff' (CommAlgCat.algEquivOfIso i).bijective _).1 ?_
  convert Function.bijective_id (α := k)
  exact funext (CommAlgCat.algEquivOfIso i).commutes

open animatedAlgebras in
/-- **Higher homotopy groups are forgotten**: over `ℚ` there is an algebra whose `π₀` is that of
the ground ring and whose `π₁` is not zero. -/
theorem exists_bijective_algebraMap_nontrivial :
    let A := ofAlgebra (k := ℚ) ℚ
    ∃ s : (algebrasUnder A) _⦋0⦌,
      Function.Bijective (algebraMap ((piZeroChain A).obj (0 : Fin 1))
        (nerveEquiv ((piZeroUnder A).app _ s) :
          CommAlgCat.{0} ((piZeroChain A).obj (0 : Fin 1)))) ∧
        Nontrivial (homotopyGroup 1 ((altSlice.forget _).app _ s) (0 : Fin 1)) := by
  intro A
  obtain ⟨e⟩ := (isStronglyInitial_ofAlgebra (k := ℚ)).nonempty_edge DGExamples.closedOddVertex
  refine ⟨vertexOfEdge e, ?_, ?_⟩
  · rw [piZeroUnder_app_zero, underObj_vertexOfEdge]
    change Function.Bijective (piZeroEdge e).hom
    refine (Function.Bijective.of_comp_iff _ bijective_algebraMap_piZero_ground).1 ?_
    convert FurtherTheory.HomotopyAlgebra.bijective_algebraMap_piZero_closedOdd
    exact funext (piZeroEdge e).hom.commutes
  · rw [forget_vertexOfEdge]
    exact DGExamples.nontrivial_homotopyGroup_one

end DerivedGeometry.UnderAlgebrasSanity

end
