import Canon.DerivedGeometry.EtaleLift.Proofs.PiZeroEquivalence
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift

/-!
# Étale algebras lift from `π₀`

When passing from dg algebras to animated algebras is an equivalence, taking `π₀` from étale
algebras over an animated algebra `A` to étale algebras over `π₀ A` is an equivalence: the étale
edges out of `A` are coCartesian for `π₀` and every étale algebra over `π₀ A` is an image.

* `DerivedGeometry.animatedAlgebras.isEquivalence_piZeroEtale_of_toAnimated`: the equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] {A B : (animatedAlgebras k) _⦋0⦌}

/-- An edge out of `A` is the structure edge of an algebra over `A`. -/
theorem exists_structureEdge_eq (e : Edge A B) :
    ∃ s : (algebrasUnder A) _⦋0⦌, structureEdge A s = e.edge := by
  obtain ⟨F, hF⟩ := altSlice.exists_map_of_cylinder A
    (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (by
      rw [← Category.assoc, ι₀_snd, SSet.const_comp]
      refine congrArg SSet.const ?_
      refine (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (Eq.trans ?_ e.src_eq)
      exact congrArg (fun g => (animatedAlgebras k).map (Quiver.Hom.op g) e.edge)
        (SimplexCategory.Hom.ext_zero_left _ _))
  refine ⟨SSet.yonedaEquiv F, ?_⟩
  have h := congrArg (fun φ : Δ[0] ⊗ Δ[1] ⟶ animatedAlgebras k =>
    φ.app _ ((Δ[0] : SSet.{u + 1}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0])),
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) hF
  refine Eq.trans ?_ (h.trans ?_)
  · show (underCylinder A).app _ ((algebrasUnder A).σ 0 (SSet.yonedaEquiv F),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
      (altSlice.pointCylinder A).app _
        (F.app _ ((Δ[0] : SSet.{u + 1}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0]))), _)
    rw [σ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp]
    rfl
  · show (SSet.yonedaEquiv.symm e.edge).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = e.edge
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

omit [CommRing k] in
/-- Algebras under a vertex given by the edges of a cylinder with one underlying edge agree. -/
theorem under_mk_componentEdge_eq {X Y : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D]
    (H : X ⊗ Δ[1] ⟶ Y) (P : Y ⟶ nerve D) {a b : Y _⦋0⦌} {q : X ⟶ nerve D}
    (h₀ : ι₀ ≫ H ≫ P = SSet.const (P.app _ a)) (h₁ : ι₁ ≫ H ≫ P = q) (x : X _⦋0⦌) (e : Edge a b)
    (he : (homotopyEdge H x).edge = e.edge) :
    (Under.mk (nerve.homEquiv (componentEdge (H ≫ P) h₀ h₁ x) :) :
      Under ((P.app (op ⦋0⦌) a : ComposableArrows D 0).obj (0 : Fin 1))) =
      Under.mk (nerve.homEquiv (e.map P) :
        (P.app (op ⦋0⦌) a : ComposableArrows D 0).obj (0 : Fin 1) ⟶
          (P.app (op ⦋0⦌) b : ComposableArrows D 0).obj (0 : Fin 1)) := by
  have key : ∀ {x y y' : (nerve D : SSet.{u + 1}) _⦋0⦌} (d : Edge x y) (d' : Edge x y'),
      d.edge = d'.edge → Under.mk (nerve.homEquiv d) = Under.mk (nerve.homEquiv d') := by
    intro x y y' d d' hd
    obtain rfl : y = y' := d.tgt_eq.symm.trans ((congrArg _ hd).trans d'.tgt_eq)
    rw [Edge.ext hd]
  exact key ((componentEdge (H ≫ P) h₀ h₁ x).ofEq (const_app_zero (P.app _ a) x) rfl) (e.map P)
    (congrArg (P.app _) he)

/-- The algebra under `π₀ A` of an algebra with a given structure edge is `π₀` of that edge. -/
theorem underObj_of_structureEdge_eq (e : Edge A B) {s : (algebrasUnder A) _⦋0⦌}
    (h : structureEdge A s = e.edge) :
    underObj A s = Under.mk (Y := (piZeroChain B).obj (0 : Fin 1))
      (nerve.homEquiv (e.map (piZero k))) := by
  unfold underObj underStructure
  exact under_mk_componentEdge_eq (underCylinder A) (piZero k)
    (by rw [← Category.assoc, ι₀_underCylinder, SSet.const_comp])
    (by rw [← Category.assoc, ι₁_underCylinder]) s e h

variable [Algebra ℚ k]

/-- **Étale algebras lift from `π₀`**, given the equivalence with animated algebras. -/
theorem isEquivalence_piZeroEtale_of_toAnimated
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (A : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsEquivalence (piZeroEtale A) := by
  refine isEquivalence_piZeroEtale A
    (fun s hs => isCoCartesianEdge_of_isEtale hT (e := homotopyEdge (underCylinder A) s |>.ofEq
      (by rw [ι₀_underCylinder, const_app_zero]) rfl) hs)
    fun X => ?_
  obtain ⟨B, e, i, he, -, hi⟩ := exists_etale_edge hT A (B₀ := X.obj.right) X.obj.hom
    (by
      let := X.obj.hom.hom.toRingHom.toAlgebra
      exact RingHom.etale_algebraMap.2 X.property)
  obtain ⟨s, hs⟩ := exists_structureEdge_eq e
  have hmem : IsEtale (structureEdge A s) := by rw [hs]; exact he
  refine ⟨⟨s, (vertex_mem_fullSubcomplex_iff _).2 hmem⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
  refine eqToIso (Eq.trans ?_ (underObj_of_structureEdge_eq e hs)) ≪≫
    Under.isoMk (f := Under.mk (Y := (piZeroChain B).obj (0 : Fin 1))
      (nerve.homEquiv (e.map (piZero k)))) i hi
  refine Eq.trans ?_ ((congrArg nerveEquiv (nerveLift_app_zero.{u, u + 1}
    (E := Under ((piZeroChain A).obj (0 : Fin 1))) (underObj A) (underMap A) (underMap_id A)
    (underMap_comp A) s)).trans (Equiv.apply_symm_apply _ _))
  rfl

end DerivedGeometry.animatedAlgebras

end
