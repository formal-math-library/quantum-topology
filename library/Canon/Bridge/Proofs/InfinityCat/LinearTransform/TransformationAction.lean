import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Family

/-!
# The action and transformations of linear functors

A transformation over `A` between two maps into `D`, as tensored over `A`, has components in the
underlying infinity-category at objects over `[0]`.  At a face pair these commute with the
actions, the entry being fixed.

See more: Lurie, *Higher algebra*, Example 4.2.2.4.

## Main results

* `InfinityCat.exists_componentEdge`: components in the fibres.
* `InfinityCat.componentEdge_natural`: they are natural there.
* `InfinityCat.leftModuleOfFunctor.actionIso_transformation`: they commute with the actions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

/-- A transformation over the base has its components in the fibres. -/
theorem exists_componentEdge {M N S : SSet.{u}} {q : M ⟶ S} {q' : N ⟶ S} {P Q : M ⟶ N}
    (hP : P ≫ q' = q) (hQ : Q ≫ q' = q) {θ : M ⊗ Δ[1] ⟶ N} (h₀ : ι₀ ≫ θ = P) (h₁ : ι₁ ≫ θ = Q)
    (hθ : θ ≫ q' = fst _ _ ≫ q) {s : S _⦋0⦌} (v : (fibre q s : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge ((fibreMap P hP s).app _ v) ((fibreMap Q hQ s).app _ v),
      e.edge.1 = (MapEdge.component θ h₀ h₁ v.1).edge := by
  refine exists_fibre_edge_of_app_eq (p := q') _ (MapEdge.component θ h₀ h₁ v.1).src_eq
    (MapEdge.component θ h₀ h₁ v.1).tgt_eq ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [Category.assoc, hθ, lift_fst_assoc, const_comp, yonedaEquiv_const_edge,
    (vertex_mem_fibre_iff _ _ _).1 v.2]

/-- The components in the fibres are natural. -/
theorem componentEdge_natural {M N S : SSet.{u}} {q : M ⟶ S} {q' : N ⟶ S} {P Q : M ⟶ N}
    (hP : P ≫ q' = q) (hQ : Q ≫ q' = q) {θ : M ⊗ Δ[1] ⟶ N} (h₀ : ι₀ ≫ θ = P) (h₁ : ι₁ ≫ θ = Q)
    (hθ : θ ≫ q' = fst _ _ ≫ q) {s : S _⦋0⦌} [hM : Quasicategory (fibre q s : SSet.{u})]
    [hN : Quasicategory (fibre q' s : SSet.{u})] {v w : (fibre q s : SSet.{u}) _⦋0⦌}
    (e : Edge v w) (a : Edge ((fibreMap P hP s).app _ v) ((fibreMap Q hQ s).app _ v))
    (ha : a.edge.1 = (MapEdge.component θ h₀ h₁ v.1).edge)
    (a' : Edge ((fibreMap P hP s).app _ w) ((fibreMap Q hQ s).app _ w))
    (ha' : a'.edge.1 = (MapEdge.component θ h₀ h₁ w.1).edge) :
    HomotopyCategory.homMk (e.map (fibreMap P hP s)).toTruncated ≫
        HomotopyCategory.homMk a'.toTruncated =
      HomotopyCategory.homMk a.toTruncated ≫
        HomotopyCategory.homMk (e.map (fibreMap Q hQ s)).toTruncated := by
  let θs : (fibre q s : SSet.{u}) ⊗ Δ[1] ⟶ fibre q' s :=
    Subcomplex.lift ((fibre q s).ι ▷ Δ[1] ≫ θ) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hθ, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hs : θs ≫ (fibre q' s).ι = (fibre q s).ι ▷ Δ[1] ≫ θ := Subcomplex.lift_ι _ _
  have hs₀ : ι₀ ≫ θs = fibreMap P hP s := by
    rw [← cancel_mono (fibre q' s).ι, Category.assoc, hs, ι₀_comp_assoc, h₀, fibreMap,
      Subcomplex.lift_ι]
  have hs₁ : ι₁ ≫ θs = fibreMap Q hQ s := by
    rw [← cancel_mono (fibre q' s).ι, Category.assoc, hs, ι₁_comp_assoc, h₁, fibreMap,
      Subcomplex.lift_ι]
  exact HoCat.square_congr (HoCat.component_natural (C := ⟨_, hM⟩) (D := ⟨_, hN⟩)
    (f := ObjectProperty.homMk (fibreMap P hP s)) (g := ObjectProperty.homMk (fibreMap Q hQ s))
    θs hs₀ hs₁ e) rfl
    (Subtype.ext ((HoCat.component_whiskerRight θ (fibre q s).ι w).trans ha'.symm))
    (Subtype.ext ((HoCat.component_whiskerRight θ (fibre q s).ι v).trans ha.symm)) rfl

/-- The class of an edge with degenerate simplex is an identity. -/
private theorem exists_homMk_eq_eqToHom {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) (z : X _⦋0⦌)
    (h : e.edge = (Edge.id z).edge) :
    ∃ hxy, HomotopyCategory.homMk e.toTruncated =
      eqToHom (hxy : HomotopyCategory.mk (V := (truncation 2).obj X) x =
        HomotopyCategory.mk y) := by
  obtain rfl : x = z := e.src_eq.symm.trans ((congrArg _ h).trans (Edge.id z).src_eq)
  obtain rfl : y = x := e.tgt_eq.symm.trans ((congrArg _ h).trans (Edge.id x).tgt_eq)
  obtain rfl : e = Edge.id y := Edge.ext h
  exact ⟨rfl, HomotopyCategory.homMk_id _⟩

namespace leftModuleOfFunctor

variable {D : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {g : A ⟶ associativeMonoidalTotal D.proj} {M : SSet.{u}} {r : M ⟶ A}
  {P Q : M ⟶ leftModuleOfFunctor (associativeMonoidal D.proj) g}

/-- **Transformations commute with the actions.** -/
theorem actionIso_transformation [Quasicategory M] (hp : IsCoCartesianFibration p)
    (hg : IsMonoidalFunctor p (associativeMonoidal D.proj) g)
    (hP : P ≫ toAlgebra (associativeMonoidal D.proj) g ≫ p = r ≫ p)
    (hQ : Q ≫ toAlgebra (associativeMonoidal D.proj) g ≫ p = r ≫ p)
    (hPc : ∀ e, IsCoCartesianEdge (r ≫ p) e →
      IsCoCartesianEdge (toAlgebra (associativeMonoidal D.proj) g ≫ p) (P.app _ e))
    (hQc : ∀ e, IsCoCartesianEdge (r ≫ p) e →
      IsCoCartesianEdge (toAlgebra (associativeMonoidal D.proj) g ≫ p) (Q.app _ e))
    {θ : M ⊗ Δ[1] ⟶ leftModuleOfFunctor (associativeMonoidal D.proj) g} (h₀ : ι₀ ≫ θ = P)
    (h₁ : ι₁ ≫ θ = Q) (hθ : θ ≫ toAlgebra (associativeMonoidal D.proj) g = fst _ _ ≫ r)
    {y : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} (E : FacePair (r ≫ p) y v₀ v₁)
    (a₀ : Edge ((fibreMap P hP _).app _ v₀) ((fibreMap Q hQ _).app _ v₀))
    (ha₀ : a₀.edge.1 = (MapEdge.component θ h₀ h₁ v₀.1).edge)
    (a₁ : Edge ((fibreMap P hP _).app _ v₁) ((fibreMap Q hQ _).app _ v₁))
    (ha₁ : a₁.edge.1 = (MapEdge.component θ h₀ h₁ v₁.1).edge) :
    ∃ h, (markedColours hg.1).map (HomotopyCategory.homMk a₁.toTruncated) ≫
        (actionIso hg hp (E.map Q hQ hQc)).hom =
      (actionIso hg hp (E.map P hP hPc)).hom ≫
        ((eqToHom h : (entryColours hg.1).obj (HomotopyCategory.mk
              (entry.app _ ((fibreMap P hP _).app _ y))) ⟶
            (entryColours hg.1).obj (HomotopyCategory.mk
              (entry.app _ ((fibreMap Q hQ _).app _ y)))) ⊗ₘ
          (markedColours hg.1).map (HomotopyCategory.homMk a₀.toTruncated)) := by
  have hD := (isDeltaMonoidal_associativeMonoidal (hq := D.isSymmetricMonoidal)
    D.proj).isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := (hg.isCoCartesianFibration_module hp hD).1
  have hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal D.proj) g) :=
    quasicategory_of_innerFibration (toAlgebra (associativeMonoidal D.proj) g ≫ p)
  obtain ⟨u, hu⟩ := exists_componentEdge hP hQ h₀ h₁ (by rw [reassoc_of% hθ]) y
  have hsq : ∀ {v : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} (c : Edge y.1 v.1)
      (a : Edge ((fibreMap P hP _).app _ v) ((fibreMap Q hQ _).app _ v)),
      a.edge.1 = (MapEdge.component θ h₀ h₁ v.1).edge →
      HomotopyCategory.homMk (c.map P).toTruncated ≫
          HomotopyCategory.homMk (a.map (fibre _ _).ι).toTruncated =
        HomotopyCategory.homMk (u.map (fibre _ _).ι).toTruncated ≫
          HomotopyCategory.homMk (c.map Q).toTruncated := fun {v} c a ha =>
    HoCat.square_congr (HoCat.component_natural (C := ⟨M, inferInstance⟩)
      (D := ⟨leftModuleOfFunctor (associativeMonoidal D.proj) g, hN⟩)
      (f := ObjectProperty.homMk P) (g := ObjectProperty.homMk Q) θ h₀ h₁ c) rfl ha.symm hu.symm
      rfl
  have hent : (u.map (entry (g := g) (p := p))).edge =
      (Edge.id ((fibreMap r rfl (NDelta.corolla 1)).app _ y)).edge := by
    refine Subtype.ext ?_
    change (toAlgebra (associativeMonoidal D.proj) g).app _ u.edge.1 = _
    rw [hu]
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hθ, lift_fst_assoc, const_comp, yonedaEquiv_const_edge]
    rfl
  obtain ⟨h, he⟩ := exists_homMk_eq_eqToHom (u.map (entry (g := g) (p := p))) _ hent
  refine ⟨congrArg (entryColours hg.1).obj h, ?_⟩
  rw [← eqToHom_map (entryColours hg.1) h, ← he]
  exact actionIso_natural hg hp (E.map P hP hPc) (E.map Q hQ hQc) u a₀ a₁
    (hsq E.face₀ a₀ ha₀) (hsq E.face₁ a₁ ha₁)

end leftModuleOfFunctor

end InfinityCat
