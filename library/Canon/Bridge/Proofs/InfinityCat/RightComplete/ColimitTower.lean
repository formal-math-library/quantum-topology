import Canon.Bridge.Proofs.InfinityCat.RightComplete.SequenceColimit
import Canon.Lemmas.InfinityCat.ColimitVertexMove

/-!
# Towers of covers with a last term are colimit cones

The last term of a tower of covers receives a map from the colimit of the integers, compatible
with the legs.  Both legs of an integer being isomorphisms on cohomology in its degrees, the map is
a quasi-isomorphism of K-injective complexes, hence invertible, so the tower is a colimit cone.
So forgetting the last term is a trivial fibration on towers of covers.

## Main results

* `InfinityCat.RightCompleteness.isColimitOver_of_isCoverTower`
* `InfinityCat.RightCompleteness.exists_restriction_derived`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.RightCompleteness

open DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

omit [IsGrothendieckAbelian.{w} A] in
/-- An edge invertible on all cohomology is invertible. -/
theorem isInvertibleEdge_of_homologyAt {x y : (derivedInfinityCategory A) _⦋0⦌} (e : Edge x y)
    (h : ∀ i, IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e.toTruncated))) :
    IsInvertibleEdge e := by
  let _ : HasDerivedCategory.{max u v} A := HasDerivedCategory.standard A
  have := isKInjective_derivedUnderlying x
  have := isKInjective_derivedUnderlying y
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge e
  have : QuasiIso φ := (quasiIso_iff φ).2 fun i =>
    (quasiIsoAt_iff_isIso_homologyMap φ i).2 ((isIso_homologyAt_iff e hφ i).1 (h i))
  have : IsIso ((toHomotopy A).map (Truncated.HomotopyCategory.homMk e.toTruncated)) := by
    rw [toHomotopy_map e hφ]
    obtain ⟨q, hq⟩ := (CochainComplex.IsKInjective.quasiIso_iff φ).1 inferInstance
    rw [← hq]
    exact (HomotopyCategory.isoOfHomotopyEquiv q).isIso_hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e
    (isIso_of_reflects_iso _ (toHomotopy A))
  exact ⟨_, _, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

omit [IsGrothendieckAbelian.{w} A] in
/-- The leg at an integer of a tower with a last term is a cover. -/
theorem isIso_homologyAt_leg {G : nerve Index.{max u v} ⟶ derivedInfinityCategory A}
    (hG : IsCoverTower (Cover A) G) (k i : ℤ) (hi : i ≤ k) {a b : (derivedInfinityCategory A) _⦋0⦌}
    (e : Edge a b)
    (he : e.edge = edgeValue G (show idx k ≤ top from ULift.up_le.2 le_top)) :
    IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e.toTruncated)) := by
  have h := hG.2 k
  rw [← he, cover_iff] at h
  exact h.2 i hi

/-- **A tower of covers with a last term is a colimit cone.** -/
theorem isColimitOver_of_isCoverTower {G : nerve Index.{max u v} ⟶ derivedInfinityCategory A}
    (hG : IsCoverTower (Cover A) G) :
    NerveCone.IsColimitOver (Limits.terminal.from (derivedInfinityCategory A))
      (nerveMap topCone ≫ G) := by
  obtain ⟨G', hG', hcov, hc⟩ := exists_colimitTower.{w} (nerveMap levelIncl ≫ G)
    (isLevelTower_restrict hG)
  let K := KanExtension.Below.{max u v, max u v} isLevel top.{max u v}
  let h := NerveCone.cylinder K ≫ nerveMap topCone ≫ G'
  let c := NerveCone.cylinder K ≫ nerveMap topCone ≫ G
  let x := G'.app (op ⦋0⦌) (nerveEquiv.symm top)
  let y := G.app (op ⦋0⦌) (nerveEquiv.symm top)
  have hincl : Join.inclLeft K (Fin 1) ⋙ topCone.{max u v} = ofBelow ⋙ levelIncl :=
    CategoryTheory.Functor.ext (fun a => (idx_levelOfNeTop a.left.obj a.left.property).symm)
      fun _ _ _ => Subsingleton.elim _ _
  have hbase : ∀ H : nerve Index.{max u v} ⟶ derivedInfinityCategory A,
      ι₀ ≫ NerveCone.cylinder K ≫ nerveMap topCone ≫ H =
        nerveMap ofBelow ≫ nerveMap levelIncl ≫ H := fun H => by
    rw [← Category.assoc, ι₀_cylinder, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ H) (congrArg nerveMap hincl)
  have hapex : ∀ H : nerve Index.{max u v} ⟶ derivedInfinityCategory A,
      ι₁ ≫ NerveCone.cylinder K ≫ nerveMap topCone ≫ H =
        SSet.const (H.app (op ⦋0⦌) (nerveEquiv.symm top)) := fun H => by
    rw [← Category.assoc, NerveCone.ι₁_cylinder, const_comp]
    exact congrArg SSet.const (congrArg (H.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have h₁ : ι₁ ≫ h = SSet.const x := hapex G'
  have c₁ : ι₁ ≫ c = SSet.const y := hapex G
  have c₀ : ι₀ ≫ c = ι₀ ≫ h := by rw [hbase, hbase, hG']
  obtain ⟨u, hu⟩ := IsColimitCocone.exists_cls_comp_constCls_eq hc rfl h₁ (MapEdge.cls c c₀ c₁)
  have hiso : IsInvertibleEdge u := isInvertibleEdge_of_homologyAt u fun i => by
    let v : (nerve K) _⦋0⦌ := nerveEquiv.symm (toBelow.obj ⟨i⟩)
    have hedge : ∀ H : nerve Index.{max u v} ⟶ derivedInfinityCategory A,
        SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ NerveCone.cylinder K ≫
          nerveMap topCone ≫ H) = edgeValue H (show idx i ≤ top from ULift.up_le.2 le_top) :=
      fun H => congrArg (H.app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
    have hl : IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk
        ((MapEdge.component h rfl h₁ v).ofEq rfl (const_app_vertex x v)).toTruncated)) :=
      isIso_homologyAt_leg hcov i i le_rfl _ (hedge G')
    let P := (MapEdge.component c c₀ c₁ v).ofEq rfl (const_app_vertex y v)
    have hP : IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk P.toTruncated)) :=
      isIso_homologyAt_leg hG i i le_rfl _ (hedge G)
    have hcomp := congrArg (homologyAt A i).map (homMk_leg_comp h rfl h₁ c c₀ c₁ hu v P rfl)
    rw [Functor.map_comp] at hcomp
    exact IsIso.of_isIso_fac_left hcomp
  obtain ⟨e, he⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl h₁ c₀ c₁ u hu
  have hcc : IsColimitCocone c y :=
    (hc.iff_isInvertibleEdge h₁ c₀ c₁ e).2 (isInvertibleEdge_of_edge_eq (f := u) he.symm hiso)
  exact NerveCone.isColimitOver_of_isColimitCocone.{max u v, max u v} Limits.terminalIsTerminal
    (Limits.terminal.from (derivedInfinityCategory A)) (F := nerveMap topCone ≫ G)
    (Eq.mpr (congrArg (IsColimitCocone c)
      (congrArg (G.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))) hcc)

variable (A) in
/-- **Forgetting the last term is a trivial fibration** on towers of covers. -/
theorem exists_restriction_derived :
    ∃ R : (fullSubcomplex ((ihom (nerve Index.{max u v})).obj (derivedInfinityCategory A))
          {G | IsCoverTower (Cover A) (homOfVertex G)} : SSet.{max u v}) ⟶
        (fullSubcomplex ((ihom (nerve Level.{max u v})).obj (derivedInfinityCategory A))
          {G | IsLevelTower (Cover A) (homOfVertex G)} : SSet.{max u v}),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫
          (MonoidalClosed.pre (nerveMap levelIncl)).app (derivedInfinityCategory A) ∧
        ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{max u v}).Subcomplex).ι R :=
  exists_restriction (fun _ hG => isColimitOver_of_isCoverTower.{w} hG) fun G₀ hG₀ => by
    obtain ⟨G, h₁, h₂, -⟩ := exists_colimitTower.{w} G₀ hG₀
    exact ⟨G, h₁, h₂⟩

end InfinityCat.RightCompleteness

end
