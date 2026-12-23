import Canon.Bridge.Proofs.InfinityCat.Presheaves.CocontinuousExtension
import Canon.Bridge.Proofs.InfinityCat.Sifted.ExtensionSifted
import Canon.Bridge.Proofs.InfinityCat.Sifted.LocalPresheaves
import Canon.Bridge.Proofs.InfinityCat.Sifted.Presentable
import Canon.Bridge.Proofs.InfinityCat.Sifted.RepresentableCoproducts
import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftCoproducts
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalProperty
import Canon.Lemmas.InfinityCat.Monadicity.SplitAbsolute
import Canon.Lemmas.InfinityCat.Presentable.Reflective
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer

/-!
# Functors on the sifted cocompletion that preserve all small colimits

Let `F : P_Σ(C) ⟶ D` preserve small sifted colimits, `D` having all small colimits.  If `F`
preserves small colimits its restriction to `C` preserves finite coproducts, as the Yoneda
embedding does into `P_Σ(C)`.  Conversely let `G` be the cocontinuous extension of the restriction
to all presheaves, so that `F` is equivalent to the restriction of `G` to `P_Σ(C)`.  Let `η` be
the unit of the reflection `L` on the latter.  At a coproduct of representables both `G` and
`G ∘ L` give the coproduct of the values, so `G` inverts `η` there, hence inverts the edges whose
local objects make up `P_Σ(C)`.  So `G` factors through `L`, and `F` preserves small colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.15.

## Main results

* `InfinityCat.preservesSmallColimits_iff_preservesFiniteCoproducts`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open SSet.Truncated (HomotopyCategory)
open InfinityFoundations (IsYonedaEmbedding)
open InfinityCat.DiscreteDiagram (sset)

universe w v u

noncomputable section

namespace InfinityCat

/-- A map inverts an edge out of the apex of a colimit cocone if it inverts its image under a
reflection, carries both the cocone and its reflection to colimit cocones, and inverts the unit on
the diagram and at the target of the edge. -/
theorem isInvertibleEdge_app_of_colimit_source {X Y E : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory E] {L : X ⟶ Y} {i : Y ⟶ X} {η : X ⊗ Δ[1] ⟶ X}
    (h₀ : ι₀ ≫ η = 𝟙 X) (h₁ : ι₁ ≫ η = L ≫ i) (G : X ⟶ E) {K : SSet.{u}} {k : K ⊗ Δ[1] ⟶ X}
    {a b : X _⦋0⦌} (hk : ι₁ ≫ k = SSet.const a) (m : Edge a b)
    (hm : Y.IsInvertibleEdge (L.app _ m.edge))
    (hG : IsColimitCocone (k ≫ G) (G.app _ a))
    (hLG : IsColimitCocone (k ≫ L ≫ i ≫ G) ((L ≫ i ≫ G).app _ a))
    (hdiag : ∀ t : K _⦋0⦌, E.IsInvertibleEdge (G.app _
      (SSet.yonedaEquiv (lift (SSet.const ((ι₀ ≫ k).app _ t)) (𝟙 Δ[1]) ≫ η))))
    (hb : E.IsInvertibleEdge (G.app _ (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ η)))) :
    E.IsInvertibleEdge (G.app _ m.edge) := by
  have g₀ : ι₀ ≫ η ≫ G = G := by rw [← Category.assoc, h₀, Category.id_comp]
  have g₁ : ι₁ ≫ η ≫ G = L ≫ i ≫ G := by rw [← Category.assoc, h₁, Category.assoc]
  have ha : IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ η ≫ G))) :=
    IsColimitCocone.isInvertibleEdge_component (η ≫ G) hk (by rwa [g₀]) (by rwa [g₁])
      fun t => CobordismGeneral.Localisation.isInvertibleEdge_mk' (hdiag t)
  let X' : SSet.QCat.{u} := ⟨X, inferInstance⟩
  let E' : SSet.QCat.{u} := ⟨E, inferInstance⟩
  let f : X' ⟶ E' := ObjectProperty.homMk G
  let g : X' ⟶ E' := ObjectProperty.homMk (L ≫ i ≫ G)
  have sq := HoCat.component_natural (C := X') (D := E') (f := f) (g := g) (η ≫ G) g₀ g₁ m
  have : IsIso (HoCat.component (f := f) (g := g) (η ≫ G) g₀ g₁ b) :=
    (isInvertibleEdge_iff_isIso_homMk _).1 hb
  have : IsIso (HoCat.component (f := f) (g := g) (η ≫ G) g₀ g₁ a) :=
    (isInvertibleEdge_iff_isIso_homMk _).1 (let ⟨I⟩ := ha.nonempty_invStruct; ⟨I.ofEq rfl⟩)
  have : IsIso (HomotopyCategory.homMk (m.map g.hom).toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk _).1 (LocalizationExistence.isInvertibleEdge_app (i ≫ G) hm)
  change E.IsInvertibleEdge (m.map f.hom).edge
  rw [isInvertibleEdge_iff_isIso_homMk]
  exact IsIso.of_isIso_fac_right sq

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]
  {j : C ⟶ presheaves.{w} C} {j' : C ⟶ (siftedCocompletion C : SSet.{w + 1})}
  [Quasicategory (presheaves.{w} C)] [Quasicategory (siftedCocompletion C : SSet.{w + 1})]
  [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj C)]
  [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} C))]
  [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (siftedCocompletion C : SSet.{w + 1}))]
  {D : SSet.{max (w + 1) v}} [Quasicategory D]

omit [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj C)] in
/-- The cocontinuous maps on presheaves extending a map that preserves finite coproducts invert
the edges from coproducts of representables that a reflection onto `P_Σ(C)` inverts. -/
theorem isInvertibleEdge_app_of_isCoproductEdge (hcop : HasFiniteCoproducts C)
    (hj : IsYonedaEmbedding j) (h : j' ≫ (siftedCocompletion C).ι = j)
    {L : presheaves.{w} C ⟶ (siftedCocompletion C : SSet.{w + 1})}
    {η : presheaves.{w} C ⊗ Δ[1] ⟶ presheaves.{w} C}
    (h₀ : ι₀ ≫ η = 𝟙 _) (h₁ : ι₁ ≫ η = L ≫ (siftedCocompletion C).ι)
    (hη : ∀ x : (siftedCocompletion C : SSet.{w + 1}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ η))))
    (hL : PreservesSmallColimits.{w} L)
    {G : SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} C) ⟶ D}
    (hG : PreservesSmallColimits.{w} G) {f : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ D}
    (hf : PreservesFiniteCoproducts f)
    (hfG : AreNaturallyEquivalent f (SSet.uliftFunctor.{v, w + 1}.map j ≫ G))
    {s : (presheaves.{w} C) _⦋1⦌} (hs : IsCoproductEdge j s)
    (hLs : (siftedCocompletion C : SSet.{w + 1}).IsInvertibleEdge (L.app _ s)) :
    D.IsInvertibleEdge (G.app _ (ULift.up s)) := by
  obtain ⟨n, p, u, c, hp, hu, hc⟩ := hs
  let U := SSet.uliftFunctor.{v, w + 1}
  let ι' := U.map (siftedCocompletion C).ι
  have hι : U.map j' ≫ ι' = U.map j := by rw [← Functor.map_comp, h]
  -- the coproduct in the larger universe
  let K := sset (ULift.{max (w + 1) v} (Fin n))
  let e : K ≅ U.obj (sset (ULift.{w + 1} (Fin n))) := uliftSsetFinIso.{v, w + 1} n
  obtain ⟨_, _⟩ := finite_sset (ULift.{max (w + 1) v} (Fin n))
  have hKs : ∀ m, Small.{w} (K.obj m) :=
    fun _ => inferInstanceAs (Small.{w} (ULift.{max (w + 1) v} (Fin n)))
  let k : K ⊗ Δ[1] ⟶ U.obj (presheaves.{w} C) := (e.hom ▷ Δ[1]) ≫ uliftCylinder.{v} u
  have hk : IsColimitCocone k (ULift.up ((presheaves.{w} C).δ 1 s)) :=
    ((isColimitCocone_iff_of_uliftCylinder_eq (Iso.refl _) (by simp) _).2 hu).iso_comp e
  let p' : K ⟶ U.obj C := e.hom ≫ U.map p
  have hk₀ : ι₀ ≫ k = p' ≫ U.map j := by
    rw [ι₀_comp_assoc, ι₀_uliftCylinder, hp, Functor.map_comp, Category.assoc]
  -- its value is that of the coproduct in `C`
  obtain ⟨d, hd⟩ := (HasFiniteCoproducts.ulift.{v} hcop) K p'
  have hd' := isColimitCocone_of_sset hd
  have hdf : IsColimitCocone (coconeCylinder d ≫ f) (f.app _ (coconeApex d)) :=
    (mapsToColimit_iff_isColimitCocone f d).1 (hf K p' d hd)
  have hdj : IsColimitCocone (coconeCylinder d ≫ U.map j') ((U.map j').app _ (coconeApex d)) :=
    (mapsToColimit_iff_isColimitCocone _ d).1
      (PreservesFiniteCoproducts.ulift.{v}
        (preservesFiniteCoproducts_of_yoneda inferInstance hj h) K p' d hd)
  have hjL : AreNaturallyEquivalent j' (j ≫ L) := by
    refine areNaturallyEquivalent_of_comp_ι
      (P := {F | PreservesFiniteCoproducts (opFunctor.map (homOfVertex F))})
      ⟨(j ▷ Δ[1]) ≫ η, ?_, ?_, fun x => ?_⟩
    · rw [ι₀_comp_assoc, h₀, Category.comp_id]
      exact h.symm
    · rw [ι₁_comp_assoc, h₁]
      exact (Category.assoc _ _ _).symm
    · refine isInvertibleEdge_of_edge_eq ?_ (hη (j'.app _ x))
      refine Eq.trans ?_ (HoCat.component_whiskerRight η j x).symm
      rw [show (j'.app _ x).1 = j.app _ x from congrArg (fun φ : C ⟶ _ => φ.app _ x) h]
      rfl
  have hjL' : AreNaturallyEquivalent (U.map j') (U.map j ≫ U.map L) := by
    rw [← Functor.map_comp]
    exact SSet.Ulift.areNaturallyEquivalent_map.{v} hjL
  have hdL := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hjL' hd'.1).1 hdj
  have hfL : AreNaturallyEquivalent f ((U.map j ≫ U.map L) ≫ ι' ≫ G) := by
    refine hfG.trans ?_
    rw [← hι, Category.assoc]
    rw [hι]
    exact hjL'.comp_right (ι' ≫ G)
  have hdG : IsColimitCocone ((coconeCylinder d ≫ U.map j ≫ U.map L) ≫ ι' ≫ G)
      ((ι' ≫ G).app _ ((U.map j ≫ U.map L).app _ (coconeApex d))) := by
    have := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hfL hd'.1).1 hdf
    simpa [Category.assoc] using this
  have hkL := (preservesSmallColimits_iff _).1 (preservesSmallColimits_uliftMap.{w, v, w + 1} hL)
    K hKs k _ hk
  have hkLG := hdL.comp_of_comp hdG (by
    rw [← Category.assoc, hk₀, ← Category.assoc, ι₀_coconeCylinder, Category.assoc]) hkL
  -- the unit
  let η' := uliftCylinder.{v} η
  have h₀' : ι₀ ≫ η' = 𝟙 (U.obj (presheaves.{w} C)) := by
    rw [ι₀_uliftCylinder, h₀, CategoryTheory.Functor.map_id]
  have h₁' : ι₁ ≫ η' = U.map L ≫ ι' := by
    rw [ι₁_uliftCylinder, h₁, CategoryTheory.Functor.map_comp]
  have hunit : ∀ x : (siftedCocompletion C : SSet.{w + 1}) _⦋0⦌, D.IsInvertibleEdge
      (G.app _ (SSet.yonedaEquiv (lift (SSet.const (ULift.up x.1)) (𝟙 Δ[1]) ≫ η'))) := fun x =>
    LocalizationExistence.isInvertibleEdge_app G
      ((SSet.Ulift.isInvertibleEdge_edgeUp.{v} (hη x)).nonempty_invStruct.map fun J => J.ofEq rfl)
  have hsrc : (U.obj (presheaves.{w} C)).δ 1 (ULift.up s) =
      ULift.up ((presheaves.{w} C).δ 1 s) := rfl
  refine isInvertibleEdge_app_of_colimit_source h₀' h₁' G hk.1
    (Edge.mk (ULift.up s) hsrc rfl) ?_
    ((preservesSmallColimits_iff G).1 hG K hKs k _ hk)
    (by rw [Category.assoc] at hkLG; exact hkLG) ?_ ?_
  · exact (SSet.Ulift.isInvertibleEdge_edgeUp.{v}
      (f := Edge.mk' (L.app _ s))
      (CobordismGeneral.Localisation.isInvertibleEdge_mk' hLs)).nonempty_invStruct.map
        fun J => J.ofEq rfl
  · intro t
    rw [hk₀]
    have := hunit (j'.app _ ((p'.app _ t).down))
    rwa [show (j'.app _ (p'.app _ t).down).1 = j.app _ (p'.app _ t).down from
      congrArg (fun φ : C ⟶ _ => φ.app _ _) h] at this
  · have := hunit (j'.app _ c)
    rwa [show (j'.app _ c).1 = (presheaves.{w} C).δ 0 s from
      (congrArg (fun φ : C ⟶ _ => φ.app _ c) h).trans hc.symm] at this

/-- A left adjoint of the inclusion of the local objects inverts the edges defining them. -/
theorem isInvertibleEdge_app_of_eq_localSubcategory {X : SSet.{u}} [Quasicategory X]
    {S : Set (X _⦋1⦌)} {A : X.Subcomplex} (hA : A = localSubcategory S) {L : X ⟶ (A : SSet.{u})}
    (hL : IsLeftAdjoint L A.ι) {s : X _⦋1⦌} (hs : s ∈ S) :
    (A : SSet.{u}).IsInvertibleEdge (L.app _ s) := by
  subst hA
  exact hL.isInvertibleEdge_app_of_mem hs

omit [Quasicategory C] [∀ n, Small.{w} (C.obj n)]
  [Quasicategory (siftedCocompletion C : SSet.{w + 1})]
  [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj C)]
  [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (siftedCocompletion C : SSet.{w + 1}))] in
/-- The restriction to a reflective part of the presheaves of a cocontinuous map that inverts the
edges defining the part preserves small colimits. -/
theorem preservesSmallColimits_comp_ulift_ι {S : Set ((presheaves.{w} C) _⦋1⦌)} [Small.{w} S]
    (hP : IsPresentable.{w} (presheaves.{w} C))
    {A : (presheaves.{w} C).Subcomplex} (hA : A = localSubcategory S)
    [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (A : SSet.{w + 1}))]
    {L : presheaves.{w} C ⟶ (A : SSet.{w + 1})} (hL : IsLeftAdjoint L A.ι)
    {G : SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} C) ⟶ D}
    (hG : PreservesSmallColimits.{w} G)
    (hS : ∀ s ∈ S, D.IsInvertibleEdge (G.app _ (ULift.up s))) :
    PreservesSmallColimits.{w} (SSet.uliftFunctor.{v, w + 1}.map A.ι ≫ G) := by
  subst hA
  let P : Set ((presheaves.{w} C) _⦋0⦌) := {Z | IsLocalObject S Z}
  have : Quasicategory (localSubcategory S : SSet.{w + 1}) := quasicategory_fullSubcomplex P
  obtain ⟨η, hη⟩ := id hL
  refine preservesSmallColimits_comp_of_reflection (η := uliftCylinder.{v} η)
    (L := SSet.uliftFunctor.{v, w + 1}.map L) ?_ ?_ ?_ 
    ((hasSmallColimits_ulift_iff.{w, v, w + 1}).2 hP.1)
    (preservesSmallColimits_uliftMap.{w, v, w + 1} (preservesSmallColimits_reflector (P := P) hL))
    G hG
    fun x => isInvertibleEdge_app_unit hP hη hG hS x.down
  · rw [ι₀_uliftCylinder, hη.1, CategoryTheory.Functor.map_id]
  · rw [ι₁_uliftCylinder, hη.2.1, CategoryTheory.Functor.map_comp]
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact SSet.Ulift.areNaturallyEquivalent_map.{v}
      (areNaturallyEquivalent_ι_comp (P := P) hL).symm

omit [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj C)] in
/-- A cocontinuous map out of the presheaves that extends a map preserving finite coproducts
preserves small colimits on the sifted cocompletion. -/
theorem preservesSmallColimits_ulift_ι_comp (hcop : HasFiniteCoproducts C)
    (hj : IsYonedaEmbedding j) (h : j' ≫ (siftedCocompletion C).ι = j)
    {G : SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} C) ⟶ D}
    (hG : PreservesSmallColimits.{w} G) {f : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ D}
    (hf : PreservesFiniteCoproducts f)
    (hfG : AreNaturallyEquivalent f (SSet.uliftFunctor.{v, w + 1}.map j ≫ G)) :
    PreservesSmallColimits.{w} (SSet.uliftFunctor.{v, w + 1}.map (siftedCocompletion C).ι ≫ G) := by
  obtain ⟨S, _, hS, hSj⟩ := exists_localSubcategory_eq_siftedCocompletion inferInstance hj
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_siftedCocompletion (C := C)
  obtain ⟨η, hη⟩ := id hL
  have hηi : ∀ x : (siftedCocompletion C : SSet.{w + 1}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ η))) := by
    intro x
    let P : Set ((presheaves.{w} C) _⦋0⦌) :=
      {F | PreservesFiniteCoproducts (opFunctor.map (homOfVertex F))}
    obtain ⟨e, he, hu⟩ := hη.2.2 x.1
    have hx : ∀ y : (siftedCocompletion C : SSet.{w + 1}) _⦋0⦌, y.1 ∈ P := fun y =>
      (vertex_mem_fullSubcomplex_iff (P := P) _).1 y.2
    obtain ⟨I⟩ := (IsUniversalArrow.isReflectionEdge (P := P) hu).isInvertibleEdge (hx x) (hx _)
    exact CobordismGeneral.Localisation.isInvertibleEdge_mk' ⟨I.ofEq he⟩
  have hGS : ∀ s ∈ S, D.IsInvertibleEdge (G.app _ (ULift.up s)) := fun s hs =>
    isInvertibleEdge_app_of_isCoproductEdge hcop hj h hη.1 hη.2.1 hηi
      (preservesSmallColimits_reflector
        (P := {F | PreservesFiniteCoproducts (opFunctor.map (homOfVertex F))}) hL)
      hG hf hfG (hSj s hs) (isInvertibleEdge_app_of_eq_localSubcategory hS hL hs)
  have hP : SSet.IsPresentable.{w} (presheaves.{w} C) := isPresentable_presheaves
  obtain ⟨κ, T, hκ, hT, hTc, hdet⟩ := IsPresentable.exists_detecting hP
  exact preservesSmallColimits_comp_ulift_ι
    (isPresentable_of_generators hP.2.1 hP.2.2.1 hκ T hTc hdet) hS hL hG hGS

/-- A map preserving small sifted colimits whose restriction to `C` preserves finite coproducts
preserves small colimits. -/
theorem preservesSmallColimits_of_preservesFiniteCoproducts (hcop : HasFiniteCoproducts C)
    (hj : IsYonedaEmbedding j) (h : j' ≫ (siftedCocompletion C).ι = j)
    (hD : HasSmallColimits.{w} D)
    {F : SSet.uliftFunctor.{v, w + 1}.obj (siftedCocompletion C : SSet.{w + 1}) ⟶ D}
    (hF : PreservesSiftedColimits.{w} F)
    (hf : PreservesFiniteCoproducts (SSet.uliftFunctor.{v, w + 1}.map j' ≫ F)) :
    SSet.PreservesSmallColimits.{w} F := by
  let ι' := SSet.uliftFunctor.{v, w + 1}.map (siftedCocompletion C).ι
  obtain ⟨G, hG, hfG⟩ := InfinityFoundations.exists_cocontinuous_extension hj hD
    (SSet.uliftFunctor.{v, w + 1}.map j' ≫ F)
  have hG' : PreservesSmallColimits.{w} G := (preservesSmallColimits_iff G).2 hG
  refine preservesSmallColimits_of_areNaturallyEquivalent
    (fun _ hK => hasColimitsOfShape_of_isCocomplete hD hK)
    (preservesSmallColimits_ulift_ι_comp hcop hj h hG' hf hfG) ?_
  -- both restrict to the same map on `C`
  have hGs : PreservesSiftedColimits.{w} (ι' ≫ G) :=
    preservesSiftedColimits_of_isColimitCocone_comp fun K hK hs k x hk => by
      have := hG K hK _ _ ((preservesSiftedColimits_ulift_siftedCocompletion_ι.{w, v}
        isCocomplete_kanComplexNerve).isColimitCocone_comp hK hs hk)
      simpa [Category.assoc] using this
  let Q : Set (((ihom (SSet.uliftFunctor.{v, w + 1}.obj
      (siftedCocompletion C : SSet.{w + 1}))).obj D) _⦋0⦌) :=
    {T | PreservesSiftedColimits.{w} (homOfVertex T)}
  let a : (fullSubcomplex _ Q : SSet) _⦋0⦌ := ⟨diagramVertex (ι' ≫ G),
    (vertex_mem_fullSubcomplex_iff _).2 (show PreservesSiftedColimits.{w} _ by
      rwa [homOfVertex_diagramVertex_eq])⟩
  let b : (fullSubcomplex _ Q : SSet) _⦋0⦌ := ⟨diagramVertex F,
    (vertex_mem_fullSubcomplex_iff _).2 (show PreservesSiftedColimits.{w} _ by
      rwa [homOfVertex_diagramVertex_eq])⟩
  obtain ⟨_, _, T, hT, -⟩ :=
    isEquivalence_restriction_siftedCocompletion.{v, w} (D := D) hcop hj h
      (preservesFiniteCoproducts_of_yoneda inferInstance hj h) fun K hK _ p => hD K hK p
  have hab : ((ihom (SSet.uliftFunctor.{v, w + 1}.obj C)).obj D).VertexIso
      (((pre (SSet.uliftFunctor.{v, w + 1}.map j')).app D).app _ (diagramVertex (ι' ≫ G)))
      (((pre (SSet.uliftFunctor.{v, w + 1}.map j')).app D).app _ (diagramVertex F)) := by
    rw [pre_app_diagramVertex, pre_app_diagramVertex]
    refine CobordismGeneral.Localisation.natEquiv_symm
      (CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent ?_)
    rwa [← Category.assoc, ← Functor.map_comp, h]
  obtain ⟨m⟩ := nonempty_hoIso_map T hab
  obtain ⟨ea⟩ := vertexIso_app_of_areNaturallyEquivalent hT a
  obtain ⟨eb⟩ := vertexIso_app_of_areNaturallyEquivalent hT b
  exact CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
    (nonempty_hoIso_map (fullSubcomplex _ Q).ι ⟨ea ≪≫ m ≪≫ eb.symm⟩)

omit [∀ n, Small.{w} (C.obj n)] [Quasicategory (presheaves.{w} C)]
  [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj C)]
  [Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} C))] in
/-- The restriction along a map preserving finite coproducts of a map preserving small colimits
preserves finite coproducts. -/
theorem preservesFiniteCoproducts_ulift_comp (hj' : PreservesFiniteCoproducts j')
    {F : SSet.uliftFunctor.{v, w + 1}.obj (siftedCocompletion C : SSet.{w + 1}) ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F) :
    PreservesFiniteCoproducts (SSet.uliftFunctor.{v, w + 1}.map j' ≫ F) := fun K _ _ p d hd => by
  have h₁ := (mapsToColimit_iff_isColimitCocone _ d).1
    (PreservesFiniteCoproducts.ulift.{v} hj' K p d hd)
  obtain ⟨n, ⟨e⟩⟩ := DiscreteDiagram.exists_iso_sset_fin K
  have hK : ∀ m, Small.{w} (K.obj m) := fun m =>
    small_map (β := ULift.{max (w + 1) v} (Fin n)) (e.app m).symm.toEquiv
  have h₂ := (preservesSmallColimits_iff F).1 hF K hK _ _ h₁
  rw [mapsToColimit_iff_isColimitCocone]
  simpa [Category.assoc] using h₂

/-- **When a functor out of the sifted cocompletion preserves small colimits.**  A map preserving
small sifted colimits into a target with small colimits preserves small colimits exactly when its
restriction to `C` preserves finite coproducts. -/
theorem preservesSmallColimits_iff_preservesFiniteCoproducts (hcop : HasFiniteCoproducts C)
    (hj : IsYonedaEmbedding j) (h : j' ≫ (siftedCocompletion C).ι = j)
    (hD : HasSmallColimits.{w} D)
    {F : SSet.uliftFunctor.{v, w + 1}.obj (siftedCocompletion C : SSet.{w + 1}) ⟶ D}
    (hF : PreservesSiftedColimits.{w} F) :
    SSet.PreservesSmallColimits.{w} F ↔
      PreservesFiniteCoproducts (SSet.uliftFunctor.{v, w + 1}.map j' ≫ F) :=
  ⟨fun h' => preservesFiniteCoproducts_ulift_comp
      (preservesFiniteCoproducts_of_yoneda inferInstance hj h) h',
    preservesSmallColimits_of_preservesFiniteCoproducts hcop hj h hD hF⟩

end InfinityCat

end
