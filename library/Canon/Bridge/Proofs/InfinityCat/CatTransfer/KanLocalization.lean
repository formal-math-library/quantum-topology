import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# A localisation at all edges is a Kan complex

A map that exhibits a quasicategory as the localisation at all edges has a Kan complex as target:
the map factors through the core up to natural equivalence, so the identity of the target does
(Lurie, *Higher topos theory*, Corollary 3.3.4.6).

## Main results

* `InfinityCat.isInvertibleEdge_map_of_areNaturallyEquivalent`
* `InfinityCat.CatTransfer.kanComplex_of_isLocalization`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

/-- Naturally equivalent functors invert the same edges. -/
theorem isInvertibleEdge_map_of_areNaturallyEquivalent {A B : SSet.{u}} [Quasicategory A]
    [Quasicategory B] {F G : A ⟶ B} (h : AreNaturallyEquivalent F G) {x y : A _⦋0⦌}
    (e : Edge x y) (he : B.IsInvertibleEdge (F.app _ e.edge)) :
    B.IsInvertibleEdge (G.app _ e.edge) := by
  obtain ⟨η⟩ := h.nonempty_iso_hoFunctor
  let m := Truncated.HomotopyCategory.homMk e.toTruncated
  have hF : IsIso ((hoFunctor.map F).toFunctor.map m) :=
    (congrArg IsIso (Truncated.mapHomotopyCategory_homMk ((truncation 2).map F) e.toTruncated)).mpr
      ((SSet.isInvertibleEdge_iff_isIso_homMk (e.map F)).1 he)
  exact (SSet.isInvertibleEdge_iff_isIso_homMk (e.map G)).2
    ((congrArg IsIso (Truncated.mapHomotopyCategory_homMk ((truncation 2).map G) e.toTruncated)).mp
      ((NatIso.isIso_map_iff η m).1 hF))

namespace CatTransfer

variable {X Y : SSet.{u}}

/-- The target of a localisation at all edges is a Kan complex. -/
theorem kanComplex_of_isLocalization {f : X ⟶ Y} {W : Set (X _⦋1⦌)} (hf : IsLocalization f W)
    (hW : ∀ e, e ∈ W) : KanComplex Y := by
  obtain ⟨hY, hE⟩ := hf
  have hP : ∀ (E : SSet.{u}) [Quasicategory E],
      ∃ P : (ihom Y).obj E ⟶ (fullSubcomplex ((ihom X).obj E)
          {G | InvertsEdges (· ∈ W) (homOfVertex G)} : SSet.{u}),
        P ≫ (fullSubcomplex _ _).ι = (pre f).app E ∧ IsEquivalence P := by
    intro E hq
    rw [← invertingFunctors_eq W]
    exact hE E hq
  have hfW : ∀ e, Y.IsInvertibleEdge (f.app _ e) := fun e => by
    obtain ⟨P, hP, -⟩ := hP Y
    have hv := (vertex_mem_fullSubcomplex_iff _).1 (P.app _ (diagramVertex (𝟙 Y))).2
    have h : (P.app _ (diagramVertex (𝟙 Y))).1 = diagramVertex f :=
      (congrArg (fun φ : (ihom Y).obj Y ⟶ (ihom X).obj Y => φ.app _ (diagramVertex (𝟙 Y))) hP).trans
        ((pre_app_diagramVertex f (𝟙 Y)).trans (by rw [Category.comp_id]))
    rw [Set.mem_ofPred_eq, h, homOfVertex_diagramVertex_eq] at hv
    exact hv e (hW e)
  have : KanComplex (core Y : SSet.{u}) := InfinityCat.kanComplex_core Y
  let f' : X ⟶ (core Y : SSet.{u}) := Subcomplex.lift f (by
    rintro d _ ⟨x, rfl⟩ e
    exact isInvertibleEdge_mk' (NatTrans.naturality_apply f e.op x ▸ hfW (X.map e.op x)))
  obtain ⟨r, hr⟩ : ∃ r : Y ⟶ (core Y : SSet.{u}), NatEquiv (f ≫ r) f' := by
    obtain ⟨P, hP, -, -, G, -, hGP⟩ := hP (core Y : SSet.{u})
    let v : (fullSubcomplex ((ihom X).obj (core Y : SSet.{u}))
        {G | InvertsEdges (· ∈ W) (homOfVertex G)} : SSet.{u}) _⦋0⦌ :=
      ⟨diagramVertex f', (vertex_mem_fullSubcomplex_iff _).2
        (show InvertsEdges (· ∈ W) (homOfVertex (diagramVertex f')) from fun e _ =>
          ((isInvertibleEdge_of_kanComplex (Edge.mk' _)).nonempty_invStruct))⟩
    have h := nonempty_hoIso_map (fullSubcomplex ((ihom X).obj (core Y : SSet.{u})) _).ι
      (vertexIso_app_of_areNaturallyEquivalent hGP v)
    refine ⟨homOfVertex (G.app _ v), (natEquiv_iff_vertexIso _ _).2 ?_⟩
    rw [← pre_app_diagramVertex, diagramVertex_homOfVertex_eq, ← hP]
    exact h
  let j := (core Y).ι
  have hinj : NatEquiv (r ≫ j) (𝟙 Y) := by
    have hfg : NatEquiv (f ≫ r ≫ j) (f ≫ 𝟙 Y) := by
      have h := natEquiv_comp_right hr j
      rw [Category.assoc, show f' ≫ j = f ≫ 𝟙 Y from
        (Subcomplex.lift_ι _ _).trans (Category.comp_id f).symm] at h
      exact h
    obtain ⟨P, hP, -, -, G, hPG, -⟩ := hP Y
    have h' : ((ihom X).obj Y).VertexIso (P.app _ (diagramVertex (r ≫ j))).1
        (P.app _ (diagramVertex (𝟙 Y))).1 := by
      have hv : ∀ k : Y ⟶ Y, (P.app _ (diagramVertex k)).1 = diagramVertex (f ≫ k) := fun k => by
        rw [← pre_app_diagramVertex, ← hP]
        rfl
      rw [hv, hv]
      exact hfg
    obtain ⟨m⟩ := nonempty_hoIso_map G (vertexIso_fullSubcomplex h')
    obtain ⟨p⟩ := vertexIso_app_of_areNaturallyEquivalent hPG (diagramVertex (r ≫ j))
    obtain ⟨q⟩ := vertexIso_app_of_areNaturallyEquivalent hPG (diagramVertex (𝟙 Y))
    exact ⟨p ≪≫ m ≪≫ q.symm⟩
  have hedge : ∀ e : Y _⦋1⦌, IsInvertibleEdge (Edge.mk' e) := fun e => by
    refine isInvertibleEdge_mk' (isInvertibleEdge_map_of_areNaturallyEquivalent
      (areNaturallyEquivalent_iff_natEquiv.2 hinj) (Edge.mk' e) ?_)
    exact LocalizationExistence.isInvertibleEdge_app j
      (isInvertibleEdge_of_kanComplex (Edge.mk' (r.app _ e))).nonempty_invStruct
  have : IsIso (core Y).ι := by
    have htop : core Y = ⊤ := top_le_iff.1 fun d x _ e => hedge _
    rw [htop]
    infer_instance
  exact HigherCat.kanComplex_of_isIso (inv (core Y).ι)

end CatTransfer

end InfinityCat
