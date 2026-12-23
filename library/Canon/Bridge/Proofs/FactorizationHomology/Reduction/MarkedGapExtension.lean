/-
An identification at two standard layers with the layer law, extended over the marked surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.LayerExtension
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ModelComparison
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapShift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedGaps
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedImageFusion

/-!
# Extensions over the models of the gaps

A functor of several variables at a punctured surface and a marked plane, with an identification of
its two composites with the standard layers that satisfies the law on three layers, glues over the
models of the gaps to a functor out of the value at the marked surface which restricts to it along
the standard gluing and presents the identification as the interchange.  Two such functors are
isomorphic.

* `Bridge.exists_markedExtension`: the extension.
* `Bridge.nonempty_iso_of_throughHom`: two extensions are isomorphic.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor PrTensor PrTensor.PrOp.Fam MarkedPointSurface

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem index_markedGaps_incl (n : ℕ) (i : Fin 2) :
    OperadicNerve.Fam.Hom.index ((markedGaps hr).incl n).1 i = some (0 : Fin 1) := by
  obtain ⟨l, hl⟩ : ∃ l, OperadicNerve.Fam.Hom.index ((markedGaps hr).incl n).1 i = some l :=
    exists_index_pairMu hr (outerAt n) (innerAt n) (fixesNonpos_outerAt n)
      (extendsToOrigin_innerAt n) (outerAt_lt_innerAt n) i
  exact hl.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

theorem index_markedGaps_fst_incl {m n : ℕ} (h : m < n) (i : Fin 3) :
    OperadicNerve.Fam.Hom.index ((markedGaps hr).fst m n h ≫ (markedGaps hr).incl m).1 i =
      some (0 : Fin 1) := by
  obtain ⟨l, hl⟩ : ∃ l, OperadicNerve.Fam.Hom.index
      ((markedGaps hr).fst m n h ≫ (markedGaps hr).incl m).1 i = some l := by
    change ∃ l, OperadicNerve.Fam.Hom.index (gapFst S' h ≫ gapIncl hr m).1 i = some l
    rw [gapFst_incl hr h]
    exact exists_index_layersMu hr _ _ _ _ _ _ _ i
  exact hl.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- A map before one which uses a member uses it. -/
theorem index_ne_none_of_comp {X Y Z : coveringClass.{w + 1}.Wide} (a : X ⟶ Y) (b : Y ⟶ Z)
    {i : Fin X.fam.1} {l : Fin Z.fam.1}
    (hab : OperadicNerve.Fam.Hom.index (a ≫ b).1 i = some l) :
    OperadicNerve.Fam.Hom.index a.1 i ≠ none := fun h => by
  have := (OperadicNerve.Fam.Hom.index_comp a.1 b.1 i).symm.trans hab
  rw [h] at this
  exact Option.some_ne_none l this.symm

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {T : Pr.{w, w, w + 1} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hFH : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾) [Small.{w} S]
  {G₀ : (markedReading 𝔾).obj ⟨markedPair (unmarked S') markedPlane, trivial⟩ ⥤ (single T).total}
  (hG₀ : IsUnaryLeg 𝔾 T ⟨markedPair (unmarked S') markedPlane, trivial⟩ G₀)
  {θ : ((markedReading 𝔾).map _ _).obj ⟨(markedLayers hr).left⟩ ⋙ G₀ ≅
    ((markedReading 𝔾).map _ _).obj ⟨(markedLayers hr).right⟩ ⋙ G₀}

include h hFH hG₀ in
/-- **An identification with the layer law extends over the marked surface**, and the extension
presents it as the interchange. -/
theorem exists_markedExtension (hcoc : (markedLayers hr).IsLayerCocycle G₀ θ) :
    ∃ (Φ : (markedReading 𝔾).obj ⟨markedOne (ofChart e), trivial⟩ ⥤ (single T).total)
      (ξ : ((markedReading 𝔾).map ⟨markedPair (unmarked S') markedPlane, trivial⟩
        ⟨markedOne (ofChart e), trivial⟩).obj ⟨glueMu hr⟩ ⋙ Φ ≅ G₀),
      IsUnaryLeg 𝔾 T ⟨markedOne (ofChart e), trivial⟩ Φ ∧
        ∀ y, θ.hom.app y =
          throughHom ξ ξ (Path.Homotopic.Quotient.mk (interchangePath hr)).symm y := by
  let N : CoveredSurface.{w + 1} := ⟨ofChart e⟩
  have : Small.{w} N.marked.surface := inferInstanceAs (Small.{w} S)
  let hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f :=
    fun _ _ => continuous_id
  let G := (markedGaps hr).gluingModels θ hcoc
  obtain ⟨Φ, hΦ, ⟨ε⟩⟩ := exists_gluedFiller h (N := N) hFH.2.2.1 (hId := hId) G
    (q := (Surface.Hom.toContinuousMap e) (ModelDisk.ofPlane 0)) rfl
    (fun D => markedGapCover hr D) (fun _ => hG₀)
    (isUniversal_markedTautCocone_of_isFactorizationHomology h hFH inferInstance)
  have hincl : ∀ i, IsUnaryLeg 𝔾 T (G.one i) (G.inclLeg Φ i) := fun i =>
    isUnaryLeg_map_comp h (X := G.one i) (Y := ⟨coveredSingle.obj N, trivial⟩) (G.incl i)
      (fun a ha => Option.some_ne_none _ ((index_markedGaps_incl hr i a).symm.trans ha)) hΦ
  choose ζ hζ using fun i => (existsUnique_iso_of_firstMarked h hFH (X := G.one i) (M := N)
    (G.incl i) (index_markedGaps_incl hr i) rfl (hincl i) hG₀ (G.memberCoconeIso ε i)).exists
  have hglue : ∀ i j (hij : i < j) y, (G.glue i j hij).hom.app y =
      (G.overlapHom hij (ζ i) (ζ j)).app y := by
    intro i j hij y
    let K := NatIso.ofComponents
      (F := ((markedReading 𝔾).map (G.two i j hij) (G.one i)).obj ⟨G.fst i j hij⟩ ⋙ G.leg i)
      (G := ((markedReading 𝔾).map (G.two i j hij) (G.one j)).obj ⟨G.snd i j hij⟩ ⋙ G.leg j)
      (fun y => ((ζ i).app _).symm ≪≫
        Φ.mapIso ((((markedReading 𝔾).mapComp (D'' := ⟨coveredSingle.obj N, trivial⟩)
            (G.fst i j hij) (G.incl i) _ rfl).app y).symm ≪≫
          ((markedReading 𝔾).mapComp (D'' := ⟨coveredSingle.obj N, trivial⟩) (G.snd i j hij)
            (G.incl j) _ (G.square i j hij).symm).app y) ≪≫ (ζ j).app _)
      fun {_ _} g => (G.overlapHom hij (ζ i) (ζ j)).naturality g
    have hleg₁ : IsUnaryLeg 𝔾 T (G.two i j hij)
        (((markedReading 𝔾).map (G.two i j hij) (G.one i)).obj ⟨G.fst i j hij⟩ ⋙ G.leg i) :=
      isUnaryLeg_map_comp h _ (fun a => index_ne_none_of_comp _ _
        (index_markedGaps_fst_incl hr hij a)) hG₀
    have hleg₂ : IsUnaryLeg 𝔾 T (G.two i j hij)
        (((markedReading 𝔾).map (G.two i j hij) (G.one j)).obj ⟨G.snd i j hij⟩ ⋙ G.leg j) :=
      isUnaryLeg_map_comp h _ (fun a => index_ne_none_of_comp _ ((markedGaps hr).incl j)
        ((congrArg (fun f => OperadicNerve.Fam.Hom.index f.1 a)
          ((markedGaps hr).square i j hij)).symm.trans (index_markedGaps_fst_incl hr hij a))) hG₀
    have := (existsUnique_iso_of_firstMarked h hFH (X := G.two i j hij) (M := N)
      (G.fst i j hij ≫ G.incl i) (index_markedGaps_fst_incl hr hij) rfl hleg₁ hleg₂
      (firstMarkedLegsIso (hId := hId) (G.glue i j hij))).unique
        (y₁ := G.glue i j hij) (y₂ := K) (fun _ _ _ => rfl)
        fun D d x => (G.glue_app_eq ε hij (ζ i) (ζ j) (hζ i) (hζ j) D d x).symm
    exact NatTrans.congr_app (congrArg Iso.hom this) y
  obtain ⟨ξ, hξ⟩ := LayerModels.exists_eq_throughHom (M := ⟨markedOne (ofChart e), trivial⟩)
    (markedGaps hr) θ (Ψ := Φ) (fun n => Path.Homotopic.Quotient.mk (gapMuPath hr n))
    (fun _ _ hij => gapMuPaths_interchange hr hij) Nat.zero_lt_one Nat.one_lt_two ζ
    (fun i j hij y => hglue i j hij y) (exists_iso_of_section (nonempty_path_addMiddle hr))
  exact ⟨Φ, ξ, hΦ, hξ⟩

include h hFH in
/-- **Two extensions which present one identification are isomorphic.** -/
theorem nonempty_iso_of_throughHom (hcoc : (markedLayers hr).IsLayerCocycle G₀ θ)
    {Φ Φ' : (markedReading 𝔾).obj ⟨markedOne (ofChart e), trivial⟩ ⥤ (single T).total}
    (hΦ : IsUnaryLeg 𝔾 T ⟨markedOne (ofChart e), trivial⟩ Φ)
    (hΦ' : IsUnaryLeg 𝔾 T ⟨markedOne (ofChart e), trivial⟩ Φ')
    (ξ : ((markedReading 𝔾).map ⟨markedPair (unmarked S') markedPlane, trivial⟩
      ⟨markedOne (ofChart e), trivial⟩).obj ⟨glueMu hr⟩ ⋙ Φ ≅ G₀)
    (hξ : ∀ y, θ.hom.app y =
      throughHom ξ ξ (Path.Homotopic.Quotient.mk (interchangePath hr)).symm y)
    (ξ' : ((markedReading 𝔾).map ⟨markedPair (unmarked S') markedPlane, trivial⟩
      ⟨markedOne (ofChart e), trivial⟩).obj ⟨glueMu hr⟩ ⋙ Φ' ≅ G₀)
    (hξ' : ∀ y, θ.hom.app y =
      throughHom ξ' ξ' (Path.Homotopic.Quotient.mk (interchangePath hr)).symm y) :
    Nonempty (Φ ≅ Φ') := by
  let N : CoveredSurface.{w + 1} := ⟨ofChart e⟩
  have : Small.{w} N.marked.surface := inferInstanceAs (Small.{w} S)
  let hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f :=
    fun _ _ => continuous_id
  obtain ⟨u⟩ := LayerModels.nonempty_classIso (M := ⟨markedOne (ofChart e), trivial⟩)
    (markedGaps hr) θ hcoc (fun n => Path.Homotopic.Quotient.mk (gapMuPath hr n))
    (fun _ _ hl => gapMuPaths_interchange hr hl) hId (fun _ _ => trivial)
    (fun D => markedGapCover hr D) ξ hξ ξ' hξ'
  obtain ⟨t, -, -⟩ := existsUnique_iso_of_firstMarked h hFH
    (X := ⟨markedOne (ofChart e), trivial⟩) (M := N) (coveredSingle.map (𝟙 N))
    (fun i => index_coveredSingle_map (𝟙 N) i) rfl hΦ hΦ' u
  exact ⟨t⟩

end FactorizationHomology.Bridge

end
