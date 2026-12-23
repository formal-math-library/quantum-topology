import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.ImageSections
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularGluing
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.CellularColimits

/-!
# Cellular algebras in the image of a replete inclusion

For a replete inclusion of monoidal quasicategories the families of cellular algebras whose
vertices are in the image form Kan complexes, restrict by Kan fibrations and glue: compatible
halves in the image glue in the target, and what they glue to is joined to the image of what they
glue to in the source.

## Main results

* `Canon.imageCellularLevels`, `Canon.imageCellularIncl`
* `Canon.exists_imageCellular_glue`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon.MultiSimplex (IsInert CellularOver cellularOver cellularPostcomp cellularForget)
open Canon.SimplicialSpace (frontIncl backIncl)
open Canon.MultiSimplicialSpace (directionFunctor)

universe u

namespace SSet

/-- Two vertices are the values of a map on the boundary of the interval, whose composites with
maps identifying them are constant, and its extensions to the interval join them. -/
theorem exists_boundaryPair {C : SSet.{u}} (y x : C _⦋0⦌) :
    ∃ s : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C,
      (∀ {Z : SSet.{u}} (f : C ⟶ Z), f.app _ y = f.app _ x →
        s ≫ f = (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
          yonedaEquiv.symm (Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (f.app _ x))) ∧
      ∀ T, (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ T = s →
        C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (yonedaEquiv T) = y ∧
          C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (yonedaEquiv T) = x := by
  classical
  let pair : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C :=
    { app := fun q ↦ ↾fun s ↦ C.map (SimplexCategory.const q.unop ⦋0⦌ 0).op
        (if stdSimplex.asOrderHom s.1 0 = 0 then y else x)
      naturality := fun q q' g ↦ ConcreteCategory.hom_ext _ _ fun s ↦ by
        have hconst : ∀ t, stdSimplex.asOrderHom s.1 t = stdSimplex.asOrderHom s.1 0 := fun t ↦ by
          by_contra hne
          refine s.2 fun j ↦ ?_
          have : ∀ a b j : Fin 2, a ≠ b → j = a ∨ j = b := by decide
          rcases this _ _ j hne with h | h
          · exact ⟨t, h.symm⟩
          · exact ⟨0, h.symm⟩
        refine Eq.trans ?_ (C.map_comp_apply _ g _)
        exact congrArg₂ (fun (u : op ⦋0⦌ ⟶ q') v ↦ C.map u (if v = 0 then y else x))
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) (hconst _) }
  refine ⟨pair, fun {Z} f h ↦ ?_, fun T hT ↦ ?_⟩
  · refine hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    obtain ⟨θ, hθ⟩ := stdSimplex.objEquiv.symm.surjective s.1
    refine (NatTrans.naturality_apply f _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((yonedaEquiv.symm _).app q) hθ)
    rw [yonedaEquiv_symm_app_objEquiv_symm, ← Z.map_comp_apply, ← op_comp,
      show f.app (op ⦋0⦌) (if stdSimplex.asOrderHom s.1 0 = 0 then y else x) = f.app _ x by
        split_ifs <;> simp [h]]
    exact congrArg (fun u : q.unop ⟶ ⦋0⦌ ↦ Z.map u.op (f.app _ x)) (Subsingleton.elim _ _)
  have key : ∀ v : Fin 2, C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op (yonedaEquiv T) =
      if v = 0 then y else x := fun v ↦ by
    let s : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ v), by
        rw [boundary_obj_eq_univ 0 1]; trivial⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hT (op ⦋0⦌)) s
    refine Eq.trans ?_ (h.trans ?_)
    · exact ((congrArg (fun f ↦ f.app (op ⦋0⦌) s.1) (yonedaEquiv.symm_apply_apply T)).symm.trans
        (yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv T) _)).symm
    · show C.map _ _ = _
      rw [Subsingleton.elim (SimplexCategory.const (op ⦋0⦌).unop ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id]
      exact C.map_id_apply _ _
  exact ⟨key 0, key 1⟩

end SSet

namespace Canon

variable {n : ℕ} {R D : EnMonoidalQuasicategory.{u} n} (ι : R.diagram ⟶ D.diagram)

/-- An algebra on the cellular maps into `k` which is the image of one. -/
def IsImageCellular {k : MultiSimplex n}
    (s : NerveSection (nerveMap (cellularForget k)) D.diagram) : Prop :=
  ∃ s', NerveSection.IsCellularAlgebra s' ∧ s'.push ι = s

/-- The levels of families of cellular algebras with all vertices in the image. -/
abbrev imageCellularLevels (k : MultiSimplex n) : SimplicialSpace.{u} :=
  NerveSection.levelSpaces (nerveMap (cellularForget k)) D.diagram (IsImageCellular ι)

variable {ι}

theorem IsImageCellular.isCellularAlgebra {k : MultiSimplex n}
    {s : NerveSection (nerveMap (cellularForget k)) D.diagram} (hs : IsImageCellular ι s) :
    s.IsCellularAlgebra := by
  obtain ⟨s', h, rfl⟩ := hs
  exact fun e he hW ↦ SSet.isEquivalenceEdge_mk'_app (h e he hW) _

theorem IsImageCellular.pullback {k k' : MultiSimplex n}
    {s : NerveSection (nerveMap (cellularForget k)) D.diagram} (hs : IsImageCellular ι s)
    (h : k' ⟶ k) (hh : IsInert h) :
    IsImageCellular ι (k := k') (s.pullback (nerveMap (cellularPostcomp h hh).op)) := by
  obtain ⟨s', hs', rfl⟩ := hs
  exact ⟨_, hs'.pullback h hh, rfl⟩

variable (ι) in
/-- The inclusion of the families in the image into all. -/
def imageCellularIncl (k : MultiSimplex n) (b : SimplexCategoryᵒᵖ) :
    (imageCellularLevels ι k).obj b ⟶ (cellularLevels D.diagram k).obj b where
  app _ := ↾fun t ↦ ⟨t.1, fun r i ↦ (t.2.1 r i).isCellularAlgebra, t.2.2⟩

instance mono_imageCellularIncl (k : MultiSimplex n) (b : SimplexCategoryᵒᵖ) :
    Mono (imageCellularIncl ι k b) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun q ↦ (mono_iff_injective _).2 fun _ _ h ↦
    Subtype.ext (congrArg (fun z : ((cellularLevels D.diagram k).obj b).obj q ↦ z.1) h :)

variable (ι) in
/-- Restriction of the families in the image along an inert map. -/
noncomputable def imageCellularRestrict {k k' : MultiSimplex n} (b : SimplexCategory) (h : k' ⟶ k)
    (hh : IsInert h) :
    (imageCellularLevels ι k).obj (op b) ⟶ (imageCellularLevels ι k').obj (op b) :=
  NerveSection.familyMap (F := D.diagram) (p := cellularProjection k b)
    (nerveMap (cellularPostcomp h hh).op ⊗ₘ SSet.stdSimplex.map (𝟙 b))
    (P := NerveSection.AtVertices (IsImageCellular ι) b (p := nerveMap (cellularForget k)))
    (P' := NerveSection.AtVertices (IsImageCellular ι) b (p := nerveMap (cellularForget k')))
    fun s hs i ↦ by
      have e : (s.atParam ((SSet.stdSimplex.map (𝟙 b)).app _ i)).pullback
            (nerveMap (cellularPostcomp h hh).op) =
          NerveSection.atParam (p := nerveMap (cellularForget k'))
            (s.pullback (nerveMap (cellularPostcomp h hh).op ⊗ₘ SSet.stdSimplex.map (𝟙 b))) i := by
        refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s
          (Prod.ext rfl ?_)))
        exact (NatTrans.naturality_apply (SSet.stdSimplex.map (𝟙 b))
          (SimplexCategory.const m.unop ⦋0⦌ 0).op i).symm
      exact e ▸ (hs _).pullback h hh

theorem imageCellularRestrict_incl {k k' : MultiSimplex n} (b : SimplexCategory) (h : k' ⟶ k)
    (hh : IsInert h) :
    imageCellularRestrict ι b h hh ≫ imageCellularIncl ι k' (op b) =
      imageCellularIncl ι k (op b) ≫ cellularRestrict D.diagram h hh (𝟙 b) :=
  rfl

variable (hι : IsRepleteInclusion ι)

include hι

theorem isImageCellular_iff {k : MultiSimplex n}
    (s : NerveSection (nerveMap (cellularForget k)) D.diagram) :
    IsImageCellular ι s ↔ s.IsCellularAlgebra ∧ s.InImage ι := by
  refine ⟨fun h ↦ ⟨h.isCellularAlgebra, h.imp fun _ ↦ And.right⟩, ?_⟩
  rintro ⟨hs, s', rfl⟩
  exact ⟨s', fun e he hW ↦ hι.isEquivalenceEdge_of_app (hs e he hW), rfl⟩

/-- Being an algebra in the image at every vertex is invariant along invertible families. -/
theorem imageCellular_invariant {k : MultiSimplex n} {b : SimplexCategory}
    (t : NerveSection (fst _ (Δ[1] : SSet.{0}) ≫ cellularProjection k b) D.diagram)
    (ht : ∀ e : ((nerve (CellularOver k)ᵒᵖ ⊗ SSet.stdSimplex.obj b) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (nerve (CellularOver k)ᵒᵖ ⊗ SSet.stdSimplex.obj b).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    (r r' : (Δ[1] : SSet.{0}) _⦋0⦌)
    (hr : NerveSection.AtVertices (IsImageCellular ι) b (t.atParam r)
      (p := nerveMap (cellularForget k))) :
    NerveSection.AtVertices (IsImageCellular ι) b (t.atParam r')
      (p := nerveMap (cellularForget k)) :=
  NerveSection.atVertices_invariant (R := IsImageCellular ι) (fun s ↦ by
    rw [isImageCellular_iff hι, isImageCellular_iff hι]
    exact and_congr (NerveSection.iff_of_pathDiagram D.isQuasicategory
      (fun s ↦ s.PreservesCocartesian (MultiSimplex.inert n))
      (fun s hα ↦ NerveSection.isAlgebra_push_iff s hα _) s) (hι.inImage_pathSection s))
    t ht r r' hr

theorem kanComplex_imageCellularLevels (k : MultiSimplex n) (b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((imageCellularLevels ι k).obj b) :=
  NerveSection.kanComplex_familySpace D.isQuasicategory (imageCellular_invariant hι)

theorem fibration_imageCellularRestrict {k k' : MultiSimplex n} (b : SimplexCategory) (h : k' ⟶ k)
    (hh : IsInert h)
    [Mono (nerveMap (cellularPostcomp h hh).op ⊗ₘ SSet.stdSimplex.{0}.map (𝟙 b))] :
    Fibration (imageCellularRestrict ι b h hh) :=
  NerveSection.fibration_familyMap D.isQuasicategory _
    fun t ht _ ↦ imageCellular_invariant hι t ht

omit hι in
/-- A family at the point over a point is the pullback of its only vertex. -/
theorem eq_pullback_atParam {k : MultiSimplex n} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (t : NerveSection (fst _ (SSet.stdSimplex.obj ⦋0⦌) ≫ cellularProjection k ⦋0⦌) F)
    (r i : (SSet.stdSimplex.obj ⦋0⦌) _⦋0⦌) :
    t = NerveSection.pullback (p := nerveMap (cellularForget k))
      (NerveSection.atParam (p := nerveMap (cellularForget k)) (t.atParam r) i)
        (fst _ (SSet.stdSimplex.obj ⦋0⦌) ≫ fst _ (SSet.stdSimplex.obj ⦋0⦌)) :=
  NerveSection.ext (funext fun _ ↦ funext fun _ ↦ eq_of_heq (NerveSection.app_heq t
    (Prod.ext (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.isTerminalZero.hom_ext _ _)))
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))))

/-- The cellular algebras in the image come from the source. -/
theorem exists_pushLevel {k : MultiSimplex n}
    (x : ((cellularLevels D.diagram k).obj (op ⦋0⦌)) _⦋0⦌)
    (hx : ∀ r i, IsImageCellular ι (NerveSection.atParam (p := nerveMap (cellularForget k))
      (x.1.atParam r) i)) :
    ∃ y : ((cellularLevels R.diagram k).obj (op ⦋0⦌)) _⦋0⦌, y.1.push ι = x.1 := by
  let r : (SSet.stdSimplex.{0}.obj ⦋0⦌) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  obtain ⟨s, hs, he⟩ := hx r r
  have hX : (x.1 : NerveSection _ D.diagram).InImage ι := by
    rw [eq_pullback_atParam x.1 r r, ← he]
    exact ⟨s.pullback (fst _ (SSet.stdSimplex.obj ⦋0⦌) ≫ fst _ (SSet.stdSimplex.obj ⦋0⦌)), rfl⟩
  obtain ⟨y, hy⟩ := hX
  refine ⟨⟨y, fun r i ↦ ?_, fun e hec ↦ hι.isEquivalenceEdge_of_app ?_⟩, hy⟩
  · obtain ⟨s', hs', he'⟩ := hx r i
    have e : NerveSection.atParam (p := nerveMap (cellularForget k)) (y.atParam r) i = s' :=
      hι.push_injective ((congrArg (fun z ↦ NerveSection.atParam
        (p := nerveMap (cellularForget k)) (NerveSection.atParam z r) i) hy).trans he'.symm)
    exact e ▸ hs'
  · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (congrArg (fun z : NerveSection _ D.diagram ↦ z.app (m := op ⦋1⦌) e) hy).symm (x.2.2 e hec)

/-- A cellular algebra whose halves at a cut are in the image is in the image. -/
theorem exists_imageCellular_glue (i : Fin n) (k : MultiSimplex n) (m l : ℕ)
    (x : ((cellularLevels D.diagram ((directionFunctor i k).obj ⦋m + l⦌)).obj (op ⦋0⦌)) _⦋0⦌)
    (hF : ∃ a, (imageCellularIncl ι _ _).app _ a =
      (cellularRestrict D.diagram _ (MultiSimplex.isInert_frontIncl i k m l) (𝟙 _)).app _ x)
    (hB : ∃ a, (imageCellularIncl ι _ _).app _ a =
      (cellularRestrict D.diagram _ (MultiSimplex.isInert_backIncl i k m l) (𝟙 _)).app _ x) :
    ∀ r j, IsImageCellular ι (NerveSection.atParam
      (p := nerveMap (cellularForget ((directionFunctor i k).obj ⦋m + l⦌))) (x.1.atParam r) j) := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨c, hc⟩ := hB
  obtain ⟨a', ha'⟩ := exists_pushLevel hι
    ((imageCellularIncl ι _ _).app _ a) a.2.1
  obtain ⟨c', hc'⟩ := exists_pushLevel hι
    ((imageCellularIncl ι _ _).app _ c) c.2.1
  have hP : ∀ {k₁ k₂ : MultiSimplex n} (g : k₂ ⟶ k₁) (hg : IsInert g)
      (z : ((cellularLevels R.diagram k₁).obj (op ⦋0⦌)) _⦋0⦌),
      ((cellularRestrict R.diagram g hg (𝟙 ⦋0⦌)).app _ z).1.push ι =
        (z.1.push ι).restrictBase
          (nerveMap (cellularPostcomp g hg).op ⊗ₘ SSet.stdSimplex.map (𝟙 ⦋0⦌)) :=
    fun _ _ _ ↦ rfl
  have hmid : ∀ {k₀ : MultiSimplex n} (g : k₀ ⟶ _) (hg : IsInert g) (g' : k₀ ⟶ _)
      (hg' : IsInert g'),
      (cellularRestrict D.diagram g hg (𝟙 ⦋0⦌)).app _ ((imageCellularIncl ι _ _).app _ a) =
        (cellularRestrict D.diagram g' hg' (𝟙 ⦋0⦌)).app _ ((imageCellularIncl ι _ _).app _ c) →
      (cellularRestrict R.diagram g hg (𝟙 ⦋0⦌)).app _ a' =
        (cellularRestrict R.diagram g' hg' (𝟙 ⦋0⦌)).app _ c' := by
    intro k₀ g hg g' hg' h
    refine Subtype.ext (hι.push_injective ?_)
    show ((cellularRestrict R.diagram g hg (𝟙 ⦋0⦌)).app _ a').1.push ι =
      ((cellularRestrict R.diagram g' hg' (𝟙 ⦋0⦌)).app _ c').1.push ι
    rw [hP, hP, ha', hc']
    exact congrArg Subtype.val h
  let hf := MultiSimplex.isInert_frontIncl i k m l
  let hb := MultiSimplex.isInert_backIncl i k m l
  let h₁ := MultiSimplex.isInert_const i k ⦋m⦌ (Fin.last m)
  let h₂ := MultiSimplex.isInert_const i k ⦋l⦌ 0
  have hw : cellularRestrict D.diagram _ hf (𝟙 ⦋0⦌) ≫ cellularRestrict D.diagram _ h₁ (𝟙 ⦋0⦌) =
      cellularRestrict D.diagram _ hb (𝟙 ⦋0⦌) ≫ cellularRestrict D.diagram _ h₂ (𝟙 ⦋0⦌) :=
    (cellularRestrict_comp _ _ _ _ _ (MultiSimplex.isInert_directionFunctor_map i k
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ frontIncl m l) fun t ↦ t.elim0)
      ((directionFunctor i k).map_comp _ _)).trans
    (cellularRestrict_comp _ _ _ _ _ _ ((congrArg (directionFunctor i k).map
      (SimplicialSpace.frontIncl_comp_last m l)).trans ((directionFunctor i k).map_comp _ _))).symm
  have hac : SSet.yonedaEquiv.symm a' ≫ cellularRestrict R.diagram _ h₁ (𝟙 ⦋0⦌) =
      SSet.yonedaEquiv.symm c' ≫ cellularRestrict R.diagram _ h₂ (𝟙 ⦋0⦌) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
      hmid _ h₁ _ h₂ (by rw [ha, hc]; exact ConcreteCategory.congr_hom (NatTrans.congr_app hw _) x)]
  have hempty : ∀ {q} (_ : ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj q), False :=
    fun {q} s ↦ by
      have h : s.1 ∈ (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).obj q := s.2
      generalize s.1 = z at h
      rw [SSet.boundary_zero] at h
      exact h
  let bot : ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      (cellularLevels R.diagram ((directionFunctor i k).obj ⦋m + l⦌)).obj (op ⦋0⦌) :=
    { app := fun _ ↦ ↾fun s ↦ (hempty s).elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
        (hempty s).elim }
  obtain ⟨t, -, hta, htc⟩ := R.hasCellularGluing i k ⦋0⦌ m l 0 bot (SSet.yonedaEquiv.symm a')
    (SSet.yonedaEquiv.symm c')
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
      (hempty s).elim)
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
      (hempty s).elim) hac
  let z := SSet.yonedaEquiv t
  have hzI : ∀ r j, IsImageCellular ι (NerveSection.atParam
      (p := nerveMap (cellularForget ((directionFunctor i k).obj ⦋m + l⦌)))
        ((z.1.push ι).atParam r) j) := fun r j ↦ ⟨_, z.2.1 r j, rfl⟩
  let y : ((cellularLevels D.diagram ((directionFunctor i k).obj ⦋m + l⦌)).obj (op ⦋0⦌)) _⦋0⦌ :=
    ⟨z.1.push ι, fun r j ↦ (hzI r j).isCellularAlgebra,
      fun e hec ↦ SSet.isEquivalenceEdge_mk'_app (z.2.2 e hec) _⟩
  have hzF : (cellularRestrict R.diagram _ hf (𝟙 ⦋0⦌)).app _ z = a' :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hta).trans (Equiv.apply_symm_apply _ _))
  have hzB : (cellularRestrict R.diagram _ hb (𝟙 ⦋0⦌)).app _ z = c' :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv htc).trans (Equiv.apply_symm_apply _ _))
  have hyF : (cellularRestrict D.diagram _ hf (𝟙 ⦋0⦌)).app _ y =
      (cellularRestrict D.diagram _ hf (𝟙 ⦋0⦌)).app _ x := by
    rw [← ha]
    exact Subtype.ext (((hP _ hf z).symm.trans (congrArg (fun w ↦ w.1.push ι) hzF)).trans ha')
  have hyB : (cellularRestrict D.diagram _ hb (𝟙 ⦋0⦌)).app _ y =
      (cellularRestrict D.diagram _ hb (𝟙 ⦋0⦌)).app _ x := by
    rw [← hc]
    exact Subtype.ext (((hP _ hb z).symm.trans (congrArg (fun w ↦ w.1.push ι) hzB)).trans hc')
  obtain ⟨pair, hpair, hends⟩ := SSet.exists_boundaryPair y x
  let dF := SSet.yonedaEquiv.symm
    (((cellularLevels D.diagram _).obj (op ⦋0⦌)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      ((cellularRestrict D.diagram _ hf (𝟙 ⦋0⦌)).app _ x))
  let dB := SSet.yonedaEquiv.symm
    (((cellularLevels D.diagram _).obj (op ⦋0⦌)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      ((cellularRestrict D.diagram _ hb (𝟙 ⦋0⦌)).app _ x))
  have hd : dF ≫ cellularRestrict D.diagram _ h₁ (𝟙 ⦋0⦌) =
      dB ≫ cellularRestrict D.diagram _ h₂ (𝟙 ⦋0⦌) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, NatTrans.naturality_apply,
      NatTrans.naturality_apply]
    exact congrArg (fun w ↦ SSet.yonedaEquiv.symm
      (((cellularLevels D.diagram _).obj (op ⦋0⦌)).map _ w))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hw _) x)
  obtain ⟨T, hT, -, -⟩ := D.hasCellularGluing i k ⦋0⦌ m l 1 pair dF dB
    (hpair _ hyF) (hpair _ hyB) hd
  let W := SSet.yonedaEquiv T
  have hend : ∀ v : Fin 2, ((cellularLevels D.diagram _).obj (op ⦋0⦌)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op W = if v = 0 then y else x := fun v ↦ by
    fin_cases v
    exacts [(hends T hT).1, (hends T hT).2]
  intro r j
  let w : NerveSection (fst _ (Δ[1] : SSet.{0}) ≫
      nerveMap (cellularForget ((directionFunctor i k).obj ⦋m + l⦌))) D.diagram :=
    W.1.pullback (lift (𝟙 _) (SSet.const j) ▷ (Δ[1] : SSet.{0}))
  have hw' : ∀ v : Fin 2, w.atParam (SSet.stdSimplex.obj₀Equiv.symm v) =
      NerveSection.atParam
        (p := nerveMap (cellularForget ((directionFunctor i k).obj ⦋m + l⦌)))
        ((if v = 0 then y else x).1.atParam r) j := fun v ↦ by
    rw [← hend v]
    exact NerveSection.ext (funext fun q ↦ funext fun z ↦ eq_of_heq (NerveSection.app_heq W.1
      (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective rfl))))
  have hwe : ∀ e, (∃ a, e.1 = (nerve (CellularOver _)ᵒᵖ).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (w.app (m := op ⦋1⦌) e)) :=
    fun e ⟨a, hae⟩ ↦ W.2.2 ((lift (𝟙 _) (SSet.const j) ▷ (Δ[1] : SSet.{0})).app _ e)
      ⟨(lift (𝟙 _) (SSet.const j)).app _ a,
        (congrArg ((lift (𝟙 _) (SSet.const j)).app _) hae).trans
          (NatTrans.naturality_apply (lift (𝟙 _) (SSet.const j)) _ a)⟩
  refine (isImageCellular_iff hι _).2 ⟨x.2.1 r j, ?_⟩
  rw [show x = if (1 : Fin 2) = 0 then y else x from (if_neg (by decide)).symm, ← hw' 1]
  refine (hι.inImage_atParam_iff w hwe (SSet.stdSimplex.obj₀Equiv.symm 0) _).1 ?_
  rw [hw' 0, if_pos rfl]
  exact ((isImageCellular_iff hι _).1 (hzI r j)).2

end Canon
