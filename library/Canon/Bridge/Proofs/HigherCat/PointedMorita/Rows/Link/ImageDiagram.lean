import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Bridge.Proofs.InfinityCat.Directions.BarTransfer
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.ImageSections
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Products
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LineStable
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# The replete image of a map of monoidal quasicategories

The ends of invertible paths from the images of a map of quasicategories are the simplices
naturally equivalent to images, so they are closed under invertible paths.  When these ends form
trivial fibrations onto their ranges at every index, a map of monoidal quasicategories factors as
a levelwise categorical equivalence followed by the inclusion of this replete image, which
preserves the colimits the map preserves.

## Main results

* `SSet.mem_range_pathEnd_iff`
* `SSet.preservesColimitOf_range_pathEnd_ι`
* `Canon.exists_repleteImage`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {X Y : SSet.{u}} [Quasicategory Y] (f : X ⟶ Y)

/-- A simplex ends an invertible path from an image exactly when it is naturally equivalent to
one. -/
theorem mem_range_pathEnd_iff {m : SimplexCategory} (x : Y.obj (op m)) :
    x ∈ (Subcomplex.range (pathEnd f)).obj (op m) ↔
      ∃ z : stdSimplex.{u}.obj m ⟶ X,
        InfinityCat.AreNaturallyEquivalent (z ≫ f) (yonedaEquiv.symm x) := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨H, hH, -⟩ := exists_homotopy_pathSpace (yonedaEquiv.symm s)
    refine ⟨yonedaEquiv.symm s ≫ pathStart f, ?_⟩
    rw [Category.assoc, ← yonedaEquiv_symm_comp s (pathEnd f)]
    exact InfinityCat.areNaturallyEquivalent_iff.2 ⟨H, hH⟩
  · rintro ⟨z, hz⟩
    obtain ⟨H, hH⟩ := InfinityCat.areNaturallyEquivalent_iff.1 hz
    obtain ⟨l, -, hl, -⟩ := exists_hom_pathSpace z H hH
    exact ⟨yonedaEquiv l,
      (yonedaEquiv_comp l _).symm.trans ((congrArg _ hl).trans (yonedaEquiv.apply_symm_apply x))⟩

/-- The two ends of an invertible path end paths from images together. -/
theorem mem_range_pathEnd_iff_of_path {m : SimplexCategoryᵒᵖ} (s : PathSimplex (𝟙 Y) m) :
    s.start ∈ (Subcomplex.range (pathEnd f)).obj m ↔
      (pathEnd (𝟙 Y)).app m s ∈ (Subcomplex.range (pathEnd f)).obj m := by
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨H, hH, -⟩ := exists_homotopy_pathSpace (yonedaEquiv.symm s : _ ⟶ pathSpace_o (𝟙 Y))
  have h : InfinityCat.AreNaturallyEquivalent (yonedaEquiv.symm s.start)
      (yonedaEquiv.symm ((pathEnd (𝟙 Y)).app _ s)) := by
    have h' := InfinityCat.areNaturallyEquivalent_iff.2 ⟨H, hH⟩
    rw [Category.comp_id] at h'
    exact Eq.mp (congrArg₂ InfinityCat.AreNaturallyEquivalent
      (yonedaEquiv_symm_comp s (pathStart (𝟙 Y))) (yonedaEquiv_symm_comp s (pathEnd (𝟙 Y)))) h'
  rw [mem_range_pathEnd_iff, mem_range_pathEnd_iff]
  exact exists_congr fun z => ⟨fun hz => hz.trans_of_quasicategory h,
    fun hz => hz.trans_of_quasicategory h.symm_of_quasicategory⟩

variable {f} [Quasicategory X]

/-- The inclusion of the ends of invertible paths from images preserves the colimits which the
map preserves, if the ends form a trivial fibration onto their range. -/
theorem preservesColimitOf_range_pathEnd_ι {K : SSet.{u}}
    (hτ : (MorphismProperty.monomorphisms SSet.{u}).rlp (Subfunctor.toRange (pathEnd f)))
    (hf : ∀ d : K ⟶ X, PreservesColimitOf f d)
    (d : K ⟶ (Subcomplex.range (pathEnd f) : SSet.{u})) :
    PreservesColimitOf (Subcomplex.range (pathEnd f)).ι d := fun k z _ hc => by
  let τ : pathSpace_o f ⟶ (Subcomplex.range (pathEnd f) : SSet.{u}) :=
    Subfunctor.toRange (pathEnd f)
  have hσ : (MorphismProperty.monomorphisms SSet.{u}).rlp (pathStart f) := rlp_pathStart f
  have : Quasicategory (pathSpace_o f) := quasicategory_of_rlp hσ
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  have hk : ι₁ ≫ k = const z := (congrArg (ι₁ ≫ ·) hH.symm).trans H.h₁
  obtain ⟨z', hz'⟩ : ∃ z', τ.app _ z' = z := by
    obtain ⟨_, s, rfl⟩ := z
    exact ⟨s, rfl⟩
  have : Mono (ι₁ : K ⟶ K ⊗ Δ[1]) :=
    mono_of_mono_fac (ι₁_fst K)
  obtain ⟨k', hk₁, hkτ⟩ := InfinityCat.exists_lift_of_rlp_mono hτ (ι₁ : K ⟶ K ⊗ Δ[1])
    (const z') k (by rw [const_comp, hz', hk])
  let H' : Homotopy (ι₀ ≫ k') (const z') := Homotopy.ofCylinder k' rfl hk₁
  have hc' : IsColimitCylinder k' z' := by
    refine (isColimitCylinder_comp_iff_of_rlp hτ H').1 ?_
    show IsColimitCylinder (k' ≫ τ) (τ.app _ z')
    rwa [hkτ, hz']
  have hσ' : IsColimitCylinder (k' ≫ pathStart f) ((pathStart f).app _ z') :=
    (isColimitCylinder_comp_iff_of_rlp hσ H').2 hc'
  have hs := hf _ _ _ rfl hσ'
  rw [Category.assoc] at hs
  obtain ⟨G, hG, -⟩ := exists_homotopy_pathSpace (f := f) (𝟙 (pathSpace_o f))
  have he : AreEquivalentMaps (pathStart f ≫ f) (pathEnd f) := by
    have h := AreEquivalentMaps.of_homotopy G hG
    rwa [Category.id_comp, Category.id_comp] at h
  have hend := (IsColimitCylinder.comp_iff_of_equivalent hk₁ he).1 hs
  rw [← Subfunctor.toRange_ι (pathEnd f), ← Category.assoc] at hend
  rw [← hkτ, ← hz']
  exact hend

end SSet

namespace Canon

open SSet

variable {n : ℕ} (hn : 1 ≤ n) {C D : EnMonoidalQuasicategory.{u} n}
  (g : C.diagram ⟶ D.diagram)
  (hτ : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp
    (Subfunctor.toRange (SSet.pathEnd (g.app c))))
  (hg : ∀ c (d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ C.diagram.obj c),
    SSet.PreservesColimitOf (g.app c) d)
  (hbar : ∀ i, HasBarColimits ((MultiSimplex.lineThrough i).op ⋙ C.diagram))

/-- The replete image of a map of diagrams: the ends of invertible paths from images. -/
noncomputable def repleteImage : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} where
  obj c := (Subcomplex.range (SSet.pathEnd (g.app c)) : SSet.{u})
  map {c c'} w := Subcomplex.lift ((Subcomplex.range (SSet.pathEnd (g.app c))).ι ≫ D.diagram.map w)
    (by
      rintro m _ ⟨⟨_, s, rfl⟩, rfl⟩
      exact ⟨((SSet.pathDiagram g).map w).app m s,
        ConcreteCategory.congr_hom (NatTrans.congr_app ((SSet.pathDiagramEnd g).naturality w) m)
          s⟩)
  map_id c := (cancel_mono (Subcomplex.range (SSet.pathEnd (g.app c))).ι).1 <|
    (Subcomplex.lift_ι _ _).trans ((congrArg (_ ≫ ·) (D.diagram.map_id c)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  map_comp {c c' c''} w w' := (cancel_mono (Subcomplex.range (SSet.pathEnd (g.app c''))).ι).1 <|
    (Subcomplex.lift_ι _ _).trans ((congrArg (_ ≫ ·) (D.diagram.map_comp w w')).trans
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

include hn hτ hg hbar

/-- A map of monoidal quasicategories whose ends of invertible paths form trivial fibrations
onto their ranges is a levelwise equivalence followed by a replete inclusion. -/
theorem exists_repleteImage :
    ∃ (R : EnMonoidalQuasicategory.{u} n) (e : C.diagram ⟶ R.diagram)
      (ι : R.diagram ⟶ D.diagram),
      (∀ c, SSet.IsCategoricalEquivalence_o (e.app c)) ∧ e ≫ ι = g ∧ IsRepleteInclusion ι ∧
      R.HasLineBarColimits ∧
      (∀ i, HasBarColimits ((MultiSimplex.lineThrough i).op ⋙ R.diagram)) ∧
      ∀ c (d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ R.diagram.obj c),
        SSet.PreservesColimitOf (ι.app c) d := by
  let F := repleteImage g
  let ι : F ⟶ D.diagram :=
    { app := fun c => (Subcomplex.range (SSet.pathEnd (g.app c))).ι
      naturality := fun _ _ _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  have : ∀ c, Mono (ι.app c) := fun c =>
    inferInstanceAs (Mono (Subcomplex.range (SSet.pathEnd (g.app c))).ι)
  have hc : ∀ c, (SSet.constPath (g.app c) ≫ Subfunctor.toRange (SSet.pathEnd (g.app c))) ≫
      ι.app c = g.app c := fun c =>
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Subfunctor.toRange_ι _)).trans (SSet.constPath_pathEnd _))
  let e : C.diagram ⟶ F :=
    { app := fun c => SSet.constPath (g.app c) ≫ Subfunctor.toRange (SSet.pathEnd (g.app c))
      naturality := fun c c' w => (cancel_mono (ι.app c')).1 <|
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hc c')).trans ((g.naturality w).trans
          ((congrArg (· ≫ _) (hc c).symm).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (ι.naturality w).symm).trans (Category.assoc _ _ _).symm))))) }
  have heι : e ≫ ι = g := NatTrans.ext (funext hc)
  have hσ : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (SSet.pathStart (g.app c)) :=
    fun c => have := D.isQuasicategory c; SSet.rlp_pathStart _
  have hP : ∀ c, Quasicategory (SSet.pathSpace_o (g.app c)) :=
    fun c => have := C.isQuasicategory c; SSet.quasicategory_of_rlp (hσ c)
  have hF : ∀ c, Quasicategory (F.obj c) := fun c => by
    have := D.isQuasicategory c
    have := hP c
    exact SSet.quasicategory_of_rlp_source (hτ c)
  have he : ∀ c, SSet.IsCategoricalEquivalence_o (e.app c) := fun c => by
    have := C.isQuasicategory c
    have := hP c
    have := hF c
    refine SSet.IsCategoricalEquivalence_o.comp ?_ (SSet.isCategoricalEquivalence_of_rlp (hτ c))
    refine .of_comp (SSet.isCategoricalEquivalence_of_rlp (hσ c)) ?_
    rw [show SSet.constPath (g.app c) ≫ SSet.pathStart (g.app c) = 𝟙 _ from rfl]
    exact SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ (𝟙 _))
  let R : EnMonoidalQuasicategory.{u} n :=
    { diagram := F
      isQuasicategory := hF
      segal := fun k => by
        have := C.isQuasicategory (op k)
        have := hF (op k)
        have := C.isQuasicategory (op (MultiSimplex.one n))
        have := hF (op (MultiSimplex.one n))
        exact (SSet.isCategoricalEquivalence_piLift_iff (he (op k))
          (fun _ : MultiSimplex.Cell k => he (op (MultiSimplex.one n)))
          (fun c => C.diagram.map (MultiSimplex.cellMap c).op)
          (fun c => F.map (MultiSimplex.cellMap c).op) fun c => e.naturality _).1 (C.segal k) }
  have hR : ∀ i, HasBarColimits ((MultiSimplex.lineThrough i).op ⋙ R.diagram) := fun i =>
    (hasBarColimits_iff_of_isCategoricalEquivalence (fun _ => C.isQuasicategory _) (fun _ => hF _)
      (Functor.whiskerLeft (MultiSimplex.lineThrough i).op e) fun _ => he _).1 (hbar i)
  refine ⟨R, e, ι, he, heι, ⟨fun c m => (mono_iff_injective _).1 inferInstance, fun c m s => ?_⟩,
    EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hn R hR, hR, fun c d => ?_⟩
  · have := D.isQuasicategory c
    have hr : Subcomplex.range (ι.app c) = Subcomplex.range (SSet.pathEnd (g.app c)) :=
      Subfunctor.range_ι _
    rw [hr]
    exact SSet.mem_range_pathEnd_iff_of_path _ s
  · have := C.isQuasicategory c
    have := D.isQuasicategory c
    exact SSet.preservesColimitOf_range_pathEnd_ι (hτ c) (hg c) d

end Canon
