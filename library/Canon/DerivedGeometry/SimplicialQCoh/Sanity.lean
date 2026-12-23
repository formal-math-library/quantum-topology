import Canon.DerivedGeometry.DeRhamPrestack
import Canon.DerivedGeometry.SimplicialAlgebras.Sanity
import Canon.DerivedGeometry.SimplicialQCoh
import Canon.DerivedGeometry.SimplicialModuleFamily.Sanity
import Canon.InfinityCat.CoCartesianSections.Sanity
import Canon.Lemmas.FurtherTheory.FreeSheafProduct
import Canon.Lemmas.FurtherTheory.SimplicialQCohInitial
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.HomologyEquivalence
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCEvaluation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafBasics
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.DerivedGeometry.SimplicialModules.WeakEquivalenceTransport
import Canon.Models.FurtherTheory.QCAffine.DGSheaves
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect
import Canon.Models.FurtherTheory.SimplicialModules.SheavesStable

/-!
# Tests of quasi-coherent sheaves over an arbitrary commutative ring

* Simplicial points are a left fibration over simplicial algebras, with the points at an algebra as
  fibre; pairs with different animated algebras are excluded, also on maps, and algebras need not
  be constant.
* A tuple of sheaves is a coCartesian section with a module over the algebra of each point; the
  empty prestack has one tuple of each length; a family not stable under base change is no sheaf.
* Sheaves are single modules at the points, tensored point by point; at an initial simplicial point
  they are the modules over its algebra, with the tensor product, as on the spectrum of the ground
  ring; free sheaves give free modules at every spectrum and multiply as free modules do; some
  maps are no equivalences.
* On an affine derived scheme sheaves are the modules over its algebra, with the tensor product;
  the structure sheaf is a compact generator, and the compact sheaves are the dualisable ones, which
  are not all.  On the spectrum of an ordinary ring sheaves are its derived infinity-category, and
  over a field of characteristic zero those defined by dg algebras.
* On every prestack sheaves are stable with small colimits, computed at the points.
* Pullback is functorial, evaluates at images of points, is base change along maps of points, is
  symmetric monoidal, keeps dualisable sheaves dualisable and depends on the map.
-/

namespace DerivedGeometry.SimplicialQCohSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat (NFin homVertexEquiv)

variable {k : Type u} [CommRing k]

/-- A vertex over a pointed set `t` is a coCartesian section over `t`. -/
theorem vertex_mem_iff (Y : Prestack k)
    (s : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⟶ simplicialModuleFamily k)
    (t : NFin.{u + 1} _⦋0⦌) :
    ((homVertexEquiv _ _ s, t) :
        ((ihom (Prestack.simplicialPointsOf Y : SSet.{u + 1})).obj (simplicialModuleFamily k) ⊗
          NFin.{u + 1}) _⦋0⦌) ∈ (Prestack.QCTensor Y).obj (op ⦋0⦌) ↔
      s ≫ simplicialModuleFamilyProj k ≫ fst _ _ = Prestack.simplicialPointsOf.algebra Y ∧
        s ≫ simplicialModuleFamilyProj k ≫ snd _ _ = SSet.const t ∧
        ∀ e, InfinityCat.IsCoCartesianEdge (simplicialModuleFamilyProj k) (s.app _ e) := by
  refine (InfinityCat.CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff
    (simplicialModuleFamilyProj k)
    (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) s t).trans ?_
  rw [InfinityCat.IsCoCartesianSection, ← and_assoc]
  refine and_congr_left' ?_
  rw [lift_whiskerRight, Category.id_comp]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · have h' := h =≫ fst _ _
    rwa [lift_fst, Category.assoc] at h'
  · have h' := h =≫ snd _ _
    rwa [lift_snd, Category.assoc] at h'
  · rw [lift_fst, Category.assoc, h.1]
  · rw [lift_snd, Category.assoc, h.2]

/-- An object of `QC Y` is a single sheaf. -/
theorem mem_QC_iff (Y : Prestack k) (x : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌) :
    x ∈ (Prestack.QC Y).obj (op ⦋0⦌) ↔ (Prestack.qcProj Y).app _ x = NFin.pt.{u + 1} 1 :=
  InfinityCat.vertex_mem_fibre_iff _ _ x

/-- A section carries each map of points to a coCartesian edge over the map of algebras. -/
theorem section_edge (Y : Prestack k) (x : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌)
    (e : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (simplicialModuleFamilyProj k)
      (((homVertexEquiv _ _).symm x.1.1).app _ e) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2.2 e

/-- On a prestack without points there is exactly one tuple of sheaves of each length. -/
theorem existsUnique_vertex_of_isEmpty (Y : Prestack k) (hY : ∀ n, IsEmpty (Y.points _⦋n⦌))
    (t : NFin.{u + 1} _⦋0⦌) :
    ∃! x : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌, (Prestack.qcProj Y).app _ x = t := by
  have hK : ∀ d, IsEmpty ((Prestack.simplicialPointsOf Y : SSet.{u + 1}).obj d) := fun d =>
    ⟨fun x => (hY d.unop.len).false x.1.1⟩
  let s : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⟶ simplicialModuleFamily k :=
    { app := fun d => ↾fun x => (hK d).elim x
      naturality := fun d _ _ => by ext x; exact (hK d).elim x }
  have huniq : ∀ {Z : SSet.{u + 1}}
      (f g : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⟶ Z), f = g :=
    fun f g => by ext d x; exact (hK d).elim x
  refine ⟨⟨(homVertexEquiv _ _ s, t), (vertex_mem_iff Y s t).2
    ⟨huniq _ _, huniq _ _, fun e => (hK _).elim e⟩⟩, rfl, ?_⟩
  rintro ⟨⟨a, t'⟩, hm⟩ rfl
  obtain ⟨a, rfl⟩ := (homVertexEquiv _ _).surjective a
  obtain rfl := huniq a s
  rfl

/-- Pullback is restriction of the families along the map of simplicial points. -/
theorem qcPullback_ι {X Y : Prestack k} (f : X ⟶ Y) :
    Prestack.qcPullback f ≫ (Prestack.QCTensor X).ι = (Prestack.QCTensor Y).ι ≫
      (MonoidalClosed.pre (Prestack.simplicialPointsMap f)).app (simplicialModuleFamily k) ▷
        NFin.{u + 1} :=
  rfl

/-- Pullback along the identity changes nothing. -/
theorem qcPullback_id (Y : Prestack k) : Prestack.qcPullback (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (Prestack.QCTensor Y).ι, qcPullback_ι,
    show Prestack.simplicialPointsMap (𝟙 Y) = 𝟙 _ from rfl, MonoidalClosed.pre_id, NatTrans.id_app,
    MonoidalCategory.id_whiskerRight, Category.comp_id, Category.id_comp]

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem qcPullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prestack.qcPullback (f ≫ g) = Prestack.qcPullback g ≫ Prestack.qcPullback f := by
  rw [← cancel_mono (Prestack.QCTensor X).ι, Category.assoc, qcPullback_ι, qcPullback_ι,
    reassoc_of% (qcPullback_ι g), show Prestack.simplicialPointsMap (f ≫ g) =
      Prestack.simplicialPointsMap f ≫ Prestack.simplicialPointsMap g from rfl,
    MonoidalClosed.pre_map, NatTrans.comp_app, comp_whiskerRight]

/-- The identity point of the spectrum of a simplicial algebra is a simplicial point with that
algebra. -/
theorem exists_identityPoint (B : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ y : (Prestack.simplicialPointsOf (Prestack.Spec
        ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B))) :
          SSet.{u + 1}) _⦋0⦌,
      (Prestack.simplicialPointsOf.algebra _).app _ y = ComposableArrows.mk₀ B :=
  ⟨⟨(Prestack.Spec.identityPoint _, ComposableArrows.mk₀ B),
    Prestack.Spec.proj_identityPoint _⟩, rfl⟩

/-- A prestack without points. -/
theorem exists_empty : ∃ Y : Prestack k, ∀ n, IsEmpty (Y.points _⦋n⦌) := by
  refine ⟨⟨Over.mk (⊥ : (animatedAlgebras k).Subcomplex).ι, ?_⟩, fun n => ⟨fun x => x.2.elim⟩⟩
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {f g} sq => ?_⟩
  have v : (Λ[_, i] : SSet.{u + 1}).obj (op ⦋0⦌) :=
    ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [mem_horn_iff]
      intro h
      obtain ⟨j, hj⟩ := exists_ne i
      have := Set.eq_univ_iff_forall.1 h j
      simp [hj] at this
      exact hj this.symm⟩
  exact (f.app _ v).2.elim

/-- The simplicial algebra of a simplicial point presents the animated algebra of the point under
it. -/
theorem proj_simplicialPoint (Y : Prestack k)
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    Y.proj.app _ y.1.1 = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app _
      ((Prestack.simplicialPointsOf.algebra Y).app _ y) :=
  y.2

/-- The value of a tuple of sheaves at a simplicial point is a tuple of modules over the algebra
of that point, of the length of the tuple. -/
theorem value_proj (Y : Prestack k) (x : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    (simplicialModuleFamilyProj k).app _ (((homVertexEquiv _ _).symm x.1.1).app _ y) =
      ((Prestack.simplicialPointsOf.algebra Y).app _ y, (Prestack.qcProj Y).app _ x) := by
  obtain ⟨⟨a, t⟩, hm⟩ := x
  obtain ⟨s, rfl⟩ := (homVertexEquiv _ _).surjective a
  obtain ⟨h₁, h₂, -⟩ := (vertex_mem_iff Y s t).1 hm
  change (simplicialModuleFamilyProj k).app _
    (((homVertexEquiv _ _).symm (homVertexEquiv _ _ s)).app _ y) = (_, t)
  rw [Equiv.symm_apply_apply]
  refine Prod.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) y :)) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) y).trans ?_
  change (_ : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- A family of modules whose length at some point is not `t` is no tuple of sheaves over `t`. -/
theorem not_mem_of_length_ne (Y : Prestack k)
    (s : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⟶ simplicialModuleFamily k)
    (t : NFin.{u + 1} _⦋0⦌) (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    (h : (s ≫ simplicialModuleFamilyProj k ≫ snd _ _).app _ y ≠ t) :
    ((homVertexEquiv _ _ s, t) :
        ((ihom (Prestack.simplicialPointsOf Y : SSet.{u + 1})).obj (simplicialModuleFamily k) ⊗
          NFin.{u + 1}) _⦋0⦌) ∉ (Prestack.QCTensor Y).obj (op ⦋0⦌) := fun hm => by
  refine h ((ConcreteCategory.congr_hom
    (NatTrans.congr_app ((vertex_mem_iff Y s t).1 hm).2.1 (op ⦋0⦌)) y).trans ?_)
  change (_ : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- The family of `n` copies of the algebra at each point. -/
noncomputable def unitFamily (Y : Prestack k) (n : ℕ) :
    (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⟶ simplicialModuleFamily k :=
  Prestack.simplicialPointsOf.algebra Y ≫ SimplicialModuleFamilySanity.unitSection n

/-- The algebras of the points and their copies lie over the points and their maps with constant
length, so they form a tuple of sheaves exactly when the maps of units are coCartesian. -/
theorem unitFamily_mem_iff (Y : Prestack k) (n : ℕ) :
    ((homVertexEquiv _ _ (unitFamily Y n), NFin.pt.{u + 1} n) :
        ((ihom (Prestack.simplicialPointsOf Y : SSet.{u + 1})).obj (simplicialModuleFamily k) ⊗
          NFin.{u + 1}) _⦋0⦌) ∈ (Prestack.QCTensor Y).obj (op ⦋0⦌) ↔
      ∀ e, InfinityCat.IsCoCartesianEdge (simplicialModuleFamilyProj k)
        ((unitFamily Y n).app _ e) := by
  have h : unitFamily Y n ≫ simplicialModuleFamilyProj k =
      lift (Prestack.simplicialPointsOf.algebra Y) (SSet.const (NFin.pt.{u + 1} n)) := by
    rw [unitFamily, Category.assoc, SimplicialModuleFamilySanity.unitSection_proj, comp_lift,
      Category.comp_id, SSet.comp_const]
  rw [vertex_mem_iff]
  refine ⟨fun hm => hm.2.2, fun he => ⟨?_, ?_, he⟩⟩
  · rw [← Category.assoc, h, lift_fst]
  · rw [← Category.assoc, h, lift_snd]

/-- At the identity point of the spectrum of a simplicial algebra, a pair of copies of the algebra
is not a single sheaf. -/
theorem pair_not_mem_single (B : SimplicialObject (CommAlgCat.{u} k)) :
    ((homVertexEquiv _ _ (unitFamily (Prestack.Spec
        ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B))) 2),
      NFin.pt.{u + 1} 1) :
        ((ihom (Prestack.simplicialPointsOf (Prestack.Spec
          ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
            (ComposableArrows.mk₀ B))) : SSet.{u + 1})).obj (simplicialModuleFamily k) ⊗
          NFin.{u + 1}) _⦋0⦌) ∉ (Prestack.QCTensor (Prestack.Spec
        ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ B)))).obj (op ⦋0⦌) := by
  obtain ⟨y, -⟩ := exists_identityPoint B
  refine not_mem_of_length_ne _ _ _ y fun h => ?_
  rw [unitFamily, Category.assoc, ← Category.assoc (SimplicialModuleFamilySanity.unitSection 2),
    SimplicialModuleFamilySanity.unitSection_proj, lift_snd, SSet.comp_const] at h
  exact absurd (congrArg (fun x : (nerve InfinityCat.FinPtd.{u + 1}) _⦋0⦌ => (x.obj 0).card) h)
    (by decide : ¬ 2 = 1)

/-- The value of a pullback at a point is the value at the image of the point. -/
theorem qcPullback_value {X Y : Prestack k} (f : X ⟶ Y)
    (s : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌)
    (x : (Prestack.simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌) :
    ((homVertexEquiv _ _).symm ((Prestack.qcPullback f).app _ s).1.1).app _ x =
      ((homVertexEquiv _ _).symm s.1.1).app _ ((Prestack.simplicialPointsMap f).app _ x) := by
  have h := InfinityCat.CoCartesianSectionsSanity.coCartesianSectionsRestrict_vertex
    (simplicialModuleFamilyProj k) (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1})
    (Prestack.simplicialPointsMap f) s
  change ((homVertexEquiv _ _).symm ((InfinityCat.coCartesianSectionsRestrict _ _
    (Prestack.simplicialPointsMap f)).app _ s).1.1).app _ x = _
  rw [h, Equiv.symm_apply_apply]
  rfl

/-- Sheaves on every prestack form a symmetric monoidal infinity-category, as the source asks:
modules over simplicial algebras form a coCartesian family. -/
theorem isSymmetricMonoidal_qcProj (Y : Prestack k) :
    InfinityCat.IsSymmetricMonoidal (Prestack.qcProj Y) :=
  Prestack.isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Y

/-- Every prestack has its structure sheaf, with all its tuples of copies. -/
theorem structureSheaf_mem (Y : Prestack k) (n : ℕ) :
    ((homVertexEquiv _ _ (unitFamily Y n), NFin.pt.{u + 1} n) :
        ((ihom (Prestack.simplicialPointsOf Y : SSet.{u + 1})).obj (simplicialModuleFamily k) ⊗
          NFin.{u + 1}) _⦋0⦌) ∈ (Prestack.QCTensor Y).obj (op ⦋0⦌) :=
  (unitFamily_mem_iff Y n).2 fun _ =>
    SimplicialModuleFamilySanity.isCoCartesianEdge_unitSection n _
/-- Pullback along the identity of a prestack without points keeps tuples of different lengths
apart. -/
theorem exists_qcPullback_separated :
    ∃ (Y : Prestack k) (a b : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌),
      (Prestack.qcPullback (𝟙 Y)).app _ a ≠ (Prestack.qcPullback (𝟙 Y)).app _ b := by
  obtain ⟨Y, hY⟩ := exists_empty (k := k)
  obtain ⟨a, ha, -⟩ := existsUnique_vertex_of_isEmpty Y hY (NFin.pt.{u + 1} 0)
  obtain ⟨b, hb, -⟩ := existsUnique_vertex_of_isEmpty Y hY (NFin.pt.{u + 1} 1)
  refine ⟨Y, a, b, fun h => ?_⟩
  rw [qcPullback_id] at h
  have h' : a = b := h
  rw [h'] at ha
  exact absurd (congrArg (fun v => (nerveEquiv v).card) (ha.symm.trans hb))
    (by decide : ¬ (0 : ℕ) = 1)

/-- Pullback takes the structure sheaf, and its tuples of copies, to those of the source. -/
theorem qcPullback_structureSheaf {X Y : Prestack k} (f : X ⟶ Y) (n : ℕ) :
    ((Prestack.qcPullback f).app (op ⦋0⦌)
        ⟨(homVertexEquiv _ _ (unitFamily Y n), NFin.pt.{u + 1} n), structureSheaf_mem Y n⟩).1 =
      (homVertexEquiv _ _ (unitFamily X n), NFin.pt.{u + 1} n) := by
  refine (InfinityCat.CoCartesianSectionsSanity.coCartesianSectionsRestrict_vertex
    (simplicialModuleFamilyProj k) (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1})
    (Prestack.simplicialPointsMap f)
    ⟨(homVertexEquiv _ _ (unitFamily Y n), NFin.pt.{u + 1} n), structureSheaf_mem Y n⟩).trans ?_
  refine Prod.ext (congrArg (homVertexEquiv _ _) ?_) rfl
  rw [Equiv.symm_apply_apply, unitFamily, ← Category.assoc, Prestack.simplicialPointsMap_algebra]
  rfl


/-- A family of modules over the algebras of the points need not be a sheaf: on the prestack with
one point at each animated ring, the twisted units lie over every ring and every map of rings, one
over each, and do not carry the reduction of the integers modulo two to a base change. -/
theorem exists_family_not_mem :
    ∃ (Y : Prestack ℤ)
      (s : (Prestack.simplicialPointsOf Y : SSet.{1}) ⟶ simplicialModuleFamily ℤ),
      s ≫ simplicialModuleFamilyProj ℤ ≫ fst _ _ = Prestack.simplicialPointsOf.algebra Y ∧
      s ≫ simplicialModuleFamilyProj ℤ ≫ snd _ _ = SSet.const (NFin.pt.{1} 1) ∧
      ((homVertexEquiv _ _ s, NFin.pt.{1} 1) :
        ((ihom (Prestack.simplicialPointsOf Y : SSet.{1})).obj (simplicialModuleFamily ℤ) ⊗
          NFin.{1}) _⦋0⦌) ∉ (Prestack.QCTensor Y).obj (op ⦋0⦌) := by
  have hl : SSet.leftFibrations (𝟙 (animatedAlgebras ℤ)) := MorphismProperty.rlp_of_isIso _ _
  let Y : Prestack ℤ := ⟨Over.mk (𝟙 _), hl⟩
  let s : (Prestack.simplicialPointsOf Y : SSet.{1}) ⟶ simplicialModuleFamily ℤ :=
    Prestack.simplicialPointsOf.algebra Y ≫ SimplicialModuleFamilySanity.twistedSection
  have hs : s ≫ simplicialModuleFamilyProj ℤ =
      lift (Prestack.simplicialPointsOf.algebra Y) (SSet.const (NFin.pt.{1} 1)) := by
    rw [Category.assoc, SimplicialModuleFamilySanity.twistedSection_proj, comp_lift,
      Category.comp_id, SSet.comp_const]
  refine ⟨Y, s, ?_, ?_, fun hm => ?_⟩
  · rw [← Category.assoc, hs, lift_fst]
  · rw [← Category.assoc, hs, lift_snd]
  · exact SimplicialModuleFamilySanity.not_isCoCartesianEdge_twistedSection
      (((vertex_mem_iff Y s _).1 hm).2.2 ⟨((animatedAlgebras.ofSimplicialAlgebraFunctor ℤ).app _
        (ComposableArrows.mk₁ SimplicialModuleFamilySanity.modTwo),
        ComposableArrows.mk₁ SimplicialModuleFamilySanity.modTwo), rfl⟩)

/-- On the spectrum of a nonzero algebra the structure sheaf is a unit and the zero sheaf is none,
and the structure sheaf is not terminal: the sheaves there do not form a point. -/
theorem exists_unit_and_not_unit (A : CommAlgCat.{u} k) [Nontrivial A] :
    let Y := Prestack.Spec ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj A)))
    ∃ O Z : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌,
      InfinityCat.IsUnitVertex (Prestack.qcProj Y) O.1 ∧
      ¬ InfinityCat.IsUnitVertex (Prestack.qcProj Y) Z.1 ∧
      ¬ SSet.IsHomTerminal (Prestack.QC Y : SSet.{u + 1}) O := by
  obtain ⟨y, hy⟩ := Prestack.Spec.exists_simplicialPoint
    ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj A)
  exact ⟨_, _, SimplicialModuleTuple.isUnitVertex_freeSheaves _,
    SimplicialModuleTuple.not_isUnitVertex_zeroSheaf y hy rfl,
    SimplicialModuleTuple.not_isHomTerminal_structureSheaf y hy rfl⟩

/-- On the spectrum of the ground ring sheaves are modules: evaluation at the ground ring is an
equivalence from the sheaves on the point to the fibre of the family of modules over it. -/
theorem qc_point_equivalent_modules :
    ∃ e : (Prestack.QC (Prestack.point k) : SSet.{u + 1}) ⟶
        (InfinityCat.fibre (simplicialModuleFamilyProj k)
          (SimplicialModuleTuple.fibreVertex (Prestack.point.groundRing k)) : SSet.{u + 1}),
      InfinityCat.IsEquivalence e :=
  Prestack.point.exists_isEquivalence_QC k

section Points

/-- The simplicial points of the point are the simplicial algebras, with all their maps. -/
theorem simplicialPoints_point :
    IsIso (Prestack.simplicialPointsOf.algebra (Prestack.point k)) :=
  Prestack.point.isIso_algebra k

/-- Simplicial points form a left fibration over simplicial algebras: along a map of algebras a
point moves in an essentially unique way. -/
theorem leftFibrations_algebra (Y : Prestack k) :
    SSet.leftFibrations (Prestack.simplicialPointsOf.algebra Y) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_fibreProduct Y.proj (animatedAlgebras.ofSimplicialAlgebraFunctor k)) Y.property

/-- The simplicial points with algebra `B` are the points of the prestack with values in the
animated algebra of `B`. -/
theorem nonempty_fibre_algebra_iso (Y : Prestack k)
    (b : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ((InfinityCat.fibre (Prestack.simplicialPointsOf.algebra Y) b : SSet.{u + 1}) ≅
      (InfinityCat.fibre Y.proj ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ b) :
        SSet.{u + 1})) :=
  ⟨InfinityCat.fibreIsoOfIsPullback
    (isPullback_fibreProduct Y.proj (animatedAlgebras.ofSimplicialAlgebraFunctor k)) b⟩

/-- The animated algebra of a nonzero algebra is not that of the zero algebra: the two differ in
their sets of elements. -/
theorem animated_ne_of_card {A : CommAlgCat.{u} k} [Nontrivial A] {Z : CommAlgCat.{u} k}
    [Subsingleton Z] :
    (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj A)) ≠
      (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj Z)) := fun h => by
  have h' := congrArg (fun v => (spaceAt (SSet.homOfVertex v.1)
    (⟨1⟩ : PolynomialAlgebraCat k)) _⦋0⦌) h
  simp only [SimplicialAlgebrasSanity.ofSimplicialAlgebraFunctor_vertex,
    spaceAt_spacesOfFunctor] at h'
  change (Fin 1 → A) = (Fin 1 → Z) at h'
  have : Subsingleton (Fin 1 → A) := h' ▸ inferInstance
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact hab (congrFun (Subsingleton.elim (fun _ : Fin 1 => a) fun _ => b) 0)

/-- The zero algebra is no presentation of the ground ring: the pair is no simplicial point of
the point. -/
theorem exists_mismatched_not_mem [Nontrivial k] :
    ∃ x : ((Prestack.point k).points ⊗
        (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})) _⦋0⦌,
      x ∉ (Prestack.simplicialPointsOf (Prestack.point k)).obj (op ⦋0⦌) :=
  ⟨((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of k k))),
    ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of k PUnit.{u + 1}))),
    fun h => animated_ne_of_card (A := CommAlgCat.of k k) (Z := CommAlgCat.of k PUnit.{u + 1}) h⟩

/-- The exchange of the two factors of `k × k`, as a map of constant simplicial algebras. -/
noncomputable def exchange :
    (Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of k (k × k)) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of k (k × k)) :=
  (Functor.const SimplexCategoryᵒᵖ).map
    (CommAlgCat.ofHom ((AlgHom.snd k k k).prod (AlgHom.fst k k k)))

/-- Two simplices with one transpose take the same values. -/
theorem app_eq_of_curry_app_eq {K X S : SSet.{u + 1}} (m : K ⊗ X ⟶ S) {d : SimplexCategoryᵒᵖ}
    (a : K.obj d) {x y : X.obj d}
    (h : (MonoidalClosed.curry m).app d x = (MonoidalClosed.curry m).app d y) :
    m.app d (a, x) = m.app d (a, y) := by
  have e : ∀ z : X.obj d, m.app d (a, z) = ((ihom.ev K).app S).app d
      ((a, (MonoidalClosed.curry m).app d z) : (K ⊗ (ihom K).obj S).obj d) := fun z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((MonoidalClosed.uncurry_eq _).symm.trans
      (MonoidalClosed.uncurry_curry m)) d) ((a, z) : (K ⊗ X).obj d)).symm
  rw [e, e, h]

/-- Over a nonzero ring exchanging the two factors of `k × k` and doing nothing give two maps of
animated algebras. -/
theorem animated_exchange_ne [Nontrivial k] :
    (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (exchange (k := k))) ≠
      (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj
          (CommAlgCat.of k (k × k))))) := fun h => by
  let v : Fin 1 → (k × k) := fun _ => (1, 0)
  let C : SimplicialObject (CommAlgCat.{u} k) :=
    (Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of k (k × k))
  let e : (C ⟶ C) → SSet.infinityCategoryOfSpaces.{u} _⦋1⦌ := fun φ =>
    (simplicialPointsMap k).app (op ⦋1⦌)
      ((opEdge (𝟙 (⟨1⟩ : PolynomialAlgebraCat k)), ComposableArrows.mk₁ φ) :
        (opIndex (PolynomialAlgebraCat k) ⊗
          (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})) _⦋1⦌)
  have h' : ∀ z, (animatedAlgebras.ι k).app (op ⦋1⦌)
      ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌) z) =
        (MonoidalClosed.curry (simplicialPointsMap k)).app (op ⦋1⦌) z := fun z =>
    rfl
  have he : e (exchange (k := k)) = e (𝟙 C) :=
    app_eq_of_curry_app_eq (simplicialPointsMap k) _
      ((h' _).symm.trans ((congrArg ((animatedAlgebras.ι k).app (op ⦋1⦌)) h).trans (h' _)))
  have key : ∀ (a b : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌), a = b →
      ∀ (x : (SSet.simplexSpace a 0) _⦋0⦌) (y : (SSet.simplexSpace b 0) _⦋0⦌), HEq x y →
        HEq ((SSet.infinityCategoryOfSpaces.edgeMap a).app (op ⦋0⦌) x)
          ((SSet.infinityCategoryOfSpaces.edgeMap b).app (op ⦋0⦌) y) := by
    rintro a _ rfl x y hxy
    rw [eq_of_heq hxy]
  have h₁ := (heq_of_eq (SimplicialAlgebrasSanity.edge_acts_on_tuples 1 (exchange (k := k)) v)).symm
    |>.trans (key _ _ he _ _ (HEq.refl _)) |>.trans
      (heq_of_eq (SimplicialAlgebrasSanity.edge_acts_on_tuples 1 (𝟙 C) v))
  have h₂ : (fun i : Fin 1 => ((0, 1) : k × k)) = v := eq_of_heq h₁
  exact zero_ne_one (congrArg Prod.fst (congrFun h₂ 0))

/-- A map of points and a map of algebras between matching ends need not match: the simplicial
points remember the maps of algebras. -/
theorem exists_mismatched_edge_not_mem [Nontrivial k] :
    ∃ x : ((Prestack.point k).points ⊗
        (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})) _⦋1⦌,
      (∀ v : ⦋0⦌ ⟶ ⦋1⦌, (Prestack.point k).proj.app _
          ((Prestack.point k).points.map v.op x.1) =
        (animatedAlgebras.ofSimplicialAlgebraFunctor k).app _
          ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}).map v.op x.2)) ∧
      x ∉ (Prestack.simplicialPointsOf (Prestack.point k)).obj (op ⦋1⦌) := by
  refine ⟨((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (exchange (k := k))),
    ComposableArrows.mk₁ (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of k (k × k))))),
    fun v => ?_,
    fun h => animated_exchange_ne h⟩
  have key : ∀ {X Y : SSet.{u + 1}} (f : X ⟶ Y) (v : ⦋0⦌ ⟶ ⦋1⦌) (a b : X _⦋1⦌),
      X.map v.op a = X.map v.op b →
        Y.map v.op (f.app (op ⦋1⦌) a) = f.app (op ⦋0⦌) (X.map v.op b) := fun f v a b h =>
    (NatTrans.naturality_apply f v.op a).symm.trans (congrArg _ h)
  refine key (animatedAlgebras.ofSimplicialAlgebraFunctor k) v _ _ ?_
  refine ComposableArrows.ext₀ ?_
  obtain ⟨i, rfl⟩ : ∃ i, SimplexCategory.const ⦋0⦌ ⦋1⦌ i = v :=
    ⟨v.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      rfl))⟩
  fin_cases i <;> rfl

/-- Points are presented by all simplicial algebras, not the constant ones alone: some point has
an algebra whose faces are not bijective. -/
theorem exists_nonconstant_point [Nontrivial k] :
    ∃ (Y : Prestack k) (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
      (B : SimplicialObject (CommAlgCat.{u} k)),
      (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B ∧
        ∃ (n : SimplexCategoryᵒᵖ) (f : op ⦋0⦌ ⟶ n), ¬ Function.Bijective (B.map f).hom := by
  let B : SimplicialObject (CommAlgCat.{u} k) :=
    (Δ[1] : SSet.{u}) ⋙
      { obj := fun T => CommAlgCat.of k (MvPolynomial T k)
        map := fun g => CommAlgCat.ofHom (MvPolynomial.rename g)
        map_id := fun T => CommAlgCat.hom_ext MvPolynomial.rename_id
        map_comp := fun g g' => CommAlgCat.hom_ext
          (MvPolynomial.rename_comp_rename g g').symm }
  refine ⟨_, _, B, (exists_identityPoint B).choose_spec, op ⦋1⦌,
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op, fun hb => ?_⟩
  obtain ⟨p, hp⟩ := hb.2 (MvPolynomial.X (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
  let χ : (Δ[1] : SSet.{u}).obj (op ⦋1⦌) → k := fun t =>
    if (SSet.stdSimplex.objEquiv t).toOrderHom 0 = (SSet.stdSimplex.objEquiv t).toOrderHom 1 then 0
    else 1
  have h₀ : MvPolynomial.aeval χ (MvPolynomial.X (R := k)
      (SSet.stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)))) = (1 : k) := by
    simp [χ]
    show ¬ ((0 : Fin 2) = 1)
    decide
  have h₁ : ∀ q, MvPolynomial.aeval χ ((B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).hom q) =
      MvPolynomial.aeval (fun _ => (0 : k)) q := fun q => by
    refine AlgHom.congr_fun (φ₁ := (MvPolynomial.aeval χ).comp
      ((B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).hom : _ →ₐ[k] _)) ?_ q
    refine MvPolynomial.algHom_ext fun t => ?_
    change MvPolynomial.aeval χ (MvPolynomial.rename _ (MvPolynomial.X t)) = _
    simp [χ]
    rfl
  let χ' : (Δ[1] : SSet.{u}).obj (op ⦋1⦌) → k := fun _ => 0
  have h₃ : ∀ q, MvPolynomial.aeval χ' ((B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).hom q) =
      MvPolynomial.aeval (fun _ => (0 : k)) q := fun q => by
    refine AlgHom.congr_fun (φ₁ := (MvPolynomial.aeval χ').comp
      ((B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).hom : _ →ₐ[k] _)) ?_ q
    refine MvPolynomial.algHom_ext fun t => ?_
    change MvPolynomial.aeval χ' (MvPolynomial.rename _ (MvPolynomial.X t)) = _
    simp [χ']
  have := (h₁ p).trans (h₃ p).symm
  rw [hp, h₀] at this
  simp [χ'] at this

end Points

section Affine

open SimplicialModuleTuple (fibreVertex)
open _root_.FurtherTheory.QCAffine (specOf presentedPoint)

/-- The value of evaluation at a simplicial point is the value of the family there. -/
theorem qcEvaluation_value (Y : Prestack k)
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    (x : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌) :
    ((Prestack.qcEvaluation Y y).app _ x).1 =
      ((homVertexEquiv _ _).symm x.1.1).app _ y := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Prestack.qcEvaluation_ι Y y) (op ⦋0⦌)) x
  have h' : ((Prestack.qcEvaluation Y y).app _ x).1 =
      (InfinityCat.coCartesianSectionsEval (simplicialModuleFamilyProj k)
        (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y).app _ x := h
  exact h'.trans (InfinityCat.CoCartesianSectionsSanity.coCartesianSectionsEval_vertex _ _ _ _)

/-- Where the simplicial points have an initial one, sheaves with their tensor product are the
modules over its algebra with theirs, by evaluation there. -/
theorem qcTensor_equivalent_modules_of_isStronglyInitial (Y : Prestack k)
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
    (hy : InfinityCat.IsStronglyInitial y) :
    ∃ e : (Prestack.QCTensor Y : SSet.{u + 1}) ⟶
        (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1})
          ((Prestack.simplicialPointsOf.algebra Y).app _ y) : SSet.{u + 1}),
      InfinityCat.IsSymMonFunctor (Prestack.qcProj Y)
          (InfinityCat.familyFibreProj (simplicialModuleFamilyProj k) _) e ∧
        InfinityCat.IsEquivalence e ∧
        ∀ x, (e.app _ x).1 = ((homVertexEquiv _ _).symm x.1.1).app _ y :=
  ⟨Prestack.qcEvaluation Y y, Prestack.isSymMonFunctor_qcEvaluation
    (isCoCartesianFamily_simplicialModuleFamilyProj k) Y y,
    FurtherTheory.SimplicialQCohInitial.isEquivalence_qcEvaluation Y y hy,
    fun x => qcEvaluation_value Y y x⟩

/-- For every commutative ring, taken as the ground ring, the sheaves on its spectrum are the
modules over it with their tensor product, by evaluation at the ring itself. -/
theorem qcTensor_point_equivalent_modules :
    ∃ (y : (Prestack.simplicialPointsOf (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (e : (Prestack.QCTensor (Prestack.point k) : SSet.{u + 1}) ⟶
        (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1})
          ((Prestack.simplicialPointsOf.algebra (Prestack.point k)).app _ y) : SSet.{u + 1})),
      (Prestack.simplicialPointsOf.algebra (Prestack.point k)).app _ y =
          nerveEquiv.symm (Prestack.point.groundRing k) ∧
        InfinityCat.IsSymMonFunctor (Prestack.qcProj _)
          (InfinityCat.familyFibreProj (simplicialModuleFamilyProj k) _) e ∧
        InfinityCat.IsEquivalence e ∧
        ∀ x, (e.app _ x).1 = ((homVertexEquiv _ _).symm x.1.1).app _ y := by
  obtain ⟨y, hy, hi⟩ := FurtherTheory.SimplicialQCohInitial.exists_initial_point k
  obtain ⟨e, he⟩ := qcTensor_equivalent_modules_of_isStronglyInitial _ y hi
  exact ⟨y, e, hy, he⟩

/-- On the spectrum of every simplicial algebra `A`, evaluation at the identity point takes the
free sheaves to the free modules over `A`. -/
theorem qc_spec_free (B : SimplicialObject (CommAlgCat.{u} k)) (σ : Type u) :
    (SimplicialModuleTuple.evalFibre (presentedPoint B)
        (show _ = nerveEquiv.symm B from rfl)).app _
      (SimplicialModuleTuple.freeSheaf σ _) =
      (SimplicialModuleTuple.fibreUnit B).app _ (SimplicialModuleTuple.freeVertex σ B) :=
  SimplicialModuleTuple.evalFibre_freeSheaf (presentedPoint B) _ σ

/-- Some quasi-coherent sheaf, the structure sheaf, is the unit of the tensor product: sheaves
are single modules at the points. -/
theorem exists_unitVertex_QC (Y : Prestack k) :
    ∃ x : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌,
      InfinityCat.IsUnitVertex (Prestack.qcProj Y) x.1 :=
  ⟨SimplicialModuleTuple.freeSheaf PUnit.{u + 1} Y,
    SimplicialModuleTuple.isUnitVertex_freeSheaves Y⟩

/-- The tensor product is that of modules, point by point: a coCartesian edge of tuples of sheaves,
which exhibits a tensor product, has at each point a coCartesian edge of tuples of modules over
the algebra of the point as value, which exhibits the tensor product over that algebra. -/
theorem tensor_value (Y : Prestack k) {e : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋1⦌}
    (he : InfinityCat.IsCoCartesianEdge (Prestack.qcProj Y) e)
    (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsCoCartesianEdge (InfinityCat.familyFibreProj (simplicialModuleFamilyProj k) _)
      ((Prestack.qcEvaluation Y y).app _ e) :=
  (Prestack.isSymMonFunctor_qcEvaluation (isCoCartesianFamily_simplicialModuleFamilyProj k) Y y).2
    e he

/-- The tensor product of free sheaves is computed as over a ring: on every prestack the free
sheaves on `σ` and on `τ` have the free sheaf on `σ × τ` as their tensor product. -/
theorem tensor_freeSheaves (σ τ : Type u) (Y : Prestack k) :
    ∃ e : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋1⦌,
      (Prestack.qcProj Y).app _ e =
          (nerve.edgeMk FurtherTheory.FreeSheafProduct.fold.{u}).edge ∧
        (Prestack.QCTensor Y : SSet.{u + 1}).δ 1 e =
          SSet.yonedaEquiv (SimplicialModuleTuple.freeSheaves ![σ, τ] Y) ∧
        (Prestack.QCTensor Y : SSet.{u + 1}).δ 0 e =
          (SimplicialModuleTuple.freeSheaf (σ × τ) Y).1 ∧
        InfinityCat.IsCoCartesianEdge (Prestack.qcProj Y) e :=
  FurtherTheory.FreeSheafProduct.exists_isCoCartesianEdge_freeSheaves_product σ τ Y

/-- Not every map of sheaves is an equivalence: on the spectrum of a nonzero ring the zero
endomorphism of the structure sheaf is none. -/
theorem exists_edge_not_invertible [Nontrivial k] :
    ∃ (Y : Prestack k) (e : (Prestack.QC Y : SSet.{u + 1}) _⦋1⦌),
      ¬ InfinityCat.IsInvertibleEdge
        (Edge.mk' (e.1 : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋1⦌)) := by
  let A := CommAlgCat.of k k
  let B : SimplicialObject (CommAlgCat.{u} k) := (Functor.const SimplexCategoryᵒᵖ).obj A
  obtain ⟨y, hy⟩ := Prestack.Spec.exists_simplicialPoint B
  let Y := Prestack.Spec ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
    (nerveEquiv.symm B))
  let ι : Fin 1 → Type u := fun _ => PUnit.{u + 1}
  obtain ⟨e, he, he₁, he₀, hev⟩ := SimplicialModuleTuple.exists_edge_freeSheaves
    (SimplicialModuleTuple.zeroEnd (k := k) ι) (𝟙 (InfinityCat.FinPtd.of.{u + 1} 1)) rfl
    (fun _ => rfl) Y
  let O := SimplicialModuleTuple.freeSheaf PUnit.{u + 1} Y
  have hmem : e ∈ (Prestack.QC Y).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0,
      (he.trans (congrArg Edge.edge (nerve.edgeMk_id _))).symm⟩
  let ε : Edge O O := Edge.mk ⟨e, hmem⟩ (Subtype.ext he₁) (Subtype.ext he₀)
  refine ⟨Y, ε.edge, fun h => ?_⟩
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := hq.1.1
  have : IsIso (SimplicialModuleTuple.nerveBase k) :=
    InfinityCat.RelativeLocalization.isIso_lift_nerveMap_fst_nerveSnd
  have := InfinityCat.quasicategory_of_iso (asIso (SimplicialModuleTuple.nerveBase k))
  have := InfinityCat.quasicategory_fibre (simplicialModuleFamilyProj k) (fibreVertex (k := k) B)
  let X := SimplicialModuleTuple.freeObj PUnit.{u + 1} B
  let f : X ⟶ X := ⟨(SimplicialModuleTuple.zeroEnd (k := k) ι).app _, by
    have := IsHomLift.map (SimplicialModuleTuple.base k)
      ((SimplicialModuleTuple.zeroEnd (k := k) ι).app B)
    exact this⟩
  let η : Edge _ _ := (nerve.edgeMk f).map (SimplicialModuleTuple.fibreUnit B)
  have hedge : (InfinityCat.coCartesianSectionsEval (simplicialModuleFamilyProj k)
      (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y).app _ e = η.edge.1 :=
    (hev y _ hy).trans (congrArg ((InfinityCat.relativeLocalization.unit
      (SimplicialModuleTuple.proj k) (SimplicialModuleTuple.quasiIsoEdges k)).app (op ⦋1⦌))
        (nerveMap_app_mk₁ (F := Functor.Fiber.fiberInclusion) f)).symm
  have h' := h.map (InfinityCat.coCartesianSectionsEval (simplicialModuleFamilyProj k)
    (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y)
  have hi : InfinityCat.IsInvertibleEdge (Edge.mk' η.edge.1) := by
    refine InfinityCat.isInvertibleEdge_of_edge_eq ?_ h'
    exact hedge
  have hs : (simplicialModuleFamilyProj k).app _ (Edge.mk' η.edge.1).edge =
      ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1}).σ 0
        (fibreVertex (k := k) B) := by
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 η.edge.2
    obtain rfl : φ = SimplexCategory.σ 0 := Subsingleton.elim _ _
    exact hφ.symm
  obtain ⟨ζ, hζ, hζi⟩ := InfinityCat.exists_invertible_fibre_edge hi hs
  obtain rfl : ζ = η.edge := Subtype.ext hζ
  have hiso : IsIso (Truncated.HomotopyCategory.homMk η.toTruncated) :=
    (InfinityCat.CoreKan.isInvertibleEdge_iff_isIso η).1
      (InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' η.edge) (f' := η) rfl hζi)
  have hff : f ≫ f = f := Functor.Fiber.hom_ext (ObjectProperty.hom_ext _ (NatTrans.ext
    (funext fun m => ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun j x =>
      (show (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • (0 : (SimplicialModuleTuple.freeModule
        (B.obj m) PUnit.{u + 1}).toDGModule.carrier) = 0 from smul_zero _))))
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff f f f).2 hff
  have hidem := Truncated.HomotopyCategory.homMk_comp_homMk
    (c.map (SimplicialModuleTuple.fibreUnit B)).toTruncated
  have hid : Truncated.HomotopyCategory.homMk η.toTruncated = 𝟙 _ :=
    (cancel_epi (Truncated.HomotopyCategory.homMk η.toTruncated)).1
      (hidem.trans (Category.comp_id _).symm)
  exact SimplicialModuleTuple.homMk_fibreUnit_ne_id (SimplicialModuleTuple.generatorChain A)
    (SimplicialModuleTuple.generatorChain_boundary A)
    (SimplicialModuleTuple.generatorChain_ne_boundary A) f (fun p => rfl)
    ((Truncated.mapHomotopyCategory_homMk _ _).trans hid)

/-- Sheaves do not see the presentation: where a map of points changes the simplicial algebra by a
weak equivalence, the modules at its ends correspond by an equivalence, transport along
the map, and the values of every sheaf are joined by a coCartesian edge over it. -/
theorem presentation_change (Y : Prestack k)
    (s : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌)
    (a : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋1⦌)
    {A B : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B}
    (hφ : ProductDiagram.simplicialWeakEquivalences k φ)
    (ha : (Prestack.simplicialPointsOf.algebra Y).app _ a = (nerve.edgeMk φ).edge) :
    (∃ F, InfinityCat.IsAssociatedFunctor
        (InfinityCat.familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) (nerve.edgeMk φ) F ∧
          InfinityCat.IsEquivalence F) ∧
      InfinityCat.IsCoCartesianEdge (simplicialModuleFamilyProj k)
        (((homVertexEquiv _ _).symm s.1.1).app _ a) ∧
      ((simplicialModuleFamilyProj k).app _
        (((homVertexEquiv _ _).symm s.1.1).app _ a)).1 = (nerve.edgeMk φ).edge := by
  refine ⟨exists_isAssociatedFunctor_isEquivalence_simplicialModuleFamilyProj k
      (isHomologyEquivAlgebraHom_of_weakEquivalence hφ),
    section_edge Y s a, ?_⟩
  obtain ⟨⟨w, t⟩, hm⟩ := s
  obtain ⟨g, rfl⟩ := (homVertexEquiv _ _).surjective w
  rw [Equiv.symm_apply_apply, ← ha]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((vertex_mem_iff Y g t).1 hm).1 (op ⦋1⦌)) a

end Affine

section Spectra

open _root_.FurtherTheory _root_.FurtherTheory.QCAffine

/-- **Sheaves on an affine derived scheme are modules.**  For every simplicial algebra `B`
evaluation at the identity point is a symmetric monoidal equivalence from the sheaves on the
spectrum of `B` to the modules over `B`. -/
theorem qcTensor_spec_equivalent_modules (B : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ e : (Prestack.QCTensor (specOf B) : SSet.{u + 1}) ⟶
        (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1})
          (nerveEquiv.symm B) : SSet.{u + 1}),
      InfinityCat.IsSymMonFunctor (Prestack.qcProj (specOf B))
          (InfinityCat.familyFibreProj (simplicialModuleFamilyProj k) _) e ∧
        InfinityCat.IsEquivalence e ∧
        ∀ x, (e.app _ x).1 = ((homVertexEquiv _ _).symm x.1.1).app _ (presentedPoint B) :=
  ⟨Prestack.qcEvaluation _ (presentedPoint B), Prestack.isSymMonFunctor_qcEvaluation
    (isCoCartesianFamily_simplicialModuleFamilyProj k) (specOf B) (presentedPoint B),
    isEquivalence_qcEvaluation_spec B, fun x => qcEvaluation_value _ _ x⟩

/-- So `QC` of the spectrum of `B` is the infinity-category of modules over `B`, by the values at
the identity point. -/
theorem qc_spec_equivalent_modules (B : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ e : (Prestack.QC (specOf B) : SSet.{u + 1}) ⟶
        (InfinityCat.underlying (InfinityCat.familyFibreProj (simplicialModuleFamilyProj k)
          (nerveEquiv.symm B)) : SSet.{u + 1}),
      InfinityCat.IsEquivalence e ∧ ∀ x,
        (e.app _ x).1.1 = ((homVertexEquiv _ _).symm x.1.1.1).app _ (presentedPoint B) :=
  ⟨InfinityCat.underlyingMap (Prestack.qcEvaluation (specOf B) (presentedPoint B))
      (Prestack.qcEvaluation_proj _ _),
    isEquivalence_underlyingMap_qcEvaluation (isEquivalence_qcEvaluation_spec B),
    fun x => qcEvaluation_value (specOf B) (presentedPoint B) x.1⟩

/-- On the spectrum of an ordinary ring the sheaves are the derived infinity-category of the ring:
complexes of modules up to quasi-isomorphism. -/
theorem qc_spec_equivalent_derivedCategory (R : CommAlgCat.{u} k) :
    ∃ e : (Prestack.QC (specOf ((Functor.const SimplexCategoryᵒᵖ).obj R)) : SSet.{u + 1}) ⟶
      InfinityCat.derivedInfinityCategory (ModuleCat.{u} R), InfinityCat.IsEquivalence e :=
  exists_isEquivalence_derivedInfinityCategory (isEquivalence_qcEvaluation_spec _) rfl

variable (k) in
/-- The same for the ground ring and the terminal prestack. -/
theorem qc_point_equivalent_derivedCategory :
    ∃ e : (Prestack.QC (Prestack.point k) : SSet.{u + 1}) ⟶
      InfinityCat.derivedInfinityCategory (ModuleCat.{u} k), InfinityCat.IsEquivalence e :=
  exists_isEquivalence_qc_point k

/-- Over a field of characteristic zero these sheaves are those defined by modules over dg
algebras. -/
theorem qc_spec_equivalent_qcoh {K : Type u} [Field K] [CharZero K] (R : CommAlgCat.{u} K) :
    ∃ e : (Prestack.QC (specOf ((Functor.const SimplexCategoryᵒᵖ).obj R)) : SSet.{u + 1}) ⟶
      Prestack.QCoh (specOf ((Functor.const SimplexCategoryᵒᵖ).obj R)),
        InfinityCat.IsEquivalence e :=
  exists_isEquivalence_qc_qcoh R

/-- **On an affine derived scheme the structure sheaf is a compact generator** of the sheaves, the
sheaves are compactly generated, and the compact ones are the dualisable ones, the perfect
complexes. -/
theorem exists_compactGenerator_qc_spec (B : SimplicialObject (CommAlgCat.{u} k)) :
    (∃ O : (Prestack.QC (specOf B) : SSet.{u + 1}) _⦋0⦌,
      InfinityCat.IsUnitVertex (Prestack.qcProj (specOf B)) O.1 ∧
        InfinityCat.IsCompactGenerator.{u} O) ∧
      InfinityCat.IsCompactlyGenerated.{u} (Prestack.QC (specOf B) : SSet.{u + 1}) ∧
        ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
          InfinityCat.IsDualisable (Prestack.qcProj (specOf B)) x :=
  have h := isEquivalence_qcEvaluation_spec B
  ⟨⟨SimplicialModuleTuple.freeSheaf PUnit.{u + 1} _,
    SimplicialModuleTuple.isUnitVertex_freeSheaves _,
    isCompactGenerator_qc h (SimplicialModuleTuple.isUnitVertex_freeSheaves _)⟩,
    compactlyGenerated_qc h⟩

/-- Not every quasi-coherent sheaf is a perfect complex: over a nonzero ring some sheaf on some
prestack is not dualisable. -/
theorem exists_not_isDualisable_qc [Nontrivial k] :
    ∃ (Y : Prestack k) (x : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌),
      ∀ y : (InfinityCat.underlying (Prestack.qcProj Y) : SSet.{u + 1}) _⦋0⦌, y.1 = x.1 →
        ¬ InfinityCat.IsDualisable (Prestack.qcProj Y) y := by
  obtain ⟨x, -, hx⟩ := DerivedGeometry.FurtherTheory.exists_not_isDualisable_point k
  exact ⟨_, x, fun y hy h => hx (Subtype.ext hy ▸ h)⟩

/-- **Sheaves on every prestack form a stable infinity-category with small colimits.** -/
theorem isStableCategory_qc (Y : Prestack k) :
    SSet.IsStableCategory (Prestack.QC Y : SSet.{u + 1}) ∧
      InfinityCat.HasSmallColimits.{u} (Prestack.QC Y : SSet.{u + 1}) :=
  ⟨SimplicialModules.isStableCategory_qc Y, SimplicialModules.hasSmallColimits_qc Y⟩

/-- Colimits of sheaves are computed at the points. -/
theorem isColimitCocone_qc_iff (Y : Prestack k) (K : SSet.{u + 1}) (hK : ∀ n, Small.{u} (K.obj n))
    (d : K ⊗ Δ[1] ⟶ (Prestack.QC Y : SSet.{u + 1})) (x : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌)
    (hd : ι₁ ≫ d = SSet.const x) :
    InfinityCat.IsColimitCocone d x ↔ ∀ y, InfinityCat.IsColimitCocone
      (d ≫ InfinityCat.underlyingMap (Prestack.qcEvaluation Y y) (Prestack.qcEvaluation_proj Y y))
      ((InfinityCat.underlyingMap (Prestack.qcEvaluation Y y)
        (Prestack.qcEvaluation_proj Y y)).app _ x) :=
  SimplicialModules.isColimitCocone_qc_iff Y hK d x hd

/-- On a prestack without points there is exactly one sheaf. -/
theorem subsingleton_qc_of_isEmpty (Y : Prestack k) (hY : ∀ n, IsEmpty (Y.points _⦋n⦌)) :
    Nonempty (Unique ((Prestack.QC Y : SSet.{u + 1}) _⦋0⦌)) := by
  obtain ⟨x, hx, hu⟩ := existsUnique_vertex_of_isEmpty Y hY (NFin.pt.{u + 1} 1)
  exact ⟨⟨⟨x, (mem_QC_iff Y x).2 hx⟩⟩, fun y => Subtype.ext (hu _ ((mem_QC_iff Y _).1 y.2))⟩

end Spectra

section Pullback

/-- Pullback is a symmetric monoidal functor. -/
theorem isSymMonFunctor_qcPullback {X Y : Prestack k} (f : X ⟶ Y) :
    InfinityCat.IsSymMonFunctor (Prestack.qcProj Y) (Prestack.qcProj X) (Prestack.qcPullback f) :=
  Prestack.isSymMonFunctor_qcPullback (isCoCartesianFamily_simplicialModuleFamilyProj k) f

/-- The structure sheaf is dualisable, as the unit of the tensor product. -/
theorem isDualisable_structureSheaf (Y : Prestack k) :
    InfinityCat.IsDualisable (Prestack.qcProj Y)
      (SimplicialModuleTuple.freeSheaf PUnit.{u + 1} Y) :=
  InfinityCat.Operators.isDualisable_of_isUnitObject
    (C := Prestack.qcMonoidal (isCoCartesianFamily_simplicialModuleFamilyProj k) Y)
    (InfinityCat.IsUnitVertex.isUnitObject
      (Prestack.isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Y)
      (SimplicialModuleTuple.isUnitVertex_freeSheaves Y))

/-- Pullback of a dualisable sheaf is dualisable. -/
theorem isDualisable_qcPullback {X Y : Prestack k} (f : X ⟶ Y)
    {x : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌}
    (hx : InfinityCat.IsDualisable (Prestack.qcProj Y) x) :
    InfinityCat.IsDualisable (Prestack.qcProj X)
      ((InfinityCat.underlyingMap (Prestack.qcPullback f) (Prestack.qcPullback_proj f)).app _
        x) :=
  InfinityCat.Operators.isDualisable_map
    (C := Prestack.qcMonoidal (isCoCartesianFamily_simplicialModuleFamilyProj k) Y)
    (D := Prestack.qcMonoidal (isCoCartesianFamily_simplicialModuleFamilyProj k) X)
    (isSymMonFunctor_qcPullback f) hx

/-- Pullback is base change of modules: when a map of points leads from `y` to the image of `x`,
the value of the pullback at `x` receives a coCartesian edge from the value at `y`, over the
map of algebras. -/
theorem qcPullback_baseChange {X Y : Prestack k} (f : X ⟶ Y)
    (s : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌)
    (x : (Prestack.simplicialPointsOf X : SSet.{u + 1}) _⦋0⦌)
    {y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌}
    (a : SSet.Edge y ((Prestack.simplicialPointsMap f).app _ x)) :
    ∃ e : SSet.Edge (((homVertexEquiv _ _).symm s.1.1).app _ y)
        (((homVertexEquiv _ _).symm ((Prestack.qcPullback f).app _ s).1.1).app _ x),
      InfinityCat.IsCoCartesianEdge (simplicialModuleFamilyProj k) e.edge ∧
        (simplicialModuleFamilyProj k ≫ fst _ _).app _ e.edge =
          (Prestack.simplicialPointsOf.algebra Y).app _ a.edge := by
  refine ⟨(a.map ((homVertexEquiv _ _).symm s.1.1)).ofEq rfl (qcPullback_value f s x).symm,
    section_edge Y s a.edge, ?_⟩
  obtain ⟨⟨w, t⟩, hm⟩ := s
  obtain ⟨g, rfl⟩ := (homVertexEquiv _ _).surjective w
  change (simplicialModuleFamilyProj k ≫ fst _ _).app _
    (((homVertexEquiv _ _).symm (homVertexEquiv _ _ g)).app _ a.edge) = _
  rw [Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((vertex_mem_iff Y g t).1 hm).1 (op ⦋1⦌)) a.edge

/-- Two labels, as a constant simplicial set. -/
abbrev labels : SSet.{u + 1} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} Bool)

variable (k) in
/-- The disjoint union of two copies of the point. -/
noncomputable def twoPoints : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) labels.{u}), by
    rintro _ _ _ ⟨i, hi⟩
    refine ⟨fun {f g} sq => ?_⟩
    have : SSet.KanComplex labels.{u} := SSet.kanComplex_const _
    obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (f ≫ snd _ _)
    exact ⟨⟨⟨lift g σ, CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst]; exact sq.w.symm)
      (by rw [Category.assoc, lift_snd]; exact hσ.symm), lift_fst _ _⟩⟩⟩⟩

variable (k) in
/-- The exchange of the two points. -/
noncomputable def exchangePoints : twoPoints k ⟶ twoPoints k :=
  ObjectProperty.homMk (Over.homMk
    (animatedAlgebras k ◁ ({ app := fun _ => ↾fun b => ULift.up (!b.down) } :
      labels.{u} ⟶ labels.{u}))
    (whiskerLeft_fst _ _))

/-- The label of a simplicial point of the two points. -/
noncomputable def labelOf : (Prestack.simplicialPointsOf (twoPoints k) : SSet.{u + 1}) ⟶
    labels.{u} :=
  (Prestack.simplicialPointsOf (twoPoints k)).ι ≫ fst _ _ ≫ snd _ _

open SimplicialModuleTuple in
/-- Free modules on one set at the points with the first label and on another at the second. -/
noncomputable def twoSheaves :
    (Prestack.simplicialPointsOf (twoPoints k) : SSet.{u + 1}) ⟶ simplicialModuleFamily k where
  app d := ↾fun z => if ((labelOf (k := k)).app d z).down then
      (freeSection fun _ : Fin 1 => PUnit.{u + 1}).app d
        ((Prestack.simplicialPointsOf.algebra (twoPoints k)).app d z)
    else (freeSection fun _ : Fin 1 => PEmpty.{u + 1}).app d
        ((Prestack.simplicialPointsOf.algebra (twoPoints k)).app d z)
  naturality {d d'} g := by
    ext z
    have hl : (labelOf (k := k)).app d'
        ((Prestack.simplicialPointsOf (twoPoints k) : SSet.{u + 1}).map g z) =
          (labelOf (k := k)).app d z :=
      NatTrans.naturality_apply (labelOf (k := k)) g z
    have key : ∀ (b b' : ULift.{u + 1} Bool), b = b' →
        (if b.down then (freeSection fun _ : Fin 1 => PUnit.{u + 1}).app d'
            ((Prestack.simplicialPointsOf.algebra (twoPoints k)).app d'
              ((Prestack.simplicialPointsOf (twoPoints k) : SSet.{u + 1}).map g z))
          else (freeSection fun _ : Fin 1 => PEmpty.{u + 1}).app d'
            ((Prestack.simplicialPointsOf.algebra (twoPoints k)).app d'
              ((Prestack.simplicialPointsOf (twoPoints k) : SSet.{u + 1}).map g z))) =
        (simplicialModuleFamily k).map g
          (if b'.down then (freeSection fun _ : Fin 1 => PUnit.{u + 1}).app d
              ((Prestack.simplicialPointsOf.algebra (twoPoints k)).app d z)
            else (freeSection fun _ : Fin 1 => PEmpty.{u + 1}).app d
              ((Prestack.simplicialPointsOf.algebra (twoPoints k)).app d z)) := by
      rintro b _ rfl
      rw [NatTrans.naturality_apply]
      split_ifs <;> exact NatTrans.naturality_apply _ _ _
    exact key _ _ hl

/-- Pullback moves sheaves with the points: exchanging two points sends the sheaf with a unit at
one and zero at the other to a different sheaf. -/
theorem exists_qcPullback_endo_ne [Nontrivial k] :
    ∃ (Y : Prestack k) (f : Y ⟶ Y) (s : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌),
      (Prestack.qcPullback f).app _ s ≠ s := by
  have hs : ((homVertexEquiv _ _ (twoSheaves (k := k)), NFin.pt.{u + 1} 1) :
      ((ihom (Prestack.simplicialPointsOf (twoPoints k) : SSet.{u + 1})).obj
        (simplicialModuleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
          (Prestack.QCTensor (twoPoints k)).obj (op ⦋0⦌) := by
    refine (vertex_mem_iff _ _ _).2 ⟨?_, ?_, fun e => ?_⟩
    · ext d z
      change ((simplicialModuleFamilyProj k).app d (if _ then _ else _)).1 = _
      split_ifs <;>
        exact congrArg Prod.fst (ConcreteCategory.congr_hom
          (NatTrans.congr_app (SimplicialModuleTuple.freeSection_proj _) d) _)
    · ext d z
      change ((simplicialModuleFamilyProj k).app d (if _ then _ else _)).2 = _
      split_ifs <;>
        exact congrArg Prod.snd (ConcreteCategory.congr_hom
          (NatTrans.congr_app (SimplicialModuleTuple.freeSection_proj _) d) _)
    · change InfinityCat.IsCoCartesianEdge _ (if _ then _ else _)
      split_ifs <;> exact SimplicialModuleTuple.isCoCartesianEdge_freeSection _ _
  refine ⟨twoPoints k, exchangePoints k, ⟨_, hs⟩, fun h => ?_⟩
  let B := Prestack.point.groundRing k
  let x : (Prestack.simplicialPointsOf (twoPoints k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ (nerveEquiv.symm B), ⟨true⟩),
      nerveEquiv.symm B), rfl⟩
  have hv := qcPullback_value (exchangePoints k) ⟨_, hs⟩ x
  rw [h, Equiv.symm_apply_apply] at hv
  have h₁ : (SimplicialModuleTuple.fibreUnit B).app _
      (SimplicialModuleTuple.freeVertex PUnit.{u + 1} B) =
        (SimplicialModuleTuple.fibreUnit B).app _
          (SimplicialModuleTuple.freeVertex PEmpty.{u + 1} B) := by
    refine Subtype.ext ?_
    have hu : ∀ σ : Type u, ((SimplicialModuleTuple.fibreUnit B).app (op ⦋0⦌)
        (SimplicialModuleTuple.freeVertex σ B)).1 =
          (SimplicialModuleTuple.freeSection fun _ : Fin 1 => σ).app (op ⦋0⦌)
            (nerveEquiv.symm B) := fun σ => by
      refine congrArg ((InfinityCat.relativeLocalization.unit (SimplicialModuleTuple.proj k)
        (SimplicialModuleTuple.quasiIsoEdges k)).app (op ⦋0⦌)) ?_
      exact ComposableArrows.ext₀ rfl
    exact (hu _).trans (hv.trans (hu _).symm)
  exact SimplicialModuleTuple.not_nonempty_iso_fibreUnit
    (Y := SimplicialModuleTuple.freeObj PEmpty.{u + 1} _)
    (SimplicialModuleTuple.generatorChain (CommAlgCat.of k k))
    (SimplicialModuleTuple.generatorChain_boundary _)
    (SimplicialModuleTuple.generatorChain_ne_boundary _)
    (fun p => SimplicialModuleTuple.subsingleton_freeModule (CommAlgCat.of k k) PEmpty.{u + 1})
    ⟨eqToIso (congrArg (fun v => Truncated.HomotopyCategory.mk (V := (truncation 2).obj
      (InfinityCat.fibre (simplicialModuleFamilyProj k) (SimplicialModuleTuple.fibreVertex B) :
        SSet.{u + 1})) v) h₁)⟩

/-- Pullback depends on the map: exchanging two points and doing nothing pull some sheaf back
differently. -/
theorem exists_qcPullback_ne [Nontrivial k] :
    ∃ (X Y : Prestack k) (f g : X ⟶ Y) (s : (Prestack.QCTensor Y : SSet.{u + 1}) _⦋0⦌),
      (Prestack.qcPullback f).app _ s ≠ (Prestack.qcPullback g).app _ s := by
  obtain ⟨Y, f, s, h⟩ := exists_qcPullback_endo_ne (k := k)
  refine ⟨Y, Y, f, 𝟙 Y, s, ?_⟩
  rw [qcPullback_id]
  exact h

end Pullback

end DerivedGeometry.SimplicialQCohSanity
