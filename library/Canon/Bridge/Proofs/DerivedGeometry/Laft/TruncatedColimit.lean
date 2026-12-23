import Canon.Bridge.Proofs.DerivedGeometry.Laft.PointwiseColimits
import Canon.Bridge.Proofs.DerivedGeometry.Laft.SphereClassValues
import Canon.Bridge.Proofs.InfinityCat.Sifted.Filtered
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.InfinityCat.Filtered.NerveCardinal

/-!
# Homotopy groups of filtered colimits of truncated animated algebras

An element of a homotopy group at a filtered colimit of animated algebras comes from a stage, and
two elements at a stage with one image at the colimit have one image at a later stage.  So a
filtered colimit of `n`-truncated algebras is `n`-truncated, the inclusion of the truncated
algebras takes filtered colimits to colimits, and both statements hold for colimits formed among
the truncated algebras.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (4) and Corollary 5.3.4.15.

## Main results

* `DerivedGeometry.exists_stage_homotopyGroup`,
  `DerivedGeometry.exists_homotopyGroupMap_eq_later`: homotopy groups commute with filtered
  colimits.
* `DerivedGeometry.isColimitCocone_comp_truncated_ι`: the inclusion of truncated algebras takes
  filtered colimits to colimits.
* `DerivedGeometry.exists_stage_homotopyGroup_truncated`,
  `DerivedGeometry.exists_homotopyGroupMap_eq_later_truncated`: the same for colimits among
  truncated algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat DerivedGeometry.animatedAlgebras

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The nerve of a filtered category is sifted. -/
theorem isSifted_nerve_asSmall (J : Type u) [SmallCategory J] [IsFiltered J] :
    InfinityCat.IsSifted (nerve (AsSmall.{u + 1} J)) :=
  InfinityCat.isSifted_of_finite_cocone fun A _ p => exists_homotopy_const_nerve_of_isFiltered A p

variable (i : ℕ)

/-- A homotopy group at a vertex of a simplex is that of the algebra at the vertex. -/
theorem homotopyGroup_vertex_carrier_eq {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (j : Fin (m.unop.len + 1)) {a : (animatedAlgebras k) _⦋0⦌}
    (ha : (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ = a) :
    (homotopyGroup i a (0 : Fin 1) : Type u) = homotopyGroup i σ j := by
  subst ha
  exact homotopyGroup_carrier_eq i _ σ 0

/-- Elements at a vertex of a simplex and at the algebra there agree exactly when their classes
do. -/
theorem homotopyGroup_vertex_heq_iff {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (j : Fin (m.unop.len + 1)) {a : (animatedAlgebras k) _⦋0⦌}
    (ha : (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ = a)
    {x : homotopyGroup i a (0 : Fin 1)} {y : homotopyGroup i σ j} : x ≍ y ↔ x.1 ≍ y.1 := by
  subst ha
  exact homotopyGroup_heq_iff i _ σ 0

/-- Classes at a vertex of a simplex and at the algebra there lie over `0` together. -/
theorem sphereEvaluation_vertex_iff {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (j : Fin (m.unop.len + 1)) {a : (animatedAlgebras k) _⦋0⦌}
    (ha : (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ = a)
    {c : (sphereClasses i a).obj (0 : Fin 1)} {c' : (sphereClasses i σ).obj j} (h : c ≍ c') :
    ((sphereEvaluation i a).app (0 : Fin 1)).hom c = 0 ↔
      ((sphereEvaluation i σ).app j).hom c' = 0 := by
  subst ha
  exact sphereEvaluation_map_iff i _ σ 0 c c' h

/-- The algebras of classes at a vertex of a simplex and at the algebra there are equal. -/
theorem sphereClasses_vertex_obj {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (j : Fin (m.unop.len + 1)) {a : (animatedAlgebras k) _⦋0⦌}
    (ha : (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ = a) :
    (sphereClasses i a).obj (0 : Fin 1) = (sphereClasses i σ).obj j := by
  subst ha
  exact sphereClasses_map_obj i _ σ 0

/-- A vertex of a vertex is the vertex. -/
theorem map_const_zero (a : (animatedAlgebras k) _⦋0⦌) :
    (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1)).op a = a := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)), op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- The first vertex of an edge is its source. -/
theorem map_const_src {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b) :
    (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op e.edge = a :=
  (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => (animatedAlgebras k).map θ.op e.edge)
    (SimplexCategory.δ_one_eq_const).symm).trans e.src_eq

/-- The last vertex of an edge is its target. -/
theorem map_const_tgt {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b) :
    (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op e.edge = b :=
  (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => (animatedAlgebras k).map θ.op e.edge)
    (SimplexCategory.δ_zero_eq_const).symm).trans e.tgt_eq

/-- The classes at a vertex of a simplex are those of maps into its space at one variable. -/
theorem sphereClasses_vertex_eq {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (j : Fin (m.unop.len + 1)) {a : (animatedAlgebras k) _⦋0⦌}
    (ha : (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ = a) :
    ((sphereClasses i σ).obj j : Type u) =
      nerveEquiv ((classesMap (sphere.{u} i)).app _ ((lineSpace k).app _ a)) := by
  subst ha
  exact sphereClasses_obj_eq i σ j

/-- The class of the image of an element along an edge. -/
theorem homotopyGroupMap_val_heq {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b)
    (y : homotopyGroup i e.edge (0 : Fin 2))
    (d : nerveEquiv ((classesMap (sphere.{u} i)).app _ ((lineSpace k).app _ a))) (h : y.1 ≍ d) :
    (homotopyGroupMap i e.edge (Fin.zero_le (1 : Fin 2)) y).1 ≍
      nerve.homEquiv ((e.map (lineSpace k)).map (classesMap (sphere.{u} i))) d :=
  sphereClasses_map_heq i e y.1 d h

/-- An element at the end of an edge comes from the start when its class comes from a class
there. -/
theorem exists_homotopyGroupMap_eq {a b : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge a b)
    (y : homotopyGroup i b (0 : Fin 1))
    (d : nerveEquiv ((classesMap (sphere.{u} i)).app _ ((lineSpace k).app _ a)))
    (h : nerve.homEquiv ((e.map (lineSpace k)).map (classesMap (sphere.{u} i))) d ≍ y.1) :
    ∃ y' : homotopyGroup i e.edge (0 : Fin 2),
      homotopyGroupMap i e.edge (Fin.zero_le (1 : Fin 2)) y' ≍ y := by
  let d₀ : (sphereClasses i e.edge).obj (0 : Fin 2) :=
    cast (sphereClasses_vertex_eq i e.edge (0 : Fin 2) (map_const_src e)).symm d
  have hd₀ : d₀ ≍ d := cast_heq _ d
  let f := homOfLE (Fin.zero_le (1 : Fin 2))
  have hmap : ((sphereClasses i e.edge).map f).hom d₀ ≍ y.1 :=
    (sphereClasses_map_heq i e d₀ d hd₀).trans h
  have hev : ((sphereEvaluation i e.edge).app (1 : Fin 2)).hom
      (((sphereClasses i e.edge).map f).hom d₀) = 0 :=
    (sphereEvaluation_vertex_iff i e.edge (1 : Fin 2) (map_const_tgt e) hmap.symm).1
      (RingHom.mem_ker.1 y.2)
  refine ⟨⟨d₀ - ((sphereConstants i e.edge).app (0 : Fin 2)).hom
    (((sphereEvaluation i e.edge).app (0 : Fin 2)).hom d₀), RingHom.mem_ker.2 ?_⟩, ?_⟩
  · exact (map_sub _ _ _).trans
      ((congrArg (_ - ·) (sphereEvaluation_sphereConstants i e.edge _ _)).trans (sub_self _))
  refine ((homotopyGroup_vertex_heq_iff i e.edge (1 : Fin 2) (map_const_tgt e)).2 ?_).symm
  refine hmap.symm.trans (heq_of_eq ?_)
  have hc := congrArg (fun g => g.hom (((sphereEvaluation i e.edge).app (0 : Fin 2)).hom d₀))
    ((sphereConstants i e.edge).naturality f)
  have he := congrArg (fun g => g.hom d₀) ((sphereEvaluation i e.edge).naturality f)
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hc he
  refine Eq.symm ((map_sub _ _ _).trans ?_)
  rw [← hc, ← he, hev, map_zero, sub_zero]

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {x : (animatedAlgebras k) _⦋0⦌}

/-- A filtered colimit of animated algebras is one of their spaces at one variable. -/
theorem isColimitCocone_comp_lineSpace (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone (h ≫ lineSpace k) ((lineSpace k).app _ x) :=
  isColimitCocone_comp_evalAt_animated (isSifted_nerve_asSmall J) (small_nerve_asSmall J) hh _

/-- **An element of a homotopy group of a filtered colimit of animated algebras comes from a
stage.** -/
theorem exists_stage_homotopyGroup (hh : InfinityCat.IsColimitCocone h x)
    (y : homotopyGroup i x (0 : Fin 1)) :
    ∃ (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)
      (y' : homotopyGroup i (cylinderLeg h hh.1 v).edge (0 : Fin 2)),
      homotopyGroupMap i (cylinderLeg h hh.1 v).edge (Fin.zero_le (1 : Fin 2)) y' ≍ y := by
  have := small_nerve_asSmall J
  obtain ⟨v, d, hd⟩ := exists_stage_class (isColimitCocone_comp_lineSpace hh)
    (cast (sphereClasses_vertex_eq i x (0 : Fin 1) (map_const_zero x)) y.1)
  refine ⟨v, exists_homotopyGroupMap_eq i (cylinderLeg h hh.1 v) y d ?_⟩
  exact (heq_of_eq hd).trans (cast_heq _ _)

/-- **Elements of a homotopy group at a stage with one image in a filtered colimit of animated
algebras have one image at a later stage.** -/
theorem exists_homotopyGroupMap_eq_later (hh : InfinityCat.IsColimitCocone h x)
    {a : AsSmall.{u + 1} J}
    (y y' : homotopyGroup i (cylinderLeg h hh.1 (nerveEquiv.symm a)).edge (0 : Fin 2))
    (hy : homotopyGroupMap i (cylinderLeg h hh.1 (nerveEquiv.symm a)).edge
        (Fin.zero_le (1 : Fin 2)) y =
      homotopyGroupMap i (cylinderLeg h hh.1 (nerveEquiv.symm a)).edge
        (Fin.zero_le (1 : Fin 2)) y') :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b)
      (z z' : homotopyGroup i ((nerve.edgeMk f).map (ι₀ ≫ h)).edge (0 : Fin 2)),
      z ≍ y ∧ z' ≍ y' ∧
        homotopyGroupMap i ((nerve.edgeMk f).map (ι₀ ≫ h)).edge (Fin.zero_le (1 : Fin 2)) z =
          homotopyGroupMap i ((nerve.edgeMk f).map (ι₀ ≫ h)).edge (Fin.zero_le (1 : Fin 2)) z' := by
  have := small_nerve_asSmall J
  let e := cylinderLeg h hh.1 (nerveEquiv.symm a)
  let D := sphereClasses_vertex_eq i e.edge (0 : Fin 2) (map_const_src e)
  obtain ⟨b, f, hbf⟩ := exists_class_eq_later (isColimitCocone_comp_lineSpace hh)
    (cast D y.1) (cast D y'.1) (eq_of_heq
      ((homotopyGroupMap_val_heq i e y _ (cast_heq _ _).symm).symm.trans
        ((heq_of_eq (congrArg Subtype.val hy)).trans
          (homotopyGroupMap_val_heq i e y' _ (cast_heq _ _).symm))))
  let e' := (nerve.edgeMk f).map (ι₀ ≫ h)
  let E₁ := (homotopyGroup_vertex_carrier_eq i e.edge (0 : Fin 2) (map_const_src e)).symm
  let E₂ := homotopyGroup_vertex_carrier_eq i e'.edge (0 : Fin 2) (map_const_src e')
  have E : (homotopyGroup i e.edge (0 : Fin 2) : Type u) = homotopyGroup i e'.edge (0 : Fin 2) :=
    E₁.trans E₂
  have E' : ∀ w : homotopyGroup i e.edge (0 : Fin 2), (cast E w).1 ≍ cast D w.1 := fun w => by
    refine HEq.trans ?_ (cast_heq _ _).symm
    exact ((homotopyGroup_vertex_heq_iff i e'.edge (0 : Fin 2) (map_const_src e')).1
      ((cast_heq E₁ w).trans (cast_heq E w).symm)).symm.trans
        ((homotopyGroup_vertex_heq_iff i e.edge (0 : Fin 2) (map_const_src e)).1 (cast_heq E₁ w))
  refine ⟨b, f, cast E y, cast E y', cast_heq _ _, cast_heq _ _, Subtype.ext (eq_of_heq ?_)⟩
  exact (homotopyGroupMap_val_heq i e' _ _ (E' y)).trans ((heq_of_eq hbf).trans
    (homotopyGroupMap_val_heq i e' _ _ (E' y')).symm)

/-- An element of a homotopy group at a stage that vanishes in a filtered colimit of animated
algebras vanishes at a later stage. -/
theorem exists_homotopyGroupMap_eq_zero_later (hh : InfinityCat.IsColimitCocone h x)
    {a : AsSmall.{u + 1} J}
    (y : homotopyGroup i (cylinderLeg h hh.1 (nerveEquiv.symm a)).edge (0 : Fin 2))
    (hy : homotopyGroupMap i (cylinderLeg h hh.1 (nerveEquiv.symm a)).edge
        (Fin.zero_le (1 : Fin 2)) y = 0) :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b)
      (z : homotopyGroup i ((nerve.edgeMk f).map (ι₀ ≫ h)).edge (0 : Fin 2)),
      z ≍ y ∧
        homotopyGroupMap i ((nerve.edgeMk f).map (ι₀ ≫ h)).edge (Fin.zero_le (1 : Fin 2)) z =
          0 := by
  obtain ⟨b, f, z, z', hz, hz', hzz⟩ :=
    exists_homotopyGroupMap_eq_later i hh y 0 (hy.trans (map_zero _).symm)
  refine ⟨b, f, z, hz, hzz.trans ((congrArg _ ?_).trans (map_zero _))⟩
  let e' := (nerve.edgeMk f).map (ι₀ ≫ h)
  let e := cylinderLeg h hh.1 (nerveEquiv.symm a)
  let z₀ := cast (homotopyGroup_vertex_carrier_eq i e'.edge (0 : Fin 2) (map_const_src e')).symm z'
  have h₁ := (homotopyGroup_vertex_heq_iff i e'.edge (0 : Fin 2) (map_const_src e')).1
    (cast_heq _ z' : z₀ ≍ z')
  have h₂ := (homotopyGroup_vertex_heq_iff i e.edge (0 : Fin 2) (map_const_src e)).1
    ((cast_heq _ z').trans hz' : z₀ ≍ _)
  exact Subtype.ext (eq_of_heq ((h₁.symm.trans h₂).trans
    (heq_zero_of_eq ((sphereClasses_vertex_obj i e.edge (0 : Fin 2) (map_const_src e)).symm.trans
      (sphereClasses_vertex_obj i e'.edge (0 : Fin 2) (map_const_src e'))))))

/-- **A filtered colimit of `n`-truncated animated algebras is `n`-truncated.** -/
theorem isTruncated_of_isColimitCocone (n : ℕ) (hh : InfinityCat.IsColimitCocone h x)
    (hn : ∀ v, IsTruncated n ((ι₀ ≫ h).app _ v)) : IsTruncated n x := by
  intro m hm
  have key : ∀ y : homotopyGroup m x (0 : Fin 1), y.1 ≍ (0 : (sphereClasses m x).obj (0 : Fin 1)) :=
    fun y => by
    obtain ⟨v, y', hy'⟩ := exists_stage_homotopyGroup m hh y
    let e := cylinderLeg h hh.1 v
    have : Subsingleton (homotopyGroup m e.edge (0 : Fin 2)) := by
      rw [← homotopyGroup_vertex_carrier_eq m e.edge (0 : Fin 2) (map_const_src e)]
      exact hn v m hm
    obtain rfl : y' = 0 := Subsingleton.elim _ _
    rw [map_zero] at hy'
    exact ((homotopyGroup_vertex_heq_iff m e.edge (1 : Fin 2) (map_const_tgt e)).1 hy'.symm).trans
      (heq_zero_of_eq (sphereClasses_vertex_obj m e.edge (1 : Fin 2) (map_const_tgt e)).symm)
  exact ⟨fun y y' => Subtype.ext (eq_of_heq ((key y).trans (key y').symm))⟩

variable {n : ℕ} {g : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
  {w : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌}

/-- **The inclusion of truncated animated algebras takes filtered colimits to colimits.** -/
theorem isColimitCocone_comp_truncated_ι (hg : InfinityCat.IsColimitCocone g w) :
    InfinityCat.IsColimitCocone (g ≫ (truncated (k := k) n).ι)
      ((truncated (k := k) n).ι.app _ w) := by
  have := animatedAlgebras.quasicategory k
  let P : Set ((animatedAlgebras k) _⦋0⦌) := {A | IsTruncated n A}
  have hi : SSet.IsFullInclusion (truncated (k := k) n).ι :=
    SSet.isFullInclusion_infinityCat_fullSubcomplex _
  obtain ⟨c, y, hc₀, hc, -⟩ := exists_isColimitCocone_animated (isSifted_nerve_asSmall J)
    (small_nerve_asSmall J) (ι₀ ≫ g ≫ (truncated (k := k) n).ι)
  have hy : IsTruncated n y := isTruncated_of_isColimitCocone n hc fun v => by
    rw [hc₀]
    exact (vertex_mem_fullSubcomplex_iff (P := P) _).1 ((ι₀ ≫ g).app _ v).2
  let y' : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fullSubcomplex_iff (P := P) y).2 hy⟩
  obtain ⟨c', rfl⟩ := hi.exists_lift c fun v => by
    obtain ⟨l, t⟩ := v
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases j
    · refine ⟨(ι₀ ≫ g).app _ l, ?_⟩
      exact (congrArg (fun φ : _ ⟶ animatedAlgebras k => φ.app _ l) hc₀).symm.trans
        (congrArg (c.app _) (Prod.ext rfl (SSet.const_app_vertex
          (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) l)))
    · refine ⟨y', (SSet.const_app_vertex y l).symm.trans ?_⟩
      exact (congrArg (fun φ : _ ⟶ animatedAlgebras k => φ.app _ l) hc.1).symm.trans
        (congrArg (c.app _) (Prod.ext rfl (SSet.const_app_vertex
          (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) l)))
  have := hi.mono
  have : SSet.Quasicategory (truncated (k := k) n : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  have hc' : InfinityCat.IsColimitCocone c' y' := IsColimitCocone.of_fullInclusion hi hc
  refine hc'.comp_of_comp hc ?_ hg
  rw [← cancel_mono (truncated (k := k) n).ι, Category.assoc, Category.assoc]
  exact hc₀.symm

/-- **An element of a homotopy group of a filtered colimit among truncated animated algebras
comes from a stage.** -/
theorem exists_stage_homotopyGroup_truncated (hg : InfinityCat.IsColimitCocone g w)
    (y : homotopyGroup i ((truncated (k := k) n).ι.app _ w) (0 : Fin 1)) :
    ∃ (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)
      (y' : homotopyGroup i ((cylinderLeg g hg.1 v).map (truncated (k := k) n).ι).edge
        (0 : Fin 2)),
      homotopyGroupMap i ((cylinderLeg g hg.1 v).map (truncated (k := k) n).ι).edge
        (Fin.zero_le (1 : Fin 2)) y' ≍ y :=
  exists_stage_homotopyGroup i (isColimitCocone_comp_truncated_ι hg) y

/-- **Elements of a homotopy group at a stage with one image in a filtered colimit among truncated
animated algebras have one image at a later stage.** -/
theorem exists_homotopyGroupMap_eq_later_truncated (hg : InfinityCat.IsColimitCocone g w)
    {a : AsSmall.{u + 1} J}
    (y y' : homotopyGroup i
      ((cylinderLeg g hg.1 (nerveEquiv.symm a)).map (truncated (k := k) n).ι).edge (0 : Fin 2))
    (hy : homotopyGroupMap i
        ((cylinderLeg g hg.1 (nerveEquiv.symm a)).map (truncated (k := k) n).ι).edge
        (Fin.zero_le (1 : Fin 2)) y =
      homotopyGroupMap i
        ((cylinderLeg g hg.1 (nerveEquiv.symm a)).map (truncated (k := k) n).ι).edge
        (Fin.zero_le (1 : Fin 2)) y') :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b)
      (z z' : homotopyGroup i
        ((nerve.edgeMk f).map (ι₀ ≫ g ≫ (truncated (k := k) n).ι)).edge (0 : Fin 2)),
      z ≍ y ∧ z' ≍ y' ∧
        homotopyGroupMap i ((nerve.edgeMk f).map (ι₀ ≫ g ≫ (truncated (k := k) n).ι)).edge
            (Fin.zero_le (1 : Fin 2)) z =
          homotopyGroupMap i ((nerve.edgeMk f).map (ι₀ ≫ g ≫ (truncated (k := k) n).ι)).edge
            (Fin.zero_le (1 : Fin 2)) z' :=
  exists_homotopyGroupMap_eq_later i (isColimitCocone_comp_truncated_ι hg) y y' hy

end DerivedGeometry

end
