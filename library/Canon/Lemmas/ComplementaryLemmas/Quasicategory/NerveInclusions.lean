import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.NervePushoutSquare
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# Full inclusions in the nerve of a category

Let `j` be a full inclusion of a simplicial set `X` in the nerve of a category `E`. The edges of `X`
are morphisms between the objects of their ends, and its zero objects and pushout squares are those
of the full subcategory on the objects of the vertices of `X`.

## Main definitions and results

* `ComplementaryLemmas.NerveInclusions.object`, `ComplementaryLemmas.NerveInclusions.morphism`: the object of a
  vertex and the morphism of an edge.
* `ComplementaryLemmas.NerveInclusions.isZeroVertex_of_unique`: zero objects.
* `ComplementaryLemmas.NerveInclusions.isPushoutSquare_of_existsUnique`: pushout squares.
-/

universe v u

open CategoryTheory Limits SSet Opposite Simplicial CoherentNerve FoundationalLemmas.SigmaInfinity

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace ComplementaryLemmas.NerveInclusions

/-- Triangles of a nerve with the same sides have the same simplex. -/
theorem simplex_eq {D : Type u} [Category.{v} D] {x y z x' y' z' : (nerve D) _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} {f' : Edge x' y'} {g' : Edge y' z'}
    {h' : Edge x' z'} (σ : Edge.CompStruct f g h) (σ' : Edge.CompStruct f' g' h')
    (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) : σ.simplex = σ'.simplex := by
  have h₂ := (nerve.δ₂_two (σ.simplex : ComposableArrows D 2)).symm.trans
    (σ.d₂.trans (hf.trans (σ'.d₂.symm.trans (nerve.δ₂_two (σ'.simplex : ComposableArrows D 2)))))
  have h₀ := (nerve.δ₂_zero (σ.simplex : ComposableArrows D 2)).symm.trans
    (σ.d₀.trans (hg.trans (σ'.d₀.symm.trans (nerve.δ₂_zero (σ'.simplex : ComposableArrows D 2)))))
  exact ComposableArrows.ext₂_of_arrow (ComposableArrows.arrowEquiv.symm.injective h₂)
    (ComposableArrows.arrowEquiv.symm.injective h₀)

section Category

variable {E : Type u} [Category.{v} E] {X : SSet.{max u v}} (j : X ⟶ nerve E)

/-- The object of a vertex. -/
abbrev object (x : X _⦋0⦌) : E :=
  nerveEquiv (j.app _ x)

/-- The morphism of an edge. -/
abbrev morphism {x y : X _⦋0⦌} (f : Edge x y) : object j x ⟶ object j y :=
  nerve.homEquiv (f.map j)

/-- The edge of the morphism of an edge. -/
theorem mk₁_morphism {x y : X _⦋0⦌} (f : Edge x y) :
    ComposableArrows.mk₁ (morphism j f) = j.app _ f.edge :=
  congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (f.map j))

/-- Triangles are compositions. -/
theorem morphism_comp {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) : morphism j f ≫ morphism j g = morphism j h :=
  nerve.homEquiv_comp (σ.map j)

/-- The full subcategory on the objects of the vertices. -/
abbrev Image : Type u :=
  NerveFullSubcategory.Objects fun v : (nerve E) _⦋0⦌ ↦ ∃ x, j.app _ x = v

/-- The object of a vertex, in the full subcategory. -/
def imageObject (x : X _⦋0⦌) : Image j :=
  ⟨object j x, x, (nerveEquiv.symm_apply_apply _).symm⟩

/-- The morphism of an edge, in the full subcategory. -/
def imageMorphism {x y : X _⦋0⦌} (f : Edge x y) : imageObject j x ⟶ imageObject j y :=
  ObjectProperty.homMk (morphism j f)

/-- The objects of the full subcategory are those of the vertices. -/
theorem exists_eq_imageObject (A : Image j) : ∃ x, A = imageObject j x := by
  obtain ⟨A, x, hx⟩ := A
  obtain rfl : A = object j x :=
    nerveEquiv.symm.injective (hx.symm.trans (nerveEquiv.symm_apply_apply _).symm)
  exact ⟨x, rfl⟩

variable {j} (hj : IsFullInclusion j)

include hj

/-- **A simplicial set with a full inclusion in a nerve** is the nerve of the full subcategory on
the objects of its vertices. -/
theorem exists_iso : ∃ φ : nerve (Image j) ≅ X, φ.hom ≫ j = nerveMap (ObjectProperty.ι _) := by
  have := hj.mono
  let S := fun v : (nerve E) _⦋0⦌ ↦ ∃ x, j.app _ x = v
  obtain ⟨g, hg⟩ := hj.exists_lift (nerveMap (ObjectProperty.ι _) : nerve (Image j) ⟶ nerve E)
    fun t ↦ (nerveEquiv t).property.imp fun _ h ↦ h.trans (ComposableArrows.ext₀ rfl)
  obtain ⟨l, hl⟩ := (isFullInclusion_fullSubcomplex S).exists_lift j fun t ↦
    ⟨⟨j.app _ t, (vertex_mem_fullSubcomplex_iff_pred _ _).2 ⟨t, rfl⟩⟩, rfl⟩
  have hl' : (l ≫ (NerveFullSubcategory.nerveIso S).inv) ≫ nerveMap (ObjectProperty.ι _) = j := hl
  refine ⟨⟨g, l ≫ (NerveFullSubcategory.nerveIso S).inv, ?_, ?_⟩, hg⟩
  · rw [← cancel_mono (NerveFullSubcategory.nerveIso S).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp,
      ← cancel_mono (SSet.fullSubcomplex (nerve E) S).ι, Category.assoc, hl, hg]
    rfl
  · rw [← cancel_mono j, Category.assoc, hg, hl', Category.id_comp]

/-- The vertex of an object and the edge of a morphism of the full subcategory. -/
theorem app_imageObject {φ : nerve (Image j) ⟶ X} (hφ : φ ≫ j = nerveMap (ObjectProperty.ι _))
    (x : X _⦋0⦌) : φ.app (op ⦋0⦌) (nerveEquiv.symm (imageObject j x)) = x :=
  hj.app_injective ((congrArg (fun ψ : nerve (Image j) ⟶ nerve E ↦ ψ.app (op ⦋0⦌)
    (nerveEquiv.symm (imageObject j x))) hφ).trans
      ((ComposableArrows.ext₀ rfl).trans (nerveEquiv.symm_apply_apply (j.app _ x))))

/-- The edge of the morphism of an edge is that edge. -/
theorem app_imageMorphism {φ : nerve (Image j) ⟶ X} (hφ : φ ≫ j = nerveMap (ObjectProperty.ι _))
    {x y : X _⦋0⦌} (f : Edge x y) :
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (imageMorphism j f)) = f.edge :=
  hj.app_injective ((congrArg (fun ψ : nerve (Image j) ⟶ nerve E ↦ ψ.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (imageMorphism j f))) hφ).trans
      ((nerveMap_app_mk₁ _ _).trans (mk₁_morphism j f)))

/-- Triangles with the same sides have the same simplex. -/
theorem simplex_eq_of_edges {x y z x' y' z' : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {f' : Edge x' y'} {g' : Edge y' z'} {h' : Edge x' z'} (σ : Edge.CompStruct f g h)
    (σ' : Edge.CompStruct f' g' h') (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) :
    σ.simplex = σ'.simplex :=
  hj.app_injective (simplex_eq (σ.map j) (σ'.map j) (congrArg (j.app _) hf) (congrArg (j.app _) hg))

/-- **Edges are morphisms** between the objects of their ends. -/
theorem exists_morphism_eq {x y : X _⦋0⦌} (m : object j x ⟶ object j y) :
    ∃ e : Edge x y, morphism j e = m := by
  obtain ⟨φ, hφ⟩ := exists_iso hj
  let m' : imageObject j x ⟶ imageObject j y := ObjectProperty.homMk m
  let e := (nerve.edgeMk m').map φ.hom
  refine ⟨.mk e.edge (e.src_eq.trans (app_imageObject hj hφ x))
    (e.tgt_eq.trans (app_imageObject hj hφ y)), nerve.homEquiv.symm.injective (Edge.ext ?_)⟩
  exact (mk₁_morphism j _).trans ((congrArg (fun ψ : nerve (Image j) ⟶ nerve E ↦ ψ.app (op ⦋1⦌)
    (ComposableArrows.mk₁ m')) hφ).trans (nerveMap_app_mk₁ _ _))

/-- **Triangles are commutative triangles** of morphisms. -/
theorem nonempty_compStruct {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (e : morphism j f ≫ morphism j g = morphism j h) : Nonempty (Edge.CompStruct f g h) := by
  obtain ⟨φ, hφ⟩ := exists_iso hj
  obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff (imageMorphism j f) (imageMorphism j g)
    (imageMorphism j h)).2 (ObjectProperty.hom_ext _ e)
  exact ⟨.mk (φ.hom.app _ σ.simplex) ((σ.map φ.hom).d₂.trans (app_imageMorphism hj hφ f))
    ((σ.map φ.hom).d₀.trans (app_imageMorphism hj hφ g))
    ((σ.map φ.hom).d₁.trans (app_imageMorphism hj hφ h))⟩

/-- **Zero objects**: vertices whose object has exactly one morphism to and from the object of every
vertex. -/
theorem isZeroVertex_of_unique {z : X _⦋0⦌} (h : ∀ x, Nonempty (Unique (object j z ⟶ object j x)) ∧
    Nonempty (Unique (object j x ⟶ object j z))) : IsZeroVertex X z := by
  obtain ⟨φ, hφ⟩ := exists_iso hj
  have hz : IsZero (imageObject j z) := by
    refine ⟨fun A ↦ ?_, fun A ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := exists_eq_imageObject j A
      obtain ⟨h⟩ := (h x).1
      exact ⟨⟨⟨ObjectProperty.homMk h.default⟩, fun f ↦ ObjectProperty.hom_ext _ (h.uniq _)⟩⟩
    · obtain ⟨x, rfl⟩ := exists_eq_imageObject j A
      obtain ⟨h⟩ := (h x).2
      exact ⟨⟨⟨ObjectProperty.homMk h.default⟩, fun f ↦ ObjectProperty.hom_ext _ (h.uniq _)⟩⟩
  have := InfinityCat.isZeroVertex_app_iso φ ((isZeroVertex_nerve_iff_isZero _).2 hz)
  rwa [app_imageObject hj hφ] at this

end Category

/-- **Pushout squares** are the squares with the universal property for the objects of vertices. -/
theorem isPushoutSquare_of_existsUnique {E : Type (max u v)} [Category.{v} E] {X : SSet.{max u v}}
    {j : X ⟶ nerve E} (hj : IsFullInclusion j) {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h)
    (hu : ∀ (w : X _⦋0⦌) (a : object j x ⟶ object j w) (b : object j y'' ⟶ object j w),
      morphism j g'' ≫ a = morphism j f'' ≫ b →
        ∃! c : object j y ⟶ object j w, morphism j f ≫ c = a ∧ morphism j g ≫ c = b) :
    IsPushoutSquare τ₁ τ₂ := by
  obtain ⟨φ, hφ⟩ := exists_iso hj
  have key (A : Image j) (a : imageObject j x ⟶ A) (b : imageObject j y'' ⟶ A)
      (hab : imageMorphism j g'' ≫ a = imageMorphism j f'' ≫ b) : ∃ c : imageObject j y ⟶ A,
        (imageMorphism j f ≫ c = a ∧ imageMorphism j g ≫ c = b) ∧
          ∀ c', imageMorphism j f ≫ c' = a → imageMorphism j g ≫ c' = b → c' = c := by
    obtain ⟨w, rfl⟩ := exists_eq_imageObject j A
    obtain ⟨c, ⟨h₁, h₂⟩, h₃⟩ := hu w a.hom b.hom ((ObjectProperty.ι _).congr_map hab)
    exact ⟨ObjectProperty.homMk c, ⟨ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩,
      fun c' h h' ↦ ObjectProperty.hom_ext _ (h₃ _ ⟨(ObjectProperty.ι _).congr_map h,
        (ObjectProperty.ι _).congr_map h'⟩)⟩
  choose d hd hd' using key
  have hP : IsPushout (imageMorphism j g'') (imageMorphism j f'') (imageMorphism j f)
      (imageMorphism j g) :=
    ⟨⟨ObjectProperty.hom_ext _ ((morphism_comp j τ₂).trans (morphism_comp j τ₁).symm)⟩,
      ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ d s.pt s.inl s.inr s.condition)
        (fun s ↦ (hd _ _ _ _).1) (fun s ↦ (hd _ _ _ _).2) fun s m ↦ hd' _ _ _ _ m⟩⟩
  have : Quasicategory X := ⟨fun n i σ₀ h₀ hn ↦ by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hn (σ₀ ≫ φ.inv)
    exact ⟨σ ≫ φ.hom, by rw [← Category.assoc, ← hσ, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]⟩⟩
  let S := squareOfMaps (imageMorphism j g'') (imageMorphism j f'') (imageMorphism j f)
    (imageMorphism j g) hP.w.symm
  have hS := (InfinityCat.isPushoutSquare_comp_iso_iff (squareNerveMap.{v, max u v} S) φ.hom).2
    (isPushoutSquare_squareNerveMap.{v, max u v} hP)
  have hi (k l m n : Fin 2) (h₁ : k ≤ m) (h₂ : l ≤ n) {p q : X _⦋0⦌} (e : Edge p q)
      (he : ComposableArrows.mk₁ (S.map (homOfLE (show (k, l) ≤ (m, n) from ⟨h₁, h₂⟩))) =
        ComposableArrows.mk₁ (imageMorphism j e)) :
      ((unitSquareEdge k l m n h₁ h₂).map (squareNerveMap.{v, max u v} S ≫ φ.hom)).edge = e.edge :=
    (congrArg (φ.hom.app (op ⦋1⦌)) ((squareNerveMap_edge S k l m n h₁ h₂).trans he)).trans
      (app_imageMorphism hj hφ e)
  refine (NerveSquare.isPushoutSquare_congr ?_ ?_).2.2.1 hS
  · exact simplex_eq_of_edges hj ((unitSquareTriangle 0 1).map _) τ₁
      (hi 0 0 0 1 _ _ f'' (congrArg _ (squareOfMaps_left ..)))
      (hi 0 1 1 1 _ _ g (congrArg _ (squareOfMaps_bottom ..)))
  · exact simplex_eq_of_edges hj ((unitSquareTriangle 1 0).map _) τ₂
      (hi 0 0 1 0 _ _ g'' (congrArg _ (squareOfMaps_top ..)))
      (hi 1 0 1 1 _ _ f (congrArg _ (squareOfMaps_right ..)))

end ComplementaryLemmas.NerveInclusions
