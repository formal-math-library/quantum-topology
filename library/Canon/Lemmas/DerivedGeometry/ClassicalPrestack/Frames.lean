import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints

/-!
# Frames for a morphism of prestacks with a retraction

Let `G : Z ⟶ X` be a morphism of prestacks in groupoids with `V : X ⟶ Z` undoing it, as the atlas
`W ⟶ W × B𝔾ₘ` and the projection.  A frame at a point `x` is an isomorphism `G (V x) ⟶ x` over
the algebra of `x`.  The frames form a left fibration over the points that have one, and their
prestack is equivalent to `Z` over reduced algebras.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.frames G V`, `framed G V`, `frameBundle G V`, with
  `frameProj`, `framedBase` and `frameSection`.
* `DerivedGeometry.ClassicalPrestack.autFramesEquiv`: the frames at a point `G z` are the
  automorphisms of it over its algebra.
* `DerivedGeometry.ClassicalPrestack.frameTautological`: the universal frame.
* `DerivedGeometry.ClassicalPrestack.isEquivalence_inducedFunctor_frameBase`,
  `isEquivalence_inducedFunctor_frameSection`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory) (V : X.toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- The algebras of a point and of the source of its frames agree. -/
theorem frames_base_eq (x : X.obj) : X.p.obj (G.obj (V.obj x)) = X.p.obj x :=
  (G.w_obj _).trans (V.w_obj x)

/-- A frame at a point: an isomorphism over its algebra from the image of its retraction. -/
abbrev Frame (x : X.obj) : Type u :=
  {φ : G.obj (V.obj x) ⟶ x // X.p.map φ = eqToHom (frames_base_eq G V x)}

/-- A frame is transported uniquely along a morphism of points. -/
theorem existsUnique_frame {x y : X.obj} (m : x ⟶ y) (φ : Frame G V x) :
    ∃! ψ : Frame G V y, G.map (V.map m) ≫ ψ.1 = φ.1 ≫ m := by
  have hG := Functor.congr_hom G.w (V.map m)
  have hV := Functor.congr_hom V.w m
  simp only [Functor.comp_map] at hG hV
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := X.existsUnique_factor (G.map (V.map m)) (φ.1 ≫ m)
    (eqToHom (frames_base_eq G V y)) (by rw [Functor.map_comp, φ.2, hG, hV]; simp)
  exact ⟨⟨χ, hχ⟩, hc, fun ψ hψ => Subtype.ext (hu ψ.1 ⟨ψ.2, hψ⟩)⟩

/-- The frames at the points, transported along morphisms. -/
def frames : X.obj ⥤ Type u where
  obj x := Frame G V x
  map m := TypeCat.ofHom fun φ => (existsUnique_frame G V m φ).choose
  map_id x := ConcreteCategory.hom_ext _ _ fun φ =>
    ((existsUnique_frame G V (𝟙 x) φ).choose_spec.2 φ (by simp)).symm
  map_comp {x y z} m n := ConcreteCategory.hom_ext _ _ fun φ => by
    refine ((existsUnique_frame G V (m ≫ n) φ).choose_spec.2 _ ?_).symm
    change G.map (V.map (m ≫ n)) ≫
      (existsUnique_frame G V n (existsUnique_frame G V m φ).choose).choose.1 = φ.1 ≫ m ≫ n
    rw [V.map_comp, G.map_comp, Category.assoc,
      (existsUnique_frame G V n _).choose_spec.1, ← Category.assoc,
      (existsUnique_frame G V m φ).choose_spec.1, Category.assoc]

/-- A transported frame fits in the square with the morphism. -/
theorem frames_fac {x y : X.obj} (m : x ⟶ y) (φ : Frame G V x) :
    G.map (V.map m) ≫ ((frames G V).map m φ).1 = φ.1 ≫ m :=
  (existsUnique_frame G V m φ).choose_spec.1

/-- The square determines the transported frame. -/
theorem frames_map_eq {x y : X.obj} (m : x ⟶ y) (φ : Frame G V x) (ψ : Frame G V y)
    (h : G.map (V.map m) ≫ ψ.1 = φ.1 ≫ m) : (frames G V).map m φ = ψ :=
  ((existsUnique_frame G V m φ).choose_spec.2 ψ h).symm

/-- Frames are isomorphisms. -/
theorem isIso_frame {x : X.obj} (φ : Frame G V x) : IsIso φ.1 := by
  have : IsIso (X.p.map φ.1) := φ.2.symm ▸ inferInstance
  have := X.isStronglyCocartesian φ.1
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map φ.1) φ.1

/-- The points with a frame. -/
def framedProperty : ObjectProperty X.obj := fun x => Nonempty (Frame G V x)

/-- The sub-prestack of the points with a frame. -/
abbrev framed : ClassicalPrestack k :=
  restrictPoints X (framedProperty G V) fun {_ _} m ⟨φ⟩ => ⟨(frames G V).map m φ⟩

/-- The prestack of the points with a frame and one frame chosen. -/
abbrev frameBundle : ClassicalPrestack k :=
  elementsPrestack (framed G V) ((framedProperty G V).ι ⋙ frames G V)

/-- Forgetting the frame. -/
abbrev frameProj : (frameBundle G V).toBasedCategory ⥤ᵇ (framed G V).toBasedCategory :=
  elementsProj (framed G V) ((framedProperty G V).ι ⋙ frames G V)

/-- The retraction of a framed point. -/
def framedBase : (framed G V).toBasedCategory ⥤ᵇ Z.toBasedCategory where
  toFunctor := (framedProperty G V).ι ⋙ V.toFunctor
  w := congrArg ((framedProperty G V).ι ⋙ ·) V.w

/-- The retraction of a point with a frame. -/
def frameBase : (frameBundle G V).toBasedCategory ⥤ᵇ Z.toBasedCategory :=
  (frameProj G V).comp (framedBase G V)

/-- The universal frame: the frames are natural. -/
def frameTautological : (frameBase G V).toFunctor ⋙ G.toFunctor ≅
    (frameProj G V).toFunctor ⋙ (framedProperty G V).ι :=
  NatIso.ofComponents (fun x => @asIso _ _ _ _ x.2.1 (isIso_frame G V x.2)) fun {x y} m =>
    (congrArg (fun t : Frame G V y.1.obj => G.map (V.map m.1.hom) ≫ t.1) m.2.symm).trans
      (frames_fac G V m.1.hom x.2)

variable {G V} (hV : G.toFunctor ⋙ V.toFunctor = CategoryTheory.Functor.id Z.obj)

include hV in
/-- The retraction undoes the morphism on points. -/
theorem retraction_obj (z : Z.obj) : V.obj (G.obj z) = z :=
  Functor.congr_obj hV z

include hV in
/-- The retraction undoes the morphism on maps of points. -/
theorem retraction_map {z w : Z.obj} (m : z ⟶ w) :
    V.map (G.map m) = eqToHom (retraction_obj hV z) ≫ m ≫ eqToHom (retraction_obj hV w).symm :=
  Functor.congr_hom hV m

/-- The frames at the image of a point are its automorphisms over the algebra. -/
def autFramesEquiv (z : Z.obj) : Frame G V (G.obj z) ≃
    {g : G.obj z ⟶ G.obj z // X.p.map g = 𝟙 _} where
  toFun φ := ⟨G.map (eqToHom (retraction_obj hV z).symm) ≫ φ.1, by
    rw [Functor.map_comp, φ.2, eqToHom_map G.toFunctor, eqToHom_map, eqToHom_trans, eqToHom_refl]⟩
  invFun g := ⟨G.map (eqToHom (retraction_obj hV z)) ≫ g.1, by
    rw [Functor.map_comp, g.2, Category.comp_id, eqToHom_map G.toFunctor, eqToHom_map]⟩
  left_inv φ := Subtype.ext ((Category.assoc _ _ _).symm.trans (by
    rw [← G.map_comp, eqToHom_trans, eqToHom_refl, G.map_id, Category.id_comp]))
  right_inv g := Subtype.ext ((Category.assoc _ _ _).symm.trans (by
    rw [← G.map_comp, eqToHom_trans, eqToHom_refl, G.map_id, Category.id_comp]))

/-- Transport of frames at images of points is conjugation of automorphisms. -/
theorem autFramesEquiv_fac {z w : Z.obj} (m : z ⟶ w) (φ : Frame G V (G.obj z)) :
    G.map m ≫ (autFramesEquiv hV w ((frames G V).map (G.map m) φ)).1 =
      (autFramesEquiv hV z φ).1 ≫ G.map m := by
  change G.map m ≫ G.map _ ≫ _ = (G.map _ ≫ φ.1) ≫ G.map m
  rw [Category.assoc, ← frames_fac G V (G.map m) φ, retraction_map hV, ← Category.assoc,
    ← G.map_comp, ← Category.assoc (G.map (eqToHom (retraction_obj hV z).symm)), ← G.map_comp]
  simp

include hV in
/-- The image of a point has a frame. -/
theorem framedProperty_obj (z : Z.obj) : framedProperty G V (G.obj z) :=
  ⟨(autFramesEquiv hV z).symm ⟨𝟙 _, X.p.map_id _⟩⟩

/-- The frame of identities over the image of a point. -/
def frameSection : Z.toBasedCategory ⥤ᵇ (frameBundle G V).toBasedCategory where
  toFunctor :=
    { obj z := ⟨⟨G.obj z, framedProperty_obj hV z⟩,
        (autFramesEquiv hV z).symm ⟨𝟙 _, X.p.map_id _⟩⟩
      map {z w} m := CategoryOfElements.homMk _ _ ((framedProperty G V).homMk (G.map m))
        (frames_map_eq G V (G.map m) _ _ (by
          change G.map (V.map (G.map m)) ≫ G.map (eqToHom _) ≫ 𝟙 _ =
            (G.map (eqToHom _) ≫ 𝟙 _) ≫ G.map m
          rw [retraction_map hV, Category.comp_id, Category.comp_id, ← G.map_comp, ← G.map_comp]
          simp))
      map_id z := CategoryOfElements.ext _ _ _ ((framedProperty G V).hom_ext (G.map_id z))
      map_comp m n := CategoryOfElements.ext _ _ _
        ((framedProperty G V).hom_ext (G.map_comp m n)) }
  w := G.w

/-- The retraction of the frame of identities is the point. -/
theorem frameSection_comp_frameBase :
    (frameSection hV).toFunctor ⋙ (frameBase G V).toFunctor = CategoryTheory.Functor.id Z.obj :=
  hV

include hV in
/-- Over one algebra the points with a frame are the points of `Z`. -/
theorem isEquivalence_inducedFunctor_frameBase [Z.p.Faithful] (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (frameBase G V) R)).IsEquivalence where
  faithful := ⟨fun {a b} f g h => by
    refine Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _
      ((framedProperty G V).hom_ext ?_))
    have hV' : V.map f.1.1.hom = V.map g.1.1.hom := congrArg (fun t => t.1) h
    have e₁ := frames_fac G V f.1.1.hom a.1.2
    have e₂ := frames_fac G V g.1.1.hom a.1.2
    rw [show (frames G V).map f.1.1.hom a.1.2 = b.1.2 from f.1.2] at e₁
    rw [show (frames G V).map g.1.1.hom a.1.2 = b.1.2 from g.1.2, ← hV'] at e₂
    have := isIso_frame G V a.1.2
    exact (cancel_epi a.1.2.1).1 (e₁.symm.trans e₂)⟩
  full := ⟨fun {a b} m => by
    have := isIso_frame G V a.1.2
    let x := a.1.1.obj
    let y := b.1.1.obj
    let φ : Frame G V x := a.1.2
    let ψ : Frame G V y := b.1.2
    let l : V.obj x ⟶ V.obj y := m.1
    let n : x ⟶ y := inv φ.1 ≫ G.map l ≫ ψ.1
    have hn : V.map n = l := Z.p.map_injective (by
      have h₁ := Functor.congr_hom V.w n
      have h₂ := Functor.congr_hom G.w l
      simp only [Functor.comp_map] at h₁ h₂
      rw [h₁, show n = inv φ.1 ≫ G.map l ≫ ψ.1 from rfl, Functor.map_comp, Functor.map_comp,
        Functor.map_inv, h₂, ψ.2]
      simp [φ.2])
    let χ : a.1 ⟶ b.1 := CategoryOfElements.homMk _ _ ((framedProperty G V).homMk n)
      (frames_map_eq G V n φ ψ (by
        rw [hn]
        exact (IsIso.hom_inv_id_assoc φ.1 _).symm))
    have hχ : (frameBase G V).map χ = m.1 := hn
    have : (frameBundle G V).p.IsHomLift (𝟙 R) χ := by
      rw [← (frameBase G V).isHomLift_iff, hχ]
      exact m.2
    exact ⟨⟨χ, this⟩, Functor.Fiber.hom_ext hχ⟩⟩
  essSurj := ⟨fun z => ⟨⟨(frameSection hV).obj z.1, ((frameSection hV).w_obj z.1).trans z.2⟩,
    ⟨eqToIso (Subtype.ext (retraction_obj hV z.1))⟩⟩⟩

include hV in
/-- Over one algebra the frames of identities are all the points with a frame, up to
isomorphism. -/
theorem isEquivalence_inducedFunctor_frameSection [Z.p.Faithful] (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (frameSection hV) R)).IsEquivalence := by
  let I := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (frameSection hV) R)
  let J := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (frameBase G V) R)
  have : J.IsEquivalence := isEquivalence_inducedFunctor_frameBase hV R
  have q : ∀ z, (I ⋙ J).obj z = z := fun z => Subtype.ext (retraction_obj hV z.1)
  let e : I ⋙ J ≅ 𝟭 _ := NatIso.ofComponents (fun z => eqToIso (q z)) fun {z w} m =>
    Functor.Fiber.hom_ext (by
      change Functor.Fiber.fiberInclusion.map ((I ⋙ J).map m ≫ eqToHom (q w)) =
        Functor.Fiber.fiberInclusion.map (eqToHom (q z) ≫ m)
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      change V.map (G.map m.1) ≫ _ = _
      rw [retraction_map hV]
      exact (Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (m.1 ≫ ·) (eqToHom_trans _ _)).trans
          (Category.comp_id _)))))
  have : (I ⋙ J).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right I J

end DerivedGeometry.ClassicalPrestack

end
