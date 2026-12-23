import Canon.Bridge.Proofs.TensorCat.TC.Universe.Cells.Arrows

/-!
# Strict 3-cells between strict triangles

In a 3-uple simplicial space the strict morphisms between two triangles, and the morphisms
between these, are cells of the space of strict triangles as soon as their faces are cells of
morphisms. So a family of morphisms between two triangles with given faces, and of morphisms
between them with given faces, makes composition along objects natural in the spaces of
2-morphisms between two objects
(`HigherCat.isNaturalComposite_curry_of_cells`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open Canon.MultiSimplicialSpace (faceMap mapHom mapCell₁ mapCell₂ sliceMap homι cell cell₃)
open TensorCat.TCPresentation (IsNaturalComposite homSpaceArrow)

namespace HigherCat

open NUpleSimplicialSpace

/-- The arrow underlying the image of a strict morphism is the image of its cell. -/
theorem homToMap_comp_homSpaceArrow {n : ℕ} {A Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : A ⟶ Y)
    (x y : A.Obj) :
    homToMap φ x y ≫ homSpaceArrow Y (objMap φ x) (objMap φ y) =
      homι x y ≫ sliceMap φ (op ⦋1⦌) ≫ (sliceIso Y).hom.app (op ⦋1⦌) := by
  refine NatTrans.ext (funext fun k => ?_)
  have h₁ : (homTo A x y).app k ≫ hoPullback.fst _ _ =
      (homι x y ≫ (sliceIso A).hom.app (op ⦋1⦌)).app k :=
    hoPullback.lift_fst (homι_sliceIso_ends_app x y k)
  have h₂ := homSpaceMap_app_comp_fst φ x y k
  have h₃ := congrArg (fun t => NatTrans.app t k) (sliceMap_comp_sliceIso φ (op ⦋1⦌))
  refine (Category.assoc _ _ _).trans ((congrArg ((homTo A x y).app k ≫ ·) h₂).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg ((homι x y).app k ≫ ·) h₃.symm)

/-- Composition is natural when the witnesses and the arrows between them come from the strict
morphisms of a space along a map. -/
theorem isNaturalComposite_of_strictArrowImage
    {A W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} 1} (θ : A ⟶ W) (φ₁ : W ⟶ V₁) (φ₂ : W ⟶ V₂)
    (φ₃ : W ⟶ V₃) (hV₁ : IsCompleteNFoldSegal V₁) (hV₂ : IsCompleteNFoldSegal V₂)
    (hV₃ : IsCompleteNFoldSegal V₃) {T : Type*} {S : T → T → Type*}
    (F : T → V₁.Obj) (G : T → V₂.Obj) (K : T → V₃.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj)
    (v : T → Canon.MultiSimplicialSpace.Object A)
    (h₁ : ∀ τ, objMap φ₁ (objMap θ (v τ)) = F τ) (h₂ : ∀ τ, objMap φ₂ (objMap θ (v τ)) = G τ)
    (h₃ : ∀ τ, objMap φ₃ (objMap θ (v τ)) = K τ)
    (hu : ∀ {τ τ' : T} (s : S τ τ'),
      ∃ z : (Canon.MultiSimplicialSpace.Hom (v τ) (v τ')).Object,
        (∃ a, arrowImage φ₁ (strictArrowImage θ ⟨v τ, v τ', z⟩) = ⟨F τ, F τ', a⟩ ∧
            IsEquivalentObj (V₁.homSpace (F τ) (F τ')) a (Fm s)) ∧
          (∃ a, arrowImage φ₂ (strictArrowImage θ ⟨v τ, v τ', z⟩) = ⟨G τ, G τ', a⟩ ∧
            IsEquivalentObj (V₂.homSpace (G τ) (G τ')) a (Gm s)) ∧
          (∃ a, arrowImage φ₃ (strictArrowImage θ ⟨v τ, v τ', z⟩) = ⟨K τ, K τ', a⟩ ∧
            IsEquivalentObj (V₃.homSpace (K τ) (K τ')) a (Km s))) :
    IsNaturalComposite φ₁ φ₂ φ₃ F G K (fun s => Fm s) (fun s => Gm s) (fun s => Km s) :=
  isNaturalComposite_of_arrowImage φ₁ φ₂ φ₃ hV₁ hV₂ hV₃ F G K Fm Gm Km
    (fun τ => objMap θ (v τ)) h₁ h₂ h₃ fun {τ τ'} s =>
    let ⟨z, hz⟩ := hu s
    ⟨(strictArrowImage θ ⟨v τ, v τ', z⟩).2.2, hz⟩

/-- An injective map induces an injective map of strict morphisms in every degree. -/
theorem mapHom_injective {n : ℕ} {A B : NUpleSimplicialSpace.{u} (n + 1)} (ι : A ⟶ B)
    (hι : ∀ k l, Function.Injective ((ι.app k).app l)) (x y : A.Obj) (k l) :
    Function.Injective (((mapHom ι x y).app k).app l) := fun _ _ e =>
  Subtype.ext (hι _ _ (congrArg Subtype.val e))

/-- A morphism between the images of two morphisms under an injective map whose cell is the
image of a cell is the image of a morphism. -/
theorem exists_hom₂_of_injective {A B : NUpleSimplicialSpace.{u} 2} (ι : A ⟶ B)
    (hι : ∀ k l, Function.Injective ((ι.app k).app l)) {s t : A.Obj}
    (v v' : (Canon.MultiSimplicialSpace.Hom s t).Object)
    (ω : (Canon.MultiSimplicialSpace.Hom (objMap (mapHom ι s t) v)
      (objMap (mapHom ι s t) v')).Object)
    (a : Canon.MultiSimplicialSpace.Simplices
      ((Canon.MultiSimplicialSpace.slice A).obj (op ⦋1⦌)) 1)
    (ha : mapCell₂ ι a = cell ω) :
    ∃ w : (Canon.MultiSimplicialSpace.Hom v v').Object,
      objMap (mapHom (mapHom ι s t) v v') w = ω := by
  have hm := mem_homSubcomplex_of_injective ι hι (s := s) (t := t)
    (k := (Canon.MultiSimplex.cons 0).obj (⦋1⦌, Canon.MultiSimplex.zero 0)) (l := op ⦋0⦌) a
  exact exists_hom_of_injective _ (mapHom_injective ι hι s t) ω
    ⟨a, hm ((congrArg (· ∈ _) ha).mpr ω.1.2)⟩ (Subtype.ext ha)

/-- The inclusion of strict triangles is injective in every degree. -/
theorem triι_injective {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (x y z : X.Obj) (k l) :
    Function.Injective (((triι x y z).app k).app l) :=
  fun _ _ e => Subtype.ext e

section Lift

variable {X : NUpleSimplicialSpace.{u} 3} {x y z : X.Obj}

/-- A morphism between two strict triangles whose faces are cells of morphisms is one of the
space of strict triangles. -/
theorem exists_hom_triSpace (s t : (triSpace x y z).Obj)
    (u : (Canon.MultiSimplicialSpace.Hom (objMap (triι x y z) s) (objMap (triι x y z) t)).Object)
    {f f' : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g g' : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h h' : (Canon.MultiSimplicialSpace.Hom x z).Object}
    {F : (Canon.MultiSimplicialSpace.Hom f f').Object}
    {G : (Canon.MultiSimplicialSpace.Hom g g').Object}
    {K : (Canon.MultiSimplicialSpace.Hom h h').Object}
    (h₂ : mapCell₁ (faceMap X 2) u.1 = cell F) (h₀ : mapCell₁ (faceMap X 0) u.1 = cell G)
    (h₁ : mapCell₁ (faceMap X 1) u.1 = cell K) :
    ∃ v : (Canon.MultiSimplicialSpace.Hom s t).Object, objMap (mapHom (triι x y z) s t) v = u :=
  exists_hom_of_injective _ (triι_injective x y z) u
    ⟨u.1, (congrArg (· ∈ _) h₂).mpr F.1.2, (congrArg (· ∈ _) h₀).mpr G.1.2,
      (congrArg (· ∈ _) h₁).mpr K.1.2⟩ rfl

/-- The cell of a morphism of the space of strict triangles goes to the faces of the cell of
its image. -/
theorem mapHom_face_cell {a b : X.Obj}
    (face : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom a b) (i : Fin 3)
    (hface : face ≫ homι a b = triι x y z ≫ faceMap X i) {s t : (triSpace x y z).Obj}
    (v : (Canon.MultiSimplicialSpace.Hom s t).Object)
    {A A' : (Canon.MultiSimplicialSpace.Hom a b).Object}
    (F : (Canon.MultiSimplicialSpace.Hom A A').Object)
    (h : mapCell₁ (faceMap X i) (objMap (mapHom (triι x y z) s t) v).1 = cell F) :
    mapCell₁ face v.1 = F.1 :=
  Subtype.ext ((congrArg (fun φ => mapCell₁ φ v.1) hface).trans
    (show mapCell₁ (triι x y z ≫ faceMap X i) v.1 = cell F from h))

end Lift

section Lift₂

variable {X : NUpleSimplicialSpace.{u} 3} {x y z : X.Obj}

/-- A morphism between morphisms of strict triangles whose faces are cells of 2-morphisms is
one in the space of strict triangles. -/
theorem exists_hom₂_triSpace {s t : (triSpace x y z).Obj}
    (v v' : (Canon.MultiSimplicialSpace.Hom s t).Object)
    {u u' : (Canon.MultiSimplicialSpace.Hom (objMap (triι x y z) s) (objMap (triι x y z) t)).Object}
    (hv : objMap (mapHom (triι x y z) s t) v = u) (hv' : objMap (mapHom (triι x y z) s t) v' = u')
    (ω : (Canon.MultiSimplicialSpace.Hom u u').Object)
    {f f' : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g g' : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h h' : (Canon.MultiSimplicialSpace.Hom x z).Object}
    {F F' : (Canon.MultiSimplicialSpace.Hom f f').Object}
    {G G' : (Canon.MultiSimplicialSpace.Hom g g').Object}
    {K K' : (Canon.MultiSimplicialSpace.Hom h h').Object}
    {η : (Canon.MultiSimplicialSpace.Hom F F').Object}
    {θ : (Canon.MultiSimplicialSpace.Hom G G').Object}
    {ζ : (Canon.MultiSimplicialSpace.Hom K K').Object}
    (h₂ : mapCell₂ (faceMap X 2) (cell ω) = cell₃ η)
    (h₀ : mapCell₂ (faceMap X 0) (cell ω) = cell₃ θ)
    (h₁ : mapCell₂ (faceMap X 1) (cell ω) = cell₃ ζ) :
    ∃ w : (Canon.MultiSimplicialSpace.Hom v v').Object,
      cell (objMap (mapHom (mapHom (triι x y z) s t) v v') w) = cell ω := by
  subst hv hv'
  obtain ⟨w, hw⟩ := exists_hom₂_of_injective (triι x y z) (triι_injective x y z) v v' ω
    ⟨cell ω, (congrArg (· ∈ _) h₂).mpr (cell η).2, (congrArg (· ∈ _) h₀).mpr (cell θ).2,
      (congrArg (· ∈ _) h₁).mpr (cell ζ).2⟩ rfl
  exact ⟨w, congrArg cell hw⟩

/-- The cell of a morphism between morphisms of strict triangles goes to the faces of the cell
of its image. -/
theorem mapCell₂_face_cell {a b : X.Obj}
    (face : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom a b) (i : Fin 3)
    (hface : face ≫ homι a b = triι x y z ≫ faceMap X i) {s t : (triSpace x y z).Obj}
    {v v' : (Canon.MultiSimplicialSpace.Hom s t).Object}
    (w : (Canon.MultiSimplicialSpace.Hom v v').Object)
    {A A' : (Canon.MultiSimplicialSpace.Hom a b).Object}
    {F F' : (Canon.MultiSimplicialSpace.Hom A A').Object}
    (η : (Canon.MultiSimplicialSpace.Hom F F').Object)
    (h : mapCell₂ (faceMap X i) (cell (objMap (mapHom (mapHom (triι x y z) s t) v v') w)) =
      cell₃ η) :
    mapCell₂ face (cell w) = cell η :=
  Subtype.ext ((congrArg (fun φ => mapCell₂ φ (cell w)) hface).trans
    (show mapCell₂ (triι x y z ≫ faceMap X i) (cell w) = cell₃ η from h))

end Lift₂

section Legs

variable {X : NUpleSimplicialSpace.{u} 3} {x y z : X.Obj} {V : NUpleSimplicialSpace.{u} 2}

/-- Strict morphisms of triangles as arrows between composition witnesses. -/
noncomputable def triArrow (s t : (triSpace x y z).Obj) :
    Canon.MultiSimplicialSpace.Hom s t ⟶ (X.compSpace x y z).curry.obj (op ⦋1⦌) :=
  homι s t ≫ sliceMap (triTo x y z) (op ⦋1⦌) ≫
    (sliceIso (X.compSpace x y z)).hom.app (op ⦋1⦌)

/-- A map out of the witnesses that is a face on strict triangles is that face on the strict
morphisms of triangles. -/
theorem triArrow_comp {a b : X.Obj} {face : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom a b}
    {ψ : Canon.MultiSimplicialSpace.Hom a b ⟶ V} {π : X.compSpace x y z ⟶ V}
    (hπ : triTo x y z ≫ π = face ≫ ψ) (s t : (triSpace x y z).Obj) :
    triArrow s t ≫ (curryMap π).app (op ⦋1⦌) =
      (homι s t ≫ sliceMap face (op ⦋1⦌)) ≫
        sliceMap ψ (op ⦋1⦌) ≫ (sliceIso V).hom.app (op ⦋1⦌) := by
  simp only [triArrow, Category.assoc]
  rw [← sliceMap_comp_sliceIso, ← Category.assoc (sliceMap (triTo x y z) (op ⦋1⦌)),
    ← Category.assoc (sliceMap face (op ⦋1⦌))]
  have e : sliceMap (triTo x y z) (op ⦋1⦌) ≫ sliceMap π (op ⦋1⦌) =
      sliceMap face (op ⦋1⦌) ≫ sliceMap ψ (op ⦋1⦌) := by
    refine NatTrans.ext (funext fun k => ?_)
    exact congrArg (fun φ => NatTrans.app φ
      (op ((Canon.MultiSimplex.cons 1).obj (⦋1⦌, k.unop)))) hπ
  rw [e]

/-- A strict morphism of triangles goes, along a face, to the arrow of the face of its cell. -/
theorem objMap_triArrow {a b : X.Obj} (face : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom a b)
    (i : Fin 3) (hface : face ≫ homι a b = triι x y z ≫ faceMap X i)
    {ψ : Canon.MultiSimplicialSpace.Hom a b ⟶ V} {π : X.compSpace x y z ⟶ V}
    (hπ : triTo x y z ≫ π = face ≫ ψ)
    {s t : (triSpace x y z).Obj} (v : (Canon.MultiSimplicialSpace.Hom s t).Object)
    {u : (Canon.MultiSimplicialSpace.Hom (objMap (triι x y z) s) (objMap (triι x y z) t)).Object}
    (hv : objMap (mapHom (triι x y z) s t) v = u)
    {A A' : (Canon.MultiSimplicialSpace.Hom a b).Object}
    (F : (Canon.MultiSimplicialSpace.Hom A A').Object)
    (h : mapCell₁ (faceMap X i) u.1 = cell F) :
    objMap ((curryMap π).app (op ⦋1⦌)) (objMap (triArrow s t) v) =
      objMap (homSpaceArrow V (objMap ψ A) (objMap ψ A')) (objMap (homToMap ψ A A') F) := by
  subst hv
  refine (congrArg (fun φ => objMap φ v) (triArrow_comp hπ s t)).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ => objMap φ F) (homToMap_comp_homSpaceArrow ψ A A')).symm
  exact congrArg (objMap (sliceMap ψ (op ⦋1⦌) ≫ (sliceIso V).hom.app (op ⦋1⦌)))
    (mapHom_face_cell face i hface v F h)

/-- A strict morphism between morphisms of triangles goes, along a face, to the arrow between
arrows of the faces of its cell. -/
theorem arrowImage_triArrow {a b : X.Obj}
    (face : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom a b) (i : Fin 3)
    (hface : face ≫ homι a b = triι x y z ≫ faceMap X i)
    {ψ : Canon.MultiSimplicialSpace.Hom a b ⟶ V} {π : X.compSpace x y z ⟶ V}
    (hπ : triTo x y z ≫ π = face ≫ ψ)
    {s t : (triSpace x y z).Obj} {v v' : (Canon.MultiSimplicialSpace.Hom s t).Object}
    (w : (Canon.MultiSimplicialSpace.Hom v v').Object)
    {u u' : (Canon.MultiSimplicialSpace.Hom (objMap (triι x y z) s) (objMap (triι x y z) t)).Object}
    (hv : objMap (mapHom (triι x y z) s t) v = u) (hv' : objMap (mapHom (triι x y z) s t) v' = u')
    {ω : (Canon.MultiSimplicialSpace.Hom u u').Object}
    (hz : cell (objMap (mapHom (mapHom (triι x y z) s t) v v') w) = cell ω)
    {A A' : (Canon.MultiSimplicialSpace.Hom a b).Object}
    {F F' : (Canon.MultiSimplicialSpace.Hom A A').Object}
    (η : (Canon.MultiSimplicialSpace.Hom F F').Object)
    (h : mapCell₁ (faceMap X i) u.1 = cell F) (h' : mapCell₁ (faceMap X i) u'.1 = cell F')
    (hw : mapCell₂ (faceMap X i) (cell ω) = cell₃ η) :
    arrowImage ((curryMap π).app (op ⦋1⦌)) (strictArrowImage (triArrow s t) ⟨v, v', w⟩) =
      arrowImage (homSpaceArrow V (objMap ψ A) (objMap ψ A'))
        (strictArrowImage (homToMap ψ A A') ⟨F, F', η⟩) := by
  subst hv hv'
  replace hw := (congrArg (mapCell₂ (faceMap X i)) hz).trans hw
  refine (arrowImage_strictArrowImage_of_comm _ _ _ _ (triArrow_comp hπ s t) ⟨v, v', w⟩
    (q := strictHomImage (homι A A') ⟨F, F', η⟩) ?_).trans ?_
  · exact strictHom_sigma_ext _ _ (mapHom_face_cell face i hface v F h)
      (mapHom_face_cell face i hface v' F' h')
      (mapCell₂_face_cell face i hface w η hw)
  · rw [← strictArrowImage_comp, arrowImage_strictArrowImage]
    exact congrArg (fun φ => strictArrowImage φ _)
      (homToMap_comp_homSpaceArrow ψ A A').symm

/-- Strict morphisms of triangles as arrows between composition witnesses are the arrows of their
images in the space of witnesses. -/
theorem triArrow_eq (s t : (triSpace x y z).Obj) :
    triArrow s t = homToMap (triTo x y z) s t ≫ homSpaceArrow (X.compSpace x y z) _ _ :=
  (homToMap_comp_homSpaceArrow (triTo x y z) s t).symm

/-- A map out of the arrows between witnesses, applied to a strict morphism of triangles. -/
theorem objMap_homToMap_triTo {V : NUpleSimplicialSpace.{u} 1}
    (ψ : (X.compSpace x y z).curry.obj (op ⦋1⦌) ⟶ V) {s t : (triSpace x y z).Obj}
    (v : (Canon.MultiSimplicialSpace.Hom s t).Object) :
    objMap (homSpaceArrow (X.compSpace x y z) _ _ ≫ ψ) (objMap (homToMap (triTo x y z) s t) v) =
      objMap ψ (objMap (triArrow s t) v) := by
  rw [triArrow_eq]
  rfl

/-- A map out of the arrows between witnesses, applied to a strict morphism between morphisms of
triangles. -/
theorem arrowImage_homToMap_triTo {V : NUpleSimplicialSpace.{u} 1}
    (ψ : (X.compSpace x y z).curry.obj (op ⦋1⦌) ⟶ V) {s t : (triSpace x y z).Obj}
    (q : Σ a b : (Canon.MultiSimplicialSpace.Hom s t).Object,
      (Canon.MultiSimplicialSpace.Hom a b).Object) :
    arrowImage (homSpaceArrow (X.compSpace x y z) _ _ ≫ ψ)
        (strictArrowImage (homToMap (triTo x y z) s t) q) =
      arrowImage ψ (strictArrowImage (triArrow s t) q) := by
  refine (arrowImage_strictArrowImage _ _ _).trans ?_
  refine Eq.trans ?_ (arrowImage_strictArrowImage _ _ _).symm
  rw [triArrow_eq, Category.assoc]

/-- Strict morphisms of triangles with given faces, and morphisms between these with given
faces, the composite one up to a path, make composition of arrows natural along maps out of the
witnesses that are the faces on strict triangles. -/
theorem isNaturalComposite_curry_of_cells {b c d : X.Obj} {V₁ V₂ V₃ : NUpleSimplicialSpace.{u} 2}
    (h₁ : IsCompleteNFoldSegal V₁) (h₂ : IsCompleteNFoldSegal V₂) (h₃ : IsCompleteNFoldSegal V₃)
    {φ₁ : X.compSpace b c d ⟶ V₁} {φ₂ : X.compSpace b c d ⟶ V₂} {φ₃ : X.compSpace b c d ⟶ V₃}
    {ψ₁ : Canon.MultiSimplicialSpace.Hom b c ⟶ V₁} {ψ₂ : Canon.MultiSimplicialSpace.Hom c d ⟶ V₂}
    {ψ₃ : Canon.MultiSimplicialSpace.Hom b d ⟶ V₃} (e₁ : triTo b c d ≫ φ₁ = triFace₂ b c d ≫ ψ₁)
    (e₂ : triTo b c d ≫ φ₂ = triFace₀ b c d ≫ ψ₂) (e₃ : triTo b c d ≫ φ₃ = triFace₁ b c d ≫ ψ₃)
    {M M' : (Canon.MultiSimplicialSpace.Hom b c).Object}
    {N N' : (Canon.MultiSimplicialSpace.Hom c d).Object}
    {P P' : (Canon.MultiSimplicialSpace.Hom b d).Object}
    {χ₁ : Canon.MultiSimplicialSpace.Hom M M' ⟶ V₁.homSpace (objMap ψ₁ M) (objMap ψ₁ M')}
    {χ₂ : Canon.MultiSimplicialSpace.Hom N N' ⟶ V₂.homSpace (objMap ψ₂ N) (objMap ψ₂ N')}
    {χ₃ : Canon.MultiSimplicialSpace.Hom P P' ⟶ V₃.homSpace (objMap ψ₃ P) (objMap ψ₃ P')}
    (hχ₁ : χ₁ = homToMap ψ₁ M M') (hχ₂ : χ₂ = homToMap ψ₂ N N') (hχ₃ : χ₃ = homToMap ψ₃ P P')
    {ξ₁ : ∀ F F' : (Canon.MultiSimplicialSpace.Hom M M').Object,
      Canon.MultiSimplicialSpace.Hom F F' ⟶
        (V₁.homSpace (objMap ψ₁ M) (objMap ψ₁ M')).homSpace (objMap χ₁ F) (objMap χ₁ F')}
    {ξ₂ : ∀ F F' : (Canon.MultiSimplicialSpace.Hom N N').Object,
      Canon.MultiSimplicialSpace.Hom F F' ⟶
        (V₂.homSpace (objMap ψ₂ N) (objMap ψ₂ N')).homSpace (objMap χ₂ F) (objMap χ₂ F')}
    {ξ₃ : ∀ F F' : (Canon.MultiSimplicialSpace.Hom P P').Object,
      Canon.MultiSimplicialSpace.Hom F F' ⟶
        (V₃.homSpace (objMap ψ₃ P) (objMap ψ₃ P')).homSpace (objMap χ₃ F) (objMap χ₃ F')}
    (hξ₁ : ξ₁ = homToMap χ₁) (hξ₂ : ξ₂ = homToMap χ₂) (hξ₃ : ξ₃ = homToMap χ₃)
    {σ σ' : Canon.MultiSimplicialSpace.Simplices X 2}
    (hσ : Canon.MultiSimplicialSpace.IsComposite M N P σ)
    (hσ' : Canon.MultiSimplicialSpace.IsComposite M' N' P' σ') {t t' : (X.compSpace b c d).Obj}
    (ht : t = objMap (triTo b c d) (triObj σ hσ)) (ht' : t' = objMap (triTo b c d) (triObj σ' hσ'))
    {J : Type*} {S : J → J → Type*} {F : J → (Canon.MultiSimplicialSpace.Hom M M').Object}
    {G : J → (Canon.MultiSimplicialSpace.Hom N N').Object}
    {K : J → (Canon.MultiSimplicialSpace.Hom P P').Object}
    {Fm : ∀ {i j : J}, S i j → (Canon.MultiSimplicialSpace.Hom (F i) (F j)).Object}
    {Gm : ∀ {i j : J}, S i j → (Canon.MultiSimplicialSpace.Hom (G i) (G j)).Object}
    {Km : ∀ {i j : J}, S i j → (Canon.MultiSimplicialSpace.Hom (K i) (K j)).Object}
    (u : J → (Canon.MultiSimplicialSpace.Hom σ σ').Object)
    (hu : ∀ j, mapCell₁ (faceMap _ 2) (u j).1 = cell (F j) ∧
      mapCell₁ (faceMap _ 0) (u j).1 = cell (G j) ∧
      mapCell₁ (faceMap _ 1) (u j).1 = cell (K j))
    (hω : ∀ {i j : J} (s : S i j), ∃ (ω : (Canon.MultiSimplicialSpace.Hom (u i) (u j)).Object)
      (w : (Canon.MultiSimplicialSpace.Hom (K i) (K j)).Object),
      mapCell₂ (faceMap _ 2) (cell ω) = cell₃ (Fm s) ∧
        mapCell₂ (faceMap _ 0) (cell ω) = cell₃ (Gm s) ∧
        mapCell₂ (faceMap _ 1) (cell ω) = cell₃ w ∧ SSet.π₀.mk w = SSet.π₀.mk (Km s)) :
    IsNaturalComposite (homSpaceArrow (X.compSpace b c d) t t' ≫ (curryMap φ₁).app (op ⦋1⦌))
      (homSpaceArrow (X.compSpace b c d) t t' ≫ (curryMap φ₂).app (op ⦋1⦌))
      (homSpaceArrow (X.compSpace b c d) t t' ≫ (curryMap φ₃).app (op ⦋1⦌))
      (fun j => objMap (homSpaceArrow V₁ (objMap ψ₁ M) (objMap ψ₁ M')) (objMap χ₁ (F j)))
      (fun j => objMap (homSpaceArrow V₂ (objMap ψ₂ N) (objMap ψ₂ N')) (objMap χ₂ (G j)))
      (fun j => objMap (homSpaceArrow V₃ (objMap ψ₃ P) (objMap ψ₃ P')) (objMap χ₃ (K j)))
      (fun s => objMap (homSpaceMap (homSpaceArrow V₁ (objMap ψ₁ M) (objMap ψ₁ M')) _ _)
        (objMap (ξ₁ _ _) (Fm s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow V₂ (objMap ψ₂ N) (objMap ψ₂ N')) _ _)
        (objMap (ξ₂ _ _) (Gm s)))
      (fun s => objMap (homSpaceMap (homSpaceArrow V₃ (objMap ψ₃ P) (objMap ψ₃ P')) _ _)
        (objMap (ξ₃ _ _) (Km s))) := by
  subst hχ₁ hχ₂ hχ₃ hξ₁ hξ₂ hξ₃ ht ht'
  choose v hv using fun j => exists_hom_triSpace (triObj σ hσ) (triObj σ' hσ') (u j) (hu j).1
    (hu j).2.1 (hu j).2.2
  refine isNaturalComposite_of_strictArrowImage
    (homToMap (triTo b c d) (triObj σ hσ) (triObj σ' hσ')) _ _ _
    (isCompleteNFoldSegal_curry_obj h₁ ⦋1⦌) (isCompleteNFoldSegal_curry_obj h₂ ⦋1⦌)
    (isCompleteNFoldSegal_curry_obj h₃ ⦋1⦌) _ _ _ _ _ _ v
    (fun j => (objMap_homToMap_triTo _ (v j)).trans
      (objMap_triArrow (triFace₂ b c d) 2 rfl e₁ (v j) (hv j) (F j) (hu j).1))
    (fun j => (objMap_homToMap_triTo _ (v j)).trans
      (objMap_triArrow (triFace₀ b c d) 0 rfl e₂ (v j) (hv j) (G j) (hu j).2.1))
    (fun j => (objMap_homToMap_triTo _ (v j)).trans
      (objMap_triArrow (triFace₁ b c d) 1 rfl e₃ (v j) (hv j) (K j) (hu j).2.2))
    fun {i j} s => Exists.elim (hω s) fun ω ⟨w, h₂, h₀, h₁, hw⟩ =>
      Exists.elim (exists_hom₂_triSpace (v i) (v j) (hv i) (hv j) ω h₂ h₀ h₁) fun z hz =>
      ⟨z, ⟨_, (arrowImage_homToMap_triTo _ _).trans
          (arrowImage_triArrow (triFace₂ b c d) 2 rfl e₁ z (hv i) (hv j) hz (Fm s) (hu i).1
            (hu j).1 h₂), IsEquivalentObj.refl _ _⟩,
        ⟨_, (arrowImage_homToMap_triTo _ _).trans
          (arrowImage_triArrow (triFace₀ b c d) 0 rfl e₂ z (hv i) (hv j) hz (Gm s) (hu i).2.1
            (hu j).2.1 h₀), IsEquivalentObj.refl _ _⟩,
        ⟨_, (arrowImage_homToMap_triTo _ _).trans
          (arrowImage_triArrow (triFace₁ b c d) 1 rfl e₃ z (hv i) (hv j) hz w (hu i).2.2
            (hu j).2.2 h₁), isEquivalentObj_objMap _
            ((isEquivalentObj_iff_of_isCompleteNFoldSegal
              (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace h₃ _ _) _ _) _ _).2
              (congrArg (SSet.mapπ₀ ((homToMap (homToMap ψ₃ P P') (K i) (K j)).app
                (op (zeroIndex 0)))) hw))⟩⟩

end Legs

end HigherCat
