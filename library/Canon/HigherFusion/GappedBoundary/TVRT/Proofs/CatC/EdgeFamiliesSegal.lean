/-
Edges over finite pointed sets are families of edges.
-/
import Canon.HigherCat.SymmetricMonoidalSegal
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeFamilies
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeFibres
import Canon.Lemmas.HigherCat.NUplePi

/-!
# Families of edges in a symmetric monoidal 2-fold Segal space

In a symmetric monoidal 2-fold Segal space the arrows between two objects over `⟨m⟩` are families of
`m` arrows over `⟨1⟩`. So the categories of its strings have families of edges.

## Main results

* `FurtherProofs.CatC.isEquivalence_pi'_homCat_map`: the arrows over `⟨m⟩`.
* `FurtherProofs.CatC.hasEdgeFamilies_stringCats`: the categories of strings.
-/

open CategoryTheory Limits HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.CatC

variable {L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The strings over a map of finite pointed sets. -/
theorem stringRows_map_one {m k : SegalGamma} (g : m ⟶ k) (a : SimplexCategoryᵒᵖ) :
    (stringRows L).map ((g, 𝟙 a) : (m, a) ⟶ (k, a)) =
      (curryMap (strictPart.map (L.map g))).app a :=
  (congrArg (_ ≫ ·) ((strictPart.obj (L.obj k)).curry.map_id a)).trans (Category.comp_id _)

/-- The image of an object along a map. -/
theorem push_comp_eval {F : SegalGamma ⥤ Cat.{0, 0}} {m k : SegalGamma} (g : m ⟶ k) :
    Images.push g ⋙ Images.eval F k = Images.eval F m ⋙ (F.map g).toFunctor := by
  have e : g ≫ 𝟙 k = 𝟙 m ≫ g := (Category.comp_id g).trans (Category.id_comp g).symm
  have h {x y : Images F m} (f : x ⟶ y) {r r' : m ⟶ k} (h : r = r') : HEq (f.val r) (f.val r') := by
    subst h
    rfl
  exact Functor.hext (fun x => (congrArg x.val e).trans (x.map_val (𝟙 m) g).symm)
    fun x y f => (h f e).trans (f.map_val (𝟙 m) g).symm

variable (L) in
/-- A string without its images. -/
noncomputable def evalString (l : ℕ) (m : SegalGamma) :
    Simplices (stringCats L) l m ⥤ StringCat (strictPart.obj (L.obj m)) l :=
  Images.eval _ m

instance (l : ℕ) (m : SegalGamma) : (evalString L l m).Full :=
  inferInstanceAs (Images.eval _ m).Full

instance (l : ℕ) (m : SegalGamma) : (evalString L l m).Faithful :=
  inferInstanceAs (Images.eval _ m).Faithful

/-- The images of strings. -/
theorem push_comp_evalString {m k : SegalGamma} (g : m ⟶ k) (l : ℕ) :
    Images.push g ⋙ evalString L l k =
      evalString L l m ⋙ StringCat.map (strictPart.map (L.map g)) l :=
  (push_comp_eval g).trans
    (congrArg (evalString L l m ⋙ hoCat.map ·) (stringRows_map_one g (op ⦋l⦌)))

/-- The vertices of a string. -/
theorem evalString_vertex_obj {m : SegalGamma} (i : Fin 2) (g : Simplices (stringCats L) 1 m) :
    ((evalString L 0 m).obj ((vertex i).obj g)).as = objMap ((strictPart.obj (L.obj m)).curry.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) ((evalString L 1 m).obj g).as :=
  congrArg (fun t => objMap t ((evalString L 1 m).obj g).as) (stringRows_map_id m _)

/-- The ends of an edge over the image of an object. -/
theorem objMap_evalString_eq_objZero {m k : SegalGamma} {g : m ⟶ k} {i : Fin 2}
    {x : Simplices (stringCats L) 0 m} {x' : (strictPart.obj (L.obj m)).Obj}
    (hx : (strictPart.obj (L.obj m)).objZero x' = ((evalString L 0 m).obj x).as)
    {f : Simplices (stringCats L) 1 k} (h : (vertex i).obj f = (Images.push g).obj x) :
    objMap ((strictPart.obj (L.obj k)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
      ((evalString L 1 k).obj f).as = (strictPart.obj (L.obj k)).objZero
        (objMap (strictPart.map (L.map g)) x') := by
  rw [← evalString_vertex_obj, h]
  refine (congrArg Quotient.as (Functor.congr_obj (push_comp_evalString g 0) x)).trans ?_
  exact (congrArg (objMap _) hx.symm).trans (zeroSliceHom_objZero (strictPart.map (L.map g)) x')

/-- The image of an edge given by an arrow. -/
theorem nonempty_push_iso {m k : SegalGamma} (r : m ⟶ k) {x y : (strictPart.obj (L.obj m)).Obj}
    {a : HomCat _ x y} {g : Simplices (stringCats L) 1 m}
    (hg : (evalString L 1 m).obj g = (HomCat.toStringCat x y).obj a)
    {b : HomCat _ (objMap (strictPart.map (L.map r)) x) (objMap (strictPart.map (L.map r)) y)}
    {f : Simplices (stringCats L) 1 k}
    (hf : (evalString L 1 k).obj f = (HomCat.toStringCat _ _).obj b)
    (e : (HomCat.map (strictPart.map (L.map r)) x y).obj a ≅ b) :
    Nonempty ((Images.push r).obj g ≅ f) := by
  have h₁ := Functor.congr_obj (push_comp_evalString r 1) g
  have h₂ := Functor.congr_obj (HomCat.map_comp_toStringCat (strictPart.map (L.map r)) x y) a
  rw [Functor.comp_obj, Functor.comp_obj] at h₁ h₂
  rw [hg, ← h₂] at h₁
  exact ⟨(evalString L 1 k).preimageIso
    (eqToIso h₁ ≪≫ (HomCat.toStringCat _ _).mapIso e ≪≫ eqToIso hf.symm)⟩

variable (hL : IsSymmetricMonoidalSegal L)

include hL

/-- The arrows between two objects over `⟨m⟩` are families of such over `⟨1⟩`. -/
theorem isEquivalence_pi'_homCat_map {m : ℕ} (x y : (L.obj m).Obj) :
    (Functor.pi' fun j => HomCat.map (L.map (SegalGamma.segalMorphism m j)) x y).IsEquivalence := by
  let φ := fun j => L.map (SegalGamma.segalMorphism m j)
  have kL := fun m K => (hL.1 m).kanComplex_level K
  have kP := kanComplex_pi_obj (fun _ : Fin m => L.obj (1 : ℕ)) fun _ => kL _
  have hσ (j) : Pi.lift φ ≫ Pi.π _ j = φ j := Pi.lift_π _ _
  have e (x : (L.obj m).Obj) (j) : objMap (Pi.π _ j) (objMap (Pi.lift φ) x) = objMap (φ j) x :=
    congrArg (objMap · x) (hσ j)
  have hπ (K) : IsWeakEquivalence (Pi.lift fun j : Fin m =>
      (Pi.π (fun _ : Fin m => L.obj (1 : ℕ)) j).app K) := by
    have h : Pi.lift (Pi.π fun _ : Fin m => L.obj (1 : ℕ)) = 𝟙 _ :=
      Limits.Pi.hom_ext _ _ fun j => (Pi.lift_π _ j).trans (Category.id_comp _).symm
    exact (isWeakEquivalence_pi_lift_app_iff _ _ K).1 (h ▸ isWeakEquivalence_id _)
  have key (j) : homSpaceMap (φ j) x y = homSpaceMap (Pi.lift φ) x y ≫
      homSpaceMapOfEq (Pi.π _ j) (e x j) (e y j) :=
    (homSpaceMapOfEq_congr (hσ j).symm rfl rfl (e x j) (e y j)).trans
      (homSpaceMapOfEq_comp _ _ rfl rfl (e x j) (e y j) _ _)
  refine (congrArg (fun V => (Functor.pi' V).IsEquivalence)
    (funext fun j => congrArg hoCat.map (key j))).mpr ?_
  exact isEquivalence_pi'_hoCat_map ((hL.2 m).2 x y) _ (kanComplex_homSpace_obj kP _ _)
    (fun j => kanComplex_homSpace_obj (kL _) _ _)
    (isWeakEquivalence_pi_lift_homSpaceMapOfEq_app _ _ _ kP (fun _ => kL _) hπ)
    (isSegalSpace_zeroSlice_of_isNFoldSegal ((hL.1 _).homSpace _ _))
    fun j => isSegalSpace_zeroSlice_of_isNFoldSegal ((hL.1 _).homSpace _ _)

variable (hf : ∀ m, HasVertexFibrations (L.obj m))

include hf

/-- The arrows between two objects of the part with a discrete space of objects over `⟨m⟩` are
families of such over `⟨1⟩`. -/
theorem isEquivalence_pi'_homCat_map_strictPart {m : ℕ} (x y : (strictPart.obj (L.obj m)).Obj) :
    (Functor.pi' fun j => HomCat.map
      (strictPart.map (L.map (SegalGamma.segalMorphism m j))) x y).IsEquivalence := by
  have hι (m) (x y) : (HomCat.map (strictPartι.app (L.obj m)) x y).IsEquivalence :=
    isEquivalence_hoCat_map ((isDwyerKanEquivalence_strictPartι (hf m) (hL.1 m)).2 x y)
      (isSegalSpace_zeroSlice_of_isNFoldSegal
        ((isNFoldSegal_strictPart (hf m) (hL.1 m)).homSpace _ _))
      (isSegalSpace_zeroSlice_of_isNFoldSegal ((hL.1 _).homSpace _ _))
  refine isEquivalence_pi'_of_comp_eq (fun j => ?_) (hι m x y) (fun j => hι (1 : ℕ) _ _)
    (isEquivalence_pi'_homCat_map hL x.1 y.1)
  refine (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map ?_).trans (hoCat.map_comp _ _))
  exact (homSpaceMap_comp _ _ _ _).symm.trans
    (homSpaceMap_comp (strictPartι.app (L.obj m)) (L.map (SegalGamma.segalMorphism m j)) x y)

/-- The maps of edges over `⟨m⟩` with equal ends are families of such over `⟨1⟩`. -/
theorem bijective_stringCat_map {m : ℕ} {p p' : StringCat (strictPart.obj (L.obj m)) 1}
    (h : objMap (strictPart.obj (L.obj m)).ends p.as =
      objMap (strictPart.obj (L.obj m)).ends p'.as) :
    Function.Bijective fun (v : p ⟶ p') j => (StringCat.map
      (strictPart.map (L.map (SegalGamma.segalMorphism m j))) 1).map v := by
  obtain ⟨x, hx⟩ := objZero_surjective (strictPart.obj (L.obj m))
    (objMap (strictPart.obj (L.obj m)).ends p.as).1
  obtain ⟨y, hy⟩ := objZero_surjective (strictPart.obj (L.obj m))
    (objMap (strictPart.obj (L.obj m)).ends p.as).2
  have he : objMap (strictPart.obj (L.obj m)).ends p.as = (_, _) := Prod.ext hx.symm hy.symm
  obtain ⟨a, rfl⟩ := HomCat.exists_toStringCat_obj_eq he
  obtain ⟨a', rfl⟩ := HomCat.exists_toStringCat_obj_eq (h.symm.trans he)
  have hε := fun m => HomCat.full_and_faithful_toStringCat (hf m) (hL.1 m)
  have := isEquivalence_pi'_homCat_map_strictPart hL hf x y
  have hV := (Functor.FullyFaithful.ofFullyFaithful (Functor.pi' fun j => HomCat.map
    (strictPart.map (L.map (SegalGamma.segalMorphism m j))) x y)).map_bijective a a'
  exact (bijective_map_iff (P := fun j => HomCat.map
    (strictPart.map (L.map (SegalGamma.segalMorphism m j))) x y)
      (fun j => HomCat.map_comp_toStringCat _ x y) (hε m x y) (fun j => hε (1 : ℕ) _ _) _ _).1 hV

/-- The categories of strings of a symmetric monoidal 2-fold Segal space have families of edges. -/
theorem hasEdgeFamilies_stringCats : HasEdgeFamilies (stringCats L) where
  exists_edge {m} x y f h₀ h₁ := by
    obtain ⟨x', hx⟩ := objZero_surjective (strictPart.obj (L.obj m)) ((evalString L 0 m).obj x).as
    obtain ⟨y', hy⟩ := objZero_surjective (strictPart.obj (L.obj m)) ((evalString L 0 m).obj y).as
    choose b hb using fun j => HomCat.exists_toStringCat_obj_eq
      (S := strictPart.obj (L.obj (1 : ℕ))) (p := (evalString L 1 (1 : ℕ)).obj (f j))
      (Prod.ext (objMap_evalString_eq_objZero hx (h₀ j)) (objMap_evalString_eq_objZero hy (h₁ j)))
    have := isEquivalence_pi'_homCat_map_strictPart hL hf x' y'
    let V := Functor.pi' fun j => HomCat.map
      (strictPart.map (L.map (SegalGamma.segalMorphism m j))) x' y'
    obtain ⟨g, hg⟩ := Images.eval_surjective (F := (Functor.curry.obj (stringCats L)).flip.obj
      (op ⦋1⦌)) ((HomCat.toStringCat x' y').obj (V.objPreimage b))
    have hg' := (congrArg (fun p : StringCat (strictPart.obj (L.obj m)) 1 => objMap (ends _) p.as)
      hg).trans (objMap_ends_objMap_homToEdges (V.objPreimage b).as)
    refine ⟨g, Images.eval_injective (congrArg hoCat.mk ?_),
      Images.eval_injective (congrArg hoCat.mk ?_), fun j =>
        nonempty_push_iso _ hg (hb j).symm (Pi.isoApp (V.objObjPreimageIso _) j)⟩
    · exact (evalString_vertex_obj 0 g).trans ((congrArg Prod.fst hg').trans hx)
    · exact (evalString_vertex_obj 1 g).trans ((congrArg Prod.snd hg').trans hy)
  existsUnique_hom {m g g'} h₀ h₁ u := by
    have e {i : Fin 2} (h : (vertex i).obj g = (vertex i).obj g') :=
      (evalString_vertex_obj i g).symm.trans (h ▸ evalString_vertex_obj i g')
    have h := (bijective_map_iff (fun j => push_comp_evalString (SegalGamma.segalMorphism m j) 1)
      ⟨inferInstance, inferInstance⟩ (fun _ => ⟨inferInstance, inferInstance⟩) g g').2
        (bijective_stringCat_map hL hf (Prod.ext (e h₀) (e h₁)))
    simpa only [funext_iff] using h.existsUnique u

end FurtherProofs.CatC
