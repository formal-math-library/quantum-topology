import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.DiscreteFibres
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringReading
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat

/-!
# Strings between the objects of a complete 2-fold Segal space

The strings of length one between two objects of a complete 2-fold Segal space are its 1-morphisms,
and triangles go to composites. The part with a discrete space of objects is between the two: its
spaces of arrows and of composition witnesses are fibres of the spaces of strings, and they map to
those of the Segal space.

## Main definitions and results

* `FurtherProofs.CatC.edgeStrings`, `triangleStrings`: arrows and composition witnesses of the
  part with a discrete space of objects, as strings.
* `FurtherProofs.CatC.exists_stringReading`: strings are 1-morphisms.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace Simplicial Opposite
  FusionFieldTheory.Dualizable BraidedDualizability.BrTensModel.Universe
open FurtherTheory.FusionLoops.HigherCat.HoCatSanity (hoCat.map_isEquivalence_of_isNFoldSegal)

universe u

noncomputable section

namespace FurtherProofs.CatC

section Marks

open MonoidalCategory CartesianMonoidalCategory

variable {X : NUpleSimplicialSpace.{u} 2}

variable (X) in
/-- The simplices of length zero between objects are objects. -/
theorem exists_objects : ∃ m : (strictPart.obj X).curry.obj (op ⦋0⦌) ⟶
    (Functor.const _).obj (discrete.obj X.Obj), ∀ K l, Function.Injective ((m.app K).app l) := by
  obtain ⟨m, hm⟩ := exists_comp_eq_of_injective (g := objectsMap X)
    (fun K l => constSimplex_injective _ l) (φ := (curryMap (strictPartι.app X)).app (op ⦋0⦌))
    fun K l s => (exists_eq_constSimplex s).imp fun x hx => hx.symm
  refine ⟨m, fun K l s t h => Subtype.ext ?_⟩
  have e := fun r => ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hm K) l) r
  exact (e s).symm.trans ((congrArg (((objectsMap X).app K).app l) h).trans (e t))

/-- Products of diagrams that map injectively to constant discrete ones do so too. -/
theorem exists_pairs {J : Type*} [Category* J] {D D' : J ⥤ SSet.{u}} {I I' : Type u}
    {m : D ⟶ (Functor.const _).obj (discrete.obj I)}
    {m' : D' ⟶ (Functor.const _).obj (discrete.obj I')}
    (hm : ∀ K l, Function.Injective ((m.app K).app l))
    (hm' : ∀ K l, Function.Injective ((m'.app K).app l)) :
    ∃ m'' : D ⊗ D' ⟶ (Functor.const _).obj (discrete.obj (I × I')),
      ∀ K l, Function.Injective ((m''.app K).app l) := by
  refine ⟨{ app := fun K => { app := fun l => ↾fun s => ((m.app K).app l s.1, (m'.app K).app l s.2)
                              naturality := fun l l' θ => ?_ }
            naturality := fun K K' θ => ?_ }, fun K l s t h => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact Prod.ext (discrete_app_map (m.app K) θ s.1) (discrete_app_map (m'.app K) θ s.2)
  · refine NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun s => ?_)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality θ) l) s.1
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (m'.naturality θ) l) s.2
    exact Prod.ext h h'
  · exact Prod.ext (hm K l (congrArg Prod.fst h)) (hm' K l (congrArg Prod.snd h))

/-- An object, as an object of the part with a discrete space of objects. -/
def strictObj (x : X.Obj) : (strictPart.obj X).Obj :=
  ⟨x, fun v => ⟨x, by
    have h := map_constSimplex X (vertexIncl (zeroIndex 2) v).op (op ⦋0⦌) x
    rwa [constSimplex_zero] at h⟩⟩

theorem stringPoint_eq (x : X.Obj) :
    stringPoint X x = hoCat.mk (X := (strictPart.obj X).curry.obj (op ⦋0⦌))
      ((((strictPart.obj X).objPoint (strictObj x)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        pointVertex) := by
  refine congrArg hoCat.mk (Subtype.ext ?_)
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  simp only [constSimplex, op_unop, h, op_id]
  refine (congrArg ((X.map _).app _)
    (ConcreteCategory.congr_hom ((X.obj (op (zeroIndex 2))).map_id (op ⦋0⦌)) x)).trans ?_
  let K := op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))
  exact (congrArg (fun s : ((strictPart.obj X).obj K) _⦋0⦌ => s.1)
    (const_app_vertex (((strictPart.obj X).map (toZero K.unop).op).app (op ⦋0⦌) (strictObj x))
      pointVertex)).symm

/-- The vertices of a string, as objects. -/
theorem vertex_eq_iff {n : ℕ} (e : ((strictPart.obj X).curry.obj (op ⦋n⦌)).Obj) (i : Fin (n + 1))
    {a : X.Obj} {x : (stringColumn X).obj (op ⦋0⦌)} (hx : stringPoint X a = x) :
    (((strictPart.obj X).curry.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op).app
        (op (zeroIndex 1))).app (op ⦋0⦌) e =
      (((strictPart.obj X).objPoint (strictObj a)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        pointVertex ↔
      (stringVertex (stringColumn X) (a := ⦋n⦌) i).obj (hoCat.mk e) = x := by
  rw [← hx, stringPoint_eq]
  exact hoCat.mk_bijective.1.eq_iff.symm

end Marks

section Fibres

variable {X : NUpleSimplicialSpace.{u} 2} {n : ℕ} {D : NUpleSimplicialSpace.{u} 1} {I : Type u}
  {m : D ⟶ (Functor.const _).obj (discrete.obj I)}
  {f : (strictPart.obj X).curry.obj (op ⦋n⦌) ⟶ D} {b : (Functor.const _).obj Δ[0] ⟶ D}
  {v : Fin (n + 1) → (stringColumn X).obj (op ⦋0⦌)}
  (hm : ∀ K l, Function.Injective ((m.app K).app l))
  (hv : ∀ e : ((strictPart.obj X).curry.obj (op ⦋n⦌)).Obj,
    (f.app _).app (op ⦋0⦌) e = (b.app _).app (op ⦋0⦌) pointVertex ↔
      ∀ i : Fin (n + 1), (stringVertex (stringColumn X) (a := ⦋n⦌) i).obj (hoCat.mk e) = v i)

/-- A fibre of the space of strings, as the strings with given vertices. -/
def fibreStrings : hoCat (hoPullbackFunctor f b : NUpleSimplicialSpace.{u} 1) ⥤ Strings v :=
  ObjectProperty.lift _ (hoCat.map (hoPullbackFunctor.fst f b :
    (_ : NUpleSimplicialSpace.{u} 1) ⟶ (strictPart.obj X).curry.obj (op ⦋n⦌))) fun p =>
      (hv _).1 ((ConcreteCategory.congr_hom (NatTrans.congr_app
        ((hasConstantPaths_of_injective hm _).hoPullback_condition (f.app (op (zeroIndex 1)))
          (b.app (op (zeroIndex 1)))) (op ⦋0⦌)) p.as).trans (congrArg _ (point_obj_ext _ _)))

theorem isEquivalence_fibreStrings (hZ : IsNFoldSegal ((strictPart.obj X).curry.obj (op ⦋n⦌)))
    (hP : IsNFoldSegal (hoPullbackFunctor f b : NUpleSimplicialSpace.{u} 1)) :
    (fibreStrings hm hv).IsEquivalence := by
  obtain ⟨hfull, hfaith⟩ := full_and_faithful_hoCat_map_fst hm f b hZ.isSegalSpace_zeroSlice
    hP.isSegalSpace_zeroSlice
  refine { faithful := ⟨fun h => hfaith.map_injective (congrArg (fun g => g.hom) h)⟩,
           full := ⟨fun g => ?_⟩, essSurj := ⟨fun s => ?_⟩ }
  · obtain ⟨a, ha⟩ := hfull.map_surjective g.hom
    exact ⟨a, ObjectProperty.hom_ext _ ha⟩
  · obtain ⟨e, he⟩ := hoCat.mk_bijective.2 s.obj
    obtain ⟨p, hp⟩ := hoPullback.exists_fst_app_eq (f.app (op (zeroIndex 1)))
      (b.app (op (zeroIndex 1))) e ((hv e).2 fun i => he ▸ s.property i)
    exact ⟨hoCat.mk p, ⟨eqToIso (ObjectProperty.FullSubcategory.ext
      ((congrArg hoCat.mk hp).trans he))⟩⟩

end Fibres

section Strings

variable {X : NUpleSimplicialSpace.{u} 2} {q : (stringColumn X).obj (op ⦋0⦌) → X.Obj}
  (hq : ∀ x, stringPoint X (q x) = x)

/-- The arrows between two objects, as strings. -/
def edgeStrings (x y : (stringColumn X).obj (op ⦋0⦌)) :
    hoCat ((strictPart.obj X).homSpace (strictObj (q x)) (strictObj (q y))) ⥤ Strings ![x, y] :=
  fibreStrings (exists_pairs (exists_objects X).choose_spec
    (exists_objects X).choose_spec).choose_spec fun e => Prod.ext_iff.trans
      ((and_congr (vertex_eq_iff e 0 (hq x)) (vertex_eq_iff e 1 (hq y))).trans
        (Fin.forall_fin_two (p := fun i => (stringVertex (stringColumn X) (a := ⦋1⦌) i).obj
          (hoCat.mk e) = ![x, y] i)).symm)

/-- The composition witnesses between three objects, as strings. -/
def triangleStrings (x y z : (stringColumn X).obj (op ⦋0⦌)) :
    hoCat ((strictPart.obj X).compSpace (strictObj (q x)) (strictObj (q y)) (strictObj (q z))) ⥤
      Strings ![x, y, z] :=
  fibreStrings (exists_pairs (exists_objects X).choose_spec (exists_pairs
    (exists_objects X).choose_spec (exists_objects X).choose_spec).choose_spec).choose_spec
      fun e => Prod.ext_iff.trans
        ((and_congr (vertex_eq_iff e 0 (hq x)) (Prod.ext_iff.trans
          (and_congr (vertex_eq_iff e 1 (hq y)) (vertex_eq_iff e 2 (hq z))))).trans
            (by simp [Fin.forall_fin_succ]))

/-- The sides of composition witnesses are those of the triangles. -/
def sideIso {x y z x' y' : (stringColumn X).obj (op ⦋0⦌)} (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌)
    (h : ∀ i, ![x, y, z] (θ.toOrderHom i) = ![x', y'] i)
    {s : (strictPart.obj X).compSpace (strictObj (q x)) (strictObj (q y)) (strictObj (q z)) ⟶
      (strictPart.obj X).homSpace (strictObj (q x')) (strictObj (q y'))}
    (hs : s ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (strictPart.obj X).curry.map θ.op) :
    triangleStrings hq x y z ⋙ stringsMap θ h ≅ hoCat.map s ⋙ edgeStrings hq x' y' :=
  Functor.fullyFaithfulCancelRight (ObjectProperty.ι _) (eqToIso
    (((hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map hs).trans (hoCat.map_comp _ _))).symm))

/-- The inclusion of the arrows of the part with a discrete space of objects. -/
def strictHom (a b : X.Obj) :
    (strictPart.obj X).homSpace (strictObj a) (strictObj b) ⟶ X.homSpace a b :=
  homSpaceMap (strictPartι.app X) (strictObj a) (strictObj b)

/-- The inclusion of the composition witnesses of the part with a discrete space of objects. -/
def strictComp (a b c : X.Obj) :
    (strictPart.obj X).compSpace (strictObj a) (strictObj b) (strictObj c) ⟶ X.compSpace a b c :=
  compSpaceMap (strictPartι.app X) (strictObj a) (strictObj b) (strictObj c)

variable (hX : IsCompleteNFoldSegal X) [∀ x y, (edgeStrings hq x y).IsEquivalence]

/-- The 1-morphism of a string. -/
def stringFunctor (x y : (stringColumn X).obj (op ⦋0⦌)) :
    Strings ![x, y] ⥤ (pt hX (q x) ⟶ pt hX (q y)) :=
  (edgeStrings hq x y).inv ⋙ hoCat.map (strictHom (q x) (q y)) ⋙ arrFunctor hX (q x) (q y)

/-- The 1-morphisms of the sides of a triangle are those of a composition witness. -/
def sideFunctorIso {x y z x' y' : (stringColumn X).obj (op ⦋0⦌)}
    (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) (h : ∀ i, ![x, y, z] (θ.toOrderHom i) = ![x', y'] i)
    {s : (strictPart.obj X).compSpace (strictObj (q x)) (strictObj (q y)) (strictObj (q z)) ⟶
      (strictPart.obj X).homSpace (strictObj (q x')) (strictObj (q y'))}
    (hs : s ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (strictPart.obj X).curry.map θ.op)
    {s' : X.compSpace (q x) (q y) (q z) ⟶ X.homSpace (q x') (q y')}
    (hs' : strictComp (q x) (q y) (q z) ≫ s' = s ≫ strictHom (q x') (q y')) :
    triangleStrings hq x y z ⋙ stringsMap θ h ⋙ stringFunctor hq hX x' y' ≅
      hoCat.map (strictComp (q x) (q y) (q z)) ⋙ hoCat.map s' ⋙ arrFunctor hX (q x') (q y') :=
  Functor.isoWhiskerRight (sideIso hq θ h hs) (stringFunctor hq hX x' y') ≪≫
    Functor.isoWhiskerLeft (hoCat.map s) (Functor.isoWhiskerRight
      (edgeStrings hq x' y').asEquivalence.unitIso.symm
        (hoCat.map (strictHom (q x') (q y')) ⋙ arrFunctor hX (q x') (q y'))) ≪≫
      Functor.isoWhiskerRight (eqToIso ((hoCat.map_comp _ _).symm.trans
        ((congrArg hoCat.map hs'.symm).trans (hoCat.map_comp _ _)))) (arrFunctor hX (q x') (q y'))

end Strings

section Composites

open Bicategory

variable {B : Type*} [Bicategory B] {a b c : B} {S V W V₁ V₂ V₃ : Type*} [Category* S] [Category* V]
  [Category* W] [Category* V₁] [Category* V₂] [Category* V₃] {T : V ⥤ S} [T.IsEquivalence]
  {M : V ⥤ W} {N₁ : W ⥤ V₁} {N₂ : W ⥤ V₂} {N₃ : W ⥤ V₃}

/-- Natural composites are carried along an equivalence. -/
theorem exists_compIso_of_isEquivalence {R₁ : S ⥤ (a ⟶ b)} {R₂ : S ⥤ (b ⟶ c)} {R₃ : S ⥤ (a ⟶ c)}
    {Φ₁ : V₁ ⥤ (a ⟶ b)} {Φ₂ : V₂ ⥤ (b ⟶ c)} {Φ₃ : V₃ ⥤ (a ⟶ c)}
    (θ : ∀ w, Φ₁.obj (N₁.obj w) ≫ Φ₂.obj (N₂.obj w) ≅ Φ₃.obj (N₃.obj w))
    (hθ : ∀ {w w' : W} (u : w ⟶ w'), (Φ₁.map (N₁.map u) ▷ Φ₂.obj (N₂.obj w) ≫
      Φ₁.obj (N₁.obj w') ◁ Φ₂.map (N₂.map u)) ≫ (θ w').hom = (θ w).hom ≫ Φ₃.map (N₃.map u))
    (i₁ : T ⋙ R₁ ≅ M ⋙ N₁ ⋙ Φ₁) (i₂ : T ⋙ R₂ ≅ M ⋙ N₂ ⋙ Φ₂) (i₃ : T ⋙ R₃ ≅ M ⋙ N₃ ⋙ Φ₃) :
    ∃ e : ∀ t, R₁.obj t ≫ R₂.obj t ≅ R₃.obj t, ∀ {t t' : S} (s : t ⟶ t'),
      (R₁.map s ▷ R₂.obj t ≫ R₁.obj t' ◁ R₂.map s) ≫ (e t').hom = (e t).hom ≫ R₃.map s := by
  let comp := Functor.uncurry.obj (precomposing a b c)
  let κ : (N₁ ⋙ Φ₁).prod' (N₂ ⋙ Φ₂) ⋙ comp ≅ N₃ ⋙ Φ₃ := NatIso.ofComponents θ hθ
  let k : T ⋙ R₁.prod' R₂ ⋙ comp ≅ T ⋙ R₃ :=
    Functor.isoWhiskerRight ((prodFunctorToFunctorProd _ _ _).mapIso (i₁.prod i₂)) comp ≪≫
      Functor.isoWhiskerLeft M κ ≪≫ i₃.symm
  let e : R₁.prod' R₂ ⋙ comp ≅ R₃ :=
    Functor.isoWhiskerRight T.asEquivalence.counitIso.symm (R₁.prod' R₂ ⋙ comp) ≪≫
      Functor.isoWhiskerLeft T.inv k ≪≫ Functor.isoWhiskerRight T.asEquivalence.counitIso R₃
  exact ⟨fun t => e.app t, fun s => e.hom.naturality s⟩

/-- Functors to 1-morphisms that are the sides of composition witnesses, up to an equivalence, are
composites, naturally. -/
theorem exists_compIso_of_witness {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj} {M : V ⥤ hoCat (X.compSpace x y z)}
    {R₁ : S ⥤ (pt hX x ⟶ pt hX y)} {R₂ : S ⥤ (pt hX y ⟶ pt hX z)} {R₃ : S ⥤ (pt hX x ⟶ pt hX z)}
    (i₁ : T ⋙ R₁ ≅ M ⋙ hoCat.map (X.compFirst x y z) ⋙ arrFunctor hX x y)
    (i₂ : T ⋙ R₂ ≅ M ⋙ hoCat.map (X.compSecond x y z) ⋙ arrFunctor hX y z)
    (i₃ : T ⋙ R₃ ≅ M ⋙ hoCat.map (X.compComposite x y z) ⋙ arrFunctor hX x z) :
    ∃ e : ∀ t, R₁.obj t ≫ R₂.obj t ≅ R₃.obj t, ∀ {t t' : S} (s : t ⟶ t'),
      (R₁.map s ▷ R₂.obj t ≫ R₁.obj t' ◁ R₂.map s) ≫ (e t').hom = (e t).hom ≫ R₃.map s := by
  let Φ (x y) : hoCat (X.homSpace x y) ⥤ (pt hX x ⟶ pt hX y) := arrFunctor hX x y
  let θ (w) : (Φ x y).obj ((hoCat.map (X.compFirst x y z)).obj w) ≫
      (Φ y z).obj ((hoCat.map (X.compSecond x y z)).obj w) ≅
        (Φ x z).obj ((hoCat.map (X.compComposite x y z)).obj w) := compIso hX w.as
  exact exists_compIso_of_isEquivalence θ
    (fun u => (congrArg (· ≫ _) (horHom_eq hX _ _).symm).trans (compIso_natural hX u)) i₁ i₂ i₃

end Composites

/-- **Strings are 1-morphisms**: the strings of length one between two objects of a complete 2-fold
Segal space are its 1-morphisms, and triangles go to composites. -/
theorem exists_stringReading {X : NUpleSimplicialSpace.{u} 2} (hf : HasVertexFibrations X)
    (hX : IsCompleteNFoldSegal X) {q : (stringColumn X).obj (op ⦋0⦌) → X.Obj}
    (hq : ∀ x, stringPoint X (q x) = x) :
    Nonempty (StringReading (stringColumn X) fun x => pt hX (q x)) := by
  have hY := isNFoldSegal_strictPart hf hX.1
  have hE x y : (edgeStrings hq x y).IsEquivalence :=
    isEquivalence_fibreStrings _ _ (hY.curry_obj ⦋1⦌) (hY.homSpace _ _)
  have hT x y z : (triangleStrings hq x y z).IsEquivalence :=
    isEquivalence_fibreStrings _ _ (hY.curry_obj ⦋2⦌) (hY.compSpace _ _ _)
  have hL a b : (hoCat.map (strictHom (X := X) a b)).IsEquivalence :=
    hoCat.map_isEquivalence_of_isNFoldSegal (hY.homSpace _ _) (hX.1.homSpace _ _) _
      ((isDwyerKanEquivalence_strictPartι hf hX.1).2 _ _)
  choose e he using fun x y z => exists_compIso_of_witness (n := 0) hX
    (T := triangleStrings hq x y z) (M := hoCat.map (strictComp (q x) (q y) (q z)))
    (R₁ := firstEdge x y z ⋙ stringFunctor hq hX x y)
    (R₂ := secondEdge x y z ⋙ stringFunctor hq hX y z)
    (R₃ := longEdge x y z ⋙ stringFunctor hq hX x z)
    (sideFunctorIso hq hX _ _ (hoPullbackFunctor.map_fst _ _ _ _ _)
      (compSpaceMap_comp_compFirst _ _ _ _))
    (sideFunctorIso hq hX _ _ (hoPullbackFunctor.map_fst _ _ _ _ _)
      (compSpaceMap_comp_compSecond _ _ _ _))
    (sideFunctorIso hq hX _ _ (hoPullbackFunctor.map_fst _ _ _ _ _)
      (compSpaceMap_comp_compComposite _ _ _ _))
  exact ⟨{ functor := stringFunctor hq hX
           isEquivalence := fun x y => Functor.isEquivalence_trans (edgeStrings hq x y).inv
             (hoCat.map (strictHom (q x) (q y)) ⋙ arrFunctor hX (q x) (q y))
           compIso := fun {x y z} t => e x y z t
           natural := fun {x y z _ _} s => he x y z s }⟩

end FurtherProofs.CatC
