import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.CobordismGeneral.Values.Proofs.Exchange.Family

/-!
# Composition in a third direction

A composite of shapes is a shape with two maps which exhibit its values as levelwise pairs and a
third map, the composite. In a family of bisimplicial Segal spaces it gives a functor composing
the 1-morphisms and the cells of the two factors. This commutes with composition of 1-morphisms,
has units and is associative, naturally.

With the shapes the chains of objects in one direction of a higher Segal space this is the
composition in that direction, seen by the homotopy bicategories of the two last directions.  With
the shapes the labels of a target in two directions (`labelFamily`) and the pairs of two labels it
is the tensor product `DualPart.TensorObj.tensor` of the dualisable part.

## Main definitions and results

* `CobordismGeneral.Exchange.ShapePair`, `CompObj`, `CompObj.comp`
* `CompObj.shapeIso`, `CompObj.idIso`, `CompObj.interchange`
* `CompObj.unitRightIso`, `CompObj.unitLeftIso`
* `CobordismGeneral.Exchange.ShapeTriple`, `TripleObj`, `TripleObj.assocIso`
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}

/-- A shape whose values are levelwise pairs of values at two others, with a composite. -/
structure ShapePair (Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})) (A B D : K) where
  /-- The shape of pairs. -/
  shape : K
  /-- The first factor. -/
  fstMap : shape ⟶ A
  /-- The second factor. -/
  sndMap : shape ⟶ B
  /-- The composite. -/
  compMap : shape ⟶ D
  isPair : ∀ a b,
    IsWeakEquivalence (lift (((Y.map fstMap).app a).app b) (((Y.map sndMap).app a).app b))

variable (hY : IsSegalFamily Y)

/-- An object at a shape of pairs with given factors and composite. -/
structure CompObj {A B D : K} (s : ShapePair Y A B D) (a : ShapeBicat hY A) (b : ShapeBicat hY B)
    (d : ShapeBicat hY D) where
  /-- The object at the shape of pairs. -/
  pair : ShapeBicat hY s.shape
  fst_eq : (shapeMap hY s.fstMap).obj pair = a
  snd_eq : (shapeMap hY s.sndMap).obj pair = b
  comp_eq : (shapeMap hY s.compMap).obj pair = d

namespace CompObj

variable {hY} {A B D : K} {s : ShapePair Y A B D} {a a' a'' : ShapeBicat hY A}
  {b b' b'' : ShapeBicat hY B} {d d' d'' : ShapeBicat hY D}
  (w : CompObj hY s a b d) (w' : CompObj hY s a' b' d') (w'' : CompObj hY s a'' b'' d'')

/-- The two factors of a 1-morphism at a shape of pairs. -/
def pairFun : (w.pair ⟶ w'.pair) ⥤ (a ⟶ a') × (b ⟶ b') :=
  (imageHom hY s.fstMap w.fst_eq w'.fst_eq).prod' (imageHom hY s.sndMap w.snd_eq w'.snd_eq)

instance isEquivalence_pairFun : (pairFun w w').IsEquivalence := by
  obtain ⟨p, rfl, rfl, rfl⟩ := w
  obtain ⟨p', rfl, rfl, rfl⟩ := w'
  exact isEquivalence_mapFunctor_shapes hY _ _ s.isPair p p'

/-- The composite of 1-morphisms and cells between two objects of pairs. -/
def comp : (a ⟶ a') × (b ⟶ b') ⥤ (d ⟶ d') :=
  (pairFun w w').inv ⋙ imageHom hY s.compMap w.comp_eq w'.comp_eq

/-- The composite of the factors is the image along the composite. -/
def pairIso : pairFun w w' ⋙ comp w w' ≅ imageHom hY s.compMap w.comp_eq w'.comp_eq :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pairFun w w').asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _

/-- A map of shapes into pairs, read through the composite. -/
def shapeIso {k : K} {g : k ⟶ s.shape} {g₀ : k ⟶ A} {g₁ : k ⟶ B} {h : k ⟶ D}
    (e₀ : g ≫ s.fstMap = g₀) (e₁ : g ≫ s.sndMap = g₁) (e : g ≫ s.compMap = h)
    {x y : ShapeBicat hY k} (hx : (shapeMap hY g).obj x = w.pair)
    (hy : (shapeMap hY g).obj y = w'.pair)
    (hx₀ : (shapeMap hY g₀).obj x = a) (hy₀ : (shapeMap hY g₀).obj y = a')
    (hx₁ : (shapeMap hY g₁).obj x = b) (hy₁ : (shapeMap hY g₁).obj y = b')
    (hxh : (shapeMap hY h).obj x = d) (hyh : (shapeMap hY h).obj y = d') :
    (imageHom hY g₀ hx₀ hy₀).prod' (imageHom hY g₁ hx₁ hy₁) ⋙ comp w w' ≅
      imageHom hY h hxh hyh :=
  Functor.isoWhiskerRight
      (NatIso.ofComponents (F := (imageHom hY g₀ hx₀ hy₀).prod' (imageHom hY g₁ hx₁ hy₁))
        (G := imageHom hY g hx hy ⋙ pairFun w w')
        (fun f => Iso.prod
          ((imageHomComp hY e₀ hx hy w.fst_eq w'.fst_eq hx₀ hy₀).app f).symm
          ((imageHomComp hY e₁ hx hy w.snd_eq w'.snd_eq hx₁ hy₁).app f).symm)
        fun {_ _} φ => Prod.ext
          ((imageHomComp hY e₀ hx hy w.fst_eq w'.fst_eq hx₀ hy₀).inv.naturality φ)
          ((imageHomComp hY e₁ hx hy w.snd_eq w'.snd_eq hx₁ hy₁).inv.naturality φ))
      (comp w w') ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (imageHom hY g hx hy) (pairIso w w') ≪≫
    imageHomComp hY e hx hy w.comp_eq w'.comp_eq hxh hyh

/-- The composite of identities is the identity. -/
def idIso : (comp w w).obj (𝟙 a, 𝟙 b) ≅ 𝟙 d :=
  (comp w w).mapIso
      (Iso.prod (imageHomId hY s.fstMap w.fst_eq).symm (imageHomId hY s.sndMap w.snd_eq).symm) ≪≫
    (pairIso w w).app (𝟙 w.pair) ≪≫ imageHomId hY s.compMap w.comp_eq

/-- Composition of two pairs of consecutive 1-morphisms, in each factor. -/
def pairComp : ((a ⟶ a') × (b ⟶ b')) × ((a' ⟶ a'') × (b' ⟶ b'')) ⥤ (a ⟶ a'') × (b ⟶ b'') :=
  Functor.prod'
    ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙
      Bicategory.compFunctor a a' a'')
    ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙
      Bicategory.compFunctor b b' b'')

instance : ((pairFun w w').prod (pairFun w' w'')).IsEquivalence :=
  ((pairFun w w').asEquivalence.prod (pairFun w' w'').asEquivalence).isEquivalence_functor

/-- The composite commutes with composition of 1-morphisms, naturally. -/
def interchange : (comp w w').prod (comp w' w'') ⋙ Bicategory.compFunctor d d' d'' ≅
    pairComp ⋙ comp w w'' :=
  ((Functor.whiskeringLeft _ _ _).obj ((pairFun w w').prod (pairFun w' w''))).preimageIso <|
    Functor.isoWhiskerRight (NatIso.prod (pairIso w w') (pairIso w' w''))
        (Bicategory.compFunctor d d' d'') ≪≫
      (imageHomCompNat hY s.compMap w.comp_eq w'.comp_eq w''.comp_eq).symm ≪≫
      Functor.isoWhiskerLeft _ (pairIso w w'').symm ≪≫
      Functor.isoWhiskerRight
        (NatIso.ofComponents (F := Bicategory.compFunctor _ _ _ ⋙ pairFun w w'')
          (G := (pairFun w w').prod (pairFun w' w'') ⋙ pairComp)
          (fun p => Iso.prod ((imageHomCompNat hY s.fstMap w.fst_eq w'.fst_eq w''.fst_eq).app p)
            ((imageHomCompNat hY s.sndMap w.snd_eq w'.snd_eq w''.snd_eq).app p))
          fun {_ _} φ => Prod.ext
            ((imageHomCompNat hY s.fstMap w.fst_eq w'.fst_eq w''.fst_eq).hom.naturality φ)
            ((imageHomCompNat hY s.sndMap w.snd_eq w'.snd_eq w''.snd_eq).hom.naturality φ))
        (comp w w'')

/-- Two composites, composed, are the composite of the composed 1-morphisms. -/
def interchangeApp (f : a ⟶ a') (g : b ⟶ b') (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    (comp w w').obj (f, g) ≫ (comp w' w'').obj (f', g') ≅
      (comp w w'').obj (f ≫ f', g ≫ g') :=
  (interchange w w' w'').app ((f, g), (f', g'))

end CompObj

section Unit

variable {P : K}

include hY in
/-- Where the values are levelwise contractible two parallel 1-morphisms have exactly one cell
between them. -/
theorem unique_cell_of_diagonal
    (hP : ∀ a b, IsWeakEquivalence
      (lift (((Y.map (𝟙 P)).app a).app b) (((Y.map (𝟙 P)).app a).app b)))
    {x y : ShapeBicat hY P} (f f' : x ⟶ y) :
    Nonempty (f ≅ f') ∧ Subsingleton (f ⟶ f') := by
  let G := (shapeMap hY (𝟙 P)).mapFunctor x y
  let E := G.prod' G
  have : E.IsEquivalence := isEquivalence_mapFunctor_shapes hY _ _ hP x y
  have hf : G.Faithful := ⟨fun {u v a b} e => E.map_injective (Prod.ext e e)⟩
  have : G.Full := ⟨fun {u v} a =>
    let ⟨c, hc⟩ := E.map_surjective (X := u) (Y := v) ((a, a) : E.obj u ⟶ E.obj v)
    ⟨c, congrArg Prod.fst hc⟩⟩
  obtain ⟨g, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := E) (G.obj f, G.obj f')
  refine ⟨⟨(G.preimageIso ((CategoryTheory.Prod.fst _ _).mapIso j)).symm ≪≫
    G.preimageIso ((CategoryTheory.Prod.snd _ _).mapIso j)⟩, ⟨fun a b => ?_⟩⟩
  obtain ⟨c, hc⟩ := E.map_surjective (X := f) (Y := f') ((G.map a, G.map b) : E.obj f ⟶ E.obj f')
  have ha : G.map c = G.map a := congrArg Prod.fst hc
  have hb : G.map c = G.map b := congrArg Prod.snd hc
  exact (G.map_injective ha).symm.trans (G.map_injective hb)

variable {k E : K} {p : k ⟶ P} {u : P ⟶ E} {x y : ShapeBicat hY k} {e : ShapeBicat hY E}
  {o : ShapeBicat hY P}
  (hP : ∀ a b, IsWeakEquivalence
    (lift (((Y.map (𝟙 P)).app a).app b) (((Y.map (𝟙 P)).app a).app b)))
  (hx : (shapeMap hY p).obj x = o) (hy : (shapeMap hY p).obj y = o)
  (ho : (shapeMap hY u).obj o = e)

include hx ho in
/-- An object over a given one at a trivial shape goes to its degeneracy. -/
theorem obj_thin : (shapeMap hY (p ≫ u)).obj x = e :=
  (shapeMap_obj_comp hY (g := p) (g' := u) rfl x).trans
    ((congrArg (shapeMap hY u).obj hx).trans ho)

/-- Through a shape with contractible values every 1-morphism goes to the identity. -/
def thinIso : imageHom hY (p ≫ u) (obj_thin hY hx ho) (obj_thin hY hy ho) ≅
    (Functor.const (x ⟶ y)).obj (𝟙 e) :=
  (imageHomComp hY (g := p) (g' := u) rfl hx hy ho ho _ _).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents (F := imageHom hY p hx hy)
        (G := (Functor.const (x ⟶ y)).obj (𝟙 o))
        (fun _ => (unique_cell_of_diagonal hY hP _ _).1.some)
        fun _ => (unique_cell_of_diagonal hY hP _ _).2.elim _ _)
      (imageHom hY u ho ho) ≪≫
    NatIso.ofComponents (fun _ => imageHomId hY u ho) (fun _ => by simp)

namespace CompObj

variable {hY} {A P E : K} {a a' : ShapeBicat hY A} {e : ShapeBicat hY E} {o : ShapeBicat hY P}
  (hP : ∀ a b, IsWeakEquivalence
    (lift (((Y.map (𝟙 P)).app a).app b) (((Y.map (𝟙 P)).app a).app b)))

/-- Composing with identities on the right changes nothing. -/
def unitRightIso {s : ShapePair Y A E A} {j : A ⟶ s.shape} {p : A ⟶ P} {u : P ⟶ E}
    (e₀ : j ≫ s.fstMap = 𝟙 A) (e₁ : j ≫ s.sndMap = p ≫ u) (e₂ : j ≫ s.compMap = 𝟙 A)
    (w : CompObj hY s a e a) (w' : CompObj hY s a' e a')
    (hw : (shapeMap hY j).obj a = w.pair) (hw' : (shapeMap hY j).obj a' = w'.pair)
    (ha : (shapeMap hY p).obj a = o) (ha' : (shapeMap hY p).obj a' = o)
    (ho : (shapeMap hY u).obj o = e) :
    (𝟭 (a ⟶ a')).prod' ((Functor.const _).obj (𝟙 e)) ⋙ comp w w' ≅ 𝟭 (a ⟶ a') :=
  Functor.isoWhiskerRight
      (NatIso.prodPair (imageHomOfId hY a a' (shapeMap_obj_id hY a) (shapeMap_obj_id hY a')).symm
        (thinIso hY hP ha ha' ho).symm) (comp w w') ≪≫
    CompObj.shapeIso w w' e₀ e₁ e₂ hw hw' (shapeMap_obj_id hY a) (shapeMap_obj_id hY a')
      (obj_thin hY ha ho) (obj_thin hY ha' ho) (shapeMap_obj_id hY a) (shapeMap_obj_id hY a') ≪≫
    imageHomOfId hY a a' _ _

/-- Composing with identities on the left changes nothing. -/
def unitLeftIso {s : ShapePair Y E A A} {j : A ⟶ s.shape} {p : A ⟶ P} {u : P ⟶ E}
    (e₀ : j ≫ s.fstMap = p ≫ u) (e₁ : j ≫ s.sndMap = 𝟙 A) (e₂ : j ≫ s.compMap = 𝟙 A)
    (w : CompObj hY s e a a) (w' : CompObj hY s e a' a')
    (hw : (shapeMap hY j).obj a = w.pair) (hw' : (shapeMap hY j).obj a' = w'.pair)
    (ha : (shapeMap hY p).obj a = o) (ha' : (shapeMap hY p).obj a' = o)
    (ho : (shapeMap hY u).obj o = e) :
    ((Functor.const _).obj (𝟙 e)).prod' (𝟭 (a ⟶ a')) ⋙ comp w w' ≅ 𝟭 (a ⟶ a') :=
  Functor.isoWhiskerRight
      (NatIso.prodPair (thinIso hY hP ha ha' ho).symm
        (imageHomOfId hY a a' (shapeMap_obj_id hY a) (shapeMap_obj_id hY a')).symm) (comp w w') ≪≫
    CompObj.shapeIso w w' e₀ e₁ e₂ hw hw' (obj_thin hY ha ho) (obj_thin hY ha' ho)
      (shapeMap_obj_id hY a) (shapeMap_obj_id hY a') (shapeMap_obj_id hY a)
      (shapeMap_obj_id hY a') ≪≫
    imageHomOfId hY a a' _ _

end CompObj

end Unit

section Triple

variable {A B C D E T : K}

/-- A shape of three consecutive factors with the four pairs of its two bracketings. -/
structure ShapeTriple (Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w}))
    (sl : ShapePair Y A B D) (sol : ShapePair Y D C T) (sr : ShapePair Y B C E)
    (sor : ShapePair Y A E T) where
  /-- The shape of triples. -/
  shape : K
  /-- The first two factors. -/
  left : shape ⟶ sl.shape
  /-- The first two, composed, and the third. -/
  outerLeft : shape ⟶ sol.shape
  /-- The last two factors. -/
  right : shape ⟶ sr.shape
  /-- The first, and the last two composed. -/
  outerRight : shape ⟶ sor.shape
  head : left ≫ sl.fstMap = outerRight ≫ sor.fstMap
  middle : left ≫ sl.sndMap = right ≫ sr.fstMap
  last : outerLeft ≫ sol.sndMap = right ≫ sr.sndMap
  leftComp : left ≫ sl.compMap = outerLeft ≫ sol.fstMap
  rightComp : right ≫ sr.compMap = outerRight ≫ sor.sndMap
  total : outerLeft ≫ sol.compMap = outerRight ≫ sor.compMap
  isPair : ∀ a b, IsWeakEquivalence
    (lift (((Y.map (left ≫ sl.fstMap)).app a).app b) (((Y.map right).app a).app b))

variable {sl : ShapePair Y A B D} {sol : ShapePair Y D C T} {sr : ShapePair Y B C E}
  {sor : ShapePair Y A E T}

/-- An object at a shape of triples whose images are four objects of pairs. -/
structure TripleObj (τ : ShapeTriple Y sl sol sr sor) {a : ShapeBicat hY A}
    {b : ShapeBicat hY B} {c : ShapeBicat hY C} {d : ShapeBicat hY D} {e : ShapeBicat hY E}
    {t : ShapeBicat hY T} (l : CompObj hY sl a b d) (ol : CompObj hY sol d c t)
    (r : CompObj hY sr b c e) (or' : CompObj hY sor a e t) where
  /-- The object at the shape of triples. -/
  triple : ShapeBicat hY τ.shape
  left : (shapeMap hY τ.left).obj triple = l.pair
  outerLeft : (shapeMap hY τ.outerLeft).obj triple = ol.pair
  right : (shapeMap hY τ.right).obj triple = r.pair
  outerRight : (shapeMap hY τ.outerRight).obj triple = or'.pair

namespace TripleObj

variable {hY} {τ : ShapeTriple Y sl sol sr sor} {a a' : ShapeBicat hY A} {b b' : ShapeBicat hY B}
  {c c' : ShapeBicat hY C} {d d' : ShapeBicat hY D} {e e' : ShapeBicat hY E}
  {t t' : ShapeBicat hY T} {l : CompObj hY sl a b d} {ol : CompObj hY sol d c t}
  {r : CompObj hY sr b c e} {or' : CompObj hY sor a e t} {l' : CompObj hY sl a' b' d'}
  {ol' : CompObj hY sol d' c' t'} {r' : CompObj hY sr b' c' e'}
  {or'' : CompObj hY sor a' e' t'}
  (z : TripleObj hY τ l ol r or') (z' : TripleObj hY τ l' ol' r' or'')

include z in
/-- The first factor of a triple. -/
theorem head_eq : (shapeMap hY (τ.left ≫ sl.fstMap)).obj z.triple = a :=
  (shapeMap_obj_comp hY rfl z.triple).trans ((congrArg _ z.left).trans l.fst_eq)

include z in
/-- The second factor of a triple. -/
theorem middle_eq : (shapeMap hY (τ.right ≫ sr.fstMap)).obj z.triple = b :=
  (shapeMap_obj_comp hY rfl z.triple).trans ((congrArg _ z.right).trans r.fst_eq)

include z in
/-- The third factor of a triple. -/
theorem last_eq : (shapeMap hY (τ.right ≫ sr.sndMap)).obj z.triple = c :=
  (shapeMap_obj_comp hY rfl z.triple).trans ((congrArg _ z.right).trans r.snd_eq)

include z in
/-- The composite of the first two factors of a triple. -/
theorem leftComp_eq : (shapeMap hY (τ.left ≫ sl.compMap)).obj z.triple = d :=
  (shapeMap_obj_comp hY rfl z.triple).trans ((congrArg _ z.left).trans l.comp_eq)

include z in
/-- The composite of the last two factors of a triple. -/
theorem rightComp_eq : (shapeMap hY (τ.right ≫ sr.compMap)).obj z.triple = e :=
  (shapeMap_obj_comp hY rfl z.triple).trans ((congrArg _ z.right).trans r.comp_eq)

include z in
/-- The composite of the three factors of a triple. -/
theorem total_eq : (shapeMap hY (τ.outerLeft ≫ sol.compMap)).obj z.triple = t :=
  (shapeMap_obj_comp hY rfl z.triple).trans ((congrArg _ z.outerLeft).trans ol.comp_eq)

/-- The three factors of a 1-morphism at a shape of triples. -/
def tripleFun : (z.triple ⟶ z'.triple) ⥤ (a ⟶ a') × ((b ⟶ b') × (c ⟶ c')) :=
  (imageHom hY (τ.left ≫ sl.fstMap) z.head_eq z'.head_eq).prod'
    ((imageHom hY (τ.right ≫ sr.fstMap) z.middle_eq z'.middle_eq).prod'
      (imageHom hY (τ.right ≫ sr.sndMap) z.last_eq z'.last_eq))

instance : (tripleFun z z').IsEquivalence := by
  let H := imageHom hY (τ.left ≫ sl.fstMap) z.head_eq z'.head_eq
  let R := imageHom hY τ.right z.right z'.right
  have hH : (H.prod' R).IsEquivalence := by
    have hr : ∀ {x y : ShapeBicat hY τ.shape} {a a' : ShapeBicat hY A}
        {p p' : ShapeBicat hY sr.shape}
        (hx : (shapeMap hY (τ.left ≫ sl.fstMap)).obj x = a)
        (hy : (shapeMap hY (τ.left ≫ sl.fstMap)).obj y = a')
        (hp : (shapeMap hY τ.right).obj x = p) (hp' : (shapeMap hY τ.right).obj y = p'),
        ((imageHom hY (τ.left ≫ sl.fstMap) hx hy).prod'
          (imageHom hY τ.right hp hp')).IsEquivalence := by
      intro x y a a' p p' hx hy hp hp'
      subst hx hy hp hp'
      exact isEquivalence_mapFunctor_shapes hY _ _ τ.isPair x y
    exact hr _ _ _ _
  have : ((𝟭 (a ⟶ a')).prod (CompObj.pairFun r r')).IsEquivalence :=
    (CategoryTheory.Equivalence.refl.prod
      (CompObj.pairFun r r').asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_iso
    (F := H.prod' R ⋙ (𝟭 _).prod (CompObj.pairFun r r'))
    (NatIso.prodPair (Iso.refl H) (NatIso.prodPair
      (imageHomComp hY rfl z.right z'.right r.fst_eq r'.fst_eq z.middle_eq z'.middle_eq)
      (imageHomComp hY rfl z.right z'.right r.snd_eq r'.snd_eq z.last_eq z'.last_eq)))

/-- The bracketing to the left of three 1-morphisms. -/
def leftComp (l : CompObj hY sl a b d) (ol : CompObj hY sol d c t) (l' : CompObj hY sl a' b' d')
    (ol' : CompObj hY sol d' c' t') : (a ⟶ a') × ((b ⟶ b') × (c ⟶ c')) ⥤ (t ⟶ t') :=
  ((𝟭 _).prod (CategoryTheory.Prod.fst _ _) ⋙ CompObj.comp l l').prod'
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙ CompObj.comp ol ol'

/-- The bracketing to the right of three 1-morphisms. -/
def rightComp (r : CompObj hY sr b c e) (or' : CompObj hY sor a e t)
    (r' : CompObj hY sr b' c' e') (or'' : CompObj hY sor a' e' t') :
    (a ⟶ a') × ((b ⟶ b') × (c ⟶ c')) ⥤ (t ⟶ t') :=
  (CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _ ⋙ CompObj.comp r r') ⋙
    CompObj.comp or' or''

include z z' in
/-- Associativity, naturally in the three 1-morphisms. -/
def assocIso : leftComp l ol l' ol' ≅ rightComp r or' r' or'' :=
  ((Functor.whiskeringLeft _ _ _).obj (tripleFun z z')).preimageIso <|
    Functor.isoWhiskerRight (NatIso.prodPair
      (CompObj.shapeIso l l' (g := τ.left) rfl τ.middle rfl z.left z'.left z.head_eq z'.head_eq
        z.middle_eq z'.middle_eq z.leftComp_eq z'.leftComp_eq)
      (Iso.refl (imageHom hY (τ.right ≫ sr.sndMap) z.last_eq z'.last_eq))) (CompObj.comp ol ol') ≪≫
    CompObj.shapeIso ol ol' (g := τ.outerLeft) τ.leftComp.symm τ.last rfl
      z.outerLeft z'.outerLeft z.leftComp_eq z'.leftComp_eq z.last_eq z'.last_eq
      z.total_eq z'.total_eq ≪≫
    (CompObj.shapeIso or' or'' (g := τ.outerRight) τ.head.symm τ.rightComp.symm τ.total.symm
      z.outerRight z'.outerRight z.head_eq z'.head_eq z.rightComp_eq z'.rightComp_eq
      z.total_eq z'.total_eq).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.prodPair (Iso.refl (imageHom hY (τ.left ≫ sl.fstMap) z.head_eq z'.head_eq))
        (CompObj.shapeIso r r' (g := τ.right) rfl rfl rfl z.right z'.right z.middle_eq z'.middle_eq
          z.last_eq z'.last_eq z.rightComp_eq z'.rightComp_eq).symm) (CompObj.comp or' or'')

end TripleObj

end Triple

end CobordismGeneral.Exchange
