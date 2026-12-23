import Canon.HigherFusion.FusionTwo.Classification.Multifusion.Generators
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central

/-!
# Central functors to the standard resolution

An endomorphism of the unit of a linear Gray category `D` is one of the empty word, the unit of the
standard resolution.  Through this braided functor, a braided functor to the central endomorphisms
of `D` becomes one to the central endomorphisms of the resolution.

## Main definitions

* `HigherFusion.LinearGrayCat.endSection D i`: the functor from the endomorphisms of a unit of `D`
  to those of the empty word.
* `HigherFusion.CentralCat.resolution X`: the resolution of a linear Gray category with a central
  functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory

namespace HigherFusion.LinearGrayCat

open FurtherProofs (Cells)

variable {k : Type w} [Field k] {ι : Type}

namespace Word

variable {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

section

variable {x y z : D.Word i j} {f g h : x ⟶ y}

/-- A 2-morphism between words, as an element of the universal monoid of 2-morphisms of `D`. -/
def elt (θ : f ⟶ g) : Cells (D.hom i j) := Cells.cell (f := f.1) (g := g.1) θ

theorem ext_elt {θ η : f ⟶ g} (h : elt θ = elt η) : θ = η :=
  Cells.cell_injective (f := f.1) (g := g.1) h

theorem elt_comp (θ : f ⟶ g) (η : g ⟶ h) : elt (θ ≫ η) = elt θ * elt η :=
  Cells.cell_comp (f := f.1) (g := g.1) (h := h.1) θ η

theorem elt_eqToHom (e : f = g) : elt (eqToHom e) = 1 := by
  subst e; exact Cells.cell_id f.1

theorem elt_whiskerLeft (f : x ⟶ y) {g h : y ⟶ z} (θ : g ⟶ h) :
    elt (f ◁ θ) = Cells.left f.1 (elt θ) :=
  (Cells.left_cell f.1 (g := g.1) (h := h.1) θ).symm

theorem elt_whiskerRight (θ : f ⟶ g) (h : y ⟶ z) : elt (θ ▷ h) = Cells.right h.1 (elt θ) :=
  (Cells.right_cell h.1 (g := f.1) (h := g.1) θ).symm

end

end Word

variable (D : LinearGrayCat.{w, u} k ι)

/-- The endomorphisms of a unit as endomorphisms of the empty word. -/
def endSection (i : ι) : D.EndUnit i ⥤ D.resolution.left.EndUnit i where
  obj z := gen (x := D.resolution.left.unit i) (y := D.resolution.left.unit i) z
  map θ := θ

/-- The functor to the endomorphisms of the empty word is monoidal. -/
def endSectionCore (i : ι) : (endSection D i).CoreMonoidal where
  εIso := isoMk (Iso.refl (𝟙 (D.unit i)))
  μIso z z' := isoMk (Iso.refl (z ≫ z'))
  μIso_hom_natural_left {X Y} η z := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right {X Y} z η := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := by
    change (𝟙 (X ≫ Y) : X ≫ Y ⟶ X ≫ Y) ▷ Z ≫ 𝟙 ((X ≫ Y) ≫ Z) ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ≫ Z) ≫ 𝟙 (X ≫ Y ≫ Z)
    simp
  left_unitality X := by
    change (λ_ X).hom = 𝟙 (𝟙 (D.unit i)) ▷ X ≫ 𝟙 (𝟙 (D.unit i) ≫ X) ≫ (λ_ X).hom
    simp
  right_unitality X := by
    change (ρ_ X).hom = X ◁ 𝟙 (𝟙 (D.unit i)) ≫ 𝟙 (X ≫ 𝟙 (D.unit i)) ≫ (ρ_ X).hom
    simp

instance endSectionMonoidal (i : ι) : (endSection D i).Monoidal := (endSectionCore D i).toMonoidal

/-- The braiding of endomorphisms of the empty word is that of their values. -/
theorem Word.elt_braiding {i : ι} (z z' : D.resolution.left.EndUnit i) :
    Word.elt (x := Word.nil i) (y := Word.nil i) (f := (z ≫ z' : _)) (g := (z' ≫ z : _))
      (β_ z z').hom = Cells.crossInv D z'.1 z.1 :=
  (congrArg (Cells.mapFun ((LinearGrayCat.Functor.fn (counit D) i i)))
    (Cells.cell_braiding _ z z')).trans (Cells.mapFun_crossInv (counit D) z' z)

/-- The functor to the endomorphisms of the empty word is braided. -/
instance endSectionBraided (i : ι) : (endSection D i).Braided where
  braided X Y := by
    refine Word.ext_elt (x := Word.nil i) (y := Word.nil i) ?_
    refine (Cells.cell_comp _ _).trans (Eq.trans ?_ (Cells.cell_comp _ _).symm)
    exact (congrArg₂ (· * ·) (Cells.cell_id (X ≫ Y)) (Cells.cell_braiding D X Y)).trans
      ((one_mul _).trans ((congrArg₂ (· * ·)
        (Word.elt_braiding D ((endSection D i).obj X) ((endSection D i).obj Y))
        (Cells.cell_id (Y ≫ X))).trans (mul_one _)).symm)

instance endSection_additive (i : ι) : (endSection D i).Additive := ⟨rfl⟩

instance endSection_linear (i : ι) : (endSection D i).Linear k := ⟨fun _ _ => rfl⟩

variable {D} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (J : D.CentralFunctor E) {i j l : ι}

theorem actRight_endSection (x : D.resolution.left.hom i j) (z : D.EndUnit i) :
    ((D.resolution.left.actRight x).obj ((endSection D i).obj z)).1 = (D.actRight x.1).obj z :=
  Functor.congr_obj (Functor.actRight_comp_fn (counit D) x) ((endSection D i).obj z)

theorem actLeft_endSection (x : D.resolution.left.hom i j) (z : D.EndUnit j) :
    ((D.resolution.left.actLeft x).obj ((endSection D j).obj z)).1 = (D.actLeft x.1).obj z :=
  Functor.congr_obj (Functor.actLeft_comp_fn (counit D) x) ((endSection D j).obj z)

/-- The half-braiding past a word is that past its value. -/
def wordBraiding (e : E) (x : D.resolution.left.hom i j) :
    (D.resolution.left.actRight x).obj ((endSection D i).obj ((J.fn i).obj e)) ≅
      (D.resolution.left.actLeft x).obj ((endSection D j).obj ((J.fn j).obj e)) :=
  isoMk (eqToIso (actRight_endSection x _) ≪≫ J.halfBraiding e x.1 ≪≫
    eqToIso (actLeft_endSection x _).symm)

theorem elt_wordBraiding (e : E) (x : D.resolution.left.hom i j) :
    Word.elt (wordBraiding J e x).hom = Cells.cell (J.halfBraiding e x.1).hom :=
  (Cells.cell_comp _ _).trans <| (congrArg₂ (· * ·) (Cells.cell_eqToHom (actRight_endSection x _))
    ((Cells.cell_comp _ _).trans (congrArg (_ * ·)
      (Cells.cell_eqToHom (actLeft_endSection x _).symm)))).trans
        ((one_mul _).trans (mul_one _))

theorem elt_swapLeft {x y : D.resolution.left.hom i j} (z : D.resolution.left.EndUnit j)
    (f : x ⟶ y) :
    Word.elt (D.resolution.left.swapLeft z f).hom = Cells.crossInv D f.1 z.1 :=
  (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn (counit D) i j))
    (Cells.cell_swapLeft _ z f)).trans (Cells.mapFun_crossInv (counit D) f z)

theorem elt_swapRight {x y : D.resolution.left.hom i j} (z : D.resolution.left.EndUnit i)
    (f : x ⟶ y) :
    Word.elt (D.resolution.left.swapRight z f).hom = Cells.cross D z.1 f.1 :=
  (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn (counit D) i j))
    (Cells.cell_swapRight _ z f)).trans (Cells.mapFun_cross (counit D) z f)

theorem elt_actLeft (x : D.resolution.left.hom i j) {z z' : D.resolution.left.EndUnit j}
    (θ : z ⟶ z') :
    Word.elt ((D.resolution.left.actLeft x).map θ) = Cells.tensorLeft D x.1 (Word.elt θ) :=
  (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn (counit D) i j))
    (Cells.cell_actLeft _ x θ)).trans (Cells.mapFun_tensorLeft (counit D) x _)

theorem elt_actRight (x : D.resolution.left.hom i j) {z z' : D.resolution.left.EndUnit i}
    (θ : z ⟶ z') :
    Word.elt ((D.resolution.left.actRight x).map θ) = Cells.tensorRight D x.1 (Word.elt θ) :=
  (congrArg (Cells.mapFun (LinearGrayCat.Functor.fn (counit D) i j))
    (Cells.cell_actRight _ x θ)).trans (Cells.mapFun_tensorRight (counit D) x _)

theorem wordBraiding_natural (e : E) {x y : D.resolution.left.hom i j} (f : x ⟶ y) :
    (wordBraiding J e x).hom ▷ f ≫
        (D.resolution.left.swapLeft ((endSection D j).obj ((J.fn j).obj e)) f).hom =
      (D.resolution.left.swapRight ((endSection D i).obj ((J.fn i).obj e)) f).hom ≫
        f ◁ (wordBraiding J e y).hom := by
  refine Word.ext_elt ((Word.elt_comp _ _).trans (Eq.trans ?_ (Word.elt_comp _ _).symm))
  refine (congrArg₂ (· * ·) ((Word.elt_whiskerRight _ f).trans
    (congrArg _ (elt_wordBraiding J e x))) (elt_swapLeft _ f)).trans (Eq.trans ?_
      (congrArg₂ (· * ·) (elt_swapRight _ f) ((Word.elt_whiskerLeft f _).trans
        (congrArg _ (elt_wordBraiding J e y)))).symm)
  exact (Cells.centralCore J).half_natural e f.1

theorem wordBraiding_tensor (e : E) (x : D.resolution.left.hom i j)
    (y : D.resolution.left.hom j l) :
    (wordBraiding J e (D.resolution.left.tensor x y)).hom =
      eqToHom (D.resolution.left.actRight_tensor x y _) ≫
        ((D.resolution.left.right y).map x x).map (wordBraiding J e x).hom ≫
        eqToHom (D.resolution.left.act_middle x y _) ≫
        ((D.resolution.left.left x).map y y).map (wordBraiding J e y).hom ≫
        eqToHom (D.resolution.left.actLeft_tensor x y _).symm := by
  have key : Cells.cell (eqToHom (D.resolution.left.actRight_tensor x y _) ≫
        ((D.resolution.left.right y).map x x).map (wordBraiding J e x).hom ≫
        eqToHom (D.resolution.left.act_middle x y _) ≫
        ((D.resolution.left.left x).map y y).map (wordBraiding J e y).hom ≫
        eqToHom (D.resolution.left.actLeft_tensor x y _).symm) =
      Cells.tensorRight D.resolution.left y (Cells.cell (wordBraiding J e x).hom) *
        Cells.tensorLeft D.resolution.left x (Cells.cell (wordBraiding J e y).hom) := by
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one]
    rfl
  refine Word.ext_elt ((elt_wordBraiding J e _).trans (Eq.trans ?_
    ((congrArg (Cells.mapFun (LinearGrayCat.Functor.fn (counit D) i l)) key).trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (Cells.mapFun_tensorRight (counit D) y _)
        (Cells.mapFun_tensorLeft (counit D) x _)))).symm))
  exact ((Cells.centralCore J).half_tensor e x.1 y.1).trans (congrArg₂ (fun s t =>
    Cells.tensorRight D y.1 s * Cells.tensorLeft D x.1 t) (elt_wordBraiding J e x)
      (elt_wordBraiding J e y)).symm

theorem wordBraiding_natural_hom {e e' : E} (a : e ⟶ e') (x : D.resolution.left.hom i j) :
    (D.resolution.left.actRight x).map ((J.fn i ⋙ endSection D i).map a) ≫
        (wordBraiding J e' x).hom =
      (wordBraiding J e x).hom ≫
        (D.resolution.left.actLeft x).map ((J.fn j ⋙ endSection D j).map a) := by
  refine Word.ext_elt ((Word.elt_comp _ _).trans (Eq.trans ?_ (Word.elt_comp _ _).symm))
  refine (congrArg₂ (· * ·) (elt_actRight x _) (elt_wordBraiding J e' x)).trans (Eq.trans ?_
    (congrArg₂ (· * ·) (elt_wordBraiding J e x) (elt_actLeft x _)).symm)
  exact (Cells.centralCore J).half_hom a x.1

open MonoidalCategory in
/-- The comparison of composites for the values of a central functor. -/
theorem elt_μ (i : ι) (e e' : E) : Word.elt (x := Word.nil i) (y := Word.nil i)
    (f := ((endSection D i).obj ((J.fn i).obj e) ≫ (endSection D i).obj ((J.fn i).obj e') : _))
    (g := (endSection D i).obj ((J.fn i).obj (e ⊗ e')))
    (Functor.LaxMonoidal.μ (J.fn i ⋙ endSection D i) e e') =
      Cells.cell (Functor.LaxMonoidal.μ (J.fn i) e e') := by
  rw [Functor.LaxMonoidal.comp_μ]
  exact (Cells.cell_comp _ _).trans ((congrArg (· * _) (Cells.cell_id _)).trans (one_mul _))

open MonoidalCategory in
theorem wordBraiding_monoidal (e e' : E) (x : D.resolution.left.hom i j) :
    (D.resolution.left.actRight x).map (Functor.LaxMonoidal.μ (J.fn i ⋙ endSection D i) e e') ≫
        (wordBraiding J (e ⊗ e') x).hom =
      eqToHom (D.resolution.left.actRight_comp x _ _) ≫
        Bicategory.whiskerRight (wordBraiding J e x).hom _ ≫
        Bicategory.whiskerLeft _ (wordBraiding J e' x).hom ≫
        eqToHom (D.resolution.left.actLeft_comp x _ _).symm ≫
        (D.resolution.left.actLeft x).map
          (Functor.LaxMonoidal.μ (J.fn j ⋙ endSection D j) e e') := by
  refine Word.ext_elt ((Word.elt_comp _ _).trans ((congrArg₂ (· * ·) ((elt_actRight x _).trans
    (congrArg _ (elt_μ J i e e'))) (elt_wordBraiding J _ x)).trans (Eq.symm ?_)))
  refine (Word.elt_comp _ _).trans ((congrArg₂ (· * ·) (Word.elt_eqToHom _)
    (Word.elt_comp _ _)).trans ((one_mul _).trans ?_))
  refine (congrArg₂ (· * ·) (Word.elt_whiskerRight _ _) ((Word.elt_comp _ _).trans
    (congrArg₂ (· * ·) (Word.elt_whiskerLeft _ _) (Word.elt_comp _ _)))).trans ?_
  refine (congrArg (_ * ·) (congrArg (_ * ·) ((congrArg₂ (· * ·) (Word.elt_eqToHom _)
    ((elt_actLeft x _).trans (congrArg _ (elt_μ J j e e')))).trans (one_mul _)))).trans ?_
  exact (((Cells.centralCore J).half_mul e e' x.1).trans ((mul_assoc _ _ _).trans (congrArg₂ (· * ·)
    (congrArg₂ (fun p s => Cells.right p s) (actRight_endSection x ((J.fn i).obj e'))
      (elt_wordBraiding J e x)).symm
    (congrArg (· * _) (congrArg₂ (fun p s => Cells.left p s)
      (actLeft_endSection x ((J.fn j).obj e)) (elt_wordBraiding J e' x)).symm)))).symm

/-- A central functor to a linear Gray category, as one to its resolution. -/
def CentralFunctor.resolution : D.resolution.left.CentralFunctor E where
  fn i := J.fn i ⋙ endSection D i
  linear i := by
    obtain ⟨_, _⟩ := J.linear i
    exact ⟨inferInstance, inferInstance⟩
  halfBraiding e _ _ x := wordBraiding J e x
  natural e _ _ _ _ f := wordBraiding_natural J e f
  tensor e _ _ _ x y := wordBraiding_tensor J e x y
  natural_hom a _ _ x := wordBraiding_natural_hom J a x
  monoidal e e' _ _ x := wordBraiding_monoidal J e e' x

end HigherFusion.LinearGrayCat

/-- The resolution of a linear Gray category with a central functor. -/
abbrev HigherFusion.CentralCat.resolution {k : Type w} [Field k] {ι : Type} {E : Type u₁}
    [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    (X : CentralCat.{w, u} k ι E) : CentralCat.{w, u} k ι E where
  toGrayCat := X.toGrayCat.resolution.left
  central := X.central.resolution
