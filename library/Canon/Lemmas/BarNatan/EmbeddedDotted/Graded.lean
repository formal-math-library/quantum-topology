/-
Embedded and abstract dotted cobordisms of degree zero are the same, over any ring.
-/
import Canon.BarNatan.DottedShifted
import Canon.Lemmas.BarNatan.EmbeddedDotted.Equivalence
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DegreeRecord

/-!
# Embedded and abstract dotted cobordisms of degree zero

A surface with dots in the cylinder over the disc has a degree, made from its Euler characteristic
and the number of its dots.  The curves in the disc with degree shifts and the combinations of
surfaces of degree zero between them form the graded form of the category of embedded dotted
cobordisms.  Forgetting the embedding is an equivalence from it to the category `ShiftedDotted R k`
of abstract dotted cobordisms of degree zero.

## Main definitions

* `BarNatan.EmbeddedShiftedDotted R P`: the curves with degree shifts.

## Main results

* `BarNatan.EmbeddedShiftedDotted.exists_isEquivalence`: the equivalence.
-/

open CategoryTheory Set Function ComparisonTheorems.WehrliEmbedded FurtherNotions

noncomputable section

namespace BarNatan

variable (R : Type) [CommRing R] {P : Set ℂ}

namespace EmbeddedCob3Dotl

/-- The combinations of surfaces with dots each of which has degree zero between the curves `X` and
`Y` with degree shifts. -/
def shiftedHom (X Y : FormalShift (EmbeddedCob3Dotl R P)) : Submodule R (X.obj ⟶ Y.obj) :=
  Submodule.span R {f | ∃ S : DecoratedCobordism P X.obj.curve.1 Y.obj.curve.1,
    S.degree X.shift Y.shift = 0 ∧ f = homMk S}

variable {R} in
theorem id_mem_shiftedHom (X : FormalShift (EmbeddedCob3Dotl R P)) : 𝟙 X.obj ∈ shiftedHom R X X :=
  Submodule.subset_span
    ⟨_, DecoratedCobordism.degree_id X.obj.curve.2 X.shift, (homMk_id X.obj).symm⟩

variable {R} in
theorem comp_mem_shiftedHom {X Y Z : FormalShift (EmbeddedCob3Dotl R P)} {f : X.obj ⟶ Y.obj}
    {g : Y.obj ⟶ Z.obj} (hf : f ∈ shiftedHom R X Y) (hg : g ∈ shiftedHom R Y Z) :
    f ≫ g ∈ shiftedHom R X Z := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hg
      refine Submodule.subset_span ⟨S.comp T, ?_, homMk_comp S T⟩
      rw [S.degree_comp T X.shift Y.shift Z.shift, hS, hT, add_zero]
    | zero => simp
    | add g h _ _ hg hh => simpa only [Preadditive.comp_add] using add_mem hg hh
    | smul c g _ hg => simpa only [Linear.comp_smul] using Submodule.smul_mem _ c hg
  | zero => simp
  | add f h _ _ hf hh => simpa only [Preadditive.add_comp] using add_mem hf hh
  | smul c f _ hf => simpa only [Linear.smul_comp] using Submodule.smul_mem _ c hf

/-- The morphisms of degree zero between curves with degree shifts. -/
def degreeZero (P : Set ℂ) : MorphismProperty (FormalShift (EmbeddedCob3Dotl R P)) :=
  fun X Y f => f ∈ shiftedHom R X Y

instance degreeZero_isMultiplicative : (degreeZero R P).IsMultiplicative where
  id_mem := id_mem_shiftedHom
  comp_mem _ _ := comp_mem_shiftedHom

end EmbeddedCob3Dotl

/-- **Embedded dotted cobordisms of degree zero**: the objects are the curves in the disc with
boundary points `P`, each with an integer, its degree shift.  The morphisms from `O{m}` to `O'{m'}`
are the combinations over `R` of surfaces `S` with dots, modulo isotopies and the local relations of
`EmbeddedCob3Dotl R P`, with `χ(S) - |P| / 2 - 2 d(S) = m - m'`, where `d(S)` is the number of
dots. -/
def EmbeddedShiftedDotted (P : Set ℂ) : Type := WideSubcategory (EmbeddedCob3Dotl.degreeZero R P)
deriving Category

namespace EmbeddedShiftedDotted

/-- The morphisms from `O{m}` to `O'{m'}` are combinations of surfaces from `O` to `O'`. -/
def homEquiv (X Y : EmbeddedShiftedDotted R P) :
    (X ⟶ Y) ≃ EmbeddedCob3Dotl.shiftedHom R X.obj Y.obj where
  toFun f := ⟨f.hom, f.property⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPreadditive : Preadditive (EmbeddedShiftedDotted R P) where
  homGroup X Y := (homEquiv R X Y).addCommGroup
  add_comp _ _ _ f f' g :=
    WideSubcategory.hom_ext _ (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' :=
    WideSubcategory.hom_ext _ (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

instance instLinear : Linear R (EmbeddedShiftedDotted R P) where
  homModule X Y := (homEquiv R X Y).module R
  smul_comp _ _ _ r f g :=
    WideSubcategory.hom_ext _ (Linear.smul_comp (C := EmbeddedCob3Dotl R P) _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g :=
    WideSubcategory.hom_ext _ (Linear.comp_smul (C := EmbeddedCob3Dotl R P) _ _ _ f.hom r g.hom)

/-- The functor that forgets the degree shifts. -/
def forget (P : Set ℂ) : EmbeddedShiftedDotted R P ⥤ EmbeddedCob3Dotl R P where
  obj X := X.obj.obj
  map f := f.hom

end EmbeddedShiftedDotted

namespace EmbeddedCob3Dotl

variable {R} {k : ℕ} {p : Fin k → ℂ} {F : EmbeddedCob3Dotl R (range p) ⥤ Cob3Dotl R k}

/-- A functor that forgets the embedding keeps the degree. -/
theorem ForgetsEmbedding.exists_deg_eq (hF : ForgetsEmbedding p F) (hp : Injective p)
    {O O' : EmbeddedCob3Dotl R (range p)} (S : DecoratedCobordism (range p) O.curve.1 O'.curve.1) :
    ∃ C : DottedCobordism (Cob3Dotl.smoothing R (F.obj O)) (Cob3Dotl.smoothing R (F.obj O')),
      (C.deg : ℚ) = S.eulerMeasure - 2 * S.dots.ncard ∧ F.map (homMk S) = Cob3Dotl.homMk R C := by
  obtain ⟨γ, hγ, h⟩ := hF
  obtain ⟨C, hC, e⟩ := h O O' S
  exact ⟨C, hC.deg_eq_eulerMeasure hp (hγ O) (hγ O'), e⟩

/-- It takes morphisms of degree zero to morphisms of degree zero. -/
theorem ForgetsEmbedding.map_mem (hF : ForgetsEmbedding p F) [F.Additive] [F.Linear R]
    (hp : Injective p) {X Y : FormalShift (EmbeddedCob3Dotl R (range p))} {f : X.obj ⟶ Y.obj}
    (hf : f ∈ shiftedHom R X Y) :
    F.map f ∈ Cob3Dotl.homogeneous R (Cob3Dotl.smoothing R (F.obj X.obj))
      (Cob3Dotl.smoothing R (F.obj Y.obj)) (X.shift - Y.shift) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    obtain ⟨C, hC, e⟩ := hF.exists_deg_eq hp S
    refine Submodule.subset_span ⟨C, ?_, e⟩
    have : (C.deg : ℚ) = ((X.shift - Y.shift : ℤ) : ℚ) := by
      rw [hC]
      unfold DecoratedCobordism.degree at hS
      push_cast
      linarith
    exact_mod_cast this
  | zero => rw [F.map_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [F.map_add]; exact add_mem hf hg
  | smul c f _ hf => rw [F.map_smul]; exact Submodule.smul_mem _ c hf

/-- Every morphism is a sum of morphisms of the various degrees. -/
theorem ForgetsEmbedding.iSup_shiftedHom (hF : ForgetsEmbedding p F) (hp : Injective p)
    (O : EmbeddedCob3Dotl R (range p)) (Y : FormalShift (EmbeddedCob3Dotl R (range p))) :
    ⨆ m : ℤ, shiftedHom R ⟨O, m⟩ Y = (⊤ : Submodule R (O ⟶ Y.obj)) := by
  refine top_unique fun f _ => Submodule.span_le.2 ?_ (mem_span_homMk f)
  rintro _ ⟨S, rfl⟩
  obtain ⟨C, hC, -⟩ := hF.exists_deg_eq hp S
  refine Submodule.mem_iSup_of_mem (C.deg + Y.shift) (Submodule.subset_span ⟨S, ?_, rfl⟩)
  unfold DecoratedCobordism.degree
  push_cast
  rw [hC]
  ring

/-- The restriction of a functor that forgets the embedding to the morphisms of degree zero. -/
def ForgetsEmbedding.restrict (hF : ForgetsEmbedding p F) [F.Additive] [F.Linear R]
    (hp : Injective p) : EmbeddedShiftedDotted R (range p) ⥤ ShiftedDotted R k where
  obj X := ⟨⟨F.obj X.obj.obj, X.obj.shift⟩⟩
  map f := ⟨F.map f.hom, hF.map_mem hp f.property⟩
  map_id X := WideSubcategory.hom_ext _ (F.map_id X.obj.obj)
  map_comp f g := WideSubcategory.hom_ext _ (F.map_comp f.hom g.hom)

end EmbeddedCob3Dotl

open EmbeddedCob3Dotl

/-- **Embedded and abstract dotted cobordisms of degree zero are the same.**  Let the points
`exp (i θ j)`, for `j` in `Fin k`, be distinct points of the unit circle, numbered counterclockwise.
The functor `F` that forgets the embedding of dotted cobordisms restricts to an equivalence `G`,
linear over `R`, between the curves with degree shifts and combinations of embedded surfaces of
degree zero and the category `ShiftedDotted R k`. -/
theorem EmbeddedShiftedDotted.exists_isEquivalence {k : ℕ} {θ : Fin k → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ (F : EmbeddedCob3Dotl R (range fun j => Complex.exp (θ j * Complex.I)) ⥤ Cob3Dotl R k)
      (G : EmbeddedShiftedDotted R (range fun j => Complex.exp (θ j * Complex.I)) ⥤
        ShiftedDotted R k),
      ForgetsEmbedding (fun j => Complex.exp (θ j * Complex.I)) F ∧ F.IsEquivalence ∧
        G ⋙ ShiftedDotted.forget R k = forget R _ ⋙ F ∧ (∀ X, (G.obj X).obj.shift = X.obj.shift) ∧
        G.Additive ∧ G.Linear R ∧ G.IsEquivalence := by
  obtain ⟨hp, hinj, hside⟩ := injective_exp_angles hθ hθ'
  obtain ⟨F, hF, hA, hL, hE⟩ := exists_forgetsEmbedding_isEquivalence R hθ hθ'
  let G := hF.restrict hinj
  have hfaith : G.Faithful := ⟨fun e => WideSubcategory.hom_ext _ (F.map_injective
    (congrArg InducedWideCategory.Hom.hom e))⟩
  have hfull : G.Full := ⟨fun {X Y} g => by
    have hi : iSupIndep (Cob3Dotl.homogeneous R (Cob3Dotl.smoothing R (F.obj X.obj.obj))
        (Cob3Dotl.smoothing R (F.obj Y.obj.obj))) :=
      (funext (Cob3Dotl.homogeneous_eq_homDeg (R := R) _ _)).symm ▸ Cob3Dotl.iSupIndep_homDeg R _ _
    obtain ⟨f, hf, e⟩ := (map_eq_of_iSupIndep (hF.iSup_shiftedHom hinj X.obj.obj Y.obj)
      (hi.comp (sub_left_injective (b := Y.obj.shift))) (f := F.mapLinearMap R) F.map_surjective
      (fun m f hf => hF.map_mem hinj (X := ⟨X.obj.obj, m⟩) (Y := Y.obj) hf) X.obj.shift).ge
        g.property
    exact ⟨⟨f, hf⟩, WideSubcategory.hom_ext _ e⟩⟩
  have hess : G.EssSurj := ⟨fun Y => by
    obtain ⟨T, hT, hTX⟩ := exists_isSmoothing_nonempty_iso hp hinj hside
      (Cob3Dotl.smoothing R Y.obj.obj)
    obtain ⟨γ, hγ, -⟩ := hF
    let O : EmbeddedCob3Dotl R (range fun j => Complex.exp (θ j * Complex.I)) :=
      ⟨Free.of R ⟨T, hT⟩⟩
    obtain ⟨a⟩ := hTX _ _ (hγ O)
    exact ⟨⟨⟨O, Y.obj.shift⟩⟩, ⟨ShiftedDotted.isoOfIso R a rfl⟩⟩⟩
  exact ⟨F, G, hF, hE, rfl, fun _ => rfl, ⟨WideSubcategory.hom_ext _ F.map_add⟩,
    ⟨fun f r => WideSubcategory.hom_ext _ (F.map_smul r f.hom)⟩, { }⟩

end BarNatan
