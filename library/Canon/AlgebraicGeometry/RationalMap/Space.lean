import Canon.AlgebraicGeometry.RanSpace.Unital
import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry.Prestack

open AffineScheme

variable {X B : Scheme.{u}} (p : X ⟶ B) (Y : Over B)
  (A : ∀ S : AffineOver B, (pullback S.hom p).Opens → Prop)

/-- The point of `S' ×_B X` over a point `s` of `S'` and a point `x` of `S ×_B X` with the
same image in `S`, for `g : S' ⟶ S` over `B` (the base change `S' ×_B X → S ×_B X` is surjective
onto the fibre).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§4.3.12, unnumbered (p. 157).
Catalogue: rt-def-space-rational-maps, rt-def-naive-prestack-rational-maps-maps-rat. -/
def baseChangePoint {S S' : AffineOver B} (g : S' ⟶ S) (s : forgetToScheme.obj S'.left)
    (x : ↥(pullback S.hom p)) (hx : pullback.fst S.hom p x = forgetToScheme.map g.left s) :
    {z : ↥(pullback S'.hom p) // pullback.fst S'.hom p z = s ∧ ranBaseChange p g z = x} :=
  have cond : pullback.fst (forgetToScheme.map g.left) (pullback.fst S.hom p) ≫ S'.hom =
      (pullback.snd _ _ ≫ pullback.snd S.hom p) ≫ p :=
    (congrArg (_ ≫ ·) (CostructuredArrow.w g)).symm.trans ((pullback.condition_assoc _).trans
      ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))
  have e : pullback.lift _ _ cond ≫ ranBaseChange p g = pullback.snd _ _ := by
    have e1 : ranBaseChange p g ≫ pullback.fst S.hom p =
        pullback.fst S'.hom p ≫ forgetToScheme.map g.left := pullback.lift_fst _ _ _
    have e2 : ranBaseChange p g ≫ pullback.snd S.hom p = pullback.snd S'.hom p :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    apply pullback.hom_ext
    · rw [Category.assoc, e1, pullback.lift_fst_assoc, pullback.condition]
    · rw [Category.assoc, e2, pullback.lift_snd]
  have hz := (Scheme.Pullback.exists_preimage_pullback s x hx.symm).choose_spec
  ⟨pullback.lift _ _ cond (Scheme.Pullback.exists_preimage_pullback s x hx.symm).choose,
    by rw [← Scheme.Hom.comp_apply, pullback.lift_fst, hz.1],
    by rw [← Scheme.Hom.comp_apply, e, hz.2]⟩

/-- A representative `(U, f)` of a germ at `S`: an `A`-admissible open `U ⊆ S ×_B X` and
`f : U → Y` over `B`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§4.3.12, unnumbered (p. 157).
Catalogue: rt-def-space-rational-maps, rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev RationalMapRep (S : AffineOver B) : Type u :=
  Σ U : {U : (pullback S.hom p).Opens // A S U},
    {f : U.1.toScheme ⟶ Y.left // f ≫ Y.hom = U.1.ι ≫ pullback.fst S.hom p ≫ S.hom}

variable {p Y A} in
/-- The pullback `((g ×_B id)⁻¹ U, f ∘ (g ×_B id))` of a representative along `g : S' ⟶ S`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§4.3.12, unnumbered (p. 157).
Catalogue: rt-def-space-rational-maps, rt-def-naive-prestack-rational-maps-maps-rat. -/
abbrev RationalMapRep.restrict (hA : ∀ {S S' : AffineOver B} (g : S' ⟶ S)
      (U : (pullback S.hom p).Opens), A S U → A S' (ranBaseChange p g ⁻¹ᵁ U))
    {S S' : AffineOver B} (g : S' ⟶ S) (a : RationalMapRep p Y A S) : RationalMapRep p Y A S' :=
  ⟨⟨ranBaseChange p g ⁻¹ᵁ a.1.1, hA g a.1.1 a.1.2⟩,
    ⟨(ranBaseChange p g).resLE a.1.1 _ le_rfl ≫ a.2.1, by
      rw [Category.assoc, a.2.2]
      erw [Scheme.Hom.resLE_comp_ι_assoc]
      rw [reassoc_of% (show ranBaseChange p g ≫ pullback.fst S.hom p =
        pullback.fst S'.hom p ≫ forgetToScheme.map g.left from pullback.lift_fst _ _ _),
        CostructuredArrow.w]⟩⟩

/-- The prestack of germs of maps to `Y` on `A`-admissible opens of `S ×_B X`: at `S`, the
pairs `(U, f)` (`RationalMapRep`) modulo restriction to smaller admissible opens (the colimit over
the admissible opens); restriction along `g : S' ⟶ S` is pullback along `g ×_B id_X`. `A` must be
stable under base change.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§4.3.12, unnumbered (p. 157).
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-space-rational-maps, rt-def-naive-prestack-rational-maps-maps-rat. -/
def rationalMapsOf (hA : ∀ {S S' : AffineOver B} (g : S' ⟶ S) (U : (pullback S.hom p).Opens),
      A S U → A S' (ranBaseChange p g ⁻¹ᵁ U)) : (AffineOver B)ᵒᵖ ⥤ Type u where
  obj S := Quot fun a b : RationalMapRep p Y A S.unop =>
    ∃ h : b.1.1 ≤ a.1.1, b.2.1 = (pullback S.unop.hom p).homOfLE h ≫ a.2.1
  map {S S'} g := TypeCat.ofHom <| Quot.map (RationalMapRep.restrict hA g.unop)
    fun a b ⟨h, hb⟩ => ⟨fun x hx => by
      rw [Scheme.Hom.mem_preimage] at hx ⊢; exact h hx, by
      change _ ≫ b.2.1 = _ ≫ _ ≫ a.2.1
      rw [hb]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.2.1)
        ((cancel_mono a.1.1.ι).1 ?_)).trans (Category.assoc _ _ _))
      simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι,
        Scheme.homOfLE_ι_assoc]⟩
  map_id S := ConcreteCategory.hom_ext _ _ fun m => by
    induction m using Quot.ind with | mk a => ?_
    have e : ranBaseChange p (𝟙 S).unop = 𝟙 _ :=
      pullback.hom_ext
        (by simp only [ranBaseChange, unop_id, CostructuredArrow.id_left,
          CategoryTheory.Functor.map_id, pullback.map_id, Category.id_comp])
        (by simp only [ranBaseChange, unop_id, CostructuredArrow.id_left,
          CategoryTheory.Functor.map_id, pullback.map_id, Category.id_comp])
    have hle : ranBaseChange p (𝟙 S).unop ⁻¹ᵁ a.1.1 ≤ a.1.1 := by
      rw [e]; exact fun x hx => by simpa using hx
    apply Eq.symm
    apply Quot.sound
    refine ⟨hle, ?_⟩
    change _ ≫ a.2.1 = _ ≫ a.2.1
    refine congrArg (· ≫ a.2.1) ((cancel_mono a.1.1.ι).1 ?_)
    rw [Scheme.Hom.resLE_comp_ι]
    exact (congrArg (_ ≫ ·) e).trans ((Category.comp_id _).trans (Scheme.homOfLE_ι _ _).symm)
  map_comp {S₁ S₂ S₃} f g := ConcreteCategory.hom_ext _ _ fun m => by
    induction m using Quot.ind with | mk a => ?_
    have e : ranBaseChange p g.unop ≫ ranBaseChange p f.unop = ranBaseChange p (f ≫ g).unop := by
      have e1 : ∀ {T T' : AffineOver B} (h : T' ⟶ T), ranBaseChange p h ≫ pullback.fst T.hom p =
          pullback.fst T'.hom p ≫ forgetToScheme.map h.left := fun h => pullback.lift_fst _ _ _
      have e2 : ∀ {T T' : AffineOver B} (h : T' ⟶ T),
          ranBaseChange p h ≫ pullback.snd T.hom p = pullback.snd T'.hom p := fun h =>
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      apply pullback.hom_ext
      · rw [Category.assoc, e1, reassoc_of% (e1 g.unop), e1, ← forgetToScheme.map_comp]
        rfl
      · rw [Category.assoc, e2, e2, e2]
    have hle : ranBaseChange p g.unop ⁻¹ᵁ (ranBaseChange p f.unop ⁻¹ᵁ a.1.1) ≤
        ranBaseChange p (f ≫ g).unop ⁻¹ᵁ a.1.1 := fun x hx => by
      rw [Scheme.Hom.mem_preimage, ← e, Scheme.Hom.comp_apply]; exact hx
    apply Quot.sound
    refine ⟨hle, ?_⟩
    change _ ≫ _ ≫ a.2.1 = _ ≫ _ ≫ a.2.1
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.2.1)
      ((cancel_mono a.1.1.ι).1 ?_)).trans (Category.assoc _ _ _))
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc,
      Scheme.homOfLE_ι_assoc]
    all_goals exact congrArg (_ ≫ ·) e

/-- The *space of rational maps* `Y_rat` from `X` to `Y` over `B`: to an affine `S` over `B` it
attaches `colim_U Hom_B(U, Y)`, the colimit over opens `U ⊆ S ×_B X` whose fibre over every point
of `S` is non-empty, under restriction. Its elements are families of rational maps `X → Y`
parametrised by `S`. BD take `X` a smooth projective curve and `Y` separated of finite type over
`ℂ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§4.3.12, unnumbered (p. 157).
Catalogue: rt-def-space-rational-maps. -/
def rationalMaps (p : X ⟶ B) (Y : Over B) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  rationalMapsOf p Y
    (fun S U => ∀ s : forgetToScheme.obj S.left, ∃ x ∈ U, pullback.fst S.hom p x = s)
    fun g U hU s => by
      obtain ⟨x, hxU, hx⟩ := hU (forgetToScheme.map g.left s)
      obtain ⟨z, hz₁, hz₂⟩ := baseChangePoint p g s x hx
      exact ⟨z, by rw [Scheme.Hom.mem_preimage, hz₂]; exact hxU, hz₁⟩

/-- The *naive prestack of rational maps* `Maps(X, Y)^rat`: to an affine `S` over `B` it attaches
the maps `m : U → Y` over `B`, `U ⊆ S ×_B X` an open subset meeting every geometric fibre of
`S ×_B X → S` (`Spec K ×_S U ≠ ∅` for every algebraically closed field `K` and `Spec K → S`), as
rational maps, i.e. up to restriction to smaller such opens. It is not known to be an indscheme.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def naiveRationalMaps (p : X ⟶ B) (Y : Over B) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  rationalMapsOf p Y
    (fun S U => ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ forgetToScheme.obj S.left),
        Nonempty ↑(pullback s (U.ι ≫ pullback.fst S.hom p)))
    fun {S S'} g U hU K _ _ s => by
      obtain ⟨w⟩ := hU K (s ≫ forgetToScheme.map g.left)
      have hw := congrArg (fun φ : pullback (s ≫ forgetToScheme.map g.left)
        (U.ι ≫ pullback.fst S.hom p) ⟶ forgetToScheme.obj S.left => φ w) pullback.condition
      simp only [Scheme.Hom.comp_apply] at hw
      obtain ⟨z, hz₁, hz₂⟩ := baseChangePoint p g _ _ hw.symm
      obtain ⟨z', rfl⟩ : z ∈ Set.range (ranBaseChange p g ⁻¹ᵁ U).ι := by
        rw [Scheme.Opens.range_ι]
        change ranBaseChange p g z ∈ U
        rw [hz₂]
        exact U.range_ι.subset ⟨_, rfl⟩
      obtain ⟨v, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := s)
        (g := (ranBaseChange p g ⁻¹ᵁ U).ι ≫ pullback.fst S'.hom p)
        (pullback.fst (s ≫ forgetToScheme.map g.left) (U.ι ≫ pullback.fst S.hom p) w) z'
        (by rw [Scheme.Hom.comp_apply, hz₁])
      exact ⟨v⟩

variable {p} in
/-- Post-composition `(U, f) ↦ (U, f ≫ φ)` of germs of maps with `φ : Z ⟶ Z'` over `B`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def naiveRationalMapsComp {Z Z' : Over B} (φ : Z ⟶ Z') (S : AffineOver B) :
    (naiveRationalMaps p Z).obj (op S) → (naiveRationalMaps p Z').obj (op S) :=
  Quot.map (fun a => ⟨a.1, ⟨a.2.1 ≫ φ.left, by rw [Category.assoc, Over.w, a.2.2]⟩⟩)
    fun a b ⟨h, hb⟩ => ⟨h, by
      change b.2.1 ≫ φ.left = _ ≫ a.2.1 ≫ φ.left
      exact (congrArg (· ≫ φ.left) hb).trans (Category.assoc _ _ _)⟩

variable (𝒢 : Over X) [GrpObj 𝒢]

/-- The *naive Grassmannian* `Gr` of Gaitsgory §0.5.1, for a group scheme `𝒢` over `X`: to an
affine `S` over `B` it attaches the pairs `(P, α)` of a `𝒢`-bundle `P` on `S ×_B X` (a
`Scheme.Torsor`) and a trivialisation `α` of `P`, a section `α : U → P` with `α ≫ π = U.ι` over an
open `U ⊆ S ×_B X` meeting every geometric fibre of `S ×_B X → S`, taken up to restriction to
smaller such opens: `α` is a germ of `naiveRationalMaps` into `P` (as a scheme over `B`) with a
representative that is a section. Morphisms are `NaiveGrassmannian.Hom`. Gaitsgory takes
`𝒢 = G × X`, `G` reductive, `X` a smooth projective connected curve; it is not known to be an
indscheme.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
structure NaiveGrassmannian (S : AffineOver B) where
  /-- The `𝒢`-bundle `P` on `S ×_B X`. -/
  torsor : Scheme.Torsor 𝒢 (Over.mk (pullback.snd S.hom p))
  /-- The germ of the trivialisation `α`, a germ of maps `U → P` over `B`. -/
  triv : (naiveRationalMaps p ((Over.map p).obj torsor.tot)).obj (op S)
  triv_section : ∃ a, Quot.mk _ a = triv ∧ a.2.1 ≫ torsor.proj.left = a.1.1.ι

namespace NaiveGrassmannian

/-- A morphism `(P', α') → (P, α)` of the naive Grassmannian over `g : S' ⟶ S`: an equivariant map
`P' → P` over `g ×_B id_X` making the square cartesian (`P' ≅ (g ×_B id_X)^* P`) and carrying the
germ of `α'` into the germ of `α` (the composite `α' ≫ (P' → P)` is the pullback of `α`).
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
@[ext]
structure Hom {S S' : AffineOver B} (a : NaiveGrassmannian p 𝒢 S')
    (b : NaiveGrassmannian p 𝒢 S) where
  /-- The map `g : S' ⟶ S` of test objects. -/
  base : S' ⟶ S
  /-- The map of total spaces `P' → P`. -/
  tot : a.torsor.tot ⟶ b.torsor.tot
  [isModHom : IsModHom 𝒢 tot]
  isPullback : IsPullback tot a.torsor.proj b.torsor.proj
    (Over.homMk (ranBaseChange p base) ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) :
      Over.mk (pullback.snd S'.hom p) ⟶ Over.mk (pullback.snd S.hom p))
  triv_comp : naiveRationalMapsComp ((Over.map p).map tot) S' a.triv =
    (naiveRationalMaps p ((Over.map p).obj b.torsor.tot)).map base.op b.triv

attribute [instance] Hom.isModHom

variable {p 𝒢}

/-- The identity morphism of `(P, α)`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def Hom.id {S : AffineOver B} (a : NaiveGrassmannian p 𝒢 S) : Hom p 𝒢 a a where
  base := 𝟙 S
  tot := 𝟙 _
  isPullback := by
    have e : ranBaseChange p (𝟙 S) = 𝟙 _ :=
      pullback.hom_ext
        (by simp only [ranBaseChange, CostructuredArrow.id_left, CategoryTheory.Functor.map_id,
          pullback.map_id, Category.id_comp])
        (by simp only [ranBaseChange, CostructuredArrow.id_left, CategoryTheory.Functor.map_id,
          pullback.map_id, Category.id_comp])
    have e' : (Over.homMk (ranBaseChange p (𝟙 S))
        ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) :
        Over.mk (pullback.snd S.hom p) ⟶ Over.mk (pullback.snd S.hom p)) = 𝟙 _ :=
      Over.OverMorphism.ext e
    rw [e']
    exact IsPullback.id_horiz _
  triv_comp := by
    rw [op_id, Functor.map_id_apply, CategoryTheory.Functor.map_id]
    generalize a.triv = m
    induction m using Quot.ind with | mk r => ?_
    change Quot.mk _ ⟨r.1, ⟨r.2.1 ≫ 𝟙 _, _⟩⟩ = Quot.mk _ r
    simp only [Category.comp_id]

/-- The composite of morphisms of the naive Grassmannian, over the composite of the base maps.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
def Hom.comp {S S' S'' : AffineOver B} {a : NaiveGrassmannian p 𝒢 S''}
    {b : NaiveGrassmannian p 𝒢 S'} {c : NaiveGrassmannian p 𝒢 S} (f : Hom p 𝒢 a b)
    (g : Hom p 𝒢 b c) : Hom p 𝒢 a c where
  base := f.base ≫ g.base
  tot := f.tot ≫ g.tot
  isPullback := by
    have e1 : ∀ {T T' : AffineOver B} (h : T' ⟶ T), ranBaseChange p h ≫ pullback.fst T.hom p =
        pullback.fst T'.hom p ≫ forgetToScheme.map h.left := fun h => pullback.lift_fst _ _ _
    have e2 : ∀ {T T' : AffineOver B} (h : T' ⟶ T),
        ranBaseChange p h ≫ pullback.snd T.hom p = pullback.snd T'.hom p := fun h =>
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have e : ranBaseChange p (f.base ≫ g.base) =
        ranBaseChange p f.base ≫ ranBaseChange p g.base := by
      refine (pullback.hom_ext ?_ ?_).symm
      · rw [Category.assoc, e1, reassoc_of% (e1 f.base), e1, ← forgetToScheme.map_comp]
        rfl
      · rw [Category.assoc, e2, e2, e2]
    have e' : (Over.homMk (ranBaseChange p (f.base ≫ g.base)) (e2 _) :
        Over.mk (pullback.snd S''.hom p) ⟶ Over.mk (pullback.snd S.hom p)) =
        (Over.homMk (ranBaseChange p f.base) (e2 f.base) :
          Over.mk (pullback.snd S''.hom p) ⟶ Over.mk (pullback.snd S'.hom p)) ≫
          (Over.homMk (ranBaseChange p g.base) (e2 g.base) :
            Over.mk (pullback.snd S'.hom p) ⟶ Over.mk (pullback.snd S.hom p)) :=
      Over.OverMorphism.ext e
    rw [e']
    exact f.isPullback.paste_horiz g.isPullback
  triv_comp := by
    have hcomp : ∀ {T : AffineOver B} {Z Z' Z'' : Over B} (φ : Z ⟶ Z') (ψ : Z' ⟶ Z'')
        (m : (naiveRationalMaps p Z).obj (op T)),
        naiveRationalMapsComp (φ ≫ ψ) T m =
          naiveRationalMapsComp ψ T (naiveRationalMapsComp φ T m) := fun φ ψ m => by
      induction m using Quot.ind with | mk r => ?_
      refine congrArg (Quot.mk _) ?_
      simp only [Over.comp_left, Category.assoc]
    have hnat : ∀ {T T' : AffineOver B} {Z Z' : Over B} (φ : Z ⟶ Z') (h : T' ⟶ T)
        (m : (naiveRationalMaps p Z).obj (op T)),
        naiveRationalMapsComp φ T' ((naiveRationalMaps p Z).map h.op m) =
          (naiveRationalMaps p Z').map h.op (naiveRationalMapsComp φ T m) := fun φ h m => by
      induction m using Quot.ind with | mk r => ?_
      refine congrArg (Quot.mk _) ?_
      simp only [Category.assoc]
    rw [CategoryTheory.Functor.map_comp, hcomp, f.triv_comp, hnat, g.triv_comp, op_comp,
      Functor.map_comp_apply]

variable (p 𝒢)

/-- The naive Grassmannian as a category fibred over the affine `B`-schemes: its objects are the
pairs of a test object `S` and a point `(P, α)` over `S`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
structure Total where
  /-- The test object `S`. -/
  base : AffineOver B
  /-- The point `(P, α)` over `S`. -/
  pt : NaiveGrassmannian p 𝒢 base

/-- The naive Grassmannian as a category (fibred in groupoids over affine `B`-schemes).
See more: Gaitsgory, The contractibility of the space of rational maps, §0.5.1, unnumbered (p. 6).
Catalogue: rt-def-naive-prestack-rational-maps-maps-rat. -/
instance : Category (Total p 𝒢) where
  Hom a b := Hom p 𝒢 a.pt b.pt
  id a := Hom.id a.pt
  comp f g := Hom.comp f g
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

end NaiveGrassmannian

end AlgebraicGeometry.Prestack
