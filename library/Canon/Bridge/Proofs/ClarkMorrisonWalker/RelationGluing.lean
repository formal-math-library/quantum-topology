/-
Formal combinations of cobordisms in the two parts of the library, and the gluings of the local relations.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Pictures

/-!
# Combinations of cobordisms and gluings of relations in both forms

Reading surfaces in the other form is a fully faithful linear functor on formal combinations of
cobordisms.  It sends a relation glued beside a smoothing to the same relation glued beside that
smoothing, up to cylinders of relabellings at the ends.

## Main results

* `ClarkMorrisonWalker.freeFunctor`, full and faithful;
* `ClarkMorrisonWalker.GluesAlike`, and `ClarkMorrisonWalker.exists_gluesAlike`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open CategoryTheory Sum Finsupp
open Canon.ClarkMorrisonWalker (DottedDisorientedCobordism Relabelling)
open Canon.ClarkMorrisonWalker.DisorientedSurface (lowerCylinder upperCylinder)

variable (R : Type) [CommRing R]

/-- Formal combinations of cobordisms read in the other form. -/
def freeFunctor :
    Free R DisorientedSmoothing ⥤ Free R Canon.ClarkMorrisonWalker.DisorientedSmoothing :=
  Free.lift R (cobFunctor ⋙ Free.embedding R _)

instance : (freeFunctor R).Additive :=
  inferInstanceAs ((Free.lift R (cobFunctor ⋙ Free.embedding R _)).Additive)

instance : (freeFunctor R).Linear R :=
  inferInstanceAs ((Free.lift R (cobFunctor ⋙ Free.embedding R _)).Linear R)

variable {R}

theorem freeFunctor_map {X Y : Free R DisorientedSmoothing} (z : X ⟶ Y) :
    ((freeFunctor R).map z : DottedDisorientedCobordism X.toOther Y.toOther →₀ R) =
      (z : DisorientedCobordism X Y →₀ R).mapDomain toOtherCob := by
  induction z using Finsupp.induction_linear with
  | zero => exact (freeFunctor R).map_zero _ _
  | add a b ha hb =>
    exact ((freeFunctor R).map_add (f := a) (g := b)).trans
      ((congrArg₂ (· + ·) ha hb).trans Finsupp.mapDomain_add.symm)
  | single f r =>
    exact (Free.lift_map_single R (cobFunctor ⋙ Free.embedding R _) f r).trans
      ((Finsupp.smul_single_one _ r).trans Finsupp.mapDomain_single.symm)

instance : (freeFunctor R).Faithful where
  map_injective {_ _ f g} h :=
    Finsupp.mapDomain_injective toOtherCob_injective
      ((freeFunctor_map f).symm.trans ((h : _).trans (freeFunctor_map g)))

instance : (freeFunctor R).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := Finsupp.mapDomain_surjective (toOtherCob_surjective (S := X) (T := Y))
      (g : DottedDisorientedCobordism X.toOther Y.toOther →₀ R)
    exact ⟨f, (freeFunctor_map _).trans hf⟩

/-- A smoothing as an object of the linear category of the other form. -/
abbrev otherObj (S : DisorientedSmoothing) :
    Free R Canon.ClarkMorrisonWalker.DisorientedSmoothing :=
  Free.of R S.toOther

variable {M : DisorientedSmoothing} {M' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}

variable (R) in
/-- The cylinder of a relabelling of the lower end, as a combination. -/
def lowerHom {S : DisorientedSmoothing} {S' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Relabelling S.toOther S') : Free.of R S' ⟶ otherObj S :=
  Finsupp.single (lowerCylinder α) 1

variable (R) in
/-- The cylinder of a relabelling of the upper end, as a combination. -/
def upperHom {S : DisorientedSmoothing} {S' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Relabelling S.toOther S') : otherObj S ⟶ Free.of R S' :=
  Finsupp.single (upperCylinder α) 1

variable (R) in
/-- The cylinder of an inverse relabelling of the lower end. -/
def lowerInv {S : DisorientedSmoothing} {S' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Relabelling S.toOther S') : otherObj S ⟶ Free.of R S' :=
  Finsupp.single (lowerCylinder α.symm) 1

variable (R) in
/-- The cylinder of an inverse relabelling of the upper end. -/
def upperInv {S : DisorientedSmoothing} {S' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Relabelling S.toOther S') : Free.of R S' ⟶ otherObj S :=
  Finsupp.single (upperCylinder α.symm) 1

/-- The combinations `r` and `r'` of pictures, on curves that `κ` relabels, are glued alike beside
all smoothings. -/
def GluesAlike (κ : Relabelling M.toOther M')
    (r : DisorientedSurface M DisorientedSmoothing.empty →₀ R)
    (r' : Canon.ClarkMorrisonWalker.DisorientedSurface M'
      Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty →₀ R) : Prop :=
  ∀ (T : DisorientedSmoothing) (T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing)
    (τ : Relabelling T.toOther T'),
    (Canon.ClarkMorrisonWalker.glueRelation T' ⟨M', r'⟩ =
      lowerHom R ((unionRelabelling T M).trans (τ.disjointUnion κ)) ≫
        (freeFunctor R).map (glueRelation T ⟨M, r⟩) ≫ upperHom R τ) ∧
    (freeFunctor R).map (glueRelation T ⟨M, r⟩) =
      lowerInv R ((unionRelabelling T M).trans (τ.disjointUnion κ)) ≫
        Canon.ClarkMorrisonWalker.glueRelation T' ⟨M', r'⟩ ≫ upperInv R τ

variable {κ : Relabelling M.toOther M'}

/-- Composition is linear in the middle. -/
theorem comp_sub_comp {C : Type*} [Category C] [Preadditive C] {W X Y Z : C} (u : W ⟶ X)
    (a b : X ⟶ Y) (v : Y ⟶ Z) : u ≫ (a - b) ≫ v = u ≫ a ≫ v - u ≫ b ≫ v := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub]

theorem GluesAlike.sub {r s : DisorientedSurface M DisorientedSmoothing.empty →₀ R} {r' s'}
    (h : GluesAlike κ r r') (h' : GluesAlike κ s s') : GluesAlike κ (r - s) (r' - s') := by
  intro T T' τ
  have e : (glueRelation T ⟨M, r - s⟩ : Free.of R (T.disjointUnion M) ⟶ Free.of R T) =
      glueRelation T ⟨M, r⟩ - glueRelation T ⟨M, s⟩ := Finsupp.mapDomain_sub ..
  have e' : Canon.ClarkMorrisonWalker.glueRelation T' ⟨M', r' - s'⟩ =
      Canon.ClarkMorrisonWalker.glueRelation T' ⟨M', r'⟩ -
        Canon.ClarkMorrisonWalker.glueRelation T' ⟨M', s'⟩ := Finsupp.mapDomain_sub ..
  have hF := (congrArg (freeFunctor R).map e).trans (Functor.map_sub _)
  refine ⟨e'.trans ((congrArg₂ (· - ·) (h T T' τ).1 (h' T T' τ).1).trans ?_),
    hF.trans ((congrArg₂ (· - ·) (h T T' τ).2 (h' T T' τ).2).trans ?_)⟩
  · exact ((congrArg (fun z => lowerHom R _ ≫ z ≫ upperHom R τ) hF).trans
      (comp_sub_comp _ _ _ _)).symm
  · exact ((congrArg (fun z => lowerInv R _ ≫ z ≫ upperInv R τ) e').trans
      (comp_sub_comp _ _ _ _)).symm

/-- A combination between two single cobordisms. -/
theorem single_comp_comp {C : Type*} [Category C] {W X Y Z : C} (u : W ⟶ X) (f : X ⟶ Y)
    (v : Y ⟶ Z) (c : R) :
    ((single u 1 : Free.of R W ⟶ Free.of R X) ≫ (single f c : Free.of R X ⟶ Free.of R Y) ≫
      (single v 1 : Free.of R Y ⟶ Free.of R Z) : Free.of R W ⟶ Free.of R Z) =
      single (u ≫ f ≫ v) c := by
  refine ((congrArg (fun z => (single u 1 : Free.of R W ⟶ Free.of R X) ≫ z)
    (Free.single_comp_single R C f v c 1)).trans
      (Free.single_comp_single R C u (f ≫ v) 1 (c * 1))).trans ?_
  exact congrArg (Finsupp.single _) (by rw [mul_one, one_mul])

/-- A picture and its relabelling are glued alike. -/
theorem gluesAlike_single {P : DisorientedSurface M DisorientedSmoothing.empty}
    {P' : Canon.ClarkMorrisonWalker.DisorientedSurface M'
      Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty}
    (h : P.Matches κ P') (c : R) : GluesAlike κ (single P c) (single P' c) := by
  intro T T' τ
  set α := (unionRelabelling T M).trans (τ.disjointUnion κ)
  have hY := h.insertPicture T τ
  have e : (freeFunctor R).map (glueRelation T ⟨M, single P c⟩) =
      (single (DottedDisorientedCobordism.mk (DisorientedSurface.insertPicture T P).toOther) c :
        otherObj (T.disjointUnion M) ⟶ otherObj T) := by
    refine (freeFunctor_map _).trans ?_
    show ((Finsupp.single P c).mapDomain _).mapDomain _ = _
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact congrArg (fun f => Finsupp.single f c) (toOtherCob_mk _)
  have e' : Canon.ClarkMorrisonWalker.glueRelation T' ⟨M', single P' c⟩ =
      (single (DottedDisorientedCobordism.mk (Canon.ClarkMorrisonWalker.insertPicture T' P')) c :
        Free.of R _ ⟶ Free.of R T') := Finsupp.mapDomain_single
  have hmk : ∀ {A B A' B' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
      (Y : Canon.ClarkMorrisonWalker.DisorientedSurface A B) (a : Relabelling A A')
      (b : Relabelling B B'), DottedDisorientedCobordism.mk (Y.relabel a b) =
        @CategoryStruct.comp Canon.ClarkMorrisonWalker.DisorientedSmoothing _ A' A B'
          (lowerCylinder a) (@CategoryStruct.comp Canon.ClarkMorrisonWalker.DisorientedSmoothing _
            A B B' (DottedDisorientedCobordism.mk Y) (upperCylinder b)) := fun {A B A' B'} Y a b =>
    (Canon.ClarkMorrisonWalker.DisorientedSurface.mk_relabel Y a b).trans
      (Category.assoc (W := A') (X := A) (Y := B) (Z := B') _ _ _)
  constructor
  · refine e'.trans (Eq.trans ?_ ((congrArg (fun z => lowerHom R α ≫ z ≫ upperHom R τ) e).trans
      (single_comp_comp _ _ _ c)).symm)
    exact congrArg (fun f => Finsupp.single f c) ((Quotient.sound hY).symm.trans (hmk _ α τ))
  · refine e.trans (Eq.trans ?_ ((congrArg (fun z => lowerInv R α ≫ z ≫ upperInv R τ) e').trans
      (single_comp_comp _ _ _ c)).symm)
    exact congrArg (fun f => Finsupp.single f c) ((Quotient.sound
      ((Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_symm
        (DisorientedSurface.insertPicture T P).toOther α τ).symm.trans (hY.relabel _ _))).trans
          (hmk _ α.symm τ.symm))

section relations

variable (ω : Rˣ)

open Canon.ClarkMorrisonWalker in
/-- Each relation of either form is glued like one of the other form. -/
theorem exists_gluesAlike :
    (∀ r ∈ localRelations R ω, ∃ r' ∈ dottedDisorientedRelations R ω,
      ∃ κ : Relabelling r.1.toOther r'.1, GluesAlike κ r.2 r'.2) ∧
    ∀ r' ∈ dottedDisorientedRelations R ω, ∃ r ∈ localRelations R ω,
      ∃ κ : Relabelling r.1.toOther r'.1, GluesAlike κ r.2 r'.2 := by
  open LocalPicture in
  have hd : ∀ b, GluesAlike (circlesRelabelling Bool)
      (single (discPair.withDots fun r : Bool => if r = b then 1 else 0) (1 : R))
      (single (LocalPictures.withDots (LocalPictures.twoCircles false)
        fun s => if inl b ∈ s then 1 else 0) 1) :=
    fun b => gluesAlike_single (matches_discPair_withDots b) 1
  open LocalPicture in
  have h₁ := gluesAlike_single (R := R) matches_sphere 1
  open LocalPicture in
  have h₂ := (gluesAlike_single (R := R) (matches_sphere_withDots 1) 1).sub
    (gluesAlike_single DisorientedSurface.matches_product_empty 1)
  open LocalPicture in
  have h₃ := gluesAlike_single (R := R) (matches_disc_withDots 2) 1
  open LocalPicture in
  have h₄ := ((gluesAlike_single (R := R) matches_tube 1).sub (hd true)).sub (hd false)
  open LocalPicture in
  have h₅ := (gluesAlike_single (R := R) (matches_seamDisc true) 1).sub
    (gluesAlike_single matches_disc (ω : R))
  open LocalPicture in
  have h₆ := (gluesAlike_single (R := R) (matches_seamDisc false) 1).sub
    (gluesAlike_single matches_disc ((ω⁻¹ : Rˣ) : R))
  open LocalPicture in
  have h₇ := (gluesAlike_single (R := R) matches_facingSeams 1).sub
    (gluesAlike_single matches_turnedSeams ((ω⁻¹ : Rˣ) : R))
  open LocalPicture in
  have h₈ := (gluesAlike_single (R := R) (matches_seamDisc_withDots true true) 1).sub
    (gluesAlike_single (matches_seamDisc_withDots true false) (((ω⁻¹ : Rˣ) : R) ^ 2))
  open LocalPicture in
  have h₉ := (gluesAlike_single (R := R) (matches_seamDisc_withDots false false) 1).sub
    (gluesAlike_single (matches_seamDisc_withDots false true) (((ω⁻¹ : Rˣ) : R) ^ 2))
  have hb : ∀ (r : Bool), (if r then 1 else 0 : ℕ) = if r = true then 1 else 0 := fun _ => rfl
  have hb' : ∀ (r : Bool), (if r then 0 else 1 : ℕ) = if r = false then 1 else 0 := by decide
  constructor
  · intro r hr
    simp only [localRelations, hb', Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, .inr (.inl rfl), _, h₁⟩, ⟨_, .inr (.inr (.inl rfl)), _, h₂⟩, ⟨_, .inl rfl, _, h₃⟩,
      ⟨_, .inr (.inr (.inr (.inl rfl))), _, h₄⟩, ⟨_, .inr (.inr (.inr (.inr (.inl rfl)))), _, h₅⟩,
      ⟨_, .inr (.inr (.inr (.inr (.inr (.inl rfl))))), _, h₆⟩,
      ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), _, h₇⟩,
      ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))), _, h₈⟩,
      ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))), _, h₉⟩]
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [localRelations, hb', Set.mem_insert_iff, Set.mem_singleton_iff]
    exacts [⟨_, .inr (.inr (.inl rfl)), _, h₃⟩, ⟨_, .inl rfl, _, h₁⟩, ⟨_, .inr (.inl rfl), _, h₂⟩,
      ⟨_, .inr (.inr (.inr (.inl rfl))), _, h₄⟩, ⟨_, .inr (.inr (.inr (.inr (.inl rfl)))), _, h₅⟩,
      ⟨_, .inr (.inr (.inr (.inr (.inr (.inl rfl))))), _, h₆⟩,
      ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), _, h₇⟩,
      ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))), _, h₈⟩,
      ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))), _, h₉⟩]

end relations

end ClarkMorrisonWalker

end
