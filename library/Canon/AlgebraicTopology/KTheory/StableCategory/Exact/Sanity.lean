import Canon.AlgebraicTopology.KTheory.StableCategory.Exact
import Canon.InfinityCat.CardinalFiltered.Sanity
import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic.Widening.EssentialImage
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Sanity
import Canon.Models.ThinSimplicialSetsAndHammocks
import Mathlib.Data.Countable.Small
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Bicategory

namespace SSet

namespace ExactSequenceSanity

/-- The empty simplicial set. -/
def empty : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

/-- The empty diagram in `C`. -/
def emptyDiagram (C : SSet.{u}) : empty.{u} ⟶ C where
  app _ := ↾fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- The empty ∞-category is not stable (it has no zero object). -/
theorem not_isStableCategory_empty : ¬ IsStableCategory empty.{u} := fun h => by
  obtain ⟨z, -⟩ := h.exists_zero
  exact PEmpty.elim z

/-- Any two maps into `Y` agree. -/
def Subterminal (Y : SSet.{u}) : Prop := ∀ ⦃Z : SSet.{u}⦄ (a b : Z ⟶ Y), a = b

theorem sub_point : Subterminal (Δ[0] : SSet.{u}) :=
  fun _ a b => stdSimplex.isTerminalObj₀.hom_ext a b

theorem sub_ihom {A Y : SSet.{u}} (hY : Subterminal Y) : Subterminal ((ihom A).obj Y) :=
  fun _ _ _ => uncurry_injective (hY _ _)

theorem sub_tensor {A B : SSet.{u}} (hA : Subterminal A) (hB : Subterminal B) :
    Subterminal (A ⊗ B) :=
  fun _ _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA _ _) (hB _ _)

theorem sub_pullback {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (hA : Subterminal A)
    (hB : Subterminal B) : Subterminal (pullback f g) :=
  fun _ _ _ => pullback.hom_ext (hA _ _) (hB _ _)

/-- The point of `Y^A` at a point `p` of `Y`. -/
noncomputable def ptIhom {A Y : SSet.{u}} (p : Δ[0] ⟶ Y) : Δ[0] ⟶ (ihom A).obj Y :=
  curry (stdSimplex.isTerminalObj₀.from _ ≫ p)

theorem triv {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) :
    trivialFibrations (toUnit Y) := by
  intro A B i _
  exact ⟨fun {_ _} _ => ⟨⟨⟨stdSimplex.isTerminalObj₀.from B ≫ p, hY _ _, toUnit_unique _ _⟩⟩⟩⟩

theorem sub_homSpace {Y : SSet.{u}} (hY : Subterminal Y) (v w : Y _⦋0⦌) :
    Subterminal (homSpace Y v w) := by
  unfold homSpace; exact sub_pullback (sub_ihom hY) sub_point

/-- The point of a mapping space of a subterminal simplicial set. -/
noncomputable def ptHomSpace {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y)
    (v w : Y _⦋0⦌) : Δ[0] ⟶ homSpace Y v w := by
  unfold homSpace; exact pullback.lift (ptIhom p) (𝟙 _) (sub_tensor hY hY _ _)

theorem terminal_initial {Y : SSet.{u}} (hY : Subterminal Y) (p : Δ[0] ⟶ Y) (v : Y _⦋0⦌) :
    IsHomTerminal Y v ∧ IsHomInitial Y v :=
  ⟨fun w => triv (sub_homSpace hY w v) (ptHomSpace hY p w v),
    fun w => triv (sub_homSpace hY v w) (ptHomSpace hY p v w)⟩

theorem simplex_eq {X : SSet.{u}} (hX : Subterminal X) {n : ℕ} (a b : X _⦋n⦌) : a = b :=
  yonedaEquiv.symm.injective (hX _ _)

/-- The vertex of `Δ[0]` is a zero object. -/
theorem zero_point (v : (Δ[0] : SSet.{u}) _⦋0⦌) : IsZeroVertex Δ[0] v :=
  ⟨(terminal_initial sub_point (𝟙 _) v).2, (terminal_initial sub_point (𝟙 _) v).1⟩

/-- Every square of `Δ[0]` is a pullback. -/
theorem isPullbackSquare_point {x'' x y'' y : (Δ[0] : SSet.{u}) _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ := by
  have hs : Subterminal (coneSpace (hornCospan f g)) :=
    sub_pullback (sub_ihom (sub_ihom sub_point)) sub_point
  have pt : Δ[0] ⟶ coneSpace (hornCospan f g) := pullback.lift (ptIhom (ptIhom (𝟙 _))) (𝟙 _)
    (sub_tensor (sub_ihom (sub_ihom sub_point)) (sub_ihom (sub_ihom sub_point)) _ _)
  exact ⟨yonedaEquiv pt, simplex_eq sub_point _ _, simplex_eq sub_point _ _,
    simplex_eq sub_point _ _, simplex_eq sub_point _ _, (terminal_initial hs pt _).1⟩

/-- Every square of `Δ[0]` is a pushout. -/
theorem isPushoutSquare_point {x'' x y'' y : (Δ[0] : SSet.{u}) _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ := by
  have hs : Subterminal (coconeSpace (hornSpan g'' f'')) :=
    sub_pullback (sub_ihom (sub_ihom sub_point)) sub_point
  have pt : Δ[0] ⟶ coconeSpace (hornSpan g'' f'') := pullback.lift (ptIhom (ptIhom (𝟙 _)))
    (𝟙 _) (sub_tensor (sub_ihom (sub_ihom sub_point)) (sub_ihom (sub_ihom sub_point)) _ _)
  exact ⟨yonedaEquiv pt, simplex_eq sub_point _ _, simplex_eq sub_point _ _,
    simplex_eq sub_point _ _, simplex_eq sub_point _ _, (terminal_initial hs pt _).2⟩

/-- A homotopy `f ≃ g` precomposed with `e`. -/
noncomputable def homotopyPrecomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {f g : X ⟶ Y}
    (H : Homotopy f g) : Homotopy (e ≫ f) (e ≫ g) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm e)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K, Relation.EqvGen (fun a b : X ⟶ K => Nonempty (Homotopy a b)) a b →
        Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (Homotopy a b)) (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp (inv f) hab.some⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- A simplicial functor equal to the identity acts as the identity on mapping spaces. -/
theorem map_eqToHom_of_eq_id {C : Type u} [EnrichedCategory SSet.{u} C]
    (F : EnrichedFunctor SSet.{u} C C) (hF : F = EnrichedFunctor.id SSet.{u} C) (a b : C) (h) :
    F.map a b ≫ eqToHom h = 𝟙 _ := by
  subst hF; exact Category.comp_id _

/-- A simplicial functor commutes with the transport of mapping spaces along equalities. -/
theorem eqToHom_map {C D : Type u} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) {a a' b b' : C} (ha : a = a') (hb : b = b') (h h') :
    eqToHom h ≫ F.map a' b' = F.map a b ≫ eqToHom h' := by
  subst ha hb; simp

/-- An object of a simplicial category, read in its homotopy category. -/
def ho {C : Type u} [EnrichedCategory SSet.{u} C] (X : C) : SimplicialCategory.HomotopyCategory C :=
  X

/-- A simplicial functor with a two-sided inverse is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_inverse {C D : Type u} [EnrichedCategory SSet.{u} C]
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D)
    (G : EnrichedFunctor SSet.{u} D C) (hFG : F.comp SSet.{u} G = EnrichedFunctor.id SSet.{u} C)
    (hGF : G.comp SSet.{u} F = EnrichedFunctor.id SSet.{u} D) : F.IsDwyerKanEquivalence where
  essSurj := ⟨fun y => ⟨G.obj y, ⟨eqToIso (X := ho (F.obj (G.obj y))) (Y := ho y)
    (congrArg (fun H : EnrichedFunctor SSet.{u} D D => H.obj y) hGF)⟩⟩⟩
  isWeakEquivalence x y := by
    have hx : G.obj (F.obj x) = x := congrArg (fun H : EnrichedFunctor SSet.{u} C C => H.obj x) hFG
    have hy : G.obj (F.obj y) = y := congrArg (fun H : EnrichedFunctor SSet.{u} C C => H.obj y) hFG
    have h₁ : (G.obj (F.obj x) ⟶[SSet.{u}] G.obj (F.obj y)) = (x ⟶[SSet.{u}] y) := by rw [hx, hy]
    have h₂ : (F.obj (G.obj (F.obj x)) ⟶[SSet.{u}] F.obj (G.obj (F.obj y))) =
        (F.obj x ⟶[SSet.{u}] F.obj y) := by rw [hx, hy]
    have : IsIso (F.map x y) := ⟨G.map _ _ ≫ eqToHom h₁,
      map_eqToHom_of_eq_id _ hFG x y h₁, by
        rw [Category.assoc, eqToHom_map F hx hy h₁ h₂, ← Category.assoc]
        exact map_eqToHom_of_eq_id _ hGF _ _ h₂⟩
    exact isWeakEquivalence_of_isIso _

/-- `C[g] ∘ C[f] = 𝟙` when `f ≫ g = 𝟙`, in any rigidifications. -/
theorem rigidification_map_comp_eq_id {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : f ≫ g = 𝟙 X) (R : Rigidification X) (S : Rigidification Y) :
    (Rigidification.map f R S).comp SSet.{u} (Rigidification.map g S R) =
      EnrichedFunctor.id SSet.{u} R.carrier :=
  (R.uniq R.unit _ fun n σ => by
    change EnrichedFunctor.comp SSet.{u} (EnrichedFunctor.comp SSet.{u} (R.unit.app n σ)
      (R.desc (f ≫ S.unit))) (Rigidification.map g S R) = _
    rw [R.fac]
    refine (S.fac _ n (f.app n σ)).trans ?_
    change (f ≫ g ≫ R.unit).app n σ = _
    rw [reassoc_of% hfg]).trans
  (R.uniq R.unit _ fun _ _ => rfl).symm

/-- A map with a two-sided inverse is a categorical equivalence. -/
theorem isWeakCategoricalEquivalence_of_inverse {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : f ≫ g = 𝟙 X) (h₂ : g ≫ f = 𝟙 Y) : IsWeakCategoricalEquivalence f :=
  isDwyerKanEquivalence_of_inverse _ (Rigidification.map g _ _)
    (rigidification_map_comp_eq_id f g h₁ _ _) (rigidification_map_comp_eq_id g f h₂ _ _)

/-- A functor equal to the identity is bijective on morphisms. -/
theorem bijective_map_of_eq_id {X : Cat.{u, u}} (Φ : X ⟶ X) (hΦ : Φ = 𝟙 X) (a b : X) :
    Function.Bijective (Φ.toFunctor.map : (a ⟶ b) → _) := by
  subst hΦ; exact Function.bijective_id

/-- A functor equal to the identity fixes objects up to isomorphism. -/
def isoObjOfEqId {X : Cat.{u, u}} (Φ : X ⟶ X) (hΦ : Φ = 𝟙 X) (a : X) : Φ.toFunctor.obj a ≅ a := by
  subst hΦ; exact Iso.refl _

/-- Two right adjoints of `f` have units related by the conjugate of `𝟙 f`. -/
theorem unit_comp_conjugateEquiv {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}
    {r r' : b ⟶ a} (adj : Bicategory.Adjunction f r) (adj' : Bicategory.Adjunction f r') :
    adj.unit ≫ Bicategory.whiskerLeft f (Bicategory.conjugateEquiv adj adj' (𝟙 f)) =
      adj'.unit := by
  rw [Bicategory.conjugateEquiv_apply']
  calc _ = bicategoricalComp (𝟙 _) (bicategoricalComp
        (Bicategory.whiskerRight adj.unit (𝟙 a) ≫ Bicategory.whiskerLeft (f ≫ r) adj'.unit)
        (bicategoricalComp (Bicategory.whiskerLeft f (Bicategory.whiskerRight adj.counit r'))
          (𝟙 _))) := by bicategory
    _ = bicategoricalComp (𝟙 _) (bicategoricalComp
        (Bicategory.whiskerLeft (𝟙 a) adj'.unit ≫ Bicategory.whiskerRight adj.unit (f ≫ r'))
        (bicategoricalComp (Bicategory.whiskerLeft f (Bicategory.whiskerRight adj.counit r'))
          (𝟙 _))) := by rw [Bicategory.whisker_exchange]
    _ = bicategoricalComp adj'.unit (bicategoricalComp
        (Bicategory.whiskerRight (Bicategory.leftZigzag adj.unit adj.counit) r') (𝟙 _)) := by
        rw [Bicategory.leftZigzag]; bicategory
    _ = adj'.unit := by rw [adj.left_triangle]; bicategory

/-- Two right adjoints of `g` have counits related by the conjugate of `𝟙 g`. -/
theorem conjugateEquiv_whiskerRight_comp_counit {B : Type*} [Bicategory B] {a b : B}
    {g : a ⟶ b} {j j' : b ⟶ a} (adj : Bicategory.Adjunction g j)
    (adj' : Bicategory.Adjunction g j') :
    Bicategory.whiskerRight (Bicategory.conjugateEquiv adj' adj (𝟙 g)) g ≫ adj.counit =
      adj'.counit := by
  rw [Bicategory.conjugateEquiv_apply']
  calc _ = bicategoricalComp (𝟙 _) (bicategoricalComp
        (Bicategory.whiskerLeft j' (Bicategory.whiskerRight adj.unit g))
        (bicategoricalComp (Bicategory.whiskerRight adj'.counit (j ≫ g) ≫
          Bicategory.whiskerLeft (𝟙 b) adj.counit) (𝟙 _))) := by bicategory
    _ = bicategoricalComp (𝟙 _) (bicategoricalComp
        (Bicategory.whiskerLeft j' (Bicategory.whiskerRight adj.unit g))
        (bicategoricalComp (Bicategory.whiskerLeft (j' ≫ g) adj.counit ≫
          Bicategory.whiskerRight adj'.counit (𝟙 b)) (𝟙 _))) := by
        rw [Bicategory.whisker_exchange]
    _ = bicategoricalComp (𝟙 _) (bicategoricalComp
        (Bicategory.whiskerLeft j' (Bicategory.leftZigzag adj.unit adj.counit))
        adj'.counit) := by
        rw [Bicategory.leftZigzag]; bicategory
    _ = adj'.counit := by rw [adj.left_triangle]; bicategory

/-- The initial simplicial set has no simplices. -/
theorem isEmpty_initial_obj (n : SimplexCategoryᵒᵖ) : IsEmpty ((⊥_ SSet.{u}).obj n) :=
  ⟨fun x => PEmpty.elim ((initial.to empty.{u}).app n x)⟩

/-- A rigidification of the initial simplicial set has no objects: it maps to the simplicial
category on the empty linear order. -/
theorem isEmpty_carrier_of_initial (R : Rigidification (⊥_ SSet.{u})) : IsEmpty R.carrier :=
  ⟨fun c => ((R.desc (E := SimplicialThickening (ULift.{u} (Fin 0))) (initial.to _)).obj
    c).as.down.elim0⟩

end ExactSequenceSanity

open ExactSequenceSanity

/-- Characterisation: a `λ`-filtered simplicial set is `κ`-filtered for `κ ≤ λ`. -/
theorem IsCardinalFilteredShape.mono {κ l : Cardinal.{w}} [Fact κ.IsRegular] [Fact l.IsRegular]
    (hκ : κ ≤ l) {K : SSet.{u}} (h : IsCardinalFilteredShape l K) :
    IsCardinalFilteredShape κ K := by
  obtain ⟨C, hq, f, hf, hC⟩ := h
  exact ⟨C, hq, f, hf, hC.of_le hκ⟩

/-- Characterisation: a `κ`-filtered simplicial set is categorically equivalent to a nonempty
∞-category (the empty diagram extends over its cone). -/
theorem IsCardinalFilteredShape.exists_nonempty {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {K : SSet.{u}} (h : IsCardinalFilteredShape κ K) :
    ∃ (C : SSet.{u}) (f : K ⟶ C), IsWeakCategoricalEquivalence f ∧ Nonempty (C _⦋0⦌) := by
  obtain ⟨C, _, f, hf, hC⟩ := h
  exact ⟨C, f, hf, hC.nonempty⟩

/-- Non-example: the empty simplicial set is not `κ`-filtered.  A `κ`-filtered ∞-category has a
vertex, the value of an extension of the empty diagram at the cone point, and no categorical
equivalence leads from the empty simplicial set to a simplicial set with a vertex: on the
homotopy categories of the rigidifications it would be an essentially surjective functor from
the empty category. -/
theorem not_isCardinalFilteredShape_initial (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    ¬ IsCardinalFilteredShape κ (⊥_ SSet.{u}) := by
  intro h
  obtain ⟨C, f, hf, ⟨z⟩⟩ := h.exists_nonempty
  obtain ⟨a, -⟩ := hf.essSurj.mem_essImage (ho ((rigidification C).obj z))
  exact (isEmpty_carrier_of_initial (rigidification (⊥_ SSet.{u}))).false a

/-- Characterisation: the identity is `κ`-continuous. -/
theorem preservesCardinalFilteredColimits_id (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : SSet.{u}) :
    PreservesCardinalFilteredColimits κ (𝟙 X) := by
  intro K _ p c _ hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩

/-- Characterisation: a `κ`-continuous functor is `λ`-continuous for `κ ≤ λ` (there are fewer
`λ`-filtered diagrams); false for ⸢preserves `κ`-small colimits⸣. -/
theorem PreservesCardinalFilteredColimits.mono {κ l : Cardinal.{w}} [Fact κ.IsRegular]
    [Fact l.IsRegular] (hκ : κ ≤ l) {X Y : SSet.{u}} {F : X ⟶ Y} (h : PreservesCardinalFilteredColimits κ F) :
    PreservesCardinalFilteredColimits l F :=
  fun K hK p c hKl hc => h K hK p c (hKl.mono hκ) hc

/-- Agreement: a functor preserving small colimits is `κ`-continuous. -/
theorem PreservesSmallColimits.preservesCardinalFilteredColimits {X Y : SSet.{u}} {F : X ⟶ Y}
    (h : PreservesSmallColimits.{w} F) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    PreservesCardinalFilteredColimits κ F :=
  fun K hK p c _ hc => h K hK p c hc

/-- Characterisation: precomposition with a cofiber `g` reflects isomorphisms of `Mor`-functors
(it is faithful as well as full). -/
theorem IsCofiberUniversal.nonempty_iso {Obj : SSet.{u} → Prop}
    {Mor : ∀ X Y : SSet.{u}, (X ⟶ Y) → Prop} {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : IsCofiberUniversal Obj Mor f g) {E : SSet.{u}} (hE : Obj E)
    {G G' : ((ihom C).obj E) _⦋0⦌} (hG : Mor _ _ (homOfVertex G)) (hG' : Mor _ _ (homOfVertex G'))
    (e : (hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G) ≅
      (hoFunctor.map ((pre g).app E)).toFunctor.obj (hoObj G')) :
    Nonempty (hoObj G ≅ hoObj G') := by
  obtain ⟨a, ha⟩ := ((h E hE).1 G G' hG hG').2 e.hom
  obtain ⟨b, hb⟩ := ((h E hE).1 G' G hG' hG).2 e.inv
  refine ⟨⟨a, b, ((h E hE).1 G G hG hG).1 ?_, ((h E hE).1 G' G' hG' hG').1 ?_⟩⟩
  · rw [Functor.map_comp, ha, hb, e.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, ha, hb, e.inv_hom_id, CategoryTheory.Functor.map_id]

/-- Degenerate case: for `κ = 0` no diagram is `κ`-small, so every ∞-category has `0`-small
colimits. -/
theorem hasCardinalSmallColimits_zero (X : SSet.{u}) :
    HasCardinalSmallColimits (0 : Cardinal.{w}) X :=
  fun _ _ hK => absurd hK (by simp)

/-- Degenerate case: every functor preserves `0`-small colimits. -/
theorem preservesCardinalSmallColimits_zero {X Y : SSet.{u}} (F : X ⟶ Y) :
    PreservesCardinalSmallColimits (0 : Cardinal.{w}) F :=
  fun _ _ _ hK _ => absurd hK (by simp)

/-- Non-instance: the empty ∞-category is not an object of `Cat∞^ex(κ)`. -/
theorem not_catExObj_empty (κ : Cardinal.{w}) : ¬ CatEx.Obj κ empty.{u} :=
  fun h => not_isStableCategory_empty h.1

/-- `Δ[0]` is a quasi-category. -/
instance exactSanity_quasicategory_stdSimplex_zero : (Δ[0] : SSet.{u}).Quasicategory :=
  ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, sub_point _ _⟩⟩

/-- Degenerate case: the zero ∞-category `Δ[0]` is stable. -/
theorem isStableCategory_stdSimplex_zero : IsStableCategory (Δ[0] : SSet.{u}) where
  quasicategory := inferInstance
  exists_zero := ⟨yonedaEquiv (𝟙 _), zero_point _⟩
  exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f, zero_point _,
    isPullbackSquare_point _ _⟩
  exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
    .compId g'', zero_point _, isPushoutSquare_point _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
    iff_of_true (isPullbackSquare_point τ₁ τ₂) (isPushoutSquare_point τ₁ τ₂)

/-- Degenerate case: the identity of `Δ[0]` is exact. -/
theorem isExactFunctor_id_stdSimplex_zero : IsExactFunctor (𝟙 (Δ[0] : SSet.{u})) :=
  ⟨fun _ _ => zero_point _, fun _ _ _ _ _ _ _ _ _ _ _ _ => isPushoutSquare_point _ _⟩

/-- Degenerate case: the identity of `Δ[0]` is fully faithful. -/
theorem isFullyFaithfulMap_id_stdSimplex_zero : IsFullyFaithfulMap (𝟙 (Δ[0] : SSet.{u})) := by
  refine ⟨Subcomplex.lift (𝟙 _) ?_, Subcomplex.lift_ι _ _,
    isWeakCategoricalEquivalence_of_inverse _ (Subcomplex.ι _) (Subcomplex.lift_ι _ _) ?_⟩
  · rintro n _ ⟨σ, rfl⟩ f
    exact ⟨_, ⟨Iso.refl _⟩⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Degenerate case: `𝟙 : Δ[0] ⟶ Δ[0]` is a cofiber of `𝟙 : Δ[0] ⟶ Δ[0]` among exact functors
(an exact functor out of `Δ[0]` hits a zero object). -/
theorem isCofiberUniversal_id_stdSimplex_zero (Obj : SSet.{u} → Prop) :
    IsCofiberUniversal Obj (fun _ _ F => IsExactFunctor F) (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) := by
  intro E _
  have hΦ : hoFunctor.map ((pre (𝟙 (Δ[0] : SSet.{u}))).app E) = 𝟙 _ := by
    rw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact ⟨fun _ _ _ _ => bijective_map_of_eq_id _ hΦ _ _, fun G' hG' =>
    ⟨fun _ => ⟨G', hG', ⟨isoObjOfEqId _ hΦ _⟩⟩, fun _ _ => hG'.1 _ (zero_point _)⟩⟩

end SSet

noncomputable section

namespace SSet.ExactSequenceSanity.InitialZero

theorem mapEq {a b b' c : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'}
    {g' : b' ⟶ c} (h : f ≫ g = f' ≫ g') :
    SSet.stdSimplex.{u}.map f ≫ SSet.stdSimplex.map g =
      SSet.stdSimplex.map f' ≫ SSet.stdSimplex.map g' :=
  (SSet.stdSimplex.{u}.map_comp f g).symm.trans
    ((congrArg (fun k => SSet.stdSimplex.{u}.map k) h).trans (SSet.stdSimplex.map_comp f' g'))

theorem mapEqId {a b : SimplexCategory} {f : a ⟶ b} {g : b ⟶ a} (h : f ≫ g = 𝟙 a) :
    SSet.stdSimplex.{u}.map f ≫ SSet.stdSimplex.map g = 𝟙 _ :=
  (SSet.stdSimplex.{u}.map_comp f g).symm.trans
    ((congrArg (fun k => SSet.stdSimplex.{u}.map k) h).trans (SSet.stdSimplex.map_id a))

/-- The collapse `Δ[1] ⟶ Δ[0]`. -/
abbrev c1 : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

theorem e1 : (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ := by
  apply mapEqId; ext i; fin_cases i <;> rfl
theorem e2 : (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ := by
  apply mapEqId; ext i; fin_cases i <;> rfl
theorem e3 : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ := by
  apply mapEqId; ext i; fin_cases i <;> rfl
theorem e4 : (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ := by
  apply mapEqId; ext i; fin_cases i <;> rfl
theorem e5 : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 =
    c1 ≫ stdSimplex.δ 0 := by
  apply mapEq; ext i; fin_cases i <;> rfl
theorem e6 : (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 =
    c1 ≫ stdSimplex.δ 1 := by
  apply mapEq; ext i; fin_cases i <;> rfl
theorem f1 : (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ 2 =
    stdSimplex.δ 2 ≫ stdSimplex.δ 3 := by
  apply mapEq; ext i; fin_cases i <;> rfl
theorem f2 : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ 2 =
    stdSimplex.δ 1 ≫ stdSimplex.δ 0 := by
  apply mapEq; ext i; fin_cases i <;> rfl
theorem f3 : (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ 2 =
    stdSimplex.δ 1 ≫ stdSimplex.δ 1 := by
  apply mapEq; ext i; fin_cases i <;> rfl
theorem f4 : (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ 1 =
    stdSimplex.δ 1 ≫ stdSimplex.δ 3 := by
  apply mapEq; ext i; fin_cases i <;> rfl
theorem f5 : (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ 1 =
    stdSimplex.δ 0 ≫ stdSimplex.δ 0 := by
  apply mapEq; ext i; fin_cases i <;> rfl
theorem g1 : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ 1 =
    stdSimplex.δ 1 ≫ stdSimplex.δ 2 := by
  apply mapEq; ext i; fin_cases i <;> rfl
theorem g2 : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ 1 =
    stdSimplex.δ 0 ≫ stdSimplex.δ 0 := by
  apply mapEq; ext i; fin_cases i <;> rfl

theorem vtx0 : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
    const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← yonedaEquiv_symm_zero]; apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]; apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]; rfl
theorem vtx1 : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
    const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [← yonedaEquiv_symm_zero]; apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]; apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]; rfl

theorem face {X : SSet.{u}} {a b c d : SSet.{u}} {p : a ⟶ b} {q : b ⟶ d}
    {p' : a ⟶ c} {q' : c ⟶ d} {σ : d ⟶ X} {f : c ⟶ X} (h : p ≫ q = p' ≫ q')
    (hf : q' ≫ σ = f) : p ≫ q ≫ σ = p' ≫ f := by
  rw [← Category.assoc, h, Category.assoc, hf]

variable {E : SSet.{u}}

/-- Transpose of a family. -/
def tr {A K : SSet.{u}} (m : A ⟶ (ihom K).obj E) : K ⟶ (ihom A).obj E :=
  curry ((β_ A K).hom ≫ uncurry m)

theorem tr_tr {A K : SSet.{u}} (m : A ⟶ (ihom K).obj E) : tr (tr m) = m := by
  simp only [tr, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
    Category.id_comp, curry_uncurry]

theorem tr_comp {A' A K : SSet.{u}} (j : A' ⟶ A) (m : A ⟶ (ihom K).obj E) :
    tr (j ≫ m) = tr m ≫ (pre j).app E := by
  simp only [tr, curry_pre_app, uncurry_natural_left]
  rw [BraidedCategory.braiding_naturality_left_assoc]

theorem comp_tr {A K' K : SSet.{u}} (k : K' ⟶ K) (m : A ⟶ (ihom K).obj E) :
    k ≫ tr m = tr (m ≫ (pre k).app E) := by
  have := tr_comp (E := E) k (tr m)
  rw [tr_tr] at this
  rw [← this, tr_tr]

/-- Constant families. -/
def diag (A : SSet.{u}) : E ⟶ (ihom A).obj E := curry (snd A E)

theorem diag_pre {A' A : SSet.{u}} (j : A' ⟶ A) :
    diag A ≫ (pre j).app E = diag (E := E) A' := by
  simp only [diag, curry_pre_app, whiskerRight_snd]

/-- A constant vertex. -/
def cst (A : SSet.{u}) (a : E _⦋0⦌) : Δ[0] ⟶ (ihom A).obj E := yonedaEquiv.symm a ≫ diag A

theorem cst_pre {A' A : SSet.{u}} (j : A' ⟶ A) (a : E _⦋0⦌) :
    cst A a ≫ (pre j).app E = cst A' a := by
  rw [cst, Category.assoc, diag_pre]; rfl

theorem uncurry_cst (A : SSet.{u}) (a : E _⦋0⦌) : uncurry (cst A a) = const a := by
  rw [cst, diag, uncurry_natural_left, uncurry_curry, whiskerLeft_snd, yonedaEquiv_symm_zero,
    comp_const]

/-- Evaluation at a vertex of `Δ[1]`. -/
abbrev ev (k : Fin 2) : (ihom Δ[1]).obj E ⟶ E :=
  lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) ≫ (ihom.ev Δ[1]).app E

theorem uncurry_δ_tr {A : SSet.{u}} (m : A ⟶ (ihom Δ[1]).obj E) (k' k : Fin 2)
    (hk : (stdSimplex.δ k' : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = const (stdSimplex.obj₀Equiv.symm k)) :
    uncurry (stdSimplex.δ k' ≫ tr m) = fst A Δ[0] ≫ m ≫ ev k := by
  rw [uncurry_natural_left, tr, uncurry_curry, uncurry_eq]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [hk]
  · simp

theorem endpoint_iff {A : SSet.{u}} (m : A ⟶ (ihom Δ[1]).obj E) (k' k : Fin 2)
    (hk : (stdSimplex.δ k' : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = const (stdSimplex.obj₀Equiv.symm k))
    (a : E _⦋0⦌) : stdSimplex.δ k' ≫ tr m = cst A a ↔ m ≫ ev k = const a := by
  constructor
  · intro h
    have h' := congrArg uncurry h
    rw [uncurry_δ_tr m k' k hk, uncurry_cst] at h'
    have := congrArg (fun g => lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ g) h'
    simpa using this
  · intro h
    apply uncurry_injective
    rw [uncurry_δ_tr m k' k hk, uncurry_cst, h, comp_const]

/-- A family of maps `a ⟶ b` from a map with endpoints. -/
def homLift {A : SSet.{u}} (a b : E _⦋0⦌) (n : A ⟶ (ihom Δ[1]).obj E)
    (h1 : stdSimplex.δ 1 ≫ tr n = cst A a) (h0 : stdSimplex.δ 0 ≫ tr n = cst A b) :
    A ⟶ homSpace E a b :=
  pullback.lift n (stdSimplex.isTerminalObj₀.from A) (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, comp_const]
      exact (endpoint_iff n 1 0 vtx0 a).1 h1
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, comp_const]
      exact (endpoint_iff n 0 1 vtx1 b).1 h0)

theorem homLift_fst {A : SSet.{u}} (a b : E _⦋0⦌) (n : A ⟶ (ihom Δ[1]).obj E) (h1 h0) :
    homLift a b n h1 h0 ≫ pullback.fst _ _ = n := pullback.lift_fst _ _ _

/-- `homLift` from an edge of `E^A`. -/
def homLiftE {A : SSet.{u}} (a b : E _⦋0⦌) (e : Δ[1] ⟶ (ihom A).obj E)
    (h1 : stdSimplex.δ 1 ≫ e = cst A a) (h0 : stdSimplex.δ 0 ≫ e = cst A b) :
    A ⟶ homSpace E a b :=
  homLift a b (tr e) (by rw [tr_tr]; exact h1) (by rw [tr_tr]; exact h0)

theorem homLiftE_fst {A : SSet.{u}} (a b : E _⦋0⦌) (e : Δ[1] ⟶ (ihom A).obj E) (h1 h0) :
    homLiftE a b e h1 h0 ≫ pullback.fst _ _ = tr e := pullback.lift_fst _ _ _

theorem ends {A : SSet.{u}} {a b : E _⦋0⦌} (t : A ⟶ homSpace E a b) :
    stdSimplex.δ 1 ≫ tr (t ≫ pullback.fst _ _) = cst A a ∧
      stdSimplex.δ 0 ≫ tr (t ≫ pullback.fst _ _) = cst A b := by
  have w : pullback.fst _ _ ≫ lift (ev (E := E) 0) (ev 1) =
      pullback.snd _ _ ≫ lift (const (X := Δ[0]) a) (const b) := pullback.condition
  have w0 := congrArg (· ≫ fst E E) w
  have w1 := congrArg (· ≫ snd E E) w
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at w0 w1
  exact ⟨(endpoint_iff _ 1 0 vtx0 a).2 ((Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) w0).trans (comp_const _ _))),
    (endpoint_iff _ 0 1 vtx1 b).2 ((Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) w1).trans (comp_const _ _)))⟩

theorem exists_lift {H : SSet.{u}} (h : trivialFibrations (toUnit H)) {A B : SSet.{u}}
    (j : A ⟶ B) [Mono j] (t : A ⟶ H) : ∃ t' : B ⟶ H, j ≫ t' = t := by
  have := h j (MorphismProperty.monomorphisms.infer_property j)
  have sq : CommSq t j (toUnit H) (toUnit B) := ⟨toUnit_unique _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

theorem fill21 {X : SSet.{u}} [X.Quasicategory] (f g : Δ[1] ⟶ X)
    (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 1 ≫ g) :
    ∃ σ : Δ[2] ⟶ X, stdSimplex.δ 2 ≫ σ = f ∧ stdSimplex.δ 0 ≫ σ = g := by
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (horn₂₁.isPushout.desc f g h)
  refine ⟨σ, ?_, ?_⟩
  · rw [← horn.ι_ι 1 2 (by decide), Category.assoc, ← hσ]
    exact horn₂₁.isPushout.inl_desc _ _ _
  · rw [← horn.ι_ι 1 0 (by decide), Category.assoc, ← hσ]
    exact horn₂₁.isPushout.inr_desc _ _ _

theorem fill32 {X : SSet.{u}} [X.Quasicategory] (f₀ f₁ f₃ : Δ[2] ⟶ X)
    (h₀₂ : stdSimplex.δ 2 ≫ f₁ = stdSimplex.δ 1 ≫ f₃)
    (h₁₂ : stdSimplex.δ 2 ≫ f₀ = stdSimplex.δ 0 ≫ f₃)
    (h₂₃ : stdSimplex.δ 0 ≫ f₀ = stdSimplex.δ 0 ≫ f₁) :
    ∃ σ : Δ[3] ⟶ X, stdSimplex.δ 0 ≫ σ = f₀ ∧ stdSimplex.δ 1 ≫ σ = f₁ ∧
      stdSimplex.δ 3 ≫ σ = f₃ := by
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (n := 3) (i := 2) (by decide) (by decide)
    (horn₃₂.desc f₀ f₁ f₃ h₀₂ h₁₂ h₂₃)
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [← horn.ι_ι 2 0 (by decide), Category.assoc, ← hσ]; exact horn₃₂.ι₀_desc ..
  · rw [← horn.ι_ι 2 1 (by decide), Category.assoc, ← hσ]; exact horn₃₂.ι₁_desc ..
  · rw [← horn.ι_ι 2 3 (by decide), Category.assoc, ← hσ]; exact horn₃₂.ι₃_desc ..

theorem fill31 {X : SSet.{u}} [X.Quasicategory] (f₀ f₂ f₃ : Δ[2] ⟶ X)
    (h₁₂ : stdSimplex.δ 2 ≫ f₀ = stdSimplex.δ 0 ≫ f₃)
    (h₁₃ : stdSimplex.δ 1 ≫ f₀ = stdSimplex.δ 0 ≫ f₂)
    (h₂₃ : stdSimplex.δ 2 ≫ f₂ = stdSimplex.δ 2 ≫ f₃) :
    ∃ σ : Δ[3] ⟶ X, stdSimplex.δ 0 ≫ σ = f₀ ∧ stdSimplex.δ 2 ≫ σ = f₂ ∧
      stdSimplex.δ 3 ≫ σ = f₃ := by
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (n := 3) (i := 1) (by decide) (by decide)
    (horn₃₁.desc f₀ f₂ f₃ h₁₂ h₁₃ h₂₃)
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [← horn.ι_ι 1 0 (by decide), Category.assoc, ← hσ]; exact horn₃₁.ι₀_desc ..
  · rw [← horn.ι_ι 1 2 (by decide), Category.assoc, ← hσ]; exact horn₃₁.ι₂_desc ..
  · rw [← horn.ι_ι 1 3 (by decide), Category.assoc, ← hσ]; exact horn₃₁.ι₃_desc ..

/-- An edge `a ⟶ b` of `E^{Δ[0]}` from a contractible mapping space. -/
theorem exists_edge {a b : E _⦋0⦌} (h : trivialFibrations (toUnit (homSpace E a b))) :
    ∃ e : Δ[1] ⟶ (ihom Δ[0]).obj E, stdSimplex.δ 1 ≫ e = cst Δ[0] a ∧
      stdSimplex.δ 0 ≫ e = cst Δ[0] b := by
  obtain ⟨t, -⟩ := exists_lift h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (Subcomplex.isInitialBot.to _)
  exact ⟨_, ends t⟩

/-- `∂Δ[1]` as the union of its two vertices. -/
theorem bsq : Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{u}).Subcomplex) (stdSimplex.face {0})
    (stdSimplex.face {1}) (stdSimplex.face {0} ⊔ stdSimplex.face {1}) where
  sup_eq := rfl
  inf_eq := by rw [stdSimplex.face_inter_face]; convert stdSimplex.face_empty 1 using 2; decide

/-- The square of a family `m` of maps, read on `K ⟶ Δ[1] × Δ[1]`. -/
def sq {K : SSet.{u}} (m : Δ[1] ⟶ (ihom Δ[1]).obj E) (p q : K ⟶ Δ[1]) :
    K ⟶ (ihom Δ[0]).obj E :=
  tr (curry (fst K Δ[0] ≫ lift p q ≫ uncurry m))

theorem sq_comp {K' K : SSet.{u}} (m : Δ[1] ⟶ (ihom Δ[1]).obj E) (p q : K ⟶ Δ[1])
    (φ : K' ⟶ K) : φ ≫ sq m p q = sq m (φ ≫ p) (φ ≫ q) := by
  simp only [sq, comp_tr, curry_pre_app, whiskerRight_fst_assoc, comp_lift_assoc]

theorem sq_end (m : Δ[1] ⟶ (ihom Δ[1]).obj E) (d : Δ[0] ⟶ Δ[1]) :
    sq m (𝟙 _) (c1 ≫ d) = tr (d ≫ m) := by
  rw [sq]; congr 1; apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, ← Category.assoc]; congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, lift_snd, whiskerLeft_snd, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem sq_vert (m : Δ[1] ⟶ (ihom Δ[1]).obj E) (d : Δ[0] ⟶ Δ[1]) (k : Fin 2)
    (hk : d = const (stdSimplex.obj₀Equiv.symm k)) (a : E _⦋0⦌) (hm : m ≫ ev k = const a) :
    sq m (c1 ≫ d) (𝟙 _) = c1 ≫ cst Δ[0] a := by
  have h1 : lift (c1 ≫ d) (𝟙 Δ[1]) ≫ (Δ[1] ◁ m) =
      m ≫ lift (const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [hk, comp_const]
  have h2 : lift (c1 ≫ d) (𝟙 Δ[1]) ≫ uncurry m = const a := by
    rw [uncurry_eq, ← Category.assoc, h1, Category.assoc]; exact hm
  apply uncurry_injective
  rw [sq, tr, uncurry_curry, uncurry_curry, uncurry_natural_left, uncurry_cst, comp_const, h2,
    comp_const, comp_const]

theorem isHomTerminal_of_isHomInitial [E.Quasicategory] {v z : E _⦋0⦌}
    (hv : IsHomInitial E v) (hz : IsZeroVertex E z) : IsHomTerminal E v := by
  obtain ⟨i, hi1, hi0⟩ := exists_edge (hv z)
  obtain ⟨r, hr1, hr0⟩ := exists_edge (hz.1 v)
  obtain ⟨τ, hτ2, hτ0⟩ := fill21 i r (hi0.trans hr1.symm)
  have hc1 : stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ τ = cst Δ[0] v := by rw [face g1 hτ2, hi1]
  have hc0 : stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ τ = cst Δ[0] v := by rw [face g2 hτ0, hr0]
  have hid : ∀ d : (Δ[0] : SSet.{u}) ⟶ Δ[1], d ≫ c1 ≫ cst Δ[0] v = cst (E := E) Δ[0] v :=
    fun d => by rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (d ≫ c1) (𝟙 _),
      Category.id_comp]
  let pc : Δ[0] ⟶ homSpace E v v :=
    homLiftE v v (stdSimplex.δ 1 ≫ τ) hc1 hc0
  let pid : Δ[0] ⟶ homSpace E v v :=
    homLiftE v v (c1 ≫ cst Δ[0] v) (hid _) (hid _)
  obtain ⟨tt, htt⟩ := exists_lift (hv v) (stdSimplex.face {0} ⊔ stdSimplex.face {1} :
    (Δ[1] : SSet.{u}).Subcomplex).ι (bsq.isPushout.desc ((stdSimplex.faceSingletonIso 0).inv ≫ pc)
      ((stdSimplex.faceSingletonIso 1).inv ≫ pid) (Subcomplex.isInitialBot.hom_ext _ _))
  have k0 : stdSimplex.δ 1 ≫ tt = pc := by
    rw [← stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ, ← Subcomplex.homOfLE_ι bsq.le₂₄,
      Category.assoc, Category.assoc, htt, bsq.isPushout.inl_desc, Iso.hom_inv_id_assoc]
  have k1 : stdSimplex.δ 0 ≫ tt = pid := by
    rw [← stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ, ← Subcomplex.homOfLE_ι bsq.le₃₄,
      Category.assoc, Category.assoc, htt, bsq.isPushout.inr_desc, Iso.hom_inv_id_assoc]
  set m := tt ≫ pullback.fst _ _ with hm
  have hm1 : stdSimplex.δ 1 ≫ m = tr (stdSimplex.δ 1 ≫ τ) := by
    rw [hm]; exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) k0).trans (homLiftE_fst ..))
  have hm0 : stdSimplex.δ 0 ≫ m = tr (c1 ≫ cst Δ[0] v) := by
    rw [hm]; exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) k1).trans (homLiftE_fst ..))
  have me0 : m ≫ ev 0 = const v := (endpoint_iff _ 1 0 vtx0 v).1 (ends tt).1
  have me1 : m ≫ ev 1 = const v := (endpoint_iff _ 0 1 vtx1 v).1 (ends tt).2
  have T12 : stdSimplex.δ 2 ≫ sq m (stdSimplex.σ 1) (stdSimplex.σ 0) = stdSimplex.δ 1 ≫ τ := by
    rw [sq_comp, e1, e6, sq_end, hm1, tr_tr]
  have T10 : stdSimplex.δ 0 ≫ sq m (stdSimplex.σ 1) (stdSimplex.σ 0) = c1 ≫ cst Δ[0] v := by
    rw [sq_comp, e5, e3, sq_vert m _ 1 vtx1 v me1]
  have T11 : stdSimplex.δ 1 ≫ sq m (stdSimplex.σ 1) (stdSimplex.σ 0) = sq m (𝟙 _) (𝟙 _) := by
    rw [sq_comp, e2, e4]
  have T22 : stdSimplex.δ 2 ≫ sq m (stdSimplex.σ 0) (stdSimplex.σ 1) = c1 ≫ cst Δ[0] v := by
    rw [sq_comp, e6, e1, sq_vert m _ 0 vtx0 v me0]
  have T20 : stdSimplex.δ 0 ≫ sq m (stdSimplex.σ 0) (stdSimplex.σ 1) = c1 ≫ cst Δ[0] v := by
    rw [sq_comp, e3, e5, sq_end, hm0, tr_tr]
  have T21 : stdSimplex.δ 1 ≫ sq m (stdSimplex.σ 0) (stdSimplex.σ 1) = sq m (𝟙 _) (𝟙 _) := by
    rw [sq_comp, e4, e2]
  obtain ⟨S, hS0, hS1, hS3⟩ := fill32 (stdSimplex.σ 1 ≫ r) (sq m (stdSimplex.σ 1) (stdSimplex.σ 0))
    τ T12 (by rw [← Category.assoc, e1, Category.id_comp, hτ0])
    (by rw [T10, ← Category.assoc, e5, Category.assoc, hr0])
  have ρ2 : stdSimplex.δ 2 ≫ stdSimplex.δ 2 ≫ S = i := by rw [face f1 hS3, hτ2]
  have ρ0 : stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ S = r := by
    rw [face f2 hS0, ← Category.assoc, e2, Category.id_comp]
  have ρ1 : stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ S = sq m (𝟙 _) (𝟙 _) := by rw [face f3 hS1, T11]
  intro w A B j hj
  have : Mono j := hj
  refine ⟨fun {t _} _ => ⟨?_⟩⟩
  let πA := (pre (stdSimplex.isTerminalObj₀.from A)).app E
  let πB := (pre (stdSimplex.isTerminalObj₀.from B)).app E
  have hπ : πB ≫ (pre j).app E = πA := by
    simp only [πA, πB, ← NatTrans.comp_app, ← pre_map]
    rw [stdSimplex.isTerminalObj₀.hom_ext (j ≫ _) (stdSimplex.isTerminalObj₀.from A)]
  have cA : ∀ a, cst Δ[0] a ≫ πA = cst A a := fun a => cst_pre _ a
  have cB : ∀ a, cst Δ[0] a ≫ πB = cst B a := fun a => cst_pre _ a
  obtain ⟨hα1, hα0⟩ := ends t
  set α := tr (t ≫ pullback.fst _ _) with hα
  obtain ⟨P, hP0, hP1, hP3⟩ := fill32 (sq m (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ πA)
    (stdSimplex.σ 1 ≫ α) (stdSimplex.σ 1 ≫ α)
    (by rw [← Category.assoc, e1, ← Category.assoc, e2])
    (by rw [← Category.assoc, T22, ← Category.assoc, e5]; simp only [Category.assoc, cA, hα0])
    (by rw [← Category.assoc, T20, ← Category.assoc, e5]; simp only [Category.assoc, cA, hα0])
  have P2 : stdSimplex.δ 2 ≫ stdSimplex.δ 2 ≫ P = α := by
    rw [face f1 hP3, ← Category.assoc, e1, Category.id_comp]
  have P0 : stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ P = sq m (𝟙 _) (𝟙 _) ≫ πA := by
    rw [face f2 hP0, ← Category.assoc, T21]
  have P1 : stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ P = α := by
    rw [face f3 hP1, ← Category.assoc, e2, Category.id_comp]
  obtain ⟨K, hK2, hK0⟩ := fill21 α (i ≫ πA) (by rw [hα0, ← Category.assoc, hi1, cA])
  obtain ⟨S', hS'0, hS'2, hS'3⟩ := fill31 (stdSimplex.δ 2 ≫ S ≫ πA) (stdSimplex.δ 2 ≫ P) K
    (by rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 2), ρ2, hK0])
    (by rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 1), ρ1, P0])
    (by rw [P2, hK2])
  have Q2 : stdSimplex.δ 2 ≫ stdSimplex.δ 1 ≫ S' = stdSimplex.δ 1 ≫ K := face f4 hS'3
  have Q0 : stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ S' = r ≫ πA := by
    rw [face f5 hS'0, ← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 0), ρ0]
  have Q1 : stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ S' = α := by rw [face f3.symm hS'2, P1]
  have eK1 : stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ K = cst A w := by rw [face g1 hK2, hα1]
  have eK0 : stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ K = cst A z := by
    rw [face g2 hK0, ← Category.assoc, hi0, cA]
  obtain ⟨te, hte⟩ := exists_lift (hz.2 w) j
    (homLiftE w z (stdSimplex.δ 1 ≫ K) eK1 eK0)
  obtain ⟨he1, he0⟩ := ends te
  have hep : tr (te ≫ pullback.fst _ _) ≫ (pre j).app E = stdSimplex.δ 1 ≫ K := by
    exact (tr_comp _ _).symm.trans ((congrArg tr ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) hte).trans (homLiftE_fst ..)))).trans (tr_tr _))
  have hLP : HasLiftingProperty Λ[2, 1].ι ((pre j).app E) :=
    mem_innerFibrations _ _ (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide)
      (by decide))
  have top_w : stdSimplex.δ 0 ≫ tr (te ≫ pullback.fst _ _) = stdSimplex.δ 1 ≫ r ≫ πB := by
    rw [he0, ← Category.assoc, hr1, cB]
  have csq : CommSq (horn₂₁.isPushout.desc _ _ top_w) Λ[2, 1].ι ((pre j).app E)
      (stdSimplex.δ 1 ≫ S') := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [horn₂₁.isPushout.inl_desc_assoc, hep, ← Category.assoc, horn.ι_ι, Q2]
    · rw [horn₂₁.isPushout.inr_desc_assoc, Category.assoc, hπ, ← Category.assoc, horn.ι_ι,
        Q0]⟩
  have L2 : stdSimplex.δ 2 ≫ csq.lift = tr (te ≫ pullback.fst _ _) := by
    rw [← horn.ι_ι 1 2 (by decide), Category.assoc, csq.fac_left]
    exact horn₂₁.isPushout.inl_desc _ _ _
  have L0 : stdSimplex.δ 0 ≫ csq.lift = r ≫ πB := by
    rw [← horn.ι_ι 1 0 (by decide), Category.assoc, csq.fac_left]
    exact horn₂₁.isPushout.inr_desc _ _ _
  have hβ : (stdSimplex.δ 1 ≫ csq.lift) ≫ (pre j).app E = α := by
    rw [Category.assoc, csq.fac_right, Q1]
  have hb1 : stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ csq.lift = cst B w := by rw [face g1 L2, he1]
  have hb0 : stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ csq.lift = cst B v := by
    rw [face g2 L0, ← Category.assoc, hr0, cB]
  refine ⟨{ l := homLiftE w v (stdSimplex.δ 1 ≫ csq.lift) hb1 hb0
            fac_left := ?_
            fac_right := toUnit_unique _ _ }⟩
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (homLiftE_fst ..)).trans
      ((comp_tr _ _).trans ((congrArg tr hβ).trans (by rw [hα]; exact tr_tr _))))
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- In a stable ∞-category every initial vertex is a zero object. -/
theorem initialIsZero (E : SSet.{u}) (hE : IsStableCategory E) (v : E _⦋0⦌)
    (hv : IsHomInitial E v) : IsZeroVertex E v := by
  haveI := hE.quasicategory
  obtain ⟨z, hz⟩ := hE.exists_zero
  exact ⟨hv, isHomTerminal_of_isHomInitial hv hz⟩

/-- A map `f : X ⟶ Y` induces maps of path spaces. -/
def homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

instance {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) : IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{u})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

/-- Contractibility (`toUnit` a trivial fibration) is invariant under isomorphism. -/
theorem trivialFibrations_toUnit_of_iso {H H' : SSet.{u}} (e : H ≅ H')
    (h : trivialFibrations (toUnit H)) : trivialFibrations (toUnit H') := by
  rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- Initial vertices are invariant under isomorphism. -/
theorem isHomInitial_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomInitial P v) : IsHomInitial Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  exact trivialFibrations_toUnit_of_iso (asIso (homSpaceMap e.hom v w)) (h w)

/-- The levels of the empty simplicial set are small. -/
theorem small_empty (n : SimplexCategoryᵒᵖ) : Small.{w} (empty.{u}.obj n) := by
  change Small.{w} PEmpty.{u + 1}
  exact Countable.toSmall _

/-- Exponentials with empty exponent are subterminal. -/
theorem sub_ihom_empty (Y : SSet.{u}) : Subterminal ((ihom empty.{u}).obj Y) :=
  fun _ _ _ => uncurry_injective (by ext _ ⟨x, _⟩; exact PEmpty.elim x)

/-- Exponentials with empty exponent are terminal. -/
def isTerminalIhomEmpty (Y : SSet.{u}) : IsTerminal ((ihom empty.{u}).obj Y) :=
  IsTerminal.ofUniqueHom (fun _ => curry (fst _ _ ≫ emptyDiagram Y))
    (fun _ _ => sub_ihom_empty Y _ _)

/-- A map from a terminal to a subterminal simplicial set is an isomorphism. -/
theorem isIso_of_isTerminal_of_sub {A P : SSet.{u}} (f : A ⟶ P) (hA : IsTerminal A)
    (hP : Subterminal P) : IsIso f :=
  ⟨hA.from P, hA.hom_ext _ _, hP _ _⟩

/-- A colimit cocone of the empty diagram has an initial apex. -/
theorem isHomInitial_coconeApex_of_empty {E : SSet.{u}} (p : empty.{u} ⟶ E)
    {c : (coconeSpace p) _⦋0⦌} (hc : IsColimitCocone c) : IsHomInitial E (coconeApex c) := by
  have : IsIso (lift ((ihom empty.{u}).map (E.evVertex 0)) ((ihom empty.{u}).map (E.evVertex 1)))
    := isIso_of_isTerminal_of_sub _ (isTerminalIhomEmpty _)
      (sub_tensor (sub_ihom_empty _) (sub_ihom_empty _))
  exact isHomInitial_of_iso (asIso (pullback.snd _ _ : coconeSpace p ⟶ E)) hc

/-- Cocone spaces in `Δ[0]` are subterminal. -/
theorem sub_coconeSpace {K : SSet.{u}} (p : K ⟶ Δ[0]) : Subterminal (coconeSpace p) :=
  sub_pullback (sub_ihom (sub_ihom sub_point)) sub_point

/-- The cocone of a diagram in `Δ[0]`. -/
def coconePoint {K : SSet.{u}} (p : K ⟶ Δ[0]) : Δ[0] ⟶ coconeSpace p :=
  pullback.lift (ptIhom (ptIhom (𝟙 _))) (𝟙 _)
    (sub_tensor (sub_ihom (sub_ihom sub_point)) (sub_ihom (sub_ihom sub_point)) _ _)

/-- Every cocone of a diagram in `Δ[0]` is a colimit cocone. -/
theorem isColimitCocone_point {K : SSet.{u}} (p : K ⟶ Δ[0]) (c : (coconeSpace p) _⦋0⦌) :
    IsColimitCocone c :=
  (terminal_initial (sub_coconeSpace p) (coconePoint p) c).2

/-- The zero ∞-category `Δ[0]` is presentable (`ℵ₀`, no generators: its object is the colimit
of the empty diagram). -/
theorem isPresentable_stdSimplex_zero : SSet.IsPresentable.{w} (Δ[0] : SSet.{u}) := by
  refine ⟨inferInstance, fun K _ p => ⟨yonedaEquiv (coconePoint p), isColimitCocone_point p _⟩,
    fun a b => ⟨homSpace Δ[0] a b, fun n => ?_, 𝟙 _, isWeakEquivalence_of_isIso _⟩,
    Cardinal.aleph0, ∅, Cardinal.isRegular_aleph0, Countable.toSmall _, fun _ h => h.elim,
    fun x => ⟨empty, small_empty, emptyDiagram _,
      yonedaEquiv (coconePoint _), fun k => PEmpty.elim k, isColimitCocone_point _ _,
      simplex_eq sub_point _ _⟩⟩
  have : Subsingleton ((homSpace (Δ[0] : SSet.{u}) a b).obj n) :=
    ⟨simplex_eq (n := n.unop.len) (sub_homSpace sub_point a b)⟩
  exact Countable.toSmall _

/-- The identity preserves small colimits. -/
theorem preservesSmallColimits_id (X : SSet.{u}) : PreservesSmallColimits.{w} (𝟙 X) := by
  intro K _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩

/-- `𝟙 : Δ[0] ⟶ Δ[0]` is a cofiber of `𝟙` in `Pr^L_St`. -/
theorem isCofiberUniversal_stdSimplex_zero_of :
    IsCofiberUniversal (fun E => SSet.IsPresentable.{w} E ∧ IsStableCategory E)
      (fun _ _ F => PreservesSmallColimits.{w} F) (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) := by
  intro E hE
  have hΦ : hoFunctor.map ((pre (𝟙 (Δ[0] : SSet.{u}))).app E) = 𝟙 _ := by
    rw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
  refine ⟨fun _ _ _ _ => bijective_map_of_eq_id _ hΦ _ _, fun G' hG' =>
    ⟨fun _ => ⟨G', hG', ⟨isoObjOfEqId _ hΦ _⟩⟩, fun _ a => ?_⟩⟩
  obtain ⟨c', hapex, -, hc'⟩ := hG' empty small_empty (emptyDiagram _)
    (yonedaEquiv (coconePoint _)) (isColimitCocone_point _ _)
  have hz := initialIsZero E hE.2 _ (isHomInitial_coconeApex_of_empty _ hc')
  rw [hapex] at hz
  convert hz using 2
  exact simplex_eq sub_point _ _

end SSet.ExactSequenceSanity.InitialZero

namespace SSet.ExactSequenceExample

open ThinSimplicialSets Opposite

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The chain `0 < 1 < 2 < ⋯`, lifted to the universe `u`. -/
abbrev Chain : Type u := ULift.{u} ℕ

/-- Example: the nerve of the chain `ℕ` is an `ℵ₀`-filtered ∞-category, as the chain is a
nonempty directed order. -/
theorem isCardinalFiltered_nerve_chain :
    InfinityCat.IsCardinalFiltered.{w} Cardinal.aleph0 (nerve Chain.{u}) :=
  InfinityCat.isCardinalFiltered_aleph0_nerve_iff.2 ⟨⟨⟨0⟩⟩, inferInstance⟩

/-- Example: the nerve of the chain `ℕ` is an `ℵ₀`-filtered simplicial set, through the identity
map. -/
theorem isCardinalFilteredShape_nerve_chain :
    IsCardinalFilteredShape.{w} Cardinal.aleph0 (nerve Chain.{u}) :=
  ⟨_, inferInstance, 𝟙 _, ExactSequenceSanity.isWeakCategoricalEquivalence_of_inverse _ (𝟙 _)
    (Category.id_comp _) (Category.id_comp _), isCardinalFiltered_nerve_chain⟩

/-- The example is not the degenerate one of a terminal object: no vertex of the nerve of the
chain lies above all vertices. -/
theorem not_exists_top_nerve_chain :
    ¬ ∃ a : (nerve Chain.{u}) _⦋0⦌,
      ∀ b : (nerve Chain.{u}) _⦋0⦌, nerveEquiv b ≤ nerveEquiv a := by
  rintro ⟨a, h⟩
  have hb := h (nerveEquiv.symm (⟨(nerveEquiv a).down + 1⟩ : Chain.{u}))
  rw [Equiv.apply_symm_apply] at hb
  exact Nat.not_succ_le_self _ hb

/-- Example that is not an ∞-category: the inner horn `Λ[2, 1]`, two edges `0 ⟶ 1 ⟶ 2` with no
composite, is a `κ`-filtered simplicial set for every `κ`.  The categorical equivalence is its
inclusion into the triangle `Δ[2]`, the nerve of `0 < 1 < 2`, which is not an isomorphism. -/
theorem isCardinalFilteredShape_horn (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalFilteredShape κ (Λ[2, 1] : SSet.{0}) :=
  ⟨nerve (ULift.{0} (Fin 3)), inferInstance, (horn.{0} 2 1).ι ≫ (stdSimplex.isoNerve 2).hom,
    DwyerKanSanity.isWeakCategoricalEquivalence_comp
      DwyerKanSanity.isWeakCategoricalEquivalence_horn_ι
      (DwyerKanSanity.isWeakCategoricalEquivalence_of_isIso _),
    InfinityCat.isCardinalFiltered_nerve_of_orderTop κ⟩

/-- The two notions differ on the horn: it is a `κ`-filtered simplicial set and not an
∞-category. -/
theorem isCardinalFilteredShape_horn_and_not_quasicategory (κ : Cardinal.{w})
    [Fact κ.IsRegular] :
    IsCardinalFilteredShape κ (Λ[2, 1] : SSet.{0}) ∧ ¬ (Λ[2, 1] : SSet.{0}).Quasicategory :=
  ⟨isCardinalFilteredShape_horn κ, EssentialImageWidening.not_quasicategory_horn_two_one⟩

/-- The empty simplicial set is a Kan complex: a horn has a vertex, so no horn maps into it. -/
instance kanComplex_empty : KanComplex ExactSequenceSanity.empty.{u} := by
  refine KanComplex.iff.2 (fun n i f _ => ?_)
  exact PEmpty.elim ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _
    (stdSimplex.const n 0 (op ⦋0⦌)))

/-- A weak homotopy equivalence onto a simplicial set with a vertex starts from one with a
vertex. -/
theorem nonempty_of_isWeakEquivalence {A B : SSet.{u}} (f : A ⟶ B) (hf : IsWeakEquivalence f)
    (b : B _⦋0⦌) : Nonempty (A _⦋0⦌) := by
  by_contra hA
  rw [not_nonempty_iff] at hA
  obtain ⟨h, -⟩ := (hf ExactSequenceSanity.empty.{u}).1
    { app := fun n => ↾fun x => (hA.false (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim
      naturality := fun _ _ _ => by
        ext x
        exact (hA.false (A.map (SimplexCategory.const ⦋0⦌ _ 0).op x)).elim }
  exact PEmpty.elim (h.app _ b)

/-- The path `{0, 1}` from `0` to `1` in `[1]`. -/
def pathZeroOne : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩ :=
  (⟨Set.univ, trivial, trivial, fun c _ => ULift.down_le.1 (Fin.zero_le c.down),
    fun c _ => ULift.down_le.1 (Fin.le_last c.down)⟩ :
    SimplicialThickening.Path (ULift.up.{u} (0 : Fin 2)) (ULift.up (1 : Fin 2)))

/-- The object of `C[X]` at the vertex `i` of an edge `e` is the value at `i` of the simplicial
functor of `e`. -/
theorem rigidification_obj_vtx {X : SSet.{u}} (S : Rigidification X) (e : X _⦋1⦌) (i : Fin 2) :
    S.obj (vtx e i) = (S.unit.app (op ⦋1⦌) e).obj ⟨⟨i⟩⟩ := by
  have h := NatTrans.naturality_apply S.unit (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e
  exact congrArg (fun H : EnrichedFunctor SSet.{u} _ _ => H.obj ⟨⟨0⟩⟩) h

/-- An edge `x ⟶ y` of `X` gives a vertex of the mapping space of `C[X]` from `x` to `y`. -/
theorem nonempty_hom_of_edge {X : SSet.{u}} (S : Rigidification X) (e : X _⦋1⦌) :
    Nonempty ((S.obj (vtx e 0) ⟶[SSet.{u}] S.obj (vtx e 1)) _⦋0⦌) := by
  rw [rigidification_obj_vtx, rigidification_obj_vtx]
  exact ⟨((S.unit.app (op ⦋1⦌) e).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ (nerveEquiv.symm pathZeroOne)⟩

/-- The map from the nerve of the chain to the coherent nerve of its thickening: a chain
`x₀ ≤ ⋯ ≤ xₙ` goes to the simplicial functor of the monotone map `i ↦ xᵢ`. -/
def chainToThickening : nerve Chain.{u} ⟶ SimplicialNerve (SimplicialThickening Chain.{u}) where
  app n := ↾fun x => SimplicialThickening.functor
    (⟨fun i => x.obj i.down, fun i j h => leOfHom (x.map (homOfLE (ULift.down_le.2 h)))⟩ :
      ULift.{u} (Fin (n.unop.len + 1)) →o Chain.{u})
  naturality n m g := by
    ext x
    exact SimplicialThickening.functor_comp g.unop.toOrderHom.uliftMap
      (⟨fun i => x.obj i.down, fun i j h => leOfHom (x.map (homOfLE (ULift.down_le.2 h)))⟩ :
        ULift.{u} (Fin (n.unop.len + 1)) →o Chain.{u})

/-- A vertex of a mapping space from `a` to `b` forces the images of `a` and `b` in the
thickening of the chain to be in order: mapping spaces of the thickening are nerves of posets of
paths, and there is no path downwards. -/
theorem as_le_as_of_vertex {D : Type u} [Category.{u} D] [SimplicialCategory D]
    (G : EnrichedFunctor SSet.{u} D (SimplicialThickening Chain.{u})) {a b : D}
    (t : (a ⟶[SSet.{u}] b) _⦋0⦌) : (G.obj a).as ≤ (G.obj b).as :=
  SimplicialThickening.Path.le (nerveEquiv ((G.map a b).app _ t))

/-- The simplicial functor from `C[N(ℕ)]` to the thickening of the chain sends the object of a
vertex to that vertex. -/
theorem desc_chainToThickening_obj (R : Rigidification (nerve Chain.{u}))
    (x : (nerve Chain.{u}) _⦋0⦌) :
    ((R.desc chainToThickening).obj (R.obj x)).as = nerveEquiv x :=
  congrArg (fun H : EnrichedFunctor SSet.{u} _ _ => (H.obj ⟨⟨0⟩⟩).as)
    (R.fac chainToThickening (op ⦋0⦌) x)

/-- `C[f]` sends the object of a vertex `x` to the object of `f x`. -/
theorem rigidification_map_obj {X Y : SSet.{u}} (f : X ⟶ Y) (R : Rigidification X)
    (S : Rigidification Y) (x : X _⦋0⦌) :
    (Rigidification.map f R S).obj (R.obj x) = S.obj (f.app _ x) :=
  congrArg (fun H : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) S.carrier =>
    H.obj ⟨⟨0⟩⟩) (R.fac (f ≫ S.unit) (op ⦋0⦌) x)

/-- Non-example with a vertex, where the cardinal and the kind of equivalence matter: for
`κ > ℵ₀` the nerve of the chain `ℕ` is not a `κ`-filtered simplicial set.  Were `f : N(ℕ) ⟶ C` a
categorical equivalence to a `κ`-filtered ∞-category, the diagram `f` would have a cocone with
an apex `z`, isomorphic in the homotopy category of `C[C]` to the image of an object `a` of
`C[N(ℕ)]`; the legs would give vertices in the mapping spaces of `C[C]` from the images of all
`n` to the image of `a`, hence in those of `C[N(ℕ)]` from `n` to `a`, and the simplicial functor
from `C[N(ℕ)]` to the thickening of `ℕ` would send `a` above every `n`. -/
theorem not_isCardinalFilteredShape_nerve_chain {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) : ¬ IsCardinalFilteredShape.{w} κ (nerve Chain.{u}) := by
  rintro ⟨C, _, f, hf, hC⟩
  obtain ⟨z, hz⟩ := hC.exists_edge (S := Chain.{u}) (by
    refine lt_of_le_of_lt ?_ (Cardinal.aleph0_lt_lift.mpr hκ)
    exact Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)
    fun x => f.app _ (nerveEquiv.symm x)
  obtain ⟨a, ⟨i⟩⟩ := hf.essSurj.mem_essImage
    (ExactSequenceSanity.ho ((rigidification C).obj z))
  have key : ∀ x : (nerve Chain.{u}) _⦋0⦌,
      nerveEquiv x ≤ (((rigidification (nerve Chain.{u})).desc chainToThickening).obj a).as := by
    intro x
    obtain ⟨e, he₀, he₁⟩ := hz (nerveEquiv x)
    rw [SimplicialObject.δ, SimplexCategory.δ_one_eq_const, nerveEquiv.symm_apply_apply x] at he₀
    rw [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const] at he₁
    change vtx e 0 = _ at he₀
    change vtx e 1 = _ at he₁
    obtain ⟨s⟩ := nonempty_hom_of_edge (rigidification C) e
    rw [he₀, he₁] at s
    obtain ⟨t, -⟩ := π₀.mk_surjective (DwyerKanSanity.homMk s ≫ i.inv)
    rw [← rigidification_map_obj f (rigidification (nerve Chain.{u}))] at t
    obtain ⟨r⟩ := nonempty_of_isWeakEquivalence _
      (hf.isWeakEquivalence ((rigidification (nerve Chain.{u})).obj x) a) t
    have h := as_le_as_of_vertex ((rigidification (nerve Chain.{u})).desc chainToThickening) r
    rwa [desc_chainToThickening_obj] at h
  have h := key (nerveEquiv.symm
    ⟨(((rigidification (nerve Chain.{u})).desc chainToThickening).obj a).as.down + 1⟩)
  rw [Equiv.apply_symm_apply] at h
  exact Nat.not_succ_le_self _ (ULift.down_le.2 h)

/-- The vertices of an edge of `Δ[1]` are in order. -/
theorem vtx_stdSimplex_one_le (d : (Δ[1] : SSet.{u}) _⦋1⦌) :
    stdSimplex.obj₀Equiv (vtx d 0) ≤ stdSimplex.obj₀Equiv (vtx d 1) :=
  (stdSimplex.asOrderHom d).monotone (Fin.zero_le 1)

/-- The contraction of the chain on vertices: the least vertex at time `0`, the given vertex at
time `1`. -/
def chainContractionVertex (a : (nerve Chain.{u}) _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (nerve Chain.{u}) _⦋0⦌ :=
  if stdSimplex.obj₀Equiv t = 0 then nerveEquiv.symm ⟨0⟩ else a

/-- At time `0` the contraction is at the least vertex. -/
theorem chainContractionVertex_of_eq (a : (nerve Chain.{u}) _⦋0⦌) {t : (Δ[1] : SSet.{u}) _⦋0⦌}
    (ht : stdSimplex.obj₀Equiv t = 0) : chainContractionVertex a t = nerveEquiv.symm ⟨0⟩ :=
  if_pos ht

/-- At time `1` the contraction is at the given vertex. -/
theorem chainContractionVertex_of_ne (a : (nerve Chain.{u}) _⦋0⦌) {t : (Δ[1] : SSet.{u}) _⦋0⦌}
    (ht : stdSimplex.obj₀Equiv t ≠ 0) : chainContractionVertex a t = a :=
  if_neg ht

/-- The contraction is monotone in the vertex and the time. -/
theorem chainContractionVertex_le {a b : (nerve Chain.{u}) _⦋0⦌} {s t : (Δ[1] : SSet.{u}) _⦋0⦌}
    (hab : nerveEquiv a ≤ nerveEquiv b)
    (hst : stdSimplex.obj₀Equiv s ≤ stdSimplex.obj₀Equiv t) :
    nerveEquiv (chainContractionVertex a s) ≤ nerveEquiv (chainContractionVertex b t) := by
  by_cases hs : stdSimplex.obj₀Equiv s = 0
  · rw [chainContractionVertex_of_eq a hs, Equiv.apply_symm_apply]
    exact ULift.down_le.1 (Nat.zero_le _)
  · have ht : stdSimplex.obj₀Equiv t ≠ 0 := fun ht =>
      hs (le_antisymm (ht ▸ hst) (Fin.zero_le _))
    rwa [chainContractionVertex_of_ne a hs, chainContractionVertex_of_ne b ht]

/-- The contraction of the nerve of the chain onto its least vertex: the constant map at time
`0` and the identity at time `1`. -/
def chainContraction : nerve Chain.{u} ⊗ Δ[1] ⟶ nerve Chain.{u} :=
  (thinNerve Chain.{u}).lift (fun p => chainContractionVertex p.1 p.2) fun e =>
    chainContractionVertex_le ((thinNerve Chain.{u}).rel e.1) (vtx_stdSimplex_one_le e.2)

/-- The contraction on vertices. -/
theorem chainContraction_app (a : (nerve Chain.{u}) _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    chainContraction.app _ (pair a t) = chainContractionVertex a t :=
  (thinNerve Chain.{u}).lift_app _ _ _

/-- The nerve of the chain is weakly contractible: its map to the point is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_nerve_chain (p : nerve Chain.{u} ⟶ Δ[0]) : IsWeakEquivalence p := by
  refine DwyerKanSanity.isWeakEquivalence_of_homotopyEquiv p
    (yonedaEquiv.symm (nerveEquiv.symm ⟨0⟩)) ?_ ?_
  · exact
      { h := chainContraction
        h₀ := (thinNerve Chain.{u}).sep _ _ fun a =>
          (chainContraction_app a (stdSimplex.obj₀Equiv.symm 0)).trans
            (chainContractionVertex_of_eq a (Equiv.apply_symm_apply _ _))
        h₁ := (thinNerve Chain.{u}).sep _ _ fun a =>
          (chainContraction_app a (stdSimplex.obj₀Equiv.symm 1)).trans
            (chainContractionVertex_of_ne a
              ((Equiv.apply_symm_apply _ _).trans_ne one_ne_zero))
        rel := by
          ext m ⟨⟨x, hx⟩, _⟩ : 5
          exact False.elim hx }
  · exact RelativeMorphism.Homotopy.ofEq
      (congrArg RelativeMorphism.botEquiv.symm (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The non-example separates categorical equivalences from weak homotopy equivalences: the
nerve of the chain has a weak homotopy equivalence to the point, a `κ`-filtered ∞-category for
every `κ`, and for `κ > ℵ₀` it is not a `κ`-filtered simplicial set. -/
theorem exists_isWeakEquivalence_and_not_isCardinalFilteredShape_nerve_chain {κ : Cardinal.{w}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) :
    (∃ (C : SSet.{u}) (_ : C.Quasicategory) (f : nerve Chain.{u} ⟶ C),
        IsWeakEquivalence f ∧ InfinityCat.IsCardinalFiltered.{w} κ C) ∧
      ¬ IsCardinalFilteredShape.{w} κ (nerve Chain.{u}) :=
  ⟨⟨Δ[0], inferInstance, stdSimplex.isTerminalObj₀.from _, isWeakEquivalence_nerve_chain _,
    fun _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩,
    not_isCardinalFilteredShape_nerve_chain hκ⟩

end SSet.ExactSequenceExample

namespace SSet

open ExactSequenceSanity ExactSequenceSanity.InitialZero

/-- Example at a degenerate place: the point `Δ[0]` is a `κ`-filtered simplicial set for every
`κ`, since every diagram in it extends over the cone. -/
theorem isCardinalFilteredShape_stdSimplex_zero (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalFilteredShape κ (Δ[0] : SSet.{u}) :=
  ⟨Δ[0], inferInstance, 𝟙 _, isWeakCategoricalEquivalence_of_inverse _ (𝟙 _) (Category.id_comp _)
    (Category.id_comp _),
    fun _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- The notion of the source is given back: a `κ`-filtered ∞-category is a `κ`-filtered
simplicial set, through the identity map. -/
theorem isCardinalFilteredShape_of_isCardinalFiltered {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {C : SSet.{u}} [C.Quasicategory] (h : InfinityCat.IsCardinalFiltered κ C) :
    IsCardinalFilteredShape κ C :=
  ⟨C, inferInstance, 𝟙 _, isWeakCategoricalEquivalence_of_inverse _ (𝟙 _) (Category.id_comp _)
    (Category.id_comp _), h⟩

/-- Invariance: a simplicial set with a categorical equivalence to a `κ`-filtered simplicial set
is `κ`-filtered. -/
theorem IsCardinalFilteredShape.of_isWeakCategoricalEquivalence {κ : Cardinal.{w}}
    [Fact κ.IsRegular]
    {K L : SSet.{u}} (g : K ⟶ L) (hg : IsWeakCategoricalEquivalence g)
    (h : IsCardinalFilteredShape κ L) : IsCardinalFilteredShape κ K := by
  obtain ⟨C, hq, f, hf, hC⟩ := h
  exact ⟨C, hq, g ≫ f, DwyerKanSanity.isWeakCategoricalEquivalence_comp hg hf, hC⟩

end SSet
