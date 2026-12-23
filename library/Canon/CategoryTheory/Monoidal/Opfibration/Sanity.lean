import Canon.CategoryTheory.Monoidal.Opfibration
import Canon.AlgebraicGeometry.Modules.SheafCategory

universe w w' u v

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra Functor MonoidalCategory
  CartesianMonoidalCategory

namespace CategoryTheory.OpfibrationSanity

/-- The identity functor is a Grothendieck opfibration, every morphism being coCartesian. -/
theorem isOpfibration_id (C : Type u) [Category.{w} C] : (𝟭 C).IsOpfibration where
  exists_isStronglyCocartesian {d} c α := ⟨d, α,
    { toIsHomLift := (IsHomLift.map (p := 𝟭 C) α : _)
      universal_property' := fun {b'} g φ' => ⟨(g : d ⟶ b'),
        ⟨(IsHomLift.map (p := 𝟭 C) (g : d ⟶ b') : _), IsHomLift.eq_of_isHomLift (𝟭 C) (α ≫ g) φ'⟩,
        fun χ hχ => by have := hχ.1; exact (IsHomLift.eq_of_isHomLift (𝟭 C) g χ).symm⟩ }⟩

/-- A constant functor `Discrete PUnit ⥤ D` at `d` is not an opfibration when some `α : d ⟶ d'` has
`d' ≠ d`: no object lies over `d'`. -/
theorem not_isOpfibration_const {D : Type v} [Category.{w'} D] {d d' : D} (α : d ⟶ d')
    (hne : d ≠ d') : ¬ ((Functor.const (Discrete PUnit.{1})).obj d).IsOpfibration := fun h => by
  obtain ⟨c', f, hf⟩ := h.exists_isStronglyCocartesian (d := d') ⟨⟨⟩⟩ α
  exact hne (IsHomLift.codomain_eq ((Functor.const (Discrete PUnit.{1})).obj d) α f)

/-- The object `0` of `Fin 2` is not an opfibration over `Fin 2` (it is a fibration): the edge
`0 ⟶ 1` has no lift (non-instance of `ht-def-grothendieck-opfibration`). -/
theorem not_isOpfibration_zero :
    ¬ ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).IsOpfibration :=
  not_isOpfibration_const (homOfLE (by decide) : (0 : Fin 2) ⟶ 1) (by decide)

section Grothendieck

variable {C : Type u} [Category.{w} C] (F : C ⥤ Cat.{w', v})

/-- The transport `x ⟶ x.transport t` (identity on fibers) is strongly coCartesian. -/
theorem isStronglyCocartesian_toTransport (x : Grothendieck F) {c : C} (t : x.base ⟶ c) :
    (Grothendieck.forget F).IsStronglyCocartesian t (x.toTransport t) where
  toIsHomLift := (IsHomLift.map (p := Grothendieck.forget F) (x.toTransport t) : _)
  universal_property' {b'} (g : c ⟶ b'.base) φ' hφ' := by
    have hb : φ'.base = t ≫ g :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (Grothendieck.forget F) x b' (t ≫ g) φ' hφ').symm
    let χ : x.transport t ⟶ b' := ⟨g, eqToHom (by
      rw [hb]
      exact (congrArg (fun G : F.obj x.base ⟶ F.obj b'.base => G.toFunctor.obj x.fiber)
        (F.map_comp t g)).symm) ≫ φ'.fiber⟩
    refine ⟨χ, ⟨(IsHomLift.map (p := Grothendieck.forget F) χ : _), ?_⟩, ?_⟩
    · refine Grothendieck.ext _ _ hb.symm ?_
      simp only [χ, Grothendieck.comp_fiber, Grothendieck.toTransport_fiber]
      erw [Functor.map_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
    · rintro χ' ⟨hχ', rfl⟩
      have hg : χ'.base = g :=
        (@IsHomLift.eq_of_isHomLift _ _ _ _ (Grothendieck.forget F) (x.transport t) b' g χ'
          hχ').symm
      refine Grothendieck.ext _ _ hg ?_
      simp only [χ, Grothendieck.comp_fiber, Grothendieck.toTransport_fiber]
      erw [Functor.map_id, Category.id_comp, eqToHom_trans_assoc]
      rfl

/-- In strict form: the Grothendieck construction
`∫ F ⟶ C` of a functor `F : C ⥤ Cat` (for `C = Δ^op`, `M^⊗ ⟶ Δ^op` of a strict monoidal `M`) is a
Grothendieck opfibration. -/
theorem isOpfibration_grothendieckForget : (Grothendieck.forget F).IsOpfibration where
  exists_isStronglyCocartesian c α :=
    ⟨_, c.toTransport α, isStronglyCocartesian_toTransport F c α⟩

/-- The canonical lifts of the Grothendieck construction: transport along `F.map α`. -/
def grothendieckLifts : (Grothendieck.forget F).CocartesianLifts where
  obj α c := by obtain ⟨x, rfl⟩ := c; exact x.transport α
  hom α c := by obtain ⟨x, rfl⟩ := c; exact x.toTransport α
  isStronglyCocartesian α c := by
    obtain ⟨x, rfl⟩ := c
    exact isStronglyCocartesian_toTransport F x α

/-- The pushforward along `α` of the Grothendieck construction is `F.map α` on fibers (value of
`ht-con-pushforward-functor-along-a-grothendieck-opfibration`). -/
theorem grothendieckLifts_pushforward_obj {d₁ d₂ : C} (α : d₁ ⟶ d₂) (x : F.obj d₁) :
    (((grothendieckLifts F).pushforward α).obj
      (⟨⟨d₁, x⟩, rfl⟩ : (Grothendieck.forget F).Fiber d₁)).1 =
      ⟨d₂, (F.map α).toFunctor.obj x⟩ :=
  rfl

/-- The `i`-th component of the Segal map of the Grothendieck construction over `Δ^op` is
`F.map ιᵢ` on the fiber, `ιᵢ = (mkOfSucc i).op` the inclusion of `{i, i+1}` (value of
`ht-con-segal-maps`). -/
theorem segalMap_grothendieck_obj (F : SimplexCategoryᵒᵖ ⥤ Cat.{w', v}) (n : ℕ)
    (x : F.obj (op ⦋n⦌)) (i : Fin n) :
    (((grothendieckLifts F).segalMap n).obj
      (⟨⟨op ⦋n⦌, x⟩, rfl⟩ : (Grothendieck.forget F).Fiber (op ⦋n⦌)) i).1 =
      ⟨op ⦋1⦌, (F.map (SimplexCategory.mkOfSucc i).op).toFunctor.obj x⟩ :=
  grothendieckLifts_pushforward_obj F _ x

end Grothendieck

/-- The chosen lifts are natural: `α!φ` is the map under the square `lift ≫ α!φ = φ ≫ lift`
(characterisation of `ht-con-pushforward-functor-along-a-grothendieck-opfibration`). -/
theorem pushforward_map_fac {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D]
    {p : C ⥤ D} (L : p.CocartesianLifts) {d₁ d₂ : D} (α : d₁ ⟶ d₂) {c c' : p.Fiber d₁}
    (φ : c ⟶ c') : L.hom α c ≫ Fiber.fiberInclusion.map ((L.pushforward α).map φ) =
      Fiber.fiberInclusion.map φ ≫ L.hom α c' :=
  IsStronglyCocartesian.fac p α (L.hom α c) (g := 𝟙 d₂) (Category.comp_id α).symm
    (Fiber.fiberInclusion.map φ ≫ L.hom α c')

/-- A lift of `α` at an object of the fiber over its domain. -/
theorem exists_lift_of_isOpfibration {C : Type u} {D : Type v} [Category.{w} C]
    [Category.{w'} D] {p : C ⥤ D} [p.IsOpfibration] {d₁ d₂ : D} (α : d₁ ⟶ d₂)
    (c : p.Fiber d₁) : ∃ (c' : C) (f : c.1 ⟶ c'), p.IsStronglyCocartesian α f := by
  obtain ⟨c, rfl⟩ := c
  exact Functor.IsOpfibration.exists_isStronglyCocartesian c α

/-- Opfibrations are exactly the functors admitting a choice of coCartesian lifts. -/
theorem isOpfibration_iff_nonempty_cocartesianLifts {C : Type u} {D : Type v}
    [Category.{w} C] [Category.{w'} D] (p : C ⥤ D) :
    p.IsOpfibration ↔ Nonempty p.CocartesianLifts :=
  ⟨fun _ => ⟨{ obj := fun α c => (exists_lift_of_isOpfibration α c).choose
               hom := fun α c => (exists_lift_of_isOpfibration α c).choose_spec.choose
               isStronglyCocartesian := fun α c =>
                 (exists_lift_of_isOpfibration α c).choose_spec.choose_spec }⟩,
   fun ⟨L⟩ => ⟨fun c α => ⟨L.obj α ⟨c, rfl⟩, L.hom α ⟨c, rfl⟩, L.isStronglyCocartesian α ⟨c, rfl⟩⟩⟩⟩

/-- Degenerate case: the point `0` of `Fin 2` admits no choice of lifts. -/
theorem isEmpty_cocartesianLifts_zero :
    IsEmpty ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)).CocartesianLifts :=
  ⟨fun L => not_isOpfibration_zero ((isOpfibration_iff_nonempty_cocartesianLifts _).2 ⟨L⟩)⟩

/-- In a cofibred category (`Functor.IsCofibered`, BBD §3.2.6 / SGA 1 VI.10) every cocartesian
arrow is strongly cocartesian. -/
theorem isStronglyCocartesian_of_isCofibered {C : Type u} {D : Type v} [Category.{w} C]
    [Category.{w'} D] (p : C ⥤ D) [p.IsCofibered] {R S : D} (f : R ⟶ S) {a b : C} (φ : a ⟶ b)
    [p.IsCocartesian f φ] : p.IsStronglyCocartesian f φ where
  universal_property' {b'} g φ' hφ' := by
    let ψ := Functor.IsPreCofibered.pushforwardMap (IsHomLift.codomain_eq p f φ) g
    have : p.IsCocartesian (f ≫ g) (φ ≫ ψ) := Functor.IsCofibered.comp f g φ ψ
    let τ := Functor.IsCocartesian.map p (f ≫ g) (φ ≫ ψ) φ'
    refine ⟨ψ ≫ τ, ⟨inferInstance, by
      rw [← Category.assoc]; exact Functor.IsCocartesian.fac _ _ _ _⟩, ?_⟩
    rintro π ⟨hπ, hπc⟩
    rw [← Functor.IsCocartesian.fac p g ψ π]
    congr 1
    apply Functor.IsCocartesian.map_uniq
    rw [Category.assoc, Functor.IsCocartesian.fac]
    exact hπc

/-- Over a Grothendieck opfibration every cocartesian arrow is strongly cocartesian: it differs
from a strongly cocartesian lift by an isomorphism over the identity. -/
theorem isStronglyCocartesian_of_isOpfibration {C : Type u} {D : Type v} [Category.{w} C]
    [Category.{w'} D] (p : C ⥤ D) [p.IsOpfibration] {R S : D} (f : R ⟶ S) {a b : C} (φ : a ⟶ b)
    [p.IsCocartesian f φ] : p.IsStronglyCocartesian f φ := by
  subst_hom_lift p f φ
  obtain ⟨b₀, φ₀, h₀⟩ := Functor.IsOpfibration.exists_isStronglyCocartesian (p := p) _ (p.map φ)
  let e := Functor.IsCocartesian.codomainUniqueUpToIso p (p.map φ) φ₀ φ
  have he : φ₀ ≫ e.hom = φ := Functor.IsCocartesian.fac p (p.map φ) φ₀ φ
  have : p.IsHomLift (𝟙 _) e.hom := Functor.IsCocartesian.map_isHomLift p (p.map φ) φ₀ φ
  have hc : p.IsStronglyCocartesian (p.map φ ≫ 𝟙 _) (φ₀ ≫ e.hom) := inferInstance
  rw [Category.comp_id, he] at hc
  exact hc

/-- Agreement with the library's cofibred categories: `p` is a Grothendieck opfibration iff it
is cofibred in the sense of `Functor.IsCofibered` (`Canon.AlgebraicGeometry.Modules.SheafCategory`,
BBD §3.2.6 / SGA 1 VI.10) (characterisation of `ht-def-grothendieck-opfibration`). -/
theorem isOpfibration_iff_isCofibered {C : Type u} {D : Type v} [Category.{w} C]
    [Category.{w'} D] (p : C ⥤ D) : p.IsOpfibration ↔ p.IsCofibered := by
  constructor
  · intro _
    exact
      { exists_isCocartesian' := fun f => by
          obtain ⟨b, φ, h⟩ := Functor.IsOpfibration.exists_isStronglyCocartesian (p := p) _ f
          exact ⟨b, φ, inferInstance⟩
        comp := by
          intro R S T f g a b c φ ψ _ _
          have := isStronglyCocartesian_of_isOpfibration p f φ
          have := isStronglyCocartesian_of_isOpfibration p g ψ
          infer_instance }
  · intro _
    exact ⟨fun c α => by
      obtain ⟨b, φ, h⟩ := Functor.IsPreCofibered.exists_isCocartesian' (p := p) α
      exact ⟨b, φ, isStronglyCocartesian_of_isCofibered p α φ⟩⟩

/-- The fibers of the identity functor are contractible. -/
theorem fiber_id_contractible {D : Type v} [Category.{w'} D] (d : D) :
    ∀ x y : (𝟭 D).Fiber d, Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y) := by
  rintro ⟨x, rfl⟩ ⟨y, hy⟩
  obtain rfl : y = x := hy
  refine ⟨⟨𝟙 _⟩, ⟨fun f g => ?_⟩⟩
  have := f.2; have := g.2
  exact Subtype.ext ((IsHomLift.eq_of_isHomLift (p := 𝟭 D) (𝟙 ((𝟭 D).obj y)) f.1).symm.trans
    (IsHomLift.eq_of_isHomLift (p := 𝟭 D) (𝟙 ((𝟭 D).obj y)) g.1))

/-- A functor between nonempty contractible categories is an equivalence. -/
theorem isEquivalence_of_contractible {A : Type u} {B : Type v} [Category.{w} A]
    [Category.{w'} B] (F : A ⥤ B) (a : A)
    (hA : ∀ x y : A, Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y))
    (hB : ∀ x y : B, Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y)) : F.IsEquivalence where
  faithful := ⟨fun {x y} f g _ => (hA x y).2.elim f g⟩
  full := ⟨fun {x y} _ => ⟨(hA x y).1.some, (hB _ _).2.elim _ _⟩⟩
  essSurj := ⟨fun y => ⟨a, ⟨⟨(hB _ _).1.some, (hB _ _).1.some, (hB _ _).2.elim _ _,
    (hB _ _).2.elim _ _⟩⟩⟩⟩

/-- Degenerate case `n = 0` of the Segal map: its target `Fin 0 → _` is terminal, so `σ₀` is an
equivalence iff the fiber over `[0]` is contractible. -/
theorem isEquivalence_segalMap_zero_iff {E : Type u} [Category.{w} E]
    {q : E ⥤ SimplexCategoryᵒᵖ} (L : q.CocartesianLifts) :
    (L.segalMap 0).IsEquivalence ↔ Nonempty (q.Fiber (op ⦋0⦌)) ∧
      ∀ x y : q.Fiber (op ⦋0⦌), Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y) := by
  constructor
  · intro h
    refine ⟨⟨(L.segalMap 0).objPreimage fun i => i.elim0⟩, fun x y =>
      ⟨⟨(L.segalMap 0).preimage fun i => i.elim0⟩,
        ⟨fun f g => (L.segalMap 0).map_injective (funext fun i => i.elim0)⟩⟩⟩
  · rintro ⟨⟨a⟩, h⟩
    exact isEquivalence_of_contractible _ a h
      fun x y => ⟨⟨fun i => i.elim0⟩, ⟨fun _ _ => funext fun i => i.elim0⟩⟩

/-- `M^⊗ = Δ^op` of the terminal monoidal category satisfies the Segal condition, for every choice
of lifts. -/
theorem satisfiesSegalCondition_id : (𝟭 SimplexCategoryᵒᵖ).SatisfiesSegalCondition :=
  ⟨isOpfibration_id _, fun _ n => isEquivalence_of_contractible _
    (Fiber.mk (p := 𝟭 _) (a := op ⦋n⦌) rfl) (fiber_id_contractible _)
    (fun x y => ⟨⟨fun i => (fiber_id_contractible _ (x i) (y i)).1.some⟩,
      ⟨fun _ _ => funext fun i => (fiber_id_contractible _ (x i) (y i)).2.elim _ _⟩⟩)⟩

/-- A functor over `Δ^op` that is not an opfibration does not satisfy the Segal condition, even
though it has no choice of lifts to test (non-instance of `ht-def-segal-condition-3`). -/
theorem not_satisfiesSegalCondition_const :
    ¬ ((Functor.const (Discrete PUnit.{1})).obj (op ⦋0⦌)).SatisfiesSegalCondition := fun h =>
  not_isOpfibration_const ((SimplexCategory.σ 0).op : op ⦋0⦌ ⟶ op ⦋1⦌)
    (fun e => Nat.zero_ne_one (congrArg (fun z : SimplexCategoryᵒᵖ => z.unop.len) e)) h.1

/-- An opfibration failing the Segal condition: the Grothendieck construction of the constant
functor `Δ^op ⥤ Cat` at `Discrete Bool`, whose two-object fiber over `[0]` is not contractible
(non-instance of `ht-def-segal-condition-3` through its Segal half). -/
theorem not_satisfiesSegalCondition_constBool :
    (Grothendieck.forget ((Functor.const SimplexCategoryᵒᵖ).obj
      (Cat.of (Discrete Bool)))).IsOpfibration ∧
      ¬ (Grothendieck.forget ((Functor.const SimplexCategoryᵒᵖ).obj
        (Cat.of (Discrete Bool)))).SatisfiesSegalCondition := by
  refine ⟨isOpfibration_grothendieckForget _, ?_⟩
  rintro ⟨hop, h⟩
  obtain ⟨L⟩ := (isOpfibration_iff_nonempty_cocartesianLifts _).1 hop
  have := h L 0
  obtain ⟨φ, -⟩ := (L.segalMap 0).map_surjective
    (X := ⟨⟨op ⦋0⦌, ⟨true⟩⟩, rfl⟩) (Y := ⟨⟨op ⦋0⦌, ⟨false⟩⟩, rfl⟩) (fun i => i.elim0)
  have e := Discrete.eq_of_hom φ.1.fiber
  cases e

section SingleObj

/-- `M^⊗ ⟶ Δ^op` in strict form for the discrete monoidal category on a monoid `A`: the
Grothendieck construction of `Δ^op ⥤ Cat`, `[n] ↦ N(BA)_n = Aⁿ` (discrete). -/
abbrev singleObjTensor (A : Type) [Monoid A] : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} :=
  nerve (SingleObj A) ⋙ typeToCat

variable {A : Type} [Monoid A]

/-- A lift of `α` out of `(b, x)` in the Grothendieck construction ends at `(d, F(α) x)`: the
fibers are discrete. -/
theorem singleObj_obj_eq_of_isHomLift {b d : SimplexCategoryᵒᵖ}
    (x : (singleObjTensor A).obj b) (Y : Grothendieck (singleObjTensor A)) (α : b ⟶ d)
    (f : (⟨b, x⟩ : Grothendieck (singleObjTensor A)) ⟶ Y)
    [hf : (Grothendieck.forget (singleObjTensor A)).IsHomLift α f] :
    Y = ⟨d, ((singleObjTensor A).map α).toFunctor.obj x⟩ := by
  obtain ⟨d', y⟩ := Y
  obtain rfl : d' = d := IsHomLift.codomain_eq (Grothendieck.forget _) α f
  obtain rfl : α = f.base := @IsHomLift.eq_of_isHomLift _ _ _ _ (Grothendieck.forget _) _ _ α f hf
  exact congrArg (fun z => (⟨d', z⟩ : Grothendieck (singleObjTensor A)))
    (Discrete.ext (Discrete.eq_of_hom f.fiber)).symm

/-- A morphism in a fiber of the Grothendieck construction is an equality of objects. -/
theorem singleObj_fiber_eq_of_hom {b : SimplexCategoryᵒᵖ}
    {c c' : (Grothendieck.forget (singleObjTensor A)).Fiber b} (φ : c ⟶ c') : c = c' := by
  obtain ⟨⟨b, x⟩, rfl⟩ := c
  obtain ⟨⟨b', x'⟩, hb⟩ := c'
  obtain rfl : b' = b := hb
  have h := @singleObj_obj_eq_of_isHomLift _ _ _ _ x ⟨_, x'⟩ (𝟙 _) φ.1 φ.2
  rw [CategoryTheory.Functor.map_id] at h
  exact Subtype.ext h.symm

/-- Morphisms in a fiber of the Grothendieck construction are unique. -/
instance singleObj_fiber_subsingleton {b : SimplexCategoryᵒᵖ}
    (c c' : (Grothendieck.forget (singleObjTensor A)).Fiber b) : Subsingleton (c ⟶ c') := by
  refine ⟨fun φ ψ => Fiber.hom_ext ?_⟩
  obtain ⟨⟨b, x⟩, rfl⟩ := c
  obtain ⟨⟨b', x'⟩, hb⟩ := c'
  obtain rfl : b' = b := hb
  have hφ := @IsHomLift.eq_of_isHomLift _ _ _ _ (Grothendieck.forget (singleObjTensor A))
    ⟨_, x⟩ ⟨_, x'⟩ (𝟙 _) φ.1 φ.2
  have hψ := @IsHomLift.eq_of_isHomLift _ _ _ _ (Grothendieck.forget (singleObjTensor A))
    ⟨_, x⟩ ⟨_, x'⟩ (𝟙 _) ψ.1 ψ.2
  exact Grothendieck.ext _ _ (hφ.symm.trans hψ) (Subsingleton.elim (α := ULift (PLift _)) _ _)

/-- Any choice of lifts pushes `(b, x)` forward to `(d, F(α) x)`. -/
theorem singleObj_pushforward_obj
    (L : (Grothendieck.forget (singleObjTensor A)).CocartesianLifts) {b d : SimplexCategoryᵒᵖ}
    (α : b ⟶ d) (x : (singleObjTensor A).obj b) :
    ((L.pushforward α).obj ⟨⟨b, x⟩, rfl⟩).1 = ⟨d, ((singleObjTensor A).map α).toFunctor.obj x⟩ :=
  @singleObj_obj_eq_of_isHomLift _ _ _ _ x _ α (L.hom α ⟨⟨b, x⟩, rfl⟩)
    (L.isStronglyCocartesian α _).toIsHomLift

/-- Every object of a fiber is `(b, x)` for some `x`. -/
theorem singleObj_fiber_exists {b : SimplexCategoryᵒᵖ}
    (c : (Grothendieck.forget (singleObjTensor A)).Fiber b) :
    ∃ x : (singleObjTensor A).obj b, c = ⟨⟨b, x⟩, rfl⟩ := by
  obtain ⟨⟨b, x⟩, rfl⟩ := c
  exact ⟨x, rfl⟩

theorem singleObj_mk_injective {b : SimplexCategoryᵒᵖ} {x x' : (singleObjTensor A).obj b}
    (h : (⟨⟨b, x⟩, rfl⟩ : (Grothendieck.forget (singleObjTensor A)).Fiber b) = ⟨⟨b, x'⟩, rfl⟩) :
    x = x' := by
  cases h
  rfl

theorem singleObj_vertex_subsingleton (v w : (nerve (SingleObj A)) _⦋0⦌) : v = w :=
  ComposableArrows.ext₀ rfl

/-- The spine of `N(BA)` on `[n]` is injective (`Nerve.strictSegal`). -/
theorem singleObj_spine_injective {n : ℕ} {x x' : (nerve (SingleObj A)) _⦋n⦌}
    (h : ∀ i : Fin n, (nerve (SingleObj A)).map (SimplexCategory.mkOfSucc i).op x =
      (nerve (SingleObj A)).map (SimplexCategory.mkOfSucc i).op x') : x = x' := by
  apply (Nerve.strictSegal (SingleObj A)).spineInjective
  apply SSet.Path.ext
  · funext i; exact singleObj_vertex_subsingleton _ _
  · funext i
    simp only [SSet.StrictSegal.spineEquiv, Equiv.coe_fn_mk, SSet.spine_arrow]
    exact h i

/-- The spine of `N(BA)` on `[n]` is surjective (`Nerve.strictSegal`). -/
theorem singleObj_spine_surjective {n : ℕ} (e : Fin n → (nerve (SingleObj A)) _⦋1⦌) :
    ∃ x : (nerve (SingleObj A)) _⦋n⦌,
      ∀ i, (nerve (SingleObj A)).map (SimplexCategory.mkOfSucc i).op x = e i := by
  let P : SSet.Path (nerve (SingleObj A)) n :=
    { vertex := fun _ => ComposableArrows.mk₀ ()
      arrow := e
      arrow_src := fun _ => singleObj_vertex_subsingleton _ _
      arrow_tgt := fun _ => singleObj_vertex_subsingleton _ _ }
  refine ⟨(Nerve.strictSegal (SingleObj A)).spineToSimplex P, fun i => ?_⟩
  have := SSet.Path.congr_arrow
    ((Nerve.strictSegal (SingleObj A)).spine_spineToSimplex_apply P) i
  rw [SSet.spine_arrow] at this
  exact this

/-- Test of `ht-def-segal-condition-3`, non-degenerate: `M^⊗ ⟶ Δ^op` of the discrete monoidal
category on a monoid `A` (fiber `Aⁿ` over `[n]`, not contractible once `A` is nontrivial)
satisfies the Segal condition for every choice of lifts. -/
theorem satisfiesSegalCondition_singleObj (A : Type) [Monoid A] :
    (Grothendieck.forget (singleObjTensor A)).SatisfiesSegalCondition := by
  refine ⟨isOpfibration_grothendieckForget _, fun L n => ?_⟩
  have hσ : ∀ (x : (singleObjTensor A).obj (op ⦋n⦌)) (i : Fin n),
      ((L.segalMap n).obj ⟨⟨op ⦋n⦌, x⟩, rfl⟩ i) =
        ⟨⟨op ⦋1⦌,
          ((singleObjTensor A).map (SimplexCategory.mkOfSucc i).op).toFunctor.obj x⟩, rfl⟩ :=
    fun x i => Subtype.ext (singleObj_pushforward_obj L _ x)
  have hinj : ∀ c c' : (Grothendieck.forget (singleObjTensor A)).Fiber (op ⦋n⦌),
      (L.segalMap n).obj c = (L.segalMap n).obj c' → c = c' := by
    intro c c' h
    obtain ⟨x, rfl⟩ := singleObj_fiber_exists c
    obtain ⟨x', rfl⟩ := singleObj_fiber_exists c'
    have hx : x.as = x'.as := singleObj_spine_injective fun i => by
      have := congrFun h i
      rw [hσ, hσ] at this
      exact congrArg Discrete.as (singleObj_mk_injective this)
    obtain rfl : x = x' := Discrete.ext hx
    rfl
  exact
    { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
      full := ⟨fun {c c'} g => ⟨eqToHom (hinj c c' (funext fun i =>
        singleObj_fiber_eq_of_hom (g i))), funext fun _ => Subsingleton.elim _ _⟩⟩
      essSurj := ⟨fun y => by
        choose e he using fun i => singleObj_fiber_exists (y i)
        obtain ⟨x, hx⟩ := singleObj_spine_surjective fun i => (e i).as
        refine ⟨⟨⟨op ⦋n⦌, ⟨x⟩⟩, rfl⟩, ⟨eqToIso (funext fun i => ?_)⟩⟩
        refine (hσ ⟨x⟩ i).trans (Eq.trans ?_ (he i).symm)
        exact congrArg (fun z => (⟨⟨op ⦋1⦌, z⟩, rfl⟩ :
          (Grothendieck.forget (singleObjTensor A)).Fiber (op ⦋1⦌))) (Discrete.ext (hx i))⟩ }

/-- The non-degenerate instance at the monoid `(ℕ, ×)`. -/
theorem satisfiesSegalCondition_singleObj_nat :
    (Grothendieck.forget (singleObjTensor ℕ)).SatisfiesSegalCondition :=
  satisfiesSegalCondition_singleObj ℕ

end SingleObj

/-- A vertex lies in the ∞-fiber `C_d` iff it lies over `d`. -/
theorem mem_fiber_zero_iff {C D : SSet.{u}} (p : C ⟶ D) (d : D _⦋0⦌) (x : C _⦋0⦌) :
    x ∈ (SSet.fiberSubcomplex p d).obj (op ⦋0⦌) ↔ p.app _ x = d := by
  simp only [SSet.fiberSubcomplex, SSet.Subcomplex.preimage_obj, Set.mem_preimage,
    SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain rfl : f = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
    rw [← hf, op_id, Functor.map_id_apply]
  · intro h
    exact ⟨𝟙 _, by rw [op_id, Functor.map_id_apply, h]⟩

/-- An edge lies in `C_d` iff `p` sends it to the degenerate edge at `d`; not merely when its
endpoints lie over `d` (the classical fiber is not full). -/
theorem mem_fiber_one_iff {C D : SSet.{u}} (p : C ⟶ D) (d : D _⦋0⦌) (f : C _⦋1⦌) :
    f ∈ (SSet.fiberSubcomplex p d).obj (op ⦋1⦌) ↔
      p.app _ f = D.map (SimplexCategory.σ 0).op d := by
  simp only [SSet.fiberSubcomplex, SSet.Subcomplex.preimage_obj, Set.mem_preimage,
    SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨g, hg⟩
    obtain rfl : g = SimplexCategory.σ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
    exact hg.symm
  · intro h
    exact ⟨SimplexCategory.σ 0, h.symm⟩

/-- The subcomplex `fiberSubcomplex p d` with its inclusion is a pullback of `p` along
`d : Δ⁰ ⟶ D`. -/
noncomputable def fiberSubcomplexIsLimit {C D : SSet.{u}} (p : C ⟶ D) (d : D _⦋0⦌) :
    IsLimit (PullbackCone.mk (f := p) (g := SSet.const (X := Δ[0]) d)
      (SSet.fiberSubcomplex p d).ι (SSet.stdSimplex.isTerminalObj₀.from _) (by
        ext n ⟨x, hx⟩
        obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
        obtain rfl : f = n.unop.const _ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
        exact hf.symm)) :=
  PullbackCone.IsLimit.mk _
    (fun s => SSet.Subcomplex.lift s.fst (by
      rintro n _ ⟨y, rfl⟩
      have := congrArg (fun g => g.app n y) s.condition
      exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const _ ⦋0⦌ 0, this.symm⟩))
    (fun s => SSet.Subcomplex.lift_ι _ _)
    (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s m h₁ _ => by
      exact (cancel_mono (SSet.fiberSubcomplex p d).ι).1
        (h₁.trans (SSet.Subcomplex.lift_ι _ _).symm))

/-- Agreement with `SSet.fiber` (BeckChevalley): the subcomplex presentation of the fiber is
isomorphic to the pullback `C ×_D Δ⁰`. -/
theorem fiberSubcomplex_iso_fiber {C D : SSet.{u}} (p : C ⟶ D) (d : D _⦋0⦌) :
    Nonempty ((SSet.fiberSubcomplex p d : SSet.{u}) ≅ SSet.fiber p d) :=
  ⟨IsLimit.conePointUniqueUpToIso (fiberSubcomplexIsLimit p d)
    (limit.isLimit (cospan p (SSet.const (X := Δ[0]) d)))⟩

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id (X : SSet.{u}) (f : X _⦋1⦌) : SSet.IsCocartesianEdge (𝟙 X) f :=
  fun _ σ τ _ sq =>
    ⟨⟨⟨τ, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id τ⟩⟩⟩

/-- The horn `Λ[2, 0] ⟶ Δ[1]` with edge `0 → 1` on `{0, 1}` and the constant edge at `0` on
`{0, 2}`. -/
noncomputable def hornZeroOne : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.horn₂₀.isPushout.desc (𝟙 Δ[1]) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    (by
      apply SSet.yonedaEquiv.injective
      ext i
      fin_cases i
      rfl)

/-- No `2`-simplex of `Δ[1]` fills `hornZeroOne`: it would be a monotone `(0, 1, 0)`. -/
theorem no_fill_hornZeroOne (l : Δ[2] ⟶ Δ[1]) : Λ[2, 0].ι ≫ l ≠ hornZeroOne.{u} := by
  intro h
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.{u}.map_surjective l
  have h₁ := congrArg (fun f => SSet.horn₂₀.ι₀₁ ≫ f) h
  have h₂ := congrArg (fun f => SSet.horn₂₀.ι₀₂ ≫ f) h
  simp only [hornZeroOne, IsPushout.inl_desc, IsPushout.inr_desc, SSet.horn.ι_ι_assoc] at h₁ h₂
  rw [← CategoryTheory.Functor.map_id SSet.stdSimplex] at h₁
  have h₁' : SSet.stdSimplex.map (SimplexCategory.δ 2 ≫ g) = SSet.stdSimplex.map (𝟙 ⦋1⦌) := by
    exact (Functor.map_comp SSet.stdSimplex _ _).trans h₁
  have h₂' : SSet.stdSimplex.map (SimplexCategory.δ 1 ≫ g) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
    exact (Functor.map_comp SSet.stdSimplex _ _).trans h₂
  have e₁ := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => f.toOrderHom 1) (SSet.stdSimplex.map_injective h₁')
  have e₂ := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ => f.toOrderHom 1) (SSet.stdSimplex.map_injective h₂')
  have hm := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  change g.toOrderHom 1 = 1 at e₁
  change g.toOrderHom 2 = 0 at e₂
  rw [e₁, e₂] at hm
  exact absurd hm (by decide)

/-- The edge `0 → 1` of `Δ[1]` is not coCartesian over `Δ[0]` (non-example of a coCartesian edge,
`ht-con-pushforward-functor-for-a-cocartesian-fibration-of-categorie`): the horn `hornZeroOne`
has no filler. -/
theorem not_isCocartesianEdge_edge :
    ¬ SSet.IsCocartesianEdge (SSet.stdSimplex.isTerminalObj₀.{u}.from Δ[1])
      (SSet.stdSimplex.edge 1 0 1 (by decide)) := by
  intro h
  have he : SSet.horn.edge.{u} (0 + 2) 0 0 1 (Fin.zero_le _) (by decide) =
      SSet.horn₂₀.ι₀₁.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  obtain ⟨⟨hl⟩⟩ := h 0 hornZeroOne (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [he, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      simp only [hornZeroOne, IsPushout.inl_desc, Category.id_comp]
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i <;> rfl)
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact no_fill_hornZeroOne hl.l hl.fac_left

/-- `α!` sends a vertex over `α(0)` to a vertex over `α(1)` (value of
`ht-con-pushforward-functor-for-a-cocartesian-fibration-of-categorie`). -/
theorem cocartesianPushforward_functor_vertex {C D : SSet.{u}} {p : C ⟶ D} {α : Δ[1] ⟶ D}
    (P : SSet.CocartesianPushforward p α)
    (x : (SSet.fiberSubcomplex p (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ α)) : SSet) _⦋0⦌) :
    p.app _ ((P.functor.app _ x).1) = SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ α) :=
  (mem_fiber_zero_iff p _ _).1 (P.functor.app _ x).2

/-- For the identity, `α!` sends the unique vertex `α(0)` of its fiber to `α(1)`. -/
theorem cocartesianPushforward_id_functor {X : SSet.{u}} {α : Δ[1] ⟶ X}
    (P : SSet.CocartesianPushforward (𝟙 X) α)
    (x : (SSet.fiberSubcomplex (𝟙 X) (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ α)) : SSet) _⦋0⦌) :
    (P.functor.app _ x).1 = SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ α) :=
  cocartesianPushforward_functor_vertex P x

/-- The edge `h(-, x)` of the transport at a vertex `x` of the fiber over `α(0)`. -/
noncomputable def transportEdge {C D : SSet.{u}} {p : C ⟶ D} {α : Δ[1] ⟶ D}
    (P : SSet.CocartesianPushforward p α)
    (x : (SSet.fiberSubcomplex p (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ α)) : SSet) _⦋0⦌) :
    C _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ P.transport)

theorem transportEdge_δ_one {C D : SSet.{u}} {p : C ⟶ D} {α : Δ[1] ⟶ D}
    (P : SSet.CocartesianPushforward p α)
    (x : (SSet.fiberSubcomplex p (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ α)) : SSet) _⦋0⦌) :
    C.δ 1 (transportEdge P x) = x.1 := by
  have h : SSet.stdSimplex.δ 1 ≫ lift (𝟙 Δ[1]) (SSet.const x) =
      SSet.yonedaEquiv.symm x ≫ lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 1)))
        (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, SSet.comp_const,
        ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id,
        SSet.yonedaEquiv_symm_zero]
  unfold transportEdge
  change C.map (SimplexCategory.δ _).op _ = _
  rw [SSet.yonedaEquiv_naturality, ← Category.assoc]
  erw [h]
  rw [Category.assoc, P.transport_zero, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

theorem transportEdge_δ_zero {C D : SSet.{u}} {p : C ⟶ D} {α : Δ[1] ⟶ D}
    (P : SSet.CocartesianPushforward p α)
    (x : (SSet.fiberSubcomplex p (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ α)) : SSet) _⦋0⦌) :
    C.δ 0 (transportEdge P x) = (P.functor.app _ x).1 := by
  have h : SSet.stdSimplex.δ 0 ≫ lift (𝟙 Δ[1]) (SSet.const x) =
      SSet.yonedaEquiv.symm x ≫ lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 0)))
        (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, SSet.comp_const,
        ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id,
        SSet.yonedaEquiv_symm_zero]
  unfold transportEdge
  change C.map (SimplexCategory.δ _).op _ = _
  rw [SSet.yonedaEquiv_naturality, ← Category.assoc]
  erw [h]
  rw [Category.assoc, P.transport_one, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The degenerate edge of `Δ[0]`. -/
noncomputable def toPoint : Δ[1] ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.{u}.from Δ[1]

theorem edge_eq_of_endpoints (e : (Δ[1] : SSet.{u}) _⦋1⦌) (h₀ : (Δ[1] : SSet.{u}).δ 1 e =
    SSet.stdSimplex.obj₀Equiv.symm 0) (h₁ : (Δ[1] : SSet.{u}).δ 0 e =
    SSet.stdSimplex.obj₀Equiv.symm 1) :
    e = SSet.stdSimplex.edge 1 0 1 (by decide) := by
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  · exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ => v 0) h₀
  · exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ => v 0) h₁

/-- Forced value of `α!`: for `Δ[1] ⟶ Δ[0]` and the degenerate edge, every pushforward fixes the
vertex `0`, since the transport edge out of `0` is coCartesian and `0 → 1` is not. -/
theorem cocartesianPushforward_toPoint_functor_zero
    (P : SSet.CocartesianPushforward toPoint.{u} toPoint)
    (x : (SSet.fiberSubcomplex toPoint.{u}
      (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ toPoint)) : SSet) _⦋0⦌)
    (hx : x.1 = SSet.stdSimplex.obj₀Equiv.symm 0) :
    (P.functor.app _ x).1 = SSet.stdSimplex.obj₀Equiv.symm 0 := by
  obtain ⟨k, hk⟩ : ∃ k, (P.functor.app _ x).1 = SSet.stdSimplex.obj₀Equiv.symm k :=
    ⟨_, (Equiv.symm_apply_apply _ _).symm⟩
  fin_cases k
  · exact hk
  · exact absurd (edge_eq_of_endpoints (transportEdge P x)
      ((transportEdge_δ_one P x).trans hx) ((transportEdge_δ_zero P x).trans hk) ▸
        P.isCocartesianEdge x) not_isCocartesianEdge_edge

section NerveModel

open SSet

namespace NerveTools

section Arrows
variable {D : Type} [Category.{0} D]

theorem arrow_conj {X Y X' Y' : D} (f : X ⟶ Y) (p : X' = X) (q : Y = Y') :
    Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

theorem arrow_comp {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (u : Y₀ ⟶ Y₁)
    (v : Y₁ ⟶ Y₂) (hf : Arrow.mk f = Arrow.mk u) (hg : Arrow.mk g = Arrow.mk v) :
    Arrow.mk (f ≫ g) = Arrow.mk (u ≫ v) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, rfl, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h₂
  rw [h, h₂]

theorem arrow_map {E : Type} [Category.{0} E] (P : D ⥤ E) {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (P.map f) = Arrow.mk (P.map g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

theorem arrow_eq {X Y : D} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) : f = g :=
  (Arrow.mk_inj _ _).1 h

end Arrows

/-- `f : x ⟶ y` is coCartesian for `P` in the strong (1-categorical) sense. -/
def IsStrongCocart {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : Prop :=
  ∀ {z : D} (g : x ⟶ z) (β : P.obj y ⟶ P.obj z), P.map f ≫ β = P.map g →
    ∃! h : y ⟶ z, f ≫ h = g ∧ P.map h = β

theorem IsStrongCocart.of_arrow {D E : Type} [Category.{0} D] [Category.{0} E] {P : D ⥤ E}
    {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : IsStrongCocart P f)
    (h : Arrow.mk f' = Arrow.mk f) : IsStrongCocart P f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {n : ℕ}

/-- The simplex of `Λ[n+2, 0]` given by `g`, which misses a vertex `j ≠ 0`. -/
def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ 0 ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve D)

/-- The arrow `k → k'` of `σ` on a horn simplex `t`. -/
def ar {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, 0] : SSet.{0}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

theorem ar_eq_of {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌)
    (t' : (Λ[n + 2, 0] : SSet.{0}) _⦋d'⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (l l' : Fin (d' + 1)) (h' : l ≤ l') (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') :
    ar σ t k k' h = ar σ t' l l' h' := by
  have h₁ := ar_map σ t (SimplexCategory.mkOfLe k k' h) 0 1 (Fin.zero_le _)
  have h₂ := ar_map σ t' (SimplexCategory.mkOfLe l l' h') 0 1 (Fin.zero_le _)
  have he : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [he] at h₁
  exact h₂.symm.trans h₁ |>.symm

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun h => by
  simpa only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.zero_mod, one_ne_zero] using
    congrArg Fin.val h

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, OfNat.ofNat_ne_zero] at this

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, OfNat.one_ne_ofNat] at this

/-- A vertex `j ≠ 0` of `Λ[n+2, 0]` different from `a` and `b`, when `a ≠ 1`. -/
def jOf (b : Fin (n + 3)) : Fin (n + 3) := if b = 1 then 2 else 1

theorem jOf_ne_zero (b : Fin (n + 3)) : jOf b ≠ 0 := by
  unfold jOf; split_ifs; exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (b : Fin (n + 3)) : jOf b ≠ b := by
  unfold jOf; split_ifs with h
  · rw [h]; exact one_ne_two'.symm
  · exact Ne.symm h

/-- The vertex `a` of the horn. -/
def vtx (a : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_zero a, fun _ => (jOf_ne a).symm⟩

/-- The object of `σ` at the vertex `a`. -/
def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

theorem obj_eq {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

/-- The edge `a → b` of the horn. -/
def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

/-- The morphism `V a ⟶ V b` of `σ` on the edge `a → b`. -/
def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) : V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (hm : ∃ j, j ≠ 0 ∧ j ≠ t.1 k ∧ j ≠ t.1 k') :
    ar σ t k k' h = Arrow.mk (A σ (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 h) hm) := by
  exact (ar_eq_of σ t _ k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem A_self (a : Fin (n + 3)) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ a) :
    A σ a a le_rfl hm = 𝟙 _ := by
  refine arrow_eq ?_
  exact (ar_eq_A σ (vtx a) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((σ.app _ (vtx a)).map_id 0))

theorem A_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (h0 : j ≠ 0) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
    A σ a b hab ⟨j, h0, ha, hb⟩ ≫ A σ b c hbc ⟨j, h0, hb, hc⟩ =
      A σ a c (hab.trans hbc) ⟨j, h0, ha, hc⟩ := by
  let T := hs (SimplexCategory.mkOfLeComp a b c hab hbc) ⟨j, h0, fun k => by
    fin_cases k; exacts [ha.symm, hb.symm, hc.symm]⟩
  have h01 := ar_eq_A σ T 0 1 (by decide) ⟨j, h0, ha, hb⟩
  have h12 := ar_eq_A σ T 1 2 (by decide) ⟨j, h0, hb, hc⟩
  have h02 := ar_eq_A σ T 0 2 (by decide) ⟨j, h0, ha, hc⟩
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((σ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem jOf_ne_of {a b : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ b) : jOf b ≠ a := by
  unfold jOf; split_ifs with hb
  · subst hb
    intro h
    have h₁ : a.val ≤ 1 := by
      simpa only [Fin.le_iff_val_le_val, Fin.coe_ofNat_eq_mod, Nat.one_mod] using hab
    have h₂ : a.val ≠ 1 := fun h' =>
      ha (Fin.ext (by simpa only [Fin.coe_ofNat_eq_mod, Nat.one_mod] using h'))
    have h₃ := congrArg Fin.val h
    rw [Fin.val_two] at h₃
    omega
  · exact Ne.symm ha

theorem eq_zero_of_le_one {a : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ 1) : a = 0 := by
  have h₁ : a.val ≤ 1 := by
    simpa only [Fin.le_iff_val_le_val, Fin.coe_ofNat_eq_mod, Nat.one_mod] using hab
  have h₂ : a.val ≠ 1 := fun h' =>
    ha (Fin.ext (by simpa only [Fin.coe_ofNat_eq_mod, Nat.one_mod] using h'))
  exact Fin.ext (by rw [Fin.val_zero]; omega)

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- A strongly `P`-coCartesian morphism gives a `N(P)`-coCartesian edge of the nerve. -/
theorem isCocartesianEdge_nerveMap {x y : D} (f : x ⟶ y) (hf : IsStrongCocart P f) :
    IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) := by
  intro n σ τ hσ sq
  obtain ⟨G, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  have hP : ∀ {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k'),
      Arrow.mk (P.map (ar σ t k k' h).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply t.1 h))) := fun t k k' h =>
    congrArg (fun φ => Arrow.mk ((φ.app _ t : ComposableArrows E _).map (homOfLE h))) sq.w
  have PV : ∀ a, P.obj (V σ a) = G.obj a := fun a =>
    congrArg Arrow.left (hP (vtx a) 0 0 le_rfl)
  have hPA : ∀ a b hab hm, Arrow.mk (P.map (A σ a b hab hm)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab hm
    exact (arrow_map P (ar_eq_A σ (edg a b hab hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (hP (edg a b hab hm) 0 1 (Fin.zero_le 1))
  have hm01 : ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', one_ne_two'.symm⟩
  have hA01 : IsStrongCocart P (A σ 0 1 (Fin.zero_le 1) hm01) := by
    refine hf.of_arrow ((ar_eq_A σ (edg 0 1 (Fin.zero_le 1) hm01) 0 1 (Fin.zero_le 1)
      hm01).symm.trans ?_)
    have he : horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) hm01 :=
      Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    unfold ar
    rw [← he, hσ]
    rfl
  let β : ∀ b, (1 : Fin (n + 3)) ≤ b → (P.obj (V σ 1) ⟶ P.obj (V σ b)) := fun b hb =>
    eqToHom (PV 1) ≫ G.map (homOfLE hb) ≫ eqToHom (PV b).symm
  have hmb : ∀ b : Fin (n + 3), ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ b := fun b =>
    ⟨jOf b, jOf_ne_zero b, jOf_ne_zero b, jOf_ne b⟩
  have hex : ∀ b (hb : (1 : Fin (n + 3)) ≤ b), ∃! h : V σ 1 ⟶ V σ b,
      A σ 0 1 (Fin.zero_le 1) hm01 ≫ h = A σ 0 b (Fin.zero_le b) (hmb b) ∧
        P.map h = β b hb := by
    intro b hb
    refine hA01 _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (hPA _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (hPA _ _ _ _).symm
    exact congrArg Arrow.mk (G.map_comp _ _).symm
  choose H hH using hex
  let L : ∀ a b : Fin (n + 3), a ≤ b → (V σ a ⟶ V σ b) := fun a b hab =>
    if ha : a = 1 then eqToHom (congrArg (V σ) ha) ≫ H b (ha ▸ hab) ≫ 𝟙 _
    else A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩
  have L1 : ∀ b hb, L 1 b hb = H b hb := fun b hb => by
    simp only [L, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have L2 : ∀ a b hab (ha : a ≠ 1), L a b hab =
      A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩ := fun a b hab ha => by
    simp only [L, dif_neg ha]
  have LA : ∀ a b hab (j : Fin (n + 3)) (hj0 : j ≠ 0) (hja : j ≠ a) (hjb : j ≠ b),
      L a b hab = A σ a b hab ⟨j, hj0, hja, hjb⟩ := by
    intro a b hab j hj0 hja hjb
    by_cases ha : a = 1
    · subst ha
      rw [L1]
      refine ((hH b hab).2 _ ⟨A_comp σ 0 1 b (Fin.zero_le 1) hab j hj0 hj0 hja hjb,
        arrow_eq ((hPA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [L2 a b hab ha]
  have PL : ∀ a b hab, Arrow.mk (P.map (L a b hab)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab
    by_cases ha : a = 1
    · subst ha
      rw [L1, (hH b hab).1.2, arrow_conj]
    · rw [L2 a b hab ha]; exact hPA _ _ _ _
  have key0 : ∀ b c (hbc : b ≤ c), A σ 0 b (Fin.zero_le b) (hmb b) ≫ L b c hbc =
      A σ 0 c (Fin.zero_le c) (hmb c) := by
    intro b c hbc
    by_cases hb : b = 1
    · subst hb
      rw [L1]; exact (hH c hbc).1.1
    · rw [L2 b c hbc hb]
      exact A_comp σ 0 b c _ hbc (jOf c) (jOf_ne_zero c) (jOf_ne_zero c) (jOf_ne_of hb hbc)
        (jOf_ne c)
  let l : ComposableArrows D (n + 2) :=
    { obj := V σ
      map := fun {a b} φ => L a b (leOfHom φ)
      map_id := fun a => by
        by_cases ha : a = 1
        · subst ha
          rw [L1]
          refine ((hH 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [β]
          erw [G.map_id]
          simp only [Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
        · rw [L2 a a le_rfl ha]; exact A_self σ a _
      map_comp := fun {a b c} φ ψ => by
        have hab := leOfHom φ
        have hbc := leOfHom ψ
        by_cases ha : a = 1
        · subst ha
          rw [L1, L1]
          refine ((hH c _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hH b hab).1.1]; exact key0 b c hbc
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (G.map (homOfLE hab)) _ ?_ (PL b c hbc)).trans ?_
            · rw [← L1 b hab]; exact PL 1 b hab
            · exact (congrArg Arrow.mk (G.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hb : b = 1
          · subst hb
            obtain rfl := eq_zero_of_le_one ha hab
            rw [L2 0 c _ ha, L2 0 1 _ ha, L1]
            exact (hH c hbc).1.1.symm
          · rw [L2 a b hab ha, L2 b c hbc hb, L2 a c _ ha]
            exact (A_comp σ a b c hab hbc (jOf c) (jOf_ne_zero c) (jOf_ne_of ha (hab.trans hbc))
              (jOf_ne_of hb hbc) (jOf_ne c)).symm }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve D) (n := ⦋n + 2⦌)).symm l) ?_ ?_)
  · ext m t
    induction m using Opposite.rec with | op m => ?_
    obtain ⟨d⟩ := m
    obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    show (_ : ComposableArrows D d) = _
    refine CategoryTheory.Functor.ext (fun k => (obj_eq σ t k).symm) (fun k k' φ => ?_)
    have hjk : ∀ k, j ≠ t.1 k := fun k h => hj ⟨k, h.symm⟩
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (LA (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 (leOfHom φ)) j hj0 (hjk k)
        (hjk k'))).trans (ar_eq_A σ t k k' (leOfHom φ) ⟨j, hj0, hjk k, hjk k'⟩).symm)
    exact h
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    show (_ : ComposableArrows E (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun a => PV a) (fun a b φ => ?_)
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (PL a b (leOfHom φ))
    exact h

end Lift

end NerveTools

open NerveTools

/-- The collapse `Fin 4 ⥤ Fin 2`, `0, 1 ↦ 0` and `2, 3 ↦ 1`: the Grothendieck opfibration of the
functor `[1] ⥤ Cat` sending `0 ↦ [1]`, `1 ↦ [1]` and `0 → 1` to the constant map at `0`. -/
def collapse : Fin 4 ⥤ Fin 2 :=
  Monotone.functor (f := fun i : Fin 4 => if i.1 < 2 then (0 : Fin 2) else 1) (by
    intro a b h; revert a b; decide)

theorem collapse_obj (i : Fin 4) : collapse.obj i = if i.1 < 2 then 0 else 1 := rfl

/-- The edge `0 → 1` of `N(Fin 2)`. -/
noncomputable def collapseEdge : Δ[1] ⟶ nerve (Fin 2) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

theorem collapseEdge_zero : (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ collapseEdge)).obj 0 = 0 := rfl
theorem collapseEdge_one : (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ collapseEdge)).obj 0 = 1 := rfl

/-- The fiber `{0 < 1}` of `N(collapse)` over `0`. -/
noncomputable abbrev collapseFiber₀ : SSet.{0} :=
  fiberSubcomplex (nerveMap collapse) (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ collapseEdge))

/-- The fiber `{2 < 3}` of `N(collapse)` over `1`. -/
noncomputable abbrev collapseFiber₁ : SSet.{0} :=
  fiberSubcomplex (nerveMap collapse) (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ collapseEdge))

theorem collapse_eq_of_mem {d : (nerve (Fin 2)) _⦋0⦌} {n : ℕ} {x : (nerve (Fin 4)) _⦋n⦌}
    (hx : x ∈ (fiberSubcomplex (nerveMap collapse) d).obj (op ⦋n⦌)) (k : Fin (n + 1)) :
    collapse.obj (x.obj k) = d.obj 0 := by
  simp only [fiberSubcomplex, Subcomplex.preimage_obj, Set.mem_preimage,
    Subcomplex.mem_ofSimplex_obj_iff] at hx
  obtain ⟨g, hg⟩ := hx
  exact (congrArg (fun F : ComposableArrows (Fin 2) n => F.obj k) hg).symm.trans
    (congrArg d.obj (Subsingleton.elim (α := Fin 1) _ _))

theorem lt_two_of_mem₀ {n : ℕ} {x : (nerve (Fin 4)) _⦋n⦌}
    (hx : x ∈ (fiberSubcomplex (nerveMap collapse)
      (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ collapseEdge))).obj (op ⦋n⦌)) (k : Fin (n + 1)) :
    (x.obj k).1 < 2 := by
  have h := collapse_eq_of_mem hx k
  rw [collapseEdge_zero, collapse_obj] at h
  by_contra h'
  rw [if_neg h'] at h
  exact absurd h (by decide)

/-- The transport `h : Δ¹ × {0 < 1} ⟶ N(Fin 4)`: `(0, x) ↦ x` and `(1, x) ↦ 2`. -/
noncomputable def collapseTransport : Δ[1] ⊗ collapseFiber₀ ⟶ nerve (Fin 4) where
  app n := TypeCat.ofHom fun p =>
    Monotone.functor
      (f := fun k => if (stdSimplex.objEquiv p.1).toOrderHom k = 0 then p.2.1.obj k else 2) (by
        intro k k' hk
        have hs := (stdSimplex.objEquiv p.1).toOrderHom.monotone hk
        have hx : (p.2.1.obj k).1 < 2 := by
          induction n using Opposite.rec with | op n => ?_
          obtain ⟨n⟩ := n
          exact lt_two_of_mem₀ p.2.2 k
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact leOfHom (p.2.1.map (homOfLE hk))
        · exact Fin.le_def.2 (by omega)
        · exact absurd (le_antisymm (h₂ ▸ hs) (Fin.zero_le _)) h₁
        · exact le_rfl)
  naturality _ _ _ := rfl

/-- The vertex `2` of the fiber over `1`. -/
def collapseTop : collapseFiber₁ _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (2 : Fin 4),
    (mem_fiber_zero_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

/-- A collapse `x ⟶ 2`, `x` in the fiber over `0`, is strongly coCartesian. -/
theorem isStrongCocart_collapse {a : Fin 4} (ha : a.1 < 2) :
    IsStrongCocart collapse (homOfLE (by omega : a ≤ 2)) := by
  intro z g β _
  have key : ∀ z : Fin 4, (1 : Fin 2) ≤ (if z.1 < 2 then 0 else 1) → 2 ≤ z := by decide
  have hz : (2 : Fin 4) ≤ z := key z (leOfHom β)
  exact ⟨homOfLE hz, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

/-- The pushforward of `N(collapse)` along `0 → 1`: `α!` collapses the fiber `{0 < 1}` onto `2`,
so it is not an isomorphism (the fibers have two vertices each). -/
noncomputable def collapsePushforward :
    SSet.CocartesianPushforward (nerveMap collapse) collapseEdge where
  functor := SSet.const collapseTop
  transport := collapseTransport
  transport_zero := by
    ext n ⟨x, hx⟩ k
    show (if _ then x.obj k else 2 : Fin 4).val = (x.obj k).val
    exact congrArg Fin.val (if_pos rfl)
  transport_one := by
    ext n ⟨x, hx⟩ k
    show (if _ then x.obj k else 2 : Fin 4).val = 2
    exact congrArg Fin.val (if_neg fun h => absurd (congrArg Fin.val h) Nat.one_ne_zero)
  transport_comp := by
    ext n ⟨s, x⟩ k
    induction n using Opposite.rec with | op n => ?_
    obtain ⟨n⟩ := n
    show (collapse.obj (if (stdSimplex.objEquiv s).toOrderHom k = 0 then x.1.obj k else 2)).val =
      ((ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))).obj
        ((stdSimplex.objEquiv s).toOrderHom k)).val
    split_ifs with h
    · rw [collapse_eq_of_mem x.2 k, collapseEdge_zero, h]; rfl
    · have h1 : (stdSimplex.objEquiv s).toOrderHom k = 1 := Fin.eq_one_of_ne_zero _ h
      rw [h1]; rfl
  isCocartesianEdge x := by
    have hx := lt_two_of_mem₀ x.2 0
    have he : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ collapseTransport) =
        ComposableArrows.mk₁ (homOfLE (by omega : x.1.obj 0 ≤ 2)) :=
      ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    rw [he]
    exact isCocartesianEdge_nerveMap collapse _ (isStrongCocart_collapse hx)

/-- The horn `Λ[2, 0] ⟶ N(Fin 4)` with edges `a → 3` on `{0, 1}` and `a → 2` on `{0, 2}`. -/
noncomputable def collapseHorn {a : Fin 4} (ha : a.1 < 2) : (Λ[2, 0] : SSet.{0}) ⟶ nerve (Fin 4) :=
  horn₂₀.isPushout.desc
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by omega : a ≤ 3))))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by omega : a ≤ 2))))
    (SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl))

/-- The `2`-simplex `0 → 1 → 1` of `N(Fin 2)`. -/
noncomputable def collapseSimplex : Δ[2] ⟶ nerve (Fin 2) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₂ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    (homOfLE (le_refl (1 : Fin 2))))

/-- An edge `a → 3` out of the fiber over `0` is not coCartesian for `N(collapse)`: the horn
`collapseHorn` over `0 → 1 → 1` would need `3 ≤ 2`. -/
theorem not_isCocartesianEdge_collapse_three {a : Fin 4} (ha : a.1 < 2) :
    ¬ IsCocartesianEdge (nerveMap collapse)
      (ComposableArrows.mk₁ (homOfLE (by omega : a ≤ 3)) : (nerve (Fin 4)) _⦋1⦌) := by
  intro h
  have ha0 : collapse.obj a = 0 := by rw [collapse_obj, if_pos ha]
  have h01 : horn₂₀.ι₀₁ ≫ collapseHorn ha =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by omega : a ≤ 3))) :=
    horn₂₀.isPushout.inl_desc _ _ _
  have h02 : horn₂₀.ι₀₂ ≫ collapseHorn ha =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by omega : a ≤ 2))) :=
    horn₂₀.isPushout.inr_desc _ _ _
  have he : horn.edge.{0} (0 + 2) 0 0 1 (Fin.zero_le _) (by decide) =
      horn₂₀.ι₀₁.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  have w : collapseHorn ha ≫ nerveMap collapse = Λ[2, 0].ι ≫ collapseSimplex := by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, h01, horn.ι_ι_assoc]
      exact SSet.yonedaEquiv.injective (ComposableArrows.ext₁ ha0 rfl (Subsingleton.elim _ _))
    · rw [← Category.assoc, h02, horn.ι_ι_assoc]
      exact SSet.yonedaEquiv.injective (ComposableArrows.ext₁ ha0 rfl (Subsingleton.elim _ _))
  obtain ⟨⟨l⟩⟩ := h 0 (collapseHorn ha) collapseSimplex (by
    rw [he, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.id_comp, h01]
    exact Equiv.apply_symm_apply _ _) ⟨w⟩
  have l1 := congrArg (fun f => SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ f)) l.fac_left
  have l2 := congrArg (fun f => SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ f)) l.fac_left
  simp only [h01, h02, horn.ι_ι_assoc] at l1 l2
  have e1 : (SSet.yonedaEquiv l.l).obj 1 = 3 :=
    congrArg (fun F : ComposableArrows (Fin 4) 1 => F.obj 1)
      (((SSet.yonedaEquiv_naturality (SimplexCategory.δ 2) l.l).trans l1).trans
        (Equiv.apply_symm_apply _ _))
  have e2 : (SSet.yonedaEquiv l.l).obj 2 = 2 :=
    congrArg (fun F : ComposableArrows (Fin 4) 1 => F.obj 1)
      (((SSet.yonedaEquiv_naturality (SimplexCategory.δ 1) l.l).trans l2).trans
        (Equiv.apply_symm_apply _ _))
  have hle := leOfHom ((SSet.yonedaEquiv l.l).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  rw [e1, e2] at hle
  exact absurd hle (by decide)

/-- Forced value of `α!` on `N(collapse)`: every pushforward along `0 → 1` sends each vertex of the
fiber `{0 < 1}` to `2`, not to `3`, because the transport edges are coCartesian (value of
`ht-con-pushforward-functor-for-a-cocartesian-fibration-of-categorie`). -/
theorem cocartesianPushforward_collapse_functor
    (Q : SSet.CocartesianPushforward (nerveMap collapse) collapseEdge)
    (x : collapseFiber₀ _⦋0⦌) : Q.functor.app _ x = collapseTop := by
  have hy := collapse_eq_of_mem (Q.functor.app _ x).2 0
  rw [collapseEdge_one] at hy
  have hx := lt_two_of_mem₀ x.2 0
  have key : ∀ b : Fin 4, collapse.obj b = 1 → b = 2 ∨ b = 3 := by decide
  apply Subtype.ext
  apply ComposableArrows.ext₀
  rcases key _ hy with h2 | h3
  · exact h2
  · exfalso
    have he : transportEdge Q x =
        ComposableArrows.mk₁ (homOfLE (by omega : x.1.obj 0 ≤ 3)) :=
      ComposableArrows.ext₁
        (congrArg (fun F : ComposableArrows (Fin 4) 0 => F.obj 0) (transportEdge_δ_one Q x))
        ((congrArg (fun F : ComposableArrows (Fin 4) 0 => F.obj 0)
          (transportEdge_δ_zero Q x)).trans h3) (Subsingleton.elim _ _)
    exact not_isCocartesianEdge_collapse_three hx (he ▸ Q.isCocartesianEdge x)

end NerveModel

/-- Every edge of `N(Δ^op)` is coCartesian for the trivial monoidal structure. -/
theorem trivialMonoidal_isCocartesianEdge (f : SSet.deltaOpNerve.{u} _⦋1⦌) :
    SSet.IsCocartesianEdge SSet.trivialMonoidal f :=
  isCocartesianEdge_id _ f

/-- The fiber of the trivial monoidal structure over a vertex `d` has the single vertex `d`: the
underlying category is terminal. -/
theorem mem_trivialMonoidal_fiber_iff (d x : SSet.deltaOpNerve.{u} _⦋0⦌) :
    x ∈ (SSet.fiberSubcomplex SSet.trivialMonoidal d).obj (op ⦋0⦌) ↔ x = d :=
  (mem_fiber_zero_iff _ d x).trans Iff.rfl

/-- The identity of a monoidal ∞-category is a monoidal functor. -/
theorem isMonoidal_id {M : SSet.{u}} (p : M ⟶ SSet.deltaOpNerve.{u}) :
    SSet.IsMonoidal p p (𝟙 M) :=
  ⟨Category.id_comp p, fun _ _ hf => hf⟩

/-- A lax monoidal functor commutes with the projections to `N(Δ^op)`. -/
theorem IsLaxMonoidal.comp_eq {M N : SSet.{u}} {p : M ⟶ SSet.deltaOpNerve.{u}}
    {q : N ⟶ SSet.deltaOpNerve.{u}} {F : M ⟶ N} (h : SSet.IsLaxMonoidal p q F) : F ≫ q = p :=
  h.1

/-- A monoidal functor is lax monoidal. -/
theorem isLaxMonoidal_of_isMonoidal {M N : SSet.{u}}
    {p : M ⟶ SSet.deltaOpNerve.{u}} {q : N ⟶ SSet.deltaOpNerve.{u}}
    {F : M ⟶ N} (h : SSet.IsMonoidal p q F) : SSet.IsLaxMonoidal p q F :=
  ⟨h.1, fun f _ hf => h.2 f trivial hf⟩

/-- The edge of `N(Δ^op)` named by a map of `Δ`. -/
def deltaOpEdge {a b : SimplexCategory} (α : a ⟶ b) : SSet.deltaOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ α.op)

/-- Identities of `Δ` are inert (convex). -/
theorem isInertDeltaOpEdge_id (n : SimplexCategory) :
    SSet.IsInertDeltaOpEdge (deltaOpEdge.{u} (𝟙 n)) := by
  show SimplexCategory.IsInert (𝟙 n)
  exact ⟨0, (Nat.zero_add _).le, by
    ext i
    simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, SimplexCategory.subinterval,
      SimplexCategory.mkHom, SimplexCategory.mk_len, add_zero, Fin.eta,
      SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk]⟩

/-- The face `δ₁ : [1] → [2]` (image `{0, 2}`) is not inert (convex). -/
theorem not_isInertDeltaOpEdge_δ :
    ¬ SSet.IsInertDeltaOpEdge (deltaOpEdge.{u} (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) := by
  show ¬ SimplexCategory.IsInert (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)
  rintro ⟨j, hj, h⟩
  have h₀ := congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ => (f.toOrderHom 0 : ℕ)) h
  have h₁ := congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ => (f.toOrderHom 1 : ℕ)) h
  change (0 : ℕ) = 0 + j at h₀
  change (2 : ℕ) = 1 + j at h₁
  omega

/-- A simplex of a `largestWith` subcomplex satisfies its predicate. -/
theorem of_mem_largestWith {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    (hx : x ∈ (SSet.Subcomplex.largestWith X 0 R).obj (op ⦋0⦌)) : R x := by
  simp only [SSet.Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

/-- A vertex satisfying the predicate lies in `largestWith _ 0`. -/
theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (SSet.Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : SSet.Subcomplex.ofSimplex x ≤ SSet.Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa only [op_id, Functor.map_id_apply] using hx
  exact hle _ (SSet.Subcomplex.mem_ofSimplex_obj x)

/-- Vertices of `funOver p q E` are the functors over `S` preserving coCartesian edges over `E`
(vertex characterisation of `ht-con-categories-of-lax-monoidal-functors`). -/
theorem mem_funOver_zero_iff {S M N : SSet.{u}} (p : M ⟶ S) (q : N ⟶ S) (E : S _⦋1⦌ → Prop)
    (v : (SSet.relativeFunctorSpace p q) _⦋0⦌) :
    v ∈ (SSet.funOver p q E).obj (op ⦋0⦌) ↔ ∀ e, SSet.IsCocartesianEdge p e → E (p.app _ e) →
      SSet.IsCocartesianEdge q ((SSet.relativeFunctorSpace.toHom v).app _ e) :=
  ⟨fun h e he hE => of_mem_largestWith h e ⟨he, hE⟩,
    fun h => mem_largestWith_zero fun e he => h e he.1 he.2⟩

/-- A simplex of `Map_S(M, N)` with a vertex outside `funOver p q E` is not in `funOver p q E`. -/
theorem not_mem_funOver_of_vertex {S M N : SSet.{u}} (p : M ⟶ S) (q : N ⟶ S)
    (E : S _⦋1⦌ → Prop) {n : SimplexCategory} (σ : (SSet.relativeFunctorSpace p q).obj (op n))
    (g : ⦋0⦌ ⟶ n)
    (hg : (SSet.relativeFunctorSpace p q).map g.op σ ∉ (SSet.funOver p q E).obj (op ⦋0⦌)) :
    σ ∉ (SSet.funOver p q E).obj (op n) :=
  fun h => hg ((SSet.funOver p q E).map g.op h)

/-- A vertex of `Map_S(M, N)` names a functor over `S`. -/
theorem toHom_comp {S M N : SSet.{u}} {p : M ⟶ S} {q : N ⟶ S}
    (v : (SSet.relativeFunctorSpace p q) _⦋0⦌) : SSet.relativeFunctorSpace.toHom v ≫ q = p := by
  have hc := congrArg (fun φ => SSet.yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom M).map q) (g := SSet.const (X := Δ[0])
      (SSet.yonedaEquiv (MonoidalClosed.curry (fst M Δ[0] ≫ p)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.comp_const] at hc
  rw [SSet.relativeFunctorSpace.toHom, SSet.homOfVertex, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hc,
    ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- Agreement: the vertices of `Fun^{⊗,lax}(M^⊗, N^⊗) = funOver p q IsInertDeltaOpEdge` are the
lax monoidal functors over `N(Δ^op)`. -/
theorem mem_funOver_inert_iff_isLaxMonoidal {M N : SSet.{u}} (p : M ⟶ SSet.deltaOpNerve.{u})
    (q : N ⟶ SSet.deltaOpNerve.{u}) (v : (SSet.relativeFunctorSpace p q) _⦋0⦌) :
    v ∈ (SSet.funOver p q SSet.IsInertDeltaOpEdge).obj (op ⦋0⦌) ↔
      SSet.IsLaxMonoidal p q (SSet.relativeFunctorSpace.toHom v) :=
  (mem_funOver_zero_iff p q _ v).trans
    ⟨fun h => ⟨toHom_comp v, fun e hE he => h e he hE⟩, fun h e he hE => h.2 e hE he⟩

/-- `Fun^⊗(M^⊗, N^⊗) ⊆ Fun^⊗,lax(M^⊗, N^⊗)`. -/
theorem funMonoidal_le_funLaxMonoidal {M N : SSet.{u}}
    (p : M ⟶ SSet.deltaOpNerve.{u}) (q : N ⟶ SSet.deltaOpNerve.{u}) :
    SSet.funOver p q (fun _ => True) ≤ SSet.funOver p q SSet.IsInertDeltaOpEdge :=
  sSup_le_sSup fun _ hB x hx e he => hB x hx e ⟨he.1, trivial⟩

/-- Identities of `Fin_*` are inert. -/
theorem isInert_id (n : FinPointed) : FinPointed.inert (𝟙 n) :=
  fun j => ⟨some j, rfl, fun _ h => h⟩

/-- The fold map `⟨2⟩ ⟶ ⟨1⟩`, both non-base points to `1`. -/
def fold : FinPointed.of 2 ⟶ FinPointed.of 1 := FinPointed.ofPartial fun _ => some 0

/-- The fold map is not inert: `1` has two preimages. -/
theorem not_isInert_fold : ¬ FinPointed.inert fold := fun h => by
  obtain ⟨x, -, hx⟩ := h 0
  exact absurd ((hx (some 0) rfl).trans (hx (some 1) rfl).symm) (by decide)

/-- The map `⟨1⟩ ⟶ ⟨1⟩` constant at the base point is not inert: `1` has no preimage (the
surjectivity half of inertness). -/
theorem not_isInert_toBase : ¬ FinPointed.inert (FinPointed.ofPartial fun _ : Fin 1 => none :
    FinPointed.of 1 ⟶ FinPointed.of 1) := fun h => by
  obtain ⟨x, hx, -⟩ := h 0
  cases x <;> exact absurd hx (by
    simp only [FinPointed.ofPartial, Option.bind_fun_none, InducedCategory.homMk_hom, Fin.isValue,
      reduceCtorEq, not_false_eq_true])

/-- Vertices of `Fun^{⊗,lax}` over `N(Fin_*)` are the functors preserving coCartesian edges over
inert maps. -/
theorem mem_laxSymmetricMonoidalFunctors_zero_iff {M N : SSet.{u}}
    (p : M ⟶ SSet.finPointedNerve.{u}) (q : N ⟶ SSet.finPointedNerve.{u})
    (v : (SSet.relativeFunctorSpace p q) _⦋0⦌) :
    v ∈ (SSet.laxSymmetricMonoidalFunctors p q).obj (op ⦋0⦌) ↔ ∀ e, SSet.IsCocartesianEdge p e →
      FinPointed.inert (p.app _ e).down.hom →
        SSet.IsCocartesianEdge q ((SSet.relativeFunctorSpace.toHom v).app _ e) :=
  mem_funOver_zero_iff p q _ v

/-- Agreement: `Fun^⊗(M^⊗, N^⊗) = funOver p q ⊤` over `N(Fin_*)` is the imported
`SSet.symmetricMonoidalFunctors p q`. -/
theorem funOver_top_eq_symmetricMonoidalFunctors {M N : SSet.{u}}
    (p : M ⟶ SSet.finPointedNerve.{u}) (q : N ⟶ SSet.finPointedNerve.{u}) :
    SSet.funOver p q (fun _ => True) = SSet.symmetricMonoidalFunctors p q := by
  unfold SSet.funOver SSet.symmetricMonoidalFunctors
  congr 1
  funext e
  exact and_true _

/-- Agreement: `Fun^{⊗,lax}(M^⊗, N^⊗) = laxSymmetricMonoidalFunctors p q` is the imported
`SSet.operadAlgebras p q` (`Alg_{M^⊗}(N^⊗)`). -/
theorem laxSymmetricMonoidalFunctors_eq_operadAlgebras {M N : SSet.{u}}
    (p : M ⟶ SSet.finPointedNerve.{u}) (q : N ⟶ SSet.finPointedNerve.{u}) :
    SSet.laxSymmetricMonoidalFunctors p q = SSet.operadAlgebras p q := by
  unfold SSet.laxSymmetricMonoidalFunctors SSet.funOver SSet.operadAlgebras
    SSet.edgePreservingFunctors
  congr 1
  funext v
  have hv := toHom_comp v
  apply propext
  constructor
  · rintro h e ⟨hi, hc⟩
    refine ⟨?_, h e ⟨hc, hi⟩⟩
    rw [← hv] at hi
    exact hi
  · rintro h e ⟨hc, hi⟩
    exact (h e ⟨hi, hc⟩).2

end CategoryTheory.OpfibrationSanity

