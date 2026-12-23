import Canon.AlgebraicTopology.Quasicategory.Cosmos.Cartesian

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra InfinityCosmos

namespace CartesianSanity

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]

omit [CategoryWithFibrations C] in
/-- Characterisation: the composite `E^{Δ²} ⟶ E^{Λ²₂} ⟶ E^𝟚` of the Leibniz data is restriction
along the face `d⁰ : 𝟚 ⟶ Δ²`, the edge `1 → 2`, so cartesianness is tested at the final edge.
Catalogue: ht-def-cartesian-morphism. -/
theorem HornLeibniz.restriction_edge {E B : C} {p : E ⟶ B} {P : ArrowObject E}
    (D : HornLeibniz p P) :
    IsRestriction (SSet.stdSimplex.δ (0 : Fin 3)) D.E₂ P (D.r ≫ D.e) := by
  have hr : _ = _ := D.hr
  have he : _ = _ := D.he
  rw [IsRestriction, eHomWhiskerRight_comp, ← Category.assoc, ← he, Category.assoc, ← hr,
    ← Category.assoc]
  exact congrArg (· ≫ D.E₂.counit) (SSet.horn.ι_ι (n := 1) 2 0 (by decide)).symm

omit [CategoryWithFibrations C] in
/-- Characterisation: `p` carries the domain and codomain of a lift `ψ` of `β` to the domain
and codomain of `β`.
Catalogue: ht-def-cartesian-lift. -/
theorem IsLift.over {E B X : C} {p : E ⟶ B} {R : RightComma p} {ψ : X ⟶ R.arrE.obj}
    {β : X ⟶ R.obj} (h : IsLift R ψ β) :
    ψ ≫ R.arrE.dom ≫ p = β ≫ R.φ ≫ R.arrB.dom ∧ ψ ≫ R.arrE.cod ≫ p = β ≫ R.φ ≫ R.arrB.cod :=
  ⟨by rw [R.dom_comm, reassoc_of% h.1], by rw [R.cod_comm, reassoc_of% h.1]⟩

/-- Characterisation: the generic cartesian lift `χ : Hom_B(B, p) ⟶ E^𝟚` has codomain the leg
`q₁ : Hom_B(B, p) ⟶ E` of the right comma cone.
Catalogue: ht-def-generic-cartesian-morphism. -/
theorem IsGenericCartesianLift.cod_eq {E B : C} {p : E ⟶ B} {R : RightComma p}
    {χ : R.obj ⟶ R.arrE.obj} (h : IsGenericCartesianLift R χ) : χ ≫ R.arrE.cod = R.q₁ :=
  h.2.2.trans (Category.id_comp _)

/-- Characterisation: restricting the generic lift along `⌜β⌝ : X ⟶ Hom_B(B, p)` lifts `β`.
Catalogue: ht-def-generic-cartesian-morphism. -/
theorem IsGenericCartesianLift.isLift_comp {E B X : C} {p : E ⟶ B} {R : RightComma p}
    {χ : R.obj ⟶ R.arrE.obj} (h : IsGenericCartesianLift R χ) (β : X ⟶ R.obj) :
    IsLift R (β ≫ χ) β :=
  ⟨by rw [Category.assoc, h.2.1, Category.id_comp],
    by rw [Category.assoc, h.2.2, Category.id_comp]⟩

/-- Characterisation: an action `β^* : E_b ⟶ E_a` lands over the domain `a` of `β`.
Catalogue: ht-con-action-of-an-arrow-on-fibers-of-a-cartesian-fibration. -/
theorem IsActionOnFibers.lies_over {E B X Ea Eb : C} {p : E ⟶ B} {R : RightComma p}
    {β : X ⟶ R.arrB.obj} {ℓa : Ea ⟶ E} {πa : Ea ⟶ X} {ℓb : Eb ⟶ E} {πb : Eb ⟶ X}
    {f : Eb ⟶ Ea} (h : IsActionOnFibers R β ℓa πa ℓb πb f) :
    f ≫ ℓa ≫ p = πb ≫ β ≫ R.arrB.dom := by
  rw [h.1.w, ← Category.assoc, h.2.2.1]

section Reindexing

variable {E B X Ea Eb : C} {p : E ⟶ B} {R : RightComma p} {χ : R.obj ⟶ R.arrE.obj}
  (hχ : IsGenericCartesianLift R χ) (β : X ⟶ R.arrB.obj) {ℓa : Ea ⟶ E} {πa : Ea ⟶ X}
  (ha : IsPullback ℓa πa p (β ≫ R.arrB.dom)) (πb : Eb ⟶ X) (k : Eb ⟶ R.obj)
  (hk : k ≫ R.φ = πb ≫ β)

/-- Characterisation: `β^*` followed by the fibre inclusion is the domain of the generic lift at
`k`, and `β^*` commutes with the projections to `X`.
Catalogue: ht-con-reindexing-functor-of-a-fibration. -/
theorem reindexing_spec :
    reindexing hχ β ha πb k hk ≫ ℓa = k ≫ χ ≫ R.arrE.dom ∧
      reindexing hχ β ha πb k hk ≫ πa = πb :=
  ⟨ha.lift_fst _ _ _, ha.lift_snd _ _ _⟩

/-- Characterisation: `β^*` is the domain of the arrow `k ≫ χ`, which lifts `k` and lies over
`β` (matching (5.0.1) up to the cartesianness of `k ≫ χ`).
Catalogue: ht-con-reindexing-functor-of-a-fibration. -/
theorem reindexing_isLift :
    IsLift R (k ≫ χ) k ∧ (k ≫ χ) ≫ R.arrMap = πb ≫ β ∧
      (k ≫ χ) ≫ R.arrE.dom = reindexing hχ β ha πb k hk ≫ ℓa :=
  ⟨IsGenericCartesianLift.isLift_comp hχ k,
    by rw [Category.assoc, hχ.2.1, Category.id_comp, hk],
    by rw [(reindexing_spec hχ β ha πb k hk).1, Category.assoc]⟩

/-- Characterisation (Remark 5.2.7 against (5.0.1)): when `E_b` is the fibre over `b`, `k` has
`E`-leg the fibre inclusion `ℓ_b` and the restricted generic lift `k ≫ χ` is `p`-cartesian,
`β^*` is an action of `β` on the fibres.
Catalogue: ht-con-reindexing-functor-of-a-fibration. -/
theorem reindexing_isActionOnFibers {ℓb : Eb ⟶ E} (hb : IsPullback ℓb πb p (β ≫ R.arrB.cod))
    (hkq : k ≫ R.q₁ = ℓb) (hcart : IsCartesianArrow p R.arrE (k ≫ χ)) :
    IsActionOnFibers R β ℓa πa ℓb πb (reindexing hχ β ha πb k hk) :=
  ⟨ha, hb, (reindexing_spec hχ β ha πb k hk).2, k ≫ χ, hcart,
    (reindexing_isLift hχ β ha πb k hk).2.1,
    by rw [Category.assoc, IsGenericCartesianLift.cod_eq hχ, hkq],
    (reindexing_isLift hχ β ha πb k hk).2.2⟩

end Reindexing

/-- Characterisation: a cartesian functor commutes with the fibrations and carries `q`-cartesian
arrows to `p`-cartesian arrows.
Catalogue: ht-def-cartesian-functor. -/
theorem IsCartesianFunctor.map_isCartesianArrow {E B F A : C} {p : E ⟶ B} {q : F ⟶ A}
    {h : F ⟶ E} {k : A ⟶ B} (hf : IsCartesianFunctor p q h k) {PF : ArrowObject F}
    {PE : ArrowObject E} {hArr : PF.obj ⟶ PE.obj} (hh : IsCotensorMap h PF PE hArr) {X : C}
    {ψ : X ⟶ PF.obj} (hψ : IsCartesianArrow q PF ψ) :
    IsCartesianArrow p PE (ψ ≫ hArr) ∧ q ≫ k = h ≫ p :=
  ⟨hf.2.2.2 PF PE hArr hh X ψ hψ, hf.2.2.1⟩

/-- Characterisation: a vertex `h` of `Fun_B^cart(F ↠ B, E ↠ B)` is a cartesian functor over `B`.
Catalogue: ht-con-sub-quasi-category-of-cartesian-functors-between-two-cartesi. -/
theorem isCartesianFunctor_of_mem_cartesianFunctorSpace {E F B : C} {p : E ⟶ B} {q : F ⟶ B}
    {h : F ⟶ E} (hh : homEquiv' F E h ∈ (cartesianFunctorSpace p q).obj (op ⦋0⦌)) :
    IsCartesianFunctor p q h (𝟙 B) := by
  simpa using hh.2 (𝟙 _)

end General

section Toy

/-- The codiscrete category on two objects; `b` selects the isofibrations. -/
def Ch (_ : Bool) : Type := Codiscrete (Fin 2)

variable {b : Bool}

instance : Category.{0} (Ch b) := inferInstanceAs (Category (Codiscrete (Fin 2)))

/-- The unique morphism of `Ch b`. -/
def chHom (X Y : Ch b) : X ⟶ Y := Unit.unit

instance (X Y : Ch b) : Subsingleton (X ⟶ Y) := inferInstanceAs (Subsingleton Unit)

/-- The two objects. -/
def o₀ : Ch b := Codiscrete.mk 0

/-- The two objects. -/
def o₁ : Ch b := Codiscrete.mk 1

theorem o₀_ne_o₁ : (o₀ : Ch b) ≠ o₁ := fun h ↦
  absurd (congrArg Codiscrete.as h) (by decide : (0 : Fin 2) ≠ 1)

instance : EnrichedCategory SSet.{0} (Ch b) where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

/-- Every functor space of `Ch b` is the point. -/
def chIsTerminal (X Y : Ch b) : IsTerminal (X ⟶[SSet.{0}] Y) := isTerminalTensorUnit

instance : SimplicialCategory (Ch b) where
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ chHom _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ (chIsTerminal _ _).hom_ext _ _⟩
  homEquiv_id _ := (chIsTerminal _ _).hom_ext _ _
  homEquiv_comp _ _ := (chIsTerminal _ _).hom_ext _ _

/-- All maps (`b = true`) or the endomorphisms are isofibrations. -/
instance : CategoryWithFibrations (Ch b) := ⟨fun X Y _ ↦ b = true ∨ X = Y⟩

theorem fibration_ch_true {X Y : Ch true} (f : X ⟶ Y) : Fibration f := ⟨Or.inl rfl⟩

theorem fibration_id_ch (X : Ch b) : Fibration (𝟙 X) := ⟨Or.inr rfl⟩

theorem not_fibration_ch_false (f : (o₀ : Ch false) ⟶ o₁) : ¬ Fibration f := fun h ↦
  Or.elim h.mem Bool.false_ne_true o₀_ne_o₁

/-- The cotensor `A^U = A` in `Ch b`. -/
def chCotensor (U : SSet.{0}) (A : Ch b) : EnrichedCotensor SSet.{0} U A where
  obj := A
  counit := toUnit _
  isIso_comparison X := isIso_of_isTerminal (chIsTerminal X A)
    (IsTerminal.isTerminalObj (ihom U) _ (chIsTerminal X A)) _

theorem isEquivalence_ch {Q₁ Q₂ : Ch b} (m : Q₁ ⟶ Q₂) : IsEquivalence m := fun Y ↦ by
  have h₁ : eHomWhiskerLeft SSet.{0} Y m ≫ (chIsTerminal Y Q₁).from _ = 𝟙 _ :=
    (chIsTerminal Y Q₁).hom_ext _ _
  have h₂ : (chIsTerminal Y Q₁).from _ ≫ eHomWhiskerLeft SSet.{0} Y m = 𝟙 _ :=
    (chIsTerminal Y Q₂).hom_ext _ _
  exact ⟨(chIsTerminal Y Q₁).from _, by rw [h₁]; exact ⟨Iso.refl _⟩,
    by rw [h₂]; exact ⟨Iso.refl _⟩⟩

theorem chIsPullback {W X Y Z : Ch b} (fst : W ⟶ X) (snd : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback fst snd f g :=
  ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun _ ↦ chHom _ _)
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩⟩

/-- A product of points is terminal. -/
def isTerminalTensor {A B : SSet.{0}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun T ↦ lift (hA.from T) (hB.from T))
    (fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _))

theorem isPullback_of_isTerminal {W X Y Z : SSet.{0}} (fst : W ⟶ X) (snd : W ⟶ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) (hW : IsTerminal W) (hX : IsTerminal X) (hY : IsTerminal Y)
    (hZ : IsTerminal Z) : IsPullback fst snd f g :=
  ⟨⟨hZ.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ hW.from s.pt)
    (fun _ ↦ hX.hom_ext _ _) (fun _ ↦ hY.hom_ext _ _) (fun _ _ _ _ ↦ hW.hom_ext _ _)⟩⟩

/-- The Leibniz data in `Ch b`. -/
def chLeibniz {E B : Ch b} (p : E ⟶ B) (P : ArrowObject E) : HornLeibniz p P where
  E₂ := chCotensor _ E
  EΛ := chCotensor _ E
  B₂ := chCotensor _ B
  BΛ := chCotensor _ B
  r := chHom _ _
  s := chHom _ _
  q := chHom _ _
  t := chHom _ _
  e := chHom _ _
  hr := (chIsTerminal _ _).hom_ext _ _
  hs := (chIsTerminal _ _).hom_ext _ _
  hq := (chIsTerminal _ _).hom_ext _ _
  ht := (chIsTerminal _ _).hom_ext _ _
  he := (chIsTerminal _ _).hom_ext _ _
  L := E
  a := chHom _ _
  b := chHom _ _
  isPullback := chIsPullback _ _ _ _
  ℓ := chHom _ _
  ℓ_a := Subsingleton.elim _ _
  ℓ_b := Subsingleton.elim _ _

/-- The lifting data (arrow objects and right comma) in `Ch b`. -/
def chRightComma {E B : Ch b} (p : E ⟶ B) : RightComma p where
  arrE := chCotensor _ E
  arrB := chCotensor _ B
  arrMap := chHom _ _
  isCotensorMap := (chIsTerminal _ _).hom_ext _ _
  dom_comm := Subsingleton.elim _ _
  cod_comm := Subsingleton.elim _ _
  obj := E
  φ := chHom _ _
  q₁ := chHom _ _
  q₀ := chHom _ _
  isRightRepresentation X := isPullback_of_isTerminal _ _ _ _ (chIsTerminal X _)
    (chIsTerminal X _) (isTerminalTensor (chIsTerminal X _) (chIsTerminal X _))
    (isTerminalTensor (chIsTerminal X _) (chIsTerminal X _))

/-- Degenerate case: when every map is an isofibration and every induced map is an isomorphism
(`Ch true`), every arrow is `p`-cartesian.
Catalogue: ht-def-cartesian-morphism. -/
theorem isCartesianArrow_ch {E B X : Ch true} (p : E ⟶ B) (P : ArrowObject E) (ψ : X ⟶ P.obj) :
    IsCartesianArrow p P ψ :=
  ⟨fibration_ch_true p, fun _ _ _ _ _ _ _ m _ _ _ _ ↦ ⟨fibration_ch_true m, isEquivalence_ch m⟩⟩

/-- Non-instance: in `Ch false` the identity isofibration has no cartesian arrows. The induced
map may be the map `o₀ ⟶ o₁`, an equivalence that is not an isofibration.
Catalogue: ht-def-cartesian-morphism. -/
theorem not_isCartesianArrow_ch {X : Ch false} (P : ArrowObject (o₀ : Ch false))
    (ψ : X ⟶ P.obj) : ¬ IsCartesianArrow (𝟙 (o₀ : Ch false)) P ψ := fun h ↦
  not_fibration_ch_false (chHom o₀ o₁)
    (h.2 (chLeibniz _ P) o₀ o₁ (chHom _ _) (chHom _ _) (chHom _ _) (chHom _ _) (chHom _ _)
      (chIsPullback _ _ _ _) (chIsPullback _ _ _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)).1

/-- Non-instance: in `Ch false` no lift along the identity isofibration is cartesian, though
every arrow lifts.
Catalogue: ht-def-cartesian-lift. -/
theorem not_isCartesianLift_ch {X : Ch false} (R : RightComma (𝟙 (o₀ : Ch false)))
    (ψ : X ⟶ R.arrE.obj) (β : X ⟶ R.obj) : ¬ IsCartesianLift R ψ β := fun h ↦
  not_isCartesianArrow_ch _ _ h.1

/-- Non-instance: in `Ch false` there is no generic cartesian lift.
Catalogue: ht-def-generic-cartesian-morphism. -/
theorem not_isGenericCartesianLift_ch (R : RightComma (𝟙 (o₀ : Ch false)))
    (χ : R.obj ⟶ R.arrE.obj) : ¬ IsGenericCartesianLift R χ :=
  not_isCartesianLift_ch R χ (𝟙 _)

/-- Degenerate case: in `Ch true` every map is a cartesian fibration.
Catalogue: ht-def-cartesian-fibration-2. -/
theorem isCartesianFibration_ch {E B : Ch true} (p : E ⟶ B) : IsCartesianFibration p :=
  ⟨fibration_ch_true p, fun _ _ _ ↦
    ⟨chHom _ _, isCartesianArrow_ch _ _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Non-instance: in `Ch false` the identity is an isofibration but not a cartesian fibration.
Every `β` lifts, but never cartesianly.
Catalogue: ht-def-cartesian-fibration-2. -/
theorem not_isCartesianFibration_ch : ¬ IsCartesianFibration (𝟙 (o₀ : Ch false)) := fun h ↦ by
  obtain ⟨ψ, hψ⟩ := h.2 (chRightComma _) o₀ (chHom _ _)
  exact not_isCartesianLift_ch _ ψ _ hψ

/-- Degenerate case: in `Ch true` every arrow acts on fibres by every map.
Catalogue: ht-con-action-of-an-arrow-on-fibers-of-a-cartesian-fibration. -/
theorem isActionOnFibers_ch {E B X Ea Eb : Ch true} {p : E ⟶ B} (R : RightComma p)
    (β : X ⟶ R.arrB.obj) (ℓa : Ea ⟶ E) (πa : Ea ⟶ X) (ℓb : Eb ⟶ E) (πb : Eb ⟶ X)
    (f : Eb ⟶ Ea) : IsActionOnFibers R β ℓa πa ℓb πb f :=
  ⟨chIsPullback _ _ _ _, chIsPullback _ _ _ _, Subsingleton.elim _ _, chHom _ _,
    isCartesianArrow_ch _ _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- Degenerate case: in `Ch true` a generic cartesian lift exists, and reindexing along it is an
action on the fibres, by `reindexing_isActionOnFibers` with every arrow `p`-cartesian.
Catalogue: ht-con-reindexing-functor-of-a-fibration. -/
theorem reindexing_isActionOnFibers_ch {E B X Ea Eb : Ch true} {p : E ⟶ B} (R : RightComma p)
    (β : X ⟶ R.arrB.obj) (ℓa : Ea ⟶ E) (πa : Ea ⟶ X) (ℓb : Eb ⟶ E) (πb : Eb ⟶ X)
    (k : Eb ⟶ R.obj) :
    ∃ (χ : R.obj ⟶ R.arrE.obj) (hχ : IsGenericCartesianLift R χ),
      IsActionOnFibers R β ℓa πa ℓb πb
        (reindexing hχ β (chIsPullback ℓa πa p _) πb k (Subsingleton.elim _ _)) := by
  obtain ⟨χ, hχ⟩ := (isCartesianFibration_ch p).2 R R.obj (𝟙 _)
  exact ⟨χ, hχ, reindexing_isActionOnFibers hχ β _ πb k _ (chIsPullback _ _ _ _)
    (Subsingleton.elim _ _) (isCartesianArrow_ch _ _ _)⟩

section FiberReindexing

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]
  {E B X Ea Eb : C} {p : E ⟶ B} {R : RightComma p} {χ : R.obj ⟶ R.arrE.obj}
  (hχ : IsGenericCartesianLift R χ) (β : X ⟶ R.arrB.obj) {ℓa : Ea ⟶ E} {πa : Ea ⟶ X}
  (ha : IsPullback ℓa πa p (β ≫ R.arrB.dom)) (πb : Eb ⟶ X) (k : Eb ⟶ R.obj)
  (hk : k ≫ R.φ = πb ≫ β)

/-- Characterisation (Remark 5.2.7): `β^* : E_b ⟶ E_a` between the fibres, followed by the fibre
inclusion `ℓ_a`, is the domain of the arrow `k ≫ χ`; it commutes with the projections to `X`;
and `k ≫ χ` lies over `β` with codomain the fibre inclusion `ℓ_b`.
Catalogue: ht-con-reindexing-functor-of-a-fibration. -/
theorem fiberReindexing_spec {ℓb : Eb ⟶ E} (hb : IsPullback ℓb πb p (β ≫ R.arrB.cod))
    (hkq : k ≫ R.q₁ = ℓb) :
    fiberReindexing hχ β ha πb hb k hk hkq ≫ ℓa = k ≫ χ ≫ R.arrE.dom ∧
      fiberReindexing hχ β ha πb hb k hk hkq ≫ πa = πb ∧
        (k ≫ χ) ≫ R.arrMap = πb ≫ β ∧ (k ≫ χ) ≫ R.arrE.cod = ℓb :=
  ⟨ha.lift_fst _ _ _, ha.lift_snd _ _ _,
    by rw [Category.assoc, hχ.2.1, Category.id_comp, hk],
    by rw [Category.assoc, IsGenericCartesianLift.cod_eq hχ, hkq]⟩

/-- Characterisation: on the fibres, `β^*` is the map that the cone `(k, π_b)` over `β` induces.
Catalogue: ht-con-reindexing-functor-of-a-fibration. -/
theorem fiberReindexing_eq_reindexing {ℓb : Eb ⟶ E}
    (hb : IsPullback ℓb πb p (β ≫ R.arrB.cod)) (hkq : k ≫ R.q₁ = ℓb) :
    fiberReindexing hχ β ha πb hb k hk hkq = reindexing hχ β ha πb k hk :=
  rfl

/-- Characterisation (Remark 5.2.7 against (5.0.1)): `β^*` between the fibres is an action of
`β` on the fibres when the restricted generic lift `k ≫ χ` is `p`-cartesian.
Catalogue: ht-con-reindexing-functor-of-a-fibration. -/
theorem fiberReindexing_isActionOnFibers {ℓb : Eb ⟶ E}
    (hb : IsPullback ℓb πb p (β ≫ R.arrB.cod)) (hkq : k ≫ R.q₁ = ℓb)
    (hcart : IsCartesianArrow p R.arrE (k ≫ χ)) :
    IsActionOnFibers R β ℓa πa ℓb πb (fiberReindexing hχ β ha πb hb k hk hkq) :=
  ⟨ha, hb, (fiberReindexing_spec hχ β ha πb k hk hb hkq).2.1, k ≫ χ, hcart,
    (fiberReindexing_spec hχ β ha πb k hk hb hkq).2.2.1,
    (fiberReindexing_spec hχ β ha πb k hk hb hkq).2.2.2,
    by rw [(fiberReindexing_spec hχ β ha πb k hk hb hkq).1, Category.assoc]⟩

end FiberReindexing

/-- Degenerate case: in `Ch true` a generic cartesian lift exists, every square is a fibre and
every `k` is the factorisation; reindexing between the fibres is an action on the fibres.
Catalogue: ht-con-reindexing-functor-of-a-fibration. -/
theorem fiberReindexing_isActionOnFibers_ch {E B X Ea Eb : Ch true} {p : E ⟶ B}
    (R : RightComma p) (β : X ⟶ R.arrB.obj) (ℓa : Ea ⟶ E) (πa : Ea ⟶ X) (ℓb : Eb ⟶ E)
    (πb : Eb ⟶ X) (k : Eb ⟶ R.obj) :
    ∃ (χ : R.obj ⟶ R.arrE.obj) (hχ : IsGenericCartesianLift R χ),
      IsActionOnFibers R β ℓa πa ℓb πb
        (fiberReindexing hχ β (chIsPullback ℓa πa p _) πb (chIsPullback ℓb πb p _) k
          (Subsingleton.elim _ _) (Subsingleton.elim _ _)) := by
  obtain ⟨χ, hχ⟩ := (isCartesianFibration_ch p).2 R R.obj (𝟙 _)
  exact ⟨χ, hχ, fiberReindexing_isActionOnFibers hχ β _ πb k _ (chIsPullback _ _ _ _)
    (Subsingleton.elim _ _) (isCartesianArrow_ch _ _ _)⟩

/-- Non-instance: in `Ch false` nothing is an action on the fibres of the identity.
Catalogue: ht-con-action-of-an-arrow-on-fibers-of-a-cartesian-fibration. -/
theorem not_isActionOnFibers_ch {X Ea Eb : Ch false} (R : RightComma (𝟙 (o₀ : Ch false)))
    (β : X ⟶ R.arrB.obj) (ℓa : Ea ⟶ o₀) (πa : Ea ⟶ X) (ℓb : Eb ⟶ o₀) (πb : Eb ⟶ X)
    (f : Eb ⟶ Ea) : ¬ IsActionOnFibers R β ℓa πa ℓb πb f := fun h ↦ by
  obtain ⟨-, -, -, χ, hχ, -⟩ := h
  exact not_isCartesianArrow_ch _ χ hχ

/-- Test (Example 5.3.3, squares of equivalences), degenerate: in `Ch true`, where every map
is an isomorphism, every commutative square is a cartesian functor.
Catalogue: ht-def-cartesian-functor. -/
theorem isCartesianFunctor_ch {E B F A : Ch true} (p : E ⟶ B) (q : F ⟶ A) (h : F ⟶ E)
    (k : A ⟶ B) : IsCartesianFunctor p q h k :=
  ⟨isCartesianFibration_ch p, isCartesianFibration_ch q, Subsingleton.elim _ _,
    fun _ _ _ _ _ _ _ ↦ isCartesianArrow_ch _ _ _⟩

/-- Non-instance: in `Ch false` the identity square is not a cartesian functor, because the
identity is not a cartesian fibration. Preservation of cartesian arrows alone is vacuous here.
Catalogue: ht-def-cartesian-functor. -/
theorem not_isCartesianFunctor_ch (h : (o₀ : Ch false) ⟶ o₀) :
    ¬ IsCartesianFunctor (𝟙 (o₀ : Ch false)) (𝟙 o₀) h (𝟙 o₀) := fun hf ↦
  not_isCartesianFibration_ch hf.1

/-- Non-instance: in `Ch false`, `Fun_B^cart(o₀, o₀)` has no vertex, though `Fun_B(o₀, o₀)` is
the point.
Catalogue: ht-con-sub-quasi-category-of-cartesian-functors-between-two-cartesi. -/
theorem not_mem_cartesianFunctorSpace_ch (σ : (sHom (o₀ : Ch false) o₀) _⦋0⦌) :
    σ ∉ (cartesianFunctorSpace (𝟙 (o₀ : Ch false)) (𝟙 o₀)).obj (op ⦋0⦌) := fun hσ ↦
  not_isCartesianFunctor_ch _ (hσ.2 (𝟙 _))

end Toy

section Quasicategories

open Functor

/-- Restriction in `Map(X, Y)` along `g : d ⟶ e` precomposes the index with `g`. -/
theorem functorHom_map_app {X Y : SSet.{v}} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj d) (e' : SimplexCategoryᵒᵖ)
    (h : e ⟶ e') :
    ((EnrichedCategory.Hom (V := SSet.{v}) X Y).map g χ).app e' h = χ.app e' (g ≫ h) :=
  rfl

/-- Functoriality of a simplicial set on elements. -/
theorem sSet_map_comp_apply (X : SSet.{v}) {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : X.obj a) : X.map (f ≫ g) x = X.map g (X.map f x) := by
  simp

/-- A simplicial set sends identities to identities, on elements. -/
theorem sSet_map_id_apply (X : SSet.{v}) {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  simp

section Cotensor

variable (K Y : SSet.{v})

/-- The counit `K ⟶ Map([K, Y], Y)` of the cotensor of `Y` by `K` in `sSet`: evaluation
at a simplex of `K`. -/
def cotensorCounit :
    K ⟶ EnrichedCategory.Hom (V := SSet.{v}) (EnrichedCategory.Hom (V := SSet.{v}) K Y) Y where
  app k := ↾fun a =>
    { app := fun d f => ↾fun χ => χ.app d (𝟙 d) (K.map f a)
      naturality := by
        intro d e g f
        ext χ
        have h := ConcreteCategory.congr_hom (χ.naturality g (𝟙 d)) (K.map f a)
        dsimp at h ⊢
        change χ.app e (g ≫ 𝟙 e) (K.map (f ≫ g) a) = _
        rw [Category.comp_id, sSet_map_comp_apply, ← h, Category.id_comp] }
  naturality k l f := by
    ext a
    apply functorHom_ext
    intro d g
    ext χ
    change χ.app d (𝟙 d) (K.map g (K.map f a)) = χ.app d (𝟙 d) (K.map (f ≫ g) a)
    rw [sSet_map_comp_apply]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` exchanges arguments. -/
theorem cotensorComparison_apply (X : SSet.{v}) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d f a).app e g x) =
      (φ.app e (f ≫ g) x).app e (𝟙 e) (K.map g a) :=
  rfl

variable {K Y} in
/-- An element of `Map(X, [K, Y])` is recovered from its image under the cotensor comparison. -/
theorem cotensorComparison_recover (X : SSet.{v}) {k e d' : SimplexCategoryᵒᵖ}
    (φ : (EnrichedCategory.Hom (V := SSet.{v}) X
      (EnrichedCategory.Hom (V := SSet.{v}) K Y)).obj k)
    (h : k ⟶ e) (x : X.obj e) (g' : e ⟶ d') (b : K.obj d') :
    (φ.app e h x).app d' g' b =
      ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d' (h ≫ g') b).app d'
        (𝟙 d') (X.map g' x)) := by
  have h1 := ConcreteCategory.congr_hom (φ.naturality g' h) x
  dsimp at h1
  change _ = (φ.app d' ((h ≫ g') ≫ 𝟙 d') (X.map g' x)).app d' (𝟙 d') (K.map (𝟙 d') b)
  rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_cotensorComparison (X : SSet.{v}) :
    IsIso (cotensorComparison SSet.{v} (cotensorCounit K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply functorHom_ext
    intro e h'
    ext x
    apply functorHom_ext
    intro d' g'
    ext b
    exact (cotensorComparison_recover X φ h' x g' b).trans
      ((congrArg (fun ψ => (ψ.app d' (h' ≫ g') b).app d' (𝟙 d') (X.map g' x)) h).trans
        (cotensorComparison_recover X φ' h' x g' b).symm)
  · intro ψ
    refine ⟨
      { app e h := ↾fun x =>
          { app d' g' := ↾fun b => (ψ.app d' (h ≫ g') b).app d' (𝟙 d') (X.map g' x)
            naturality := ?_ }
        naturality := ?_ }, ?_⟩
    · intro d' d'' g'' g'
      ext b
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g'' (h ≫ g')) b
      have h2 := ConcreteCategory.congr_hom ((ψ.app d' (h ≫ g') b).naturality g'' (𝟙 d'))
        (X.map g' x)
      dsimp at h1 h2
      change (ψ.app d'' (h ≫ g' ≫ g'') (K.map g'' b)).app d'' (𝟙 d'') (X.map (g' ≫ g'') x) = _
      rw [← Category.assoc, h1, functorHom_map_app, Category.comp_id, sSet_map_comp_apply]
      rw [Category.id_comp] at h2
      exact h2
    · intro e e' g h
      ext x
      apply functorHom_ext
      intro d' g'
      ext b
      change (ψ.app d' ((h ≫ g) ≫ g') b).app d' (𝟙 d') (X.map g' (X.map g x)) =
        (ψ.app d' (h ≫ g ≫ g') b).app d' (𝟙 d') (X.map (g ≫ g') x)
      rw [Category.assoc, sSet_map_comp_apply]
    · apply functorHom_ext
      intro d f
      ext a
      apply functorHom_ext
      intro e g
      ext x
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change (ψ.app e ((f ≫ g) ≫ 𝟙 e) (K.map g a)).app e (𝟙 e) (X.map (𝟙 e) x) = _
      rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The cotensor `Y^K = [K, Y]` in `sSet` over itself. -/
def cotensor : EnrichedCotensor SSet.{v} K Y where
  obj := EnrichedCategory.Hom (V := SSet.{v}) K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

/-- Characterisation: precomposition `[W, A] ⟶ [U, A]` with `i : U ⟶ W` is restriction along
`i`. -/
theorem isRestriction_cotensor {U W : SSet.{v}} (i : U ⟶ W) (A : SSet.{v}) :
    IsRestriction i (cotensor W A) (cotensor U A) (eHomWhiskerRight SSet.{v} i A) := by
  ext k u
  apply functorHom_ext
  intro d g
  ext χ
  change χ.app d (𝟙 d) (W.map g (i.app k u)) = χ.app d (𝟙 d) (i.app d (U.map g u))
  rw [NatTrans.naturality_apply]

/-- Characterisation: postcomposition `[U, E] ⟶ [U, B]` with `f : E ⟶ B` is the map `f^U`. -/
theorem isCotensorMap_cotensor (U : SSet.{v}) {E B : SSet.{v}} (f : E ⟶ B) :
    IsCotensorMap f (cotensor U E) (cotensor U B) (eHomWhiskerLeft SSet.{v} _ f) :=
  rfl

variable {E B : SSet.{v}} (p : E ⟶ B)

/-- The Leibniz cotensor of the horn `Λ[2, 2] ↪ Δ[2]` with a map `p : E ⟶ B` of
simplicial sets, `[Δ², E] ⟶ [Λ²₂, E] ×_{[Λ²₂, B]} [Δ², B]`, with the restriction
`[Λ²₂, E] ⟶ [Δ¹, E]` to the edge `1 → 2`. -/
noncomputable def sSetHornLeibniz : HornLeibniz p (cotensor Δ[1] E) where
  E₂ := cotensor Δ[2] E
  EΛ := cotensor Λ[2, 2] E
  B₂ := cotensor Δ[2] B
  BΛ := cotensor Λ[2, 2] B
  r := eHomWhiskerRight SSet.{v} Λ[2, 2].ι E
  s := eHomWhiskerRight SSet.{v} Λ[2, 2].ι B
  q := eHomWhiskerLeft SSet.{v} _ p
  t := eHomWhiskerLeft SSet.{v} _ p
  e := eHomWhiskerRight SSet.{v} (SSet.horn.ι (n := 1) 2 0 (by decide)) E
  hr := isRestriction_cotensor _ E
  hs := isRestriction_cotensor _ B
  hq := isCotensorMap_cotensor _ p
  ht := isCotensorMap_cotensor _ p
  he := isRestriction_cotensor _ E
  L := pullback (eHomWhiskerLeft SSet.{v} (Λ[2, 2] : SSet.{v}) p)
    (eHomWhiskerRight SSet.{v} Λ[2, 2].ι B)
  a := pullback.fst _ _
  b := pullback.snd _ _
  isPullback := IsPullback.of_hasPullback _ _
  ℓ := pullback.lift (eHomWhiskerRight SSet.{v} Λ[2, 2].ι E) (eHomWhiskerLeft SSet.{v} _ p)
    (eHom_whisker_exchange SSet.{v} Λ[2, 2].ι p).symm
  ℓ_a := pullback.lift_fst _ _ _
  ℓ_b := pullback.lift_snd _ _ _

/-- The comma `Hom_B(B, p)` of a map `p : E ⟶ B` of simplicial sets, the pullback of
`(p₁, p₀) : [Δ¹, B] ⟶ B × B` along `p × 𝟙`. -/
noncomputable abbrev commaObj : SSet.{v} :=
  pullback (lift (ArrowObject.cod (cotensor Δ[1] B)) (ArrowObject.dom (cotensor Δ[1] B)))
    (p ⊗ₘ 𝟙 B)

/-- Characterisation: the comma square of `Hom_B(B, p)` is a pullback. -/
theorem isPullback_comma :
    IsPullback (pullback.fst _ _ : commaObj p ⟶ _)
      (lift (pullback.snd _ _ ≫ fst E B) (pullback.snd _ _ ≫ snd E B))
      (lift (ArrowObject.cod (cotensor Δ[1] B)) (ArrowObject.dom (cotensor Δ[1] B)))
      (p ⊗ₘ 𝟙 B) := by
  rw [← comp_lift, lift_fst_snd, Category.comp_id]
  exact IsPullback.of_hasPullback _ _

/-- Characterisation: `[X, -]` carries `lift f g` to `lift [X, f] [X, g]`, up to the product
comparison. -/
theorem ihom_map_lift_comp_prodComparison (X : SSet.{v}) {Z A₁ A₂ : SSet.{v}} (f : Z ⟶ A₁)
    (g : Z ⟶ A₂) :
    (ihom X).map (lift f g) ≫ prodComparison (ihom X) A₁ A₂ =
      lift ((ihom X).map f) ((ihom X).map g) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      lift_fst, lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
      lift_snd, lift_snd]

/-- The right comma `Hom_B(B, p)` of a map `p : E ⟶ B` of simplicial sets, with the arrow
objects `[Δ¹, E]`, `[Δ¹, B]` and `p^𝟚` postcomposition with `p`. In `Map(X, -) = [X, -]` the
comma square stays a pullback, as `[X, -]` is a right adjoint. -/
noncomputable def sSetRightComma : RightComma p where
  arrE := cotensor Δ[1] E
  arrB := cotensor Δ[1] B
  arrMap := eHomWhiskerLeft SSet.{v} _ p
  isCotensorMap := isCotensorMap_cotensor _ p
  dom_comm := rfl
  cod_comm := rfl
  obj := commaObj p
  φ := pullback.fst _ _
  q₁ := pullback.snd _ _ ≫ fst E B
  q₀ := pullback.snd _ _ ≫ snd E B
  isRightRepresentation X := by
    have h := (isPullback_comma p).map (ihom X)
    refine h.of_iso (Iso.refl _) (Iso.refl _) (prodComparisonIso (ihom X) E B)
      (prodComparisonIso (ihom X) B B) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
    · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
    · exact prodComparison_natural (ihom X) p (𝟙 B)

/-- Model (Riehl–Verity, Definition 5.1.1, in the ∞-cosmos of quasi-categories): the Leibniz
cotensor of the horn `Λ[2, 2] ↪ Δ[2]` with the nerve `Δ[2] ⟶ Δ[1]` of the surjection
`σ⁰ : [2] ⟶ [1]`, a cartesian fibration of posets whose edge `1 → 2` is cartesian. The
cotensors are internal homs and `L` is the pullback of simplicial sets.
Catalogue: ht-def-cartesian-morphism. -/
noncomputable def hornLeibnizNerveSigma :
    HornLeibniz (SSet.stdSimplex.map (SimplexCategory.σ 0) : Δ[2] ⟶ (Δ[1] : SSet.{0}))
      (cotensor Δ[1] Δ[2]) :=
  sSetHornLeibniz _

/-- Model (Riehl–Verity, Definition 5.1.10, in the ∞-cosmos of quasi-categories): the lifting
data of the nerve `Δ[2] ⟶ Δ[1]` of the surjection `σ⁰ : [2] ⟶ [1]`. The arrow objects are the
internal homs `[Δ¹, Δ²]`, `[Δ¹, Δ¹]` and the right comma `Hom_{Δ¹}(Δ¹, p)` is the pullback of
simplicial sets, a comma in every `Map(X, -)`.
Catalogue: ht-def-cartesian-lift. -/
noncomputable def rightCommaNerveSigma :
    RightComma (SSet.stdSimplex.map (SimplexCategory.σ 0) : Δ[2] ⟶ (Δ[1] : SSet.{0})) :=
  sSetRightComma _

end Quasicategories

end CartesianSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Functor Limits
  HomotopicalAlgebra Simplicial SimplicialCategory InfinityCosmos

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.Cartesian

/-- Restriction in `Map(X, Y)` along `g : d ⟶ e` precomposes the index with `g`. -/
theorem functorHom_map_app {X Y : SSet.{v}} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj d) (e' : SimplexCategoryᵒᵖ)
    (h : e ⟶ e') :
    ((EnrichedCategory.Hom (V := SSet.{v}) X Y).map g χ).app e' h = χ.app e' (g ≫ h) :=
  rfl

/-- Functoriality of a simplicial set on elements. -/
theorem sSet_map_comp_apply (X : SSet.{v}) {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : X.obj a) : X.map (f ≫ g) x = X.map g (X.map f x) := by
  simp

/-- A simplicial set sends identities to identities, on elements. -/
theorem sSet_map_id_apply (X : SSet.{v}) {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  simp

section Cotensor

variable (K Y : SSet.{v})

/-- The counit `K ⟶ Map([K, Y], Y)` of the cotensor of `Y` by `K` in `sSet`: evaluation at a
simplex of `K`. -/
def cotensorCounit :
    K ⟶ EnrichedCategory.Hom (V := SSet.{v}) (EnrichedCategory.Hom (V := SSet.{v}) K Y) Y where
  app k := ↾fun a =>
    { app := fun d f => ↾fun χ => χ.app d (𝟙 d) (K.map f a)
      naturality := by
        intro d e g f
        ext χ
        have h := ConcreteCategory.congr_hom (χ.naturality g (𝟙 d)) (K.map f a)
        dsimp at h ⊢
        change χ.app e (g ≫ 𝟙 e) (K.map (f ≫ g) a) = _
        rw [Category.comp_id, sSet_map_comp_apply, ← h, Category.id_comp] }
  naturality k l f := by
    ext a
    apply functorHom_ext
    intro d g
    ext χ
    change χ.app d (𝟙 d) (K.map g (K.map f a)) = χ.app d (𝟙 d) (K.map (f ≫ g) a)
    rw [sSet_map_comp_apply]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` exchanges arguments. -/
theorem cotensorComparison_apply (X : SSet.{v}) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d f a).app e g x) =
      (φ.app e (f ≫ g) x).app e (𝟙 e) (K.map g a) :=
  rfl

variable {K Y} in
/-- An element of `Map(X, [K, Y])` is recovered from its image under the cotensor comparison. -/
theorem cotensorComparison_recover (X : SSet.{v}) {k e d' : SimplexCategoryᵒᵖ}
    (φ : (EnrichedCategory.Hom (V := SSet.{v}) X
      (EnrichedCategory.Hom (V := SSet.{v}) K Y)).obj k)
    (h : k ⟶ e) (x : X.obj e) (g' : e ⟶ d') (b : K.obj d') :
    (φ.app e h x).app d' g' b =
      ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d' (h ≫ g') b).app d'
        (𝟙 d') (X.map g' x)) := by
  have h1 := ConcreteCategory.congr_hom (φ.naturality g' h) x
  dsimp at h1
  change _ = (φ.app d' ((h ≫ g') ≫ 𝟙 d') (X.map g' x)).app d' (𝟙 d') (K.map (𝟙 d') b)
  rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_cotensorComparison (X : SSet.{v}) :
    IsIso (cotensorComparison SSet.{v} (cotensorCounit K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply functorHom_ext
    intro e h'
    ext x
    apply functorHom_ext
    intro d' g'
    ext b
    exact (cotensorComparison_recover X φ h' x g' b).trans
      ((congrArg (fun ψ => (ψ.app d' (h' ≫ g') b).app d' (𝟙 d') (X.map g' x)) h).trans
        (cotensorComparison_recover X φ' h' x g' b).symm)
  · intro ψ
    refine ⟨
      { app e h := ↾fun x =>
          { app d' g' := ↾fun b => (ψ.app d' (h ≫ g') b).app d' (𝟙 d') (X.map g' x)
            naturality := ?_ }
        naturality := ?_ }, ?_⟩
    · intro d' d'' g'' g'
      ext b
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g'' (h ≫ g')) b
      have h2 := ConcreteCategory.congr_hom ((ψ.app d' (h ≫ g') b).naturality g'' (𝟙 d'))
        (X.map g' x)
      dsimp at h1 h2
      change (ψ.app d'' (h ≫ g' ≫ g'') (K.map g'' b)).app d'' (𝟙 d'') (X.map (g' ≫ g'') x) = _
      rw [← Category.assoc, h1, functorHom_map_app, Category.comp_id, sSet_map_comp_apply]
      rw [Category.id_comp] at h2
      exact h2
    · intro e e' g h
      ext x
      apply functorHom_ext
      intro d' g'
      ext b
      change (ψ.app d' ((h ≫ g) ≫ g') b).app d' (𝟙 d') (X.map g' (X.map g x)) =
        (ψ.app d' (h ≫ g ≫ g') b).app d' (𝟙 d') (X.map (g ≫ g') x)
      rw [Category.assoc, sSet_map_comp_apply]
    · apply functorHom_ext
      intro d f
      ext a
      apply functorHom_ext
      intro e g
      ext x
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change (ψ.app e ((f ≫ g) ≫ 𝟙 e) (K.map g a)).app e (𝟙 e) (X.map (𝟙 e) x) = _
      rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The cotensor `Y^K = [K, Y]` in `sSet` over itself. -/
def cotensor : EnrichedCotensor SSet.{v} K Y where
  obj := EnrichedCategory.Hom (V := SSet.{v}) K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

section Whisker

variable {X X' Y Y' : SSet.{v}}

theorem eHomWhiskerRight_app (f : X ⟶ X') (Y : SSet.{v}) (k : SimplexCategoryᵒᵖ)
    (χ : (EnrichedCategory.Hom (V := SSet.{v}) X' Y).obj k) (d : SimplexCategoryᵒᵖ)
    (g : k ⟶ d) (x : X.obj d) :
    ((eHomWhiskerRight SSet.{v} f Y).app k χ).app d g x = χ.app d g (f.app d x) :=
  rfl

theorem eHomWhiskerLeft_app (X : SSet.{v}) (f : Y ⟶ Y') (k : SimplexCategoryᵒᵖ)
    (χ : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj k) (d : SimplexCategoryᵒᵖ)
    (g : k ⟶ d) (x : X.obj d) :
    ((eHomWhiskerLeft SSet.{v} X f).app k χ).app d g x = f.app d (χ.app d g x) :=
  rfl

/-- `Map(X, -)` on maps is the internal hom `[X, -]`. -/
theorem eHomWhiskerLeft_eq_ihom_map (X : SSet.{v}) (f : Y ⟶ Y') :
    eHomWhiskerLeft SSet.{v} X f = (ihom X).map f :=
  rfl

end Whisker

section Model

/-- Precomposition `[W, A] ⟶ [U, A]` with `i : U ⟶ W` is restriction along `i`. -/
theorem isRestriction_cotensor {U W : SSet.{v}} (i : U ⟶ W) (A : SSet.{v}) :
    IsRestriction i (cotensor W A) (cotensor U A) (eHomWhiskerRight SSet.{v} i A) := by
  ext k u
  apply functorHom_ext
  intro d g
  ext χ
  change χ.app d (𝟙 d) (W.map g (i.app k u)) = χ.app d (𝟙 d) (i.app d (U.map g u))
  rw [NatTrans.naturality_apply]

/-- Postcomposition `[U, E] ⟶ [U, B]` with `f : E ⟶ B` is the map `f^U`. -/
theorem isCotensorMap_cotensor (U : SSet.{v}) {E B : SSet.{v}} (f : E ⟶ B) :
    IsCotensorMap f (cotensor U E) (cotensor U B) (eHomWhiskerLeft SSet.{v} _ f) :=
  rfl

variable {E B : SSet.{v}} (p : E ⟶ B)

/-- The Leibniz cotensor of the horn `Λ[2, 2] ↪ Δ[2]` with a map `p : E ⟶ B` of simplicial sets:
`[Δ², E] ⟶ [Λ²₂, E] ×_{[Λ²₂, B]} [Δ², B]`, with the restriction `[Λ²₂, E] ⟶ [Δ¹, E]` to the
edge `1 → 2`. -/
noncomputable def sSetHornLeibniz : HornLeibniz p (cotensor Δ[1] E) where
  E₂ := cotensor Δ[2] E
  EΛ := cotensor Λ[2, 2] E
  B₂ := cotensor Δ[2] B
  BΛ := cotensor Λ[2, 2] B
  r := eHomWhiskerRight SSet.{v} Λ[2, 2].ι E
  s := eHomWhiskerRight SSet.{v} Λ[2, 2].ι B
  q := eHomWhiskerLeft SSet.{v} _ p
  t := eHomWhiskerLeft SSet.{v} _ p
  e := eHomWhiskerRight SSet.{v} (SSet.horn.ι (n := 1) 2 0 (by decide)) E
  hr := isRestriction_cotensor _ E
  hs := isRestriction_cotensor _ B
  hq := isCotensorMap_cotensor _ p
  ht := isCotensorMap_cotensor _ p
  he := isRestriction_cotensor _ E
  L := pullback (eHomWhiskerLeft SSet.{v} (Λ[2, 2] : SSet.{v}) p)
    (eHomWhiskerRight SSet.{v} Λ[2, 2].ι B)
  a := pullback.fst _ _
  b := pullback.snd _ _
  isPullback := IsPullback.of_hasPullback _ _
  ℓ := pullback.lift (eHomWhiskerRight SSet.{v} Λ[2, 2].ι E) (eHomWhiskerLeft SSet.{v} _ p)
    (eHom_whisker_exchange SSet.{v} Λ[2, 2].ι p).symm
  ℓ_a := pullback.lift_fst _ _ _
  ℓ_b := pullback.lift_snd _ _ _

/-- The comma square `Hom_B(B, p) ⟶ [Δ¹, B]`, `Hom_B(B, p) ⟶ E × B` over `B × B` of a map
`p : E ⟶ B` of simplicial sets is a pullback. -/
noncomputable abbrev commaObj : SSet.{v} :=
  pullback (lift (ArrowObject.cod (cotensor Δ[1] B)) (ArrowObject.dom (cotensor Δ[1] B)))
    (p ⊗ₘ 𝟙 B)

theorem isPullback_comma :
    IsPullback (pullback.fst _ _ : commaObj p ⟶ _)
      (lift (pullback.snd _ _ ≫ fst E B) (pullback.snd _ _ ≫ snd E B))
      (lift (ArrowObject.cod (cotensor Δ[1] B)) (ArrowObject.dom (cotensor Δ[1] B)))
      (p ⊗ₘ 𝟙 B) := by
  rw [← comp_lift, lift_fst_snd, Category.comp_id]
  exact IsPullback.of_hasPullback _ _

/-- `[X, -]` carries `lift f g` to `lift [X, f] [X, g]`, up to the product comparison. -/
theorem ihom_map_lift_comp_prodComparison (X : SSet.{v}) {Z A₁ A₂ : SSet.{v}} (f : Z ⟶ A₁)
    (g : Z ⟶ A₂) :
    (ihom X).map (lift f g) ≫ prodComparison (ihom X) A₁ A₂ =
      lift ((ihom X).map f) ((ihom X).map g) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      lift_fst, lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
      lift_snd, lift_snd]

/-- The right comma `Hom_B(B, p)` of a map `p : E ⟶ B` of simplicial sets, with the arrow objects
`[Δ¹, E]`, `[Δ¹, B]` and `p^𝟚` postcomposition with `p`. -/
noncomputable def sSetRightComma : RightComma p where
  arrE := cotensor Δ[1] E
  arrB := cotensor Δ[1] B
  arrMap := eHomWhiskerLeft SSet.{v} _ p
  isCotensorMap := isCotensorMap_cotensor _ p
  dom_comm := rfl
  cod_comm := rfl
  obj := commaObj p
  φ := pullback.fst _ _
  q₁ := pullback.snd _ _ ≫ fst E B
  q₀ := pullback.snd _ _ ≫ snd E B
  isRightRepresentation X := by
    have h := (isPullback_comma p).map (ihom X)
    refine h.of_iso (Iso.refl _) (Iso.refl _) (prodComparisonIso (ihom X) E B)
      (prodComparisonIso (ihom X) B B) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
    · exact (ihom_map_lift_comp_prodComparison X _ _).trans (Category.id_comp _).symm
    · exact prodComparison_natural (ihom X) p (𝟙 B)

end Model

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.Cartesian

namespace CartesianSanity

/-- Non-instance: an isofibration has no cartesian arrows in a model where every map is an
equivalence. Catches a cartesian arrow whose induced map need only be an equivalence, not a
trivial fibration.
Catalogue: ht-def-cartesian-morphism. -/
theorem exists_isEquivalence_not_isCartesianArrow :
    ∃ (C : Type) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E X : C) (P : ArrowObject E) (ψ : X ⟶ P.obj),
      Fibration (𝟙 E) ∧ (∀ (Q₁ Q₂ : C) (m : Q₁ ⟶ Q₂), IsEquivalence m) ∧
        ¬ IsCartesianArrow (𝟙 E) P ψ :=
  ⟨Ch false, inferInstance, inferInstance, inferInstance, o₀, o₀, chCotensor _ _, chHom _ _,
    fibration_id_ch _, fun _ _ m ↦ isEquivalence_ch m, not_isCartesianArrow_ch _ _⟩

/-- Non-instance: a lift along an isofibration need not be a cartesian lift. Catches a cartesian
lift that forgets cartesianness.
Catalogue: ht-def-cartesian-lift. -/
theorem exists_isLift_not_isCartesianLift :
    ∃ (C : Type) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E B X : C) (p : E ⟶ B) (R : RightComma p) (ψ : X ⟶ R.arrE.obj) (β : X ⟶ R.obj),
      Fibration p ∧ IsLift R ψ β ∧ ¬ IsCartesianLift R ψ β :=
  ⟨Ch false, inferInstance, inferInstance, inferInstance, o₀, o₀, o₀, 𝟙 _, chRightComma _,
    chHom _ _, chHom _ _, fibration_id_ch _, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    not_isCartesianLift_ch _ _ _⟩

/-- Non-instance: an isofibration along which every `β` lifts need not be a cartesian fibration.
Catches a cartesian fibration that asks only for lifts.
Catalogue: ht-def-cartesian-fibration-2. -/
theorem exists_lifts_not_isCartesianFibration :
    ∃ (C : Type) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E B : C) (p : E ⟶ B), Fibration p ∧
        (∀ (R : RightComma p) (X : C) (β : X ⟶ R.obj), ∃ ψ : X ⟶ R.arrE.obj, IsLift R ψ β) ∧
        ¬ IsCartesianFibration p :=
  ⟨Ch false, inferInstance, inferInstance, inferInstance, o₀, o₀, 𝟙 _, fibration_id_ch _,
    fun _ _ _ ↦ ⟨chHom _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    not_isCartesianFibration_ch⟩

/-- Non-instance: a lift of the right comma cone along an isofibration need not be a generic
cartesian lift. Catches a generic cartesian lift that forgets cartesianness.
Catalogue: ht-def-generic-cartesian-morphism. -/
theorem exists_isLift_id_not_isGenericCartesianLift :
    ∃ (C : Type) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E B : C) (p : E ⟶ B) (R : RightComma p) (χ : R.obj ⟶ R.arrE.obj),
      Fibration p ∧ IsLift R χ (𝟙 R.obj) ∧ ¬ IsGenericCartesianLift R χ :=
  ⟨Ch false, inferInstance, inferInstance, inferInstance, o₀, o₀, 𝟙 _, chRightComma _,
    chHom _ _, fibration_id_ch _, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    not_isGenericCartesianLift_ch _ _⟩

/-- Non-instance: a commutative square whose `q` has no cartesian arrows is not a cartesian
functor, though it preserves cartesian arrows vacuously. Catches a cartesian functor that drops
the hypothesis that `p` and `q` are cartesian fibrations.
Catalogue: ht-def-cartesian-functor. -/
theorem exists_square_not_isCartesianFunctor :
    ∃ (C : Type) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E B F A : C) (p : E ⟶ B) (q : F ⟶ A) (h : F ⟶ E) (k : A ⟶ B), q ≫ k = h ≫ p ∧
        (∀ (PF : ArrowObject F) (X : C) (ψ : X ⟶ PF.obj), ¬ IsCartesianArrow q PF ψ) ∧
        ¬ IsCartesianFunctor p q h k :=
  ⟨Ch false, inferInstance, inferInstance, inferInstance, o₀, o₀, o₀, o₀, 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _,
    Subsingleton.elim _ _, fun _ _ _ ↦ not_isCartesianArrow_ch _ _, not_isCartesianFunctor_ch _⟩

/-- Non-instance: a vertex of the sliced functor space `Fun_B(F, E)` need not lie in
`Fun_B^cart(F ↠ B, E ↠ B)`. Catches the whole sliced space in place of its cartesian part.
Catalogue: ht-con-sub-quasi-category-of-cartesian-functors-between-two-cartesi. -/
theorem exists_mem_slice_not_mem_cartesianFunctorSpace :
    ∃ (C : Type) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E F B : C) (p : E ⟶ B) (q : F ⟶ B) (σ : (sHom F E) _⦋0⦌),
      σ ∈ ((SSet.Subcomplex.ofSimplex (homEquiv' F B q)).preimage
        (eHomWhiskerLeft SSet F p)).obj (op ⦋0⦌) ∧
      σ ∉ (cartesianFunctorSpace p q).obj (op ⦋0⦌) := by
  refine ⟨Ch false, inferInstance, inferInstance, inferInstance, o₀, o₀, o₀, 𝟙 _, 𝟙 _,
    homEquiv' _ _ (𝟙 _), ?_, not_mem_cartesianFunctorSpace_ch _⟩
  change (eHomWhiskerLeft SSet.{0} (o₀ : Ch false) (𝟙 o₀)).app (op ⦋0⦌) (homEquiv' _ _ (𝟙 _)) ∈
    (SSet.Subcomplex.ofSimplex (homEquiv' _ _ (𝟙 (o₀ : Ch false)))).obj (op ⦋0⦌)
  have : (eHomWhiskerLeft SSet.{0} (o₀ : Ch false) (𝟙 o₀)).app (op ⦋0⦌) (homEquiv' _ _ (𝟙 _))
      = homEquiv' _ _ (𝟙 (o₀ : Ch false)) := rfl
  rw [this]
  exact SSet.Subcomplex.mem_ofSimplex_obj _

end CartesianSanity

namespace CartesianSanity

/-- The identity of `Δ[1]` as a vertex of the arrow object `[Δ¹, Δ¹]`. -/
noncomputable def idEdge : Δ[0] ⟶ (cotensor Δ[1] (Δ[1] : SSet.{0})).obj :=
  SSet.yonedaEquiv.symm (homEquiv' (Δ[1] : SSet.{0}) Δ[1] (𝟙 _))

/-- The identity edge of `Δ[1]` has domain the vertex `0` and codomain the vertex `1`. -/
theorem idEdge_dom_ne_cod :
    idEdge ≫ ArrowObject.dom (cotensor Δ[1] Δ[1]) ≠
      idEdge ≫ ArrowObject.cod (cotensor Δ[1] Δ[1]) := fun h ↦ by
  have := congrArg (fun g ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv g)) h
  exact absurd this (by change (0 : Fin 2) ≠ 1; decide)

/-- A simplicial set without simplices is initial. -/
def isInitialOfIsEmpty {Q : SSet.{0}} (h : ∀ n, IsEmpty (Q.obj n)) : IsInitial Q :=
  IsInitial.ofUniqueHom
    (fun _ ↦ ⟨fun n ↦ ↾fun x ↦ (h n).elim x, fun _ _ _ ↦ by ext x; exact (h _).elim x⟩)
    (fun _ _ ↦ by ext n x; exact (h n).elim x)

/-- Characterisation: the comma cone of `𝟙 : Δ[1] ⟶ Δ[1]` through the identity edge has `E`-leg
its codomain.
Catalogue: ht-def-cartesian-lift. -/
theorem idEdge_lift_q₁ :
    pullback.lift (idEdge ≫ eHomWhiskerLeft SSet.{0} _ (𝟙 _))
      (lift (idEdge ≫ ArrowObject.cod (cotensor Δ[1] Δ[1]))
        (idEdge ≫ ArrowObject.dom (cotensor Δ[1] Δ[1]))) (by
          rw [eHomWhiskerLeft_id]
          exact CartesianMonoidalCategory.hom_ext _ _ (by simp only [Category.assoc]; rfl)
            (by simp only [Category.assoc]; rfl)) ≫ (sSetRightComma (𝟙 Δ[1])).q₁ =
      idEdge ≫ ArrowObject.cod (cotensor Δ[1] Δ[1]) := by
  change _ ≫ pullback.snd _ _ ≫ fst _ _ = _
  erw [pullback.lift_snd_assoc, lift_fst]

/-- Non-instance: a lift of `β` need not have domain the `E`-leg of `β`; the identity edge of
`Δ[1]` lifts its comma cone along `𝟙`, and its domain is not the codomain. Catches a lift whose
domain, not codomain, is the `E`-leg of `β`.
Catalogue: ht-def-cartesian-lift. -/
theorem exists_isLift_dom_ne_leg :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E B X : C) (p : E ⟶ B) (R : RightComma p) (ψ : X ⟶ R.arrE.obj) (β : X ⟶ R.obj),
      IsLift R ψ β ∧ ψ ≫ R.arrE.dom ≠ β ≫ R.q₁ :=
  ⟨SSet.{0}, inferInstance, inferInstance, ⟨⊤⟩, Δ[1], Δ[1], Δ[0], 𝟙 _, sSetRightComma _, idEdge,
    _, ⟨(pullback.lift_fst _ _ _).symm, idEdge_lift_q₁.symm⟩,
    fun h ↦ idEdge_dom_ne_cod (h.trans idEdge_lift_q₁)⟩

/-- Non-instance: the fibre `E_a` of an action of `β` lies over the domain, not the codomain.
For the vertex `0 : Δ[0] ⟶ Δ[1]` and the identity edge `β`, `E_a = Δ[0]` is the fibre over `0`
and the empty fibre over `1` acts. Catches an action with the fibres swapped.
Catalogue: ht-con-action-of-an-arrow-on-fibers-of-a-cartesian-fibration. -/
theorem exists_isActionOnFibers_not_over_cod :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E B X Ea Eb : C) (p : E ⟶ B) (R : RightComma p) (β : X ⟶ R.arrB.obj) (ℓa : Ea ⟶ E)
      (πa : Ea ⟶ X) (ℓb : Eb ⟶ E) (πb : Eb ⟶ X) (f : Eb ⟶ Ea),
      IsActionOnFibers R β ℓa πa ℓb πb f ∧ ¬ IsPullback ℓa πa p (β ≫ R.arrB.cod) := by
  let _ : CategoryWithFibrations SSet.{0} := ⟨⊤⟩
  let p : Δ[0] ⟶ (Δ[1] : SSet.{0}) := idEdge ≫ ArrowObject.dom (cotensor Δ[1] Δ[1])
  let c : Δ[0] ⟶ (Δ[1] : SSet.{0}) := idEdge ≫ ArrowObject.cod (cotensor Δ[1] Δ[1])
  have empty {Q : SSet.{0}} (u : Q ⟶ pullback p c) : IsInitial Q := isInitialOfIsEmpty fun n ↦
    ⟨fun y ↦ by
      let z : Δ[0] ⟶ pullback p c := SSet.yonedaEquiv.symm
        ((pullback p c).map (SimplexCategory.const ⦋0⦌ n.unop 0).op (u.app n y))
      have h₁ : z ≫ pullback.fst p c = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have h₂ : z ≫ pullback.snd p c = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have hw := congrArg (z ≫ ·) (pullback.condition (f := p) (g := c))
      simp only [← Category.assoc, h₁, h₂, Category.id_comp] at hw
      exact idEdge_dom_ne_cod hw⟩
  have hEb := empty (𝟙 _)
  refine ⟨SSet.{0}, inferInstance, inferInstance, inferInstance, Δ[0], Δ[1], Δ[0], Δ[0],
    pullback p c, p, sSetRightComma p, idEdge, 𝟙 _, 𝟙 _, pullback.fst _ _, pullback.snd _ _,
    pullback.snd _ _,
    ⟨@IsKernelPair.id_of_mono _ _ _ _ p (SSet.stdSimplex.isTerminalObj₀.mono_from p),
      IsPullback.of_hasPullback _ _, Category.comp_id _, hEb.to _, ⟨⟨trivial⟩, ?_⟩,
      hEb.hom_ext _ _, hEb.hom_ext _ _, hEb.hom_ext _ _⟩, fun h ↦ idEdge_dom_ne_cod ?_⟩
  · intro _ Q₁ Q₂ u₁ _ u₂ _ m _ _ _ _
    have h₁ := empty u₁
    have h₂ := empty u₂
    have hm : m ≫ h₂.to Q₁ = 𝟙 _ ∧ h₂.to Q₁ ≫ m = 𝟙 _ := ⟨h₁.hom_ext _ _, h₂.hom_ext _ _⟩
    refine ⟨⟨trivial⟩, fun Y ↦ ⟨eHomWhiskerLeft SSet.{0} Y (h₂.to Q₁), ?_, ?_⟩⟩
    · rw [← eHomWhiskerLeft_comp, hm.1, eHomWhiskerLeft_id]
      exact Nonempty.intro (Iso.refl _)
    · rw [← eHomWhiskerLeft_comp, hm.2, eHomWhiskerLeft_id]
      exact Nonempty.intro (Iso.refl _)
  · have := h.w
    rwa [Category.id_comp, Category.id_comp] at this

/-- Non-instance: the Leibniz data restrict to the edge `1 → 2`, not to the edge `0 → 2`. In the
internal-hom cotensors of `Δ[2]`, the two restrictions evaluate the horn inclusion at different
vertices. Catches Leibniz data restricting along the face `d¹`.
Catalogue: ht-def-cartesian-morphism. -/
theorem exists_hornLeibniz_not_restriction_zero_two :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : SimplicialCategory C) (_ : CategoryWithFibrations C)
      (E B : C) (p : E ⟶ B) (P : ArrowObject E) (D : HornLeibniz p P),
      ¬ IsRestriction (SSet.horn.ι (n := 1) 2 1 (by decide)) D.EΛ P D.e := by
  refine ⟨SSet.{0}, inferInstance, inferInstance, ⟨⊤⟩, Δ[2], Δ[2], 𝟙 _, _,
    sSetHornLeibniz _, fun h ↦ ?_⟩
  have := congrArg (fun g ↦ SSet.stdSimplex.obj₀Equiv
    (((g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) (𝟙 _))
      (homEquiv' (Λ[2, 2] : SSet.{0}) Δ[2] Λ[2, 2].ι))) h
  exact absurd this (by change (0 : Fin 3) ≠ 1; decide)

end CartesianSanity
