import Canon.CategoryTheory.Monoidal.Free.Presentation
import Canon.CategoryTheory.Monoidal.Free.Presentation.Widening.ExampleFreeEndUnit

namespace FreeOverBNExample

open CategoryTheory MonoidalCategory Functor.LaxMonoidal FreeEndUnitExample

section EckmannHilton

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- Any two endomorphisms of the unit object commute under composition. -/
lemma endUnit_comp_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  rw [← cancel_epi (λ_ (𝟙_ C)).hom]
  calc (λ_ (𝟙_ C)).hom ≫ f ≫ g = (f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ g := by
        rw [unitors_equal, rightUnitor_naturality, Category.assoc]
    _ = f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g ≫ (λ_ (𝟙_ C)).hom := by
        rw [Category.assoc, leftUnitor_naturality]
    _ = 𝟙_ C ◁ g ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
        rw [← whisker_exchange_assoc]
    _ = (λ_ (𝟙_ C)).hom ≫ g ≫ f := by
        rw [unitors_equal, rightUnitor_naturality, ← Category.assoc, ← unitors_equal,
          leftUnitor_naturality, Category.assoc]

/-- The monoid `End (𝟙_ C)` is commutative. -/
lemma endUnit_commute (f g : End (𝟙_ C)) : Commute f g :=
  endUnit_comp_comm g f

/-- The monoid map `(ℕ × ℕ, +) → End (𝟙_ C)`, `(m, n) ↦ g₁ ^ m * g₂ ^ n`. -/
def pairHom (g₁ g₂ : End (𝟙_ C)) : Multiplicative (ℕ × ℕ) →* End (𝟙_ C) where
  toFun z := g₁ ^ (Multiplicative.toAdd z).1 * g₂ ^ (Multiplicative.toAdd z).2
  map_one' := by
    simp only [toAdd_one, Prod.fst_zero, pow_zero, End.one_def, Prod.snd_zero, End.mul_def,
      Category.comp_id]
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (g₂ ^ _) (g₁ ^ _),
      ((endUnit_commute g₁ g₂).pow_pow _ _).symm.eq, mul_assoc]

end EckmannHilton

section Graph

universe v' u'

/-- `B(ℕ × ℕ, +)`: one object, the morphisms the pairs of natural numbers, composition and
tensor product both addition. -/
abbrev BN2 : Type := BM (Multiplicative (ℕ × ℕ))

/-- The inclusion of the first factor, `n ↦ (n, 0)`, as a monoid map. -/
def inl : Multiplicative ℕ →* Multiplicative (ℕ × ℕ) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.inl ℕ ℕ)

/-- The inclusion `J : B(ℕ, +) ⥤ B(ℕ × ℕ, +)`, `n ↦ (n, 0)`. -/
abbrev incl : BN ⥤ BN2 :=
  { obj := fun _ => BM.pt
    map := fun f => BM.hom (inl (BM.elt f))
    map_id := fun _ => map_one inl
    map_comp := fun f g => map_mul inl (BM.elt g) (BM.elt f) }

/-- `J` sends `n` to `(n, 0)`. -/
@[simp]
lemma elt_incl_map {X Y : BN} (f : X ⟶ Y) : BM.elt (incl.map f) = inl (BM.elt f) := rfl

/-- `J` is monoidal, with identity structure maps. -/
def inclCoreMonoidal : incl.CoreMonoidal where
  εIso := BM.oneIso _ _
  μIso _ _ := BM.oneIso _ _
  μIso_hom_natural_left _ _ := BM.hom_ext (by
    simp only [BM.elt_comp, BM.elt_oneIso_hom, BM.elt_whiskerRight, BM.elt_hom, one_mul, mul_one])
  μIso_hom_natural_right _ _ := BM.hom_ext (by
    simp only [BM.elt_comp, BM.elt_oneIso_hom, BM.elt_whiskerLeft, BM.elt_hom, one_mul, mul_one])
  associativity _ _ _ := BM.hom_ext (by
    simp only [BM.elt_associator_hom, map_one, BM.elt_comp, BM.elt_hom, BM.elt_oneIso_hom,
      mul_one, BM.elt_whiskerRight, BM.elt_whiskerLeft])
  left_unitality _ := BM.hom_ext (by
    simp only [BM.elt_leftUnitor_hom, map_one, BM.elt_comp, BM.elt_hom, BM.elt_oneIso_hom,
      mul_one, BM.elt_whiskerRight])
  right_unitality _ := BM.hom_ext (by
    simp only [BM.elt_rightUnitor_hom, map_one, BM.elt_comp, BM.elt_hom, BM.elt_oneIso_hom,
      mul_one, BM.elt_whiskerLeft])

/-- `J` is braided (symmetric) monoidal. -/
instance : incl.Braided :=
  { inclCoreMonoidal.toMonoidal with braided := fun _ _ => BM.hom_ext (by
    simp only [BM.elt_braiding_hom, map_one, BM.elt_comp, BM.elt_hom, one_mul, mul_one]; rfl) }

/-- Source and target of the new generating morphism: the unit object of `B(ℕ, +)`. -/
abbrev sU : Unit → BN := fun _ => 𝟙_ BN

/-- The pair `(m, n)` as an endomorphism of the object of `B(ℕ × ℕ, +)`. -/
abbrev homP (m n : ℕ) : (BM.pt : BN2) ⟶ BM.pt := BM.hom (Multiplicative.ofAdd (m, n))

/-- The new generating morphism `g : 𝟙 → 𝟙`, sent to `(0, 1)`. -/
def jgen : ∀ f : Unit, incl.obj (sU f) ⟶ incl.obj (sU f) := fun _ => homP 0 1

/-- Non-degeneracy of `F₀`: the morphism `1` of `B(ℕ, +)` is not the identity. -/
theorem homBN_one_ne_id : homBN 1 ≠ 𝟙 _ := fun h =>
  absurd (congrArg BM.elt h) (by decide)

/-- Non-degeneracy of the generator: it is not in the image of `J` (its second coordinate is
`1`, that of every `J f` is `0`). -/
theorem incl_map_ne_jgen {X Y : BN} (f : X ⟶ Y) : incl.map f ≠ jgen () := fun h =>
  Nat.zero_ne_one (congrArg (fun z => (Multiplicative.toAdd (BM.elt z)).2) h)

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A functor out of `B(ℕ × ℕ, +)` sends `(m, n + 1)` to the composite of its values at
`(0, 1)` and `(m, n)`. -/
lemma map_homP_succ (Φ : BN2 ⥤ C) (m n : ℕ) :
    Φ.map (homP m (n + 1)) = Φ.map (homP 0 1) ≫ Φ.map (homP m n) := by
  rw [← Φ.map_comp]
  rfl

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A morphism at the object of `B(ℕ × ℕ, +)` commuting with the values at every `(m, 0)` and at
`(0, 1)` commutes with all. -/
lemma comm_of_gens {Φ Ψ : BN2 ⥤ C} (a : Φ.obj BM.pt ⟶ Ψ.obj BM.pt)
    (h₀ : ∀ m : ℕ, Φ.map (homP m 0) ≫ a = a ≫ Ψ.map (homP m 0))
    (h₁ : Φ.map (homP 0 1) ≫ a = a ≫ Ψ.map (homP 0 1)) (m n : ℕ) :
    Φ.map (homP m n) ≫ a = a ≫ Ψ.map (homP m n) := by
  induction n with
  | zero => exact h₀ m
  | succ n ih =>
    rw [map_homP_succ Φ, map_homP_succ Ψ, Category.assoc, ih, reassoc_of% h₁]

/-- The comparison functor `Fun^{⊗,sym}(B(ℕ × ℕ, +), C) ⥤ F^{G₀,G₁}(C)` of the example. -/
abbrev restrictBN2 (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :=
  StrongBraidedFunctor.graphRestrict (C := C) (s := sU) (t := sU) incl jgen

/-- Fullness: a morphism of `F^{G₀,G₁}(C)` between restrictions lifts. -/
def restrictBN2Preimage {Φ Ψ : StrongBraidedFunctor BN2 C}
    (θ : (restrictBN2 C).obj Φ ⟶ (restrictBN2 C).obj Ψ) : Φ ⟶ Ψ := by
  let a : Φ.obj.obj BM.pt ⟶ Ψ.obj.obj BM.pt := (StrongBraidedFunctor.toNatTrans θ.nat).app (𝟙_ BN)
  have hnat := comm_of_gens (Φ := Φ.obj.toFunctor) (Ψ := Ψ.obj.toFunctor) a
    (fun m => (StrongBraidedFunctor.toNatTrans θ.nat).naturality (homBN m)) (θ.comm ())
  let η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor :=
    { app := fun _ => a
      naturality := fun _ _ f =>
        hnat (Multiplicative.toAdd (BM.elt f)).1 (Multiplicative.toAdd (BM.elt f)).2 }
  have hm := θ.nat.hom.hom.isMonoidal
  have hΦ : Φ.obj.map (ε incl) = 𝟙 (Φ.obj.obj (incl.obj (𝟙_ BN))) := Φ.obj.toFunctor.map_id _
  have hΨ : Ψ.obj.map (ε incl) = 𝟙 (Ψ.obj.obj (incl.obj (𝟙_ BN))) := Ψ.obj.toFunctor.map_id _
  have hΦ' : Φ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) =
      𝟙 (Φ.obj.obj (incl.obj (𝟙_ BN ⊗ 𝟙_ BN))) := Φ.obj.toFunctor.map_id _
  have hΨ' : Ψ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) =
      𝟙 (Ψ.obj.obj (incl.obj (𝟙_ BN ⊗ 𝟙_ BN))) := Ψ.obj.toFunctor.map_id _
  have e₁ : ε Φ.obj.toFunctor ≫ Φ.obj.map (ε incl) = ε Φ.obj.toFunctor := by
    rw [hΦ]; exact Category.comp_id _
  have e₂ : ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε incl) = ε Ψ.obj.toFunctor := by
    rw [hΨ]; exact Category.comp_id _
  have e₃ : μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) =
      μ Φ.obj.toFunctor BM.pt BM.pt := by
    rw [hΦ']; exact Category.comp_id _
  have e₄ : μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) =
      μ Ψ.obj.toFunctor BM.pt BM.pt := by
    rw [hΨ']; exact Category.comp_id _
  have : NatTrans.IsMonoidal η := by
    constructor
    · have h : (ε Φ.obj.toFunctor ≫ Φ.obj.map (ε incl)) ≫ a =
          ε Ψ.obj.toFunctor ≫ Ψ.obj.map (ε incl) := hm.unit
      rw [e₁, e₂] at h
      exact h
    · intro X Y
      have h : (μ Φ.obj.toFunctor BM.pt BM.pt ≫ Φ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN))) ≫ a =
          (a ⊗ₘ a) ≫ μ Ψ.obj.toFunctor BM.pt BM.pt ≫ Ψ.obj.map (μ incl (𝟙_ BN) (𝟙_ BN)) :=
        hm.tensor (𝟙_ BN) (𝟙_ BN)
      rw [e₃, e₄] at h
      exact h
  exact ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- The endomorphism of `𝟙_ C` that an object of `F^{G₀,G₁}(C)` of the example names: its
new generator, carried to the unit along `ε`. -/
noncomputable def genEndP (P : GraphModel sU sU C) : End (𝟙_ C) :=
  haveI := P.fn.property.1
  ε P.fn.obj.toFunctor ≫ P.gen () ≫ inv (ε P.fn.obj.toFunctor)

/-- Essential surjectivity: the symmetric monoidal functor `B(ℕ × ℕ, +) ⥤ C` at the unit sending
`(m, n)` to `g₁ ^ m * g₂ ^ n`, with `g₁` the value of `P.fn` at `1` and `g₂` the new generator,
both carried to the unit. -/
noncomputable def restrictBN2Obj (P : GraphModel sU sU C) : StrongBraidedFunctor BN2 C :=
  unitSBF (pairHom (genEndN P.fn) (genEndP P))

/-- The restriction of `restrictBN2Obj P` is isomorphic to `P`, by `ε` of `P.fn`. -/
noncomputable def restrictBN2ObjIso (P : GraphModel sU sU C) :
    (restrictBN2 C).obj (restrictBN2Obj P) ≅ P := by
  let φ := pairHom (genEndN P.fn) (genEndP P)
  let e : ∀ X : BN, (incl ⋙ unitFunctor φ).obj X ≅ P.fn.obj.obj X := fun _ =>
    @asIso _ _ _ _ (ε P.fn.obj.toFunctor) P.fn.property.1
  refine graphModelIsoMk (ObjectProperty.isoMk _ (LaxBraidedFunctor.isoOfComponents e
    (fun {X Y} f => ?_) ?_ fun X Y => ?_)) fun _ => ?_
  · have h := genEndN_pow P.fn (Multiplicative.toAdd (BM.elt f))
    change (genEndN P.fn ^ Multiplicative.toAdd (BM.elt f) * genEndP P ^ 0) ≫
      ε P.fn.obj.toFunctor = _
    rw [pow_zero, mul_one]
    exact h
  · change (𝟙 _ ≫ (unitFunctor φ).map (ε incl)) ≫ ε P.fn.obj.toFunctor = ε P.fn.obj.toFunctor
    rw [unitFunctor_map_eq_id φ (ε incl) rfl]
    simp only [Category.comp_id, Category.id_comp]
  · change ((λ_ (𝟙_ C)).hom ≫ (unitFunctor φ).map (μ incl (𝟙_ BN) (𝟙_ BN))) ≫
      ε P.fn.obj.toFunctor = (ε P.fn.obj.toFunctor ⊗ₘ ε P.fn.obj.toFunctor) ≫
        μ P.fn.obj.toFunctor (𝟙_ BN) (𝟙_ BN)
    rw [unitFunctor_map_eq_id φ (μ incl (𝟙_ BN) (𝟙_ BN)) rfl, Category.comp_id]
    have hlu : P.fn.obj.map (λ_ (𝟙_ BN)).hom = 𝟙 (P.fn.obj.obj (𝟙_ BN)) :=
      P.fn.obj.toFunctor.map_id _
    have hlu' : μ P.fn.obj.toFunctor (𝟙_ BN) (𝟙_ BN) ≫ P.fn.obj.map (λ_ (𝟙_ BN)).hom =
        μ P.fn.obj.toFunctor (𝟙_ BN) (𝟙_ BN) := by
      rw [hlu]; exact Category.comp_id _
    have h := leftUnitor_ε P.fn.obj.toFunctor
    rw [hlu'] at h
    exact h
  · change (genEndN P.fn ^ 0 * genEndP P ^ 1) ≫ ε P.fn.obj.toFunctor =
      ε P.fn.obj.toFunctor ≫ P.gen ()
    rw [pow_zero, one_mul, pow_one]
    simp only [genEndP, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **Example.** `B(ℕ × ℕ, +)` is free symmetric monoidal on the graph over
`F₀ = B(ℕ, +)` with one further generating morphism `g : 𝟙 → 𝟙`, via the inclusion
`J : n ↦ (n, 0)` and `j g = (0, 1)`: for every symmetric monoidal `C`, restriction is an
equivalence `Fun^{⊗,sym}(B(ℕ × ℕ, +), C) ≌ F^{G₀,G₁}(C)`.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem isFreeSymmetricMonoidalOnGraph_bN2 :
    IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, v', u'} (s := sU) (t := sU) incl jgen where
  universal C _ _ _ := by
    let R := restrictBN2 C
    have : R.Faithful := ⟨fun {Φ Ψ θ θ'} h => by
      ext X
      exact congrArg (fun φ : R.obj Φ ⟶ R.obj Ψ =>
        (StrongBraidedFunctor.toNatTrans φ.nat).app (𝟙_ BN)) h⟩
    have : R.Full := ⟨fun θ => ⟨restrictBN2Preimage θ, by
      apply GraphModel.Hom.ext
      ext X
      rfl⟩⟩
    have : R.EssSurj := ⟨fun P => ⟨restrictBN2Obj P, ⟨restrictBN2ObjIso P⟩⟩⟩
    exact { }

/-- Near miss: sending the generator into the image of `J`, to `(1, 0) = J 1`, `B(ℕ × ℕ, +)` is
not free on the graph (the object of `F^{G₀,G₁}(B(ℕ × ℕ, +))` with generator `(0, 1)` is not a
restriction).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
theorem not_isFreeSymmetricMonoidalOnGraph_bN2_inl :
    ¬ IsFreeSymmetricMonoidalOnGraph.{0, 0, 0, 0, 0, 0, 0} (s := sU) (t := sU) incl
      (fun _ => homP 1 0) := by
  intro h
  have := h.universal BN2
  let R := StrongBraidedFunctor.graphRestrict (C := BN2) (s := sU) (t := sU) incl
    (fun _ => homP 1 0)
  let P : GraphModel sU sU BN2 := ⟨(StrongBraidedFunctor.precomp incl).obj (idSBF BN2), jgen⟩
  let e : R.obj (R.objPreimage P) ≅ P := R.objObjPreimageIso P
  have h₁ := congrArg BM.elt (e.hom.comm ())
  have h₂ := congrArg BM.elt ((StrongBraidedFunctor.toNatTrans e.hom.nat).naturality (homBN 1))
  simp only [BM.elt_comp] at h₁ h₂
  have h₃ := h₁.symm.trans h₂
  have h₄ := mul_right_cancel h₃
  have h₅ : (1 : ℕ) = 0 := congrArg (fun z => (Multiplicative.toAdd z).2) h₄
  exact Nat.one_ne_zero h₅

end Graph

end FreeOverBNExample
