import Canon.CategoryTheory.Monoidal.Free.Presentation.Widening.ExampleFreeEndUnit

/-!
# The free symmetric monoidal category on the empty set, and models over it

The one-object discrete category `D1` is a free symmetric monoidal category on the empty set:
a symmetric monoidal functor out of it is the unit object, up to a unique monoidal isomorphism.
Over `F(∅) = D1` with one generating morphism `e : 𝟙 → 𝟙`, the objects of `F^{G₀,G₁}(C)` are
classified by the endomorphisms of the unit object of `C`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace FreeEndUnitExample

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The functor from the empty discrete category to `D1`. -/
abbrev ιD1 : Discrete PEmpty.{1} ⥤ D1 := Functor.empty D1

/-- The component at the unit of a monoidal transformation between symmetric monoidal functors
out of `D1` is forced by the unit comparisons. -/
lemma ε_natTrans_app {Φ Ψ : StrongBraidedFunctor D1 C} (θ : Φ ⟶ Ψ) :
    ε Φ.obj.toFunctor ≫ (StrongBraidedFunctor.toNatTrans θ).app (𝟙_ D1) = ε Ψ.obj.toFunctor :=
  θ.hom.hom.isMonoidal.unit

/-- There is at most one monoidal transformation between two symmetric monoidal functors out of
`D1`. -/
instance (Φ Ψ : StrongBraidedFunctor D1 C) : Subsingleton (Φ ⟶ Ψ) :=
  ⟨fun θ θ' => by
    ext X
    obtain rfl : X = 𝟙_ D1 := Subsingleton.elim _ _
    have := Φ.property.1
    exact (cancel_epi (ε Φ.obj.toFunctor)).1 ((ε_natTrans_app θ).trans (ε_natTrans_app θ').symm)⟩

omit [SymmetricCategory C] in
/-- A map between two objects with a unit `e` and a multiplication `m` forced by the unit,
`e ▷ A ≫ m = λ_A`, which preserves the units preserves the multiplications. -/
lemma comp_eq_tensorHom_comp {A B : C} (e : 𝟙_ C ⟶ A) [IsIso e] (e' : 𝟙_ C ⟶ B)
    (m : A ⊗ A ⟶ A) (m' : B ⊗ B ⟶ B) (hm : e ▷ A ≫ m = (λ_ A).hom)
    (hm' : e' ▷ B ≫ m' = (λ_ B).hom) (a : A ⟶ B) (ha : e ≫ a = e') :
    m ≫ a = (a ⊗ₘ a) ≫ m' := by
  rw [← cancel_epi (e ▷ A), ← Category.assoc, hm, tensorHom_def, ← Category.assoc,
    ← Category.assoc, ← comp_whiskerRight, ha, ← whisker_exchange, Category.assoc, hm']
  exact (leftUnitor_naturality a).symm

/-- The monoidal transformation between two symmetric monoidal functors out of `D1`: its
component is `ε⁻¹` of the first followed by `ε` of the second. -/
noncomputable def homD1 (Φ Ψ : StrongBraidedFunctor D1 C) : Φ ⟶ Ψ := by
  have := Φ.property.1
  let a : Φ.obj.obj (𝟙_ D1) ⟶ Ψ.obj.obj (𝟙_ D1) := inv (ε Φ.obj.toFunctor) ≫ ε Ψ.obj.toFunctor
  have ha : ε Φ.obj.toFunctor ≫ a = ε Ψ.obj.toFunctor := IsIso.hom_inv_id_assoc _ _
  let η : Φ.obj.toFunctor ⟶ Ψ.obj.toFunctor :=
    { app := fun _ => a
      naturality := fun X Y f => by
        obtain rfl : X = Y := Subsingleton.elim _ _
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        exact ((congrArg (· ≫ a) (Φ.obj.toFunctor.map_id X)).trans (Category.id_comp a)).trans
          ((Category.comp_id a).symm.trans
            (congrArg (a ≫ ·) (Ψ.obj.toFunctor.map_id X)).symm) }
  have : NatTrans.IsMonoidal η :=
    ⟨ha, fun _ _ => comp_eq_tensorHom_comp (ε Φ.obj.toFunctor) (ε Ψ.obj.toFunctor) _ _
      (whiskerRight_ε_μ Φ) (whiskerRight_ε_μ Ψ) a ha⟩
  exact ObjectProperty.homMk (LaxBraidedFunctor.homMk η)

/-- The symmetric monoidal functor `D1 ⥤ C` at the unit object of `C`. -/
def unitD1 (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :
    StrongBraidedFunctor D1 C :=
  (StrongBraidedFunctor.precomp jD1).obj (unitSBF (1 : Multiplicative ℕ →* End (𝟙_ C)))

/-- **Example.** The one-object discrete category `D1` is a free symmetric monoidal category on
the empty set: for every symmetric monoidal `C`, restriction to the empty family is an
equivalence from `Fun^{⊗,sym}(D1, C)` to the one-object category of empty families. -/
theorem isFreeSymmetricMonoidal_d1 :
    IsFreeSymmetricMonoidal.{0, 0, 0, v', u'} PEmpty.{1} D1 ιD1 where
  universal C _ _ _ := by
    let R := StrongBraidedFunctor.restrict (C := C) ιD1
    have : R.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
    have : R.Full := ⟨fun {Φ Ψ} τ => ⟨homD1 Φ Ψ, by ext ⟨⟨⟩⟩⟩⟩
    have : R.EssSurj := ⟨fun x => ⟨unitD1 C, ⟨Functor.emptyExt _ _⟩⟩⟩
    exact { }

omit [SymmetricCategory C] in
/-- Two endomorphisms `p` of `A` and `q` of `B`, carried to the unit object along isomorphisms
`e : 𝟙 ≅ A` and `e' : 𝟙 ≅ B`, agree exactly when `e⁻¹ ≫ e'` intertwines them. -/
lemma conj_eq_conj_iff {A B : C} (e : 𝟙_ C ⟶ A) [IsIso e] (e' : 𝟙_ C ⟶ B) [IsIso e']
    (p : A ⟶ A) (q : B ⟶ B) :
    e ≫ p ≫ inv e = e' ≫ q ≫ inv e' ↔ p ≫ inv e ≫ e' = (inv e ≫ e') ≫ q := by
  constructor
  · intro h
    have h' := congrArg (fun f => inv e ≫ f ≫ e') h
    simpa only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
      using h'
  · intro h
    have h' := congrArg (fun f => e ≫ f ≫ inv e') h
    simpa only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id]
      using h'

/-- The object of `F^{G₀,G₁}(C)` over `D1`, with one generating morphism `e : 𝟙 → 𝟙`, given by the
unit functor and an endomorphism `g` of the unit object of `C` as the image of `e`. -/
def endModel (g : End (𝟙_ C)) : GraphModel sD1 sD1 C :=
  ⟨unitD1 C, fun _ => g⟩

/-- The endomorphism of the unit object named by `endModel g` is `g`. -/
theorem genEnd_endModel (g : End (𝟙_ C)) : genEnd (endModel g) = g := by
  have h : ε (unitD1 C).obj.toFunctor = 𝟙 (𝟙_ C) := by
    change 𝟙 (𝟙_ C) ≫ (unitFunctor (1 : Multiplicative ℕ →* End (𝟙_ C))).map (ε jD1) = 𝟙 (𝟙_ C)
    rw [unitFunctor_map_eq_id _ (ε jD1) rfl, Category.comp_id]
  have hi : IsIso (ε (endModel g).fn.obj.toFunctor) := (endModel g).fn.property.1
  unfold genEnd
  rw [← cancel_mono (ε (endModel g).fn.obj.toFunctor), Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]
  exact (congrArg (· ≫ g) h).trans ((Category.id_comp g).trans
    ((Category.comp_id g).symm.trans (congrArg (g ≫ ·) h).symm))

/-- A morphism of `F^{G₀,G₁}(C)` over `D1` preserves the endomorphism of the unit object that an
object names. -/
theorem genEnd_eq_of_hom {P Q : GraphModel sD1 sD1 C} (φ : P ⟶ Q) : genEnd P = genEnd Q := by
  have hP := P.fn.property.1
  have hQ := Q.fn.property.1
  have hb : (StrongBraidedFunctor.toNatTrans φ.nat).app (𝟙_ D1) =
      inv (ε P.fn.obj.toFunctor) ≫ ε Q.fn.obj.toFunctor := by
    rw [← cancel_epi (ε P.fn.obj.toFunctor), ε_natTrans_app, IsIso.hom_inv_id_assoc]
  have hc := φ.natTrans_comm ()
  rw [hb] at hc
  exact (conj_eq_conj_iff (ε P.fn.obj.toFunctor) (ε Q.fn.obj.toFunctor) (P.gen ()) (Q.gen ())).2 hc

/-- Two objects of `F^{G₀,G₁}(C)` over `D1` which name the same endomorphism of the unit object
are isomorphic. -/
noncomputable def isoOfGenEndEq {P Q : GraphModel sD1 sD1 C} (h : genEnd P = genEnd Q) :
    P ≅ Q :=
  haveI := P.fn.property.1
  haveI := Q.fn.property.1
  graphModelIsoMk ⟨homD1 P.fn Q.fn, homD1 Q.fn P.fn, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    fun _ => (conj_eq_conj_iff (ε P.fn.obj.toFunctor) (ε Q.fn.obj.toFunctor) (P.gen ())
      (Q.gen ())).1 h

end FreeEndUnitExample
