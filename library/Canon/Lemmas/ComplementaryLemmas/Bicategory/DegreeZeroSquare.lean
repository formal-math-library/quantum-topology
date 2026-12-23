/-
Squares of 2-functors that commute up to an equivalence of degree zero.
-/
import Canon.Lemmas.ComplementaryLemmas.Bicategory.RestrictDegreeZero
import Canon.Lemmas.Bicategory.DegreeZeroLinear
import Canon.Lemmas.Bicategory.TwistedLines

/-!
# Squares of 2-functors that commute in degree zero

Let `ι` be a 2-functor from `B` to the part of degree zero of a graded bicategory `C`, and `Ψ` a
graded additive 2-functor from `C` to `M`.  Let `Φ` be a 2-functor from `B` to the part of degree
zero of `M` that is equivalent to `ι` followed by the restriction of `Ψ`.

* `ComplementaryLemmas.squareIso`: an isomorphism in `C` between the images under `ι` of two 1-morphisms
  gives one in `M` between their images under `Φ`.
* `ComplementaryLemmas.squareIso_hom_mem`: the two isomorphisms have the same degree, so `Φ` takes
  translates to translates.
* `ComplementaryLemmas.unitor_conj_eq_of_square`: if `ι t` is isomorphic in `C` to an identity and `Φ`
  is `Ψ₀` followed by a 2-functor that is faithful on 2-morphisms, then `Ψ₀ t` commutes with the
  2-endomorphisms of the identity.
* `ComplementaryLemmas.degreeZeroCongr`, `ComplementaryLemmas.translateCommIso`: the 2-morphisms of degree zero
  between translates, and the composites with translates.
-/

namespace ComplementaryLemmas

open CategoryTheory Bicategory

open scoped Pseudofunctor.StrongTrans

universe w v u w' v' u' w'' v'' u'' w₃ v₃ u₃

variable {B : Type u''} [Bicategory.{w'', v''} B] {C : Type u} [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] {G : Grading C} {M : Type u'} [Bicategory.{w', v'} M]
  [∀ a b : M, Preadditive (a ⟶ b)] {G' : Grading M} {Ψ : Pseudofunctor C M}
  {h : G.IsAdditivePseudofunctor G' Ψ} {ι : Pseudofunctor B (DegreeZero G)}
  {Φ : Pseudofunctor B (DegreeZero G')} (e : ι.comp (restrictDegreeZero h) ≌ Φ)

/-- The value of `Φ` at a 1-morphism, as the conjugate of the value of the equivalent 2-functor by
the components of the equivalence. -/
def conjIso {a b : B} (x : a ⟶ b) :
    Φ.map x ≅ e.inv.app a ≫ (ι.comp (restrictDegreeZero h)).map x ≫ e.hom.app b :=
  let c : e.inv.app a ≫ e.hom.app a ≅ 𝟙 (Φ.obj a) :=
    { hom := e.counit.hom.as.app a
      inv := e.counit.inv.as.app a
      hom_inv_id := congrArg (fun m => m.as.app a) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app a) e.counit.inv_hom_id }
  (λ_ _).symm ≪≫ whiskerRightIso c.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (e.hom.naturality x).symm

/-- An isomorphism in `C` between the images of `x` and `x'` gives an isomorphism in `M` between
their images under `Φ`. -/
def squareIso {a b : B} {x x' : a ⟶ b}
    (s : DegreeZero.Hom.hom (ι.map x) ≅ DegreeZero.Hom.hom (ι.map x')) :
    DegreeZero.Hom.hom (Φ.map x) ≅ DegreeZero.Hom.hom (Φ.map x') :=
  (DegreeZero.inclusion G').toPseudofunctor.map₂Iso (conjIso e x) ≪≫
    whiskerLeftIso (DegreeZero.Hom.hom (e.inv.app a))
      (whiskerRightIso (Ψ.map₂Iso s) (DegreeZero.Hom.hom (e.hom.app b))) ≪≫
      ((DegreeZero.inclusion G').toPseudofunctor.map₂Iso (conjIso e x')).symm

/-- The isomorphism `squareIso` has the degree of the given one. -/
theorem squareIso_hom_mem {a b : B} {x x' : a ⟶ b} {t : ℤ}
    {s : DegreeZero.Hom.hom (ι.map x) ≅ DegreeZero.Hom.hom (ι.map x')}
    (hs : s.hom ∈ G.deg _ _ t) : (squareIso e s).hom ∈ G'.deg _ _ t := by
  have h₁ := Grading.whiskerLeft_mem (DegreeZero.Hom.hom (e.inv.app a))
    (Grading.whiskerRight_mem (DegreeZero.Hom.hom (e.hom.app b)) (h.map₂_mem hs))
  have h₂ := G'.comp_mem (conjIso e x).hom.2 (G'.comp_mem h₁ (conjIso e x').inv.2)
  rwa [zero_add, add_zero] at h₂

/-- If `ι t` is isomorphic in `C` to an identity, and the 2-functor `Φ` is `Ψ₀` followed by a
2-functor that is injective on 2-morphisms, then `Ψ₀ t` commutes with the 2-endomorphisms of the
identity: whiskering `z` with `Ψ₀ t` on the right and on the left gives, through the unit
constraints, the same 2-endomorphism of `Ψ₀ t`. -/
theorem unitor_conj_eq_of_square {N : Type u₃} [Bicategory.{w₃, v₃} N] {Ψ₀ : Pseudofunctor B N}
    {F : Pseudofunctor N (DegreeZero G')}
    (hF : ∀ {a b : N} (f g : a ⟶ b), Function.Injective fun η : f ⟶ g => F.map₂ η)
    (e : ι.comp (restrictDegreeZero h) ≌ Ψ₀.comp F) {a : B} (t : a ⟶ a)
    (s : DegreeZero.Hom.hom (ι.map t) ≅ 𝟙 (DegreeZero.as (ι.obj a)))
    (z : 𝟙 (Ψ₀.obj a) ⟶ 𝟙 (Ψ₀.obj a)) :
    (λ_ (Ψ₀.map t)).inv ≫ z ▷ Ψ₀.map t ≫ (λ_ (Ψ₀.map t)).hom =
      (ρ_ (Ψ₀.map t)).inv ≫ Ψ₀.map t ◁ z ≫ (ρ_ (Ψ₀.map t)).hom := by
  let J := F.comp (DegreeZero.inclusion G').toPseudofunctor
  let φ : J.map (Ψ₀.map t) ≅ 𝟙 (J.obj (Ψ₀.obj a)) :=
    squareIso e (s ≪≫ ((DegreeZero.inclusion G).toPseudofunctor.map₂Iso (ι.mapId a)).symm) ≪≫
      (DegreeZero.inclusion G').toPseudofunctor.map₂Iso ((Ψ₀.comp F).mapId a)
  refine hF _ _ (DegreeZero.inclusion_map₂_injective _ _ ?_)
  change J.map₂ _ = J.map₂ _
  rw [J.map₂_leftUnitor_conj, J.map₂_rightUnitor_conj]
  exact leftUnitor_conj_eq_rightUnitor_conj_of_iso φ _

/-- Two isomorphisms of the same degree identify the 2-morphisms of degree zero between two
1-morphisms with those between their translates. -/
def degreeZeroCongr {k : Type*} [Field k] [∀ a b : C, Linear k (a ⟶ b)]
    (hdeg : ∀ {a b : C} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ G.deg f g n → r • x ∈ G.deg f g n)
    {a b : DegreeZero G} {f f' g g' : a ⟶ b} {t : ℤ}
    (σ : DegreeZero.Hom.hom f ≅ DegreeZero.Hom.hom f') (hσ : σ.hom ∈ G.deg _ _ t)
    (τ : DegreeZero.Hom.hom g ≅ DegreeZero.Hom.hom g') (hτ : τ.hom ∈ G.deg _ _ t) :
    letI := DegreeZero.homLinear (k := k) (G := G) @hdeg
    (f ⟶ g) ≃ₗ[k] (f' ⟶ g') :=
  letI := DegreeZero.homLinear (k := k) (G := G) @hdeg
  { toFun := fun η => ⟨σ.inv ≫ η.1 ≫ τ.hom, Grading.mem_of_eq (by ring)
      (G.comp_mem (Grading.inv_mem_neg G σ hσ) (G.comp_mem η.2 hτ))⟩
    invFun := fun η => ⟨σ.hom ≫ η.1 ≫ τ.inv, Grading.mem_of_eq (by ring)
      (G.comp_mem hσ (G.comp_mem η.2 (Grading.inv_mem_neg G τ hτ)))⟩
    map_add' := fun η θ => Subtype.ext (by
      change σ.inv ≫ (η.1 + θ.1) ≫ τ.hom = σ.inv ≫ η.1 ≫ τ.hom + σ.inv ≫ θ.1 ≫ τ.hom
      rw [Preadditive.add_comp, Preadditive.comp_add])
    map_smul' := fun r η => Subtype.ext (by
      change σ.inv ≫ (r • η.1) ≫ τ.hom = r • (σ.inv ≫ η.1 ≫ τ.hom)
      rw [Linear.smul_comp, Linear.comp_smul])
    left_inv := fun η => Subtype.ext (by simp)
    right_inv := fun η => Subtype.ext (by simp) }

/-- If `f` commutes with `m` up to an isomorphism of degree zero, so does every translate of `f`. -/
def translateCommIso {a : DegreeZero G} {f g m : a ⟶ a} {n : ℤ}
    (σ : DegreeZero.Hom.hom f ≅ DegreeZero.Hom.hom g) (hσ : σ.hom ∈ G.deg _ _ n)
    (u : f ≫ m ≅ m ≫ f) : g ≫ m ≅ m ≫ g :=
  degreeZeroIso (f := g ≫ m) (g := m ≫ g)
    (whiskerRightIso σ.symm (DegreeZero.Hom.hom m) ≪≫
      (DegreeZero.inclusion G).toPseudofunctor.map₂Iso u ≪≫
        whiskerLeftIso (DegreeZero.Hom.hom m) σ)
    (Grading.mem_of_eq (by ring) (G.comp_mem
      (Grading.whiskerRight_mem (DegreeZero.Hom.hom m) (Grading.inv_mem_neg G σ hσ))
      (G.comp_mem u.hom.2 (Grading.whiskerLeft_mem (DegreeZero.Hom.hom m) hσ))))

end ComplementaryLemmas
