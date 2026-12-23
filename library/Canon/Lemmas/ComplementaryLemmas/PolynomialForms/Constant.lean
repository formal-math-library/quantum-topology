import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.Families
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Forms with constant or trivial coefficients

The forms with coefficients in a cosimplicial algebra that is the ground ring in every degree are
the constants. The forms with coefficients in a cosimplicial algebra that vanishes in degree zero
are zero. For a simplicial set `S`, the forms with coefficients in the functions on the simplices of
`S` are the polynomial differential forms on `S`.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.PolynomialForm Opposite Simplicial

noncomputable section

namespace ComplementaryLemmas.PolynomialForms

variable {K : Type v} [CommRing K] {B : SimplexCategory ⥤ CommAlgCat.{u} K}

/-- The pullback of the form on the `b`-simplex of a compatible family is the form on the
`a`-simplex, with coefficients sent to `Bᵇ`. -/
theorem families_compatible (x : families B) {a b : SimplexCategory} (θ : a ⟶ b) :
    pullback θ.toOrderHom (x.1 b) = mapCoeff (B.map θ).hom.toRingHom (x.1 a) :=
  families_induction B
    (C := fun x => pullback θ.toOrderHom (x b) = mapCoeff (B.map θ).hom.toRingHom (x a))
    (by simp only [Pi.zero_apply, map_zero]) (fun _ _ _ hx => hx.2 θ)
    (fun x y hx hy => by simp only [Pi.add_apply, map_add, hx, hy]) x.2

/-- The forms on a point are constants. -/
theorem exists_eq_algebraMap {R : Type u} [CommRing R] (x : PolynomialForm R 0) :
    ∃ c : R, x = algebraMap R _ c := by
  induction x using induction' with
  | hmap p =>
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) p
    exact ⟨c, rfl⟩
  | hdt i => exact i.elim0
  | hmul a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a * b, (map_mul _ _ _).symm⟩
  | hadd a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, (map_add _ _ _).symm⟩

theorem algebraMap_injective {R : Type u} [CommRing R] {m : ℕ} :
    Function.Injective (algebraMap R (PolynomialForm R m)) := by
  rw [IsScalarTower.algebraMap_eq R (MvPolynomial (Fin m) R)]
  exact (ExteriorAlgebra.algebraMap_leftInverse _).injective.comp (MvPolynomial.C_injective _ _)

/-- A bijective map of coefficients is injective on forms. -/
theorem mapCoeff_injective {R S : Type u} [CommRing R] [CommRing S] {m : ℕ} {φ : R →+* S}
    (hφ : Function.Bijective φ) : Function.Injective (mapCoeff (m := m) φ) := by
  have h : ((RingEquiv.ofBijective φ hφ).symm : S →+* R).comp φ = RingHom.id R :=
    RingHom.ext fun x => (RingEquiv.ofBijective φ hφ).symm_apply_apply x
  refine Function.LeftInverse.injective
    (g := mapCoeff ((RingEquiv.ofBijective φ hφ).symm : S →+* R)) fun x => ?_
  rw [← mapCoeff_comp, h, mapCoeff_id]
  rfl

/-- If the cosimplicial algebra is the ground ring in every degree, then so is the algebra of
forms: all forms are constant. -/
theorem bijective_algebraMap_families (hB : ∀ a, Function.Bijective (algebraMap K (B.obj a))) :
    Function.Bijective (algebraMap K (families B)) := by
  have hmap {a b : SimplexCategory} (θ : a ⟶ b) : Function.Bijective (B.map θ).hom.toRingHom := by
    have h : (B.map θ).hom.toRingHom ∘ algebraMap K (B.obj a) = algebraMap K (B.obj b) :=
      funext fun c => (B.map θ).hom.commutes c
    exact (Function.Bijective.of_comp_iff _ (hB a)).1 (h ▸ hB b)
  constructor
  · intro c c' h
    refine (hB ⦋0⦌).1 (algebraMap_injective (m := 0) ?_)
    exact congrArg (fun x : families B => x.1 ⦋0⦌) h
  · intro x
    obtain ⟨r, hr⟩ := exists_eq_algebraMap (x.1 ⦋0⦌)
    obtain ⟨c, rfl⟩ := (hB ⦋0⦌).2 r
    refine ⟨c, Subtype.ext (funext fun a => ?_)⟩
    let θ : a ⟶ ⦋0⦌ := SimplexCategory.isTerminalZero.from a
    refine mapCoeff_injective (hmap θ) ?_
    rw [← families_compatible x θ, hr, AlgHom.commutes]
    change mapCoeff _ (algebraMap (B.obj a) _ (algebraMap K (B.obj a) c)) = _
    rw [mapCoeff_algebraMap']
    exact congrArg _ ((B.map θ).hom.commutes c)

/-- If the cosimplicial algebra vanishes in degree zero, then the algebra of forms is zero. -/
theorem subsingleton_families [Subsingleton (B.obj ⦋0⦌)] : Subsingleton (families B) := by
  refine subsingleton_of_zero_eq_one (Subtype.ext (funext fun a => ?_))
  let θ : ⦋0⦌ ⟶ a := SimplexCategory.const ⦋0⦌ a 0
  have h : (1 : B.obj a) = 0 := by
    rw [← map_one (B.map θ).hom, Subsingleton.elim (1 : B.obj ⦋0⦌) 0, map_zero]
  change (0 : PolynomialForm (B.obj a) a.len) = 1
  rw [← map_one (algebraMap (B.obj a) (PolynomialForm (B.obj a) a.len)), h, map_zero]

/-- The cosimplicial algebra of functions on the simplices of a simplicial set. -/
def functions (K : Type u) [CommRing K] :
    SSet.{u}ᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{u} K where
  obj S :=
    { obj := fun a => CommAlgCat.of K (S.unop.obj (op a) → K)
      map := fun θ => CommAlgCat.ofHom (AlgHom.pi fun x => Pi.evalAlgHom _ _ (S.unop.map θ.op x))
      map_id := fun a => by
        ext f x
        change f (S.unop.map (𝟙 _) x) = f x
        rw [CategoryTheory.Functor.map_id]
        rfl
      map_comp := fun θ φ => by
        ext f x
        change f (S.unop.map (φ.op ≫ θ.op) x) = f (S.unop.map θ.op (S.unop.map φ.op x))
        rw [CategoryTheory.Functor.map_comp]
        rfl }
  map f :=
    { app := fun a => CommAlgCat.ofHom (AlgHom.pi fun x => Pi.evalAlgHom _ _ (f.unop.app (op a) x))
      naturality := fun a b θ => by
        ext g x
        exact congrArg g (ConcreteCategory.congr_hom (f.unop.naturality θ.op) x).symm }

end ComplementaryLemmas.PolynomialForms
