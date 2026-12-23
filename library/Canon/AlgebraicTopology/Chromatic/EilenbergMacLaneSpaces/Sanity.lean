import Canon.AlgebraicTopology.Chromatic.EilenbergMacLaneSpaces
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

namespace AlgebraicGeometry.Spectral.EilenbergMacLaneSpaces

universe w

open CategoryTheory Simplicial MonoidalCategory InfinityCat ComplementaryLemmas
  ComplementaryLemmas.EilenbergMacLane AlgebraicTopology

section UniversalProperty

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- The maps from a space `X` to `Ω^∞M` are the morphisms from the chains of `X` to `M`, naturally
in `X` and in `M`. This determines `Ω^∞`.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem exists_homEquiv :
    ∃ e : ∀ (X : Kan.{0}) (M : DerivedCategory AddCommGrpCat.{0}),
        (DerivedCategory.Q.obj (chains.obj X.obj) ⟶ M) ≃
          (SSet.hoObj (CoherentNerve.vertexOf X) ⟶ SSet.hoObj (omegaInfinity M)),
      (∀ (X Y : Kan.{0}) (M : DerivedCategory AddCommGrpCat.{0}) (h : X.obj ⟶ Y.obj)
        (φ : DerivedCategory.Q.obj (chains.obj Y.obj) ⟶ M),
        e X M (DerivedCategory.Q.map (chains.map h) ≫ φ) = mapClass h ≫ e Y M φ) ∧
      ∀ (X : Kan.{0}) (M N : DerivedCategory AddCommGrpCat.{0})
        (φ : DerivedCategory.Q.obj (chains.obj X.obj) ⟶ M) (ψ : M ⟶ N),
        e X N (φ ≫ ψ) = e X M φ ≫ omegaInfinityMap ψ :=
  ⟨homEquiv, fun _ _ _ h φ => homEquiv_naturality_left h φ,
    fun _ _ _ φ ψ => homEquiv_naturality_right φ ψ⟩

/-- `π_d(Σ^d HA) = H^{-d}(Σ^d HA) ≅ A`: `A` sits in cohomological degree `-d`.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem homology_eilenbergMacLane (A : AddCommGrpCat.{0}) (d : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor AddCommGrpCat.{0} (-(d : ℤ))).obj
      (DerivedCategory.eilenbergMacLane A d) ≅ A) :=
  ⟨(DerivedCategory.singleFunctorCompHomologyFunctorIso AddCommGrpCat.{0} _).app A⟩

/-- Every `d`-cocycle `u` of a space `X` with values in `A` has a class `X → K(A, d)`, and every map
`X → K(A, d)` is the class of a cocycle.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem exists_cocycle (X : Kan.{0}) (A : AddCommGrpCat.{0}) (d : ℕ)
    (a : SSet.hoObj (CoherentNerve.vertexOf X) ⟶ SSet.hoObj (em A d)) :
    ∃ f : X.obj ⟶ shiftedSpace A d,
      a = mapClass (Y := spaceKan (shifted A d)) f ≫ (shiftedIso A d).inv ∧
        ∀ x : X.obj _⦋d + 1⦌, ∑ i : Fin (d + 2),
          (-1 : ℤ) ^ (i : ℕ) • universalCocycle A d (f.app _ (X.obj.δ i x)) = 0 := by
  have : SSet.Quasicategory SSet.infinityCategoryOfSpaces.{0} :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (a ≫ (shiftedIso A d).hom)
  obtain ⟨f, rfl⟩ := SpacesProduct.exists_edgeOfHom_eq e
  refine ⟨f.hom, ((Iso.eq_comp_inv _).2 he.symm), fun x => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (fun y => (-1 : ℤ) ^ (i : ℕ) •
    universalCocycle A d y) ?_) (sum_universalCocycle (f.hom.app _ x))
  exact SSet.δ_naturality_apply f.hom i x

/-- `K(A, 1)` is connected: any two maps from a point to it are homotopic.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem hom_em_one_eq (X : Kan.{0}) (hX : ∀ n, Subsingleton (X.obj _⦋n⦌)) (A : AddCommGrpCat.{0})
    (a b : SSet.hoObj (CoherentNerve.vertexOf X) ⟶ SSet.hoObj (em A 1)) : a = b := by
  have h (f : X.obj ⟶ shiftedSpace A 1) (hf : ∀ x : X.obj _⦋2⦌, ∑ i : Fin 3,
      (-1 : ℤ) ^ (i : ℕ) • universalCocycle A 1 (f.app _ (X.obj.δ i x)) = 0) (x : X.obj _⦋1⦌) :
      universalCocycle A 1 (f.app _ x) = 0 := by
    have h₁ := hf (X.obj.σ 0 x)
    have h₂ (i : Fin 3) : X.obj.δ i (X.obj.σ 0 x) = x := (hX 1).elim _ _
    simpa [Fin.sum_univ_three, h₂] using h₁
  obtain ⟨f, rfl, hf⟩ := exists_cocycle X A 1 a
  obtain ⟨g, rfl, hg⟩ := exists_cocycle X A 1 b
  rw [hom_ext_universalCocycle fun x => (h f hf x).trans (h g hg x).symm]

end UniversalProperty

section Cup

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}] {A A' B B' D D' : AddCommGrpCat.{0}}

/-- The cup product is the class of the map that pulls the universal cocycle back to the cup
product `(x, y) ↦ β(u(front face of x), v(back face of y))` of the universal cocycles.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem exists_cup_eq (β : A →+ B →+ D) (d e : ℕ) :
    ∃ m : shiftedSpace A d ⊗ shiftedSpace B e ⟶ shiftedSpace D (d + e),
      (∀ z : (shiftedSpace A d ⊗ shiftedSpace B e) _⦋d + e⦌,
        universalCocycle D (d + e) (m.app _ z) =
          β (universalCocycle A d ((shiftedSpace A d).map (frontFace d (d + e)).op z.1))
            (universalCocycle B e ((shiftedSpace B e).map (backFace e (d + e)).op z.2))) ∧
      cup β d e = productFunctor.map (Prod.mkHom (shiftedIso A d).hom (shiftedIso B e).hom) ≫
        prodClass (X := spaceKan (shifted A d)) (Y := spaceKan (shifted B e))
          (Z := spaceKan (shifted D (d + e))) m ≫ (shiftedIso D (d + e)).inv :=
  ⟨cupMap β d e, universalCocycle_cupMap β d e, rfl⟩

/-- The cup product is natural in the target of the pairing.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem cup_compr₂ (β : A →+ B →+ D) (g : D ⟶ D') (d e : ℕ) :
    cup (β.compr₂ g.hom) d e = cup β d e ≫
      omegaInfinityMap ((DerivedCategory.singleFunctor AddCommGrpCat.{0} _).map g) :=
  ComplementaryLemmas.EilenbergMacLane.cup_compr₂ β g d e

/-- The cup product is natural in the two factors.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem cup_compl₂ (β : A →+ B →+ D) (a : A' ⟶ A) (b : B' ⟶ B) (d e : ℕ) :
    cup ((β.comp a.hom).compl₂ b.hom) d e =
      productFunctor.map (Prod.mkHom
        (omegaInfinityMap ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(d : ℤ))).map a))
        (omegaInfinityMap ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(e : ℤ))).map b))) ≫
        cup β d e :=
  ComplementaryLemmas.EilenbergMacLane.cup_compl₂ β a b d e

/-- The cup product determines the pairing.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem cup_injective (β β' : A →+ B →+ D) (d e : ℕ) (h : cup β d e = cup β' d e) : β = β' :=
  ComplementaryLemmas.EilenbergMacLane.cup_injective β β' d e h

end Cup

section CupPairing

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}] (p : ℕ) [Fact p.Prime] (A : AddCommGrpCat.{0})
  {d n : ℕ} (hdn : d ≤ n)

/-- If `A` has a nonzero character, the pairing is not the cup product of the zero pairing.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem cupPairing_ne_cup_zero (χ : A →+ Padic.QuotPadicInt p) (hχ : χ ≠ 0) :
    cupPairing p A hdn ≠ cup 0 d (n - d) ≫ eqToHom (by rw [Nat.add_sub_cancel' hdn]) := by
  intro heq
  have h0 := cup_injective _ _ _ _ ((cancel_mono _).1 heq)
  refine hχ (AddMonoidHom.ext fun a ↦ ?_)
  simpa only [AddMonoidHom.zero_apply, AddMonoidHom.flip_apply, AddMonoidHom.id_apply] using
    DFunLike.congr_fun (DFunLike.congr_fun h0 a) χ

/-- If `χ(a) + χ(a) ≠ 0` for some `a` and character `χ`, the pairing is not the cup product of the
negated pairing `(a, χ) ↦ -χ(a)`.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem cupPairing_ne_cup_neg (χ : A →+ Padic.QuotPadicInt p) (a : A) (ha : χ a + χ a ≠ 0) :
    cupPairing p A hdn ≠ cup (-(AddMonoidHom.id (A →+ Padic.QuotPadicInt p)).flip) d (n - d) ≫
        eqToHom (by rw [Nat.add_sub_cancel' hdn]) := by
  intro heq
  have h0 := cup_injective _ _ _ _ ((cancel_mono _).1 heq)
  have h1 : χ a = -χ a := by
    simpa only [AddMonoidHom.flip_apply, AddMonoidHom.id_apply, AddMonoidHom.neg_apply] using
      DFunLike.congr_fun (DFunLike.congr_fun h0 a) χ
  exact ha (by rw [← neg_add_cancel (χ a), ← h1])

/-- For the trivial group the pairing is the cup product of the zero pairing.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem cupPairing_of_subsingleton [Subsingleton A] :
    cupPairing p A hdn = cup 0 d (n - d) ≫ eqToHom (by rw [Nat.add_sub_cancel' hdn]) := by
  have : (AddMonoidHom.id (A →+ Padic.QuotPadicInt p)).flip = 0 := by
    ext a χ
    simp only [Subsingleton.elim a 0, map_zero, AddMonoidHom.zero_apply]
  rw [cupPairing, this]

/-- `χ ↦ χ ∘ α⁻¹`, the action of an automorphism `α` of `A` on `A* = Hom(A, ℚ_p/ℤ_p)`. -/
noncomputable def dualInv (α : A ≅ A) :
    AddCommGrpCat.of (A →+ Padic.QuotPadicInt p) ⟶ AddCommGrpCat.of (A →+ Padic.QuotPadicInt p) :=
  AddCommGrpCat.ofHom
    { toFun χ := χ.comp α.inv.hom
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The pairing is invariant under `K(α, d) × K(α*⁻¹, n - d)` for every automorphism `α` of `A`,
since `(α a, χ ∘ α⁻¹) ↦ χ(a)`.
Catalogue: ht-con-cup-product-pairing-map-c-k-a-d-x-k-a-n-d-k-qp-zp-n-and-its. -/
theorem productFunctor_map_comp_cupPairing (α : A ≅ A) :
    productFunctor.map (Prod.mkHom
      (omegaInfinityMap ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(d : ℤ))).map α.hom))
      (omegaInfinityMap
        ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-((n - d : ℕ) : ℤ))).map
          (dualInv p A α)))) ≫ cupPairing p A hdn = cupPairing p A hdn := by
  have h : (((AddMonoidHom.id (A →+ Padic.QuotPadicInt p)).flip.comp α.hom.hom).compl₂
      (dualInv p A α).hom) = (AddMonoidHom.id (A →+ Padic.QuotPadicInt p)).flip := by
    ext a χ
    simp only [dualInv, ConcreteCategory.hom_ofHom, AddMonoidHom.compl₂_apply,
      AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.flip_apply, AddMonoidHom.id_apply, Iso.hom_inv_id_apply]
  have h2 := cup_compl₂ (B := AddCommGrpCat.of (A →+ Padic.QuotPadicInt p))
    (D := AddCommGrpCat.of (Padic.QuotPadicInt p))
    (AddMonoidHom.id (A →+ Padic.QuotPadicInt p)).flip α.hom (dualInv p A α) d (n - d)
  rw [h] at h2
  unfold cupPairing
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2.symm)

end CupPairing

end AlgebraicGeometry.Spectral.EilenbergMacLaneSpaces
