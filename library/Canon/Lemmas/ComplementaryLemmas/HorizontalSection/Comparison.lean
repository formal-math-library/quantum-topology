import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.LinePoint
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.TestScheme

/-!
# Horizontal sections and sections of the factorization space

Let `Spec A` be an affine scheme with a flat connection over the affine line `X`.  The horizontal
sections of `Spec A` are the sections of the factorization space of `Spec A` over the Ran space.

## Main results

* `ComplementaryLemmas.ArcPoint.sectionOf`, `ComplementaryLemmas.ArcPoint.exists_horizontal`
* `ComplementaryLemmas.ArcPoint.exists_injective_horizontal`
-/

universe u

open CategoryTheory Opposite Polynomial AlgebraicGeometry AlgebraicGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.ArcPoint

open HorizontalSection

variable {k : Type u} [CommRing k]

section Global

variable {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra R A]
  {nabla : Derivation k R R → A → A} (f : A →ₐ[R] R) (hf : ∀ θ a, f (nabla θ a) = θ (f a))
  {S S' : (AffineOver (Spec (CommRingCat.of k)))ᵒᵖ}

/-- The restriction of a horizontal section of the scheme to a point of the Ran space. -/
def ofHorizontal (x : (ran (structureMap k R)).obj S) : ArcPoint nabla S :=
  ⟨x, HorizontalSection.ofHorizontal (graphIdeal x) f hf⟩

/-- These restrictions are compatible with pullback. -/
theorem map_ofHorizontal (g : S ⟶ S') (x : (ran (structureMap k R)).obj S) :
    (ofHorizontal f hf x).map g = ofHorizontal f hf ((ran (structureMap k R)).map g x) := by
  unfold ArcPoint.map ofHorizontal
  exact congrArg _ (HorizontalSection.map_ofHorizontal f hf _ (graphIdeal_le_comap g x))

variable [Algebra k A] [IsScalarTower k R A] (c : FlatConnection k R A)
  (hf : ∀ θ a, f (c θ a) = θ (f a))

/-- A horizontal section of the scheme gives a section of the factorization space. -/
def sectionOf : ran (structureMap k R) ⟶ c.fact.space where
  app _ := TypeCat.ofHom (ofHorizontal f hf)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x => (map_ofHorizontal f hf g x).symm

/-- It is a section over the Ran space. -/
theorem sectionOf_comp_toRan : sectionOf f c hf ≫ c.fact.toRan = 𝟙 _ := rfl

end Global

variable {A A' : Type u} [CommRing A] [Algebra k[X] A] [Algebra k A] [IsScalarTower k k[X] A]
  [CommRing A'] [Algebra k[X] A'] [Algebra k A'] [IsScalarTower k k[X] A']

/-- **Every section of the factorization space over the Ran space of the line** comes from a
horizontal section of the scheme, on points of the line. -/
theorem exists_horizontal [Algebra ℚ k] (c : FlatConnection k k[X] A)
    (s : ran (structureMap k k[X]) ⟶ c.fact.space)
    (hs : ∀ S x, c.fact.toRan.app S (s.app S x) = x) :
    ∃ f : A →ₐ[k[X]] k[X], (∀ θ a, f (c θ a) = θ (f a)) ∧
      ∀ (S : AffineOver (Spec (CommRingCat.of k))) (b : functionsOn S) (a : A),
        ArcPoint.value (s.app (op S) (ranLinePoint b)) b (hs _ _) a = aeval b (f a) := by
  let v {S : AffineOver (Spec (CommRingCat.of k))} (b : functionsOn S) : A →+* functionsOn S :=
    ArcPoint.value (s.app (op S) (ranLinePoint b)) b (hs _ _)
  have hv {S S' : AffineOver (Spec (CommRingCat.of k))} (g : S' ⟶ S) (b : functionsOn S) (a : A) :
      v (functionsMap g b) a = functionsMap g (v b a) := by
    have e : s.app (op S') (ranLinePoint (functionsMap g b)) =
        ArcPoint.map g.op (s.app (op S) (ranLinePoint b)) :=
      (congrArg (s.app (op S')) (map_ranLinePoint g b).symm).trans
        (NatTrans.naturality_apply s g.op _)
    have h : (ArcPoint.map g.op (s.app (op S) (ranLinePoint b))).1 =
        ranLinePoint (functionsMap g b) :=
      (congrArg Sigma.fst e.symm).trans (hs _ _)
    exact (RingHom.congr_fun (ArcPoint.value_congr e (hs _ _) h) a).trans
      (ArcPoint.value_map _ g b _ h a)
  let x₀ := testFun k k[X] X
  have hx₀ (p : k[X]) : aeval x₀ p = testFun k k[X] p := by
    rw [aeval_algHom_apply, aeval_X_left_apply]
  let e := AlgEquiv.ofBijective (testFun k k[X]) (bijective_testFun _ _)
  let f : A →ₐ[k[X]] k[X] :=
    { (e.symm : functionsOn (testSpec k k[X]) →+* k[X]).comp (v x₀) with
      commutes' p := by
        change e.symm (v x₀ (algebraMap k[X] A p)) = p
        rw [AlgEquiv.symm_apply_eq]
        exact (HorizontalSection.value_algebraMap _ _ p).trans (hx₀ p) }
  have hf (a : A) : v x₀ a = aeval x₀ (f a) := by
    rw [hx₀]
    exact (e.apply_symm_apply _).symm
  have hvf {S : AffineOver (Spec (CommRingCat.of k))} (b : functionsOn S) (a : A) :
      v b a = aeval b (f a) := by
    obtain ⟨g, rfl⟩ := exists_functionsMap_eq b
    exact (hv g x₀ a).trans ((congrArg _ (hf a)).trans
      (aeval_algHom_apply (functionsMap g) x₀ (f a)).symm)
  refine ⟨f, fun θ a => ?_, fun S b a => hvf b a⟩
  suffices h : f (c derivative' a) = derivative (f a) by
    rw [connection_apply, map_smul, h, derivation_apply θ (f a), smul_eq_mul]
  let ι := testFun k (DualNumber k[X])
  let b := ι (TrivSqZeroExt.inl X)
  have hε : (ι DualNumber.eps) ^ 2 = 0 := by
    rw [← map_pow, sq, DualNumber.eps_mul_eps, map_zero]
  have hb (p : k[X]) : aeval b p = ι (TrivSqZeroExt.inl p) := by
    rw [aeval_algHom_apply]
    exact congrArg ι (AlgHom.congr_fun (φ₂ := TrivSqZeroExt.inlAlgHom k k[X] k[X])
      (Polynomial.algHom_ext (by simp)) p)
  have hr := ranLinePoint_add (b := b) ⟨2, hε⟩
  have h₁ : v (b + ι DualNumber.eps) a = v b a + ι DualNumber.eps * v b (c derivative' a) :=
    (RingHom.congr_fun (ArcPoint.value_congr (congrArg (s.app _) hr) (hs _ _)
      ((hs _ _).trans hr.symm)) a).trans (HorizontalSection.value_add _ hε _ _ a)
  rw [hvf, hvf, hvf, aeval_add_of_sq_eq_zero _ _ _ hε, add_right_inj, hb, hb, ← map_mul,
    ← map_mul] at h₁
  have h₂ := congrArg TrivSqZeroExt.snd ((bijective_testFun _ _).1 h₁)
  simpa using h₂.symm

/-- An injective map of factorization spaces over the Ran space of the line gives an injective map
of the sets of horizontal sections. -/
theorem exists_injective_horizontal [Algebra ℚ k] (c : FlatConnection k k[X] A)
    (c' : FlatConnection k k[X] A') (e : c.fact.space ⟶ c'.fact.space)
    (he : e ≫ c'.fact.toRan = c.fact.toRan) (hi : ∀ S, Function.Injective (e.app S)) :
    ∃ F : {f : A →ₐ[k[X]] k[X] // ∀ θ a, f (c θ a) = θ (f a)} →
      {f : A' →ₐ[k[X]] k[X] // ∀ θ a, f (c' θ a) = θ (f a)}, Function.Injective F := by
  have hs (f : {f : A →ₐ[k[X]] k[X] // ∀ θ a, f (c θ a) = θ (f a)}) (S) (x) :
      c'.fact.toRan.app S ((sectionOf f.1 c f.2 ≫ e).app S x) = x := by
    have h : (sectionOf f.1 c f.2 ≫ e) ≫ c'.fact.toRan = 𝟙 _ := by
      rw [Category.assoc, he, sectionOf_comp_toRan]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h S) x
  have hF (f : {f : A →ₐ[k[X]] k[X] // ∀ θ a, f (c θ a) = θ (f a)}) :=
    exists_horizontal c' (sectionOf f.1 c f.2 ≫ e) (hs f)
  refine ⟨fun f => ⟨(hF f).choose, (hF f).choose_spec.1⟩,
    fun f f' h => Subtype.ext (AlgHom.ext fun a => ?_)⟩
  have h' : (hF f).choose = (hF f').choose := congrArg Subtype.val h
  let x₀ := testFun k k[X] X
  have e₁ : (sectionOf f.1 c f.2 ≫ e).app _ (ranLinePoint x₀) =
      (sectionOf f'.1 c f'.2 ≫ e).app _ (ranLinePoint x₀) :=
    eq_of_value_eq c' (hs f _ _) (hs f' _ _) fun a => by
      rw [(hF f).choose_spec.2, (hF f').choose_spec.2, h']
  have e₂ : ArcPoint.ofHorizontal f.1 f.2 (ranLinePoint x₀) =
      ArcPoint.ofHorizontal f'.1 f'.2 (ranLinePoint x₀) := hi _ e₁
  have e₃ := RingHom.congr_fun (ArcPoint.value_congr e₂ (b := x₀) rfl rfl) a
  have e₄ (f : {f : A →ₐ[k[X]] k[X] // ∀ θ a, f (c θ a) = θ (f a)}) :
      ArcPoint.value (ArcPoint.ofHorizontal f.1 f.2 (ranLinePoint x₀)) x₀ rfl a =
        testFun k k[X] (f.1 a) := by
    refine (HorizontalSection.ofHorizontal_value f.1 f.2 _ a).trans ?_
    rw [aeval_algHom_apply, aeval_X_left_apply]
  exact (bijective_testFun k k[X]).1 ((e₄ f).symm.trans (e₃.trans (e₄ f')))

end ComplementaryLemmas.ArcPoint
