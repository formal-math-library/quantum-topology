import Canon.DerivedGeometry.FreeModule
import Canon.Lemmas.InfinityCat.SpacesComponents

/-!
# Components of the values of connective modules over animated algebras

The components of the space that a pair of an animated algebra and a module takes at a pair of a
polynomial algebra and a free module form a functor to sets on the infinity-category of pairs.
So a retraction of pairs gives a retraction of components.  For the discrete pair of an algebra
and a module, and for the free modules over its algebra, these components are computed.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

noncomputable section

namespace DerivedGeometry.animatedModules

variable {k : Type u} [CommRing k]

/-- The components of the value of a simplex of pairs at a pair `P`. -/
def valueComponents (P : PolynomialModuleCat k) :
    animatedModules k ⟶ (nerve (Type u) : SSet.{u + 1}) :=
  ι k ≫ SSet.evalAt _ (opVertex P) ≫ InfinityCat.componentsMap

/-- The components that `componentsMap` gives at a space are those of that space. -/
theorem componentsMap_vertex (v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) :
    (nerveEquiv (InfinityCat.componentsMap.app (op ⦋0⦌) v) : Type u) =
      SSet.π₀ (SSet.simplexSpace v 0) :=
  rfl

/-- The set that `valueComponents` gives at a pair is the set of components of its value. -/
theorem valueComponents_vertex (P : PolynomialModuleCat k) (X : (animatedModules k) _⦋0⦌) :
    (nerveEquiv ((valueComponents P).app _ X) : Type u) =
      SSet.π₀ (spaceAt (SSet.homOfVertex X.1) P) := by
  rw [valueComponents, spaceAt, ← SSet.evalAt_app_eq_homOfVertex_app X.1 (opVertex P),
    ← componentsMap_vertex, NatTrans.comp_app, NatTrans.comp_app]
  rfl

/-- A map to the nerve of the category of sets takes a retraction to an injection. -/
theorem exists_injective_of_map_nerve {S : SSet.{u + 1}} (G : S ⟶ (nerve (Type u) : SSet.{u + 1}))
    {x y : S _⦋0⦌} {i : SSet.Edge x y} {r : SSet.Edge y x}
    (h : SSet.Edge.CompStruct i r (SSet.Edge.id x)) {T U : Type u}
    (hT : (nerveEquiv (G.app _ x) : Type u) = T) (hU : (nerveEquiv (G.app _ y) : Type u) = U) :
    ∃ f : T → U, Function.Injective f := by
  subst hT hU
  have e : nerve.homEquiv (i.map G) ≫ nerve.homEquiv (r.map G) = 𝟙 _ :=
    (nerve.homEquiv_comp (h.map G)).trans
      ((congrArg nerve.homEquiv (SSet.Edge.map_id x G)).trans (nerve.homEquiv_id (G.app _ x)))
  exact ⟨nerve.homEquiv (i.map G),
    Function.LeftInverse.injective (g := nerve.homEquiv (r.map G)) fun a => by
      simpa using ConcreteCategory.congr_hom e a⟩

/-- A retraction of pairs gives an injection of the components of their values. -/
theorem exists_injective_of_compStruct {S : SSet.{u + 1}} (F : S ⟶ animatedModules k)
    {x y : S _⦋0⦌} {i : SSet.Edge x y} {r : SSet.Edge y x}
    (h : SSet.Edge.CompStruct i r (SSet.Edge.id x)) (P : PolynomialModuleCat k) :
    ∃ f : SSet.π₀ (spaceAt (SSet.homOfVertex (F.app _ x).1) P) →
      SSet.π₀ (spaceAt (SSet.homOfVertex (F.app _ y).1) P), Function.Injective f := by
  have h' := h.map F
  rw [SSet.Edge.map_id] at h'
  exact exists_injective_of_map_nerve (valueComponents P) h'
    (valueComponents_vertex P (F.app _ x)) (valueComponents_vertex P (F.app _ y))

/-- The components of a discrete space are its points. -/
def componentsDiscreteEquiv (T : Type u) :
    SSet.π₀ (discreteKanComplex.obj T).obj ≃ T :=
  (InfinityCat.componentsConstantIso.app T).toEquiv

/-- The components of the value at `P` of the discrete pair of `A` and `M`: the maps of algebras
to `A` with as many elements of `M` as the rank. -/
def componentsOfModuleEquiv (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] (P : PolynomialModuleCat k) :
    SSet.π₀ (spaceAt (SSet.homOfVertex (ofModule (k := k) A M).1) P) ≃
      (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M) :=
  (Equiv.cast (congrArg (fun q => SSet.π₀ (spaceAt q P))
    (SSet.homOfVertex_diagramVertex_eq (spacesOfFunctor (modulePointsFunctor (k := k) A M))))).trans
      (componentsDiscreteEquiv _)

/-- The value at `P` of the free module of rank `m` over `B` is the value of `B` at `P` with its
coordinates. -/
theorem spaceAt_free (m : ℕ) (B : (animatedAlgebras k) _⦋0⦌) (P : PolynomialModuleCat k) :
    spaceAt (SSet.homOfVertex (free m B).1) P =
      spaceAt (SSet.homOfVertex B.1) (PolynomialModuleCat.coordinateAlgebra m P) := by
  change spaceAt (SSet.homOfVertex
    (((MonoidalClosed.pre (opIndexMap (PolynomialModuleCat.coordinates k m))).app _).app _ B.1))
      P = _
  rw [SSet.homOfVertex_pre_app_vertex, spaceAt_comp]
  rfl

/-- The components of the value at `P` of a free module over the algebra of the discrete pair of
`A` and `M`: the maps to `A` of the polynomial algebra of `P` with its coordinates. -/
def componentsFreeEquiv (m : ℕ) (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] (P : PolynomialModuleCat k) :
    SSet.π₀ (spaceAt (SSet.homOfVertex (free m ((toAlgebra k).app _
      (ofModule (k := k) A M))).1) P) ≃
        (MvPolynomial (Fin (P.algebra.arity + P.rank * m)) k →ₐ[k] A) × (Fin 0 → M) :=
  (Equiv.cast (congrArg SSet.π₀ (by
    rw [spaceAt_free, homOfVertex_toAlgebra, spaceAt_comp]))).trans
      (componentsOfModuleEquiv A M
        ((PolynomialModuleCat.zeroModule k).obj (PolynomialModuleCat.coordinateAlgebra m P)))

/-- A pair that is a retract of a free module of rank `m` over the algebra of a finite algebra
has finitely many elements, at most `|A| ^ m`. -/
theorem finite_of_retract_free (m : ℕ) (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Finite A]
    (h : ∃ f : SSet.π₀ (spaceAt (SSet.homOfVertex (ofModule (k := k) A M).1) ⟨⟨0⟩, 1⟩) →
      SSet.π₀ (spaceAt (SSet.homOfVertex (free m ((toAlgebra k).app _
        (ofModule (k := k) A M))).1) ⟨⟨0⟩, 1⟩), Function.Injective f) :
    Finite M ∧ Nat.card M ≤ Nat.card A ^ m := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨E₁⟩ : Nonempty (_ ≃ _) := ⟨componentsOfModuleEquiv (k := k) A M ⟨⟨0⟩, 1⟩⟩
  obtain ⟨E₂⟩ : Nonempty (_ ≃ _) := ⟨componentsFreeEquiv (k := k) m A M ⟨⟨0⟩, 1⟩⟩
  let g : M → (Fin (0 + 1 * m) → A) := fun x i =>
    (E₂ (f (E₁.symm (MvPolynomial.aeval Fin.elim0, fun _ => x)))).1 (MvPolynomial.X i)
  have hg : Function.Injective g := fun x y e => by
    have h₁ := E₂.injective (Prod.ext (MvPolynomial.algHom_ext (congrFun e))
      (funext fun i => i.elim0))
    have h₂ := E₁.symm.injective (hf h₁)
    exact congrFun (congrArg Prod.snd h₂) (0 : Fin 1)
  refine ⟨Finite.of_injective g hg, (Nat.card_le_card_of_injective g hg).trans_eq ?_⟩
  simp [Nat.card_fun]

/-- Over a finite algebra with two different elements the free module of rank `n` has no more
components than that of rank `m` only if `n ≤ m`. -/
theorem le_of_retract_free (n m : ℕ) (A M : Type u) [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Finite A] [Nontrivial A]
    (h : ∃ f : SSet.π₀ (spaceAt (SSet.homOfVertex (free n ((toAlgebra k).app _
        (ofModule (k := k) A M))).1) ⟨⟨0⟩, 1⟩) →
      SSet.π₀ (spaceAt (SSet.homOfVertex (free m ((toAlgebra k).app _
        (ofModule (k := k) A M))).1) ⟨⟨0⟩, 1⟩), Function.Injective f) :
    n ≤ m := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨E₁⟩ : Nonempty (_ ≃ _) := ⟨componentsFreeEquiv (k := k) n A M ⟨⟨0⟩, 1⟩⟩
  obtain ⟨E₂⟩ : Nonempty (_ ≃ _) := ⟨componentsFreeEquiv (k := k) m A M ⟨⟨0⟩, 1⟩⟩
  let g : (Fin (0 + 1 * n) → A) → (Fin (0 + 1 * m) → A) := fun x i =>
    (E₂ (f (E₁.symm (MvPolynomial.aeval x, Fin.elim0)))).1 (MvPolynomial.X i)
  have hg : Function.Injective g := fun x y e => by
    have h₁ := E₂.injective (Prod.ext (MvPolynomial.algHom_ext (congrFun e))
      (funext fun i => i.elim0))
    have h₂ := congrArg Prod.fst (E₁.symm.injective (hf h₁))
    exact funext fun i => by simpa using AlgHom.congr_fun h₂ (MvPolynomial.X i)
  have hc := Nat.card_le_card_of_injective g hg
  simp only [Nat.card_fun, Nat.card_fin, zero_add, one_mul] at hc
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 hc

/-- A discrete functor takes an object to a point exactly when it takes it to a one-point set. -/
theorem takesToPoint_spacesOfFunctor_iff {C : Type} [Category.{u} C] (G : Cᵒᵖ ⥤ Type u) (a : C) :
    TakesToPoint (spacesOfFunctor (G ⋙ discreteKanComplex)) a ↔
      Nonempty (G.obj (op a)) ∧ Subsingleton (G.obj (op a)) := by
  constructor
  · rintro ⟨g, ⟨H⟩, -⟩
    have h : ∀ b : G.obj (op a),
        (show G.obj (op a) from g.app (op ⦋0⦌) PUnit.unit) = b := fun b => by
      have := SSet.vertex_comp_eq_of_homotopy_const
        (X := (Functor.const SimplexCategoryᵒᵖ).obj (G.obj (op a))) (T := G.obj (op a))
        ((SSet.yonedaEquiv (n := ⦋0⦌)).symm b) H
      exact congrArg (fun v => (show G.obj (op a) from SSet.yonedaEquiv v)) this
    exact ⟨⟨g.app (op ⦋0⦌) PUnit.unit⟩, ⟨fun x y => (h x).symm.trans (h y)⟩⟩
  · rintro ⟨⟨x₀⟩, hs⟩
    have : IsIso (toUnit (spaceAt (spacesOfFunctor (G ⋙ discreteKanComplex)) a)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact ⟨fun x y _ => hs.elim x y, fun x => ⟨x₀, Subsingleton.elim (α := PUnit) _ _⟩⟩
    exact @isHomotopyEquivalence_of_isIso _ _ _ this

end DerivedGeometry.animatedModules

end
