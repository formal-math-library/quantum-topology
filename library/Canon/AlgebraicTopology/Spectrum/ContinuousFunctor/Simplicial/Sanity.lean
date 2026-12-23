import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor.Simplicial

universe u

namespace PointedSSet.SimplicialTripleSanity

open CategoryTheory MonoidalCategory

/-- The identity triple on pointed simplicial sets: the identity S∗-functor (enrichment the
identity of each `Map(X, Y)`), `η = 1` and `μ = 1`. -/
def idTriple : PointedSSet.SimplicialTriple.{0} where
  toFunctor := 𝟭 _
  map _ _ := 𝟙 _
  map_zero _ _ h := h
  map_id _ h := h
  map_comp _ _ _ h := h
  η := 𝟙 _
  μ := (Functor.leftUnitor _).hom
  assoc _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl

/-- Triples on simplicial functors have terms: there is a simplicial triple whose monad is the
identity monad on pointed simplicial sets. -/
theorem exists_simplicialTriple_id :
    ∃ T : PointedSSet.SimplicialTriple.{0}, T.toMonad.toFunctor = 𝟭 _ :=
  ⟨idTriple, rfl⟩

/-- The monad of a simplicial triple has the triple's functor, unit and multiplication. -/
theorem simplicialTriple_toMonad_η (T : PointedSSet.SimplicialTriple.{u}) (X : PointedSSet.{u}) :
    T.toMonad.η.app X = T.η.app X ∧ T.toMonad.μ.app X = T.μ.app X :=
  ⟨rfl, rfl⟩

/-- The yoneda map of an `n`-simplex `l` sends the identity `n`-simplex of `Δ[n]` to `l`. -/
theorem yonedaEquiv_symm_app_id {X : SSet.{0}} {n : SimplexCategoryᵒᵖ} (l : X.obj n) :
    (SSet.yonedaEquiv.symm l).app n (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj n.unop))) = l := by
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- The assembly map of the identity S∗-functor is the pairing itself. -/
theorem idTriple_assembly {K L M : PointedSSet.{0}} (φ : PointedSSet.Pairing K L M) :
    (idTriple.assembly φ).toHom = φ.toHom := by
  ext n ⟨x, l⟩
  exact congrArg (fun t => φ.toHom.app n (x, t)) (yonedaEquiv_symm_app_id l)

/-- The multiplication of the identity triple is the pairing itself. -/
theorem idTriple_mul {K L M : PointedSSet.{0}} (φ : PointedSSet.Pairing K L M) :
    (idTriple.mul φ).toHom = φ.toHom := by
  change (idTriple.assembly ((idTriple.assembly φ.swap).swap)).toHom ≫ 𝟙 _ = φ.toHom
  rw [Category.comp_id, idTriple_assembly]
  change (β_ _ _).hom ≫ (idTriple.assembly φ.swap).toHom = φ.toHom
  rw [idTriple_assembly]
  change (β_ _ _).hom ≫ (β_ _ _).hom ≫ φ.toHom = φ.toHom
  rw [SymmetricCategory.symmetry_assoc]

/-- The identity triple on spheres: its multiplication `Sᵖ ∧ Sᵠ → Sᵖ⁺ᵠ` is the multiplication of
the simplicial sphere ring spectrum (Schwede: the identity triple gives the sphere spectrum its
ring structure). -/
theorem idTriple_sphereMul (p q : ℕ) :
    (idTriple.sphereMul p q).toHom =
      SSet.SymmetricRingSpectrum.sphereSpectrum.{0}.μ p q (p + q) rfl :=
  idTriple_mul _

/-- The concatenation `S¹ ∧ S¹ → S²` of the simplicial sphere spectrum as a pairing. -/
noncomputable def spherePairing :
    PointedSSet.Pairing (Under.mk (SSet.SymmetricRingSpectrum.sphereSpectrum.{0}.base 1))
      (Under.mk (SSet.SymmetricRingSpectrum.sphereSpectrum.{0}.base 1))
      (Under.mk (SSet.SymmetricRingSpectrum.sphereSpectrum.{0}.base 2)) :=
  ⟨SSet.SymmetricRingSpectrum.sphereSpectrum.μ 1 1 2 rfl,
    SSet.SymmetricRingSpectrum.sphereSpectrum.μ_base_left 1 1 2 rfl,
    SSet.SymmetricRingSpectrum.sphereSpectrum.μ_base_right 1 1 2 rfl⟩

/-- Evaluation after the adjoint of a pairing is the pairing: `ev(x, φ(−, l)) = φ(x, l)`. -/
theorem mappingEval_slice {K L M : PointedSSet.{0}} (φ : PointedSSet.Pairing K L M) :
    K.right ◁ φ.slice ≫ PointedSSet.mappingEval K M = φ.toHom := by
  ext n ⟨x, l⟩
  exact congrArg (fun t => φ.toHom.app n (x, t)) (yonedaEquiv_symm_app_id l)

/-- Exchanging the factors twice gives the pairing back. -/
theorem swap_swap {K L M : PointedSSet.{0}} (φ : PointedSSet.Pairing K L M) :
    φ.swap.swap.toHom = φ.toHom :=
  SymmetricCategory.symmetry_assoc _ _ _

/-- Postcomposing a pairing with the identity gives the pairing back. -/
theorem postcomp_id {K L M : PointedSSet.{0}} (φ : PointedSSet.Pairing K L M) :
    (φ.postcomp (𝟙 M)).toHom = φ.toHom :=
  Category.comp_id _

end PointedSSet.SimplicialTripleSanity
