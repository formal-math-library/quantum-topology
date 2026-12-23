/-
Tests for Segal's axioms for a functorial quantum field theory.
-/
import Canon.Bordism.SegalFieldTheory
import Canon.Bordism.TQFT.Sanity
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.SelfGluing
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.Bending

/-!
# Tests for `Canon.Bordism.SegalFieldTheory`

The self-gluing of a class of bordisms is its partial trace for the exact pairing of a manifold
with its reverse in the bordism category; it is natural in the two free ends; the self-gluing of
the cylinder over `S` is the closed manifold made of the two bent cylinders; and a topological
quantum field theory sends a self-gluing to the partial trace of linear maps.

The theories are the topological quantum field theories with values in vector spaces: each of them
satisfies Segal's axioms, with the reversal given by the bent cylinder, and the reversal is unique.
Examples: the trivial theory, in which every space
is the field of scalars and every map the identity, over the complex numbers in dimension two;
the colouring theory, whose space on a point has the dimension of the number of colours, and in
which the self-gluing of the cylinder over the point is the multiplication by `2` for two
colours.

Properties of a theory: the space of the empty manifold has dimension one; the space of a
disjoint union has the product of the dimensions; every space is finite dimensional; the linear
map of a cylinder is the identity, that of a gluing the composite, and diffeomorphic bordisms
have the same linear map; the spaces of a manifold and of its reverse have the same dimension;
the self-gluing of the identity of `M ⊔ S` is sent to the multiplication by the dimension of the
space of `S`, and the self-gluing of the exchange of two copies of `S` to the identity.  A
constant functor at a space of dimension two underlies no theory.

Naturality: orientation-preserving diffeomorphisms act on the spaces of states by isomorphisms,
compatibly with composition and with the reversal, and a diffeomorphism of bordisms intertwines
their linear maps with the actions of its restrictions to the ends.
-/

namespace BordismB.SegalFieldTheorySanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorProduct
open ClosedOrientedManifold TQFTSanity SegalFieldTheory

universe u

variable {m : ℕ}

/-! ### The self-gluing -/

/-- The self-gluing is the partial trace in the bordism category, formed with the coevaluation
and the evaluation of the exact pairing of `S` with `S.reverse`. -/
theorem selfGluing_eq {M N S : ClosedOrientedManifold m} (W : M ⊗ S ⟶ N ⊗ S) :
    selfGluing W = (ρ_ M).inv ≫ M ◁ η_ S S.reverse ≫ (α_ M S S.reverse).inv ≫ W ▷ S.reverse ≫
      (α_ N S S.reverse).hom ≫ N ◁ ((β_ S S.reverse).hom ≫ ε_ S S.reverse) ≫ (ρ_ N).hom :=
  rfl

/-- The self-gluing is natural in the incoming free end: a bordism glued to the incoming end
`M` before the self-gluing can be glued after it. -/
theorem selfGluing_whiskerRight_comp {M M' N S : ClosedOrientedManifold m} (f : M' ⟶ M)
    (W : M ⊗ S ⟶ N ⊗ S) : selfGluing (f ▷ S ≫ W) = f ≫ selfGluing W := by
  simp only [selfGluing, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- The self-gluing is natural in the outgoing free end. -/
theorem selfGluing_comp_whiskerRight {M N N' S : ClosedOrientedManifold m} (W : M ⊗ S ⟶ N ⊗ S)
    (g : N ⟶ N') : selfGluing (W ≫ g ▷ S) = selfGluing W ≫ g := by
  simp only [selfGluing, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The self-gluing of the cylinder over `S`, beside the empty manifold, is the closed manifold
made of the two bent cylinders over `S`, joined through the exchange of `S` and `S.reverse`: the
product of `S` with a circle. -/
theorem selfGluing_id_unit (S : ClosedOrientedManifold m) :
    selfGluing (𝟙 (𝟙_ (ClosedOrientedManifold m) ⊗ S)) =
      η_ S S.reverse ≫ (β_ S S.reverse).hom ≫ ε_ S S.reverse := by
  simp only [selfGluing_eq, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    id_whiskerLeft, Category.assoc, unitors_equal, unitors_inv_equal, Iso.inv_hom_id,
    Category.comp_id]

/-! ### Topological theories satisfy the axioms -/

section Theories

variable {k : Type u} [Field k]

/-- A topological quantum field theory with values in vector spaces sends the self-gluing of a
class of bordisms to the partial trace of its linear map. -/
theorem map_selfGluing_apply (Z : TQFT m (ModuleCat.{u} k)) {M N S : ClosedOrientedManifold m}
    (W : M ⊗ S ⟶ N ⊗ S) {n : ℕ} (e : Module.Basis (Fin n) k (Z.obj S)) (v : Z.obj M) :
    (Z.map (selfGluing W)).hom v =
      ∑ i, TensorProduct.rid k (Z.obj N)
        (LinearMap.lTensor (Z.obj N) (e.coord i)
          ((δ Z.toFunctor N S).hom ((Z.map W).hom ((μ Z.toFunctor M S).hom (v ⊗ₜ[k] e i))))) :=
  TQFT.map_partialTrace_apply Z W e v

/-- A topological quantum field theory with values in vector spaces as a field theory in the
sense of Segal's axioms: the reversal is the perfect pairing which is the value of the theory on
the bent cylinder, and the self-gluing law holds because a symmetric monoidal functor preserves
partial traces. -/
noncomputable def ofTQFT (Z : TQFT m (ModuleCat.{u} k)) : SegalFieldTheory m k where
  toTQFT := Z
  reversal M :=
    letI := TQFT.exactPairingObj Z M
    (ModuleCat.exactPairingDualEquiv (Z.obj M) (Z.obj M.reverse)).toModuleIso
  map_bendOut_cylinder M x v := by
    have h : η Z.toFunctor ≫ ε Z.toFunctor = 𝟙 _ := Functor.Monoidal.η_ε Z.toFunctor
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) _).symm
  map_selfGluing W _ e v := TQFT.map_partialTrace_apply Z W e v

/-- Every topological quantum field theory with values in vector spaces underlies a field
theory in the sense of Segal's axioms. -/
theorem exists_toTQFT_eq (Z : TQFT m (ModuleCat.{u} k)) :
    ∃ S : SegalFieldTheory m k, S.toTQFT = Z :=
  ⟨ofTQFT Z, rfl⟩

/-- Reversal: the identification with the dual is the value of the theory on the bent cylinder, read
as a scalar. -/
theorem reversal_hom_apply (S : SegalFieldTheory m k) (M : ClosedOrientedManifold m)
    (x : S.obj M.reverse) (v : S.obj M) :
    (S.reversal M).hom.hom x v = (η S.toFunctor).hom
      ((S.map (Hom.mk (cylinder M).bendOut : M.reverse.sum M ⟶ empty m)).hom
        ((μ S.toFunctor M.reverse M).hom (x ⊗ₜ[k] v))) := by
  have h : ε S.toFunctor ≫ η S.toFunctor = 𝟙 _ := Functor.Monoidal.ε_η S.toFunctor
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) _).symm.trans
    (congrArg (η S.toFunctor).hom (S.map_bendOut_cylinder M x v).symm)

/-- The reversal is unique: a field theory is determined by its topological quantum field theory. -/
theorem toTQFT_injective :
    Function.Injective (toTQFT : SegalFieldTheory m k → TQFT m (ModuleCat.{u} k)) := by
  intro S S' h
  have key := reversal_hom_apply S
  have key' := reversal_hom_apply S'
  obtain ⟨Z, r, hr, g⟩ := S
  obtain ⟨Z', r', hr', g'⟩ := S'
  obtain rfl : Z = Z' := h
  obtain rfl : r = r' := funext fun M => Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.ext fun v => (key M x v).trans (key' M x v).symm))
  rfl

/-- The field theories in the sense of Segal's axioms are the topological quantum field theories:
the reversal is no further datum, and the self-gluing law no further condition. -/
noncomputable def equivTQFT : SegalFieldTheory m k ≃ TQFT m (ModuleCat.{u} k) where
  toFun S := S.toTQFT
  invFun := ofTQFT
  left_inv _ := toTQFT_injective rfl
  right_inv _ := rfl

end Theories

/-! ### Examples -/

section Examples

/-- The trivial theory: every space of states is the field of scalars and every linear map is
the identity. -/
noncomputable def trivialTheory (m : ℕ) (k : Type u) [Field k] : SegalFieldTheory m k :=
  ofTQFT (trivial m (ModuleCat.{u} k))

/-- The source's example, the trivial theory of dimension two over the complex numbers: the
space of every closed oriented curve is the complex numbers. -/
theorem trivialTheory_obj (M : ClosedOrientedManifold 1) :
    (trivialTheory 1 ℂ).obj M = ModuleCat.of ℂ ℂ :=
  rfl

/-- In the trivial theory of dimension two over the complex numbers the linear map of every
class of oriented surfaces is the identity of the complex numbers. -/
theorem trivialTheory_map {M N : ClosedOrientedManifold 1} (f : M ⟶ N) :
    (trivialTheory 1 ℂ).map f = 𝟙 (ModuleCat.of ℂ ℂ) :=
  rfl

/-- The colouring theory satisfies Segal's axioms, and it is not trivial: with two colours over
the complex numbers its space of states on the point has dimension two. -/
theorem exists_finrank_obj_point_eq_two :
    ∃ S : SegalFieldTheory 0 ℂ, Module.finrank ℂ (S.obj point) = 2 :=
  ⟨ofTQFT (colouringTQFT ℂ (Fin 2) 0),
    (finrank_colouringTQFT_obj_point ℂ (Fin 2)).trans (Nat.card_fin 2)⟩

/-- The colouring theory with two colours over the rationals underlies a field theory in the
sense of Segal's axioms. -/
theorem exists_toTQFT_eq_colouringTQFT :
    ∃ S : SegalFieldTheory 0 ℚ, S.toTQFT = colouringTQFT ℚ (Fin 2) 0 :=
  exists_toTQFT_eq _

end Examples

/-! ### Properties of a theory -/

section Properties

variable {k : Type u} [Field k]

/-- The space of states of the empty manifold has dimension one. -/
theorem finrank_obj_empty (S : SegalFieldTheory m k) :
    Module.finrank k (S.obj (empty m)) = 1 :=
  TQFTSanity.finrank_obj_empty S.toTQFT

/-- Multiplicativity: the space of states of a disjoint union has the product of the
dimensions. -/
theorem finrank_obj_sum (S : SegalFieldTheory m k) (M N : ClosedOrientedManifold m) :
    Module.finrank k (S.obj (M.sum N)) =
      Module.finrank k (S.obj M) * Module.finrank k (S.obj N) :=
  (Functor.Monoidal.μIso S.toFunctor M N).symm.toLinearEquiv.finrank_eq.trans
    (Module.finrank_tensorProduct (R := k) (S := k) (M := S.obj M) (M' := S.obj N))

/-- Functoriality: the linear map of the cylinder is the identity. -/
theorem map_mk_cylinder (S : SegalFieldTheory m k) (M : ClosedOrientedManifold m) :
    S.map (Hom.mk (cylinder M) : M ⟶ M) = 𝟙 (S.obj M) :=
  S.map_id M

/-- Functoriality: the linear map of a gluing of two bordisms is the composite of their linear
maps. -/
theorem map_mk_eq_of_isGluing (S : SegalFieldTheory m k) {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    S.map (Hom.mk X : M ⟶ P) = S.map (Hom.mk W₁ : M ⟶ N) ≫ S.map (Hom.mk W₂ : N ⟶ P) :=
  TQFTSanity.map_mk_eq_of_isGluing S.toTQFT h

/-- Naturality: bordisms which are diffeomorphic by an orientation-preserving diffeomorphism
respecting the two ends have the same linear map. -/
theorem map_mk_eq_of_equiv (S : SegalFieldTheory m k) {M N : ClosedOrientedManifold m}
    {W W' : BordismB M N} (h : W.Equiv W') :
    S.map (Hom.mk W : M ⟶ N) = S.map (Hom.mk W' : M ⟶ N) :=
  TQFTSanity.map_mk_eq_of_equiv S.toTQFT h

/-- Reversal: the spaces of states of a manifold and of the manifold with the opposite
orientation have the same dimension. -/
theorem finrank_obj_reverse (S : SegalFieldTheory m k) (M : ClosedOrientedManifold m) :
    Module.finrank k (S.obj M.reverse) = Module.finrank k (S.obj M) := by
  have := TQFT.finite_obj S.toTQFT M
  exact (S.reversal M).toLinearEquiv.finrank_eq.trans Subspace.dual_finrank_eq

/-- Self-gluing: the self-gluing of the identity of `M ⊔ S₀`, the cylinder over `M` beside the
product of `S₀` with a circle, is sent to the multiplication by the dimension of the space of
states of `S₀`. -/
theorem map_selfGluing_id (S : SegalFieldTheory m k) (M S₀ : ClosedOrientedManifold m)
    (v : S.obj M) :
    (S.map (selfGluing (𝟙 (M ⊗ S₀)))).hom v = (Module.finrank k (S.obj S₀) : k) • v := by
  have := TQFT.finite_obj S.toTQFT S₀
  rw [S.map_selfGluing (𝟙 (M ⊗ S₀)) (Module.finBasis k (S.obj S₀)) v]
  have h : ∀ x : S.obj M ⊗[k] S.obj S₀, (inv (μ S.toFunctor M S₀)).hom
      ((S.map (𝟙 (M ⊗ S₀))).hom ((μ S.toFunctor M S₀).hom x)) = x := fun x => by
    rw [S.map_id]
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (IsIso.hom_inv_id (μ S.toFunctor M S₀))) x
  simp only [h, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- Self-gluing: the self-gluing of the exchange of two copies of a manifold, two crossed
cylinders whose second ends are joined, is sent to the identity, as the cylinder is. -/
theorem map_selfGluing_braiding (S : SegalFieldTheory m k) (X : ClosedOrientedManifold m) :
    S.map (selfGluing (β_ X X).hom) = 𝟙 (S.obj X) := by
  have := TQFT.finite_obj S.toTQFT X
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  rw [S.map_selfGluing (β_ X X).hom (Module.finBasis k (S.obj X)) v]
  have h : ∀ x y : S.obj X, (inv (μ S.toFunctor X X)).hom
      ((S.map (β_ X X).hom).hom ((μ S.toFunctor X X).hom (x ⊗ₜ[k] y))) = y ⊗ₜ[k] x := fun x y => by
    have hb : μ S.toFunctor X X ≫ S.map (β_ X X).hom ≫ δ S.toFunctor X X =
        (β_ (S.obj X) (S.obj X)).hom := by
      rw [Functor.map_braiding]
      simp
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hb) (x ⊗ₜ[k] y)
  simp only [h, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply]
  exact (Module.finBasis k (S.obj X)).sum_repr v

/-- A value of the self-gluing law: in the colouring theory with two colours, the self-gluing
of the cylinder over the point beside the cylinder over `M` is sent to the multiplication by
`2`, the dimension of the space of states of the point. -/
theorem map_selfGluing_id_colouringTQFT (M : ClosedOrientedManifold 0)
    (v : (colouringTQFT ℚ (Fin 2) 0).obj M) :
    ((ofTQFT (colouringTQFT ℚ (Fin 2) 0)).map (selfGluing (𝟙 (M ⊗ point)))).hom v =
      (2 : ℚ) • v := by
  have h := map_selfGluing_id (ofTQFT (colouringTQFT ℚ (Fin 2) 0)) M point v
  have h2 : Module.finrank ℚ ((ofTQFT (colouringTQFT ℚ (Fin 2) 0)).obj point) = 2 :=
    (finrank_colouringTQFT_obj_point ℚ (Fin 2)).trans (Nat.card_fin 2)
  rw [h2] at h
  exact_mod_cast h

/-- Every space of states is finite dimensional, so it has a finite basis. -/
theorem finite_obj (S : SegalFieldTheory m k) (M : ClosedOrientedManifold m) :
    Module.Finite k (S.obj M) :=
  TQFT.finite_obj S.toTQFT M

/-- A functor which is not a theory: the constant functor at a space of dimension two underlies
no field theory, since the space of the empty manifold is the field of scalars. -/
theorem toFunctor_ne_const (S : SegalFieldTheory m k) :
    S.toFunctor ≠ (Functor.const (ClosedOrientedManifold m)).obj (ModuleCat.of k (Fin 2 → k)) := by
  intro h
  have h1 := finrank_obj_empty S
  have h2 : Module.finrank k (S.obj (empty m)) = Module.finrank k (Fin 2 → k) := by
    rw [show S.obj (empty m) = S.toFunctor.obj (empty m) from rfl, h]
    rfl
  rw [h2, Module.finrank_fin_fun] at h1
  exact absurd h1 (by decide)

end Properties

/-! ### Naturality under diffeomorphisms -/

section Naturality

open scoped Manifold ContDiff

variable {k : Type u} [Field k]

/-- Naturality: the class attached to a composite of orientation-preserving diffeomorphisms
acts by the composite of their actions. -/
theorem map_ofDiffeo_trans (S : SegalFieldTheory m k) {M N P : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hg : N.orientation.Preserves P.orientation g) :
    S.map (Hom.ofDiffeo (f.trans g) (preserves_trans hf hg) : M ⟶ P) =
      CategoryStruct.comp (S.map (Hom.ofDiffeo f hf : M ⟶ N))
        (S.map (Hom.ofDiffeo g hg : N ⟶ P)) := by
  rw [← S.map_comp]
  exact congrArg S.map (Hom.ofDiffeo_comp_ofDiffeo f hf g hg).symm

/-- Naturality: an orientation-preserving diffeomorphism acts on the spaces of states by an
isomorphism. -/
theorem isIso_map_ofDiffeo (S : SegalFieldTheory m k) {M N : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f) :
    IsIso (S.map (Hom.ofDiffeo f hf : M ⟶ N)) :=
  TQFTSanity.isIso_map_ofDiffeo S.toTQFT f hf

/-- Naturality: an orientation-preserving diffeomorphism `F` between two bordisms which carries
the collars of the ends of the first to those of the second, through diffeomorphisms `φ₁` and
`φ₂` of the ends, intertwines the two linear maps with the actions of `φ₁` and `φ₂`. -/
theorem map_ofDiffeo_comp_map_mk (S : SegalFieldTheory m k)
    {M₁ M₂ N₁ N₂ : ClosedOrientedManifold m} {W : BordismB M₁ M₂} {W' : BordismB N₁ N₂}
    (φ₁ : M₁.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N₁.carrier) (h₁ : M₁.orientation.Preserves N₁.orientation φ₁)
    (φ₂ : M₂.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N₂.carrier) (h₂ : M₂.orientation.Preserves N₂.orientation φ₂)
    (F : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hF : W.orientation.Preserves W'.orientation F)
    (hin : ∀ p : EuclideanHalfSpace 1 × M₁.carrier,
      F (W.inCollar p) = W'.inCollar (p.1, φ₁ p.2))
    (hout : ∀ p : EuclideanHalfSpace 1 × M₂.carrier,
      F (W.outCollar p) = W'.outCollar (p.1, φ₂ p.2)) :
    CategoryStruct.comp (S.map (Hom.ofDiffeo φ₁ h₁ : M₁ ⟶ N₁)) (S.map (Hom.mk W' : N₁ ⟶ N₂)) =
      CategoryStruct.comp (S.map (Hom.mk W : M₁ ⟶ M₂))
        (S.map (Hom.ofDiffeo φ₂ h₂ : M₂ ⟶ N₂)) := by
  rw [← S.map_comp, ← S.map_comp]
  refine congrArg S.map (Hom.mk_comp_ofDiffeo_eq (W := W) (W' := W') (hf := h₁) (hg := h₂)
    ⟨F, hF, ⟨1, one_pos, fun p _ => hin p⟩, ⟨1, one_pos, fun p _ => ?_⟩⟩).symm
  refine (hout (p.1, φ₂.symm p.2)).trans ?_
  rw [Diffeomorph.apply_symm_apply]
  rfl

/-- The bent cylinder is natural: preceded by an orientation-preserving diffeomorphism on both of
its ends, the bent cylinder over the target is the bent cylinder over the source. -/
theorem ofDiffeo_tensorHom_ofDiffeo_comp_evaluation {M N : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f) :
    ((Hom.ofDiffeo (M := M.reverse) (N := N.reverse) f (preserves_reverse hf) :
        M.reverse ⟶ N.reverse) ⊗ₘ (Hom.ofDiffeo f hf : M ⟶ N)) ≫ ε_ N N.reverse =
      ε_ M M.reverse := by
  obtain ⟨ψ, hψ, hin, hout⟩ := FurtherTheory.Bending.exists_cylinderMap f hf
  refine (congrArg (fun t : Hom (M.reverse.sum M) (N.reverse.sum N) =>
    t.comp (Hom.mk (cylinder N).bendOut)) (Hom.ofDiffeo_tensor_ofDiffeo (M := M.reverse)
      (N := N.reverse) f (preserves_reverse hf) f hf)).trans ?_
  refine (Hom.ofDiffeo_comp_mk _ _ _).trans (Hom.mk_eq_mk ?_).symm
  refine equiv_of_boundary (W := (cylinder M).bendOut) ψ hψ ?_ fun y => isEmptyElim y
  rintro (x | x)
  · exact hout _
  · exact hin _

/-- **Reversal is natural.**  The actions of an orientation-preserving diffeomorphism on the spaces
of two manifolds and on those of the manifolds with the opposite orientations correspond under the
identification with the dual spaces. -/
theorem reversal_map_ofDiffeo (S : SegalFieldTheory m k) {M N : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (x : S.obj M.reverse) (v : S.obj M) :
    (S.reversal N).hom.hom
        ((S.map (Hom.ofDiffeo (M := M.reverse) (N := N.reverse) f (preserves_reverse hf) :
          M.reverse ⟶ N.reverse)).hom x)
        ((S.map (Hom.ofDiffeo f hf : M ⟶ N)).hom v) =
      (S.reversal M).hom.hom x v := by
  rw [reversal_hom_apply, reversal_hom_apply]
  refine congrArg (η S.toFunctor).hom ?_
  have h := μ_natural S.toFunctor (Hom.ofDiffeo (M := M.reverse) (N := N.reverse) f
    (preserves_reverse hf) : M.reverse ⟶ N.reverse) (Hom.ofDiffeo f hf : M ⟶ N)
  refine (congrArg (S.map (ε_ N N.reverse)).hom
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (x ⊗ₜ[k] v))).trans ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((S.map_comp _ _).symm.trans
    (congrArg S.map (ofDiffeo_tensorHom_ofDiffeo_comp_evaluation f hf))))
      ((μ S.toFunctor M.reverse M).hom (x ⊗ₜ[k] v))

end Naturality

end BordismB.SegalFieldTheorySanity
