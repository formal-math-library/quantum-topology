import Canon.AlgebraicTopology.TQFT.TangleHypothesis.Duals
import Canon.Geometry.Manifold.Instances.CircleFrame
import Canon.Models.FurtherNotions.OrientationSheaf
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Tests for homotopy quotients and oriented manifolds

The homotopy of a homotopy quotient for the trivial action is an involution.  It may be the identity
for the category with one morphism, but not for the representations of the group of order two.

In the category of oriented manifolds, orientations are locally constant and kept by all morphisms:
there is none from the positive point to the negative one.  Euclidean space and the circle carry two
orientations each.  The tensor product is the disjoint union, with the empty manifold as unit.
-/

open Set Topology CategoryTheory Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CategoryTheory.HomotopyQuotientZ2

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Characterisation (cocycle): for the trivial action the homotopy `η` is an involution,
`η_c ∘ η_c = 1`. -/
theorem η_comp_η_of_trivial (H : HomotopyQuotientZ2 (𝟭 C) (Functor.leftUnitor (𝟭 C))) (c : C) :
    H.η.hom.app c ≫ H.η.hom.app c = 𝟙 _ := by
  simpa using H.cocycle c

/-- Characterisation (uniqueness): a monoidal automorphism of `𝟭 Q` trivial on the image of `π` is
the identity. -/
theorem eq_refl_of_app_π (H : HomotopyQuotientZ2 (𝟭 C) (Functor.leftUnitor (𝟭 C)))
    (ψ : 𝟭 H.Q ≅ 𝟭 H.Q) (hψ : NatTrans.IsMonoidal ψ.hom) (h : ∀ c, ψ.hom.app (H.π.obj c) = 𝟙 _) :
    ψ = Iso.refl _ := by
  have : NatTrans.IsMonoidal (Iso.refl (H.π ⋙ 𝟭 H.Q)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (H.π ⋙ 𝟭 H.Q)))
  have : NatTrans.IsMonoidal (Iso.refl (𝟭 H.Q)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 H.Q)))
  obtain ⟨_, -, hu⟩ := H.unique H.Q (𝟭 _) (𝟭 _) (Iso.refl _) fun c => by simp
  exact (hu ψ ⟨hψ, h⟩).trans (hu (Iso.refl _) ⟨inferInstance, fun _ => rfl⟩).symm

end CategoryTheory.HomotopyQuotientZ2

namespace CategoryTheory.HomotopyQuotientZ2

/-- The unit symmetric monoidal category (one object, one morphism). -/
abbrev Pt : Type := Discrete PUnit.{1}

instance : SymmetricCategory Pt where
  __ := (inferInstance : BraidedCategory Pt)
  symmetry _ _ := Subsingleton.elim _ _

/-- Degenerate: the unit symmetric monoidal category with the trivial action is its own homotopy
quotient, `π = 𝟭`, `η = 1` (a monoidal `θ : F ≅ F` on the unit object is forced to be trivial). -/
def unitTrivial : HomotopyQuotientZ2 (𝟭 Pt) (Functor.leftUnitor (𝟭 Pt)) where
  Q := Pt
  π := 𝟭 Pt
  η := (Functor.leftUnitor _).symm
  isMonoidal_η := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  cocycle _ := Subsingleton.elim _ _
  lift D _ _ _ F _ θ _ _ := by
    refine ⟨F, inferInstance, F.leftUnitor, inferInstance, fun c => ?_⟩
    obtain ⟨⟨⟩⟩ := c
    have hu := NatTrans.IsMonoidal.unit (τ := θ.hom)
    simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, Functor.map_id,
      Category.comp_id] at hu
    have h1 : θ.hom.app (MonoidalCategory.tensorUnit Pt) = 𝟙 _ :=
      (cancel_epi (Functor.LaxMonoidal.ε F)).1 (by simp [hu])
    simpa using h1.symm
  unique D _ _ _ L L' _ _ φ _ _ := by
    refine ⟨L.leftUnitor.symm ≪≫ φ ≪≫ L'.leftUnitor, ⟨?_, fun c => by simp⟩, fun ψ hψ => ?_⟩
    · dsimp only [Iso.trans_hom, Iso.symm_hom]
      infer_instance
    · ext c
      simpa using hψ.2 c

universe v u

/-- If `η = 1`, every homotopy-invariant `(F, θ)` for the trivial action has `θ = 1`. -/
theorem θ_eq_id_of_η_eq_id {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (H : HomotopyQuotientZ2 (𝟭 C) (Functor.leftUnitor (𝟭 C)))
    (hη : ∀ c, H.η.hom.app c = 𝟙 _) (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (F : C ⥤ D) [F.Braided] (θ : F ≅ 𝟭 C ⋙ F)
    [NatTrans.IsMonoidal θ.hom] (hθ : ∀ c, θ.hom.app c ≫ θ.hom.app c = 𝟙 _) (c : C) :
    θ.hom.app c = 𝟙 _ := by
  obtain ⟨L, hL, φ, -, h⟩ := H.lift D F θ fun c => by simpa using hθ c
  have := h c
  rw [hη, Functor.map_id, Category.id_comp] at this
  exact (cancel_epi (φ.hom.app c)).1 (by simpa using this.symm)

/-- Degenerate: for the trivial action on the unit category `Pt`, the homotopy quotient is `Pt`
(`unitTrivial`), and in every homotopy quotient `η = 1` (a monoidal automorphism of the unit is
trivial). -/
theorem unit_trivial :
    (∃ H : HomotopyQuotientZ2 (𝟭 Pt) (Functor.leftUnitor (𝟭 Pt)), Nonempty (H.Q ≌ Pt)) ∧
      ∀ (H : HomotopyQuotientZ2 (𝟭 Pt) (Functor.leftUnitor (𝟭 Pt))) (c : Pt),
        H.η.hom.app c = 𝟙 _ := by
  refine ⟨⟨unitTrivial, ⟨Equivalence.refl⟩⟩, fun H c => ?_⟩
  have := H.isMonoidal_η
  obtain ⟨⟨⟩⟩ := c
  have hu := NatTrans.IsMonoidal.unit (τ := H.η.hom)
  simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, Functor.map_id,
    Category.comp_id] at hu
  have h1 : H.η.hom.app (MonoidalCategory.tensorUnit Pt) = 𝟙 _ :=
    (cancel_epi (Functor.LaxMonoidal.ε H.π)).1 (by simp [hu])
  simpa using h1

/-- The generator of `Z/2`. -/
abbrev g₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem ρ_comm {X : Action (Type) (Multiplicative (ZMod 2))} (g g' : Multiplicative (ZMod 2)) :
    X.ρ g ≫ X.ρ g' = X.ρ g' ≫ X.ρ g := by
  rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]

theorem ρ_g₀_g₀ (X : Action (Type) (Multiplicative (ZMod 2))) : X.ρ g₀ ≫ X.ρ g₀ = 𝟙 _ := by
  rw [← End.mul_def, ← map_mul, show g₀ * g₀ = 1 from rfl, map_one, End.one_def]

/-- The action of the generator of `Z/2`, a monoidal involution of `𝟭 Rep(Z/2)`. -/
def actionInvolution :
    𝟭 (Action (Type) (Multiplicative (ZMod 2))) ≅ 𝟭 _ ⋙ 𝟭 (Action (Type) _) :=
  NatIso.ofComponents (fun X => Action.mkIso ⟨X.ρ g₀, X.ρ g₀, ρ_g₀_g₀ X, ρ_g₀_g₀ X⟩
    fun g => ρ_comm g g₀) fun f => by
      ext : 1
      exact (f.comm g₀).symm

instance : NatTrans.IsMonoidal actionInvolution.hom where
  unit := by
    ext : 1
    simp [actionInvolution]
  tensor X Y := by
    ext : 1
    simp [actionInvolution]

/-- Non-instance: for the trivial action on `Rep(Z/2)`, no homotopy quotient has `η = 1`; in
particular `(C, 𝟭, η = 1)` (the strict quotient) is not one, since the action `θ` of the generator
is a monoidal involution of `𝟭` with `θ ≠ 1`, which `lift` would force to be `1`. -/
theorem not_η_eq_id_action :
    ¬ ∃ H : HomotopyQuotientZ2 (𝟭 (Action (Type) (Multiplicative (ZMod 2))))
      (Functor.leftUnitor _), ∀ c, H.η.hom.app c = 𝟙 _ := by
  rintro ⟨H, hη⟩
  have := congrArg (fun f => f.hom (1 : Multiplicative (ZMod 2)))
    (θ_eq_id_of_η_eq_id H hη _ (𝟭 _) actionInvolution
      (fun c => by ext : 1; exact ρ_g₀_g₀ c) (Action.ofMulAction _ (Multiplicative (ZMod 2))))
  change g₀ • (1 : Multiplicative (ZMod 2)) = 1 at this
  exact absurd this (by decide)

end CategoryTheory.HomotopyQuotientZ2

namespace OrientedManifoldCat

/-- The constant orientation of sign `s` on a `0`-manifold. -/
def orient0 (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    [IsManifold (𝓡 0) ∞ M] (s : Bool) : TangentOrientation (𝓡 0) M 0 where
  toFun _ := bif s then positiveOrientation else -positiveOrientation
  exists_frame x₀ := by
    have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
    refine ⟨univ, Filter.univ_mem, fun i => i.elim0, fun i => i.elim0, s, fun x _ => ?_⟩
    have : Subsingleton (TangentSpace (𝓡 0) x) := ⟨fun a b => hE.elim a b⟩
    refine ⟨Basis.empty _, fun i => i.elim0, ?_⟩
    rw [Basis.orientation_isEmpty]
    cases s
    · exact iff_of_false (Module.Ray.ne_neg_self _) Bool.false_ne_true
    · exact iff_of_true rfl rfl

/-- The point with orientation `s`. -/
def pt (s : Bool) : OrientedManifoldCat.{0} 0 := ⟨⟨EuclideanSpace ℝ (Fin 0)⟩, orient0 _ s⟩

/-- Two positive points. -/
def twoPts : OrientedManifoldCat.{0} 0 :=
  ⟨⟨EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)⟩, orient0 _ true⟩

theorem not_isPreservedBy_orient0 {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] (f : M → N) (x : M) :
    ¬ (orient0 M true).IsPreservedBy (orient0 N false) f := by
  intro h
  have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
  have : Subsingleton (TangentSpace (𝓡 0) x) := ⟨fun a b => hE.elim a b⟩
  have : Subsingleton (TangentSpace (𝓡 0) (f x)) := ⟨fun a b => hE.elim a b⟩
  have := h x (Basis.empty _) (Basis.empty _) fun i => i.elim0
  rw [Basis.orientation_isEmpty, Basis.orientation_isEmpty] at this
  exact Module.Ray.ne_neg_self _ (this.mp rfl)

/-- Non-instance: there is no morphism `+pt ⟶ -pt` (embeddings preserve orientation). -/
theorem isEmpty_hom_pt_true_false : IsEmpty (pt true ⟶ pt false) :=
  ⟨fun f => not_isPreservedBy_orient0 f.toFun (0 : EuclideanSpace ℝ (Fin 0)) f.isPreservedBy⟩

/-- Non-instance: two points do not embed in one point (morphisms are injective). -/
theorem isEmpty_hom_twoPts_pt : IsEmpty (twoPts ⟶ pt true) := by
  have hE : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
  exact ⟨fun f => Sum.inl_ne_inr (f.isOpenEmbedding.injective
    (hE.elim (f.toFun (Sum.inl 0)) (f.toFun (Sum.inr 0))))⟩

open MonoidalCategory in
/-- Degenerate: the tensor unit of `Or_d` is the empty manifold, which is initial: it has exactly
one morphism to every oriented `d`-manifold. -/
theorem nonempty_unique_hom_tensorUnit (d : ℕ) (M : OrientedManifoldCat.{0} d) :
    Nonempty (Unique (𝟙_ (OrientedManifoldCat.{0} d) ⟶ M)) :=
  ⟨{ default := fromEmpty M, uniq := fun _ => hom_ext fun x => x.elim }⟩

/-- The standard basis of `ℝ^d`. -/
abbrev stdBasis (d : ℕ) : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- The constant (standard) orientation of `ℝ^d`. -/
def stdOrientation (d : ℕ) : TangentOrientation (𝓡 d) (EuclideanSpace ℝ (Fin d)) d where
  toFun _ := (stdBasis d).orientation
  exists_frame _ := by
    refine ⟨univ, Filter.univ_mem,
      fun i x => (tangentBundleModelSpaceHomeomorph (𝓡 d)).symm (x, stdBasis d i), fun i =>
        ((tangentBundleModelSpaceHomeomorph (𝓡 d)).symm.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn, true, fun x _ => ?_⟩
    refine ⟨stdBasis d, fun i => ?_, iff_of_true rfl rfl⟩
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm]
    exact ⟨rfl, rfl⟩

/-- `ℝ^d` with its standard orientation, an object of `Or_d`. -/
abbrev euclidean (d : ℕ) : OrientedManifoldCat.{0} d :=
  ⟨⟨EuclideanSpace ℝ (Fin d)⟩, stdOrientation d⟩

/-- The oriented plane `ℝ²`, an object of `Or_2`. -/
def plane : OrientedManifoldCat.{0} 2 := euclidean 2

theorem mfderiv_add_const_apply {d : ℕ} (v x w : EuclideanSpace ℝ (Fin d)) :
    mfderiv (𝓡 d) (𝓡 d) (fun y : EuclideanSpace ℝ (Fin d) => y + v) x w = w := by
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  rfl

/-- The translation `y ↦ y + v` of `ℝ^d`, an orientation-preserving open embedding. -/
def translate (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    Embedding (euclidean d) (euclidean d) where
  toFun y := y + v
  isOpenEmbedding := (Homeomorph.addRight v).isOpenEmbedding
  isLocalDiffeomorph := Diffeomorph.isLocalDiffeomorph (n := ∞) (I := 𝓡 d) (J := 𝓡 d)
    ⟨Equiv.addRight v, contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const),
      contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const)⟩
  isPreservedBy x b b' hb := by
    obtain rfl : b' = b := Module.Basis.eq_of_apply_eq fun i => by
      rw [hb i]
      exact mfderiv_add_const_apply v x (b i)
    rfl

/-- The translation of the oriented plane by `(1, 0)`, a morphism `ℝ² ⟶ ℝ²` of `Or_2`. -/
def planeShift : Embedding plane plane :=
  translate 2 (EuclideanSpace.single 0 1)

/-- `ℝ^d` with the negative of its standard orientation, an object of `Or_d`. -/
abbrev euclideanNeg (d : ℕ) : OrientedManifoldCat.{0} d :=
  ⟨⟨EuclideanSpace ℝ (Fin d)⟩, (stdOrientation d).neg⟩

/-- Value: the only objects of `Or_d` on the manifold `ℝ^d` are `ℝ^d` with its standard
orientation and `ℝ^d` with the negative one: an orientation is locally constant in continuous
frames, and `ℝ^d` is connected. -/
theorem eq_euclidean_or_eq_euclideanNeg (d : ℕ)
    (o : TangentOrientation (𝓡 d) (EuclideanSpace ℝ (Fin d)) d) :
    (⟨⟨EuclideanSpace ℝ (Fin d)⟩, o⟩ : OrientedManifoldCat.{0} d) = euclidean d ∨
      (⟨⟨EuclideanSpace ℝ (Fin d)⟩, o⟩ : OrientedManifoldCat.{0} d) = euclideanNeg d := by
  rcases TangentOrientation.eq_or_eq_neg (stdOrientation d) o with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Value: an orientation is locally constant, so `ℝ^d` underlies at most two objects of `Or_d`. -/
theorem exists_two_objects (d : ℕ) : ∃ A B : OrientedManifoldCat.{0} d,
    ∀ M : OrientedManifoldCat.{0} d,
      M.toManifoldWithInclusions = ⟨EuclideanSpace ℝ (Fin d)⟩ → M = A ∨ M = B := by
  refine ⟨euclidean d, euclideanNeg d, ?_⟩
  rintro ⟨X, o⟩ h
  obtain rfl : X = ⟨EuclideanSpace ℝ (Fin d)⟩ := h
  exact eq_euclidean_or_eq_euclideanNeg d o

/-- Value: the two objects on `ℝ^d` are different. -/
theorem euclidean_ne_euclideanNeg (d : ℕ) : euclidean d ≠ euclideanNeg d := by
  intro h
  injection h with _ h2
  exact TangentOrientation.neg_toFun_ne (stdOrientation d) 0
    (congrArg (fun o => o.toFun 0) h2.symm)

/-- Non-instance: the line with the sign field that jumps at the origin, positive on `x ≥ 0` and
negative on `x < 0`, is not an object of `Or_1`. -/
theorem not_exists_jump : ¬ ∃ M : OrientedManifoldCat.{0} 1,
    ∃ o : TangentOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 1,
      M = ⟨⟨EuclideanSpace ℝ (Fin 1)⟩, o⟩ ∧ ∀ x, o.toFun x =
        if 0 ≤ x 0 then (stdBasis 1).orientation else -(stdBasis 1).orientation := by
  rintro ⟨-, o, -, ho⟩
  have h0 := ho 0
  have h1 := ho (EuclideanSpace.single 0 (-1))
  rw [if_pos (by simp)] at h0
  rw [if_neg (by simp)] at h1
  rcases TangentOrientation.eq_or_eq_neg (stdOrientation 1) o with rfl | rfl
  · exact Module.Ray.ne_neg_self _ h1
  · exact Module.Ray.ne_neg_self _ h0.symm

/-- Value: `Or_d` has objects that are not compact: `ℝ` with its standard orientation. -/
theorem exists_noncompact : ∃ M : OrientedManifoldCat.{0} 1, NoncompactSpace M.carrier :=
  ⟨euclidean 1, inferInstanceAs (NoncompactSpace (EuclideanSpace ℝ (Fin 1)))⟩

attribute [local instance] UnitCircle.factFinrankOneAddOne

/-- The unit circle with its counterclockwise orientation, an object of `Or_1`. -/
def circle : OrientedManifoldCat.{0} 1 :=
  ⟨⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1⟩,
    UnitCircle.circleOrientationOf UnitCircle.circFrame⟩

/-- Value: the only objects of `Or_1` on the circle are the circle with its counterclockwise
orientation and with the negative, clockwise one. -/
theorem eq_circle_or_eq_neg
    (o : TangentOrientation (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1) :
    (⟨⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1⟩, o⟩ : OrientedManifoldCat.{0} 1) = circle ∨
      (⟨⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1⟩, o⟩ : OrientedManifoldCat.{0} 1) =
        ⟨⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1⟩, circle.orientation.neg⟩ := by
  have h1 : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.one_lt_two
  have := isPreconnected_iff_preconnectedSpace.1
    (isConnected_sphere h1 (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one).isPreconnected
  rcases TangentOrientation.eq_or_eq_neg (I := 𝓡 1)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (m := 1)
    (UnitCircle.circleOrientationOf UnitCircle.circFrame) o with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

open MonoidalCategory in
/-- Characterisation: the tensor product is the disjoint union, with the orientation restricting
to the given ones on the two summands. -/
theorem tensorObj_orientation (d : ℕ) (M N : OrientedManifoldCat.{0} d) :
    (M ⊗ N).carrier = (M.carrier ⊕ N.carrier) ∧
      (∀ x : M.carrier, (M ⊗ N).orientation.toFun (Sum.inl x) = M.orientation.toFun x) ∧
      ∀ y : N.carrier, (M ⊗ N).orientation.toFun (Sum.inr y) = N.orientation.toFun y :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

open MonoidalCategory in
/-- Characterisation: the symmetry exchanges the two summands. -/
theorem braiding_hom_toFun (d : ℕ) (M N : OrientedManifoldCat.{0} d) :
    (∀ x : M.carrier, (β_ M N).hom.toFun (Sum.inl x) = Sum.inr x) ∧
      ∀ y : N.carrier, (β_ M N).hom.toFun (Sum.inr y) = Sum.inl y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Characterisation: identities and composites are those of maps. -/
theorem id_comp_toFun (d : ℕ) {M N P : OrientedManifoldCat.{0} d} (f : M ⟶ N) (g : N ⟶ P) :
    (𝟙 M : M ⟶ M).toFun = id ∧ (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  ⟨rfl, rfl⟩

/-- Characterisation: a morphism of `Or_d` is an injective smooth map. -/
theorem hom_injective_contMDiff (d : ℕ) {M N : OrientedManifoldCat.{0} d} (f : M ⟶ N) :
    Function.Injective f.toFun ∧ ContMDiff (𝓡 d) (𝓡 d) ∞ f.toFun :=
  ⟨f.isOpenEmbedding.injective, f.isLocalDiffeomorph.contMDiff⟩

/-- Value: a morphism `ℝ^d ⟶ ℝ^d` of `Or_d` has positive Jacobian determinant at every point. -/
theorem det_fderiv_pos (d : ℕ) (f : euclidean d ⟶ euclidean d) (x : EuclideanSpace ℝ (Fin d)) :
    0 < LinearMap.det
      (fderiv ℝ f.toFun x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have h1 := (TangentOrientation.isPreservedBy_iff_det_nonneg (stdOrientation d) (stdOrientation d)
    _ (fun _ => rfl) (fun _ => rfl) f.toFun).1 f.isPreservedBy x
  refine lt_of_le_of_ne h1 (Ne.symm ?_)
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (f.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  have h3 : (fderiv ℝ f.toFun x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (A.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine LinearMap.ext fun w => ?_
    change fderiv ℝ f.toFun x w = mfderiv (𝓡 d) (𝓡 d) f.toFun x w
    rw [mfderiv_eq_fderiv]
    rfl
  rw [h3]
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

/-- Value: a linear automorphism of `ℝ^d` is a morphism `ℝ^d ⟶ ℝ^d` of `Or_d` exactly when its
determinant is positive. -/
theorem exists_hom_linear_iff (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (∃ f : euclidean d ⟶ euclidean d, f.toFun = A) ↔ 0 < LinearMap.det
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have hA : ∀ x, (fderiv ℝ A x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := fun x => by
    rw [A.fderiv]
    rfl
  constructor
  · rintro ⟨f, hf⟩
    have h1 := det_fderiv_pos d f 0
    rwa [hf, hA] at h1
  · intro h
    exact ⟨⟨⟨A, A.toHomeomorph.isOpenEmbedding, A.toDiffeomorph.isLocalDiffeomorph⟩,
      (TangentOrientation.isPreservedBy_iff_det_nonneg (stdOrientation d) (stdOrientation d) _
        (fun _ => rfl) (fun _ => rfl) A).2 fun x => (hA x).symm ▸ h.le⟩, rfl⟩

/-- Value: a linear automorphism of `ℝ^d` is a morphism from `ℝ^d` to `ℝ^d` with the negative
orientation exactly when its determinant is negative. -/
theorem exists_hom_neg_linear_iff (d : ℕ)
    (A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (∃ f : euclidean d ⟶ euclideanNeg d, f.toFun = A) ↔ LinearMap.det
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) < 0 := by
  have hA : ∀ x, (fderiv ℝ A x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := fun x => by
    rw [A.fderiv]
    rfl
  have hne : LinearMap.det (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have key := TangentOrientation.isPreservedBy_iff_det_nonpos (stdOrientation d)
    (stdOrientation d).neg _ (fun _ => rfl) (fun _ => rfl) A
  constructor
  · rintro ⟨f, hf⟩
    have h1 := key.1 (hf ▸ f.isPreservedBy) 0
    rw [hA] at h1
    exact lt_of_le_of_ne h1 hne
  · intro h
    exact ⟨⟨⟨A, A.toHomeomorph.isOpenEmbedding, A.toDiffeomorph.isLocalDiffeomorph⟩,
      key.2 fun x => (hA x).symm ▸ h.le⟩, rfl⟩

/-- The determinant of `x ↦ -x` on `ℝ^d` is `(-1)^d`. -/
theorem det_neg_refl (d : ℕ) : LinearMap.det
    ((ContinuousLinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = (-1) ^ d := by
  have h : ((ContinuousLinearEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = (-1 : ℝ) • LinearMap.id := by
    ext w
    simp
  rw [h, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]

/-- Non-instance: the reflection `x ↦ -x` of the line is not a morphism `ℝ ⟶ ℝ` of `Or_1`: it
reverses orientation (a rule using the negative of the derivative would accept it). -/
theorem not_exists_hom_neg_line : ¬ ∃ f : euclidean 1 ⟶ euclidean 1, f.toFun = fun x => -x := by
  intro h
  have h1 := (exists_hom_linear_iff 1 (ContinuousLinearEquiv.neg ℝ)).1 h
  rw [det_neg_refl] at h1
  norm_num at h1

/-- Value: the reflection of the line is a morphism from `ℝ` to `ℝ` with the negative
orientation. -/
theorem exists_hom_neg_line_neg : ∃ f : euclidean 1 ⟶ euclideanNeg 1, f.toFun = fun x => -x :=
  (exists_hom_neg_linear_iff 1 (ContinuousLinearEquiv.neg ℝ)).2 (by
    rw [det_neg_refl]
    norm_num)

/-- Value: in the plane `x ↦ -x` is a half turn, a morphism `ℝ² ⟶ ℝ²` of `Or_2`. -/
theorem exists_hom_neg_plane : ∃ f : euclidean 2 ⟶ euclidean 2, f.toFun = fun x => -x :=
  (exists_hom_linear_iff 2 (ContinuousLinearEquiv.neg ℝ)).2 (by
    rw [det_neg_refl]
    norm_num)

/-- Non-instance: the fold `ℝ ⊔ ℝ → ℝ`, the identity on both summands, is not a morphism,
although its restrictions to the summands are: morphisms are embeddings. -/
theorem not_exists_hom_fold : ¬ ∃ f : sum (euclidean 1) (euclidean 1) ⟶ euclidean 1,
    ∀ x, f.toFun (Sum.inl x) = x ∧ f.toFun (Sum.inr x) = x := by
  rintro ⟨f, hf⟩
  exact Sum.inl_ne_inr (f.isOpenEmbedding.injective
    (((hf 0).1).trans ((hf 0).2).symm))

/-- Characterisation: a morphism determines the orientation of its source from that of its
target (the orientation pulled back along it): two orientations of one manifold for which one and
the same map is a morphism to `N` are equal. -/
theorem orientation_eq_of_hom (d : ℕ) (X : ManifoldWithInclusions.{0} d)
    (o₁ o₂ : TangentOrientation (𝓡 d) X d) (N : OrientedManifoldCat.{0} d)
    (f₁ : (⟨X, o₁⟩ : OrientedManifoldCat.{0} d) ⟶ N)
    (f₂ : (⟨X, o₂⟩ : OrientedManifoldCat.{0} d) ⟶ N) (h : f₁.toFun = f₂.toFun) : o₁ = o₂ := by
  refine TangentOrientation.ext_toFun fun x => ?_
  let A := ((f₁.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
    (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).toLinearEquiv
  have h1 := (TangentOrientation.isPreservedBy_iff_map o₁ N.orientation f₁.toFun).1
    f₁.isPreservedBy x A fun w => rfl
  have h2 := (TangentOrientation.isPreservedBy_iff_map o₂ N.orientation f₁.toFun).1
    (h ▸ f₂.isPreservedBy) x A fun w => rfl
  exact (Orientation.map (Fin d) A).injective (h1.trans h2.symm)

/-- Non-instance: a morphism reverses no orientation: it never carries the orientation of its
source to the negative of that of its target. -/
theorem not_isPreservedBy_neg_of_hom (d : ℕ) (M N : OrientedManifoldCat.{0} d) (f : M ⟶ N)
    (x : M.carrier) : ¬ M.orientation.IsPreservedBy N.orientation.neg f.toFun := by
  intro h
  let A := ((f.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
    (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).toLinearEquiv
  have h1 := (TangentOrientation.isPreservedBy_iff_map M.orientation N.orientation f.toFun).1
    f.isPreservedBy x A fun w => rfl
  have h2 := (TangentOrientation.isPreservedBy_iff_map M.orientation N.orientation.neg f.toFun).1
    h x A fun w => rfl
  exact TangentOrientation.neg_toFun_ne N.orientation (f.toFun x) (h2.symm.trans h1)

/-- Forgetting the orientation keeps the manifold and the map. -/
theorem forget_obj_euclidean (d : ℕ) :
    ((forget d).obj (euclidean d)).carrier = EuclideanSpace ℝ (Fin d) :=
  rfl

/-- The manifold underlying `ℝ^d` is connected: forgetting the orientation does not pass to
the two-sheeted orientation cover. -/
theorem connectedSpace_forget_obj_euclidean (d : ℕ) :
    ConnectedSpace ((forget d).obj (euclidean d)).carrier :=
  inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin d)))

/-- The forgetful functor is faithful: a morphism of `Or_d` is an embedding. -/
theorem faithful_forget (d : ℕ) : (forget.{0} d).Faithful :=
  ⟨fun h => hom_ext fun x =>
    congrFun (congrArg ManifoldWithInclusions.Hom.toFun h) x⟩

/-- The forgetful functor is not full: the reflection of the line is an embedding that reverses
the orientation. -/
theorem not_full_forget : ¬ (forget.{0} 1).Full := by
  intro h
  obtain ⟨f, hf⟩ := exists_hom_neg_line_neg
  obtain ⟨g, hg⟩ := h.map_surjective
    (show (forget 1).obj (euclidean 1) ⟶ (forget 1).obj (euclidean 1) from
      ⟨f.toFun, f.isOpenEmbedding, f.isLocalDiffeomorph⟩)
  exact not_exists_hom_neg_line
    ⟨g, (congrArg ManifoldWithInclusions.Hom.toFun hg).trans hf⟩

/-- Value: exactly two objects of `Or_d` lie over the disc `ℝ^d`, and so exactly two over the point,
the case `d = 0`. -/
theorem exists_forget_obj_eq_iff (d : ℕ) : ∃ A B : OrientedManifoldCat.{0} d, A ≠ B ∧
    ∀ M, (forget d).obj M = ⟨EuclideanSpace ℝ (Fin d)⟩ ↔ M = A ∨ M = B := by
  refine ⟨euclidean d, euclideanNeg d, euclidean_ne_euclideanNeg d, fun M => ⟨?_, ?_⟩⟩
  · obtain ⟨X, o⟩ := M
    rintro (rfl : X = ⟨EuclideanSpace ℝ (Fin d)⟩)
    exact eq_euclidean_or_eq_euclideanNeg d o
  · rintro (rfl | rfl) <;> rfl

/-- Characterisation: over an inclusion `f` of manifolds lies a morphism exactly when the
orientation of its source is the one pulled back along `f`. -/
theorem exists_forget_map_eq_iff (d : ℕ) {X Y : ManifoldWithInclusions.{0} d} (f : X ⟶ Y)
    (o : TangentOrientation (𝓡 d) X d) (r : TangentOrientation (𝓡 d) Y d) :
    (∃ g : (⟨X, o⟩ : OrientedManifoldCat.{0} d) ⟶ ⟨Y, r⟩, (forget d).map g = f) ↔
      o = r.pullback f.isLocalDiffeomorph := by
  rw [← TangentOrientation.isPreservedBy_iff_eq_pullback]
  exact ⟨fun ⟨g, hg⟩ => hg ▸ g.isPreservedBy, fun h => ⟨⟨f, h⟩, rfl⟩⟩

/-- Characterisation: oriented manifolds restrict along inclusions: an inclusion of a manifold `X`
into an oriented manifold preserves exactly one orientation of `X`. In particular an orientation has
no automorphism but the identity. -/
theorem existsUnique_forget_map_eq (d : ℕ) (X : ManifoldWithInclusions.{0} d)
    (N : OrientedManifoldCat.{0} d) (f : X ⟶ (forget d).obj N) :
    ∃! o : TangentOrientation (𝓡 d) X d,
      ∃ g : (⟨X, o⟩ : OrientedManifoldCat.{0} d) ⟶ N, (forget d).map g = f :=
  ⟨_, (exists_forget_map_eq_iff d f _ N.orientation).2 rfl,
    fun o => (exists_forget_map_eq_iff d f o N.orientation).1⟩

/-- Characterisation: oriented manifolds glue, `Or_d` is a sheaf over `Man_d`: orientations of the
members of an open cover of a manifold `X` that restrict to one another come from exactly one
orientation of `X`. -/
theorem existsUnique_forget_glue (d : ℕ) (X : ManifoldWithInclusions.{0} d) (S : Sieve X)
    (hS : S ∈ ManifoldWithInclusions.grothendieckTopology d X)
    (o : ∀ ⦃U : ManifoldWithInclusions.{0} d⦄ (f : U ⟶ X), S f → TangentOrientation (𝓡 d) U d)
    (ho : ∀ ⦃U V : ManifoldWithInclusions.{0} d⦄ (f : U ⟶ X) (hf : S f) (h : V ⟶ U),
      ∃ g : (⟨V, o (h ≫ f) (S.downward_closed hf h)⟩ : OrientedManifoldCat.{0} d) ⟶ ⟨U, o f hf⟩,
        (forget d).map g = h) :
    ∃! r : TangentOrientation (𝓡 d) X d, ∀ ⦃U : ManifoldWithInclusions.{0} d⦄ (f : U ⟶ X)
      (hf : S f), ∃ g : (⟨U, o f hf⟩ : OrientedManifoldCat.{0} d) ⟶ ⟨X, r⟩,
        (forget d).map g = f := by
  obtain ⟨r, hr, hu⟩ := ManifoldWithInclusions.isSheaf_orientations S hS o
    ((Presieve.compatible_iff_sieveCompatible _).2 fun U V f h hf =>
      ((exists_forget_map_eq_iff d h _ _).1 (ho f hf h)))
  exact ⟨r, fun U f hf => (exists_forget_map_eq_iff d f _ r).2 (hr f hf).symm,
    fun r' hr' => hu r' fun U f hf => ((exists_forget_map_eq_iff d f _ r').1 (hr' f hf)).symm⟩

end OrientedManifoldCat

namespace ClosedOrientedManifold.Cobordism

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{0} n}

/-- Characterisation: in the gluing, the outgoing end of `W₁` meets the incoming end of `W₂`. -/
theorem glue_inclOut_eq_inclIn (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) (y : Y₁) :
    (Quot.mk _ (.inl (W₁.inclOut y)) : glue W₁ W₂) = Quot.mk _ (.inr (W₂.inclIn y)) :=
  Quot.sound ⟨y, rfl, rfl⟩

/-- Characterisation: `W₁` embeds in the gluing (nothing but the seam is identified). -/
theorem glue_inl_injective (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) (w w' : W₁.W)
    (h : (Quot.mk _ (.inl w) : glue W₁ W₂) = Quot.mk _ (.inl w')) : w = w' := by
  let φ : W₁.W ⊕ W₂.W → Set W₁.W
    | .inl w => {w}
    | .inr v => {w | ∃ y, w = W₁.inclOut y ∧ W₂.inclIn y = v}
  have hφ : ∀ p q : W₁.W ⊕ W₂.W,
      (∃ y, p = .inl (W₁.inclOut y) ∧ q = .inr (W₂.inclIn y)) → φ p = φ q := by
    rintro _ _ ⟨y, rfl, rfl⟩
    ext w
    simp only [φ, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨y', h, e⟩ =>
      h.trans (congrArg W₁.inclOut (W₂.isSmoothEmbedding_inclIn.isEmbedding.injective e))⟩
  exact singleton_eq_singleton_iff.mp (congrArg (Quot.lift φ hφ) h)

/-- Characterisation: the gluing is the pushout of topological spaces of `W₁ ← Y₁ → W₂`. -/
theorem glue_pushout (W₁ : Y₀.Cobordism Y₁) (W₂ : Y₁.Cobordism Y₂) :
    ∃ (p₁ : C(W₁.W, W₁.glue W₂)) (p₂ : C(W₂.W, W₁.glue W₂)),
      (∀ y, p₁ (W₁.inclOut y) = p₂ (W₂.inclIn y)) ∧
      ∀ (Z : Type*) [TopologicalSpace Z] (f₁ : C(W₁.W, Z)) (f₂ : C(W₂.W, Z)),
        (∀ y, f₁ (W₁.inclOut y) = f₂ (W₂.inclIn y)) →
        ∃! g : C(W₁.glue W₂, Z), g.comp p₁ = f₁ ∧ g.comp p₂ = f₂ := by
  let r : W₁.W ⊕ W₂.W → W₁.W ⊕ W₂.W → Prop :=
    fun p q => ∃ y, p = Sum.inl (W₁.inclOut y) ∧ q = Sum.inr (W₂.inclIn y)
  show ∃ (p₁ : C(W₁.W, Quot r)) (p₂ : C(W₂.W, Quot r)),
      (∀ y, p₁ (W₁.inclOut y) = p₂ (W₂.inclIn y)) ∧
      ∀ (Z : Type _) [TopologicalSpace Z] (f₁ : C(W₁.W, Z)) (f₂ : C(W₂.W, Z)),
        (∀ y, f₁ (W₁.inclOut y) = f₂ (W₂.inclIn y)) →
        ∃! g : C(Quot r, Z), g.comp p₁ = f₁ ∧ g.comp p₂ = f₂
  refine ⟨⟨fun a => Quot.mk r (Sum.inl a), continuous_quot_mk.comp continuous_inl⟩,
    ⟨fun b => Quot.mk r (Sum.inr b), continuous_quot_mk.comp continuous_inr⟩,
    fun y => Quot.sound ⟨y, rfl, rfl⟩, ?_⟩
  intro Z _ f₁ f₂ hf
  have hresp : ∀ p q, r p q → Sum.elim f₁ f₂ p = Sum.elim f₁ f₂ q := by
    rintro _ _ ⟨y, rfl, rfl⟩
    exact hf y
  refine ⟨⟨Quot.lift (Sum.elim f₁ f₂) hresp,
      continuous_quot_lift hresp (f₁.continuous.sumElim f₂.continuous)⟩,
    ⟨by ext a; rfl, by ext b; rfl⟩, ?_⟩
  rintro g ⟨hg₁, hg₂⟩
  ext q
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  rcases x with a | b
  · exact DFunLike.congr_fun hg₁ a
  · exact DFunLike.congr_fun hg₂ b

/-- Characterisation: the seam read through `W₂`'s incoming end is the seam read through `W₁`. -/
theorem glueInr_inclIn (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) (y : Y₁) :
    glueInr W₁ W₂ (W₂.inclIn y) = glueSeam W₁ W₂ y :=
  (Quot.sound ⟨y, rfl, rfl⟩).symm

/-- Characterisation: `W₁ → W₁ ⊔_{Y₁} W₂` is injective. -/
theorem glueInl_injective (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) :
    Function.Injective (glueInl W₁ W₂) :=
  fun w w' h => glue_inl_injective W₁ W₂ w w' h

/-- Characterisation: `W₂ → W₁ ⊔_{Y₁} W₂` is injective. -/
theorem glueInr_injective (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) :
    Function.Injective (glueInr W₁ W₂) := by
  intro v v' h
  let φ : W₁.W ⊕ W₂.W → Set W₂.W
    | .inl w => {v | ∃ y, W₁.inclOut y = w ∧ v = W₂.inclIn y}
    | .inr v => {v}
  have hφ : ∀ p q : W₁.W ⊕ W₂.W,
      (∃ y, p = .inl (W₁.inclOut y) ∧ q = .inr (W₂.inclIn y)) → φ p = φ q := by
    rintro _ _ ⟨y, rfl, rfl⟩
    ext v
    simp only [φ, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun ⟨y', e, h⟩ =>
      h.trans (congrArg W₂.inclIn (W₁.isSmoothEmbedding_inclOut.isEmbedding.injective e)),
      fun h => ⟨y, rfl, h⟩⟩
  exact singleton_eq_singleton_iff.mp (congrArg (Quot.lift φ hφ) h)

/-- Characterisation: the images of `W₁` and `W₂` in the gluing meet exactly in the seam. -/
theorem range_glueInl_inter_range_glueInr (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) :
    range (glueInl W₁ W₂) ∩ range (glueInr W₁ W₂) = range (glueSeam W₁ W₂) := by
  ext x
  constructor
  · rintro ⟨⟨w, rfl⟩, ⟨v, hv⟩⟩
    let φ : W₁.W ⊕ W₂.W → Set W₁.W
      | .inl w => {w}
      | .inr v => {w | ∃ y, w = W₁.inclOut y ∧ W₂.inclIn y = v}
    have hφ : ∀ p q : W₁.W ⊕ W₂.W,
        (∃ y, p = .inl (W₁.inclOut y) ∧ q = .inr (W₂.inclIn y)) → φ p = φ q := by
      rintro _ _ ⟨y, rfl, rfl⟩
      ext w
      simp only [φ, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨y', h, e⟩ =>
        h.trans (congrArg W₁.inclOut (W₂.isSmoothEmbedding_inclIn.isEmbedding.injective e))⟩
    have hw : w ∈ φ (.inr v) := by
      change w ∈ Quot.lift φ hφ (glueInr W₁ W₂ v)
      rw [hv]
      exact rfl
    simp only [φ, mem_ofPred_eq] at hw
    obtain ⟨y, rfl, -⟩ := hw
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨W₁.inclOut y, rfl⟩, ⟨W₂.inclIn y, glueInr_inclIn W₁ W₂ y⟩⟩

/-- Characterisation: the in-boundary `Y₀` and the out-boundary `Y₂` meet nowhere in the gluing. -/
theorem glueInclIn_ne_glueInclOut (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) (y₀ : Y₀)
    (y₂ : Y₂) : glueInclIn W₁ W₂ y₀ ≠ glueInclOut W₁ W₂ y₂ := by
  intro h
  let ψ : W₁.W ⊕ W₂.W → Prop
    | .inl w => w ∉ range W₁.inclOut
    | .inr _ => False
  have hψ : ∀ p q : W₁.W ⊕ W₂.W,
      (∃ y, p = .inl (W₁.inclOut y) ∧ q = .inr (W₂.inclIn y)) → ψ p = ψ q := by
    rintro _ _ ⟨y, rfl, rfl⟩
    exact eq_false fun h' => h' ⟨y, rfl⟩
  have e : ψ (.inl (W₁.inclIn y₀)) = ψ (.inr (W₂.inclOut y₂)) := congrArg (Quot.lift ψ hψ) h
  exact cast e (disjoint_left.mp W₁.disjoint_range ⟨y₀, rfl⟩)

/-- Characterisation: the in-boundary `Y₀ → W₁ ⊔_{Y₁} W₂` is injective. -/
theorem glueInclIn_injective (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) :
    Function.Injective (glueInclIn W₁ W₂) :=
  (glueInl_injective W₁ W₂).comp W₁.isSmoothEmbedding_inclIn.isEmbedding.injective

/-- Characterisation: the out-boundary `Y₂ → W₁ ⊔_{Y₁} W₂` is injective. -/
theorem glueInclOut_injective (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) :
    Function.Injective (glueInclOut W₁ W₂) :=
  (glueInr_injective W₁ W₂).comp W₂.isSmoothEmbedding_inclOut.isEmbedding.injective

/-- Characterisation: the seam `Y₁ → W₁ ⊔_{Y₁} W₂` is injective. -/
theorem glueSeam_injective (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂) :
    Function.Injective (glueSeam W₁ W₂) :=
  (glueInl_injective W₁ W₂).comp W₁.isSmoothEmbedding_inclOut.isEmbedding.injective

end ClosedOrientedManifold.Cobordism

namespace InstantonFloer

/-- Characterisation: on a component where `Δ` is non-trivial, `2hᵢ = g₁` (non-split). -/
theorem two_smul_h_eq_g₁ {ι : Type*} (δ : ι → ZMod 2) (i : ι) (hi : δ i ≠ 0) :
    (2 : ℤ) • (QuotientAddGroup.mk ((0 : ℤ), Finsupp.single i 1) : gaugeComponentGroup ι δ) =
      QuotientAddGroup.mk (1, 0) := by
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
  have : -((2 : ℤ) • ((0 : ℤ), Finsupp.single i (1 : ℤ))) + (1, 0) =
      -((-1 : ℤ), Finsupp.single i (2 : ℤ)) :=
    Prod.ext (by simp) (by simp)
  rw [this]
  exact neg_mem (AddSubgroup.subset_closure ⟨i, hi, rfl⟩)

/-- Characterisation: on a component where `Δ` is trivial, `2hᵢ ≠ g₁`. -/
theorem two_smul_h_ne_g₁ :
    (2 : ℤ) • (QuotientAddGroup.mk ((0 : ℤ), Finsupp.single () 1) : gaugeComponentGroup Unit 0) ≠
      QuotientAddGroup.mk (1, 0) := by
  rw [← QuotientAddGroup.mk_zsmul, Ne, QuotientAddGroup.eq]
  simp

/-- Degenerate: for empty `K`, `g₁` has infinite order (the group is `ℤ`). -/
theorem g₁_zsmul_eq_zero_iff (m : ℤ) :
    m • (QuotientAddGroup.mk ((1 : ℤ), 0) : gaugeComponentGroup Empty 0) = 0 ↔ m = 0 := by
  rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zero, QuotientAddGroup.eq]
  simp

end InstantonFloer

namespace StarMulSanity

/-- Mathlib agreement: a `StarMul` structure on a monoid `M` with underlying function `s`
is exactly the source's anti-automorphic involution, `s (s x) = x` and `s (x y) = s y s x`.
Catalogue: qt-def-monoid-with-an-anti-automorphic-involution. -/
theorem starMul_agreement (M : Type*) [Monoid M] (s : M → M) :
    (∃ h : StarMul M, ∀ x, h.star x = s x) ↔
      (∀ x, s (s x) = x) ∧ ∀ x y, s (x * y) = s y * s x := by
  constructor
  · rintro ⟨h, hs⟩
    obtain rfl : h.star = s := funext hs
    exact ⟨fun x => h.star_involutive x, fun x y => h.star_mul x y⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨{ star := s, star_involutive := h₁, star_mul := h₂ }, fun _ => rfl⟩

end StarMulSanity

namespace CategoryTheory.SwapQuotientPrep

section HomotopyQuotient

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C E : Type*} [Category C] [Category E] [MonoidalCategory C] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory E] {σ : C ⥤ C} [σ.Monoidal] {F : C ⥤ E} [F.Braided]
  (θ : F ≅ σ ⋙ F) [NatTrans.IsMonoidal θ.hom]

/-- `F(W ⊗ X) ≅ F(W ⊗ σX)`, `θ` applied to the second tensor factor. -/
def twist (W X : C) : F.obj (W ⊗ X) ≅ F.obj (W ⊗ σ.obj X) :=
  (Functor.Monoidal.μIso F W X).symm ≪≫ whiskerLeftIso (F.obj W) (θ.app X) ≪≫
    Functor.Monoidal.μIso F W (σ.obj X)

theorem twist_hom (W X : C) :
    (twist θ W X).hom = δ F W X ≫ (F.obj W ◁ θ.hom.app X) ≫ μ F W (σ.obj X) := rfl

theorem θ_app_tensor (X X' : C) : θ.hom.app (X ⊗ X') = δ F X X' ≫
    (θ.hom.app X ⊗ₘ θ.hom.app X') ≫ μ F (σ.obj X) (σ.obj X') ≫ F.map (μ σ X X') := by
  have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) X X'
  rw [Functor.LaxMonoidal.comp_μ] at h
  rw [← h, Functor.Monoidal.δ_μ_assoc]

theorem twist_natural {W W₁ X X₁ : C} (f : W ⟶ W₁) (g : X ⟶ X₁) :
    F.map (f ⊗ₘ g) ≫ (twist θ W₁ X₁).hom = (twist θ W X).hom ≫ F.map (f ⊗ₘ σ.map g) := by
  rw [twist_hom, twist_hom, ← δ_natural_assoc, Category.assoc, Category.assoc, ← μ_natural]
  congr 1
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  have := θ.hom.naturality g
  simp only [Functor.comp_map] at this
  rw [this]
  simp

theorem twist_tensor (W X W' X' : C) :
    μ F (W ⊗ X) (W' ⊗ X') ≫ F.map (tensorμ W X W' X') ≫ (twist θ (W ⊗ W') (X ⊗ X')).hom =
      ((twist θ W X).hom ⊗ₘ (twist θ W' X').hom) ≫ μ F (W ⊗ σ.obj X) (W' ⊗ σ.obj X') ≫
        F.map (tensorμ W (σ.obj X) W' (σ.obj X') ≫ ((W ⊗ W') ◁ μ σ X X')) := by
  have hA : μ F (W ⊗ X) (W' ⊗ X') ≫ F.map (tensorμ W X W' X') ≫ δ F (W ⊗ W') (X ⊗ X') =
      (δ F W X ⊗ₘ δ F W' X') ≫ tensorμ _ _ _ _ ≫ (μ F W W' ⊗ₘ μ F X X') := by
    rw [← cancel_epi (μ F W X ⊗ₘ μ F W' X'), ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc]
    simp
  have hB := tensorμ_comp_μ_tensorHom_μ_comp_μ F W (σ.obj X) W' (σ.obj X')
  rw [twist_hom, twist_hom, twist_hom, reassoc_of% hA, θ_app_tensor θ, Functor.map_comp,
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [reassoc_of% hB.symm, ← μ_natural_right]
  simp only [← id_tensorHom]
  slice_rhs 2 3 => erw [tensorμ_natural]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, id_tensorHom_id]

theorem twist_unit : ε F ≫ F.map (λ_ (𝟙_ C)).inv ≫ (twist θ (𝟙_ C) (𝟙_ C)).hom =
    ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ ε σ)) := by
  have hu := NatTrans.IsMonoidal.unit (τ := θ.hom)
  rw [Functor.LaxMonoidal.comp_ε] at hu
  rw [twist_hom, Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv_assoc,
    Functor.Monoidal.map_leftUnitor_inv_assoc, Functor.Monoidal.μ_δ_assoc, ← μ_natural_right,
    leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hu]

section Thin

variable [∀ X Y : C, Subsingleton (X ⟶ Y)]

theorem map_eq_map {X Y : C} (f g : X ⟶ Y) : F.map f = F.map g := by
  rw [Subsingleton.elim f g]

/-- `F A ⟶ F(W ⊗ X) ⟶ F(W ⊗ σX) ⟶ F B`. -/
def tw {A B W X : C} (u : A ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ B) : F.obj A ⟶ F.obj B :=
  F.map u ≫ (twist θ W X).hom ≫ F.map v

theorem map_tw {A' A B W X : C} (k : A' ⟶ A) (u : A ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ B) :
    F.map k ≫ tw θ u v = tw θ (k ≫ u) v := by
  simp [tw]

theorem tw_tensor {A A' B B' W X W' X' W'' X'' : C} (u : A ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ B)
    (u' : A' ⟶ W' ⊗ X') (v' : W' ⊗ σ.obj X' ⟶ B') (u'' : A ⊗ A' ⟶ W'' ⊗ X'')
    (v'' : W'' ⊗ σ.obj X'' ⟶ B ⊗ B') (p : W ⊗ W' ⟶ W'') (q : X ⊗ X' ⟶ X'') :
    μ F A A' ≫ tw θ u'' v'' = (tw θ u v ⊗ₘ tw θ u' v') ≫ μ F B B' := by
  have h1 : u'' = (u ⊗ₘ u') ≫ tensorμ W X W' X' ≫ (p ⊗ₘ q) := Subsingleton.elim _ _
  simp only [tw, h1, Functor.map_comp, Category.assoc]
  rw [reassoc_of% (twist_natural θ p q), ← μ_natural_assoc, reassoc_of% (twist_tensor θ W X W' X'),
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc, μ_natural, ← Functor.map_comp]
  rw [map_eq_map (_ ≫ _) (v ⊗ₘ v')]

theorem tw_unit {W X : C} (u : 𝟙_ C ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ 𝟙_ C) (p : W ⟶ 𝟙_ C)
    (q : X ⟶ 𝟙_ C) (r : 𝟙_ C ⊗ σ.obj (𝟙_ C) ⟶ W ⊗ σ.obj X) : ε F ≫ tw θ u v = ε F := by
  have h1 : (twist θ W X).hom = F.map (p ⊗ₘ q) ≫ (twist θ (𝟙_ C) (𝟙_ C)).hom ≫ F.map r := by
    rw [reassoc_of% (twist_natural θ p q), ← F.map_comp, map_eq_map (_ ≫ r) (𝟙 _), F.map_id,
      Category.comp_id]
  rw [tw, h1]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, map_eq_map (u ≫ _) (λ_ (𝟙_ C)).inv,
    reassoc_of% (twist_unit θ), ← F.map_comp, ← F.map_comp, map_eq_map (_ ≫ _) (𝟙 _),
    F.map_id, Category.comp_id]

theorem twist_braid (μa : σ ⋙ σ ≅ 𝟭 C)
    (hθ : ∀ c, θ.hom.app c ≫ θ.hom.app (σ.obj c) = F.map (μa.inv.app c)) (W X : C)
    (g : X ⊗ σ.obj W ⟶ σ.obj (W ⊗ σ.obj X)) :
    F.map (β_ W X).hom ≫ (twist θ X W).hom ≫ F.map g =
      (twist θ W X).hom ≫ θ.hom.app (W ⊗ σ.obj X) := by
  have hL : F.map (β_ W X).hom ≫ (twist θ X W).hom = δ F W X ≫ (θ.hom.app W ▷ F.obj X) ≫
      μ F (σ.obj W) X ≫ F.map (β_ (σ.obj W) X).hom := by
    rw [Functor.LaxBraided.braided, Functor.map_braiding, twist_hom]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    erw [BraidedCategory.braiding_naturality_left_assoc]
  have hR : (twist θ W X).hom ≫ θ.hom.app (W ⊗ σ.obj X) = δ F W X ≫ (θ.hom.app W ▷ F.obj X) ≫
      μ F (σ.obj W) X ≫ F.map ((σ.obj W ◁ μa.inv.app X) ≫ μ σ W (σ.obj X)) := by
    rw [twist_hom, θ_app_tensor θ]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    erw [whisker_exchange_assoc]
    erw [← MonoidalCategory.whiskerLeft_comp_assoc, hθ X]
    simp only [Functor.comp_obj]
    rw [μ_natural_right_assoc, Functor.map_comp]
    rfl
  rw [reassoc_of% hL, hR, ← F.map_comp, map_eq_map (_ ≫ g)]

theorem tw_braid (μa : σ ⋙ σ ≅ 𝟭 C)
    (hθ : ∀ c, θ.hom.app c ≫ θ.hom.app (σ.obj c) = F.map (μa.inv.app c))
    {A A' B W X : C} (u : A ⟶ W ⊗ X) (v : W ⊗ σ.obj X ⟶ B) (v₀ : B ⟶ W ⊗ σ.obj X)
    (u' : A' ⟶ X ⊗ W) (v' : X ⊗ σ.obj W ⟶ σ.obj B) (k : A ⟶ A') :
    F.map k ≫ tw θ u' v' = tw θ u v ≫ θ.hom.app B := by
  have hn := θ.hom.naturality v
  simp only [Functor.comp_map] at hn
  rw [tw, tw, Category.assoc, Category.assoc, hn,
    ← reassoc_of% (twist_braid θ μa hθ W X (v' ≫ σ.map v₀)), ← F.map_comp_assoc,
    ← F.map_comp_assoc, ← F.map_comp, map_eq_map (k ≫ u') (u ≫ (β_ W X).hom),
    map_eq_map (_ ≫ σ.map v) v']

end Thin

end HomotopyQuotient

section Model

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable (M : Type) [CommMonoid M]

instance : SymmetricCategory (Discrete M) where
  symmetry _ _ := Subsingleton.elim _ _

/-- The swap `(a, b) ↦ (b, a)` of `D × D = Discrete (M × M)`, `D = Discrete M`. -/
abbrev sqSwap : Discrete (M × M) ⥤ Discrete (M × M) :=
  Discrete.monoidalFunctor (MulEquiv.prodComm (M := M) (N := M)).toMonoidHom

/-- The tensor product `D × D ⥤ D`. -/
abbrev sqMul : Discrete (M × M) ⥤ Discrete M := Discrete.monoidalFunctor (mulMonoidHom : M × M →* M)

/-- The first inclusion `D ⥤ D × D`, `a ↦ (a, 1)`. -/
abbrev sqInl : Discrete M ⥤ Discrete (M × M) := Discrete.monoidalFunctor (MonoidHom.inl M M)

@[simp] theorem sqSwap_obj_as (X : Discrete (M × M)) : ((sqSwap M).obj X).as = X.as.swap := rfl

@[simp] theorem sqMul_obj_as (X : Discrete (M × M)) :
    ((sqMul M).obj X).as = X.as.1 * X.as.2 := rfl

@[simp] theorem sqInl_obj_as (X : Discrete M) : ((sqInl M).obj X).as = (X.as, 1) := rfl

/-- The swap squares to the identity. -/
def sqSwapSq : sqSwap M ⋙ sqSwap M ≅ 𝟭 (Discrete (M × M)) :=
  Discrete.natIso fun _ => Discrete.eqToIso (by simp)

/-- The braiding `a ⊗ b ≅ b ⊗ a`, as `π ≅ σ ⋙ π`. -/
def sqη : sqMul M ≅ sqSwap M ⋙ sqMul M :=
  Discrete.natIso fun _ => Discrete.eqToIso (by simp [mul_comm])

variable {M}

/-- The object `(a, 1)` of `D × D`. -/
abbrev sqL (a : M) : Discrete (M × M) := ⟨(a, 1)⟩

/-- The morphism of `D × D` between two equal objects. -/
abbrev sqHom {X Y : Discrete (M × M)} (h₁ : X.as.1 = Y.as.1) (h₂ : X.as.2 = Y.as.2) : X ⟶ Y :=
  Discrete.eqToHom (Prod.ext h₁ h₂)

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]

section Lift

variable (F : Discrete (M × M) ⥤ D) [F.Braided] (θ : F ≅ sqSwap M ⋙ F)
  [NatTrans.IsMonoidal θ.hom]

/-- `F(ab, 1) ≅ F(a, 1) ⊗ F(b, 1) ≅ F(a, 1) ⊗ F(1, b) ≅ F(a, b)`. -/
def sqφ : sqMul M ⋙ sqInl M ⋙ F ≅ F :=
  Discrete.natIso fun c => F.mapIso (Discrete.eqToIso (by simp) :
      (sqInl M).obj ((sqMul M).obj c) ≅ sqL c.as.1 ⊗ sqL c.as.2) ≪≫ twist θ _ _ ≪≫
    F.mapIso (Discrete.eqToIso (by simp) : sqL c.as.1 ⊗ (sqSwap M).obj (sqL c.as.2) ≅ c)

theorem sqφ_hom_app (c : Discrete (M × M)) : (sqφ F θ).hom.app c =
    tw θ (sqHom (by simp) (by simp) : (sqInl M).obj ((sqMul M).obj c) ⟶ sqL c.as.1 ⊗ sqL c.as.2)
      (sqHom (by simp) (by simp) : sqL c.as.1 ⊗ (sqSwap M).obj (sqL c.as.2) ⟶ c) := rfl

instance : NatTrans.IsMonoidal (sqφ F θ).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
    simp only [Functor.comp_map, sqφ_hom_app, Category.assoc]
    rw [map_tw, map_tw]
    exact tw_unit θ _ _ (sqHom (by simp) (by simp)) (sqHom (by simp) (by simp))
      (sqHom (by simp) (by simp))
  tensor c c' := by
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    simp only [Functor.comp_map, sqφ_hom_app, Category.assoc]
    rw [map_tw, map_tw]
    exact tw_tensor θ _ _ _ _ _ _ (sqHom (by simp) (by simp)) (sqHom (by simp) (by simp))

theorem sqφ_compat
    (hθ : ∀ c, θ.hom.app c ≫ θ.hom.app ((sqSwap M).obj c) = F.map ((sqSwapSq M).inv.app c))
    (c : Discrete (M × M)) : (sqInl M ⋙ F).map ((sqη M).hom.app c) ≫
      (sqφ F θ).hom.app ((sqSwap M).obj c) = (sqφ F θ).hom.app c ≫ θ.hom.app c := by
  rw [Functor.comp_map, sqφ_hom_app, sqφ_hom_app]
  exact tw_braid θ (sqSwapSq M) hθ _ _ (sqHom (by simp) (by simp)) _ _ _

end Lift

section Unique

variable (L L' : Discrete M ⥤ D) [L.Braided] [L'.Braided] (φ : sqMul M ⋙ L ≅ sqMul M ⋙ L')
  [NatTrans.IsMonoidal φ.hom]

theorem sandwich {X Y Z W : Discrete M} {P P' : D} (f f' : X ⟶ Y) (a : L.obj Y ⟶ P)
    (b : P ⟶ P') (c : P' ⟶ L'.obj Z) (g g' : Z ⟶ W) :
    L.map f ≫ a ≫ b ≫ c ≫ L'.map g = L.map f' ≫ a ≫ b ≫ c ≫ L'.map g' := by
  rw [Subsingleton.elim f f', Subsingleton.elim g g']

theorem sandwich₁ {X Y Z W : Discrete M} (f f' : X ⟶ Y) (a : L.obj Y ⟶ L'.obj Z)
    (g g' : Z ⟶ W) : L.map f ≫ a ≫ L'.map g = L.map f' ≫ a ≫ L'.map g' := by
  rw [Subsingleton.elim f f', Subsingleton.elim g g']

theorem sqT {c c' : Discrete (M × M)} (j : c ⟶ c') (j' : c' ⟶ c) :
    φ.hom.app c = L.map ((sqMul M).map j) ≫ φ.hom.app c' ≫ L'.map ((sqMul M).map j') := by
  have h := φ.hom.naturality j
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h, ← L'.map_comp, ← Functor.map_comp, Subsingleton.elim (j ≫ j') (𝟙 _)]
  simp

theorem sqS (c c' : Discrete (M × M)) : φ.hom.app (c ⊗ c') = L.map (δ (sqMul M) c c') ≫
    δ L _ _ ≫ (φ.hom.app c ⊗ₘ φ.hom.app c') ≫ μ L' _ _ ≫ L'.map (μ (sqMul M) c c') := by
  have h := NatTrans.IsMonoidal.tensor (τ := φ.hom) c c'
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at h
  simp only [Category.assoc] at h
  rw [← h, Functor.Monoidal.δ_μ_assoc, ← L.map_comp_assoc, Functor.Monoidal.δ_μ, L.map_id,
    Category.id_comp]

theorem sqH (hφ : ∀ c, L.map ((sqη M).hom.app c) ≫ φ.hom.app ((sqSwap M).obj c) =
      φ.hom.app c ≫ L'.map ((sqη M).hom.app c))
    (c : Discrete (M × M)) (k : (sqMul M).obj ((sqSwap M).obj c) ⟶ (sqMul M).obj c) :
    φ.hom.app ((sqSwap M).obj c) = L.map k ≫ φ.hom.app c ≫ L'.map ((sqη M).hom.app c) := by
  rw [← hφ, ← L.map_comp_assoc, Subsingleton.elim (k ≫ _) (𝟙 _), L.map_id, Category.id_comp]

theorem sqK (hφ : ∀ c, L.map ((sqη M).hom.app c) ≫ φ.hom.app ((sqSwap M).obj c) =
      φ.hom.app c ≫ L'.map ((sqη M).hom.app c)) (a b : M)
    (x : (sqMul M).obj ⟨(a, b)⟩ ⟶ (sqMul M).obj (sqL (a * b)))
    (y : (sqMul M).obj (sqL (a * b)) ⟶ (sqMul M).obj ⟨(a, b)⟩) :
    φ.hom.app ⟨(a, b)⟩ = L.map x ≫ φ.hom.app (sqL (a * b)) ≫ L'.map y := by
  rw [sqT L L' φ (sqHom (by simp) (by simp) :
      (⟨(a, b)⟩ : Discrete (M × M)) ⟶ sqL a ⊗ (sqSwap M).obj (sqL b)) (sqHom (by simp) (by simp)),
    sqT L L' φ (sqHom (by simp) (by simp) : sqL (a * b) ⟶ sqL a ⊗ sqL b)
      (sqHom (by simp) (by simp)),
    sqS L L' φ, sqS L L' φ, sqH L L' φ hφ (sqL b) (Discrete.eqToHom (by simp))]
  have e1 : ∀ (k : (sqMul M).obj ((sqSwap M).obj (sqL b)) ⟶ (sqMul M).obj (sqL b)),
      φ.hom.app (sqL a) ⊗ₘ (L.map k ≫ φ.hom.app (sqL b) ≫ L'.map ((sqη M).hom.app (sqL b))) =
      (_ ◁ L.map k) ≫ (φ.hom.app (sqL a) ⊗ₘ φ.hom.app (sqL b)) ≫
        (_ ◁ L'.map ((sqη M).hom.app (sqL b))) := by
    intro k
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [e1]
  simp only [Category.assoc, Functor.comp_obj]
  rw [δ_natural_right_assoc, μ_natural_right_assoc]
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
  apply sandwich

/-- The monoidal isomorphism `L ≅ L'` induced by `φ`: at `m`, `φ` at `(m, 1)`. -/
def sqψ : L ≅ L' :=
  Discrete.natIso fun m => L.mapIso (Discrete.eqToIso (by simp) : m ≅ (sqMul M).obj (sqL m.as)) ≪≫
    φ.app (sqL m.as) ≪≫ L'.mapIso (Discrete.eqToIso (by simp))

theorem sqψ_hom_app (m : Discrete M) : (sqψ L L' φ).hom.app m =
    L.map (Discrete.eqToHom (by simp) : m ⟶ (sqMul M).obj (sqL m.as)) ≫ φ.hom.app (sqL m.as) ≫
      L'.map (Discrete.eqToHom (by simp)) := rfl

instance : NatTrans.IsMonoidal (sqψ L L' φ).hom where
  unit := by
    have hu := NatTrans.IsMonoidal.unit (τ := φ.hom)
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc] at hu
    rw [sqψ_hom_app, sqT L L' φ (sqHom (by simp) (by simp) : sqL (𝟙_ (Discrete M)).as ⟶ 𝟙_ _)
      (sqHom (by simp) (by simp))]
    simp only [Category.assoc, ← Functor.map_comp_assoc]
    rw [Subsingleton.elim (_ ≫ _ : _ ⟶ _) (ε (sqMul M)), reassoc_of% hu, ← L'.map_comp,
      ← L'.map_comp, Subsingleton.elim (_ ≫ _ : _ ⟶ _) (𝟙 _), L'.map_id, Category.comp_id]
  tensor m n := by
    rw [sqψ_hom_app, sqψ_hom_app, sqψ_hom_app, sqT L L' φ (sqHom (by simp) (by simp) :
      sqL (m ⊗ n).as ⟶ sqL m.as ⊗ sqL n.as) (sqHom (by simp) (by simp)), sqS L L' φ]
    simp only [Category.assoc, ← Functor.map_comp_assoc]
    rw [Subsingleton.elim (_ ≫ _ : _ ⟶ _) ((Discrete.eqToHom (by simp) :
        m ⟶ (sqMul M).obj (sqL m.as)) ⊗ₘ (Discrete.eqToHom (by simp) :
        n ⟶ (sqMul M).obj (sqL n.as))), ← μ_natural_assoc, Functor.Monoidal.μ_δ_assoc,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc, μ_natural, ← Functor.map_comp]
    congr 4
    exact Subsingleton.elim _ _

theorem sqψ_app_π (hφ : ∀ c, L.map ((sqη M).hom.app c) ≫ φ.hom.app ((sqSwap M).obj c) =
      φ.hom.app c ≫ L'.map ((sqη M).hom.app c)) (c : Discrete (M × M)) :
    (sqψ L L' φ).hom.app ((sqMul M).obj c) = φ.hom.app c := by
  obtain ⟨⟨a, b⟩⟩ := c
  rw [sqψ_hom_app, sqK L L' φ hφ a b (Discrete.eqToHom (by simp)) (Discrete.eqToHom (by simp))]
  exact sandwich₁ L L' _ _ _ _ _

end Unique

end Model

end CategoryTheory.SwapQuotientPrep

namespace CategoryTheory.HomotopyQuotientZ2

open SwapQuotientPrep MonoidalCategory

/-- The homotopy quotient of `D × D` (`D = Discrete M`, symmetric monoidal) by the swap action:
`(D × D)_hZ/2 ≃ D`, with `π = ⊗ : D × D ⥤ D` and `η` the braiding `a ⊗ b ≅ b ⊗ a`. A
homotopy-invariant `(F, θ)` factors through `L = F(-, 1)`, via
`F(ab, 1) ≅ F(a, 1) ⊗ F(b, 1) ≅ F(a, 1) ⊗ F(1, b) ≅ F(a, b)` (using `θ` on the second factor).
Catalogue: qt-def-homotopy-quotient-of-a-symmetric-monoidal-category-by-z-2. -/
def swapQuotient (M : Type) [CommMonoid M] : HomotopyQuotientZ2 (sqSwap M) (sqSwapSq M) where
  Q := Discrete M
  π := sqMul M
  η := sqη M
  isMonoidal_η := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  cocycle _ := Subsingleton.elim _ _
  lift _ _ _ _ F _ θ _ hθ := ⟨sqInl M ⋙ F, inferInstance, sqφ F θ, inferInstance, sqφ_compat F θ hθ⟩
  unique _ _ _ _ L L' _ _ φ _ hφ := by
    refine ⟨sqψ L L' φ, ⟨inferInstance, sqψ_app_π L L' φ hφ⟩, fun ψ hψ => ?_⟩
    ext m
    have h := ψ.hom.naturality (Discrete.eqToHom (by simp) : m ⟶ (sqMul M).obj (sqL m.as))
    rw [sqψ_hom_app, ← hψ.2 (sqL m.as), reassoc_of% h, ← L'.map_comp,
      Subsingleton.elim (_ ≫ _ : _ ⟶ _) (𝟙 _), L'.map_id, Category.comp_id]

/-- Nondegenerate example: `(D × D)_hZ/2 ≃ D` for `D` the discrete symmetric monoidal category
of the free commutative monoid `Multiplicative ℕ`, `σ` the swap `(a, b) ↦ (b, a)` (a
non-identity involution of infinitely many objects), `π` the multiplication (not injective on
objects).
Catalogue: qt-def-homotopy-quotient-of-a-symmetric-monoidal-category-by-z-2. -/
def natSq_prepWitness :
    HomotopyQuotientZ2 (sqSwap (Multiplicative ℕ)) (sqSwapSq (Multiplicative ℕ)) :=
  swapQuotient (Multiplicative ℕ)

end CategoryTheory.HomotopyQuotientZ2

