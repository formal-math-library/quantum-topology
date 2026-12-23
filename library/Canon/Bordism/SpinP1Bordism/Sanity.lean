/-
Tests of surfaces and bordisms with a spin structure and a p₁-structure.
-/
import Canon.Bordism.P1.Cylinder
import Canon.Bordism.P1.DisjointUnion
import Canon.Bordism.SpinP1Bordism
import Canon.Bordism.SpinBordism.Sanity
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Lemmas.Bordism.P1.Equiv
import Canon.Lemmas.Bordism.P1.Exchange
import Canon.Lemmas.Bordism.P1.Framing
import Canon.Lemmas.Bordism.P1.GluingAssoc
import Canon.Lemmas.Bordism.SpinP1.Evaluation
import Canon.Lemmas.Bordism.SpinP1.Forget
import Canon.Lemmas.Bordism.SpinP1.Isotopy
import Canon.Lemmas.FurtherTheory.SphereSpin
import Canon.Lemmas.Manifold.P1Sphere
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Manifold.RigidSpinClasses
import Canon.Lemmas.SpinTQFT.P1.CanonicalMaps
import Canon.Lemmas.SpinTQFT.Rigid.BordismSum
import Canon.Bordism.SpinP1Bordism.Surface.Sanity
import Canon.Lemmas.Supplements.SpinP1.DisjointUnion
import Canon.Lemmas.Supplements.SpinP1.GluingAssoc
import Canon.Lemmas.Supplements.SpinP1.GluingUnit
import Canon.Lemmas.SpinTQFT.Rigid.EndFlip
import Canon.Lemmas.Supplements.SpinP1.SphereClasses
import Canon.Manifold.Models.QuaternionFramingNumber

/-!
# Tests of spin bordisms with p₁-structure

* Mapping cylinders: there is one exactly when the diffeomorphism carries both structures of the one
  surface to those of the other; any two of one diffeomorphism represent the same morphism, and
  there is none from the 2-sphere to the one with a turned p₁-structure.
* The mapping class group: mapping cylinders compose as the diffeomorphisms do, the product cylinder
  is the identity on either side, isotopic diffeomorphisms give the same morphism, and only
  homotopic ones do.
* Equivalence: it is an equivalence relation, and an equivalence carries the one spin structure to
  the other; a homotopy of the p₁-structure relative to the ends does not change the morphism; the
  exchange of two copies of the 2-sphere is not the identity.
* Gluings and disjoint unions: they exist, and the pieces determine them up to isomorphism relative
  to the ends; the morphisms of the pieces determine that of a gluing.
* Evaluations: they are the product cylinders with the outgoing end turned into an incoming one;
  every surface has one and is determined by it; on the reversed surface its p₁-structure is that of
  the surface with the line turned around.
* Closed manifolds: every closed connected spin 3-manifold with a p₁-structure, such as the 3-sphere
  with that of its quaternion framing, is a bordism from the empty surface to itself, and the
  bordisms that represent its morphism are those that are this manifold with these structures; along
  one diffeomorphism the bordism fixes the spin structure, and the p₁-structure up to homotopy.
-/

noncomputable section

namespace BordismB.SpinP1BordismSanity

open Manifold Manifold.OrientedFrameBundle Module
open scoped Manifold ContDiff

/-! ### Product cylinders -/

/-- The 2-sphere with a spin structure and the p₁-structure of its embedding in space. -/
def sphere : SpinP1Surface :=
  ⟨{ carrier := P1Sphere.S2, orientation := sphereOrientation 2 }, P1Sphere.sphere,
    Sphere.nonempty_rigidSpinStructure.some⟩

/-- The p₁-structure of the 2-sphere carries a multiple of the line and a tangent vector to their
sum in space. -/
theorem toFun_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) x) (i : Fin 3) :
    sphere.p1Structure.toFun x u i = ((u.1 0 • (x : EuclideanSpace ℝ (Fin 3)) +
      mvfderiv (𝓡 2) (Subtype.val : _ → EuclideanSpace ℝ (Fin 3)) x u.2) i : ℝ) :=
  rfl

/-- Over every surface with both structures there is a product cylinder. -/
theorem exists_cylinder (S : SpinP1Surface)
    (hf : S.manifold.orientation.Preserves S.manifold.orientation
      (Diffeomorph.refl (𝓡 2) S.manifold.carrier ∞)) :
    ∃ W : SpinP1Bordism S S, W.IsMappingCylinder (Diffeomorph.refl _ _ _) hf := by
  obtain ⟨q, hq⟩ := exists_isProductSpin S.spin
  let C := P1Cobordism.cylinder S.toP1Surface
  exact ⟨_, C.p1Structure, q, C.restrict_inCollar, C.restrict_outCollar,
    hq.isSpinRestriction_inCollar, hq.isSpinRestriction_outCollar, fun _ _ => rfl, hq, rfl⟩

/-- Two mapping cylinders of one diffeomorphism, such as two product cylinders over one surface,
represent the same morphism. -/
theorem equiv_of_isMappingCylinder {S T : SpinP1Surface} {W W' : SpinP1Bordism S T}
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    {hf : S.manifold.orientation.Preserves T.manifold.orientation f}
    (h : W.IsMappingCylinder f hf) (h' : W'.IsMappingCylinder f hf) : W.Equiv W' :=
  h.equiv h'

/-- Bordisms that differ by a homotopy of the p₁-structure relative to the boundary represent the
same morphism. -/
theorem equiv_of_homotopic {S T : SpinP1Surface} (W : SpinP1Bordism S T)
    {β : P1Lift W.bordism.orientation 0} (h : W.p1Structure.Homotopic β) (h₀ h₁) :
    W.Equiv ⟨W.bordism, β, h₀, h₁, W.spin, W.spin_inCollar, W.spin_outCollar⟩ :=
  SpinP1Bordism.equiv_of_homotopic W h (RigidSpinStructure.isPullback_id _ _) h₀ h₁ _ _

/-- Representing the same morphism implies so without the spin structures. -/
theorem equiv_toP1Cobordism {S T : SpinP1Surface} {W W' : SpinP1Bordism S T} (h : W.Equiv W') :
    P1Cobordism.Equiv (M := ⟨S.manifold, S.p1Structure⟩) (N := ⟨T.manifold, T.p1Structure⟩)
      ⟨W.bordism, W.p1Structure, W.p1_inCollar, W.p1_outCollar⟩
      ⟨W'.bordism, W'.p1Structure, W'.p1_inCollar, W'.p1_outCollar⟩ := by
  obtain ⟨ψ, hψ, hin, hout, -, β, hβ, hβ'⟩ := h
  exact ⟨ψ, hψ, hin, hout, β, hβ', hβ⟩

/-- **Representing the same morphism is an equivalence relation.** -/
theorem equivalence_equiv (S T : SpinP1Surface) :
    Equivalence (SpinP1Bordism.Equiv (S := S) (T := T)) :=
  ⟨.refl, .symm, .trans⟩

/-- **An equivalence carries the one spin structure to the other**: it is a diffeomorphism along
which both have the same value on every closed path of frames and on every path between frames of
the ends. -/
theorem exists_toFun_eq_of_equiv {S T : SpinP1Surface} {W W' : SpinP1Bordism S T}
    (h : W.Equiv W') : ∃ ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier,
      ∀ (a b : OrientedFrameBundle W.bordism.orientation) (γ : Path a b),
        (a = b ∨ a ∈ W.bordism.endFrames ∧ b ∈ W.bordism.endFrames) →
          ∃ (a' b' : OrientedFrameBundle W'.bordism.orientation) (γ' : Path a' b'),
            (∀ t, IsImageFrame ψ (γ t) (γ' t)) ∧ W.spin.toFun γ = W'.spin.toFun γ' := by
  obtain ⟨ψ, -, -, -, ⟨k, hk, h⟩, -⟩ := h
  refine ⟨ψ, fun a b γ hab => ?_⟩
  obtain ⟨a', b', γ', hγ, e⟩ := h a b γ
  refine ⟨a', b', γ', hγ, e.trans ?_⟩
  rcases hab with rfl | ⟨ha, hb⟩
  · rw [mul_right_comm, Int.units_mul_self, one_mul]
  · rw [hk a ha, hk b hb, one_mul, mul_one]

/-- There is a mapping cylinder of a diffeomorphism exactly when it carries both structures of the
one surface to those of the other. -/
theorem exists_isMappingCylinder_iff {S T : SpinP1Surface}
    (f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier)
    (hf : S.manifold.orientation.Preserves T.manifold.orientation f) :
    (∃ W : SpinP1Bordism S T, W.IsMappingCylinder f hf) ↔
      S.spin.IsPullback f T.spin Set.univ ∧ S.p1Structure.IsPullback f T.p1Structure :=
  ⟨fun ⟨_, h⟩ => h.isPullback, fun h =>
    ⟨_, SpinP1Bordism.isMappingCylinder_relabelIn_cylinder hf h⟩⟩

/-- The p₁-structure of an end counts: there is no mapping cylinder of the identity from the
2-sphere to the 2-sphere with its p₁-structure turned by a constant matrix. -/
theorem not_exists_isMappingCylinder_turned {α : P1Lift sphere.manifold.orientation 1}
    (hα : ∀ y u, α.toFun y u = (Matrix.diagonal ![Complex.I, -Complex.I, 1]).mulVec
      (sphere.p1Structure.toFun y u)) (hf) :
    ¬ ∃ W : SpinP1Bordism sphere ⟨sphere.manifold, α, sphere.spin⟩,
      W.IsMappingCylinder (Diffeomorph.refl _ _ _) hf := by
  intro h
  let e : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2) := (Pi.single 0 1, 0)
  have h1 : P1Sphere.sphere.toFun P1Sphere.pole e 0 = 1 := by
    refine (congrFun (P1Sphere.sphere_apply P1Sphere.pole (Pi.single 0 1) 0) 0).trans ?_
    rw [map_zero]
    simp [P1Sphere.toC, P1Sphere.pole]
  have h2 := congrFun (((exists_isMappingCylinder_iff _ hf).1 h).2 P1Sphere.pole e) 0
  have h3 : P1Sphere.sphere.toFun P1Sphere.pole e 0 = ((Matrix.diagonal
      ![Complex.I, -Complex.I, 1]).mulVec (P1Sphere.sphere.toFun P1Sphere.pole e)) 0 := by
    refine h2.trans ((congrFun (hα P1Sphere.pole _) 0).trans (congrArg (fun v =>
      ((Matrix.diagonal ![Complex.I, -Complex.I, 1]).mulVec
        (P1Sphere.sphere.toFun P1Sphere.pole v)) 0) (Prod.ext rfl ?_)))
    exact (mfderiv (𝓡 2) (𝓡 2) (id : P1Sphere.S2 → P1Sphere.S2) P1Sphere.pole).map_zero
  rw [Matrix.mulVec_diagonal, h1] at h3
  exact absurd (congrArg Complex.re h3) (by simp)

/-! ### The ends -/

/-- Bordisms that represent the same morphism connect the same points of the two ends. -/
theorem joined_iff_of_equiv {S T : SpinP1Surface} {W W' : SpinP1Bordism S T} (h : W.Equiv W')
    (x : S.manifold.carrier) (y : T.manifold.carrier) :
    Joined (W.bordism.inCollar (halfLineMk 0, x)) (W.bordism.outCollar (halfLineMk 0, y)) ↔
      Joined (W'.bordism.inCollar (halfLineMk 0, x)) (W'.bordism.outCollar (halfLineMk 0, y)) := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, -⟩ := h
  have h0 : halfLineCoord (halfLineMk 0) = 0 := by simp
  rw [← hin (halfLineMk 0, x) (h0.trans_lt hε), ← hout (halfLineMk 0, y) (h0.trans_lt hε')]
  exact ⟨fun h => h.map ψ.continuous, fun h => by simpa using h.map ψ.symm.continuous⟩

/-- **The parametrisations of the ends count**: the mapping cylinder of the exchange of two spheres
does not represent the identity. -/
theorem exists_not_equiv : ∃ (S : SpinP1Surface) (f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    S.manifold.carrier) (hf : _) (hid : _) (W W' : SpinP1Bordism S S),
      W.IsMappingCylinder (Diffeomorph.refl _ _ _) hid ∧ W'.IsMappingCylinder f hf ∧
        ¬ W.Equiv W' := by
  obtain ⟨M, σ, f, hf, hσ, -, x, hx⟩ := exists_exchange
  let S : SpinP1Surface := ⟨M.manifold, M.p1Structure, σ⟩
  obtain ⟨W, hW⟩ := exists_cylinder S fun x => S.manifold.orientation.preservesAt_id x
  obtain ⟨W', hW'⟩ := (exists_isMappingCylinder_iff (S := S) (T := S) f hf.orientation).2
    ⟨hσ, fun y u => (hf.p1Structure y u).symm⟩
  refine ⟨S, f, hf.orientation, _, W, W', hW, hW', fun h => hx ?_⟩
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := hW
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := hW'
  exact (joined_cylinder_iff M.manifold (f x) x).1 ((joined_iff_of_equiv h x x).1
    ((joined_cylinder_iff M.manifold x x).2 (Joined.refl x)))

/-! ### The mapping class group -/

/-- The bordism of a mapping cylinder represents the morphism of the diffeomorphism. -/
theorem mk_bordism_of_isMappingCylinder {S T : SpinP1Surface} {W : SpinP1Bordism S T}
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    {hf : S.manifold.orientation.Preserves T.manifold.orientation f}
    (h : W.IsMappingCylinder f hf) : Hom.mk W.bordism = Hom.ofDiffeo f hf := by
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := h
  exact (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)).symm

/-- **Mapping cylinders compose as the diffeomorphisms do**: a gluing of those of `f` and `g`
represents the morphism of that of `g ∘ f`, with both structures. -/
theorem equiv_of_isGluing_isMappingCylinder {S T U : SpinP1Surface}
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    {g : T.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.manifold.carrier}
    {hf : S.manifold.orientation.Preserves T.manifold.orientation f}
    {hg : T.manifold.orientation.Preserves U.manifold.orientation g}
    {hfg : S.manifold.orientation.Preserves U.manifold.orientation (f.trans g)}
    {W₁ : SpinP1Bordism S T} {W₂ : SpinP1Bordism T U} {X W : SpinP1Bordism S U} {j₁ j₂}
    (h₁ : W₁.IsMappingCylinder f hf) (h₂ : W₂.IsMappingCylinder g hg)
    (hX : W₁.IsGluing W₂ X j₁ j₂) (h : W.IsMappingCylinder (f.trans g) hfg) : X.Equiv W :=
  h₁.equiv_of_isGluing h₂ hX h

/-- **The product cylinder is the identity morphism**: gluing it to the source of a bordism does not
change the morphism. -/
theorem equiv_of_isGluing_refl {S T : SpinP1Surface} {W : SpinP1Bordism S T}
    {C : SpinP1Bordism S S} {hS} (hC : C.IsMappingCylinder (Diffeomorph.refl _ _ _) hS)
    {X : SpinP1Bordism S T} {j₁ j₂} (hX : C.IsGluing W X j₁ j₂) : X.Equiv W := by
  obtain ⟨X', _, _, hX', eX⟩ := W.exists_isGluing_cylinder
  exact (hX.equiv_of_equiv hX' (hC.equiv (SpinP1Bordism.isMappingCylinder_cylinder S))
    (.refl W)).trans eX

/-- Nor does gluing it to the target. -/
theorem equiv_of_isGluing_refl_right {S T : SpinP1Surface} {W : SpinP1Bordism S T}
    {D : SpinP1Bordism T T} {hT} (hD : D.IsMappingCylinder (Diffeomorph.refl _ _ _) hT)
    {Y : SpinP1Bordism S T} {k₁ k₂} (hY : W.IsGluing D Y k₁ k₂) : Y.Equiv W := by
  obtain ⟨Y', _, _, hY', eY⟩ := W.exists_isGluing_self_cylinder
  exact (hY.equiv_of_equiv hY' (.refl W)
    (hD.equiv (SpinP1Bordism.isMappingCylinder_cylinder T))).trans eY

/-- **The mapping cylinder depends on the diffeomorphism only up to isotopy**: those of the first
and the last stage of an isotopy represent the same morphism, if every stage carries the
p₁-structure, and the frames that the isotopy moves do not change their sign. -/
theorem equiv_of_isotopy {S T : SpinP1Surface}
    {F : ℝ → ClosedOrientedManifold.OrientedDiffeo S.manifold T.manifold}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.manifold.carrier => (F p.1).1 p.2)
    (hα : ∀ t, S.p1Structure.IsPullback (F t).1 T.p1Structure)
    (hσ : ∀ p {a b : OrientedFrameBundle T.manifold.orientation} (γ : Path a b),
      (∀ t : unitInterval, γ t = push (F t).2 ((F t).1.contMDiff.of_le (by simp)) p) →
        T.spin.toFun γ = 1)
    {W W' : SpinP1Bordism S T} (h : W.IsMappingCylinder (F 0).1 (F 0).2)
    (h' : W'.IsMappingCylinder (F 1).1 (F 1).2) : W.Equiv W' :=
  h.equiv_of_isotopy hF hα hσ h'

/-- Without the two structures it depends on the diffeomorphism only up to isotopy as well. -/
theorem mk_bordism_eq_of_isotopic {S T : SpinP1Surface} {W W' : SpinP1Bordism S T}
    {F G : ClosedOrientedManifold.OrientedDiffeo S.manifold T.manifold}
    (h : W.IsMappingCylinder F.1 F.2) (h' : W'.IsMappingCylinder G.1 G.2) (hi : F.Isotopic G) :
    Hom.mk W.bordism = Hom.mk W'.bordism :=
  (mk_bordism_of_isMappingCylinder h).trans
    (hi.ofDiffeo_eq.trans (mk_bordism_of_isMappingCylinder h').symm)

/-- **The morphism of a mapping cylinder knows the mapping class**: diffeomorphisms whose mapping
cylinders represent the same morphism are homotopic. -/
theorem homotopic_of_equiv {S T : SpinP1Surface} {W W' : SpinP1Bordism S T}
    {f g : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    {hf : S.manifold.orientation.Preserves T.manifold.orientation f}
    {hg : S.manifold.orientation.Preserves T.manifold.orientation g}
    (h : W.IsMappingCylinder f hf) (h' : W'.IsMappingCylinder g hg) (e : W.Equiv W') :
    (f.toHomeomorph : C(S.manifold.carrier, T.manifold.carrier)).Homotopic g.toHomeomorph := by
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := h'
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, -⟩ := e
  have h0 : halfLineCoord (halfLineMk 0) = 0 := by simp
  let Φ := cylinderDiffeomorph T.manifold
  have hin₀ : ∀ y, Φ.symm (0, y) = (cylinder T.manifold).inCollar (halfLineMk 0, y) := fun y =>
    Φ.injective ((Φ.apply_symm_apply _).trans (Prod.ext (Subtype.ext
      ((cylinderInCollar_fst_eq_zero_iff _).2 h0).symm) rfl))
  have hout₁ : ∀ y, Φ.symm (1, y) = (cylinder T.manifold).outCollar (halfLineMk 0, y) := fun y =>
    Φ.injective ((Φ.apply_symm_apply _).trans (Prod.ext (Subtype.ext
      ((cylinderOutCollar_fst_eq_one_iff _).2 h0).symm) rfl))
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => (Φ (ψ (Φ.symm (q.1, f q.2)))).2, ?_⟩,
    fun x => ?_, fun x => ?_⟩⟩
  · exact continuous_snd.comp (Φ.continuous.comp (ψ.continuous.comp (Φ.symm.continuous.comp
      (continuous_fst.prodMk (f.continuous.comp continuous_snd)))))
  · exact (congrArg (fun w => (Φ (ψ w)).2) (hin₀ (f x))).trans
      (congrArg (fun w => (Φ w).2) (hin (halfLineMk 0, x) (h0.trans_lt hε)))
  · exact (congrArg (fun w => (Φ (ψ w)).2) (hout₁ (f x))).trans
      (congrArg (fun w => (Φ w).2) (hout (halfLineMk 0, f x) (h0.trans_lt hδ)))

/-! ### Gluing -/

/-- Any two composable bordisms have a gluing. -/
theorem exists_isGluing {S S' S'' : SpinP1Surface} (W₁ : SpinP1Bordism S S')
    (W₂ : SpinP1Bordism S' S'') :
    ∃ (X : SpinP1Bordism S S'') (j₁ : _) (j₂ : _), W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨X, j₁, j₂, h⟩ := SpinBordismSanity.exists_isGluing W₁.toSpinBordism W₂.toSpinBordism
  obtain ⟨β, h₀, h₁, hβ⟩ := W₁.toP1Cobordism.exists_isGluing W₂.toP1Cobordism h.1
  exact ⟨⟨X.toBordismB, β, h₀, h₁, X.spin, X.restricts_in, X.restricts_out⟩, j₁, j₂,
    SpinP1Bordism.isGluing_iff.2 ⟨hβ, h⟩⟩

/-- **A gluing is determined by its pieces**: two pairs of structures on one gluing of bordisms give
the same p₁-structure up to homotopy and the same spin structure up to isomorphism, both relative to
the ends. -/
theorem homotopic_and_isPullback_of_isGluing {S S' S'' : SpinP1Surface} {W₁ : SpinP1Bordism S S'}
    {W₂ : SpinP1Bordism S' S''} {X : SpinP1Bordism S S''} {j₁ j₂}
    {β : P1Lift X.bordism.orientation 0} {q : RigidSpinStructure X.bordism.orientation}
    {h₀ h₁ h₂ h₃} (h : W₁.IsGluing W₂ X j₁ j₂)
    (h' : W₁.IsGluing W₂ ⟨X.bordism, β, h₀, h₁, q, h₂, h₃⟩ j₁ j₂) :
    X.p1Structure.Homotopic β ∧ q.IsPullback id X.spin X.bordism.endFrames := by
  have he := P1Lift.homotopic_equivalence (o := X.bordism.orientation) (k := 0)
  obtain ⟨⟨hb, φ, hφ, hφ₁, hφ₂⟩, -⟩ := SpinP1Bordism.isGluing_iff.1 h
  obtain ⟨⟨-, φ', hφ', hφ₁', hφ₂'⟩, -, hs₁', hs₂'⟩ := SpinP1Bordism.isGluing_iff.1 h'
  refine ⟨?_, ?_⟩
  · obtain ⟨_, -, hu⟩ := hb.existsUnique_p1Structure W₁.p1Structure W₂.p1Structure fun y u =>
      (W₁.p1_outCollar y u).trans (W₂.p1_inCollar y u).symm
    rw [hu φ ⟨hφ₁, hφ₂⟩, ← hu φ' ⟨hφ₁', hφ₂'⟩] at hφ
    exact he.trans hφ (he.symm hφ')
  · exact h.1.isPullback_id hs₁' hs₂'

/-- **Composition is defined on morphisms**: gluings of bordisms that represent the same morphisms
represent the same morphism. -/
theorem equiv_of_isGluing {S S' S'' : SpinP1Surface} {W₁ W₁' : SpinP1Bordism S S'}
    {W₂ W₂' : SpinP1Bordism S' S''} {X X' : SpinP1Bordism S S''} {j₁ j₂ j₁' j₂'}
    (h : W₁.IsGluing W₂ X j₁ j₂) (h' : W₁'.IsGluing W₂' X' j₁' j₂') (e₁ : W₁.Equiv W₁')
    (e₂ : W₂.Equiv W₂') : X.Equiv X' :=
  h.equiv_of_equiv h' e₁ e₂

/-- The p₁-structure of a gluing counts up to homotopy relative to the ends. -/
theorem isGluing_of_homotopic {S S' S'' : SpinP1Surface} {W₁ : SpinP1Bordism S S'}
    {W₂ : SpinP1Bordism S' S''} {X : SpinP1Bordism S S''} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂)
    {β : P1Lift X.bordism.orientation 0} (hβ : X.p1Structure.Homotopic β) (h₀ h₁) :
    W₁.IsGluing W₂ ⟨X.bordism, β, h₀, h₁, X.spin, X.spin_inCollar, X.spin_outCollar⟩ j₁ j₂ := by
  have he := P1Lift.homotopic_equivalence (o := X.bordism.orientation) (k := 0)
  obtain ⟨h, γ, hγ, h'⟩ := h
  exact ⟨h, γ, he.trans (he.symm hβ) hγ, h'⟩

/-- A gluing is one of spin bordisms and one of bordisms with p₁-structure. -/
theorem isGluing_iff {S S' S'' : SpinP1Surface} {W₁ : SpinP1Bordism S S'}
    {W₂ : SpinP1Bordism S' S''} {X : SpinP1Bordism S S''} {j₁ j₂} :
    W₁.IsGluing W₂ X j₁ j₂ ↔ W₁.toSpinBordism.IsGluing W₂.toSpinBordism X.toSpinBordism j₁ j₂ ∧
      P1Cobordism.IsGluing (M := ⟨S.manifold, S.p1Structure⟩) (N := ⟨S'.manifold, S'.p1Structure⟩)
        (P := ⟨S''.manifold, S''.p1Structure⟩)
        ⟨W₁.bordism, W₁.p1Structure, W₁.p1_inCollar, W₁.p1_outCollar⟩
        ⟨W₂.bordism, W₂.p1Structure, W₂.p1_inCollar, W₂.p1_outCollar⟩
        ⟨X.bordism, X.p1Structure, X.p1_inCollar, X.p1_outCollar⟩ j₁ j₂ :=
  SpinP1Bordism.isGluing_iff.trans and_comm

/-! ### Evaluations -/

/-- Every surface has an evaluation: its cylinder pairs the reversed surface with it. -/
theorem exists_isEvaluation (S : SpinP1Surface) :
    ∃ (αbar : _) (σbar : _) (α : _) (σ : _)
      (_ : SpinP1Surface.IsSum ⟨S.manifold.reverse, αbar, σbar⟩ S σ α) (W : _),
      S.IsEvaluation (α := α) (σ := σ) W := by
  obtain ⟨⟨σ, α⟩, h, -⟩ := existsUnique_isSum
    ⟨S.manifold.reverse, S.p1Structure.reverse, reverseSpin S.spin⟩ S
  exact ⟨_, _, α, σ, h, SpinP1Surface.exists_isEvaluation h⟩

/-- The bordism `W` is `C`, a bordism from `S` to itself, with the outgoing end turned into an
incoming one: the same manifold with the same structures. -/
def IsTurned {S : SpinP1Surface} {α σ} (C : SpinP1Bordism S S)
    (W : SpinP1Bordism ⟨S.manifold.reverse.sum S.manifold, α, σ⟩ SpinP1Surface.empty) : Prop :=
  ∃ h₀ h₁ h₂ h₃, W = ⟨C.bordism.bendOut, C.p1Structure, h₀, h₁, C.spin, h₂, h₃⟩

/-- **An evaluation is an identity morphism turned round**: the evaluations of `S` are the product
cylinders over `S` with the outgoing end turned into an incoming one. -/
theorem isEvaluation_iff_exists_cylinder {S : SpinP1Surface} {α σ}
    {W : SpinP1Bordism ⟨S.manifold.reverse.sum S.manifold, α, σ⟩ SpinP1Surface.empty} (hS) :
    S.IsEvaluation W ↔ ∃ C : SpinP1Bordism S S,
      C.IsMappingCylinder (Diffeomorph.refl _ _ _) hS ∧ IsTurned C W := by
  constructor
  · rintro ⟨β, q, h₀, h₁, h₂, h₃, hβ, hq, rfl⟩
    let C := P1Cobordism.cylinder S.toP1Surface
    obtain rfl : β = C.p1Structure := P1Lift.ext_toFun (funext fun w => LinearMap.ext (hβ w))
    exact ⟨_, ⟨C.p1Structure, q, C.restrict_inCollar, C.restrict_outCollar,
      hq.isSpinRestriction_inCollar, hq.isSpinRestriction_outCollar, hβ, hq, rfl⟩,
      h₀, h₁, h₂, h₃, rfl⟩
  · rintro ⟨_, ⟨β, q, _, _, _, _, hβ, hq, rfl⟩, h₀, h₁, h₂, h₃, rfl⟩
    exact ⟨β, q, h₀, h₁, h₂, h₃, hβ, hq, rfl⟩

/-- A bordism is the evaluation of one surface only. -/
theorem eq_of_isEvaluation {S : SpinP1Surface} {α σ W} (h : S.IsEvaluation (α := α) (σ := σ) W)
    {α' : P1Lift S.manifold.orientation 1} {σ' : RigidSpinStructure S.manifold.orientation}
    (h' : SpinP1Surface.IsEvaluation ⟨S.manifold, α', σ'⟩ W) :
    α' = S.p1Structure ∧ σ' = S.spin :=
  ⟨P1Lift.ext_toFun (funext fun y => LinearMap.ext fun u =>
    (h'.isPullback.2 y u).trans (h.isPullback.2 y u).symm),
    (h'.isPullback_spin.comap_eq (Orientation.preserves_inr _ _) ContMDiff.inr).symm.trans
      (h.isPullback_spin.comap_eq _ _)⟩

/-- On the reversed surface the p₁-structure of an evaluation is that of the surface with the line
turned around. -/
theorem toFun_of_isEvaluation {S : SpinP1Surface} {αbar σbar α σ W}
    (h : SpinP1Surface.IsSum ⟨S.manifold.reverse, αbar, σbar⟩ S σ α)
    (hW : S.IsEvaluation (α := α) (σ := σ) W) (y : S.manifold.carrier)
    (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    αbar.toFun y u = S.p1Structure.toFun y (-u.1, u.2) :=
  (h.2.1 y u).trans (hW.isPullback.1 y u).symm

/-! ### Disjoint unions of bordisms -/

/-- Any two bordisms have a disjoint union, over disjoint unions of their ends. -/
theorem exists_isSum {S T S' T' : SpinP1Surface} (W : SpinP1Bordism S T) (W' : SpinP1Bordism S' T')
    {σ₀ α₀ σ₁ α₁} (h₀ : S.IsSum S' σ₀ α₀) (h₁ : T.IsSum T' σ₁ α₁) :
    ∃ X, W.IsSum W' (σ₀ := σ₀) (α₀ := α₀) (σ₁ := σ₁) (α₁ := α₁) X := by
  obtain ⟨q, h₂, h₃, hq, hq'⟩ := W.toSpinBordism.exists_sum W'.toSpinBordism h₀.1 h₁.1
  obtain rfl := (P1Lift.existsUnique_sum S.p1Structure S'.p1Structure).unique h₀.2
    (isPullback_sum _ _)
  obtain rfl := (P1Lift.existsUnique_sum T.p1Structure T'.p1Structure).unique h₁.2
    (isPullback_sum _ _)
  let X := W.toP1Cobordism.sum W'.toP1Cobordism
  exact ⟨_, X.p1Structure, q, X.restrict_inCollar, X.restrict_outCollar, h₂, h₃,
    isPullback_sum _ _, ⟨hq.mono (Set.subset_univ _), hq'.mono (Set.subset_univ _)⟩, rfl⟩

/-- The disjoint union of the surfaces of `S` and `S'`, with given structures. -/
abbrev union (S S' : SpinP1Surface) (α : P1Lift (S.manifold.sum S'.manifold).orientation 1)
    (σ : RigidSpinStructure (S.manifold.sum S'.manifold).orientation) : SpinP1Surface :=
  ⟨S.manifold.sum S'.manifold, α, σ⟩

/-- **A disjoint union is determined by its parts**: two disjoint unions of the same bordisms, over
the same ends, differ in the spin structure only, and there by an isomorphism relative to the
ends. -/
theorem exists_eq_and_isPullback_of_isSum {S T S' T' : SpinP1Surface} {W : SpinP1Bordism S T}
    {W' : SpinP1Bordism S' T'} {α σ α' σ'}
    {X X' : SpinP1Bordism (union S S' α σ) (union T T' α' σ')} (h : W.IsSum W' X)
    (h' : W.IsSum W' X') : ∃ q h₀ h₁, X.spin.IsPullback id q X.bordism.endFrames ∧
      X' = ⟨X.bordism, X.p1Structure, X.p1_inCollar, X.p1_outCollar, q, h₀, h₁⟩ := by
  obtain ⟨β, r, _, _, _, _, hβ, hr, rfl⟩ := h
  obtain ⟨β', r', _, _, h₀, h₁, hβ', hr', rfl⟩ := h'
  obtain rfl := (P1Lift.existsUnique_sum _ _).unique hβ hβ'
  exact ⟨r', h₀, h₁, SpinBordism.isPullback_id_of_sum W.toSpinBordism W'.toSpinBordism hr.1 hr.2
    hr'.1 hr'.2, rfl⟩

/-! ### Closed manifolds -/

/-- Every closed connected 3-manifold with a spin structure and a p₁-structure is a bordism from the
empty surface to itself. -/
theorem exists_isClosedManifold {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (p₀ : OrientedFrameBundle o) (σ : SpinStructureB o p₀)
    (α : P1Lift o 0) :
    ∃ X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty, X.IsClosedManifold σ α := by
  have : IsEmpty SpinP1Surface.empty.manifold.carrier := ExtendedSurface.isEmpty_surface_empty
  obtain ⟨q, rfl⟩ := RigidSpinStructure.exists_spinStructure_eq σ
  let Φ := OverHalfSpace.diffeomorph 3 M ∞
  have hΦ : o.Preserves (OverHalfSpace.orientation 3 o) Φ :=
    ModelChange.preserves_equiv (contMDiffOn_expChart 3 1) (contMDiffOn_expChart_symm 3 1) _
  have hΦ' : (OverHalfSpace.orientation 3 o).Preserves o Φ.symm :=
    ModelChange.preserves_equiv_symm (contMDiffOn_expChart 3 1) (contMDiffOn_expChart_symm 3 1) _
  have : T2Space (OverHalfSpace 3 M) := Φ.toHomeomorph.t2Space
  have : CompactSpace (OverHalfSpace 3 M) := Φ.toHomeomorph.compactSpace
  have hc' : ContMDiff (𝓡∂ 3) (𝓡 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  let W : BordismB SpinP1Surface.empty.manifold SpinP1Surface.empty.manifold :=
    BordismB.ofClosed (OverHalfSpace 3 M) (OverHalfSpace.orientation 3 o)
  have : ConnectedSpace W.carrier :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  let X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty :=
    ⟨W, α.comap hΦ' hc' (by simp), fun y => isEmptyElim y, fun y => isEmptyElim y,
      RigidSpinStructure.comap hΦ' hc' q, fun p _ _ => isEmptyElim p.1.1,
      fun p _ _ => isEmptyElim p.1.1⟩
  have : ConnectedSpace X.toSpinBordism.toBordismB.carrier := this
  refine ⟨X, this, Φ, ?_, α, P1Lift.homotopic_equivalence.refl α, fun x u => ?_⟩
  · exact ⟨push hΦ (Φ.contMDiff.of_le (by simp)) p₀, hΦ,
      SpinBordismSanity.isPullback_spinStructure_comap hΦ hΦ' _ _ Φ.symm_apply_apply q p₀⟩
  · have hid : ∀ (e : M → M), e = id → ∀ (h : o.Preserves o e) (hc : ContMDiff (𝓡 3) (𝓡 3) 1 e),
        α.comap h hc α.add_finrank = α := by
      rintro _ rfl h hc
      exact α.comap_id h hc
    have hs : ⇑Φ.symm ∘ ⇑Φ = id := funext Φ.symm_apply_apply
    have hp : o.Preserves o (⇑Φ.symm ∘ ⇑Φ) := hs ▸ fun x => o.preservesAt_id x
    have h := α.comap_comap hΦ hΦ' hp (Φ.contMDiff.of_le (by simp)) hc' α.add_finrank (by simp)
    exact (congrArg (fun β => β.toFun x u) (h.trans (hid _ hs hp _))).symm

/-- Along one diffeomorphism a closed bordism is one manifold only: its structures fix the spin
structure, and the p₁-structure up to homotopy. -/
theorem exists_unique_of_isClosedManifold
    {X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀}
    {α : P1Lift o 0} (h : X.IsClosedManifold σ α) :
    ∃ (_ : ConnectedSpace X.bordism.carrier) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.bordism.carrier),
      ∀ (σ' : SpinStructureB o p₀) (α' : P1Lift o 0),
        (SpinBordism.IsSpinManifoldAlong X.toSpinBordism σ' Φ ∧
          ∃ β, α'.Homotopic β ∧ β.IsPullback Φ X.p1Structure) ↔ σ' = σ ∧ α'.Homotopic α := by
  obtain ⟨hX, Φ, hσ, β, hβ, hβ'⟩ := h
  refine ⟨hX, Φ, fun σ' α' => ⟨fun ⟨h, β', hα, hα'⟩ =>
    ⟨SpinBordismSanity.eq_of_isSpinManifoldAlong X.toSpinBordism h hσ, ?_⟩, ?_⟩⟩
  · obtain rfl : β' = β := P1Lift.ext_toFun (funext fun x => LinearMap.ext fun u =>
      (hα' x u).trans (hβ' x u).symm)
    exact P1Lift.homotopic_equivalence.trans hα (P1Lift.homotopic_equivalence.symm hβ)
  · rintro ⟨rfl, h⟩
    exact ⟨hσ, β, P1Lift.homotopic_equivalence.trans h hβ, hβ'⟩

/-- A closed manifold may be read with any p₁-structure homotopic to the given one. -/
theorem isClosedManifold_of_homotopic
    {X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀} {α α' : P1Lift o 0}
    (h : X.IsClosedManifold σ α) (hα : α.Homotopic α') : X.IsClosedManifold σ α' := by
  obtain ⟨hc, Φ, hΦ, β, hβ, hp⟩ := h
  have he := P1Lift.homotopic_equivalence (o := o) (k := 0)
  exact ⟨hc, Φ, hΦ, β, he.trans (he.symm hα) hβ, hp⟩

/-- One bordism is a closed manifold with every p₁-structure of a homotopy class. -/
theorem exists_forall_isClosedManifold {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (p₀ : OrientedFrameBundle o) (σ : SpinStructureB o p₀)
    (α : P1Lift o 0) :
    ∃ X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty,
      ∀ α', α.Homotopic α' → X.IsClosedManifold σ α' :=
  (exists_isClosedManifold o p₀ σ α).imp fun _ h _ => isClosedManifold_of_homotopic h

/-- The 3-sphere with a spin structure and the p₁-structure of its quaternion framing is a bordism
from the empty surface to itself. -/
theorem exists_isClosedManifold_sphereThree (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    have := connectedSpace_sphere 3
    ∃ (σ : SpinStructureB (sphereOrientation 3) p₀)
      (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty),
      X.IsClosedManifold σ (P1Lift.ofFraming isFraming_quatFrame) := by
  intro hS
  obtain ⟨-, ⟨σ⟩⟩ := Nat.card_eq_one_iff_unique.1 (SpinStructureB.natCard_sphere_three p₀)
  exact ⟨σ, exists_isClosedManifold _ p₀ σ _⟩

section Closed

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀}

/-- Along every diffeomorphism a closed spin bordism is a manifold with some spin structure. -/
theorem isSpinManifoldAlong_comap {X : SpinBordism SpinSurface.empty SpinSurface.empty}
    [ConnectedSpace X.toBordismB.carrier] {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier}
    (hΦ : o.Preserves X.toBordismB.orientation Φ) (hc : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ) :
    X.IsSpinManifoldAlong ((RigidSpinStructure.comap hΦ hc X.spin).spinStructure p₀) Φ :=
  ⟨push hΦ hc p₀, hΦ, fun γ => ⟨(push hΦ hc).comp γ, fun _ => ⟨rfl, fun _ => rfl⟩,
    fun _ _ hg₁ hg₂ => (SpinBordismSanity.spinStructure_eq_of_representsLoop _ hg₁).trans
      (Eq.trans rfl (SpinBordismSanity.spinStructure_eq_of_representsLoop X.spin hg₂).symm)⟩⟩

/-- The class of the spin structure of a closed bordism, pulled back to a manifold. -/
theorem spinStructure_comap_eq {X : SpinBordism SpinSurface.empty SpinSurface.empty}
    [ConnectedSpace X.toBordismB.carrier]
    {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier} (h : X.IsSpinManifoldAlong σ Φ)
    (hΦ : o.Preserves X.toBordismB.orientation Φ) (hc : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ) :
    (RigidSpinStructure.comap hΦ hc X.spin).spinStructure p₀ = σ :=
  SpinBordismSanity.eq_of_isSpinManifoldAlong X (isSpinManifoldAlong_comap hΦ hc) h

/-- **A closed manifold with both structures is one morphism.** -/
theorem equiv_of_isClosedManifold {X X' : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty}
    {α : P1Lift o 0} (h : X.IsClosedManifold σ α) (h' : X'.IsClosedManifold σ α) : X.Equiv X' := by
  have : IsEmpty SpinP1Surface.empty.manifold.carrier := ExtendedSurface.isEmpty_surface_empty
  obtain ⟨hX, Φ, hσ, β, hβ, hp⟩ := h
  obtain ⟨hX', Φ', hσ', β', hβ', hp'⟩ := h'
  have hΦ : o.Preserves X.bordism.orientation Φ := hσ.choose_spec.1
  have hΦ' : o.Preserves X'.bordism.orientation Φ' := hσ'.choose_spec.1
  have hi : X.bordism.orientation.Preserves o Φ.symm := hΦ.diffeomorph_symm
  have hc : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hc' : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ' := Φ'.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  have e₁ := spinStructure_comap_eq (X := X.toSpinBordism) hσ hΦ hc
  have e₂ := spinStructure_comap_eq (X := X'.toSpinBordism) hσ' hΦ' hc'
  have e := (RigidSpinStructure.isPullback_id_empty_iff_spinStructure_eq _ _).2 (e₁.trans e₂.symm)
  have he : X.bordism.endFrames = ∅ := Set.eq_empty_of_forall_notMem fun p hp => by
    rcases hp with ⟨q, -⟩ | ⟨q, -⟩ <;> exact isEmptyElim q.1.1
  have hψ : X.bordism.orientation.Preserves X'.bordism.orientation (Φ' ∘ Φ.symm) :=
    fun x => Manifold.Orientation.PreservesAt.comp (hΦ' (Φ.symm x)) (hi x)
      (hc'.mdifferentiableAt one_ne_zero) (hd.mdifferentiableAt one_ne_zero)
  refine ⟨Φ.symm.trans Φ', hψ, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ?_, ?_⟩
  · rw [he]
    have h₁ : X.spin.IsPullback Φ.symm (RigidSpinStructure.comap hΦ hc X.spin) ∅ :=
      ((RigidSpinStructure.isPullback_comap hΦ hc X.spin).symm hΦ hi hc hd Φ.apply_symm_apply
        Φ.symm_apply_apply).mono (Set.empty_subset _)
    have h₂ := h₁.comp hi (Manifold.Orientation.Preserves.id o) hi hd contMDiff_id e
      fun _ => False.elim
    exact h₂.comp hi hΦ' hψ hd hc' (RigidSpinStructure.isPullback_comap hΦ' hc' X'.spin)
      fun _ => False.elim
  · have he := P1Lift.homotopic_equivalence (o := o) (k := 0)
    have e₃ := P1Lift.eq_comap hΦ hc hp
    have e₄ := P1Lift.eq_comap hΦ' hc' hp'
    refine ⟨_, ?_, P1Lift.comap_toFun X'.p1Structure hψ (hc'.comp hd) X.p1Structure.add_finrank⟩
    have h := (he.trans (he.symm hβ) hβ').comap hi hd X.p1Structure.add_finrank
      fun x hx => ?_
    · rw [e₃, e₄, P1Lift.comap_comap_of_rightInverse _ Φ.apply_symm_apply,
        P1Lift.comap_comap _ _ _ hψ] at h
      exact h
    · rw [X.bordism.boundary_eq] at hx
      rcases hx with ⟨y, -⟩ | ⟨y, -⟩ <;> exact isEmptyElim y

/-- **A closed bordism represents the morphism of a manifold with a spin structure and a
p₁-structure exactly when it is this manifold with these structures.** -/
theorem equiv_iff_isClosedManifold {X X' : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty}
    {α : P1Lift o 0} (h : X.IsClosedManifold σ α) : X.Equiv X' ↔ X'.IsClosedManifold σ α := by
  refine ⟨fun hX' => ?_, equiv_of_isClosedManifold h⟩
  obtain ⟨hX, Φ, hσ, β, hβ, hp⟩ := h
  obtain ⟨ψ, hψ, -, -, hs, hα⟩ := hX'
  have hΦ : o.Preserves X.bordism.orientation Φ := hσ.choose_spec.1
  have hc : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hψΦ : o.Preserves X'.bordism.orientation (ψ ∘ Φ) := fun x =>
    Manifold.Orientation.PreservesAt.comp (hψ (Φ x)) (hΦ x) (hd.mdifferentiableAt one_ne_zero)
      (hc.mdifferentiableAt one_ne_zero)
  have : ConnectedSpace X'.bordism.carrier := ψ.surjective.connectedSpace ψ.continuous
  have e := (RigidSpinStructure.isPullback_iff hψΦ (hd.comp hc)).1
    (((RigidSpinStructure.isPullback_comap hΦ hc X.spin).mono (Set.empty_subset _)).comp hΦ hψ hψΦ
      hc hd (hs.mono (Set.empty_subset _)) fun _ => False.elim)
  obtain ⟨k, hk, e⟩ := e
  have e' := (RigidSpinStructure.isPullback_id_empty_iff_spinStructure_eq
    (RigidSpinStructure.comap hΦ hc X.spin) (RigidSpinStructure.comap hψΦ (hd.comp hc) X'.spin)
    (p₀ := p₀)).1 (RigidSpinStructure.isPullback_id_iff.2 ⟨k, hk,
      RigidSpinStructure.transport_injective e⟩)
  have h₀ := spinStructure_comap_eq (X := X.toSpinBordism) hσ hΦ hc
  refine ⟨this, Φ.trans ψ, ?_, _, ?_,
    P1Lift.comap_toFun X'.p1Structure hψΦ (hd.comp hc) α.add_finrank⟩
  · rw [← h₀, e']
    exact isSpinManifoldAlong_comap (X := X'.toSpinBordism) hψΦ (hd.comp hc)
  · have h₁ := ((SpinP1Bordism.exists_isPullback_iff hψ).1 hα).comap hΦ hc α.add_finrank
      fun x hx => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
        exact hx.elim
    rw [P1Lift.comap_comap X'.p1Structure hΦ hψ hψΦ, ← P1Lift.eq_comap hΦ hc hp] at h₁
    exact P1Lift.homotopic_equivalence.trans hβ h₁

end Closed

/-- The empty bordism is no closed connected manifold. -/
theorem not_isClosedManifold_of_isEmpty
    (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty) [IsEmpty X.bordism.carrier]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : OrientedFrameBundle o} (σ : SpinStructureB o p₀) (α : P1Lift o 0) :
    ¬ X.IsClosedManifold σ α := by
  rintro ⟨h, -⟩
  exact isEmptyElim h.toNonempty.some

end BordismB.SpinP1BordismSanity

namespace Supplements.SpinP1BordismSanity

open BordismB BordismB.SpinP1BordismSanity Manifold Manifold.OrientedFrameBundle SpinP1SurfaceSanity
open scoped Manifold ContDiff

variable {S T U S' T' : SpinP1Surface}

/-! ### The composite of two morphisms -/

/-- **Gluings of bordisms that represent the same morphisms represent the same morphism**; so do any
two gluings of the same two bordisms. -/
theorem equiv_of_isGluing {W₁ W₁' : SpinP1Bordism S T} {W₂ W₂' : SpinP1Bordism T U}
    {X X' : SpinP1Bordism S U} {j₁ j₂ j₁' j₂'} (h : W₁.IsGluing W₂ X j₁ j₂)
    (h' : W₁'.IsGluing W₂' X' j₁' j₂') (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') : X.Equiv X' :=
  SpinP1.equiv_of_isGluing h h' e₁ e₂

/-- **Any two morphisms have exactly one composite.** -/
theorem existsUnique_composite (a : Quot (SpinP1Bordism.Equiv (S := S) (T := T)))
    (b : Quot (SpinP1Bordism.Equiv (S := T) (T := U))) :
    ∃! c : Quot (SpinP1Bordism.Equiv (S := S) (T := U)), ∃ W₁ W₂ X j₁ j₂, Quot.mk _ W₁ = a ∧
      Quot.mk _ W₂ = b ∧ Quot.mk _ X = c ∧ W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨W₁, rfl⟩ := Quot.exists_rep a
  obtain ⟨W₂, rfl⟩ := Quot.exists_rep b
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
  refine ⟨Quot.mk _ X, ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨W₁', W₂', X', j₁', j₂', h₁, h₂, rfl, h'⟩
  exact Quot.sound (SpinP1.equiv_of_isGluing h' h
    (((equivalence_equiv S T).quot_mk_eq_iff _ _).1 h₁)
    (((equivalence_equiv T U).quot_mk_eq_iff _ _).1 h₂))

/-- **Gluing is associative.** -/
theorem equiv_of_isGluing_assoc {V : SpinP1Surface} {W₁ : SpinP1Bordism S T}
    {W₂ : SpinP1Bordism T U} {W₃ : SpinP1Bordism U V} {X₁₂ X₂₃} {Z Z' : SpinP1Bordism S V}
    {i₁ i₂ l₂ l₃ k₁₂ k₃ k₁ k₂₃} (h₁₂ : W₁.IsGluing W₂ X₁₂ i₁ i₂) (h : X₁₂.IsGluing W₃ Z k₁₂ k₃)
    (h₂₃ : W₂.IsGluing W₃ X₂₃ l₂ l₃) (h' : W₁.IsGluing X₂₃ Z' k₁ k₂₃) : Z.Equiv Z' :=
  SpinP1.equiv_of_isGluing_assoc h₁₂ h h₂₃ h'

/-- **The product cylinder is a left identity**: gluing it on does not change the morphism. -/
theorem equiv_of_cylinder_isGluing {C : SpinP1Bordism S S} {W X : SpinP1Bordism S T} {hC j₁ j₂}
    (hC' : C.IsMappingCylinder (Diffeomorph.refl _ _ _) hC) (h : C.IsGluing W X j₁ j₂) :
    X.Equiv W :=
  SpinP1.equiv_of_isGluing_cylinder_left hC' h

/-- **The product cylinder is a right identity**: gluing it on does not change the morphism. -/
theorem equiv_of_isGluing_cylinder {W X : SpinP1Bordism S T} {C : SpinP1Bordism T T} {hC j₁ j₂}
    (hC' : C.IsMappingCylinder (Diffeomorph.refl _ _ _) hC) (h : W.IsGluing C X j₁ j₂) :
    X.Equiv W :=
  SpinP1.equiv_of_isGluing_cylinder_right hC' h

/-- A gluing connects the points of its ends that the pieces connect by way of the middle
surface. -/
theorem joined_of_isGluing {W₁ : SpinP1Bordism S T} {W₂ : SpinP1Bordism T U} {X : SpinP1Bordism S U}
    {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) {x : S.manifold.carrier} {y : T.manifold.carrier}
    {z : U.manifold.carrier}
    (h₁ : Joined (W₁.bordism.inCollar (halfLineMk 0, x)) (W₁.bordism.outCollar (halfLineMk 0, y)))
    (h₂ : Joined (W₂.bordism.inCollar (halfLineMk 0, y)) (W₂.bordism.outCollar (halfLineMk 0, z))) :
    Joined (X.bordism.inCollar (halfLineMk 0, x)) (X.bordism.outCollar (halfLineMk 0, z)) := by
  have hb : W₁.bordism.IsGluing W₂.bordism X.bordism j₁ j₂ := h.1.1
  obtain ⟨ε, hε, hin⟩ := hb.exists_inCollar
  obtain ⟨δ, hδ, hout⟩ := hb.exists_outCollar
  have h0 : halfLineCoord (halfLineMk 0) = 0 := by simp
  have h1 := h₁.map hb.continuous_left
  rw [(hb.eq_iff _ _).2 ⟨y, rfl, rfl⟩] at h1
  rw [← hin (halfLineMk 0, x) (h0.trans_lt hε), ← hout (halfLineMk 0, z) (h0.trans_lt hδ)]
  exact h1.trans (h₂.map hb.continuous_right)

/-- **The mapping cylinder of the exchange of two spheres is no gluing of two product cylinders**,
along whatever maps. -/
theorem exists_not_isGluing : ∃ (S : SpinP1Surface) (f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    S.manifold.carrier) (hf : _) (hid : _) (W X : SpinP1Bordism S S),
      W.IsMappingCylinder (Diffeomorph.refl _ _ _) hid ∧ X.IsMappingCylinder f hf ∧
        ∀ j₁ j₂, ¬ W.IsGluing W X j₁ j₂ := by
  obtain ⟨M, σ, f, hf, hσ, -, x, hx⟩ := exists_exchange
  let S : SpinP1Surface := ⟨M.manifold, M.p1Structure, σ⟩
  obtain ⟨W, hW⟩ := exists_cylinder S fun x => S.manifold.orientation.preservesAt_id x
  obtain ⟨X, hX⟩ := (exists_isMappingCylinder_iff (S := S) (T := S) f hf.orientation).2
    ⟨hσ, fun y u => (hf.p1Structure y u).symm⟩
  refine ⟨S, f, hf.orientation, _, W, X, hW, hX, fun j₁ j₂ h => hx ?_⟩
  have hj : Joined (W.bordism.inCollar (halfLineMk 0, x))
      (W.bordism.outCollar (halfLineMk 0, x)) := by
    obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := hW
    exact (joined_cylinder_iff M.manifold x x).2 (Joined.refl x)
  have h := joined_of_isGluing h hj hj
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := hX
  exact (joined_cylinder_iff M.manifold (f x) x).1 h

/-- **The spin structure of a gluing counts relative to the ends**: a connected gluing with two ends
carries a further spin structure, with the same restrictions to the ends, that makes it none. -/
theorem exists_spin_not_isGluing {W₁ : SpinP1Bordism S T} {W₂ : SpinP1Bordism T U}
    {X : SpinP1Bordism S U} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) [ConnectedSpace X.bordism.carrier]
    (x : S.manifold.carrier) (z : U.manifold.carrier) :
    ∃ q h₂ h₃, ¬ W₁.IsGluing W₂
      ⟨X.bordism, X.p1Structure, X.p1_inCollar, X.p1_outCollar, q, h₂, h₃⟩ j₁ j₂ := by
  obtain ⟨p, -⟩ := exists_proj_eq S.manifold.orientation (by simp) x
  obtain ⟨p', -⟩ := exists_proj_eq U.manifold.orientation (by simp) z
  obtain ⟨q, -, h₂, h₃, hq⟩ := exists_isSpinRestriction_not_isPullback_id X.bordism X.spin_inCollar
    X.spin_outCollar p p'
  exact ⟨q, h₂, h₃, fun h' => hq (homotopic_and_isPullback_of_isGluing (X := ⟨X.bordism,
    X.p1Structure, X.p1_inCollar, X.p1_outCollar, q, h₂, h₃⟩) h' h).2⟩

/-- There is such a gluing over the 2-sphere. -/
theorem exists_sphere_spin_not_isGluing : ∃ (W X : SpinP1Bordism sphere sphere) (j₁ j₂ : _),
    W.IsGluing W X j₁ j₂ ∧ ∃ q h₂ h₃, ¬ W.IsGluing W
      ⟨X.bordism, X.p1Structure, X.p1_inCollar, X.p1_outCollar, q, h₂, h₃⟩ j₁ j₂ := by
  obtain ⟨W, hW⟩ := exists_cylinder sphere fun x => sphere.manifold.orientation.preservesAt_id x
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W W
  obtain ⟨ψ, -⟩ := SpinP1.equiv_symm (equiv_of_cylinder_isGluing hW h)
  have : ConnectedSpace W.bordism.carrier := by
    obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := hW
    have : ConnectedSpace sphere.manifold.carrier := connectedSpace_sphere 2
    have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    exact (cylinderDiffeomorph sphere.manifold).symm.toHomeomorph.surjective.connectedSpace
      (cylinderDiffeomorph sphere.manifold).symm.toHomeomorph.continuous
  have : ConnectedSpace X.bordism.carrier := ψ.surjective.connectedSpace ψ.continuous
  exact ⟨W, X, j₁, j₂, h, exists_spin_not_isGluing h P1Sphere.pole P1Sphere.pole⟩

/-- **The p₁-structure of a gluing counts**: on a gluing of the 3-sphere and the bordism without
points there is a p₁-structure that makes it none. -/
theorem exists_p1_not_isGluing : ∃ (W E X : SpinP1Bordism ∅ ∅) (j₁ j₂ : _), W.IsGluing E X j₁ j₂ ∧
    ∃ β h₀ h₁, ¬ W.IsGluing E
      ⟨X.bordism, β, h₀, h₁, X.spin, X.spin_inCollar, X.spin_outCollar⟩ j₁ j₂ := by
  have := connectedSpace_sphere 3
  have : IsEmpty (∅ : SpinP1Surface).manifold.carrier := isEmpty_empty
  have he := P1Lift.homotopic_equivalence (o := sphereOrientation 3) (k := 0)
  obtain ⟨α, β, hαβ⟩ := SpinP1.exists_not_homotopic_sphereThree isFramingNumber_quatFrame_two
  obtain ⟨p₀, -⟩ := exists_proj_eq (sphereOrientation 3) (by simp)
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨-, ⟨σ⟩⟩ := Nat.card_eq_one_iff_unique.1 (SpinStructureB.natCard_sphere_three p₀)
  obtain ⟨W, hW⟩ := exists_isClosedManifold _ p₀ σ α
  obtain ⟨E, hE⟩ := exists_cylinder ∅ fun x => isEmptyElim x
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W E
  obtain ⟨_, Φ, hσ, γ, hγ, hp⟩ :=
    (equiv_iff_isClosedManifold hW).1 (SpinP1.equiv_symm (equiv_of_isGluing_cylinder hE h))
  have hΦ : (sphereOrientation 3).Preserves X.bordism.orientation Φ := hσ.choose_spec.1
  have hi : X.bordism.orientation.Preserves (sphereOrientation 3) Φ.symm := hΦ.diffeomorph_symm
  have hc : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  refine ⟨W, E, X, j₁, j₂, h, β.comap hi hd X.p1Structure.add_finrank, fun y => isEmptyElim y,
    fun y => isEmptyElim y, fun h' => hαβ (he.trans hγ ?_)⟩
  have hh := (homotopic_and_isPullback_of_isGluing h h').1.comap hΦ hc γ.add_finrank fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  rwa [← P1Lift.eq_comap hΦ hc hp, P1Lift.comap_comap_of_rightInverse β Φ.symm_apply_apply] at hh

/-- **The framed 3-sphere**: with a spin structure and the p₁-structure of a framing, which takes
tangent vectors to their coordinates, the 3-sphere is a bordism from the empty surface to itself. -/
theorem exists_isClosedManifold_framed (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    have := connectedSpace_sphere 3
    ∃ (F : ∀ x, EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x)
      (α : P1Lift (sphereOrientation 3) 0) (σ : SpinStructureB (sphereOrientation 3) p₀)
      (X : SpinP1Bordism ∅ ∅), (∀ x v i, α.toFun x (0, F x v) i = (v i : ℝ)) ∧
        X.IsClosedManifold σ α := by
  intro hS
  obtain ⟨σ, X, hX⟩ := exists_isClosedManifold_sphereThree p₀
  exact ⟨quatFrame, _, σ, X, fun x v i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w i : ℂ))
    ((quatFrame x).symm_apply_apply v), hX⟩

/-! ### The laws of the disjoint union -/

/-- A diffeomorphism of the bordisms `X` and `Y` that is `f` and `g` on the collars of the two ends
carries both structures of `X` to those of `Y`. -/
def IsIsoOver {A B A' B' : SpinP1Surface} (X : SpinP1Bordism A B) (Y : SpinP1Bordism A' B')
    (f : A.manifold.carrier → A'.manifold.carrier) (g : B.manifold.carrier → B'.manifold.carrier) :
    Prop :=
  ∃ ψ : X.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Y.bordism.carrier,
    X.bordism.orientation.Preserves Y.bordism.orientation ψ ∧
    (∀ t y, ψ (X.bordism.inCollar (t, y)) = Y.bordism.inCollar (t, f y)) ∧
    (∀ t y, ψ (X.bordism.outCollar (t, y)) = Y.bordism.outCollar (t, g y)) ∧
    X.spin.IsPullback ψ Y.spin X.bordism.endFrames ∧ X.p1Structure.IsPullback ψ Y.p1Structure

section Laws

variable {W : SpinP1Bordism S T} {W' : SpinP1Bordism S' T'}
  {X : SpinP1Bordism (disjointUnion S S') (disjointUnion T T')}

/-- **The disjoint union is commutative**, over the exchange of the parts of both ends. -/
theorem isIsoOver_sumComm {Y : SpinP1Bordism (disjointUnion S' S) (disjointUnion T' T)}
    (h : W.IsSum W' X) (h' : W'.IsSum W Y) :
    IsIsoOver X Y (ClosedOrientedManifold.sumComm S.manifold S'.manifold)
      (ClosedOrientedManifold.sumComm T.manifold T'.manifold) :=
  SpinP1.exists_sumComm h h'

/-- **The disjoint union is associative**, over the reassociation of the parts of both ends. -/
theorem isIsoOver_sumAssoc {S'' T'' : SpinP1Surface} {W'' : SpinP1Bordism S'' T''}
    {Y : SpinP1Bordism (disjointUnion S' S'') (disjointUnion T' T'')}
    {Z : SpinP1Bordism (disjointUnion (disjointUnion S S') S'')
      (disjointUnion (disjointUnion T T') T'')}
    {Z' : SpinP1Bordism (disjointUnion S (disjointUnion S' S''))
      (disjointUnion T (disjointUnion T' T''))}
    (h : W.IsSum W' X) (hY : W'.IsSum W'' Y) (hZ : X.IsSum W'' Z) (hZ' : W.IsSum Y Z') :
    IsIsoOver Z Z' (ClosedOrientedManifold.sumAssoc S.manifold S'.manifold S''.manifold)
      (ClosedOrientedManifold.sumAssoc T.manifold T'.manifold T''.manifold) :=
  SpinP1.exists_sumAssoc h hY hZ hZ'

/-- **The bordism without points is a right unit**. -/
theorem isIsoOver_sumEmpty {E : SpinP1Bordism ∅ ∅} [IsEmpty E.bordism.carrier]
    {Y : SpinP1Bordism (disjointUnion S ∅) (disjointUnion T ∅)} (h : W.IsSum E Y) :
    IsIsoOver Y W (ClosedOrientedManifold.sumEmpty S.manifold)
      (ClosedOrientedManifold.sumEmpty T.manifold) :=
  SpinP1.exists_sumEmpty h

/-- **The bordism without points is a left unit**. -/
theorem isIsoOver_emptySum {E : SpinP1Bordism ∅ ∅} [IsEmpty E.bordism.carrier]
    {Y : SpinP1Bordism (disjointUnion ∅ S) (disjointUnion ∅ T)} (h : E.IsSum W Y) :
    IsIsoOver Y W (ClosedOrientedManifold.emptySum S.manifold)
      (ClosedOrientedManifold.emptySum T.manifold) :=
  SpinP1.exists_emptySum h

/-- **The disjoint union is one of morphisms**: disjoint unions of bordisms that represent the same
morphisms represent the same morphism. -/
theorem equiv_of_isSum {V : SpinP1Bordism S T} {V' : SpinP1Bordism S' T'}
    {Y : SpinP1Bordism (disjointUnion S S') (disjointUnion T T')} (h : W.IsSum W' X)
    (h' : V.IsSum V' Y) (e : W.Equiv V) (e' : W'.Equiv V') : X.Equiv Y :=
  SpinP1.equiv_of_isSum h h' e e'

/-- **The interchange law**: the disjoint union of two gluings represents the same morphism as the
gluing of the disjoint unions. -/
theorem equiv_of_isGluing_isSum {U' : SpinP1Surface} {V : SpinP1Bordism T U}
    {V' : SpinP1Bordism T' U'} {Y : SpinP1Bordism (disjointUnion T T') (disjointUnion U U')}
    {Z Z'} {A G : SpinP1Bordism (disjointUnion S S') (disjointUnion U U')}
    {j₁ j₂ j₁' j₂' i₁ i₂} (hX : W.IsSum W' X) (hY : V.IsSum V' Y) (hA : Z.IsSum Z' A)
    (hZ : W.IsGluing V Z j₁ j₂) (hZ' : W'.IsGluing V' Z' j₁' j₂') (hG : X.IsGluing Y G i₁ i₂) :
    G.Equiv A :=
  SpinP1.equiv_of_isGluing_isSum (isSum_disjointUnion S S') (isSum_disjointUnion U U') hX hY hA hZ
    hZ' hG

end Laws

/-- **The exchange of two copies of a surface is no disjoint union**: no bordism that represents
this morphism is the disjoint union of two bordisms. -/
theorem exists_exchange_not_isSum (x : S.manifold.carrier) :
    ∃ X : SpinP1Bordism (disjointUnion S S) (disjointUnion S S),
      (∃ hf, X.IsMappingCylinder (ClosedOrientedManifold.sumComm S.manifold S.manifold) hf) ∧
        ∀ (W W' : SpinP1Bordism S S) (Y : SpinP1Bordism (disjointUnion S S) (disjointUnion S S)),
          X.Equiv Y → ¬ W.IsSum W' Y := by
  obtain ⟨hf, h⟩ := carries_sumComm S S
  obtain ⟨X, hX⟩ := (exists_isMappingCylinder_iff (S := disjointUnion S S)
    (T := disjointUnion S S) (ClosedOrientedManifold.sumComm S.manifold S.manifold) hf).2 h
  refine ⟨X, ⟨hf, hX⟩, fun W W' Y e hY => SpinP1.not_joined_of_isSum hY x x
    ((joined_iff_of_equiv e (Sum.inl x) (Sum.inr x)).1 ?_)⟩
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := hX
  exact (joined_cylinder_iff (S.manifold.sum S.manifold) (Sum.inr x) (Sum.inr x)).2 (Joined.refl _)

end Supplements.SpinP1BordismSanity

end
