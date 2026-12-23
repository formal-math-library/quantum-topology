/-
Examples and values of the category of Moore and Tachikawa.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PrincipalTriple
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FiniteCorrespondence
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Capping
import Canon.FurtherTheorems.MooreTachikawa.Basic.Sanity
import Canon.FurtherTheorems.MooreTachikawa.Category
import Canon.RingTheory.HopfAlgebra.Radical.Sanity

/-!
# Tests of the category of Moore and Tachikawa

The objects include the connected semisimple groups, the trivial group and the finite groups, and
leave out the additive group.  Morphisms are correspondences, and isomorphic ones give the same
morphism.  Over the trivial group they compose by products, and finite sets compose by orbits.  The
cotangent bundle of a group reduced by the group is the point, and so is the symplectic plane
reduced by the torus.  The trinion of `SL₂` with a cap is the cotangent bundle of `SL₂`.
-/

noncomputable section

open CategoryTheory HopfAlgebra HamiltonianWitness ComplexAlgebraicGroup Polynomial TensorProduct

namespace FurtherTheorems.MooreTachikawa.CategoryTests

open Correspondence HS MooreTachikawaSanity

section Objects

/-- Every connected group with a semisimple Lie algebra is an object. -/
theorem exists_object_of_isSemisimple (G : ComplexAlgebraicGroup)
    [ConnectedSpace (PrimeSpectrum G.functions)] [LieAlgebra.IsSemisimple ℂ G.LieAlg] :
    ∃ X : HS, X.group = G :=
  ⟨⟨G, isReductive_of_isSemisimple⟩, rfl⟩

/-- The trivial group is an object. -/
theorem exists_object_trivialGroup : ∃ X : HS, X.group = trivialGroup :=
  ⟨⟨trivialGroup, LanglandsSatake.isReductive_field ℂ⟩, rfl⟩

/-- The group `SL₃` is an object. -/
theorem exists_object_specialLinear_three : ∃ X : HS, X.group = specialLinear 3 :=
  have := GarsideBaxter.MooreTachikawa.SlThree.connectedSpace_primeSpectrum
  have := GarsideBaxter.MooreTachikawa.SlThree.isSemisimple_lie
  exists_object_of_isSemisimple (specialLinear 3)

section AdditiveGroup

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

/-- The additive group is no object. -/
theorem not_exists_object_additiveGroup : ¬ ∃ X : HS, X.group = { functions := ℂ[X] } := by
  rintro ⟨X, hX⟩
  have h := X.isReductive
  rw [hX] at h
  exact RadicalSanity.not_isReductive_ga ℂ h

end AdditiveGroup

/-- The trivial group as an object. -/
def one : HS := ⟨trivialGroup, LanglandsSatake.isReductive_field ℂ⟩

/-- The torus as an object. -/
def torus : HS := ⟨multiplicativeGroup, RadicalSanity.isReductive_gm ℂ⟩

/-- The group `SL₂` as an object. -/
def slTwo : HS := ⟨specialLinear 2, isReductive_specialLinear 2⟩

/-- The product of two copies of `SL₂` as an object. -/
def slTwoSquare : HS :=
  ⟨prodGroup (specialLinear 2) (specialLinear 2),
    isReductive_tensorProduct slTwo.isReductive slTwo.isReductive⟩

/-- A finite group as an object. -/
def finite (Γ : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] : HS :=
  ⟨constantGroup Γ, isReductive_constantGroup Γ⟩

end Objects

section Morphisms

variable {G H : HS}

/-- Every morphism is given by a correspondence. -/
theorem exists_homMk_eq (f : G ⟶ H) : ∃ X : Correspondence G.group H.group, homMk X = f :=
  Quotient.exists_rep f

/-- The scaling belongs to a morphism: there are different morphisms given by one variety with one
symplectic form, the same actions and the same moment maps. -/
theorem exists_homMk_ne : ∃ (G H : HS) (X Y : Correspondence G.group H.group)
    (e : X.carrier ≃ₐ[ℂ] Y.carrier),
      (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (∀ g a, e (X.source.act g a) = Y.source.act g (e a)) ∧
      (∀ h a, e (X.target.act h a) = Y.target.act h (e a)) ∧
      (∀ ξ, e (X.source.comoment ξ) = Y.source.comoment ξ) ∧
      (∀ η, e (X.target.comoment η) = Y.target.comoment η) ∧ (homMk X : G ⟶ H) ≠ homMk Y := by
  obtain ⟨X, Y, e, hb, hs, ht, hsm, htm, h⟩ := exists_scalings_distinguished (H := trivialGroup)
  exact ⟨torus, one, X, Y, e, hb, hs, ht, hsm, htm, fun h' ↦ h (homMk_eq.mp h')⟩

/-- The identity is the cotangent bundle and nothing else. -/
theorem homMk_eq_id_iff (C : Correspondence G.group G.group) : homMk C = 𝟙 G ↔ C.IsCotangent := by
  obtain ⟨D, hD⟩ := exists_isCotangent_iff G.group
  have h := (hD _).mp (isCotangent_cotangent G.group)
  exact homMk_eq.trans ⟨fun h' ↦ (hD C).mpr (h.trans h'.symm),
    fun h' ↦ h'.isomorphic (isCotangent_cotangent G.group)⟩

end Morphisms

section Point

variable {G H : ComplexAlgebraicGroup}

/-- The point as a correspondence. -/
def point (G H : ComplexAlgebraicGroup) : Correspondence G H :=
  ofSource (isHolonomic_set Unit) (.trivial _ G) H (trivialScaling (Unit → ℂ)) (by simp) (by simp)

/-- The point has only the constants as functions. -/
theorem bijective_algebraMap_point : Function.Bijective (algebraMap ℂ (point G H).carrier) :=
  (AlgEquiv.funUnique ℂ Unit ℂ).symm.bijective

/-- Two correspondences on which only the constants are functions are isomorphic: the point is
unique. -/
theorem isomorphic_of_bijective {X Y : Correspondence G H}
    (hX : Function.Bijective (algebraMap ℂ X.carrier))
    (hY : Function.Bijective (algebraMap ℂ Y.carrier)) : X.Isomorphic Y := by
  have hb : ∀ Z : Correspondence G H, Function.Bijective (algebraMap ℂ Z.carrier) →
      ∀ a c, Z.poisson.bracket a c = 0 := fun Z hZ a c ↦ by
    obtain ⟨r, rfl⟩ := hZ.2 c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, (HamiltonianAction.bracket_one _ _).2, smul_zero]
  have hact : ∀ Z : Correspondence G H, Function.Bijective (algebraMap ℂ Z.carrier) →
      ∀ (f : Z.carrier →ₐ[ℂ] Z.carrier) a, f a = a := fun Z hZ f a ↦ by
    obtain ⟨r, rfl⟩ := hZ.2 a
    exact f.commutes r
  refine ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ X.carrier) hX).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId ℂ Y.carrier) hY), isIsomorphism_iff.mpr
      ⟨fun a b ↦ ?_, fun g a ↦ ?_, fun k a ↦ ?_, fun t a ↦ ?_⟩⟩
  · rw [hb X hX, hb Y hY, map_zero]
  · rw [hact X hX, hact Y hY]
  · rw [hact X hX, hact Y hY]
  · rw [hact X hX, hact Y hY]

/-- The identity of the trivial group is the point. -/
theorem homMk_eq_id_one_iff (C : Correspondence trivialGroup trivialGroup) :
    (homMk C : one ⟶ one) = 𝟙 one ↔ Function.Bijective (algebraMap ℂ C.carrier) := by
  have key : ∀ D : Correspondence trivialGroup trivialGroup, D.IsCotangent →
      Function.Bijective (algebraMap ℂ D.carrier) := fun D ⟨e, _⟩ ↦ by
    let f : ℂ ≃ₐ[ℂ] D.carrier := cotangentTrivialGroup.symm.trans e
    exact (funext f.commutes : ⇑f ∘ algebraMap ℂ ℂ = algebraMap ℂ D.carrier) ▸ f.bijective
  exact ⟨fun h ↦ key C ((homMk_eq_id_iff (G := one) C).mp h), fun h ↦
    homMk_eq.mpr (isomorphic_of_bijective h (key _ (isCotangent_cotangent trivialGroup)))⟩

end Point

section Composition

/-- Over the trivial group the composite is the product. -/
theorem isComposite_outer {G K : ComplexAlgebraicGroup} (X : Correspondence G trivialGroup)
    (Y : Correspondence trivialGroup K) : X.IsComposite Y (outer X Y) := by
  have hact : ∀ {A : Type} [CommRing A] [Algebra ℂ A]
      {P : PoissonAlgebra ℂ A} (d : HamiltonianAction P trivialGroup) (h : trivialGroup.Point),
      d.act h = AlgHom.id ℂ A := fun d h ↦ by
    rw [show h = ComplexAlgebraicGroup.unitPoint from algHom_trivialGroup _ _]
    exact AlgHom.ext d.act_unitPoint
  have hinv : ∀ z : X.carrier ⊗[ℂ] Y.carrier, z ∈ invariants X Y := fun z ↦
    Algebra.mem_iInf.mpr fun h ↦ by
      rw [AlgHom.mem_equalizer, hact X.target h, hact Y.source h, Algebra.TensorProduct.map_id]
  have hideal : zeroLocusIdeal X Y = ⊥ := by
    have := (outer X Y).isSymplectic.isReduced
    refine le_bot_iff.mp ((Ideal.radical_mono (Ideal.span_le.mpr ?_)).trans_eq
      (nilradical_eq_zero (outer X Y).carrier))
    rintro _ ⟨η, rfl⟩
    simp [eq_zero_of_trivialGroup η]
  exact ⟨(invariants X Y).val, fun z ↦ ⟨⟨z, hinv z⟩, rfl⟩, fun z ↦ by
    rw [hideal, Ideal.mem_bot]; rfl, fun z w ↦ ⟨⟨_, hinv _⟩, rfl, rfl⟩,
    fun g z ↦ ⟨⟨_, hinv _⟩, rfl, (DFunLike.congr_fun (act_extendLeft X.source Y.poisson g) _).symm⟩,
    fun k z ↦ ⟨⟨_, hinv _⟩, rfl,
      (DFunLike.congr_fun (act_extendRight X.poisson Y.target k) _).symm⟩,
    fun ξ ↦ ⟨⟨_, hinv _⟩, rfl, rfl⟩, fun ζ ↦ ⟨⟨_, hinv _⟩, rfl, rfl⟩,
    fun t z ↦ ⟨⟨_, hinv _⟩, rfl, (DFunLike.congr_fun (X.scaling.prod_act Y.scaling t) _).symm⟩⟩

/-- Over the trivial group, morphisms compose by products of varieties. -/
theorem homMk_comp_trivialGroup {G K : HS} (X : Correspondence G.group trivialGroup)
    (Y : Correspondence trivialGroup K.group) :
    (homMk X : G ⟶ one) ≫ (homMk Y : one ⟶ K) = homMk (outer X Y) :=
  homMk_comp_eq.mpr (isComposite_outer X Y)

/-- The cotangent bundle of a group, reduced by the group, is the point. -/
theorem point_comp_cotangent (G : HS) :
    (homMk (point trivialGroup G.group) : one ⟶ G) ≫ (homMk ((cotangent G.group).pullTarget
      (Bialgebra.counitBialgHom ℂ G.group.functions)) : G ⟶ one) = 𝟙 one :=
  (homMk_ofHom (K := one) _ _).trans ((homMk_eq_id_one_iff _).mpr
    (bijective_algebraMap_point (G := trivialGroup) (H := trivialGroup)))

/-- The plane on which the torus acts by `t ∙ (x, y) = (t x, t⁻¹ y)`, reduced by the torus, is the
point: it is the pair of axes `x y = 0` modulo the torus, not the product with the point. -/
theorem point_comp_plane (s : Scaling planePoisson) (hs hm) :
    (homMk (point trivialGroup multiplicativeGroup) : one ⟶ torus) ≫
      (homMk (ofSource isHolonomic_plane planeAction trivialGroup s hs hm) : torus ⟶ one) =
        𝟙 one := by
  have hact : ∀ g (a : PoissonPlane.Plane ℂ), planeAction.act g a = planeAct g a := fun g a ↦
    (planeAction.act_apply g a).trans (formAction_point g a)
  obtain ⟨Z, hZ⟩ := exists_homMk_eq _
  exact hZ.symm.trans ((homMk_eq_id_one_iff Z).mpr (bijective_algebraMap_of_plane
    (AlgEquiv.funUnique ℂ Unit ℂ) AlgEquiv.refl hact (fun _ ↦ rfl) (homMk_comp_eq.mp hZ.symm)))

/-- A finite set reduced by a finite group is the set of orbits. -/
theorem point_comp_ofSet (Γ T : Type) [Group Γ] [Fintype Γ] [DecidableEq Γ] [Finite T]
    [MulAction Γ T] :
    (homMk (ofSet (S := Unit) 1 1 fun _ _ ↦ .one_left _) : finite Unit ⟶ finite Γ) ≫
      (homMk (ofSet (MulAction.toPermHom Γ T) 1 fun _ _ ↦ .one_right _) : finite Γ ⟶ finite Unit) =
        homMk (ofSet (S := MulAction.orbitRel.Quotient Γ T) 1 1 fun _ _ ↦ .one_left _) :=
  homMk_comp_eq.mpr (isComposite_ofSet (fun p ↦ Quotient.mk _ p.2)
    (fun u ↦ Quotient.inductionOn u fun t ↦ ⟨((), t), rfl⟩)
    (fun p p' ↦ by
      rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply]
      exact exists_congr fun k ↦ by simp [Prod.ext_iff]) (fun _ _ ↦ rfl) fun _ _ ↦ rfl)

/-- The trinion `ℂ² ⊗ ℂ² ⊗ ℂ²` of `SL₂`, with a cap on one of its three legs, is the cotangent
bundle of `SL₂`. -/
theorem slTwoCap_comp_slTwoTrinion :
    (homMk slTwoCap : one ⟶ slTwo) ≫ (homMk slTwoTrinion : slTwo ⟶ slTwoSquare) =
      homMk (cotangent (specialLinear 2)).toTarget :=
  homMk_comp_eq.mpr (isComposite_slTwoCap_slTwoTrinion (isCotangent_cotangent _))

/-- A morphism through the trivial group that ends in a point is no identity, unless the group has
one point. -/
theorem comp_point_ne_id {G : HS} {g : G.group.Point} (hg : g ≠ unitPoint)
    (X : Correspondence G.group trivialGroup) :
    (homMk X : G ⟶ one) ≫ (homMk (point trivialGroup G.group) : one ⟶ G) ≠ 𝟙 G := fun h ↦ by
  obtain ⟨e, he⟩ := (homMk_eq_id_iff _).mp ((homMk_comp_trivialGroup X _).symm.trans h)
  refine hg (AlgHom.ext fun f ↦ ?_)
  have h1 := he.target_base g f
  have h2 : (outer X (point trivialGroup G.group)).target.act g = AlgHom.id ℂ _ := by
    rw [act_extendRight, show (point trivialGroup G.group).target.act g = AlgHom.id ℂ _ from
      AlgHom.ext (HamiltonianAction.trivial_act g), Algebra.TensorProduct.map_id]
  rw [h2, AlgHom.id_apply] at h1
  have h3 : unitPoint f = unitPoint (rightShift g f) := by
    simpa [restrictFibre] using congrArg ((SymmetricAlgebra.lift (0 : G.group.LieAlg →ₗ[ℂ] ℂ)).comp
      (restrictFibre unitPoint)) (e.injective h1)
  rw [h3, apply_rightShift, toConv_unitPoint, one_mul]

end Composition

end FurtherTheorems.MooreTachikawa.CategoryTests

end
