import Canon.DerivedGeometry.DG.SingularityLocus.Kernel.Sanity
import Canon.LanglandsStatement.LocalSystem.Sanity
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport.Witnesses.TrivialSystem
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Existence
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.Lemmas.LanglandsTheory.LocalSystem.ConeBeyondWhole
import Canon.Lemmas.LanglandsTheory.LocalSystem.ConeTrivialGroup
import Canon.Lemmas.LanglandsTheory.LocalSystem.NilpotentImage
import Canon.Lemmas.LanglandsTheory.LocalSystem.NilpotentReductionCriterion
import Canon.Lemmas.LanglandsTheory.LocalSystem.ObstructedPoint
import Canon.Lemmas.LanglandsTheory.LocalSystem.ParabolicFiniteGroup
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpConical
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.SatakeTheory.Parabolic.IsAttractor

/-!
# Tests of the global nilpotent cone

* In every group of finite type in characteristic zero the whole group is parabolic.
* In `GL₂` the whole group and the upper triangular Borel subgroup are parabolic, the diagonal
  torus and the trivial subgroup are not; a map that is not a closed immersion never is.  In the
  group of two points the trivial subgroup is parabolic, Borel subgroups being connected.
* In a connected reductive group in characteristic zero the parabolic subgroups are, for the
  cocharacters `l`, the subgroups of the points `g` for which `l(t) g l(t)⁻¹` has a limit for
  `t → 0`.  With two simple roots one lies strictly between a Borel subgroup and the whole group.
* The map of local systems of an identity is the identity, of a composite the composite; the value
  of the image of a local system is the image of its value, so a constant map makes every local
  system constant; on `Spec k` the map of local systems remembers the map.
* For a connected reductive group on a smooth projective curve in characteristic zero, a horizontal
  section of the coadjoint bundle of a local system over a field is nilpotent exactly if over an
  extension it vanishes on a parabolic subgroup to which the local system is reduced, the condition
  that the cone puts on its points.  For `GL₂` the trivial local system on every such curve has a
  nonzero section that fulfils it and a section that does not.  That the points of the cone over a
  local system are exactly its nilpotent sections is proved with the theorem on the geometry of
  local systems.
* The zero section lies in the global nilpotent cone of a group with a Borel subgroup, the cone is
  stable under scaling, and for a split torus it is the zero section.
* The cone has points off the zero section exactly if some class in the first cohomology of the
  tangent complex of the local systems of `G`, at a local system reduced to a parabolic subgroup
  `P`, does not come from the local systems of `P`.
* For the classifying stack of the trivial group, on any scheme, the cone is the whole zero
  section and is not empty.
* For `η` other than the classifying map of the group, outside the source, the set is still that of
  the functionals that vanish on the deformations of some reduction; it then need neither contain
  the zero section nor lie in it.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry

namespace HopfAlgebra.NilpotentSupportSanity

open HopfPoint GLTwoBorelTorus
open scoped TensorProduct

variable {k : Type} [Field k] [IsAlgClosed k] {H : Type} [CommRing H] [HopfAlgebra k H]
  {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- With a Borel subgroup the whole group is parabolic. -/
theorem isParabolic_id (B : BorelTorus k H X) : IsParabolic (BialgHom.id k H) :=
  ⟨Function.surjective_id, B.borel, B.isBorel,
    fun x hx => by
      obtain rfl : x = 0 := RingHom.mem_ker.1 hx
      exact zero_mem _⟩

variable (k)

/-- In `GL₂` the whole group is parabolic. -/
theorem isParabolic_id_glTwo : IsParabolic (BialgHom.id k (G k)) :=
  isParabolic_id (glTwo k)

/-- For a group of finite type in characteristic zero a Borel subgroup exists, so the whole group
is parabolic. -/
theorem isParabolic_id_finiteType (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (H : Type u)
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] : IsParabolic (BialgHom.id k H) := by
  obtain ⟨J, hJ⟩ := HopfAlgebra.exists_minimal_isSmoothConnected_isSolvable (k := k) (H := H)
  exact ⟨Function.surjective_id, J, hJ, fun x hx => by
    obtain rfl : x = 0 := RingHom.mem_ker.1 hx
    exact zero_mem _⟩

/-- In `GL₂` the upper triangular Borel subgroup is parabolic. -/
theorem isParabolic_upper_glTwo :
    ∃ (H' : Type) (_ : CommRing H') (_ : HopfAlgebra k H') (π : G k →ₐc[k] H'),
      IsParabolic π ∧ RingHom.ker (π : G k →ₐ[k] H') = (glTwo k).borel :=
  haveI : ((glTwo k).borel).IsHopfIdeal k := (glTwo k).isBorel.1.1.1
  ⟨_, inferInstance, inferInstance, Bialgebra.Quotient.mkBialgHom (glTwo k).borel,
    ⟨Ideal.Quotient.mk_surjective, _, (glTwo k).isBorel, (Ideal.mk_ker).le⟩, Ideal.mk_ker⟩

/-- A nonzero nilpotent functional on the Lie algebra of `GL₂` vanishes on that of the upper
triangular Borel subgroup, so proper parabolic subgroups see more than the zero functional. -/
theorem exists_functional_zero_on_borel_glTwo [CharZero k] :
    ∃ φ : Module.Dual k (PointDerivation k (G k)), φ ≠ 0 ∧
      IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] φ) ∧
      ∃ (H' : Type) (_ : CommRing H') (_ : HopfAlgebra k H') (π : G k →ₐc[k] H'),
        IsParabolic π ∧ RingHom.ker (π : G k →ₐ[k] H') = (glTwo k).borel ∧
          ∀ ξ : PointDerivation k H', φ (PointDerivation.map π ξ) = 0 :=
  LanglandsTheory.exists_functional_zero_on_borel_glTwo k

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

/-- Agreement with the description by limits: a closed subgroup of a connected reductive group is
parabolic exactly if, for a cocharacter `l` of a maximal torus, its points are the `g` for which the
conjugates `l(t) g l(t)⁻¹`, given for invertible `t`, extend to `t = 0`. -/
theorem isParabolic_iff_exists_limit (hH : IsReductive k H) (B : BorelTorus k H X) {H' : Type u}
    [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} :
    IsParabolic π ↔ Function.Surjective π ∧ ∃ (T : BorelTorus k H X) (l : X →+ ℤ),
      ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Points k H R),
        let t := torusPoint (T.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (SatakeTheory.Parabolic.cocharacterPoint l R)
        (∀ a, π a = 0 → g.val.ofConv a = 0) ↔ ∀ a, ∃ p : Polynomial R, Polynomial.toLaurent p =
          (t * pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) g *
            t⁻¹).val.ofConv a :=
  have := hH.1
  (SatakeTheory.Parabolic.isParabolic_iff hH B).trans (and_congr_right' (exists_congr fun _ =>
    exists_congr fun _ => SatakeTheory.Parabolic.eq_attractorIdeal_iff))

/-- Example: in a connected reductive group with two simple roots, such as `SL₃`, some parabolic
subgroup lies strictly between a Borel subgroup and the whole group. -/
theorem exists_isParabolic_between (hH : IsReductive k H) (B : BorelTorus k H X) {α β : X}
    (hα : α ∈ B.simpleRoots) (hβ : β ∈ B.simpleRoots) (hαβ : α ≠ β) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'), IsParabolic π ∧
      ⊥ < RingHom.ker (π : H →ₐ[k] H') ∧ RingHom.ker (π : H →ₐ[k] H') < B.borel :=
  have := hH.1
  SatakeTheory.Parabolic.exists_isParabolic_between hH B hα hβ hαβ

end Reductive

omit [IsAlgClosed k] in
theorem diagTorus_entry (i j : Fin 2) :
    diagTorus k ((1 : k) ⊗ₜ[k] GLTwo.x i j) = diagEntry k i j :=
  diagAlgHom_x k i j

/-- In `GL₂` the trivial subgroup is not parabolic. -/
theorem not_isParabolic_counit_glTwo : ¬ IsParabolic (Bialgebra.counitBialgHom k (G k)) := by
  rintro ⟨-, J, hJ, hle⟩
  let aug : Ideal (G k) := RingHom.ker (Bialgebra.counitAlgHom k (G k))
  have hmax : aug.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (HopfPoint.counitAlgHom_surjective k (G k))
  have hne : J ≠ ⊤ := by
    rintro rfl
    obtain ⟨x⟩ := hJ.1.1.2.2.toNonempty
    exact x.2.ne_top (Ideal.eq_top_iff_one _ |>.2
      (by rw [Subsingleton.elim (1 : G k ⧸ (⊤ : Ideal (G k))) 0]; exact zero_mem _))
  have hJeq : aug = J := hmax.eq_of_le hne hle
  have hb : (glTwo k).borel ≤ aug :=
    fun x hx => (glTwo k).isBorel.1.1.1.counit_eq_zero hx
  have h2 : aug ≤ RingHom.ker ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) :=
    le_trans (hJeq.le.trans (hJ.2 (glTwo k).isBorel.1 (hb.trans hJeq.le)))
      (glTwo k).borel_le_ker_torus
  have hx : ((1 : k) ⊗ₜ[k] GLTwo.x 0 0 - 1 : G k) ∈ aug := by
    simp [aug, RingHom.mem_ker, GLTwo.counit_x]
  have h3 : diagTorus k ((1 : k) ⊗ₜ[k] GLTwo.x 0 0) = 1 := by
    have := h2 hx
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this
  rw [diagTorus_entry] at h3
  simp [diagEntry, e, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_left_inj] at h3

/-- In `GL₂` the diagonal torus, which is in a Borel subgroup and contains none, is not
parabolic. -/
theorem not_isParabolic_torus_glTwo : ¬ IsParabolic (glTwo k).torus := by
  rintro ⟨-, J, hJ, hle⟩
  have hJb : RingHom.ker ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) ≤
      (glTwo k).borel :=
    hle.trans (hJ.2 (glTwo k).isBorel.1 ((glTwo k).borel_le_ker_torus.trans hle))
  let h : G k →ₐ[k] k := GLTwo.ofMatrix (k := k) (K := k) (R := k) (MatrixTwo.mk 1 1 0 1 (by simp))
  have hb : (glTwo k).borel ≤ RingHom.ker h := by
    refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
    rintro _ rfl
    simp [h]
  have hx : (1 : k) ⊗ₜ[k] GLTwo.x 0 1 ∈
      RingHom.ker ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) := by
    rw [RingHom.mem_ker]
    change diagTorus k ((1 : k) ⊗ₜ[k] GLTwo.x 0 1) = 0
    rw [diagTorus_entry]
    simp [diagEntry]
  have := hb (hJb hx)
  simp [h] at this

/-- A Borel subgroup is connected: in the group of two points the trivial subgroup is parabolic. -/
theorem isParabolic_counit_zmodTwo (k : Type u) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    IsParabolic (Bialgebra.counitBialgHom k (AddMonoidAlgebra k (ZMod 2))) :=
  LanglandsTheory.isParabolic_counit_zmodTwo k h2

/-- A map onto the trivial group from a larger one is no closed subgroup, so not parabolic. -/
theorem not_isParabolic_unit :
    ¬ IsParabolic (Bialgebra.unitBialgHom k (AddMonoidAlgebra k ℤ)) := by
  rintro ⟨hs, -⟩
  obtain ⟨c, hc⟩ := hs (AddMonoidAlgebra.single 1 1)
  have h : AddMonoidAlgebra.single (0 : ℤ) c = AddMonoidAlgebra.single 1 1 := by
    rw [← hc]
    exact (congrFun AddMonoidAlgebra.coe_algebraMap c).symm
  rcases AddMonoidAlgebra.single_inj.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact zero_ne_one h1
  · exact one_ne_zero h2

end HopfAlgebra.NilpotentSupportSanity

namespace LanglandsStatement.NilpotentSupportSanity

open AlgebraicGeometry DerivedGeometry.Prestack

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {Z₀ Z₁ Z₂ : Prestack k}

/-- Composition with the identity changes no local system. -/
theorem localSystemsMap_id : localSystemsMap X (𝟙 Z₀) = 𝟙 (localSystems X Z₀) :=
  LanglandsStatement.localSystemsMap_id X

/-- Composition with a composite is the composite. -/
theorem localSystemsMap_comp (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    localSystemsMap X (f ≫ g) = localSystemsMap X f ≫ localSystemsMap X g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦
      congrArg (InfinityCat.MappingSimplex.mk _) (Category.assoc _ _ _).symm))

/-- Evaluation carries composition with `f` to `f`: this is the map of local systems of `f`. -/
theorem universalLocalSystem_localSystemsMap (f : Z₀ ⟶ Z₁) :
    LocalSystemSanity.timesDeRham (localSystemsMap X f).hom ≫ universalLocalSystem X Z₁ =
      universalLocalSystem X Z₀ ≫ f.hom := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
    fun p => ?_))
  refine (InfinityCat.mappingFibration.evalSimplex_congr
    (h := InfinityCat.mappingFibration.pairRight_hom _) ?_ ?_).trans
    (InfinityCat.mappingFibration.Sanity.evalSimplex_postcomp f.hom
      (InfinityCat.mappingFibration.pairLeft p) (InfinityCat.mappingFibration.pairRight p)
      (InfinityCat.mappingFibration.pairRight_hom p))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (Limits.pullback.lift_fst (f := (localSystems X Z₁).obj.hom)
        (g := (schemeDeRham X).obj.hom)
        (Limits.pullback.fst (localSystems X Z₀).obj.hom (schemeDeRham X).obj.hom ≫
          (localSystemsMap X f).hom.left) (Limits.pullback.snd _ _)
        (by rw [Category.assoc, Over.w (localSystemsMap X f).hom, Limits.pullback.condition]))
      n) p
  · exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Limits.pullback.lift_snd (f := (localSystems X Z₁).obj.hom)
        (g := (schemeDeRham X).obj.hom)
        (Limits.pullback.fst (localSystems X Z₀).obj.hom (schemeDeRham X).obj.hom ≫
          (localSystemsMap X f).hom.left) (Limits.pullback.snd _ _)
        (by rw [Category.assoc, Over.w (localSystemsMap X f).hom, Limits.pullback.condition]))
      n) p)

/-- The value of the image of a local system at a point is the image of its value. -/
theorem valueAt_localSystemsMap (g : Z₀ ⟶ Z₁)
    (c : (Prestack.point k).obj ⟶ (localSystems X Z₀).obj)
    (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj) :
    LocalSystemSanity.valueAt (c ≫ (localSystemsMap X g).hom) s =
      LocalSystemSanity.valueAt c s ≫ g.hom.left := by
  have h := congrArg CommaMorphism.left (universalLocalSystem_localSystemsMap X g)
  refine Eq.trans ?_ ((congrArg (Limits.pullback.lift c.left s.left
    ((Over.w c).trans (Over.w s).symm) ≫ ·) h).trans (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ (universalLocalSystem X Z₁).left) ?_).trans (Category.assoc _ _ _)
  refine Limits.pullback.hom_ext ?_ ?_
  · exact (Limits.pullback.lift_fst _ _ _).trans ((congrArg (· ≫ (localSystemsMap X g).hom.left)
      (Limits.pullback.lift_fst _ _ _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _).symm).trans
          (Category.assoc _ _ _).symm)))
  · exact (Limits.pullback.lift_snd _ _ _).trans ((Limits.pullback.lift_snd _ _ _).symm.trans
      ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm))

/-- Example: composition with the constant map of `X_dR` at a point `x` makes every local system
with values in `X_dR`, the tautological one and the constant ones among them, constant at `x`. -/
theorem valueAt_localSystemsMap_const (x : Prestack.point k ⟶ schemeDeRham X)
    (c : (Prestack.point k).obj ⟶ (localSystems X (schemeDeRham X)).obj)
    (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj) :
    LocalSystemSanity.valueAt
      (c ≫ (localSystemsMap X (Prestack.toPoint (schemeDeRham X) ≫ x)).hom) s = x.hom.left := by
  refine (valueAt_localSystemsMap X _ c s).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ x.hom.left) ((Category.assoc _ _ _).trans ?_)).trans (Category.id_comp _)))
  refine (congrArg (_ ≫ ·) (Over.w (universalLocalSystem X (schemeDeRham X)))).trans ?_
  exact (Limits.pullback.lift_snd_assoc _ _ _ _).trans (Over.w s)

/-- On `Spec k`, where local systems with values in `Z` are `Z`, a map is determined by its map of
local systems. -/
theorem localSystemsMap_injective (Z₀ Z₁ : Prestack k) :
    Function.Injective fun f : Z₀ ⟶ Z₁ =>
      localSystemsMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) f := by
  intro f g (h : localSystemsMap _ f = localSystemsMap _ g)
  obtain ⟨τ, hτ⟩ :=
    LocalSystemSanity.exists_trivial_systems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z₀
  have : IsIso (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj.hom :=
    isIso_schemeDeRham_proj k
  have key : ∀ e : Z₀ ⟶ Z₁, Limits.pullback.fst _ _ ≫ e.hom.left =
      (LocalSystemSanity.timesDeRham τ ≫
        LocalSystemSanity.timesDeRham (localSystemsMap _ e).hom ≫
          universalLocalSystem (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z₁).left := fun e => by
    rw [universalLocalSystem_localSystemsMap]
    exact (congrArg (· ≫ e.hom.left) hτ.symm).trans (Category.assoc _ _ _)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  rw [← cancel_epi (Limits.pullback.fst Z₀.obj.hom
    (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj.hom), key f, key g, h]

/-- Example: along a reduction `π : pt ⟶ Z` to the trivial subgroup, on every scheme, each family
of local systems with values in the point goes to the constant family at `π`, the trivial local
system when `π` is the trivial torsor. -/
theorem timesDeRham_localSystemsMap_point {T : Prestack k} (π : Prestack.point k ⟶ Z₀)
    (s : T.obj ⟶ (localSystems X (Prestack.point k)).obj) :
    LocalSystemSanity.timesDeRham (s ≫ (localSystemsMap X π).hom) ≫ universalLocalSystem X Z₀ =
      Over.homMk (Limits.pullback.snd T.obj.hom (schemeDeRham X).obj.hom ≫
        (schemeDeRham X).obj.hom) (Category.comp_id _) ≫ π.hom := by
  have hc : LocalSystemSanity.timesDeRham (s ≫ (localSystemsMap X π).hom) =
      LocalSystemSanity.timesDeRham s ≫
        LocalSystemSanity.timesDeRham (localSystemsMap X π).hom :=
    Over.OverMorphism.ext (Limits.pullback.hom_ext (by
      simp only [Over.comp_left, Over.homMk_left, Category.assoc]
      erw [Limits.pullback.lift_fst, Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc]
      simp) (by
      simp only [Over.comp_left, Over.homMk_left, Category.assoc]
      erw [Limits.pullback.lift_snd, Limits.pullback.lift_snd, Limits.pullback.lift_snd]))
  rw [hc, Category.assoc, universalLocalSystem_localSystemsMap, ← Category.assoc]
  exact congrArg (· ≫ π.hom) (Over.OverMorphism.ext
    ((Category.comp_id _).symm.trans (Over.w _)))

/-- The affine line over `k`. -/
abbrev line (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin 1) k)))

/-- The map of the de Rham line of the constant map `0` of the line. -/
def zeroMap (k : Type u) [CommRing k] : schemeDeRham (line k) ⟶ schemeDeRham (line k) :=
  ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap
    ((Scheme.schemePoints (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (MvPolynomial.aeval fun _ => (0 : MvPolynomial (Fin 1) k))).op)))

/-- A morphism of schemes acts on the points of de Rham prestacks by composition. -/
theorem deRhamMap_pointsEquiv {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))}
    (α : X ⟶ Y) (A : (animatedAlgebras k) _⦋0⦌)
    (f : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj
      (LocalSystemSanity.reducedAlgebra A)) :
    (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap
        ((Scheme.schemePoints (CommRingCat.of k)).map α))).hom.left.app (op ⦋0⦌)
          ((LocalSystemSanity.pointsEquiv X A).symm f).1 =
      ((LocalSystemSanity.pointsEquiv Y A).symm (f ≫ α)).1 :=
  Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) rfl)

/-- The constant map `0` moves the point `1` of the de Rham line. -/
theorem zeroMap_ne_id (k : Type u) [Field k] : zeroMap k ≠ 𝟙 _ := by
  intro h
  let A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  have : Nontrivial (LocalSystemSanity.reducedAlgebra A : Type u) :=
    nontrivial_reducedPiZero_discrete (CommAlgCat.of k k)
  let φ : CommAlgCat.of k (MvPolynomial (Fin 1) k) ⟶ LocalSystemSanity.reducedAlgebra A :=
    CommAlgCat.ofHom (MvPolynomial.aeval fun _ => 1)
  let e := Scheme.SchemePointsSanity.pointsSpecEquiv (CommRingCat.of k)
    (CommAlgCat.of k (MvPolynomial (Fin 1) k)) (LocalSystemSanity.reducedAlgebra A)
  let z : CommAlgCat.of k (MvPolynomial (Fin 1) k) ⟶ CommAlgCat.of k (MvPolynomial (Fin 1) k) :=
    CommAlgCat.ofHom (MvPolynomial.aeval fun _ => (0 : MvPolynomial (Fin 1) k))
  let α : line k ⟶ line k := (algSpec (CommRingCat.of k)).map z.op
  have hid : (zeroMap k).hom.left.app (op ⦋0⦌)
      ((LocalSystemSanity.pointsEquiv (line k) A).symm (e φ)).1 =
        ((LocalSystemSanity.pointsEquiv (line k) A).symm (e φ)).1 := by
    rw [h]; rfl
  have h1 : e φ ≫ α = e φ :=
    (LocalSystemSanity.pointsEquiv (line k) A).symm.injective
      (Subtype.ext ((deRhamMap_pointsEquiv α A (e φ)).symm.trans hid))
  have h2 : z ≫ φ = φ := e.injective (((algSpec (CommRingCat.of k)).map_comp φ.op z.op).trans h1)
  have h3 : φ.hom (z.hom (MvPolynomial.X (0 : Fin 1))) = φ.hom (MvPolynomial.X (0 : Fin 1)) :=
    congrArg (fun ψ => ψ.hom (MvPolynomial.X (0 : Fin 1))) h2
  simp only [φ, z, CommAlgCat.hom_ofHom, MvPolynomial.aeval_X, map_zero] at h3
  exact zero_ne_one (α := (LocalSystemSanity.reducedAlgebra A : Type u))
    (h3.trans (MvPolynomial.aeval_X _ _))

/-- Value: on `Spec k` the map of local systems of the constant map `0` of the de Rham line is not
the identity. -/
theorem localSystemsMap_zeroMap_ne_id (k : Type u) [Field k] :
    localSystemsMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (zeroMap k) ≠ 𝟙 _ := fun h =>
  zeroMap_ne_id k (localSystemsMap_injective _ _ (h.trans (localSystemsMap_id _).symm))

section Nilpotency

open HopfAlgebra ClassicalLanglands LanglandsSpectral MonoidalCategory

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

/-- The condition that the cone puts on its points, for a horizontal section `s` of the coadjoint
bundle of a local system `A` over a field: over an extension of the field `s` vanishes on the Lie
algebra of a parabolic subgroup to which `A` is reduced. -/
def VanishesOnReduction [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (s : A.horizontalSections (coadjointComodule k H)) : Prop :=
  ∃ (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (_ : IsField B.toBunPoint.algebra) (m : A ⟶ B) (P : Type u) (_ : CommRing P)
    (_ : HopfAlgebra k P) (_ : Algebra.FiniteType k P) (π : H →ₐc[k] P), IsParabolic π ∧
    ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of P)).asOver (Spec (CommRingCat.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)))
      (c : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.toBunPoint.torsor)
      (hc : w.IsCompatible c B.connection),
      reductionSections B c w hc ⟨_, pullbackSection_mem_horizontalSections m _ s⟩ = 0

/-- Agreement with nilpotency, in the setting of the source: for a connected reductive group in
characteristic zero and a local system over a field on a smooth projective curve, a horizontal
section of the coadjoint bundle fulfils this condition exactly if it is nilpotent. -/
theorem isNilpotentSection_iff [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) [IsSmoothProjectiveCurve X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H)) :
    A.IsNilpotentSection s ↔ VanishesOnReduction A s :=
  LanglandsTheory.isNilpotentSection_iff_exists_reductionSections_eq_zero hH A hA s

/-- Values: for `GL₂`, on every smooth projective curve, the trivial local system has a nonzero
section that fulfils this condition and a section that does not. -/
theorem exists_vanishesOnReduction_glTwo (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ A : LocalSystemPoint X
        ((Spec (CommRingCat.of (GLTwoBorelTorus.G k))).asOver (Spec (CommRingCat.of k))),
      (∃ s, s ≠ 0 ∧ VanishesOnReduction A s) ∧ ∃ s, ¬ VanishesOnReduction A s := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hH := LanglandsSatake.isReductive_glTwo k
  obtain ⟨A, hA, ⟨s, h0, hs⟩, t, ht⟩ := exists_isNilpotentSection_glTwo k X
  exact ⟨A, ⟨s, h0, (isNilpotentSection_iff hH A hA s).1 hs⟩, t,
    fun h => ht ((isNilpotentSection_iff hH A hA t).2 h)⟩

end Nilpotency

/-- For every classifying stack of a group with a Borel subgroup the zero section, the local
systems with zero functional, lies in the global nilpotent cone. -/
theorem zeroSection_subset [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {η : classifyingPoints k H ⟶ Z₀.obj} (hη : IsClassifyingStack k H η)
    (hG : HopfAlgebra.IsParabolic (BialgHom.id k H))
    (y : (smoothPoints (localSystems X Z₀) : SSet.{u + 1}) _⦋0⦌) :
    DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra (localSystems X Z₀)).app _ y)).1 ⊆
      nilpotentSupport X H η y :=
  let ⟨_, J, hJ, _⟩ := hG
  zeroSectionLocus_subset_nilpotentSupport X hη ⟨J, hJ⟩ y

/-- **Nonzero points.**  In the source's setting, where the affines smooth over the stack of local
systems are quasi-smooth of finite type, let an affine smooth over the local systems of a parabolic
subgroup map to one of them, `f : Z' → Z`.  If not all of `H¹(f*T(Z))` comes from `H¹(T(Z'))`, the
cone has points over `Z` off the zero section. -/
theorem exists_mem_off_zeroSection_of_parabolic [IsAlgClosed k] [CharZero k] {H P : Type u}
    [CommRing H] [HopfAlgebra k H] [CommRing P] [HopfAlgebra k P]
    {η : classifyingPoints k H ⟶ Z₀.obj}
    (hLS : ∀ y : (smoothPoints (localSystems X Z₀) : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
        (algebraOf ((smoothPoints.algebra (localSystems X Z₀)).app _ y)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra (localSystems X Z₀)).app _ y)))
    {π : H →ₐc[k] P} (hπ : HopfAlgebra.IsParabolic π) {Z' : Prestack k}
    {η' : classifyingPoints k P ⟶ Z'.obj} (hη' : IsClassifyingStack k P η') {f : Z' ⟶ Z₀}
    (hf : IsInducedClassifyingMap π η' η f)
    {y : (smoothPoints (localSystems X Z₀) : SSet.{u + 1}) _⦋0⦌}
    {y' : (smoothPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y.1 ((dgPointsMap (localSystemsMap X f)).app _ y'.1))
    {φ : (algebraOf ((smoothPoints.algebra (localSystems X Z₀)).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra (localSystems X Z')).app _ y')).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra (localSystems X Z₀)).app _ e.edge)
    (h : ¬ Function.Surjective (DG.tangentClassMap φ)) :
    ∃ p ∈ nilpotentSupport X H η y, p ∉ zeroSectionCondition (localSystems X Z₀) y := by
  have := (hLS y).1
  rw [← DG.KernelSanity.forall_annihilatesImage_iff φ (algebraOf _).2 (algebraOf _).2
    (hLS y).2] at h
  push Not at h
  obtain ⟨x, hx, hp⟩ := h
  refine ⟨_, SupportCondition.subset_ofCharts _ ⟨P, inferInstance, inferInstance, π, Z', η', f, hπ,
    hη', hf, y', e, φ, x, hφ, hx, rfl⟩, ?_⟩
  rwa [zeroSectionCondition_apply _ (fun y => (hLS y).1) fun y => (hLS y).2]

/-- All classes of `H¹(T(Z))`, for the affine `Z` of `y`, come from the local systems of parabolic
subgroups: if an affine `Z'` smooth over those of a parabolic subgroup maps to the local systems of
the group through `Z`, by `f : Z' → Z`, then `H¹(T(Z')) → H¹(f*T(Z))` is surjective. -/
def ClassesReduce [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    (η : classifyingPoints k H ⟶ Z₀.obj)
    (y : (smoothPoints (localSystems X Z₀) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ (P : Type u) [CommRing P] [HopfAlgebra k P] (π : H →ₐc[k] P) (Z' : Prestack k)
    (η' : classifyingPoints k P ⟶ Z'.obj) (f : Z' ⟶ Z₀), HopfAlgebra.IsParabolic π →
    IsClassifyingStack k P η' → IsInducedClassifyingMap π η' η f →
    ∀ (y' : (smoothPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌)
      (e : SSet.Edge y.1 ((dgPointsMap (localSystemsMap X f)).app _ y'.1))
      (φ : (algebraOf ((smoothPoints.algebra (localSystems X Z₀)).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra (localSystems X Z')).app _ y')).1),
      (algebraEdge φ).edge = (dgPoints.algebra (localSystems X Z₀)).app _ e.edge →
        Function.Surjective (DG.tangentClassMap φ)

/-- In the source's setting the cone has points over `Z` off the zero section if some class of
`H¹(T(Z))` does not come from the local systems of a parabolic subgroup. -/
theorem exists_mem_off_zeroSection [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {η : classifyingPoints k H ⟶ Z₀.obj}
    (hLS : ∀ y : (smoothPoints (localSystems X Z₀) : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
        (algebraOf ((smoothPoints.algebra (localSystems X Z₀)).app _ y)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra (localSystems X Z₀)).app _ y)))
    {y : (smoothPoints (localSystems X Z₀) : SSet.{u + 1}) _⦋0⦌} (h : ¬ ClassesReduce X η y) :
    ∃ p ∈ nilpotentSupport X H η y, p ∉ zeroSectionCondition (localSystems X Z₀) y := by
  simp only [ClassesReduce, not_forall] at h
  obtain ⟨P, _, _, π, Z', η', f, hπ, hη', hf, y', e, φ, hφ, h⟩ := h
  exact exists_mem_off_zeroSection_of_parabolic X hLS hπ hη' hf e hφ h

/-- Example: so it is at the point of the spectrum of `k[ε]`, `|ε| = 1`, for the trivial group and
the local systems on `Spec k`. -/
theorem exists_not_subset_zeroSection (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (Z : Prestack k) (η : classifyingPoints k k ⟶ Z.obj)
      (y : (smoothPoints (localSystems (LanglandsTheory.pointScheme k) Z) : SSet.{u + 1}) _⦋0⦌),
      ¬ nilpotentSupport (LanglandsTheory.pointScheme k) k η y ⊆ zeroSectionCondition _ y := by
  obtain ⟨Z, f, hLS, y, y', e, φ, hφ, h⟩ := LanglandsTheory.exists_obstructed_point k
  obtain ⟨η, hη⟩ := LanglandsTheory.exists_isClassifyingStack_trivial (k := k)
  have hf : IsInducedClassifyingMap (BialgHom.id k k) η (η ≫ f.hom) f :=
    InfinityCat.areNaturallyEquivalentOver_comp_overHom Z.property f.hom
      (isInducedClassifyingMap_id η)
  obtain ⟨p, hp, h0⟩ := exists_mem_off_zeroSection _ hLS fun h' => h (h' k (BialgHom.id k k) _ η f
    (HopfAlgebra.NilpotentSupportSanity.isParabolic_id_finiteType k k) hη hf y' e φ hφ)
  exact ⟨Z, _, y, fun h => h0 (h hp)⟩

/-- **No others.**  If the stacks of local systems are quasi-smooth, the cone over `Z` lies in the
zero section exactly if all classes of `H¹(T(Z))` come from the local systems of parabolic
subgroups. -/
theorem subset_zeroSection_iff [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {η : classifyingPoints k H ⟶ Z₀.obj}
    (hLS : IsQuasiSmoothStack (localSystems X Z₀))
    (hP : ∀ (P : Type u) [CommRing P] [HopfAlgebra k P] (π : H →ₐc[k] P) (Z' : Prestack k)
      (η' : classifyingPoints k P ⟶ Z'.obj), HopfAlgebra.IsParabolic π →
        IsClassifyingStack k P η' → IsQuasiSmoothStack (localSystems X Z'))
    (y : (smoothPoints (localSystems X Z₀) : SSet.{u + 1}) _⦋0⦌) :
    nilpotentSupport X H η y ⊆ zeroSectionCondition (localSystems X Z₀) y ↔
      ClassesReduce X η y := by
  have hft := finiteType_zeroHomology_smoothPoints hLS.2.1
  refine ⟨fun h => by_contra fun hs => ?_, fun h p hp => ?_⟩
  · obtain ⟨p, hp, h0⟩ := exists_mem_off_zeroSection X
      (fun y => ⟨hft y, hLS.isQuasiSmoothAlgebra y⟩) hs
    exact h0 (h hp)
  · rw [nilpotentSupport_apply X (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hLS
      hP] at hp
    obtain ⟨P, _, _, π, Z', η', f, hπ, hη', hf, y', e, φ, x, hφ, hx, rfl⟩ := hp
    have := hft y
    rw [zeroSectionCondition_apply _ hft hLS.isQuasiSmoothAlgebra]
    exact (DG.KernelSanity.forall_annihilatesImage_iff φ (algebraOf _).2 (algebraOf _).2
      (hLS.isQuasiSmoothAlgebra y)).2 (h P π Z' η' f hπ hη' hf y' e φ hφ) x hx

/-- The group is not its only parabolic: some cone has a point although its map from the classifying
prestack extends to no classifying stack of an isomorphic group. -/
theorem exists_mem_of_no_extension [IsAlgClosed k] [CharZero k] :
    ∃ (S : Over (Spec (CommRingCat.of k))) (G : Type u) (_ : CommRing G) (_ : HopfAlgebra k G)
      (Z : Prestack k) (η : classifyingPoints k G ⟶ Z.obj)
      (y : (smoothPoints (localSystems S Z) : SSet.{u + 1}) _⦋0⦌),
      (nilpotentSupport S G η y).Nonempty ∧
        ∀ (G' : Type u) [CommRing G'] [HopfAlgebra k G'] (e : G ≃ₐc[k] G') (Z' : Prestack k)
          (η' : classifyingPoints k G' ⟶ Z'.obj), IsClassifyingStack k G' η' →
          ∀ f : Z' ⟶ Z, ¬ IsInducedClassifyingMap (e : G →ₐc[k] G') η' η f := by
  obtain ⟨S, G, _, _, Z, η, y, p, hno, hp⟩ :=
    LanglandsTheory.exists_mem_nilpotentSupport_not_whole k
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
  exact ⟨S, G, inferInstance, inferInstance, Z, η, y, ⟨p, hp⟩,
    fun G' _ _ e Z' η' hη' f => hno G' _ Z' η' f e.bijective hη'⟩

/-- Value: the cone of the classifying stack of a split torus is the zero section, once the stack of
local systems is quasi-smooth. -/
theorem nilpotentSupport_torus [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {η : classifyingPoints k H ⟶ Z₀.obj} (hη : IsClassifyingStack k H η)
    (hLS : IsQuasiSmoothStack (localSystems X Z₀)) {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    nilpotentSupport X H η = zeroSectionCondition (localSystems X Z₀) :=
  nilpotentSupport_eq_zeroSectionCondition X
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hη hLS e

/-- The cone is stable under scaling, once the stacks of local systems are quasi-smooth. -/
theorem genericScaling_mem [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {η : classifyingPoints k H ⟶ Z₀.obj}
    (hLS : IsQuasiSmoothStack (localSystems X Z₀))
    (hP : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
      (η' : classifyingPoints k H' ⟶ Z'.obj), HopfAlgebra.IsParabolic π →
        IsClassifyingStack k H' η' → IsQuasiSmoothStack (localSystems X Z'))
    (y : (smoothPoints (localSystems X Z₀) : SSet.{u + 1}) _⦋0⦌)
    {p : ChartSingularities (localSystems X Z₀) y} (hp : p ∈ nilpotentSupport X H η y) :
    DG.genericScaling _ p ∈ nilpotentSupport X H η y := by
  rw [nilpotentSupport_apply X (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hLS hP]
    at hp ⊢
  exact genericScaling_mem_nilpotentPoints X hLS hp

/-- Non-example: for every group and a map of its classifying prestack through one point of the
line, a closed point of the zero section over another point is outside the cone, no reduction
reaching it. -/
theorem exists_zeroSection_not_mem [IsAlgClosed k] [Algebra ℚ k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] :
    ∃ (A : (animatedAlgebras k) _⦋0⦌) (π : Prestack.point k ⟶ Prestack.Spec A)
      (y : (smoothPoints (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
        (Prestack.Spec A)) : SSet.{u + 1}) _⦋0⦌)
      (p : PrimeSpectrum (DG.SingularityRing (algebraOf
        ((smoothPoints.algebra (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
          (Prestack.Spec A))).app _ y)).1)),
      p ∈ DG.zeroSectionLocus _ ∧ p.asIdeal.IsMaximal ∧
        p ∉ nilpotentSupport (Over.mk (𝟙 (Spec (CommRingCat.of k)))) H
          (Over.homMk (classifyingPoints k H).hom (Category.comp_id _) ≫ π.hom) y :=
  LanglandsTheory.exists_zeroSection_notMem_nilpotentSupport k H

/-- Example: for the classifying stack of the trivial group, on every scheme, some smooth point
has all its singularities in the zero section and in the cone, which is not empty there. -/
theorem exists_trivialGroup_cone [IsAlgClosed k] [CharZero k]
    (S : Over (Spec (CommRingCat.of k))) :
    ∃ (η : classifyingPoints k k ⟶ (Prestack.point k).obj)
      (y : (smoothPoints (localSystems S (Prestack.point k)) : SSet.{u + 1}) _⦋0⦌),
      IsClassifyingStack k k η ∧ nilpotentSupport S k η y = DG.zeroSectionLocus _ ∧
        (nilpotentSupport S k η y).Nonempty := by
  obtain ⟨η, y, hη, hcone, hzero, hne⟩ := LanglandsTheory.exists_trivialGroup_cone_eq_univ k S
  exact ⟨η, y, hη, hcone.trans hzero.symm, hne⟩

end LanglandsStatement.NilpotentSupportSanity

end
