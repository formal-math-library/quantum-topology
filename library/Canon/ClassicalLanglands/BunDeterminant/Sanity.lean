import Canon.ClassicalLanglands.BunDeterminant
import Canon.ClassicalLanglands.BunDeterminant.TwistedBundle.Sanity
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PerfectTwist
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.FurtherNotions.BunDeterminant.Centre
import Canon.Lemmas.FurtherNotions.DetCohomology.BunMultiplicative
import Canon.Lemmas.FurtherNotions.DetCohomology.BunProjectiveLine
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant.TrivialBundle
import Canon.Lemmas.FurtherProofs.BundleProducts.Determinants

/-!
# Tests for determinant bundles on moduli of bundles

For a vector bundle `L` on a curve the determinants of cohomology of the bundles `V_P ⊗ L` of
families form a line bundle on `Bun_G`, with the base change maps as comparison maps.

On the projective line the determinants of cohomology of families of line bundles are computed for
the twists `O`, `O(-1)` and `O(-2)`. They are multiplicative in the representation, agree for dual
representations when the twist is a square root of the canonical bundle, and split at bundles that
are induced from a subgroup. On the determinant of a bundle of a commutative group a translation,
as an automorphism of the bundle, acts with the Euler characteristic as exponent. Those of a
representation `G → GL_n` are the inverse image of the determinant bundle of the universal vector
bundle, along the map from the stack of `G`-bundles to that of `GL_n`-bundles.

On a curve the normalised determinant bundle is `P ↦ D(V_P ⊗ L)` divided by its value at the trivial
bundle; for the adjoint representation it is made of the lines `D(ad P)`. It is multiplicative in
the representation, and for representations of determinant one it does not depend on the twist. On
the projective line it has the values of the determinants of cohomology.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.BunDeterminantSanity

open _root_.AlgebraicGeometry.DetCohomology _root_.DetCohomology ClassicalLanglands

section Stack

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} {V : FDComod.{u, u} k H} {L : C.left.Modules}

/-- A zero twist gives zero bundles. -/
theorem isZero_twistedBundle (hL : IsZero L)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    IsZero (Bun.twistedBundle V (Bun.perfectTwist L) P) :=
  Bun.isZero_twistedBundle P V (Bun.isZero_perfectTwist hL)

/-- The module of determinants of cohomology is a line bundle on the moduli stack. -/
theorem isLineBundle_detCohomologyModule :
    (Bun.detCohomologyModule (C := C) V L).IsLineBundle :=
  ⟨fun P => isLocallyFreeOfRank_detCohomology
    (Bun.isBundleFamily_twistedBundle V L P).exists_resolution⟩

/-- At a point the normalised determinant of a trivial representation is trivial. -/
theorem normalisedDet_point_trivial
    (hV : ∀ v : V, V.coact v = TensorProduct.tmul k v (1 : H))
    (T : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (C ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
    Nonempty ((Bun.normalisedDet V L).obj ⟨Over.mk (𝟙 (Spec (CommRingCat.of k))), T⟩ ≅
      Scheme.Modules.structureModule (Spec (CommRingCat.of k))) := by
  let P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) := ⟨_, T⟩
  let t : Bun.trivialDet C V (Bun.perfectTwist L) ≅ (Bun.detCohomologyModule V L).obj P :=
    @asIso _ _ _ _ _ (isIso_detCohomologyMap
      (TwistedBundleSanity.twistedBundleTrivialIso hV (Bun.perfectTwist L) P))
  have hD : Scheme.Modules.IsLocallyFreeOfRank 1 (Bun.trivialDet C V (Bun.perfectTwist L)) :=
    (isLineBundle_detCohomologyModule.isLocallyFree P).of_iso t.symm
  have h := Scheme.Modules.isIso_dualEval (CurveBridge.exists_frame_fin hD)
  exact ⟨Scheme.Modules.tensorMapIso t.symm ((Scheme.Modules.pullbackId _).app _) ≪≫
    @asIso _ _ _ _ (Scheme.Modules.dualEval (Bun.trivialDet C V (Bun.perfectTwist L))) h⟩

/-- The normalised determinant has comparison isomorphisms. -/
theorem isIso_normalisedDet_map (_ : L.IsVectorBundle)
    {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) :
    IsIso ((Bun.normalisedDet V L).map φ) :=
  inferInstance

variable [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]

/-- **The case of the source.** For a vector bundle `L` on a smooth projective curve nothing is
replaced: the module has the values `D(V_P ⊗ L)`, and its comparison maps are the base change
maps. -/
theorem exists_detCohomologyModule_eq (hL : L.IsVectorBundle) :
    ∃ h₁ h₂ h₃, Bun.detCohomologyModule V L =
      ⟨fun P => detCohomology C.hom P.base (Bun.twistedBundle V L P),
        fun φ => detBaseChange φ.base
            (isBundleFamily_curve (Bun.isVectorBundle_twistedBundle _ V hL)) ≫
          detCohomologyMap (asIso (Bun.twistedBundleComparison V L φ)), h₁, h₂, h₃⟩ :=
  ⟨_, _, _, Bun.detCohomologyModule_eq V hL⟩

/-- On a curve the normalised determinant has invertible values. -/
theorem isLocallyFreeOfRank_normalisedDet (hL : L.IsVectorBundle)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Scheme.Modules.IsLocallyFreeOfRank 1 ((Bun.normalisedDet V L).obj P) :=
  (Bun.isLineBundle_normalisedDet V hL).isLocallyFree P

/-- On a curve the normalised determinant is a line bundle on the moduli stack. -/
theorem isLineBundle_normalisedDet (hL : L.IsVectorBundle) :
    (Bun.normalisedDet (C := C) V L).IsLineBundle :=
  Bun.isLineBundle_normalisedDet V hL

end Stack

/-! ### Values and properties of the determinants of cohomology -/

section DetCohomologyModule

open ClassifyingStack (multiplicativeGroup)
open HopfAlgebra (adjointComodule BorelTorus IsReductive)

/-- **Values on the projective line.** Let `N` be a line bundle on a base and `y` a rational point
of the projective line. A family of bundles of the multiplicative group with line the inverse image
of `N` has determinants of cohomology `N`, `O` and the dual of `N` for the twists `O`, `O(-y)` and
`O(-2y)`: its cohomology is `N` in degree `0`, then zero, then `N` in degree `1`, and the
determinant is `det H⁰ ⊗ (det H¹)⁻¹`. -/
theorem exists_detCohomologyModule_projectiveLine {k : Type u} [Field k] [IsAlgClosed k]
    {S : Over (Spec (.of k))} {N : S.left.Modules} (hN : N.IsInvertible)
    {y : Spec (.of k) ⟶ (projectiveLine k).left} (hy : y ≫ (projectiveLine k).hom = 𝟙 _) :
    ∃ F : SchemeTorsor (multiplicativeGroup k) (projectiveLine k ⊗ S),
      Nonempty (F.associatedBundle (FDComod.character k (1 : ℤ)) ≅
        (Scheme.Modules.pullback (pullback.snd (projectiveLine k).hom S.hom)).obj N) ∧
      Nonempty ((Bun.detCohomologyModule (FDComod.character k (1 : ℤ))
        (Scheme.Modules.structureModule (projectiveLine k).left)).obj ⟨S, F⟩ ≅ N) ∧
      Nonempty ((Bun.detCohomologyModule (FDComod.character k (1 : ℤ))
        (Scheme.Modules.idealModule y)).obj ⟨S, F⟩ ≅ Scheme.Modules.structureModule S.left) ∧
      Nonempty ((Bun.detCohomologyModule (FDComod.character k (1 : ℤ)) (Scheme.Modules.tensorObj
        (Scheme.Modules.idealModule y) (Scheme.Modules.idealModule y))).obj ⟨S, F⟩ ≅
          Scheme.Modules.dual N) :=
  FurtherNotions.exists_detCohomologyModule_projectiveLine hN hy

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] {L : C.left.Modules}

/-- **Exact sequences.** On `Bun_G` the determinants of cohomology of the middle term of a short
exact sequence of representations are the tensor products of those of the outer terms. -/
theorem detCohomologyModule_shortExact (hL : L.IsVectorBundle)
    (S : ShortComplex (FDComod.{u, u} k H)) (hS : S.ShortExact) :
    Nonempty (Bun.detCohomologyModule S.X₂ L ≅
      (Bun.detCohomologyModule S.X₁ L).tensor (Bun.detCohomologyModule S.X₃ L)) :=
  FurtherNotions.nonempty_detCohomologyModule_iso_tensor hL S hS

/-- **Duality.** In characteristic zero, with twist a square root of the canonical bundle, the
determinants of cohomology of a representation and of its dual are isomorphic on `Bun_G`. -/
theorem detCohomologyModule_dual [CharZero k] {θ : C.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    (V : FDComod.{u, u} k H) :
    Nonempty (Bun.detCohomologyModule (FDComod.dual V) θ ≅ Bun.detCohomologyModule V θ) :=
  FurtherNotions.nonempty_detCohomologyModule_dual_iso hθ hθω V

omit [IsAlgClosed k] in
/-- A `G`-bundle `E` is induced from an `M`-bundle `F` along the homomorphism `M → G` that is given
by a map `ϕ` of the Hopf algebras: there is a map from `F` to `E` that is equivariant along it. -/
def IsInduced {K : Type u} [CommRing K] [HopfAlgebra k K] (ϕ : H →ₐc[k] K)
    {Y : Over (Spec (CommRingCat.of k))}
    (F : SchemeTorsor ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of k))) Y)
    (E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y) : Prop :=
  ∃ h : F.tot ⟶ E.tot, h ≫ E.proj = F.proj ∧
    F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec (ϕ : H →ₐ[k] K)) ≫ E.act

/-- **Formula (1.3).** Let `Lie G` be, under a homomorphism `M → G`, the sum of `Lie M` and two
representations `n`, `n'`. At a `G`-bundle induced from an `M`-bundle `F` the value of `det_G` is
that of `det_M` at `F` times the normalised determinants of cohomology of `n_F` and `n'_F`. -/
theorem normalisedDet_adjoint_induced [Algebra.FiniteType k H] {K : Type u} [CommRing K]
    [HopfAlgebra k K] [Algebra.FiniteType k K] {ϕ : H →ₐc[k] K} {n n' : FDComod.{u, u} k K}
    (e : (adjointComodule k H).restrict ϕ.toCoalgHom ≅
      FDComod.prod (adjointComodule k K) (FDComod.prod n n'))
    {S : Over (Spec (.of k))}
    {F : SchemeTorsor ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
    {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
    (hE : IsInduced ϕ F E) (hL : L.IsVectorBundle) :
    Nonempty ((Bun.normalisedDet (adjointComodule k H) L).obj ⟨S, E⟩ ≅
      ((Bun.normalisedDet (adjointComodule k K) L).tensor
        ((Bun.normalisedDet n L).tensor (Bun.normalisedDet n' L))).obj ⟨S, F⟩) :=
  have ⟨_, hproj, hact⟩ := hE
  FurtherNotions.nonempty_normalisedDet_induced_iso ϕ hproj hact hL e

/-- **Formula (1.3) for a Borel subgroup.** In characteristic zero, at a bundle of a reductive group
`G` that is induced from a bundle `F` of the maximal torus, the value of `det_G` is the product of
the normalised determinants of `n_F` and of `n_F^∨`, where `n` is the Lie algebra of the unipotent
radical. -/
theorem normalisedDet_adjoint_torus [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : BorelTorus k H X) (hH : IsReductive k H) {S : Over (Spec (.of k))}
    {F : SchemeTorsor P.torusGroup (C ⊗ S)} {E : SchemeTorsor P.ambientGroup (C ⊗ S)}
    (hE : IsInduced P.torus F E) (hL : L.IsVectorBundle) :
    Nonempty ((Bun.normalisedDet (adjointComodule k H) L).obj ⟨S, E⟩ ≅
      ((Bun.normalisedDet P.radicalComodule L).tensor
        (Bun.normalisedDet (FDComod.dual P.radicalComodule) L)).obj ⟨S, F⟩) :=
  have ⟨_, hproj, hact⟩ := hE
  FurtherNotions.nonempty_normalisedDet_borel_iso P hH hL hproj hact

omit [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] in
/-- An automorphism `m` of a bundle is the right translation by a rational point `g` of `G`. -/
def IsTranslation (g : H →ₐ[k] k)
    {P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (m : P.torsor.MapOver (C ◁ 𝟙 P.base) P.torsor) : Prop :=
  ∃ x : P.torsor.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)),
    x.left = P.torsor.tot.hom ≫ Spec.map (CommRingCat.ofHom g.toRingHom) ∧
      m.hom = lift (𝟙 _) x ≫ P.torsor.act

omit [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] in
/-- The value, at a resolution over an affine open `W`, of the image of a section `ω` of
`D(V_P ⊗ L)` under an automorphism `m` of `P`. -/
def valueAlong {P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (m : P.torsor.MapOver (C ◁ 𝟙 P.base) P.torsor) {V : FDComod.{u, u} k H}
    {W : P.base.left.affineOpens} (a : Resolution (Bun.twistedBundle V (Bun.perfectTwist L) P) W)
    (ω : Γ((Scheme.Modules.pullback (𝟙 P.base : P.base ⟶ P.base).left).obj
      ((Bun.detCohomologyModule V L).obj P), W.1)) : overSections P.base.hom W.1 :=
  value (((Bun.detCohomologyModule V L).map (⟨𝟙 P.base, m⟩ : P ⟶ P)).app W.1 ω) W le_rfl a

omit [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] in
/-- **Automorphisms.** Let a rational point `g` of a commutative group `G` act on `V` as a scalar
`c ≠ 0`. The translation by `g` is an automorphism of every bundle `P`, and it acts on `D(V_P ⊗ L)`
as the division by `c ^ n₀ / c ^ n₁`, if there is a resolution of ranks `n₀` and `n₁`: the exponent
is the Euler characteristic of `V_P ⊗ L`. -/
theorem detCohomologyModule_translation
    [IsCommMonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))]
    {g : H →ₐ[k] k} {c : k} (hc : c ≠ 0) {V : FDComod.{u, u} k H}
    (hV : ∀ v, TensorProduct.rid k V (g.toLinearMap.lTensor V (V.coact v)) = c • v)
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    ∃ m : P.torsor.MapOver (C ◁ 𝟙 P.base) P.torsor, IsTranslation g m ∧
      ∀ (W : P.base.left.affineOpens)
        (a : Resolution (Bun.twistedBundle V (Bun.perfectTwist L) P) W),
        valueAlong (Bun.Hom.map (𝟙 P)) a = (c ^ a.rank₀ / c ^ a.rank₁) • valueAlong m a := by
  have hg := FurtherNotions.BunCentre.isCentral_of_isCommMonObj (k := k) (H := H) (.toConv g)
  refine ⟨Bun.Hom.map (FurtherNotions.BunCentre.centralMap hg P), ⟨_, rfl, rfl⟩, fun W a =>
    funext fun ω => ?_⟩
  rw [Pi.smul_apply, Algebra.smul_def]
  exact FurtherNotions.BunCentre.value_map_centralMap hg (LinearMap.ext hV) P hc L ω W le_rfl a

end DetCohomologyModule

/-! ### Inverse images along extensions of the structure group -/

section Induced

open Module.GeneralLinearBasis HopfAlgebra.GeneralLinearQuotient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The standard representation of `GL_n`: its coefficients are the coordinate functions. -/
def standardComodule (k : Type u) [Field k] (n : ℕ) : FDComod.{u, u} k (CoordRing k n) :=
  .ofMatrix (entry k n) ⟨HopfAlgebra.comul_entry, HopfAlgebra.counit_entry⟩

/-- A representation of dimension `n` is the restriction of the standard one along a homomorphism to
`GL_n`. -/
theorem exists_restrict_standardComodule_iso {n : ℕ} {V : FDComod.{u, u} k H}
    (b : Module.Basis (Fin n) k V) : ∃ ρ : CoordRing k n →ₐc[k] H,
      Nonempty ((standardComodule k n).restrict ρ.toCoalgHom ≅ V) := by
  have hc := FDComod.isComatrix_coeff V b
  let f : CoordRing k n →ₐ[k] H := (points k n H).symm (comatrixUnit hc)
  have hf (i j : Fin n) : f (entry k n i j) = FDComod.coeff V b i j :=
    congrArg (fun U : (Matrix (Fin n) (Fin n) H)ˣ => (U : Matrix (Fin n) (Fin n) H) i j)
      ((points k n H).apply_symm_apply (comatrixUnit hc))
  let ρ : CoordRing k n →ₐc[k] H := .ofAlgHom f
    (algHom_ext fun i j => by simp [HopfAlgebra.counit_entry, hf, hc.2])
    (algHom_ext fun i j => by simp [HopfAlgebra.comul_entry, hf, hc.1])
  have hρ (i j : Fin n) : ρ.toCoalgHom (entry k n i j) = FDComod.coeff V b i j := hf i j
  have h : ρ.toCoalgHom.toLinearMap.lTensor (Fin n → k) ∘ₗ FDComod.matrixCoact (entry k n) =
      FDComod.matrixCoact (FDComod.coeff V b) :=
    (Pi.basisFun k (Fin n)).ext fun j => by simp [FDComod.matrixCoact_single, hρ]
  refine ⟨ρ, ⟨eqToIso ?_ ≪≫ (FDComod.isoOfMatrix V b).symm⟩⟩
  unfold FDComod.restrict standardComodule FDComod.ofMatrix
  congr 2

variable [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {L : C.left.Modules}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

/-- **Extension of the structure group.** A homomorphism `ρ : G' → G` induces a map from the stack of
`G'`-bundles to that of `G`-bundles. Along it the inverse image of the determinants of cohomology of
a representation of `G` are those of its restriction to `G'`. -/
theorem detCohomologyModule_pullbackAlong [Algebra.FiniteType k H] {K : Type u} [CommRing K]
    [HopfAlgebra k K] (ρ : H →ₐc[k] K) (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    Nonempty ((Bun.detCohomologyModule V L).pullbackAlong
        (StatementNotions.inducedBundle C (algHomEquivSpec (ρ : H →ₐ[k] K))) rfl ≅
      Bun.detCohomologyModule (V.restrict ρ.toCoalgHom) L) := by
  obtain ⟨e⟩ := Bun.nonempty_pullbackAlong_normalisedDet ρ V hL
  obtain ⟨s⟩ := FurtherNotions.NormalisedDet.nonempty_iso_detCohomologyModule hL V
  obtain ⟨t⟩ := FurtherNotions.NormalisedDet.nonempty_iso_detCohomologyModule hL
    (V.restrict ρ.toCoalgHom)
  exact ⟨(StackModule.pullbackFunctor _).mapIso s.symm ≪≫ e ≪≫ t⟩

/-- **The inverse image of the determinant bundle.** A representation `V` of dimension `n` is given
by a homomorphism `ρ : G → GL_n`. Its determinants of cohomology are the inverse image of those of
the universal vector bundle, along the map `Bun_G → Bun_{GL_n}` that `ρ` induces. -/
theorem exists_detCohomologyModule_iso_pullbackAlong {n : ℕ} {V : FDComod.{u, u} k H}
    (b : Module.Basis (Fin n) k V) (hL : L.IsVectorBundle) : ∃ ρ : CoordRing k n →ₐc[k] H,
      Nonempty ((standardComodule k n).restrict ρ.toCoalgHom ≅ V) ∧
        Nonempty (Bun.detCohomologyModule V L ≅
          (Bun.detCohomologyModule (standardComodule k n) L).pullbackAlong
            (StatementNotions.inducedBundle C
              (algHomEquivSpec (ρ : CoordRing k n →ₐ[k] H))) rfl) := by
  obtain ⟨ρ, ⟨e⟩⟩ := exists_restrict_standardComodule_iso b
  obtain ⟨s⟩ := detCohomologyModule_pullbackAlong ρ hL (standardComodule k n)
  obtain ⟨t⟩ := (FurtherNotions.repClass_eq_iff hL _ _).1 (Bun.repClass_congr hL e)
  exact ⟨ρ, ⟨e⟩, ⟨(s ≪≫ t).symm⟩⟩

end Induced

/-! ### Normalised determinant bundles -/

section NormalisedDet

open FurtherNotions.NormalisedDet

/-- **Values on the projective line.** At the family of line bundles that are inverse images of a
line bundle `N` on the base, the normalised determinant is `N`, `O` and the dual of `N` for the
twists `O`, `O(-y)` and `O(-2y)`. -/
theorem exists_normalisedDet_projectiveLine {k : Type u} [Field k] [IsAlgClosed k]
    {S : Over (Spec (.of k))} {N : S.left.Modules} (hN : N.IsInvertible)
    {y : Spec (.of k) ⟶ (projectiveLine k).left} (hy : y ≫ (projectiveLine k).hom = 𝟙 _) :
    ∃ F : SchemeTorsor (ClassifyingStack.multiplicativeGroup k) (projectiveLine k ⊗ S),
      Nonempty (F.associatedBundle (FDComod.character k (1 : ℤ)) ≅
        (Scheme.Modules.pullback (pullback.snd (projectiveLine k).hom S.hom)).obj N) ∧
      Nonempty ((Bun.normalisedDet (FDComod.character k (1 : ℤ))
        (Scheme.Modules.structureModule (projectiveLine k).left)).obj ⟨S, F⟩ ≅ N) ∧
      Nonempty ((Bun.normalisedDet (FDComod.character k (1 : ℤ))
        (Scheme.Modules.idealModule y)).obj ⟨S, F⟩ ≅ Scheme.Modules.structureModule S.left) ∧
      Nonempty ((Bun.normalisedDet (FDComod.character k (1 : ℤ)) (Scheme.Modules.tensorObj
        (Scheme.Modules.idealModule y) (Scheme.Modules.idealModule y))).obj ⟨S, F⟩ ≅
          Scheme.Modules.dual N) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have hI := (isInvertible_idealModule_point hy).isVectorBundle
  obtain ⟨F, h, ⟨e₀⟩, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_detCohomologyModule_projectiveLine hN hy
  obtain ⟨t₀⟩ := nonempty_iso_detCohomologyModule (C := projectiveLine k)
    (isVectorBundle_structureModule _) (FDComod.character k (1 : ℤ))
  obtain ⟨t₁⟩ := nonempty_iso_detCohomologyModule hI (FDComod.character k (1 : ℤ))
  obtain ⟨t₂⟩ := nonempty_iso_detCohomologyModule (hI.tensorObj hI) (FDComod.character k (1 : ℤ))
  exact ⟨F, h, ⟨StackModule.isoApp t₀ _ ≪≫ e₀⟩, ⟨StackModule.isoApp t₁ _ ≪≫ e₁⟩,
    ⟨StackModule.isoApp t₂ _ ≪≫ e₂⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] {V : FDComod.{u, u} k H}
  {L : C.left.Modules}

/-- On a curve the normalised determinant bundle of a trivial representation is trivial, and that of
an extension of representations is the product of those of the two parts. -/
theorem normalisedDet_multiplicative (hL : L.IsVectorBundle) :
    ((∀ v : V, V.coact v = TensorProduct.tmul k v (1 : H)) → Nonempty (Bun.normalisedDet V L ≅
        StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k))))) ∧
      ∀ S : ShortComplex (FDComod.{u, u} k H), S.ShortExact → Nonempty (Bun.normalisedDet S.X₂ L ≅
        (Bun.normalisedDet S.X₁ L).tensor (Bun.normalisedDet S.X₃ L)) :=
  ⟨fun hV => (StackModule.IsLineBundle.class_eq_iff _ _).1
      ((Bun.class_normalisedDet_of_trivial V hV hL).trans
        (StackModule.constClass_structureModule _).symm),
    FurtherNotions.nonempty_normalisedDet_iso_tensor hL⟩

/-- Over a curve the fixed line changes the bundle `P ↦ D(V_P ⊗ L)` only up to isomorphism. -/
theorem normalisedDet_iso_detCohomologyModule (hL : L.IsVectorBundle) :
    Nonempty (Bun.normalisedDet V L ≅ Bun.detCohomologyModule V L) :=
  nonempty_iso_detCohomologyModule hL V

/-- On a curve the twist by a line bundle does not matter for a representation of determinant one.
-/
theorem normalisedDet_twist {θ : C.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    {n : ℕ} (b : Module.Basis (Fin n) k V) (hV : (Matrix.of (FDComod.coeff V b)).det = 1) :
    Nonempty (Bun.normalisedDet V θ ≅
      Bun.normalisedDet V (Scheme.Modules.structureModule C.left)) :=
  nonempty_twist_iso hθ V b hV

/-- **The square root of the source.** In characteristic zero and for a square root `θ` of the
canonical bundle, `V` and its dual have the same normalised determinant bundle, and its square is
the product of the two without a twist. -/
theorem normalisedDet_squareRoot [CharZero k] {θ : C.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    Nonempty (Bun.normalisedDet V.dual θ ≅ Bun.normalisedDet V θ) ∧
      Nonempty ((Bun.normalisedDet V (Scheme.Modules.structureModule C.left)).tensor
          (Bun.normalisedDet V.dual (Scheme.Modules.structureModule C.left)) ≅
        (Bun.normalisedDet V θ).tensor (Bun.normalisedDet V θ)) := by
  obtain ⟨e⟩ := nonempty_dual_iso hθ V hω
  obtain ⟨t⟩ := nonempty_tensor_dual_iso hθ V
  exact ⟨⟨e⟩, ⟨t ≪≫ StackModule.tensorIsoOfIso (Iso.refl _) e⟩⟩

/-- On a curve the normalised determinant at a family of bundles with a section is trivial. -/
theorem normalisedDet_of_section (hL : L.IsVectorBundle)
    {P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    {σ : C ⊗ P.base ⟶ P.torsor.tot} (hσ : σ ≫ P.torsor.proj = 𝟙 _) :
    Nonempty ((Bun.normalisedDet V L).obj P ≅ Scheme.Modules.structureModule P.base.left) :=
  nonempty_value_iso_of_section hσ hL V

variable [Algebra.FiniteType k H]

attribute [local instance] StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- On a curve the normalised determinant bundle is `P ↦ D(V_P ⊗ L)`, divided by its value at the
trivial bundle. -/
theorem normalisedDet_eq_quotient (hL : L.IsVectorBundle) :
    Nonempty (Bun.normalisedDet V L ≅ (Bun.detCohomologyModule V L).tensor
      (StackModule.const _ (Scheme.Modules.dual
        ((Bun.detCohomologyModule V L).obj (Bun.trivialPoint C _))))) :=
  nonempty_iso_tensor_trivialPoint hL V

/-- **The determinant bundle of the source.** For the adjoint representation without a twist the
value at `P` is the determinant of cohomology of `ad P`, divided by that of `ad P₀` for the trivial
bundle `P₀`. -/
theorem normalisedDet_adjoint
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Nonempty ((Bun.normalisedDet (HopfAlgebra.adjointComodule k H)
        (Scheme.Modules.structureModule C.left)).obj P ≅
      Scheme.Modules.tensorObj (detCohomology C.hom P.base P.torsor.adjointBundle)
        ((Scheme.Modules.pullback P.base.hom).obj (Scheme.Modules.dual
          (detCohomology C.hom (Bun.trivialPoint C _).base
            (Bun.trivialPoint C ((Spec (CommRingCat.of H)).asOver
              (Spec (CommRingCat.of k)))).torsor.adjointBundle)))) :=
  nonempty_adjoint_iso P

end NormalisedDet

end AlgebraicGeometry.BunDeterminantSanity

end
