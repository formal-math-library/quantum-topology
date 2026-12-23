import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing.Sanity
import Canon.ClassicalLanglands.AdjointComodule.Sanity
import Canon.ClassicalLanglands.TorsorBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointEval
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedTrivial
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsStatement.TrivialGroupChain
import Canon.RingTheory.HopfAlgebra.PointDerivation.Sanity
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup

/-!
# Tests for adjoint sections on punctured discs

* For a commutative group the adjoint sections of every torsor are the combinations of the
  constant sections, each in one way, and restrictions keep the constant sections.
* For the trivial group there are none but zero; for the multiplicative group there are others.
* On a trivialised torsor of any group the sections are the functions on the disc with values in
  the Lie algebra, and restriction keeps them; for `SL₂` the constants are not all sections.
* The value of a section at a translated point differs by the adjoint action, and a restricted
  section has the values of the section at the image points.
* Restrictions compose and the identity restricts each section to itself.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct HopfAlgebra
  ClassicalLanglands
open Coalgebra (IsCocomm)

namespace LanglandsStatement.DiscSectionsSanity

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}

/-- The spectrum of the functions on a punctured disc. -/
abbrev discScheme (D : PuncturedDiscData X) : Over (Spec (CommRingCat.of k)) :=
  testScheme (PuncturedDiscData.functionsFunctor.obj D)

/-- A rational point of a torsor on the disc. -/
abbrev RationalPointEq (P : SchemeTorsor (hopfGroup k H) (discScheme D))
    (σ : Spec (CommRingCat.of k) ⟶ P.tot.left) : Prop :=
  σ ≫ P.proj.left ≫ (discScheme D).hom = Spec.map (CommRingCat.ofHom (algebraMap k k))

/-- The value of a section at a rational point of the torsor. -/
abbrev valueAt (s : DiscSections D P) (σ : Spec (CommRingCat.of k) ⟶ P.tot.left)
    (hσ : RationalPointEq P σ) : adjointComodule k H :=
  ClassicalLanglands.evalSection (discScheme D).hom P.proj.left (adjointComodule k H) σ hσ s.val

/-- The trivial group has no adjoint sections but zero. -/
theorem subsingleton_trivialGroup (D : PuncturedDiscData X)
    (P : SchemeTorsor (hopfGroup k k) (testScheme (PuncturedDiscData.functionsFunctor.obj D))) :
    Subsingleton (DiscSections D P) :=
  ⟨fun s t => DiscSections.ext (by
    have : Subsingleton (adjointComodule k k) := TrivialGroupChain.subsingleton_pointDerivation
    exact Subsingleton.elim (α := _ ⊗[k] _) _ _)⟩

omit [Algebra.FiniteType k H] in
variable (P) in
/-- Invariant functions on the torsor come from the disc, each from one. -/
theorem invariant_functions (U : (discScheme D).left.Opens)
    (a : totalSections (discScheme D).hom P.proj.left U)
    (ha : projMap (H := H) (discScheme D).hom P.proj.left U a =
      actMap (discScheme D).hom P.proj.left P.schemeAct P.schemeAct_proj U a) :
    ∃! r, SquareRoot.toTotal (discScheme D).hom P.proj.left U r = a := by
  have := P.flat
  have := P.surjective
  have := P.locallyOfFinitePresentation
  have hpb : IsPullback P.schemeAct (pullback.fst _ _) P.proj.left P.proj.left :=
    (P.isPullback.map (Over.forget _)).of_iso
      (pullback.congrHom (Over.w P.proj) rfl).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Iso.inv_hom_id_assoc _ _).symm)
      (by
        refine (Category.comp_id _).trans ?_
        rw [Iso.symm_hom, pullback.congrHom_inv]
        exact ((pullback.lift_fst (pullback.fst _ _ ≫ 𝟙 _) (pullback.snd _ _ ≫ 𝟙 _) _).trans
          (Category.comp_id _)).symm) (by simp) (by simp)
  exact existsUnique_app_eq_of_projMap_eq_actMap _ _ _ _ hpb ha

/-- Restrictions keep a section whose value is one vector at every point. -/
theorem pullback_one_tmul {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (s : DiscSections D P) (v : adjointComodule k H) (hs : s.val = 1 ⊗ₜ[k] v) :
    (DiscSections.pullback f e s).val = 1 ⊗ₜ[k] v :=
  (DiscSections.val_pullback e s).trans ((congrArg _ hs).trans ((LinearMap.rTensor_tmul _ _ _ _).trans
    (congrArg (· ⊗ₜ[k] _) (map_one (DiscSections.totalMap e)))))

variable [IsCocomm k H]

variable (P) in
/-- For a commutative group every tangent vector gives a constant section. -/
def constant (ξ : PointDerivation k H) : DiscSections D P :=
  SquareRoot.constSection (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left
    P.schemeAct P.schemeAct_proj (V := adjointComodule k H) adjointCoact_of_isCocomm ⊤ ξ

/-- Its value is the vector at every point. -/
theorem val_constant (ξ : PointDerivation k H) : (constant P ξ).val = 1 ⊗ₜ[k] ξ :=
  rfl

/-- Restrictions keep the constant sections. -/
theorem pullback_constant {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (ξ : PointDerivation k H) :
    DiscSections.pullback f e (constant P ξ) = constant P' ξ :=
  DiscSections.ext ((DiscSections.val_pullback e _).trans
    ((LinearMap.rTensor_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[k] _) (map_one (DiscSections.totalMap e)))))

/-- The multiples of a constant section by restricted functions are the restricted multiples. -/
theorem pullback_smul_constant {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (c : PuncturedDiscData.functionsFunctor.obj D) (ξ : PointDerivation k H) :
    DiscSections.pullback f e (c • constant P ξ) =
      (PuncturedDiscData.functionsFunctor.map f).hom c • constant P' ξ := by
  rw [map_smulₛₗ, pullback_constant]
  rfl

/-- For a commutative group every adjoint section is a combination of constant ones. -/
theorem span_constant (s : DiscSections D P) :
    s ∈ Submodule.span (PuncturedDiscData.functionsFunctor.obj D) (Set.range (constant P)) := by
  let f := (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
  let π := P.proj.left
  let b := Module.finBasis k (adjointComodule k H)
  have htriv : ∀ v : adjointComodule k H, (adjointComodule k H).coact v = v ⊗ₜ[k] (1 : H) :=
    adjointCoact_of_isCocomm
  let c i := SquareRoot.coordSection f π P.schemeAct P.schemeAct_proj htriv (b.coord i)
    (invariant_functions P) ⊤ s
  have hc : ∀ i, DiscSections.globalHom D
      ((Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).hom.hom (c i)) =
        c i := fun i => Iso.hom_inv_id_apply (Scheme.ΓSpecIso _) _
  have hs : s = ∑ i, (Scheme.ΓSpecIso (CommRingCat.of
      (PuncturedDiscData.functionsFunctor.obj D))).hom.hom (c i) • constant P (b i) := by
    refine DiscSections.ext ?_
    have h : ∀ x : totalSections f π ⊤ ⊗[k] adjointComodule k H,
        x = ∑ i, SquareRoot.coordTotal (b.coord i) (totalSections f π ⊤) x •
          ((1 : totalSections f π ⊤) ⊗ₜ[k] b i) := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => conv_lhs => rw [hx, hy]
                         simp only [map_add, add_smul, Finset.sum_add_distrib]
      | tmul a v =>
        conv_lhs => rw [← b.sum_repr v, tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : SquareRoot.coordTotal (b.coord i) (totalSections f π ⊤) (a ⊗ₜ v) =
            b.repr v i • a := by
          simp [SquareRoot.coordTotal, Algebra.smul_def, mul_comm]
        rw [hi, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
    refine (h s.val).trans (Eq.trans ?_ (SquareRoot.coe_sum_smul f π P.schemeAct P.schemeAct_proj ⊤
      (fun i => DiscSections.globalHom D ((Scheme.ΓSpecIso (CommRingCat.of
        (PuncturedDiscData.functionsFunctor.obj D))).hom.hom (c i)))
      (fun i => constant P (b i))).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc]
    exact congrArg (· • _) (SquareRoot.app_coordSection f π P.schemeAct P.schemeAct_proj htriv
      (b.coord i) (invariant_functions P) ⊤ s).symm
  rw [hs]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, rfl⟩)

/-- The coordinates of an adjoint section along a fixed functional are functions on the disc. -/
theorem exists_coordinate (s : DiscSections D P) (φ : adjointComodule k H →ₗ[k] k) :
    ∃ r, (P.proj.left.app ⊤).hom r = SquareRoot.coordTotal φ _ s.val :=
  ⟨_, SquareRoot.app_coordSection (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
    P.proj.left P.schemeAct P.schemeAct_proj adjointCoact_of_isCocomm φ (invariant_functions P) ⊤ s⟩

/-- A multiple of a non-zero constant section vanishes only with the multiplier. -/
theorem smul_constant_injective {ξ : PointDerivation k H} (hξ : ξ ≠ 0) :
    Function.Injective fun c : PuncturedDiscData.functionsFunctor.obj D => c • constant P ξ := by
  let v : adjointComodule k H := ξ
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k (show v ≠ 0 from hξ)
  let π := P.proj.left
  let A := totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom π ⊤
  intro c c' h
  have h' : SquareRoot.coordTotal φ A ((show A from (π.app ⊤).hom (DiscSections.globalHom D c)) •
      ((1 : A) ⊗ₜ[k] v)) = SquareRoot.coordTotal φ A
        ((show A from (π.app ⊤).hom (DiscSections.globalHom D c')) • ((1 : A) ⊗ₜ[k] v)) :=
    congrArg (SquareRoot.coordTotal φ A) (congrArg DiscSections.val h)
  have e : SquareRoot.coordTotal φ A ((1 : A) ⊗ₜ[k] v) = algebraMap k A (φ v) := by
    simp [SquareRoot.coordTotal]
  rw [map_smul, map_smul, e, smul_eq_mul, smul_eq_mul] at h'
  have hu : IsUnit (algebraMap k A (φ v)) := (Ne.isUnit hφ).map _
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1
    (SquareRoot.app_injective _ _ P.schemeAct P.schemeAct_proj (invariant_functions P) ⊤
      (hu.mul_left_inj.1 h'))

/-- Example: the multiplicative group has an adjoint section other than zero on the disc of every
tuple with a point and no puncture over a non-zero algebra. -/
theorem exists_ne_zero_multiplicative {X : Over (Spec (CommRingCat.of ℚ))} [IsProper X.hom]
    {D : PuncturedDiscData X} [Nontrivial D.algebra] (h : D.punctured = ∅) (hp : D.points.Nonempty)
    (P : SchemeTorsor (hopfGroup ℚ (LaurentPolynomial ℚ))
      (testScheme (PuncturedDiscData.functionsFunctor.obj D))) :
    ∃ s : DiscSections D P, s ≠ 0 := by
  have hξ : SchemeTorsorBundleTests.gmTangent ≠ 0 := fun e => by
    have := congrArg (fun ζ => PointDerivation.toForm ℚ _ ζ (LaurentPolynomial.T 1)) e
    simp [SchemeTorsorBundleTests.gmTangent, LaurentPolynomial.T,
      -LaurentPolynomial.single_eq_C_mul_T] at this
  refine ⟨D.baseHom 1 • constant P SchemeTorsorBundleTests.gmTangent, fun e => ?_⟩
  have h1 := smul_constant_injective (D := D) (P := P) hξ
    (show D.baseHom 1 • constant P _ = (0 : PuncturedDiscData.functionsFunctor.obj D) • constant P _
      from e.trans (zero_smul _ _).symm)
  exact one_ne_zero (PuncturedDiscData.Sanity.baseHom_injective D h hp (h1.trans (map_zero D.baseHom).symm))

section AnyGroup

open LanglandsTheory.DiscSections MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D D' D'' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {P'' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D''))}

/-- On a trivial torsor, for any group, the sections are free over the functions on the disc, one
for each vector of a basis of the Lie algebra, and restriction keeps them. -/
theorem exists_basis_trivialTorsor [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] (D : PuncturedDiscData X)
    {I : Type u} [Fintype I] (b : Module.Basis I k (adjointComodule k H)) :
    ∃ B : Module.Basis I (PuncturedDiscData.functionsFunctor.obj D)
        (DiscSections D (trivialTorsor H D)),
      ∀ i (D' : PuncturedDiscData X) (f : D ⟶ D'),
        DiscSections.pullback f (trivialMap H f) (B i) =
          frameSection (P := trivialTorsor H D') (snd _ _) act_snd_trivialTorsor (b i) :=
  ⟨frameBasis (P := trivialTorsor H D) (snd _ _) act_snd_trivialTorsor b, fun i _ f =>
    (congrArg (DiscSections.pullback f (trivialMap H f))
      (frameBasis_apply (P := trivialTorsor H D) (snd _ _) act_snd_trivialTorsor b i)).trans
      (pullback_trivialMap_frameSection f (b i))⟩

/-- Restriction along the identity of a torsor keeps every section. -/
theorem pullback_identity {f : D ⟶ D}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P P)
    (he : e.hom = 𝟙 P.tot) (s : DiscSections D P) : DiscSections.pullback f e s = s :=
  DiscSections.pullback_id e he s

/-- Restricting twice is restricting along the composite. -/
theorem pullback_composite {f : D ⟶ D'} {g : D' ⟶ D''} {h : D ⟶ D''}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (e' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map g)) P'' P')
    (e'' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map h)) P'' P)
    (he : e'.hom ≫ e.hom = e''.hom) (s : DiscSections D P) :
    DiscSections.pullback g e' (DiscSections.pullback f e s) = DiscSections.pullback h e'' s :=
  DiscSections.pullback_pullback e e' e'' he s

/-- Restriction is semilinear over the map of algebras of the test schemes. -/
theorem pullback_base_smul {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (r : D.algebra) (s : DiscSections D P) :
    DiscSections.pullback f e (r • s) = f.map.hom r • DiscSections.pullback f e s :=
  (DiscSections.pullbackₛₗ f e).map_smul' r s

/-- **Restriction is composition with the map of torsors**: at a rational point the restricted
section has the value of the section at the image of the point. -/
theorem evalSection_pullback {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (s : DiscSections D P) (τ : Spec (CommRingCat.of k) ⟶ P'.tot.left)
    (hτ : RationalPointEq P' τ) (hσ : RationalPointEq P (τ ≫ e.hom.left)) :
    valueAt (DiscSections.pullback f e s) τ hτ = valueAt s (τ ≫ e.hom.left) hσ :=
  ClassicalLanglands.evalSection_pullback _ _ _ (τ ≫ e.hom.left) hσ _ _ _ (Over.w _) _
    (congrArg CommaMorphism.left e.isPullback.w) τ hτ rfl s.val

end AnyGroup

/-- For `SL₂` on the disc around a rational point some tangent vector is the value of no constant
section: the sections feel the adjoint action. -/
theorem exists_not_constant_specialLinear :
    ∃ (_ : Flat (hopfGroup ℚ (SpecialLinearFunctions ℚ 2)).hom)
      (_ : LocallyOfFinitePresentation (hopfGroup ℚ (SpecialLinearFunctions ℚ 2)).hom)
      (v : adjointComodule ℚ (SpecialLinearFunctions ℚ 2)),
      ∀ s : DiscSections UnpuncturedDisc.disc
          (SchemeTorsor.trivial (hopfGroup ℚ (SpecialLinearFunctions ℚ 2))
            (testScheme (PuncturedDiscData.functionsFunctor.obj UnpuncturedDisc.disc))),
        s.val ≠ 1 ⊗ₜ[ℚ] v :=
  LanglandsTheory.DiscSections.exists_forall_val_ne_one_tmul_disc

/-- The upper entry of a tangent vector of `SL₂`. -/
abbrev upperEntry (v : adjointComodule ℚ (SpecialLinearFunctions ℚ 2)) : ℚ :=
  PointDerivation.toForm ℚ _ (v : PointDerivation ℚ (SpecialLinearFunctions ℚ 2))
    (SpecialLinearFunctions.entry ℚ 2 0 1)

/-- The entries of `g` are those of `diag(2, 1/2)`. -/
abbrev IsDiagTwo (g : SpecialLinearFunctions ℚ 2 →ₐ[ℚ] ℚ) : Prop :=
  g (SpecialLinearFunctions.entry ℚ 2 0 0) = 2 ∧ g (SpecialLinearFunctions.entry ℚ 2 0 1) = 0 ∧
    g (SpecialLinearFunctions.entry ℚ 2 1 0) = 0 ∧ g (SpecialLinearFunctions.entry ℚ 2 1 1) = 1 / 2

/-- **The twist goes in the direction `s p = Ad g (s (p g))`**: for `g = diag(2, 1/2)` the upper
entry of a section of an `SL₂`-torsor at `p` is four times that at `p g`. -/
theorem upper_entry_translate {X : Over (Spec (CommRingCat.of ℚ))} [IsProper X.hom]
    {D : PuncturedDiscData X}
    {P : SchemeTorsor (hopfGroup ℚ (SpecialLinearFunctions ℚ 2)) (discScheme D)}
    (s : DiscSections D P) (σ : Spec (CommRingCat.of ℚ) ⟶ P.tot.left) (hσ : RationalPointEq P σ)
    (g : SpecialLinearFunctions ℚ 2 →ₐ[ℚ] ℚ) (hg : IsDiagTwo g) :
    upperEntry (valueAt s σ hσ) = 4 * upperEntry (valueAt s
      (ClassicalLanglands.productPoint _ P.proj.left σ hσ (WithConv.toConv g) ≫ P.schemeAct)
      (ClassicalLanglands.translatePoint_over _ P.proj.left P.schemeAct P.schemeAct_proj σ hσ _)) := by
  obtain ⟨h00, h01, h10, h11⟩ := hg
  obtain ⟨ξ₀, hξ₀⟩ := PointDerivationSanity.exists_toMatrix_eq (k := ℚ) !![0, 1; 0, 0]
    (by simp [Matrix.trace_fin_two])
  have hξ1 : PointDerivation.toForm ℚ _ ξ₀ (SpecialLinearFunctions.entry ℚ 2 0 1) = 1 := congrFun (congrFun hξ₀ 0) 1
  have key : ∀ η : PointDerivation ℚ (SpecialLinearFunctions ℚ 2),
      PointDerivation.toForm ℚ _ (ClassicalLanglands.pointOp
        (adjointComodule ℚ (SpecialLinearFunctions ℚ 2)) (WithConv.toConv g) η :
          PointDerivation ℚ (SpecialLinearFunctions ℚ 2)) (SpecialLinearFunctions.entry ℚ 2 0 1) =
        4 * PointDerivation.toForm ℚ _ η (SpecialLinearFunctions.entry ℚ 2 0 1) := fun η => by
    let Φ := ClassicalLanglands.pointOp (adjointComodule ℚ (SpecialLinearFunctions ℚ 2))
      (WithConv.toConv g)
    let L : adjointComodule ℚ (SpecialLinearFunctions ℚ 2) → ℚ := fun z =>
      PointDerivation.toForm ℚ _ (z : PointDerivation ℚ (SpecialLinearFunctions ℚ 2)) (SpecialLinearFunctions.entry ℚ 2 0 1)
    have hL : ∀ (a : ℚ) x y, L (x + a • y) = L x + a * L y := fun a x y =>
      (congrArg (fun z => z (SpecialLinearFunctions.entry ℚ 2 0 1)) ((PointDerivation.toForm ℚ _).map_add _ _)).trans
        (congrArg (L x + ·) ((congrArg (fun z => z (SpecialLinearFunctions.entry ℚ 2 0 1))
          ((PointDerivation.toForm ℚ _).map_smul a _)).trans (smul_eq_mul a _)))
    let η' : adjointComodule ℚ (SpecialLinearFunctions ℚ 2) := η
    let ξ' : adjointComodule ℚ (SpecialLinearFunctions ℚ 2) := ξ₀
    let c := 1 - L η'
    have h₁ : L (η' + c • ξ') = 1 := by
      rw [hL, show L ξ' = 1 from hξ1]
      simp [c]
    have h : L (Φ (η' + c • ξ')) = 4 :=
      AdjointComoduleSanity.adjointComodule_specialLinear g _ h00 h01 h10 h11 h₁
    have h₀ : L (Φ ξ') = 4 :=
      AdjointComoduleSanity.adjointComodule_specialLinear g ξ₀ h00 h01 h10 h11 hξ1
    rw [map_add, map_smul, hL, h₀] at h
    show L (Φ η') = 4 * L η'
    simp only [c] at h
    linarith
  exact (congrArg (fun η : PointDerivation ℚ (SpecialLinearFunctions ℚ 2) =>
    PointDerivation.toForm ℚ _ η (SpecialLinearFunctions.entry ℚ 2 0 1))
      (ClassicalLanglands.evalSection_eq_pointOp _ P.proj.left P.schemeAct P.schemeAct_proj
        (adjointComodule ℚ (SpecialLinearFunctions ℚ 2)) σ hσ (WithConv.toConv g) s)).trans (key _)

end LanglandsStatement.DiscSectionsSanity

end
