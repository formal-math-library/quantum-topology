import Canon.ClassicalLanglands.AssociatedBundlePullback
import Canon.ClassicalLanglands.CoadjointComodule
import Canon.ClassicalLanglands.ConnectionFamily
import Canon.ClassicalLanglands.ConstantScalars
import Canon.ClassicalLanglands.Hypercohomology
import Canon.ClassicalLanglands.TorsorBundle
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Associated bundles with connection and their de Rham cohomology

A connection along a curve `X` on a torsor `P` on `X × S` differentiates the sections of each
associated bundle: a section goes to the difference of its two inverse images on the first
neighbourhood of the diagonal, a section vanishing on the diagonal, that is, a one-form with
values in the bundle.  The hypercohomology of this two-term complex is its de Rham cohomology,
and the sections killed by the differential are the horizontal ones.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.bundleComparison m V`: comparison of associated bundles;
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.covariantDerivative c s V`: the derivative,
  linear over the constants;
* `ClassicalLanglands.LocalSystemPoint.deRhamCohomology A V i`: de Rham cohomology;
* `ClassicalLanglands.LocalSystemPoint.horizontalSections A V`: horizontal sections;
* `ClassicalLanglands.LocalSystemPoint.IsNilpotentSection A s`: nilpotent coadjoint sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
  Opposite ClassicalLanglands TensorProduct AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace AlgebraicGeometry.Scheme.diagonalNeighbourhood

variable {B : Scheme.{u}} {X : Over B} [IsSeparated X.hom] {S : Over B}

/-- The neighbourhood has the points of the diagonal. -/
theorem surjective_diag (X : Over B) [IsSeparated X.hom] (n : ℕ) :
    Surjective (diag X.hom n) := by
  constructor
  intro x
  have hx : ι X.hom n x ∈ Set.range (Limits.pullback.diagonal X.hom) := by
    have h1 : ι X.hom n x ∈ closure (Set.range (ι X.hom n)) := subset_closure ⟨x, rfl⟩
    rw [← Scheme.Hom.support_ker, ker_ι, Scheme.IdealSheafData.support_pow_succ,
      Scheme.Hom.support_ker] at h1
    rwa [(Limits.pullback.diagonal X.hom).isClosedEmbedding.isClosed_range.closure_eq] at h1
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, (ι X.hom n).isClosedEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, diag_ι, hy]

/-- The product of the neighbourhood with `S` has the points of the diagonal over `S`. -/
theorem surjective_firstDiag_whisker : Surjective (firstDiag X ▷ S).left := by
  refine MorphismProperty.of_isPullback (g := (firstDiag X).left)
    (f' := (CartesianMonoidalCategory.fst X S).left) (g' := (firstDiag X ▷ S).left)
    (f := (CartesianMonoidalCategory.fst (firstOver X) S).left) ?_ (surjective_diag X 1)
  refine (IsPullback.of_right (h₂₂ := (firstOver X).hom)
    (h₁₂ := (CartesianMonoidalCategory.snd (firstOver X) S).left)
    (v₁₃ := S.hom) ?_ ?_ (IsPullback.of_hasPullback _ _).flip).flip
  · have h : (firstDiag X ▷ S).left ≫ (CartesianMonoidalCategory.snd (firstOver X) S).left =
        (CartesianMonoidalCategory.snd X S).left := by
      rw [← Over.comp_left, whiskerRight_snd]
    rw [h, Over.w]
    exact (IsPullback.of_hasPullback _ _).flip
  · exact congrArg (fun m => m.left) (whiskerRight_fst (firstDiag X) S)

/-- The two projections of the neighbourhood agree on points. -/
theorem preimage_firstSnd_whisker (U : (X ⊗ S).left.Opens) :
    (firstFst X ▷ S).left ⁻¹ᵁ U ≤ (firstSnd X ▷ S).left ⁻¹ᵁ U := by
  intro x hx
  obtain ⟨y, rfl⟩ := (surjective_firstDiag_whisker (X := X) (S := S)).surj x
  have h : (firstDiag X ▷ S).left ≫ (firstFst X ▷ S).left =
      (firstDiag X ▷ S).left ≫ (firstSnd X ▷ S).left := by
    rw [← Over.comp_left, ← Over.comp_left, SchemeTorsor.firstDiag_whisker_fst,
      SchemeTorsor.firstDiag_whisker_snd]
  change (firstSnd X ▷ S).left ((firstDiag X ▷ S).left y) ∈ U
  rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
  exact hx

end AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace AlgebraicGeometry.SchemeTorsor

/-- An isomorphism of two inverse images that is the identity on a common section, followed by
the projection to the torsor, restricts to the identity on the section. -/
theorem lift_idMap_transport {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y N : Over B}
    (P : SchemeTorsor G Y) (d : Y ⟶ N) (p q : N ⟶ Y) (hp : d ≫ p = 𝟙 Y) (hq : d ≫ q = 𝟙 Y)
    (e : P.pullback p ≅ P.pullback q)
    (h : P.sectionLift d p hp ≫ e.hom.hom = P.sectionLift d q hq) :
    ((MapOver.ofPullback P q).lift (MapOver.idMap _ rfl) d hq).hom ≫
      ((MapOver.ofIso e.symm).compOver (MapOver.ofPullback P p) (Category.id_comp _)).hom =
        𝟙 _ := by
  have h₁ : ((MapOver.ofPullback P q).lift (MapOver.idMap _ rfl) d hq).hom =
      P.sectionLift d q hq := by
    refine (P.isPullback_pullbackFst q).hom_ext ?_ ?_
    · rw [sectionLift_fst]
      exact MapOver.lift_hom_fst _ _ _ _
    · rw [sectionLift_proj]
      exact IsPullback.lift_snd _ _ _ _
  have h₂ : P.sectionLift d q hq ≫ e.inv.hom = P.sectionLift d p hp := by
    rw [← h, Category.assoc, ← comp_hom, e.hom_inv_id, id_hom, Category.comp_id]
  rw [h₁]
  change _ ≫ e.inv.hom ≫ P.pullbackFst p = _
  rw [reassoc_of% h₂, sectionLift_fst]

namespace ConnectionAlongFst

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {X S : Over B} [IsSeparated X.hom]
  {P : SchemeTorsor G (X ⊗ S)} (c : P.ConnectionAlongFst)

/-- The torsor pulled back along the first projection, mapped to the torsor over the second by
the connection. -/
def transport : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P :=
  (MapOver.ofIso c.iso.symm).compOver (MapOver.ofPullback P (firstSnd X ▷ S)) (Category.id_comp _)

variable (P) in
/-- The torsor as the restriction to the diagonal of its inverse image on the neighbourhood. -/
def onDiagonal : MapOver (firstDiag X ▷ S) P (P.pullback (firstFst X ▷ S)) :=
  (MapOver.ofPullback P (firstFst X ▷ S)).lift (MapOver.idMap _ rfl) (firstDiag X ▷ S)
    firstDiag_whisker_fst

theorem transport_hom : c.transport.hom = ((MapOver.ofIso c.iso.symm).compOver
    (MapOver.ofPullback P (firstSnd X ▷ S)) (Category.id_comp _)).hom :=
  rfl

variable (P) in
theorem onDiagonal_hom : (onDiagonal P).hom = ((MapOver.ofPullback P (firstFst X ▷ S)).lift
    (MapOver.idMap _ rfl) (firstDiag X ▷ S) firstDiag_whisker_fst).hom :=
  rfl

theorem lift_diag_transport : ((MapOver.ofPullback P (firstFst X ▷ S)).lift
    (MapOver.idMap _ rfl) (firstDiag X ▷ S) firstDiag_whisker_fst).hom ≫
      ((MapOver.ofIso c.iso.symm).compOver (MapOver.ofPullback P (firstSnd X ▷ S))
        (Category.id_comp _)).hom = 𝟙 _ :=
  lift_idMap_transport P (firstDiag X ▷ S) (firstSnd X ▷ S) (firstFst X ▷ S)
    firstDiag_whisker_snd firstDiag_whisker_fst c.iso c.iso_diag

/-- The connection is the identity on the diagonal. -/
theorem onDiagonal_transport : (onDiagonal P).hom ≫ c.transport.hom = 𝟙 _ :=
  (onDiagonal_hom P).symm ▸ (transport_hom c).symm ▸ lift_diag_transport c

variable (P) in
/-- The torsor restricts to itself on the diagonal. -/
theorem onDiagonal_ofPullback :
    (onDiagonal P).hom ≫ (MapOver.ofPullback P (firstFst X ▷ S)).hom = 𝟙 _ :=
  (onDiagonal_hom P).symm ▸
    MapOver.lift_hom_fst (MapOver.ofPullback P (firstFst X ▷ S)) (MapOver.idMap _ rfl) _ _

end ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
  {f : Y' ⟶ Y}

/-- Along a map of torsors the actions on the total spaces correspond. -/
theorem schemeAct_comp_mapOver (m : MapOver f Q P) :
    Q.schemeAct ≫ m.hom.left =
      productMap Y.hom Y'.hom P.proj.left Q.proj.left f.left (Over.w f) m.hom.left
        (congrArg CommaMorphism.left m.isPullback.w) ≫ P.schemeAct := by
  have h : Q.act.left ≫ m.hom.left =
      (lift (fst Q.tot _ ≫ m.hom) (snd Q.tot _)).left ≫ P.act.left := by
    rw [← Over.comp_left, m.act_hom, Over.comp_left]
  simp only [SchemeTorsor.schemeAct]
  refine (Category.assoc _ _ _).trans ((congrArg _ h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  apply Limits.pullback.hom_ext <;> simp
  all_goals repeat' first
    | erw [Category.assoc]
    | erw [Limits.pullback.lift_fst]
    | erw [Limits.pullback.lift_snd]
    | erw [Limits.pullback.lift_fst_assoc]

/-- The comparison of associated bundles along a map of torsors over `f`, from the bundle on the
target to the pushforward of that on the source. -/
def bundleComparison (m : MapOver f Q P) (V : FDComod.{u, u} k H) :
    P.associatedBundle V ⟶ (Scheme.Modules.pushforward f.left).obj (Q.associatedBundle V) :=
  (associatedBundleComparison Y.hom Y'.hom P.proj.left Q.proj.left P.schemeAct P.schemeAct_proj
    Q.schemeAct Q.schemeAct_proj f.left (Over.w f) m.hom.left
    (congrArg CommaMorphism.left m.isPullback.w) (schemeAct_comp_mapOver m)).app V

end AlgebraicGeometry.SchemeTorsor

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y N Z : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) N}
  {R : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Z}
  {g₁ g₂ : N ⟶ Y} {d : Z ⟶ N}

/-- If two maps of torsors agree after a third, the two comparisons of the bundles agree after
restriction along the third. -/
theorem bundleComparison_comp_eq (m₁ : MapOver g₁ Q P) (m₂ : MapOver g₂ Q P) (md : MapOver d R Q)
    (hm : md.hom ≫ m₁.hom = md.hom ≫ m₂.hom) {A : CommRingCat.{u}} (sA : Y.left ⟶ Spec A)
    (hg : g₁.left ≫ sA = g₂.left ≫ sA) (h : ∀ U : Y.left.Opens, g₂.left ⁻¹ᵁ U ≤ g₁.left ⁻¹ᵁ U)
    (V : FDComod.{u, u} k H) :
    (Scheme.Modules.toConstantScalars sA).map (bundleComparison m₁ V) ≫
      Scheme.Modules.transfer sA g₁.left g₂.left hg h (Q.associatedBundle V) ≫
        (Scheme.Modules.toConstantScalars sA).map
          ((Scheme.Modules.pushforward g₂.left).map (bundleComparison md V)) =
      (Scheme.Modules.toConstantScalars sA).map (bundleComparison m₂ V) ≫
        (Scheme.Modules.toConstantScalars sA).map
          ((Scheme.Modules.pushforward g₂.left).map (bundleComparison md V)) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun t => Subtype.ext ?_)
  have hl : md.hom.left ≫ m₁.hom.left = md.hom.left ≫ m₂.hom.left := by
    rw [← Over.comp_left, ← Over.comp_left, hm]
  have key : ∀ a : totalSections Y.hom P.proj.left U.unop,
      totalPullback N.hom Z.hom Q.proj.left R.proj.left d.left (Over.w d) md.hom.left
          (congrArg CommaMorphism.left md.isPullback.w) (g₂.left ⁻¹ᵁ U.unop)
        (totalRes N.hom Q.proj.left (h U.unop)
          (totalPullback Y.hom N.hom P.proj.left Q.proj.left g₁.left (Over.w g₁) m₁.hom.left
            (congrArg CommaMorphism.left m₁.isPullback.w) U.unop a)) =
      totalPullback N.hom Z.hom Q.proj.left R.proj.left d.left (Over.w d) md.hom.left
          (congrArg CommaMorphism.left md.isPullback.w) (g₂.left ⁻¹ᵁ U.unop)
        (totalPullback Y.hom N.hom P.proj.left Q.proj.left g₂.left (Over.w g₂) m₂.hom.left
          (congrArg CommaMorphism.left m₂.isPullback.w) U.unop a) := by
    intro a
    simp only [totalPullback, totalRes]
    refine (congrArg _ (overMap_comp _ _ _ _ _ _ a)).trans ((overMap_comp _ _ _ _ _ _ a).trans
      ((overMap_congr ?_ _ _ _ _ a).trans (overMap_comp _ _ _ _ _ _ a).symm))
    rw [Category.id_comp, hl]
  exact ((LinearMap.rTensor_comp_apply V _ _ _).symm.trans
    ((LinearMap.rTensor_comp_apply V _ _ _).symm.trans
      (LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext key)) t.1))).trans
        (LinearMap.rTensor_comp_apply V _ _ _)

namespace ConnectionAlongFst

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
  (V : FDComod.{u, u} k H)

theorem sndProj_scalars :
    (firstSnd X ▷ S).left ≫ (CartesianMonoidalCategory.snd X S).left ≫ sA =
      (firstFst X ▷ S).left ≫ (CartesianMonoidalCategory.snd X S).left ≫ sA :=
  (Category.assoc _ _ _).symm.trans <| (congrArg (fun m : firstOver X ⊗ S ⟶ S => m.left ≫ sA)
    ((whiskerRight_snd (firstSnd X) S).trans (whiskerRight_snd (firstFst X) S).symm)).trans
      (Category.assoc _ _ _)

/-- The scalars of `A` on `X × S`. -/
abbrev scalars : (X ⊗ S).left.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} A) (X ⊗ S).left.toTopCat :=
  Scheme.Modules.toConstantScalars ((CartesianMonoidalCategory.snd X S).left ≫ sA)

variable (P) in
/-- The sheaf of `A`-modules of sections of the bundle on the neighbourhood, pushed forward along
the first projection. -/
abbrev neighbourhoodSheaf : TopCat.Sheaf (ModuleCat.{u} A) (X ⊗ S).left.toTopCat :=
  (scalars sA).obj ((Scheme.Modules.pushforward (firstFst X ▷ S).left).obj
    ((P.pullback (firstFst X ▷ S)).associatedBundle V))

/-- The difference of the inverse image transported by the connection and the plain one. -/
def difference : (scalars sA).obj (P.associatedBundle V) ⟶ neighbourhoodSheaf P sA V :=
  (scalars sA).map (bundleComparison c.transport V) ≫
      Scheme.Modules.transfer _ (firstSnd X ▷ S).left (firstFst X ▷ S).left (sndProj_scalars sA)
        preimage_firstSnd_whisker ((P.pullback (firstFst X ▷ S)).associatedBundle V) -
    (scalars sA).map (bundleComparison (MapOver.ofPullback P (firstFst X ▷ S)) V)

variable (P) in
/-- Restriction of sections from the neighbourhood to the diagonal. -/
def restrictDiagonal :
    neighbourhoodSheaf P sA V ⟶ (scalars sA).obj
      ((Scheme.Modules.pushforward (firstFst X ▷ S).left).obj
        ((Scheme.Modules.pushforward (firstDiag X ▷ S).left).obj (P.associatedBundle V))) :=
  (scalars sA).map ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
    (bundleComparison (onDiagonal P) V))

theorem difference_restrictDiagonal :
    c.difference sA V ≫ restrictDiagonal P sA V = 0 := by
  rw [difference, restrictDiagonal, Preadditive.sub_comp, sub_eq_zero, Category.assoc]
  exact bundleComparison_comp_eq c.transport (MapOver.ofPullback P (firstFst X ▷ S))
    (onDiagonal P) (c.onDiagonal_transport.trans (onDiagonal_ofPullback P).symm) _ _ _ V

variable (P) in
/-- The one-forms along `X` with values in the associated bundle: its sections on the
neighbourhood that vanish on the diagonal. -/
def oneForms : TopCat.Sheaf (ModuleCat.{u} A) (X ⊗ S).left.toTopCat :=
  Limits.kernel (restrictDiagonal P sA V)

/-- The **covariant derivative** of the bundle associated with a torsor with connection and a
representation: a section goes to the difference between its inverse image along the second
projection, carried to the first by the connection, and its inverse image along the first.

See more: standard textbooks
Convention: one-forms with values in the bundle are its sections on the first neighbourhood of the diagonal vanishing on the diagonal, and the derivative of s at x is s at a nearby y carried to x, minus s at x. -/
def covariantDerivative : (scalars sA).obj (P.associatedBundle V) ⟶ oneForms P sA V :=
  Limits.kernel.lift _ (c.difference sA V) (c.difference_restrictDiagonal sA V)

end ConnectionAlongFst

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.LocalSystemPoint

open AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H)

/-- The topological space of `X_R`, for a point over `R`. -/
abbrev space : TopCat.{u} :=
  (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left.toTopCat

/-- The covariant derivative of an associated bundle of an `R`-point, linear over `R`. -/
abbrev covariantDerivative :
    (ConnectionAlongFst.scalars (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).obj
        (A.toBunPoint.torsor.associatedBundle V) ⟶
      ConnectionAlongFst.oneForms A.toBunPoint.torsor
        (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V :=
  A.connection.covariantDerivative _ V

/-- The de Rham complex of an associated bundle: the bundle in degree `0`, one-forms with values
in it in degree `1`, and the covariant derivative. -/
def deRhamComplex :
    CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} A.toBunPoint.algebra) A.space) :=
  ⟨HomologicalComplex.double (A.covariantDerivative V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl), 0,
    (CochainComplex.isStrictlyGE_iff _ _).2 fun _ hi =>
      HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega)⟩

/-- The **de Rham cohomology** of the bundle associated with a local system on a smooth curve and a
representation, over the ring of the point: the hypercohomology of its de Rham complex.  Any field
and any affine group are allowed; the source has an algebraic group over an algebraically closed
field of characteristic zero.

See more: arinkin-gaitsgory-singular-support p.96
See more: arinkin-gaitsgory-singular-support p.102
Convention: the complex has two terms in degrees 0 and 1, which is the de Rham complex when X is a smooth curve over k; so X is one here, not necessarily complete or connected. -/
def deRhamCohomology (i : ℤ) : ModuleCat.{u} A.toBunPoint.algebra :=
  (hypercohomology A.toBunPoint.algebra A.space i).obj (A.deRhamComplex V)

/-- The global sections of the bundle associated with a local system and a representation, as a
module over the ring of the point.

See more: standard textbooks -/
def bundleSections : ModuleCat.{u} A.toBunPoint.algebra :=
  (globalSections A.toBunPoint.algebra A.space).obj
    ((ConnectionAlongFst.scalars (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).obj
      (A.toBunPoint.torsor.associatedBundle V))

/-- The **horizontal sections** of the bundle associated with a local system and a
representation: the global sections with vanishing covariant derivative.  The field, the smooth
curve, the affine group and the representation are arbitrary; the source has a complete connected
curve and the coadjoint representation of a reductive group in characteristic zero.

See more: arinkin-gaitsgory-singular-support p.103 -/
def horizontalSections : Submodule A.toBunPoint.algebra (A.bundleSections V) :=
  LinearMap.ker ((globalSections A.toBunPoint.algebra A.space).map
    (A.covariantDerivative V)).hom

variable [Algebra.FiniteType k H]

/-- A horizontal section of the coadjoint bundle is *nilpotent* if the coadjoint vector that it
defines at the points of the torsor is nilpotent.  The source has a complete connected curve and a
reductive group over an algebraically closed field of characteristic zero; here the smooth curve is
arbitrary, and for other fields and groups no meaning is claimed.

See more: arinkin-gaitsgory-singular-support p.103 -/
def IsNilpotentSection (s : A.horizontalSections (HopfAlgebra.coadjointComodule k H)) : Prop :=
  HopfAlgebra.IsNilpotentCoadjoint
    (show ClassicalLanglands.equivariantSections _ A.toBunPoint.torsor.proj.left
      A.toBunPoint.torsor.schemeAct A.toBunPoint.torsor.schemeAct_proj
      (HopfAlgebra.coadjointComodule k H) _ from s.1).1

end ClassicalLanglands.LocalSystemPoint

end
