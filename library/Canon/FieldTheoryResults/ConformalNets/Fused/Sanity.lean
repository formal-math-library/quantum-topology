/-
Tests for fusions of sectors with chosen identifications.
-/
import Canon.FieldTheoryResults.ConformalNets.Fused
import Canon.ConformalNet.Fusion.Sanity
import Canon.ConformalNet.Sector.Sanity
import Canon.Lemmas.ConformalNet.TrivialNet
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet
import Canon.Lemmas.FurtherNotions.ConformalNets.IdentitySquare
import Canon.Lemmas.FurtherNotions.ConformalNets.PointReading
import Canon.Lemmas.FurtherNotions.ConformalNets.ScalarFusion
import Canon.Lemmas.FurtherNotions.ConformalNets.VerticalCoherence
import Canon.Lemmas.FurtherNotions.FockNet.IdentityDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DefectModels
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFunctoriality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityValues
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalFusion.Actions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalFusion.Commutants
import Canon.Lemmas.VonNeumann.ConnesFusion.ChangeStandard
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Models.FurtherNotions.ConformalNets.MatrixSectors
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Tests for fusions of sectors with chosen identifications

* Forgetting the identification gives horizontal and vertical fusion of sectors back.
* Over scalars the line fuses with a space to that space, and the dimension of a vertical fusion is
  the product of the dimensions. Over `ℂ²` the vacuum sector fuses with itself to itself; with
  exchanged coordinates below or above it is no fusion. Over commutative algebras, if both halves act
  alike on two sectors, they do so on the vertical fusion.
* The upper half of a vertical fusion acts through the first sector and the lower half through the
  second, the lower left part of a horizontal one through the first.
* Over any defect a vacuum sector is a left unit of vertical fusion, by `x ⊠ η ↦ x η`, and a right
  unit, by `ξ ⊠ v ↦ ξ v`, and vertical fusion is associative, by `(ξ ⊠ η) ⊠ ζ ↦ ξ ⊠ (η ⊠ ζ)`. A
  vacuum sector of an identity defect is a unit of horizontal fusion over all conformal nets, up to
  collapses of the circle.
* Over the net of the functions of one bit, two vacuum sectors of dimension four fuse to one of
  dimension eight, on which both halves of the circle read the same three bits.
* The left action on a horizontal Connes fusion is that of the upper left part, the right action
  that of the lower right part. The black interval `J` of the first circle acts through the right
  action of the gluing algebra and the white interval `-J` of the second through its left action,
  and these are balanced; over a commutative net, the first acts as the second.
* Algebras that do not commute: the vacuum sector of the operators on the plane fuses with the plane
  to the plane. Over the Fock net vacuum sectors fuse in both directions, and the gluing interval
  acts on the first space in the reversed order and not in its own.
* Sectors between defects have fusions over every standard form, and any two intertwiners fuse.
* Fused intertwiners are determined by the two given ones, identities fuse to identities and
  composites to composites.
* The multiples by `a` and `b` fuse to the multiple by `a * b`, so the identity is not the fusion
  of the identity with twice the identity.
* On `ℂ²` two diagonal intertwiners fuse through the first factor.
* Over conformal nets two vertical fusions of the same sectors are isomorphic as sectors, by exactly
  one map that keeps the elementary vectors. An interval across the equator acts through both
  sectors, by its upper part on the first and by its lower part on the second.
* If on two sectors the two halves of the circle are commutants of each other, as on vacuum sectors,
  they are so on the vertical fusion. The associators of vertical fusions exist and satisfy the
  pentagon and the triangle.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.FusedTests

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule ConformalNet ConformalNet.Constant
open scoped InnerProductSpace

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B C : Net} {D E F : BicolouredNet A B} {D₁ E₁ : BicolouredNet A B}
  {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}

/-- **Forgetting the identification gives horizontal fusion.** -/
theorem nonempty_horizontalFusion_iff (φ : BicolouredNet.Fusion D₁ D₂ F₁)
    (ψ : BicolouredNet.Fusion E₁ E₂ F₂) (H : Sector D₁ E₁) (K : Sector D₂ E₂) (L : Sector F₁ F₂) :
    (∃ S, Nonempty (HorizontalFusion S φ ψ H K L)) ↔ Sector.IsHorizontalFusion φ ψ H K L :=
  .trans ⟨fun ⟨S, ⟨c⟩⟩ => ⟨⟨S, c.product⟩, c.iso, c.isHorizontalFusionUnitary⟩,
    fun ⟨G, U, h⟩ => ⟨G.std, ⟨⟨G.product, U, h⟩⟩⟩⟩
    FusionTests.isHorizontalFusion_iff_exists_unitary.symm

/-- **Forgetting the identification gives vertical fusion.** -/
theorem nonempty_verticalFusion_iff (H : Sector D E) (K : Sector E F) (L : Sector D F) :
    (∃ S, Nonempty (VerticalFusion S H K L)) ↔ Sector.IsVerticalFusion H K L :=
  ⟨fun ⟨S, ⟨c⟩⟩ => ⟨S, c.product, c.iso, c.isBimoduleUnitary⟩,
    fun ⟨S, R, U, h⟩ => ⟨S, ⟨⟨R, U, h⟩⟩⟩⟩

/-- A space fused vertically with the line is the space, by the identity. -/
def lineVertical (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] :
    VerticalFusion (E := lineDefect) standard (lineSector V) (lineSector ℂ) (lineSector V) :=
  ⟨lineRight (ofSpace V), LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The vacuum sector of `ℂ²` fused vertically with itself is itself, by the identity. -/
def diagVertical : VerticalFusion (E := diag) StandardForm.diagStd diagSector diagSector
    diagSector :=
  ⟨StandardForm.selfFusion StandardForm.diagStd, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- The vacuum sectors of `ℂ²` and of the line fuse horizontally to that of `ℂ²`. -/
def diagHorizontal :
    HorizontalFusion standard diagFusion diagFusion diagSector (lineSector ℂ) diagSector where
  product := lineRight diagSector.firstBimodule
  iso := LinearIsometryEquiv.refl ℂ _
  isHorizontalFusionUnitary := by
    have h : ∀ y ξ η, diagRep (unitHom diagAlgebra y)
        ((lineRight diagSector.firstBimodule).tmul ξ η) = _ := fun y ξ η =>
      (congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 =>
        T ((lineRight diagSector.firstBimodule).tmul ξ η)) (rep_unitMap diagRep y)).trans
          ((lineRight diagSector.firstBimodule).tmul_right y ξ η)
    have h' : ∀ a : StandardForm.C2 →L[ℂ] StandardForm.C2, (⟨standard, lineRight _⟩ :
        Sector.Gluing diagSector (lineSector ℂ)).ActsOnFirst a a := fun a ξ ξ' η h =>
      (a.map_smul (show ℂ from η) (value ξ)).trans
        (congrArg ((show ℂ from η) • ·) (DFunLike.congr_fun h _).symm)
    exact ⟨fun _ _ _ => h' _, fun _ _ y ξ η => (lineRight _).tmul_right y ξ η, fun _ _ _ => h' _,
      fun _ _ => h, fun _ _ _ => h' _, fun _ _ => h⟩

/-- **Two planes over scalars have no plane as vertical fusion.** -/
theorem isEmpty_verticalFusion_plane (S : StandardForm (lineDefect.alg BiInterval.standard).alg) :
    IsEmpty (VerticalFusion S (lineSector StandardForm.C2) (lineSector StandardForm.C2)
      (lineSector StandardForm.C2)) :=
  ⟨fun c => SectorTests.not_isVerticalFusion_plane
    ⟨S, c.product, c.iso, c.isBimoduleUnitary⟩⟩

/-- **With exchanged coordinates below `ℂ²` is no vertical fusion of two vacuum sectors.** -/
theorem isEmpty_verticalFusion_twisted (S : StandardForm (diag.alg BiInterval.standard).alg) :
    IsEmpty (VerticalFusion S diagSector diagSector (diagSector.congrLower swapIso.over)) := by
  refine ⟨fun c => ?_⟩
  let e : StandardForm.C2 := EuclideanSpace.single 0 1
  have hD : ∀ x y : (diag.alg BiInterval.standard).Elements, x * y = y * x :=
    fun x y => isCommutative_diag x y
  have hv := SectorTests.isVacuum_right_eq_left SectorTests.isVacuum_diag hD
  have h := SectorTests.isVerticalFusion_right_eq_left hD hv hv
    (L := diagSector.congrLower swapIso.over) ⟨S, c.product, c.iso, c.isBimoduleUnitary⟩
    firstProjection
  have h1 := congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 => T e 0) h
  have h2 := congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 => T e 0)
    (hv (swap.toStarAlgHom firstProjection))
  have h3 := h2.symm.trans h1
  change swapUnitary.conjStarAlgEquiv (StandardForm.diagOp ![1, 0]) e 0 =
    StandardForm.diagOp ![1, 0] e 0 at h3
  rw [conj_swapUnitary_diagOp, StandardForm.diagOp_apply, StandardForm.diagOp_apply] at h3
  simp [e] at h3

/-- **With exchanged coordinates above `ℂ²` is no vertical fusion of two vacuum sectors either.** -/
theorem isEmpty_verticalFusion_twisted_above
    (S : StandardForm (diag.alg BiInterval.standard).alg) :
    IsEmpty (VerticalFusion S diagSector diagSector (diagSector.congrUpper swapIso.over)) := by
  refine ⟨fun c => ?_⟩
  let e : StandardForm.C2 := EuclideanSpace.single 0 1
  have hD : ∀ x y : (diag.alg BiInterval.standard).Elements, x * y = y * x :=
    fun x y => isCommutative_diag x y
  have hv := SectorTests.isVacuum_right_eq_left SectorTests.isVacuum_diag hD
  have h := SectorTests.isVerticalFusion_right_eq_left hD hv hv
    (L := diagSector.congrUpper swapIso.over) ⟨S, c.product, c.iso, c.isBimoduleUnitary⟩
    firstProjection
  have h1 := congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 => T e 0) h
  have h2 := congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 => T e 0)
    (hv firstProjection)
  have h3 := h2.symm.trans h1
  change StandardForm.diagOp ![1, 0] e 0 =
    swapUnitary.conjStarAlgEquiv (StandardForm.diagOp ![1, 0]) e 0 at h3
  rw [conj_swapUnitary_diagOp, StandardForm.diagOp_apply, StandardForm.diagOp_apply] at h3
  simp [e] at h3

/-- **If both halves act alike on two sectors, they do so on the vertical fusion,** over commutative
algebras. -/
theorem verticalFusion_right_eq_left {A B : Net} {D : BicolouredNet A B}
    {S : StandardForm (D.alg BiInterval.standard).alg} {H K L : Sector D D}
    (c : VerticalFusion S H K L)
    (hD : ∀ x y : (D.alg BiInterval.standard).Elements, x * y = y * x)
    (hH : ∀ y, (H.toBimodule.right y).unop = H.toBimodule.left y)
    (hK : ∀ y, (K.toBimodule.right y).unop = K.toBimodule.left y)
    (y : (D.alg BiInterval.standard).Elements) :
    (L.toBimodule.right y).unop = L.toBimodule.left y :=
  SectorTests.isVerticalFusion_right_eq_left hD hH hK ⟨S, c.product, c.iso, c.isBimoduleUnitary⟩ y

/-- **Over scalars the dimension of a vertical fusion is the product of the dimensions.** -/
theorem finrank_verticalFusion
    {S : StandardForm ((BicolouredNet.identity Net.trivial).alg BiInterval.standard).alg}
    {H K L : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial)}
    (c : VerticalFusion S H K L) [FiniteDimensional ℂ H.space] [FiniteDimensional ℂ K.space] :
    Module.finrank ℂ L.space = Module.finrank ℂ H.space * Module.finrank ℂ K.space := by
  have hS : IsScalar (lineDefect.alg BiInterval.standard).alg := ScalarBimodule.isScalar
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  let U := c.iso.toLinearIsometry.comp (hS.tensorIsometry c.product v hv)
  have : FiniteDimensional ℂ H.toBimodule.space := inferInstanceAs (FiniteDimensional ℂ H.space)
  have : FiniteDimensional ℂ K.toBimodule.space := inferInstanceAs (FiniteDimensional ℂ K.space)
  have hU : DenseRange U := c.iso.surjective.denseRange.comp (hS.denseRange_tensorIsometry _ hv)
    c.iso.continuous
  have hs : Function.Surjective U := Set.range_eq_univ.1
    ((U.toLinearMap.range.closed_of_finiteDimensional.closure_eq).symm.trans hU.closure_eq)
  exact (LinearEquiv.ofBijective U.toLinearMap ⟨U.injective, hs⟩).finrank_eq.symm.trans
    Module.finrank_tensorProduct

/-- **With exchanged coordinates below `ℂ²` is no horizontal fusion of vacuum sectors.** -/
theorem isEmpty_horizontalFusion_twisted
    (S : StandardForm (Net.trivial.alg gluingInterval).alg) :
    IsEmpty (HorizontalFusion S diagFusion diagFusion diagSector (lineSector ℂ)
      (diagSector.congrLower swapIso.over)) :=
  ⟨fun c => (FusionTests.not_isHorizontalFusion_swap FusionTests.isHorizontalFusion_diag).2
    ((nonempty_horizontalFusion_iff _ _ _ _ _).1 ⟨S, ⟨c⟩⟩)⟩

section Bits

open FurtherNotions.ConformalNets

/-- The functions of two bits as a defect from the trivial net to the conformal net of the functions
of one bit, which sees the first of them. -/
abbrev firstBits : BicolouredNet Net.trivial (constantNet Bool) :=
  functionDefect (R := Bool × Bool) (fun _ => trivialPoint) fun r => constantPoint r.1

/-- The same in the other direction. -/
abbrev secondBits : BicolouredNet (constantNet Bool) Net.trivial :=
  functionDefect (R := Bool × Bool) (fun r => constantPoint r.1) fun _ => trivialPoint

/-- The fusion of the two has the functions of three bits: the first one is shared. -/
def bitsFusion : BicolouredNet.Fusion firstBits secondBits
    (functionDefect (R := Bool × Bool × Bool) (fun _ => trivialPoint) fun _ => trivialPoint) :=
  functionFusion (isPointDefect_functionPoint _ _) (isPointDefect_functionPoint _ _)
    isPointNet_constantPoint (fun _ => rfl) (fun _ => rfl) (isFibreProduct_prod Bool Bool Bool)
    (fun _ => rfl) fun _ => rfl

/-- The vacuum sector of the first defect, of dimension four. -/
def firstVacuum : Sector firstBits firstBits :=
  pointSector (functionPoint _ _) (functionPoint _ _) (fun _ => rfl) fun _ => rfl

/-- The vacuum sector of the second defect, of dimension four. -/
def secondVacuum : Sector secondBits secondBits :=
  pointSector (functionPoint _ _) (functionPoint _ _) (fun _ => rfl) fun _ => rfl

/-- The space of the functions of three bits. The upper half of the circle reads the bits after the
permutation `u` and the lower half after `l`. -/
def bitsSector (u l : Equiv.Perm (Bool × Bool × Bool)) :
    Sector (functionDefect (R := Bool × Bool × Bool) (fun _ => trivialPoint) fun _ => trivialPoint)
      (functionDefect (R := Bool × Bool × Bool) (fun _ => trivialPoint) fun _ => trivialPoint) :=
  reading _ _ u l (fun _ => rfl) fun _ => rfl

/-- The functions of one bit are a conformal net, those of two bits are defects, and the two sectors
are their vacuum sectors. -/
theorem isConformal_isDefect_isVacuum : (constantNet Bool).IsConformal ∧ firstBits.IsDefect ∧
    secondBits.IsDefect ∧ firstVacuum.IsVacuum ∧ secondVacuum.IsVacuum :=
  ⟨isConformal_constantNet, isDefect_functionDefect _ _, isDefect_functionDefect _ _,
    isVacuum_pointSector (isPointDefect_functionPoint _ _),
    isVacuum_pointSector (isPointDefect_functionPoint _ _)⟩

/-- **Over the net of one bit the space of three bits is the horizontal fusion of two spaces of two
bits exactly when both halves of the circle read the bits alike.** -/
theorem exists_horizontalFusion_bitsSector_iff (u l : Equiv.Perm (Bool × Bool × Bool)) :
    (∃ S, Nonempty (HorizontalFusion S bitsFusion bitsFusion firstVacuum secondVacuum
      (bitsSector u l))) ↔ u = l :=
  (nonempty_horizontalFusion_iff _ _ _ _ _).trans
    (isHorizontalFusion_reading_iff (u := u) (l := l) _ _ _ _ _ _ _ _ (fun _ => rfl) fun _ => rfl)

/-- The space of functions on a finite set has the dimension of its number of points. -/
theorem finrank_groupL2 (W : Type) [Fintype W] :
    Module.finrank ℂ (GroupVonNeumann.GroupL2 W) = Fintype.card W := by
  rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := W)]
  exact LinearEquiv.finrank_eq (lpPiLpₗᵢ (E := fun _ : W => ℂ) (p := 2) (𝕜 := ℂ)).toLinearEquiv

/-- **Two sectors of dimension four fuse over the net of one bit to one of dimension eight.** -/
theorem finrank_horizontalFusion {S : StandardForm ((constantNet Bool).alg gluingInterval).alg}
    {F : BicolouredNet Net.trivial Net.trivial} {φ : BicolouredNet.Fusion firstBits secondBits F}
    {L : Sector F F} (c : HorizontalFusion S φ φ firstVacuum secondVacuum L) :
    Module.finrank ℂ firstVacuum.space = 4 ∧ Module.finrank ℂ secondVacuum.space = 4 ∧
      Module.finrank ℂ L.space = 8 := by
  obtain ⟨e, -⟩ := c.product.exists_unitary_change (readingGluing isPointNet_constantPoint
    (fun _ => rfl) (fun _ => rfl) (isFibreProduct_prod Bool Bool Bool) 1).product
  exact ⟨finrank_groupL2 (Bool × Bool), finrank_groupL2 (Bool × Bool),
    ((c.iso.symm.trans e).toLinearEquiv.finrank_eq).trans (finrank_groupL2 (Bool × Bool × Bool))⟩

end Bits

section Vertical

variable {S : StandardForm (E.alg BiInterval.standard).alg} {H H' H'' : Sector D E}
  {K K' K'' : Sector E F} {L L' L'' : Sector D F}

/-- **Sectors between defects have a vertical fusion over every standard form.** -/
theorem exists_verticalFusion_over (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (hE : E.IsDefect) (hF : F.IsDefect) (S : StandardForm (E.alg BiInterval.standard).alg)
    (H : Sector D E) (K : Sector E F) : ∃ L, Nonempty (VerticalFusion S H K L) := by
  obtain ⟨L, r, hr⟩ := exists_fusedSector hA hB hD hE hF S H K
  obtain ⟨U, hU, -⟩ := FurtherNotions.ConformalNets.exists_isBimoduleUnitary r.iso hr
  exact ⟨L, ⟨r.product, U, hU⟩⟩

/-- **Any two intertwiners of sectors between defects fuse vertically.** -/
theorem exists_verticalFusion_isFused (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (hF : F.IsDefect) (c : VerticalFusion S H K L) (c' : VerticalFusion S H' K' L')
    (f : Sector.Hom H H') (g : Sector.Hom K K') : ∃ h, c.IsFused c' f g h := by
  obtain ⟨T, hT⟩ := exists_isFusedOperator c.product c'.product (NormalStarAlgHom.id _)
    (NormalStarAlgHom.id _) Function.bijective_id (isCanonicalUnitary_id S)
    (f := f.toCLM) (g := g.toCLM) (fun _ => f.comm_lower _ _ _) fun _ => g.comm_upper _ _ _
  let T' : L.space →L[ℂ] L'.space :=
    (c'.iso.toContinuousLinearEquiv : c'.product.toBimodule.space →L[ℂ] L'.space) ∘L T ∘L
      (c.iso.symm.toContinuousLinearEquiv : L.space →L[ℂ] c.product.toBimodule.space)
  have hT' : ∀ v, T' (c.iso v) = c'.iso (T v) := fun v =>
    congrArg (fun w => c'.iso (T w)) (c.iso.symm_apply_apply v)
  obtain ⟨h, hh⟩ := Sector.exists_hom hA hB hD hF (H := L) (K := L') ⟨T', fun x =>
    ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := c.iso.surjective w
      exact (congrArg T' (c.isBimoduleUnitary.1 x v).symm).trans ((hT' _).trans
        ((congrArg c'.iso (DFunLike.congr_fun (hT.comp_left (f.comm_upper _ _ x)) v)).trans
          ((c'.isBimoduleUnitary.1 x _).trans (congrArg _ (hT' v).symm)))), fun y =>
    ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := c.iso.surjective w
      exact (congrArg T' (c.isBimoduleUnitary.2 y v).symm).trans ((hT' _).trans
        ((congrArg c'.iso (DFunLike.congr_fun (hT.comp_right (g.comm_lower _ _ _)) v)).trans
          ((c'.isBimoduleUnitary.2 y _).trans (congrArg _ (hT' v).symm))))⟩
  have e : (c'.iso.symm.toContinuousLinearEquiv : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L
      h.toCLM ∘L (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space) = T :=
    ContinuousLinearMap.ext fun v => (congrArg c'.iso.symm
      ((DFunLike.congr_fun hh (c.iso v)).trans (hT' v))).trans (c'.iso.symm_apply_apply _)
  exact ⟨h, by rwa [← e] at hT⟩

/-- **Fused intertwiners are determined by the given two.** -/
theorem verticalFusion_isFused_unique {c : VerticalFusion S H K L}
    {c' : VerticalFusion S H' K' L'} {f : Sector.Hom H H'} {g : Sector.Hom K K'}
    {h h' : Sector.Hom L L'} (e : c.IsFused c' f g h) (e' : c.IsFused c' f g h') :
    h.toCLM = h'.toCLM := by
  have hT := IsFusedOperator.unique e e'
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := c.iso.surjective v
  exact c'.iso.symm.injective (congrArg (fun T => T w) hT)

/-- **Composites fuse to composites.** -/
theorem verticalFusion_isFused_comp {c : VerticalFusion S H K L}
    {c' : VerticalFusion S H' K' L'} {c'' : VerticalFusion S H'' K'' L''}
    {f : Sector.Hom H H'} {g : Sector.Hom K K'} {h : Sector.Hom L L'} {f' : Sector.Hom H' H''}
    {g' : Sector.Hom K' K''} {h' : Sector.Hom L' L''} {f'' : Sector.Hom H H''}
    {g'' : Sector.Hom K K''} {h'' : Sector.Hom L L''} (e : c.IsFused c' f g h)
    (e' : c'.IsFused c'' f' g' h') (hf : ∀ v, f''.toCLM v = f'.toCLM (f.toCLM v))
    (hg : ∀ v, g''.toCLM v = g'.toCLM (g.toCLM v))
    (hh : ∀ v, h''.toCLM v = h'.toCLM (h.toCLM v)) : c.IsFused c'' f'' g'' h'' := by
  refine isFusedOperator_of_linear (fun _ => f''.comm_lower _ _ _) (fun _ => g''.comm_upper _ _ _)
    fun ξ ξ'' η hξ => ?_
  obtain ⟨ξ', hξ'⟩ := e.exists_boundedVector ξ
  have e₁ := e.map_tmul ξ ξ' η hξ'
  have e₂ := e'.map_tmul ξ' ξ'' (g.toCLM η) fun v =>
    (hξ v).trans ((hf _).trans (congrArg f'.toCLM (hξ' v).symm))
  refine (congrArg c''.iso.symm (hh _)).trans (Eq.trans ?_
    (e₂.trans (congrArg (c''.product.tmul ξ'') (hg η).symm)))
  exact congrArg (fun z => c''.iso.symm (h'.toCLM z))
    ((c'.iso.apply_symm_apply _).symm.trans (congrArg c'.iso e₁))

/-- **Multiples by `a` and `b` fuse to the multiple by `a * b`.** -/
theorem verticalFusion_isFused_smul (c : VerticalFusion S H K L) (a b : ℂ) :
    c.IsFused c (SectorTests.smulHom H a) (SectorTests.smulHom K b)
      (SectorTests.smulHom L (a * b)) := by
  refine isFusedOperator_of_linear (fun _ => Sector.Hom.comm_lower _ _ _ _)
    (fun _ => Sector.Hom.comm_upper _ _ _ _) fun ξ ξ' η hξ => ?_
  have hξ' : ξ' = a • ξ := Subtype.ext (ContinuousLinearMap.ext hξ)
  show c.iso.symm ((a * b) • c.iso (c.product.tmul ξ η)) = c.product.tmul ξ' (b • η)
  rw [hξ', c.product.smul_tmul, c.product.tmul_smul, map_smul, c.iso.symm_apply_apply, mul_smul]

/-- **The upper half of a vertical fusion acts through the first sector.** -/
theorem verticalFusion_left_first {A B : Net} {D E F : BicolouredNet A B}
    {S : StandardForm (E.alg BiInterval.standard).alg} {H : Sector D E} {K : Sector E F}
    {L : Sector D F} (c : VerticalFusion S H K L) (x : (D.alg BiInterval.standard).Elements)
    (ξ ξ' : S.boundedVectors H.toBimodule) (η : K.space)
    (hξ : ∀ v, ξ'.1 v = H.toBimodule.left x (ξ.1 v)) :
    L.toBimodule.left x (c.iso (c.product.tmul ξ η)) = c.iso (c.product.tmul ξ' η) :=
  (c.isBimoduleUnitary.1 x _).symm.trans
    (congrArg c.iso (c.product.left_tmul x ξ ξ' η (ContinuousLinearMap.ext hξ)))

/-- **The lower half of a vertical fusion acts through the second sector.** -/
theorem verticalFusion_right_second {A B : Net} {D E F : BicolouredNet A B}
    {S : StandardForm (E.alg BiInterval.standard).alg} {H : Sector D E} {K : Sector E F}
    {L : Sector D F} (c : VerticalFusion S H K L) (y : (F.alg BiInterval.standard).Elements)
    (ξ : S.boundedVectors H.toBimodule) (η : K.space) :
    c.iso (c.product.tmul ξ ((K.toBimodule.right y).unop η)) =
      (L.toBimodule.right y).unop (c.iso (c.product.tmul ξ η)) :=
  (congrArg c.iso (c.product.tmul_right y ξ η).symm).trans (c.isBimoduleUnitary.2 y _)

/-- **Identities fuse to the identity.** -/
theorem verticalFusion_isFused_of_id {A B : Net} {D E F : BicolouredNet A B}
    {S : StandardForm (E.alg BiInterval.standard).alg} {H : Sector D E} {K : Sector E F}
    {L : Sector D F} (c : VerticalFusion S H K L) {f : Sector.Hom H H} {g : Sector.Hom K K}
    {h : Sector.Hom L L} (hf : ∀ v, f.toCLM v = v) (hg : ∀ v, g.toCLM v = v)
    (hh : ∀ v, h.toCLM v = v) : c.IsFused c f g h := by
  refine isFusedOperator_of_linear (fun _ => f.comm_lower _ _ _) (fun _ => g.comm_upper _ _ _)
    fun ξ ξ' η hξ => ?_
  obtain rfl : ξ' = ξ := Subtype.ext (ContinuousLinearMap.ext fun v => (hξ v).trans (hf _))
  exact ((congrArg c.iso.symm (hh _)).trans (c.iso.symm_apply_apply _)).trans
    (congrArg (c.product.tmul ξ') (hg η).symm)

end Vertical

section Coherence

variable {A B : Net} {D E F G : BicolouredNet A B}

/-- **A vacuum sector is a left unit over any defect,** by `x ⊠ η ↦ x η`. -/
theorem exists_verticalFusion_left {S : StandardForm (D.alg BiInterval.standard).alg}
    {V : Sector D D} {U : S.space ≃ₗᵢ[ℂ] V.space}
    (hU : IsBimoduleUnitary S.toBimodule V.toBimodule U) (K : Sector D E) :
    ∃ c : VerticalFusion S V K K, ∀ ξ x η, (∀ v, ξ.1 v = U (S.rep x v)) →
      c.iso (c.product.tmul ξ η) = K.toBimodule.left x η := by
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct V.toBimodule K.toBimodule
  obtain ⟨W, hW, h⟩ := FurtherNotions.ConformalNets.exists_topIdentity K.toBimodule hU R
  exact ⟨⟨R, W, hW⟩, ((h _).2 rfl).map_tmul⟩

/-- **A vacuum sector is a right unit over any defect,** by `ξ ⊠ v ↦ ξ v`. -/
theorem exists_verticalFusion_right {S : StandardForm (E.alg BiInterval.standard).alg}
    {V : Sector E E} {U : S.space ≃ₗᵢ[ℂ] V.space}
    (hU : IsBimoduleUnitary S.toBimodule V.toBimodule U) (H : Sector D E) :
    ∃ c : VerticalFusion S H V H, ∀ ξ v, c.iso (c.product.tmul ξ (U v)) = ξ.1 v := by
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.toBimodule V.toBimodule
  obtain ⟨W, hW, h⟩ := FurtherNotions.ConformalNets.exists_bottomIdentity H.toBimodule hU R
  exact ⟨⟨R, W, hW⟩, ((h _).2 rfl).map_tmul⟩

/-- **Vertical fusion is associative,** by `(ξ ⊠ η) ⊠ ζ ↦ ξ ⊠ (η ⊠ ζ)`. -/
theorem exists_verticalFusion_assoc {S : StandardForm (E.alg BiInterval.standard).alg}
    {T : StandardForm (F.alg BiInterval.standard).alg} {H : Sector D E} {K : Sector E F}
    {L : Sector F G} {P : Sector D F} {Q : Sector D G} {R : Sector E G}
    (c₁ : VerticalFusion S H K P) (c₂ : VerticalFusion T P L Q) (c₃ : VerticalFusion T K L R) :
    ∃ c₄ : VerticalFusion S H R Q, ∀ ξ η θ ζ,
      (∀ v, θ.1 v = c₁.iso (c₁.product.tmul ξ (η.1 v))) →
        c₄.iso (c₄.product.tmul ξ (c₃.iso (c₃.product.tmul η ζ))) =
          c₂.iso (c₂.product.tmul θ ζ) := by
  obtain ⟨X⟩ := S.nonempty_relativeTensorProduct H.toBimodule R.toBimodule
  obtain ⟨U, hU, h⟩ := FurtherNotions.ConformalNets.exists_verticalAssociator c₁.isBimoduleUnitary
    c₃.isBimoduleUnitary c₂.product X
  exact ⟨⟨X, U.symm.trans c₂.iso, FurtherNotions.ConformalNets.isBimoduleUnitary_trans
    (FurtherNotions.ConformalNets.isBimoduleUnitary_symm hU) c₂.isBimoduleUnitary⟩, fun ξ η θ ζ hθ =>
      congrArg c₂.iso ((congrArg U.symm (((h _).2 rfl).map_tmul ξ η θ ζ hθ).symm).trans
        (U.symm_apply_apply _))⟩

end Coherence

/-- **The operators on the plane do not commute, and their vacuum sector fuses with the plane to the
plane.** -/
theorem exists_verticalFusion_planeSector :
    (∃ x y : (full.alg BiInterval.standard).Elements, x * y ≠ y * x) ∧
      ∃ (S : StandardForm (full.alg BiInterval.standard).alg) (V : Sector full full), V.IsVacuum ∧
        Nonempty (VerticalFusion S V FurtherNotions.planeSector FurtherNotions.planeSector) := by
  refine ⟨⟨⟨Plane.op !![0, 1; 0, 0], mem_allOperators _⟩,
    ⟨Plane.op !![0, 0; 1, 0], mem_allOperators _⟩, fun h => ?_⟩, ?_⟩
  · have h' : (!![0, 1; 0, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
        !![0, 0; 1, 0] * !![0, 1; 0, 0] := Plane.op.injective <|
      (map_mul Plane.op _ _).trans ((congrArg Subtype.val h).trans (map_mul Plane.op _ _).symm)
    simpa using congrArg (fun a : Matrix (Fin 2) (Fin 2) ℂ => a 0 0) h'
  obtain ⟨S⟩ := Plane.nonempty_standardForm_allOperators
  have hD : full.IsDefect := isDefect_of_surjective_map (fun {I J} f x =>
    ⟨SmallNets.transposeMap (xor I.positive J.positive) x, Subtype.ext <|
      (SmallNets.transposePower_transposePower _ _ x.1).trans (by rw [Bool.xor_self]; rfl)⟩)
    fun _ => inferInstanceAs (TopologicalSpace.SeparableSpace Plane.Space)
  obtain ⟨V, u, hu⟩ := exists_vacuumSector Net.isConformal_trivial Net.isConformal_trivial hD S
  obtain ⟨U, hU, -⟩ := FurtherNotions.ConformalNets.exists_isBimoduleUnitary u hu
  obtain ⟨c, -⟩ := exists_verticalFusion_left hU FurtherNotions.planeSector
  exact ⟨S, V, ⟨S, U, hU⟩, ⟨c⟩⟩

/-- **Identities do not fuse with twice the identity to the identity.** -/
theorem not_isFused_two :
    ¬(lineVertical ℂ).IsFused (lineVertical ℂ) (SectorTests.smulHom _ 1)
      (SectorTests.smulHom _ 2) (SectorTests.smulHom _ 1) := fun h => by
  have e := verticalFusion_isFused_unique h
    (verticalFusion_isFused_smul (lineVertical ℂ) 1 2)
  have e' := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) e
  change (1 : ℂ) • (1 : ℂ) = ((1 : ℂ) * 2) • (1 : ℂ) at e'
  norm_num at e'

/-- **On a space fused with the line a fused intertwiner is the first one.** -/
theorem isFused_line_first (f : Sector.Hom diagSector diagSector) :
    diagHorizontal.IsFused diagHorizontal f (SectorTests.smulHom _ 1) f := by
  refine isFusedOperator_of_linear (fun _ => f.comm_black _ _ _)
    (fun _ => (SectorTests.smulHom _ 1).comm_white _ isWhite_gluingWhite _) fun ξ ξ' η hξ => ?_
  show f.toCLM ((show ℂ from η) • value ξ) = (show ℂ from ((1 : ℂ) • (show ℂ from η))) • value ξ'
  refine (f.toCLM.map_smul (show ℂ from η) (value ξ)).trans
    ((congrArg ((show ℂ from η) • ·) (hξ _).symm).trans ?_)
  exact congrArg (· • value ξ') (one_smul ℂ (show ℂ from η)).symm

section Horizontal

variable {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H H' H'' : Sector D₁ E₁} {K K' K'' : Sector D₂ E₂}
  {L L' L'' : Sector F₁ F₂}

/-- **Sectors between defects have a horizontal fusion over every standard form.** -/
theorem exists_horizontalFusion_over (hA : A.IsConformal) (hB : B.IsConformal)
    (hC : C.IsConformal) (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    (hD₁ : D₁.IsDefect) (hD₂ : D₂.IsDefect) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect)
    (hF₁ : F₁.IsDefect) (hF₂ : F₂.IsDefect) (S : StandardForm (B.alg gluingInterval).alg)
    (H : Sector D₁ E₁) (K : Sector D₂ E₂) : ∃ L, Nonempty (HorizontalFusion S φ ψ H K L) := by
  obtain ⟨L, hL⟩ := exists_horizontalFusion hA hB hC φ ψ hD₁ hD₂ hE₁ hE₂ hF₁ hF₂ H K
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.firstBimodule K.secondBimodule
  obtain ⟨U, hU⟩ := exists_isRealisedBy hL ⟨S, R⟩
  exact ⟨L, ⟨R, U, isHorizontalFusionUnitary_of_halves hU hA hC hD₁ hD₂ hE₁ hE₂⟩⟩

/-- **Any two intertwiners of sectors between defects fuse horizontally.** -/
theorem exists_horizontalFusion_isFused (hA : A.IsConformal) (hC : C.IsConformal)
    (hF₁ : F₁.IsDefect) (hF₂ : F₂.IsDefect) (c : HorizontalFusion S φ ψ H K L)
    (c' : HorizontalFusion S φ ψ H' K' L') (f : Sector.Hom H H') (g : Sector.Hom K K') :
    ∃ h, c.IsFused c' f g h := by
  obtain ⟨T, hT⟩ := exists_isFusedOperator c.product c'.product (NormalStarAlgHom.id _)
    (NormalStarAlgHom.id _) Function.bijective_id (isCanonicalUnitary_id S)
    (f := f.toCLM) (g := g.toCLM) (fun _ => f.comm_black _ _ _) fun _ => g.comm_white _ _ _
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.isHorizontalFusionUnitary.halves
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := c'.isHorizontalFusionUnitary.halves
  obtain ⟨h, hh⟩ := exists_horizontalHom hA hC hF₁ hF₂ φ ψ f g ⟨S, c.product⟩ c'.product
    (T := T) (fun ξ ξ' η hξ => hT.map_tmul ξ ξ' η (DFunLike.congr_fun hξ)) c.iso c'.iso h₁ h₂ h₃ h₄
    h₁' h₂' h₃' h₄'
  have e : (c'.iso.symm.toContinuousLinearEquiv : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L
      h.toCLM ∘L (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space) = T :=
    ContinuousLinearMap.ext fun v =>
      (congrArg c'.iso.symm (hh v)).trans (c'.iso.symm_apply_apply _)
  exact ⟨h, by rwa [← e] at hT⟩

/-- **Fused intertwiners are determined by the given two, horizontally too.** -/
theorem horizontalFusion_isFused_unique {c : HorizontalFusion S φ ψ H K L}
    {c' : HorizontalFusion S φ ψ H' K' L'} {f : Sector.Hom H H'} {g : Sector.Hom K K'}
    {h h' : Sector.Hom L L'} (e : c.IsFused c' f g h) (e' : c.IsFused c' f g h') :
    h.toCLM = h'.toCLM := by
  have hT := IsFusedOperator.unique e e'
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := c.iso.surjective v
  exact c'.iso.symm.injective (congrArg (fun T => T w) hT)

/-- **Horizontal composites fuse to composites.** -/
theorem horizontalFusion_isFused_comp {c : HorizontalFusion S φ ψ H K L}
    {c' : HorizontalFusion S φ ψ H' K' L'} {c'' : HorizontalFusion S φ ψ H'' K'' L''}
    {f : Sector.Hom H H'} {g : Sector.Hom K K'} {h : Sector.Hom L L'} {f' : Sector.Hom H' H''}
    {g' : Sector.Hom K' K''} {h' : Sector.Hom L' L''} {f'' : Sector.Hom H H''}
    {g'' : Sector.Hom K K''} {h'' : Sector.Hom L L''} (e : c.IsFused c' f g h)
    (e' : c'.IsFused c'' f' g' h') (hf : ∀ v, f''.toCLM v = f'.toCLM (f.toCLM v))
    (hg : ∀ v, g''.toCLM v = g'.toCLM (g.toCLM v))
    (hh : ∀ v, h''.toCLM v = h'.toCLM (h.toCLM v)) : c.IsFused c'' f'' g'' h'' := by
  refine isFusedOperator_of_linear (fun _ => f''.comm_black _ _ _) (fun _ => g''.comm_white _ _ _)
    fun ξ ξ'' η hξ => ?_
  obtain ⟨ξ', hξ'⟩ := e.exists_boundedVector ξ
  have e₁ := e.map_tmul ξ ξ' η hξ'
  have e₂ := e'.map_tmul ξ' ξ'' (g.toCLM η) fun v =>
    (hξ v).trans ((hf _).trans (congrArg f'.toCLM (hξ' v).symm))
  refine (congrArg c''.iso.symm (hh _)).trans (Eq.trans ?_
    (e₂.trans (congrArg (c''.product.tmul ξ'') (hg η).symm)))
  exact congrArg (fun z => c''.iso.symm (h'.toCLM z))
    ((c'.iso.apply_symm_apply _).symm.trans (congrArg c'.iso e₁))

/-- **Multiples fuse horizontally to their product.** -/
theorem horizontalFusion_isFused_smul (c : HorizontalFusion S φ ψ H K L) (a b : ℂ) :
    c.IsFused c (SectorTests.smulHom H a) (SectorTests.smulHom K b)
      (SectorTests.smulHom L (a * b)) := by
  refine isFusedOperator_of_linear (fun _ => Sector.Hom.comm_black _ _ _ _)
    (fun _ => Sector.Hom.comm_white _ _ _ _) fun ξ ξ' η hξ => ?_
  have hξ' : ξ' = a • ξ := Subtype.ext (ContinuousLinearMap.ext hξ)
  show c.iso.symm ((a * b) • c.iso (c.product.tmul ξ η)) = c.product.tmul ξ' (b • η)
  rw [hξ', c.product.smul_tmul, c.product.tmul_smul, map_smul, c.iso.symm_apply_apply, mul_smul]

/-- **Identities fuse horizontally to the identity.** -/
theorem horizontalFusion_isFused_of_id {A B C : Net} {D₁ E₁ : BicolouredNet A B}
    {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
    {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
    {L : Sector F₁ F₂} (c : HorizontalFusion S φ ψ H K L) {f : Sector.Hom H H}
    {g : Sector.Hom K K} {h : Sector.Hom L L} (hf : ∀ v, f.toCLM v = v)
    (hg : ∀ v, g.toCLM v = v) (hh : ∀ v, h.toCLM v = v) : c.IsFused c f g h := by
  refine isFusedOperator_of_linear (fun _ => f.comm_black _ _ _) (fun _ => g.comm_white _ _ _)
    fun ξ ξ' η hξ => ?_
  obtain rfl : ξ' = ξ := Subtype.ext (ContinuousLinearMap.ext fun v => (hξ v).trans (hf _))
  exact ((congrArg c.iso.symm (hh _)).trans (c.iso.symm_apply_apply _)).trans
    (congrArg (c.product.tmul ξ') (hg η).symm)

/-- **The lower left part of a horizontal fusion acts through the first sector.** -/
theorem horizontalFusion_lower_first {A B C : Net} {D₁ E₁ : BicolouredNet A B}
    {D₂ E₂ : BicolouredNet B C} {F₁ F₂ : BicolouredNet A C}
    {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
    {L : Sector F₁ F₂} (c : HorizontalFusion S φ ψ H K L)
    (x : (E₁.alg BiInterval.standard.reverse.leftPart).Elements)
    (ξ ξ' : S.boundedVectors H.firstBimodule) (η : K.space)
    (hξ : (ξ'.1 : S.space →L[ℂ] H.space) =
      H.lower _ BiInterval.isLower_leftPart x ∘L (ξ.1 : S.space →L[ℂ] H.space)) :
    L.lower _ BiInterval.isLower_standard_reverse (ψ.left _ x) (c.iso (c.product.tmul ξ η)) =
      c.iso (c.product.tmul ξ' η) :=
  (c.iso.apply_symm_apply _).symm.trans
    (congrArg c.iso (c.isHorizontalFusionUnitary.lower_first _ _ x ξ ξ' η hξ))

/-- **The left action on the Connes fusion is that of the upper left part.** -/
theorem horizontalFusion_left (c : HorizontalFusion S φ ψ H K L)
    (x : (D₁.alg BiInterval.standard.leftPart).Elements) (v : c.product.toBimodule.space) :
    c.iso (c.product.toBimodule.left x v) =
      L.upper _ BiInterval.isUpper_standard (φ.left _ x) (c.iso v) :=
  (congrArg (fun T : c.product.toBimodule.space →L[ℂ] c.product.toBimodule.space => c.iso (T v))
    ((⟨S, c.product⟩ : Sector.Gluing H K).actsOnFirst_unique
      (Sector.upper_comp_mem_boundedVectors _ x) (c.product.left_tmul x)
      (c.isHorizontalFusionUnitary.upper_first _ _ x))).trans (c.iso.apply_symm_apply _)

/-- **The right action on the Connes fusion is that of the lower right part.** -/
theorem horizontalFusion_right (c : HorizontalFusion S φ ψ H K L)
    (y : (E₂.alg BiInterval.standard.rightPart).Elements) (v : c.product.toBimodule.space) :
    c.iso ((c.product.toBimodule.right y).unop v) =
      L.lower _ BiInterval.isLower_standard_reverse
        (ψ.right _ (E₂.map BiInterval.standard.rightPart.flip y)) (c.iso v) :=
  (congrArg (fun T : c.product.toBimodule.space →L[ℂ] c.product.toBimodule.space => c.iso (T v))
    ((⟨S, c.product⟩ : Sector.Gluing H K).actsOnSecond_unique (c.product.tmul_right y)
      (c.isHorizontalFusionUnitary.lower_second _ _ _))).trans (c.iso.apply_symm_apply _)

/-- **The black interval `J` of the first circle is glued to the white interval `-J` of the
second.** Its algebra acts through the right action of the gluing algebra on the first space and
through the left action on the second, and the two are balanced. -/
theorem exists_horizontalFusion_balanced (c : HorizontalFusion S φ ψ H K L) {J : Interval}
    (h₁ : 1 / 3 ≤ J.lo) (h₂ : J.hi ≤ 5 / 3) (hJ : J.IsBlack) (hJ' : J.reverse.IsWhite)
    (x : (B.alg J).Elements) :
    ∃ y : (B.alg gluingInterval).Elements,
      (∀ (ξ : S.boundedVectors H.firstBimodule) v,
        H.black J hJ x (ξ.1 v) = ξ.1 ((S.right y).unop v)) ∧
      ∀ ξ ξ' η, (∀ v, ξ'.1 v = ξ.1 (S.rep y v)) →
        c.product.tmul ξ' η = c.product.tmul ξ (K.white J.reverse hJ' (B.map J.flip x) η) := by
  let f : Interval.Emb J gluingInterval := Interval.Emb.reflect 1 (by
    show (-2 / 3 : ℝ) ≤ 1 - J.hi
    linarith) (by
    show 1 - J.lo ≤ (2 / 3 : ℝ)
    linarith)
  have hb : H.black J hJ x = (H.firstBimodule.right (B.map f x)).unop := by
    refine (H.black_incl hJ isBlack_gluingBlack h₁ h₂ x).symm.trans ?_
    refine congrArg (H.black _ isBlack_gluingBlack) ?_
    refine (congrArg (fun g => B.map g x) ?_).trans (B.map_comp toGluingBlack f x)
    refine Interval.Emb.ext (funext fun t => Subtype.ext ?_)
    show (t : ℝ) = 1 - (1 - t)
    ring
  have hw : K.white J.reverse hJ' (B.map J.flip x) = K.secondBimodule.left (B.map f x) := by
    refine (K.white_incl hJ' isWhite_gluingWhite
      ((neg_le_neg h₂).trans' (by norm_num [gluingWhite]))
      ((neg_le_neg h₁).trans (by norm_num [gluingWhite])) _).symm.trans ?_
    refine congrArg (K.white _ isWhite_gluingWhite) ?_
    refine (B.map_comp _ J.flip x).symm.trans ((congrArg (fun g => B.map g x) ?_).trans
      (B.map_comp toGluingWhite f x))
    refine Interval.Emb.ext (funext fun t => Subtype.ext ?_)
    show -(t : ℝ) = 1 - t + -1
    ring
  refine ⟨B.map f x, fun ξ v => ?_, fun ξ ξ' η h => ?_⟩
  · rw [hb]
    exact (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 _) v).symm
  · rw [hw]
    exact c.product.tmul_balanced ξ ξ' _ η (ContinuousLinearMap.ext h)

/-- **Over a commutative net the black interval `J` of the first circle acts as the white interval
`-J` of the second.** -/
theorem horizontalFusion_black_eq_white
    (hB : ∀ x y : (B.alg gluingInterval).Elements, x * y = y * x)
    (c : HorizontalFusion S φ ψ H K L) {J : Interval} (h₁ : 1 / 3 ≤ J.lo) (h₂ : J.hi ≤ 5 / 3)
    (hJ : J.IsBlack) (hJ' : J.reverse.IsWhite) (x : (B.alg J).Elements)
    {ξ ξ' : S.boundedVectors H.firstBimodule} (hξ : ∀ v, ξ'.1 v = H.black J hJ x (ξ.1 v))
    (η : K.space) :
    c.product.tmul ξ' η = c.product.tmul ξ (K.white J.reverse hJ' (B.map J.flip x) η) := by
  obtain ⟨y, h, h'⟩ := exists_horizontalFusion_balanced c h₁ h₂ hJ hJ' x
  have hy : (y : (B.alg gluingInterval).space →L[ℂ] _) ∈ (B.alg gluingInterval).alg.commutant :=
    mem_commutant_iff.2 fun z hz => congrArg Subtype.val (hB ⟨z, hz⟩ y)
  refine h' ξ ξ' η fun v => (hξ v).trans ((h ξ v).trans ?_)
  rw [S.right_of_mem_center y hy]

/-- **The gluing interval acts on the first space in the reversed order.** -/
theorem black_toGluingBlack_mul (H : Sector D E) (x y : (B.alg gluingInterval).Elements) :
    H.black gluingBlack isBlack_gluingBlack (B.map toGluingBlack (x * y)) =
      H.black gluingBlack isBlack_gluingBlack (B.map toGluingBlack y) *
        H.black gluingBlack isBlack_gluingBlack (B.map toGluingBlack x) :=
  congrArg MulOpposite.unop (map_mul H.firstBimodule.right x y)

end Horizontal

/-- **A vacuum sector of an identity defect is a unit of horizontal fusion**, over all conformal
nets: the fused defects are those of `H` up to collapses of the circle. -/
theorem horizontalFusion_vacuum {G : BicolouredNet A B} (hA : A.IsConformal) (hD : D.IsDefect)
    (hE : E.IsDefect) (hD' : ∃ K : Sector D D, K.IsVacuum) (hE' : ∃ K : Sector E E, K.IsVacuum)
    {S : StandardForm (A.alg gluingInterval).alg}
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {ψ : BicolouredNet.Fusion (BicolouredNet.identity A) E G}
    {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)} (hV : V.IsVacuum)
    {H : Sector D E} {L : Sector F G} (c : HorizontalFusion S φ ψ V H L) :
    ∃ (p q : ℝ → ℝ) (hp : IsGapCollapse p) (hq : IsGapCollapse q) (α : _) (β : _)
      (U : H.space ≃ₗᵢ[ℂ] L.space), IsCollapseHom φ hp α ∧ IsCollapseHom ψ hq β ∧
        (∀ x v, U (H.toBimodule.left (α x) v) = L.toBimodule.left x (U v)) ∧
          ∀ y v, U ((H.toBimodule.right (β y)).unop v) = (L.toBimodule.right y).unop (U v) := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_horizontal_vacuum hA hV
    c.isHorizontalFusionUnitary.isHorizontalFusion
  obtain ⟨α, hα⟩ := exists_isCollapseHom hA hD hD' φ hp
  obtain ⟨β, hβ⟩ := exists_isCollapseHom hA hE hE' ψ hq
  obtain ⟨U, hU⟩ := h α β hα hβ
  exact ⟨p, q, hp, hq, α, β, U, hα, hβ, hU⟩

section Fock

open FurtherNotions

/-- **Over the Fock net vacuum sectors fuse**, vertically to themselves and horizontally to a sector
of the fused defect. -/
theorem exists_fusions_fock : ∃ V : Sector FockNet.identity FockNet.identity, V.IsVacuum ∧
    (∃ S, Nonempty (VerticalFusion S V V V)) ∧
      ∃ (F : BicolouredNet FockNet.net FockNet.net)
        (φ : BicolouredNet.Fusion FockNet.identity FockNet.identity F) (L : Sector F F) (S : _),
        Nonempty (HorizontalFusion S φ φ V V L) := by
  obtain ⟨O⟩ := nonempty_operations
  let D := Defect.identity FockNet.finiteNet
  obtain ⟨c, -⟩ := exists_verticalFusion_left (O.isBimoduleUnitary_vacuumIso D)
    (O.vacuum D).sector
  exact ⟨(O.vacuum D).sector, ⟨O.standard D, O.vacuumIso D, O.isBimoduleUnitary_vacuumIso D⟩,
    ⟨_, ⟨c⟩⟩, _, O.fusion D D, _, _, ⟨O.rightFusion (O.vacuum D) D⟩⟩

/-- **Over the Fock net the gluing interval does not act on the first space in its own order.** -/
theorem exists_black_toGluingBlack_mul_ne {D E : BicolouredNet A FockNet.net} (H : Sector D E)
    [Nontrivial H.space] : ∃ x y : (FockNet.net.alg gluingInterval).Elements,
      H.black gluingBlack isBlack_gluingBlack (FockNet.net.map toGluingBlack (x * y)) ≠
        H.black gluingBlack isBlack_gluingBlack (FockNet.net.map toGluingBlack x) *
          H.black gluingBlack isBlack_gluingBlack (FockNet.net.map toGluingBlack y) := by
  obtain ⟨x, y, h⟩ := FockNet.exists_mul_ne_mul gluingInterval
  refine ⟨x, y, fun e => h (FockNet.net.map_injective toGluingBlack ?_)⟩
  rw [← black_toGluingBlack_mul] at e
  exact IsNormalMap.injective_of_isFactorB _ (H.black_normal _ _)
    (isFactor_iff_isFactorB.1 (FockNet.isIrreducible _)) e

end Fock

/-- **Horizontally, too, identities do not fuse with twice the identity to the identity.** -/
theorem not_horizontalFusion_isFused_two :
    ¬diagHorizontal.IsFused diagHorizontal (SectorTests.smulHom _ 1)
      (SectorTests.smulHom _ 2) (SectorTests.smulHom _ 1) := fun h => by
  have e := horizontalFusion_isFused_unique h (horizontalFusion_isFused_smul diagHorizontal 1 2)
  have e' := congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 =>
    T (EuclideanSpace.single 0 1) 0) e
  change ((1 : ℂ) • (EuclideanSpace.single 0 1 : StandardForm.C2)) 0 =
    (((1 : ℂ) * 2) • (EuclideanSpace.single 0 1 : StandardForm.C2)) 0 at e'
  norm_num at e'

end FieldTheoryResults.ConformalNets.FusedTests

namespace Supplements.FusedTests

open VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets BiInterval

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Intervals

variable {A B : Net} {D E F : BicolouredNet A B} {S : StandardForm (E.alg standard).alg}
  {H : Sector D E} {K : Sector E F} {L L' : Sector D F}

/-- **The two halves determine all of the sector.** Over conformal nets two vertical fusions of the
same sectors differ by exactly one map with `ξ ⊠ η ↦ ξ ⊠ η`. It is unitary and commutes with the
actions of all intervals, those across the equator included. -/
theorem existsUnique_verticalFusion_hom (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (hF : F.IsDefect) (c : VerticalFusion S H K L) (c' : VerticalFusion S H K L') :
    ∃ f : Sector.Hom L L', (∀ v, ‖f.toCLM v‖ = ‖v‖) ∧ Function.Bijective f.toCLM ∧
      ∀ T : L.space →L[ℂ] L'.space,
        (∀ ξ η, T (c.iso (c.product.tmul ξ η)) = c'.iso (c'.product.tmul ξ η)) ↔ T = f.toCLM := by
  obtain ⟨W, f, -, hf, -, h⟩ := VerticalFusion.exists_iso c.isBimoduleUnitary hA hB hD hF
    c'.isBimoduleUnitary
  have e : ⇑f.toCLM = W := funext hf
  exact ⟨f, fun v => by rw [e, W.norm_map], by rw [e]; exact W.bijective, h⟩

/-- **A white interval across the equator acts through both sectors**: its upper part `Q` on the
first and its lower part `P` on the second. -/
theorem verticalFusion_white_across (c : VerticalFusion S H K L) {J P Q : Interval}
    (hJ : J.IsWhite) (hP : P.IsWhite) (hQ : Q.IsWhite) (hPJ : J.lo ≤ P.lo) (hPJ' : P.hi ≤ J.hi)
    (hQJ : J.lo ≤ Q.lo) (hQJ' : Q.hi ≤ J.hi) (h : P.hi ≤ -1) (h' : -1 ≤ Q.lo)
    (x : (A.alg Q).Elements) (y : (A.alg P).Elements) {ξ ξ' : S.boundedVectors H.toBimodule}
    (hξ : ∀ v, ξ'.1 v = H.white Q hQ x (ξ.1 v)) (η : K.space) :
    L.white J hJ (A.map (Interval.Emb.incl hQJ hQJ') x * A.map (Interval.Emb.incl hPJ hPJ') y)
      (c.iso (c.product.tmul ξ η)) = c.iso (c.product.tmul ξ' (K.white P hP y η)) :=
  VerticalFusion.white_mul c.isBimoduleUnitary hJ hP hQ hPJ hPJ' hQJ hQJ' h h' x y hξ η

/-- **A black interval across the equator acts through both sectors**, too. -/
theorem verticalFusion_black_across (c : VerticalFusion S H K L) {J P Q : Interval}
    (hJ : J.IsBlack) (hP : P.IsBlack) (hQ : Q.IsBlack) (hPJ : J.lo ≤ P.lo) (hPJ' : P.hi ≤ J.hi)
    (hQJ : J.lo ≤ Q.lo) (hQJ' : Q.hi ≤ J.hi) (h : P.hi ≤ 1) (h' : 1 ≤ Q.lo)
    (x : (B.alg P).Elements) (y : (B.alg Q).Elements) {ξ ξ' : S.boundedVectors H.toBimodule}
    (hξ : ∀ v, ξ'.1 v = H.black P hP x (ξ.1 v)) (η : K.space) :
    L.black J hJ (B.map (Interval.Emb.incl hPJ hPJ') x * B.map (Interval.Emb.incl hQJ hQJ') y)
      (c.iso (c.product.tmul ξ η)) = c.iso (c.product.tmul ξ' (K.black Q hQ y η)) :=
  VerticalFusion.black_mul c.isBimoduleUnitary hJ hP hQ hPJ hPJ' hQJ hQJ' h h' x y hξ η

/-- **The commutant property passes to vertical fusions**: if on the two sectors the algebras of the
two halves of the circle are commutants of each other, they are so on the fusion. -/
theorem verticalFusion_centralizer (c : VerticalFusion S H K L)
    (hH : Set.centralizer (Set.range (H.lower standard.reverse isLower_standard_reverse)) =
      Set.range (H.upper standard isUpper_standard))
    (hK : Set.centralizer (Set.range (K.upper standard isUpper_standard)) =
      Set.range (K.lower standard.reverse isLower_standard_reverse)) :
    Set.centralizer (Set.range (L.upper standard isUpper_standard)) =
        Set.range (L.lower standard.reverse isLower_standard_reverse) ∧
      Set.centralizer (Set.range (L.lower standard.reverse isLower_standard_reverse)) =
        Set.range (L.upper standard isUpper_standard) :=
  VerticalFusion.centralizer_fused c.isBimoduleUnitary hH hK

/-- **So it holds for every vertical fusion of vacuum sectors.** -/
theorem verticalFusion_centralizer_vacuum {S : StandardForm (D.alg standard).alg}
    {V V' L : Sector D D} (c : VerticalFusion S V V' L) (hV : V.IsVacuum) (hV' : V'.IsVacuum) :
    Set.centralizer (Set.range (L.upper standard isUpper_standard)) =
        Set.range (L.lower standard.reverse isLower_standard_reverse) ∧
      Set.centralizer (Set.range (L.lower standard.reverse isLower_standard_reverse)) =
        Set.range (L.upper standard isUpper_standard) :=
  (VerticalFusion.centralizer_upper c.isBimoduleUnitary hV hV').2

end Intervals

section Coherence

variable {A B : Net} {D₀ D₁ D₂ D₃ D₄ : BicolouredNet A B}

/-- The operator that a map between two vertical fusions induces on their Connes fusions. -/
def onProducts {S : StandardForm (D₁.alg standard).alg} {S' : StandardForm (D₂.alg standard).alg}
    {H : Sector D₀ D₁} {K : Sector D₁ D₃} {L : Sector D₀ D₃} {H' : Sector D₀ D₂} {K' : Sector D₂ D₃}
    {L' : Sector D₀ D₃} (c : VerticalFusion S H K L) (c' : VerticalFusion S' H' K' L')
    (f : L.space →L[ℂ] L'.space) :
    c.product.toBimodule.space →L[ℂ] c'.product.toBimodule.space :=
  (c'.iso.symm.toContinuousLinearEquiv : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L f ∘L
    (c.iso.toContinuousLinearEquiv : c.product.toBimodule.space →L[ℂ] L.space)

variable {S₁ : StandardForm (D₁.alg standard).alg} {S₂ : StandardForm (D₂.alg standard).alg}
  {S₃ : StandardForm (D₃.alg standard).alg} {H₁ : Sector D₀ D₁} {H₂ : Sector D₁ D₂}
  {H₃ : Sector D₂ D₃} {H₄ : Sector D₃ D₄} {H₁₂ : Sector D₀ D₂} {H₂₃ : Sector D₁ D₃}
  {H₃₄ : Sector D₂ D₄} {L L' : Sector D₀ D₃} {N N' : Sector D₁ D₄} {Q₁ Q₂ Q₃ Q₄ Q₅ : Sector D₀ D₄}

/-- **Pentagon.** The associators of vertical fusions of four sectors satisfy it: the two ways from
`((H₁ ⊠ H₂) ⊠ H₃) ⊠ H₄` to `H₁ ⊠ (H₂ ⊠ (H₃ ⊠ H₄))` agree. -/
theorem verticalFusion_pentagon {c₁₂ : VerticalFusion S₁ H₁ H₂ H₁₂}
    {c₂₃ : VerticalFusion S₂ H₂ H₃ H₂₃} {c₃₄ : VerticalFusion S₃ H₃ H₄ H₃₄}
    {l : VerticalFusion S₂ H₁₂ H₃ L} {l' : VerticalFusion S₁ H₁ H₂₃ L'}
    {r : VerticalFusion S₃ H₂₃ H₄ N} {r' : VerticalFusion S₂ H₂ H₃₄ N'}
    {q₁ : VerticalFusion S₃ L H₄ Q₁} {q₂ : VerticalFusion S₃ L' H₄ Q₂}
    {q₃ : VerticalFusion S₁ H₁ N Q₃} {q₄ : VerticalFusion S₁ H₁ N' Q₄}
    {q₅ : VerticalFusion S₂ H₁₂ H₃₄ Q₅} {a : Sector.Hom L L'}
    (ha : IsVerticalAssociator c₁₂.product c₁₂.iso c₂₃.product c₂₃.iso l.product l'.product
      (onProducts l l' a.toCLM)) {b : Sector.Hom N N'}
    (hb : IsVerticalAssociator c₂₃.product c₂₃.iso c₃₄.product c₃₄.iso r.product r'.product
      (onProducts r r' b.toCLM)) {a₁ : Sector.Hom Q₁ Q₅} {a₂ : Sector.Hom Q₂ Q₃}
    {a₃ : Sector.Hom Q₅ Q₄}
    (h₁ : IsVerticalAssociator l.product l.iso c₃₄.product c₃₄.iso q₁.product q₅.product
      (onProducts q₁ q₅ a₁.toCLM))
    (h₂ : IsVerticalAssociator l'.product l'.iso r.product r.iso q₂.product q₃.product
      (onProducts q₂ q₃ a₂.toCLM))
    (h₃ : IsVerticalAssociator c₁₂.product c₁₂.iso r'.product r'.iso q₅.product q₄.product
      (onProducts q₅ q₄ a₃.toCLM)) {i : Sector.Hom H₄ H₄} (hi : ∀ v, i.toCLM v = v)
    {j : Sector.Hom H₁ H₁} (hj : ∀ v, j.toCLM v = v) {f : Sector.Hom Q₁ Q₂}
    (hf : q₁.IsFused q₂ a i f) {g : Sector.Hom Q₃ Q₄} (hg : q₃.IsFused q₄ j b g) (v : Q₁.space) :
    g.toCLM (a₂.toCLM (f.toCLM v)) = a₃.toCLM (a₁.toCLM v) := by
  have hf' : IsFusedOperator (NormalStarAlgHom.id _) q₁.product q₂.product
      (LinearIsometryEquiv.refl ℂ _) a.toCLM i.toCLM (onProducts q₁ q₂ f.toCLM) := hf
  have hg' : IsFusedOperator (NormalStarAlgHom.id _) q₃.product q₄.product
      (LinearIsometryEquiv.refl ℂ _) j.toCLM b.toCLM (onProducts q₃ q₄ g.toCLM) := hg
  rw [show i.toCLM = ContinuousLinearMap.id ℂ _ from ContinuousLinearMap.ext hi] at hf'
  rw [show j.toCLM = ContinuousLinearMap.id ℂ _ from ContinuousLinearMap.ext hj] at hg'
  have e := FurtherNotions.ConformalNets.verticalAssociator_pentagon ha hb h₂ h₁ h₃
    (fun v => (l'.iso.apply_symm_apply _).symm) hf' (fun v => (r'.iso.apply_symm_apply _).symm) hg'
  obtain ⟨v, rfl⟩ := q₁.iso.surjective v
  simpa [onProducts] using congrArg q₄.iso (DFunLike.congr_fun e v)

/-- **Associators exist** between defects of conformal nets, and are unitary. -/
theorem exists_verticalFusion_associator (hA : A.IsConformal) (hB : B.IsConformal)
    (hD₀ : D₀.IsDefect) (hD₃ : D₃.IsDefect) (c₁₂ : VerticalFusion S₁ H₁ H₂ H₁₂)
    (c₂₃ : VerticalFusion S₂ H₂ H₃ H₂₃) (l : VerticalFusion S₂ H₁₂ H₃ L)
    (l' : VerticalFusion S₁ H₁ H₂₃ L') : ∃ a : Sector.Hom L L', (∀ v, ‖a.toCLM v‖ = ‖v‖) ∧
      IsVerticalAssociator c₁₂.product c₁₂.iso c₂₃.product c₂₃.iso l.product l'.product
        (onProducts l l' a.toCLM) := by
  obtain ⟨U, hU, h⟩ := FurtherNotions.ConformalNets.exists_verticalAssociator c₁₂.isBimoduleUnitary
    c₂₃.isBimoduleUnitary l.product l'.product
  have hW := FurtherNotions.ConformalNets.isBimoduleUnitary_trans
    (FurtherNotions.ConformalNets.isBimoduleUnitary_symm l.isBimoduleUnitary)
    (FurtherNotions.ConformalNets.isBimoduleUnitary_trans hU l'.isBimoduleUnitary)
  obtain ⟨a, ha⟩ := Sector.exists_hom hA hB hD₀ hD₃
    (FurtherNotions.ConformalNets.isoOfBimoduleUnitary hW).hom
  have ha' : ∀ v, a.toCLM v = l'.iso (U (l.iso.symm v)) := DFunLike.congr_fun ha
  refine ⟨a, fun v => by rw [ha']; simp, (h _).2 (ContinuousLinearMap.ext fun v => ?_)⟩
  simp [onProducts, ha']

/-- **Triangle.** If `V` is a vacuum sector by `U`, the associator from `(H ⊠ V) ⊠ K` to
`H ⊠ (V ⊠ K)` is the identity of `H ⊠ K` up to the unit maps. -/
theorem verticalFusion_triangle {H : Sector D₀ D₁} {V : Sector D₁ D₁} {K : Sector D₁ D₃}
    {U : S₁.space ≃ₗᵢ[ℂ] V.space} {c₁ : VerticalFusion S₁ H V H}
    (h₁ : IsBottomIdentity U c₁.product
      (c₁.iso.toContinuousLinearEquiv : c₁.product.toBimodule.space →L[ℂ] H.space))
    {c₂ : VerticalFusion S₁ V K K}
    (h₂ : IsTopIdentity U c₂.product
      (c₂.iso.toContinuousLinearEquiv : c₂.product.toBimodule.space →L[ℂ] K.space))
    {c : VerticalFusion S₁ H K L} {c' : VerticalFusion S₁ H K L'} {a : Sector.Hom L L'}
    (ha : IsVerticalAssociator c₁.product c₁.iso c₂.product c₂.iso c.product c'.product
      (onProducts c c' a.toCLM)) (ξ : S₁.boundedVectors H.toBimodule) (η : K.space) :
    a.toCLM (c.iso (c.product.tmul ξ η)) = c'.iso (c'.product.tmul ξ η) := by
  let ω : S₁.boundedVectors V.toBimodule := ⟨(U.toContinuousLinearEquiv : S₁.space →L[ℂ] V.space),
    StandardForm.mem_boundedVectors.2 fun n => ContinuousLinearMap.ext fun v =>
      h₁.isBimoduleUnitary.2 n v⟩
  have e : c₂.iso (c₂.product.tmul ω η) = η := (h₂.map_tmul ω 1 η fun v => by
    rw [map_one]; rfl).trans (by rw [map_one]; rfl)
  simpa [onProducts] using congrArg c'.iso ((ha.map_tmul ξ ω ξ η fun v =>
    (h₁.map_tmul ξ v).symm).trans (congrArg (c'.product.tmul ξ) e))

end Coherence

end Supplements.FusedTests

end
