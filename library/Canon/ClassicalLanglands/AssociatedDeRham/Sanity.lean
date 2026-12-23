import Canon.ClassicalLanglands.AssociatedBundle.Sanity
import Canon.ClassicalLanglands.AssociatedDeRham
import Canon.ClassicalLanglands.CoadjointComodule.Sanity
import Canon.ClassicalLanglands.ConnectionFamily.Sanity
import Canon.ClassicalLanglands.AffineDeRham.Sanity
import Canon.ClassicalLanglands.TorsorBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.BundleSections
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.NilpotentAtPoint
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.Genus
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.LineAndTorus
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.LongExactSequence
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve

/-!
# Tests for associated bundles with connection and their de Rham cohomology

Degree zero cohomology is the module of horizontal sections and negative degrees vanish; the other
degrees lie in the long exact sequence of the derivative.  On an affine curve degree one is the
cokernel of the derivative on global sections, and on a smooth projective curve degree two is dual
to the horizontal sections of the dual.  For the trivial representation degree one vanishes on the
affine line and is one-dimensional on the multiplicative group, and on a smooth projective curve of
genus `g` degree one has dimension `2 g` and degree two is one-dimensional.

The sections of the bundles of a torsor with a section are the functions with values in the
representation.  A fixed vector is a horizontal section of every connection, and the derivative
obeys the Leibniz rule.  On the multiplicative group the coordinate is not horizontal in the trivial
bundle, and a constant section of the bundle of the standard character is horizontal for the trivial
connection but not for its gauge transform.

For a commutative group zero is the only nilpotent section, while the trivial local system of `SL₂`
has a nonzero one and one that is not nilpotent.  Over an algebraically closed field of
characteristic zero the nilpotent sections are those that the Chevalley map sends to `0`, and on a
smooth projective curve it is enough to look at one point.
-/

noncomputable section

universe w w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
  MonObj Opposite ClassicalLanglands TensorProduct AlgebraicGeometry.Scheme.diagonalNeighbourhood

namespace AlgebraicGeometry.SchemeTorsor.AssociatedDeRhamSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
  (V : FDComod.{u, u} k H)

/-- The global sections of the bundle on the torsor. -/
abbrev Sections : ModuleCat.{u} A :=
  (globalSections A _).obj ((ConnectionAlongFst.scalars sA).obj (P.associatedBundle V))

/-- The function with values in the representation that underlies a global section. -/
def sectionValue (s : Sections (P := P) sA V) :
    totalSections (X ⊗ S).hom P.proj.left ⊤ ⊗[k] V :=
  (show equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj V ⊤ from s).1

/-- Functions on the torsor at infinitesimally near points, carried by the connection. -/
def nearFunctions : totalSections (X ⊗ S).hom P.proj.left ⊤ →ₐ[k]
    totalSections (firstOver X ⊗ S).hom (P.pullback (firstFst X ▷ S)).proj.left
      ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) :=
  overMap c.transport.hom.left
    (by simp only [Over.w]) le_top

/-- Functions on the torsor at the points themselves. -/
def hereFunctions : totalSections (X ⊗ S).hom P.proj.left ⊤ →ₐ[k]
    totalSections (firstOver X ⊗ S).hom (P.pullback (firstFst X ▷ S)).proj.left
      ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) :=
  overMap (MapOver.ofPullback P (firstFst X ▷ S)).hom.left
    (by simp only [Over.w]) le_top

variable (P) in
/-- The value of a section of the bundle on the neighbourhood. -/
def neighbourhoodValue
    (t : (globalSections A _).obj (ConnectionAlongFst.neighbourhoodSheaf P sA V)) :
    totalSections (firstOver X ⊗ S).hom (P.pullback (firstFst X ▷ S)).proj.left
      ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) ⊗[k] V :=
  (show equivariantSections _ (P.pullback (firstFst X ▷ S)).proj.left
      (P.pullback (firstFst X ▷ S)).schemeAct (P.pullback (firstFst X ▷ S)).schemeAct_proj V
      ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) from t).1

variable (P) in
/-- A one-form read on the neighbourhood. -/
def formValue (t : (globalSections A _).obj (ConnectionAlongFst.oneForms P sA V)) :
    totalSections (firstOver X ⊗ S).hom (P.pullback (firstFst X ▷ S)).proj.left
      ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) ⊗[k] V :=
  neighbourhoodValue P sA V (((globalSections A _).map
    (Limits.kernel.ι (ConnectionAlongFst.restrictDiagonal P sA V))).hom t)

variable (P) in
/-- A one-form is determined by its value on the neighbourhood. -/
theorem formValue_injective : Function.Injective (formValue P sA V) := by
  have : Limits.PreservesFiniteLimits (globalSections A (X ⊗ S).left.toTopCat) := by
    have : Limits.PreservesFiniteLimits
        (TopCat.Sheaf.forget (ModuleCat.{u} A) (X ⊗ S).left.toTopCat) :=
      inferInstanceAs (Limits.PreservesFiniteLimits (sheafToPresheaf _ _))
    have : Limits.PreservesFiniteLimits
        ((evaluation (Opens (X ⊗ S).left.toTopCat)ᵒᵖ (ModuleCat.{u} A)).obj (op ⊤)) :=
      ⟨fun J _ _ => inferInstance⟩
    exact Limits.comp_preservesFiniteLimits _ _
  have hmono : Mono ((globalSections A _).map
      (Limits.kernel.ι (ConnectionAlongFst.restrictDiagonal P sA V))) := inferInstance
  rw [ModuleCat.mono_iff_injective] at hmono
  exact fun t t' h => hmono (Subtype.ext h)

/-- The value of the derivative of a global section. -/
def derivativeValue (s : Sections (P := P) sA V) :=
  formValue P sA V (((globalSections A _).map (c.covariantDerivative sA V)).hom s)

/-- The derivative is the value at a near point carried by the connection minus the value at the
point. -/
theorem derivativeValue_eq (s : Sections (P := P) sA V) :
    derivativeValue c sA V s =
      (nearFunctions c).toLinearMap.rTensor V (sectionValue sA V s) -
        (hereFunctions (P := P)).toLinearMap.rTensor V (sectionValue sA V s) := by
  have e : (globalSections A _).map (c.covariantDerivative sA V) ≫
      (globalSections A _).map (Limits.kernel.ι (ConnectionAlongFst.restrictDiagonal P sA V)) =
        (globalSections A _).map (c.difference sA V) :=
    ((globalSections A _).map_comp _ _).symm.trans
      (congrArg (globalSections A _).map (Limits.kernel.lift_ι _ _ _))
  refine (congrArg (fun m => neighbourhoodValue P sA V (m.hom s)) e).trans ?_
  refine congrArg₂ (· - ·) ?_ rfl
  refine (LinearMap.rTensor_comp_apply V _ _ _).symm.trans ?_
  refine LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext fun a => ?_)) _
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, totalPullback, totalRes, nearFunctions]
  exact (overMap_comp _ _ _ _ _ _ a).trans (overMap_congr (Category.id_comp _) _ _ _ _ _)

/-- The derivative vanishes exactly when its value does. -/
theorem derivativeValue_eq_zero_iff (s : Sections (P := P) sA V) :
    ((globalSections A _).map (c.covariantDerivative sA V)).hom s = 0 ↔
      derivativeValue c sA V s = 0 := by
  have h0 : formValue P sA V 0 = 0 :=
    congrArg (neighbourhoodValue P sA V) (map_zero _)
  exact ⟨fun h => (congrArg (formValue P sA V) h).trans h0,
    fun h => formValue_injective P sA V (h.trans h0.symm)⟩

/-- A constant section is horizontal. -/
theorem derivativeValue_constant (s : Sections (P := P) sA V) (v : V)
    (hs : sectionValue sA V s = (1 : totalSections (X ⊗ S).hom P.proj.left ⊤) ⊗ₜ[k] v) :
    derivativeValue c sA V s = 0 := by
  rw [derivativeValue_eq, hs]
  simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, sub_self]

omit [IsSeparated X.hom] in
/-- The sections of the bundle can be multiplied by the functions on the base. -/
theorem exists_sections_smul (r : Γ((X ⊗ S).left, ⊤)) (s : Sections (P := P) sA V) :
    ∃ t : Sections (P := P) sA V, sectionValue sA V t =
      (show totalSections (X ⊗ S).hom P.proj.left ⊤ from (P.proj.left.app ⊤).hom r) •
        sectionValue sA V s :=
  ⟨(r • (show equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj V ⊤ from s) :
    equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj V ⊤), rfl⟩

omit [IsSeparated X.hom] in
/-- A map of algebras, applied to the coefficients of vectors, is semilinear. -/
theorem rTensor_smul {R T M : Type u} [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
    [AddCommGroup M] [Module k M] (φ : R →ₐ[k] T) (r : R) (x : R ⊗[k] M) :
    φ.toLinearMap.rTensor M (r • x) = φ r • φ.toLinearMap.rTensor M x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]

/-- The Leibniz rule: the derivative of a product with a function is the function at the near
point times the derivative plus the change of the function times the section. -/
theorem derivativeValue_smul (r : totalSections (X ⊗ S).hom P.proj.left ⊤)
    (s t : Sections (P := P) sA V) (h : sectionValue sA V t = r • sectionValue sA V s) :
    derivativeValue c sA V t = nearFunctions c r • derivativeValue c sA V s +
      (nearFunctions c r - hereFunctions r) •
        (hereFunctions (P := P)).toLinearMap.rTensor V (sectionValue sA V s) := by
  have e : ∀ (a b : totalSections (firstOver X ⊗ S).hom (P.pullback (firstFst X ▷ S)).proj.left
      ((firstFst X ▷ S).left ⁻¹ᵁ ⊤))
      (x y : totalSections (firstOver X ⊗ S).hom (P.pullback (firstFst X ▷ S)).proj.left
        ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) ⊗[k] V), a • x - b • y = a • (x - y) + (a - b) • y :=
    fun a b x y => (sub_add_sub_cancel (a • x) (a • y) (b • y)).symm.trans
      (congrArg₂ (· + ·) (smul_sub a x y).symm (sub_smul a b y).symm)
  refine (derivativeValue_eq c sA V t).trans ((congrArg₂ (· - ·) ?_ ?_).trans ((e _ _ _ _).trans
    (congrArg (nearFunctions c r • · + _) (derivativeValue_eq c sA V s).symm)))
  · exact (congrArg _ h).trans (rTensor_smul (nearFunctions c) r _)
  · exact (congrArg _ h).trans (rTensor_smul (hereFunctions (P := P)) r _)

end AlgebraicGeometry.SchemeTorsor.AssociatedDeRhamSanity

namespace ClassicalLanglands.AssociatedDeRhamSanity

section Functions

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [Algebra k H] [CommRing H']
  [Algebra k H'] {Z Z' : Scheme.{u}} {z : Z ⟶ Spec (.of k)} {z' : Z' ⟶ Spec (.of k)}

/-- The functions on an open given by a map to an affine scheme over the field. -/
def affineFn (u : Z ⟶ Spec (CommRingCat.of H))
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = z) (W : Z.Opens) :
    H →ₐ[k] overSections z W :=
  (overMap u hu le_top).comp (toSpecSections H)

theorem affineFn_congr {u v : Z ⟶ Spec (CommRingCat.of H)} (e : u = v)
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = z)
    (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = z) (W : Z.Opens) (a : H) :
    affineFn u hu W a = affineFn v hv W a := by
  subst e
  rfl

theorem overMap_affineFn (g : Z' ⟶ Z) (hg : g ≫ z = z') (u : Z ⟶ Spec (CommRingCat.of H))
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = z) {W : Z.Opens} {W' : Z'.Opens}
    (e : W' ≤ g ⁻¹ᵁ W) (a : H) :
    overMap g hg e (affineFn u hu W a) =
      affineFn (g ≫ u) (by rw [Category.assoc, hu, hg]) W' a :=
  overMap_comp u hu g hg le_top e (toSpecSections H a)

theorem specMap_comp_structure (ψ : H →ₐ[k] H') :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) =
      Spec.map (CommRingCat.ofHom (algebraMap k H')) :=
  (Spec.map_comp _ _).symm.trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) ψ.comp_algebraMap)

theorem affineFn_specMap (ψ : H →ₐ[k] H') (u : Z ⟶ Spec (CommRingCat.of H'))
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k H')) = z) (W : Z.Opens) (a : H) :
    affineFn u hu W (ψ a) = affineFn (u ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom))
      (by rw [Category.assoc, specMap_comp_structure, hu])
      W a := by
  refine Eq.trans ?_ (overMap_affineFn u hu (Spec.map (CommRingCat.ofHom ψ.toRingHom))
    (specMap_comp_structure ψ) (W := ⊤) le_top a)
  change overMap u hu le_top (toSpecSections H' (ψ a)) = _
  congr 1
  change (Scheme.ΓSpecIso (.of H')).inv.hom (ψ a) =
    ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).appLE ⊤ ⊤ le_top).hom
      ((Scheme.ΓSpecIso (.of H)).inv.hom a)
  rw [show (Spec.map (CommRingCat.ofHom ψ.toRingHom)).appLE ⊤ ⊤ le_top =
    (Spec.map (CommRingCat.ofHom ψ.toRingHom)).appTop by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl]
  exact congrArg (fun φ => φ.hom a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ.toRingHom))

/-- A map to an affine scheme is determined by the functions that it gives. -/
theorem eq_of_affineFn {u v : Z ⟶ Spec (CommRingCat.of H)}
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = z)
    (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = z)
    (h : affineFn u hu ⊤ = affineFn v hv ⊤) : u = v := by
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of H)).inv).2 x
  have h' := DFunLike.congr_fun h a
  simp only [affineFn, AlgHom.comp_apply] at h'
  rw [Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
  exact h'

end Functions

section Products

variable {B : Scheme.{u}} {T X' G : Over B}

theorem lift_left_fst (a : T ⟶ X') (b : T ⟶ G) :
    (lift a b).left ≫ Limits.pullback.fst X'.hom G.hom = a.left :=
  congrArg (fun m => m.left) (lift_fst a b)

theorem lift_left_snd (a : T ⟶ X') (b : T ⟶ G) :
    (lift a b).left ≫ Limits.pullback.snd X'.hom G.hom = b.left :=
  congrArg (fun m => m.left) (lift_snd a b)

theorem congrHom_hom_fst {U V W : Scheme.{u}} {f f' : U ⟶ W} {g : V ⟶ W} (h : f = f') :
    (Limits.pullback.congrHom h (rfl : g = g)).hom ≫ Limits.pullback.fst f' g =
      Limits.pullback.fst f g := by
  subst h
  simp

theorem congrHom_hom_snd {U V W : Scheme.{u}} {f f' : U ⟶ W} {g : V ⟶ W} (h : f = f') :
    (Limits.pullback.congrHom h (rfl : g = g)).hom ≫ Limits.pullback.snd f' g =
      Limits.pullback.snd f g := by
  subst h
  simp

end Products

section TrivialTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

instance flat_groupSpec :
    Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom := by
  change Flat (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

instance locallyOfFinitePresentation_groupSpec : LocallyOfFinitePresentation
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom := by
  change LocallyOfFinitePresentation (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.2
    (Algebra.FinitePresentation.of_finiteType.1 inferInstance)

/-- The trivial torsor under `Spec H`. -/
abbrev trivialTorsor (Y : Over (Spec (CommRingCat.of k))) :
    SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y :=
  SchemeTorsor.trivial _ Y

/-- The functions on a torsor given by a map of its total space to an affine scheme. -/
def torsorFn {H' : Type u} [CommRing H'] [Algebra k H'] {Y : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
    (u : P.tot ⟶ (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
    (W : Y.left.Opens := ⊤) : H' →ₐ[k] totalSections Y.hom P.proj.left W :=
  affineFn u.left ((Over.w u).trans (Over.w P.proj).symm) _

/-- The projection of the trivial torsor to the group. -/
def groupCoord (Y : Over (Spec (CommRingCat.of k))) :
    (trivialTorsor (H := H) Y).tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  snd Y _

/-- The functions on the trivial torsor that come from the group. -/
abbrev groupFn (Y : Over (Spec (CommRingCat.of k))) :
    H →ₐ[k] totalSections Y.hom (trivialTorsor (H := H) Y).proj.left ⊤ :=
  torsorFn _ (groupCoord Y)

variable (Y : Over (Spec (CommRingCat.of k)))

theorem groupCoord_str : (groupCoord (H := H) Y).left ≫ AssociatedBundleSanity.groupStr k H =
    (trivialTorsor (H := H) Y).proj.left ≫ Y.hom :=
  (Over.w (groupCoord Y)).trans (Over.w (trivialTorsor (H := H) Y).proj).symm

/-- A pair of a point of the trivial torsor and a point of the group, as a pair of group points. -/
def pairToSquare : Limits.pullback ((trivialTorsor (H := H) Y).proj.left ≫ Y.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶
      Limits.pullback (AssociatedBundleSanity.groupStr k H) (AssociatedBundleSanity.groupStr k H) :=
  Limits.pullback.lift (Limits.pullback.fst _ _ ≫ (groupCoord (H := H) Y).left)
    (Limits.pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (groupCoord_str Y)).trans
      Limits.pullback.condition))

/-- The pair of points, as a map to the spectrum of `H ⊗ H`. -/
def pairMap : Limits.pullback ((trivialTorsor (H := H) Y).proj.left ≫ Y.hom)
    (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ Spec (CommRingCat.of (H ⊗[k] H)) :=
  pairToSquare Y ≫ (pullbackSpecIso k H H).hom

theorem pairMap_fst : pairMap (H := H) Y ≫ Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)).toRingHom) =
      Limits.pullback.fst _ _ ≫ (groupCoord (H := H) Y).left := by
  rw [pairMap, Category.assoc]
  refine (congrArg (_ ≫ ·) ?_).trans (Limits.pullback.lift_fst _ _ _)
  exact pullbackSpecIso_hom_fst k H H

theorem pairMap_snd : pairMap (H := H) Y ≫ Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)).toRingHom) =
      Limits.pullback.snd _ _ := by
  rw [pairMap, Category.assoc]
  refine (congrArg (_ ≫ ·) ?_).trans (Limits.pullback.lift_snd _ _ _)
  exact pullbackSpecIso_hom_snd k H H

theorem pairMap_mul : pairMap (H := H) Y ≫ Spec.map (CommRingCat.ofHom
    (Bialgebra.comulAlgHom k H).toRingHom) =
      (trivialTorsor (H := H) Y).schemeAct ≫ (groupCoord (H := H) Y).left := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  have hact : (trivialTorsor (H := H) Y).act ≫ groupCoord Y =
      ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G : (Y ⊗ G) ⊗ G ⟶ G) :=
    lift_snd _ _
  have hl : (trivialTorsor (H := H) Y).act.left ≫ (groupCoord (H := H) Y).left =
      (lift (fst (Y ⊗ G) G ≫ snd Y G) (snd (Y ⊗ G) G)).left ≫
        ((pullbackSpecIso k H H).hom ≫
          Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k H).toRingHom)) :=
    (congrArg (fun m => m.left) hact).trans rfl
  rw [SchemeTorsor.schemeAct]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hl)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [pairMap, Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [pairToSquare]
  apply Limits.pullback.hom_ext
  · refine (Limits.pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (lift_left_fst (fst (Y ⊗ G) G ≫ snd Y G) (snd (Y ⊗ G) G)))).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (rfl : (fst (Y ⊗ G) G ≫ snd Y G).left = (fst (Y ⊗ G) G).left ≫ (snd Y G).left)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ (snd Y G).left) (congrHom_hom_fst (Over.w (fst Y G))).symm
  · refine (Limits.pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (lift_left_snd (fst (Y ⊗ G) G ≫ snd Y G) (snd (Y ⊗ G) G)))).symm
    exact (congrHom_hom_snd (Over.w (fst Y G))).symm

/-- The functions on pairs of a point of the trivial torsor and a point of the group. -/
def pairFn : H ⊗[k] H →ₐ[k] productSections (H := H) Y.hom (trivialTorsor (H := H) Y).proj.left ⊤ :=
  affineFn (pairMap Y) (by
    have h := pairMap_snd (H := H) Y
    have e : (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)).toRingHom.comp
        (algebraMap k H) = algebraMap k (H ⊗[k] H) :=
      Algebra.TensorProduct.includeRight.comp_algebraMap
    rw [← e, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc, h]
    exact Limits.pullback.condition.symm) _

theorem pairFn_left (a : H) : pairFn Y (a ⊗ₜ[k] (1 : H)) =
    projMap Y.hom (trivialTorsor (H := H) Y).proj.left ⊤ (groupFn Y a) := by
  refine (affineFn_specMap (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H))
    (pairMap Y) _ _ a).trans ?_
  exact (affineFn_congr (pairMap_fst Y) _ _ _ a).trans
    (overMap_affineFn (Limits.pullback.fst _ _) _ (groupCoord (H := H) Y).left _ _ a).symm

theorem pairFn_right (a : H) : pairFn Y ((1 : H) ⊗ₜ[k] a) =
    groupMap Y.hom (trivialTorsor (H := H) Y).proj.left ⊤ a := by
  refine (affineFn_specMap (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H))
    (pairMap Y) _ _ a).trans ?_
  rw [groupMap]
  exact affineFn_congr (pairMap_snd Y) _ _ _ a

theorem pairFn_comul (a : H) : pairFn Y (Coalgebra.comul (R := k) a) =
    actMap Y.hom (trivialTorsor (H := H) Y).proj.left (trivialTorsor (H := H) Y).schemeAct
      (trivialTorsor (H := H) Y).schemeAct_proj ⊤ (groupFn Y a) := by
  refine (affineFn_specMap (Bialgebra.comulAlgHom k H) (pairMap Y) _ _ a).trans ?_
  exact (affineFn_congr (pairMap_mul Y) _ _ _ a).trans
    (overMap_affineFn (trivialTorsor (H := H) Y).schemeAct _ (groupCoord (H := H) Y).left _ _
      a).symm

/-- A family of functions on the group that obeys the rule of the representation gives a section
of the bundle on the trivial torsor. -/
theorem sum_mem {d : ℕ} (V : FDComod.{u, u} k H) (b : Module.Basis (Fin d) k V) (a : Fin d → H)
    (h : ∀ l, a l ⊗ₜ[k] (1 : H) =
      ∑ j, Coalgebra.comul (R := k) (a j) * (1 ⊗ₜ[k] FDComod.coeff V b l j)) :
    ∑ l, groupFn Y (a l) ⊗ₜ b l ∈ equivariantSections Y.hom (trivialTorsor (H := H) Y).proj.left
      (trivialTorsor (H := H) Y).schemeAct (trivialTorsor (H := H) Y).schemeAct_proj V ⊤ := by
  change constTwist _ _ V ⊤ _ = actTwist _ _ _ _ V ⊤ _
  have e : ∀ j, evalCoact Y.hom (trivialTorsor (H := H) Y).proj.left V ⊤ (b j) =
      ∑ l, groupMap _ _ ⊤ (FDComod.coeff V b l j) ⊗ₜ b l := fun j => by
    simp [evalCoact, FDComod.coact_basis V b j]
  simp only [constTwist, map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, actTwist_tmul,
    e, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.sum_tmul]
  congr 1
  rw [← pairFn_left, h l, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, pairFn_comul, pairFn_right]

omit [Algebra.FiniteType k H] in
/-- A function of the base is a section of the bundle of the trivial representation. -/
theorem baseFn_mem {H' : Type u} [CommRing H'] [Algebra k H']
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
    (u : Y ⟶ (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (a : H') :
    torsorFn P (P.proj ≫ u) ⊤ a ⊗ₜ SchemeTorsorBundleTests.unitVector ∈
      equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
        (FDComod.unitObj k H) ⊤ := by
  change constTwist Y.hom P.proj.left _ ⊤ _ = actTwist Y.hom P.proj.left _ _ _ ⊤ _
  have he : evalCoact (H := H) Y.hom P.proj.left (FDComod.unitObj k H) ⊤
      SchemeTorsorBundleTests.unitVector = 1 ⊗ₜ[k] SchemeTorsorBundleTests.unitVector := by
    simp [evalCoact, SchemeTorsorBundleTests.unitVector]
  rw [actTwist_tmul, he, TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one, constTwist,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
  congr 1
  have hact : Limits.pullback.fst _ _ ≫ (P.proj ≫ u).left = P.schemeAct ≫ (P.proj ≫ u).left :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u.left) P.schemeAct_proj.symm).trans (Category.assoc _ _ _))
  exact (overMap_affineFn _ _ (P.proj ≫ u).left _ _ a).trans
    ((affineFn_congr hact _ _ _ a).trans
      (overMap_affineFn P.schemeAct _ (P.proj ≫ u).left _ _ a).symm)

/-- A function on the group times a vector on a line of a character is a section when it obeys
the rule of the character. -/
theorem tmul_mem (V : FDComod.{u, u} k H) (v : V) (h a : H) (hv : V.coact v = v ⊗ₜ[k] h)
    (e : a ⊗ₜ[k] (1 : H) = Coalgebra.comul (R := k) a * (1 ⊗ₜ[k] h)) :
    groupFn Y a ⊗ₜ v ∈ equivariantSections Y.hom (trivialTorsor (H := H) Y).proj.left
      (trivialTorsor (H := H) Y).schemeAct (trivialTorsor (H := H) Y).schemeAct_proj V ⊤ := by
  change constTwist _ _ V ⊤ _ = actTwist _ _ _ _ V ⊤ _
  have he : evalCoact Y.hom (trivialTorsor (H := H) Y).proj.left V ⊤ v =
      groupMap _ _ ⊤ h ⊗ₜ v := by
    simp [evalCoact, hv]
  rw [actTwist_tmul, he, TensorProduct.smul_tmul', smul_eq_mul, constTwist,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
  congr 1
  rw [← pairFn_left, e, map_mul, pairFn_comul, pairFn_right]

/-- A point of the base makes the functions from the group injective. -/
theorem groupFn_injective (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y) :
    Function.Injective (groupFn (H := H) Y) := by
  intro a b hab
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  let m : G ⟶ (trivialTorsor (H := H) Y).tot := CartesianMonoidalCategory.lift (toUnit G ≫ y) (𝟙 G)
  have hm : m.left ≫ (groupCoord (H := H) Y).left = 𝟙 (Spec (CommRingCat.of H)) :=
    congrArg (fun t => t.left) (lift_snd (toUnit G ≫ y) (𝟙 G))
  have key : ∀ c : H, overMap m.left (by rw [Over.w (trivialTorsor (H := H) Y).proj, Over.w m])
      (W := (trivialTorsor (H := H) Y).proj.left ⁻¹ᵁ ⊤) (W' := ⊤) le_top (groupFn Y c) =
        affineFn (z := G.hom) (𝟙 _) (Category.id_comp _) ⊤ c := fun c =>
    (overMap_affineFn m.left _ (groupCoord (H := H) Y).left _ _ c).trans
      (affineFn_congr hm _ _ _ c)
  have h2 := (key a).symm.trans ((congrArg _ hab).trans (key b))
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of H)).inv).1
    ((overMap_id (toSpecSections H a)).symm.trans (h2.trans (overMap_id (toSpecSections H b))))

/-- The orbit of a vector is a section of the bundle on the trivial torsor. -/
theorem orbit_mem {d : ℕ} (V : FDComod.{u, u} k H) (b : Module.Basis (Fin d) k V) (v : Fin d → k) :
    ∑ l, groupFn Y (∑ j, v j • HopfAlgebra.antipode k (FDComod.coeff V b l j)) ⊗ₜ b l ∈
      equivariantSections Y.hom (trivialTorsor (H := H) Y).proj.left
        (trivialTorsor (H := H) Y).schemeAct (trivialTorsor (H := H) Y).schemeAct_proj V ⊤ := by
  obtain ⟨s, hs⟩ := (AssociatedBundleSanity.associatedBundle_fibre V b _).2 ⟨v, fun l => rfl⟩
  exact sum_mem Y V b _ ((AssociatedBundleSanity.sum_mem_iff V b _).1
    ((congrArg (· ∈ AssociatedBundleSanity.pointSections k H V) hs).mp s.2))


end TrivialTorsor

end ClassicalLanglands.AssociatedDeRhamSanity

namespace ClassicalLanglands.AssociatedDeRhamSanity

/-- In degree zero the hypercohomology of a map of sheaves in degrees zero and one is the kernel
on global sections. -/
theorem hypercohomology_zero_double (R : Type u) [CommRing R] (T : TopCat.{u})
    {F F' : TopCat.Sheaf (ModuleCat.{u} R) T} (φ : F ⟶ F')
    (h : CochainComplex.plus _ (HomologicalComplex.double φ
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl))) :
    Nonempty ((hypercohomology R T 0).obj ⟨_, h⟩ ≅
      ModuleCat.of R (LinearMap.ker ((globalSections R T).map φ).hom)) := by
  let hr : (ComplexShape.up ℤ).Rel 0 1 := rfl
  let K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) T) := ⟨_, h⟩
  have : K.obj.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2
    fun j hj => HomologicalComplex.isZero_double_X _ hr _ (by omega) (by omega)
  obtain ⟨e⟩ := AffineDModule.hypercohomology_zero_of_complex K
  let Γ := globalSections R T
  let i₀ := Γ.mapIso (HomologicalComplex.doubleXIso₀ φ hr)
  let i₁ := Γ.mapIso (HomologicalComplex.doubleXIso₁ φ hr (by omega))
  have hd : Γ.map ((HomologicalComplex.double φ hr).d 0 1) ≫ i₁.hom = i₀.hom ≫ Γ.map φ := by
    simp only [i₀, i₁, Functor.mapIso_hom, ← Functor.map_comp]
    rw [HomologicalComplex.double_d _ hr (by omega)]
    simp
  exact ⟨e ≪≫ (ModuleCat.kernelIsoKer _).symm ≪≫
    Limits.kernel.mapIso (Γ.map ((HomologicalComplex.double φ hr).d 0 1)) (Γ.map φ) i₀ i₁ hd ≪≫
      ModuleCat.kernelIsoKer _⟩

/-- A sheaf as a complex in degree zero. -/
private def sheafInDegreeZero (R : Type u) [CommRing R] (T : TopCat.{u}) :
    TopCat.Sheaf (ModuleCat.{u} R) T ⥤ CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) T) :=
  ObjectProperty.lift _ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0) fun _ =>
    ⟨0, (CochainComplex.isStrictlyGE_iff _ _).2 fun j hj =>
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩

open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.AssociatedDeRhamSanity
open LocalSystemCohomology (formSections sectionDerivative)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H)

/-- A section is horizontal when its derivative vanishes on the neighbourhood. -/
theorem mem_horizontalSections_iff
    (s : A.bundleSections V) :
    s ∈ A.horizontalSections V ↔
      derivativeValue A.connection (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V s = 0 :=
  LinearMap.mem_ker.trans (derivativeValue_eq_zero_iff A.connection _ V s)

/-- Below degree zero the de Rham cohomology vanishes. -/
theorem isZero_deRhamCohomology (i : ℤ) (hi : i < 0) :
    Limits.IsZero (A.deRhamCohomology V i) := by
  have : (A.deRhamComplex V).obj.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2
    fun j hj => HomologicalComplex.isZero_double_X _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl) _
      (by omega) (by omega)
  exact isZero_hypercohomology _ _ _ 0 i hi

/-- In degree zero the de Rham cohomology is the module of horizontal sections. -/
theorem deRhamCohomology_zero :
    Nonempty (A.deRhamCohomology V 0 ≅
      ModuleCat.of A.toBunPoint.algebra (A.horizontalSections V)) :=
  hypercohomology_zero_double A.toBunPoint.algebra A.space (A.covariantDerivative V) _

/-- The derivative on cohomology, `Hⁿ(E) → Hⁿ(Ω ⊗ E)` for the bundle `E`. -/
def cohomologyDerivative (n : ℤ) :=
  (hypercohomology A.toBunPoint.algebra A.space n).map
    ((sheafInDegreeZero A.toBunPoint.algebra A.space).map (A.covariantDerivative V))

/-- A module `N` fits into an exact sequence `B → C → N → B' → C'` with the given ends. -/
def FitsBetween {R : Type u} [CommRing R] {B C B' C' : ModuleCat.{u} R} (f : B ⟶ C) (f' : B' ⟶ C')
    (N : ModuleCat.{u} R) : Prop :=
  ∃ (α : C ⟶ N) (β : N ⟶ B'), Function.Exact f α ∧ Function.Exact α β ∧ Function.Exact β f'

/-- The de Rham cohomology lies in the long exact sequence
`Hⁿ(E) → Hⁿ(Ω ⊗ E) → Hⁿ⁺¹_dR → Hⁿ⁺¹(E) → Hⁿ⁺¹(Ω ⊗ E)` of the derivative. -/
theorem deRhamCohomology_fitsBetween (n : ℤ) :
    FitsBetween (cohomologyDerivative A V n) (cohomologyDerivative A V (n + 1))
      (A.deRhamCohomology V (n + 1)) :=
  LocalSystemCohomology.exists_exact_deRhamCohomology A V n

/-- On an affine curve, for a point over a field, the cohomology in degree one is the module of
one-forms with values in the bundle modulo the derivatives of its sections. -/
theorem deRhamCohomology_one_affine [IsAffine X.left] (hA : IsField A.toBunPoint.algebra) :
    Nonempty (A.deRhamCohomology V 1 ≃ₗ[A.toBunPoint.algebra]
      formSections A V ⧸ LinearMap.range (sectionDerivative A V)) :=
  LocalSystemCohomology.nonempty_deRhamCohomology_one_equiv A hA V

/-- On an affine curve there is no cohomology above degree one. -/
theorem subsingleton_deRhamCohomology_affine [IsAffine X.left]
    (hA : IsField A.toBunPoint.algebra) (n : ℤ) (hn : 1 < n) :
    Subsingleton (A.deRhamCohomology V n) :=
  LocalSystemCohomology.subsingleton_deRhamCohomology A hA V (.inr hn)

/-- For the trivial representation and the curve `Spec C` the cohomology in degree one is that of
`C → Ω¹` over `k`, extended to the field of the point. -/
theorem deRhamCohomology_one_spec {C : Type u} [CommRing C] [Algebra k C]
    [SmoothOfRelativeDimension 1 ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k))).hom]
    (A : LocalSystemPoint ((Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k)))
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Nonempty (A.deRhamCohomology (FDComod.unitObj k H) 1 ≃ₗ[A.toBunPoint.algebra]
      A.toBunPoint.algebra ⊗[k]
        (Ω[C⁄k] ⧸ LinearMap.range (KaehlerDifferential.D k C).toLinearMap)) :=
  LocalSystemCohomology.nonempty_deRhamCohomology_one_equiv_modExact A hA

/-- In characteristic zero the affine line has no cohomology in degree one. -/
theorem subsingleton_deRhamCohomology_affineLine [CharZero k]
    (A : LocalSystemPoint
      ((Spec (CommRingCat.of (Polynomial k))).asOver (Spec (CommRingCat.of k)))
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Subsingleton (A.deRhamCohomology (FDComod.unitObj k H) 1) :=
  LocalSystemCohomology.subsingleton_deRhamCohomology_affineLine A hA

/-- In characteristic zero the cohomology of the multiplicative group in degree one is
one-dimensional. -/
theorem deRhamCohomology_one_multiplicativeGroup [CharZero k]
    (A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial k))).asOver (Spec (CommRingCat.of k)))
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Nonempty (A.deRhamCohomology (FDComod.unitObj k H) 1 ≃ₗ[A.toBunPoint.algebra]
      A.toBunPoint.algebra) :=
  LocalSystemCohomology.nonempty_deRhamCohomology_multiplicativeGroup_equiv A hA

/-- On a smooth projective curve the cohomology of the trivial representation in degree one has
twice the dimension of `H¹(X, O)`, the genus. -/
theorem finrank_deRhamCohomology_one_projective [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    [HasDerivedCategory.{w} X.left.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Module.finrank A.toBunPoint.algebra (A.deRhamCohomology (FDComod.unitObj k H) 1) =
      2 * Module.finrank k (Scheme.Modules.cohomologyModule X.hom
        (SheafOfModules.unit X.left.ringCatSheaf) 1) :=
  LocalSystemCohomology.finrank_deRhamCohomology_one A hA

/-- On a smooth projective curve the cohomology of the trivial representation in degree two is
one-dimensional. -/
theorem deRhamCohomology_two_projective [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Nonempty (A.deRhamCohomology (FDComod.unitObj k H) 2 ≃ₗ[A.toBunPoint.algebra]
      A.toBunPoint.algebra) :=
  LocalSystemCohomology.nonempty_deRhamCohomology_two_equiv A hA

/-- On a smooth projective curve, for a point over a field, the horizontal sections of the dual
bundle are dual to the de Rham cohomology in degree two. -/
theorem horizontalSections_dual_equiv [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) (V : FDComod.{u, u} k H) :
    Nonempty (A.horizontalSections V.dual ≃ₗ[A.toBunPoint.algebra]
      Module.Dual A.toBunPoint.algebra (A.deRhamCohomology V 2)) :=
  A.nonempty_horizontalSections_equiv_dual V.dualEvalPairing hA V.pairTensor_dual
    V.bijective_dualEvalPairing

/-- A vector fixed by the group gives a horizontal section of every connection. -/
theorem exists_horizontal_constant (v : V) (hv : V.coact v = v ⊗ₜ[k] (1 : H)) :
    ∃ s : A.horizontalSections V, sectionValue (P := A.toBunPoint.torsor)
      (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V s.1 = 1 ⊗ₜ[k] v :=
  ⟨⟨(⟨_, one_tmul_mem_equivariantSections _ A.toBunPoint.torsor.proj.left
      A.toBunPoint.torsor.schemeAct A.toBunPoint.torsor.schemeAct_proj V hv ⊤⟩ :
        equivariantSections _ A.toBunPoint.torsor.proj.left A.toBunPoint.torsor.schemeAct
          A.toBunPoint.torsor.schemeAct_proj V ⊤),
    (mem_horizontalSections_iff A V _).2 (derivativeValue_constant _ _ V _ v rfl)⟩, rfl⟩

variable {A} in
/-- For a torsor with a section `σ` the sections of a bundle are the functions on `X_R` with values
in the representation, by `s ↦ s ∘ σ`, linearly over `R`. -/
theorem exists_bundleSections_equiv {σ : A.base ⟶ A.toBunPoint.torsor.tot}
    (hσ : σ ≫ A.toBunPoint.torsor.proj = 𝟙 A.base) :
    ∃ e : A.bundleSections V ≃+ overSections A.base.hom ⊤ ⊗[k] V,
      (∀ s, e s = (alongSection hσ ⊤).toLinearMap.rTensor V (sectionValue
        (P := A.toBunPoint.torsor) (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V s)) ∧
      ∀ r s, e (r • s) = A.baseScalars r • e s :=
  LocalSystemPoint.exists_bundleSections_equiv V hσ

section Along

variable {A} {σ : A.base ⟶ A.toBunPoint.torsor.tot}
  (hσ : σ ≫ A.toBunPoint.torsor.proj = 𝟙 A.base)

/-- The section `s` of a bundle along a section `σ` of the torsor, `s ∘ σ`: a function on `X_R` with
values in the representation. -/
def along (s : A.bundleSections V) : overSections A.base.hom ⊤ ⊗[k] V :=
  (alongSection hσ ⊤).toLinearMap.rTensor V (sectionValue (P := A.toBunPoint.torsor)
    (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V s)

/-- For a torsor with a section the sections of a bundle are the functions on `X_R` with values in
the representation. -/
theorem bijective_along : Function.Bijective (along V hσ) := by
  obtain ⟨e, he, -⟩ := LocalSystemPoint.exists_bundleSections_equiv V hσ
  exact (funext he : ⇑e = along V hσ) ▸ e.bijective

/-- The scalars of `R` act on the sections as functions on `X_R`. -/
theorem along_smul (r : A.toBunPoint.algebra) (s : A.bundleSections V) :
    along V hσ (r • s) = A.baseScalars r • along V hσ s := by
  obtain ⟨e, he, h⟩ := LocalSystemPoint.exists_bundleSections_equiv V hσ
  exact (he _).symm.trans ((h r s).trans (congrArg _ (he s)))

end Along

variable [Algebra.FiniteType k H]

variable (k H) in
/-- A polynomial on the dual of the Lie algebra is invariant if the group scheme fixes it. -/
def IsInvariantPolynomial (f : SymmetricAlgebra k (HopfAlgebra.PointDerivation k H)) : Prop :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι k (HopfAlgebra.PointDerivation k H)).rTensor H ∘ₗ
    (HopfAlgebra.adjointComodule k H).coact) f = f ⊗ₜ[k] (1 : H)

/-- The value of a polynomial at a section of the coadjoint bundle. -/
def polynomialValue (s : A.bundleSections (HopfAlgebra.coadjointComodule k H))
    (f : SymmetricAlgebra k (HopfAlgebra.PointDerivation k H)) :=
  SymmetricAlgebra.lift (HopfAlgebra.coadjointValue (sectionValue (P := A.toBunPoint.torsor)
    (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) (HopfAlgebra.coadjointComodule k H) s)) f

/-- The value of a polynomial at the zero section is its constant term. -/
theorem polynomialValue_zero (f : SymmetricAlgebra k (HopfAlgebra.PointDerivation k H)) :
    polynomialValue A 0 f = algebraMap k _ (SymmetricAlgebra.algebraMapInv f) := by
  refine DFunLike.congr_fun (f := SymmetricAlgebra.lift _)
    (g := (Algebra.ofId k _).comp SymmetricAlgebra.algebraMapInv)
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => ?_)) f
  have h : HopfAlgebra.coadjointValue (sectionValue (P := A.toBunPoint.torsor)
      (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) (HopfAlgebra.coadjointComodule k H) 0) = 0 :=
    HopfAlgebra.CoadjointComoduleSanity.coadjointValue_zero
  exact ((SymmetricAlgebra.lift_ι_apply _ ξ).trans (LinearMap.congr_fun h ξ)).trans
    ((congrArg (algebraMap k _) (SymmetricAlgebra.algebraMapInv_ι ξ)).trans (map_zero _)).symm

/-- A section is nilpotent exactly when the Chevalley map sends it to `0`: every invariant polynomial
takes at it the same value as at the zero section. -/
theorem isNilpotentSection_iff_chevalley
    (s : A.horizontalSections (HopfAlgebra.coadjointComodule k H)) :
    A.IsNilpotentSection s ↔
      ∀ f, IsInvariantPolynomial k H f → polynomialValue A s.1 f = polynomialValue A 0 f := by
  simp only [polynomialValue_zero]
  exact HopfAlgebra.CoadjointComoduleSanity.isNilpotentCoadjoint_iff_chevalley _

/-- The same with the invariance and the values written out. -/
theorem isNilpotentSection_iff_forall_invariant
    (s : A.horizontalSections (HopfAlgebra.coadjointComodule k H)) :
    A.IsNilpotentSection s ↔ ∀ f : SymmetricAlgebra k (HopfAlgebra.PointDerivation k H),
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι k (HopfAlgebra.PointDerivation k H)).rTensor H ∘ₗ
        (HopfAlgebra.adjointComodule k H).coact) f = f ⊗ₜ[k] (1 : H) →
          SymmetricAlgebra.lift (HopfAlgebra.coadjointValue (sectionValue
            (P := A.toBunPoint.torsor) (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)
              (HopfAlgebra.coadjointComodule k H) s.1)) f =
            algebraMap k _ (SymmetricAlgebra.algebraMapInv f) :=
  HopfAlgebra.CoadjointComoduleSanity.isNilpotentCoadjoint_iff_chevalley _

/-- On a smooth projective curve a section is nilpotent exactly when its value at one point is. -/
theorem isNilpotentSection_iff_at_point [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (s : A.horizontalSections (HopfAlgebra.coadjointComodule k H)) :
    A.IsNilpotentSection s ↔ HopfAlgebra.IsNilpotentCoadjoint (A.valueAt x s.1).1 :=
  A.isNilpotentSection_iff_at_point x s

/-- The zero section is nilpotent. -/
theorem isNilpotentSection_zero :
    A.IsNilpotentSection (0 : A.horizontalSections (HopfAlgebra.coadjointComodule k H)) :=
  HopfAlgebra.CoadjointComoduleSanity.isNilpotentCoadjoint_zero

/-- For a commutative group the only nilpotent section is zero. -/
theorem isNilpotentSection_cocommutative_iff [Coalgebra.IsCocomm k H]
    (s : A.horizontalSections (HopfAlgebra.coadjointComodule k H)) :
    A.IsNilpotentSection s ↔ s = 0 :=
  (HopfAlgebra.CoadjointComoduleSanity.isNilpotentCoadjoint_cocommutative_iff _).trans
    ⟨fun h => Subtype.ext (Subtype.ext h), fun h => h ▸ rfl⟩

section TrivialTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

section Connections

open SchemeTorsor.ConnectionSanity (incl translateMap translateMap_comp translateMap_one incl_fst)

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  (g : firstOver X ⊗ S ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
  (hg : firstDiag X ▷ S ≫ g = 1)

/-- The connection of a map to the group, on the trivial torsor. -/
abbrev trivialConnection : (trivialTorsor (H := H) (X ⊗ S)).ConnectionAlongFst :=
  ConnectionFamilySanity.ofFamilyMap g hg

omit [IsSeparated X.hom] in
set_option backward.isDefEq.respectTransparency false in
theorem incl_inclIso_inv {N Y : Over (Spec (CommRingCat.of k))} (p₂ p₁ : N ⟶ Y)
    (t : N ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :
    (incl (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) p₁).hom.hom ≫
        (ConnectionFamilySanity.inclIso p₂ p₁ t).inv.hom ≫
          (trivialTorsor (H := H) Y).pullbackFst p₂ =
      translateMap t⁻¹ ≫ lift (fst _ _ ≫ p₂) (snd _ _) := by
  have h := ConnectionFamilySanity.incl_inclIso
    (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) p₂ p₁ t
  have := ConnectionFamilySanity.isIso_hom (ConnectionFamilySanity.inclIso p₂ p₁ t)
  have hinv : (incl (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) p₁).hom.hom ≫
      (ConnectionFamilySanity.inclIso p₂ p₁ t).inv.hom = translateMap t⁻¹ ≫
        (incl (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) p₂).hom.hom := by
    rw [← cancel_mono (ConnectionFamilySanity.inclIso p₂ p₁ t).hom.hom, Category.assoc,
      Category.assoc, h, ← SchemeTorsor.comp_hom, Iso.inv_hom_id, SchemeTorsor.id_hom,
      Category.comp_id, ← Category.assoc, translateMap_comp, mul_inv_cancel, translateMap_one]
    exact (Category.id_comp _).symm
  rw [← Category.assoc, hinv, Category.assoc, incl_fst]

omit [Algebra.FiniteType k H] in
theorem transport_hom_eq {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver
    (Spec (CommRingCat.of k))) (X ⊗ S)} (c : P.ConnectionAlongFst) :
    c.transport.hom = c.iso.inv.hom ≫ P.pullbackFst (firstSnd X ▷ S) :=
  rfl

/-- In the trivialisation over the first projection the connection multiplies by the inverse of
its map to the group. -/
theorem incl_transport :
    (incl (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
        (firstFst X ▷ S)).hom.hom ≫ (trivialConnection g hg).transport.hom =
      translateMap g⁻¹ ≫ lift (fst _ _ ≫ firstSnd X ▷ S) (snd _ _) :=
  (congrArg (_ ≫ ·) (transport_hom_eq _)).trans
    (incl_inclIso_inv (firstSnd X ▷ S) (firstFst X ▷ S) g)

/-- The derivative of a sum of functions times vectors, on the trivial torsor. -/
theorem derivativeValue_sum {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) (V : FDComod.{u, u} k H)
    {d : ℕ} (a : Fin d → totalSections (X ⊗ S).hom (trivialTorsor (H := H) (X ⊗ S)).proj.left ⊤)
    (v : Fin d → V) (s : Sections (P := trivialTorsor (H := H) (X ⊗ S)) sA V)
    (hs : sectionValue sA V s = ∑ l, a l ⊗ₜ v l) :
    derivativeValue (trivialConnection g hg) sA V s =
      ∑ l, (nearFunctions (trivialConnection g hg) (a l) - hereFunctions (a l)) ⊗ₜ v l := by
  rw [derivativeValue_eq, hs]
  simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.sub_tmul,
    Finset.sum_sub_distrib]

omit [Algebra.FiniteType k H] in
theorem nearFunctions_torsorFn {H' : Type u} [CommRing H'] [Algebra k H']
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S))
    (c : P.ConnectionAlongFst)
    (u : P.tot ⟶ (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (a : H') :
    nearFunctions c (torsorFn P u ⊤ a) =
      torsorFn _ (c.transport.hom ≫ u) ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) a :=
  overMap_affineFn c.transport.hom.left _ u.left _ _ a

omit [IsSeparated X.hom] [Algebra.FiniteType k H] in
theorem hereFunctions_torsorFn {H' : Type u} [CommRing H'] [Algebra k H']
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S))
    (u : P.tot ⟶ (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (a : H') :
    hereFunctions (P := P) (torsorFn P u ⊤ a) =
      torsorFn _ ((MapOver.ofPullback P (firstFst X ▷ S)).hom ≫ u)
        ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) a :=
  overMap_affineFn (MapOver.ofPullback P (firstFst X ▷ S)).hom.left _ u.left _ _ a

omit [Algebra.FiniteType k H] [IsSeparated X.hom] in
theorem eq_of_torsorFn {H' : Type u} [CommRing H'] [Algebra k H']
    {N : Over (Spec (CommRingCat.of k))}
    (Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) N)
    (u v : Q.tot ⟶ (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
    (W : N.left.Opens) (hW : W = ⊤) (h : torsorFn Q u W = torsorFn Q v W) : u = v := by
  subst hW
  exact Over.OverMorphism.ext (eq_of_affineFn _ _ h)

set_option backward.isDefEq.respectTransparency false in
/-- The functions that the connection carries to themselves: the group coordinate is one of them
only when the map to the group is trivial. -/
theorem transport_groupCoord_iff :
    (trivialConnection g hg).transport.hom ≫ groupCoord (H := H) (X ⊗ S) =
        (MapOver.ofPullback (trivialTorsor (H := H) (X ⊗ S)) (firstFst X ▷ S)).hom ≫
          groupCoord (X ⊗ S) ↔ g = 1 := by
  have := ConnectionFamilySanity.isIso_hom
    (incl (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (firstFst X ▷ S))
  rw [← cancel_epi (incl (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
    (firstFst X ▷ S)).hom.hom, ← Category.assoc, incl_transport, ← Category.assoc]
  change (translateMap g⁻¹ ≫ lift (fst _ _ ≫ firstSnd X ▷ S) (snd _ _)) ≫ snd _ _ =
    ((incl (firstFst X ▷ S)).hom.hom ≫
      (trivialTorsor (H := H) (X ⊗ S)).pullbackFst (firstFst X ▷ S)) ≫ snd _ _ ↔ _
  rw [incl_fst, lift_snd, Category.assoc, lift_snd]
  constructor
  · intro h
    have h' := congrArg (fun t => CartesianMonoidalCategory.lift (𝟙 (firstOver X ⊗ S)) 1 ≫ t) h
    simpa [translateMap, MonObj.comp_mul, GrpObj.comp_inv] using h'
  · rintro rfl
    simp [translateMap, MonObj.comp_one]

omit [Algebra.FiniteType k H] [IsSeparated X.hom] in
/-- A map of torsors lies over its map of bases. -/
theorem mapOver_proj {Y N Z : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) N}
    {f : N ⟶ Y} (m : MapOver f Q P) (u : Y ⟶ Z) : m.hom ≫ P.proj ≫ u = Q.proj ≫ f ≫ u := by
  rw [← Category.assoc, m.isPullback.w, Category.assoc]

omit [Algebra.FiniteType k H] in
/-- A map of the base that the connection carries to itself is constant to first order along
`X`. -/
theorem eq_of_transport_base
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) {Z : Over (Spec (CommRingCat.of k))} (u : X ⊗ S ⟶ Z)
    (σ : firstOver X ⊗ S ⟶ (P.pullback (firstFst X ▷ S)).tot)
    (hσ : σ ≫ (P.pullback (firstFst X ▷ S)).proj = 𝟙 _)
    (h : c.transport.hom ≫ P.proj ≫ u =
      (MapOver.ofPullback P (firstFst X ▷ S)).hom ≫ P.proj ≫ u) :
    firstSnd X ▷ S ≫ u = firstFst X ▷ S ≫ u := by
  rw [mapOver_proj c.transport u, mapOver_proj (MapOver.ofPullback P (firstFst X ▷ S)) u] at h
  rw [← Category.id_comp (firstSnd X ▷ S ≫ u), ← Category.id_comp (firstFst X ▷ S ≫ u), ← hσ,
    Category.assoc, Category.assoc, h]

omit [Algebra.FiniteType k H] in
/-- A function coming from the base is taken at the second projection at the near point and at
the first at the point itself, so that their difference is its differential. -/
theorem nearFunctions_base {H' : Type u} [CommRing H'] [Algebra k H']
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst)
    (u : X ⊗ S ⟶ (Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (a : H') :
    nearFunctions c (torsorFn P (P.proj ≫ u) ⊤ a) =
        torsorFn _ ((P.pullback (firstFst X ▷ S)).proj ≫ firstSnd X ▷ S ≫ u)
          ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) a ∧
      hereFunctions (P := P) (torsorFn P (P.proj ≫ u) ⊤ a) =
        torsorFn _ ((P.pullback (firstFst X ▷ S)).proj ≫ firstFst X ▷ S ≫ u)
          ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) a :=
  ⟨by rw [nearFunctions_torsorFn, mapOver_proj c.transport u],
    by rw [hereFunctions_torsorFn, mapOver_proj (MapOver.ofPullback P (firstFst X ▷ S)) u]⟩

/-- The unit section of an inverse image of the trivial torsor. -/
def unitSection {N Y : Over (Spec (CommRingCat.of k))} (p : N ⟶ Y) :
    N ⟶ ((trivialTorsor (H := H) Y).pullback p).tot :=
  CartesianMonoidalCategory.lift (𝟙 N)
    (1 : N ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫ (incl p).hom.hom

omit [IsSeparated X.hom] in
theorem unitSection_proj {N Y : Over (Spec (CommRingCat.of k))} (p : N ⟶ Y) :
    unitSection (H := H) p ≫ ((trivialTorsor (H := H) Y).pullback p).proj = 𝟙 _ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (SchemeTorsor.ConnectionSanity.incl_proj p)).trans (lift_fst _ _))

/-- The derivative of a function on the group times a vector. -/
theorem derivativeValue_groupFn {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
    (V : FDComod.{u, u} k H) (a : H) (v : V)
    (s : Sections (P := trivialTorsor (H := H) (X ⊗ S)) sA V)
    (hs : sectionValue sA V s = groupFn (X ⊗ S) a ⊗ₜ v) :
    derivativeValue (trivialConnection g hg) sA V s =
      (nearFunctions (trivialConnection g hg) (groupFn (X ⊗ S) a) -
        hereFunctions (groupFn (X ⊗ S) a)) ⊗ₜ v := by
  rw [derivativeValue_eq, hs, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, TensorProduct.sub_tmul]

/-- The same through the coordinate of the group on the two inverse images of the torsor. -/
theorem derivativeValue_groupFn_eq_torsorFn {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
    (V : FDComod.{u, u} k H) (a : H) (v : V)
    (s : Sections (P := trivialTorsor (H := H) (X ⊗ S)) sA V)
    (hs : sectionValue sA V s = groupFn (X ⊗ S) a ⊗ₜ v) :
    derivativeValue (trivialConnection g hg) sA V s =
      (torsorFn _ ((trivialConnection g hg).transport.hom ≫ groupCoord (X ⊗ S))
          ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) a -
        torsorFn _ ((MapOver.ofPullback (trivialTorsor (H := H) (X ⊗ S)) (firstFst X ▷ S)).hom ≫
          groupCoord (X ⊗ S)) ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) a) ⊗ₜ v := by
  rw [derivativeValue_groupFn g hg sA V a v s hs, nearFunctions_torsorFn, hereFunctions_torsorFn]

/-- The constant section of the bundle of a character is horizontal only for a connection that
fixes the character. -/
theorem line_eq_of_derivativeValue {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) (h a : H)
    (hh : IsGroupLikeElem k h)
    (s : Sections (P := trivialTorsor (H := H) (X ⊗ S)) sA (AssociatedBundleSanity.line h hh))
    (hs : sectionValue sA _ s = groupFn (X ⊗ S) a ⊗ₜ AssociatedBundleSanity.lineOne h hh)
    (h0 : derivativeValue (trivialConnection g hg) sA _ s = 0) :
    nearFunctions (trivialConnection g hg) (groupFn (X ⊗ S) a) =
      hereFunctions (groupFn (X ⊗ S) a) := by
  have h1 := congrArg (AssociatedBundleSanity.lineCoord h hh _)
    ((derivativeValue_groupFn g hg sA _ a _ s hs).symm.trans h0)
  rw [AssociatedBundleSanity.lineCoord_tmul, map_zero] at h1
  exact sub_eq_zero.1 h1

/-- The same through the coordinate of the group. -/
theorem line_torsorFn_eq_of_derivativeValue {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) (h a : H)
    (hh : IsGroupLikeElem k h)
    (s : Sections (P := trivialTorsor (H := H) (X ⊗ S)) sA (AssociatedBundleSanity.line h hh))
    (hs : sectionValue sA _ s = groupFn (X ⊗ S) a ⊗ₜ AssociatedBundleSanity.lineOne h hh)
    (h0 : derivativeValue (trivialConnection g hg) sA _ s = 0) :
    torsorFn _ ((trivialConnection g hg).transport.hom ≫ groupCoord (X ⊗ S))
        ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) a =
      torsorFn _ ((MapOver.ofPullback (trivialTorsor (H := H) (X ⊗ S)) (firstFst X ▷ S)).hom ≫
        groupCoord (X ⊗ S)) ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) a := by
  rw [← nearFunctions_torsorFn, ← hereFunctions_torsorFn]
  exact line_eq_of_derivativeValue g hg sA h a hh s hs h0

/-- The trivial connection carries the functions of the group to themselves. -/
theorem nearFunctions_groupFn (a : H) :
    nearFunctions (trivialConnection (1 : firstOver X ⊗ S ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (MonObj.comp_one _))
        (groupFn (X ⊗ S) a) = hereFunctions (groupFn (X ⊗ S) a) := by
  rw [nearFunctions_torsorFn, hereFunctions_torsorFn, (transport_groupCoord_iff 1 _).2 rfl]

/-- For the trivial connection every orbit is a horizontal section. -/
theorem derivativeValue_orbit {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
    (V : FDComod.{u, u} k H) {d : ℕ} (a : Fin d → H) (v : Fin d → V)
    (s : Sections (P := trivialTorsor (H := H) (X ⊗ S)) sA V)
    (hs : sectionValue sA V s = ∑ l, groupFn (X ⊗ S) (a l) ⊗ₜ v l) :
    derivativeValue (trivialConnection (1 : firstOver X ⊗ S ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (MonObj.comp_one _)) sA V s =
        0 := by
  rw [derivativeValue_sum _ _ sA V _ _ s hs]
  exact Finset.sum_eq_zero fun l _ => by
    rw [nearFunctions_groupFn, sub_self, TensorProduct.zero_tmul]

end Connections

end TrivialTorsor

section Examples

open SchemeTorsor.ConnectionSanity (gm gaugeMap_ne_one firstFst_ne_firstSnd incl incl_fst)
open _root_.ClassicalLanglands.ConnectionFamilySanity
open LaurentPolynomial (T)

variable (k : Type u) [Field k]

/-- Maps of algebras from the Laurent polynomials agree if they agree on one of the generators. -/
theorem laurent_ext {R : Type u} [CommRing R] [Algebra k R] (f g : LaurentPolynomial k →ₐ[k] R)
    {n : ℤ} (hn : n = 1 ∨ n = -1) (h : f (T n) = g (T n)) : f = g := by
  have h' : f (T (-n)) = g (T (-n)) := by
    calc f (T (-n)) = f (T (-n)) * g (T n * T (-n)) := by
          rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one,
            _root_.mul_one]
      _ = f (T (-n) * T n) * g (T (-n)) := by rw [map_mul, map_mul, h]; ring
      _ = g (T (-n)) := by
          rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one,
            _root_.one_mul]
  have h1 : f (T 1) = g (T 1) ∧ f (T (-1)) = g (T (-1)) := by
    rcases hn with rfl | rfl
    · exact ⟨h, h'⟩
    · exact ⟨by simpa using h', h⟩
  refine AddMonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
  change f (T m) = g (T m)
  induction m using Int.induction_on with
  | zero => simp
  | succ i hi => rw [LaurentPolynomial.T_add, map_mul, map_mul, hi, h1.1]
  | pred i hi => rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, hi, h1.2]

/-- The coordinate of the multiplicative group is a section of the trivial bundle that is not
horizontal: its derivative is `dT`. -/
theorem exists_not_horizontal :
    ∃ s, s ∉ (sysOne k).horizontalSections
      (FDComod.unitObj k (LaurentPolynomial k)) := by
  let P := (sysOne k).toBunPoint.torsor
  refine ⟨(⟨_, baseFn_mem _ P (fst _ _) (T 1 : LaurentPolynomial k)⟩ :
    equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj
      (FDComod.unitObj k (LaurentPolynomial k)) ⊤), fun hs => ?_⟩
  have h0 := (derivativeValue_eq _ _ _ _).symm.trans ((mem_horizontalSections_iff _ _ _).1 hs)
  have h1 : nearFunctions (sysOne k).connection
      (torsorFn P (P.proj ≫ fst _ _) ⊤ (T 1 : LaurentPolynomial k)) =
        hereFunctions (torsorFn P (P.proj ≫ fst _ _) ⊤ (T 1 : LaurentPolynomial k)) :=
    SchemeTorsorBundleTests.tmul_unitVector_inj (sub_eq_zero.1 h0)
  rw [nearFunctions_torsorFn, hereFunctions_torsorFn] at h1
  have h2 := eq_of_torsorFn _ _ _ _ rfl (laurent_ext k _ _ (Or.inl rfl) h1)
  let S := (algSpec (CommRingCat.of k)).obj (op (ground k))
  have h3 : firstSnd (gm k) ▷ S ≫ SemiCartesianMonoidalCategory.fst _ _ =
      firstFst (gm k) ▷ S ≫ SemiCartesianMonoidalCategory.fst _ _ :=
    eq_of_transport_base (H := LaurentPolynomial k) (X := gm k) (S := S) (sysOne k).connection _
      (unitSection _) (unitSection_proj _) h2
  rw [whiskerRight_fst, whiskerRight_fst] at h3
  have h4 := congrArg (CartesianMonoidalCategory.lift (𝟙 (firstOver (gm k)))
    (toUnit _ ≫ groundPoint k) ≫ ·) h3
  apply firstFst_ne_firstSnd k
  exact (((lift_fst_assoc _ _ _).trans (Category.id_comp _)).symm.trans h4).trans
    ((lift_fst_assoc _ _ _).trans (Category.id_comp _)) |>.symm

/-- The standard character of the multiplicative group. -/
abbrev character : FDComod.{u, u} k (LaurentPolynomial k) :=
  AssociatedBundleSanity.line (T 1) (AssociatedBundleSanity.isGroupLikeElem_T (k := k) 1)

/-- The constant section of the line bundle of the standard character. -/
theorem character_mem (Y : Over (Spec (CommRingCat.of k))) :
    groupFn Y (T (-1) : LaurentPolynomial k) ⊗ₜ
        AssociatedBundleSanity.lineOne (T 1) (AssociatedBundleSanity.isGroupLikeElem_T (k := k) 1) ∈
      equivariantSections Y.hom (trivialTorsor (H := LaurentPolynomial k) Y).proj.left
        (trivialTorsor (H := LaurentPolynomial k) Y).schemeAct
        (trivialTorsor (H := LaurentPolynomial k) Y).schemeAct_proj (character k) ⊤ := by
  refine tmul_mem Y (character k) _ (T 1) _ rfl ?_
  rw [(AssociatedBundleSanity.isGroupLikeElem_T (k := k) (-1)).comul_eq_tmul_self,
    Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero]

/-- The constant section is horizontal for the trivial connection but not for its gauge transform
by the coordinate. -/
theorem horizontalSections_depend_on_connection :
    ∃ (s : (sysOne k).bundleSections (character k))
      (t : (sysGauge k).bundleSections (character k)),
      sectionValue (P := (sysOne k).toBunPoint.torsor) (A := CommRingCat.of (ground k)) (𝟙 _)
          (character k) s =
        sectionValue (P := (sysGauge k).toBunPoint.torsor) (A := CommRingCat.of (ground k)) (𝟙 _)
          (character k) t ∧
      s ∈ (sysOne k).horizontalSections (character k) ∧
      t ∉ (sysGauge k).horizontalSections (character k) := by
  let S := (algSpec (CommRingCat.of k)).obj (op (ground k))
  let s : Sections (P := trivialTorsor (H := LaurentPolynomial k) (gm k ⊗ S))
      (A := CommRingCat.of (ground k)) (𝟙 _) (character k) :=
    (⟨_, character_mem k (gm k ⊗ S)⟩ : equivariantSections (gm k ⊗ S).hom
      (trivialTorsor (H := LaurentPolynomial k) (gm k ⊗ S)).proj.left
      (trivialTorsor (H := LaurentPolynomial k) (gm k ⊗ S)).schemeAct
      (trivialTorsor (H := LaurentPolynomial k) (gm k ⊗ S)).schemeAct_proj (character k) ⊤)
  refine ⟨s, s, rfl, ?_, fun hs => ?_⟩
  · refine (mem_horizontalSections_iff (sysOne k) (character k) s).2 ?_
    exact (derivativeValue_groupFn (H := LaurentPolynomial k) (X := gm k) (S := S) 1
      (MonObj.comp_one _) (𝟙 _) (character k) (T (-1)) _ s rfl).trans
        ((congrArg (· ⊗ₜ _) (sub_eq_zero.2 (nearFunctions_groupFn _))).trans
          (TensorProduct.zero_tmul _ _))
  · have h1 := line_eq_of_derivativeValue (H := LaurentPolynomial k) (X := gm k) (S := S)
      (familyGauge k) (diag_familyGauge k) (𝟙 _) (T 1) (T (-1))
      (AssociatedBundleSanity.isGroupLikeElem_T (k := k) 1) s rfl
      ((mem_horizontalSections_iff (sysGauge k) (character k) s).1 hs)
    exact familyGauge_ne_one k ((transport_groupCoord_iff (familyGauge k) _).1
      (eq_of_torsorFn _ _ _ _ rfl (laurent_ext k _ _ (Or.inr rfl)
        ((nearFunctions_torsorFn _ _ _ _).symm.trans (h1.trans (hereFunctions_torsorFn _ _ _))))))

/-- A torus has a horizontal section that is not nilpotent. -/
theorem exists_not_isNilpotentSection :
    ∃ s, ¬ (sysOne ℚ).IsNilpotentSection s := by
  let H := LaurentPolynomial ℚ
  obtain ⟨φ, hφ⟩ := HopfAlgebra.CoadjointComoduleSanity.exists_not_isNilpotentCoadjoint
  obtain ⟨s, hs⟩ := exists_horizontal_constant (sysOne ℚ)
    (HopfAlgebra.coadjointComodule ℚ H) φ
    (HopfAlgebra.CoadjointComoduleSanity.coadjointComodule_cocommutative φ)
  refine ⟨s, fun h => hφ ?_⟩
  let Y := gm ℚ ⊗ (algSpec (CommRingCat.of ℚ)).obj (op (ground ℚ))
  have hz := (isNilpotentSection_cocommutative_iff _ s).1 h
  have h1 : (1 : totalSections Y.hom (trivialTorsor (H := H) Y).proj.left ⊤) ⊗ₜ[ℚ] φ = 0 :=
    hs.symm.trans (congrArg (fun t => sectionValue _ _ t.1) hz)
  let y : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ Y :=
    CartesianMonoidalCategory.lift η[gm ℚ] (groundPoint ℚ)
  have hnt : (1 : totalSections Y.hom (trivialTorsor (H := H) Y).proj.left ⊤) ≠ 0 := by
    rw [← map_one (groupFn (H := H) Y), ← map_zero (groupFn (H := H) Y)]
    exact fun e => one_ne_zero (groupFn_injective Y y e)
  refine (HopfAlgebra.CoadjointComoduleSanity.isNilpotentCoadjoint_cocommutative_iff _).2 ?_
  have hφ0 : φ = 0 := by
    ext ξ
    have h2 := congrArg (fun t => TensorProduct.rid ℚ _
      ((LinearMap.applyₗ ξ).lTensor _ t)) h1
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero,
      LinearMap.applyₗ_apply_apply] at h2
    exact (smul_eq_zero.1 h2).resolve_right hnt
  rw [hφ0, TensorProduct.tmul_zero]

/-- The de Rham cohomology of the trivial bundle of a local system has a nonzero class in
degree zero. -/
theorem exists_nontrivial_deRhamCohomology :
    ∃ A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))),
      ¬ Subsingleton (A.deRhamCohomology
        (HopfAlgebra.coadjointComodule ℚ (LaurentPolynomial ℚ)) 0) := by
  refine ⟨sysOne ℚ, fun h => ?_⟩
  obtain ⟨s, hs⟩ := exists_not_isNilpotentSection
  obtain ⟨e⟩ := deRhamCohomology_zero (sysOne ℚ)
    (HopfAlgebra.coadjointComodule ℚ (LaurentPolynomial ℚ))
  have : Subsingleton ((sysOne ℚ).horizontalSections
      (HopfAlgebra.coadjointComodule ℚ (LaurentPolynomial ℚ))) :=
    e.toLinearEquiv.symm.injective.subsingleton
  exact hs (Subsingleton.elim s 0 ▸ isNilpotentSection_zero (sysOne ℚ))

/-- The trivial local system of the multiplicative group on itself has a nonzero class in degree
one, that of `dT / T`. -/
theorem exists_nontrivial_deRhamCohomology_one :
    ∃ A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))),
      ¬ Subsingleton (A.deRhamCohomology (FDComod.unitObj ℚ (LaurentPolynomial ℚ)) 1) := by
  obtain ⟨e⟩ := deRhamCohomology_one_multiplicativeGroup (sysOne ℚ) (Field.toIsField ℚ)
  exact ⟨sysOne ℚ, fun _ => not_subsingleton ℚ e.symm.injective.subsingleton⟩

/-- A trivial local system on the affine line has no cohomology in degree one: every one-form there
is a derivative. -/
theorem exists_subsingleton_deRhamCohomology_one :
    ∃ A : LocalSystemPoint
      ((Spec (CommRingCat.of (Polynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))),
      Nontrivial A.toBunPoint.algebra ∧
        Subsingleton (A.deRhamCohomology (FDComod.unitObj ℚ (LaurentPolynomial ℚ)) 1) := by
  let A : LocalSystemPoint (LocalSystemCohomology.affineLine ℚ)
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))) :=
    pointOf (ground _) 1 (MonObj.comp_one _)
  exact ⟨A, inferInstanceAs (Nontrivial ℚ),
    subsingleton_deRhamCohomology_affineLine A (Field.toIsField ℚ)⟩

/-- On the projective line there is a nonzero class in degree two, where the complex is zero. -/
theorem exists_nontrivial_deRhamCohomology_two :
    ∃ (X : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) (_ : IsSmoothProjectiveCurve X.hom)
      (A : LocalSystemPoint X
        ((Spec (CommRingCat.of (LaurentPolynomial (AlgebraicClosure ℚ)))).asOver
          (Spec (CommRingCat.of (AlgebraicClosure ℚ))))),
      ¬ Subsingleton (A.deRhamCohomology
        (FDComod.unitObj (AlgebraicClosure ℚ) (LaurentPolynomial (AlgebraicClosure ℚ))) 2) := by
  have h := projectiveLine.isSmoothProjectiveCurve_hom (AlgebraicClosure ℚ)
  let A : LocalSystemPoint (projectiveLine (AlgebraicClosure ℚ))
      ((Spec (CommRingCat.of (LaurentPolynomial (AlgebraicClosure ℚ)))).asOver
        (Spec (CommRingCat.of (AlgebraicClosure ℚ)))) :=
    pointOf (ground _) 1 (MonObj.comp_one _)
  obtain ⟨e⟩ := deRhamCohomology_two_projective A (Field.toIsField (AlgebraicClosure ℚ))
  exact ⟨_, h, A, fun _ => not_subsingleton (AlgebraicClosure ℚ) e.symm.injective.subsingleton⟩

/-- The covariant derivative of the trivial bundle of the multiplicative group is not zero. -/
theorem exists_covariantDerivative_ne_zero :
    ∃ A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))),
      A.covariantDerivative (FDComod.unitObj ℚ (LaurentPolynomial ℚ)) ≠ 0 := by
  refine ⟨sysOne ℚ, fun h => ?_⟩
  obtain ⟨s, hs⟩ := exists_not_horizontal ℚ
  refine hs (LinearMap.mem_ker.2 ?_)
  rw [h, Functor.map_zero]
  rfl

/-- So the covariant derivative of a connection need not be zero. -/
theorem exists_connection_covariantDerivative_ne_zero :
    ∃ A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))),
      A.connection.covariantDerivative (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)
        (FDComod.unitObj ℚ (LaurentPolynomial ℚ)) ≠ 0 :=
  exists_covariantDerivative_ne_zero

/-- The trivial bundle of the multiplicative group has sections that are not zero. -/
theorem exists_bundleSections_ne_zero :
    ∃ (A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))))
      (s : A.bundleSections (FDComod.unitObj ℚ (LaurentPolynomial ℚ))), s ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_not_horizontal ℚ
  exact ⟨sysOne ℚ, s, fun h => hs (h ▸ Submodule.zero_mem _)⟩

/-- The horizontal sections are not all sections. -/
theorem exists_horizontalSections_ne_top :
    ∃ A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ))),
      A.horizontalSections (FDComod.unitObj ℚ (LaurentPolynomial ℚ)) ≠ ⊤ := by
  refine ⟨sysOne ℚ, fun h => ?_⟩
  obtain ⟨s, hs⟩ := exists_not_horizontal ℚ
  exact hs (h ▸ Submodule.mem_top)

end Examples

section Coadjoint

open HopfAlgebra (coadjointComodule coadjointValue adjointCoact PointDerivation)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The antipode of a commutative Hopf algebra squares to the identity. -/
theorem antipode_antipode (a : H) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k a) = a :=
  DFunLike.congr_fun (congrArg WithConv.ofConv
    (inv_inv (WithConv.toConv (AlgHom.id k H) : WithConv (H →ₐ[k] H)))) a

variable [Algebra.FiniteType k H]

/-- The orbit of a vector, as a vector with coefficients in the functions on the group. -/
def orbitTensor (V : FDComod.{u, u} k H) (v : V) : H ⊗[k] V :=
  ∑ l, (∑ j, (Module.finBasis k V).repr v j • HopfAlgebra.antipode k
    (FDComod.coeff V (Module.finBasis k V) l j)) ⊗ₜ Module.finBasis k V l

/-- The orbit of a functional, as a coadjoint vector with coefficients in the functions on the
group. -/
abbrev orbitVector (φ : coadjointComodule k H) : H ⊗[k] coadjointComodule k H :=
  orbitTensor (coadjointComodule k H) φ

/-- The orbit of a functional takes `ξ` to the function `g ↦ φ (Ad g ξ)`. -/
theorem coadjointValue_orbitVector (φ : Module.Dual k (PointDerivation k H))
    (ξ : PointDerivation k H) :
    coadjointValue (show H ⊗[k] Module.Dual k (PointDerivation k H) from orbitVector φ) ξ =
      TensorProduct.lid k H (φ.rTensor H (adjointCoact k H ξ)) := by
  let M := coadjointComodule k H
  let b := Module.finBasis k M
  have hz : orbitVector φ = (HopfAlgebra.antipode k (A := H)).rTensor M
      (TensorProduct.comm k M H (M.coact (show M from φ))) := by
    conv_rhs => rw [← b.sum_repr (show M from φ)]
    simp only [map_sum, map_smul, FDComod.coact_basis M b, TensorProduct.comm_tmul,
      LinearMap.rTensor_tmul, Finset.smul_sum, TensorProduct.smul_tmul']
    rw [Finset.sum_comm]
    simp only [orbitVector, orbitTensor, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
      TensorProduct.smul_tmul _ _ _
  have key : ∀ t : Module.Dual k (PointDerivation k H) ⊗[k] H,
      coadjointValue ((HopfAlgebra.antipode k (A := H)).rTensor _ (TensorProduct.comm k _ _ t)) ξ =
        HopfAlgebra.antipode k (dualTensorHom k (PointDerivation k H) H t ξ) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [HopfAlgebra.CoadjointComoduleSanity.coadjointValue_zero]
    | add x y hx hy =>
      simp only [map_add, HopfAlgebra.CoadjointComoduleSanity.coadjointValue_add,
        LinearMap.add_apply, hx, hy]
    | tmul ψ a => simp [HopfAlgebra.CoadjointComoduleSanity.coadjointValue_tmul]
  refine ((congrArg (fun z => coadjointValue
    (show H ⊗[k] Module.Dual k (PointDerivation k H) from z) ξ) hz).trans (key _)).trans ?_
  have he : dualTensorHom k (HopfAlgebra.adjointComodule k H) H
      (FDComod.dualCoact (HopfAlgebra.adjointComodule k H) φ) ξ =
        HopfAlgebra.antipode k (TensorProduct.lid k H (φ.rTensor H (adjointCoact k H ξ))) :=
    LinearMap.congr_fun ((dualTensorHomEquiv k (HopfAlgebra.adjointComodule k H) H).apply_symm_apply
      _) ξ
  exact (congrArg (HopfAlgebra.antipode k) he).trans (antipode_antipode _)

/-- The orbit of a vector is a horizontal section of the bundle of the trivial connection. -/
theorem exists_horizontal_orbit {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A) (V : FDComod.{u, u} k H) (v : V) :
    ∃ t : Sections (P := trivialTorsor (H := H) (X ⊗ S)) sA V,
      sectionValue sA V t = (groupFn (H := H) (X ⊗ S)).toLinearMap.rTensor V (orbitTensor V v) ∧
        derivativeValue (trivialConnection (1 : firstOver X ⊗ S ⟶
          (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (MonObj.comp_one _)) sA V t =
            0 := by
  let t : Sections (P := trivialTorsor (H := H) (X ⊗ S)) sA V :=
    (⟨_, orbit_mem (X ⊗ S) V (Module.finBasis k V) fun j => (Module.finBasis k V).repr v j⟩ :
      equivariantSections (X ⊗ S).hom (trivialTorsor (H := H) (X ⊗ S)).proj.left
        (trivialTorsor (H := H) (X ⊗ S)).schemeAct
        (trivialTorsor (H := H) (X ⊗ S)).schemeAct_proj V ⊤)
  refine ⟨t, ?_, derivativeValue_orbit sA V _ (fun l => Module.finBasis k V l) t rfl⟩
  change ∑ l, groupFn (X ⊗ S) (∑ j, (Module.finBasis k V).repr v j •
    HopfAlgebra.antipode k (FDComod.coeff V (Module.finBasis k V) l j)) ⊗ₜ Module.finBasis k V l = _
  simp only [orbitTensor, map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]

omit [Algebra.FiniteType k H] in
/-- The orbit of a vector, by the coaction. -/
theorem orbitTensor_eq (V : FDComod.{u, u} k H) (v : V) :
    orbitTensor V v = (HopfAlgebra.antipode k (A := H)).rTensor V
      (TensorProduct.comm k V H (V.coact v)) := by
  let b := Module.finBasis k V
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, FDComod.coact_basis V b, TensorProduct.comm_tmul,
    LinearMap.rTensor_tmul, Finset.smul_sum, TensorProduct.smul_tmul']
  rw [Finset.sum_comm]
  simp only [orbitTensor, TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
    TensorProduct.smul_tmul _ _ _

omit [Algebra.FiniteType k H] in
/-- The orbit of a vector passes through the vector at the identity. -/
theorem counit_orbitTensor (V : FDComod.{u, u} k H) (v : V) :
    (Coalgebra.counit (R := k) (A := H)).rTensor V (orbitTensor V v) = 1 ⊗ₜ[k] v := by
  have h : ∀ z : V ⊗[k] H, (Coalgebra.counit (R := k) (A := H)).rTensor V
      ((HopfAlgebra.antipode k (A := H)).rTensor V (TensorProduct.comm k V H z)) =
        TensorProduct.comm k V k ((Coalgebra.counit (R := k) (A := H)).lTensor V z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w a => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [orbitTensor_eq, h, FDComod.counit_apply, TensorProduct.comm_tmul]

/-- The functions on the trivial torsor have values at a point over the identity of the group. -/
theorem exists_value_groupFn (Y : Over (Spec (CommRingCat.of k)))
    (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y) :
    ∃ ψ : totalSections Y.hom (trivialTorsor (H := H) Y).proj.left ⊤ →ₐ[k] k,
      ψ.comp (groupFn Y) = Bialgebra.counitAlgHom k H := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  let m : G ⟶ (trivialTorsor (H := H) Y).tot := CartesianMonoidalCategory.lift (toUnit G ≫ y) (𝟙 G)
  have hm : m.left ≫ (groupCoord (H := H) Y).left = 𝟙 (Spec (CommRingCat.of H)) :=
    congrArg (fun t => t.left) (lift_snd (toUnit G ≫ y) (𝟙 G))
  let e := AlgEquiv.ofBijective (toSpecSections (k := k) H)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of H)).inv)
  refine ⟨(Bialgebra.counitAlgHom k H).comp (e.symm.toAlgHom.comp
    (overMap m.left (by rw [Over.w (trivialTorsor (H := H) Y).proj, Over.w m]; rfl)
      (W := (trivialTorsor (H := H) Y).proj.left ⁻¹ᵁ ⊤) (W' := ⊤) le_top)), AlgHom.ext fun c => ?_⟩
  have h : overMap m.left (by rw [Over.w (trivialTorsor (H := H) Y).proj, Over.w m]; rfl)
      (W := (trivialTorsor (H := H) Y).proj.left ⁻¹ᵁ ⊤) (W' := ⊤) le_top (groupFn Y c) = e c :=
    (overMap_affineFn m.left _ (groupCoord (H := H) Y).left _ _ c).trans
      ((affineFn_congr hm _ (Category.id_comp _) _ c).trans (overMap_id (toSpecSections H c)))
  exact congrArg (Bialgebra.counitAlgHom k H) ((congrArg e.symm h).trans (e.symm_apply_apply c))

/-- At a point over the identity the orbit of a vector has that vector as value. -/
theorem rTensor_groupFn_orbitTensor {Y : Over (Spec (CommRingCat.of k))}
    {ψ : totalSections Y.hom (trivialTorsor (H := H) Y).proj.left ⊤ →ₐ[k] k}
    (hψ : ψ.comp (groupFn Y) = Bialgebra.counitAlgHom k H) (V : FDComod.{u, u} k H) (v : V) :
    ψ.toLinearMap.rTensor V ((groupFn (H := H) Y).toLinearMap.rTensor V (orbitTensor V v)) =
      1 ⊗ₜ[k] v := by
  have e : ψ.toLinearMap ∘ₗ (groupFn (H := H) Y).toLinearMap = Coalgebra.counit (R := k) (A := H) :=
    LinearMap.ext fun a => DFunLike.congr_fun hψ a
  rw [← counit_orbitTensor V v, ← e]
  exact (LinearMap.rTensor_comp_apply V ψ.toLinearMap (groupFn (H := H) Y).toLinearMap _).symm

end Coadjoint

section SpecialLinear

open HopfAlgebra HopfAlgebra.CoadjointComoduleSanity HopfAlgebra.PointDerivationSanity
open SpecialLinearFunctions (entry generic)

/-- The entries of a product of points are those of the product of matrices. -/
theorem convMul_entry {R : Type} [CommRing R] [Algebra ℚ R] (u v : WithConv (SL2 →ₐ[ℚ] R))
    (i j : Fin 2) :
    (u * v).ofConv (entry ℚ 2 i j) = ∑ l, u.ofConv (entry ℚ 2 i l) * v.ofConv (entry ℚ 2 l j) := by
  rw [AlgHom.convMul_apply, comul_entry]
  simp

/-- Conjugation of an entry, as a product of three matrices. -/
theorem conjugationAlgHom_entry (i j : Fin 2) :
    conjugationAlgHom ℚ SL2 (entry ℚ 2 i j) =
      ∑ m, (∑ l, (1 ⊗ₜ[ℚ] entry ℚ 2 i l) * (entry ℚ 2 l m ⊗ₜ[ℚ] 1)) *
        (1 ⊗ₜ[ℚ] Matrix.adjugate (generic ℚ 2) m j) := by
  let R : WithConv (SL2 →ₐ[ℚ] SL2 ⊗[ℚ] SL2) := WithConv.toConv Algebra.TensorProduct.includeRight
  let L : WithConv (SL2 →ₐ[ℚ] SL2 ⊗[ℚ] SL2) := WithConv.toConv Algebra.TensorProduct.includeLeft
  let R' : WithConv (SL2 →ₐ[ℚ] SL2 ⊗[ℚ] SL2) := WithConv.toConv
    (R.ofConv.comp (antipodeAlgHom ℚ SL2))
  have h : conjugationAlgHom ℚ SL2 = (R * L * R').ofConv := by
    refine congrArg WithConv.ofConv ?_
    rw [Units.val_mul, Units.val_mul, Points.val_ofAlgHom, Points.val_ofAlgHom]
    rfl
  rw [h, convMul_entry]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [convMul_entry]
  refine congrArg₂ (· * ·) rfl ?_
  exact congrArg (fun a => (1 : SL2) ⊗ₜ[ℚ] a) (SpecialLinearFunctions.antipodeAlg_entry ℚ 2 m j)

/-- The orbit of the upper functional at `ξ` is `ξ₀₁ x² - 2 ξ₀₀ x y - ξ₁₀ y²` for the first row
`(x, y)` of the group. -/
theorem coadjointValue_orbitVector_upper (ξ : PointDerivation ℚ SL2) :
    coadjointValue (show SL2 ⊗[ℚ] Module.Dual ℚ (PointDerivation ℚ SL2) from
        orbitVector (k := ℚ) (H := SL2) (entryForm 0 1)) ξ =
      toMatrix ξ 0 1 • (entry ℚ 2 0 0 * entry ℚ 2 0 0) -
        (2 * toMatrix ξ 0 0) • (entry ℚ 2 0 0 * entry ℚ 2 0 1) -
          toMatrix ξ 1 0 • (entry ℚ 2 0 1 * entry ℚ 2 0 1) := by
  rw [coadjointValue_orbitVector]
  have key : ∀ z : PointDerivation ℚ SL2 ⊗[ℚ] SL2,
      TensorProduct.lid ℚ SL2 ((entryForm 0 1).rTensor SL2 z) =
        evalTensor ℚ SL2 SL2 z (entry ℚ 2 0 1) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ζ a => simp [entryForm]
  rw [key, evalTensor_adjointCoact, conjugatedForm_apply, conjugationAlgHom_entry]
  have htr := trace_toMatrix ξ
  rw [Matrix.trace_fin_two] at htr
  simp [Fin.sum_univ_two, Matrix.adjugate_fin_two, Algebra.TensorProduct.tmul_mul_tmul, add_mul,
    TensorProduct.tmul_neg, toMatrix, generic, two_mul, add_smul] at htr ⊢
  rw [show PointDerivation.toForm ℚ SL2 ξ (entry ℚ 2 1 1) =
    -PointDerivation.toForm ℚ SL2 ξ (entry ℚ 2 0 0) by linear_combination htr]
  simp [neg_smul, mul_comm (entry ℚ 2 0 1) (entry ℚ 2 0 0)]
  module

/-- The trivial local system of `SL₂` on the multiplicative group. -/
def sysSpecial : LocalSystemPoint (SchemeTorsor.ConnectionSanity.gm ℚ)
    ((Spec (CommRingCat.of SL2)).asOver (Spec (CommRingCat.of ℚ))) :=
  ConnectionFamilySanity.pointOf (ConnectionFamilySanity.ground ℚ) 1 (MonObj.comp_one _)

/-- The trivial local system of `SL₂` has a nonzero nilpotent horizontal section. -/
theorem exists_isNilpotentSection_ne_zero :
    ∃ (A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver (Spec (CommRingCat.of ℚ))))
      (s : A.horizontalSections (coadjointComodule ℚ (SpecialLinearFunctions ℚ 2))),
        s ≠ 0 ∧ A.IsNilpotentSection s := by
  let S := (algSpec (CommRingCat.of ℚ)).obj (op (ConnectionFamilySanity.ground ℚ))
  let Y := SchemeTorsor.ConnectionSanity.gm ℚ ⊗ S
  obtain ⟨t, hz, ht⟩ := exists_horizontal_orbit (k := ℚ) (H := SL2)
    (X := SchemeTorsor.ConnectionSanity.gm ℚ) (S := S)
    (A := CommRingCat.of (ConnectionFamilySanity.ground ℚ)) (𝟙 S.left)
    (coadjointComodule ℚ SL2) (entryForm 0 1)
  have hmem : t ∈ sysSpecial.horizontalSections (coadjointComodule ℚ SL2) :=
    (mem_horizontalSections_iff sysSpecial _ t).2 ht
  refine ⟨sysSpecial, ⟨t, hmem⟩, fun h => ?_, ?_⟩
  · let y : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ Y :=
      CartesianMonoidalCategory.lift η[SchemeTorsor.ConnectionSanity.gm ℚ]
        (ConnectionFamilySanity.groundPoint ℚ)
    have h0 : t = 0 := congrArg Subtype.val h
    subst h0
    have h2 : orbitVector (k := ℚ) (H := SL2) (entryForm 0 1) = 0 :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (groupFn_injective Y y)
        (hz.symm.trans (map_zero _).symm)
    obtain ⟨ξ, hξ⟩ := exists_toMatrix_eq (k := ℚ) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
    have h3 := coadjointValue_orbitVector_upper ξ
    rw [h2] at h3
    have h4 := congrArg (Coalgebra.counit (R := ℚ)) h3
    simp [hξ, Bialgebra.counit_mul,
      show Coalgebra.counit (R := ℚ) (entry ℚ 2 0 0) = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 from
        SpecialLinearFunctions.counitAlg_entry ℚ 2 0 0] at h4
    erw [coadjointValue_zero] at h4
    simp at h4
  · exact (congrArg (fun z => HopfAlgebra.IsNilpotentCoadjoint
      (show totalSections Y.hom (trivialTorsor (H := SL2) Y).proj.left ⊤ ⊗[ℚ]
        Module.Dual ℚ (PointDerivation ℚ SL2) from z)) hz).mpr
      (isNilpotentCoadjoint_map (groupFn (H := SL2) Y)
        (isNilpotentCoadjoint_of_value _ _ _ coadjointValue_orbitVector_upper))

/-- The coefficients of a nilpotent section need not be nilpotent functions: for the trivial local
system of `SL₂` they are quadratic polynomials in the entries of the group. -/
theorem exists_isNilpotentSection_not_isNilpotent :
    ∃ (A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver (Spec (CommRingCat.of ℚ))))
      (s : A.horizontalSections (coadjointComodule ℚ (SpecialLinearFunctions ℚ 2))),
      A.IsNilpotentSection s ∧ ∃ ξ, ¬ IsNilpotent (coadjointValue
        (show equivariantSections _ A.toBunPoint.torsor.proj.left A.toBunPoint.torsor.schemeAct
          A.toBunPoint.torsor.schemeAct_proj (coadjointComodule ℚ (SpecialLinearFunctions ℚ 2)) ⊤
            from s.1).1 ξ) := by
  let S := (algSpec (CommRingCat.of ℚ)).obj (op (ConnectionFamilySanity.ground ℚ))
  let Y := SchemeTorsor.ConnectionSanity.gm ℚ ⊗ S
  obtain ⟨t, hz, ht⟩ := exists_horizontal_orbit (k := ℚ) (H := SL2)
    (X := SchemeTorsor.ConnectionSanity.gm ℚ) (S := S)
    (A := CommRingCat.of (ConnectionFamilySanity.ground ℚ)) (𝟙 S.left)
    (coadjointComodule ℚ SL2) (entryForm 0 1)
  have hmem : t ∈ sysSpecial.horizontalSections (coadjointComodule ℚ SL2) :=
    (mem_horizontalSections_iff sysSpecial _ t).2 ht
  refine ⟨sysSpecial, ⟨t, hmem⟩, ?_, ?_⟩
  · exact (congrArg (fun z => HopfAlgebra.IsNilpotentCoadjoint
      (show totalSections Y.hom (trivialTorsor (H := SL2) Y).proj.left ⊤ ⊗[ℚ]
        Module.Dual ℚ (PointDerivation ℚ SL2) from z)) hz).mpr
      (isNilpotentCoadjoint_map (groupFn (H := SL2) Y)
        (isNilpotentCoadjoint_of_value _ _ _ coadjointValue_orbitVector_upper))
  · obtain ⟨ξ, hξ⟩ := exists_toMatrix_eq (k := ℚ) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
    refine ⟨ξ, fun hn => ?_⟩
    let y : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ Y :=
      CartesianMonoidalCategory.lift η[SchemeTorsor.ConnectionSanity.gm ℚ]
        (ConnectionFamilySanity.groundPoint ℚ)
    have hv : ∀ z : SL2 ⊗[ℚ] Module.Dual ℚ (PointDerivation ℚ SL2), coadjointValue
        ((groupFn (H := SL2) Y).toLinearMap.rTensor (Module.Dual ℚ (PointDerivation ℚ SL2)) z) ξ =
          groupFn (H := SL2) Y (coadjointValue z ξ) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp [coadjointValue_zero]
      | add x y hx hy => simp_all [coadjointValue_add]
      | tmul a φ => simp [coadjointValue_tmul]
    have h1 : IsNilpotent (groupFn (H := SL2) Y (coadjointValue
        (show SL2 ⊗[ℚ] Module.Dual ℚ (PointDerivation ℚ SL2) from
          orbitVector (k := ℚ) (H := SL2) (entryForm 0 1)) ξ)) := by
      rw [← hv]
      exact (congrArg (fun z => IsNilpotent (coadjointValue
        (show totalSections Y.hom (trivialTorsor (H := SL2) Y).proj.left ⊤ ⊗[ℚ]
          Module.Dual ℚ (PointDerivation ℚ SL2) from z) ξ)) hz).mp hn
    have h2 := ((IsNilpotent.map_iff (groupFn_injective Y y)).1 h1).map
      (Bialgebra.counitAlgHom ℚ SL2)
    rw [coadjointValue_orbitVector_upper] at h2
    simp [hξ, Bialgebra.counit_mul,
      show Coalgebra.counit (R := ℚ) (entry ℚ 2 0 0) = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 from
        SpecialLinearFunctions.counitAlg_entry ℚ 2 0 0] at h2

/-- The trivial local system of `SL₂` has a horizontal section that is not nilpotent, the orbit of
the diagonal functional. -/
theorem exists_not_isNilpotentSection_specialLinear :
    ∃ (A : LocalSystemPoint
      ((Spec (CommRingCat.of (LaurentPolynomial ℚ))).asOver (Spec (CommRingCat.of ℚ)))
      ((Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver (Spec (CommRingCat.of ℚ))))
      (s : A.horizontalSections (coadjointComodule ℚ (SpecialLinearFunctions ℚ 2))),
        ¬ A.IsNilpotentSection s := by
  let S := (algSpec (CommRingCat.of ℚ)).obj (op (ConnectionFamilySanity.ground ℚ))
  let Y := SchemeTorsor.ConnectionSanity.gm ℚ ⊗ S
  obtain ⟨t, hz, ht⟩ := exists_horizontal_orbit (k := ℚ) (H := SL2)
    (X := SchemeTorsor.ConnectionSanity.gm ℚ) (S := S)
    (A := CommRingCat.of (ConnectionFamilySanity.ground ℚ)) (𝟙 S.left)
    (coadjointComodule ℚ SL2) (entryForm 0 0)
  refine ⟨sysSpecial, ⟨t, (mem_horizontalSections_iff sysSpecial _ t).2 ht⟩, fun h => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_value_groupFn (H := SL2) Y
    (CartesianMonoidalCategory.lift η[SchemeTorsor.ConnectionSanity.gm ℚ]
      (ConnectionFamilySanity.groundPoint ℚ))
  refine diagonal_not_isNilpotentCoadjoint ((congrArg (fun z => HopfAlgebra.IsNilpotentCoadjoint
    (show ℚ ⊗[ℚ] Module.Dual ℚ (PointDerivation ℚ SL2) from z))
      (rTensor_groupFn_orbitTensor hψ (coadjointComodule ℚ SL2) (entryForm 0 0))).mp ?_)
  refine isNilpotentCoadjoint_map ψ ?_
  exact (congrArg (fun z => HopfAlgebra.IsNilpotentCoadjoint
      (show totalSections Y.hom (trivialTorsor (H := SL2) Y).proj.left ⊤ ⊗[ℚ]
        Module.Dual ℚ (PointDerivation ℚ SL2) from z)) hz).mp h

end SpecialLinear

end ClassicalLanglands.AssociatedDeRhamSanity

end
