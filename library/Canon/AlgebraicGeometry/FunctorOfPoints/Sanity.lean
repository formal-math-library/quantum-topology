import Canon.AlgebraicGeometry.FunctorOfPoints
import Canon.AlgebraicGeometry.FunctorOfPoints.Scheme
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

namespace AlgebraicGeometry.FunctorOfPoints.Sanity

universe v u

open CategoryTheory Opposite TopologicalSpace

variable {R : Type u} [CommRing R]

/-- A ring map from a field to a field kills only `0`. -/
theorem map_eq_zero_iff_of_isField {F L G : Type*} [CommRing F] [CommRing L] [FunLike G F L]
    [RingHomClass G F L] (hF : IsField F) (hL : IsField L) (i : G) (x : F) :
    i x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  by_contra hx
  obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx
  have := hL.nontrivial
  have h' := congrArg i hy
  rw [map_mul, map_one, h, zero_mul] at h'
  exact zero_ne_one h'

/-- In a field an ideal is the whole ring exactly when it is nonzero. -/
theorem ideal_eq_top_iff_ne_bot_of_isField {F : Type*} [CommRing F] (hF : IsField F)
    (J : Ideal F) : J = ⊤ ↔ J ≠ ⊥ := by
  have := hF.nontrivial
  refine ⟨fun h => h ▸ top_ne_bot, fun h => ?_⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx0
  exact Ideal.eq_top_of_isUnit_mem _ hx (IsUnit.of_mul_eq_one _ hy)

/-- The kernel of a field-valued point `g : B → F` of `Spec B`, a prime ideal of `B`. -/
def kerPoint {B : CommAlgCat.{v} R} (q : FieldPoint (coyoneda.obj (op B))) : PrimeSpectrum B :=
  ⟨RingHom.ker q.2.hom, by have := q.1.2.isDomain; exact RingHom.ker_isPrime _⟩

/-- Field-valued points that agree after a common field extension have the same kernel. -/
theorem kerPoint_eq_of_rel {B : CommAlgCat.{v} R} {p q : FieldPoint (coyoneda.obj (op B))}
    (h : FieldPoint.Rel _ p q) : kerPoint p = kerPoint q := by
  obtain ⟨L, hL, i, j, hij⟩ := h
  have hij' : p.2 ≫ i = q.2 ≫ j := hij
  refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
  have key : i.hom (p.2.hom a) = j.hom (q.2.hom a) := by
    simpa only [CommAlgCat.hom_comp, AlgHom.comp_apply] using congrArg (fun f => f.hom a) hij'
  change p.2.hom a = 0 ↔ q.2.hom a = 0
  rw [← map_eq_zero_iff_of_isField p.1.2 hL i.hom, ← map_eq_zero_iff_of_isField q.1.2 hL j.hom,
    key]

/-- The kernel map `|Spec B| → PrimeSpectrum B`. -/
def kerMap (B : CommAlgCat.{v} R) : GeometricPoint (coyoneda.obj (op B)) → PrimeSpectrum B :=
  Quot.lift kerPoint fun _ _ h => kerPoint_eq_of_rel h

/-- The field-valued point `B → κ(p)` of `Spec B` at the residue field of a prime `p`. -/
noncomputable def residuePoint {B : CommAlgCat.{v} R} (p : PrimeSpectrum B) :
    FieldPoint (coyoneda.obj (op B)) :=
  ⟨⟨CommAlgCat.of R p.asIdeal.ResidueField, Field.toIsField _⟩,
    CommAlgCat.ofHom (IsScalarTower.toAlgHom R B p.asIdeal.ResidueField)⟩

/-- The kernel of `B → κ(p)` is `p`. -/
theorem kerPoint_residuePoint {B : CommAlgCat.{v} R} (p : PrimeSpectrum B) :
    kerPoint (residuePoint p) = p :=
  PrimeSpectrum.ext (Ideal.ext fun a => by
    change (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B p.asIdeal.ResidueField)).hom a = 0 ↔ _
    simp only [ConcreteCategory.hom_ofHom, IsScalarTower.coe_toAlgHom',
      Ideal.algebraMap_residueField_eq_zero])

/-- Every field-valued point `g : B → F` agrees with `B → κ(ker g)` after the extension
`κ(ker g) → F`. -/
theorem rel_residuePoint_kerPoint {B : CommAlgCat.{v} R} (q : FieldPoint (coyoneda.obj (op B))) :
    FieldPoint.Rel _ (residuePoint (kerPoint q)) q := by
  obtain ⟨⟨F, hF⟩, g⟩ := q
  have hunit : (kerPoint ⟨⟨F, hF⟩, g⟩).asIdeal.primeCompl ≤ (IsUnit.submonoid F).comap g.hom := by
    intro a ha
    have ha' : g.hom a ≠ 0 := fun h => ha (RingHom.mem_ker.2 h)
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel ha'
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    exact IsUnit.of_mul_eq_one _ hb
  refine ⟨F, hF, CommAlgCat.ofHom
    (Ideal.ResidueField.liftₐ (kerPoint ⟨⟨F, hF⟩, g⟩).asIdeal g.hom le_rfl hunit), 𝟙 F, ?_⟩
  have h : (residuePoint (kerPoint ⟨⟨F, hF⟩, g⟩)).2 ≫ CommAlgCat.ofHom
      (Ideal.ResidueField.liftₐ (kerPoint ⟨⟨F, hF⟩, g⟩).asIdeal g.hom le_rfl hunit) = g ≫ 𝟙 F := by
    ext b
    simp only [residuePoint, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, CommAlgCat.hom_id,
      AlgHom.comp_apply, AlgHom.id_apply, IsScalarTower.coe_toAlgHom']
    exact Ideal.ResidueField.liftₐ_algebraMap (kerPoint ⟨⟨F, hF⟩, g⟩).asIdeal g.hom le_rfl hunit b
  exact h

/-- The subfunctor `U_I ⊆ Spec B` of the maps `f` with `f(I)A = A`. -/
def zariskiOpenSub {B : CommAlgCat.{v} R} (I : Ideal B) : Subfunctor (coyoneda.obj (op B)) where
  obj A := {f | Ideal.map f.hom I = ⊤}
  map {_ _} g f hf := by
    have hf' : Ideal.map f.hom I = ⊤ := hf
    change Ideal.map (f ≫ g).hom I = ⊤
    rw [CommAlgCat.hom_comp, ← Ideal.map_mapₐ, hf', Ideal.map_top]

/-- `U_I` satisfies the open-subfunctor condition of the topology on `|Spec B|`. -/
theorem zariskiOpenSub_isOpen {B : CommAlgCat.{v} R} (I : Ideal B) :
    ∀ (C : CommAlgCat.{v} R) (x : (coyoneda.obj (op B)).obj C), ∃ J : Ideal C,
      ∀ (A : CommAlgCat.{v} R) (f : C ⟶ A),
        (coyoneda.obj (op B)).map f x ∈ (zariskiOpenSub I).obj A ↔ Ideal.map f.hom J = ⊤ := by
  intro C x
  refine ⟨Ideal.map x.hom I, fun A f => ?_⟩
  change Ideal.map (x ≫ f).hom I = ⊤ ↔ _
  rw [CommAlgCat.hom_comp, ← Ideal.map_mapₐ]

/-- A field-valued point lies in `U_I` exactly when its kernel does not contain `I`. -/
theorem mem_zariskiOpenSub_iff {B : CommAlgCat.{v} R} (I : Ideal B)
    (q : FieldPoint (coyoneda.obj (op B))) :
    q.2 ∈ (zariskiOpenSub I).obj q.1.1 ↔ ¬ I ≤ (kerPoint q).asIdeal := by
  change Ideal.map q.2.hom I = ⊤ ↔ ¬ I ≤ RingHom.ker q.2.hom
  rw [ideal_eq_top_iff_ne_bot_of_isField q.1.2, Ne, Ideal.map_eq_bot_iff_le_ker]

/-- `|U_I|` is the set of geometric points whose kernel does not contain `I`. -/
theorem geometricSet_zariskiOpenSub {B : CommAlgCat.{v} R} (I : Ideal B) :
    geometricSet (zariskiOpenSub I) = {P | ¬ I ≤ (kerMap B P).asIdeal} := by
  ext P
  obtain ⟨q, rfl⟩ := Quot.exists_rep P
  constructor
  · rintro ⟨q', hq', hmem⟩
    rw [← hq']
    exact (mem_zariskiOpenSub_iff I q').1 hmem
  · intro h
    exact ⟨q, rfl, (mem_zariskiOpenSub_iff I q).2 h⟩

/-- The kernel map `|Spec B| → PrimeSpectrum B` is continuous. -/
theorem continuous_kerMap (B : CommAlgCat.{v} R) : Continuous (kerMap B) := by
  rw [continuous_def]
  intro U hU
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff U).1 hU
  have hU' : U = {p | ¬ Ideal.span s ≤ p.asIdeal} := by
    ext p
    rw [Set.mem_ofPred_eq, Ideal.span_le, ← PrimeSpectrum.mem_zeroLocus, ← hs,
      Set.mem_compl_iff, not_not]
  have hpre : kerMap B ⁻¹' U = geometricSet (zariskiOpenSub (Ideal.span s)) := by
    rw [geometricSet_zariskiOpenSub, hU']
    rfl
  rw [hpre]
  exact isOpen_generateFrom_of_mem ⟨zariskiOpenSub _, zariskiOpenSub_isOpen _, rfl⟩

/-- The map `PrimeSpectrum B → |Spec B|`, `p ↦ [B → κ(p)]`. -/
noncomputable def residueMap (B : CommAlgCat.{v} R) :
    PrimeSpectrum B → GeometricPoint (coyoneda.obj (op B)) :=
  fun p => Quot.mk _ (residuePoint p)

/-- The map `p ↦ [B → κ(p)]` is continuous. -/
theorem continuous_residueMap (B : CommAlgCat.{v} R) : Continuous (residueMap B) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro S ⟨U, hU, rfl⟩
  obtain ⟨I, hI⟩ := hU B (𝟙 B)
  have key : ∀ (A : CommAlgCat.{v} R) (f : (coyoneda.obj (op B)).obj A),
      f ∈ U.obj A ↔ f ∈ (zariskiOpenSub I).obj A := fun A f => by
    have h := hI A f
    have e : (coyoneda.obj (op B)).map f (𝟙 B) = f := Category.id_comp f
    rw [e] at h
    exact h
  have hUI : geometricSet U = geometricSet (zariskiOpenSub I) := by
    ext P
    exact exists_congr fun q => and_congr_right fun _ => key _ _
  rw [hUI, geometricSet_zariskiOpenSub]
  convert (PrimeSpectrum.isClosed_zeroLocus (I : Set B)).isOpen_compl using 1
  ext p
  change ¬ I ≤ (kerPoint (residuePoint p)).asIdeal ↔ _
  rw [kerPoint_residuePoint, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe]

/-- The homeomorphism `|Spec B| ≅ PrimeSpectrum B`, `[g : B → F] ↦ ker g`. -/
noncomputable def specHomeomorph (B : CommAlgCat.{v} R) :
    GeometricPoint (coyoneda.obj (op B)) ≃ₜ PrimeSpectrum B where
  toFun := kerMap B
  invFun := residueMap B
  left_inv P := by
    obtain ⟨q, rfl⟩ := Quot.exists_rep P
    exact Quot.sound (rel_residuePoint_kerPoint q)
  right_inv p := kerPoint_residuePoint p
  continuous_toFun := continuous_kerMap B
  continuous_invFun := continuous_residueMap B

/-- For `X = Spec B` the geometric space `|X|` is homeomorphic to the prime spectrum of
`B`, by the map sending the class of `g : B → F` to `ker g`. -/
theorem geometricPoint_spec_homeomorph (B : CommAlgCat.{v} R) :
    ∃ e : GeometricPoint (coyoneda.obj (op B)) ≃ₜ PrimeSpectrum B,
      ∀ q : FieldPoint (coyoneda.obj (op B)), (e (Quot.mk _ q)).asIdeal = RingHom.ker q.2.hom :=
  ⟨specHomeomorph B, fun _ => rfl⟩

/-- Degenerate case: `Spec` of the zero ring has no geometric points, so `|Spec 0|` is empty. -/
theorem isEmpty_geometricPoint_spec_zero :
    IsEmpty (GeometricPoint (coyoneda.obj (op (CommAlgCat.of R PUnit.{v + 1})))) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨⟨⟨F, hF⟩, g⟩, -⟩ := Quot.exists_rep P
  have := hF.nontrivial
  have h : (1 : F) = 0 := calc
    (1 : F) = g.hom 1 := (map_one g.hom).symm
    _ = g.hom 0 := congrArg g.hom (Subsingleton.elim _ _)
    _ = 0 := map_zero g.hom
  exact one_ne_zero h

/-- Yoneda: a map `x : Spec B → X` sends `f : B → A` to `X(f)` of the element of `X(B)` it
corresponds to. -/
theorem app_eq_map_coyonedaEquiv {X : CommAlgCat.{v} R ⥤ Type v} {B : CommAlgCat.{v} R}
    (x : coyoneda.obj (op B) ⟶ X) (A : CommAlgCat.{v} R) (f : B ⟶ A) :
    x.app A f = X.map f (coyonedaEquiv x) := by
  rw [coyonedaEquiv_naturality, coyonedaEquiv_apply]
  rfl

/-- Agreement: the open-subfunctor condition written inline in the topology on `GeometricPoint X`
is `IsOpenSubfunctor` of `Canon.AlgebraicGeometry.FunctorOfPoints.Scheme`. -/
theorem inline_iff_isOpenSubfunctor {X : CommAlgCat.{v} R ⥤ Type v} (U : Subfunctor X) :
    (∀ (B : CommAlgCat.{v} R) (x : X.obj B), ∃ I : Ideal B,
      ∀ (A : CommAlgCat.{v} R) (f : B ⟶ A), X.map f x ∈ U.obj A ↔ Ideal.map f.hom I = ⊤) ↔
    IsOpenSubfunctor U := by
  constructor
  · intro h B x
    obtain ⟨I, hI⟩ := h B (coyonedaEquiv x)
    refine ⟨I, ?_⟩
    ext A f
    change x.app A f ∈ U.obj A ↔ Ideal.map f.hom I = ⊤
    rw [app_eq_map_coyonedaEquiv, hI A f]
  · intro h B x
    obtain ⟨I, hI⟩ := h B (coyonedaEquiv.symm x)
    refine ⟨I, fun A f => ?_⟩
    have := congrArg (fun P : Subfunctor (coyoneda.obj (op B)) => f ∈ P.obj A) hI
    change ((coyonedaEquiv.symm x).app A f ∈ U.obj A) = (Ideal.map f.hom I = ⊤) at this
    rw [app_eq_map_coyonedaEquiv, Equiv.apply_symm_apply] at this
    exact Iff.of_eq this

/-- The stalk of the structure sheaf of `Spec B` at the prime `p` is the localization
`B_p`, as a `B`-algebra. -/
theorem structureSheaf_stalk_algEquiv (B : Type u) [CommRing B] (p : PrimeSpectrum B) :
    Nonempty ((Spec.structureSheaf B).presheaf.stalk p ≃ₐ[B] Localization.AtPrime p.asIdeal) :=
  ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩

/-- Agreement with Mathlib: a locally ringed space has a cover by prime ideal spectra exactly when
it is the underlying locally ringed space of a scheme. -/
theorem hasCoverByPrimeSpectra_iff_exists_scheme (Y : LocallyRingedSpace.{v}) :
    Y.HasCoverByPrimeSpectra ↔ ∃ X : Scheme.{v}, X.toLocallyRingedSpace = Y := by
  constructor
  · rintro ⟨ι, V, hV, hB⟩
    refine ⟨{ toLocallyRingedSpace := Y, local_affine := fun y => ?_ }, rfl⟩
    have hy : y ∈ iSup V := by rw [hV]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
    obtain ⟨B, ⟨e⟩⟩ := hB i
    exact ⟨⟨V i, hi⟩, B, ⟨e⟩⟩
  · rintro ⟨X, rfl⟩
    choose U B e using X.local_affine
    refine ⟨_, fun x => (U x).1, ?_, fun x => ⟨B x, e x⟩⟩
    exact eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, (U x).2⟩

/-- Standard example: `Spec B` has a cover by prime ideal spectra with the single member
`Spec B` itself. -/
theorem hasCoverByPrimeSpectra_spec (B : CommRingCat.{v}) :
    (Spec.toLocallyRingedSpace.obj (op B)).HasCoverByPrimeSpectra :=
  ⟨PUnit, fun _ => ⊤, iSup_const, fun _ => ⟨B, ⟨LocallyRingedSpace.restrictTopIso _⟩⟩⟩

/-- Degenerate case: the empty locally ringed space has a cover by prime ideal spectra, with the
empty family of opens. -/
theorem hasCoverByPrimeSpectra_empty :
    Scheme.empty.{v}.toLocallyRingedSpace.HasCoverByPrimeSpectra :=
  ⟨PEmpty, PEmpty.elim, eq_top_iff.2 fun x => PEmpty.elim x, fun i => PEmpty.elim i⟩

end AlgebraicGeometry.FunctorOfPoints.Sanity
