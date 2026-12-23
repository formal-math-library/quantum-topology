/-
Tests for connections on torsors.
-/
import Canon.ClassicalLanglands.TorsorConnection
import Canon.ClassicalLanglands.DiagonalNeighbourhood.Sanity
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for connections on torsors

* connections on the trivial torsor are the maps `g` from the first neighbourhood of the diagonal
  to the group that are `1` on the diagonal, and a map `c : X ⟶ G` carries `g` to `g'` exactly
  when `g' * snd^* c = fst^* c * g`;
* a connection over a point is unique;
* for the multiplicative group on itself there are two different connections on the trivial
  torsor, isomorphic by a gauge transformation but not by the identity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SchemeTorsor.ConnectionSanity

open Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag firstDiag_firstFst
  firstDiag_firstSnd)

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {X N : Over B}

set_option backward.isDefEq.respectTransparency false

lemma trivial_act : (trivial G N).act =
    lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) :=
  rfl

/-- The map `(n, h) ↦ (n, g n * h)`. -/
def translateMap (g : N ⟶ G) : N ⊗ G ⟶ N ⊗ G :=
  lift (fst N G) ((fst N G ≫ g) * snd N G)

@[reassoc (attr := simp)]
lemma translateMap_fst (g : N ⟶ G) : translateMap g ≫ fst N G = fst N G :=
  lift_fst _ _

@[reassoc (attr := simp)]
lemma translateMap_snd (g : N ⟶ G) : translateMap g ≫ snd N G = (fst N G ≫ g) * snd N G :=
  lift_snd _ _

lemma translateMap_comp (g h : N ⟶ G) : translateMap g ≫ translateMap h = translateMap (h * g) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [MonObj.comp_mul, mul_assoc]

lemma translateMap_one : translateMap (1 : N ⟶ G) = 𝟙 (N ⊗ G) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]

/-- Left translation by a map to the group, as an automorphism of the trivial torsor. -/
def translate (g : N ⟶ G) : trivial G N ≅ trivial G N :=
  isoMk ⟨translateMap g, translateMap g⁻¹,
    (translateMap_comp g g⁻¹).trans ((congrArg translateMap (inv_mul_cancel g)).trans
      translateMap_one),
    (translateMap_comp g⁻¹ g).trans ((congrArg translateMap (mul_inv_cancel g)).trans
      translateMap_one)⟩ (translateMap_fst g) (by
      change (trivial G N).act ≫ translateMap g = _ ≫ (trivial G N).act
      rw [trivial_act]
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [translateMap, trivial, MonObj.comp_mul, mul_assoc])

/-- The value at the identity section of a map of trivial torsors. -/
def value (φ : trivial G N ⟶ trivial G N) : N ⟶ G :=
  lift (𝟙 N) 1 ≫ φ.hom ≫ snd N G

lemma value_translate (g : N ⟶ G) : value (translate g).hom = g := by
  change lift (𝟙 N) 1 ≫ translateMap g ≫ snd N G = g
  simp [MonObj.comp_mul]

lemma eq_translate (φ : trivial G N ⟶ trivial G N) : φ = (translate (value φ)).hom := by
  have hp : φ.hom ≫ fst N G = fst N G := φ.hom_proj
  have hi : lift (lift (fst N G) 1) (snd N G) ≫ (trivial G N).act = 𝟙 (N ⊗ G) := by
    rw [trivial_act]
    apply CartesianMonoidalCategory.hom_ext <;> simp [trivial, MonObj.comp_mul]
  have he : lift (fst N G) (1 : N ⊗ G ⟶ G) = fst N G ≫ lift (𝟙 N) 1 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]
  have ha := lift (lift (fst N G) 1) (snd N G) ≫= φ.act_hom
  rw [reassoc_of% hi] at ha
  refine SchemeTorsor.hom_ext (ha.trans ?_)
  change _ = translateMap (value φ)
  rw [trivial_act]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [trivial, translateMap, hp, Category.assoc, lift_fst, lift_fst_assoc,
      comp_lift_assoc]
  · simp only [trivial, translateMap, value, MonObj.comp_mul, Category.assoc, lift_fst_assoc,
      lift_snd, comp_lift_assoc, Category.comp_id, MonObj.comp_one]

/-- The inverse image of the trivial torsor is trivial. -/
def incl (p : N ⟶ X) : trivial G N ≅ (trivial G X).pullback p :=
  isoPullback (P := trivial G X) (f := p) (lift (fst N G ≫ p) (snd N G)) (isPullback_map_fst p G)
    (by
      rw [trivial_act, trivial_act]
      apply CartesianMonoidalCategory.hom_ext <;> simp [trivial, MonObj.comp_mul])

@[reassoc]
lemma incl_fst (p : N ⟶ X) :
    (incl (G := G) p).hom.hom ≫ (trivial G X).pullbackFst p = lift (fst N G ≫ p) (snd N G) :=
  isoPullback_hom_fst _ _ _

@[reassoc]
lemma incl_proj (p : N ⟶ X) :
    (incl (G := G) p).hom.hom ≫ ((trivial G X).pullback p).proj = fst N G :=
  (incl p).hom.hom_proj

lemma pullbackMap_translate (p : N ⟶ X) (c : X ⟶ G) :
    (incl p).hom ≫ pullbackMap p (translate c).hom = (translate (p ≫ c)).hom ≫ (incl p).hom := by
  apply SchemeTorsor.hom_ext
  apply ((trivial G X).isPullback_pullbackFst p).hom_ext
  · simp only [comp_hom, Category.assoc, pullbackMap_fst, incl_fst]
    change (incl p).hom.hom ≫ _ ≫ translateMap c = translateMap (p ≫ c) ≫ _
    rw [incl_fst_assoc]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [translateMap, trivial, MonObj.comp_mul]
  · simp only [comp_hom, Category.assoc, Hom.hom_proj]

lemma lift_incl (d : X ⟶ N) (p : N ⟶ X) (h : d ≫ p = 𝟙 X) :
    lift (fst X G ≫ d) (snd X G) ≫ (incl p).hom.hom =
      (trivial G X).sectionLift d p h := by
  apply ((trivial G X).isPullback_pullbackFst p).hom_ext
  · rw [Category.assoc, incl_fst, sectionLift_fst]
    apply CartesianMonoidalCategory.hom_ext <;> simp [trivial, h]
  · rw [Category.assoc, incl_proj, sectionLift_proj]
    simp [trivial]

section Connection

variable [IsSeparated X.hom]

lemma isoHom_eq (g : firstOver X ⟶ G) :
    (trivial G X).sectionLift (firstDiag X) (firstSnd X) (firstDiag_firstSnd X) ≫
        ((incl (firstSnd X)).symm ≪≫ translate g ≪≫ incl (firstFst X)).hom.hom =
      lift (fst X G ≫ firstDiag X) (snd X G) ≫ translateMap g ≫ (incl (firstFst X)).hom.hom := by
  rw [← lift_incl]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_hom, Category.assoc]
  rw [← reassoc_of% comp_hom, Iso.hom_inv_id, id_hom, Category.id_comp]
  rfl

/-- The connection on the trivial torsor of a map to the group that is `1` on the diagonal. -/
def ofMap (g : firstOver X ⟶ G) (hg : firstDiag X ≫ g = 1) : (trivial G X).Connection where
  iso := (incl (firstSnd X)).symm ≪≫ translate g ≪≫ incl (firstFst X)
  iso_diag := by
    rw [isoHom_eq, ← lift_incl, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [translateMap, MonObj.comp_mul, MonObj.comp_one, hg]

/-- The map to the group of a connection on the trivial torsor. -/
def toMap (γ : (trivial G X).Connection) : firstOver X ⟶ G :=
  value ((incl (firstSnd X)).hom ≫ γ.iso.hom ≫ (incl (firstFst X)).inv)

lemma iso_eq (γ : (trivial G X).Connection) :
    γ.iso = (incl (firstSnd X)).symm ≪≫ translate (toMap γ) ≪≫ incl (firstFst X) := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, toMap, ← eq_translate]
  simp

/-- The map of a connection is `1` on the diagonal. -/
theorem firstDiag_toMap (γ : (trivial G X).Connection) : firstDiag X ≫ toMap γ = 1 := by
  have h := γ.iso_diag
  rw [iso_eq γ, isoHom_eq, ← lift_incl] at h
  have h' := congrArg (fun t => lift (𝟙 X) (1 : X ⟶ G) ≫ t ≫
    (incl (firstFst X)).inv.hom ≫ snd _ G) h
  simp only [Category.assoc] at h'
  rw [← reassoc_of% comp_hom, Iso.hom_inv_id, id_hom, Category.id_comp] at h'
  simpa [translateMap, trivial, MonObj.comp_mul, MonObj.comp_one] using h'

/-- Connections on the trivial torsor are the maps to the group that are `1` on the diagonal. -/
theorem bijective_toMap :
    Function.Bijective fun γ : (trivial G X).Connection =>
      (⟨toMap γ, firstDiag_toMap γ⟩ : {g : firstOver X ⟶ G // firstDiag X ≫ g = 1}) := by
  refine ⟨fun γ δ h => Connection.ext ?_, fun g => ⟨ofMap g.1 g.2, Subtype.ext ?_⟩⟩
  · rw [iso_eq γ, iso_eq δ, show toMap γ = toMap δ from congrArg Subtype.val h]
  · simp [toMap, ofMap, value_translate]

/-- A map `c` to the group carries one connection to another exactly by the gauge rule. -/
theorem gauge_iff (c : X ⟶ G) (g g' : firstOver X ⟶ G) (hg : firstDiag X ≫ g = 1)
    (hg' : firstDiag X ≫ g' = 1) :
    (∃ φ : (⟨_, ofMap g hg⟩ : TorsorWithConnection G X) ⟶ ⟨_, ofMap g' hg'⟩,
        φ.toTorsorHom = (translate c).hom) ↔
      g' * (firstSnd X ≫ c) = (firstFst X ≫ c) * g := by
  have h₁ : pullbackMap (firstSnd X) (translate c).hom =
      (incl (firstSnd X)).inv ≫ (translate (firstSnd X ≫ c)).hom ≫ (incl (firstSnd X)).hom := by
    rw [← pullbackMap_translate, Iso.inv_hom_id_assoc]
  have h₂ : pullbackMap (firstFst X) (translate c).hom =
      (incl (firstFst X)).inv ≫ (translate (firstFst X ≫ c)).hom ≫ (incl (firstFst X)).hom := by
    rw [← pullbackMap_translate, Iso.inv_hom_id_assoc]
  have key : ∀ a b : firstOver X ⟶ G, (translate a).hom ≫ (translate b).hom =
      (translate (b * a)).hom := fun a b => SchemeTorsor.hom_ext (translateMap_comp a b)
  constructor
  · rintro ⟨φ, hφ⟩
    have h := φ.comm
    rw [hφ, h₁, h₂] at h
    simp only [ofMap, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
      cancel_epi] at h
    rw [← Category.assoc, ← Category.assoc, cancel_mono, key, key] at h
    simpa [value_translate] using congrArg value h
  · intro h
    refine ⟨⟨(translate c).hom, ?_⟩, rfl⟩
    rw [h₁, h₂]
    simp only [ofMap, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
      cancel_epi]
    rw [← Category.assoc, ← Category.assoc, cancel_mono, key, key, h]

end Connection

instance : IsSeparated (𝟙_ (Over B)).hom :=
  inferInstanceAs (IsSeparated (𝟙 B))

/-- The first neighbourhood of the diagonal of the base is the base. -/
theorem isIso_firstDiag_unit : IsIso (firstDiag (𝟙_ (Over B))) := by
  have : IsIso (𝟙_ (Over B)).hom := inferInstanceAs (IsIso (𝟙 B))
  have := Scheme.diagonalNeighbourhood.Sanity.isIso_diag_of_mono (𝟙_ (Over B)).hom 1
  have : IsIso ((Over.forget B).map (firstDiag (𝟙_ (Over B)))) := this
  exact isIso_of_reflects_iso _ (Over.forget B)

/-- Over a point a connection on the trivial torsor is unique. -/
theorem subsingleton_connection_unit :
    Subsingleton (trivial G (𝟙_ (Over B))).Connection := by
  have := isIso_firstDiag_unit (B := B)
  refine ⟨fun γ δ => bijective_toMap.1 (Subtype.ext ?_)⟩
  change toMap γ = toMap δ
  rw [← cancel_epi (firstDiag (𝟙_ (Over B))), firstDiag_toMap, firstDiag_toMap]

/-- The trivial torsor has a connection. -/
theorem nonempty_connection [IsSeparated X.hom] : Nonempty (trivial G X).Connection :=
  ⟨ofMap 1 (MonObj.comp_one _)⟩

section Multiplicative

variable (k : Type u) [Field k]

/-- The multiplicative group. -/
abbrev gm : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (LaurentPolynomial k))).asOver (Spec (CommRingCat.of k))

instance : Flat (gm k).hom := by
  change Flat (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

instance : LocallyOfFinitePresentation (gm k).hom := by
  change LocallyOfFinitePresentation (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.2
    (Algebra.FinitePresentation.of_finiteType.1 inferInstance)

instance : IsSeparated (gm k).hom :=
  inferInstanceAs (IsSeparated (Spec.map _))

/-- The dual number `1 + ε`, as a unit. -/
def oneAddEps : (DualNumber k)ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by rw [← add_sub_cancel_right (1 : DualNumber k) 0]; simp [add_mul, mul_sub]
  inv_val := by simp [sub_mul, mul_add]

/-- The pair of infinitesimally close points `(1, 1 + ε)` of the multiplicative group. -/
def pair : LaurentPolynomial k ⊗[k] LaurentPolynomial k →ₐ[k] DualNumber k :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k (LaurentPolynomial k)))
    (AddMonoidAlgebra.lift k (DualNumber k) ℤ
      ((Units.coeHom _).comp (zpowersHom _ (oneAddEps k))))
    fun _ _ => Commute.all _ _

lemma pair_fst (n : ℤ) : pair k (LaurentPolynomial.T n ⊗ₜ 1) = 1 := by
  simp only [pair, Algebra.TensorProduct.lift_tmul, map_one, mul_one, AlgHom.comp_apply,
    Algebra.ofId_apply, LaurentPolynomial.counit_T, Bialgebra.counitAlgHom_apply]

lemma pair_snd (n : ℤ) :
    pair k (1 ⊗ₜ LaurentPolynomial.T n) = ((oneAddEps k ^ n : (DualNumber k)ˣ) : DualNumber k) := by
  simp only [pair, Algebra.TensorProduct.lift_tmul, map_one, one_mul, LaurentPolynomial.T,
    AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, zpowersHom_apply,
    Units.coeHom_apply, toAdd_ofAdd]

lemma ideal_sq_le_ker_pair :
    KaehlerDifferential.ideal k (LaurentPolynomial k) ^ 2 ≤ RingHom.ker (pair k).toRingHom := by
  have hJ : (KaehlerDifferential.ideal k (LaurentPolynomial k)).map (pair k).toRingHom ≤
      RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    have h : (TrivSqZeroExt.fstHom k k k).comp (pair k) =
        (Bialgebra.counitAlgHom k (LaurentPolynomial k)).comp
          (Algebra.TensorProduct.lmul' k) := by
      ext n
      · simp [pair, Algebra.ofId_apply]
      · change (pair k ((1 : LaurentPolynomial k) ⊗ₜ LaurentPolynomial.T n)).fst =
          Bialgebra.counitAlgHom k (LaurentPolynomial k) (1 * LaurentPolynomial.T n)
        have hu : Units.map (TrivSqZeroExt.fstHom k k k).toMonoidHom (oneAddEps k) = 1 :=
          Units.ext (by simp [oneAddEps])
        have := congrArg Units.val (map_zpow
          (Units.map (TrivSqZeroExt.fstHom k k k).toMonoidHom) (oneAddEps k) n)
        rw [hu, one_zpow] at this
        rw [pair_snd, one_mul, Bialgebra.counitAlgHom_apply, LaurentPolynomial.counit_T]
        exact this
    intro x hx
    have hx' : Algebra.TensorProduct.lmul' k x = (0 : LaurentPolynomial k) := hx
    rw [RingHom.mem_ker]
    exact (congrArg (fun t => t x) h).trans
      ((congrArg (Bialgebra.counitAlgHom k (LaurentPolynomial k)) hx').trans (map_zero _))
  intro x hx
  rw [RingHom.mem_ker]
  have h1 := Ideal.mem_map_of_mem (pair k).toRingHom hx
  rw [Ideal.map_pow] at h1
  have h2 : (pair k).toRingHom x ∈ RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom *
      RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom := by
    have h3 := Ideal.pow_right_mono hJ 2 h1
    rwa [Submodule.pow_succ, Submodule.pow_one] at h3
  rw [← Ideal.mem_bot]
  refine (Ideal.mul_le.2 fun a ha b hb => ?_) h2
  rw [Ideal.mem_bot]
  ext
  · simp [show a.fst = 0 from ha]
  · simp [show a.fst = 0 from ha, show b.fst = 0 from hb]

/-- The two projections of the first neighbourhood of the multiplicative group differ. -/
theorem firstFst_ne_firstSnd : firstFst (gm k) ≠ firstSnd (gm k) := by
  intro h
  obtain ⟨l, hl⟩ := (Scheme.diagonalNeighbourhood.Sanity.factors_iff k (LaurentPolynomial k) 1 _
    (pair k).toRingHom).2 (ideal_sq_le_ker_pair k)
  have h' := congrArg (fun t => l ≫ CommaMorphism.left t) h
  change l ≫ Scheme.diagonalNeighbourhood.fst _ 1 = l ≫ Scheme.diagonalNeighbourhood.snd _ 1 at h'
  simp only [Scheme.diagonalNeighbourhood.fst, Scheme.diagonalNeighbourhood.snd] at h'
  rw [reassoc_of% hl, reassoc_of% hl, pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd,
    ← Spec.map_comp, ← Spec.map_comp] at h'
  have h'' := congrArg (fun t => t.hom (LaurentPolynomial.T 1)) (Spec.map_injective h')
  change pair k (LaurentPolynomial.T 1 ⊗ₜ 1) = pair k (1 ⊗ₜ LaurentPolynomial.T 1) at h''
  rw [pair_fst, pair_snd] at h''
  simpa [oneAddEps] using congrArg TrivSqZeroExt.snd h''

/-- The map to the group of the gauge transform of the trivial connection by the coordinate. -/
def gaugeMap : firstOver (gm k) ⟶ gm k :=
  firstFst (gm k) * (firstSnd (gm k))⁻¹

lemma firstDiag_gaugeMap : firstDiag (gm k) ≫ gaugeMap k = 1 := by
  simp [gaugeMap, MonObj.comp_mul, GrpObj.comp_inv]

lemma gaugeMap_ne_one : gaugeMap k ≠ 1 :=
  fun h => firstFst_ne_firstSnd k (mul_inv_eq_one.1 h)

/-- The trivial connection on the multiplicative group over itself. -/
def connOne : TorsorWithConnection (gm k) (gm k) :=
  ⟨_, ofMap 1 (MonObj.comp_one _)⟩

/-- A second connection on the same torsor. -/
def connGauge : TorsorWithConnection (gm k) (gm k) :=
  ⟨_, ofMap (gaugeMap k) (firstDiag_gaugeMap k)⟩

/-- Not every connection on the trivial torsor is the trivial one. -/
theorem connection_ne : (connOne k).connection ≠ (connGauge k).connection := fun h => by
  have := congrArg toMap h
  simp [connOne, connGauge, toMap, ofMap, value_translate] at this
  exact gaugeMap_ne_one k this.symm

/-- The identity of the torsor is no map between the two. -/
theorem no_hom_identity :
    ¬ ∃ φ : connOne k ⟶ connGauge k, φ.toTorsorHom = (translate 1).hom := by
  intro h
  have := (gauge_iff 1 _ _ (MonObj.comp_one _) (firstDiag_gaugeMap k)).1 h
  simp only [MonObj.comp_one, mul_one] at this
  exact gaugeMap_ne_one k this

/-- The gauge transformation by the coordinate is one. -/
theorem hom_gauge :
    ∃ φ : connOne k ⟶ connGauge k, φ.toTorsorHom = (translate (𝟙 (gm k))).hom :=
  (gauge_iff _ _ _ (MonObj.comp_one _) (firstDiag_gaugeMap k)).2 (by simp [gaugeMap])

end Multiplicative

end AlgebraicGeometry.SchemeTorsor.ConnectionSanity

end
