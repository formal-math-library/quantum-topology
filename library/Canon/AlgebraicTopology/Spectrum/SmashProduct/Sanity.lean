import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests of suspensions, spheres and tensors of coordinate-free spectra

The maps out of `Σ^∞ X`, of `S^{-V}` and of `K ⊗ X` are the based maps from `X` to the level `0`,
the points of the level `V` and the maps from `X` to the cotensor with `K`.  The examples are the
sphere spectrum over `ℝ^∞`, the spectra `Σ^∞ S¹` and `S^{-V}` over a finite-dimensional space and
the cylinder on the sphere spectrum.  The tensor with the empty space is initial and that with a
point changes nothing; the units of the examples are neither zero nor onto, and the two ends of the
cylinder differ.
-/

universe u u' v w w'

open CategoryTheory
open OnePoint Topology

namespace CoordinateFree.Sanity

variable {U : Type u}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
variable {U' : Type u'}
  [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']

/-- Postcomposition of a map `k : Σ^∞_pre T → P` with a map `m : P → Q` of prespectra. -/
def suspensionComp {I : IndexingSet U} {T : Type v} [TopologicalSpace T] {t₀ : T}
    {P Q : Prespectrum.{u, w} I} (k : SuspensionHom t₀ P) (m : P ⟶ Q) :
    SuspensionHom t₀ Q where
  map L := (m.map L).comp (k.map L)
  map_infty L t := by rw [ContinuousMap.comp_apply, k.map_infty, m.map_base]
  map_base L s := by rw [ContinuousMap.comp_apply, k.map_base, m.map_base]
  map_structureMap L M hLM y b t := by
    rw [ContinuousMap.comp_apply, k.map_structureMap L M hLM y b t]
    exact m.map_structureMap L M hLM _

/-- The subspace `0`, regarded as an index in the set of all finite-dimensional subspaces
of `U`. -/
abbrev zeroLevel : IndexingSet.univ (U := U) :=
  ⟨⊥,
    (inferInstance :
      FiniteDimensional ℝ ↥(⊥ : Submodule ℝ U))⟩

/-- Every vector is orthogonal to the zero subspace. -/
theorem mem_zeroLevel_orthogonal (x : U) : x ∈ (zeroLevel (U := U)).1ᗮ := by
  refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
  have z_zero : z = 0 := (Submodule.mem_bot ℝ).1 hz
  rw [z_zero]
  exact inner_zero_left _

/-- The suspension spectrum of a one-point space admits at most one map to any spectrum, as an
initial object should. -/
theorem SuspensionSpectrum.subsingleton_hom_of_subsingleton {I : IndexingSet U}
    {T : Type v} [TopologicalSpace T] [Subsingleton T] {t₀ : T}
    (S : SuspensionSpectrum I t₀) (P : Spectrum.{u, w} I) :
    Subsingleton (S.spectrum ⟶ P) := by
  refine ⟨fun m n => ?_⟩
  obtain ⟨c, -, uniq⟩ := S.universal P (suspensionComp S.unit m.hom)
  have hm : m = c := uniq m fun L => rfl
  have hn : n = c := by
    refine uniq n fun L => ?_
    ext ⟨s, t⟩
    rw [Subsingleton.elim t t₀]
    simp [suspensionComp, S.unit.map_base, m.hom.map_base, n.hom.map_base]
  calc
    m = c := hm
    _ = n := hn.symm

/-- Over the full indexing set of `U`, a map `k : Σ^∞_pre T → P` is determined by the based
map `T → P_0` sending `t` to `k_0(1, t)`, where `1 ∈ S⁰` is the point other than the base point.
This is the injective half, for prespectra, of the source's `SU(Σ^∞X, Y) ≃ map_*(X, Y_0)`. -/
theorem SuspensionHom.ext_zero {T : Type v} [TopologicalSpace T] {t₀ : T}
    {P : Prespectrum.{u, w} (IndexingSet.univ (U := U))} {k l : SuspensionHom t₀ P}
    (agree : ∀ t, k.map zeroLevel (OnePoint.some 0, t) =
      l.map zeroLevel (OnePoint.some 0, t)) :
    k = l := by
  ext L ⟨s, t⟩
  induction s using OnePoint.rec with
  | infty => exact (k.map_infty L t).trans (l.map_infty L t).symm
  | coe y =>
    have perp : y.1 ∈ (zeroLevel (U := U)).1ᗮ := mem_zeroLevel_orthogonal y.1
    have spread (j : SuspensionHom t₀ P) : j.map L (OnePoint.some y, t) =
        P.structureMap zeroLevel L bot_le
          (j.map zeroLevel (OnePoint.some 0, t), OnePoint.some ⟨y.1, y.2, perp⟩) := by
      refine Eq.trans ?_ (j.map_structureMap zeroLevel L bot_le 0 ⟨y.1, y.2, perp⟩ t)
      refine congrArg (fun z : ↥L.1 => j.map L (OnePoint.some z, t)) (Subtype.ext ?_)
      simp
    rw [spread k, spread l, agree]

/-- Postcomposition of a map `k : S^{-L}_pre → P` with a map `m : P → Q` of prespectra. -/
def sphereComp {I : IndexingSet U} {L : I} {P Q : Prespectrum.{u, w} I}
    (k : SphereHom L P) (m : P ⟶ Q) : SphereHom L Q where
  map M hM := (m.map M).comp (k.map M hM)
  map_infty M hM := by rw [ContinuousMap.comp_apply, k.map_infty, m.map_base]
  map_structureMap M N hM hN s b := by
    rw [ContinuousMap.comp_apply, k.map_structureMap M N hM hN s b]
    exact m.map_structureMap M N hN _

/-- The map `S^{-L}_pre → P` attached to a point `p ∈ P_L`: at level `M` it is
`s ↦ i_{L,M}(p, s)`. -/
def sphereOfPoint {I : IndexingSet U} (P : Prespectrum.{u, w} I) (L : I)
    (p : P.space L) : SphereHom L P where
  map M hM := ⟨fun s => P.structureMap L M hM (p, s),
    (P.structureMap L M hM).continuous.comp (continuous_const.prodMk continuous_id)⟩
  map_infty M hM := P.structureMap_infty L M hM p
  map_structureMap M N hM hN s b := (P.structureMap_trans L M N hM hN p s b).symm

/-- A map `S^{-L}_pre → P` is determined by its value at the point of `(S^{-L}_pre)_L = S⁰`
other than the base point. -/
theorem SphereHom.ext_point {I : IndexingSet U} {L : I}
    {P : Prespectrum.{u, w} I} {k l : SphereHom L P}
    (agree : k.map L le_rfl (OnePoint.some 0) = l.map L le_rfl (OnePoint.some 0)) :
    k = l := by
  ext M hM s
  induction s using OnePoint.rec with
  | infty => exact (k.map_infty M hM).trans (l.map_infty M hM).symm
  | coe b =>
    have spread (j : SphereHom L P) : j.map M hM (OnePoint.some b) =
        P.structureMap L M hM (j.map L le_rfl (OnePoint.some 0), OnePoint.some b) := by
      convert j.map_structureMap L M le_rfl hM 0 b using 3
      exact Subtype.ext (zero_add b.1).symm
    rw [spread k, spread l, agree]

/-- `S^{-L}` represents the functor `P ↦ P_L`. The bijection
`SU(S^{-L}, P) ≃ P_L` evaluates a map, at level `L`, on the image of the point of `S⁰` other than
the base point. -/
theorem SphereSpectrum.bijective_eval {I : IndexingSet U} {L : I}
    (S : SphereSpectrum L) (P : Spectrum.{u, w} I) :
    Function.Bijective (fun m : S.spectrum ⟶ P =>
      m.hom.map L (S.unit.map L le_rfl (OnePoint.some 0))) := by
  constructor
  · intro m n hmn
    have same : sphereComp S.unit n.hom = sphereComp S.unit m.hom :=
      SphereHom.ext_point hmn.symm
    obtain ⟨c, -, uniq⟩ := S.universal P (sphereComp S.unit m.hom)
    have hm : m = c := uniq m fun M hM => rfl
    have hn : n = c := uniq n fun M hM => by rw [← same]; rfl
    calc
      m = c := hm
      _ = n := hn.symm
  · intro p
    obtain ⟨c, hc, -⟩ := S.universal P (sphereOfPoint P.obj L p)
    exact ⟨c, (DFunLike.congr_fun (hc L le_rfl) (OnePoint.some 0)).trans
      (P.obj.structureMap_self L p)⟩

/-- Postcomposition of a map `k : (T ⊗ R)_pre → P` with a map `m : P → Q` of prespectra. -/
def tensorComp {I : IndexingSet U} {T : Type v} [TopologicalSpace T]
    {R : Prespectrum.{u, w} I} {P Q : Prespectrum.{u, w'} I}
    (k : TensorHom T R P) (m : P ⟶ Q) : TensorHom T R Q where
  map L := (m.map L).comp (k.map L)
  map_base L t := by rw [ContinuousMap.comp_apply, k.map_base, m.map_base]
  map_structureMap L M hLM t r := by
    simp only [k.map_structureMap, m.map_structureMap, ContinuousMap.comp_apply]

/-- The tensor of a spectrum with the empty space is initial: `∅ ⊗ R = *`. -/
theorem Tensor.subsingleton_hom_of_isEmpty {I : IndexingSet U} {T : Type v}
    [TopologicalSpace T] [IsEmpty T] {R : Spectrum.{u, w} I}
    (S : Tensor T R) (P : Spectrum.{u, w'} I) :
    Subsingleton (S.spectrum ⟶ P) := by
  refine ⟨fun m n => ?_⟩
  obtain ⟨c, -, uniq⟩ := S.universal P (tensorComp S.unit m.hom)
  have hm : m = c := uniq m fun L => rfl
  have hn : n = c := uniq n fun L => ContinuousMap.ext fun z => isEmptyElim z.1
  calc
    m = c := hm
    _ = n := hn.symm

/-- The projection `(* ⊗ P)_pre → P`, which at each level is `η_L(*, p) = p`. -/
def tensorPUnitUnit {I : IndexingSet U}
    (P : Prespectrum.{u, w} I) : TensorHom PUnit.{v + 1} P P where
  map _ := ⟨fun z => z.2, continuous_snd⟩
  map_base _ _ := rfl
  map_structureMap _ _ _ _ _ := rfl

/-- The isomorphism `* ⊗ P ≅ P` in the form of a universal property: `P`, equipped with
`η_L(*, p) = p`, is a tensor of `P` with the one-point space. -/
theorem tensor_punit_universal {I : IndexingSet U} (P Q : Spectrum.{u, w} I)
    (k : TensorHom PUnit.{v + 1} P.obj Q.obj) :
    ∃! m : P ⟶ Q, ∀ L,
      (m.hom.map L).comp ((tensorPUnitUnit P.obj).map L) = k.map L := by
  refine ⟨ObjectProperty.homMk
      (⟨fun L => ContinuousMap.comp (k.map L)
          ⟨fun p => (PUnit.unit, p), continuous_const.prodMk continuous_id⟩,
        fun L => k.map_base L _,
        fun L M hLM z => k.map_structureMap L M hLM _ z⟩ :
        Prespectrum.Hom P.obj Q.obj),
    fun L => ?_, fun m hm => ?_⟩
  · ext ⟨_, p⟩
    rfl
  · refine ObjectProperty.hom_ext _ <| Prespectrum.Hom.ext <| funext fun L => ?_
    refine ContinuousMap.ext fun p => ?_
    exact DFunLike.congr_fun (hm L) (PUnit.unit, p)

/-- The cotensor of a prespectrum with the empty space is terminal: `P^∅ = *`. -/
theorem cotensor_subsingleton_hom_of_isEmpty {I : IndexingSet U}
    (P : Prespectrum.{u, w} I) (T : Type v) [TopologicalSpace T] [IsEmpty T]
    (Q : Prespectrum.{u, max v w} I) :
    Subsingleton (Q ⟶ P.cotensor T) := by
  refine ⟨fun m n => Prespectrum.Hom.ext <| funext fun L => ContinuousMap.ext fun q => ?_⟩
  exact ContinuousMap.ext fun t => isEmptyElim t

/-- The prespectra `P^*` and `P` are isomorphic, by evaluation at the unique point. -/
theorem cotensor_punit_iso {I : IndexingSet U}
    (P : Prespectrum.{u, w} I) : Nonempty (P.cotensor PUnit.{w + 1} ≅ P) :=
  ⟨{ hom :=
      ⟨fun L => (⟨fun c => c PUnit.unit, continuous_eval_const _⟩ :
          C(C(PUnit.{w + 1}, P.space L), P.space L)),
        fun _ => rfl, fun _ _ _ _ => rfl⟩
     inv :=
      ⟨fun L =>
          (⟨ContinuousMap.const _, ContinuousMap.continuous_const'⟩ :
            C(P.space L, C(PUnit.{w + 1}, P.space L))),
        fun _ => rfl, fun _ _ _ _ => rfl⟩
     hom_inv_id :=
      Prespectrum.Hom.ext <| funext fun _ =>
        ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl
     inv_hom_id :=
      Prespectrum.Hom.ext <| funext fun _ => ContinuousMap.ext fun _ => rfl }⟩

/-- The extension of `ψ : P × Q → R` to a function `OnePoint P × OnePoint Q → OnePoint R` whose
value is `∞` on the wedge, i.e. whenever one of the two coordinates is `∞`. -/
def smashExtend {P Q R : Type*} (ψ : P × Q → R)
    (z : OnePoint P × OnePoint Q) : OnePoint R :=
  z.1.elim ∞ fun x => z.2.elim ∞ fun y => (ψ (x, y) : OnePoint R)

/-- The smash extension of a continuous map `ψ` is continuous as soon as the preimage of each
closed compact set lies in a product of two closed compact sets. -/
theorem continuous_smashExtend {P Q R : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    {ψ : P × Q → R} (hψ : Continuous ψ)
    (proper : ∀ F : Set R, IsClosed F → IsCompact F → ∃ (D : Set P) (E : Set Q),
      IsClosed D ∧ IsCompact D ∧ IsClosed E ∧ IsCompact E ∧ ψ ⁻¹' F ⊆ D ×ˢ E) :
    Continuous (smashExtend ψ) := by
  -- First the points of the wedge.
  have onWedge : ∀ (s : OnePoint P) (t : OnePoint Q),
      s = ∞ ∨ t = ∞ → ContinuousAt (smashExtend ψ) (s, t) := by
    intro s t hst
    have value : smashExtend ψ (s, t) = ∞ := by
      rcases hst with rfl | rfl
      · rfl
      · induction s using OnePoint.rec <;> rfl
    rw [ContinuousAt, value, hasBasis_nhds_infty.tendsto_right_iff]
    rintro F ⟨F_closed, F_compact⟩
    obtain ⟨D, E, D_closed, D_compact, E_closed, E_compact, hDE⟩ :=
      proper F F_closed F_compact
    have offD : ((↑) '' D : Set (OnePoint P))ᶜ ∈ 𝓝 (∞ : OnePoint P) :=
      (isOpen_compl_image_coe.2 ⟨D_closed, D_compact⟩).mem_nhds infty_notMem_image_coe
    have offE : ((↑) '' E : Set (OnePoint Q))ᶜ ∈ 𝓝 (∞ : OnePoint Q) :=
      (isOpen_compl_image_coe.2 ⟨E_closed, E_compact⟩).mem_nhds infty_notMem_image_coe
    have near : ∀ᶠ z : OnePoint P × OnePoint Q in 𝓝 (s, t),
        z.1 ∈ ((↑) '' D : Set (OnePoint P))ᶜ ∨
          z.2 ∈ ((↑) '' E : Set (OnePoint Q))ᶜ := by
      rcases hst with rfl | rfl
      · exact Filter.mem_of_superset (prod_mem_nhds offD Filter.univ_mem)
          fun z hz => Or.inl hz.1
      · exact Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem offE)
          fun z hz => Or.inr hz.2
    filter_upwards [near] with ⟨a, b⟩ hab
    induction a using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      induction b using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y =>
        refine Or.inl ⟨ψ (x, y), fun inF => ?_, rfl⟩
        have inDE := hDE inF
        rcases hab with notD | notE
        · exact notD ⟨x, inDE.1, rfl⟩
        · exact notE ⟨y, inDE.2, rfl⟩
  -- Elsewhere the extension agrees locally with `ψ`.
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨s, t⟩
  induction s using OnePoint.rec with
  | infty => exact onWedge _ _ (Or.inl rfl)
  | coe x =>
    induction t using OnePoint.rec with
    | infty => exact onWedge _ _ (Or.inr rfl)
    | coe y =>
      have onPairs : ContinuousAt (fun z : P × Q => (ψ z : OnePoint R)) (x, y) :=
        (continuous_coe.comp hψ).continuousAt
      rw [ContinuousAt, nhds_prod_eq, nhds_coe_eq,
        nhds_coe_eq, Filter.prod_map_map_eq, Filter.tendsto_map'_iff,
        ← nhds_prod_eq]
      exact onPairs

/-- Addition `L × (M - L) → M`, `(y, b) ↦ y + b`, for `L ⊆ M`. -/
noncomputable def sphereAdd (I : IndexingSet U) (L M : I) (hLM : L.1 ≤ M.1) :
    ↥L.1 × ↥(M.1 ⊓ L.1ᗮ) → ↥M.1 :=
  fun z => ⟨z.1 + z.2, add_mem (hLM z.1.2) z.2.2.1⟩

/-- Continuity of the sum map `sphereAdd`. -/
theorem continuous_sphereAdd (I : IndexingSet U) (L M : I) (hLM : L.1 ≤ M.1) :
    Continuous (sphereAdd I L M hLM) := by
  have left : Continuous fun z : ↥L.1 × ↥(M.1 ⊓ L.1ᗮ) => (z.1 : U) :=
    continuous_subtype_val.comp continuous_fst
  have right : Continuous fun z : ↥L.1 × ↥(M.1 ⊓ L.1ᗮ) => (z.2 : U) :=
    continuous_subtype_val.comp continuous_snd
  exact (left.add right).subtype_mk _

/-- A compact set has its preimage under `sphereAdd` inside a product of closed balls:
as `y ⊥ b`, both `‖y‖` and `‖b‖` are at most `‖y + b‖`. -/
theorem sphereAdd_proper (I : IndexingSet U) (L M : I) (hLM : L.1 ≤ M.1)
    (F : Set ↥M.1) (_ : IsClosed F) (F_compact : IsCompact F) :
    ∃ (D : Set ↥L.1) (E : Set ↥(M.1 ⊓ L.1ᗮ)),
      IsClosed D ∧ IsCompact D ∧ IsClosed E ∧ IsCompact E ∧
        sphereAdd I L M hLM ⁻¹' F ⊆ D ×ˢ E := by
  have finL : FiniteDimensional ℝ ↥L.1 := I.finiteDimensional_of_mem _ L.2
  have finM : FiniteDimensional ℝ ↥M.1 := I.finiteDimensional_of_mem _ M.2
  have finDiff : FiniteDimensional ℝ ↥(M.1 ⊓ L.1ᗮ) :=
    Submodule.finiteDimensional_inf_left _ _
  obtain ⟨r, hr⟩ := F_compact.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 r, Metric.closedBall 0 r,
    Metric.isClosed_closedBall, isCompact_closedBall _ _,
    Metric.isClosed_closedBall, isCompact_closedBall _ _, ?_⟩
  rintro ⟨y, b⟩ hyb
  have bound : ‖(y : U) + b‖ ≤ r := by
    have inBall := hr hyb
    rwa [mem_closedBall_zero_iff] at inBall
  have pythagoras :
      ‖(y : U) + b‖ * ‖(y : U) + b‖ = ‖(y : U)‖ * ‖(y : U)‖ + ‖(b : U)‖ * ‖(b : U)‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_real <|
      Submodule.inner_right_of_mem_orthogonal y.2 b.2.2
  have sum_nonneg := norm_nonneg ((y : U) + b)
  have y_nonneg := norm_nonneg (y : U)
  have b_nonneg := norm_nonneg (b : U)
  simp only [mem_closedBall_zero_iff, Submodule.coe_norm, Set.mem_prod]
  constructor <;> nlinarith

/-- The sphere's structure map `i_{L,M} : S^L ∧ S^{M-L} → S^M`, the extension of
`(y, b) ↦ y + b`. -/
noncomputable def sphereStructure (I : IndexingSet U) (L M : I) (hLM : L.1 ≤ M.1) :
    C(OnePoint ↥L.1 × OnePoint ↥(M.1 ⊓ L.1ᗮ), OnePoint ↥M.1) where
  toFun := smashExtend (sphereAdd I L M hLM)
  continuous_toFun :=
    continuous_smashExtend (continuous_sphereAdd I L M hLM) (sphereAdd_proper I L M hLM)

/-- The sphere prespectrum `S` over an indexing set: its level at `L` is the one-point
compactification `S^L`, and its structure maps are `i_{L,M}(y, b) = y + b`. -/
noncomputable def spherePrespectrum (I : IndexingSet U) :
    Prespectrum.{u, u} I where
  space L := OnePoint ↥L.1
  base _ := ∞
  structureMap := sphereStructure I
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ s := by induction s using OnePoint.rec <;> rfl
  structureMap_self L s := by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe y => exact congrArg OnePoint.some (Subtype.ext (add_zero (y : U)))
  structureMap_trans _ _ _ _ _ s b c := by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe y => exact congrArg OnePoint.some (Subtype.ext (add_assoc (y : U) b c))

/-- The space `ℝ^∞`, realised inside `ℓ²(ℕ)` as the linear span of the standard basis
vectors `eₙ`. -/
noncomputable abbrev realInf :
    Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ
    (Set.range fun j : ℕ => lp.single 2 j (1 : ℝ))

/-- All finite-dimensional subspaces of `U = ℝ^∞`, as an indexing set. -/
noncomputable abbrev univInf :
    IndexingSet ↥realInf :=
  IndexingSet.univ

/-- The vector `e₀` of the standard basis, as an element of `ℝ^∞`. -/
noncomputable def basisZero : realInf :=
  ⟨lp.single 2 0 (1 : ℝ),
    Submodule.subset_span ⟨0, rfl⟩⟩

/-- The vector `e₀` is nonzero: its coordinate at `0` is `1`. -/
theorem basisZero_ne_zero : basisZero ≠ 0 := by
  intro vanish
  have coord := congrArg (fun x : ↥realInf => (x : lp (fun _ : ℕ => ℝ) 2) 0) vanish
  simp [basisZero] at coord

/-- **Model of `SuspensionHom`**: over `U = ℝ^∞`, the unit `η : Σ^∞_pre S⁰ → S` of the sphere
spectrum `S = Σ^∞S⁰`. Here `S⁰` is `Bool` with basepoint `false`, and `η_L(y, true) = y` while
`η_L(y, false) = η_L(∞, t) = ∞`.
The clauses with content are the levels `map`, given at every `L ∈ U` (so also for `dim L ≥ 2`),
and `map_structureMap`, which says `η_M(y + b, t) = i_{L,M}(η_L(y, t), b)` and involves `b ≠ 0`
as soon as `L ⊊ M`. The clause `map_base` is only the based-ness that the definition asks for.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, p. 18.
First theorem: `suspensionUnitSphere_represents` (maps `Σ^∞_pre S⁰ → S` correspond to based maps
`S⁰ → S_0`, with `η` going to `id`). -/
noncomputable def suspensionUnitSphere : SuspensionHom (A := univInf) false
    (spherePrespectrum univInf) where
  map L :=
    ⟨fun z => if z.2 then z.1 else ∞, continuous_prod_of_discrete_right.2 fun t => by
      cases t
      exacts [continuous_const, continuous_id]⟩
  map_infty _ t := by cases t <;> rfl
  map_base _ _ := rfl
  map_structureMap _ _ _ _ _ t := by cases t <;> rfl

/-- The nearest degenerate model: the map `Σ^∞_pre S⁰ → S` that is constant at the basepoint. -/
noncomputable def suspensionZeroSphere : SuspensionHom (A := univInf) false
    (spherePrespectrum univInf) where
  map _ := ContinuousMap.const _ ∞
  map_infty _ _ := rfl
  map_base _ _ := rfl
  map_structureMap L M hLM _ _ _ :=
    ((spherePrespectrum univInf).structureMap_base L M hLM _).symm

/-- The bijection `SU(Σ^∞X, Y) ≃ map_*(X, Y_0)` of Rezk §8.3, p. 18, on prespectra over `ℝ^∞`,
for `X = S⁰` and `Y = S`: a based map `φ : S⁰ → S_0` has the form `t ↦ k_0(1, t)` for a unique
`k : Σ^∞_pre S⁰ → S`. The identity of `S⁰ = S_0` comes from the unit `η`. -/
theorem suspensionUnitSphere_represents (φ : Bool →
    (spherePrespectrum univInf).space zeroLevel) (based : φ false = ∞) :
    ∃! k : SuspensionHom (A := univInf) false (spherePrespectrum univInf),
      ∀ t, k.map zeroLevel (OnePoint.some 0, t) = φ t := by
  -- `S_0` consists of the points `∞` and `0` only
  have dichotomy (s : (spherePrespectrum univInf).space zeroLevel) :
      s = ∞ ∨ s = OnePoint.some 0 := by
    induction s using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe y => exact Or.inr (congrArg _ (Subtype.ext ((Submodule.mem_bot ℝ).1 y.2)))
  -- hence `φ` is the zero map or the identity, and both are realised
  have realised : ∃ k : SuspensionHom (A := univInf) false (spherePrespectrum univInf),
      ∀ t, k.map zeroLevel (OnePoint.some 0, t) = φ t := by
    rcases dichotomy (φ true) with at_true | at_true
    · refine ⟨suspensionZeroSphere, fun t => ?_⟩
      cases t
      exacts [based.symm, at_true.symm]
    · refine ⟨suspensionUnitSphere, fun t => ?_⟩
      cases t
      exacts [based.symm, at_true.symm]
  obtain ⟨k, hk⟩ := realised
  refine ⟨k, hk, fun l hl => ?_⟩
  exact SuspensionHom.ext_zero fun t => (hl t).trans (hk t).symm

/-- The unit `η` corresponds to the identity under `SU(Σ^∞S⁰, S) ≃ map_*(S⁰, S_0)`: one has
`η_0(1, true) = 1`, where `1` is the non-base point of `S⁰`, that is, the vector `0` of
`0 = ℝ⁰`. -/
theorem suspensionUnitSphere_zero : suspensionUnitSphere.map zeroLevel
    (OnePoint.some 0, true) = OnePoint.some 0 :=
  rfl

/-- Separation: `η` differs from the zero map, as seen at the point `(1, true)` of level `0`. -/
theorem suspensionUnitSphere_ne_zero :
    suspensionUnitSphere ≠ suspensionZeroSphere := by
  intro same
  have values := congrArg
    (fun k : SuspensionHom (A := univInf) false (spherePrespectrum univInf) =>
      k.map zeroLevel (OnePoint.some 0, true)) same
  exact OnePoint.coe_ne_infty _ values

/-- The bijection `SU(S^{-L}, P) ≃ P_L` of Rezk §8.3, p. 18, on prespectra: a map
`S^{-L}_pre → P` amounts to a point of `P_L`, namely its value at the non-base point of
`(S^{-L}_pre)_L = S⁰`. -/
theorem sphereHom_eval_bijective {I : IndexingSet U} (L : I)
    (P : Prespectrum.{u, w} I) :
    Function.Bijective fun k : SphereHom L P => k.map L le_rfl (OnePoint.some 0) :=
  ⟨fun _ _ agree => SphereHom.ext_point agree,
    fun p => ⟨sphereOfPoint P L p, P.structureMap_self L p⟩⟩

/-- The member `ℝ e₀` of `U`, a line in `ℝ^∞`. -/
noncomputable def lineLevel :
    univInf :=
  ⟨Submodule.span ℝ {basisZero},
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton basisZero)⟩

/-- The vector `e₀`, seen in the line `ℝe₀` and hence giving a point of `S^{ℝe₀}`. -/
noncomputable def basisZeroLine :
    ↥lineLevel.1 :=
  ⟨basisZero,
    Submodule.mem_span_singleton_self basisZero⟩

/-- **Model of `SphereHom`**: over `U = ℝ^∞` and for the line `L = ℝe₀`, the map
`S^{-L}_pre → S` that classifies the point `e₀ ∈ S^L = S_L`. Explicitly,
`k_M(s) = i_{L,M}(e₀, s) = e₀ + s` for `s ∈ S^{M-L}`.
The clauses with content are `map`, given at every `M ⊇ L` (here `L ≠ 0`, and `e₀` is neither
`0` nor the basepoint), and `map_structureMap`, which says
`k_N(s + b) = i_{M,N}(k_M(s), b)` for `M ⊊ N`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, p. 18.
First theorem: `sphereHom_eval_bijective` applied to this term, with `sphereLine_eval`
identifying the corresponding point as `e₀ ∈ S_L`. Separation: it is neither the zero map, given
by the point `∞` (`sphereLine_ne_zero`), nor the map given by the origin `0 ∈ S^L`
(`sphereLine_ne_origin`). -/
noncomputable def sphereLine :
    SphereHom lineLevel (spherePrespectrum univInf) :=
  sphereOfPoint (spherePrespectrum univInf) lineLevel
    (OnePoint.some basisZeroLine)

/-- The bijection `SU(S^{-L}, S) ≃ S_L` takes `sphereLine` to the point `e₀`. -/
theorem sphereLine_eval : sphereLine.map lineLevel le_rfl (OnePoint.some 0) =
    OnePoint.some basisZeroLine :=
  (spherePrespectrum univInf).structureMap_self lineLevel
    (OnePoint.some basisZeroLine)

/-- Separation: the zero map `S^{-L}_pre → S` is different from `sphereLine`. -/
theorem sphereLine_ne_zero :
    sphereLine ≠ sphereOfPoint (spherePrespectrum univInf) lineLevel ∞ := by
  intro same
  have values := congrArg (fun k : SphereHom lineLevel (spherePrespectrum univInf) =>
    k.map lineLevel le_rfl (OnePoint.some 0)) same
  have target := (spherePrespectrum univInf).structureMap_self lineLevel ∞
  have joined := (sphereLine_eval.symm.trans values).trans target
  exact OnePoint.coe_ne_infty _ joined

/-- Separation: the map given by the origin `0 ∈ S^L` is different from `sphereLine`. -/
theorem sphereLine_ne_origin :
    sphereLine ≠
      sphereOfPoint (spherePrespectrum univInf) lineLevel (OnePoint.some 0) := by
  intro same
  have values := congrArg (fun k : SphereHom lineLevel (spherePrespectrum univInf) =>
    k.map lineLevel le_rfl (OnePoint.some 0)) same
  have target := (spherePrespectrum univInf).structureMap_self lineLevel
    (OnePoint.some 0)
  have joined := (sphereLine_eval.symm.trans values).trans target
  have vectors := OnePoint.coe_injective joined
  exact basisZero_ne_zero (congrArg Subtype.val vectors)

/-- The adjunction `SU(K ⊗ P, Q) ≃ SU(P, Q^K)` of Rezk Prop. 8.4, p. 18, on prespectra: for `K`
locally compact, currying turns maps `(K ⊗ P)_pre → Q` into maps from `P` to the cotensor
`Q^K`. -/
def tensorHomEquiv {I : IndexingSet U} {K : Type v}
    [TopologicalSpace K] [LocallyCompactSpace K] (P Q : Prespectrum.{u, v} I) :
    TensorHom K P Q ≃ (P ⟶ Q.cotensor K) where
  toFun k :=
    ⟨fun L => ((k.map L).comp ContinuousMap.prodSwap).curry,
      fun L => ContinuousMap.ext fun t => k.map_base L t,
      fun L M hLM p => ContinuousMap.ext fun t => k.map_structureMap L M hLM t p⟩
  invFun m :=
    ⟨fun L => (m.map L).uncurry.comp ContinuousMap.prodSwap,
      fun L t => DFunLike.congr_fun (F := C(K, Q.space L)) (m.map_base L) t,
      fun L M hLM t p =>
        DFunLike.congr_fun (F := C(K, Q.space M)) (m.map_structureMap L M hLM p) t⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The finite-dimensional subspaces of `ℝ^∞` that contain `e₀`, as an indexing set. -/
noncomputable def lineIndexing :
    IndexingSet ↥realInf where
  carrier := {E | FiniteDimensional ℝ E ∧ basisZero ∈ E}
  finiteDimensional_of_mem _ hE := hE.1
  exists_le F hF := by
    have finF := hF
    have finLine :
        FiniteDimensional ℝ (Submodule.span ℝ {basisZero}) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton basisZero)
    refine ⟨F ⊔ Submodule.span ℝ {basisZero}, ⟨inferInstance, ?_⟩, le_sup_left⟩
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self basisZero)

/-- The vector `e₀` belongs to each member of `lineIndexing`. -/
theorem basisZero_mem_line (E : lineIndexing) :
    basisZero ∈ E.1 :=
  E.2.2

/-- The map `L_r` of `ℝ^∞`, linear in `x`, with `L_r x = x + r⟪e₀, x⟫ e₀`. -/
noncomputable def scale (r : unitInterval) (x : ↥realInf) : ↥realInf :=
  x + ((r : ℝ) * inner ℝ basisZero x) • basisZero

/-- Since `r ≥ 0`, the map `L_r` does not decrease norms: `‖x‖ ≤ ‖L_r x‖`. -/
theorem norm_le_norm_scale (r : unitInterval) (x : ↥realInf) :
    ‖x‖ ≤ ‖scale r x‖ := by
  -- adding a vector at a non-obtuse angle does not shorten
  have grow (a b : lp (fun _ : ℕ => ℝ) 2) (c : ℝ) (hc : 0 ≤ c * inner ℝ a b) :
      ‖a‖ ≤ ‖a + c • b‖ := by
    have expand := norm_add_sq_real a (c • b)
    rw [real_inner_smul_right] at expand
    have last_nonneg := sq_nonneg ‖c • b‖
    have a_nonneg := norm_nonneg a
    have sum_nonneg := norm_nonneg (a + c • b)
    nlinarith
  have swap : inner ℝ (x : lp (fun _ : ℕ => ℝ) 2) (basisZero : lp (fun _ : ℕ => ℝ) 2) =
      inner ℝ basisZero x := by
    rw [real_inner_comm]
    rfl
  refine grow x basisZero ((r : ℝ) * inner ℝ basisZero x) ?_
  rw [swap, mul_assoc]
  exact mul_nonneg r.2.1 (mul_self_nonneg _)

/-- The maps `L_r`, jointly in `r` and the vector, restricted to a member `E` containing `e₀`. -/
noncomputable def scaleMap (E : lineIndexing) :
    unitInterval × ↥E.1 → ↥E.1 :=
  fun z => ⟨scale z.1 z.2,
    add_mem z.2.2 (Submodule.smul_mem _ _ (basisZero_mem_line E))⟩

/-- Joint continuity of `(r, x) ↦ L_r x` on `E`. -/
theorem continuous_scaleMap (E : lineIndexing) :
    Continuous (scaleMap E) := by
  have vector : Continuous fun z : unitInterval × ↥E.1 => (z.2 : ↥realInf) :=
    continuous_subtype_val.comp continuous_snd
  have time : Continuous fun z : unitInterval × ↥E.1 => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have coefficient : Continuous fun z : unitInterval × ↥E.1 =>
      (z.1 : ℝ) * inner ℝ basisZero (z.2 : ↥realInf) :=
    time.mul (continuous_const.inner vector)
  exact (vector.add (coefficient.smul continuous_const)).subtype_mk _

/-- The preimage of a compact set under `scaleMap` is contained in the product of the unit
interval with a closed ball. -/
theorem scaleMap_proper (E : lineIndexing) (F : Set ↥E.1)
    (_ : IsClosed F) (F_compact : IsCompact F) :
    ∃ (D : Set unitInterval) (B : Set ↥E.1),
      IsClosed D ∧ IsCompact D ∧ IsClosed B ∧ IsCompact B ∧
        scaleMap E ⁻¹' F ⊆ D ×ˢ B := by
  have finE : FiniteDimensional ℝ ↥E.1 :=
    lineIndexing.finiteDimensional_of_mem _ E.2
  obtain ⟨ρ, hρ⟩ := F_compact.isBounded.subset_closedBall 0
  refine ⟨Set.univ, Metric.closedBall 0 ρ, isClosed_univ, isCompact_univ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, ?_⟩
  rintro ⟨r, x⟩ inF
  have inBall := hρ inF
  refine ⟨Set.mem_univ _, ?_⟩
  rw [mem_closedBall_zero_iff] at inBall ⊢
  exact le_trans (norm_le_norm_scale r x.1) inBall

/-- **Model of `TensorHom`**: a homotopy `H : I ⊗ S → S` over `ℝ^∞`, indexed by the subspaces
containing `e₀`, which joins the identity of `S` to the map `L₁ : S → S`. It stretches the
direction of `e₀`: `H_E(r, x) = L_r x = x + r⟪e₀, x⟫e₀` and `H_E(r, ∞) = ∞`.
The clauses with content are `map`, which really varies with `r` (`H(0) = id` and
`H(1) = L₁ ≠ id`), and `map_structureMap`, which says `H_F(r, x + c) = H_E(r, x) + c` for
`E ⊊ F` and holds because `c ⊥ e₀`. The clause `map_base` is only the based-ness that the
definition asks for.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, p. 18, along with what is said there on
tensoring a spectrum with an unpointed space. In those terms this is a homotopy
`H′ : I ⊗ X → Y` with `X = Y = S`, going from `id` to `L₁`.
First theorem: Prop. 8.4 (`tensorHomEquiv`) applied to this term, in
`scaleHomotopy_adjoint_zero`: the adjoint path `S → S^I` begins at the identity, and is neither
constant nor an identity.
Separation: `scaleHomotopy_ne_const` distinguishes it from the constant homotopy `intervalConst`,
i.e. the fold `I₊ ∧ S → S`, whose adjoint is the constant path at the identity. -/
noncomputable def scaleHomotopy : TensorHom unitInterval
    (spherePrespectrum lineIndexing) (spherePrespectrum lineIndexing) where
  map E :=
    ⟨fun z => smashExtend (scaleMap E) (OnePoint.some z.1, z.2),
      (continuous_smashExtend
        (continuous_scaleMap E) (scaleMap_proper E)).comp <|
          (OnePoint.continuous_coe.comp continuous_fst).prodMk continuous_snd⟩
  map_base _ _ := rfl
  map_structureMap E _ _ r z := by
    obtain ⟨s, a⟩ := z
    induction s using OnePoint.rec with
    | infty => rfl
    | coe x =>
      induction a using OnePoint.rec with
      | infty => rfl
      | coe c =>
        have perp : inner ℝ basisZero (c : ↥realInf) = 0 :=
          Submodule.inner_right_of_mem_orthogonal (basisZero_mem_line E) c.2.2
        have additive : scale r ((x : ↥realInf) + c) = scale r x + c := by
          simp only [scale, inner_add_right, perp, add_zero]
          abel
        refine congrArg OnePoint.some ?_
        exact Subtype.ext additive

/-- The nearest degenerate model: the homotopy `I ⊗ S → S` that ignores the parameter,
`(r, x) ↦ x`. -/
noncomputable def intervalConst : TensorHom unitInterval
    (spherePrespectrum lineIndexing) (spherePrespectrum lineIndexing) where
  map _ := ⟨fun z => z.2, continuous_snd⟩
  map_base _ _ := rfl
  map_structureMap _ _ _ _ _ := rfl

/-- Prop. 8.4 applied to `scaleHomotopy`: the adjoint map `S → S^I` sends `z` to a path that
begins at `z`, that is `H̃_E(z)(0) = z`. -/
theorem scaleHomotopy_adjoint_zero (E : lineIndexing) (z : OnePoint ↥E.1) :
    @id C(unitInterval, OnePoint ↥E.1)
      ((tensorHomEquiv (spherePrespectrum lineIndexing) (spherePrespectrum lineIndexing)
        scaleHomotopy).map E z) 0 = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    have start : scale 0 (x : ↥realInf) = x := by simp [scale]
    refine congrArg OnePoint.some ?_
    exact Subtype.ext start

/-- Separation: `scaleHomotopy` differs from the constant homotopy, since its end `r = 1` does
not fix `e₀`. -/
theorem scaleHomotopy_ne_const :
    scaleHomotopy ≠ intervalConst := by
  intro same
  have finLine : FiniteDimensional ℝ (Submodule.span ℝ {basisZero}) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton basisZero)
  have inLine : basisZero ∈ Submodule.span ℝ {basisZero} :=
    Submodule.mem_span_singleton_self basisZero
  let E : lineIndexing := ⟨Submodule.span ℝ {basisZero}, finLine, inLine⟩
  have values : scaleHomotopy.map E (1, OnePoint.some ⟨basisZero, basisZero_mem_line E⟩) =
      intervalConst.map E (1, OnePoint.some ⟨basisZero, basisZero_mem_line E⟩) := by
    rw [same]
  have vectors := congrArg Subtype.val (OnePoint.coe_injective values)
  have stretched : scale 1 basisZero = basisZero := vectors
  unfold scale at stretched
  rcases smul_eq_zero.1 (add_eq_left.1 stretched) with coefficient | vector
  · simp only [Set.Icc.coe_one, one_mul] at coefficient
    exact basisZero_ne_zero (inner_self_eq_zero.1 coefficient)
  · exact basisZero_ne_zero vector

/-- If both coordinates can be recovered continuously from the value of `f`, then the smash
extension of `f` is continuous. -/
theorem continuous_smashExtend_of_retract {S T R : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace R]
    [T2Space S] [T2Space T] {f : S × T → R} (f_cont : Continuous f)
    {p : R → S} {q : R → T} (p_cont : Continuous p) (q_cont : Continuous q)
    (p_f : ∀ z, p (f z) = z.1) (q_f : ∀ z, q (f z) = z.2) :
    Continuous (smashExtend f) := by
  refine continuous_smashExtend f_cont fun F _ F_compact => ?_
  have p_compact : IsCompact (p '' F) := F_compact.image p_cont
  have q_compact : IsCompact (q '' F) := F_compact.image q_cont
  refine ⟨p '' F, q '' F, p_compact.isClosed, p_compact,
    q_compact.isClosed, q_compact, fun z inF => ?_⟩
  exact ⟨⟨f z, inF, p_f z⟩, ⟨f z, inF, q_f z⟩⟩

/-- For injective `f`, any map that takes a single value on the wedge factors through
`smashExtend f`. -/
theorem factorsThrough_smashExtend {S T R : Type*} {f : S × T → R}
    (f_inj : Function.Injective f) {D : Type*}
    (k : OnePoint S × OnePoint T → D) (d : D)
    (wedge : ∀ z, (z.1 = ∞ ∨ z.2 = ∞) → k z = d) :
    Function.FactorsThrough k (smashExtend f) := by
  -- either a point is on the wedge, or it comes from `S × T`
  have sorted (z : OnePoint S × OnePoint T) : (smashExtend f z = ∞ ∧ k z = d) ∨
      ∃ w : S × T, z = ((w.1 : OnePoint S), (w.2 : OnePoint T)) := by
    obtain ⟨s, t⟩ := z
    induction s using OnePoint.rec with
    | infty => exact Or.inl ⟨rfl, wedge _ (Or.inl rfl)⟩
    | coe x =>
      induction t using OnePoint.rec with
      | infty => exact Or.inl ⟨rfl, wedge _ (Or.inr rfl)⟩
      | coe y => exact Or.inr ⟨(x, y), rfl⟩
  intro z w same
  rcases sorted z with ⟨z_inf, kz⟩ | ⟨x, rfl⟩
  · rcases sorted w with ⟨-, kw⟩ | ⟨y, rfl⟩
    · exact kz.trans kw.symm
    · exact absurd (same.symm.trans z_inf) (OnePoint.coe_ne_infty (f y))
  · rcases sorted w with ⟨w_inf, -⟩ | ⟨y, rfl⟩
    · exact absurd (same.trans w_inf) (OnePoint.coe_ne_infty (f x))
    · have xy : x = y := f_inj (OnePoint.coe_injective same)
      rw [xy]

variable {H : Type}
  [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- For `P ⊆ Q`, the sum map `Qᗮ × (Q - P) → Pᗮ` taking `(c, a)` to `a + c`. -/
def cfAddMap (P Q : Submodule ℝ H) (hPQ : P ≤ Q) :
    ↥Qᗮ × ↥(Q ⊓ Pᗮ) → ↥Pᗮ :=
  fun z => ⟨z.2 + z.1,
    add_mem z.2.2.2 (Submodule.orthogonal_le hPQ z.1.2)⟩

/-- Continuity of `cfAddMap`. -/
theorem continuous_cfAddMap (P Q : Submodule ℝ H) (hPQ : P ≤ Q) :
    Continuous (cfAddMap P Q hPQ) := by
  have inside : Continuous fun z : ↥Qᗮ × ↥(Q ⊓ Pᗮ) => (z.2 : H) :=
    continuous_subtype_val.comp continuous_snd
  have across : Continuous fun z : ↥Qᗮ × ↥(Q ⊓ Pᗮ) => (z.1 : H) :=
    continuous_subtype_val.comp continuous_fst
  exact (inside.add across).subtype_mk _

/-- Injectivity of `cfAddMap`, because `Q` meets `Qᗮ` only in `0`. -/
theorem injective_cfAddMap (P Q : Submodule ℝ H) (hPQ : P ≤ Q) :
    Function.Injective (cfAddMap P Q hPQ) := by
  rintro ⟨c, a⟩ ⟨c', a'⟩ same
  have sums : (a : H) + c = a' + c' := congrArg Subtype.val same
  have differences : (a : H) - a' = c' - c :=
    sub_eq_sub_iff_add_eq_add.2 (sums.trans (add_comm _ _))
  have inQ : (a : H) - a' ∈ Q := sub_mem a.2.1 a'.2.1
  have perp : (a : H) - a' ∈ Qᗮ := by
    rw [differences]
    exact sub_mem c'.2 c.2
  have vanish : (a : H) - a' = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal inQ perp)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (sub_eq_zero.1 (differences.symm.trans vanish)).symm
  · exact sub_eq_zero.1 vanish

variable [FiniteDimensional ℝ H]

/-- The preimage of a compact set under `cfAddMap` is contained in a product of two closed
balls. -/
theorem cfAddMap_proper (P Q : Submodule ℝ H) (hPQ : P ≤ Q) (F : Set ↥Pᗮ)
    (_ : IsClosed F) (F_compact : IsCompact F) :
    ∃ (D : Set ↥Qᗮ) (B : Set ↥(Q ⊓ Pᗮ)),
      IsClosed D ∧ IsCompact D ∧ IsClosed B ∧ IsCompact B ∧
        cfAddMap P Q hPQ ⁻¹' F ⊆ D ×ˢ B := by
  obtain ⟨ρ, hρ⟩ := F_compact.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, ?_⟩
  rintro ⟨c, a⟩ inF
  have inBall := hρ inF
  rw [mem_closedBall_zero_iff] at inBall
  have sum_le : ‖(a : H) + c‖ ≤ ρ := inBall
  -- the summands are orthogonal, so neither is longer than the sum
  have perp : inner ℝ (a : H) (c : H) = 0 :=
    Submodule.inner_right_of_mem_orthogonal a.2.1 c.2
  have expand := norm_add_sq_real (a : H) (c : H)
  rw [perp, mul_zero, add_zero] at expand
  have sum_nonneg := norm_nonneg ((a : H) + c)
  have c_le : ‖(c : H)‖ ≤ ‖(a : H) + c‖ := by
    nlinarith [sq_nonneg ‖(a : H)‖, norm_nonneg (c : H)]
  have a_le : ‖(a : H)‖ ≤ ‖(a : H) + c‖ := by
    nlinarith [sq_nonneg ‖(c : H)‖, norm_nonneg (a : H)]
  have c_bound : ‖(c : H)‖ ≤ ρ := c_le.trans sum_le
  have a_bound : ‖(a : H)‖ ≤ ρ := a_le.trans sum_le
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact c_bound
  · rw [mem_closedBall_zero_iff]
    exact a_bound

/-- The based map `ρ_{P,Q} : S^{H-Q} ∧ S^{Q-P} → S^{H-P}` given by `(c, a) ↦ a + c`. -/
noncomputable def cfAdd (P Q : Submodule ℝ H) (hPQ : P ≤ Q) :
    C(OnePoint ↥Qᗮ × OnePoint ↥(Q ⊓ Pᗮ), OnePoint ↥Pᗮ) where
  toFun := smashExtend (cfAddMap P Q hPQ)
  continuous_toFun :=
    continuous_smashExtend (continuous_cfAddMap P Q hPQ) (cfAddMap_proper P Q hPQ)

/-- Surjectivity of `ρ_{P,Q}`: split `x` into its components in `Q` and in `Qᗮ`. -/
theorem surjective_cfAdd (P Q : Submodule ℝ H) (hPQ : P ≤ Q) :
    Function.Surjective (cfAdd P Q hPQ) := by
  intro s
  induction s using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe x =>
    obtain ⟨a, inQ, c, perp, total⟩ := Q.exists_add_mem_mem_orthogonal (x : H)
    have a_eq : a = (x : H) - c := eq_sub_of_add_eq total.symm
    have a_perp : a ∈ Pᗮ := by
      rw [a_eq]
      exact sub_mem x.2 (Submodule.orthogonal_le hPQ perp)
    refine ⟨((⟨c, perp⟩ : ↥Qᗮ), (⟨a, inQ, a_perp⟩ : ↥(Q ⊓ Pᗮ))), ?_⟩
    exact congrArg OnePoint.some (Subtype.ext total.symm)

/-- Being a continuous surjection from a compact space to a Hausdorff one, `ρ_{P,Q}` is a
quotient map. -/
theorem isQuotientMap_cfAdd (P Q : Submodule ℝ H) (hPQ : P ≤ Q) :
    IsQuotientMap (cfAdd P Q hPQ) := by
  have cont : Continuous (cfAdd P Q hPQ) := (cfAdd P Q hPQ).continuous
  exact cont.isClosedMap.isQuotientMap cont (surjective_cfAdd P Q hPQ)

/-- `ρ_{P,Q}` sends every `(s, ∞)` to `∞`. -/
theorem cfAdd_infty_right (P Q : Submodule ℝ H) (hPQ : P ≤ Q) (s : OnePoint ↥Qᗮ) :
    cfAdd P Q hPQ (s, ∞) = ∞ := by
  induction s using OnePoint.rec <;> rfl

/-- Auxiliary map `((g, a), c) ↦ g(c + a)`, the uncurried form of the structure maps below. -/
noncomputable def cofreeAux {Y : Type} [TopologicalSpace Y] (y₀ : Y)
    (P Q : Submodule ℝ H) (hPQ : P ≤ Q) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ↥Pᗮ) y₀ × OnePoint ↥(Q ⊓ Pᗮ)) ×
      OnePoint ↥Qᗮ, Y) :=
  ⟨fun z => z.1.1.1 (cfAdd P Q hPQ (z.2, z.1.2)),
    continuous_eval.comp <|
      (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk <|
        (cfAdd P Q hPQ).continuous.comp <|
          continuous_snd.prodMk <| continuous_snd.comp continuous_fst⟩

/-- For `H` finite-dimensional with indexing set `I`, the prespectrum whose level at `L` is
`map_*(S^{H-L}, Y)`, with structure maps `i_{L,M}(g, a) = g(- + a)`. -/
noncomputable def cofreePre (I : IndexingSet H) {Y : Type}
    [TopologicalSpace Y] (y₀ : Y) :
    Prespectrum.{0, 0} I where
  space L := ContinuousMap.BasedMap (∞ : OnePoint ↥L.1ᗮ) y₀
  base _ := ⟨ContinuousMap.const _ y₀, rfl⟩
  structureMap L M hLM :=
    ⟨fun z => ⟨(cofreeAux y₀ L.1 M.1 hLM).curry z, z.1.2⟩,
      (cofreeAux y₀ L.1 M.1 hLM).curry.continuous.subtype_mk _⟩
  structureMap_base _ _ _ _ :=
    Subtype.ext <| ContinuousMap.ext fun _ => rfl
  structureMap_infty L M hLM g := Subtype.ext <| ContinuousMap.ext fun s => by
    change g.1 (cfAdd L.1 M.1 hLM (s, ∞)) = y₀
    exact (congrArg g.1 (cfAdd_infty_right L.1 M.1 hLM s)).trans g.2
  structureMap_self L g := Subtype.ext <| ContinuousMap.ext fun s => by
    change g.1 (cfAdd L.1 L.1 le_rfl (s, OnePoint.some 0)) = g.1 s
    induction s using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg g.1 (congrArg OnePoint.some (Subtype.ext (zero_add (x : H))))
  structureMap_trans _ _ _ _ _ g a c := Subtype.ext <| ContinuousMap.ext fun s => by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe x =>
      exact congrArg g.1 (congrArg OnePoint.some (Subtype.ext (add_assoc (a : H) c x).symm))

/-- Auxiliary map `(c, a) ↦ k(a)(c)`, the uncurried form of `k`. -/
noncomputable def cofreeInvAux {I : IndexingSet H} {Y : Type}
    [TopologicalSpace Y] (y₀ : Y) (L M : I)
    (k : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ))
      ((cofreePre I y₀).base M)) :
    C(OnePoint ↥M.1ᗮ × OnePoint ↥(M.1 ⊓ L.1ᗮ), Y) :=
  ⟨fun z => (k.1 z.2).1 z.1,
    continuous_eval.comp <|
      (continuous_subtype_val.comp
        (k.1.continuous.comp continuous_snd)).prodMk continuous_fst⟩

/-- The map `cofreeInvAux` is constant on the fibres of `ρ`. -/
theorem cofreeInvAux_factors {I : IndexingSet H} {Y : Type}
    [TopologicalSpace Y] (y₀ : Y) (L M : I) (hLM : L.1 ≤ M.1)
    (k : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ))
      ((cofreePre I y₀).base M)) :
    Function.FactorsThrough (cofreeInvAux y₀ L M k) (cfAdd L.1 M.1 hLM) := by
  refine factorsThrough_smashExtend (injective_cfAddMap L.1 M.1 hLM)
    (fun z => cofreeInvAux y₀ L M k z) y₀ ?_
  rintro ⟨s, t⟩ (s_inf | t_inf)
  · exact (congrArg (k.1 t).1 s_inf).trans (k.1 t).2
  · exact (congrArg (fun r => (k.1 r).1 s) t_inf).trans
      (congrArg (fun g : (cofreePre I y₀).space M => g.1 s) k.2)

/-- The candidate inverse of `î_{L,M}`: it takes `k` to the map `c + a ↦ k(a)(c)`. -/
noncomputable def cofreeInv {I : IndexingSet H} {Y : Type}
    [TopologicalSpace Y] (y₀ : Y) (L M : I) (hLM : L.1 ≤ M.1)
    (k : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ))
      ((cofreePre I y₀).base M)) :
    (cofreePre I y₀).space L :=
  ⟨(isQuotientMap_cfAdd L.1 M.1 hLM).lift _
      (cofreeInvAux_factors y₀ L M hLM k),
    (DFunLike.congr_fun
      ((isQuotientMap_cfAdd L.1 M.1 hLM).lift_comp _
        (cofreeInvAux_factors y₀ L M hLM k))
      (∞, ∞)).trans (k.1 ∞).2⟩

/-- The defining formula of `cofreeInv`: its value on `k` at `c + a` is `k(a)(c)`. -/
theorem cofreeInv_apply {I : IndexingSet H} {Y : Type}
    [TopologicalSpace Y] (y₀ : Y) (L M : I) (hLM : L.1 ≤ M.1)
    (k : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ))
      ((cofreePre I y₀).base M)) (z) :
    (cofreeInv y₀ L M hLM k).1 (cfAdd L.1 M.1 hLM z) = (k.1 z.2).1 z.1 := by
  have descends := (isQuotientMap_cfAdd L.1 M.1 hLM).lift_comp _
    (cofreeInvAux_factors y₀ L M hLM k)
  exact DFunLike.congr_fun descends z

/-- Continuity of `cofreeInv` in the based map, checked after pulling back along the quotient
map `id × ρ`. -/
theorem continuous_cofreeInv {I : IndexingSet H} {Y : Type}
    [TopologicalSpace Y] (y₀ : Y) (L M : I) (hLM : L.1 ≤ M.1) :
    Continuous (cofreeInv y₀ L M hLM) := by
  have cont : Continuous (cfAdd L.1 M.1 hLM) := (cfAdd L.1 M.1 hLM).continuous
  have quotient : IsQuotientMap (Prod.map id (cfAdd L.1 M.1 hLM) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) ((cofreePre I y₀).base M) ×
        (OnePoint ↥M.1ᗮ × OnePoint ↥(M.1 ⊓ L.1ᗮ)) → _ × OnePoint ↥L.1ᗮ) :=
    (isProperMap_id.prodMap cont.isProperMap).isClosedMap.isQuotientMap
      (continuous_id.prodMap cont)
      (Function.surjective_id.prodMap (surjective_cfAdd L.1 M.1 hLM))
  refine Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  rw [quotient.continuous_iff]
  exact (continuous_eval.comp <|
    (continuous_subtype_val.comp <|
      continuous_eval.comp <|
        (continuous_subtype_val.comp continuous_fst).prodMk <|
          continuous_snd.comp continuous_snd).prodMk <|
      continuous_fst.comp continuous_snd).congr fun z =>
        (cofreeInv_apply y₀ L M hLM z.1 z.2).symm

/-- The prespectrum `L ↦ map_*(S^{H-L}, B)` is a spectrum, `cofreeInv` being a continuous
two-sided inverse of `î_{L,M}`. -/
theorem cofreePre_isSpectrum (I : IndexingSet H) {B : Type}
    [TopologicalSpace B] (b₀ : B) :
    (cofreePre I b₀).IsSpectrum := by
  intro L M hLM
  have cont : Continuous ((cofreePre I b₀).adjointStructureMap L M hLM) :=
    ((cofreePre I b₀).structureMap L M hLM).curry.continuous.subtype_mk _
  have left : Function.LeftInverse (cofreeInv b₀ L M hLM)
      ((cofreePre I b₀).adjointStructureMap L M hLM) := by
    intro g
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    rcases surjective_cfAdd L.1 M.1 hLM s with ⟨z, rfl⟩
    exact cofreeInv_apply b₀ L M hLM _ z
  have right : Function.RightInverse (cofreeInv b₀ L M hLM)
      ((cofreePre I b₀).adjointStructureMap L M hLM) := fun k =>
    Subtype.ext <| ContinuousMap.ext fun a =>
      Subtype.ext <| ContinuousMap.ext fun c => cofreeInv_apply b₀ L M hLM k (c, a)
  exact ⟨cont, IsOpenMap.of_inverse (continuous_cofreeInv b₀ L M hLM) right left,
    left.injective, right.surjective⟩

/-- The spectrum whose level `L` is `Ω^{H-L} B = map_*(S^{H-L}, B)`; its top level is `B`. -/
noncomputable def cofreeSpectrum (I : IndexingSet H) {B : Type}
    [TopologicalSpace B] (b₀ : B) : Spectrum.{0, 0} I :=
  ⟨cofreePre I b₀,
    cofreePre_isSpectrum I b₀⟩

omit [FiniteDimensional ℝ H] in
/-- If a member of the indexing set is all of `H`, it contains every other member. -/
theorem le_of_top {I : IndexingSet H} {W : I} (hW : W.1 = ⊤) (L : I) :
    L.1 ≤ W.1 := by
  rw [hW]
  exact le_top

omit [FiniteDimensional ℝ H] in
/-- The complement of `H` in itself is `0`, so `0` is the only finite point of `S^{H-H}`. -/
theorem eq_zero_of_top [FiniteDimensional ℝ H] {I : IndexingSet H} {W : I}
    (hW : W.1 = ⊤) (c : ↥W.1ᗮ) : c = 0 := by
  have no_perp : W.1ᗮ = ⊥ := by rw [hW, Submodule.top_orthogonal_eq_bot]
  have in_bot : (c : H) ∈ (⊥ : Submodule ℝ H) := no_perp.le c.2
  exact Subtype.ext ((Submodule.mem_bot ℝ).1 in_bot)

/-- Points of the top level `map_*(S⁰, B)` are equal once their values at `0 ∈ S⁰` are. -/
theorem cofree_ext_top {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {B : Type} [TopologicalSpace B] {b₀ : B}
    {g g' : (cofreePre I b₀).space W}
    (agree : g.1 (OnePoint.some 0) = g'.1 (OnePoint.some 0)) :
    g = g' := by
  refine Subtype.ext (ContinuousMap.ext fun z => ?_)
  induction z using OnePoint.rec with
  | infty => exact Eq.trans g.2 g'.2.symm
  | coe c =>
    rw [eq_zero_of_top hW c]
    exact agree

/-- The map `map_*(S^{H-H}, B) → B` taking the value at `0 ∈ S⁰`. -/
noncomputable def cofreeEv {I : IndexingSet H} (W : I)
    {B : Type} [TopologicalSpace B] (b₀ : B) :
    C((cofreePre I b₀).space W, B) where
  toFun g := g.1 (OnePoint.some 0)
  continuous_toFun :=
    (continuous_eval_const _).comp continuous_subtype_val

omit [FiniteDimensional ℝ H] in
/-- When `H` itself is a member, a map into a spectrum is determined by its level `H`. -/
theorem hom_ext_of_top {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {P : Prespectrum.{0, 0} I} {S : Spectrum.{0, 0} I}
    {m n : P ⟶ S.obj} (agree : ∀ p, m.map W p = n.map W p) :
    m = n := by
  refine Prespectrum.Hom.ext ?_
  funext L
  refine ContinuousMap.ext fun p => ?_
  have sub := le_of_top hW L
  apply (S.property L W sub).injective
  refine Subtype.ext (ContinuousMap.ext fun a => ?_)
  calc
    S.obj.structureMap L W sub (m.map L p, a)
        = m.map W (P.structureMap L W sub (p, a)) :=
      (m.map_structureMap L W sub (p, a)).symm
    _ = n.map W (P.structureMap L W sub (p, a)) := agree _
    _ = S.obj.structureMap L W sub (n.map L p, a) :=
      n.map_structureMap L W sub (p, a)

omit [FiniteDimensional ℝ H] in
/-- `topLift` at level `L`, namely `î^P_{L,H}`, then `Ω^{H-L}f`, then the inverse of
`î^S_{L,H}`. -/
noncomputable def topLiftMap {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {P : Prespectrum.{0, 0} I} {S : Spectrum.{0, 0} I}
    (f : C(P.space W, S.obj.space W))
    (based : f (P.base W) = S.obj.base W) (L : I) :
    C(P.space L, S.obj.space L) where
  toFun p := (S.property L W (le_of_top hW L)).homeomorph.symm
    ⟨f.comp (P.adjointStructureMap L W (le_of_top hW L) p).1,
      (congrArg f (P.structureMap_infty L W (le_of_top hW L) p)).trans based⟩
  continuous_toFun :=
    (S.property L W (le_of_top hW L)).homeomorph.symm.continuous.comp <|
      Continuous.subtype_mk
        ((ContinuousMap.continuous_postcomp f).comp
          (P.structureMap L W (le_of_top hW L)).curry.continuous) _

omit [FiniteDimensional ℝ H] in
/-- The defining property of `topLiftMap`: `i_{L,H}(topLiftMap p, a) = f(i_{L,H}(p, a))`. -/
theorem topLiftMap_spec {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {P : Prespectrum.{0, 0} I} {S : Spectrum.{0, 0} I}
    (f : C(P.space W, S.obj.space W))
    (based : f (P.base W) = S.obj.base W) (L : I) (p : P.space L) (a) :
    S.obj.structureMap L W (le_of_top hW L)
        (topLiftMap hW f based L p, a) =
      f (P.structureMap L W (le_of_top hW L) (p, a)) :=
  congrArg (fun r => r.1 a) <|
    (S.property L W (le_of_top hW L)).homeomorph.apply_symm_apply _

omit [FiniteDimensional ℝ H] in
/-- A based map `f` of top levels extends to a map `P → S` into the spectrum `S`. -/
noncomputable def topLift {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {P : Prespectrum.{0, 0} I} {S : Spectrum.{0, 0} I}
    (f : C(P.space W, S.obj.space W))
    (based : f (P.base W) = S.obj.base W) :
    P ⟶ S.obj where
  map := topLiftMap hW f based
  map_base L := by
    apply (S.property L W (le_of_top hW L)).injective
    refine Subtype.ext (ContinuousMap.ext fun a => ?_)
    calc
      S.obj.structureMap L W (le_of_top hW L)
            (topLiftMap hW f based L (P.base L), a)
          = f (P.structureMap L W (le_of_top hW L) (P.base L, a)) :=
        topLiftMap_spec hW f based L (P.base L) a
      _ = f (P.base W) := by rw [P.structureMap_base]
      _ = S.obj.base W := based
      _ = S.obj.structureMap L W (le_of_top hW L) (S.obj.base L, a) := by
        rw [S.obj.structureMap_base]
  map_structureMap L M hLM := by
    rintro ⟨p, a⟩
    apply (S.property M W (le_of_top hW M)).injective
    refine Subtype.ext (ContinuousMap.ext fun c => ?_)
    change S.obj.structureMap M W (le_of_top hW M)
        (topLiftMap hW f based M (P.structureMap L M hLM (p, a)), c) =
      S.obj.structureMap M W (le_of_top hW M)
        (S.obj.structureMap L M hLM (topLiftMap hW f based L p, a), c)
    rw [topLiftMap_spec]
    induction c using OnePoint.rec with
    | infty =>
      rw [P.structureMap_infty, S.obj.structureMap_infty]
      exact based
    | coe y =>
      induction a using OnePoint.rec with
      | infty =>
        rw [P.structureMap_infty, S.obj.structureMap_infty,
          P.structureMap_base, S.obj.structureMap_base]
        exact based
      | coe x =>
        rw [S.obj.structureMap_trans, P.structureMap_trans]
        exact Eq.symm (topLiftMap_spec hW f based L p _)

/-- A based map `f : B → S_H` induces a map of spectra `cofreeSpectrum B → S`, equal to `f`
on the top level. -/
noncomputable def cofreeLift {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {B : Type} [TopologicalSpace B] {b₀ : B}
    (S : Spectrum.{0, 0} I) (f : C(B, S.obj.space W))
    (based : f b₀ = S.obj.base W) :
    cofreeSpectrum I b₀ ⟶ S :=
  ObjectProperty.homMk <|
    topLift hW (f.comp (cofreeEv W b₀)) based

/-- The defining property of `cofreeLift`: `i_{L,H}(cofreeLift g, a) = f(g(a))`. -/
theorem cofreeLift_spec {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {B : Type} [TopologicalSpace B] {b₀ : B}
    (S : Spectrum.{0, 0} I) (f : C(B, S.obj.space W))
    (based : f b₀ = S.obj.base W) (L : I)
    (g : (cofreePre I b₀).space L) (a) :
    S.obj.structureMap L W (le_of_top hW L)
        ((cofreeLift hW S f based).hom.map L g, a) =
      f (g.1 (cfAdd L.1 W.1 (le_of_top hW L) (OnePoint.some 0, a))) :=
  topLiftMap_spec hW
    (f.comp (cofreeEv W b₀)) based L g a

/-- A map of spectra out of `cofreeSpectrum B` is determined by its top level. -/
theorem cofree_hom_ext {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {B : Type} [TopologicalSpace B] {b₀ : B}
    {S : Spectrum.{0, 0} I} {m n : cofreeSpectrum I b₀ ⟶ S}
    (agree : ∀ g, m.hom.map W g = n.hom.map W g) :
    m = n :=
  ObjectProperty.hom_ext _ <| hom_ext_of_top hW agree

/-- For finite-dimensional `E`, the space `E` as a member of the indexing set of all its
finite-dimensional subspaces. -/
def cfTop {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IndexingSet.univ (U := E) :=
  ⟨⊤,
    (inferInstance :
      FiniteDimensional ℝ ↥(⊤ : Submodule ℝ E))⟩

/-- The subspace underlying `cfTop` is the whole of `E`. -/
theorem cfTop_eq {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (cfTop (E := E)).1 = ⊤ := rfl

/-- The map `B → map_*(S^{H-H}, B)` inverse to `cofreeEv`: a point `c` goes to the based map
with value `c` at `0`. -/
noncomputable def cofreeTopEmb {I : IndexingSet H} {W : I} (hW : W.1 = ⊤)
    {B : Type} [TopologicalSpace B] (b₀ : B) :
    C(B, (cofreePre I b₀).space W) :=
  haveI : Subsingleton ↥W.1ᗮ :=
    subsingleton_of_forall_eq 0 fun c => eq_zero_of_top hW c
  haveI : Finite (OnePoint ↥W.1ᗮ) :=
    inferInstanceAs (Finite (Option ↥W.1ᗮ))
  haveI : DiscreteTopology (OnePoint ↥W.1ᗮ) :=
    inferInstance
  { toFun := fun c =>
      ⟨⟨fun s => s.elim b₀ fun _ => c, continuous_of_discreteTopology⟩, rfl⟩
    continuous_toFun := by
      have joint : Continuous fun z : B × OnePoint ↥W.1ᗮ =>
          z.2.elim b₀ fun _ => z.1 := by
        refine continuous_prod_of_discrete_right.2 fun s => ?_
        induction s using OnePoint.rec with
        | infty => exact continuous_const
        | coe _ => exact continuous_id
      exact (ContinuousMap.mk _ joint).curry.continuous.subtype_mk _ }

/-- The canonical map `S^P ∧ S^Q → S^{P×Q}`, given on finite points by `(x, y) ↦ (x, y)`. -/
noncomputable def smashPair {P Q : Type}
    [TopologicalSpace P] [TopologicalSpace Q]
    [T2Space P] [T2Space Q] :
    C(OnePoint P × OnePoint Q, OnePoint (P × Q)) where
  toFun := smashExtend fun z => z
  continuous_toFun :=
    continuous_smashExtend_of_retract continuous_id
      continuous_fst continuous_snd (fun _ => rfl) fun _ => rfl

/-- Every point of `S^{P×Q}` is hit by `smashPair`. -/
theorem surjective_smashPair {P Q : Type}
    [TopologicalSpace P] [TopologicalSpace Q]
    [T2Space P] [T2Space Q] :
    Function.Surjective (smashPair (P := P) (Q := Q)) := by
  intro s
  induction s using OnePoint.rec with
  | infty => refine ⟨(∞, ∞), rfl⟩
  | coe z => exact ⟨(OnePoint.some z.1, OnePoint.some z.2), rfl⟩

/-- For finite-dimensional `H`, the spectrification of `S^{-L}_pre` has levels
`ℓ(S^{-L}_pre)_M = map_*(S^{H-M}, S^{H-L})`. This is its unit `η : S^{-L}_pre → ℓ(S^{-L}_pre)`,
which takes `p ∈ S^{M-L}` to `η_M(p) = (c ↦ p + c)`. -/
noncomputable def sphereUnit (L : IndexingSet.univ (U := H)) :
    SphereHom L
      (cofreePre IndexingSet.univ (∞ : OnePoint ↥L.1ᗮ)) where
  map M hLM :=
    { toFun := fun p =>
        ⟨((cfAdd L.1 M.1 hLM).comp ContinuousMap.prodSwap).curry p, rfl⟩
      continuous_toFun :=
        Continuous.subtype_mk
          ((cfAdd L.1 M.1 hLM).comp ContinuousMap.prodSwap).curry.continuous _ }
  map_infty M hLM :=
    Subtype.ext <| ContinuousMap.ext fun c => cfAdd_infty_right L.1 M.1 hLM c
  map_structureMap M N hLM hMN p a := Subtype.ext <| ContinuousMap.ext fun c => by
    induction c using OnePoint.rec with
    | infty => rfl
    | coe x =>
      exact congrArg OnePoint.some (Subtype.ext (add_assoc (p : H) a x))

/-- `sphereUnit` exhibits `ℓ(S^{-L}_pre)` as the spectrification of `S^{-L}_pre`: each map from
`S^{-L}_pre` to a spectrum extends along it in exactly one way. -/
theorem sphereUnit_universal (L : IndexingSet.univ (U := H))
    (S : Spectrum.{0, 0} (IndexingSet.univ (U := H)))
    (j : SphereHom L S.obj) :
    ∃! m : cofreeSpectrum IndexingSet.univ (∞ : OnePoint ↥L.1ᗮ) ⟶ S,
      ∀ M hLM, (m.hom.map M).comp ((sphereUnit L).map M hLM) = j.map M hLM := by
  have below : L.1 ≤ (cfTop (E := H)).1 := le_top
  -- the complement of `L`, seen inside the top member
  let e : ↥L.1ᗮ ≃ₜ ↥((cfTop (E := H)).1 ⊓ L.1ᗮ) :=
    { toFun := fun x => ⟨(x : H), Submodule.mem_top, x.2⟩
      invFun := fun y => ⟨(y : H), y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have origin : ∀ t : OnePoint ↥L.1ᗮ,
      cfAdd L.1 (cfTop (E := H)).1 below
        (OnePoint.some 0, e.onePointCongr t) = t := by
    intro t
    induction t using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some ?_
      exact Subtype.ext (add_zero (y : H))
  -- the extension on the top level
  let level : C(OnePoint ↥L.1ᗮ, S.obj.space cfTop) :=
    (j.map cfTop below).comp ⟨e.onePointCongr, e.onePointCongr.continuous⟩
  have level_apply : ∀ t, level t = j.map cfTop below (e.onePointCongr t) :=
    fun _ => rfl
  have based : level ∞ = S.obj.base cfTop :=
    (level_apply ∞).trans (j.map_infty cfTop below)
  let m := cofreeLift (W := cfTop) cfTop_eq S level based
  have factor : ∀ M hLM,
      (m.hom.map M).comp ((sphereUnit L).map M hLM) = j.map M hLM := by
    intro M hLM
    refine ContinuousMap.ext fun s => ?_
    apply (S.property M cfTop (le_of_top cfTop_eq M)).injective
    refine Subtype.ext (ContinuousMap.ext fun a => ?_)
    change S.obj.structureMap M cfTop _
        (m.hom.map M ((sphereUnit L).map M hLM s), a) =
      S.obj.structureMap M cfTop _ (j.map M hLM s, a)
    rw [cofreeLift_spec]
    induction s using OnePoint.rec with
    | infty =>
      rw [j.map_infty, S.obj.structureMap_base, (sphereUnit L).map_infty]
      exact based
    | coe p =>
      induction a using OnePoint.rec with
      | infty =>
        rw [S.obj.structureMap_infty]
        exact based
      | coe x =>
        refine Eq.trans ?_
          (j.map_structureMap M cfTop hLM (le_of_top cfTop_eq M) p x)
        rw [level_apply]
        refine congrArg (j.map cfTop below) (congrArg OnePoint.some ?_)
        refine Subtype.ext ?_
        change (p : H) + ((x : H) + 0) = (p : H) + x
        rw [add_zero (x : H)]
  refine ⟨m, factor, fun n hn =>
    cofree_hom_ext (W := cfTop) cfTop_eq fun r => ?_⟩
  -- the unit is onto at the top level
  obtain ⟨s, hit⟩ : ∃ s, (sphereUnit L).map cfTop below s = r :=
    ⟨e.onePointCongr (r.1 (OnePoint.some 0)),
      cofree_ext_top (cfTop_eq (E := H)) (origin (r.1 (OnePoint.some 0)))⟩
  rw [← hit]
  exact DFunLike.congr_fun
    ((hn cfTop below).trans (factor cfTop below).symm) s

/-- For finite-dimensional `H`, the sphere spectrum `S^{-L}`: its levels are
`M ↦ map_*(S^{H-M}, S^{H-L})`, and `sphereUnit` is the unit from `S^{-L}_pre`. -/
noncomputable def sphereModel (L : IndexingSet.univ (U := H)) :
    SphereSpectrum L where
  spectrum := cofreeSpectrum IndexingSet.univ (∞ : OnePoint ↥L.1ᗮ)
  unit := sphereUnit L
  universal := sphereUnit_universal L

/-- If `Lᗮ ≠ 0`, the unit of `S^{-L}` misses a point at level `L`: the antipode `b ↦ -b` is a
based self-map of `S^{H-L}`, hence a point of `S^{-L}_L = Ω^{H-L}S^{H-L}`, yet it does not come
from `(S^{-L}_pre)_L = S⁰`. -/
theorem sphereUnit_not_surjective (L : IndexingSet.univ (U := H))
    (y : ↥L.1ᗮ) (nonzero : y ≠ 0) :
    ¬ Function.Surjective ((sphereUnit L).map L le_rfl) := by
  intro onto
  let antipode := (Homeomorph.neg ↥L.1ᗮ).onePointCongr
  obtain ⟨s, hs⟩ := onto ⟨⟨antipode, antipode.continuous⟩, rfl⟩
  -- evaluate both based maps at `y`
  have vals := congrArg
    (fun g : (cofreePre IndexingSet.univ (∞ : OnePoint ↥L.1ᗮ)).space L =>
      g.1 (OnePoint.some y)) hs
  induction s using OnePoint.rec with
  | infty => exact OnePoint.infty_ne_coe _ vals
  | coe z =>
    have still : (z : H) = 0 :=
      inner_self_eq_zero.1 <|
        Submodule.inner_right_of_mem_orthogonal z.2.1 z.2.2
    have fixed := congrArg Subtype.val (OnePoint.coe_injective vals)
    change (z : H) + (y : H) = -(y : H) at fixed
    rw [still, zero_add] at fixed
    have double : (2 : ℝ) • (y : H) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 fixed
    refine nonzero (Subtype.ext ?_)
    exact (smul_eq_zero.1 double).resolve_left two_ne_zero

/-- The Euclidean plane `ℝ²`, used as a universe. -/
abbrev planeE : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- The first coordinate axis `V = ℝe₀` of `ℝ²`. -/
noncomputable def planeLine :
    IndexingSet.univ (U := planeE) :=
  ⟨Submodule.span ℝ
      {EuclideanSpace.single 0 1},
    FiniteDimensional.span_of_finite ℝ <|
      Set.finite_singleton _⟩

/-- The vector `e₁`, as an element of the complement `Vᗮ` of `V = ℝe₀`. -/
noncomputable def planeLinePerp :
    ↥planeLine.1ᗮ :=
  ⟨EuclideanSpace.single 1 1,
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 <|
      by simp [EuclideanSpace.inner_single_left]⟩

/-- The vector `e₁` of `Vᗮ` is nonzero. -/
theorem planeLinePerp_ne_zero : planeLinePerp ≠ 0 := fun vanish => by
  have second :=
    congrArg (fun z : ↥planeLine.1ᗮ => (z : planeE) 1) vanish
  simp [planeLinePerp] at second

/-- **Model of `SphereSpectrum`**: `S^{-V}` for the line `V = ℝe₀` in the two-dimensional
universe `E = ℝ²`. It is the spectrification of `S^{-V}_pre`, with levels
`S^{-V}_Z = map_*(S^{ℝ²-Z}, S^{ℝ²-V})` and unit `η_Z(p) = (b ↦ p + b)`; its adjoint structure
maps are homeomorphisms by `cofreePre_isSpectrum`, so it is a spectrum in the strict sense.
Clauses carrying content: `spectrum` (its level `V` is `Ω^{ℝ²-V}S¹`, strictly larger than that
of the prespectrum `S^{-V}_pre`, see `lineSphereSpectrum_unit_not_surjective`), `unit` (the
levels `V ⊊ ℝ²` test `map_structureMap` at `a ≠ 0`) and `universal` (unique factorization of
every `S^{-V}_pre → Y`, see `sphereUnit_universal`).
Why a finite-dimensional universe: spectrifying over `ℝ^∞` requires `colim_W Ω^{W-Z}`, a colimit
the library does not construct (`ht-prop-spectrification-functor`), whereas over `ℝ²` there is a
top member and `ℓ(P)_Z = Ω^{ℝ²-Z} P_{ℝ²}` holds exactly.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, p. 18.
First theorem: `lineSphereSpectrum_represents`, the bijection `SU(S^{-V}, Y) ≃ Y_V` for this term.
Separation: `lineSphereSpectrum_unit_not_surjective`. The closest degenerate candidate is
`S^{-V}_pre` serving as its own spectrification through the identity, as happens over a
zero-dimensional universe; it is excluded because the unit here is not onto at level `V`. -/
noncomputable def lineSphereSpectrum :
    SphereSpectrum planeLine :=
  sphereModel planeLine

/-- The bijection `SU(S^{-V}, S) ≃ S_V` of Rezk §8.3, p. 18, for `lineSphereSpectrum`. -/
theorem lineSphereSpectrum_represents
    (S : Spectrum.{0, 0} (IndexingSet.univ (U := planeE))) :
    Function.Bijective fun m : lineSphereSpectrum.spectrum ⟶ S =>
      m.hom.map planeLine
        (lineSphereSpectrum.unit.map planeLine le_rfl (OnePoint.some 0)) :=
  SphereSpectrum.bijective_eval lineSphereSpectrum S

/-- Separation from the degenerate model with identity unit: at level `V` the unit of
`lineSphereSpectrum` is not onto, whence `S^{-V} ≠ S^{-V}_pre`. -/
theorem lineSphereSpectrum_unit_not_surjective : ¬
    Function.Surjective
      (lineSphereSpectrum.unit.map planeLine le_rfl) :=
  sphereUnit_not_surjective planeLine
    planeLinePerp planeLinePerp_ne_zero

/-- The sum map `K × Kᗮ → H`, `(x, y) ↦ x + y`, pulls a compact set back into a product of two
closed balls. -/
theorem perpAdd_proper (K : Submodule ℝ H) (C : Set H)
    (_ : IsClosed C) (compact : IsCompact C) :
    ∃ (A : Set ↥K) (B : Set ↥Kᗮ),
      IsClosed A ∧ IsCompact A ∧ IsClosed B ∧ IsCompact B ∧
        (fun z : ↥K × ↥Kᗮ => (z.1 : H) + z.2) ⁻¹' C ⊆ A ×ˢ B := by
  obtain ⟨ρ, inside⟩ := compact.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, ?_⟩
  rintro ⟨x, y⟩ hxy
  have total : ‖(x : H) + y‖ ≤ ρ :=
    mem_closedBall_zero_iff.1 (inside hxy)
  -- the two summands are orthogonal
  have pythagoras : ‖(x : H) + y‖ * ‖(x : H) + y‖ =
      ‖(x : H)‖ * ‖(x : H)‖ + ‖(y : H)‖ * ‖(y : H)‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_real <|
      Submodule.inner_right_of_mem_orthogonal x.2 y.2
  have sum_nonneg := norm_nonneg ((x : H) + y)
  have x_nonneg := norm_nonneg (x : H)
  have y_nonneg := norm_nonneg (y : H)
  refine Set.mk_mem_prod ?_ ?_
  · exact mem_closedBall_zero_iff.2 (show ‖(x : H)‖ ≤ ρ by nlinarith)
  · exact mem_closedBall_zero_iff.2 (show ‖(y : H)‖ ≤ ρ by nlinarith)

/-- Addition `(x, y) ↦ x + y` as a map `S^K ∧ S^{H-K} → S^H`. -/
noncomputable def perpAdd (K : Submodule ℝ H) :
    C(OnePoint ↥K × OnePoint ↥Kᗮ, OnePoint H) where
  toFun := smashExtend fun z : ↥K × ↥Kᗮ => (z.1 : H) + z.2
  continuous_toFun :=
    continuous_smashExtend
      (Continuous.add (continuous_subtype_val.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd))
      (perpAdd_proper K)

/-- `perpAdd` sends `(s, ∞)` to `∞`. -/
theorem perpAdd_infty_right (K : Submodule ℝ H) (s : OnePoint ↥K) :
    perpAdd K (s, ∞) = ∞ := by
  induction s using OnePoint.rec <;> rfl

/-- The map to `S^{H×ℝ}` given by `((p, x), b) ↦ (p + b, x)`. -/
noncomputable def circleAux (K : Submodule ℝ H) :
    C((OnePoint ↥K × OnePoint ℝ) × OnePoint ↥Kᗮ, OnePoint (H × ℝ)) :=
  ContinuousMap.comp smashPair <|
    ContinuousMap.prodMk
      ((perpAdd K).comp
        ((ContinuousMap.fst.comp ContinuousMap.fst).prodMk ContinuousMap.snd))
      (ContinuousMap.snd.comp ContinuousMap.fst)

/-- With `z = (p, x)` fixed, `circleAux` takes `b = ∞` to `∞`. -/
theorem circleAux_infty (K : Submodule ℝ H)
    (z : OnePoint ↥K × OnePoint ℝ) :
    (circleAux K).curry z ∞ = ∞ :=
  calc
    (circleAux K).curry z ∞
        = smashPair (perpAdd K (z.1, ∞), z.2) := rfl
    _ = smashPair ((∞ : OnePoint H), z.2) := by rw [perpAdd_infty_right]
    _ = ∞ := rfl

/-- For finite-dimensional `E`, the unit `η : Σ^∞_pre S¹ → ℓ(Σ^∞_pre S¹)`,
`η_L(p, x) = (b ↦ (p + b, x))`. The target has levels
`ℓ(Σ^∞_pre S¹)_L = map_*(S^{E-L}, S^E ∧ S¹)`, where `S^E ∧ S¹` is taken to be `S^{E×ℝ}`. -/
noncomputable def circleUnit {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    SuspensionHom (∞ : OnePoint ℝ)
      (cofreePre (IndexingSet.univ (U := E)) (∞ : OnePoint (E × ℝ))) where
  map L :=
    { toFun := fun z => ⟨(circleAux L.1).curry z, circleAux_infty L.1 z⟩
      continuous_toFun :=
        Continuous.subtype_mk (circleAux L.1).curry.continuous
          (circleAux_infty L.1) }
  map_infty L x :=
    Subtype.ext <| ContinuousMap.ext fun _ => rfl
  map_base L s := Subtype.ext <| ContinuousMap.ext fun b => by
    change smashPair (perpAdd L.1 (s, b), (∞ : OnePoint ℝ)) = ∞
    generalize perpAdd L.1 (s, b) = r
    induction r using OnePoint.rec <;> rfl
  map_structureMap L M hLM p a x := Subtype.ext <| ContinuousMap.ext fun c => by
    induction c using OnePoint.rec with
    | infty => rfl
    | coe y =>
      change smashPair (OnePoint.some ((p : E) + a + y), x) =
        smashPair (OnePoint.some ((p : E) + (a + y)), x)
      rw [add_assoc]

/-- The pairing `S^E ∧ S¹ → S^{E×ℝ}`, with `S^E` read as the sphere of the top member `cfTop`. -/
noncomputable def circleQuot {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    C(OnePoint ↥(cfTop (E := E)).1 × OnePoint ℝ,
      OnePoint (E × ℝ)) where
  toFun := smashExtend fun z : ↥(cfTop (E := E)).1 × ℝ => ((z.1 : E), z.2)
  continuous_toFun := by
    have back : Continuous fun y : E × ℝ =>
        (⟨y.1, Submodule.mem_top⟩ : ↥(cfTop (E := E)).1) :=
      Continuous.subtype_mk continuous_fst _
    refine continuous_smashExtend_of_retract ?_ back continuous_snd
      (fun _ => rfl) fun _ => rfl
    exact Continuous.prodMk
      (continuous_subtype_val.comp continuous_fst) continuous_snd

/-- On the top level, evaluating the unit at `0` gives the pairing: `η_H(p, x)(0) = (p, x)`. -/
theorem circleUnit_top
    (z : OnePoint ↥(cfTop (E := H)).1 × OnePoint ℝ) :
    ((circleUnit (E := H)).map cfTop z).1 (OnePoint.some 0) =
      circleQuot z := by
  obtain ⟨s, x⟩ := z
  induction s using OnePoint.rec with
  | infty => rfl
  | coe p =>
    induction x using OnePoint.rec with
    | infty => rfl
    | coe x =>
      change OnePoint.some ((p : H) + 0, x) = OnePoint.some ((p : H), x)
      rw [add_zero]

/-- `ℓ(Σ^∞_pre S¹)` is the spectrification of `Σ^∞_pre S¹`: each map from `Σ^∞_pre S¹` to a
spectrum factors through `circleUnit` in exactly one way. -/
theorem circleUnit_universal {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Spectrum.{0, 0} (IndexingSet.univ (U := E)))
    (k : SuspensionHom (∞ : OnePoint ℝ) S.obj) :
    ∃! m : cofreeSpectrum (IndexingSet.univ (U := E)) (∞ : OnePoint (E × ℝ)) ⟶ S,
      ∀ L, (m.hom.map L).comp ((circleUnit (E := E)).map L) = k.map L := by
  -- The top level of `k` descends along the quotient map `S^E × S¹ → S^{E×ℝ}`.
  have hits : Function.Surjective (circleQuot (E := E)) := fun y => by
    induction y using OnePoint.rec with
    | infty => exact ⟨((∞ : OnePoint _), (∞ : OnePoint ℝ)), rfl⟩
    | coe y =>
      exact ⟨(OnePoint.some ⟨y.1, Submodule.mem_top⟩, OnePoint.some y.2), rfl⟩
  have isQuot : IsQuotientMap (circleQuot (E := E)) := by
    have cont := (circleQuot (E := E)).continuous
    exact cont.isClosedMap.isQuotientMap cont hits
  have incl_inj : Function.Injective
      fun z : ↥(cfTop (E := E)).1 × ℝ => ((z.1 : E), z.2) := by
    intro y z same
    have parts := Prod.ext_iff.1 same
    exact Prod.ext (Subtype.ext parts.1) parts.2
  have descends : Function.FactorsThrough (k.map cfTop) (circleQuot (E := E)) :=
    factorsThrough_smashExtend
      (f := fun z : ↥(cfTop (E := E)).1 × ℝ => ((z.1 : E), z.2))
      incl_inj (fun z => k.map cfTop z) (S.obj.base cfTop) (by
        rintro ⟨s, θ⟩ (hs | hθ)
        · change s = ∞ at hs
          subst hs
          exact k.map_infty cfTop θ
        · change θ = ∞ at hθ
          subst hθ
          exact k.map_base cfTop s)
  let desc := isQuot.lift (k.map cfTop) descends
  have desc_quot (z : OnePoint ↥(cfTop (E := E)).1 × OnePoint ℝ) :
      desc (circleQuot z) = k.map cfTop z :=
    DFunLike.congr_fun (isQuot.lift_comp (k.map cfTop) descends) z
  have desc_infty : desc ∞ = S.obj.base cfTop :=
    (desc_quot (∞, ∞)).trans (k.map_infty _ _)
  -- The descended map extends to a map of spectra, which restricts to `k`.
  let F := cofreeLift (W := cfTop) cfTop_eq S desc desc_infty
  have F_unit : ∀ L, (F.hom.map L).comp ((circleUnit (E := E)).map L) = k.map L := by
    intro L
    refine ContinuousMap.ext fun ⟨s, θ⟩ => ?_
    refine (S.property L cfTop (le_of_top cfTop_eq L)).injective ?_
    refine Subtype.ext <| ContinuousMap.ext fun β => ?_
    change S.obj.structureMap L cfTop (le_of_top cfTop_eq L)
        (F.hom.map L ((circleUnit (E := E)).map L (s, θ)), β) =
      S.obj.structureMap L cfTop (le_of_top cfTop_eq L) (k.map L (s, θ), β)
    rw [cofreeLift_spec]
    induction s using OnePoint.rec with
    | infty =>
      rw [k.map_infty, S.obj.structureMap_base, (circleUnit (E := E)).map_infty]
      exact desc_infty
    | coe s =>
      induction θ using OnePoint.rec with
      | infty =>
        rw [k.map_base, S.obj.structureMap_base, (circleUnit (E := E)).map_base]
        exact desc_infty
      | coe θ =>
        induction β using OnePoint.rec with
        | infty =>
          rw [S.obj.structureMap_infty]
          exact desc_infty
        | coe β =>
          rw [← k.map_structureMap L cfTop (le_of_top cfTop_eq L) s β, ← desc_quot]
          change desc (OnePoint.some ((s : E) + ((β : E) + 0), θ)) =
            desc (OnePoint.some ((s : E) + (β : E), θ))
          rw [add_zero]
  -- For uniqueness, every point of the top level is a value of the unit.
  refine ⟨F, F_unit, fun G G_unit => ?_⟩
  refine cofree_hom_ext cfTop_eq fun r => ?_
  obtain ⟨z, hz⟩ := hits (r.1 (OnePoint.some 0))
  have reach : (circleUnit (E := E)).map cfTop z = r :=
    cofree_ext_top cfTop_eq <| (circleUnit_top z).trans hz
  rw [← reach]
  refine (DFunLike.congr_fun (G_unit cfTop) z).trans ?_
  exact (DFunLike.congr_fun (F_unit cfTop) z).symm

/-- **Model of `SuspensionHom`**: for the circle `S¹ = ℝ ∪ {∞}`, a non-discrete space with base
point `∞`, and the universe `E = ℝ²`, this is the unit `η : Σ^∞_pre S¹ → Σ^∞S¹` with target the
spectrum `Z ↦ map_*(S^{ℝ²-Z}, S^{ℝ²} ∧ S¹)`, given by `η_Z(p, x) = (b ↦ (p + b, x))`.
Clauses carrying content: `map`, whose adjoint `S¹ → (Σ^∞S¹)_0`, `x ↦ η_0(1, x)`, is injective by
`circleSuspensionUnit_adjoint_injective` and hence is not the identity of a discrete `S⁰`;
`map_infty` and `map_base`, the smash relations at `∞ ∈ S^Z` and at the base point `∞ ∈ S¹`; and
`map_structureMap`, which says `η_W(v + a, x) = i_{V,W}(η_V(v, x), a)` for the levels
`0 ⊊ ℝe₀ ⊊ ℝ²`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, p. 18: the suspension spectrum of a space
is `Σ^∞X = ℓ(Σ^∞_pre X)`, and it receives this unit from the suspension prespectrum.
First theorem: `circleSuspensionSpectrum_adjunction`, the bijection
`SU(Σ^∞S¹, Y) ≃ map_*(S¹, Y_0)` induced by this unit.
Separation: `circleSuspensionUnit_not_surjective`. The nearest degenerate model regards
`Σ^∞_pre S¹` as its own spectrification, with the identity-adjoint unit
`Σ^∞_pre S¹ → Σ^∞_pre S¹`, which is onto at level `0`; the present unit
`S⁰ ∧ S¹ → Ω^{ℝ²}(S^{ℝ²} ∧ S¹)` misses `b ↦ (-b, 0)`. Moreover
`circleSuspensionUnit_not_through_two_points` distinguishes it from `suspensionUnitSphere`, the
unit of `Σ^∞S⁰`, where `X = S⁰` is discrete. -/
noncomputable def circleSuspensionUnit : SuspensionHom (∞ : OnePoint ℝ)
    (cofreePre (IndexingSet.univ (U := planeE))
      (∞ : OnePoint (planeE × ℝ))) :=
  circleUnit

/-- **Model of `SuspensionSpectrum`**: over `E = ℝ²`, the suspension spectrum
`Σ^∞S¹ = ℓ(Σ^∞_pre S¹)` of the circle. It is `Z ↦ map_*(S^{ℝ²-Z}, S^{ℝ²} ∧ S¹)`, a genuine
spectrum by `cofreePre_isSpectrum`, and its unit is `circleSuspensionUnit`.
Clauses carrying content: `spectrum`, with levels `Ω^{ℝ²-Z}S³` in place of the prespectrum levels
`S^Z ∧ S¹`; `unit`, discussed at `circleSuspensionUnit`; and `universal`, which is
`circleUnit_universal`.
We take a finite-dimensional universe because there `ℓ(P)_Z = Ω^{ℝ²-Z}P_{ℝ²}`, whereas the library
has no construction of the spectrification `ℓ` over `ℝ^∞`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, Modules, and Algebras in Stable Homotopy Theory, Ch. I.
See more: the sphere spectra `S^n = Σ^∞S^n` are named in Schwede, Global homotopy theory,
arXiv:1802.09382, Example 3.1.42; Cohen, Bundles, Homotopy, and Manifolds; the definition used here,
the spectrification of the suspension prespectrum together with its universal unit, is the one in
Rezk, Notes on the Hopkins–Miller theorem, §8.3, p. 18. The present term is the case `n = 1`, `S¹ =
Σ^∞S¹`. First theorem: `circleSuspensionSpectrum_adjunction`. Separation:
`circleSuspensionUnit_not_surjective`. The nearest degenerate model, `Σ^∞_pre S¹` as its own
spectrification with the identity unit, is excluded since the unit fails to be onto at
level `0`, just as in `lineSphereSpectrum_unit_not_surjective`. -/
noncomputable def circleSuspensionSpectrum : SuspensionSpectrum
    (IndexingSet.univ (U := planeE)) (∞ : OnePoint ℝ) where
  spectrum := cofreeSpectrum (IndexingSet.univ (U := planeE))
    (∞ : OnePoint (planeE × ℝ))
  unit := circleSuspensionUnit
  universal := circleUnit_universal

/-- The homeomorphism of `K` with `K - 0`, the complement of `0` in `K`. -/
def subZeroHomeo (K : Submodule ℝ U) :
    ↥K ≃ₜ ↥(K ⊓ (zeroLevel (U := U)).1ᗮ) where
  toFun x := ⟨x, x.2, mem_zeroLevel_orthogonal x.1⟩
  invFun y := ⟨y, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- The identification `S^K ≅ S^{K-0}` induced on one-point compactifications. -/
def subZeroMap (K : Submodule ℝ U) :
    C(OnePoint ↥K, OnePoint ↥(K ⊓ (zeroLevel (U := U)).1ᗮ)) where
  toFun := (subZeroHomeo K).onePointCongr
  continuous_toFun := (subZeroHomeo K).onePointCongr.continuous

/-- A based map `f : T → P_0` gives a map `Σ^∞_pre T → P`, namely
`(s, t) ↦ i_{0,L}(f t, s)` at level `L`. -/
def suspensionOfMap {T : Type v} [TopologicalSpace T] {t₀ : T}
    (P : Prespectrum.{u, w} (IndexingSet.univ (U := U)))
    (f : C(T, P.space zeroLevel)) (based : f t₀ = P.base zeroLevel) :
    SuspensionHom t₀ P where
  map L :=
    (P.structureMap zeroLevel L bot_le).comp
      ((f.comp ContinuousMap.snd).prodMk
        ((subZeroMap L.1).comp ContinuousMap.fst))
  map_infty _ _ := P.structureMap_infty _ _ _ _
  map_base L s := by
    change P.structureMap zeroLevel L bot_le (f t₀, subZeroMap L.1 s) = _
    rw [based]
    exact P.structureMap_base _ _ _ _
  map_structureMap L M hLM s b t :=
    (P.structureMap_trans zeroLevel L M bot_le hLM (f t) (subZeroHomeo L.1 s) b).symm

/-- The adjunction `SU(Σ^∞T, P) ≃ map_*(T, P_0)` of Rezk §8.3, p. 18, for any suspension spectrum
over `U`: the assignment `m ↦ (t ↦ m_0(η_0(1, t)))` is injective, and every based map is a
value. -/
theorem SuspensionSpectrum.adjunction {T : Type v} [TopologicalSpace T] {t₀ : T}
    (S : SuspensionSpectrum (IndexingSet.univ (U := U)) t₀)
    (P : Spectrum.{u, w} (IndexingSet.univ (U := U))) :
    Function.Injective (fun (m : S.spectrum ⟶ P) (t : T) =>
        m.hom.map zeroLevel (S.unit.map zeroLevel (OnePoint.some 0, t))) ∧
      ∀ f : C(T, P.obj.space zeroLevel), f t₀ = P.obj.base zeroLevel →
        ∃ m : S.spectrum ⟶ P, ∀ t,
          m.hom.map zeroLevel (S.unit.map zeroLevel (OnePoint.some 0, t)) = f t := by
  refine ⟨fun m n agree => ?_, fun f based => ?_⟩
  · have same : suspensionComp S.unit m.hom = suspensionComp S.unit n.hom :=
      SuspensionHom.ext_zero fun t => congrFun agree t
    obtain ⟨c, -, uniq⟩ := S.universal P (suspensionComp S.unit m.hom)
    have hm : m = c := uniq m fun L => rfl
    have hn : n = c := uniq n fun L => by
      rw [same]
      rfl
    exact hm.trans hn.symm
  · obtain ⟨m, factor, -⟩ := S.universal P (suspensionOfMap P.obj f based)
    refine ⟨m, fun t => ?_⟩
    exact (DFunLike.congr_fun (factor zeroLevel) (OnePoint.some 0, t)).trans
      (P.obj.structureMap_self zeroLevel (f t))

/-- The case of `circleSuspensionSpectrum` in Rezk §8.3, p. 18:
`SU(Σ^∞S¹, S) ≃ map_*(S¹, S_0)`. -/
theorem circleSuspensionSpectrum_adjunction (S : Spectrum.{0, 0}
      (IndexingSet.univ (U := planeE))) :
    Function.Injective
        (fun (m : circleSuspensionSpectrum.spectrum ⟶ S) (t : OnePoint ℝ) =>
          m.hom.map zeroLevel
            (circleSuspensionSpectrum.unit.map zeroLevel (OnePoint.some 0, t))) ∧
      ∀ f : C(OnePoint ℝ, S.obj.space zeroLevel), f ∞ = S.obj.base zeroLevel →
        ∃ m : circleSuspensionSpectrum.spectrum ⟶ S, ∀ t,
          m.hom.map zeroLevel
            (circleSuspensionSpectrum.unit.map zeroLevel (OnePoint.some 0, t)) = f t :=
  SuspensionSpectrum.adjunction
    circleSuspensionSpectrum S

/-- Distinct points `t` of the circle have distinct images `η_0(1, t)` in `(Σ^∞S¹)_0`: the adjoint
of `circleSuspensionUnit` is injective. -/
theorem circleSuspensionUnit_adjoint_injective : Function.Injective
    fun t : OnePoint ℝ => circleSuspensionUnit.map zeroLevel (OnePoint.some 0, t) := by
  intro θ ψ same
  -- Evaluate both loops at `0`.
  have at0 := congrArg (fun r : (cofreePre (IndexingSet.univ (U := planeE))
    (∞ : OnePoint (planeE × ℝ))).space zeroLevel => r.1 (OnePoint.some 0)) same
  induction ψ using OnePoint.rec with
  | infty =>
    induction θ using OnePoint.rec with
    | infty => rfl
    | coe θ => exact absurd at0 (OnePoint.coe_ne_infty _)
  | coe ψ =>
    induction θ using OnePoint.rec with
    | infty => exact absurd at0 (OnePoint.infty_ne_coe _)
    | coe θ => exact congrArg OnePoint.some (congrArg Prod.snd (OnePoint.coe_injective at0))

/-- Separation: no two-point space factors the adjoint of `circleSuspensionUnit`, in contrast with
the adjoint of `suspensionUnitSphere`, the unit of `Σ^∞S⁰`. Indeed the adjoint is injective and
`S¹` has more than two points. -/
theorem circleSuspensionUnit_not_through_two_points : ¬ ∃ (c : OnePoint ℝ → Bool)
      (d : Bool → (cofreePre
        (IndexingSet.univ (U := planeE)) (∞ : OnePoint (planeE × ℝ))).space zeroLevel),
      ∀ t, circleSuspensionUnit.map zeroLevel (OnePoint.some 0, t) = d (c t) := by
  rintro ⟨c, d, factor⟩
  have inj : Function.Injective c := fun x y hxy =>
    circleSuspensionUnit_adjoint_injective
      ((factor x).trans ((congrArg d hxy).trans (factor y).symm))
  exact not_injective_infinite_finite (c ∘ (OnePoint.some : ℝ → OnePoint ℝ))
    (inj.comp OnePoint.coe_injective)

/-- The map `I × S^P → S^{I×P}` that is the identity on `I × P` and sends each `(t, ∞)` to `∞`;
it exhibits `I₊ ∧ S^P ≅ S^{I×P}`. -/
noncomputable def cylMap {P : Type}
    [TopologicalSpace P] [T2Space P] :
    C(unitInterval × OnePoint P,
      OnePoint (unitInterval × P)) :=
  ContinuousMap.comp smashPair <|
    ContinuousMap.prodMap ⟨OnePoint.some, OnePoint.continuous_coe⟩
      (ContinuousMap.id _)

/-- Auxiliary map for `tensorUnit`, in uncurried form: `((t, r), b) ↦ (t, r(b))`. -/
noncomputable def tensorAux {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type} [TopologicalSpace P] [T2Space P]
    (L : IndexingSet.univ (U := E)) :
    C((unitInterval ×
          (cofreePre (IndexingSet.univ (U := E)) (∞ : OnePoint P)).space L) ×
        OnePoint ↥L.1ᗮ,
      OnePoint (unitInterval × P)) :=
  ⟨fun q => cylMap (q.1.1, q.1.2.1 q.2),
    cylMap.continuous.comp <|
      (continuous_fst.comp continuous_fst).prodMk <|
        continuous_eval.comp <|
          (continuous_subtype_val.comp
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd⟩

/-- For fixed `z = (t, r)`, the map `b ↦ tensorAux((t, r), b)` preserves the base point. -/
theorem tensorAux_infty {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type} [TopologicalSpace P] [T2Space P]
    (L : IndexingSet.univ (U := E))
    (z : unitInterval ×
      (cofreePre (IndexingSet.univ (U := E)) (∞ : OnePoint P)).space L) :
    (tensorAux L).curry z ∞ = ∞ := by
  change cylMap (z.1, z.2.1 ∞) = ∞
  rw [z.2.2]
  rfl

/-- Let `E` be finite-dimensional and `X = ℓ(P ↦ S^P)` the spectrum whose top level is `S^P`. This
is the unit `η : (I ⊗ X)_pre → ℓ((I ⊗ X)_pre)`, `η_Z(t, r) = (b ↦ (t, r(b)))`, where the target is
`ℓ((I ⊗ X)_pre)_Z = map_*(S^{E-Z}, S^{I×P})` and `S^{I×P} = I₊ ∧ S^P`. -/
noncomputable def tensorUnit {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type} [TopologicalSpace P] [T2Space P] :
    TensorHom unitInterval
      (cofreePre (IndexingSet.univ (U := E)) (∞ : OnePoint P))
      (cofreePre (IndexingSet.univ (U := E))
        (∞ : OnePoint (unitInterval × P))) where
  map L :=
    { toFun := fun z => ⟨(tensorAux L).curry z, tensorAux_infty L z⟩
      continuous_toFun :=
        Continuous.subtype_mk (tensorAux L).curry.continuous
          (tensorAux_infty L) }
  map_base _ _ := Subtype.ext <| ContinuousMap.ext fun _ => rfl
  map_structureMap _ _ _ _ _ := Subtype.ext <| ContinuousMap.ext fun _ => rfl

/-- `ℓ((I ⊗ X)_pre)` is the spectrification of `(I ⊗ X)_pre`: every map from the latter to a
spectrum factors uniquely through `tensorUnit`. -/
theorem tensorUnit_universal
    {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type} [TopologicalSpace P]
    [T2Space P] [LocallyCompactSpace P]
    (S : Spectrum.{0, 0} (IndexingSet.univ (U := E)))
    (k : TensorHom unitInterval
      (cofreePre (IndexingSet.univ (U := E)) (∞ : OnePoint P)) S.obj) :
    ∃! m : cofreeSpectrum (IndexingSet.univ (U := E))
        (∞ : OnePoint (unitInterval × P)) ⟶ S,
      ∀ L, (m.hom.map L).comp
        ((tensorUnit (E := E) (P := P)).map L) = k.map L := by
  -- two distinct points with the same image under `cylMap` both lie over `∞`
  have fibres : ∀ (s t : unitInterval) (a b : OnePoint P),
      cylMap (s, a) = cylMap (t, b) → (a = ∞ ∧ b = ∞) ∨ (s = t ∧ a = b) := by
    intro s t a b same
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec with
      | infty => exact Or.inl ⟨rfl, rfl⟩
      | coe w => exact absurd same (OnePoint.infty_ne_coe _)
    | coe v =>
      induction b using OnePoint.rec with
      | infty => exact absurd same (OnePoint.coe_ne_infty _)
      | coe w =>
        have pair : (s, v) = (t, w) := OnePoint.coe_injective same
        exact Or.inr ⟨congrArg Prod.fst pair,
          congrArg OnePoint.some (congrArg Prod.snd pair)⟩
  have onto : Function.Surjective (cylMap (P := P)) := by
    intro c
    induction c using OnePoint.rec with
    | infty => exact ⟨(0, ∞), rfl⟩
    | coe q => exact ⟨(q.1, OnePoint.some q.2), rfl⟩
  let value := cofreeEv (I := IndexingSet.univ (U := E))
    (cfTop (E := E)) (∞ : OnePoint P)
  let point := cofreeTopEmb (W := cfTop (E := E))
    cfTop_eq (∞ : OnePoint P)
  -- the top level of `(I ⊗ X)_pre` maps onto `S^{I×P}` by a quotient map
  let collapse : C(unitInterval ×
        (cofreePre (IndexingSet.univ (U := E)) (∞ : OnePoint P)).space cfTop,
      OnePoint (unitInterval × P)) :=
    (cylMap (P := P)).comp
      (ContinuousMap.prodMap (ContinuousMap.id unitInterval) value)
  have value_quot :
      IsQuotientMap (Prod.map (id : unitInterval → unitInterval) value) := by
    refine IsQuotientMap.of_inverse
      (f := Prod.map (id : unitInterval → unitInterval) point) ?_ ?_ (fun _ => rfl)
    · exact continuous_id.prodMap point.continuous
    · exact continuous_id.prodMap value.continuous
  have cyl_quot : IsQuotientMap (cylMap (P := P)) :=
    (cylMap (P := P)).continuous.isClosedMap.isQuotientMap
      (cylMap (P := P)).continuous onto
  have collapse_quot : IsQuotientMap collapse := cyl_quot.comp value_quot
  -- the top level of `k` is constant on the fibres of `collapse`
  have over_infty : ∀ (s : unitInterval)
      (r : (cofreePre (IndexingSet.univ (U := E)) (∞ : OnePoint P)).space cfTop),
      r.1 (OnePoint.some 0) = ∞ → k.map cfTop (s, r) = S.obj.base cfTop := by
    intro s r r_infty
    have r_base : r = (cofreePre _ _).base cfTop :=
      cofree_ext_top cfTop_eq r_infty
    rw [r_base]
    exact k.map_base _ _
  have descends : Function.FactorsThrough (k.map cfTop) collapse := by
    rintro ⟨s, r⟩ ⟨t, q⟩ same
    have same_cyl : cylMap (s, r.1 (OnePoint.some 0)) =
        cylMap (t, q.1 (OnePoint.some 0)) := same
    obtain ⟨r_infty, q_infty⟩ | ⟨st, rq⟩ := fibres _ _ _ _ same_cyl
    · exact (over_infty s r r_infty).trans (over_infty t q q_infty).symm
    · have r_eq : r = q := cofree_ext_top cfTop_eq rq
      rw [st, r_eq]
  let desc := collapse_quot.lift (k.map cfTop) descends
  have desc_apply : ∀ z, desc (collapse z) = k.map cfTop z := fun z =>
    DFunLike.congr_fun (collapse_quot.lift_comp _ descends) z
  have desc_infty : desc ∞ = S.obj.base cfTop :=
    (desc_apply (0, (cofreePre _ _).base cfTop)).trans (k.map_base _ _)
  let m : cofreeSpectrum (IndexingSet.univ (U := E))
      (∞ : OnePoint (unitInterval × P)) ⟶ S :=
    cofreeLift cfTop_eq S desc desc_infty
  have factor : ∀ L, (m.hom.map L).comp
      ((tensorUnit (E := E) (P := P)).map L) = k.map L := by
    intro L
    refine ContinuousMap.ext fun ⟨s, r⟩ =>
      (S.property L cfTop (le_of_top cfTop_eq L)).injective
        (Subtype.ext (ContinuousMap.ext fun b => ?_))
    change S.obj.structureMap L cfTop _
        (m.hom.map L ((tensorUnit (E := E) (P := P)).map L (s, r)), b) =
      S.obj.structureMap L cfTop _ (k.map L (s, r), b)
    rw [cofreeLift_spec, ← k.map_structureMap L cfTop (le_of_top cfTop_eq L) s (r, b),
      ← desc_apply]
    rfl
  -- uniqueness holds because the unit is onto at the top level
  refine ⟨m, factor, fun n hn => cofree_hom_ext cfTop_eq fun r => ?_⟩
  obtain ⟨z, hz⟩ := collapse_quot.surjective (r.1 (OnePoint.some 0))
  have hit : (tensorUnit (E := E) (P := P)).map cfTop z = r :=
    cofree_ext_top cfTop_eq hz
  rw [← hit]
  exact (DFunLike.congr_fun (hn cfTop) z).trans
    (DFunLike.congr_fun (factor cfTop) z).symm

/-- **Model of `Tensor`**: with `K = I` the unit interval and `S = S^{-0}` the sphere spectrum
(`sphereModel 0`) over the two-dimensional universe `E = ℝ²`, the cylinder
`I ⊗ S = ℓ((I ⊗ S)_pre)`. It is the spectrum `Z ↦ map_*(S^{ℝ²-Z}, I₊ ∧ S^{ℝ²})`, where
`I₊ ∧ S^{ℝ²} = S^{I×ℝ²}` (a genuine spectrum by `cofreePre_isSpectrum`), and its unit is
`η_Z(t, r) = (b ↦ (t, r(b)))`.
Clauses carrying content: `spectrum`; `unit`, which varies with `t ∈ I`, as
`η(0, -) ≠ η(1, -)` by `cylinderSphere_ends_ne`, and whose `map_structureMap` is tested at
`0 ⊊ ℝe₀ ⊊ ℝ²`; and `universal`, which is `tensorUnit_universal`.
We take a finite-dimensional universe because the library does not construct the
spectrification over `ℝ^∞`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, p. 18: there `K ⊗ X` is the
spectrification of the prespectrum `(K ⊗ X)_pre` with levels `K₊ ∧ X_V`.
First theorem: Prop. 8.4, `cylinderSphere_adjunction` (`SU(I ⊗ S, Y) ≃ SU(S, Y^I)`).
Separation: `cylinderSphere_ends_ne`. The nearest degenerate model is `* ⊗ S = S` with unit
`η(*, x) = x` (`tensorPUnitUnit`, `tensor_punit_universal`); it has a single end, whereas the
ends `t = 0` and `t = 1` are different here. -/
noncomputable def cylinderSphere : Tensor unitInterval
    (sphereModel (zeroLevel (U := planeE))).spectrum where
  spectrum := cofreeSpectrum (IndexingSet.univ (U := planeE))
    (∞ : OnePoint (unitInterval ×
      ↥(zeroLevel (U := planeE)).1ᗮ))
  unit := tensorUnit
  universal := tensorUnit_universal

/-- Rezk Prop. 8.4, p. 18, `SU(K ⊗ X, Y) ≃ SU(X, Y^K)`: sending `f` to the adjoint `(f ∘ η)^♭`
is a bijection from the maps `K ⊗ X → Y` to the maps from `X` into the cotensor `Y^K`. -/
theorem Tensor.adjunction
    {I : IndexingSet U} {K : Type v}
    [TopologicalSpace K] [LocallyCompactSpace K]
    {W : Spectrum.{u, v} I}
    (R : Tensor K W) (S : Spectrum.{u, v} I) :
    Function.Bijective (fun m : R.spectrum ⟶ S =>
      tensorHomEquiv W.obj S.obj (tensorComp R.unit m.hom)) := by
  refine ⟨fun m n same => ?_, fun j => ?_⟩
  · have unit_eq : tensorComp R.unit m.hom = tensorComp R.unit n.hom :=
      (tensorHomEquiv W.obj S.obj).injective same
    refine (R.universal S (tensorComp R.unit m.hom)).unique (fun L => rfl) (fun L => ?_)
    rw [unit_eq]
    rfl
  · obtain ⟨m, factor, -⟩ := R.universal S ((tensorHomEquiv W.obj S.obj).symm j)
    have unit_eq : tensorComp R.unit m.hom =
        (tensorHomEquiv W.obj S.obj).symm j := TensorHom.ext (funext factor)
    exact ⟨m, (congrArg (tensorHomEquiv W.obj S.obj) unit_eq).trans
      (Equiv.apply_symm_apply _ _)⟩

/-- The case `cylinderSphere` of Rezk Prop. 8.4, p. 18: `SU(I ⊗ S, Y) ≃ SU(S, Y^I)`. -/
theorem cylinderSphere_adjunction (S : Spectrum.{0, 0}
      (IndexingSet.univ (U := planeE))) :
    Function.Bijective
      (fun m : cylinderSphere.spectrum ⟶ S =>
        tensorHomEquiv _ S.obj
          (tensorComp cylinderSphere.unit m.hom)) :=
  Tensor.adjunction cylinderSphere S

/-- The top level of `S` is `S_{ℝ²} = S^{ℝ²}`; this is its point `1`. -/
noncomputable def sphereTopOne : (cofreePre
      (IndexingSet.univ (U := planeE))
      (∞ : OnePoint ↥(zeroLevel (U := planeE)).1ᗮ)).space
        cfTop :=
  cofreeTopEmb (W := cfTop)
    cfTop_eq _ (OnePoint.some 0)

/-- Separation: at `1 ∈ S_{ℝ²}` the ends `t = 0` and `t = 1` of the cylinder take different
values. -/
theorem cylinderSphere_ends_ne : cylinderSphere.unit.map cfTop (0, sphereTopOne)
    ≠ cylinderSphere.unit.map cfTop (1, sphereTopOne) := by
  intro same
  have at0 := congrArg (fun r : (cofreePre (IndexingSet.univ (U := planeE))
      (∞ : OnePoint (unitInterval × ↥(zeroLevel (U := planeE)).1ᗮ))).space
        cfTop => r.1 (OnePoint.some 0)) same
  have times := congrArg (fun z => (z.1 : ℝ)) (OnePoint.coe_injective at0)
  simp at times

/-- The vector `e₀` of `ℝ² - 0 = ℝ²`, giving a point of `S^{ℝ²-0}` other than `0` and `∞`. -/
noncomputable def planeZeroPerp :
    ↥(zeroLevel (U := planeE)).1ᗮ :=
  ⟨EuclideanSpace.single 0 1,
    mem_zeroLevel_orthogonal _⟩

/-- The point of `(Σ^∞S¹)_0` given by the based map `S^{ℝ²-0} → S^{ℝ²} ∧ S¹`, `b ↦ (-b, 0)`. -/
noncomputable def circleNegPoint :
    (cofreePre (IndexingSet.univ (U := planeE))
      (∞ : OnePoint (planeE × ℝ))).space
        zeroLevel :=
  ⟨((circleAux (zeroLevel (U := planeE)).1).curry
        (OnePoint.some 0, OnePoint.some 0)).comp
      ⟨(Homeomorph.neg _).onePointCongr,
        (Homeomorph.neg _).onePointCongr.continuous⟩,
    circleAux_infty (zeroLevel (U := planeE)).1
      (OnePoint.some 0, OnePoint.some 0)⟩

/-- Separation: level `0` of `circleSuspensionUnit`,
`S⁰ ∧ S¹ → (Σ^∞S¹)_0 = Ω^{ℝ²}(S^{ℝ²} ∧ S¹)`, is not onto, since `b ↦ (-b, 0)` is not in its
image. This tells `circleSuspensionUnit` and `circleSuspensionSpectrum` apart from the nearest
degenerate model, in which `Σ^∞_pre S¹` is its own spectrification and the unit is `η = id`
(the identity-adjoint unit), onto at level `0`. -/
theorem circleSuspensionUnit_not_surjective : ¬ Function.Surjective
    (circleSuspensionUnit.map zeroLevel) := by
  intro onto
  obtain ⟨⟨s, t⟩, hit⟩ := onto circleNegPoint
  -- evaluate both maps at `e₀`
  have at_e := congrArg (fun r : (cofreePre (IndexingSet.univ (U := planeE))
      (∞ : OnePoint (planeE × ℝ))).space zeroLevel =>
        r.1 (OnePoint.some planeZeroPerp)) hit
  induction s using OnePoint.rec with
  | infty => exact OnePoint.infty_ne_coe _ at_e
  | coe v =>
    induction t using OnePoint.rec with
    | infty => exact OnePoint.infty_ne_coe _ at_e
    | coe θ =>
      have reflect :
          (v : planeE) + (planeZeroPerp : planeE) =
            ((0 : ↥(zeroLevel (U := planeE)).1) : planeE)
              + -(planeZeroPerp : planeE) :=
        congrArg Prod.fst (OnePoint.coe_injective at_e)
      have v_zero : (v : planeE) = 0 := (Submodule.mem_bot ℝ).1 v.2
      rw [v_zero, zero_add, ZeroMemClass.coe_zero, zero_add] at reflect
      -- `reflect` reads `e₀ = -e₀`, which forces `e₀ = 0`
      have double : (2 : ℝ) • (planeZeroPerp : planeE) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.1 reflect
      have e_zero : (planeZeroPerp : planeE) = 0 :=
        (smul_eq_zero.1 double).resolve_left two_ne_zero
      have coord := congrArg (fun z : planeE => z 0) e_zero
      simp [planeZeroPerp] at coord

/-- A homeomorphism `h : E - L ≅ T'` gives a unit `S^{-L}_pre → (M ↦ map_*(S^{E-M}, S^{T'}))`,
namely `η_M(x) = (b ↦ h(x + b))`. -/
noncomputable def sphereUnitOf
    {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : IndexingSet E} (L : A)
    {T' : Type} [TopologicalSpace T'] (h : ↥L.1ᗮ ≃ₜ T') :
    SphereHom L (cofreePre A (∞ : OnePoint T')) where
  map M hM :=
    ⟨fun x => ⟨((ContinuousMap.mk h.onePointCongr h.onePointCongr.continuous).comp
        ((cfAdd L.1 M.1 hM).comp ContinuousMap.prodSwap)).curry x, rfl⟩,
      (((ContinuousMap.mk h.onePointCongr h.onePointCongr.continuous).comp
        ((cfAdd L.1 M.1 hM).comp ContinuousMap.prodSwap)).curry.continuous.subtype_mk _)⟩
  map_infty M hM := Subtype.ext <| ContinuousMap.ext fun b => by
    change h.onePointCongr (cfAdd L.1 M.1 hM (b, ∞)) = ∞
    rw [cfAdd_infty_right]
    rfl
  map_structureMap M N hM hN x a := Subtype.ext <| ContinuousMap.ext fun b => by
    induction b using OnePoint.rec with
    | infty => rfl
    | coe c =>
      refine congrArg h.onePointCongr (congrArg OnePoint.some (Subtype.ext ?_))
      exact add_assoc (x : E) a c

/-- Let the indexing set `A` have the top member `E`. Then `M ↦ map_*(S^{E-M}, S^{T'})`, with the
unit `sphereUnitOf`, has the universal property of the spectrification `ℓ(S^{-L}_pre)`. -/
theorem sphereUnitOf_universal
    {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : IndexingSet E} {top : A} (top_eq : top.1 = ⊤) (L : A)
    {T' : Type} [TopologicalSpace T']
    [T2Space T'] [LocallyCompactSpace T']
    (h : ↥L.1ᗮ ≃ₜ T') (S : Spectrum.{0, 0} A)
    (k : SphereHom L S.obj) :
    ∃! m : cofreeSpectrum A (∞ : OnePoint T') ⟶ S,
      ∀ M hM, (m.hom.map M).comp
        ((sphereUnitOf L h).map M hM) = k.map M hM := by
  have below : L.1 ≤ top.1 := le_of_top top_eq L
  have full : ∀ z : E, z ∈ top.1 := fun z => by
    rw [top_eq]
    exact Submodule.mem_top
  -- as `top` is all of `E`, the spaces `top - L` and `E - L` agree
  let widen : ↥(top.1 ⊓ L.1ᗮ) ≃ₜ ↥L.1ᗮ :=
    { toFun := fun a => ⟨a.1, a.2.2⟩
      invFun := fun c => ⟨c.1, full c.1, c.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  let J := (widen.trans h).onePointCongr
  -- the top level of the unit, evaluated at `0`, is the homeomorphism `J`
  have unit_top : ∀ a, ((sphereUnitOf L h).map top below a).1 (OnePoint.some 0) = J a := by
    intro pt
    induction pt using OnePoint.rec with
    | infty => rfl
    | coe c =>
      change OnePoint.some (h ⟨(c : E) + (0 : E), _⟩) = OnePoint.some (h ⟨(c : E), c.2.2⟩)
      refine congrArg (fun z => OnePoint.some (h z)) (Subtype.ext ?_)
      exact add_zero (c : E)
  -- transport the top level of `k` along `J`
  let desc : C(OnePoint T', S.obj.space top) :=
    (k.map top below).comp ⟨J.symm, J.symm.continuous⟩
  have desc_J : ∀ a, desc (J a) = k.map top below a := by
    intro a
    change k.map top below (J.symm (J a)) = _
    rw [J.symm_apply_apply]
  have desc_infty : desc ∞ = S.obj.base top :=
    (desc_J ∞).trans (k.map_infty _ _)
  let m := cofreeLift top_eq S desc desc_infty
  have factor : ∀ M hM, (m.hom.map M).comp
      ((sphereUnitOf L h).map M hM) = k.map M hM := by
    intro M hM
    refine ContinuousMap.ext fun pt =>
      (S.property M top (le_of_top top_eq M)).injective
        (Subtype.ext (ContinuousMap.ext fun dir => ?_))
    change S.obj.structureMap M top _
        (m.hom.map M ((sphereUnitOf L h).map M hM pt), dir) =
      S.obj.structureMap M top _ (k.map M hM pt, dir)
    rw [cofreeLift_spec]
    induction pt using OnePoint.rec with
    | infty =>
      rw [(sphereUnitOf L h).map_infty]
      rw [k.map_infty, S.obj.structureMap_base]
      exact desc_infty
    | coe c =>
      induction dir using OnePoint.rec with
      | infty =>
        rw [S.obj.structureMap_infty]
        exact desc_infty
      | coe d =>
        refine Eq.trans ?_ ((desc_J _).trans
          (k.map_structureMap M top hM (le_of_top top_eq M) c d))
        change desc (OnePoint.some (h ⟨(c : E) + ((d : E) + 0), _⟩)) =
          desc (OnePoint.some (h ⟨(c : E) + (d : E), _⟩))
        have same_sum : (c : E) + ((d : E) + 0) = (c : E) + (d : E) := by
          rw [add_zero]
        refine congrArg (fun z => desc (OnePoint.some (h z))) (Subtype.ext ?_)
        exact same_sum
  refine ⟨m, factor, fun n hn => cofree_hom_ext top_eq fun r => ?_⟩
  obtain ⟨a, ha⟩ := J.surjective (r.1 (OnePoint.some 0))
  have hit : (sphereUnitOf L h).map top below a = r :=
    cofree_ext_top top_eq ((unit_top a).trans ha)
  rw [← hit]
  exact (DFunLike.congr_fun (hn top below) a).trans
    (DFunLike.congr_fun (factor top below) a).symm

/-- When `E` itself is the top member of the indexing set, a homeomorphism `E - L ≅ T'` presents
the sphere spectrum `S^{-L}` as `M ↦ map_*(S^{E-M}, S^{T'})`. -/
noncomputable def sphereSpectrumOf
    {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : IndexingSet E} {top : A} (top_eq : top.1 = ⊤) (L : A)
    {T' : Type} [TopologicalSpace T']
    [T2Space T'] [LocallyCompactSpace T']
    (h : ↥L.1ᗮ ≃ₜ T') :
    SphereSpectrum L where
  spectrum :=
    cofreeSpectrum A (∞ : OnePoint T')
  unit := sphereUnitOf L h
  universal := sphereUnitOf_universal top_eq L h

/-- If `smashPair (s, t)` is the finite point `(p, q)`, then `s` is `p` and `t` is `q`. -/
theorem smashPair_eq_some
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [T2Space S] [T2Space T]
    {s : OnePoint S} {t : OnePoint T} {p : S} {q : T}
    (eq_pq : smashPair (s, t) = OnePoint.some (p, q)) :
    s = OnePoint.some p ∧ t = OnePoint.some q := by
  induction s using OnePoint.rec with
  | infty => exact (OnePoint.infty_ne_coe _ eq_pq).elim
  | coe c =>
    induction t using OnePoint.rec with
    | infty => exact (OnePoint.infty_ne_coe _ eq_pq).elim
    | coe d =>
      have pair_eq : (c, d) = (p, q) := OnePoint.coe_injective eq_pq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair_eq
      exact ⟨rfl, rfl⟩

end CoordinateFree.Sanity

open CategoryTheory CoordinateFree
open CoordinateFree.Sanity OnePoint
open Filter Topology

noncomputable section

namespace SpectrumSmashProductRouteModels

section Smash

variable {S T R : Type*}
  [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace R]

/-- The extension of `f : S × T → R` to a map `OnePoint S × OnePoint T → OnePoint R` which sends
every pair with a coordinate `∞` to `∞`. -/
def smashExt (f : S × T → R)
    (z : OnePoint S × OnePoint T) : OnePoint R :=
  z.1.elim ∞ fun s =>
    z.2.elim ∞ fun t => (f (s, t) : OnePoint R)

/-- For `smashExt f` to be continuous it is enough that `f` is continuous and that the preimage of
each closed compact set lies in a product of two closed compact sets. -/
theorem continuous_smashExt {f : S × T → R}
    (f_cont : Continuous f)
    (proper : ∀ C : Set R, IsClosed C → IsCompact C →
      ∃ (D : Set S) (F : Set T), IsClosed D ∧ IsCompact D ∧
        IsClosed F ∧ IsCompact F ∧ f ⁻¹' C ⊆ D ×ˢ F) :
    Continuous (smashExt f) := by
  -- first the points with a coordinate `∞`
  have wedge : ∀ (s : OnePoint S) (t : OnePoint T), s = ∞ ∨ t = ∞ →
      ContinuousAt (smashExt f) (s, t) := by
    intro s t st
    have value : smashExt f (s, t) = ∞ := by
      rcases st with rfl | rfl
      · rfl
      · induction s using OnePoint.rec <;> rfl
    rw [ContinuousAt, value]
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨C_closed, C_compact⟩
    obtain ⟨D, F, D_closed, D_compact, F_closed, F_compact, inside⟩ :=
      proper C C_closed C_compact
    have D_coe : IsClosed ((↑) '' D : Set (OnePoint S)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨D_closed, D_compact⟩)
    have F_coe : IsClosed ((↑) '' F : Set (OnePoint T)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨F_closed, F_compact⟩)
    -- the complement of the closed set `D × F` is a neighbourhood of `(s, t)`
    have far : (((↑) '' D : Set (OnePoint S)) ×ˢ ((↑) '' F : Set (OnePoint T)))ᶜ ∈
        𝓝 (s, t) := by
      refine (D_coe.prod F_coe).isOpen_compl.mem_nhds ?_
      rintro ⟨in_D, in_F⟩
      rcases st with rfl | rfl
      · exact infty_notMem_image_coe in_D
      · exact infty_notMem_image_coe in_F
    filter_upwards [far] with ⟨x, y⟩ outside
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe c =>
      induction y using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe d =>
        refine Or.inl ⟨f (c, d), fun in_C => outside ?_, rfl⟩
        have both := inside in_C
        exact ⟨⟨c, both.1, rfl⟩, ⟨d, both.2, rfl⟩⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x, y⟩
  induction x using OnePoint.rec with
  | infty => exact wedge _ _ (Or.inl rfl)
  | coe c =>
    induction y using OnePoint.rec with
    | infty => exact wedge _ _ (Or.inr rfl)
    | coe d =>
      -- near a finite point `smashExt f` is just `f`
      rw [ContinuousAt, nhds_prod_eq, nhds_coe_eq, nhds_coe_eq]
      rw [prod_map_map_eq, tendsto_map'_iff, ← nhds_prod_eq]
      exact (continuous_coe.comp f_cont).tendsto (c, d)

end Smash

section Sphere

variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : IndexingSet H)

/-- The sum `(x, a) ↦ x + a`, as a map `L × (M - L) → M` for `L ≤ M`. -/
def sumMap (L M : A) (hLM : L.1 ≤ M.1) :
    ↥L.1 × ↥(M.1 ⊓ L.1ᗮ) → ↥M.1 :=
  fun z => ⟨z.1 + z.2, add_mem (hLM z.1.2) z.2.2.1⟩

/-- The sum `L × (M - L) → M` is continuous. -/
theorem continuous_sumMap (L M : A) (hLM : L.1 ≤ M.1) :
    Continuous (sumMap A L M hLM) := by
  have add_cont : Continuous fun z : ↥L.1 × ↥(M.1 ⊓ L.1ᗮ) => (z.1 : H) + z.2 :=
    Continuous.add (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  exact add_cont.subtype_mk _

/-- Under `sumMap`, the preimage of a compact set lies in a product of closed balls: `x` and `a`
are orthogonal, so neither `‖x‖` nor `‖a‖` exceeds `‖x + a‖`. -/
theorem sumMap_proper (L M : A) (hLM : L.1 ≤ M.1)
    (C : Set ↥M.1) (_ : IsClosed C) (C_compact : IsCompact C) :
    ∃ (D : Set ↥L.1) (F : Set ↥(M.1 ⊓ L.1ᗮ)),
      IsClosed D ∧ IsCompact D ∧ IsClosed F ∧ IsCompact F ∧
        sumMap A L M hLM ⁻¹' C ⊆ D ×ˢ F := by
  have dim_L : FiniteDimensional ℝ ↥L.1 :=
    A.finiteDimensional_of_mem _ L.2
  have dim_M : FiniteDimensional ℝ ↥M.1 :=
    A.finiteDimensional_of_mem _ M.2
  have dim_diff : FiniteDimensional ℝ ↥(M.1 ⊓ L.1ᗮ) :=
    Submodule.finiteDimensional_inf_left _ _
  obtain ⟨R, C_ball⟩ := C_compact.isBounded.subset_closedBall 0
  refine
    ⟨Metric.closedBall 0 R, Metric.closedBall 0 R,
      Metric.isClosed_closedBall, isCompact_closedBall 0 R,
      Metric.isClosed_closedBall, isCompact_closedBall 0 R, ?_⟩
  rintro ⟨s, t⟩ st
  have sum_le : ‖(s : H) + t‖ ≤ R := by
    have in_ball := C_ball st
    rw [mem_closedBall_zero_iff] at in_ball
    exact in_ball
  have pyth : ‖(s : H) + t‖ * ‖(s : H) + t‖ =
      ‖(s : H)‖ * ‖(s : H)‖ + ‖(t : H)‖ * ‖(t : H)‖ := by
    apply norm_add_sq_eq_norm_sq_add_norm_sq_real
    exact Submodule.inner_right_of_mem_orthogonal s.2 t.2.2
  have sum_nonneg := norm_nonneg ((s : H) + t)
  have s_nonneg := norm_nonneg (s : H)
  have t_nonneg := norm_nonneg (t : H)
  have s_le : ‖(s : H)‖ ≤ R := by nlinarith
  have t_le : ‖(t : H)‖ ≤ R := by nlinarith
  exact ⟨mem_closedBall_zero_iff.2 s_le, mem_closedBall_zero_iff.2 t_le⟩

/-- The structure map `i_{L,M} : S^L ∧ S^{M-L} → S^M` of the sphere prespectrum; it sends `(x, a)`
to `x + a`. -/
def sphereStructureMap (L M : A) (hLM : L.1 ≤ M.1) :
    C(OnePoint ↥L.1 × OnePoint ↥(M.1 ⊓ L.1ᗮ),
      OnePoint ↥M.1) :=
  ⟨smashExt (sumMap A L M hLM),
    continuous_smashExt
      (continuous_sumMap A L M hLM)
      (sumMap_proper A L M hLM)⟩

/-- The sphere prespectrum on a given indexing set: its level at `L` is `S^L`, and its structure
maps are `i_{L,M}(x, a) = x + a`. -/
def spherePrespectrumOn :
    Prespectrum A where
  space L := OnePoint ↥L.1
  base _ := ∞
  structureMap :=
    sphereStructureMap A
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ s := by
    induction s using OnePoint.rec <;> rfl
  structureMap_self L s := by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Subtype.ext (add_zero (x : H)))
  structureMap_trans _ _ _ _ _ s b c := by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Subtype.ext (add_assoc (x : H) b c))

end Sphere

/-- The universe `ℝ^∞`: the span in `ℓ²(ℕ)` of the standard basis vectors `eₙ`. -/
abbrev realInfty :
    Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The indexing set of all finite-dimensional subspaces of `ℝ^∞`. -/
abbrev univInfty :
    IndexingSet ↥realInfty :=
  IndexingSet.univ

/-- The sphere prespectrum over `ℝ^∞`; its level at `L` is `S^L`. -/
def spherePre :
    Prespectrum univInfty :=
  spherePrespectrumOn univInfty

/-- Prop. 8.4 for prespectra and locally compact `K`: a map `(K ⊗ P)_pre → Q`, that is a family
`g_L : K × P_L → Q_L`, corresponds to the map of prespectra `P → Q^K` given by
`x ↦ (t ↦ g_L(t, x))`. -/
def tensorHomEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : IndexingSet H}
    (K : Type*) [TopologicalSpace K] [LocallyCompactSpace K]
    (P Q : Prespectrum A) :
    TensorHom K P Q ≃ (P ⟶ Q.cotensor K) where
  toFun g :=
    ⟨fun L => ((g.map L).comp ContinuousMap.prodSwap).curry,
      fun L => ContinuousMap.ext fun t => g.map_base L t,
      fun L M hLM x => ContinuousMap.ext fun t => g.map_structureMap L M hLM t x⟩
  invFun j :=
    { map := fun L =>
        (ContinuousMap.uncurry (j.map L : C(P.space L, C(K, Q.space L)))).comp
          ContinuousMap.prodSwap
      map_base := fun L t =>
        DFunLike.congr_fun
          (show (show C(K, Q.space L) from j.map L (P.base L)) =
              ContinuousMap.const K (Q.base L) from j.map_base L) t
      map_structureMap := fun L M hLM t x =>
        DFunLike.congr_fun
          (show (show C(K, Q.space M) from j.map M (P.structureMap L M hLM x)) =
              (show C(K, Q.space M) from
                (Q.cotensor K).structureMap L M hLM (j.map L x.1, x.2)) from
            j.map_structureMap L M hLM x) t }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation `(I ⊗ S^I)_pre → S` over `ℝ^∞`, given at level `L` by
`I₊ ∧ map(I, S^L) → S^L`, `(t, f) ↦ f t`. It is the counit of the adjunction between `I ⊗ X` and
`Y^I`: the homotopy `I ⊗ S^I → S` which corresponds to the identity of `S^I` and runs from
evaluation at `0` to evaluation at `1`. Here `S` denotes the sphere prespectrum and `S^I` its
cotensor, the path prespectrum. Neither is proved to be a spectrum, so what is modelled is the
prespectrum-level version of the homotopy `H′ : I ⊗ X → Y` which the source takes between spectra
`X, Y` in `SU`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, p. 18, Prop. 8.4 and the paragraph after
it, where this adjunction translates homotopies `I ⊗ X → Y` into maps `X → Y^I` and back. -/
def evalHom :
    TensorHom unitInterval
      (spherePre.cotensor unitInterval) spherePre where
  map L :=
    ⟨fun z => (show C(unitInterval, spherePre.space L) from z.2) z.1,
      (continuous_eval :
        Continuous fun y : C(unitInterval, spherePre.space L) × unitInterval =>
          y.1 y.2).comp continuous_swap⟩
  map_base _ _ := rfl
  map_structureMap _ _ _ _ _ := rfl

/-- The map `(I ⊗ S)_pre → S` over `ℝ^∞` induced by the collapse `I → *`: it sends `(t, x)`
to `x`. -/
def intervalFold :
    TensorHom unitInterval
      spherePre spherePre where
  map _ := ⟨fun z => z.2, continuous_snd⟩
  map_base _ _ := rfl
  map_structureMap _ _ _ _ _ := rfl

/-- The map `S → S^I` which sends a point to the constant path there. -/
def constPath :
    spherePre ⟶
      spherePre.cotensor unitInterval :=
  ⟨fun _ =>
      ⟨ContinuousMap.const unitInterval,
        ContinuousMap.continuous_const'⟩,
    fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- The first theorem of the source (Rezk §8.3, Prop. 8.4, `SU(K ⊗ X, Y) ≃ SU(X, Y^K)`), checked
on the witness at the prespectrum level: `tensorHomEquiv` matches maps `(I ⊗ S^I)_pre → S` with
maps `S^I → S^I`, and it takes `evalHom` to the identity of the path prespectrum `S^I`. -/
theorem evalHom_first :
    tensorHomEquiv unitInterval
        (spherePre.cotensor unitInterval) spherePre
        evalHom =
      𝟙 (spherePre.cotensor unitInterval) := by
  refine Prespectrum.Hom.ext (funext fun L => ?_)
  exact ContinuousMap.ext fun γ => ContinuousMap.ext fun r => rfl

/-- Prop. 8.4 for the fold: the bijection `TensorHom I S S ≃ (S ⟶ S^I)` takes `intervalFold` to
the map sending a point to its constant path. -/
theorem evalHom_first_fold :
    tensorHomEquiv unitInterval spherePre spherePre intervalFold = constPath := by
  refine Prespectrum.Hom.ext (funext fun L => ?_)
  exact ContinuousMap.ext fun x => ContinuousMap.ext fun r => rfl

/-- The zeroth standard basis vector `e₀` of `ℝ^∞`. -/
def e₀ :
    ↥realInfty :=
  ⟨lp.single 2 0 (1 : ℝ),
    Submodule.subset_span ⟨0, rfl⟩⟩

/-- The vector `e₀` is nonzero, as its coordinate at `0` is `1`. -/
theorem e₀_ne_zero : e₀ ≠ 0 := by
  intro vanish
  have coord := congrArg (fun x : ↥realInfty => (x : lp (fun _ : ℕ => ℝ) 2) 0) vanish
  simp [e₀, lp.single_apply] at coord

/-- The one-dimensional level `ℝ e₀` of `univInfty`. -/
def lineLevel : univInfty :=
  ⟨Submodule.span ℝ {e₀},
    (inferInstance :
      FiniteDimensional ℝ (Submodule.span ℝ {e₀}))⟩

/-- The vector `e₀`, regarded as an element of `ℝ e₀`. -/
def e₀Line :
    ↥lineLevel.1 :=
  ⟨e₀,
    Submodule.mem_span_singleton_self e₀⟩

/-- The point of `(S^I)_{ℝ e₀}` given by the path `t ↦ t e₀` in `S^{ℝ e₀}`. -/
def linePath :
    (spherePre.cotensor unitInterval).space
      lineLevel :=
  (⟨fun r => (OnePoint.some ((r : ℝ) • e₀Line) :
        OnePoint ↥lineLevel.1),
    continuous_coe.comp
      (continuous_subtype_val.smul continuous_const)⟩ :
    C(unitInterval,
      OnePoint ↥lineLevel.1))

/-- Separation: `evalHom` depends on the coordinate in `I`. On the path `t ↦ t e₀` at level
`ℝ e₀` it takes different values at the two endpoints `t = 0` and `t = 1`. -/
theorem evalHom_sep_reads_interval : evalHom.map lineLevel (0, linePath) ≠
      evalHom.map lineLevel (1, linePath) := by
  intro same
  have ends : ((0 : ℝ) • e₀Line : ↥lineLevel.1) = (1 : ℝ) • e₀Line :=
    OnePoint.coe_injective (same : (OnePoint.some ((0 : ℝ) • e₀Line) : OnePoint ↥lineLevel.1) =
      OnePoint.some ((1 : ℝ) • e₀Line))
  have line_zero : e₀Line = 0 :=
    calc
      e₀Line = (1 : ℝ) • e₀Line := (one_smul ℝ e₀Line).symm
      _ = (0 : ℝ) • e₀Line := ends.symm
      _ = 0 := zero_smul ℝ e₀Line
  exact e₀_ne_zero (congrArg Subtype.val line_zero)

/-- Separation: unlike the fold and the zero map, `evalHom` does not factor through the collapse
`I → *`, since at some level its value varies with `t ∈ I`. -/
theorem evalHom_sep_not_collapse :
    ¬ ∀ (L : univInfty) r r' x, evalHom.map L (r, x) = evalHom.map L (r', x) :=
  fun collapse => evalHom_sep_reads_interval (collapse lineLevel 0 1 linePath)

/-- Separation: `evalHom` differs from the zero map, because it sends `(1, t ↦ t e₀)` to a point
other than the basepoint. For its dependence on `t` see `evalHom_sep_not_collapse`. -/
theorem evalHom_sep_ne_base :
    evalHom.map lineLevel (1, linePath) ≠ spherePre.base lineLevel := by
  change (OnePoint.some ((1 : ℝ) • e₀Line) : OnePoint ↥lineLevel.1) ≠ ∞
  exact OnePoint.coe_ne_infty _

/-- Over `ℝ^∞`, a map `(T ⊗ S)_pre → E` out of the sphere prespectrum is determined by its level
`0` part `t ↦ g_0(t, 1)`, where `1 = some 0` is the point of `S⁰` other than the basepoint. When
`T = I` this is a path in `E_0`; the case `E = S` is `tensorHom_interval_sphere_eq`. -/
theorem tensorHom_sphere_ext_zero
    {T : Type*} [TopologicalSpace T]
    {E : Prespectrum.{_, 0} univInfty}
    {p q : TensorHom T spherePre E}
    (agree : ∀ t,
      p.map zeroLevel
          (t, (OnePoint.some 0 : OnePoint ↥(zeroLevel (U := ↥realInfty)).1)) =
        q.map zeroLevel (t, OnePoint.some 0)) :
    p = q := by
  refine TensorHom.ext (funext fun L => ContinuousMap.ext fun z => ?_)
  obtain ⟨t, pt⟩ := z
  change OnePoint ↥L.1 at pt
  induction pt using OnePoint.rec with
  | infty =>
    exact Eq.trans (p.map_base L t) (q.map_base L t).symm
  | coe w =>
    -- `w` is the image of `(0, w)` under the structure map from level `0`
    have from_zero : (spherePre.structureMap zeroLevel L bot_le
        (OnePoint.some 0,
          OnePoint.some ⟨w.1, w.2, mem_zeroLevel_orthogonal w.1⟩) : OnePoint ↥L.1) =
        OnePoint.some w := by
      refine congrArg OnePoint.some (Subtype.ext ?_)
      exact zero_add w.1
    have spread (j : TensorHom T spherePre E) : j.map L (t, OnePoint.some w) =
        E.structureMap zeroLevel L bot_le
          (j.map zeroLevel (t, OnePoint.some 0),
            OnePoint.some ⟨w.1, w.2, mem_zeroLevel_orthogonal w.1⟩) := by
      refine (congrArg (fun y => j.map L (t, y)) from_zero.symm).trans ?_
      exact j.map_structureMap zeroLevel L bot_le t
        (OnePoint.some 0, OnePoint.some ⟨w.1, w.2, mem_zeroLevel_orthogonal w.1⟩)
    rw [spread p, spread q, agree]

/-- The map `(I ⊗ S)_pre → S` over `ℝ^∞` that is constant at the basepoint. -/
def zeroTensorHom :
    TensorHom unitInterval
      spherePre spherePre where
  map _ := ContinuousMap.const _ ∞
  map_base _ _ := rfl
  map_structureMap _ _ _ _ _ := rfl

/-- In `S⁰ = OnePoint 0` over `ℝ^∞`, the singleton `{∞}` is open. -/
theorem isOpen_infty_zeroLevel :
    IsOpen
      ({∞} : Set (OnePoint ↥(zeroLevel (U := ↥realInfty)).1)) := by
  have only_zero : Subsingleton ↥(zeroLevel (U := ↥realInfty)).1 :=
    Submodule.subsingleton_iff_eq_bot.mpr rfl
  refine (isOpen_iff_of_mem (Set.mem_singleton _)).2 ⟨?_, (Set.toFinite _).isCompact⟩
  exact isClosed_compl_iff.2 (by simp)

/-- Over `ℝ^∞` the only maps `(I ⊗ S)_pre → S` are the zero map and the fold. Indeed `k` is
determined by the path `k_0(·, 1)`, which is constant because `S⁰` is discrete. -/
theorem tensorHom_interval_sphere_eq
    (k : TensorHom unitInterval spherePre spherePre) :
    k = zeroTensorHom ∨
      k = intervalFold := by
  let γ : unitInterval →
      OnePoint ↥(zeroLevel (U := ↥realInfty)).1 :=
    fun r => k.map zeroLevel (r, OnePoint.some 0)
  have γ_cont : Continuous γ :=
    (k.map zeroLevel).continuous.comp
      (continuous_id.prodMk continuous_const)
  have at_infty :
      IsClopen (γ ⁻¹' {∞}) :=
    ⟨isClosed_infty.preimage γ_cont, isOpen_infty_zeroLevel.preimage γ_cont⟩
  rcases isClopen_iff.1 at_infty with never | always
  · refine Or.inr (tensorHom_sphere_ext_zero fun r => ?_)
    have finite_pt : γ r ≠ ∞ := by
      intro hit
      have r_mem : r ∈ γ ⁻¹' {∞} := hit
      rw [never] at r_mem
      exact r_mem
    change γ r = OnePoint.some 0
    obtain ⟨y, y_eq⟩ := OnePoint.ne_infty_iff_exists.1 finite_pt
    exact y_eq.symm.trans
      (congrArg OnePoint.some (Subtype.ext ((Submodule.mem_bot ℝ).1 y.2)))
  · refine Or.inl (tensorHom_sphere_ext_zero fun r => ?_)
    have r_mem : r ∈ γ ⁻¹' {∞} := by
      rw [always]
      exact Set.mem_univ r
    exact r_mem

/-- The space `ℝ^∞` has infinite dimension, since it contains the orthonormal family `eₙ`. -/
theorem not_finiteDimensional_realInfty :
    ¬ FiniteDimensional ℝ ↥realInfty := by
  intro fin_dim
  have orthon : Orthonormal ℝ fun i : ℕ => lp.single 2 i (1 : ℝ) := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [lp.inner_single_left]
    rw [lp.single_apply]
    rcases eq_or_ne i j with rfl | i_ne_j
    · simp
    · simp [i_ne_j]
  have indep : LinearIndependent ℝ fun i : ℕ =>
      (⟨lp.single 2 i (1 : ℝ),
        Submodule.subset_span ⟨i, rfl⟩⟩ : ↥realInfty) :=
    LinearIndependent.of_comp realInfty.subtype orthon.linearIndependent
  exact Module.Finite.not_linearIndependent_of_infinite _ indep

end SpectrumSmashProductRouteModels

namespace CoordinateFree.Sanity

/-- In the universe `ℝ`, a map `S^{-L}_pre → P` is determined by its value at a single point,
the origin of the sphere at level `L`. -/
theorem sphereHom_real_determined
    (L : IndexingSet.univ (U := ℝ))
    (P : Prespectrum.{0, 0} (IndexingSet.univ (U := ℝ)))
    (k l : SphereHom L P)
    (agree : k.map L le_rfl (OnePoint.some 0) = l.map L le_rfl (OnePoint.some 0)) :
    k = l :=
  SphereHom.ext_point agree

/-- Every map out of `(* ⊗ P)_pre` comes from a map of prespectra with source `P`. -/
theorem tensorHom_punit_real
    (P Q : Prespectrum.{0, 0} (IndexingSet.univ (U := ℝ)))
    (k : TensorHom PUnit.{1} P Q) :
    ∃ m : P ⟶ Q, ∀ L x, m.map L x = k.map L (PUnit.unit, x) := by
  refine ⟨⟨fun L => (k.map L).comp
      ⟨fun s => (PUnit.unit, s),
        continuous_const.prodMk continuous_id⟩,
    fun L => k.map_base L _, fun L M hLM z => k.map_structureMap L M hLM _ z⟩, ?_⟩
  exact fun _ _ => rfl

section Existence

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (A : IndexingSet U)
  {X : Type u} [TopologicalSpace X] (x₀ : X)

/-- The pairs in the wedge of `S^V` and `X`, which the smash product identifies. -/
def WedgeRel (V : A) (p q : OnePoint ↥V.1 × X) : Prop :=
  (p.1 = ∞ ∨ p.2 = x₀) ∧ (q.1 = ∞ ∨ q.2 = x₀)

/-- The prespectrum `Σ^∞_pre X` with levels `S^V ∧ X`. -/
noncomputable def suspensionPrespectrum : Prespectrum.{u, u} A where
  space V := Quot (WedgeRel A x₀ V)
  base V := Quot.mk _ (∞, x₀)
  structureMap V W h :=
    { toFun := fun pa => Quot.lift
        (fun p => Quot.mk (WedgeRel A x₀ W) (sphereStructure A V W h (p.1, pa.2), p.2))
        (fun _ _ hpq => Quot.sound ⟨hpq.1.imp_left fun e => by rw [e]; rfl,
          hpq.2.imp_left fun e => by rw [e]; rfl⟩) pa.1
      continuous_toFun := by
        have := A.finiteDimensional_of_mem W.1 W.2
        have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) :=
          Submodule.finiteDimensional_of_le inf_le_left
        refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
        exact continuous_quot_mk.comp (((sphereStructure A V W h).continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)) }
  structureMap_base _ _ _ _ := Quot.sound ⟨.inr rfl, .inl rfl⟩
  structureMap_infty V W h x := by
    induction x using Quot.ind with
    | mk p => exact Quot.sound ⟨.inl ((spherePrespectrum A).structureMap_infty V W h p.1), .inl rfl⟩
  structureMap_self V x := by
    induction x using Quot.ind with
    | mk p =>
      exact congrArg (fun y => Quot.mk _ (y, p.2))
        ((spherePrespectrum A).structureMap_self V p.1)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    induction x using Quot.ind with
    | mk p =>
      exact congrArg (fun y => Quot.mk _ (y, p.2))
        ((spherePrespectrum A).structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ p.1 a b)

/-- Maps out of `Σ^∞_pre X`, level by level. -/
noncomputable def suspensionHomEquiv (Y : Prespectrum.{u, u} A) :
    (suspensionPrespectrum A x₀ ⟶ Y) ≃ SuspensionHom x₀ Y where
  toFun f :=
    { map := fun V => (f.map V).comp ⟨Quot.mk _, continuous_quot_mk⟩
      map_infty := fun V x => (congrArg (f.map V) (Quot.sound ⟨.inl rfl, .inl rfl⟩)).trans
        (f.map_base V)
      map_base := fun V v => (congrArg (f.map V) (Quot.sound ⟨.inr rfl, .inl rfl⟩)).trans
        (f.map_base V)
      map_structureMap := fun V W h v a x =>
        f.map_structureMap V W h (Quot.mk _ (OnePoint.some v, x), OnePoint.some a) }
  invFun g :=
    { map := fun V => ⟨Quot.lift (g.map V) fun p q hpq => by
          have key : ∀ p : OnePoint ↥V.1 × X, p.1 = ∞ ∨ p.2 = x₀ → g.map V p = Y.base V := by
            rintro ⟨v, x⟩ (rfl | rfl)
            · exact g.map_infty V x
            · exact g.map_base V v
          exact (key p hpq.1).trans (key q hpq.2).symm,
        continuous_quot_lift _ (g.map V).continuous⟩
      map_base := fun V => g.map_infty V x₀
      map_structureMap := fun V W h pa => by
        obtain ⟨p, a⟩ := pa
        induction p using Quot.ind with
        | mk p =>
          obtain ⟨v, x⟩ := p
          change g.map W (sphereStructure A V W h (v, a), x) =
            Y.structureMap V W h (g.map V (v, x), a)
          induction a using OnePoint.rec with
          | infty =>
            rw [Y.structureMap_infty, show sphereStructure A V W h (v, ∞) = ∞ from
              (spherePrespectrum A).structureMap_infty V W h v, g.map_infty]
          | coe a =>
            induction v using OnePoint.rec with
            | infty =>
              rw [g.map_infty, Y.structureMap_base]
              exact g.map_infty W x
            | coe v => exact g.map_structureMap V W h v a x }
  left_inv f := Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun p => by
    induction p using Quot.ind with
    | mk p => rfl)
  right_inv g := rfl

/-- Two suspension spectra of a based space are isomorphic by a unique isomorphism that respects
their universal maps. -/
theorem SuspensionSpectrum.existsUnique_iso {X : Type v} [TopologicalSpace X] {x₀ : X}
    (E E' : SuspensionSpectrum.{u, v, w} A x₀) :
    ∃! e : E.spectrum ≅ E'.spectrum, ∀ V,
      (e.hom.hom.map V).comp (E.unit.map V) = E'.unit.map V := by
  have key : ∀ (F : SuspensionSpectrum.{u, v, w} A x₀) (k : F.spectrum ⟶ F.spectrum),
      (∀ V, (k.hom.map V).comp (F.unit.map V) = F.unit.map V) → k = 𝟙 _ := fun F k hk =>
    (F.universal F.spectrum F.unit).unique hk fun _ => rfl
  obtain ⟨f, hf, hu⟩ := E.universal E'.spectrum E'.unit
  obtain ⟨g, hg, -⟩ := E'.universal E.spectrum E.unit
  refine ⟨⟨f, g, key E _ fun V => ?_, key E' _ fun V => ?_⟩, hf, fun e he => Iso.ext (hu _ he)⟩
  · exact (congrArg (fun k => (g.hom.map V).comp k) (hf V)).trans (hg V)
  · exact (congrArg (fun k => (f.hom.map V).comp k) (hg V)).trans (hf V)

/-- Every based space has a suspension spectrum `Σ^∞ X`, the spectrification of the prespectrum with
levels `S^V ∧ X`. -/
theorem exists_suspensionSpectrum_eq :
    ∃ E : SuspensionSpectrum.{u, u, u} A x₀,
      E.spectrum = (spectrificationFunctor A).obj (suspensionPrespectrum A x₀) := by
  let η := fun Y => (spectrificationAdjunction A).homEquiv (suspensionPrespectrum A x₀) Y
  have hη : ∀ (Y : Spectrum.{u, u} A)
      (f : (spectrificationFunctor A).obj (suspensionPrespectrum A x₀) ⟶ Y),
      η Y f = η _ (𝟙 _) ≫ f.hom := fun Y f => by
    have h := (spectrificationAdjunction A).homEquiv_naturality_right (𝟙 _) f
    rwa [Category.id_comp] at h
  refine ⟨⟨_, suspensionHomEquiv A x₀ _ (η _ (𝟙 _)), fun Y g => ?_⟩, rfl⟩
  refine ⟨(η Y).symm ((suspensionHomEquiv A x₀ Y.obj).symm g), fun V => ?_, fun f hf => ?_⟩
  · have h := (η Y).apply_symm_apply ((suspensionHomEquiv A x₀ Y.obj).symm g)
    rw [hη, Equiv.eq_symm_apply] at h
    exact congrArg (fun k : SuspensionHom x₀ Y.obj => k.map V) h
  · rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply, hη]
    exact SuspensionHom.ext (funext hf)

end Existence

end CoordinateFree.Sanity
