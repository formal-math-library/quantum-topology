import Canon.AlgebraicTopology.Spectrum.HomotopyCategory
import Mathlib.Analysis.InnerProductSpace.l2Space

universe u v

open CategoryTheory Topology

namespace CoordinateFree.Sanity

variable {M : Type u} [NormedAddCommGroup M]
  [InnerProductSpace ℝ M] {𝒜 : IndexingSet M}
variable {P Q : Prespectrum.{u, v} 𝒜} {S T : Spectrum.{u, v} 𝒜}

/-- The homotopy `K(t, x) = φ(x)`, constant in `t`, from a map `φ` to itself. -/
def Prespectrum.Homotopy.refl (φ : P ⟶ Q) :
    Prespectrum.Homotopy φ φ where
  map L := (φ.map L).comp .snd
  map_base L _ := φ.map_base L
  map_structureMap L N hLN _ a := φ.map_structureMap L N hLN a
  map_zero _ _ := rfl
  map_one _ _ := rfl

/-- A map `φ` out of a prespectrum whose levels are all points is null-homotopic, by the homotopy
`K(t, x) = *` to the constant map. -/
def Prespectrum.Homotopy.ofSubsingleton [∀ L, Subsingleton (P.space L)]
    (φ : P ⟶ Q) : Prespectrum.Homotopy φ (Prespectrum.constHom P Q) where
  map L := .const _ (Q.base L)
  map_base _ _ := rfl
  map_structureMap L N hLN _ a := (Q.structureMap_base L N hLN a.2).symm
  map_zero L _ :=
    (φ.map_base L).symm.trans <|
      congrArg (φ.map L) <| Subsingleton.elim _ _
  map_one _ _ := rfl

/-- The map between two spectra sending every level to the basepoint. -/
def Spectrum.zeroHom (S₀ S₁ : Spectrum.{u, v} 𝒜) :
    S₀ ⟶ S₁ :=
  ObjectProperty.homMk <|
    Prespectrum.constHom S₀.obj S₁.obj

/-- A homotopy `φ ≃ ψ` moves each point `x` of level `L` along a path from `φ_L(x)` to
`ψ_L(x)`. -/
theorem Prespectrum.Homotopy.joined {φ ψ : P ⟶ Q}
    (K : Prespectrum.Homotopy φ ψ) (L : 𝒜) (x : P.space L) :
    Joined (φ.map L x) (ψ.map L x) := by
  have track : Continuous fun s : unitInterval => K.map L (s, x) :=
    (K.map L).continuous.comp (continuous_id.prodMk continuous_const)
  exact ⟨⟨⟨fun s => K.map L (s, x), track⟩, K.map_zero L x, K.map_one L x⟩⟩

/-- Homotopic maps of spectra induce the same map on the homotopy groups of `Spectrum.Basic`,
computed at any admissible level `L`. -/
theorem Spectrum.homotopyGroupMap_eq_of_homotopy {φ ψ : S ⟶ T}
    (K : Prespectrum.Homotopy φ.hom ψ.hom) (k : ℤ)
    (L : 𝒜) (hk : 0 ≤ k + Module.finrank ℝ L.1) :
    Spectrum.homotopyGroupMap φ k L hk =
      Spectrum.homotopyGroupMap ψ k L hk := by
  funext c
  refine Quotient.inductionOn' c fun σ => ?_
  let F : ContinuousMap.HomotopyRel ((φ.hom.map L).comp σ.1) ((ψ.hom.map L).comp σ.1)
      (Cube.boundary _) :=
    { toFun := fun r => K.map L (r.1, σ.1 r.2)
      continuous_toFun :=
        (K.map L).continuous.comp (continuous_fst.prodMk (σ.1.continuous.comp continuous_snd))
      map_zero_left := fun z => K.map_zero L (σ.1 z)
      map_one_left := fun z => K.map_one L (σ.1 z)
      prop' := fun s z hz => by
        change K.map L (s, σ.1 z) = φ.hom.map L (σ.1 z)
        rw [σ.2 z hz]
        exact (K.map_base L s).trans (φ.hom.map_base L).symm }
  exact Quotient.sound (Nonempty.intro F)

/-- Homotopic maps of spectra have the same image in `hSA`. -/
theorem Spectrum.toHomotopyCategory_map_eq_of_homotopy {φ ψ : S ⟶ T}
    (K : Prespectrum.Homotopy φ.hom ψ.hom) :
    (Spectrum.toHomotopyCategory 𝒜).map φ = (Spectrum.toHomotopyCategory 𝒜).map ψ := by
  have related : Spectrum.homotopic 𝒜 φ ψ := ⟨K⟩
  exact CategoryTheory.Quotient.sound (Spectrum.homotopic 𝒜) related

/-- Running a homotopy backwards, with `1 - t` for `t`, shows that being homotopic is
symmetric. -/
theorem Spectrum.homotopic_symm {φ ψ : S ⟶ T}
    (hφψ : Spectrum.homotopic 𝒜 φ ψ) :
    Spectrum.homotopic 𝒜 ψ φ := by
  obtain ⟨K⟩ := hφψ
  let back : Prespectrum.Homotopy ψ.hom φ.hom :=
    { map := fun L =>
        (K.map L).comp
          ((ContinuousMap.mk unitInterval.symm unitInterval.continuous_symm).prodMap (.id _))
      map_base := fun L s => K.map_base L (unitInterval.symm s)
      map_structureMap := fun L N hLN _ a => K.map_structureMap L N hLN _ a
      map_zero := fun L x =>
        (congrArg (fun r => K.map L (r, x)) unitInterval.symm_zero).trans (K.map_one L x)
      map_one := fun L x =>
        (congrArg (fun r => K.map L (r, x)) unitInterval.symm_one).trans (K.map_zero L x) }
  exact ⟨back⟩

/-- Every map of spectra is homotopic to itself, by the homotopy constant in `t`. -/
theorem Spectrum.homotopic_refl (φ : S ⟶ T) :
    Spectrum.homotopic 𝒜 φ φ :=
  ⟨Prespectrum.Homotopy.refl φ.hom⟩

/-- Any two parallel maps into a spectrum whose levels are points agree in `hSA`. -/
theorem Spectrum.toHomotopyCategory_map_eq_of_subsingleton
    [∀ L, Subsingleton (T.obj.space L)]
    (φ ψ : S ⟶ T) :
    (Spectrum.toHomotopyCategory 𝒜).map φ = (Spectrum.toHomotopyCategory 𝒜).map ψ := by
  let K : Prespectrum.Homotopy φ.hom ψ.hom :=
    { Prespectrum.Homotopy.refl φ.hom with map_one := fun _ _ => Subsingleton.elim _ _ }
  exact Spectrum.toHomotopyCategory_map_eq_of_homotopy K

/-- The composite of `φ : S → T` with the inclusion `T → Cφ` becomes the zero map in `hSA`. -/
theorem Spectrum.MappingCone.toHomotopyCategory_map_comp_inl {φ : S ⟶ T}
    (D : Spectrum.MappingCone φ) :
    (Spectrum.toHomotopyCategory 𝒜).map (φ ≫ D.inl) = (Spectrum.toHomotopyCategory 𝒜).map
      (Spectrum.zeroHom S D.spectrum) :=
  Spectrum.toHomotopyCategory_map_eq_of_homotopy D.cone

/-- Coning off a spectrum `S` whose levels are points does nothing: the inclusion `T → Cφ` is an
isomorphism. -/
theorem Spectrum.MappingCone.isIso_inl_of_subsingleton {φ : S ⟶ T}
    [∀ L, Subsingleton (S.obj.space L)]
    (D : Spectrum.MappingCone φ) : IsIso D.inl := by
  obtain ⟨r, ⟨hr, -⟩, -⟩ := D.universal T (𝟙 T)
    (Prespectrum.Homotopy.ofSubsingleton (φ ≫ 𝟙 T).hom)
  have hs : r ≫ D.inl = 𝟙 D.spectrum := by
    refine (D.universal D.spectrum D.inl D.cone).unique ⟨?_, fun L s x => ?_⟩
      ⟨Category.comp_id _, fun _ _ _ => rfl⟩
    · rw [← Category.assoc, hr, Category.id_comp]
    · obtain rfl := Subsingleton.elim x (S.obj.base L)
      rw [D.cone.map_base]
      exact (r ≫ D.inl).hom.map_base L
  exact ⟨⟨r, hr, hs⟩⟩

/-- The identity of a spectrum is a cofibration. -/
theorem Spectrum.isCofibration_id (R : Spectrum.{u, v} 𝒜) : Spectrum.IsCofibration (𝟙 R) := by
  intro _ _ k K
  exact ⟨k, ⟨K.toTensorHom, K.map_zero, K.map_one⟩, fun _ _ _ => rfl⟩

/-- Every map out of a spectrum whose levels are points is a cofibration. -/
theorem Spectrum.isCofibration_of_subsingleton
    [∀ L, Subsingleton (S.obj.space L)] (j : S ⟶ T) : Spectrum.IsCofibration j := by
  intro _ k _ K
  refine ⟨k, Prespectrum.Homotopy.refl k.hom, fun L s x => ?_⟩
  change k.hom.map L (j.hom.map L x) = K.map L (s, x)
  rw [Subsingleton.elim x (S.obj.base L), j.hom.map_base, k.hom.map_base, K.map_base]

/-- For `P` with all levels points, level `L` of the fibre of `φ : P → Q` is the loop space
`Ω(Q_L, *)`, in the form of Mathlib's type of paths from `*` to `*`. -/
theorem Prespectrum.nonempty_fiber_space_equiv_path [∀ L, Subsingleton (P.space L)]
    (φ : P ⟶ Q) (L : 𝒜) :
    Nonempty ((Prespectrum.fiber φ).space L ≃ Path (Q.base L) (Q.base L)) := by
  have toBase : ∀ x : P.space L, φ.map L x = Q.base L := fun x =>
    (congrArg (φ.map L) (Subsingleton.elim x (P.base L))).trans (φ.map_base L)
  exact ⟨{
    toFun := fun z => ⟨z.1.2, z.2.1.trans (toBase _), z.2.2⟩
    invFun := fun ω =>
      ⟨(P.base L, ω.toContinuousMap), ω.source.trans (φ.map_base L).symm, ω.target⟩
    left_inv := fun _ =>
      Subtype.ext <| Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ => rfl }⟩

/-- The composite `Fφ → P → Q` is null-homotopic: evaluate paths, `K(t, (x, ω)) = ω(t)`. -/
theorem Prespectrum.nonempty_homotopy_fiberι_comp (φ : P ⟶ Q) :
    Nonempty <| Prespectrum.Homotopy (Prespectrum.fiberι φ ≫ φ) <|
      Prespectrum.constHom (Prespectrum.fiber φ) Q :=
  Nonempty.intro
    { map := fun _ =>
        ⟨fun r => r.2.1.2 r.1,
          continuous_eval.comp <|
            (continuous_snd.comp <| continuous_subtype_val.comp continuous_snd).prodMk
              continuous_fst⟩
      map_base := fun _ _ => rfl
      map_structureMap := fun _ _ _ _ _ => Eq.refl _
      map_zero := fun _ z => z.2.1
      map_one := fun _ z => z.2.2 }

/-- The identity of a spectrum is a fibration. -/
theorem Spectrum.isFibration_id (R : Spectrum.{u, v} 𝒜) : Spectrum.IsFibration (𝟙 R) := by
  intro _ _ k K
  exact ⟨k, ⟨K.toTensorHom, K.map_zero, K.map_one⟩, fun _ _ _ => rfl⟩

/-- Every map into a spectrum whose levels are points is a fibration. -/
theorem Spectrum.isFibration_of_subsingleton
    [∀ L, Subsingleton (T.obj.space L)] (q : S ⟶ T) : Spectrum.IsFibration q := by
  intro _ k _ _
  exact ⟨k, Prespectrum.Homotopy.refl k.hom, fun _ _ _ => Subsingleton.elim _ _⟩

end CoordinateFree.Sanity

open CategoryTheory CoordinateFree
open OnePoint Filter Topology
open scoped Classical

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.HomotopyCategory

section Smash

variable {α β γ : Type*}
variable [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

/-- The extension of `m : α × β → γ` to one-point compactifications, with value `∞` on the wedge,
that is, as soon as one coordinate is `∞`. -/
def smashExt (m : α × β → γ)
    (w : OnePoint α × OnePoint β) : OnePoint γ :=
  w.1.elim ∞ fun a => w.2.elim ∞ fun b => (m (a, b) : OnePoint γ)

/-- `smashExt m` is continuous when `m` is continuous and pulls each closed compact set back into a
product of two closed compact sets. -/
theorem continuous_smashExt {m : α × β → γ}
    (hm : Continuous m) (hpre : ∀ C : Set γ, IsClosed C → IsCompact C →
      ∃ (D : Set α) (D' : Set β), IsClosed D ∧ IsCompact D ∧
        IsClosed D' ∧ IsCompact D' ∧ m ⁻¹' C ⊆ D ×ˢ D') :
    Continuous (smashExt m) := by
  -- Near a pair of finite points, `smashExt m` is just `m`.
  have near : ∀ (x : α) (y : β),
      ContinuousAt (smashExt m) ((x : OnePoint α), (y : OnePoint β)) := by
    intro x y
    have hc := continuous_coe.comp hm
    rw [ContinuousAt]
    rw [nhds_prod_eq, nhds_coe_eq, nhds_coe_eq]
    rw [prod_map_map_eq, tendsto_map'_iff, ← nhds_prod_eq]
    exact hc.continuousAt
  -- Near the wedge, one coordinate avoids `D` or `D'`, so the value avoids `C`.
  have far (s : OnePoint α) (t : OnePoint β) (hst : s = ∞ ∨ t = ∞) :
      ContinuousAt (smashExt m) (s, t) := by
    have atWedge : smashExt m (s, t) = ∞ := by
      obtain rfl | rfl := hst
      · rfl
      · cases s using OnePoint.rec <;> rfl
    unfold ContinuousAt
    rw [atWedge, hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨hC, hC'⟩
    obtain ⟨D, D', hD, hDk, hD', hDk', hsub⟩ := hpre C hC hC'
    have away : ∀ᶠ w in 𝓝 (s, t),
        w.1 ∈ ((↑) '' D : Set (OnePoint α))ᶜ ∨ w.2 ∈ ((↑) '' D' : Set (OnePoint β))ᶜ := by
      obtain rfl | rfl := hst
      · have hO : ((↑) '' D : Set (OnePoint α))ᶜ ∈ 𝓝 (∞ : OnePoint α) :=
          (isOpen_compl_image_coe.2 ⟨hD, hDk⟩).mem_nhds infty_notMem_image_coe
        filter_upwards [prod_mem_nhds hO (univ_mem : Set.univ ∈ 𝓝 t)] with w hw
        exact Or.inl hw.1
      · have hO : ((↑) '' D' : Set (OnePoint β))ᶜ ∈ 𝓝 (∞ : OnePoint β) :=
          (isOpen_compl_image_coe.2 ⟨hD', hDk'⟩).mem_nhds infty_notMem_image_coe
        filter_upwards [prod_mem_nhds (univ_mem : Set.univ ∈ 𝓝 s) hO] with w hw
        exact Or.inr hw.2
    filter_upwards [away] with ⟨a, b⟩ hab
    cases a using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      cases b using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y =>
        refine Or.inl ⟨m (x, y), fun hin => ?_, rfl⟩
        have hxy : (x, y) ∈ D ×ˢ D' := hsub hin
        rcases hab with hx | hy
        · exact hx ⟨x, hxy.1, rfl⟩
        · exact hy ⟨y, hxy.2, rfl⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨s, t⟩
  cases s using OnePoint.rec with
  | infty => exact far _ _ (Or.inl rfl)
  | coe x =>
    cases t using OnePoint.rec with
    | infty => exact far _ _ (Or.inr rfl)
    | coe y => exact near x y

end Smash

section Sphere

variable {M : Type*} [NormedAddCommGroup M]
variable [InnerProductSpace ℝ M] (𝒜 : IndexingSet M)

/-- Addition `(x, a) ↦ x + a` as a map `L × (N - L) → N`, where `L ⊆ N` and `N - L` is the
orthogonal complement of `L` in `N`. -/
def sumMap (L N : 𝒜) (hLN : L.1 ≤ N.1) :
    ↥L.1 × ↥(N.1 ⊓ L.1ᗮ) → ↥N.1 :=
  fun w => ⟨w.1 + w.2, add_mem (hLN w.1.2) w.2.2.1⟩

theorem continuous_sumMap (L N : 𝒜) (hLN : L.1 ≤ N.1) : Continuous (sumMap 𝒜 L N hLN) := by
  have hplus : Continuous fun w : ↥L.1 × ↥(N.1 ⊓ L.1ᗮ) => (w.1 : M) + (w.2 : M) :=
    (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  exact hplus.subtype_mk _

/-- `sumMap` pulls a compact set back into a product of closed balls: since `x ⊥ a`, neither `‖x‖`
nor `‖a‖` exceeds `‖x + a‖`. -/
theorem sumMap_proper (L N : 𝒜) (hLN : L.1 ≤ N.1)
    (C : Set ↥N.1) (_ : IsClosed C) (hC : IsCompact C) :
    ∃ (D : Set ↥L.1) (D' : Set ↥(N.1 ⊓ L.1ᗮ)), IsClosed D ∧ IsCompact D ∧
      IsClosed D' ∧ IsCompact D' ∧ sumMap 𝒜 L N hLN ⁻¹' C ⊆ D ×ˢ D' := by
  have fdL : FiniteDimensional ℝ ↥L.1 :=
    𝒜.finiteDimensional_of_mem L.1 L.2
  have fdN : FiniteDimensional ℝ ↥N.1 :=
    𝒜.finiteDimensional_of_mem N.1 N.2
  have fdC : FiniteDimensional ℝ ↥(N.1 ⊓ L.1ᗮ) :=
    Submodule.finiteDimensional_inf_left N.1 L.1ᗮ
  obtain ⟨ρ, hρ⟩ : ∃ ρ, C ⊆ Metric.closedBall 0 ρ :=
    hC.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall 0 ρ, ?_⟩
  rintro ⟨x, a⟩ hin
  have hle : ‖(x : M) + a‖ ≤ ρ := by
    have hball := hρ hin
    rwa [mem_closedBall_zero_iff] at hball
  have pyth :
      ‖(x : M) + a‖ * ‖(x : M) + a‖ = ‖(x : M)‖ * ‖(x : M)‖ + ‖(a : M)‖ * ‖(a : M)‖ := by
    apply norm_add_sq_eq_norm_sq_add_norm_sq_real
    refine Submodule.inner_right_of_mem_orthogonal x.2 ?_
    exact a.2.2
  have hsum := norm_nonneg ((x : M) + a)
  have hx := norm_nonneg (x : M)
  have ha := norm_nonneg (a : M)
  have bounds : ‖(x : M)‖ ≤ ρ ∧ ‖(a : M)‖ ≤ ρ := by
    constructor <;> nlinarith
  simp only [Set.mem_prod, mem_closedBall_zero_iff]
  exact bounds

/-- The sphere prespectrum's structure map `S^L ∧ S^{N-L} → S^N`, given on finite points by
`(x, a) ↦ x + a`. -/
def sphereStructureMap (L N : 𝒜) (hLN : L.1 ≤ N.1) :
    C(OnePoint ↥L.1 ×
      OnePoint ↥(N.1 ⊓ L.1ᗮ), OnePoint ↥N.1) where
  toFun := smashExt (sumMap 𝒜 L N hLN)
  continuous_toFun :=
    continuous_smashExt (continuous_sumMap 𝒜 L N hLN) <|
      sumMap_proper 𝒜 L N hLN

/-- The sphere prespectrum over an indexing set: its level at `L` is `S^L`, and its structure maps
are `(x, a) ↦ x + a`. -/
def spherePrespectrumOn :
    Prespectrum 𝒜 where
  space L := OnePoint ↥L.1
  base _ := ∞
  structureMap :=
    sphereStructureMap 𝒜
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ w := by induction w using OnePoint.rec <;> rfl
  structureMap_self L w := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Subtype.ext (add_zero (x : M)))
  structureMap_trans _ _ _ _ _ w a b := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Subtype.ext (add_assoc (x : M) a b))

end Sphere

/-- The space `ℝ^∞`, realised inside `ℓ²(ℕ)` as the linear span of the standard basis vectors
`eₙ`. -/
abbrev realInfty :
    Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ <|
    Set.range fun n : ℕ => lp.single 2 n (1 : ℝ)

/-- The sphere prespectrum over `ℝ^∞`, indexed by all its finite-dimensional subspaces: the level
at `L` is `S^L`, and `i_{L,N} : S^L ∧ S^{N-L} → S^N` is `(x, a) ↦ x + a`. -/
def spherePre :
    Prespectrum
      (IndexingSet.univ (U := ↥realInfty)) :=
  spherePrespectrumOn _

section Path

variable {M : Type*} [NormedAddCommGroup M]
variable [InnerProductSpace ℝ M] {𝒜 : IndexingSet M}

/-- For `r ∈ I`, the map `ev_r : P^I → P`, `ω ↦ ω(r)`, out of the path prespectrum, whose levels
are `(P^I)_L = map(I, P_L)`. -/
def evalHom (P : Prespectrum 𝒜) (r : unitInterval) :
    P.cotensor unitInterval ⟶ P where
  map L :=
    ⟨fun ω : C(unitInterval, P.space L) => ω r,
      (continuous_eval_const r :
        Continuous fun ω : C(unitInterval, P.space L) => ω r)⟩
  map_base _ := rfl
  map_structureMap _ _ _ _ := rfl

/-- The homotopy `K_L(t, ω) = ω(t)` between the two endpoint evaluations `ev₀, ev₁ : P^I → P`. -/
def pathHomotopy (P : Prespectrum 𝒜) :
    Prespectrum.Homotopy
      (evalHom P 0) (evalHom P 1) where
  map L :=
    ⟨fun w : unitInterval × C(unitInterval, P.space L) => w.2 w.1,
      (continuous_eval.comp <|
          continuous_snd.prodMk continuous_fst :
        Continuous fun w : unitInterval × C(unitInterval, P.space L) => w.2 w.1)⟩
  map_base _ _ := rfl
  map_structureMap _ _ _ _ _ := rfl
  map_zero _ _ := rfl
  map_one _ _ := rfl

end Path

/-- For the sphere prespectrum `S = (L ↦ S^L)` over `ℝ^∞`, the homotopy `K(t, ω) = ω(t)` from
`ev₀` to `ev₁ : S^I → S`. It is universal among homotopies of maps into `S`, since a homotopy of
maps `P → S` amounts to a map `P → S^I`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1, before and
after Proposition 1.2 (homotopies; the path spectrum `F(I₊, E)`); Schwede, Global homotopy theory,
arXiv:1802.09382, Example 4.2.7. -/
def spherePathHomotopy :
    Prespectrum.Homotopy
      (evalHom spherePre 0) (evalHom spherePre 1) :=
  pathHomotopy spherePre

section Cone

variable {M : Type*} [NormedAddCommGroup M]
variable [InnerProductSpace ℝ M] {𝒜 : IndexingSet M}

/-- The relation on `Q_L ⊔ I × P_L` whose quotient is `Q_L ∪_{φ_L} (P_L ∧ I)`, where `1` is the
basepoint of `I`: it glues `(0, p)` to `φ_L(p)` and collapses `(1, p)` and `(s, *)` to `*`. -/
inductive ConeRel {P Q : Prespectrum 𝒜}
    (φ : P ⟶ Q) (L : 𝒜) :
    Q.space L ⊕ (unitInterval × P.space L) →
      Q.space L ⊕ (unitInterval × P.space L) → Prop
  | zero (p : P.space L) :
      ConeRel φ L (.inr (0, p)) (.inl (φ.map L p))
  | one (p : P.space L) :
      ConeRel φ L (.inr (1, p)) (.inl (Q.base L))
  | base (s : unitInterval) :
      ConeRel φ L (.inr (s, P.base L)) (.inl (Q.base L))

/-- The quotient space `(Cφ)_L = Q_L ∪_{φ_L} (P_L ∧ I)`, the cone at level `L`. -/
abbrev ConeSpace {P Q : Prespectrum 𝒜}
    (φ : P ⟶ Q) (L : 𝒜) : Type _ :=
  Quot (ConeRel φ L)

/-- The cone's structure map on representatives: `(q, c)` goes to `[i(q, c)]` and `((s, p), c)` to
`[(s, i(p, c))]`. -/
def coneStructureAux {P Q : Prespectrum 𝒜} (φ : P ⟶ Q)
    (L N : 𝒜) (hLN : L.1 ≤ N.1)
    (w : (Q.space L ⊕ (unitInterval × P.space L)) ×
      OnePoint ↥(N.1 ⊓ L.1ᗮ)) :
    ConeSpace φ N :=
  match w with
  | (.inl q, c) =>
      Quot.mk _ (.inl (Q.structureMap L N hLN (q, c)))
  | (.inr (s, p), c) =>
      Quot.mk _ (.inr (s, P.structureMap L N hLN (p, c)))

theorem continuous_coneStructureAux {P Q : Prespectrum 𝒜} (φ : P ⟶ Q)
    (L N : 𝒜) (hLN : L.1 ≤ N.1) :
    Continuous (coneStructureAux φ L N hLN) := by
  have proj : Continuous (Quot.mk (ConeRel φ N)) := continuous_quot_mk
  have inQ : Continuous fun w : Q.space L × OnePoint ↥(N.1 ⊓ L.1ᗮ) =>
      (Sum.inl (Q.structureMap L N hLN w) : Q.space N ⊕ (unitInterval × P.space N)) :=
    continuous_inl.comp (Q.structureMap L N hLN).continuous
  have act : Continuous fun w : (unitInterval × P.space L) × OnePoint ↥(N.1 ⊓ L.1ᗮ) =>
      P.structureMap L N hLN (w.1.2, w.2) :=
    (P.structureMap L N hLN).continuous.comp <|
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have inP : Continuous fun w : (unitInterval × P.space L) × OnePoint ↥(N.1 ⊓ L.1ᗮ) =>
      (Sum.inr (w.1.1, P.structureMap L N hLN (w.1.2, w.2)) :
        Q.space N ⊕ (unitInterval × P.space N)) :=
    continuous_inr.comp ((continuous_fst.comp continuous_fst).prodMk act)
  have glued := ((proj.comp inQ).sumElim (proj.comp inP)).comp
    Homeomorph.sumProdDistrib.continuous
  refine glued.congr ?_
  rintro ⟨q | ⟨s, p⟩, c⟩ <;> rfl

theorem coneStructureAux_rel {P Q : Prespectrum 𝒜} (φ : P ⟶ Q)
    (L N : 𝒜) (hLN : L.1 ≤ N.1) (c : OnePoint ↥(N.1 ⊓ L.1ᗮ))
    (z z' : Q.space L ⊕ (unitInterval × P.space L))
    (hz : ConeRel φ L z z') :
    coneStructureAux φ L N hLN (z, c) = coneStructureAux φ L N hLN (z', c) := by
  have inlEq (q q' : Q.space N) (e : q = q') :
      Quot.mk (ConeRel φ N) (.inl q) = Quot.mk (ConeRel φ N) (.inl q') := by
    rw [e]
  cases hz with
  | zero p =>
    calc
      Quot.mk (ConeRel φ N) (.inr (0, P.structureMap L N hLN (p, c)))
          = Quot.mk (ConeRel φ N) (.inl (φ.map N (P.structureMap L N hLN (p, c)))) :=
            Quot.sound (.zero _)
      _ = Quot.mk (ConeRel φ N) (.inl (Q.structureMap L N hLN (φ.map L p, c))) :=
            inlEq _ _ (φ.map_structureMap L N hLN (p, c))
  | one p =>
    calc
      Quot.mk (ConeRel φ N) (.inr (1, P.structureMap L N hLN (p, c)))
          = Quot.mk (ConeRel φ N) (.inl (Q.base N)) :=
            Quot.sound (.one _)
      _ = Quot.mk (ConeRel φ N) (.inl (Q.structureMap L N hLN (Q.base L, c))) :=
            inlEq _ _ (Q.structureMap_base L N hLN c).symm
  | base s =>
    calc
      Quot.mk (ConeRel φ N) (.inr (s, P.structureMap L N hLN (P.base L, c)))
          = Quot.mk (ConeRel φ N) (.inr (s, P.base N)) := by
            rw [P.structureMap_base]
      _ = Quot.mk (ConeRel φ N) (.inl (Q.base N)) :=
            Quot.sound (.base s)
      _ = Quot.mk (ConeRel φ N) (.inl (Q.structureMap L N hLN (Q.base L, c))) :=
            inlEq _ _ (Q.structureMap_base L N hLN c).symm

/-- The map `i_{L,N} : (Cφ)_L ∧ S^{N-L} → (Cφ)_N` that `coneStructureAux` induces on the
quotient. -/
def coneStructureMap {P Q : Prespectrum 𝒜} (φ : P ⟶ Q)
    (L N : 𝒜) (hLN : L.1 ≤ N.1) :
    C(ConeSpace φ L × OnePoint ↥(N.1 ⊓ L.1ᗮ),
      ConeSpace φ N) where
  toFun w :=
    Quot.lift (fun z => coneStructureAux φ L N hLN (z, w.2))
      (coneStructureAux_rel φ L N hLN w.2) w.1
  continuous_toFun := by
    have fdN : FiniteDimensional ℝ ↥N.1 :=
      𝒜.finiteDimensional_of_mem N.1 N.2
    have fdC : FiniteDimensional ℝ ↥(N.1 ⊓ L.1ᗮ) :=
      Submodule.finiteDimensional_inf_left N.1 L.1ᗮ
    have upstairs := continuous_coneStructureAux φ L N hLN
    exact isQuotientMap_quot_mk.continuous_lift_prod_left upstairs

/-- The mapping cone of a map of prespectra, formed level by level as
`(Cφ)_L = Q_L ∪_{φ_L} (P_L ∧ I)` and given the structure maps `coneStructureMap`. -/
def conePre {P Q : Prespectrum 𝒜}
    (φ : P ⟶ Q) : Prespectrum 𝒜 where
  space := ConeSpace φ
  base L := Quot.mk _ (.inl (Q.base L))
  structureMap := coneStructureMap φ
  structureMap_base L N hLN c :=
    congrArg (fun q : Q.space N => Quot.mk (ConeRel φ N) (.inl q))
      (Q.structureMap_base L N hLN c)
  structureMap_infty L N hLN w := by
    obtain ⟨z⟩ := w
    rcases z with q | ⟨s, p⟩
    · exact congrArg (fun q' : Q.space N => Quot.mk (ConeRel φ N) (.inl q'))
        (Q.structureMap_infty L N hLN q)
    · calc
        Quot.mk (ConeRel φ N) (.inr (s, P.structureMap L N hLN (p, ∞)))
            = Quot.mk (ConeRel φ N) (.inr (s, P.base N)) := by
              rw [P.structureMap_infty]
        _ = Quot.mk (ConeRel φ N) (.inl (Q.base N)) :=
              Quot.sound (.base s)
  structureMap_self L w := by
    obtain ⟨z⟩ := w
    rcases z with q | ⟨s, p⟩
    · exact congrArg (fun q' : Q.space L => Quot.mk (ConeRel φ L) (.inl q'))
        (Q.structureMap_self L q)
    · exact congrArg (fun p' : P.space L => Quot.mk (ConeRel φ L) (.inr (s, p')))
        (P.structureMap_self L p)
  structureMap_trans L₁ L₂ L₃ le₁₂ le₂₃ w a b := by
    obtain ⟨z⟩ := w
    rcases z with q | ⟨s, p⟩
    · exact congrArg (fun q' : Q.space L₃ => Quot.mk (ConeRel φ L₃) (.inl q'))
        (Q.structureMap_trans L₁ L₂ L₃ le₁₂ le₂₃ q a b)
    · exact congrArg (fun p' : P.space L₃ => Quot.mk (ConeRel φ L₃) (.inr (s, p')))
        (P.structureMap_trans L₁ L₂ L₃ le₁₂ le₂₃ p a b)

/-- The canonical map `i : Q → Cφ` taking `q` to its class `[q]`. -/
def coneInl {P Q : Prespectrum 𝒜} (φ : P ⟶ Q) :
    Q ⟶ conePre φ where
  map _ :=
    ⟨fun q => Quot.mk _ (.inl q),
      continuous_quot_mk.comp continuous_inl⟩
  map_base _ := rfl
  map_structureMap _ _ _ _ := rfl

/-- The composite `i ∘ φ` is null-homotopic through the cone, by the map `CP → Cφ` with
`(s, p) ↦ [(s, p)]`. -/
def coneHomotopy {P Q : Prespectrum 𝒜} (φ : P ⟶ Q) :
    Prespectrum.Homotopy (φ ≫ coneInl φ)
      (Prespectrum.constHom P (conePre φ)) where
  map _ :=
    ⟨fun w => Quot.mk _ (.inr w),
      continuous_quot_mk.comp continuous_inr⟩
  map_base _ s := Quot.sound (.base s)
  map_structureMap _ _ _ _ _ := rfl
  map_zero _ p := Quot.sound (.zero p)
  map_one _ p := Quot.sound (.one p)

/-- A map `ψ : Q → R` together with a null-homotopy `K : ψ ∘ φ ≃ *` determines a map `Cφ → R`
on the levelwise cone. -/
def coneDesc {P Q R : Prespectrum 𝒜} (φ : P ⟶ Q) (ψ : Q ⟶ R)
    (K : Prespectrum.Homotopy (φ ≫ ψ) (Prespectrum.constHom P R)) :
    conePre φ ⟶ R where
  map L :=
    ⟨Quot.lift (Sum.elim (ψ.map L) (K.map L)) (by
        rintro _ _ (p | p | s)
        · exact K.map_zero L p
        · exact Eq.trans (K.map_one L p) (ψ.map_base L).symm
        · exact Eq.trans (K.map_base L s) (ψ.map_base L).symm),
      continuous_quot_lift _ <|
        (ψ.map L).continuous.sumElim (K.map L).continuous⟩
  map_base L := ψ.map_base L
  map_structureMap L N hLN w := by
    obtain ⟨z, c⟩ := w
    induction z using Quot.ind with
    | mk v =>
      rcases v with q | ⟨s, p⟩
      · exact ψ.map_structureMap L N hLN (q, c)
      · exact K.map_structureMap L N hLN s (p, c)

/-- If the levelwise cone of a map of spectra already is a spectrum, then it serves as the mapping
cone, without spectrifying. -/
def mappingConeOf {S T : Spectrum 𝒜} (φ : S ⟶ T)
    (hφ : Prespectrum.IsSpectrum (conePre φ.hom)) :
    Spectrum.MappingCone φ where
  spectrum := ⟨conePre φ.hom, hφ⟩
  inl :=
    ObjectProperty.homMk (coneInl φ.hom)
  cone := coneHomotopy φ.hom
  universal R ψ K := by
    refine ⟨ObjectProperty.homMk (coneDesc φ.hom ψ.hom K), ?_, ?_⟩
    · refine ⟨?_, fun _ _ _ => rfl⟩
      exact ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ => rfl))
    · rintro θ ⟨onBase, onCone⟩
      refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun L => ?_))
      refine ContinuousMap.ext fun z => ?_
      induction z using Quot.ind with
      | mk v =>
        rcases v with q | ⟨s, p⟩
        · exact congrArg (fun χ : T ⟶ R => χ.hom.map L q) onBase
        · exact onCone L s p

end Cone

/-- The indexing set in `U = ℝ` whose only member is `ℝ` itself. -/
def lineIndexing :
    IndexingSet ℝ where
  carrier := {⊤}
  finiteDimensional_of_mem := fun _ _ => inferInstance
  exists_le _ _ := ⟨⊤, rfl, le_top⟩

theorem lineIndexing_eq_top (L : lineIndexing) :
    L.1 = ⊤ :=
  L.2

instance (L N : lineIndexing) :
    Subsingleton ↥(N.1 ⊓ L.1ᗮ) := by
  have vanish (r : ℝ) (hr : r ∈ L.1ᗮ) : r = 0 := by
    rw [lineIndexing_eq_top L, Submodule.top_orthogonal_eq_bot] at hr
    exact (Submodule.mem_bot ℝ).1 hr
  constructor
  intro a b
  exact Subtype.ext ((vanish _ a.2.2).trans (vanish _ b.2.2).symm)

/-- Over `{ℝ}` the spectrum condition is automatic: `S^{ℝ-ℝ}` is `S⁰`, so evaluating at the point
`0 ∈ S⁰` gives an inverse of `î_{ℝ,ℝ}`. -/
theorem isSpectrum_lineIndexing (P : Prespectrum lineIndexing) :
    Prespectrum.IsSpectrum P := by
  intro L N hLN
  obtain rfl : L = N :=
    Subtype.ext <| (lineIndexing_eq_top L).trans (lineIndexing_eq_top N).symm
  let evalZero :
      P.space L ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(L.1 ⊓ L.1ᗮ)) (P.base L) :=
    { toFun := P.adjointStructureMap L L hLN
      invFun := fun ψ => ψ.1 ((0 : ↥(L.1 ⊓ L.1ᗮ)) : OnePoint _)
      left_inv := fun p => P.structureMap_self L p
      right_inv := fun ψ => Subtype.ext (ContinuousMap.ext fun c => by
        induction c using OnePoint.rec with
        | infty => exact Eq.trans (P.structureMap_infty L L hLN _) ψ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact P.structureMap_self L _)
      continuous_toFun :=
        (P.structureMap L L hLN).curry.continuous.subtype_mk _
      continuous_invFun :=
        (continuous_eval_const _).comp
          continuous_subtype_val }
  exact evalZero.isHomeomorph

instance (L N : lineIndexing) :
    DiscreteTopology (OnePoint ↥(N.1 ⊓ L.1ᗮ)) := by
  have few : Finite (OnePoint ↥(N.1 ⊓ L.1ᗮ)) :=
    inferInstanceAs (Finite (Option _))
  infer_instance

/-- A based space `(B, b₀)` regarded as a prespectrum over `{ℝ}`: its one level is `B`, and
`i_{ℝ,ℝ}(b, a) = b` whenever `a ≠ ∞`. -/
def pointedPre (B : Type) [TopologicalSpace B] (b₀ : B) :
    Prespectrum.{0, 0} lineIndexing where
  space _ := B
  base _ := b₀
  structureMap _ _ _ :=
    ⟨fun w => if w.2 = ∞ then b₀ else w.1,
      continuous_prod_of_discrete_right.2 fun a => by
        by_cases ha : a = ∞
        · simp only [ha, if_true]
          exact continuous_const
        · simp only [ha, if_false]
          exact continuous_id⟩
  structureMap_base := fun _ _ _ _ => by simp
  structureMap_infty := fun _ _ _ _ => by simp
  structureMap_self := fun _ _ => by simp
  structureMap_trans := fun _ _ _ _ _ _ _ _ => by simp

/-- The based space `S⁰ = (Bool, false)` as a spectrum over `{ℝ}`. -/
def boolSpectrum :
    Spectrum.{0, 0} lineIndexing :=
  ⟨pointedPre Bool false,
    isSpectrum_lineIndexing (pointedPre Bool false)⟩

/-- On the spectrum with level `S⁰` the identity is not homotopic to the zero map, because the two
points of `S⁰` lie in different path components. -/
theorem not_homotopic_id_zeroHom_boolSpectrum : ¬ Spectrum.homotopic lineIndexing
    (𝟙 boolSpectrum) (Sanity.Spectrum.zeroHom boolSpectrum boolSpectrum) := by
  rintro ⟨K⟩
  obtain ⟨γ⟩ : Joined true false :=
    Sanity.Prespectrum.Homotopy.joined K ⟨⊤, rfl⟩ true
  have stuck := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  have collapse : true = false :=
    calc
      true = γ 0 := γ.source.symm
      _ = γ 1 := stuck
      _ = false := γ.target
  exact Bool.false_ne_true collapse.symm

/-- The cone `C(id) = S⁰ ∪_{id} CS⁰` on the identity of the spectrum over `{ℝ}`, `U = ℝ`, with
level `S⁰ = Bool`. It is the levelwise pushout `Q ∪_φ (P ∧ I)`, equipped with the universal
property of the mapping cone.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §2, before
Theorem 2.6 (the cofibre `Cf = E' ∪_f CE`). -/
def boolConeOfId :
    Spectrum.MappingCone (𝟙 boolSpectrum) :=
  mappingConeOf (𝟙 boolSpectrum) <|
    isSpectrum_lineIndexing _

end HT.Witnesses.AlgebraicTopology.Spectrum.HomotopyCategory

