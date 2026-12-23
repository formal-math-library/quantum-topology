import Canon.CobordismSingularities.Structured.Proofs.Excision.Config
import Canon.CobordismSingularities.Structured.Proofs.Excision.PushValue
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallExtension
import Canon.Lemmas.CobordismSingularities.Structured.ProductWalls
import Canon.Lemmas.SymmetryType.OrthogonalGroup

/-!
# Regular walls composed with smooth families of maps

Walls over points which are carried continuously to the points of regular walls, with offsets
continuous in those and, along the links, given from those by continuous families of smooth maps
with their derivatives, are regular.  Representatives with frames moved continuously over
continuous values have continuous vectors.

## Main results

* `CobordismSingularities.Structured.Excision.IsRegularWalls.of_comp`: composed walls.
* `CobordismSingularities.Structured.Excision.continuous_vec_of_mkValue`: continuous vectors.
-/

open Set Filter Canon Canon.Bordism
open HigherBord (extendZero)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n : ℕ} {P : Type}

/-- **Regular walls composed with smooth families.**  Walls over points carried continuously to the
points of regular walls are regular when their offsets are continuous in those and, along the
links, given from those by smooth families of maps with their derivatives. -/
theorem IsRegularWalls.of_comp {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace P] {S : Set (((A × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))}
    {S' : Set (((A' × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)))}
    (hS : IsRegularWalls S) {φ : A' → A} (hφ : ContinuousOn φ ((fun w ↦ w.1.1.1) '' S'))
    {Λ : ((A' × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) → (ℕ → ℝ) × (ℕ → ℝ)}
    (hΛ : ContinuousOn Λ {z | (∃ w ∈ S', w.1 = z.1) ∧ (((φ z.1.1.1, z.1.1.2), z.1.2), z.2) ∈ S})
    (hval : ∀ w ∈ S', ∃ o, (((φ w.1.1.1, w.1.1.2), w.1.2), o) ∈ S ∧ w.2 = Λ (w.1, o))
    (hsmooth : ∀ w₀ ∈ S', ∃ (U : Set A') (φ' : A' → A), IsOpen U ∧ w₀.1.1.1 ∈ U ∧
      ContinuousOn φ' U ∧ ∃ (R N : ℕ) (Γ : A' → (Fin R → ℝ) → (Fin N → ℝ)), IsSmoothFamily U Γ ∧
        ∀ w ∈ S', w.1.1.1 ∈ U → φ' w.1.1.1 = φ w.1.1.1 ∧ (w.1.2.2.2 = 0 → ∀ o,
          (((φ w.1.1.1, w.1.1.2), w.1.2), o) ∈ S →
            w.2 = (extendZero N (Γ w.1.1.1 fun t ↦ o.1 t),
              extendZero N (fderiv ℝ (Γ w.1.1.1) (fun t ↦ o.1 t) fun t ↦ o.2 t)))) :
    IsRegularWalls S' := by
  obtain ⟨⟨f, hf, hfeq⟩, hsm⟩ := hS
  refine ⟨⟨fun z ↦ Λ (z, f ((φ z.1.1, z.1.2), z.2)), ?_, fun w hw ↦ ?_⟩, fun w₀ hw₀ ↦ ?_⟩
  · have hmaps : ∀ w ∈ S', (((φ w.1.1.1, w.1.1.2), w.1.2),
        f ((φ w.1.1.1, w.1.1.2), w.1.2)) ∈ S := fun w hw ↦ by
      obtain ⟨o, ho, -⟩ := hval w hw
      rwa [← hfeq _ ho]
    have hfirst : ContinuousOn (fun z : (A' × P) × ((ℕ → ℝ) × Ambient n) ↦
        ((φ z.1.1, z.1.2), z.2)) (Prod.fst '' S') :=
      ((hφ.comp (continuous_fst.comp continuous_fst).continuousOn
        (forall_mem_image.2 fun w hw ↦ ⟨w, hw, rfl⟩)).prodMk
          (continuous_snd.comp continuous_fst).continuousOn).prodMk continuous_snd.continuousOn
    refine hΛ.comp (continuousOn_id.prodMk (hf.comp hfirst
      (forall_mem_image.2 fun w hw ↦ ⟨_, hmaps w hw, rfl⟩)))
      (forall_mem_image.2 fun w hw ↦ ⟨⟨w, hw, rfl⟩, hmaps w hw⟩)
  · obtain ⟨o, ho, he⟩ := hval w hw
    rw [he]
    exact congrArg (fun o ↦ Λ (w.1, o)) (hfeq _ ho)
  obtain ⟨o₀, ho₀, -⟩ := hval w₀ hw₀
  obtain ⟨U₁, hU₁, hw₀U₁, r, r', Ψ, hΨ, hrep⟩ := hsm _ ho₀
  obtain ⟨U₂, φ', hU₂, hw₀U₂, hφ', R, N, Γ, hΓ, hΓrep⟩ := hsmooth w₀ hw₀
  let U : Set A' := U₂ ∩ φ' ⁻¹' U₁
  have hU : IsOpen U := hφ'.isOpen_inter_preimage hU₂ hU₁
  have hw₀U : w₀.1.1.1 ∈ φ' ⁻¹' U₁ := by
    rw [mem_preimage, (hΓrep w₀ hw₀ hw₀U₂).1]
    exact hw₀U₁
  -- the coordinates of the one read in the other
  let ρ : (Fin r' → ℝ) →L[ℝ] (Fin R → ℝ) := ContinuousLinearMap.pi fun t : Fin R ↦
    if h : (t : ℕ) < r' then ContinuousLinearMap.proj ⟨t, h⟩ else 0
  have hρ : ∀ (z : Fin r' → ℝ), ρ z = fun t : Fin R ↦ extendZero r' z t := fun z ↦ funext fun t ↦ by
    show (if h : (t : ℕ) < r' then ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin r' ↦ ℝ) ⟨t, h⟩ else 0) z = extendZero r' z t
    simp only [extendZero]
    split_ifs with h <;> rfl
  refine ⟨U, hU, ⟨hw₀U₂, hw₀U⟩, r, N, fun a e ↦ Γ a (ρ (Ψ (φ' a) e)), ?_, fun w hw hwU h0 ↦ ?_⟩
  · rw [isSmoothFamily_iff]
    have hΨ' : IsSmoothFamily U fun a ↦ Ψ (φ' a) :=
      ⟨fun a ha ↦ hΨ.1 _ ha.2, fun q ↦ (hΨ.2 q).comp
        (f := fun z : A' × (Fin r → ℝ) ↦ (φ' z.1, z.2))
        ((hφ'.comp continuousOn_fst fun z hz ↦ hz.1.1).prodMk continuousOn_snd)
        fun z hz ↦ ⟨hz.1.2, hz.2⟩⟩
    exact ((isSmoothFamily_iff.1 hΓ).mono (prod_mono subset_rfl inter_subset_left)).comp
      ((isSmoothFamily_iff.1 hΨ').comp_left ρ) (isOpen_univ.prod hU) (isOpen_univ.prod hU)
      fun q hq ↦ ⟨trivial, hq.2⟩
  · obtain ⟨o, ho, -⟩ := hval w hw
    obtain ⟨hφw, hΓw⟩ := hΓrep w hw hwU.1
    have hwU₁ : φ w.1.1.1 ∈ U₁ := hφw ▸ hwU.2
    obtain ⟨e, u, he, hu, hoe⟩ := hrep _ ho hwU₁ h0
    refine ⟨e, u, he, hu, (hΓw h0 o ho).trans ?_⟩
    have hd : fderiv ℝ (fun e ↦ Γ w.1.1.1 (ρ (Ψ (φ' w.1.1.1) e))) e u =
        fderiv ℝ (Γ w.1.1.1) (ρ (Ψ (φ w.1.1.1) e)) (ρ (fderiv ℝ (Ψ (φ w.1.1.1)) e u)) := by
      rw [hφw]
      have h1 := (ρ.hasFDerivAt.comp e
        ((hΨ.1 _ hwU₁).differentiable (by simp) e).hasFDerivAt)
      have h2 := ((hΓ.1 _ hwU.1).differentiable (by simp) _).hasFDerivAt.comp e h1
      rw [show (fun e ↦ Γ w.1.1.1 (ρ (Ψ (φ w.1.1.1) e))) =
        Γ w.1.1.1 ∘ (ρ ∘ Ψ (φ w.1.1.1)) from rfl, h2.fderiv]
      simp
    show _ = (extendZero N (Γ w.1.1.1 (ρ (Ψ (φ' w.1.1.1) e))), extendZero N
      (fderiv ℝ (fun e ↦ Γ w.1.1.1 (ρ (Ψ (φ' w.1.1.1) e))) e u))
    rw [hd, hφw, hρ, hρ, congrArg Prod.fst hoe, congrArg Prod.snd hoe]

/-- The rotations of the first vectors are continuous. -/
theorem continuous_padSMul {c : ℕ} : Continuous fun p :
    Matrix.orthogonalGroup (Fin (n - c)) ℝ × (Fin n → Ambient n) ↦ padSMul p.1 p.2 := by
  refine continuous_pi fun d ↦ ?_
  unfold padSMul
  split_ifs with hd
  · refine continuous_finsetSum _ fun q _ ↦ ?_
    exact (((continuous_id.matrix_elem (⟨(d : ℕ), hd⟩ : Fin (n - c)) q).comp
      (continuous_subtype_val.comp continuous_fst))).smul
        ((continuous_apply (q.castLE (Nat.sub_le n c))).comp continuous_snd)
  · exact (continuous_apply d).comp continuous_snd

variable {k : ℕ} {X : ConfigShape n k}

/-- **Continuous vectors.**  Where rotations move frames freely and continuously, representatives
with continuous frames of continuous values have continuous vectors. -/
theorem continuous_vec_of_mkValue {j : Fin (k + 1)}
    [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - j)) ℝ) (X.Frame j)] [T2Space (X.Frame j)]
    (hfree : ∀ (g : Matrix.orthogonalGroup (Fin (n - j)) ℝ) (f : X.Frame j), g • f = f → g = 1)
    {Y : Type*} [TopologicalSpace Y] {r : Y → StratumRep X j}
    (hf : Continuous fun y ↦ (r y).frame) (hv : Continuous fun y ↦ mkValue j (r y)) :
    Continuous fun y ↦ (r y).vec := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ fun W hW ↦ ?_
  have hrot := (continuous_padSMul.continuousAt (x := ((1 : Matrix.orthogonalGroup
    (Fin (n - (j : ℕ))) ℝ), (r y₀).vec))).eventually
      (show W ∈ 𝓝 (padSMul (1 : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ) (r y₀).vec) by
        rwa [padSMul_one])
  rw [nhds_prod_eq, eventually_prod_iff] at hrot
  obtain ⟨pG, hG, pV, hV, hGV⟩ := hrot
  obtain ⟨G, hGsub, hGo, hG1⟩ := eventually_nhds_iff.1 hG
  obtain ⟨V, hVsub, hVo, hVm⟩ := eventually_nhds_iff.1 hV
  have hcpt : IsCompact (Gᶜ : Set (Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ)) :=
    have := Matrix.compactSpace_orthogonalGroup (n - (j : ℕ))
    hGo.isClosed_compl.isCompact
  have hev : ∀ᶠ z : X.Frame j × X.Frame j in 𝓝 ((r y₀).frame, (r y₀).frame),
      ∀ g ∈ Gᶜ, g • z.1 ≠ z.2 := by
    refine hcpt.eventually_forall_of_forall_eventually fun g hg ↦ ?_
    have hopen : IsOpen {q : (X.Frame j × X.Frame j) ×
        Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ | q.2 • q.1.1 ≠ q.1.2} :=
      isOpen_ne_fun (continuous_snd.smul (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst)
    exact hopen.mem_nhds (show g • (r y₀).frame ≠ (r y₀).frame from
      fun e ↦ hg (hfree g _ e ▸ hG1))
  rw [nhds_prod_eq] at hev
  obtain ⟨p₁, hp₁, p₂, hp₂, hpp⟩ := eventually_prod_iff.1 hev
  obtain ⟨U, hUsub, hUo, hUm⟩ := eventually_nhds_iff.1 (hp₁.and hp₂)
  let S : Set (StratumRep X j) := (fun s ↦ (s.frame, s.vec)) ⁻¹' (U ×ˢ V)
  have hS : IsOpen S := (hUo.prod hVo).preimage Rep.continuous_frame_vec
  have hopen : IsOpen (mkValue j '' S) := by
    have e : mkValue (X := X) j '' S = Sigma.mk j '' (Quotient.mk _ '' S) := by
      rw [image_image]
      rfl
    rw [e]
    exact isOpenMap_sigmaMk _ (MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hS)
  refine mem_map.2 ?_
  filter_upwards [(hopen.preimage hv).mem_nhds
      (show y₀ ∈ _ from ⟨r y₀, ⟨hUm, hVm⟩, rfl⟩),
    (hUo.preimage hf).mem_nhds (show (r y₀).frame ∈ U from hUm)] with y hy hyU
  obtain ⟨s, ⟨hsU, hsV⟩, he⟩ := hy
  obtain ⟨g, hg⟩ := mkValue_eq_iff.1 he.symm
  show (r y).vec ∈ W
  rw [← hg]
  refine hGV (hGsub g ?_) (hVsub _ hsV)
  by_contra hgG
  exact hpp (hUsub _ hsU).1 (hUsub _ hyU).2 g hgG (congrArg Rep.frame hg)

end CobordismSingularities.Structured.Excision
