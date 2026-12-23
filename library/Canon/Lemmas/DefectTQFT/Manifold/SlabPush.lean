/-
Diffeomorphisms of a cylinder implanted near one of its ends.
-/
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Data.Sign.Basic
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Pushes of a cylinder near an end

A diffeomorphism of the half space which fixes the boundary plane and is supported in a small
neighbourhood of a part of it is implanted, through coordinates of the surface, near one end of
the cylinder `[0, 1] × S`.  The result is a diffeomorphism of the cylinder which fixes both ends
and keeps the orientation.

## Main results

* `DefectTQFT.exists_diffeomorph_slab`: a diffeomorphism of `ℝ × S` keeping the slab gives one of
  the cylinder.
* `DefectTQFT.exists_slab_push`: the implanted diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A diffeomorphism of `ℝ × S` that maps the slab onto itself restricts to the cylinder. -/
theorem exists_diffeomorph_slab
    (Φ : (ℝ × S) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × S))
    (hΦ : ∀ z : ℝ × S, z.1 ∈ Icc (0 : ℝ) 1 ↔ (Φ z).1 ∈ Icc (0 : ℝ) 1) :
    ∃ Ψ : (Icc (0 : ℝ) 1 × S) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯ (Icc (0 : ℝ) 1 × S),
      ∀ a, ((Ψ a).1 : ℝ) = (Φ (a.1, a.2)).1 ∧ (Ψ a).2 = (Φ (a.1, a.2)).2 := by
  have hsymm : ∀ z : ℝ × S, z.1 ∈ Icc (0 : ℝ) 1 → (Φ.symm z).1 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    (hΦ _).2 (by rwa [Φ.apply_symm_apply])
  let emb : Icc (0 : ℝ) 1 × S → ℝ × S := fun a => (a.1, a.2)
  have hemb : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ emb :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd
  have hrestr : ∀ {G : ℝ × S → ℝ × S}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ G →
      (∀ a, (G (emb a)).1 ∈ Icc (0 : ℝ) 1) →
      ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ fun a : Icc (0 : ℝ) 1 × S =>
        ((projIcc (0 : ℝ) 1 zero_le_one (G (emb a)).1, (G (emb a)).2) : Icc (0 : ℝ) 1 × S) :=
    fun hG h01 => (contMDiffOn_projIcc.comp_contMDiff
      (contMDiff_fst.comp (hG.comp hemb)) h01).prodMk (contMDiff_snd.comp (hG.comp hemb))
  have hval : ∀ {G : ℝ × S → ℝ × S} (a : Icc (0 : ℝ) 1 × S), (G (emb a)).1 ∈ Icc (0 : ℝ) 1 →
      emb (projIcc (0 : ℝ) 1 zero_le_one (G (emb a)).1, (G (emb a)).2) = G (emb a) :=
    fun a ha => Prod.ext (by simp [emb, projIcc_of_mem zero_le_one ha]) rfl
  have hmem : ∀ a, (Φ (emb a)).1 ∈ Icc (0 : ℝ) 1 := fun a => (hΦ _).1 a.1.2
  have hmem' : ∀ a, (Φ.symm (emb a)).1 ∈ Icc (0 : ℝ) 1 := fun a => hsymm _ a.1.2
  have hinj : Injective emb := fun a b h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  refine ⟨⟨⟨fun a => (projIcc 0 1 zero_le_one (Φ (emb a)).1, (Φ (emb a)).2),
    fun a => (projIcc 0 1 zero_le_one (Φ.symm (emb a)).1, (Φ.symm (emb a)).2),
    fun a => hinj ?_, fun a => hinj ?_⟩, hrestr Φ.contMDiff hmem, hrestr Φ.symm.contMDiff hmem'⟩,
    fun a => ⟨congrArg Prod.fst (hval a (hmem a)), rfl⟩⟩
  · rw [hval (G := Φ.symm) _ (hmem' _), hval (G := Φ) a (hmem a), Φ.symm_apply_apply]
  · rw [hval (G := Φ) _ (hmem _), hval (G := Φ.symm) a (hmem' a), Φ.apply_symm_apply]

/-- A diffeomorphism of the cylinder which fixes its middle keeps the orientation. -/
theorem preserves_of_eq_self_middle {o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 2))
      (Icc (0 : ℝ) 1 × S)}
    (Ψ : (Icc (0 : ℝ) 1 × S) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯ (Icc (0 : ℝ) 1 × S))
    (h : ∀ a, (a.1 : ℝ) = 1 / 2 → Ψ =ᶠ[𝓝 a] id) : o.Preserves o Ψ := by
  intro a
  have hc : IsPreconnected (univ ×ˢ {a.2} : Set (Icc (0 : ℝ) 1 × S)) :=
    isPreconnected_univ.prod isPreconnected_singleton
  have hopen : IsOpen {x | o.PreservesAt o Ψ x} :=
    isOpen_iff_eventually.2 fun x hx => hx.eventually ((Ψ.contMDiff x).of_le (by simp))
  have hclosed : IsClosed {x | o.PreservesAt o Ψ x} := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    exact Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
      (Ψ.isLocalDiffeomorph x) hx
  have hm : ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), a.2) ∈
      {x | o.PreservesAt o Ψ x} :=
    (o.preservesAt_id _).congr_of_eventuallyEq (h _ rfl).symm
  exact hc.subset_of_closure_inter_subset hopen
    ⟨(⟨1 / 2, by norm_num, by norm_num⟩, a.2), ⟨mem_univ _, rfl⟩, hm⟩
    (fun x hx => hclosed.closure_eq ▸ hx.1) ⟨mem_univ a.1, rfl⟩

/-- The parameters of a point near the end `t₀` over the chart `c`, at distance `σ * s`. -/
def slabParam (t₀ σ : ℝ) (c : EuclideanSpace ℝ (Fin 2) → S)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ × S :=
  (t₀ + σ * z.1, c z.2)

/-- **Pushes near an end.**  A diffeomorphism of the half space which fixes the boundary plane,
keeps the sides and is supported over a compact part of a coordinate patch at distance less than
`R` from the plane gives one of the cylinder which is the identity elsewhere. -/
theorem exists_slab_push [T2Space S] {t₀ σ : ℝ}
    (ht : t₀ = 0 ∧ σ = 1 ∨ t₀ = 1 ∧ σ = -1)
    {c : EuclideanSpace ℝ (Fin 2) → S} {O : Set (EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O)
    (hc : ∀ w ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ c w)
    (hinj : InjOn c O)
    (Γ : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))⟯ (ℝ × EuclideanSpace ℝ (Fin 2)))
    {R : ℝ} (hR : R < 1 / 2) {C : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    (hCO : C ⊆ Ioo (-R) R ×ˢ O) (hΓ : ∀ z ∉ C, Γ z = z)
    (hsign : ∀ z, SignType.sign (Γ z).1 = SignType.sign z.1) :
    ∃ (Φ : (ℝ × S) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × S))
      (Ψ : (Icc (0 : ℝ) 1 × S) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
        (Icc (0 : ℝ) 1 × S)),
      (∀ a, ((Ψ a).1 : ℝ) = (Φ (a.1, a.2)).1 ∧ (Ψ a).2 = (Φ (a.1, a.2)).2) ∧
      (∀ z, z.2 ∈ O → Φ (slabParam t₀ σ c z) = slabParam t₀ σ c (Γ z)) ∧
      (∀ x ∉ slabParam t₀ σ c '' C, Φ x = x) ∧
      ∀ o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 2)) (Icc (0 : ℝ) 1 × S), o.Preserves o Ψ := by
  have hσ : σ * σ = 1 := by rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  set ι := slabParam t₀ σ c
  set W : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := univ ×ˢ O
  have hW : IsOpen W := isOpen_univ.prod hO
  let L : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun s => t₀ + σ * s
      invFun := fun t => σ * (t - t₀)
      left_inv := fun s => by linear_combination s * hσ
      right_inv := fun t => by linear_combination (t - t₀) * hσ
      contMDiff_toFun := (show ContDiff ℝ ∞ fun s : ℝ => t₀ + σ * s by fun_prop).contMDiff
      contMDiff_invFun := (show ContDiff ℝ ∞ fun t : ℝ => σ * (t - t₀) by fun_prop).contMDiff }
  have hι : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ ι z := fun z hz => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact IsLocalDiffeomorphAt.prodMap (L.isLocalDiffeomorph z.1) (hc z.2 hz.2)
  have hιinj : InjOn ι W := fun z hz z' hz' h => Prod.ext
    (L.injective (congrArg Prod.fst h :)) (hinj hz.2 hz'.2 (congrArg Prod.snd h :))
  have hCW : C ⊆ W := fun z hz => ⟨mem_univ _, (hCO hz).2⟩
  have hmaps : ∀ G : (ℝ × EuclideanSpace ℝ (Fin 2)) → (ℝ × EuclideanSpace ℝ (Fin 2)),
      Injective G → (∀ z ∉ C, G z = z) → MapsTo G W W := fun G hG hid z hz => by
    by_cases h : G z ∈ W
    · exact h
    · have hC' : G z ∉ C := fun h' => h (hCW h')
      exact absurd ((hG (hid _ hC')).symm ▸ hz) h
  have hΓ' : ∀ z ∉ C, Γ.symm z = z := fun z hz => by
    conv_lhs => rw [← hΓ z hz]
    exact Γ.symm_apply_apply z
  have hsm : ∀ G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))⟯ (ℝ × EuclideanSpace ℝ (Fin 2)), (∀ z ∉ C, G z = z) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (Manifold.implantOn ι W G) :=
    fun G hG => (Manifold.contMDiff_implantOn (V := ℝ) hW hι hιinj hC hCW
      (h := fun p => G p.2) (G.contDiff.comp contDiff_snd) (fun _ => hG)
      (fun _ => hmaps G G.injective hG)).comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)
  have hinv : ∀ G G' : (ℝ × EuclideanSpace ℝ (Fin 2)) → (ℝ × EuclideanSpace ℝ (Fin 2)),
      Injective G → (∀ z ∉ C, G z = z) → LeftInverse G' G →
      LeftInverse (Manifold.implantOn ι W G') (Manifold.implantOn ι W G) := by
    intro G G' hG hid hGG' x
    by_cases hx : x ∈ ι '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hιinj G hz,
        Manifold.implantOn_apply hιinj G' (hmaps G hG hid hz), hGG']
    · rw [Manifold.implantOn_of_notMem G hx, Manifold.implantOn_of_notMem G' hx]
  let Φ : (ℝ × S) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × S) :=
    ⟨⟨Manifold.implantOn ι W Γ, Manifold.implantOn ι W Γ.symm,
      hinv Γ Γ.symm Γ.injective hΓ Γ.symm_apply_apply,
      hinv Γ.symm Γ Γ.symm.injective hΓ' Γ.apply_symm_apply⟩, hsm Γ hΓ, hsm Γ.symm hΓ'⟩
  have hfar : ∀ x ∉ ι '' C, Φ x = x := fun x hx =>
    Manifold.implantOn_of_notMem_image hιinj hΓ hx
  have hpar : ∀ z, z.2 ∈ O → Φ (ι z) = ι (Γ z) := fun z hz =>
    Manifold.implantOn_apply hιinj Γ (show z ∈ W from ⟨mem_univ _, hz⟩)
  have hslab : ∀ x : ℝ × S, x.1 ∈ Icc (0 : ℝ) 1 ↔ (Φ x).1 ∈ Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ ι '' C
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hpar z (hCO hz).2]
      have hz' : Γ z ∈ C := by
        by_contra h
        exact h ((Γ.injective (hΓ _ h)).symm ▸ hz)
      have h1 := (hCO hz).1
      have h2 := (hCO hz').1
      have key : ∀ s, s ∈ Ioo (-R) R → (t₀ + σ * s ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ s) := by
        intro s hs
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [hs.2]⟩⟩
        · exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [hs.2], by linarith⟩⟩
      show t₀ + σ * z.1 ∈ _ ↔ t₀ + σ * (Γ z).1 ∈ _
      rw [key _ h1, key _ h2, ← sign_nonneg_iff (a := z.1), ← hsign z, sign_nonneg_iff]
    · rw [hfar x hx]
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_slab Φ hslab
  refine ⟨Φ, Ψ, hΨ, hpar, hfar, fun o => preserves_of_eq_self_middle Ψ fun a ha => ?_⟩
  have hclosed : IsClosed (ι '' C) := Manifold.isClosed_image_of_isLocalDiffeomorphAt hι hC hCW
  have hnot : ((a.1 : ℝ), a.2) ∉ ι '' C := by
    rintro ⟨z, hz, hzx⟩
    have h1 : t₀ + σ * z.1 = 1 / 2 := (congrArg Prod.fst hzx :).trans ha
    have h2 := (hCO hz).1
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [h2.1, h2.2]
  filter_upwards [((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd).continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hnot)] with b hb
  have hb' : Φ ((b.1 : ℝ), b.2) = ((b.1 : ℝ), b.2) := hfar _ hb
  obtain ⟨e1, e2⟩ := hΨ b
  rw [hb'] at e1 e2
  exact Prod.ext (Subtype.ext e1) e2

end DefectTQFT
