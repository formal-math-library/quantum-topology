import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reparametrisation of families of embedded bordisms

The pullback of a simplex `σ : HigherBord.PBordSimplex r n d k l` along a smooth map of extended
simplices is a simplex (`HigherBord.PBordSimplex.reparam`); the map is given by a smooth map of
the coordinate spaces `ℝ^(m+1) → ℝ^(l+1)` that preserves the sum of the coordinates.  This
extends the spatial structure maps, which are the pullbacks along affine maps.

The collar map `HigherBord.collarMap` sends the extended simplex into the standard simplex,
fixes the vertices and sends the points beyond a face into that face.  Pulling back along it
shows that every simplex has a version with the same vertices whose members all lie over the
standard simplex (`HigherBord.PBordSimplex.exists_collared`), and that every path has a version
with the same end points that is constant outside the standard simplex
(`HigherBord.PBordSimplex.exists_const_outside`).
-/

open scoped ContDiff Topology

namespace HigherBord

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Submersivity passes to the preimage under a smooth map `Φ` whose derivative at the point is
transverse to the set: the statement of `IsSubmersiveOnAt.preimage_linear` with the derivative
of `Φ` at `x'` in the place of the linear map. -/
theorem IsSubmersiveOnAt.preimage_contDiff {d d' : ℕ} {M : Set E} {Φ : E' → E}
    (hΦ : ContDiff ℝ ∞ Φ) {x' : E'}
    {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G']
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {p' : E' →ₗ[ℝ] G'} {T' : Submodule ℝ G'}
    (hd : d' + Module.finrank ℝ E = d + Module.finrank ℝ E')
    (h : IsSubmersiveOnAt d M p T (Φ x'))
    (h1 : ∀ K : Submodule ℝ E, (∀ w ∈ T, ∃ e ∈ K, p e = w) →
      ∀ y : E, ∃ e' : E', ∃ k ∈ K, y = fderiv ℝ Φ x' e' + k)
    (h2 : ∀ K : Submodule ℝ E, (∀ w ∈ T, ∃ e ∈ K, p e = w) →
      ∀ w' ∈ T', ∃ e' : E', fderiv ℝ Φ x' e' ∈ K ∧ p' e' = w')
    (h3 : ∀ e' : E', p (fderiv ℝ Φ x' e') ∈ T → p' e' ∈ T') :
    IsSubmersiveOnAt d' (Φ ⁻¹' M) p' T' x' := by
  obtain ⟨hxM, c, F, hc, ⟨hF, hs, U, hU, hxU, hMU⟩, hmaps, hT⟩ := h
  have hK : ∀ w ∈ T, ∃ e ∈ LinearMap.ker (fderiv ℝ F (Φ x') : E →ₗ[ℝ] Fin c → ℝ), p e = w := by
    intro w hw
    obtain ⟨e, he, hpe⟩ := hT w hw
    exact ⟨e, by simpa using he, hpe⟩
  have hdF : fderiv ℝ (F ∘ Φ) x' = (fderiv ℝ F (Φ x')).comp (fderiv ℝ Φ x') :=
    fderiv_comp x' (hF.differentiable (by simp) _) (hΦ.differentiable (by simp) _)
  refine ⟨hxM, c, F ∘ Φ, by omega,
    ⟨hF.comp hΦ, ?_, Φ ⁻¹' U, hU.preimage hΦ.continuous, hxU, ?_⟩,
    fun e' he' => h3 e' (hmaps _ (by rwa [hdF] at he')), ?_⟩
  · intro y
    obtain ⟨e, rfl⟩ := hs y
    obtain ⟨e', k, hk, rfl⟩ := h1 _ hK e
    refine ⟨e', ?_⟩
    have hk' : fderiv ℝ F (Φ x') k = 0 := by simpa using hk
    rw [hdF, map_add, hk', add_zero]
    rfl
  · ext z
    have := Set.ext_iff.mp hMU (Φ z)
    simpa using this
  · intro w' hw'
    obtain ⟨e', he', hpe'⟩ := h2 _ hK w' hw'
    refine ⟨e', ?_, hpe'⟩
    rw [hdF]
    simpa using he'

end General

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The map of extended simplices given by a map `P : ℝ^(m+1) → ℝ^(l+1)` that preserves the sum
of the coordinates. -/
def ExtSimplex.reparam (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ)
    (hP : ∀ x, ∑ j, P x j = ∑ i, x i) (s : ExtSimplex m) : ExtSimplex l :=
  ⟨P s.1, (hP s.1).trans s.2⟩

/-- The map of total spaces given by a sum-preserving map `P` of the simplex coordinates: the
identity on `ℝ^r × ℝ^d`. -/
def Total.reparam (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ)
    (hP : ∀ x, ∑ j, P x j = ∑ i, x i) (x : Total r d m) : Total r d l :=
  (x.1, x.2.1, ExtSimplex.reparam P hP x.2.2)

/-- The map of ambient spaces given by a map `P` of the simplex coordinates: the identity on
`ℝ^r × ℝ^d`. -/
def Ambient.reparam (r d : ℕ) (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ) (e : Ambient r d m) :
    Ambient r d l :=
  (e.1, e.2.1, P e.2.2)

variable {P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ}

/-- The map of ambient spaces given by a smooth map of the simplex coordinates is smooth. -/
theorem Ambient.contDiff_reparam (hPs : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (Ambient.reparam r d P) :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (hPs.comp (contDiff_snd.comp contDiff_snd)))

/-- The derivative of the map of ambient spaces given by a smooth map `P` of the simplex
coordinates: the identity on `ℝ^r × ℝ^d` and the derivative of `P`. -/
theorem Ambient.fderiv_reparam (hPs : ContDiff ℝ ∞ P) (e e' : Ambient r d m) :
    fderiv ℝ (Ambient.reparam r d P) e e' = (e'.1, e'.2.1, fderiv ℝ P e.2.2 e'.2.2) := by
  have hP' : HasFDerivAt P (fderiv ℝ P e.2.2) e.2.2 :=
    (hPs.differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Ambient r d m => P y.2.2)
      ((fderiv ℝ P e.2.2).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _))) e :=
    hP'.comp e (hasFDerivAt_snd.comp e hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun y : Ambient r d m => y.2.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) e :=
    hasFDerivAt_fst.comp e hasFDerivAt_snd
  have h : HasFDerivAt (Ambient.reparam r d P) _ e := hasFDerivAt_fst.prodMk (h2.prodMk h3)
  rw [h.fderiv]
  rfl

/-- The derivative of a sum-preserving map preserves the sum of the coordinates. -/
theorem sum_fderiv_of_sum_eq (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i)
    (x u : Fin (m + 1) → ℝ) : ∑ j, fderiv ℝ P x u j = ∑ i, u i := by
  let Sl : (Fin (l + 1) → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj j
  let Sm : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
  have h1 : HasFDerivAt (fun y => Sl (P y)) (Sl.comp (fderiv ℝ P x)) x :=
    Sl.hasFDerivAt.comp x (hPs.differentiable (by simp) _).hasFDerivAt
  have h2 : (fun y => Sl (P y)) = Sm := by
    funext y
    simpa [Sl, Sm] using hP y
  rw [h2] at h1
  have h3 := congrArg (fun L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => L u) (h1.unique Sm.hasFDerivAt)
  simpa [Sl, Sm] using h3

/-- The inclusion into the ambient space intertwines the maps given by `P`. -/
theorem Total.toAmbient_reparam (hP : ∀ x, ∑ j, P x j = ∑ i, x i) (x : Total r d m) :
    (Total.reparam P hP x).toAmbient = Ambient.reparam r d P x.toAmbient := rfl

/-- The map of total spaces given by a continuous sum-preserving map is continuous. -/
theorem Total.continuous_reparam (hPc : Continuous P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) :
    Continuous (Total.reparam (r := r) (d := d) P hP) :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (Continuous.subtype_mk (hPc.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))) _))

/-- The preimage, under the map of ambient spaces given by `P`, of the image of a set of the
total space is the image of its preimage under the map of total spaces. -/
theorem Ambient.reparam_preimage_image (hP : ∀ x, ∑ j, P x j = ∑ i, x i)
    (M : Set (Total r d l)) :
    Ambient.reparam r d P ⁻¹' (Total.toAmbient '' M) =
      Total.toAmbient '' (Total.reparam P hP ⁻¹' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hPe : P e.2.2 = x.2.2.1 := (congrArg (fun y : Ambient r d l => y.2.2) hxe).symm
    have hsum : ∑ i, e.2.2 i = 1 := by
      rw [← hP, hPe]
      exact x.2.2.2
    refine ⟨(e.1, e.2.1, ⟨e.2.2, hsum⟩), ?_, rfl⟩
    have : Total.reparam P hP (e.1, e.2.1, ⟨e.2.2, hsum⟩) = x := by
      apply Total.toAmbient_injective
      rw [Total.toAmbient_reparam]
      exact hxe.symm
    simpa [Set.mem_preimage, this] using hx
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Total.reparam P hP x, hx, rfl⟩

/-- Restriction of a family of intervals along the map of extended simplices given by a smooth
sum-preserving map `P`. -/
def IntSimplex.reparam {k : ℕ} (I : IntSimplex k l) (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ)
    (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) : IntSimplex k m where
  a j s := I.a j (ExtSimplex.reparam P hP s)
  b j s := I.b j (ExtSimplex.reparam P hP s)
  smooth_a j := by
    obtain ⟨G, hG, hGg⟩ := I.smooth_a j
    exact ⟨G ∘ P, hG.comp hPs, fun s => hGg (ExtSimplex.reparam P hP s)⟩
  smooth_b j := by
    obtain ⟨G, hG, hGg⟩ := I.smooth_b j
    exact ⟨G ∘ P, hG.comp hPs, fun s => hGg (ExtSimplex.reparam P hP s)⟩
  lt j s := I.lt j _
  a_mono i j h s := I.a_mono i j h _
  b_mono i j h s := I.b_mono i j h _


/-- The pullback of a simplex of embedded bordisms along the map of extended simplices given by
a smooth sum-preserving map `P` of the simplex coordinates: the intervals and the member of the
family at `P s` are placed over `s`. -/
def PBordSimplex.reparam (σ : PBordSimplex r n d k l) (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ)
    (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) : PBordSimplex r n d k m where
  I i := (σ.I i).reparam P hPs hP
  M := Total.reparam P hP ⁻¹' σ.M
  subset_box x hx := σ.subset_box _ hx
  isBounded := by
    refine σ.isBounded.subset ?_
    rintro v ⟨x, hx, rfl⟩
    exact ⟨Total.reparam P hP x, hx, rfl⟩
  isClosed x hx hbox :=
    σ.isClosed _ ((Total.continuous_reparam hPs.continuous hP).closure_preimage_subset _ hx) hbox
  proper K hK hKc := by
    set φ : (Fin d → ℝ) × ExtSimplex m → (Fin d → ℝ) × ExtSimplex l :=
      fun q => (q.1, ExtSimplex.reparam P hP q.2) with hφ
    have hφc : Continuous φ :=
      continuous_fst.prodMk (Continuous.subtype_mk (hPs.continuous.comp
        (continuous_subtype_val.comp continuous_snd)) _)
    have hK2 : φ '' K ⊆ boxFamily σ.I := by
      rintro _ ⟨q, hq, rfl⟩
      exact hK hq
    have hC : IsCompact (σ.M ∩ Prod.snd ⁻¹' (φ '' K)) := σ.proper _ hK2 (hKc.image hφc)
    have hsub : Total.reparam P hP ⁻¹' σ.M ∩ Prod.snd ⁻¹' K ⊆
        (Prod.fst '' (σ.M ∩ Prod.snd ⁻¹' (φ '' K))) ×ˢ K := by
      rintro x ⟨hxM, hxK⟩
      exact ⟨⟨Total.reparam P hP x, ⟨hxM, ⟨x.2, hxK, rfl⟩⟩, rfl⟩, hxK⟩
    have hclosed : IsClosed (Total.reparam P hP ⁻¹' σ.M ∩ Prod.snd ⁻¹' K) := by
      have h1 : Total.reparam P hP ⁻¹' σ.M ∩ Prod.snd ⁻¹' K =
          Total.reparam P hP ⁻¹' (σ.M ∩ Prod.snd ⁻¹' (φ '' K)) ∩ Prod.snd ⁻¹' K := by
        ext x
        constructor
        · rintro ⟨hxM, hxK⟩
          exact ⟨⟨hxM, ⟨x.2, hxK, rfl⟩⟩, hxK⟩
        · rintro ⟨⟨hxM, -⟩, hxK⟩
          exact ⟨hxM, hxK⟩
      rw [h1]
      exact (hC.isClosed.preimage (Total.continuous_reparam hPs.continuous hP)).inter
        (hKc.isClosed.preimage continuous_snd)
    exact ((hC.image continuous_fst).prod hKc).of_isClosed_subset hclosed hsub
  submersion x hx := by
    rw [← Ambient.reparam_preimage_image]
    have h := σ.submersion _ hx
    rw [Total.toAmbient_reparam] at h
    refine h.preimage_contDiff (Ambient.contDiff_reparam hPs) ?_ ?_ ?_ fun e he => by
      rw [Ambient.fderiv_reparam hPs] at he
      simpa [simplexProj, mem_simplexDirection, sum_fderiv_of_sum_eq hPs hP] using he
    · rw [finrank_ambient, finrank_ambient]; omega
    · intro K hK y
      set c : ℝ := ∑ i, y.2.2 i with hc
      have hw : y.2.2 - fderiv ℝ P x.toAmbient.2.2 (Pi.single 0 c) ∈ simplexDirection l := by
        rw [mem_simplexDirection]
        simp [Finset.sum_sub_distrib, sum_fderiv_of_sum_eq hPs hP, hc]
      obtain ⟨e, heK, he⟩ := hK _ hw
      refine ⟨(y.1 - e.1, y.2.1 - e.2.1, Pi.single 0 c), e, heK, ?_⟩
      rw [Ambient.fderiv_reparam hPs]
      change simplexProj r d l e = _ at he
      simp only [simplexProj, LinearMap.coe_mk, AddHom.coe_mk] at he
      ext : 1
      · simp
      · ext : 1
        · simp
        · simp [he]
    · intro K hK w' hw'
      have hw : fderiv ℝ P x.toAmbient.2.2 w' ∈ simplexDirection l := by
        rw [mem_simplexDirection] at hw' ⊢
        rw [sum_fderiv_of_sum_eq hPs hP, hw']
      obtain ⟨e, heK, he⟩ := hK _ hw
      refine ⟨(e.1, e.2.1, w'), ?_, rfl⟩
      have : fderiv ℝ (Ambient.reparam r d P) x.toAmbient (e.1, e.2.1, w') = e := by
        rw [Ambient.fderiv_reparam hPs]
        change simplexProj r d l e = _ at he
        simp only [simplexProj, LinearMap.coe_mk, AddHom.coe_mk] at he
        simp [← he]
      rw [this]
      exact heK
  cut_submersive i j x hx h1 h2 := by
    rw [← Ambient.reparam_preimage_image]
    have h := σ.cut_submersive i j _ hx h1 h2
    rw [Total.toAmbient_reparam] at h
    refine h.preimage_contDiff (Ambient.contDiff_reparam hPs) ?_ ?_ ?_ fun e he => by
      rw [Ambient.fderiv_reparam hPs] at he
      simpa [cutProj, Submodule.mem_prod, mem_simplexDirection,
        sum_fderiv_of_sum_eq hPs hP] using he
    · rw [finrank_ambient, finrank_ambient]; omega
    · intro K hK y
      set c : ℝ := ∑ i, y.2.2 i with hc
      have hw : y.2.2 - fderiv ℝ P x.toAmbient.2.2 (Pi.single 0 c) ∈ simplexDirection l := by
        rw [mem_simplexDirection]
        simp [Finset.sum_sub_distrib, sum_fderiv_of_sum_eq hPs hP, hc]
      obtain ⟨e, heK, he⟩ := hK (0, y.2.2 - fderiv ℝ P x.toAmbient.2.2 (Pi.single 0 c))
        ⟨Submodule.mem_top, hw⟩
      have he2 : e.2.2 = y.2.2 - fderiv ℝ P x.toAmbient.2.2 (Pi.single 0 c) :=
        congrArg Prod.snd he
      refine ⟨(y.1 - e.1, y.2.1 - e.2.1, Pi.single 0 c), e, heK, ?_⟩
      rw [Ambient.fderiv_reparam hPs]
      ext : 1
      · simp
      · ext : 1
        · simp
        · simp [he2]
    · rintro K hK ⟨u, h'⟩ ⟨-, hh'⟩
      have hw : fderiv ℝ P x.toAmbient.2.2 h' ∈ simplexDirection l := by
        have hh'' : h' ∈ simplexDirection m := hh'
        rw [mem_simplexDirection] at hh'' ⊢
        rw [sum_fderiv_of_sum_eq hPs hP, hh'']
      obtain ⟨e, heK, he⟩ := hK (u, fderiv ℝ P x.toAmbient.2.2 h') ⟨Submodule.mem_top, hw⟩
      have he1 : (fun j : {j : Fin d // i ≤ j} => e.2.1 j.1) = u := congrArg Prod.fst he
      have he2 : e.2.2 = fderiv ℝ P x.toAmbient.2.2 h' := congrArg Prod.snd he
      refine ⟨(e.1, e.2.1, h'), ?_, ?_⟩
      · have : fderiv ℝ (Ambient.reparam r d P) x.toAmbient (e.1, e.2.1, h') = e := by
          rw [Ambient.fderiv_reparam hPs]
          simp [← he2]
        rw [this]
        exact heK
      · change ((fun j : {j : Fin d // i ≤ j} => e.2.1 j.1), h') = (u, h')
        rw [he1]


/-! ### Simplices pulled back from the standard simplex -/

/-- The denominator of the collar map: the sum of the smooth steps `ε(x_j)` of the coordinates
plus `(1 - Σ x_j)^2`.  On the extended simplex it is the sum of the steps. -/
noncomputable def collarDenom (x : Fin (l + 1) → ℝ) : ℝ :=
  ∑ j, Real.smoothTransition (x j) + (1 - ∑ j, x j) ^ 2

/-- The denominator of the collar map is positive. -/
theorem collarDenom_pos (x : Fin (l + 1) → ℝ) : 0 < collarDenom x := by
  unfold collarDenom
  have h1 : 0 ≤ ∑ j, Real.smoothTransition (x j) :=
    Finset.sum_nonneg fun j _ => Real.smoothTransition.nonneg _
  by_cases h : ∃ j, 0 < x j
  · obtain ⟨j, hj⟩ := h
    have h2 : 0 < ∑ j, Real.smoothTransition (x j) :=
      Finset.sum_pos' (fun j _ => Real.smoothTransition.nonneg _)
        ⟨j, Finset.mem_univ _, Real.smoothTransition.pos_of_pos hj⟩
    positivity
  · have h2 : ∑ j, x j ≤ 0 :=
      Finset.sum_nonpos fun j _ => not_lt.mp fun hj => h ⟨j, hj⟩
    have h3 : 0 < (1 - ∑ j, x j) ^ 2 := by
      have : 0 < 1 - ∑ j, x j := by linarith
      positivity
    linarith

/-- The collar map of the coordinates of the extended simplex.  On the extended simplex its
`i`-th coordinate is `ε(x_i) / Σ_j ε(x_j)`, for the smooth step `ε`, which vanishes on `(-∞, 0]`
and is `1` on `[1, ∞)`; the other terms make it smooth on `ℝ^(l+1)` and sum-preserving. -/
noncomputable def collarMap (x : Fin (l + 1) → ℝ) : Fin (l + 1) → ℝ := fun i =>
  ((∑ j, x j) * Real.smoothTransition (x i) +
    (∑ j, x j) * (1 - ∑ j, x j) ^ 2 / (l + 1)) / collarDenom x

/-- The collar map is smooth. -/
theorem contDiff_collarMap : ContDiff ℝ ∞ (collarMap (l := l)) := by
  have hS : ContDiff ℝ ∞ fun x : Fin (l + 1) → ℝ => ∑ j, x j :=
    ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j
  have hφ : ∀ i : Fin (l + 1), ContDiff ℝ ∞ fun x : Fin (l + 1) → ℝ =>
      Real.smoothTransition (x i) := fun i =>
    Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ i)
  have hQ : ContDiff ℝ ∞ (collarDenom (l := l)) :=
    (ContDiff.sum fun j _ => hφ j).add ((contDiff_const.sub hS).pow 2)
  rw [contDiff_pi]
  intro i
  exact ((hS.mul (hφ i)).add ((hS.mul ((contDiff_const.sub hS).pow 2)).div_const _)).div hQ
    fun x => (collarDenom_pos x).ne'

/-- The collar map preserves the sum of the coordinates. -/
theorem sum_collarMap (x : Fin (l + 1) → ℝ) : ∑ j, collarMap x j = ∑ i, x i := by
  have hQ := (collarDenom_pos x).ne'
  have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
  unfold collarMap
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_iff hQ]
  unfold collarDenom
  push_cast
  field_simp

/-- On the extended simplex the `i`-th coordinate of the collar map is `ε(s_i) / Σ_j ε(s_j)`. -/
theorem ExtSimplex.reparam_collarMap_apply (s : ExtSimplex l) (i : Fin (l + 1)) :
    (ExtSimplex.reparam collarMap sum_collarMap s).1 i =
      Real.smoothTransition (s.1 i) / ∑ j, Real.smoothTransition (s.1 j) := by
  change collarMap s.1 i = _
  unfold collarMap collarDenom
  rw [s.2]
  simp

/-- The collar map sends the extended simplex into the standard simplex. -/
theorem ExtSimplex.reparam_collarMap_nonneg (s : ExtSimplex l) (i : Fin (l + 1)) :
    0 ≤ (ExtSimplex.reparam collarMap sum_collarMap s).1 i := by
  rw [ExtSimplex.reparam_collarMap_apply]
  exact div_nonneg (Real.smoothTransition.nonneg _)
    (Finset.sum_nonneg fun j _ => Real.smoothTransition.nonneg _)

/-- The collar map sends the points with `s_i ≤ 0` into the `i`-th face. -/
theorem ExtSimplex.reparam_collarMap_of_nonpos (s : ExtSimplex l) (i : Fin (l + 1))
    (h : s.1 i ≤ 0) : (ExtSimplex.reparam collarMap sum_collarMap s).1 i = 0 := by
  rw [ExtSimplex.reparam_collarMap_apply, Real.smoothTransition.zero_of_nonpos h, zero_div]

/-- The collar map fixes the vertices. -/
theorem ExtSimplex.reparam_collarMap_vertex (v : Fin (l + 1)) :
    ExtSimplex.reparam collarMap sum_collarMap (ExtSimplex.vertex v) = ExtSimplex.vertex v := by
  apply Subtype.ext
  funext i
  rw [ExtSimplex.reparam_collarMap_apply]
  have hsum : ∑ j, Real.smoothTransition ((ExtSimplex.vertex v : ExtSimplex l).1 j) = 1 := by
    rw [Finset.sum_eq_single v]
    · simp [ExtSimplex.vertex, Real.smoothTransition.one]
    · intro j _ hj
      simp [ExtSimplex.vertex, Pi.single_eq_of_ne hj, Real.smoothTransition.zero]
    · intro h
      exact absurd (Finset.mem_univ v) h
  rw [hsum, div_one]
  by_cases hi : i = v
  · subst hi
    simp [ExtSimplex.vertex, Real.smoothTransition.one]
  · simp [ExtSimplex.vertex, Pi.single_eq_of_ne hi, Real.smoothTransition.zero]

/-- Every simplex of embedded bordisms can be pulled back from the standard simplex: for an
`l`-simplex `σ` there are an `l`-simplex `τ` and a map `ρ` of the extended simplex into the
standard simplex, which fixes the vertices and sends the points with `s_i ≤ 0` into the `i`-th
face, such that the intervals and the member of `τ` over `s` are those of `σ` over `ρ s`. -/
theorem PBordSimplex.exists_collared (σ : PBordSimplex r n d k l) :
    ∃ (τ : PBordSimplex r n d k l) (ρ : ExtSimplex l → ExtSimplex l),
      (∀ s i, 0 ≤ (ρ s).1 i) ∧ (∀ s i, s.1 i ≤ 0 → (ρ s).1 i = 0) ∧
      (∀ v, ρ (ExtSimplex.vertex v) = ExtSimplex.vertex v) ∧
      (∀ i j s, (τ.I i).a j s = (σ.I i).a j (ρ s) ∧ (τ.I i).b j s = (σ.I i).b j (ρ s)) ∧
      τ.M = {x | (x.1, x.2.1, ρ x.2.2) ∈ σ.M} :=
  ⟨σ.reparam collarMap contDiff_collarMap sum_collarMap,
    ExtSimplex.reparam collarMap sum_collarMap, ExtSimplex.reparam_collarMap_nonneg,
    ExtSimplex.reparam_collarMap_of_nonpos, ExtSimplex.reparam_collarMap_vertex,
    fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩

/-- Every path of embedded bordisms can be made constant outside the standard simplex: for a
`1`-simplex `σ` there is a `1`-simplex `τ` with the same intervals and the same member at each of
the two vertices, whose intervals and members are constant near every point of the extended
`1`-simplex outside the standard simplex. -/
theorem PBordSimplex.exists_const_outside (σ : PBordSimplex r n d k 1) :
    ∃ τ : PBordSimplex r n d k 1,
      (∀ s : ExtSimplex 1, (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
        (∀ i j, (τ.I i).a j s' = (τ.I i).a j s ∧ (τ.I i).b j s' = (τ.I i).b j s) ∧
        {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s') ∈ τ.M} = {y | (y.1, y.2, s) ∈ τ.M}) ∧
      ∀ v : Fin 2,
        (∀ i j, (τ.I i).a j (ExtSimplex.vertex v) = (σ.I i).a j (ExtSimplex.vertex v) ∧
          (τ.I i).b j (ExtSimplex.vertex v) = (σ.I i).b j (ExtSimplex.vertex v)) ∧
        {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.vertex v) ∈ τ.M} =
          {y | (y.1, y.2, ExtSimplex.vertex v) ∈ σ.M} := by
  obtain ⟨τ, ρ, -, hface, hvert, hI, hM⟩ := σ.exists_collared
  have hfib : ∀ s, {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s) ∈ τ.M} =
      {y | (y.1, y.2, ρ s) ∈ σ.M} := fun s => by rw [hM]; rfl
  -- a point of the extended `1`-simplex is determined by one coordinate
  have hdet : ∀ (s s' : ExtSimplex 1) (i : Fin 2), s.1 i = s'.1 i → s = s' := by
    intro s s' i h
    have h1 := s.2
    have h2 := s'.2
    rw [Fin.sum_univ_two] at h1 h2
    apply Subtype.ext
    funext j
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  refine ⟨τ, ?_, fun v => ⟨fun i j => ?_, ?_⟩⟩
  · rintro s ⟨i, hi⟩
    have hcont : Continuous fun s' : ExtSimplex 1 => s'.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hi] with s' hs'
    have hρ : ρ s' = ρ s :=
      hdet _ _ i ((hface s' i (le_of_lt hs')).trans (hface s i hi.le).symm)
    refine ⟨fun i' j => ?_, ?_⟩
    · rw [(hI i' j s').1, (hI i' j s').2, (hI i' j s).1, (hI i' j s).2, hρ]
      exact ⟨rfl, rfl⟩
    · rw [hfib, hfib, hρ]
  · rw [(hI i j _).1, (hI i j _).2, hvert]
    exact ⟨rfl, rfl⟩
  · rw [hfib, hvert]

end HigherBord
