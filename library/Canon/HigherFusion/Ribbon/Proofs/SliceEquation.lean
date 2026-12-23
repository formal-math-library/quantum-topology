/-
Equations and straightenings of a family of curves in the slices.
-/
import Canon.HigherFusion.Ribbon.Tube
import Canon.Lemmas.HigherFusion.Ribbon.EquationOfVanishing
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Families of curves in the slices

Near a point of a family of curves in the boxes of a cell the family is the zero set of two
functions that are submersive in the slice through the point.  Completed by a linear function they
straighten the family: points can be moved to neighbouring parameters keeping their straightened
coordinates, and projected to the family in their own slice.

## Main definitions

* `HigherFusion.Ribbon.spaceCoord x`: the coordinates of a point of space over the simplex.
* `HigherFusion.Ribbon.coordDeriv G x`: the derivative in the slice of a function of coordinates.

## Main results

* `HigherFusion.Ribbon.exists_sliceEquation`
* `HigherFusion.Ribbon.exists_straightening`
-/

open scoped ContDiff Topology

open HigherBord Set Filter

noncomputable section

namespace HigherFusion.Ribbon

variable {J : Cell} {M : Set (SpacePoint J.dim)} {x : SpacePoint J.dim}

/-- The coordinates in the ambient space of a point of space over the extended simplex. -/
abbrev spaceCoord {l : ℕ} (x : SpacePoint l) : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) :=
  (x.1, x.2.1)

/-- The coordinates are continuous. -/
theorem continuous_spaceCoord (l : ℕ) : Continuous (spaceCoord (l := l)) :=
  continuous_fst.prodMk (continuous_subtype_val.comp' continuous_snd)

/-- The derivative in the slice through a point of a pair of functions of the coordinates. -/
def coordDeriv {l : ℕ} (G : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 2 → ℝ) (x : SpacePoint l) :
    (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  (fderiv ℝ G (spaceCoord x)).comp (ContinuousLinearMap.inl ℝ _ _)

/-- The point of the ambient space of the families of curves over given coordinates. -/
def ambientCoord (l : ℕ) : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] Ambient 0 3 l :=
  (0 : _ →L[ℝ] Fin 0 → ℝ).prod (ContinuousLinearMap.id ℝ _)

/-- A point of space lies in a set if and only if its ambient coordinates lie in the image of the
set. -/
theorem ambientCoord_mem {y : SpacePoint J.dim} :
    ambientCoord J.dim (spaceCoord y) ∈ Total.toAmbient '' {t : Total 0 3 J.dim | t.2 ∈ M} ↔
      y ∈ M := by
  refine ⟨?_, fun h => ⟨(0, y), h, rfl⟩⟩
  rintro ⟨t, ht, he⟩
  have h1 : t.2.1 = y.1 := congrArg (fun e : Ambient 0 3 J.dim => e.2.1) he
  have h2 : t.2.2.1 = y.2.1 := congrArg (fun e : Ambient 0 3 J.dim => e.2.2) he
  exact (Prod.ext h1 (Subtype.ext h2) : t.2 = y) ▸ ht

/-- Two smooth functions that vanish on a family of curves near one of its points and are
submersive in the slice there cut the family out near the point. -/
theorem eventually_mem_iff (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hx : x ∈ M)
    {G : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) → Fin 2 → ℝ} (hG : ContDiff ℝ ∞ G)
    (hsurj : Function.Surjective (coordDeriv G x))
    (h0 : ∀ᶠ y in 𝓝 x, y ∈ M → G (spaceCoord y) = 0) :
    ∀ᶠ y in 𝓝 x, (y ∈ M ↔ G (spaceCoord y) = 0) := by
  let t : Total 0 3 J.dim := (0, x)
  obtain ⟨hxM, c, F, hc, hF, -, -⟩ := hM.submersion t hx
  obtain rfl : c = 3 := by rw [finrank_ambient] at hc; omega
  let proj3 : Ambient 0 3 J.dim →L[ℝ] ℝ := ∑ i, (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _))
  let H : Ambient 0 3 J.dim → Fin 3 → ℝ := fun e => ![G e.2 0, G e.2 1, proj3 e - 1]
  have hH : ContDiff ℝ ∞ H := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp (hG.comp contDiff_snd)
    · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (hG.comp contDiff_snd)
    · exact proj3.contDiff.sub contDiff_const
  have hdH : ∀ e, fderiv ℝ H t.toAmbient e =
      ![fderiv ℝ G (spaceCoord x) e.2 0, fderiv ℝ G (spaceCoord x) e.2 1, proj3 e] := fun e => by
    let R := fun i : Fin 2 => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      ((fderiv ℝ G (spaceCoord x)).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _))
    have hd : HasFDerivAt H (ContinuousLinearMap.pi ![R 0, R 1, proj3]) t.toAmbient := by
      refine hasFDerivAt_pi'.2 fun i => ?_
      have h := fun i : Fin 2 => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
        i).hasFDerivAt.comp t.toAmbient
          ((show HasFDerivAt G (fderiv ℝ G (spaceCoord x)) t.toAmbient.2 from
            (hG.differentiable (by simp) _).hasFDerivAt).comp t.toAmbient hasFDerivAt_snd))
      fin_cases i
      · exact (h 0 :)
      · exact (h 1 :)
      · exact (proj3.hasFDerivAt.sub_const (1 : ℝ) :)
    rw [hd.fderiv]
    funext i
    fin_cases i <;> simp [R]
  have hH' : IsLocalEquation (Total.toAmbient '' {t : Total 0 3 J.dim | t.2 ∈ M}) t.toAmbient H :=
      by
    refine hF.of_eventually_eq_zero hxM hH (fun a => ?_) ?_
    · let w : Fin (J.dim + 1) → ℝ := Pi.single 0 (a 2)
      obtain ⟨v, hv⟩ := hsurj (![a 0, a 1] - fderiv ℝ G (spaceCoord x) (0, w))
      have hadd : fderiv ℝ G (spaceCoord x) (v, w) = ![a 0, a 1] := by
        rw [← Prod.fst_add_snd (v, w), map_add]
        exact eq_sub_iff_add_eq.1 hv
      refine ⟨(0, v, w), ?_⟩
      rw [hdH]
      funext i
      fin_cases i <;> simp [hadd, proj3, w]
    · have hc' : ContinuousAt (fun e : Ambient 0 3 J.dim => spaceRetract e.2) t.toAmbient :=
        ((continuous_spaceRetract _).comp continuous_snd).continuousAt
      have hx' : spaceRetract t.toAmbient.2 = x := Prod.ext rfl (retractToSimplex_val x.2)
      filter_upwards [hc'.eventually (hx'.symm ▸ h0)] with e he hemem
      obtain ⟨t', ht', rfl⟩ := hemem
      have hr : spaceRetract t'.toAmbient.2 = t'.2 := Prod.ext rfl (retractToSimplex_val t'.2.2)
      rw [hr] at he
      have hG0 : G t'.toAmbient.2 = 0 := he ht'
      funext i
      fin_cases i
      · simp [H, hG0]
      · simp [H, hG0]
      · simp [H, proj3, Total.toAmbient, ExtSimplex.sum_eq_one t'.2.2]
  obtain ⟨-, -, U, hU, hxU, hMU⟩ := hH'
  filter_upwards [((hU.preimage ((ambientCoord _).continuous.comp
    (continuous_spaceCoord J.dim))).mem_nhds (show x ∈ _ ⁻¹' U from hxU))] with y hy
  rw [← ambientCoord_mem]
  constructor
  · intro h
    have h' : H (ambientCoord _ (spaceCoord y)) = 0 :=
      (hMU ▸ (⟨h, hy⟩ : _ ∈ _ ∩ U) : _ ∈ H ⁻¹' {0} ∩ U).1
    funext i
    fin_cases i
    · simpa [H, ambientCoord] using congrFun h' 0
    · simpa [H, ambientCoord] using congrFun h' 1
  · intro h
    refine (hMU.symm ▸ (⟨?_, hy⟩ : _ ∈ H ⁻¹' {0} ∩ U) : _ ∈ _ ∩ U).1
    funext i
    fin_cases i
    · simpa [H, ambientCoord] using congrFun h 0
    · simpa [H, ambientCoord] using congrFun h 1
    · simp [H, proj3, ambientCoord, ExtSimplex.sum_eq_one y.2]

/-- Near a point of a family of curves the family is the zero set of two functions, submersive in
the slice through the point. -/
theorem exists_sliceEquation (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hx : x ∈ M) :
    ∃ G : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) → Fin 2 → ℝ, ContDiff ℝ ∞ G ∧
      Function.Surjective (coordDeriv G x) ∧
      ∀ᶠ y in 𝓝 x, (y ∈ M ↔ G (spaceCoord y) = 0) := by
  let t : Total 0 3 J.dim := (0, x)
  obtain ⟨hxM, c, F, hc, hF, hmaps, honto⟩ := hM.submersion t hx
  obtain rfl : c = 3 := by rw [finrank_ambient] at hc; omega
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    (((fderiv ℝ F t.toAmbient).comp (ambientCoord J.dim)).comp
      (ContinuousLinearMap.inl ℝ _ _) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
  let u : Fin 3 → ℝ := fderiv ℝ F t.toAmbient (0, 0, Pi.single 0 1)
  -- the derivative in the slice misses at most one direction
  have hspan : ⊤ ≤ LinearMap.range L ⊔ Submodule.span ℝ {u} := fun a _ => by
    obtain ⟨e, rfl⟩ := hF.2.1 a
    let s : ℝ := ∑ i, e.2.2 i
    obtain ⟨e', he', hp⟩ := honto (e.2.2 - Pi.single 0 s)
      ((mem_simplexDirection _).2 (by simp [s]))
    have hp' : e'.2.2 = e.2.2 - Pi.single 0 s := hp
    have he : fderiv ℝ F t.toAmbient e = L (e.2.1 - e'.2.1) + s • u := by
      have : e - e' = (0, e.2.1 - e'.2.1, (0 : Fin (J.dim + 1) → ℝ)) +
          s • ((0 : Fin 0 → ℝ), (0 : Fin 3 → ℝ), Pi.single (0 : Fin (J.dim + 1)) (1 : ℝ)) := by
        refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (by simp) ?_)
        simp [hp', ← Pi.single_smul]
      calc fderiv ℝ F t.toAmbient e = fderiv ℝ F t.toAmbient (e - e') := by simp [he']
        _ = _ := by rw [this, map_add, map_smul]; rfl
    rw [he]
    exact Submodule.add_mem_sup ⟨_, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
  have hrank : 2 ≤ Module.finrank ℝ (LinearMap.range L) := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range L)
      (Submodule.span ℝ {u})
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set (Fin 3 → ℝ))) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({u} : Set (Fin 3 → ℝ))
    rw [eq_top_iff.2 hspan, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hrank
  let ι : (Fin 2 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    (LinearMap.range L).subtype ∘ₗ Fintype.linearCombination ℝ f
  obtain ⟨q₀, hq₀⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2
    ((LinearMap.range L).injective_subtype.comp hf.fintypeLinearCombination_injective))
  let q : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ := q₀.toContinuousLinearMap
  let G : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) → Fin 2 → ℝ := fun v => q (F (ambientCoord _ v))
  have hG : ContDiff ℝ ∞ G := q.contDiff.comp (hF.1.comp (ambientCoord _).contDiff)
  have hslice : ∀ v, coordDeriv G x v = q (L v) := fun v => by
    have h := q.hasFDerivAt.comp (spaceCoord x) ((hF.1.differentiable (by simp) _).hasFDerivAt.comp
      (spaceCoord x) (ambientCoord J.dim).hasFDerivAt)
    simp only [coordDeriv, ContinuousLinearMap.comp_apply]
    rw [show fderiv ℝ G (spaceCoord x) = _ from h.fderiv]
    rfl
  have hGsurj : Function.Surjective (coordDeriv G x) := fun w => by
    obtain ⟨v, hv⟩ := (Fintype.linearCombination ℝ f w).2
    exact ⟨v, by rw [hslice, hv]; exact LinearMap.congr_fun hq₀ w⟩
  refine ⟨G, hG, hGsurj, eventually_mem_iff hM hx hG hGsurj ?_⟩
  obtain ⟨-, -, U, hU, hxU, hMU⟩ := hF
  filter_upwards [((hU.preimage ((ambientCoord _).continuous.comp
    (continuous_spaceCoord J.dim))).mem_nhds (show x ∈ _ ⁻¹' U from hxU))] with y hy hyM
  have h : F (ambientCoord _ (spaceCoord y)) = 0 :=
    (hMU ▸ (⟨ambientCoord_mem.2 hyM, hy⟩ : _ ∈ _ ∩ U) : _ ∈ F ⁻¹' {0} ∩ U).1
  simp [G, h]

/-- A straightening of a family of curves near one of its points: a point can be moved to a
parameter nearby and projected to the family in its slice.  Points of the family move in the
family, points at their own parameter stay, and the projection fixes the family. -/
theorem exists_straightening (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hx : x ∈ M) :
    ∃ (Ω : Set (((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) × (Fin (J.dim + 1) → ℝ)))
      (T : ((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) × (Fin (J.dim + 1) → ℝ) → Fin 3 → ℝ)
      (O : Set ((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)))
      (π : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) → Fin 3 → ℝ),
      IsOpen Ω ∧ (spaceCoord x, x.2.1) ∈ Ω ∧ ContDiffOn ℝ ∞ T Ω ∧
      IsOpen O ∧ spaceCoord x ∈ O ∧ ContDiffOn ℝ ∞ π O ∧
      (∀ y s, (spaceCoord y, s.1) ∈ Ω → y ∈ M → (T (spaceCoord y, s.1), s) ∈ M) ∧
      (∀ y : SpacePoint J.dim, (spaceCoord y, y.2.1) ∈ Ω → T (spaceCoord y, y.2.1) = y.1) ∧
      ∀ y, spaceCoord y ∈ O →
        (π (spaceCoord y), y.2) ∈ M ∧ (y ∈ M → π (spaceCoord y) = y.1) := by
  obtain ⟨G, hG, hGsurj, hMG⟩ := exists_sliceEquation hM hx
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hMG
  obtain ⟨N', hN', rfl⟩ : ∃ N' : Set ((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)),
      IsOpen N' ∧ spaceCoord ⁻¹' N' = N :=
    ⟨spaceRetract ⁻¹' N, hNo.preimage (continuous_spaceRetract _), by
      ext y
      simp [spaceRetract, retractToSimplex_val]⟩
  let L := coordDeriv G x
  let K := LinearMap.ker (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)
  have hK : Module.finrank ℝ K = Module.finrank ℝ ℝ := by
    have h := LinearMap.finrank_range_add_finrank_ker (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)
    rw [LinearMap.range_eq_top.2 hGsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    rw [Module.finrank_self]
    simp only [K]
    omega
  let κ : K ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ hK
  obtain ⟨p, hp⟩ := K.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype K)
  let P : (Fin 3 → ℝ) →L[ℝ] ℝ := (κ.toLinearMap ∘ₗ p).toContinuousLinearMap
  have hbij : ∀ (a : Fin 2 → ℝ) (b : ℝ), ∃! v, L v = a ∧ P v = b := fun a b => by
    obtain ⟨v₀, hv₀⟩ := hGsurj a
    have hPK : ∀ z : K, P z.1 = κ z := fun z =>
      congrArg κ (LinearMap.congr_fun hp z)
    have hLK : ∀ z : K, L z.1 = 0 := fun z => z.2
    refine ⟨v₀ + (κ.symm (b - P v₀)).1,
      ⟨by simp [map_add, hLK, hv₀, L], by simp [map_add, hPK]⟩, fun v hv => ?_⟩
    let z : K := ⟨v - v₀, by simp [K, hv.1, hv₀, L]⟩
    have hz : κ z = b - P v₀ := by
      rw [← hPK]
      simp [z, hv.2]
    rw [← hz, κ.symm_apply_apply]
    simp [z]
  let Y := ((Fin 2 → ℝ) × ℝ) × (Fin (J.dim + 1) → ℝ)
  let X := (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)
  let Θ : X → Y := fun v => ((G v, P v.1), v.2)
  have hΘ : ContDiff ℝ ∞ Θ :=
    (hG.prodMk (P.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hd : fderiv ℝ Θ (spaceCoord x) = ((fderiv ℝ G (spaceCoord x)).prod
      (P.comp (ContinuousLinearMap.fst ℝ _ _))).prod (ContinuousLinearMap.snd ℝ _ _) :=
    (((hG.differentiable (by simp) _).hasFDerivAt.prodMk
      (P.hasFDerivAt.comp (spaceCoord x) hasFDerivAt_fst)).prodMk hasFDerivAt_snd).fderiv
  have hinj : Function.Bijective (fderiv ℝ Θ (spaceCoord x)) := by
    have hadd : ∀ v w, fderiv ℝ G (spaceCoord x) (v, w) =
        L v + fderiv ℝ G (spaceCoord x) (0, w) := fun v w => by
      simp [L, coordDeriv, ← map_add]
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
    · rw [hd] at hv
      have h2 : v.2 = 0 := congrArg Prod.snd hv
      have h1 : fderiv ℝ G (spaceCoord x) v = 0 := congrArg (fun z : Y => z.1.1) hv
      have h3 : P v.1 = 0 := congrArg (fun z : Y => z.1.2) hv
      obtain ⟨v₁, v₂⟩ := v
      rw [hadd, show v₂ = 0 from h2, Prod.mk_zero_zero, map_zero, add_zero] at h1
      exact Prod.ext ((hbij 0 0).unique ⟨h1, h3⟩ ⟨map_zero _, map_zero _⟩) h2
    · obtain ⟨v, ⟨h1, h3⟩, -⟩ := hbij (w.1.1 - fderiv ℝ G (spaceCoord x) (0, w.2)) w.1.2
      refine ⟨(v, w.2), ?_⟩
      rw [hd]
      exact Prod.ext (Prod.ext ((hadd v w.2).trans (by rw [h1, sub_add_cancel])) h3) rfl
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ Θ (spaceCoord x))
    (LinearMap.ker_eq_bot.2 hinj.1) (LinearMap.range_eq_top.2 hinj.2)
  have hA : HasFDerivAt Θ (A : X →L[ℝ] Y) (spaceCoord x) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hΘ.differentiable (by simp) _).hasFDerivAt
  let e := hΘ.contDiffAt.toOpenPartialHomeomorph Θ hA (by simp)
  have hxe : spaceCoord x ∈ e.source :=
    hΘ.contDiffAt.mem_toOpenPartialHomeomorph_source hA (by simp)
  let good : Set X := e.source ∩
    fderiv ℝ Θ ⁻¹' range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y)
  have hgood : IsOpen good :=
    e.open_source.inter (ContinuousLinearEquiv.isOpen.preimage (hΘ.continuous_fderiv (by simp)))
  let D : Set Y := e.target ∩ e.symm ⁻¹' (good ∩ N')
  have hD : IsOpen D :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target (hgood.inter hN')
  have hsymm : ContDiffOn ℝ ∞ e.symm D := fun y hy => by
    obtain ⟨B, hB⟩ := hy.2.1.2
    refine (e.contDiffAt_symm hy.1 (f₀' := B) ?_ hΘ.contDiffAt).contDiffWithinAt
    rw [hB]
    exact (hΘ.differentiable (by simp) _).hasFDerivAt
  have hxD : Θ (spaceCoord x) ∈ D := by
    have hs : e.symm (Θ (spaceCoord x)) = spaceCoord x := e.left_inv hxe
    refine ⟨e.map_source hxe, ?_⟩
    show e.symm (Θ (spaceCoord x)) ∈ good ∩ N'
    rw [hs]
    exact ⟨⟨hxe, A, by rw [ContinuousLinearEquiv.coe_ofBijective]⟩, hxN⟩
  have key : ∀ a ∈ D, G (e.symm a) = a.1.1 ∧ P (e.symm a).1 = a.1.2 ∧ (e.symm a).2 = a.2 :=
    fun a ha => by
      have h : Θ (e.symm a) = a := e.right_inv ha.1
      exact ⟨congrArg (fun z : Y => z.1.1) h, congrArg (fun z : Y => z.1.2) h,
        congrArg (fun z : Y => z.2) h⟩
  have hmem : ∀ a ∈ D, a.1.1 = 0 → ∀ s : ExtSimplex J.dim, a.2 = s.1 →
      ((e.symm a).1, s) ∈ M := fun a ha h0 s hs => by
    have h2 : spaceCoord (((e.symm a).1, s) : SpacePoint J.dim) = e.symm a :=
      Prod.ext rfl (hs.symm.trans (key a ha).2.2.symm)
    exact (hN _ (show spaceCoord _ ∈ N' by rw [h2]; exact ha.2.2)).2
      (by rw [h2, (key a ha).1, h0])
  let Ω : Set (X × (Fin (J.dim + 1) → ℝ)) :=
    (fun z => (((G z.1, P z.1.1), z.2) : Y)) ⁻¹' D ∩ Prod.fst ⁻¹' (e.source ∩ N')
  have hcT : ContDiff ℝ ∞ fun z : X × (Fin (J.dim + 1) → ℝ) => (((G z.1, P z.1.1), z.2) : Y) :=
    ((hG.comp contDiff_fst).prodMk
      (P.contDiff.comp (contDiff_fst.comp contDiff_fst))).prodMk contDiff_snd
  have hcπ : ContDiff ℝ ∞ fun v : X => (((0, P v.1), v.2) : Y) :=
    (contDiff_const.prodMk (P.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  let O : Set X := (fun v => (((0, P v.1), v.2) : Y)) ⁻¹' D ∩ (e.source ∩ N')
  refine ⟨Ω, fun z => (e.symm ((G z.1, P z.1.1), z.2)).1, O,
    fun v => (e.symm ((0, P v.1), v.2)).1,
    (hD.preimage hcT.continuous).inter ((e.open_source.inter hN').preimage continuous_fst),
    ⟨hxD, hxe, hxN⟩,
    contDiff_fst.comp_contDiffOn (hsymm.comp hcT.contDiffOn fun z hz => hz.1),
    (hD.preimage hcπ.continuous).inter (e.open_source.inter hN'), ?_,
    contDiff_fst.comp_contDiffOn (hsymm.comp hcπ.contDiffOn fun z hz => hz.1),
    fun y s hy hyM => hmem _ hy.1 ((hN y hy.2.2).1 hyM) s rfl,
    fun y hy => congrArg Prod.fst (e.left_inv hy.2.1),
    fun y hy => ⟨hmem _ hy.1 rfl y.2 rfl, fun hyM => ?_⟩⟩
  · have h0 : G (spaceCoord x) = 0 := (hN x hxN).1 hx
    exact ⟨by simpa [Θ, h0] using hxD, hxe, hxN⟩
  · have h0 : G (spaceCoord y) = 0 := (hN y hy.2.2).1 hyM
    show (e.symm (((0 : Fin 2 → ℝ), P y.1), y.2.1)).1 = y.1
    rw [← h0]
    exact congrArg Prod.fst (e.left_inv hy.2.1)

end HigherFusion.Ribbon

end
