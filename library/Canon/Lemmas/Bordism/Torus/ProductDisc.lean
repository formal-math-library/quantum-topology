import Canon.Lemmas.Bordism.Torus.ProductTorus
import Canon.Lemmas.Bordism.Torus.StructuredRestrict

/-!
# The cells of a disc inside a torus

For a product `Q` of spheres, functions `(c + σ |y|², t)` on `Q × ℝ^m × ℝ` and their extensions
`(c + σ h, t)` by the height `h` to `Q × T^m × ℝ` give cells in one path component as soon as the
part over the box has height below some `r < 1`.

## Main definitions

* `HigherBord.Torus.discFun`, `HigherBord.Torus.torusFun`: the two pairs of functions.

## Main results

* `HigherBord.Torus.fits_torusExtension`: cuts away from the critical values fit.
* `HigherBord.Torus.piZero_mk_cell_disc_eq`: the comparison of the cells.
-/

noncomputable section

open Bundle Set Function HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {ι : Type} [Fintype ι] {m : ℕ} {a : ι → ℕ}

/-- The affine image of the squared length of the disc coordinates, and the line coordinate. -/
def discFun (c σ : ℝ) (z : DiscSpace a m) : Fin (1 + 1) → ℝ :=
  ![c + σ * ∑ i, z.2.1 i ^ 2, z.2.2]

/-- The affine image of the height on the torus, and the line coordinate. -/
def torusFun (c σ : ℝ) (x : TorusSpace a m) : Fin (1 + 1) → ℝ :=
  ![c + σ * torusLevel x, x.2]

variable {c σ : ℝ}

/-- The functions on the disc are smooth. -/
theorem contDiff_discFun : ContDiff ℝ ∞ (discFun (a := a) (m := m) c σ) := by
  have h : ∀ i, ContDiff ℝ ∞ fun z : DiscSpace a m => z.2.1 i ^ 2 := fun i =>
    ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)).pow 2
  exact contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨contDiff_const.add (contDiff_const.mul (ContDiff.sum fun i _ => h i)),
      contDiff_snd.comp contDiff_snd⟩)

/-- The functions on the product with the torus are smooth. -/
theorem contDiff_torusFun : ContDiff ℝ ∞ (torusFun (a := a) (m := m) c σ) :=
  contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨contDiff_const.add (contDiff_const.mul contDiff_torusLevel), contDiff_snd⟩)

variable {x : TorusSpace a m}

omit [Fintype ι] in
/-- The height on the torus factor is not negative. -/
theorem torusLevel_nonneg (hx : x.1 ∈ sphereProd (withCircles a m)) : 0 ≤ torusLevel x :=
  show 0 ≤ ∑ i, (1 - (circlePart i x).1) from Finset.sum_nonneg fun i _ => by
    nlinarith [circlePart_mem hx i, sq_nonneg (circlePart i x).2,
        sq_nonneg ((circlePart i x).1 - 1)]

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n p q : ℕ}

/-- Cuts away from the critical values of the height fit the product with the torus. -/
theorem fits_torusExtension (N : StructuredSubset F E n (DiscSpace a m))
    (hN : N.carrier = sphereProd a ×ˢ univ) (hn : n = ∑ i, a i + m + 1) (hσ : σ ≠ 0)
    (I : Cuts p q) (hI : ∀ x : TorusSpace a m, x.1 ∈ sphereProd (withCircles a m) → ∀ j,
      I.left 0 j ≤ c + σ * torusLevel x → c + σ * torusLevel x ≤ I.right 0 j →
        0 < torusLevel x ∧ torusLevel x < 2) :
    (torusExtension N hN hn).Fits (torusFun c σ) I := by
  refine ⟨⟨sphereProd (withCircles a m) ×ˢ Icc (I.left 1 0) (I.right 1 (Fin.last _)),
    fun v hv => ⟨hv.1, mem_univ _⟩, (isCompact_sphereProd _).prod isCompact_Icc,
    fun v hv hv' => ⟨hv.1, (hv' 1).1.le, (hv' 1).2.le⟩⟩, fun i j v hv _ hlo hhi w => ?_⟩
  have hd0 : HasFDerivAt (fun x : TorusSpace a m => c + σ * torusLevel x)
      (σ • fderiv ℝ torusLevel v) v :=
    ((contDiff_torusLevel.differentiable (by simp) v).hasFDerivAt.const_mul σ).const_add c
  have hd : ∀ u, fderiv ℝ (torusFun c σ) v u = ![σ * fderiv ℝ torusLevel v u, u.2] := by
    intro u
    have h := hasFDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨(show HasFDerivAt (fun x => torusFun c σ x 0) _ v from hd0),
        (show HasFDerivAt (fun x : TorusSpace a m => torusFun c σ x 1)
          (ContinuousLinearMap.snd ℝ _ ℝ) v from hasFDerivAt_snd)⟩ :
        ∀ i : Fin (1 + 1), HasFDerivAt (fun x => torusFun c σ x i)
          ((![σ • fderiv ℝ torusLevel v, ContinuousLinearMap.snd ℝ _ ℝ] :
            Fin (1 + 1) → TorusSpace a m →L[ℝ] ℝ) i) v)
    rw [show fderiv ℝ (torusFun c σ) v = _ from h.fderiv]
    funext i
    fin_cases i <;> rfl
  have he : ((0 : (i : ι ⊕ Fin m) → Fin (withCircles a m i + 1) → ℝ), w 1) ∈
      tangentSpace (sphereProd (withCircles a m) ×ˢ (univ : Set ℝ)) v :=
    (mem_tangentSpace_sphereProd hv.1).2 fun k => Finset.sum_eq_zero fun _ _ => mul_zero _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | i, hi⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
  · obtain ⟨h0, h2⟩ := hI v hv.1 j hlo hhi
    obtain ⟨u, hu, hu2, hne⟩ := exists_tangent_torusLevel_ne hv.1 h0 h2
    let s := (w 0 - σ * fderiv ℝ torusLevel v (0, w 1)) / (σ * fderiv ℝ torusLevel v u)
    refine ⟨s • u + (0, w 1), Submodule.add_mem _ (Submodule.smul_mem _ _ hu) he,
      fun i' _ => ?_⟩
    rw [hd, map_add, map_smul]
    obtain rfl | rfl : i' = 0 ∨ i' = 1 := by
      rcases i' with ⟨_ | _ | i', hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · show σ * (s • fderiv ℝ torusLevel v u + fderiv ℝ torusLevel v (0, w 1)) = w 0
      simp only [s, smul_eq_mul]
      field_simp
      ring
    · show s • u.2 + w 1 = w 1
      rw [hu2, smul_zero, zero_add]
  · refine ⟨(0, w 1), he, fun i' hi' => ?_⟩
    obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
    rw [hd]
    rfl

/-- The structure on the product with the torus is read off after the trivialisation. -/
theorem total_torusExtension (N : StructuredSubset F E n (DiscSpace a m))
    (hN : N.carrier = sphereProd a ×ˢ univ) (hn : n = ∑ i, a i + m + 1)
    (v : (torusExtension N hN hn).carrier)
    (u : tangentSpace (torusExtension N hN hn).carrier (v : TorusSpace a m))
    (hv : torusProj (v : TorusSpace a m) ∈ N.carrier)
    (hu : torusSpeed (v : TorusSpace a m) u ∈ tangentSpace N.carrier (torusProj v)) :
    (torusExtension N hN hn).total v u = N.total ⟨_, hv⟩ ⟨_, hu⟩ :=
  rfl

/-- A restricted structure is read off on the vectors of the whole manifold. -/
theorem total_restrict_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : StructuredSubset F E n V) {O : Set V} (hO : IsOpen O) {w x : V}
    (hw : w ∈ (N.restrict O hO).carrier) (hw' : w ∈ N.carrier)
    (u : tangentSpace (N.restrict O hO).carrier w) (hx : x ∈ tangentSpace N.carrier w)
    (hu : (u : V) = x) : (N.restrict O hO).total ⟨w, hw⟩ u = N.total ⟨w, hw'⟩ ⟨x, hx⟩ :=
  StructuredSubset.total_restrict N hO (v := ⟨w, hw⟩) (u := u) (u' := ⟨x, hx⟩) hu.symm

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The cell of a disc is the cell inside the torus**, up to paths, if the part over the box
has height at most some `r < 1`. -/
theorem piZero_mk_cell_disc_eq (N : StructuredSubset F E n (DiscSpace a m))
    (hN : N.carrier = sphereProd a ×ˢ univ) (hn : n = ∑ i, a i + m + 1) {r : ℝ} (hr : r < 1)
    {I : Cuts p q} (hIr : ∀ y : Fin (1 + 1) → ℝ, I.InBox y → ∀ h, 0 ≤ h → y 0 = c + σ * h → h ≤ r)
    (h : N.Fits (discFun c σ) I) (h' : (torusExtension N hN hn).Fits (torusFun c σ) I) :
    SSet.π₀.mk ((torusExtension N hN hn).cell (torusFun c σ) contDiff_torusFun I h') =
      SSet.π₀.mk (N.cell (discFun c σ) contDiff_discFun I h) := by
  let sq : DiscSpace a m → ℝ := fun z => ∑ i, z.2.1 i ^ 2
  have hsq : Continuous sq := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).pow 2
  have hO : IsOpen {x : TorusSpace a m | torusLevel x < 1} :=
    isOpen_Iio.preimage contDiff_torusLevel.continuous
  have hO' : IsOpen {z : DiscSpace a m | sq z < 1} := isOpen_Iio.preimage hsq
  have hbT : ∀ x ∈ (torusExtension N hN hn).carrier, I.InBox (torusFun c σ x) →
      torusLevel x ≤ r := fun x hx hb => hIr _ hb _ (torusLevel_nonneg hx.1) rfl
  have hbD : ∀ z ∈ N.carrier, I.InBox (discFun c σ z) → sq z ≤ r := fun z _ hb =>
    hIr _ hb _ (Finset.sum_nonneg fun i _ => sq_nonneg _) rfl
  have hT : ((torusExtension N hN hn).restrict _ hO).Fits (torusFun c σ) I :=
    h'.restrict hO (K := {x | torusLevel x ≤ r})
      (isClosed_le contDiff_torusLevel.continuous continuous_const)
      (fun x hx => (show torusLevel x ≤ r from hx).trans_lt hr) hbT
  have hD : (N.restrict _ hO').Fits (discFun c σ) I :=
    h.restrict hO' (K := {z | sq z ≤ r}) (isClosed_le hsq continuous_const)
      (fun z hz => (show sq z ≤ r from hz).trans_lt hr) hbD
  rw [← StructuredSubset.cell_restrict _ contDiff_torusFun hO h' hT fun x hx hb =>
      (hbT x hx hb).trans_lt hr,
    ← N.cell_restrict contDiff_discFun hO' h hD fun z hz hb => (hbD z hz hb).trans_lt hr]
  refine StructuredSubset.piZero_mk_cell_eq_of_transport _ _ (g := torusProj) (h := torusLift)
    contDiff_torusProj contDiff_torusLift ?_ ?_ ?_ ?_ ?_ contDiff_torusFun contDiff_discFun ?_ hT
  · intro x hx
    refine ⟨hN ▸ ⟨torusProj_mem hx.1.1, mem_univ _⟩, ?_⟩
    show sq (torusProj x) < 1
    rw [show sq (torusProj x) = torusLevel x from sum_sq_torusProj hx.1.1 hx.2]
    exact hx.2
  · intro z hz
    have hz1 : z ∈ sphereProd a ×ˢ (univ : Set ((Fin m → ℝ) × ℝ)) := hN ▸ hz.1
    refine ⟨⟨torusLift_mem hz1.1 (le_of_lt hz.2), mem_univ _⟩, ?_⟩
    show torusLevel (torusLift z) < 1
    rw [torusLevel_torusLift]
    exact hz.2
  · exact fun x hx => torusLift_torusProj hx.1.1 hx.2
  · exact fun z hz => torusProj_torusLift (le_of_lt hz.2)
  · intro v u u' hu'
    have hu : (u : TorusSpace a m) ∈ tangentSpace (torusExtension N hN hn).carrier v :=
      (tangentSpace_inter_of_isOpen hO v.2.2 :
        tangentSpace ((torusExtension N hN hn).carrier ∩ _) (v : TorusSpace a m) = _) ▸ u.2
    have hsp : (u' : DiscSpace a m) = torusSpeed (v : TorusSpace a m) u :=
      hu'.trans (fderiv_torusProj v.2.1.1 v.2.2 hu)
    have hv : torusProj (v : TorusSpace a m) ∈ N.carrier := by
      rw [hN]; exact ⟨torusProj_mem v.2.1.1, mem_univ _⟩
    have hL : torusSpeed (v : TorusSpace a m) u ∈
        tangentSpace N.carrier (torusProj (v : TorusSpace a m)) := by
      rw [hN]; exact torusSpeed_mem v.2.1.1 hu
    let v₀ : (torusExtension N hN hn).carrier := ⟨(v : TorusSpace a m), v.2.1⟩
    let u₀ : tangentSpace (torusExtension N hN hn).carrier (v₀ : TorusSpace a m) :=
      ⟨(u : TorusSpace a m), hu⟩
    have e1 := total_torusExtension N hN hn v₀ u₀ hv hL
    have e2 := StructuredSubset.total_restrict (torusExtension N hN hn) hO (v := v) (u := u)
      (u' := u₀) rfl
    rw [e2]
    refine Eq.trans ?_ e1.symm
    exact total_restrict_eq N hO' _ hv u' hL hsp
  · intro x hx
    show discFun c σ (torusProj x) = torusFun c σ x
    simp only [discFun, torusFun, sum_sq_torusProj hx.1.1 hx.2]
    rfl

end HigherBord.Torus
