import Canon.Bridge.Proofs.Casson.Heegaard.Sign.Meeting
import Canon.Bridge.Proofs.Casson.Heegaard.Sign.Translate
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Loci
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.SurfaceMap

/-!
# The sign of a meeting of the loci of two handlebodies

At a meeting, the sign of the intersection in the locus of the surface, for orientations of the
handlebodies by free bases and of the surface by the symplectic form, is `(-1) ^ (g + 1)` times the
sign of the frame of tuples that defines the local sign.  The signs of the two handlebodies that
compare the orbit first with the orbit last cancel.

## Main results

* `Casson.HeegaardSign.intersectionSign_eq_sign_det`
* `Casson.HeegaardSign.intersectionSign_eq_of_hasLocalSign`
* `Casson.HeegaardSign.exists_hasLocalSign_of_transverse`
-/

noncomputable section

open Matrix Topology SU2Rep Casson.IsCassonOrientation
open Casson.HeegaardLift Casson.HeegaardLocus
open Canon.CassonHeegaard (SUTwoTuple IsIrreducibleTuple IsSplittingPair surfaceRepresentations
  restriction orbitMatrix differentialMatrix relatorDifferential intersectionFrame entries
  IsEquivariantIsotopy HasLocalSign suTwoUnit)
open scoped Manifold ContDiff

namespace Casson.HeegaardSign

/-- The conjugated orbit directions of a tuple are the values of the orbit cocycles. -/
theorem slotBlock_mul_orbitMatrix_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (u : SUTwoTuple κ)
    (k : κ) (t l : Fin 3) :
    (slotBlock u * orbitMatrix u) (k, t) l =
      su2CoordLin t (su2Basis l - (u k).1 * su2Basis l * (u k)⁻¹.1) := by
  have e : (slotBlock u * orbitMatrix u) (k, t) l =
      (slotBlock u *ᵥ fun r => orbitMatrix u r l) (k, t) := rfl
  rw [e, translate_mulVec]
  simp only [Canon.CassonHeegaard.orbitMatrix_apply]
  have hl : suTwoUnit l = su2Basis l := by
    rw [Canon.CassonHeegaard.suTwoUnit_eq_ofCoords, ofCoords_eq]
    fin_cases l <;> simp [su2Basis]
  have hb : su2Basis l ∈ su2 := by fin_cases l <;> exact su2Mat_mem _ _ _
  have hmem : star (u k).1 * su2Basis l * (u k).1 - su2Basis l ∈ su2 := by
    refine su2.sub_mem ?_ hb
    have h := conj_mem_su2 (u k)⁻¹ hb
    rwa [inv_inv, SU2Rep.coe_inv] at h
  simp only [toCoords_eq, hl]
  rw [su2Mat_su2CoordLin hmem]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, SU2Rep.coe_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Canon.CharacterVariety.self_mul_star_suTwo, Matrix.one_mul, Matrix.mul_assoc (su2Basis l),
    Canon.CharacterVariety.self_mul_star_suTwo, Matrix.mul_one]

variable {g : ℕ}

/-- A column of a framing outside the last block. -/
def framingColumn (j : Fin (3 * g - 3)) : Fin g × Fin 3 :=
  (⟨j / 3, by omega⟩, ⟨j % 3, by omega⟩)

/-- The list of slots with the last block moved to the front. -/
def blockShift (hg : 1 ≤ g) : Equiv.Perm (Fin g × Fin 3) :=
  let e : Fin 3 ⊕ Fin (3 * g - 3) ≃ Fin (g * 3) := finSumFinEquiv.trans (finCongr (by omega))
  let e' : Fin 3 ⊕ Fin (3 * g - 3) ≃ Fin (g * 3) :=
    (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (by omega)))
  (e.trans finProdFinEquiv.symm).symm.trans (e'.trans finProdFinEquiv.symm)

/-- The frame of an orbit first and a framing with the orbit last differ by the sign of the shift
of the last block, the same for all of them. -/
theorem freeFrameDet_eq_sign_mul_det (hg : 1 ≤ g) {Γ : Type*} [Group Γ] (c : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (A : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ)
    (f : Fin (3 * g - 3) → Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = orbitMatrix (fun k => ρ (c k)) r l)
    (hf : ∀ j, (fun p : Fin g × Fin 3 => su2CoordLin p.2 (f j (c p.1))) =
      slotBlock (fun k => ρ (c k)) *ᵥ fun r => A r (framingColumn j)) :
    freeFrameDet (by omega) c ρ f = (Equiv.Perm.sign (blockShift hg) : ℤ) * A.det := by
  let e : Fin 3 ⊕ Fin (3 * g - 3) ≃ Fin (g * 3) := finSumFinEquiv.trans (finCongr (by omega))
  let e' : Fin 3 ⊕ Fin (3 * g - 3) ≃ Fin (g * 3) :=
    (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (by omega)))
  let E := e.trans finProdFinEquiv.symm
  let S := e'.trans finProdFinEquiv.symm
  set u : SUTwoTuple (Fin g) := fun k => ρ (c k) with hu
  have hK : (Matrix.of fun r t : Fin 3 ⊕ Fin (3 * g - 3) =>
      cocycleCoord c (Sum.elim (orbitCocycle ρ) f r) (e t)) =
      Matrix.transpose
        (((slotBlock u * A).submatrix id (E.symm.trans S)).submatrix E E) := by
    ext r t
    simp only [of_apply, transpose_apply, submatrix_apply, id, Equiv.trans_apply,
      Equiv.symm_apply_apply, cocycleCoord_eq_su2CoordLin]
    obtain ⟨⟨k, s⟩, hks⟩ : ∃ q, q = E t := ⟨_, rfl⟩
    rw [show finProdFinEquiv.symm (e t) = E t from rfl, ← hks]
    rcases r with l | j
    · have hS : S (Sum.inl l) = (⟨g - 1, by omega⟩, l) := by
        show finProdFinEquiv.symm (e' (Sum.inl l)) = _
        refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
        simp [e', finProdFinEquiv]
        omega
      rw [hS, Matrix.mul_apply]
      simp only [hA _ l ⟨g - 1, by omega⟩ (by simp only; omega)]
      rw [← Matrix.mul_apply, slotBlock_mul_orbitMatrix_apply]
      rfl
    · have hS : S (Sum.inr j) = framingColumn j := by
        show finProdFinEquiv.symm (e' (Sum.inr j)) = _
        refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
        simp [e', finProdFinEquiv, framingColumn]
        omega
      rw [hS, Sum.elim_inr]
      exact congrFun (hf j) (k, s)
  rw [freeFrameDet_eq_det_sumElim]
  refine (congrArg Matrix.det hK).trans ?_
  rw [det_transpose, det_submatrix_equiv_self, det_permute', det_mul, det_slotBlock, one_mul]
  rfl

/-- The coordinates of crossed homomorphisms with the translated columns of two framings. -/
theorem of_slotCoords_eq_mul_frameTangents {Γ : Type*} {a b : Fin g → Γ}
    (hn : 6 * g - 6 + 6 = 6 * g) (hm : 3 * g - 3 + (3 * g - 3) = 6 * g - 6)
    {D E : Matrix (Slot g) (Fin g × Fin 3) ℝ} {A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
    {P : Matrix (Slot g) (Slot g) ℝ} {GA GB : Fin (3 * g - 3) → Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hGA : ∀ i, slotCoords a b (GA i) = P *ᵥ (D *ᵥ fun r => A r (framingColumn i)))
    (hGB : ∀ i, slotCoords a b (GB i) = P *ᵥ (E *ᵥ fun r => B r (framingColumn i))) :
    (Matrix.of fun p j => slotCoords a b
      ((Sum.elim GA GB ∘ (finSumFinEquiv.trans (finCongr hm)).symm) j) p) =
      P * frameTangents hn D E A B := by
  ext p j
  obtain ⟨s, rfl⟩ := (finSumFinEquiv.trans (finCongr hm)).surjective j
  rw [of_apply, Function.comp_apply, Equiv.symm_apply_apply, Matrix.mul_apply]
  rcases s with i | i
  · rw [Sum.elim_inl, hGA]
    refine Finset.sum_congr rfl fun q _ => congrArg (P p q * ·) ?_
    rw [frameTangents, of_apply, dif_pos (show
      ((finSumFinEquiv.trans (finCongr hm)) (Sum.inl i) : ℕ) < 3 * g - 3 by simp)]
    simp [Matrix.mul_apply, mulVec, dotProduct, framingColumn]
  · rw [Sum.elim_inr, hGB]
    refine Finset.sum_congr rfl fun q _ => congrArg (P p q * ·) ?_
    rw [frameTangents, of_apply, dif_neg (show ¬ ((finSumFinEquiv.trans (finCongr hm)) (Sum.inr i) :
      ℕ) < 3 * g - 3 by simp)]
    simp [Matrix.mul_apply, mulVec, dotProduct, framingColumn]

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
  [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
  {c₁ : FreeGroupBasis (Fin g) G₁} {c₂ : FreeGroupBasis (Fin g) G₂}
  {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
  {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}

/-- The signs of the two handlebodies, for orientations by bases or for both reversed, cancel. -/
theorem locusSign_mul_locusSign (h : 3 + (3 * g - 3 + 0 * 3) = g * 3)
    (hΓ₁ : HasTangentCharts G₁ (3 * g - 3)) (hΓ₂ : HasTangentCharts G₂ (3 * g - 3))
    (ho : IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
        IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
      IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
        IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂))
    {ρA : G₁ →* specialUnitaryGroup (Fin 2) ℂ} (hρA : RepSpace.mk ρA ∈ irreducibleLocus G₁)
    {ρB : G₂ →* specialUnitaryGroup (Fin 2) ℂ} (hρB : RepSpace.mk ρB ∈ irreducibleLocus G₂)
    {fA : Fin (3 * g - 3) → G₁ → Matrix (Fin 2) (Fin 2) ℂ} (hfA : ∀ j, fA j ∈ cocycles ρA)
    {fB : Fin (3 * g - 3) → G₂ → Matrix (Fin 2) (Fin 2) ℂ} (hfB : ∀ j, fB j ∈ cocycles ρB)
    (ε : ℤˣ) {dA dB : ℝ} (hdA : 0 < dA) (hdB : 0 < dB)
    (hA : freeFrameDet h c₁ ρA fA = (ε : ℤ) * dA) (hB : freeFrameDet h c₂ ρB fB = (ε : ℤ) * dB) :
    (locusSign o₁ ⟨RepSpace.mk ρA, hρA⟩ *
        SignType.sign (traceTangentDet ρA (chartWords (n := 3 * g - 3) ⟨RepSpace.mk ρA, hρA⟩) fA)) *
      (locusSign o₂ ⟨RepSpace.mk ρB, hρB⟩ *
        SignType.sign (traceTangentDet ρB (chartWords (n := 3 * g - 3) ⟨RepSpace.mk ρB, hρB⟩) fB)) =
      1 := by
  have hε0 : ((ε : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ε.ne_zero
  have hs2 : ∀ x y : SignType, x = SignType.sign ((ε : ℤ) : ℝ) →
      y = SignType.sign ((ε : ℤ) : ℝ) → x * y = 1 := fun x y hx hy => by
    rw [hx, hy, ← sign_mul, sign_pos (mul_self_pos.2 hε0)]
  rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    have e1 := locusSign_presentation hΓ₁ c₁ h h1 hρA hfA <;>
    have e2 := locusSign_presentation hΓ₂ c₂ h h2 hρB hfB <;>
    rw [hA, sign_mul, sign_pos hdA, mul_one] at e1 <;>
    rw [hB, sign_mul, sign_pos hdB, mul_one] at e2
  · exact hs2 _ _ e1 e2
  · rw [locusSign_neg, neg_mul] at e1 e2
    rw [← hs2 _ _ e1 e2, neg_mul_neg]

variable {Γ : Type*} [Group Γ] [HasTraceCharts Γ (6 * g - 6)]
  {a b : Fin g → Γ} (hab : IsStandardGenerators a b) {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  (hp : IsSplittingPair (generatorWords a b c₁ j₁) (generatorWords a b c₂ j₂))
  {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
  (hr₁ : ∀ x, RepSpace.IsRestriction j₁ x.1 (r₁ x).1)
  (hr₂ : ∀ x, RepSpace.IsRestriction j₂ x.1 (r₂ x).1)
  {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
  (ho : IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
      IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
    IsPresentationOrientation c₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
      IsPresentationOrientation c₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂))
  (hoS : IsSymplecticOrientation a b oS)
  {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hΦ : IsEquivariantIsotopy Φ)
  {η : irreducibleLocus Γ → irreducibleLocus Γ}
  (hηs : ContMDiff (𝓡 (6 * g - 6)) (𝓡 (6 * g - 6)) ∞ η)
  (hη : ∀ x : ↥(surfaceRepresentations g),
    η (surfaceClass hab x) = surfaceClass hab ⟨Φ 1 x.1, (hΦ.bijOn 1).mapsTo x.2⟩)
  {u v : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u}}
  (hmeet : Φ 1 (restriction (generatorWords a b c₁ j₁) u.1) =
    restriction (generatorWords a b c₂ j₂) v.1)

/-- An irreducible tuple has at least two members. -/
theorem two_le_of_isIrreducibleTuple {u : SUTwoTuple (Fin g)} (hu : IsIrreducibleTuple u) :
    2 ≤ g := by
  obtain ⟨i, j, hij⟩ := (Canon.CassonHeegaard.isIrreducibleTuple_iff u).1 hu
  by_contra! hg
  exact hij (by rw [show i = j from Fin.ext (by omega)])

include hab hp hr₁ hr₂ ho hoS hΦ hηs hη hmeet

/-- **The sign of a meeting.**  The sign of the intersection at a meeting of tuples is that of the
determinant of their intersection frame, times `(-1) ^ (g + 1)`. -/
theorem intersectionSign_eq_sign_det {A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
    {N : Matrix (Slot g) (Fin 3) ℝ} (dA : 0 < A.det) (dB : 0 < B.det)
    (dN : 0 < (relatorDifferential (restriction (generatorWords a b c₂ j₂) v.1) * N).det)
    (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = orbitMatrix u.1 r l)
    (hB : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → B r (i, l) = orbitMatrix v.1 r l) :
    Manifold.intersectionSign o₁ o₂ oS (η ∘ r₁) r₂ (handlebodyClass c₁ u) (handlebodyClass c₂ v) =
      (-1) ^ (g + 1) * SignType.sign (intersectionFrame
        (differentialMatrix (Φ 1 ∘ restriction (generatorWords a b c₁ j₁)) u.1)
        (differentialMatrix (restriction (generatorWords a b c₂ j₂)) v.1) A B
        (orbitMatrix (restriction (generatorWords a b c₂ j₂) v.1)) N).det := by
  have hg := two_le_of_isIrreducibleTuple u.2
  have hn : 6 * g - 6 + 6 = 6 * g := by omega
  have hΓ₁ := hasTangentCharts_of_freeGroupBasis c₁
  have hΓ₂ := hasTangentCharts_of_freeGroupBasis c₂
  have hΓ := hab.hasTangentCharts
  set wU := generatorWords a b c₁ j₁ with hwU
  set wV := generatorWords a b c₂ j₂ with hwV
  -- the representations of the two tuples and of their meeting
  set U : {x : SUTwoTuple (Fin g) // IsIrreducibleValues c₁ x} :=
    ⟨u.1, (isIrreducibleValues_freeGroupBasis_iff c₁ u.1).2 u.2⟩
  set V : {x : SUTwoTuple (Fin g) // IsIrreducibleValues c₂ x} :=
    ⟨v.1, (isIrreducibleValues_freeGroupBasis_iff c₂ v.1).2 v.2⟩
  set x : ↥(surfaceRepresentations g) := restrictionRep hp.handlebodyImage_right_subset v
  set X : {y : SUTwoTuple (Fin g × Fin 2) // IsIrreducibleValues (letters a b) y} :=
    ⟨x.1, (isIrreducibleValues_letters_iff hab x.1).2 x.2⟩
  set ρA := tupleRep c₁ U
  set ρB := tupleRep c₂ V
  set ρ := tupleRep (letters a b) X
  have hρA : RepSpace.mk ρA ∈ irreducibleLocus G₁ := (handlebodyClass c₁ u).2
  have hρB : RepSpace.mk ρB ∈ irreducibleLocus G₂ := (handlebodyClass c₂ v).2
  have hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ := (surfaceClass hab x).2
  have huA : (fun k => ρA (c₁ k)) = u.1 := funext fun k => tupleRep_apply _ U k
  have huB : (fun k => ρB (c₂ k)) = v.1 := funext fun k => tupleRep_apply _ V k
  have hlt : letterTuple a b ρ = restriction wV v.1 := funext fun k => tupleRep_apply _ X k
  have hfa : (η ∘ r₁) ⟨RepSpace.mk ρA, hρA⟩ = ⟨RepSpace.mk ρ, hρ⟩ := by
    show η (r₁ (handlebodyClass c₁ u)) = surfaceClass hab x
    rw [apply_handlebodyClass hab c₁ hp.handlebodyImage_left_subset hr₁, hη]
    exact congrArg _ (Subtype.ext hmeet)
  have hgb : r₂ ⟨RepSpace.mk ρB, hρB⟩ = ⟨RepSpace.mk ρ, hρ⟩ :=
    apply_handlebodyClass hab c₂ hp.handlebodyImage_right_subset hr₂ v
  -- the differentials on the columns of the framings
  obtain ⟨F, G', hF, -, hFG⟩ := hΦ.smooth
  choose fA hfA GA hGA hcA hGAc hdA using fun j : Fin (3 * g - 3) =>
    exists_mfderiv_cocycle c₁ (φ := j₁) (w := wU) (Φ := Φ 1) (F := F 1) hΓ₁ hΓ hab (fun _ => rfl)
      hr₁ hηs (hF.comp (contDiff_const.prodMk contDiff_id))
      (fun σ hσ => (hFG 1 _ ((isIrreducibleValues_letters_iff hab _).1
        ⟨σ, fun _ => rfl, mk_mem_irreducibleLocus_iff.1 hσ⟩)).1)
      (fun σ hσ => by
        have hmem : letterTuple a b σ ∈ surfaceRepresentations g :=
          (isIrreducibleValues_letters_iff hab _).1
            ⟨σ, fun _ => rfl, mk_mem_irreducibleLocus_iff.1 hσ⟩
        set Y : {y : SUTwoTuple (Fin g × Fin 2) // IsIrreducibleValues (letters a b) y} :=
          ⟨Φ 1 (letterTuple a b σ), (isIrreducibleValues_letters_iff hab _).2
            ((hΦ.bijOn 1).mapsTo hmem)⟩ with hY
        exact ⟨tupleRep (letters a b) Y, (tupleClass (letters a b) Y).2,
          (congrArg η (surfaceClass_eq hab hσ ⟨_, hmem⟩ fun _ => rfl).symm).trans (hη ⟨_, hmem⟩),
          funext fun k => tupleRep_apply _ Y k⟩)
      hρA hρ (by rw [hlt, huA, hmeet]) fun r => A r (framingColumn j)
  choose fB hfB GB hGB hcB hGBc hdB using fun j : Fin (3 * g - 3) =>
    exists_mfderiv_cocycle c₂ (φ := j₂) (w := wV) (Φ := id) (F := id) hΓ₂ hΓ hab (fun _ => rfl)
      hr₂ (h := id) contMDiff_id contDiff_id (fun _ _ => rfl)
      (fun σ hσ => ⟨σ, hσ, rfl, rfl⟩)
      hρB hρ (by rw [hlt, huB]; rfl) fun r => B r (framingColumn j)
  set ε := Equiv.Perm.sign (blockShift (g := g) (by omega))
  have hh : 3 + (3 * g - 3 + 0 * 3) = g * 3 := by omega
  have hFA : freeFrameDet hh c₁ ρA fA = (ε : ℤ) * A.det :=
    freeFrameDet_eq_sign_mul_det _ c₁ ρA A fA (by rwa [huA]) hcA
  have hFB : freeFrameDet hh c₂ ρB fB = (ε : ℤ) * B.det :=
    freeFrameDet_eq_sign_mul_det _ c₂ ρB B fB (by rwa [huB]) hcB
  set sA := SignType.sign
    (traceTangentDet ρA (chartWords (n := 3 * g - 3) ⟨RepSpace.mk ρA, hρA⟩) fA) with hsA
  set sB := SignType.sign
    (traceTangentDet ρB (chartWords (n := 3 * g - 3) ⟨RepSpace.mk ρB, hρB⟩) fB) with hsB
  have hprod : (locusSign o₁ ⟨RepSpace.mk ρA, hρA⟩ * sA) *
      (locusSign o₂ ⟨RepSpace.mk ρB, hρB⟩ * sB) = 1 :=
    locusSign_mul_locusSign hh hΓ₁ hΓ₂ ho hρA hρB hfA hfB ε dA dB hFA hFB
  have hne : sA ≠ 0 ∧ sB ≠ 0 :=
    ⟨fun h => by simp [h] at hprod, fun h => by simp [h] at hprod⟩
  rw [show handlebodyClass c₁ u = ⟨RepSpace.mk ρA, hρA⟩ from rfl,
    show handlebodyClass c₂ v = ⟨RepSpace.mk ρB, hρB⟩ from rfl,
    intersectionSign_eq_sign (show 3 * g - 3 + (3 * g - 3) = 6 * g - 6 by omega) o₁ o₂ oS hρA hρB
      hρ hfa hgb hdA hdB (fun h => hne.1 (by rw [hsA, h, sign_zero]))
      (fun h => hne.2 (by rw [hsB, h, sign_zero])), ← hsA, ← hsB, hprod, one_mul]
  set e := finSumFinEquiv.trans (finCongr (show 3 * g - 3 + (3 * g - 3) = 6 * g - 6 by omega))
  have hG : ∀ j, (Sum.elim GA GB ∘ e.symm) j ∈ cocycles ρ := fun j => by
    rcases h : e.symm j with i | i <;> simp [h, hGA, hGB]
  have hrel : FreeGroup.lift (letterTuple a b ρ) (relator g) = 1 := lift_letterTuple_relator hab
  have hN : 0 < (relatorMatrix (letterTuple a b ρ) * (slotBlock (letterTuple a b ρ) * N)).det := by
    rw [← Matrix.mul_assoc, ← relatorDifferential_eq_relatorMatrix_mul hrel, hlt]
    exact dN
  rw [locusSign_symplectic hΓ hn hoS hρ hG hN]
  have hT := of_slotCoords_eq_mul_frameTangents (a := a) (b := b) hn
    (show 3 * g - 3 + (3 * g - 3) = 6 * g - 6 by omega) (GA := GA) (GB := GB)
    (fun i => (hGAc i).trans (by rw [huA])) (fun i => (hGBc i).trans (by rw [huB]))
  rw [hT, ← det_intersectionFrame_eq hn, hlt, SignType.coe_mul, SignType.coe_pow,
    SignType.coe_neg_one]
  rfl

/-- The sign of the intersection is `(-1) ^ (g + 1)` times the local sign. -/
theorem intersectionSign_eq_of_hasLocalSign {s : ℤ}
    (H : HasLocalSign (Φ 1 ∘ restriction (generatorWords a b c₁ j₁))
      (restriction (generatorWords a b c₂ j₂)) u.1 v.1 s) :
    Manifold.intersectionSign o₁ o₂ oS (η ∘ r₁) r₂ (handlebodyClass c₁ u) (handlebodyClass c₂ v) =
      (-1) ^ (g + 1) * s := by
  obtain ⟨-, -, A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  rw [intersectionSign_eq_sign_det hab hp hr₁ hr₂ ho hoS hΦ hηs hη hmeet dA dB dN hA hB]
  rcases hd with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [sign_pos h]; rfl
  · rw [sign_neg h]; rfl

/-- Transverse loci have local signs at their meetings. -/
theorem exists_hasLocalSign_of_transverse
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (η ∘ r₁) r₂) :
    ∃ s, HasLocalSign (Φ 1 ∘ restriction (generatorWords a b c₁ j₁))
      (restriction (generatorWords a b c₂ j₂)) u.1 v.1 s := by
  have hg := two_le_of_isIrreducibleTuple u.2
  set wU := generatorWords a b c₁ j₁ with hwU
  set wV := generatorWords a b c₂ j₂ with hwV
  let last : Fin 3 ↪ Fin g × Fin 3 :=
    ⟨fun l => (⟨g - 1, by omega⟩, l), fun a b e => congrArg Prod.snd e⟩
  have hlast : ∃ c, c ∉ Set.range last := ⟨(⟨0, by omega⟩, 0), by
    rintro ⟨l, hl⟩
    have : g - 1 = 0 := congrArg (fun x : Fin g × Fin 3 => (x.1 : ℕ)) hl
    omega⟩
  have hext : ∀ w : {u : SUTwoTuple (Fin g) // IsIrreducibleTuple u},
      ∃ A : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ, 0 < A.det ∧
        ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = orbitMatrix w.1 r l := fun w => by
    obtain ⟨A, dA, hA⟩ := Canon.CassonHeegaard.exists_det_pos_extending _
      (Canon.CassonHeegaard.orbitMatrix_mulVec_injective w.2) last hlast
    refine ⟨A, dA, fun r l i hi => ?_⟩
    rw [← hA r l]
    exact congrArg (A r) (Prod.ext (Fin.ext (show (i : ℕ) = g - 1 by omega)) rfl)
  obtain ⟨A, dA, hA⟩ := hext u
  obtain ⟨B, dB, hB⟩ := hext v
  set R := relatorDifferential (restriction wV v.1)
  have hirr : IsIrreducibleTuple (restriction wV v.1) :=
    (hp.handlebodyImage_right_subset ⟨v.1, v.2, rfl⟩).2
  set N := Rᵀ * (R * Rᵀ)⁻¹
  have hRN : R * N = 1 := by
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ (Canon.CassonHeegaard.isUnit_det_relatorDifferential_gram hirr)
  have key := intersectionSign_eq_sign_det hab hp hr₁ hr₂ ho hoS hΦ hηs hη hmeet dA dB
    (N := N) (by rw [hRN, det_one]; exact one_pos) hA hB
  have heq : (η ∘ r₁) (handlebodyClass c₁ u) = r₂ (handlebodyClass c₂ v) := by
    show η (r₁ (handlebodyClass c₁ u)) = _
    rw [apply_handlebodyClass hab c₁ hp.handlebodyImage_left_subset hr₁,
      apply_handlebodyClass hab c₂ hp.handlebodyImage_right_subset hr₂, hη]
    exact congrArg _ (Subtype.ext hmeet)
  have hsur := ht _ _ heq
  have hfr : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (3 * g - 3)) × EuclideanSpace ℝ (Fin (3 * g - 3))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (6 * g - 6))) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  have hne := Manifold.intersectionSign_ne_zero_iff (oA := o₁) (oB := o₂) (oN := oS) |>.2
    ⟨heq, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hsur, hsur⟩
  rw [key] at hne
  have hU : restriction wU u.1 ∈ surfaceRepresentations g :=
    hp.handlebodyImage_left_subset ⟨u.1, u.2, rfl⟩
  have htan : Canon.CassonHeegaard.IsTangentAt (Φ 1 ∘ restriction wU) u.1 ∧
      Canon.CassonHeegaard.IsTangentAt (restriction wV) v.1 :=
    ⟨(Canon.CassonHeegaard.isSignDefinedAt_isotopy hΦ hp.relator_left hU).isTangentAt,
      (Canon.CassonHeegaard.isSignDefinedAt_restriction hp.relator_right v.1).isTangentAt⟩
  rcases lt_trichotomy (0 : ℝ) (intersectionFrame (differentialMatrix (Φ 1 ∘ restriction wU) u.1)
      (differentialMatrix (restriction wV) v.1) A B (orbitMatrix (restriction wV v.1)) N).det
    with h | h | h
  · exact ⟨1, hmeet, htan, A, B, N, dA, dB, by rw [hRN, det_one]; exact one_pos, hA, hB,
      Or.inl ⟨h, rfl⟩⟩
  · rw [← h, sign_zero, SignType.coe_zero, mul_zero] at hne
    exact absurd rfl hne
  · exact ⟨-1, hmeet, htan, A, B, N, dA, dB, by rw [hRN, det_one]; exact one_pos, hA, hB,
      Or.inr ⟨h, rfl⟩⟩

end Casson.HeegaardSign

end
