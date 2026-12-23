import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.CokernelHom
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.SideRatio

/-!
# Change of base of frames of cokernels

Where a scalar becomes invertible, a frame up to that scalar becomes a frame and a basis up to that
scalar a basis. The maps of the frames commute with the change of base of the cokernels, and so the
bases over the base they give correspond.

## Main definitions

* `DetCohomology.Weil.NearBasis.baseChange`, `DetCohomology.Weil.ChartHom.frame`.

## Main statements

* `DetCohomology.Weil.map_frameBasis`.
* `DetCohomology.Weil.ChartHom.mapX_frame`, `DetCohomology.Weil.ChartHom.mapY_frame`,
  `DetCohomology.Weil.ChartHom.mapZ_frame`.
-/

open Module

universe u

namespace DetCohomology.Weil

open CokernelFrame (cokernel)

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

section Basis

variable {g : R} {B B' : Type u} [AddCommGroup B] [AddCommGroup B'] [Module R B] [Module R B']
  [Module S B'] [IsScalarTower R S B'] {d : ℕ}

/-- A basis up to a scalar becomes a basis where the scalar is invertible. -/
noncomputable def NearBasis.baseChange (N : NearBasis g B d) {q : B →ₗ[R] B'}
    (hq : IsBaseChange S q) (hg : IsUnit (algebraMap R S g)) : Basis (Fin d) S B' :=
  let v : (Fin d → S) →ₗ[S] B' := (isBaseChange_extendVec d).lift (q.comp N.vec)
  let c : B' →ₗ[S] Fin d → S := hq.lift ((extendVec S).comp N.coord)
  have hcv : c.comp v = algebraMap R S g • LinearMap.id :=
    (isBaseChange_extendVec (R := R) d).algHom_ext _ _ fun x ↦ by
      rw [LinearMap.comp_apply, (isBaseChange_extendVec (R := R) d).lift_eq, LinearMap.comp_apply,
        hq.lift_eq, LinearMap.comp_apply, N.coord_vec, map_smul, LinearMap.smul_apply,
        LinearMap.id_apply, algebraMap_smul]
  have hvc : v.comp c = algebraMap R S g • LinearMap.id :=
    hq.algHom_ext _ _ fun x ↦ by
      rw [LinearMap.comp_apply, hq.lift_eq, LinearMap.comp_apply,
        (isBaseChange_extendVec (R := R) d).lift_eq, LinearMap.comp_apply, N.vec_coord, map_smul,
        LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]
  Basis.ofEquivFun (LinearEquiv.ofLinearMap ((↑hg.unit⁻¹ : S) • c) v
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, show c (v x) = algebraMap R S g • x from
        LinearMap.congr_fun hcv x, smul_smul, IsUnit.val_inv_mul, one_smul, LinearMap.id_apply])
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
        show v (c x) = algebraMap R S g • x from LinearMap.congr_fun hvc x, smul_smul,
        IsUnit.val_inv_mul, one_smul, LinearMap.id_apply]))

/-- The image of a frame of a basis is the frame of the image. -/
theorem map_frameBasis {T T' : Type u} [AddCommGroup T] [AddCommGroup T'] [Module R T]
    [Module R T'] [Module S T'] [IsScalarTower R S T'] {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra R A] [Algebra S A'] {n : ℕ} (b : Basis (Fin d) R A) (b' : Basis (Fin d) S A')
    (qA : A → A') (hb : ∀ i, b' i = qA (b i)) (h0 : qA 0 = 0) (Φ : (Fin n → A) ≃ₗ[R] T)
    (Φ' : (Fin n → A') ≃ₗ[S] T') (q : T →ₗ[R] T')
    (hΦ : ∀ c, q (Φ c) = Φ' fun i ↦ qA (c i)) (k : Fin (d * n)) :
    frameBasis b' Φ' k = q (frameBasis b Φ k) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [frameBasis_apply, frameBasis_apply, hΦ]
  congr 1
  ext l
  rcases eq_or_ne l j with rfl | h
  · simp [hb]
  · simp [h, h0]

end Basis

variable {P P' : Type u} [CommRing P] [Algebra R P] [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P'] {r : ℕ}

/-- A frame as a frame up to the scalar one. -/
def CokernelFrame.nearFrame {E : Setting P r} {T₁ T₂ : Triple E} {σ : TripleHom T₁ T₂}
    {A : Subalgebra R P} {SE : Submodule A E.E.carrier} {SY : Submodule A T₁.Y.carrier}
    {SY₂ : Submodule A T₂.Y.carrier} (F : CokernelFrame σ SE SY SY₂) :
    TripleHom.NearFrame σ (1 : R) SE SY SY₂ where
  e := F.e
  e_mem := F.e_mem
  ν := F.ν
  ν_mem := F.ν_mem
  genY y hy := by
    obtain ⟨p, w, hw, h⟩ := F.genY y hy
    exact ⟨p, w, hw, by rw [one_smul, h]⟩
  genE v hv := by
    obtain ⟨c, δ, hδ, h⟩ := F.genE v hv
    exact ⟨c, δ, hδ, by rw [one_smul, h]⟩

namespace ChartHom

variable {φ : P →ₐ[R] P'} {E : Setting P r} {E' : Setting P' r} {T₁ T₂ : Triple E}
  {T₁' T₂' : Triple E'} {A : Subalgebra R P} {σ : TripleHom T₁ T₂} {σ' : TripleHom T₁' T₂'}
  {SE : Submodule A E.E.carrier} {SY : Submodule A T₁.Y.carrier}
  {SY₂ : Submodule A T₂.Y.carrier} {A' : Subalgebra S P'} {SE' : Submodule A' E'.E.carrier}
  {SY' : Submodule A' T₁'.Y.carrier} {SY₂' : Submodule A' T₂'.Y.carrier}
  {mE : BaseMap S φ E.E E'.E} {mY : BaseMap S φ T₁.Y T₁'.Y} {mY₂ : BaseMap S φ T₂.Y T₂'.Y}
  (H : ChartHom σ σ' SE SY SY₂ SE' SY' SY₂' mE mY mY₂)

include H in
theorem map_smul_mem {δ : E.E.carrier} (hδ : δ ∈ σ.ideal SY SY₂ • SE) :
    mE.toLin δ ∈ σ'.ideal SY' SY₂' • SE' := by
  refine Submodule.smul_induction_on hδ (fun p hp v hv ↦ ?_) fun a b ha hb ↦ ?_
  · rw [Subalgebra.smul_def, mE.map_smul]
    exact Submodule.smul_mem_smul (H.map_mem_ideal hp) (H.spanE.mapsTo v hv)
  · rw [map_add]; exact add_mem ha hb

/-- A frame up to a scalar becomes a frame where the scalar is invertible. -/
def frame {f : R} (N : TripleHom.NearFrame σ f SE SY SY₂) (hf : IsUnit (algebraMap R S f)) :
    CokernelFrame σ' SE' SY' SY₂' where
  e j := mE.toLin (N.e j)
  e_mem j := H.spanE.mapsTo _ (N.e_mem j)
  ν := mY₂.toLin N.ν
  ν_mem := H.spanY₂.mapsTo _ N.ν_mem
  genY y hy := by
    have hy' := H.spanY₂.mem_span y hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨p, w, hw, h⟩ := N.genY x hx
      obtain ⟨c, hc⟩ := hf.exists_left_inv
      refine ⟨c • ⟨φ p, H.ring.mapsTo _ p.2⟩, c • mY.toLin w,
        (SY'.restrictScalars S).smul_mem c (H.spanY.mapsTo _ hw), ?_⟩
      calc mY₂.toLin x = c • mY₂.toLin (f • x) := by
            rw [_root_.map_smul, ← algebraMap_smul S f, smul_smul, hc, one_smul]
        _ = _ := by
          rw [h, map_add, mY₂.map_smul, H.comm, smul_add, LinearMap.map_smul_of_tower,
            Subalgebra.coe_smul, smul_assoc]
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, w, hw, h⟩ := ha
      obtain ⟨p', w', hw', h'⟩ := hb
      exact ⟨p + p', w + w', add_mem hw hw', by
        rw [h, h', map_add, AddMemClass.coe_add, add_smul]; abel⟩
    | smul c a _ ha =>
      obtain ⟨p, w, hw, h⟩ := ha
      exact ⟨c • p, c • w, (SY'.restrictScalars S).smul_mem c hw, by
        rw [h, smul_add, LinearMap.map_smul_of_tower, Subalgebra.coe_smul, smul_assoc]⟩
  genE v hv := by
    have hv' := H.spanE.mem_span v hv
    clear hv
    induction hv' using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      obtain ⟨p, δ, hδ, h⟩ := N.genE x hx
      obtain ⟨c, hc⟩ := hf.exists_left_inv
      refine ⟨fun j ↦ c • ⟨φ (p j), H.ring.mapsTo _ (p j).2⟩, c • mE.toLin δ,
        ((σ'.ideal SY' SY₂' • SE').restrictScalars S).smul_mem c (H.map_smul_mem hδ), ?_⟩
      calc mE.toLin x = c • mE.toLin (f • x) := by
            rw [_root_.map_smul, ← algebraMap_smul S f, smul_smul, hc, one_smul]
        _ = _ := by
          rw [h, map_add, map_sum, smul_add, Finset.smul_sum]
          simp [mE.map_smul]
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, w, hw, h⟩ := ha
      obtain ⟨p', w', hw', h'⟩ := hb
      exact ⟨p + p', w + w', add_mem hw hw', by
        rw [h, h']; simp [add_smul, Finset.sum_add_distrib]; abel⟩
    | smul c a _ ha =>
      obtain ⟨p, w, hw, h⟩ := ha
      exact ⟨fun j ↦ c • p j, c • w,
        ((σ'.ideal SY' SY₂' • SE').restrictScalars S).smul_mem c hw, by
        rw [h, smul_add, Finset.smul_sum]; simp⟩

variable (F : CokernelFrame σ SE SY SY₂)

/-- The change of base of a frame. -/
def mapFrame : CokernelFrame σ' SE' SY' SY₂' :=
  H.frame F.nearFrame (by rw [map_one]; exact isUnit_one)

theorem mapY_frame (c : Fin 1 → A ⧸ σ.ideal SY SY₂) :
    mapCokernel H.comm H.spanY H.spanY₂ (F.mapY c) =
      (H.mapFrame F).mapY fun i ↦ H.mapQuot (c i) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c 0)
  obtain rfl : (fun _ ↦ Ideal.Quotient.mk (σ.ideal SY SY₂) p) = c :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hp
  simp only [H.mapQuot_mk]
  rw [CokernelFrame.mapY_mk, mapCokernel_mk, CokernelFrame.mapY_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (mY₂.map_smul _ _))

variable {mX : BaseMap S φ T₁.X T₁'.X} {mX₂ : BaseMap S φ T₂.X T₂'.X}
  (hX : ∀ x, mX₂.toLin (σ.X x) = σ'.X (mX.toLin x))
  (hU : Spans S mX.toLin (T₁.spanX SE SY : Set T₁.X.carrier) (T₁'.spanX SE' SY'))
  (hV : Spans S mX₂.toLin (T₂.spanX SE SY₂ : Set T₂.X.carrier) (T₂'.spanX SE' SY₂'))

theorem mapX_frame (hβ : ∀ v y, mX₂.toLin (T₂.β v y) = T₂'.β (mE.toLin v) (mY₂.toLin y))
    (c : Fin r → A ⧸ σ.ideal SY SY₂) :
    mapCokernel hX hU hV (F.mapX c) = (H.mapFrame F).mapX fun i ↦ H.mapQuot (c i) := by
  choose p hp using fun i ↦ Ideal.Quotient.mk_surjective (c i)
  obtain rfl : (fun i ↦ Ideal.Quotient.mk (σ.ideal SY SY₂) (p i)) = c := funext hp
  simp only [H.mapQuot_mk]
  rw [CokernelFrame.mapX_mk, mapCokernel_mk, CokernelFrame.mapX_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show mX₂.toLin (∑ j : Fin r, (p j : P) • T₂.β (F.e j) F.ν) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mX₂.map_smul, hβ]; rfl

variable {mK : BaseMap S φ E.K E'.K} {mZ : BaseMap S φ T₁.Z T₁'.Z}
  {mZ₂ : BaseMap S φ T₂.Z T₂'.Z}
  (hZ : ∀ x, mZ₂.toLin (σ.Z x) = σ'.Z (mZ.toLin x))
  (hUZ : Spans S mZ.toLin (T₁.spanZ SE SY : Set T₁.Z.carrier) (T₁'.spanZ SE' SY'))
  (hVZ : Spans S mZ₂.toLin (T₂.spanZ SE SY₂ : Set T₂.Z.carrier) (T₂'.spanZ SE' SY₂'))

theorem mapZ_frame (hγ : ∀ z y, mZ₂.toLin (T₂.γ z y) = T₂'.γ (mK.toLin z) (mY₂.toLin y))
    (hα : ∀ v, mK.toLin (E.α v) = E'.α fun i ↦ mE.toLin (v i))
    (c : Fin 1 → A ⧸ σ.ideal SY SY₂) :
    mapCokernel hZ hUZ hVZ (F.mapZ c) = (H.mapFrame F).mapZ fun i ↦ H.mapQuot (c i) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c 0)
  obtain rfl : (fun _ ↦ Ideal.Quotient.mk (σ.ideal SY SY₂) p) = c :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hp
  simp only [H.mapQuot_mk]
  rw [CokernelFrame.mapZ_mk, mapCokernel_mk, CokernelFrame.mapZ_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show mZ₂.toLin ((p : P) • T₂.γ (E.α F.e) F.ν) = _
  rw [mZ₂.map_smul, hγ, hα]
  rfl

end ChartHom

end DetCohomology.Weil
