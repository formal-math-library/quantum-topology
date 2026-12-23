import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.FrameHom

/-!
# The ratio of a map bijective along both fibres of the coordinate

Where a map of twists is bijective along one fibre of the coordinate, the cokernels on that chart
are those on the overlap. So for a map bijective along both fibres the ratios computed on the two
charts agree: both are the ratio computed on the overlap.

## Main statements

* `DetCohomology.Weil.frameRatio_top`.
* `DetCohomology.Weil.Map.frameRatio₀_eq_frameRatio₁`.
-/

open Module

universe u

namespace DetCohomology.Weil

open CokernelFrame (cokernel)

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {S : Setting P r}
  {T T' : Triple S} {σ : TripleHom T T'} {A : Subalgebra R P}
  {SE : Submodule A S.E.carrier} {SY : Submodule A T.Y.carrier} {SY' : Submodule A T'.Y.carrier}

/-- The frames on the overlap given by frames on a chart. -/
def Cover.top {M : Obj P} {U : Submodule A M.carrier} {n : ℕ} (K : Cover A U n) :
    Cover (⊤ : Subalgebra R P) (⊤ : Submodule (⊤ : Subalgebra R P) M.carrier) n where
  size := K.size
  f k := ⟨K.f k, Algebra.mem_top⟩
  span_f := by
    obtain ⟨c, hc⟩ := K.exists_coeff
    refine (Ideal.eq_top_iff_one _).2 ((Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun k ↦ ⟨c k, Algebra.mem_top⟩, Subtype.ext ?_⟩)
    simpa using congrArg (fun a : A ↦ (a : P)) hc
  e := K.e
  e_mem _ _ := Submodule.mem_top
  φ := K.φ
  φ_mem _ _ _ _ := Algebra.mem_top
  φ_e := K.φ_e
  smul_eq := K.smul_eq

/-- The common frames on the overlap given by common frames on a chart. -/
def TripleCover.top (K : TripleCover T SE SY) :
    TripleCover T (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier)
      (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier) where
  coverE := K.coverE.top
  l := K.l
  l_mem _ := Submodule.mem_top
  ψ := K.ψ
  ψ_mem _ _ _ := Algebra.mem_top
  ψ_l := K.ψ_l
  smul_eqY := K.smul_eqY
  ξ := K.ξ
  ξ_β := K.ξ_β
  smul_eqX := K.smul_eqX
  η := K.η
  η_α := K.η_α
  smul_eqK := K.smul_eqK
  ζ := K.ζ
  ζ_γ := K.ζ_γ
  smul_eqZ := K.smul_eqZ

section TopMap

variable {M N : Obj P} {f : M.carrier →ₗ[P] N.carrier} {U : Submodule A M.carrier}
  {V : Submodule A N.carrier} {U' : Submodule (⊤ : Subalgebra R P) M.carrier}
  {V' : Submodule (⊤ : Subalgebra R P) N.carrier}

/-- The cokernel on a chart to that on the overlap. -/
def toTop (hU : ∀ x, x ∈ U') (hV : ∀ x, x ∈ V') : cokernel f U V →ₗ[R] cokernel f U' V' where
  toFun := Quotient.map' (fun x : V ↦ (⟨x, hV _⟩ : V')) fun x y hxy ↦ by
    rw [Submodule.quotientRel_def] at hxy ⊢
    obtain ⟨w, -, e⟩ := hxy
    exact ⟨w, hU w, e⟩
  map_add' := by rintro ⟨x⟩ ⟨y⟩; rfl
  map_smul' := by rintro c ⟨x⟩; rfl

theorem toTop_mk (hU : ∀ x, x ∈ U') (hV : ∀ x, x ∈ V') (x : V) :
    toTop (f := f) (U := U) hU hV (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨x, hV _⟩ : V') :=
  rfl

theorem bijective_toTop {u : Pˣ} (C : Chart R u) (hC : C.ring = A) {n : ℕ} (K : Cover A U n)
    (K' : Cover A V n) (hσ : IsGoodMod f (u : P) U V) (hU : ∀ x, x ∈ U') (hV : ∀ x, x ∈ V') :
    Function.Bijective (toTop (f := f) (U := U) (V := V) hU hV) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x⟩ hx
    obtain ⟨w, -, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨w, hσ.mem_of_apply_mem C hC K (by rw [show f w = (x : N.carrier) from e]; exact x.2), e⟩
  · rintro ⟨x⟩
    obtain ⟨-, ⟨w, rfl⟩, y, hy, h⟩ := Submodule.mem_sup.1 ((hσ.range_sup_eq_top C hC K').symm ▸
      Submodule.mem_top : (x : N.carrier) ∈ LinearMap.range (f.restrictScalars R) ⊔
        V.restrictScalars R)
    refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, (Submodule.Quotient.eq _).2 ⟨-w, hU _, ?_⟩⟩
    show f (-w) = y - (x : N.carrier)
    rw [map_neg, ← h]
    simp

/-- Followed by the maps to the overlap, the classes on the two charts agree. -/
theorem classesFst_map_toTop {A₁ : Subalgebra R P} {U₁ : Submodule A₁ M.carrier}
    {V₁ : Submodule A₁ N.carrier} (hU : ∀ x, x ∈ U') (hV : ∀ x, x ∈ V')
    {h₀ : ∀ x ∈ U.restrictScalars R, f.restrictScalars R x ∈ V.restrictScalars R}
    {h₁ : ∀ x ∈ U₁.restrictScalars R, f.restrictScalars R x ∈ V₁.restrictScalars R}
    {hf : Function.Injective (f.restrictScalars R)}
    {hgen : LinearMap.range (f.restrictScalars R) ⊔ V.restrictScalars R ⊔ V₁.restrictScalars R = ⊤}
    (hs₀ : LinearMap.range (f.restrictScalars R) ⊔ V.restrictScalars R = ⊤)
    (hk₀ : ∀ y, f.restrictScalars R y ∈ V.restrictScalars R → y ∈ U.restrictScalars R)
    (hs₁ : LinearMap.range (f.restrictScalars R) ⊔ V₁.restrictScalars R = ⊤)
    (hk₁ : ∀ y, f.restrictScalars R y ∈ V₁.restrictScalars R → y ∈ U₁.restrictScalars R)
    (b₀ : Function.Bijective (toTop (f := f) (U := U) (V := V) hU hV))
    (b₁ : Function.Bijective (toTop (f := f) (U := U₁) (V := V₁) hU hV)) :
    ((classesFst (h₀ := h₀) (h₁ := h₁) (hσ := hf) (hgen := hgen) hs₁ hk₁).map
        (cokernelEquiv f U V)).map (LinearEquiv.ofBijective _ b₀) =
      ((classesSnd (h₀ := h₀) (h₁ := h₁) (hσ := hf) (hgen := hgen) hs₀ hk₀).map
        (cokernelEquiv f U₁ V₁)).map (LinearEquiv.ofBijective _ b₁) :=
  map_classesFst_eq hs₀ hk₀ hs₁ hk₁
    ({ toFun := fun y ↦ Submodule.Quotient.mk ⟨y, hV y⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : N.carrier →ₗ[R] cokernel f U' V')
    (fun y ↦ (Submodule.Quotient.mk_eq_zero _).2 ⟨y, hU y, rfl⟩)
    ((cokernelEquiv f U V).trans (LinearEquiv.ofBijective _ b₀)) (fun _ ↦ rfl)
    ((cokernelEquiv f U₁ V₁).trans (LinearEquiv.ofBijective _ b₁)) (fun _ ↦ rfl)

end TopMap

variable {u : Pˣ} (C : Chart R u) (hC : C.ring = A) (K : TripleCover T SE SY)
  (K' : TripleCover T' SE SY')

theorem spanX_top {T₀ : Triple S} {SY₀ : Submodule A T₀.Y.carrier} (K₀ : TripleCover T₀ SE SY₀)
    (x : T₀.X.carrier) :
    x ∈ T₀.spanX (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier) ⊤ :=
  K₀.top.coverX.mem_of_forall fun _ _ ↦ Algebra.mem_top

theorem spanZ_top {T₀ : Triple S} {SY₀ : Submodule A T₀.Y.carrier} (K₀ : TripleCover T₀ SE SY₀)
    (z : T₀.Z.carrier) :
    z ∈ T₀.spanZ (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier) ⊤ :=
  K₀.top.coverZ.mem_of_forall fun _ _ ↦ Algebra.mem_top

include C hC K' in
theorem exists_pow_smul_ideal {p : A} (hp : p ∈ σ.ideal SY SY') (y : T'.Y.carrier) :
    ∃ w, σ.Y w = (p : P) • y := by
  obtain ⟨N, hN⟩ := K'.coverY.exists_pow_smul_mem C hC y
  obtain ⟨w, -, hw⟩ := hp _ hN
  refine ⟨(↑(u ^ N)⁻¹ : P) • w, ?_⟩
  rw [map_smul, hw, smul_comm, ← Units.val_pow_eq_pow_val, smul_smul (↑(u ^ N)⁻¹ : P),
    Units.inv_mul, one_smul]

/-- The functions on the divisor to those on the overlap. -/
def idealToTop :
    (A ⧸ σ.ideal SY SY') →ₗ[R] (⊤ : Subalgebra R P) ⧸
      σ.ideal (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier)
        (⊤ : Submodule (⊤ : Subalgebra R P) T'.Y.carrier) where
  toFun := Quotient.map' (fun p : A ↦ (⟨p, Algebra.mem_top⟩ : (⊤ : Subalgebra R P)))
    fun x y hxy ↦ by
      rw [Submodule.quotientRel_def] at hxy ⊢
      intro z _
      obtain ⟨w, hw⟩ := exists_pow_smul_ideal C hC K' hxy z
      exact ⟨w, Submodule.mem_top, hw⟩
  map_add' := by rintro ⟨x⟩ ⟨y⟩; rfl
  map_smul' := by rintro c ⟨x⟩; rfl

variable (F : CokernelFrame σ SE SY SY')

/-- The frame on the overlap given by a frame on a chart. -/
def CokernelFrame.top :
    CokernelFrame σ (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier) ⊤ ⊤ where
  e := F.e
  e_mem _ := Submodule.mem_top
  ν := F.ν
  ν_mem := Submodule.mem_top
  genY y _ := by
    obtain ⟨N, hN⟩ := K'.coverY.exists_pow_smul_mem C hC y
    obtain ⟨p, w, -, h⟩ := F.genY _ hN
    refine ⟨⟨(↑(u ^ N)⁻¹ : P) * p, Algebra.mem_top⟩, (↑(u ^ N)⁻¹ : P) • w, Submodule.mem_top, ?_⟩
    rw [map_smul, mul_smul, ← smul_add, ← h, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul,
      one_smul]
  genE v _ := by
    obtain ⟨N, hN⟩ := K'.coverE.exists_pow_smul_mem C hC v
    obtain ⟨c, δ, hδ, h⟩ := F.genE _ hN
    have hδ' : δ ∈ σ.ideal (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier) ⊤ •
        (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier) := by
      refine Submodule.smul_induction_on hδ (fun p hp x _ ↦ ?_) fun a b ha hb ↦ add_mem ha hb
      exact Submodule.smul_mem_smul (r := (⟨p, Algebra.mem_top⟩ : (⊤ : Subalgebra R P)))
        (fun z _ ↦ by
          obtain ⟨w, hw⟩ := exists_pow_smul_ideal C hC K' hp z
          exact ⟨w, Submodule.mem_top, hw⟩) Submodule.mem_top
    refine ⟨fun j ↦ ⟨(↑(u ^ N)⁻¹ : P) * c j, Algebra.mem_top⟩, (↑(u ^ N)⁻¹ : P) • δ,
      Submodule.smul_mem _ (⟨_, Algebra.mem_top⟩ : (⊤ : Subalgebra R P)) hδ', ?_⟩
    simp only [mul_smul, ← Finset.smul_sum]
    rw [← smul_add, ← h, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]

theorem toTop_mapY (c : Fin 1 → A ⧸ σ.ideal SY SY') :
    toTop (R := R) (f := σ.Y) (U := SY) (U' := (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier))
      (V' := (⊤ : Submodule (⊤ : Subalgebra R P) T'.Y.carrier)) (fun _ ↦ Submodule.mem_top)
      (fun _ ↦ Submodule.mem_top) (F.mapY c) =
      (F.top C hC K').mapY fun i ↦ idealToTop C hC K' (c i) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c 0)
  obtain rfl : (fun _ ↦ Ideal.Quotient.mk (σ.ideal SY SY') p) = c :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hp
  rw [CokernelFrame.mapY_mk, toTop_mk]
  exact ((F.top C hC K').mapY_mk ⟨p, Algebra.mem_top⟩).symm

theorem toTop_mapX (c : Fin r → A ⧸ σ.ideal SY SY') :
    toTop (f := σ.X) (U := T.spanX SE SY) (spanX_top K) (spanX_top K') (F.mapX c) =
      (F.top C hC K').mapX fun i ↦ idealToTop C hC K' (c i) := by
  choose p hp using fun i ↦ Ideal.Quotient.mk_surjective (c i)
  obtain rfl : (fun i ↦ Ideal.Quotient.mk (σ.ideal SY SY') (p i)) = c := funext hp
  rw [CokernelFrame.mapX_mk, toTop_mk]
  exact ((F.top C hC K').mapX_mk fun i ↦ ⟨p i, Algebra.mem_top⟩).symm

theorem toTop_mapZ (c : Fin 1 → A ⧸ σ.ideal SY SY') :
    toTop (f := σ.Z) (U := T.spanZ SE SY) (spanZ_top K) (spanZ_top K') (F.mapZ c) =
      (F.top C hC K').mapZ fun i ↦ idealToTop C hC K' (c i) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c 0)
  obtain rfl : (fun _ ↦ Ideal.Quotient.mk (σ.ideal SY SY') p) = c :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hp
  rw [CokernelFrame.mapZ_mk, toTop_mk]
  exact ((F.top C hC K').mapZ_mk ⟨p, Algebra.mem_top⟩).symm

include K F in
theorem bijective_idealToTop (hgood : IsGoodMod σ.Y (u : P) SY SY') :
    Function.Bijective (idealToTop (σ := σ) (SY := SY) C hC K') := by
  have hb := bijective_toTop C hC K.coverY K'.coverY hgood
    (U' := (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier))
    (V' := (⊤ : Submodule (⊤ : Subalgebra R P) T'.Y.carrier))
    (fun _ ↦ Submodule.mem_top) (fun _ ↦ Submodule.mem_top)
  have hF := F.bijective_Y
  have hT := (F.top C hC K').bijective_Y
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · have : (fun _ : Fin 1 ↦ x) = fun _ ↦ y := hF.1 <| hb.1 <| by
      rw [toTop_mapY C hC K', toTop_mapY C hC K', h]
    exact congrFun this 0
  · obtain ⟨t, ht⟩ := hb.2 ((F.top C hC K').mapY fun _ ↦ z)
    obtain ⟨c, rfl⟩ := hF.2 t
    rw [toTop_mapY C hC K'] at ht
    exact ⟨c 0, congrFun (hT.1 ht) 0⟩

/-- The cokernel of `E ⊗ L → E ⊗ L'` on a chart as that on the overlap. -/
noncomputable def topEquivX (hX : IsGoodMod σ.X (u : P) (T.spanX SE SY) (T'.spanX SE SY')) :
    cokernel σ.X (T.spanX SE SY) (T'.spanX SE SY') ≃ₗ[R]
      cokernel σ.X (T.spanX (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier) ⊤)
        (T'.spanX (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier) ⊤) :=
  LinearEquiv.ofBijective _
    (bijective_toTop C hC K.coverX K'.coverX hX (spanX_top K) (spanX_top K'))

/-- The cokernel of `L → L'` on a chart as that on the overlap. -/
noncomputable def topEquivY (hY : IsGoodMod σ.Y (u : P) SY SY') :
    cokernel σ.Y SY SY' ≃ₗ[R] cokernel σ.Y (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier)
      (⊤ : Submodule (⊤ : Subalgebra R P) T'.Y.carrier) :=
  LinearEquiv.ofBijective _ (bijective_toTop C hC K.coverY K'.coverY hY
    (U' := (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier))
    (V' := (⊤ : Submodule (⊤ : Subalgebra R P) T'.Y.carrier))
    (fun _ ↦ Submodule.mem_top) (fun _ ↦ Submodule.mem_top))

/-- The cokernel of `det E ⊗ L → det E ⊗ L'` on a chart as that on the overlap. -/
noncomputable def topEquivZ (hZ : IsGoodMod σ.Z (u : P) (T.spanZ SE SY) (T'.spanZ SE SY')) :
    cokernel σ.Z (T.spanZ SE SY) (T'.spanZ SE SY') ≃ₗ[R]
      cokernel σ.Z (T.spanZ (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier) ⊤)
        (T'.spanZ (⊤ : Submodule (⊤ : Subalgebra R P) S.E.carrier) ⊤) :=
  LinearEquiv.ofBijective _
    (bijective_toTop C hC K.coverZ K'.coverZ hZ (spanZ_top K) (spanZ_top K'))

/-- The functions on the divisor as those on the overlap. -/
noncomputable def topEquivQuot (hY : IsGoodMod σ.Y (u : P) SY SY') :
    (A ⧸ σ.ideal SY SY') ≃ₗ[R] (⊤ : Subalgebra R P) ⧸
      σ.ideal (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier)
        (⊤ : Submodule (⊤ : Subalgebra R P) T'.Y.carrier) :=
  LinearEquiv.ofBijective _ (bijective_idealToTop C hC K K' F hY)

section FrameBasis

variable {d : ℕ} (b : Basis (Fin d) R (A ⧸ σ.ideal SY SY'))

theorem frameBasis_top_Y
    (hY : IsGoodMod σ.Y (u : P) SY SY') :
    (frameBasis b (F.frames K').L).map (topEquivY C hC K K' hY) =
      frameBasis (b.map (topEquivQuot C hC K K' F hY)) ((F.top C hC K').frames K'.top).L := by
  refine Basis.eq_of_apply_eq fun k ↦ (Eq.symm ?_)
  exact map_frameBasis b (b.map (topEquivQuot C hC K K' F hY)) (idealToTop C hC K') (fun _ ↦ rfl)
    (map_zero _) (F.frames K').L ((F.top C hC K').frames K'.top).L (topEquivY C hC K K' hY).toLinearMap
    (fun c ↦ (toTop_mapY C hC K' F c)) k

theorem frameBasis_top_X
    (hY : IsGoodMod σ.Y (u : P) SY SY')
    (hX : IsGoodMod σ.X (u : P) (T.spanX SE SY) (T'.spanX SE SY')) :
    (frameBasis b (F.frames K').E).map (topEquivX C hC K K' hX) =
      frameBasis (b.map (topEquivQuot C hC K K' F hY)) ((F.top C hC K').frames K'.top).E := by
  refine Basis.eq_of_apply_eq fun k ↦ (Eq.symm ?_)
  exact map_frameBasis b (b.map (topEquivQuot C hC K K' F hY)) (idealToTop C hC K') (fun _ ↦ rfl)
    (map_zero _) (F.frames K').E ((F.top C hC K').frames K'.top).E (topEquivX C hC K K' hX).toLinearMap
    (fun c ↦ (toTop_mapX C hC K K' F c)) k

theorem frameBasis_top_Z
    (hY : IsGoodMod σ.Y (u : P) SY SY')
    (hZ : IsGoodMod σ.Z (u : P) (T.spanZ SE SY) (T'.spanZ SE SY')) :
    (frameBasis b (F.frames K').K).map (topEquivZ C hC K K' hZ) =
      frameBasis (b.map (topEquivQuot C hC K K' F hY)) ((F.top C hC K').frames K'.top).K := by
  refine Basis.eq_of_apply_eq fun k ↦ (Eq.symm ?_)
  exact map_frameBasis b (b.map (topEquivQuot C hC K K' F hY)) (idealToTop C hC K') (fun _ ↦ rfl)
    (map_zero _) (F.frames K').K ((F.top C hC K').frames K'.top).K (topEquivZ C hC K K' hZ).toLinearMap
    (fun c ↦ (toTop_mapZ C hC K K' F c)) k

end FrameBasis

section Ratio

theorem ratio_eq_of_eq {X₀ X₁ X₀' X₁' Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ Z₀' Z₁' : Type u}
    [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup X₀'] [AddCommGroup X₁']
    [AddCommGroup Y₀] [AddCommGroup Y₁] [AddCommGroup Y₀'] [AddCommGroup Y₁']
    [AddCommGroup Z₀] [AddCommGroup Z₁] [AddCommGroup Z₀'] [AddCommGroup Z₁']
    [Module R X₀] [Module R X₁] [Module R X₀'] [Module R X₁']
    [Module R Y₀] [Module R Y₁] [Module R Y₀'] [Module R Y₁']
    [Module R Z₀] [Module R Z₁] [Module R Z₀'] [Module R Z₁']
    {dX : X₀ →ₗ[R] X₁} {dX' : X₀' →ₗ[R] X₁'} {dY : Y₀ →ₗ[R] Y₁} {dY' : Y₀' →ₗ[R] Y₁'}
    {dZ : Z₀ →ₗ[R] Z₁} {dZ' : Z₀' →ₗ[R] Z₁'} {IX : Inclusion dX dX'} {IY : Inclusion dY dY'}
    {IZ : Inclusion dZ dZ'} {TX TY TZ TX' TY' TZ' : Type u} [AddCommGroup TX] [AddCommGroup TY]
    [AddCommGroup TZ] [AddCommGroup TX'] [AddCommGroup TY'] [AddCommGroup TZ'] [Module R TX]
    [Module R TY] [Module R TZ] [Module R TX'] [Module R TY'] [Module R TZ']
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra R B] [Algebra R B']
    (PX : IX.Classes TX) (PY : IY.Classes TY) (PZ : IZ.Classes TZ) (PX' : IX.Classes TX')
    (PY' : IY.Classes TY') (PZ' : IZ.Classes TZ') (A' : Resolutions dX dX' dY dY' dZ dZ')
    {d : ℕ} (b : Basis (Fin d) R B) (b' : Basis (Fin d) R B') (Φ : Frames R B TX TY TZ r)
    (Φ' : Frames R B' TX' TY' TZ' r)
    (hE : PX.twistScalar A'.aE A'.bE (frameBasis b Φ.E) =
      PX'.twistScalar A'.aE A'.bE (frameBasis b' Φ'.E))
    (hL : PY.twistScalar A'.aL A'.bL (frameBasis b Φ.L) =
      PY'.twistScalar A'.aL A'.bL (frameBasis b' Φ'.L))
    (hK : PZ.twistScalar A'.aK A'.bK (frameBasis b Φ.K) =
      PZ'.twistScalar A'.aK A'.bK (frameBasis b' Φ'.K)) :
    ratio PX PY PZ A' b Φ = ratio PX' PY' PZ' A' b' Φ' := by
  rw [ratio, ratio, hE, hL, hK]

variable {X₀ X₁ X₀' X₁' Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ Z₀' Z₁' : Type u}
  [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup X₀'] [AddCommGroup X₁']
  [AddCommGroup Y₀] [AddCommGroup Y₁] [AddCommGroup Y₀'] [AddCommGroup Y₁']
  [AddCommGroup Z₀] [AddCommGroup Z₁] [AddCommGroup Z₀'] [AddCommGroup Z₁']
  [Module R X₀] [Module R X₁] [Module R X₀'] [Module R X₁']
  [Module R Y₀] [Module R Y₁] [Module R Y₀'] [Module R Y₁']
  [Module R Z₀] [Module R Z₁] [Module R Z₀'] [Module R Z₁']
  {dX : X₀ →ₗ[R] X₁} {dX' : X₀' →ₗ[R] X₁'} {dY : Y₀ →ₗ[R] Y₁} {dY' : Y₀' →ₗ[R] Y₁'}
  {dZ : Z₀ →ₗ[R] Z₁} {dZ' : Z₀' →ₗ[R] Z₁'}
  {IX : Inclusion dX dX'} {IY : Inclusion dY dY'} {IZ : Inclusion dZ dZ'}
  (PX : IX.Classes (cokernel σ.X (T.spanX SE SY) (T'.spanX SE SY')))
  (PY : IY.Classes (cokernel σ.Y SY SY'))
  (PZ : IZ.Classes (cokernel σ.Z (T.spanZ SE SY) (T'.spanZ SE SY')))
  (hX : IsGoodMod σ.X (u : P) (T.spanX SE SY) (T'.spanX SE SY'))
  (hY : IsGoodMod σ.Y (u : P) SY SY')
  (hZ : IsGoodMod σ.Z (u : P) (T.spanZ SE SY) (T'.spanZ SE SY'))

theorem twistScalar_top_X {d : ℕ} (b : Basis (Fin d) R (A ⧸ σ.ideal SY SY'))
    (x : Res dX) (y : Res dX') :
    (PX.map (topEquivX C hC K K' hX)).twistScalar x y
        (frameBasis (b.map (topEquivQuot C hC K K' F hY)) ((F.top C hC K').frames K'.top).E) =
      PX.twistScalar x y (frameBasis b (F.frames K').E) :=
  (congrArg ((PX.map (topEquivX C hC K K' hX)).twistScalar x y)
    (frameBasis_top_X C hC K K' F b hY hX).symm).trans (PX.twistScalar_map _ x y _)

theorem twistScalar_top_Y {d : ℕ} (b : Basis (Fin d) R (A ⧸ σ.ideal SY SY'))
    (x : Res dY) (y : Res dY') :
    (PY.map (topEquivY C hC K K' hY)).twistScalar x y
        (frameBasis (b.map (topEquivQuot C hC K K' F hY)) ((F.top C hC K').frames K'.top).L) =
      PY.twistScalar x y (frameBasis b (F.frames K').L) :=
  (congrArg ((PY.map (topEquivY C hC K K' hY)).twistScalar x y)
    (frameBasis_top_Y C hC K K' F b hY).symm).trans (PY.twistScalar_map _ x y _)

theorem twistScalar_top_Z {d : ℕ} (b : Basis (Fin d) R (A ⧸ σ.ideal SY SY'))
    (x : Res dZ) (y : Res dZ') :
    (PZ.map (topEquivZ C hC K K' hZ)).twistScalar x y
        (frameBasis (b.map (topEquivQuot C hC K K' F hY)) ((F.top C hC K').frames K'.top).K) =
      PZ.twistScalar x y (frameBasis b (F.frames K').K) :=
  (congrArg ((PZ.map (topEquivZ C hC K K' hZ)).twistScalar x y)
    (frameBasis_top_Z C hC K K' F b hY hZ).symm).trans (PZ.twistScalar_map _ x y _)

/-- The ratio on a chart along whose missing fibre the map is bijective is the ratio on the
overlap. -/
theorem frameRatio_top (A' : Resolutions dX dX' dY dY' dZ dZ') {d : ℕ}
    (b : Basis (Fin d) R (A ⧸ σ.ideal SY SY')) :
    ∃ b' : Basis (Fin d) R ((⊤ : Subalgebra R P) ⧸
        σ.ideal (⊤ : Submodule (⊤ : Subalgebra R P) T.Y.carrier)
          (⊤ : Submodule (⊤ : Subalgebra R P) T'.Y.carrier)),
      frameRatio PX PY PZ K' A' F b =
        frameRatio (PX.map (topEquivX C hC K K' hX)) (PY.map (topEquivY C hC K K' hY))
          (PZ.map (topEquivZ C hC K K' hZ)) K'.top A' (F.top C hC K') b' := by
  refine ⟨b.map (topEquivQuot C hC K K' F hY), ?_⟩
  exact ratio_eq_of_eq _ _ _ _ _ _ A' b _ _ _
    (twistScalar_top_X C hC K K' F PX hX hY b _ _).symm
    (twistScalar_top_Y C hC K K' F PY hY b _ _).symm
    (twistScalar_top_Z C hC K K' F PZ hY hZ b _ _).symm

end Ratio

namespace Map

variable {Q : Charts R P} {E : Bundle Q r} {L L' : Twisted E} (f : Map L L')

theorem clsX_top (h₀ : f.Good₀) (h₁ : f.Good₁) :
    (f.clsX₁ h₁).map (topEquivX Q.zero rfl L.cover₀ L'.cover₀ (f.isGoodMod₀ h₀).1) =
      (f.clsX₀ h₀).map (topEquivX Q.infty rfl L.cover₁ L'.cover₁ (f.isGoodMod₁ h₁).1) :=
  classesFst_map_toTop (f := f.σ.X) _ _ _ _ _ _ _ _

theorem clsY_top (h₀ : f.Good₀) (h₁ : f.Good₁) :
    (f.clsY₁ h₁).map (topEquivY Q.zero rfl L.cover₀ L'.cover₀ (f.isGoodMod₀ h₀).2.1) =
      (f.clsY₀ h₀).map (topEquivY Q.infty rfl L.cover₁ L'.cover₁ (f.isGoodMod₁ h₁).2.1) :=
  classesFst_map_toTop (f := f.σ.Y) _ _ _ _ _ _ _ _

theorem clsZ_top (h₀ : f.Good₀) (h₁ : f.Good₁) :
    (f.clsZ₁ h₁).map (topEquivZ Q.zero rfl L.cover₀ L'.cover₀ (f.isGoodMod₀ h₀).2.2) =
      (f.clsZ₀ h₀).map (topEquivZ Q.infty rfl L.cover₁ L'.cover₁ (f.isGoodMod₁ h₁).2.2) :=
  classesFst_map_toTop (f := f.σ.Z) _ _ _ _ _ _ _ _

/-- The ratios of a map bijective along both fibres agree. -/
theorem frameRatio₀_eq_frameRatio₁ (h₀ : f.Good₀) (h₁ : f.Good₁)
    (A' : Resolutions L.dX L'.dX L.dY L'.dY L.dZ L'.dZ) {d d' : ℕ}
    (F : CokernelFrame f.σ E.E₁ L.Y₁ L'.Y₁) (b : Basis (Fin d) R (Q.infty.ring ⧸ f.σ.ideal L.Y₁ L'.Y₁))
    (F' : CokernelFrame f.σ E.E₀ L.Y₀ L'.Y₀)
    (b' : Basis (Fin d') R (Q.zero.ring ⧸ f.σ.ideal L.Y₀ L'.Y₀)) :
    frameRatio (f.clsX₀ h₀) (f.clsY₀ h₀) (f.clsZ₀ h₀) L'.cover₁ A' F b =
      frameRatio (f.clsX₁ h₁) (f.clsY₁ h₁) (f.clsZ₁ h₁) L'.cover₀ A' F' b' := by
  obtain ⟨e, he⟩ := frameRatio_top Q.infty rfl L.cover₁ L'.cover₁ F (f.clsX₀ h₀) (f.clsY₀ h₀)
    (f.clsZ₀ h₀) (f.isGoodMod₁ h₁).1 (f.isGoodMod₁ h₁).2.1 (f.isGoodMod₁ h₁).2.2 A' b
  obtain ⟨e', he'⟩ := frameRatio_top Q.zero rfl L.cover₀ L'.cover₀ F' (f.clsX₁ h₁) (f.clsY₁ h₁)
    (f.clsZ₁ h₁) (f.isGoodMod₀ h₀).1 (f.isGoodMod₀ h₀).2.1 (f.isGoodMod₀ h₀).2.2 A' b'
  rw [he, he', frameRatio_eq _ _ _ _ A' (F.top Q.infty rfl L'.cover₁)
    (F'.top Q.zero rfl L'.cover₀) e e']
  rw [f.clsX_top h₀ h₁, f.clsY_top h₀ h₁, f.clsZ_top h₀ h₁]
  rfl

end Map

end DetCohomology.Weil
