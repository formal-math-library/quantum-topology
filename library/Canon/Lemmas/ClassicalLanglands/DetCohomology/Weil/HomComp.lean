import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Hom
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Composition and factorisation of changes of base

Changes of base of bundles on two charts compose, with transition one between the resolutions
changed twice and those changed at once, and a change of base to a `T`-algebra factors through
every change of base to `S` when `T` is an `S`-algebra.

## Main definitions

* `DetCohomology.Weil.Twisted.Hom.comp`, `DetCohomology.Weil.Twisted.Hom.factor`.

## Main statements

* `DetCohomology.transition_baseChange_trans`.
* `DetCohomology.Weil.Map.Comm.comp`, `DetCohomology.Weil.Map.Comm.factor`.
-/

open Matrix

universe u

namespace DetCohomology

section Resolution

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]
  {M₀ M₁ N₀ N₁ O₀ O₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup O₀] [AddCommGroup O₁] [Module R M₀] [Module R M₁] [Module R N₀]
  [Module R N₁] [Module S N₀] [Module S N₁] [IsScalarTower R S N₀] [IsScalarTower R S N₁]
  [Module R O₀] [Module R O₁] [Module S O₀] [Module S O₁] [Module T O₀] [Module T O₁]
  [IsScalarTower S T O₀] [IsScalarTower S T O₁] [IsScalarTower R T O₀] [IsScalarTower R T O₁]
  [Module.Projective R M₁] [Module.Projective S N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[S] N₁} {d'' : O₀ →ₗ[T] O₁}
  {j₀ : M₀ →ₗ[R] N₀} {j₁ : M₁ →ₗ[R] N₁} {k₀ : N₀ →ₗ[S] O₀} {k₁ : N₁ →ₗ[S] O₁}
  {l₀ : M₀ →ₗ[R] O₀} {l₁ : M₁ →ₗ[R] O₁}

/-- A resolution changed twice agrees with the one changed at once. -/
theorem transition_baseChange_trans (hj : ∀ m, d' (j₀ m) = j₁ (d m)) (hj₀ : IsBaseChange S j₀)
    (hj₁ : IsBaseChange S j₁) (hk : ∀ m, d'' (k₀ m) = k₁ (d' m)) (hk₀ : IsBaseChange T k₀)
    (hk₁ : IsBaseChange T k₁) (hl : ∀ m, d'' (l₀ m) = l₁ (d m)) (hl₀ : IsBaseChange T l₀)
    (hl₁ : IsBaseChange T l₁) (e₀ : ∀ m, l₀ m = k₀ (j₀ m)) (e₁ : ∀ m, l₁ m = k₁ (j₁ m))
    (a : Res d) :
    transition ((a.baseChange hj hj₀ hj₁).baseChange hk hk₀ hk₁) (a.baseChange hl hl₀ hl₁) = 1 := by
  have hd : ((a.1.cx.map (algebraMap R S)).map (algebraMap S T)).d =
      (a.1.cx.map (algebraMap R T)).d := by
    ext i j
    exact (IsScalarTower.algebraMap_apply R S T _).symm
  have hlift : Approx.IsLift ((a.baseChange hj hj₀ hj₁).baseChange hk hk₀ hk₁).1
      (a.baseChange hl hl₀ hl₁).1 ⟨1, 1, by rw [Matrix.mul_one, Matrix.one_mul]; exact hd.symm⟩
      0 := by
    constructor
    · intro x
      simp only [one_mulVec, LinearMap.zero_apply, add_zero]
      refine LinearMap.congr_fun (ext_single fun i => ?_) x
      simp [ofColumns_single, e₀]
    · intro y
      simp only [one_mulVec, LinearMap.zero_apply, map_zero, add_zero]
      refine LinearMap.congr_fun (ext_single fun i => ?_) y
      simp [ofColumns_single, e₁]
  rw [← det_eq_transition hlift]
  exact TwoTerm.Hom.det_eq_one_of_eq hd _ rfl rfl

end Resolution

namespace Weil

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]
  {P P' P'' : Type u} [CommRing P] [Algebra R P] [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P'] [CommRing P''] [Algebra T P''] [Algebra S P''] [Algebra R P'']
  [IsScalarTower R T P''] [IsScalarTower S T P''] [IsScalarTower R S P'']

section Comp

variable {φ : P →ₐ[R] P'} {φ' : P' →ₐ[S] P''}

omit [Algebra R S] [IsScalarTower R S T] [Algebra R T] in
theorem Spans.comp {M M' M'' : Type u} [AddCommGroup M'] [Module S M'] [AddCommGroup M'']
    [Module S M''] [Module T M''] [IsScalarTower S T M''] {j : M → M'} (k : M' →ₗ[S] M'')
    {U : Set M} {U' : Set M'} {U'' : Set M''} (h : Spans S j U U') (h' : Spans T k U' U'') :
    Spans T (fun x ↦ k (j x)) U U'' where
  mapsTo x hx := h'.mapsTo _ (h.mapsTo x hx)
  mem_span y hy := by
    refine (Submodule.span_le (p := Submodule.span T ((fun x ↦ k (j x)) '' U))).2 ?_
      (h'.mem_span y hy)
    rintro _ ⟨x, hx, rfl⟩
    have hx' := h.mem_span x hx
    clear hx
    show k x ∈ Submodule.span T ((fun x ↦ k (j x)) '' U)
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [map_smul, ← algebraMap_smul T c]
      exact Submodule.smul_mem _ _ ha

/-- The composite of two maps over changes of base. -/
def BaseMap.comp {M : Obj P} {M' : Obj P'} {M'' : Obj P''} (j : BaseMap S φ M M')
    (k : BaseMap T φ' M' M'') : BaseMap T ((φ'.restrictScalars R).comp φ) M M'' where
  toLin := (k.toLin.restrictScalars R).comp j.toLin
  map_smul p x := by
    show k.toLin (j.toLin (p • x)) = φ' (φ p) • k.toLin (j.toLin x)
    rw [j.map_smul, k.map_smul]
  isBaseChange := j.isBaseChange.comp k.isBaseChange

variable {r : ℕ} {Q : Charts R P} {Q' : Charts S P'} {Q'' : Charts T P''}

/-- The composite of two changes of base of charts. -/
def Charts.Hom.comp (h : Q.Hom S Q') (h' : Q'.Hom T Q'') : Q.Hom T Q'' where
  φ := (h'.φ.restrictScalars R).comp h.φ
  isBaseChange := by
    have e : ((h'.φ.restrictScalars R).comp h.φ).toLinearMap =
        (h'.φ.toLinearMap.restrictScalars R).comp h.φ.toLinearMap := LinearMap.ext fun _ ↦ rfl
    rw [e]
    exact IsBaseChange.comp h.isBaseChange h'.isBaseChange
  map_t := by simp [h.map_t, h'.map_t]
  zero := h.zero.comp h'.φ.toLinearMap h'.zero
  infty := h.infty.comp h'.φ.toLinearMap h'.infty

variable {h : Q.Hom S Q'} {h' : Q'.Hom T Q''} {E : Bundle Q r} {E' : Bundle Q' r}
  {E'' : Bundle Q'' r}

/-- The composite of two changes of base of bundles. -/
def Bundle.Hom.comp (g : Bundle.Hom h E E') (g' : Bundle.Hom h' E' E'') :
    Bundle.Hom (h.comp h') E E'' where
  mapE := g.mapE.comp g'.mapE
  mapK := g.mapK.comp g'.mapK
  map_α v := by
    show g'.mapK.toLin (g.mapK.toLin (E.S.α v)) = _
    rw [g.map_α, g'.map_α]
    rfl
  zero := g.zero.comp g'.mapE.toLin g'.zero
  infty := g.infty.comp g'.mapE.toLin g'.infty

variable {g : Bundle.Hom h E E'} {g' : Bundle.Hom h' E' E''} {L L₂ : Twisted E}
  {L' L₂' : Twisted E'} {L'' L₂'' : Twisted E''}

/-- The composite of two changes of base of line bundles. -/
def Twisted.Hom.comp (m : Twisted.Hom g L L') (m' : Twisted.Hom g' L' L'') :
    Twisted.Hom (g.comp g') L L'' where
  mapY := m.mapY.comp m'.mapY
  mapX := m.mapX.comp m'.mapX
  mapZ := m.mapZ.comp m'.mapZ
  map_β v y := by
    show m'.mapX.toLin (m.mapX.toLin (L.T.β v y)) = _
    rw [m.map_β, m'.map_β]
    rfl
  map_γ z y := by
    show m'.mapZ.toLin (m.mapZ.toLin (L.T.γ z y)) = _
    rw [m.map_γ, m'.map_γ]
    rfl
  zero := m.zero.comp m'.mapY.toLin m'.zero
  infty := m.infty.comp m'.mapY.toLin m'.infty

theorem Map.Comm.comp {m : Twisted.Hom g L L'} {m₂ : Twisted.Hom g L₂ L₂'}
    {m' : Twisted.Hom g' L' L''} {m₂' : Twisted.Hom g' L₂' L₂''} {f : Map L L₂}
    {f' : Map L' L₂'} {f'' : Map L'' L₂''} (hc : Map.Comm m m₂ f f')
    (hc' : Map.Comm m' m₂' f' f'') : Map.Comm (m.comp m') (m₂.comp m₂') f f'' :=
  ⟨fun x ↦ by show m₂'.mapY.toLin _ = _; rw [hc.Y, hc'.Y]; rfl,
    fun x ↦ by show m₂'.mapX.toLin _ = _; rw [hc.X, hc'.X]; rfl,
    fun x ↦ by show m₂'.mapZ.toLin _ = _; rw [hc.Z, hc'.Z]; rfl⟩

theorem Twisted.Hom.transition_resX (m : Twisted.Hom g L L') (m' : Twisted.Hom g' L' L'')
    (a : Res L.dX) : transition (m'.resX (m.resX a)) ((m.comp m').resX a) = 1 :=
  haveI := Q.free
  haveI := Q'.free
  haveI := L.cover₀.coverX.projective
  haveI := L'.cover₀.coverX.projective
  transition_baseChange_trans (cech_cechMap _ _) m.isBaseChange_cochainX m.mapX.isBaseChange
    (cech_cechMap _ _) m'.isBaseChange_cochainX m'.mapX.isBaseChange (cech_cechMap _ _)
    (m.comp m').isBaseChange_cochainX (m.comp m').mapX.isBaseChange (fun _ ↦ rfl) (fun _ ↦ rfl) a

theorem Twisted.Hom.transition_resY (m : Twisted.Hom g L L') (m' : Twisted.Hom g' L' L'')
    (a : Res L.dY) : transition (m'.resY (m.resY a)) ((m.comp m').resY a) = 1 :=
  haveI := Q.free
  haveI := Q'.free
  haveI := L.cover₀.coverY.projective
  haveI := L'.cover₀.coverY.projective
  transition_baseChange_trans (cech_cechMap _ _) m.isBaseChange_cochainY m.mapY.isBaseChange
    (cech_cechMap _ _) m'.isBaseChange_cochainY m'.mapY.isBaseChange (cech_cechMap _ _)
    (m.comp m').isBaseChange_cochainY (m.comp m').mapY.isBaseChange (fun _ ↦ rfl) (fun _ ↦ rfl) a

theorem Twisted.Hom.transition_resZ (m : Twisted.Hom g L L') (m' : Twisted.Hom g' L' L'')
    (a : Res L.dZ) : transition (m'.resZ (m.resZ a)) ((m.comp m').resZ a) = 1 :=
  haveI := Q.free
  haveI := Q'.free
  haveI := L.cover₀.coverZ.projective
  haveI := L'.cover₀.coverZ.projective
  transition_baseChange_trans (cech_cechMap _ _) m.isBaseChange_cochainZ m.mapZ.isBaseChange
    (cech_cechMap _ _) m'.isBaseChange_cochainZ m'.mapZ.isBaseChange (cech_cechMap _ _)
    (m.comp m').isBaseChange_cochainZ (m.comp m').mapZ.isBaseChange (fun _ ↦ rfl) (fun _ ↦ rfl) a

end Comp

section Factor

variable {φ : P →ₐ[R] P'} {φ'' : P →ₐ[R] P''}

/-- A linear map out of a change of base has the images of the source as a spanning set. -/
theorem span_range_eq_top {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [Module S M'] [IsScalarTower R S M'] {j : M →ₗ[R] M'} (h : IsBaseChange S j) :
    Submodule.span S (Set.range j) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  refine h.inductionOn x (· ∈ Submodule.span S (Set.range j)) (zero_mem _)
    (fun m ↦ Submodule.subset_span ⟨m, rfl⟩) (fun c _ hc ↦ Submodule.smul_mem _ c hc)
    fun _ _ ha hb ↦ add_mem ha hb

omit [Algebra R S] [Algebra R T] [IsScalarTower R S T] in
theorem Spans.factor {M M' M'' : Type u} [AddCommGroup M] [AddCommGroup M'] [Module R M]
    [Module R M'] [Module S M'] [AddCommGroup M''] [Module R M''] [Module S M''] [Module T M'']
    [IsScalarTower S T M''] {j : M →ₗ[R] M'} {l : M →ₗ[R] M''} (k : M' →ₗ[S] M'')
    (hk : ∀ x, k (j x) = l x) {U : Set M} {U' : Set M'} {A'' : Type u} [Semiring A'']
    [Module A'' M''] [SMul T A''] [IsScalarTower T A'' M''] {U'' : Submodule A'' M''}
    (h : Spans S j U U') (h'' : Spans T l U (U'' : Set M'')) :
    Spans T k U' (U'' : Set M'') where
  mapsTo x hx := by
    refine (Submodule.span_le (p := ((U''.restrictScalars T).restrictScalars S).comap k)).2 ?_
      (h.mem_span x hx)
    rintro _ ⟨w, hw, rfl⟩
    show k (j w) ∈ U''
    rw [hk]
    exact h''.mapsTo w hw
  mem_span y hy := by
    refine Submodule.span_mono ?_ (h''.mem_span y hy)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨j w, h.mapsTo w hw, hk w⟩

/-- The ring map through which a change of base of rings factors. -/
noncomputable def factorRing (hφ : IsBaseChange S φ.toLinearMap) (φ'' : P →ₐ[R] P'') :
    P' →ₐ[S] P'' :=
  AlgHom.ofLinearMap (hφ.lift φ''.toLinearMap)
    (by
      have h := hφ.lift_eq φ''.toLinearMap (1 : P)
      simp only [AlgHom.toLinearMap_apply, map_one] at h
      exact h)
    fun x y ↦ by
      have key : (hφ.lift φ''.toLinearMap).comp (LinearMap.mul S P' |>.flip y) =
          (LinearMap.mul S P'').flip (hφ.lift φ''.toLinearMap y) ∘ₗ hφ.lift φ''.toLinearMap := by
        refine hφ.algHom_ext _ _ fun p ↦ ?_
        have key' : (hφ.lift φ''.toLinearMap).comp (LinearMap.mul S P' (φ.toLinearMap p)) =
            (LinearMap.mul S P'' (hφ.lift φ''.toLinearMap (φ.toLinearMap p))).comp
              (hφ.lift φ''.toLinearMap) := by
          refine hφ.algHom_ext _ _ fun q ↦ ?_
          simp only [LinearMap.comp_apply, LinearMap.mul_apply', hφ.lift_eq]
          simp only [AlgHom.toLinearMap_apply, ← map_mul]
          exact hφ.lift_eq φ''.toLinearMap (p * q)
        exact LinearMap.congr_fun key' y
      exact LinearMap.congr_fun key x

theorem factorRing_apply (hφ : IsBaseChange S φ.toLinearMap) (φ'' : P →ₐ[R] P'') (p : P) :
    factorRing hφ φ'' (φ p) = φ'' p :=
  hφ.lift_eq _ p

/-- The map through which a map over a change of base factors. -/
noncomputable def BaseMap.factor (hφ : IsBaseChange S φ.toLinearMap) {M : Obj P} {M' : Obj P'}
    {M'' : Obj P''} (j : BaseMap S φ M M') (l : BaseMap T φ'' M M'') :
    BaseMap T (factorRing hφ φ'') M' M'' where
  toLin := j.isBaseChange.lift l.toLin
  map_smul p x := by
    let κ := j.isBaseChange.lift l.toLin
    have key : κ.comp ((LinearMap.lsmul P' M'.carrier |>.restrictScalars₁₂ S S).flip x) =
        ((LinearMap.lsmul P'' M''.carrier |>.restrictScalars₁₂ S S).flip (κ x)).comp
          (factorRing hφ φ'').toLinearMap := by
      refine hφ.algHom_ext _ _ fun p ↦ ?_
      have key' : κ.comp (LinearMap.lsmul P' M'.carrier (φ p) |>.restrictScalars S) =
          (LinearMap.lsmul P'' M''.carrier (φ'' p) |>.restrictScalars S).comp κ := by
        refine j.isBaseChange.algHom_ext _ _ fun y ↦ ?_
        simp [κ, ← j.map_smul, l.map_smul, IsBaseChange.lift_eq]
      simpa [factorRing_apply] using LinearMap.congr_fun key' x
    simpa [κ] using LinearMap.congr_fun key p
  isBaseChange := by
    refine IsBaseChange.of_comp j.isBaseChange ?_
    convert l.isBaseChange
    exact LinearMap.ext fun x ↦ j.isBaseChange.lift_eq _ x

theorem BaseMap.factor_apply (hφ : IsBaseChange S φ.toLinearMap) {M : Obj P} {M' : Obj P'}
    {M'' : Obj P''} (j : BaseMap S φ M M') (l : BaseMap T φ'' M M'') (x : M.carrier) :
    (j.factor hφ l).toLin (j.toLin x) = l.toLin x :=
  j.isBaseChange.lift_eq _ x

variable {r : ℕ} {Q : Charts R P} {Q' : Charts S P'} {Q'' : Charts T P''}

/-- The change of base of charts through which another factors. -/
noncomputable def Charts.Hom.factor (h : Q.Hom S Q') (h'' : Q.Hom T Q'') : Q'.Hom T Q'' where
  φ := factorRing h.isBaseChange h''.φ
  isBaseChange := by
    refine IsBaseChange.of_comp h.isBaseChange ?_
    convert h''.isBaseChange
    exact LinearMap.ext fun x ↦ factorRing_apply _ _ x
  map_t := by rw [← h.map_t, factorRing_apply, h''.map_t]
  zero := Spans.factor (j := h.φ.toLinearMap) (l := h''.φ.toLinearMap)
    (factorRing h.isBaseChange h''.φ).toLinearMap (factorRing_apply _ _)
    (U'' := Q''.zero.ring.toSubmodule) h.zero h''.zero
  infty := Spans.factor (j := h.φ.toLinearMap) (l := h''.φ.toLinearMap)
    (factorRing h.isBaseChange h''.φ).toLinearMap (factorRing_apply _ _)
    (U'' := Q''.infty.ring.toSubmodule) h.infty h''.infty

variable {h : Q.Hom S Q'} {h'' : Q.Hom T Q''} {E : Bundle Q r} {E' : Bundle Q' r}
  {E'' : Bundle Q'' r}

/-- The change of base of bundles through which another factors. -/
noncomputable def Bundle.Hom.factor (g : Bundle.Hom h E E') (g'' : Bundle.Hom h'' E E'') :
    Bundle.Hom (h.factor h'') E' E'' where
  mapE := g.mapE.factor h.isBaseChange g''.mapE
  mapK := g.mapK.factor h.isBaseChange g''.mapK
  map_α v := by
    let k := (g.mapK.factor h.isBaseChange g''.mapK).toLin
    let e := (g.mapE.factor h.isBaseChange g''.mapE).toLin
    have key : k.compMultilinearMap (E'.S.α.toMultilinearMap.restrictScalars S) =
        (E''.S.α.toMultilinearMap.restrictScalars S).compLinearMap fun _ ↦ e := by
      refine MultilinearMap.ext_of_span_eq_top (g := fun _ x ↦ g.mapE.toLin x)
        (fun _ ↦ span_range_eq_top g.mapE.isBaseChange) fun w ↦ ?_
      show k (E'.S.α fun i ↦ g.mapE.toLin (w i)) = E''.S.α fun i ↦ e (g.mapE.toLin (w i))
      simp only [k, e, ← g.map_α, BaseMap.factor_apply, g''.map_α]
    exact MultilinearMap.congr_fun key v
  zero := Spans.factor _ (g.mapE.factor_apply h.isBaseChange g''.mapE) g.zero g''.zero
  infty := Spans.factor _ (g.mapE.factor_apply h.isBaseChange g''.mapE) g.infty g''.infty

variable {g : Bundle.Hom h E E'} {g'' : Bundle.Hom h'' E E''} {L L₂ : Twisted E}
  {L' L₂' : Twisted E'} {L'' L₂'' : Twisted E''}

theorem ext₂ {M N M' N' O : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
    [AddCommGroup N'] [AddCommGroup O] [Module R M] [Module R N] [Module R M'] [Module R N']
    [Module S M'] [Module S N'] [IsScalarTower R S M'] [IsScalarTower R S N'] [Module S O]
    {j : M →ₗ[R] M'} {k : N →ₗ[R] N'} (hj : IsBaseChange S j) (hk : IsBaseChange S k)
    {B B' : M' →ₗ[S] N' →ₗ[S] O} (h : ∀ x y, B (j x) (k y) = B' (j x) (k y)) (x : M') (y : N') :
    B x y = B' x y := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (hj.algHom_ext B B' fun x ↦ ?_) x) y
  exact hk.algHom_ext _ _ (h x)

/-- The change of base of line bundles through which another factors. -/
noncomputable def Twisted.Hom.factor (m : Twisted.Hom g L L') (m'' : Twisted.Hom g'' L L'') :
    Twisted.Hom (g.factor g'') L' L'' where
  mapY := m.mapY.factor h.isBaseChange m''.mapY
  mapX := m.mapX.factor h.isBaseChange m''.mapX
  mapZ := m.mapZ.factor h.isBaseChange m''.mapZ
  map_β := ext₂ g.mapE.isBaseChange m.mapY.isBaseChange
    (B := (L'.T.β.restrictScalars₁₂ S S).compr₂ (m.mapX.factor h.isBaseChange m''.mapX).toLin)
    (B' := (L''.T.β.restrictScalars₁₂ S S).compl₁₂ (g.factor g'').mapE.toLin
      (m.mapY.factor h.isBaseChange m''.mapY).toLin) fun x y ↦ by
        show (m.mapX.factor h.isBaseChange m''.mapX).toLin (L'.T.β _ _) =
          L''.T.β ((g.mapE.factor h.isBaseChange g''.mapE).toLin _)
            ((m.mapY.factor h.isBaseChange m''.mapY).toLin _)
        rw [← m.map_β, BaseMap.factor_apply, BaseMap.factor_apply, BaseMap.factor_apply,
          m''.map_β]
  map_γ := ext₂ g.mapK.isBaseChange m.mapY.isBaseChange
    (B := (L'.T.γ.restrictScalars₁₂ S S).compr₂ (m.mapZ.factor h.isBaseChange m''.mapZ).toLin)
    (B' := (L''.T.γ.restrictScalars₁₂ S S).compl₁₂ (g.factor g'').mapK.toLin
      (m.mapY.factor h.isBaseChange m''.mapY).toLin) fun x y ↦ by
        show (m.mapZ.factor h.isBaseChange m''.mapZ).toLin (L'.T.γ _ _) =
          L''.T.γ ((g.mapK.factor h.isBaseChange g''.mapK).toLin _)
            ((m.mapY.factor h.isBaseChange m''.mapY).toLin _)
        rw [← m.map_γ, BaseMap.factor_apply, BaseMap.factor_apply, BaseMap.factor_apply,
          m''.map_γ]
  zero := Spans.factor _ (m.mapY.factor_apply h.isBaseChange m''.mapY) m.zero m''.zero
  infty := Spans.factor _ (m.mapY.factor_apply h.isBaseChange m''.mapY) m.infty m''.infty

theorem Map.Comm.factor {m : Twisted.Hom g L L'} {m₂ : Twisted.Hom g L₂ L₂'}
    {m'' : Twisted.Hom g'' L L''} {m₂'' : Twisted.Hom g'' L₂ L₂''} {f : Map L L₂}
    {f' : Map L' L₂'} {f'' : Map L'' L₂''} (hc : Map.Comm m m₂ f f')
    (hc'' : Map.Comm m'' m₂'' f f'') : Map.Comm (m.factor m'') (m₂.factor m₂'') f' f'' := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine LinearMap.congr_fun (m.mapY.isBaseChange.algHom_ext
      ((m₂.factor m₂'').mapY.toLin.comp (f'.σ.Y.restrictScalars S))
      ((f''.σ.Y.restrictScalars S).comp (m.factor m'').mapY.toLin) fun y ↦ ?_) x
    show (m₂.mapY.factor h.isBaseChange m₂''.mapY).toLin (f'.σ.Y _) =
      f''.σ.Y ((m.mapY.factor h.isBaseChange m''.mapY).toLin _)
    rw [← hc.Y, BaseMap.factor_apply, BaseMap.factor_apply, hc''.Y]
  · refine LinearMap.congr_fun (m.mapX.isBaseChange.algHom_ext
      ((m₂.factor m₂'').mapX.toLin.comp (f'.σ.X.restrictScalars S))
      ((f''.σ.X.restrictScalars S).comp (m.factor m'').mapX.toLin) fun y ↦ ?_) x
    show (m₂.mapX.factor h.isBaseChange m₂''.mapX).toLin (f'.σ.X _) =
      f''.σ.X ((m.mapX.factor h.isBaseChange m''.mapX).toLin _)
    rw [← hc.X, BaseMap.factor_apply, BaseMap.factor_apply, hc''.X]
  · refine LinearMap.congr_fun (m.mapZ.isBaseChange.algHom_ext
      ((m₂.factor m₂'').mapZ.toLin.comp (f'.σ.Z.restrictScalars S))
      ((f''.σ.Z.restrictScalars S).comp (m.factor m'').mapZ.toLin) fun y ↦ ?_) x
    show (m₂.mapZ.factor h.isBaseChange m₂''.mapZ).toLin (f'.σ.Z _) =
      f''.σ.Z ((m.mapZ.factor h.isBaseChange m''.mapZ).toLin _)
    rw [← hc.Z, BaseMap.factor_apply, BaseMap.factor_apply, hc''.Z]

end Factor

end Weil

end DetCohomology
