import Canon.Bordism.Higher.Structured

/-!
# Shifting a structured simplex by one coordinate of the ambient space

A family of bordisms with an `(X, E)`-structure embedded in `ℝ^r × ℝ^d` can be moved into
`ℝ^(r+1) × ℝ^d` by the affine map that puts a new coordinate, with a constant value `a`, in
front of the coordinates of `ℝ^r`.  The image is again a family of structured bordisms: its
vertical tangent spaces are those of the given family with the coordinate `0` put in front, and
the structure is carried along.  In `ℝ^∞` the graph of the new family is the image of the graph
of the given one under the shift of sequences that puts `a` in front of the point and `0` in
front of the vector.

The shift with `a = 1` moves every bordism into the open half-space of `ℝ^∞` where the first
coordinate is positive; this is how the bordisms without boundary are included among the
bordisms with coloured boundary (`Canon.Bordism.Higher.ColouredBoundary`).

## Main definitions

* `HigherBord.shiftInf a`: the shift of sequences that puts `a` in front.
* `HigherBord.GraphInf.shift a`: the induced map of graph spaces.
* `HigherBord.PBordSimplex.shift a σ`, `HigherBord.StrSimplex.shift a σ`: the shifted simplices.

## Main results

* `HigherBord.StrSimplex.graphInf_shift`: the graph of the shifted simplex is the image of the
  graph under `GraphInf.shift a`.
-/

open scoped ContDiff
open Bundle

namespace HigherBord

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A vector of `ℝ^(c+1)` with first entry `s` and other entries `b` vanishes exactly when `s`
and `b` vanish. -/
theorem finCons_eq_zero_iff {c : ℕ} (s : ℝ) (b : Fin c → ℝ) :
    (Fin.cons s b : Fin (c + 1) → ℝ) = 0 ↔ s = 0 ∧ b = 0 := by
  constructor
  · intro h0
    exact ⟨by simpa using congrFun h0 0, funext fun i => by simpa using congrFun h0 i.succ⟩
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h1
    · simpa using congrFun h2 i

/-- Adding a coordinate with a prescribed value.  Let `L : E' → E` be a continuous linear map
with a section `j`, and `φ` a continuous linear functional on `E'` that vanishes on the image of
`j` and takes the value one at a vector `u` of the kernel of `L`.  Then submersivity of `M` at
`L x'` passes to the part of the preimage of `M` where `φ` takes the value `a`. -/
theorem IsSubmersiveOnAt.preimage_inter_level {d : ℕ} {M : Set E} (L : E' →L[ℝ] E)
    (φ : E' →L[ℝ] ℝ) (a : ℝ) (j : E → E') (hj : ∀ e, L (j e) = e) (hφj : ∀ e, φ (j e) = 0)
    {u : E'} (hu : L u = 0) (hφu : φ u = 1)
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E + 1) {x' : E'}
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G}
    (h : IsSubmersiveOnAt d M p T (L x')) (hφx : φ x' = a) :
    IsSubmersiveOnAt d (L ⁻¹' M ∩ {e | φ e = a}) (p.comp (L : E' →ₗ[ℝ] E)) T x' := by
  obtain ⟨hxM, c, F, hc, ⟨hF, hs, U, hU, hxU, hMU⟩, hmaps, hT⟩ := h
  have hd : HasFDerivAt (fun e => (Fin.cons (φ e - a) (F (L e)) : Fin (c + 1) → ℝ))
      (φ.finCons ((fderiv ℝ F (L x')).comp L)) x' :=
    HasFDerivAt.finCons (φ.hasFDerivAt.sub_const a)
      (((hF.differentiable (by simp) _).hasFDerivAt).comp x' L.hasFDerivAt)
  refine ⟨⟨hxM, hφx⟩, c + 1, fun e => Fin.cons (φ e - a) (F (L e)), by omega,
    ⟨?_, ?_, L ⁻¹' U, hU.preimage L.continuous, hxU, ?_⟩, ?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using φ.contDiff.sub contDiff_const
    · simpa using (contDiff_pi.1 (hF.comp L.contDiff)) i
  · rw [hd.fderiv]
    intro y
    obtain ⟨e, he⟩ := hs (Fin.tail y)
    refine ⟨j e + y 0 • u, ?_⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hφj, hφu]
    · simp [hj, hu, he, Fin.tail]
  · ext z
    have := Set.ext_iff.mp hMU (L z)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at this ⊢
    rw [finCons_eq_zero_iff, sub_eq_zero]
    tauto
  · intro e he
    rw [hd.fderiv] at he
    refine hmaps _ (funext fun i => ?_)
    simpa using congrFun he i.succ
  · intro w hw
    obtain ⟨e, he, hpe⟩ := hT w hw
    refine ⟨j e, ?_, by simp [hj, hpe]⟩
    rw [hd.fderiv]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hφj]
    · simp [hj, he]

/-- Adding a coordinate with a prescribed value.  With `L`, `φ`, `j` and `u` as in
`IsSubmersiveOnAt.preimage_inter_level`, at a point of the part of the preimage of `M` where
`φ` takes the value `a`, the tangent space of that part consists of the vectors killed by `φ`
whose images under `L` are tangent to `M`. -/
theorem tangentSpace_preimage_inter_level [CompleteSpace E] [CompleteSpace E'] {M : Set E}
    (L : E' →L[ℝ] E) (φ : E' →L[ℝ] ℝ) (a : ℝ) (j : E → E') (hj : ∀ e, L (j e) = e)
    (hφj : ∀ e, φ (j e) = 0) {u : E'} (hu : L u = 0) (hφu : φ u = 1) {x' : E'}
    (hx : L x' ∈ M) (hφx : φ x' = a) {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M (L x') F) :
    tangentSpace (L ⁻¹' M ∩ {e | φ e = a}) x' =
      (tangentSpace M (L x')).comap (L : E' →ₗ[ℝ] E) ⊓ LinearMap.ker (φ : E' →ₗ[ℝ] ℝ) := by
  obtain ⟨hFs, hs, U, hU, hxU, hMU⟩ := hF
  have hd : HasFDerivAt (fun e => (Fin.cons (φ e - a) (F (L e)) : Fin (c + 1) → ℝ))
      (φ.finCons ((fderiv ℝ F (L x')).comp L)) x' :=
    HasFDerivAt.finCons (φ.hasFDerivAt.sub_const a)
      (((hFs.differentiable (by simp) _).hasFDerivAt).comp x' L.hasFDerivAt)
  have hG : IsLocalEquation (L ⁻¹' M ∩ {e | φ e = a}) x'
      (fun e => (Fin.cons (φ e - a) (F (L e)) : Fin (c + 1) → ℝ)) := by
    refine ⟨?_, ?_, L ⁻¹' U, hU.preimage L.continuous, hxU, ?_⟩
    · rw [contDiff_pi]
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using φ.contDiff.sub contDiff_const
      · simpa using (contDiff_pi.1 (hFs.comp L.contDiff)) i
    · rw [hd.fderiv]
      intro y
      obtain ⟨e, he⟩ := hs (Fin.tail y)
      refine ⟨j e + y 0 • u, ?_⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hφj, hφu]
      · simp [hj, hu, he, Fin.tail]
    · ext z
      have := Set.ext_iff.mp hMU (L z)
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at this ⊢
      rw [finCons_eq_zero_iff, sub_eq_zero]
      tauto
  rw [tangentSpace_eq_ker hG ⟨hx, hφx⟩, tangentSpace_eq_ker ⟨hFs, hs, U, hU, hxU, hMU⟩ hx,
    hd.fderiv]
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · intro h
    have h' : (Fin.cons (φ v) (fderiv ℝ F (L x') (L v)) : Fin (c + 1) → ℝ) = 0 := by
      rw [← h]
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp
    exact ⟨((finCons_eq_zero_iff _ _).1 h').2, ((finCons_eq_zero_iff _ _).1 h').1⟩
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h2
    · simpa using congrFun h1 i

end Level

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-! ### Putting a coordinate in front of `V` -/

/-- The map `ℝ^(r+1) × ℝ^d × |Δ^l|_e → ℝ^r × ℝ^d × |Δ^l|_e` that forgets the first coordinate
of `ℝ^(r+1)`. -/
def Total.tail (x : Total (r + 1) d l) : Total r d l := (fun i => x.1 i.succ, x.2)

/-- The linear map `ℝ^(r+1) × ℝ^d × ℝ^(l+1) → ℝ^r × ℝ^d × ℝ^(l+1)` that forgets the first
coordinate of `ℝ^(r+1)`. -/
def Ambient.tail (r d l : ℕ) : Ambient (r + 1) d l →L[ℝ] Ambient r d l :=
  (Pi.compRightL ℝ (fun _ => ℝ) Fin.succ).prodMap
    (ContinuousLinearMap.id ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))

/-- The first coordinate of `ℝ^(r+1)` as a linear functional on `ℝ^(r+1) × ℝ^d × ℝ^(l+1)`. -/
def Ambient.firstCoord (r d l : ℕ) : Ambient (r + 1) d l →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp
    (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))

/-- Forgetting the first coordinate is continuous. -/
theorem Total.continuous_tail : Continuous (Total.tail (r := r) (d := d) (l := l)) :=
  (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd

/-- The image in the ambient space of the set of points with first coordinate `a` that a set
`M` contains after the first coordinate is forgotten. -/
theorem Total.image_tail_preimage (a : ℝ) (M : Set (Total r d l)) :
    Total.toAmbient '' {x : Total (r + 1) d l | x.tail ∈ M ∧ x.1 0 = a} =
      Ambient.tail r d l ⁻¹' (Total.toAmbient '' M) ∩
        {e | Ambient.firstCoord r d l e = a} := by
  ext e
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨x.tail, hx, rfl⟩, hx0⟩
  · rintro ⟨⟨y, hy, hye⟩, he0⟩
    have h1 : y.1 = fun i => e.1 i.succ := congrArg Prod.fst hye
    have h2 : (y.2.1, y.2.2.1) = e.2 := congrArg Prod.snd hye
    refine ⟨(e.1, y.2), ⟨?_, he0⟩, Prod.ext rfl h2⟩
    have : Total.tail (e.1, y.2) = y := Prod.ext h1.symm rfl
    exact this ▸ hy

/-- Submersivity is kept when a coordinate with a constant value is put in front of `V`. -/
theorem IsSubmersiveOnAt.tail (a : ℝ) {c : ℕ} {M : Set (Total r d l)} {G : Type*}
    [AddCommGroup G] [Module ℝ G] {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G}
    {x : Total (r + 1) d l}
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) p T x.tail.toAmbient) (hx : x.1 0 = a) :
    IsSubmersiveOnAt c
      (Total.toAmbient '' {x : Total (r + 1) d l | x.tail ∈ M ∧ x.1 0 = a})
      (p.comp (Ambient.tail r d l : Ambient (r + 1) d l →ₗ[ℝ] Ambient r d l)) T
      x.toAmbient := by
  rw [Total.image_tail_preimage]
  refine IsSubmersiveOnAt.preimage_inter_level (Ambient.tail r d l) (Ambient.firstCoord r d l) a
    (fun e => (Fin.cons 0 e.1, e.2)) (fun e => ?_) (fun e => ?_)
    (u := (Pi.single 0 1, 0)) ?_ ?_ ?_ h (by simpa [Ambient.firstCoord, Total.toAmbient] using hx)
  · refine Prod.ext (funext fun i => ?_) rfl
    simp [Ambient.tail]
  · simp [Ambient.firstCoord]
  · refine Prod.ext (funext fun i => ?_) rfl
    simp [Ambient.tail, Fin.succ_ne_zero]
  · simp [Ambient.firstCoord]
  · rw [finrank_ambient, finrank_ambient]
    omega

/-- Putting a coordinate with a constant value in front of `V` keeps the image in `V`
bounded. -/
theorem PBordSimplex.shift_isBounded (a : ℝ) (σ : PBordSimplex r n d k l) :
    Bornology.IsBounded (Prod.fst ''
      {x : Total (r + 1) d l | x.tail ∈ σ.M ∧ x.1 0 = a}) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨max C |a|, ?_⟩
  rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (abs_nonneg a))).2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [hx0, Real.norm_eq_abs]
    exact le_max_right C |a|
  · exact ((norm_le_pi_norm (Total.tail x).1 i).trans (hC _ ⟨_, hx, rfl⟩)).trans
      (le_max_left C |a|)

/-- Putting a coordinate with a constant value in front of `V` keeps the manifold closed in `V`
times the family of boxes. -/
theorem PBordSimplex.shift_isClosed (a : ℝ) (σ : PBordSimplex r n d k l)
    (x : Total (r + 1) d l)
    (hx : x ∈ closure {x : Total (r + 1) d l | x.tail ∈ σ.M ∧ x.1 0 = a})
    (hbox : x.2 ∈ boxFamily σ.I) : x.tail ∈ σ.M ∧ x.1 0 = a := by
  have h1 : x.tail ∈ closure σ.M :=
    Total.continuous_tail.closure_preimage_subset σ.M (closure_mono (fun y hy => hy.1) hx)
  have h2 : x.1 0 = a :=
    closure_minimal (fun y hy => hy.2)
      (isClosed_eq ((continuous_apply (0 : Fin (r + 1))).comp continuous_fst) continuous_const) hx
  exact ⟨σ.isClosed _ h1 hbox, h2⟩

/-- A family of bordisms embedded in `ℝ^r × ℝ^d`, moved into `ℝ^(r+1) × ℝ^d` by the affine map
that puts a new coordinate with the constant value `a` in front of the coordinates of `ℝ^r`. -/
def PBordSimplex.shift (a : ℝ) (σ : PBordSimplex r n d k l) : PBordSimplex (r + 1) n d k l where
  I := σ.I
  M := {x | x.tail ∈ σ.M ∧ x.1 0 = a}
  subset_box _ hx := σ.subset_box _ hx.1
  isBounded := σ.shift_isBounded a
  isClosed := σ.shift_isClosed a
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (σ.shift_isBounded a) (σ.shift_isClosed a) hK hKc
  submersion _ hx := (σ.submersion _ hx.1).tail a hx.2
  cut_submersive i j _ hx h1 h2 := (σ.cut_submersive i j _ hx.1 h1 h2).tail a hx.2

/-- A vector is vertical at a point of a shifted family of bordisms exactly when its first
coordinate in `ℝ^(r+1)` vanishes and the vector of its other coordinates is vertical for the
given family. -/
theorem PBordSimplex.mem_verticalSpace_shift (a : ℝ) (σ : PBordSimplex r n d k l)
    {x : Total (r + 1) d l} (hx : x ∈ (σ.shift a).M) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace (σ.shift a).M x ↔
      ((fun i => v.1 i.succ, v.2) : (Fin r → ℝ) × (Fin d → ℝ)) ∈
        verticalSpace σ.M x.tail ∧ v.1 0 = 0 := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx.1
  have hM : Total.toAmbient '' (σ.shift a).M =
      Ambient.tail r d l ⁻¹' (Total.toAmbient '' σ.M) ∩
        {e | Ambient.firstCoord r d l e = a} := Total.image_tail_preimage a σ.M
  have hxM : Ambient.tail r d l x.toAmbient ∈ Total.toAmbient '' σ.M :=
    ⟨x.tail, hx.1, rfl⟩
  have hx0 : Ambient.firstCoord r d l x.toAmbient = a := hx.2
  have hT := tangentSpace_preimage_inter_level (Ambient.tail r d l) (Ambient.firstCoord r d l) a
    (fun e => (Fin.cons 0 e.1, e.2))
    (fun e => Prod.ext (funext fun i => by simp [Ambient.tail]) rfl)
    (fun e => by simp [Ambient.firstCoord])
    (u := (Pi.single 0 1, 0))
    (Prod.ext (funext fun i => by simp [Ambient.tail, Fin.succ_ne_zero]) rfl)
    (by simp [Ambient.firstCoord]) hxM hx0 hF
  unfold verticalSpace
  rw [hM, hT]
  simp only [Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker]
  rfl

/-- Forgetting the first coordinate of `ℝ^(r+1)` identifies the vertical tangent space of a
shifted family with that of the given family. -/
noncomputable def PBordSimplex.verticalSpaceShift (a : ℝ) (σ : PBordSimplex r n d k l)
    (x : (σ.shift a).M) :
    verticalSpace (σ.shift a).M x ≃ₗ[ℝ] verticalSpace σ.M x.1.tail where
  toFun v := ⟨(fun i => v.1.1 i.succ, v.1.2),
    ((σ.mem_verticalSpace_shift a x.2 v.1).1 v.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨(Fin.cons 0 w.1.1, w.1.2),
    (σ.mem_verticalSpace_shift a x.2 _).2 ⟨by simp, by simp⟩⟩
  left_inv v := Subtype.ext (Prod.ext (funext fun i => Fin.cases
    (by simpa using ((σ.mem_verticalSpace_shift a x.2 v.1).1 v.2).2.symm) (fun i => by simp) i)
    rfl)
  right_inv w := Subtype.ext (Prod.ext (funext fun i => by simp) rfl)

/-! ### The shift in `ℝ^∞` -/

/-- The shift of sequences that puts the real number `a` in front: the sequence
`(a, v 0, v 1, …)`. -/
def shiftInf (a : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | i + 1 => v i

/-- The shift of sequences is injective. -/
theorem shiftInf_injective (a : ℝ) : Function.Injective (shiftInf a) := fun _ _ h =>
  funext fun i => congrFun h (i + 1)

/-- Extension by zero of a vector of `ℝ^(r+1)` with first coordinate `a` is the shift by `a` of
the extension by zero of the vector of its other coordinates. -/
theorem extendZero_eq_shiftInf (v : Fin (r + 1) → ℝ) {a : ℝ} (hv : v 0 = a) :
    extendZero (r + 1) v = shiftInf a (extendZero r fun i => v i.succ) := by
  funext i
  cases i with
  | zero =>
    simp only [extendZero, shiftInf, Nat.zero_lt_succ, dif_pos]
    exact hv
  | succ i =>
    simp only [extendZero, shiftInf]
    by_cases h : i < r
    · rw [dif_pos h, dif_pos (Nat.succ_lt_succ h)]
      rfl
    · rw [dif_neg h, dif_neg (fun h' => h (Nat.lt_of_succ_lt_succ h'))]

variable {X : Type} {F : Type} {E : X → Type}

/-- The map of graph spaces induced by the shift of sequences that puts `a` in front of the
point: the vector is shifted with `0` in front, and the point of the total space is kept. -/
def GraphInf.shift (a : ℝ) (z : GraphInf F E d l) : GraphInf F E d l :=
  (((shiftInf a z.1.1.1, z.1.1.2), (shiftInf 0 z.1.2.1, z.1.2.2)), z.2)

/-- The shift of graph spaces is injective. -/
theorem GraphInf.shift_injective (a : ℝ) :
    Function.Injective (GraphInf.shift (F := F) (E := E) (d := d) (l := l) a) := by
  rintro ⟨⟨⟨v, t⟩, ⟨w, s⟩⟩, e⟩ ⟨⟨⟨v', t'⟩, ⟨w', s'⟩⟩, e'⟩ h
  simp only [GraphInf.shift, Prod.mk.injEq] at h
  obtain ⟨⟨⟨hv, ht⟩, hw, hs⟩, he⟩ := h
  rw [shiftInf_injective a hv, shiftInf_injective 0 hw, ht, hs, he]

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A structured simplex embedded in `ℝ^r × ℝ^d`, moved into `ℝ^(r+1) × ℝ^d` by the affine map
that puts a new coordinate with the constant value `a` in front of the coordinates of `ℝ^r`: the
map to `X` and the isomorphism of bundles are those of the given simplex. -/
noncomputable def StrSimplex.shift (a : ℝ) (σ : StrSimplex F E r n d k l) :
    StrSimplex F E (r + 1) n d k l :=
  StrSimplex.ofContinuous (σ.toPBordSimplex.shift a)
    (fun x => σ.base ⟨x.1.tail, x.2.1⟩)
    (σ.continuous_base.comp
      (Continuous.subtype_mk (Total.continuous_tail.comp continuous_subtype_val) _))
    (fun x => (σ.toPBordSimplex.verticalSpaceShift a x).trans (σ.triv ⟨x.1.tail, x.2.1⟩))
    (by
      let φ : verticalBundle (σ.toPBordSimplex.shift a).M → verticalBundle σ.M := fun p =>
        ⟨(p.1.1.tail, (fun i => p.1.2.1 i.succ, p.1.2.2)), p.2.1.1,
          ((σ.toPBordSimplex.mem_verticalSpace_shift a p.2.1 p.1.2).1 p.2.2).1⟩
      have hφ : Continuous φ := by
        apply Continuous.subtype_mk
        exact (Total.continuous_tail.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (((continuous_pi fun i : Fin r =>
            (continuous_apply i.succ).comp continuous_fst).prodMk
              continuous_snd).comp (continuous_snd.comp continuous_subtype_val))
      exact σ.continuous_triv.comp hφ)

/-- The intervals of a shifted structured simplex are those of the given simplex. -/
theorem StrSimplex.shift_I (a : ℝ) (σ : StrSimplex F E r n d k l) : (σ.shift a).I = σ.I := rfl

/-- The total map of a shifted structured simplex is the total map of the given simplex after
the first coordinates are forgotten. -/
theorem StrSimplex.shift_total (a : ℝ) (σ : StrSimplex F E r n d k l)
    (q : verticalBundle (σ.shift a).M) :
    (σ.shift a).total q = σ.total ⟨(q.1.1.tail, (fun i => q.1.2.1 i.succ, q.1.2.2)),
      q.2.1.1, ((σ.toPBordSimplex.mem_verticalSpace_shift a q.2.1 q.1.2).1 q.2.2).1⟩ :=
  rfl

/-- The graph in `ℝ^∞` of a shifted structured simplex is the image of the graph of the given
simplex under the shift of graph spaces. -/
theorem StrSimplex.graphInf_shift (a : ℝ) (σ : StrSimplex F E r n d k l) :
    (σ.shift a).graphInf = GraphInf.shift a '' σ.graphInf := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    have hv := (σ.toPBordSimplex.mem_verticalSpace_shift a q.2.1 q.1.2).1 q.2.2
    refine ⟨_, ⟨⟨(q.1.1.tail, (fun i => q.1.2.1 i.succ, q.1.2.2)), q.2.1.1, hv.1⟩, rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · exact Prod.ext (extendZero_eq_shiftInf q.1.1.1 q.2.1.2).symm rfl
    · exact Prod.ext (extendZero_eq_shiftInf q.1.2.1 hv.2).symm rfl
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    have hd : Total.tail ((Fin.cons a q.1.1.1 : Fin (r + 1) → ℝ), q.1.1.2) = q.1.1 :=
      Prod.ext (funext fun i => by simp [Total.tail]) rfl
    have hxM : ((Fin.cons a q.1.1.1 : Fin (r + 1) → ℝ), q.1.1.2) ∈
        (σ.toPBordSimplex.shift a).M := ⟨hd.symm ▸ q.2.1, by simp⟩
    have hvd : ((fun i => (Fin.cons 0 q.1.2.1 : Fin (r + 1) → ℝ) i.succ, q.1.2.2) :
        (Fin r → ℝ) × (Fin d → ℝ)) = q.1.2 := Prod.ext (funext fun i => by simp) rfl
    have hv : ((Fin.cons 0 q.1.2.1 : Fin (r + 1) → ℝ), q.1.2.2) ∈
        verticalSpace (σ.toPBordSimplex.shift a).M
          ((Fin.cons a q.1.1.1 : Fin (r + 1) → ℝ), q.1.1.2) := by
      refine (σ.toPBordSimplex.mem_verticalSpace_shift a hxM _).2 ⟨?_, by simp⟩
      rw [hvd, hd]
      exact q.2.2
    refine ⟨⟨(((Fin.cons a q.1.1.1 : Fin (r + 1) → ℝ), q.1.1.2),
      ((Fin.cons 0 q.1.2.1 : Fin (r + 1) → ℝ), q.1.2.2)), hxM, hv⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · refine Prod.ext ?_ rfl
      change extendZero (r + 1) (Fin.cons a q.1.1.1) = shiftInf a (extendZero r q.1.1.1)
      rw [extendZero_eq_shiftInf _ (Fin.cons_zero _ _)]
      congr 2
    · refine Prod.ext ?_ rfl
      change extendZero (r + 1) (Fin.cons 0 q.1.2.1) = shiftInf 0 (extendZero r q.1.2.1)
      rw [extendZero_eq_shiftInf _ (Fin.cons_zero _ _)]
      congr 2
    · change (σ.shift a).total _ = σ.total q
      rw [StrSimplex.shift_total]
      exact σ.total_congr (Prod.ext hd hvd)

end HigherBord
