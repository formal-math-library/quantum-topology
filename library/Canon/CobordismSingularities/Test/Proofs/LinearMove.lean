import Canon.CobordismProgram.Retract.Proofs.Double.Homotopy
import Canon.CobordismSingularities.Test.Proofs.Defs
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.CobordismSingularities.LeftInverse

/-!
# Linear motions of the positions and the spread to the even positions

A smooth bounded family of injective linear maps `A s : ℝ^r → ℝ^R`, indexed by the parameters of
an extended simplex, moves a structured simplex to one: the image, with the vectors moved by the
same maps and the structure carried along.  The straight path from the identity of `ℝ^∞` to the
map that puts the position `i` at `2 i` consists of linear maps that are injective on finitely
supported sequences and keep the first position.  At the times of weights it moves the bordisms
with free boundary naturally, keeps exact collars and supports of the boundary on the even
positions, and ends with the boundary supported there.

## Main definitions

* `CobordismSingularities.Test.seqMove f`: the map of graph spaces of a motion of `ℝ^∞`.
* `CobordismSingularities.Test.spreadTuple w p`: the bordism spread at the times of weights.
* `CobordismSingularities.Test.spreadPairing n d M K`: the homotopy.

## Main results

* `CobordismSingularities.Test.exists_strSimplex_linearMove`: the moved structured simplex.
* `CobordismSingularities.Test.isCollared_spread`, `isWallSupported_spread`: what is kept.
* `CobordismSingularities.Test.isWallSupported_spread_one`: what is reached.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle Set
  Function HigherBord CobordismProgram CobordismProgram.Fold
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Test

/-! ### The moved simplex -/

section Image

variable {r R n d l : ℕ} {k : Fin d → ℕ}
  (A : (Fin (l + 1) → ℝ) → (Fin r → ℝ) →L[ℝ] Fin R → ℝ)

/-- The motion of the ambient space given by linear maps depending on the parameters. -/
def ambientMove (e : Ambient r d l) : Ambient R d l := (A e.2.2 e.1, e.2)

/-- The motion of the total space. -/
def totalMove (x : Total r d l) : Total R d l := (A x.2.2.1 x.1, x.2)

variable {A}

/-- The image of the moved set in the ambient space is the moved image. -/
theorem image_toAmbient_totalMove (M : Set (Total r d l)) :
    Total.toAmbient '' (totalMove A '' M) = ambientMove A '' (Total.toAmbient '' M) := by
  rw [Set.image_image, Set.image_image]
  rfl

/-- The motion is smooth. -/
theorem contDiff_ambientMove (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (ambientMove (d := d) A) :=
  ((hA.comp (contDiff_snd.comp contDiff_snd)).clm_apply contDiff_fst).prodMk contDiff_snd

/-- The derivative of the motion keeps times and parameters, and is the linear map on vectors
that keep the parameters. -/
theorem fderiv_ambientMove (hA : ContDiff ℝ ∞ A) (x e : Ambient r d l) :
    (fderiv ℝ (ambientMove A) x e).2 = e.2 ∧
      (e.2.2 = 0 → fderiv ℝ (ambientMove A) x e = (A x.2.2 e.1, e.2)) := by
  let pr : Ambient r d l →L[ℝ] Fin (l + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
  have h : HasFDerivAt (fun e : Ambient r d l => (A (pr e) e.1, e.2)) _ x :=
    (((hA.differentiable (by simp) (pr x)).hasFDerivAt.comp x pr.hasFDerivAt).clm_apply
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [show ambientMove A = fun e : Ambient r d l => (A (pr e) e.1, e.2) from rfl, h.fderiv]
  refine ⟨rfl, fun h0 => Prod.ext ?_ rfl⟩
  simp [pr, h0]

/-- The derivative of the motion by injective maps is injective. -/
theorem injective_fderiv_ambientMove (hA : ContDiff ℝ ∞ A) (hinj : ∀ s, Injective (A s))
    (x : Ambient r d l) : Injective (fderiv ℝ (ambientMove A) x) := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  have h2 : e.2 = 0 := (fderiv_ambientMove hA x e).1.symm.trans (by rw [he]; rfl)
  have h1 : A x.2.2 e.1 = 0 := by
    have h := (fderiv_ambientMove hA x e).2 (by rw [h2]; rfl)
    rw [he] at h
    exact (congrArg Prod.fst h).symm
  exact Prod.ext (hinj _ (h1.trans (map_zero _).symm)) h2

variable {L : (Fin (l + 1) → ℝ) → (Fin R → ℝ) →L[ℝ] Fin r → ℝ}

/-- Near the image of a point only the images of points near it are met. -/
theorem eventually_mem_image_ambientMove (hL : Continuous L) (hLA : ∀ s v, L s (A s v) = v)
    {S : Set (Ambient r d l)} {x : Ambient r d l} {W : Set (Ambient r d l)} (hW : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (ambientMove A x), y ∈ ambientMove A '' S → y ∈ ambientMove A '' (S ∩ W) := by
  let back : Ambient R d l → Ambient r d l := fun e => (L e.2.2 e.1, e.2)
  have hb : Continuous back :=
    ((hL.comp (continuous_snd.comp continuous_snd)).clm_apply continuous_fst).prodMk
      continuous_snd
  have hbA : ∀ z, back (ambientMove A z) = z := fun z => Prod.ext (hLA _ _) rfl
  have h : back ⁻¹' W ∈ 𝓝 (ambientMove A x) :=
    hb.continuousAt.preimage_mem_nhds (by rwa [hbA])
  filter_upwards [h] with y hy
  rintro ⟨z, hz, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, rfl⟩
  rwa [mem_preimage, hbA] at hy

variable (σ : PBordSimplex r n d k l)

/-- The vertical vectors of a moved family are the moved vertical vectors. -/
theorem mem_verticalSpace_totalMove (hA : ContDiff ℝ ∞ A) (hinj : ∀ s, Injective (A s))
    (hL : Continuous L) (hLA : ∀ s v, L s (A s v) = v) {x : Total r d l} (hx : x ∈ σ.M)
    (v : (Fin R → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace (totalMove A '' σ.M) (totalMove A x) ↔
      ∃ u ∈ verticalSpace σ.M x, (A x.2.2.1 u.1, u.2) = v := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx
  have hT : tangentSpace (Total.toAmbient '' (totalMove A '' σ.M)) (totalMove A x).toAmbient =
      (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient).map
        (fderiv ℝ (ambientMove A) x.toAmbient : Ambient r d l →ₗ[ℝ] Ambient R d l) := by
    rw [image_toAmbient_totalMove]
    exact tangentSpace_image hF ⟨x, hx, rfl⟩ (contDiff_ambientMove hA)
      (injective_fderiv_ambientMove hA hinj _)
      (Filter.Eventually.of_forall fun z hz => mem_image_of_mem _ hz)
      fun W hW => eventually_mem_image_ambientMove hL hLA hW
  unfold verticalSpace
  rw [Submodule.mem_comap, hT]
  simp only [Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨e, he, heq⟩
    have h2 : e.2 = (v.2, 0) :=
      (fderiv_ambientMove hA _ e).1.symm.trans (congrArg Prod.snd heq)
    have hval := (fderiv_ambientMove hA x.toAmbient e).2 (by rw [h2])
    refine ⟨(e.1, v.2), ?_, Prod.ext ?_ rfl⟩
    · have h' : ((e.1, v.2, 0) : Ambient r d l) = e := Prod.ext rfl h2.symm
      exact (congrArg (· ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient) h').mpr he
    · exact (congrArg Prod.fst (hval.symm.trans heq) :)
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, hu, (fderiv_ambientMove hA x.toAmbient _).2 rfl⟩

/-- A family of bordisms moved by injective linear maps is one. -/
theorem exists_pBordSimplex_linearMove (hA : ContDiff ℝ ∞ A) (hinj : ∀ s, Injective (A s))
    {B : ℝ} (hB : ∀ s, ‖A s‖ ≤ B) :
    ∃ τ : PBordSimplex R n d k l, τ.I = σ.I ∧ τ.M = totalMove A '' σ.M := by
  obtain ⟨L, hL, hLA⟩ := exists_continuous_leftInverse hA.continuous hinj
  have hs : Continuous fun x : Total R d l => x.2.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  let back : Total R d l → Total r d l := fun y => (L y.2.2.1 y.1, y.2)
  have hback : Continuous back :=
    ((hL.comp hs).clm_apply continuous_fst).prodMk continuous_snd
  have hbA : ∀ x, back (totalMove A x) = x := fun x => Prod.ext (hLA _ _) rfl
  have hmove : Continuous (totalMove (d := d) A) :=
    ((hA.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      ).clm_apply continuous_fst).prodMk continuous_snd
  have hfix : IsClosed {y : Total R d l | totalMove A (back y) = y} :=
    isClosed_eq (hmove.comp hback) continuous_id
  refine ⟨
    { I := σ.I
      M := totalMove A '' σ.M
      subset_box := ?_
      isBounded := ?_
      isClosed := ?_
      proper := ?_
      submersion := ?_
      cut_submersive := ?_ }, rfl, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact σ.subset_box x hx
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨B * C, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ((A x.2.2.1).le_opNorm x.1).trans (mul_le_mul (hB _) (hC _ ⟨x, hx, rfl⟩)
      (norm_nonneg _) ((norm_nonneg _).trans (hB x.2.2.1)))
  · intro y hy hbox
    have h1 : back y ∈ closure σ.M := map_mem_closure hback hy (by
      rintro _ ⟨x, hx, rfl⟩
      rwa [hbA])
    have h2 : totalMove A (back y) = y := closure_minimal (by
      rintro _ ⟨x, hx, rfl⟩
      show totalMove A (back _) = _
      rw [hbA]) hfix hy
    exact ⟨back y, σ.isClosed _ h1 hbox, h2⟩
  · intro K hK hKc
    have h : totalMove A '' σ.M ∩ Prod.snd ⁻¹' K =
        totalMove A '' (σ.M ∩ Prod.snd ⁻¹' K) := by
      rw [← image_inter_preimage]
      rfl
    rw [h]
    exact (σ.proper K hK hKc).image hmove
  · rintro _ ⟨x, hx, rfl⟩
    rw [image_toAmbient_totalMove]
    exact (σ.submersion x hx).image (contDiff_ambientMove hA)
      (injective_fderiv_ambientMove hA hinj _)
      (Filter.Eventually.of_forall fun z hz => mem_image_of_mem _ hz)
      (fun W hW => eventually_mem_image_ambientMove hL hLA hW)
      fun e => congrArg Prod.snd (fderiv_ambientMove hA x.toAmbient e).1
  · rintro i j _ ⟨x, hx, rfl⟩ h1 h2
    rw [image_toAmbient_totalMove]
    exact (σ.cut_submersive i j x hx h1 h2).image (contDiff_ambientMove hA)
      (injective_fderiv_ambientMove hA hinj _)
      (Filter.Eventually.of_forall fun z hz => mem_image_of_mem _ hz)
      (fun W hW => eventually_mem_image_ambientMove hL hLA hW)
      fun e => congrArg (fun v : (Fin d → ℝ) × (Fin (l + 1) → ℝ) =>
        ((fun j : {j : Fin d // i ≤ j} => v.1 j.1), v.2)) (fderiv_ambientMove hA x.toAmbient e).1

end Image

section Structured

variable {r R n d l : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The map of graph spaces of a motion of `ℝ^∞` depending on the parameters: points and vectors
are moved by the map at the parameter of the point. -/
def seqMove (f : ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) (z : GraphInf F E d l) : GraphInf F E d l :=
  (((f z.1.1.2.2 z.1.1.1, z.1.1.2), (f z.1.1.2.2 z.1.2.1, z.1.2.2)), z.2)

/-- A structured simplex moved by a smooth bounded family of injective linear maps is one; its
graph is the moved graph. -/
theorem exists_strSimplex_linearMove {A : (Fin (l + 1) → ℝ) → (Fin r → ℝ) →L[ℝ] Fin R → ℝ}
    (hA : ContDiff ℝ ∞ A) (hinj : ∀ s, Injective (A s)) {B : ℝ} (hB : ∀ s, ‖A s‖ ≤ B)
    {f : ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}
    (hf : ∀ s v, f s (extendZero r v) = extendZero R (A s.1 v))
    (σ : StrSimplex F E r n d k l) :
    ∃ τ : StrSimplex F E R n d k l, τ.I = σ.I ∧ τ.graphInf = seqMove f '' σ.graphInf := by
  obtain ⟨τ₀, hI, hM⟩ := exists_pBordSimplex_linearMove σ.toPBordSimplex hA hinj hB
  obtain ⟨L, hL, hLA⟩ := exists_continuous_leftInverse hA.continuous hinj
  have hmem : ∀ y ∈ τ₀.M, (L y.2.2.1 y.1, y.2) ∈ σ.M ∧
      totalMove A (L y.2.2.1 y.1, y.2) = y := by
    rw [hM]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (L x.2.2.1 (A x.2.2.1 x.1), x.2) = x := Prod.ext (hLA _ _) rfl
    exact ⟨hx'.symm ▸ hx, congrArg (totalMove A) hx'⟩
  let back : τ₀.M → σ.M := fun y => ⟨(L y.1.2.2.1 y.1.1, y.1.2), (hmem y.1 y.2).1⟩
  have hto : ∀ (y : τ₀.M), ∀ v ∈ verticalSpace τ₀.M y.1,
      (L y.1.2.2.1 v.1, v.2) ∈ verticalSpace σ.M (back y).1 ∧
        (A y.1.2.2.1 (L y.1.2.2.1 v.1), v.2) = v := by
    rintro ⟨y, hy⟩ v hv
    change v ∈ verticalSpace τ₀.M y at hv
    rw [hM, ← (hmem y hy).2] at hv
    obtain ⟨u, hu, rfl⟩ :=
      (mem_verticalSpace_totalMove σ.toPBordSimplex hA hinj hL hLA (hmem y hy).1 v).1 hv
    have hu' : L y.2.2.1 (A y.2.2.1 u.1) = u.1 := hLA _ _
    refine ⟨?_, Prod.ext ?_ rfl⟩
    · show (L y.2.2.1 (A y.2.2.1 u.1), u.2) ∈ _
      rw [hu']
      exact hu
    · show A y.2.2.1 (L y.2.2.1 (A y.2.2.1 u.1)) = _
      rw [hu']
  have hfrom : ∀ (y : τ₀.M), ∀ u ∈ verticalSpace σ.M (back y).1,
      (A y.1.2.2.1 u.1, u.2) ∈ verticalSpace τ₀.M y.1 := by
    rintro ⟨y, hy⟩ u hu
    show (A y.2.2.1 u.1, u.2) ∈ verticalSpace τ₀.M y
    rw [hM, ← (hmem y hy).2]
    exact (mem_verticalSpace_totalMove σ.toPBordSimplex hA hinj hL hLA (hmem y hy).1 _).2
      ⟨u, hu, rfl⟩
  let e : ∀ y : τ₀.M, verticalSpace τ₀.M y ≃ₗ[ℝ] verticalSpace σ.M (back y) := fun y =>
    { toFun := fun v => ⟨(L y.1.2.2.1 v.1.1, v.1.2), (hto y v.1 v.2).1⟩
      map_add' := fun v w => Subtype.ext (Prod.ext (map_add _ v.1.1 w.1.1) rfl)
      map_smul' := fun c v => Subtype.ext (Prod.ext (map_smul _ c v.1.1) rfl)
      invFun := fun u => ⟨(A y.1.2.2.1 u.1.1, u.1.2), hfrom y u.1 u.2⟩
      left_inv := fun v => Subtype.ext (hto y v.1 v.2).2
      right_inv := fun u => Subtype.ext (Prod.ext (hLA _ _) rfl) }
  have hs : Continuous fun y : τ₀.M => y.1.2.2.1 := continuous_subtype_val.comp
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hbackc : Continuous back := (((hL.comp hs).clm_apply
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  let φ : verticalBundle τ₀.M → verticalBundle σ.M := fun q =>
    ⟨((back ⟨q.1.1, q.2.1⟩).1, (L q.1.1.2.2.1 q.1.2.1, q.1.2.2)), (back ⟨q.1.1, q.2.1⟩).2,
      (hto ⟨q.1.1, q.2.1⟩ q.1.2 q.2.2).1⟩
  have hpt : Continuous fun q : verticalBundle τ₀.M => (⟨q.1.1, q.2.1⟩ : τ₀.M) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hφ : Continuous φ := by
    refine ((continuous_subtype_val.comp (hbackc.comp hpt)).prodMk ?_).subtype_mk _
    exact ((hL.comp (hs.comp hpt)).clm_apply
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  let τ : StrSimplex F E R n d k l := StrSimplex.ofContinuous τ₀ (fun y => σ.base (back y))
    (σ.continuous_base.comp hbackc) (fun y => (e y).trans (σ.triv (back y)))
    (σ.continuous_triv.comp hφ)
  refine ⟨τ, hI, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩
    refine ⟨_, ⟨φ q, rfl⟩, Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl⟩
    · show f q.1.1.2.2 (extendZero r (L q.1.1.2.2.1 q.1.1.1)) = extendZero R q.1.1.1
      rw [hf]
      exact congrArg (extendZero R) (congrArg Prod.fst (hmem q.1.1 q.2.1).2)
    · show f q.1.1.2.2 (extendZero r (L q.1.1.2.2.1 q.1.2.1)) = extendZero R q.1.2.1
      rw [hf]
      exact congrArg (extendZero R) (congrArg Prod.fst (hto ⟨q.1.1, q.2.1⟩ q.1.2 q.2.2).2)
  · rintro ⟨_, ⟨q', rfl⟩, rfl⟩
    have hy : totalMove A q'.1.1 ∈ τ₀.M := hM.symm ▸ mem_image_of_mem _ q'.2.1
    have hv : (A q'.1.1.2.2.1 q'.1.2.1, q'.1.2.2) ∈ verticalSpace τ₀.M (totalMove A q'.1.1) := by
      rw [hM]
      exact (mem_verticalSpace_totalMove σ.toPBordSimplex hA hinj hL hLA q'.2.1 _).2
        ⟨q'.1.2, q'.2.2, rfl⟩
    let q : verticalBundle τ₀.M :=
      ⟨(totalMove A q'.1.1, (A q'.1.1.2.2.1 q'.1.2.1, q'.1.2.2)), hy, hv⟩
    have hq : φ q = q' :=
      Subtype.ext (Prod.ext (Prod.ext (hLA _ _) rfl) (Prod.ext (hLA _ _) rfl))
    refine ⟨q, Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_⟩
    · exact (hf _ _).symm
    · exact (hf _ _).symm
    · show σ.total (φ q) = σ.total q'
      rw [hq]

end Structured

/-! ### The spread -/

/-- The sequence with the entries of another at the even places and zero at the odd ones. -/
def spreadVec (v : ℕ → ℝ) (i : ℕ) : ℝ := if i % 2 = 0 then v (i / 2) else 0

/-- The point at time `t` of the straight path from a sequence to its spread. -/
def spreadPath (t : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ := (1 - t) * v i + t * spreadVec v i

/-- The path starts at the identity. -/
@[simp]
theorem spreadPath_zero_time (v : ℕ → ℝ) : spreadPath 0 v = v := by
  funext i
  simp [spreadPath]

/-- The path keeps the first entry. -/
@[simp]
theorem spreadPath_apply_zero (t : ℝ) (v : ℕ → ℝ) : spreadPath t v 0 = v 0 := by
  simp [spreadPath, spreadVec]
  ring

/-- At the odd places the path only scales. -/
theorem spreadPath_of_odd (t : ℝ) (v : ℕ → ℝ) {i : ℕ} (hi : i % 2 = 1) :
    spreadPath t v i = (1 - t) * v i := by
  simp [spreadPath, spreadVec, hi]

/-- The path commutes with changes of the first entry. -/
theorem spreadPath_update (t a : ℝ) (v : ℕ → ℝ) :
    spreadPath t (update v 0 a) = update (spreadPath t v) 0 a := by
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp [spreadPath, spreadVec]
    ring
  · rw [update_of_ne hi, spreadPath, spreadPath, update_of_ne hi]
    by_cases h : i % 2 = 0
    · rw [spreadVec, spreadVec, if_pos h, if_pos h, update_of_ne (by omega)]
    · rw [spreadVec, spreadVec, if_neg h, if_neg h]

/-- The path is injective on finitely supported sequences. -/
theorem spreadPath_injective {r : ℕ} {t : ℝ} {v v' : Fin r → ℝ}
    (h : spreadPath t (extendZero r v) = spreadPath t (extendZero r v')) : v = v' := by
  refine extendZero_injective r (funext fun i => sub_eq_zero.1 ?_)
  set w := fun i => extendZero r v i - extendZero r v' i with hw
  have hz : ∀ i, (1 - t) * w i + t * spreadVec w i = 0 := fun i => by
    have h' := congrFun h i
    simp only [spreadPath, spreadVec, hw] at h' ⊢
    split_ifs at h' ⊢ <;> linear_combination h'
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hz i
  suffices key : ∀ j i, r ≤ i + j → w i = 0 from key r i (Nat.le_add_left r i)
  intro j
  induction j with
  | zero => exact fun i hi => by simp [hw, extendZero, Nat.not_lt.2 (show r ≤ i from hi)]
  | succ j ih =>
    intro i hi
    have h2 := hz (2 * i)
    rw [spreadVec, if_pos (by omega), Nat.mul_div_cancel_left i two_pos] at h2
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · linarith
    · rw [ih (2 * i) (by omega), mul_zero, zero_add] at h2
      exact (mul_eq_zero.1 h2).resolve_left ht

/-- A spread vector of `ℝ^r` lies in `ℝ^(2r)`. -/
theorem spreadPath_extendZero (r : ℕ) (t : ℝ) (v : Fin r → ℝ) :
    spreadPath t (extendZero r v) =
      extendZero (r + r) fun i => spreadPath t (extendZero r v) i := by
  funext i
  by_cases hi : i < r + r
  · simp [extendZero, hi]
  · have h1 : ¬ i < r := by omega
    have h2 : ¬ i / 2 < r := by omega
    simp [spreadPath, spreadVec, extendZero, hi, h1, h2]

section Spread

variable {r n d l l' m : ℕ} {k : Fin d → ℕ} {X : Type} {F : Type} {E : X → Type}

/-- The spread of a graph at the times of weights. -/
def spreadGraph (w : Fin (l + 1) → ℝ) : GraphInf F E d l → GraphInf F E d l :=
  seqMove fun s => spreadPath (Retract.weightTime w s.1)

/-- The spread keeps the first position. -/
theorem spreadGraph_fst_zero (w : Fin (l + 1) → ℝ) (z : GraphInf F E d l) :
    (spreadGraph w z).1.1.1 0 = z.1.1.1 0 ∧ (spreadGraph w z).1.2.1 0 = z.1.2.1 0 :=
  ⟨spreadPath_apply_zero _ _, spreadPath_apply_zero _ _⟩

/-- With the weight zero at all vertices nothing is spread. -/
theorem spreadGraph_zero (z : GraphInf F E d l) : spreadGraph (fun _ => 0) z = z := by
  have h : Retract.weightTime (fun _ => 0) z.1.1.2.2.1 = 0 := by
    rw [Retract.weightTime_eq_stepTime, ExtSimplex.stepTime_zero]
  simp [spreadGraph, seqMove, h]

/-- The spread commutes with the maps of extended simplices. -/
theorem preimage_map_spreadGraph (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' (spreadGraph w '' G) =
      spreadGraph (w ∘ f) '' (GraphInf.map f ⁻¹' G) := by
  have ht : ∀ s : ExtSimplex l', Retract.weightTime (w ∘ f) s.1 =
      Retract.weightTime w (ExtSimplex.map f s).1 := fun s => by
    rw [Retract.weightTime_eq_stepTime, Retract.weightTime_eq_stepTime, ExtSimplex.stepTime_map]
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h2 : y.1.1.2 = (x.1.1.2.1, ExtSimplex.map f x.1.1.2.2) :=
      (congrArg (fun z : GraphInf F E d l => z.1.1.2) hyx :)
    refine ⟨(((y.1.1.1, x.1.1.2), y.1.2), y.2), ?_, ?_⟩
    · show (((y.1.1.1, (x.1.1.2.1, ExtSimplex.map f x.1.1.2.2)), y.1.2), y.2) ∈ G
      rw [← h2]
      exact hy
    · have h1 : spreadPath (Retract.weightTime w y.1.1.2.2.1) y.1.1.1 = x.1.1.1 :=
        (congrArg (fun z : GraphInf F E d l => z.1.1.1) hyx :)
      have h3 : (spreadPath (Retract.weightTime w y.1.1.2.2.1) y.1.2.1, y.1.2.2) = x.1.2 :=
        (congrArg (fun z : GraphInf F E d l => z.1.2) hyx :)
      have h4 : y.2 = x.2 := (congrArg Prod.snd hyx :)
      rw [h2] at h1 h3
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) h4
      · show spreadPath (Retract.weightTime (w ∘ f) x.1.1.2.2.1) y.1.1.1 = _
        rw [ht]
        exact h1
      · show (spreadPath (Retract.weightTime (w ∘ f) x.1.1.2.2.1) y.1.2.1, y.1.2.2) = _
        rw [ht]
        exact h3
  · rintro ⟨y, hy, rfl⟩
    refine ⟨GraphInf.map f y, hy, ?_⟩
    simp [spreadGraph, seqMove, GraphInf.map, TotalInf.map, ht]

/-- The spread commutes with cutting down to the half-space. -/
theorem image_spreadGraph_inter_halfSpace (w : Fin (l + 1) → ℝ) (G : Set (GraphInf F E d l)) :
    spreadGraph w '' (G ∩ GraphInf.halfSpace F E d l) =
      spreadGraph w '' G ∩ GraphInf.halfSpace F E d l := by
  rw [← image_inter_preimage]
  refine congrArg (fun S => spreadGraph w '' (G ∩ S)) (Set.ext fun z => ?_)
  show 0 ≤ z.1.1.1 0 ↔ 0 ≤ (spreadGraph w z).1.1.1 0
  rw [(spreadGraph_fst_zero w z).1]

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A tuple of disjoint structured bordisms spread at the times of weights. -/
theorem exists_spreadTuple (w : Fin (l + 1) → ℝ) (q : StableStrTuple F E n d m k l) :
    ∃ q' : StableStrTuple F E n d m k l, q'.1.1 = q.1.1 ∧
      ∀ β, q'.1.2 β = spreadGraph w '' q.1.2 β := by
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ hI hG using hσ
  let A₀ : ℝ → (Fin r → ℝ) →L[ℝ] Fin (r + r) → ℝ := fun t => LinearMap.toContinuousLinearMap
    { toFun := fun v i => spreadPath t (extendZero r v) i
      map_add' := fun v v' => by
        funext i
        by_cases h : (i : ℕ) % 2 = 0 <;> by_cases h₁ : (i : ℕ) < r <;>
          by_cases h₂ : (i : ℕ) / 2 < r <;>
          simp [spreadPath, spreadVec, extendZero, h, h₁, h₂] <;> ring
      map_smul' := fun c v => by
        funext i
        by_cases h : (i : ℕ) % 2 = 0 <;> by_cases h₁ : (i : ℕ) < r <;>
          by_cases h₂ : (i : ℕ) / 2 < r <;>
          simp [spreadPath, spreadVec, extendZero, h, h₁, h₂] <;> ring }
  have hA₀ : ContDiff ℝ ∞ A₀ := contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i =>
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hA₀.continuous.continuousOn
  have hf : ∀ (s : ExtSimplex l) (v : Fin r → ℝ),
      spreadPath (Retract.weightTime w s.1) (extendZero r v) =
        extendZero (r + r) (A₀ (Retract.weightTime w s.1) v) :=
    fun s v => spreadPath_extendZero r _ v
  have hinj : ∀ t, Injective (A₀ t) := fun t v v' h => spreadPath_injective (t := t) (by
    rw [spreadPath_extendZero, spreadPath_extendZero r t v']
    exact congrArg (extendZero (r + r)) h)
  choose τ hτI hτG using fun β => exists_strSimplex_linearMove
    (hA₀.comp (Retract.contDiff_weightTime w)) (fun _ => hinj _)
    (fun s => hB _ (Retract.weightTime_mem_Icc w s))
    (f := fun s => spreadPath (Retract.weightTime w s.1)) hf (σ β)
  refine ⟨⟨(q.1.1, fun β => spreadGraph w '' q.1.2 β), ⟨r + r, fun β => ⟨τ β,
    (hτI β).trans (hI β), (hτG β).trans (by rw [hG β]; rfl)⟩⟩, fun β β' hne => ?_⟩, rfl,
    fun _ => rfl⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, heq⟩
  obtain ⟨x, -, hx⟩ : z.1.1 ∈ Total.toInf '' (σ β).M := by
    rw [← (σ β).image_graphInf]
    exact ⟨z, (hG β).symm ▸ hz, rfl⟩
  obtain ⟨x', -, hx'⟩ : z'.1.1 ∈ Total.toInf '' (σ β').M := by
    rw [← (σ β').image_graphInf]
    exact ⟨z', (hG β').symm ▸ hz', rfl⟩
  refine Set.disjoint_left.1 (hdisj hne) ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
  have h2 : z'.1.1.2 = z.1.1.2 := (congrArg (fun y : TotalInf d l => y.2) heq :)
  have h1 : spreadPath (Retract.weightTime w z'.1.1.2.2.1) z'.1.1.1 =
      spreadPath (Retract.weightTime w z.1.1.2.2.1) z.1.1.1 :=
    (congrArg (fun y : TotalInf d l => y.1) heq :)
  rw [h2, ← hx, ← hx'] at h1
  show z'.1.1 = z.1.1
  refine Prod.ext ?_ h2
  rw [← hx, ← hx']
  exact congrArg (extendZero r) (spreadPath_injective h1)

end Spread

/-! ### Bordisms with free boundary -/

section Boundary

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- The spread graphs of a tuple with free boundary form such a tuple. -/
theorem spreadTuple_property (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n d m k l) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l,
      q.1.1 = p.1.1.1 ∧ (∀ β, GraphInf.IsTransverse p.1.1.1 (q.1.2 β)) ∧
        ∀ β, spreadGraph w '' p.1.1.2 β = q.1.2 β ∩ GraphInf.halfSpace _ _ d l := by
  obtain ⟨q, hI, htr, hG⟩ := p.1.2
  obtain ⟨q', hI', hG'⟩ := exists_spreadTuple w q
  have hne : ∀ z : FrGraph n d l, z.1.2.1 0 ≠ 0 → (spreadGraph w z).1.2.1 0 ≠ 0 := fun z h => by
    rwa [(spreadGraph_fst_zero w z).2]
  have hpt : ∀ u u' : FrGraph n d l, u'.1.1 = u.1.1 →
      (spreadGraph w u').1.1 = (spreadGraph w u).1.1 := fun u u' h => by
    simp only [spreadGraph, seqMove, h]
  refine ⟨q', hI'.trans hI, fun β => ?_, fun β => ?_⟩
  · rw [hG' β]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ h0
      rw [(spreadGraph_fst_zero w u).1] at h0
      obtain ⟨u', hu', hp, hv⟩ := (htr β).1 u hu h0
      exact ⟨_, ⟨u', hu', rfl⟩, hpt u u' hp, hne _ hv⟩
    · rintro i j _ ⟨u, hu, rfl⟩ h0 h1 h2
      rw [(spreadGraph_fst_zero w u).1] at h0
      obtain ⟨u', hu', hp, hv, hz⟩ := (htr β).2 i j u hu h0 h1 h2
      exact ⟨_, ⟨u', hu', rfl⟩, hpt u u' hp, hne _ hv, hz⟩
  · rw [hG β, hG' β, image_spreadGraph_inter_halfSpace]

/-- A tuple of framed bordisms with free boundary spread at the times of weights. -/
def spreadTuple (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n d m k l) :
    StableFrBdryTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β => spreadGraph w '' p.1.1.2 β), spreadTuple_property w p⟩, fun β => by
    rintro _ ⟨u, hu, rfl⟩ h0
    rw [(spreadGraph_fst_zero w u).1] at h0
    rw [(spreadGraph_fst_zero w u).2]
    exact p.2 β u hu h0⟩

/-- Spreading keeps exact collars. -/
theorem isCollared_spread (w : Fin (l + 1) → ℝ) {I : ∀ i : Fin d, IntSimplex (k i) l}
    {G : Set (FrGraph n d l)} (h : IsCollared I G) : IsCollared I (spreadGraph w '' G) := by
  obtain ⟨ε, hε, hpos, hG⟩ := h
  refine ⟨ε, hε, hpos, fun z hz hlt => ?_⟩
  have hwall : ∀ u : FrGraph n d l, wallTriple (spreadGraph w u) = spreadGraph w (wallTriple u) :=
    fun u => by
      simp [wallTriple, spreadGraph, seqMove, spreadPath_update, frameCoord]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [(spreadGraph_fst_zero w u).1] at hlt
    obtain ⟨h0, hv, hwl⟩ := (hG u hz hlt).1 hu
    refine ⟨?_, ?_, _, hwl, (hwall u).symm⟩
    · rwa [(spreadGraph_fst_zero w u).1]
    · rw [(spreadGraph_fst_zero w u).2]
      exact hv
  · rintro ⟨h0, hv, u, hu, hwu⟩
    let u' : FrGraph n d l :=
      (((update u.1.1.1 0 (z.1.1.1 0), u.1.1.2), (update u.1.2.1 0 (z.1.2.1 0), u.1.2.2)), z.2)
    have e1 : spreadPath (Retract.weightTime w u.1.1.2.2.1) u.1.1.1 = update z.1.1.1 0 0 :=
      (congrArg (fun y : FrGraph n d l => y.1.1.1) hwu :)
    have e2 : u.1.1.2 = z.1.1.2 := (congrArg (fun y : FrGraph n d l => y.1.1.2) hwu :)
    have e3 : spreadPath (Retract.weightTime w u.1.1.2.2.1) u.1.2.1 = update z.1.2.1 0 0 :=
      (congrArg (fun y : FrGraph n d l => y.1.2.1) hwu :)
    have e4 : u.1.2.2 = z.1.2.2 := (congrArg (fun y : FrGraph n d l => y.1.2.2) hwu :)
    have e5 : u.2 = (wallTriple z).2 := (congrArg Prod.snd hwu :)
    have e10 : u.1.1.1 0 = 0 := by simpa using congrFun e1 0
    have e30 : u.1.2.1 0 = 0 := by simpa using congrFun e3 0
    have hu' : spreadGraph w u' = z := by
      refine Prod.ext (Prod.ext (Prod.ext ?_ e2) (Prod.ext ?_ e4)) rfl
      · show spreadPath (Retract.weightTime w u.1.1.2.2.1) (update u.1.1.1 0 (z.1.1.1 0)) = _
        rw [spreadPath_update, e1, update_idem, update_eq_self]
      · show spreadPath (Retract.weightTime w u.1.1.2.2.1) (update u.1.2.1 0 (z.1.2.1 0)) = _
        rw [spreadPath_update, e3, update_idem, update_eq_self]
    refine ⟨u', (hG u' ?_ ?_).2 ⟨?_, ?_, ?_⟩, hu'⟩
    · show u.1.1.2 ∈ _
      rw [e2]
      exact hz
    · show update u.1.1.1 0 (z.1.1.1 0) 0 < ε u.1.1.2
      rw [update_self, e2]
      exact hlt
    · show 0 ≤ update u.1.1.1 0 (z.1.1.1 0) 0
      rwa [update_self]
    · show update u.1.2.1 0 (z.1.2.1 0) 0 = _
      rw [update_self]
      exact hv
    · have : wallTriple u' = u := by
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) e5.symm
        · show update (update u.1.1.1 0 (z.1.1.1 0)) 0 0 = _
          rw [update_idem, ← e10, update_eq_self]
        · show update (update u.1.2.1 0 (z.1.2.1 0)) 0 0 = _
          rw [update_idem, ← e30, update_eq_self]
      rwa [this]

/-- Spreading keeps a boundary supported on the even positions there. -/
theorem isWallSupported_spread (w : Fin (l + 1) → ℝ) {G : Set (FrGraph n d l)}
    (h : IsWallSupported G) : IsWallSupported (spreadGraph w '' G) := by
  rintro _ ⟨u, hu, rfl⟩ h0 i hi
  rw [(spreadGraph_fst_zero w u).1] at h0
  obtain ⟨h1, h2⟩ := h u hu h0 i hi
  refine ⟨?_, fun hv => ?_⟩
  · show spreadPath _ _ i = 0
    rw [spreadPath_of_odd _ _ hi, h1, mul_zero]
  · rw [(spreadGraph_fst_zero w u).2] at hv
    show spreadPath _ _ i = 0
    rw [spreadPath_of_odd _ _ hi, h2 hv, mul_zero]

/-- With the weight one at all vertices every graph is spread to the even positions. -/
theorem isWallSupported_spread_one (G : Set (FrGraph n d l)) :
    IsWallSupported (spreadGraph (fun _ => 1) '' G) := by
  rintro _ ⟨u, -, rfl⟩ - i hi
  have ht : Retract.weightTime (fun _ => 1) u.1.1.2.2.1 = 1 := by
    rw [Retract.weightTime_eq_stepTime, ExtSimplex.stepTime_one]
  refine ⟨?_, fun _ => ?_⟩ <;>
  · show spreadPath _ _ i = 0
    rw [spreadPath_of_odd _ _ hi, ht]
    ring

/-- With the weight zero at all vertices nothing is spread. -/
theorem spreadTuple_zero (p : StableFrBdryTuple n d m k l) : spreadTuple (fun _ => 0) p = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  exact (Set.image_congr fun z _ => spreadGraph_zero z).trans (Set.image_id _)

/-- The homotopy from the identity to the spread, as a pairing with the interval. -/
def spreadPairing (n d : ℕ) (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrBdryGamma n d).obj M).obj K ⊗ (Δ[1] : SSet.{0}) ⟶
      ((PBordFrBdryGamma n d).obj M).obj K where
  app L := TypeCat.ofHom fun p => spreadTuple (Retract.interWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    exact (preimage_map_spreadGraph f.unop.toOrderHom (Retract.interWeight p.2)
      (p.1.1.1.2 β)).symm

/-- The homotopy begins at the identity. -/
theorem spreadPairing_zero (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ spreadPairing n d M K = 𝟙 _ := by
  ext L p
  have hw : Retract.interWeight (SSet.ι₀.app L p).2 = fun _ => 0 := funext fun _ => Nat.cast_zero
  exact (congrArg (fun w => spreadTuple w p) hw).trans (spreadTuple_zero p)

/-- The homotopy keeps exact collars. -/
theorem spreadPairing_mem_collaredSub {a : CobordismLow.Local.Index d}
    {L : SimplexCategoryᵒᵖ} (x : ((bdryDiagram n d).obj a).obj L)
    (h : (collaredSub n d).Mem x) (s : (Δ[1] : SSet.{0}).obj L) :
    (collaredSub n d).Mem (((spreadPairing n d a.1 a.2).app L) (x, s)) :=
  fun β => isCollared_spread _ (h β)

/-- The homotopy keeps a boundary supported on the even positions there. -/
theorem spreadPairing_mem_supportedSub {a : CobordismLow.Local.Index d}
    {L : SimplexCategoryᵒᵖ} (x : ((bdryDiagram n d).obj a).obj L)
    (h : (supportedSub n d).Mem x) (s : (Δ[1] : SSet.{0}).obj L) :
    (supportedSub n d).Mem (((spreadPairing n d a.1 a.2).app L) (x, s)) :=
  fun β => isWallSupported_spread _ (h β)

/-- At its end every boundary is supported on the even positions. -/
theorem spreadPairing_one_mem_supportedSub {a : CobordismLow.Local.Index d}
    {L : SimplexCategoryᵒᵖ} (x : ((bdryDiagram n d).obj a).obj L) :
    (supportedSub n d).Mem ((SSet.ι₁ ≫ spreadPairing n d a.1 a.2).app L x) := fun β => by
  have hw : Retract.interWeight (SSet.ι₁.app L x).2 = fun _ => 1 := funext fun _ => Nat.cast_one
  show IsWallSupported (spreadGraph (Retract.interWeight (SSet.ι₁.app L x).2) '' _)
  rw [hw]
  exact isWallSupported_spread_one _

end Boundary

end CobordismSingularities.Test
