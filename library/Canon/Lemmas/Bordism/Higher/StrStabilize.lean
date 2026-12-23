import Canon.Bordism.Higher.Structured

/-!
# Adding a coordinate to the ambient space of a structured simplex

A family of bordisms with an `(X, E)`-structure embedded in `ℝ^r × ℝ^d` can be regarded as
embedded in `ℝ^(r+1) × ℝ^d`: its vertical tangent spaces are carried along by the inclusion of
`ℝ^r` as the vectors with vanishing last coordinate, so that the structure is carried along too,
and the graph in `ℝ^∞` does not change.  Hence the spaces of structured bordisms embedded in
`ℝ^r × ℝ^d` form an increasing chain inside the space of structured bordisms embedded in
`ℝ^∞ × ℝ^d`, and finitely many structured simplices always lie in a common `ℝ^r`.

## Main definitions

* `HigherBord.StrSimplex.stabilize σ`: the structured simplex `σ` regarded as embedded in
  `ℝ^(r+1) × ℝ^d`.
-/

open scoped ContDiff
open Bundle

namespace HigherBord

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Adding a coordinate.  Let `L : E' → E` be a continuous linear map with a section `j`, and
`φ` a continuous linear functional on `E'` that vanishes on the image of `j` and takes the value
one at a vector `u` of the kernel of `L`.  At a point of the part of the preimage of `M` where
`φ` vanishes, the tangent space of that part consists of the vectors killed by `φ` whose images
under `L` are tangent to `M`. -/
theorem tangentSpace_preimage_inter_ker [CompleteSpace E] [CompleteSpace E'] {M : Set E}
    (L : E' →L[ℝ] E) (φ : E' →L[ℝ] ℝ) (j : E → E') (hj : ∀ e, L (j e) = e)
    (hφj : ∀ e, φ (j e) = 0) {u : E'} (hu : L u = 0) (hφu : φ u = 1) {x' : E'}
    (hx : L x' ∈ M) (hφx : φ x' = 0) {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M (L x') F) :
    tangentSpace (L ⁻¹' M ∩ {e | φ e = 0}) x' =
      (tangentSpace M (L x')).comap (L : E' →ₗ[ℝ] E) ⊓ LinearMap.ker (φ : E' →ₗ[ℝ] ℝ) := by
  obtain ⟨hFs, hs, U, hU, hxU, hMU⟩ := hF
  have hd : HasFDerivAt (fun e => (Fin.cons (φ e) (F (L e)) : Fin (c + 1) → ℝ))
      (φ.finCons ((fderiv ℝ F (L x')).comp L)) x' :=
    HasFDerivAt.finCons φ.hasFDerivAt
      (((hFs.differentiable (by simp) _).hasFDerivAt).comp x' L.hasFDerivAt)
  have hcons : ∀ (a : ℝ) (b : Fin c → ℝ), (Fin.cons a b : Fin (c + 1) → ℝ) = 0 ↔
      a = 0 ∧ b = 0 := by
    intro a b
    constructor
    · intro h0
      exact ⟨by simpa using congrFun h0 0, funext fun i => by simpa using congrFun h0 i.succ⟩
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h1
      · simpa using congrFun h2 i
  have hG : IsLocalEquation (L ⁻¹' M ∩ {e | φ e = 0}) x'
      (fun e => (Fin.cons (φ e) (F (L e)) : Fin (c + 1) → ℝ)) := by
    refine ⟨?_, ?_, L ⁻¹' U, hU.preimage L.continuous, hxU, ?_⟩
    · rw [contDiff_pi]
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using φ.contDiff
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
      rw [hcons]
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
    exact ⟨((hcons _ _).1 h').2, ((hcons _ _).1 h').1⟩
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using h2
    · simpa using congrFun h1 i

end Tangent

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- A vector is vertical at a point of a family of bordisms regarded as embedded in
`ℝ^(r+1) × ℝ^d` exactly when its last coordinate in `ℝ^(r+1)` vanishes and the vector of its
other coordinates is vertical for the family embedded in `ℝ^r × ℝ^d`. -/
theorem PBordSimplex.mem_verticalSpace_stabilize (σ : PBordSimplex r n d k l)
    {x : Total (r + 1) d l} (hx : x ∈ σ.stabilize.M) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace σ.stabilize.M x ↔
      ((fun i => v.1 i.castSucc, v.2) : (Fin r → ℝ) × (Fin d → ℝ)) ∈
        verticalSpace σ.M x.dropLast ∧ v.1 (Fin.last r) = 0 := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx.1
  have hM : Total.toAmbient '' σ.stabilize.M =
      Ambient.dropLast r d l ⁻¹' (Total.toAmbient '' σ.M) ∩
        {e | Ambient.lastCoord r d l e = 0} := Total.image_dropLast_preimage σ.M
  have hxM : Ambient.dropLast r d l x.toAmbient ∈ Total.toAmbient '' σ.M :=
    ⟨x.dropLast, hx.1, rfl⟩
  have hx0 : Ambient.lastCoord r d l x.toAmbient = 0 := hx.2
  have hT := tangentSpace_preimage_inter_ker (Ambient.dropLast r d l) (Ambient.lastCoord r d l)
    (fun e => (Fin.snoc e.1 0, e.2))
    (fun e => Prod.ext (funext fun i => by simp [Ambient.dropLast]) rfl)
    (fun e => by simp [Ambient.lastCoord])
    (u := (Pi.single (Fin.last r) 1, 0))
    (Prod.ext (funext fun i => by simp [Ambient.dropLast, Fin.castSucc_ne_last]) rfl)
    (by simp [Ambient.lastCoord]) hxM hx0 hF
  unfold verticalSpace
  rw [hM, hT]
  simp only [Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker]
  rfl

/-- Forgetting the last coordinate of `ℝ^(r+1)` identifies the vertical tangent space of a family
regarded as embedded in `ℝ^(r+1) × ℝ^d` with that of the family embedded in `ℝ^r × ℝ^d`. -/
noncomputable def PBordSimplex.verticalSpaceStabilize (σ : PBordSimplex r n d k l)
    (x : σ.stabilize.M) :
    verticalSpace σ.stabilize.M x ≃ₗ[ℝ] verticalSpace σ.M x.1.dropLast where
  toFun v := ⟨(fun i => v.1.1 i.castSucc, v.1.2),
    ((σ.mem_verticalSpace_stabilize x.2 v.1).1 v.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨(Fin.snoc w.1.1 0, w.1.2),
    (σ.mem_verticalSpace_stabilize x.2 _).2 ⟨by simp, by simp⟩⟩
  left_inv v := Subtype.ext (Prod.ext (funext fun i => Fin.lastCases
    (by simpa using ((σ.mem_verticalSpace_stabilize x.2 v.1).1 v.2).2.symm) (fun i => by simp) i)
    rfl)
  right_inv w := Subtype.ext (Prod.ext (funext fun i => by simp) rfl)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A structured simplex embedded in `ℝ^r × ℝ^d`, regarded as embedded in `ℝ^(r+1) × ℝ^d`
through the inclusion of `ℝ^r` as the vectors with vanishing last coordinate: the map to `X` and
the isomorphism of bundles are those of the given simplex. -/
noncomputable def StrSimplex.stabilize (σ : StrSimplex F E r n d k l) :
    StrSimplex F E (r + 1) n d k l :=
  StrSimplex.ofContinuous σ.toPBordSimplex.stabilize
    (fun x => σ.base ⟨x.1.dropLast, x.2.1⟩)
    (σ.continuous_base.comp
      (Continuous.subtype_mk (Total.continuous_dropLast.comp continuous_subtype_val) _))
    (fun x => (σ.toPBordSimplex.verticalSpaceStabilize x).trans (σ.triv ⟨x.1.dropLast, x.2.1⟩))
    (by
      let φ : verticalBundle σ.toPBordSimplex.stabilize.M → verticalBundle σ.M := fun p =>
        ⟨(p.1.1.dropLast, (fun i => p.1.2.1 i.castSucc, p.1.2.2)), p.2.1.1,
          ((σ.toPBordSimplex.mem_verticalSpace_stabilize p.2.1 p.1.2).1 p.2.2).1⟩
      have hφ : Continuous φ := by
        apply Continuous.subtype_mk
        exact (Total.continuous_dropLast.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (((continuous_pi fun i : Fin r =>
            (continuous_apply i.castSucc).comp continuous_fst).prodMk
              continuous_snd).comp (continuous_snd.comp continuous_subtype_val))
      exact σ.continuous_triv.comp hφ)

/-- The total map of a structured simplex regarded as embedded in `ℝ^(r+1) × ℝ^d` is the total
map of the given simplex after the last coordinates are forgotten. -/
theorem StrSimplex.stabilize_total (σ : StrSimplex F E r n d k l)
    (q : verticalBundle σ.stabilize.M) :
    σ.stabilize.total q = σ.total ⟨(q.1.1.dropLast, (fun i => q.1.2.1 i.castSucc, q.1.2.2)),
      q.2.1.1, ((σ.toPBordSimplex.mem_verticalSpace_stabilize q.2.1 q.1.2).1 q.2.2).1⟩ :=
  rfl

/-- Regarding a structured simplex as embedded in `ℝ^(r+1) × ℝ^d` does not change its graph in
`ℝ^∞`. -/
theorem StrSimplex.graphInf_stabilize (σ : StrSimplex F E r n d k l) :
    σ.stabilize.graphInf = σ.graphInf := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    have hv := (σ.toPBordSimplex.mem_verticalSpace_stabilize q.2.1 q.1.2).1 q.2.2
    refine ⟨⟨(q.1.1.dropLast, (fun i => q.1.2.1 i.castSucc, q.1.2.2)), q.2.1.1, hv.1⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · exact Prod.ext (extendZero_succ q.1.1.1 q.2.1.2).symm rfl
    · exact Prod.ext (extendZero_succ q.1.2.1 hv.2).symm rfl
  · rintro ⟨q, rfl⟩
    have hd : Total.dropLast ((Fin.snoc q.1.1.1 0 : Fin (r + 1) → ℝ), q.1.1.2) = q.1.1 :=
      Prod.ext (funext fun i => by simp [Total.dropLast]) rfl
    have hxM : ((Fin.snoc q.1.1.1 0 : Fin (r + 1) → ℝ), q.1.1.2) ∈
        σ.toPBordSimplex.stabilize.M := ⟨hd.symm ▸ q.2.1, by simp⟩
    have hvd : ((fun i => (Fin.snoc q.1.2.1 0 : Fin (r + 1) → ℝ) i.castSucc, q.1.2.2) :
        (Fin r → ℝ) × (Fin d → ℝ)) = q.1.2 := Prod.ext (funext fun i => by simp) rfl
    have hv : ((Fin.snoc q.1.2.1 0 : Fin (r + 1) → ℝ), q.1.2.2) ∈
        verticalSpace σ.toPBordSimplex.stabilize.M
          ((Fin.snoc q.1.1.1 0 : Fin (r + 1) → ℝ), q.1.1.2) := by
      refine (σ.toPBordSimplex.mem_verticalSpace_stabilize hxM _).2 ⟨?_, by simp⟩
      rw [hvd, hd]
      exact q.2.2
    refine ⟨⟨(((Fin.snoc q.1.1.1 0 : Fin (r + 1) → ℝ), q.1.1.2),
      ((Fin.snoc q.1.2.1 0 : Fin (r + 1) → ℝ), q.1.2.2)), hxM, hv⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · refine Prod.ext ?_ rfl
      change extendZero (r + 1) (Fin.snoc q.1.1.1 0) = extendZero r q.1.1.1
      rw [extendZero_succ _ (by simp)]
      congr 1
      funext i
      simp
    · refine Prod.ext ?_ rfl
      change extendZero (r + 1) (Fin.snoc q.1.2.1 0) = extendZero r q.1.2.1
      rw [extendZero_succ _ (by simp)]
      congr 1
      funext i
      simp
    · change σ.stabilize.total _ = σ.total q
      rw [StrSimplex.stabilize_total]
      exact σ.total_congr (Prod.ext hd hvd)

/-- The spaces of structured bordisms embedded in `ℝ^r × ℝ^d` increase with `r`: the graph of a
structured simplex embedded in `ℝ^r × ℝ^d` is also the graph of one embedded in `ℝ^r' × ℝ^d`,
with the same intervals, for every `r' ≥ r`. -/
theorem StrSimplex.exists_graphInf_eq {r' : ℕ} (h : r ≤ r') (σ : StrSimplex F E r n d k l) :
    ∃ τ : StrSimplex F E r' n d k l, τ.I = σ.I ∧ τ.graphInf = σ.graphInf := by
  induction r', h using Nat.le_induction with
  | base => exact ⟨σ, rfl, rfl⟩
  | succ r' _ ih =>
    obtain ⟨τ, hI, hG⟩ := ih
    exact ⟨τ.stabilize, hI, τ.graphInf_stabilize.trans hG⟩

end HigherBord
