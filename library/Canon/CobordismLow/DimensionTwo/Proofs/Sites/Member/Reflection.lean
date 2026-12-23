import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Aligned
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Coordinates

/-!
# Two fold forms of one family

Reflecting the second coordinate turns a patch into a patch.  Patches with the same points near
given coordinates read frames and labels equally there, up to the linear change of coordinates.
Two patches with the times `(X, μ X + ε Y ^ 2)` of one fold have, at each coordinates, the same
point or reflected ones.  So they have the same points on an open set of coordinates on which a
quantity reversed by the reflection is positive on the frames of both.

## Main definitions

* `CobordismLow.Sites.reflectEquiv`: the reflection of the plane in the first axis.

## Main results

* `CobordismLow.Sites.IsPatchOf.reflect`: reflected patches.
* `CobordismLow.Sites.IsPatchOf.coordinateFrame_eq_of_eventually`: frames and labels are local.
* `CobordismLow.Sites.IsPatchOf.coordinateFrame_piece`: those in the patch of a piece.
* `CobordismLow.Sites.IsPatchOf.point_eq_of_oriented`: two oriented patches have the same points.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

/-- The reflection of the plane in the first axis. -/
def reflectEquiv : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight
    ![ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearEquiv.neg ℝ]

/-- The coordinates of a reflected vector. -/
theorem reflectEquiv_apply (u : Fin 2 → ℝ) : reflectEquiv u = ![u 0, -u 1] := by
  ext i
  fin_cases i <;> simp [reflectEquiv]

/-- The reflection is an involution. -/
theorem reflectEquiv_reflectEquiv (u : Fin 2 → ℝ) : reflectEquiv (reflectEquiv u) = u := by
  ext i
  fin_cases i <;> simp [reflectEquiv_apply]

/-- The reflection changes the sign of the determinant. -/
theorem frameDet_reflect (M : Fin 2 → Fin 2 → ℝ) :
    frameDet (fun j ↦ reflectEquiv (M j)) = -frameDet M := by
  simp [frameDet, reflectEquiv_apply]
  ring

variable {m N N' i : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {dom dom' : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {φ' : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N' → ℝ) × (Fin 2 → ℝ)}

/-- A patch read in reflected coordinates is a patch. -/
theorem IsPatchOf.reflect {M W : Set (Point 2 a.len)} (h : IsPatchOf M W dom φ) :
    IsPatchOf M W {q | (reflectEquiv q.1, q.2) ∈ dom} fun q ↦ φ (reflectEquiv q.1, q.2) := by
  have hR : Continuous fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦
      (reflectEquiv q.1, q.2) := by fun_prop
  refine ⟨h.isOpen.preimage hR, h.smooth.comp
    (f := fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ reflectEquiv q.1)
    (IsSmoothAlongFibres.of_contDiff (g := reflectEquiv) reflectEquiv.contDiff)
    (h.isOpen.preimage hR) h.isOpen fun q hq ↦ hq, fun q hq q' hq' e ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨h₁, -⟩ := Prod.ext_iff.1 (h.injOn hq hq' (Prod.ext e₁ e₂))
    exact Prod.ext (reflectEquiv.injective h₁) e₂
  · rw [show fibreDeriv (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦
      φ (reflectEquiv q.1, q.2)) q = _ from ((h.smooth.hasFDerivAt hq).comp q.1
        (f := fun x ↦ reflectEquiv x) reflectEquiv.hasFDerivAt).fderiv]
    exact (h.injective_fibreDeriv _ hq).comp reflectEquiv.injective
  · rw [← h.image_eq]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(reflectEquiv q.1, q.2), by simpa [reflectEquiv_reflectEquiv] using hq,
        by simp [reflectEquiv_reflectEquiv]⟩

variable {σ : StructuredFamily (fieldStructure labelType) m k a} {W W' : Set (Point 2 a.len)}
  {s : Canon.TopologicalSimplex a.len} {u : Fin 2 → ℝ}

/-- Patches with the same points near coordinates read frames and labels equally there, up to
the change of coordinates. -/
theorem IsPatchOf.coordinateFrame_eq_of_eventually (h : IsPatchOf σ.family.total W dom φ)
    (h' : IsPatchOf σ.family.total W' dom' φ') (g : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ))
    (hu : (u, s) ∈ dom) (hgu : (g u, s) ∈ dom')
    (hev : ∀ᶠ v in 𝓝 u, inclPoint N' (φ' (g v, s), s) = inclPoint N (φ (v, s), s)) :
    coordinateFrame σ φ' (g u, s) = (fun j ↦ g (coordinateFrame σ φ (u, s) j)) ∧
      (coordinateValue σ φ' (g u, s)).2 = (coordinateValue σ φ (u, s)).2 := by
  have hd : ∀ {n : ℕ} {D : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
      {ψ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin n → ℝ) × (Fin 2 → ℝ)}
      {V : Set (Point 2 a.len)}, IsPatchOf σ.family.total V D ψ →
      ∀ v, (v, s) ∈ D → ∀ L : Bordism.Ambient 2 →L[ℝ] ℝ,
        HasFDerivAt (fun w ↦ L (inclPoint n (ψ (w, s), s)).1)
          ((L.comp (inclLinear 2 n)).comp (fibreDeriv ψ (v, s))) v := fun {n D ψ V} hψ v hv L ↦ by
    have h' := ((L.comp (inclLinear 2 n)).hasFDerivAt (x := ψ (v, s))).comp v
      (hψ.smooth.hasFDerivAt (q := (v, s)) hv)
    simpa [inclPoint_eq, Function.comp_def] using h'
  have key : ∀ (L : Bordism.Ambient 2 →L[ℝ] ℝ) (w : Fin 2 → ℝ),
      L (inclLinear 2 N' (fibreDeriv φ' (g u, s) (g w))) =
        L (inclLinear 2 N (fibreDeriv φ (u, s) w)) := fun L w ↦
    DFunLike.congr_fun ((((hd h' (g u) hgu L).comp u g.hasFDerivAt).congr_of_eventuallyEq
      (hev.mono fun v hv ↦ congrArg (fun p : Point 2 a.len ↦ L p.1) hv.symm)).unique
        (hd h u hu L)) w
  have e : ∀ w, inclLinear 2 N' (fibreDeriv φ' (g u, s) (g w)) =
      inclLinear 2 N (fibreDeriv φ (u, s) w) := fun w ↦
    Prod.ext (funext fun j ↦ key ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin 2 → ℝ))) w)
      (funext fun j ↦ key ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin 2 → ℝ))) w)
  have hval : value σ ⟨_, (h'.mem_inter hgu).2⟩ = value σ ⟨_, (h.mem_inter hu).2⟩ :=
    congrArg (value σ) (Subtype.ext hev.self_of_nhds)
  refine ⟨funext fun j ↦ h'.injective_fibreDeriv _ hgu
    ((LeftInverse.injective projLinear_inclLinear) ?_), ?_⟩
  · refine (h'.fibreDeriv_frame hgu j).trans ?_
    refine (congrFun (congrArg Prod.fst hval) j).trans ?_
    exact (h.fibreDeriv_frame hu j).symm.trans (e _).symm
  · rw [h'.coordinateValue_eq hgu, h.coordinateValue_eq hu]
    exact congrArg Prod.snd hval

/-- The frames and labels in the patch of a piece are those in the patch. -/
theorem IsPatchOf.coordinateFrame_piece (h : IsPatchOf σ.family.total W dom φ) {m' : ℕ}
    {k' : Fin 2 → ℕ} {b : SimplexCategory}
    {τ : StructuredFamily (fieldStructure labelType) m' k' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (hτ : Stage.IsPiece i σ τ c) {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len}
    (hq : (q.1, c q.2) ∈ dom) (hq' : inclPoint N (φ (q.1, c q.2), q.2) ∈ τ.family.total) :
    coordinateFrame τ (fun r ↦ φ (r.1, c r.2)) q = coordinateFrame σ φ (q.1, c q.2) ∧
      (coordinateValue τ (fun r ↦ φ (r.1, c r.2)) q).2 =
        (coordinateValue σ φ (q.1, c q.2)).2 := by
  have hp := h.piece hτ
  have hmem : q ∈ {r : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len | (r.1, c r.2) ∈ dom ∧
      inclPoint N (φ (r.1, c r.2), r.2) ∈ τ.family.total} := ⟨hq, hq'⟩
  have hv : value τ ⟨_, (hp.mem_inter hmem).2⟩ = value σ ⟨_, (h.mem_inter hq).2⟩ :=
    (hτ.value_eq _ _).trans (congrArg (value σ) (Subtype.ext (by simp [inclPoint_eq])))
  refine ⟨funext fun j ↦ hp.injective_fibreDeriv _ hmem
    ((LeftInverse.injective projLinear_inclLinear) ?_), ?_⟩
  · exact (hp.fibreDeriv_frame hmem j).trans
      ((congrFun (congrArg Prod.fst hv) j).trans (h.fibreDeriv_frame hq j).symm)
  · rw [hp.coordinateValue_eq hmem, h.coordinateValue_eq hq]
    exact congrArg Prod.snd hv

variable {ε : ℝ} {μ μ' : ℝ × Canon.TopologicalSimplex a.len → ℝ}

/-- **Two oriented patches of a fold have the same points.** Two patches of one family with the
times of one fold agree on an open set of coordinates on which a quantity reversed by the
reflection is positive on the frames of both. -/
theorem IsPatchOf.point_eq_of_oriented (h : IsPatchOf σ.family.total univ dom φ)
    (h' : IsPatchOf σ.family.total univ dom' φ') (hε : ε ≠ 0)
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    (ht' : ∀ q ∈ dom', (φ' q).2 0 = q.1 0 ∧ (φ' q).2 1 = μ' (q.1 0, q.2) + ε * q.1 1 ^ 2)
    {S : Set (Fin 2 → ℝ)} (hS : IsOpen S)
    (hmem : ∀ v ∈ S, (v, s) ∈ dom ∧ (v, s) ∈ dom' ∧ (reflectEquiv v, s) ∈ dom' ∧
      μ' (v 0, s) = μ (v 0, s))
    (O : (Fin 2 → Fin 2 → ℝ) → ℝ) (hO : ∀ M, O (fun j ↦ reflectEquiv (M j)) = -O M)
    (hpos : ∀ v ∈ S, 0 < O (coordinateFrame σ φ (v, s)))
    (hpos' : ∀ v ∈ S, 0 < O (coordinateFrame σ φ' (reflectEquiv v, s))) :
    ∀ v ∈ S, inclPoint N' (φ' (v, s), s) = inclPoint N (φ (v, s), s) := by
  have hrefl : ∀ v ∈ S, inclPoint N' (φ' (v, s), s) = inclPoint N (φ (v, s), s) ∨
      inclPoint N' (φ' (reflectEquiv v, s), s) = inclPoint N (φ (v, s), s) := by
    intro v hv
    obtain ⟨hv₀, -, -, hμ⟩ := hmem v hv
    obtain ⟨⟨w, r⟩, hw, he⟩ : inclPoint N (φ (v, s), s) ∈
        (fun q ↦ inclPoint N' (φ' q, q.2)) '' dom' := by
      rw [h'.image_eq]
      exact ⟨trivial, (h.mem_inter hv₀).2⟩
    obtain rfl : r = s := by simpa [inclPoint_eq] using congrArg Prod.snd he
    have e₂ : (φ' (w, r)).2 = (φ (v, r)).2 := by
      have := congrArg (fun p : Point 2 a.len ↦ p.1.2) he
      simpa [inclPoint_eq, inclLinear] using this
    have e₀ : w 0 = v 0 := by
      have := congrFun e₂ 0
      rwa [(ht' _ hw).1, (ht _ hv₀).1] at this
    have e₁ := congrFun e₂ 1
    rw [(ht' _ hw).2, (ht _ hv₀).2] at e₁
    simp only [e₀, hμ, add_right_inj] at e₁
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hε e₁) with e₁ | e₁
    · refine Or.inl ?_
      rwa [show w = v from funext (Fin.forall_fin_two.2 ⟨e₀, e₁⟩)] at he
    · refine Or.inr ?_
      rwa [show w = reflectEquiv v from funext (Fin.forall_fin_two.2
        ⟨by simp [reflectEquiv_apply, e₀], by simp [reflectEquiv_apply, e₁]⟩)] at he
  by_contra! hbad
  obtain ⟨v, hv, hne⟩ := hbad
  have hc : ∀ {n : ℕ} {D : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
      {ψ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin n → ℝ) × (Fin 2 → ℝ)},
      IsPatchOf σ.family.total univ D ψ → (v, s) ∈ D →
        ContinuousAt (fun w ↦ inclPoint n (ψ (w, s), s)) v := fun {n D ψ} hψ hvD ↦
    (continuous_inclPoint n).continuousAt.comp
      (((hψ.smooth.continuousOn.continuousAt (hψ.isOpen.mem_nhds hvD)).comp
        (f := fun w : Fin 2 → ℝ ↦ (w, s)) (by fun_prop)).prodMk continuousAt_const)
  have hev : ∀ᶠ w in 𝓝 v, inclPoint N' (φ' (reflectEquiv w, s), s) = inclPoint N (φ (w, s), s) :=
    ((hS.eventually_mem hv).and (((hc h' (hmem v hv).2.1).prodMk (hc h (hmem v hv).1)
      ).eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds hne))).mono
        fun w ⟨hw, hw'⟩ ↦ (hrefl w hw).resolve_left hw'
  have hF := (h.coordinateFrame_eq_of_eventually h' reflectEquiv (hmem v hv).1
    (hmem v hv).2.2.1 hev).1
  have := hpos' v hv
  rw [hF, hO] at this
  linarith [hpos v hv]

end CobordismLow.Sites
