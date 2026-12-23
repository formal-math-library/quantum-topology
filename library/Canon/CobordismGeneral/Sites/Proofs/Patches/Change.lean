import Canon.CobordismGeneral.Sites.Proofs.Patches.Coordinates

/-!
# The coordinates of frames and labels under changes of patches

Two patches with the same points near coordinates read frames and labels equally there, up to the
change of coordinates, and so do the patch of a piece and the patch of the family.

## Main results

* `CobordismGeneral.Sites.IsPatchOf.coordinateFrame_eq_of_eventually`.
* `CobordismGeneral.Sites.IsPatchOf.coordinateFrame_piece`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Sites

variable {n m N N' i : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
  {dom dom' : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin n → ℝ)}
  {φ' : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → (Fin N' → ℝ) × (Fin n → ℝ)}
  {σ : StructuredFamily (fieldStructure (labelType n)) m k a} {W W' : Set (Point n a.len)}
  {s : Canon.TopologicalSimplex a.len} {u : Fin n → ℝ}

/-- Patches with the same points near coordinates read frames and labels equally there, up to
the change of coordinates. -/
theorem IsPatchOf.coordinateFrame_eq_of_eventually (h : IsPatchOf σ.family.total W dom φ)
    (h' : IsPatchOf σ.family.total W' dom' φ') (g : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (hu : (u, s) ∈ dom) (hgu : (g u, s) ∈ dom')
    (hev : ∀ᶠ v in 𝓝 u, inclPoint N' (φ' (g v, s), s) = inclPoint N (φ (v, s), s)) :
    coordinateFrame σ φ' (g u, s) = (fun j ↦ g (coordinateFrame σ φ (u, s) j)) ∧
      (coordinateValue σ φ' (g u, s)).2 = (coordinateValue σ φ (u, s)).2 := by
  have hd : ∀ {M : ℕ} {D : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)}
      {ψ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len → (Fin M → ℝ) × (Fin n → ℝ)}
      {V : Set (Point n a.len)}, IsPatchOf σ.family.total V D ψ →
      ∀ v, (v, s) ∈ D → ∀ L : Ambient n →L[ℝ] ℝ,
        HasFDerivAt (fun w ↦ L (inclPoint M (ψ (w, s), s)).1)
          ((L.comp (inclLinear n M)).comp (fibreDeriv ψ (v, s))) v := fun {M D ψ V} hψ v hv L ↦ by
    have h' := ((L.comp (inclLinear n M)).hasFDerivAt (x := ψ (v, s))).comp v
      (hψ.smooth.hasFDerivAt (q := (v, s)) hv)
    simpa [inclPoint_eq, Function.comp_def] using h'
  have key : ∀ (L : Ambient n →L[ℝ] ℝ) (w : Fin n → ℝ),
      L (inclLinear n N' (fibreDeriv φ' (g u, s) (g w))) =
        L (inclLinear n N (fibreDeriv φ (u, s) w)) := fun L w ↦
    DFunLike.congr_fun ((((hd h' (g u) hgu L).comp u g.hasFDerivAt).congr_of_eventuallyEq
      (hev.mono fun v hv ↦ congrArg (fun p : Point n a.len ↦ L p.1) hv.symm)).unique
        (hd h u hu L)) w
  have e : ∀ w, inclLinear n N' (fibreDeriv φ' (g u, s) (g w)) =
      inclLinear n N (fibreDeriv φ (u, s) w) := fun w ↦
    Prod.ext (funext fun j ↦ key ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))) w)
      (funext fun j ↦ key ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))) w)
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
    {k' : Fin n → ℕ} {b : SimplexCategory}
    {τ : StructuredFamily (fieldStructure (labelType n)) m' k' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (hτ : Stage.IsPiece i σ τ c) {q : (Fin n → ℝ) × Canon.TopologicalSimplex b.len}
    (hq : (q.1, c q.2) ∈ dom) (hq' : inclPoint N (φ (q.1, c q.2), q.2) ∈ τ.family.total) :
    coordinateFrame τ (fun r ↦ φ (r.1, c r.2)) q = coordinateFrame σ φ (q.1, c q.2) ∧
      (coordinateValue τ (fun r ↦ φ (r.1, c r.2)) q).2 =
        (coordinateValue σ φ (q.1, c q.2)).2 := by
  have hp := h.piece hτ
  have hmem : q ∈ {r : (Fin n → ℝ) × Canon.TopologicalSimplex b.len | (r.1, c r.2) ∈ dom ∧
      inclPoint N (φ (r.1, c r.2), r.2) ∈ τ.family.total} := ⟨hq, hq'⟩
  have hv : value τ ⟨_, (hp.mem_inter hmem).2⟩ = value σ ⟨_, (h.mem_inter hq).2⟩ :=
    (hτ.value_eq _ _).trans (congrArg (value σ) (Subtype.ext (by simp [inclPoint_eq])))
  refine ⟨funext fun j ↦ hp.injective_fibreDeriv _ hmem
    ((LeftInverse.injective projLinear_inclLinear) ?_), ?_⟩
  · exact (hp.fibreDeriv_frame hmem j).trans
      ((congrFun (congrArg Prod.fst hv) j).trans (h.fibreDeriv_frame hq j).symm)
  · rw [hp.coordinateValue_eq hmem, h.coordinateValue_eq hq]
    exact congrArg Prod.snd hv

end CobordismGeneral.Sites
