/-
The two squares between the cut shifts of two levels over a part of a step.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutLifts

/-!
# The squares between two cut shifts

Over a part of a step without critical points the cut shifts of the two levels of the step, the
retiming of the step at one of its ends towards the value of the other and the motion of the
stabilised planar levels bound two squares with a common side.

## Main definitions

* `FusionFieldTheory.Handles.Tower.squareSide`, `FusionFieldTheory.Handles.Tower.squareSide'`:
  the sides of the square in the tetrahedron.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_partSquares`: **the two squares.**
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The side of the square with the first coordinate `v`. -/
def squareSide (v : Fin 2) : Fin 2 → Fin 4 := fun j => squareVertex (v, j)

/-- The side of the square with the second coordinate `v`. -/
def squareSide' (v : Fin 2) : Fin 2 → Fin 4 := fun j => squareVertex (j, v)

/-- The smooth steps of the two coordinates on the sides of the square. -/
theorem smoothWeight_squareSide (v : Fin 2) (s : ExtSimplex 1) :
    (smoothWeight ![0, 1, 0, 1] (ExtSimplex.map (squareSide v) s).1 = (v : ℕ) ∧
      smoothWeight ![0, 0, 1, 1] (ExtSimplex.map (squareSide v) s).1 =
        Real.smoothTransition (s.1 1)) ∧
      smoothWeight ![0, 1, 0, 1] (ExtSimplex.map (squareSide' v) s).1 =
        Real.smoothTransition (s.1 1) ∧
      smoothWeight ![0, 0, 1, 1] (ExtSimplex.map (squareSide' v) s).1 = (v : ℕ) := by
  have h₁ : (![0, 1, 0, 1] : Fin 4 → ℝ) ∘ squareSide v = fun _ => ((v : ℕ) : ℝ) := by
    funext j; fin_cases v <;> fin_cases j <;> simp [squareSide, squareVertex]
  have h₂ : (![0, 0, 1, 1] : Fin 4 → ℝ) ∘ squareSide v = ![0, 1] := by
    funext j; fin_cases v <;> fin_cases j <;> simp [squareSide, squareVertex]
  have h₃ : (![0, 1, 0, 1] : Fin 4 → ℝ) ∘ squareSide' v = ![0, 1] := by
    funext j; fin_cases v <;> fin_cases j <;> simp [squareSide', squareVertex]
  have h₄ : (![0, 0, 1, 1] : Fin 4 → ℝ) ∘ squareSide' v = fun _ => ((v : ℕ) : ℝ) := by
    funext j; fin_cases v <;> fin_cases j <;> simp [squareSide', squareVertex]
  have hv : Real.smoothTransition ((v : ℕ) : ℝ) = (v : ℕ) := by
    fin_cases v <;> simp [Real.smoothTransition.zero, Real.smoothTransition.one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [smoothWeight_map] <;>
    simp only [h₁, h₂, h₃, h₄, smoothWeight_const, smoothWeight_zero_one, hv]

variable {X X₂ Q Q' : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [MulAction (Matrix.rotationGroup 3) Q']
  [TopologicalSpace X₂] {E₂ : X₂ → Type}
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
  {φ : Q → OrthonormalFrameB 2 E₂} {φ' : Q' → OrthonormalFrameB 3 E}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
  {f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)}
  {T h : EuclideanSpace ℝ (Fin 3) → ℝ} {xs : Fin 2 → ℝ} {r : ℝ}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  [MulAction (Matrix.rotationGroup 3) Q'] in
/-- A face of a family of products over a part is the simplex with the restricted parameters. -/
theorem spatial_eq_of_lifted (N : NormalFrames φ φ' Φ f) (i : Fin 2) {l m : ℕ}
    {hxs : Monotone xs} {hr : 0 < r} {L : IntSimplex 0 l} {L' : IntSimplex 0 m}
    {τ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋l⦌}
    {G : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ} {θ t : ExtSimplex l → ℝ}
    (hI : τ.1.1 = partFamily xs hxs hr L) (hG : τ.1.2 0 = N.liftGraph i G θ t τ.1.1)
    (g : Fin (m + 1) → Fin (l + 1))
    {σ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋m⦌}
    {G' : ExtSimplex m → EuclideanSpace ℝ (Fin 3) → ℝ} {θ' t' : ExtSimplex m → ℝ}
    (hL : L.spatial g = L') (hI' : σ.1.1 = partFamily xs hxs hr L')
    (hG' : σ.1.2 0 = N.liftGraph i G' θ' t' σ.1.1)
    (hGG : ∀ s, G (ExtSimplex.map g s) = G' s) (hθ : ∀ s, θ (ExtSimplex.map g s) = θ' s)
    (ht : ∀ s, t (ExtSimplex.map g s) = t' s) :
    StableStrTuple.spatial g τ = σ := by
  have hs : (fun i => (τ.1.1 i).spatial g) = σ.1.1 := by
    rw [hI, hI', ← hL]
    exact spatial_partFamily hxs hr L g
  refine Subtype.ext (Prod.ext hs (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine ((congrArg (GraphInf.map g ⁻¹' ·) hG).trans (N.preimage_liftGraph _ _ _ _ _ _)).trans ?_
  rw [hs, hG', funext hGG, funext hθ, funext ht]

/-- **The two squares over a part.** Let `p ≤ p'` be two values of `h`, `v` one of the two ends,
`γ` and `δ` the retimings and the products of the cut shifts to the chain `i` at the two values,
`g` the retiming of the band from the value at `v` towards the other and `κ` the motion of the
stabilised levels.  Then a square of retimings has `γ v`, `g` and a constant path as sides, and
with the fourth side it shares a square of products with the sides `δ` and `κ`. -/
theorem exists_partSquares (N : NormalFrames φ φ' Φ f) (i : Fin 2) (hh : ContDiff ℝ ∞ h)
    (hR : ∀ q, h (chainTurn i q) = h q) (hT : T = fun q => chainSign i * h q)
    (hxs : Monotone xs) (hr : 0 < r) (hr1 : r ≤ 1) {lo hi p p' : ℝ} (hpp : p ≤ p')
    (hK : IsCompact {q | T q ∈ Icc lo hi})
    (hp : chainSign i * p - r ∈ Icc lo hi ∧ chainSign i * p + r ∈ Icc lo hi)
    (hp' : chainSign i * p' - r ∈ Icc lo hi ∧ chainSign i * p' + r ∈ Icc lo hi)
    (hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), xs 0 - r ≤ q 0 → q 0 ≤ xs 1 + r →
      T q ∈ Icc lo hi → fderiv ℝ T q ≠ 0 ∧ |q 1| < 2)
    (hends : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - xs j| ≤ r → T q ∈ Icc lo hi →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (v : Fin 2) {γ δ : Fin 2 → (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋1⦌}
    (hγI : (γ v).1.1 = partFamily xs hxs hr ((levelIntervals
      (fun _ : Fin 1 => chainSign i * ![p, p'] v) monotone_const hr).spatial fun _ => 0))
    (hγG : (γ v).1.2 0 = retimedGraph T (fun s => Real.smoothTransition (s.1 1))
      (fun _ => chainSign i * ![p, p'] v) (γ v).1.1 f)
    (hδI : ∀ u, (δ u).1.1 = partFamily xs hxs hr (mixIntervals (levelIntervals
      (fun _ : Fin 1 => chainSign i * ![p, p'] u) monotone_const hr) (IntSimplex.unit _ 0)))
    (hδG : ∀ u, (δ u).1.2 0 =
      N.liftGraph i (fun _ q => h q - ![p, p'] u) (shiftAngle i) shiftTime (δ u).1.1)
    {g : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋1⦌}
    (hgI : g.1.1 = partFamily xs hxs hr ((levelIntervals
      (fun _ : Fin 1 => chainSign i * ![p, p'] v) monotone_const hr).segment (levelIntervals
      (fun _ : Fin 1 => chainSign i * ![p, p'] v.rev) monotone_const hr)))
    (hgG : g.1.2 0 = retimedGraph T (fun s => Real.smoothTransition (s.1 1))
      (fun _ => chainSign i * ![p, p'] v.rev) g.1.1 f)
    {κ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋1⦌}
    (hκI : κ.1.1 = partFamily xs hxs hr (IntSimplex.unit _ 1))
    (hκG : κ.1.2 0 = N.liftGraph i
      (fun s q => h q - (p + Real.smoothTransition (s.1 1) * (p' - p))) (fun _ => 0) (fun _ => 1)
      κ.1.1) :
    ∃ R₁ R₂ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋3⦌,
      AvoidsIntervals (k := 1) (m := 2) R₁ ∧ AvoidsIntervals (k := 1) (m := 2) R₂ ∧
      StableStrTuple.spatial (squareSide 0) R₁ =
        StableStrTuple.spatial (fun _ : Fin 2 => (0 : Fin 2)) (γ v) ∧
      StableStrTuple.spatial (squareSide' v) R₁ = γ v ∧
      StableStrTuple.spatial (squareSide' v.rev) R₁ = g ∧
      StableStrTuple.spatial (squareSide 1) R₁ = StableStrTuple.spatial (squareSide 0) R₂ ∧
      (∀ u, StableStrTuple.spatial (squareSide' u) R₂ = δ u) ∧
      StableStrTuple.spatial (squareSide 1) R₂ = κ := by
  have hs : chainSign i = 1 ∨ chainSign i = -1 := by fin_cases i <;> simp [chainSign]
  have hTd : ContDiff ℝ ∞ T := hT ▸ contDiff_const.mul hh
  have hband : ∀ q, h q ∈ Icc p p' → T q ∈ Icc lo hi := fun q hq => by
    rw [hT]
    obtain ⟨h1, h2⟩ := hq
    rcases hs with hs | hs <;> rw [hs] at hp hp' ⊢ <;>
      exact ⟨by linarith [hp.1.1, hp'.1.1], by linarith [hp.2.2, hp'.2.2]⟩
  have hdT : ∀ q u, fderiv ℝ T q u = chainSign i * fderiv ℝ h q u := fun q u => by
    rw [hT, ((hh.differentiable (by simp) q).hasFDerivAt.const_mul (chainSign i)).fderiv]
    rfl
  have hs0 : chainSign i ≠ 0 := by rcases hs with hs | hs <;> simp [hs]
  have hpoint' : ∀ q : EuclideanSpace ℝ (Fin 3), xs 0 - r ≤ q 0 → q 0 ≤ xs 1 + r →
      h q ∈ Icc p p' → fderiv ℝ h q ≠ 0 ∧ |q 1| < 2 := fun q h1 h2 hq => by
    obtain ⟨h3, h4⟩ := hpoint q h1 h2 (hband q hq)
    exact ⟨fun h0 => h3 (ContinuousLinearMap.ext fun u => by simp [hdT, h0]), h4⟩
  have hends' : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - xs j| ≤ r →
      h q ∈ Icc p p' → fderiv ℝ h q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ h q (EuclideanSpace.single 2 1) ≠ 0 := fun j q h1 hq => by
    simpa [hdT, hs0] using hends j q h1 (hband q hq)
  have hK' : IsCompact {q | h q ∈ Icc p p'} :=
    hK.of_isClosed_subset (isClosed_Icc.preimage hh.continuous) hband
  obtain ⟨R₁, L₁, hL₁, hR₁I, hR₁a, hR₁G⟩ := exists_retimeSquare hTd hxs hr hr1
    (k := chainSign i * ![p, p'] v) (p := chainSign i * p) (p' := chainSign i * p') hK
    (by fin_cases v; exacts [hp, hp']) hp hp' hpoint hends f
  obtain ⟨R₂, L₂, hL₂, hR₂I, hR₂a, hR₂G⟩ := N.exists_liftSquare i hh hxs hr hr1 hK'
    ⟨le_rfl, hpp⟩ ⟨hpp, le_rfl⟩ hpoint' hends'
  refine ⟨R₁, R₂, hR₁a, hR₂a, ?_, ?_, ?_, ?_, fun u => ?_, ?_⟩
  · refine spatial_eq_of_retimed hR₁I hR₁G (squareSide 0) ?_
      ((congrArg (fun J j => (J j).spatial fun _ : Fin 2 => (0 : Fin 2)) hγI).trans
        (spatial_partFamily hxs hr _ _))
      ((congrArg (GraphInf.map (fun _ : Fin 2 => (0 : Fin 2)) ⁻¹' ·) hγG).trans
        (preimage_retimedGraph _ _ _ _ _)) (fun s => ?_) fun s => ?_
    · refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_)
      all_goals
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        simp [IntSimplex.spatial, hL₁, levelIntervals, (smoothWeight_squareSide 0 s).1.1]
    all_goals
      have h0 : Real.smoothTransition ((ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 2)) s).1 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by simp [ExtSimplex.map, ExtSimplex.pushforward])
      simp [(smoothWeight_squareSide 0 s).1.1, h0]
  · refine spatial_eq_of_retimed hR₁I hR₁G (squareSide' v) ?_ hγI hγG (fun s => ?_) fun s => ?_
    · refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_)
      all_goals
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        fin_cases v <;> simp [IntSimplex.spatial, hL₁, levelIntervals,
          (smoothWeight_squareSide _ s).2.1, (smoothWeight_squareSide _ s).2.2]
    · exact (smoothWeight_squareSide v s).2.1
    · fin_cases v <;>
        simp [(smoothWeight_squareSide _ s).2.1, (smoothWeight_squareSide _ s).2.2]
  · refine spatial_eq_of_retimed hR₁I hR₁G (squareSide' v.rev) ?_ hgI hgG (fun s => ?_) fun s => ?_
    · refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_)
      all_goals
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        fin_cases v <;> simp [IntSimplex.spatial, IntSimplex.segment, hL₁, levelIntervals,
          (smoothWeight_squareSide _ s).2.1, (smoothWeight_squareSide _ s).2.2] <;> ring
    · exact (smoothWeight_squareSide v.rev s).2.1
    · fin_cases v <;>
        simp [(smoothWeight_squareSide _ s).2.1, (smoothWeight_squareSide _ s).2.2]
  · have hJ : (fun j => (R₂.1.1 j).spatial (squareSide 0)) =
        partFamily xs hxs hr (L₂.spatial (squareSide 0)) := by
      rw [hR₂I]
      exact spatial_partFamily hxs hr _ _
    refine spatial_eq_of_retimed hR₁I hR₁G (squareSide 1)
      (σ := StableStrTuple.spatial (squareSide 0) R₂) (L' := L₂.spatial (squareSide 0))
      (a' := fun _ => 1) (c' := fun s => chainSign i * p +
        Real.smoothTransition (s.1 1) * (chainSign i * p' - chainSign i * p))
      ?_ hJ ?_ (fun s => ?_) fun s => ?_
    · refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_)
      all_goals
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        simp [IntSimplex.spatial, hL₁, hL₂, (smoothWeight_squareSide 1 s).1.1,
          (smoothWeight_squareSide 1 s).1.2, (smoothWeight_squareSide 0 s).1.1,
          (smoothWeight_squareSide 0 s).1.2]
        ring
    · refine (congrArg (GraphInf.map (squareSide 0) ⁻¹' ·) hR₂G).trans
        ((N.preimage_liftGraph _ _ _ _ _ _).trans
          (N.liftGraph_eq_retimedGraph i hh hR hT
            (c := fun s => p + smoothWeight ![0, 0, 1, 1] (ExtSimplex.map (squareSide 0) s).1 *
              (p' - p)) (fun s => ?_) (fun s => ?_) (fun s => ?_) _ fun s q t hb hq => ?_))
      · simp [(smoothWeight_squareSide 0 s).1.2]
        ring
      · simp [(smoothWeight_squareSide 0 s).1.1]
      · simp [(smoothWeight_squareSide 0 s).1.1]
      · have hc : h q ∈ Icc p p' := by
          obtain ⟨h0, h1⟩ := smoothWeight_mem_Icc ![0, 0, 1, 1]
            (ExtSimplex.map (squareSide 0) s).1
          rw [hq]
          constructor
          · nlinarith
          · nlinarith
        intro h0
        rw [hJ] at hb
        refine (exists_partVector hxs hr hr1 hpoint' hends' _ s q t hb hc).1.1 ?_
        rw [gradient] at h0
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h0
    · simp [(smoothWeight_squareSide 1 s).1.1]
    · simp [(smoothWeight_squareSide 1 s).1.1, (smoothWeight_squareSide 1 s).1.2]
  · refine spatial_eq_of_lifted N i hR₂I hR₂G (squareSide' u) ?_ (hδI u) (hδG u) (fun s => ?_)
      (fun s => ?_) fun s => ?_
    · refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_)
      all_goals
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        fin_cases u <;> simp [IntSimplex.spatial, IntSimplex.unit, mixIntervals, hL₂, levelIntervals,
          (smoothWeight_squareSide _ s).2.1, (smoothWeight_squareSide _ s).2.2]
    · funext q
      fin_cases u <;> simp [(smoothWeight_squareSide _ s).2.2]
    · exact congrArg (fun a => chainAngle i * (1 - a)) (smoothWeight_squareSide u s).2.1
    · exact (smoothWeight_squareSide u s).2.1
  · refine spatial_eq_of_lifted N i hR₂I hR₂G (squareSide 1) ?_ hκI hκG (fun s => ?_)
      (fun s => ?_) fun s => ?_
    · refine IntSimplex.ext (funext₂ fun j s => ?_) (funext₂ fun j s => ?_)
      all_goals
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        simp [IntSimplex.spatial, IntSimplex.unit, hL₂, (smoothWeight_squareSide 1 s).1.1]
    all_goals simp [(smoothWeight_squareSide 1 s).1.1, (smoothWeight_squareSide 1 s).1.2]

end FusionFieldTheory.Handles.Tower
