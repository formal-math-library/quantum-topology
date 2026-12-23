/-
Framed tori for three crossing families of circles with common frames.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Framed triples

Three families of smooth circles, crossing in pairs, with no common point of the three tori have
frames along their tori that at each common point of two of them differ by a rotation: the frames
along one torus are prescribed at two disjoint finite sets, so one field of matrices serves both
pairs.

## Main results

* `FarFloer.Signs.torus_inter_inter_eq_empty`: the tori of families without triple points.
* `FarFloer.Signs.exists_framedTriple`: framed triples exist.
-/

open Set Function FloerAnalysis HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Three families of circles without a triple point have tori without one. -/
theorem torus_inter_inter_eq_empty (hd : 0 < d)
    (h : ∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) :
    torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨⟨ha, hb⟩, hc⟩
  obtain ⟨σa, rfl⟩ := exists_param_of_mem_torus ha
  obtain ⟨σb, hσb⟩ := exists_param_of_mem_torus hb
  obtain ⟨σc, hσc⟩ := exists_param_of_mem_torus hc
  set P : Fin d → S := fun j => a j (σa j)
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P fun j => b j (σb j)).1 hσb.symm
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P fun j => c j (σc j)).1 hσc.symm
  let i : Fin d := ⟨0, hd⟩
  exact (h i (π.symm i) (τ.symm i)).le ⟨⟨⟨σa i, rfl⟩,
    ⟨σb (π.symm i), by simpa [P] using congrFun hπ (π.symm i)⟩⟩,
    ⟨σc (τ.symm i), by simpa [P] using congrFun hτ (τ.symm i)⟩⟩

/-- The matrices and angles at one common point of two tori. -/
theorem exists_crossing_frame (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    ∃ (φ : Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ),
      IsGeneric φ ∧ 0 < A.det ∧ 0 < B.det ∧
      ∀ v, torusFrame a (torusParam a x) A v =
        torusFrame b (torusParam b x) B (FloerAnalysis.TR.endRotation φ 1 v) := by
  obtain ⟨σa, hσa⟩ := exists_param_of_mem_torus hx.1
  obtain ⟨σb, hσb⟩ := exists_param_of_mem_torus hx.2
  rw [← hσa, torusParam_apply ha, hσa, ← hσb, torusParam_apply hb]
  exact exists_crossing_matrices hab (hσa.trans hσb.symm)

/-- A field of matrices along one torus with prescribed values at two disjoint finite sets. -/
theorem exists_matrixField_pair (hc : IsCurveFamily c) {I J : Set (SymmetricProductSpace S d)}
    (hI : I.Finite) (hJ : J.Finite) (hIc : I ⊆ torus (range ∘ c)) (hJc : J ⊆ torus (range ∘ c))
    (hIJ : Disjoint I J) (A : ∀ x ∈ I, Matrix (Fin d) (Fin d) ℝ)
    (B : ∀ x ∈ J, Matrix (Fin d) (Fin d) ℝ) (hA : ∀ x hx, 0 < (A x hx).det)
    (hB : ∀ x hx, 0 < (B x hx).det) :
    ∃ M : (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ,
      (∀ i j, ContDiff ℝ ∞ fun φ : Fin d → ℝ => M (fun k => Circle.exp (φ k)) i j) ∧
      (∀ σ, (M σ).det ≠ 0) ∧ (∀ x hx, M (torusParam c x) = A x hx) ∧
      ∀ x hx, M (torusParam c x) = B x hx := by
  classical
  obtain ⟨M, hMs, hMd, hM⟩ := exists_matrixField ((hI.union hJ).image (torusParam c))
    (fun σ => if h : SymmetricProductSpace.mk (fun k => c k (σ k)) ∈ I then A _ h else
      if h' : SymmetricProductSpace.mk (fun k => c k (σ k)) ∈ J then B _ h' else 1)
    (fun σ _ => by
      split_ifs with h h'
      · exact hA _ h
      · exact hB _ h'
      · simp)
  refine ⟨M, hMs, hMd, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus (hIc hx)
    rw [torusParam_apply hc]
    exact (hM σ ⟨_, Or.inl hx, torusParam_apply hc σ⟩).trans (dif_pos hx)
  · obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus (hJc hx)
    rw [torusParam_apply hc]
    exact (hM σ ⟨_, Or.inr hx, torusParam_apply hc σ⟩).trans
      ((dif_neg fun h => hIJ.le_bot ⟨h, hx⟩).trans (dif_pos hx))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]

/-- **Framed triples exist**: the tori of three crossing families of smooth circles without a
common point have frames, one along each torus, that are standard at the common points. -/
theorem exists_framedTriple (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅) :
    ∃ F : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)),
      F.ExtendsLocally := by
  classical
  set I := torus (range ∘ a) ∩ torus (range ∘ b) with hI
  set J := torus (range ∘ b) ∩ torus (range ∘ c) with hJ
  set L := torus (range ∘ a) ∩ torus (range ∘ c) with hL
  have hd : ∀ x, x ∈ torus (range ∘ a) → x ∈ torus (range ∘ b) → x ∈ torus (range ∘ c) → False :=
    fun x h₁ h₂ h₃ => hno.le ⟨⟨h₁, h₂⟩, h₃⟩
  choose φ A B hφ hA hB hrot using fun x (hx : x ∈ I) => exists_crossing_frame ha hb hab hx
  choose φ' B' C' hφ' hB' hC' hrot' using fun x (hx : x ∈ J) => exists_crossing_frame hb hc hbc hx
  choose φ'' A'' C'' hφ'' hA'' hC'' hrot'' using
    fun x (hx : x ∈ L) => exists_crossing_frame ha hc hac hx
  obtain ⟨Ma, hMas, hMad, hMaI, hMaL⟩ := exists_matrixField_pair ha
    (finite_generators ha hb hab) (finite_generators ha hc hac) inter_subset_left inter_subset_left
    (disjoint_left.2 fun x h h' => hd x h.1 h.2 h'.2) A A'' hA hA''
  obtain ⟨Mb, hMbs, hMbd, hMbI, hMbJ⟩ := exists_matrixField_pair hb
    (finite_generators ha hb hab) (finite_generators hb hc hbc) inter_subset_right inter_subset_left
    (disjoint_left.2 fun x h h' => hd x h.1 h.2 h'.2) B B' hB hB'
  obtain ⟨Mc, hMcs, hMcd, hMcJ, hMcL⟩ := exists_matrixField_pair hc
    (finite_generators hb hc hbc) (finite_generators ha hc hac) inter_subset_right
    inter_subset_right (disjoint_left.2 fun x h h' => hd x h'.1 h.1 h.2) C' C'' hC' hC''
  let fa := fun x => torusFrame a (torusParam a x) (Ma (torusParam a x))
  let fb := fun x => torusFrame b (torusParam b x) (Mb (torusParam b x))
  let fc := fun x => torusFrame c (torusParam c x) (Mc (torusParam c x))
  have sa := fun (γ : ℝ → SymmetricProductSpace S d) (s : Set ℝ)
      (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s) (hm : MapsTo γ s (torus (range ∘ a)))
      v => contMDiffOn_torusFrame ha has hMas hγ hm v
  have sb := fun (γ : ℝ → SymmetricProductSpace S d) (s : Set ℝ)
      (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s) (hm : MapsTo γ s (torus (range ∘ b)))
      v => contMDiffOn_torusFrame hb hbs hMbs hγ hm v
  have sc := fun (γ : ℝ → SymmetricProductSpace S d) (s : Set ℝ)
      (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s) (hm : MapsTo γ s (torus (range ∘ c)))
      v => contMDiffOn_torusFrame hc hcs hMcs hγ hm v
  have ea := extendsLocallyAlong_torusFrame ha has hMas
  have eb := extendsLocallyAlong_torusFrame hb hbs hMbs
  have ec := extendsLocallyAlong_torusFrame hc hcs hMcs
  refine ⟨{
    ab :=
      { frameα := fa, frameβ := fb, angle := fun x => if h : x ∈ I then φ x h else 0
        bijective_α := fun _ _ => bijective_torusFrame ha _ (hMad _)
        bijective_β := fun _ _ => bijective_torusFrame hb _ (hMbd _)
        image_α := fun _ hx => image_torusFrame ha has hMad hx
        image_β := fun _ hx => image_torusFrame hb hbs hMbd hx
        smooth_α := sa, smooth_β := sb
        isGeneric := fun x hx => by
          rw [dif_pos hx]
          exact hφ x hx
        rotation := fun x hx v => by
          simp only [fa, fb]
          rw [dif_pos hx, hMaI x hx, hMbI x hx]
          exact hrot x hx v }
    bc :=
      { frameα := fb, frameβ := fc, angle := fun x => if h : x ∈ J then φ' x h else 0
        bijective_α := fun _ _ => bijective_torusFrame hb _ (hMbd _)
        bijective_β := fun _ _ => bijective_torusFrame hc _ (hMcd _)
        image_α := fun _ hx => image_torusFrame hb hbs hMbd hx
        image_β := fun _ hx => image_torusFrame hc hcs hMcd hx
        smooth_α := sb, smooth_β := sc
        isGeneric := fun x hx => by
          rw [dif_pos hx]
          exact hφ' x hx
        rotation := fun x hx v => by
          simp only [fb, fc]
          rw [dif_pos hx, hMbJ x hx, hMcJ x hx]
          exact hrot' x hx v }
    ac :=
      { frameα := fa, frameβ := fc, angle := fun x => if h : x ∈ L then φ'' x h else 0
        bijective_α := fun _ _ => bijective_torusFrame ha _ (hMad _)
        bijective_β := fun _ _ => bijective_torusFrame hc _ (hMcd _)
        image_α := fun _ hx => image_torusFrame ha has hMad hx
        image_β := fun _ hx => image_torusFrame hc hcs hMcd hx
        smooth_α := sa, smooth_β := sc
        isGeneric := fun x hx => by
          rw [dif_pos hx]
          exact hφ'' x hx
        rotation := fun x hx v => by
          simp only [fa, fc]
          rw [dif_pos hx, hMaL x hx, hMcL x hx]
          exact hrot'' x hx v }
    frame_α := fun _ _ => rfl
    frame_β := fun _ _ => rfl
    frame_γ := fun _ _ => rfl }, ⟨ea, eb⟩, ⟨eb, ec⟩, ⟨ea, ec⟩⟩

end FarFloer.Signs

end
