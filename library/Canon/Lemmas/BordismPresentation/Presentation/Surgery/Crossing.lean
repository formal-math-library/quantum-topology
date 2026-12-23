/-
The change of order of two critical points on one level.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.CrossingSides
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabExists
import Canon.Lemmas.Manifold.FiberwiseCritical

/-!
# Change of order of two critical points

A Morse function with two critical points `p`, `q` on one level is pushed apart in the two
possible ways by bumps at `q` and at `p`.  The pieces of the two cuts between the points satisfy
the hypotheses of the exchange rule, so the two products of their values agree.

## Main results

* `BordismPresentation.IsMorseFunctionOn.eventually_add_mul`: small multiples of a function which
  is constant near the critical points keep these.
* `BordismPresentation.Surgery.exists_el_comp_el_eq`: the change of order.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

/-- Adding a small multiple of a function which is constant near every critical point and zero
near the ends keeps a Morse function one, with the same critical points. -/
theorem IsMorseFunctionOn.eventually_add_mul {m : ℕ} {M N : ClosedOrientedManifold m}
    {W : BordismB M N} {f φ : W.carrier → ℝ} {a b : ℝ} (h : IsMorseFunctionOn W f a b)
    (hφ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (hloc : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → ∃ r : ℝ, φ =ᶠ[𝓝 x] fun _ => r)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ W.collarNhd ε, φ x = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), IsMorseFunctionOn W (fun x => f x + s * φ x) a b ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (fun x => f x + s * φ x) x} =
        {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} := by
  classical
  obtain ⟨ε, hε, hzero⟩ := hcol
  obtain ⟨εi, hεi, hi⟩ := h.inCollar
  obtain ⟨εo, hεo, ho⟩ := h.outCollar
  have h0 : (fun x => f x + (0 : ℝ) * φ x) = f := by simp
  obtain ⟨S, c, hS, -, hev⟩ := IsMorseFunctionOn.exists_criticalPoints_family (W := W)
    (K := fun (s : ℝ) x => f x + s * φ x) (t := 0) (a := a) (b := b) (h0.symm ▸ h)
    ((h.contMDiff.comp contMDiff_snd).add (contMDiff_fst.mul (hφ.comp contMDiff_snd)))
    ⟨min ε (min εi εo), lt_min hε (lt_min hεi hεo), Eventually.of_forall fun s =>
      ⟨fun p hp => by
        rw [hzero _ (Or.inl ⟨p, hp.trans_le (min_le_left _ _), rfl⟩), mul_zero, add_zero]
        exact hi p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      fun p hp => by
        rw [hzero _ (Or.inr ⟨p, hp.trans_le (min_le_left _ _), rfl⟩), mul_zero, add_zero]
        exact ho p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩
  have hS' : ∀ x, x ∈ S ↔ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x := fun x => by
    rw [hS x, show (fun y => f y + (0 : ℝ) * φ y) = f from h0]
  filter_upwards [hev] with s hs
  refine ⟨hs.1, ?_⟩
  have hstay : ∀ x ∈ S, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (fun x => f x + s * φ x) x := by
    intro x hx
    obtain ⟨r, hr⟩ := hloc x ((hS' x).1 hx)
    exact (Manifold.isCriticalPoint_congr_of_eventuallyEq (g := fun y => f y + s * r)
      (hr.mono fun y hy => show f y + s * φ y = f y + s * r by rw [hy])).2
      ((Manifold.isCriticalPoint_add_const_iff _).2 ((hS' x).1 hx))
  have hSeq : S = S.image fun p => c p s := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_image.2 ((hs.2.1 x).1 (hstay x hx))) Finset.card_image_le
  ext x
  exact ((hs.2.1 x).trans Finset.mem_image.symm).trans
    ((Iff.of_eq (congrArg (x ∈ ·) hSeq.symm)).trans (hS' x))

namespace Surgery

/-- An upper circle of the opposite function is one of a constant minus the function. -/
theorem IsUpperCircle.const_sub_of_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {f : W → ℝ} {p : W} {σ : C(Circle, W)}
    (h : IsUpperCircle I (fun x => -f x) p σ) (s : ℝ) :
    IsUpperCircle I (fun x => s - f x) p σ := by
  have h' := h.add_const s
  rwa [show (fun x => -f x + s) = fun x => s - f x from funext fun x => by ring] at h'

namespace Piece

variable {L M : ClosedOrientedManifold 2} {x : L ⟶ M}

/-- Exactly the pieces of index one have an outgoing circle. -/
theorem isSome_outCircle : ∀ P : Piece x, P.outCircle.isSome = (P.index == 1)
  | .zero _ | .one _ _ | .two _ _ | .three _ => rfl

/-- Exactly the pieces of index two have an incoming circle. -/
theorem isSome_inCircle : ∀ P : Piece x, P.inCircle.isSome = (P.index == 2)
  | .zero _ | .one _ _ | .two _ _ | .three _ => rfl

/-- A piece with an outgoing circle has index one. -/
theorem index_eq_one {P : Piece x} {γ} (h : γ ∈ P.outCircle) : P.index = 1 := by
  have h' := P.isSome_outCircle
  rw [show P.outCircle = some γ from h, Option.isSome_some] at h'
  exact eq_of_beq h'.symm

/-- A piece with an incoming circle has index two. -/
theorem index_eq_two {P : Piece x} {γ} (h : γ ∈ P.inCircle) : P.index = 2 := by
  have h' := P.isSome_inCircle
  rw [show P.inCircle = some γ from h, Option.isSome_some] at h'
  exact eq_of_beq h'.symm

end Piece

/-- Optional values present together are related when their values are. -/
theorem optionRel_of_isSome_eq {α β : Type*} {r : α → β → Prop} {s : Option α} {t : Option β}
    (hst : s.isSome = t.isSome) (h : ∀ x ∈ s, ∀ y ∈ t, r x y) : Option.Rel r s t := by
  cases s <;> cases t <;> simp at hst
  · exact .none
  · exact .some (h _ rfl _ rfl)

variable {D : Type*} [Category D] {M N : ClosedOrientedManifold 2} {W : BordismB M N}
  {f φ ψ : W.carrier → ℝ} {a b : ℝ} {p q : W.carrier}

/-- **Change of order.**  Let `f` have exactly the critical points `p` and `q`, on one level.  For
every small `e` the functions `f + e ψ` and `f + e φ`, with bumps at `q` and at `p`, are Morse
functions with these critical points, and for cuts of both at `f p + e / 2` the products of the
values of the pieces agree. -/
theorem exists_el_comp_el_eq (R : Rules D) (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p, q}) (hv : f p = f q)
    (hφ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ ψ)
    (hφp : φ =ᶠ[𝓝 p] 1) (hψq : ψ =ᶠ[𝓝 q] 1) (hdis : Disjoint (tsupport φ) (tsupport ψ))
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ W.collarNhd ε, φ x = 0 ∧ ψ x = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e ∈ Ioo 0 ε₀,
      (IsMorseFunctionOn W (fun x => f x + e * ψ x) a b ∧
        {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => f x + e * ψ x) x} = {p, q}) ∧
      (IsMorseFunctionOn W (fun x => f x + e * φ x) a b ∧
        {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => f x + e * φ x) x} = {p, q}) ∧
      ∀ {L L' : ClosedOrientedManifold 2} {W₁ : BordismB M L} {W₂ : BordismB L N}
        {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
        {W₁' : BordismB M L'} {W₂' : BordismB L' N}
        {j₁' : W₁'.carrier → W.carrier} {j₂' : W₂'.carrier → W.carrier},
        IsCut W (fun x => f x + e * ψ x) a (f p + e / 2) b W₁ W₂ j₁ j₂ →
        IsCut W (fun x => f x + e * φ x) a (f p + e / 2) b W₁' W₂' j₁' j₂' →
        ∀ {p₁ : W₁.carrier} {q₂ : W₂.carrier} {q₁ : W₁'.carrier} {p₂ : W₂'.carrier},
          j₁ p₁ = p → j₂ q₂ = q → j₁' q₁ = q → j₂' p₂ = p →
        ∀ {P : Piece (Hom.mk W₁ : M ⟶ L)} {Q : Piece (Hom.mk W₂ : L ⟶ N)}
          {Q' : Piece (Hom.mk W₁' : M ⟶ L')} {P' : Piece (Hom.mk W₂' : L' ⟶ N)},
          IsSlabPiece W₁ ((fun x => f x + e * ψ x) ∘ j₁) p₁ P →
          IsSlabPiece W₂ ((fun x => f x + e * ψ x) ∘ j₂) q₂ Q →
          IsSlabPiece W₁' ((fun x => f x + e * φ x) ∘ j₁') q₁ Q' →
          IsSlabPiece W₂' ((fun x => f x + e * φ x) ∘ j₂') p₂ P' →
          R.el P ≫ R.el Q = R.el Q' ≫ R.el P' := by
  obtain ⟨εc, hεc, hcol⟩ := hcol
  have hp : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p := hC.ge (mem_insert p _)
  have hq : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f q := hC.ge (mem_insert_of_mem p rfl)
  have hC' : {x : W.reverse.carrier |
      Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => a + b - f x) x} = {p, q} :=
    (Set.ext fun _ => Manifold.isCriticalPoint_const_sub_iff _).trans hC
  have hpψ : p ∉ tsupport ψ := fun hx =>
    hdis.ne_of_mem (subset_tsupport φ (by simp [hφp.eq_of_nhds])) hx rfl
  have hqφ : q ∉ tsupport φ := fun hx =>
    hdis.ne_of_mem hx (subset_tsupport ψ (by simp [hψq.eq_of_nhds])) rfl
  set Up := interior {x | φ x = 1} \ tsupport ψ with hUpdef
  set Uq := interior {x | ψ x = 1} \ tsupport φ with hUqdef
  have hUp : Up ∈ 𝓝 p :=
    (isOpen_interior.sdiff (isClosed_tsupport ψ)).mem_nhds ⟨mem_interior_iff_mem_nhds.2 hφp, hpψ⟩
  have hUq : Uq ∈ 𝓝 q :=
    (isOpen_interior.sdiff (isClosed_tsupport φ)).mem_nhds ⟨mem_interior_iff_mem_nhds.2 hψq, hqφ⟩
  have hUp₁ : ∀ x ∈ Up, φ x = 1 := fun x hx => (interior_subset (s := {x | φ x = 1}) hx.1 :)
  have hUp₀ : ∀ x ∈ Up, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx.2
  have hUq₁ : ∀ x ∈ Uq, ψ x = 1 := fun x hx => (interior_subset (s := {x | ψ x = 1}) hx.1 :)
  have hUq₀ : ∀ x ∈ Uq, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx.2
  have hUpq : Disjoint Up Uq := Set.disjoint_left.2 fun x hx hx' =>
    zero_ne_one ((hUp₀ x hx).symm.trans (hUq₁ x hx'))
  have hp' : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => a + b - f x) p :=
    hC'.ge (mem_insert p _)
  have hq' : Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => a + b - f x) q :=
    hC'.ge (mem_insert_of_mem p rfl)
  obtain ⟨η₁, hη₁, side₁⟩ := exists_sideCircles (q := q) h hp rfl hUp
  obtain ⟨η₂, hη₂, side₂⟩ := exists_sideCircles (q := p) h hq hv.symm hUq
  obtain ⟨η₃, hη₃, side₃⟩ := exists_sideCircles (W := W.reverse) (q := q) h.reverse hp' rfl hUp
  obtain ⟨η₄, hη₄, side₄⟩ := exists_sideCircles (W := W.reverse) (q := p) h.reverse hq'
    (show a + b - f q = a + b - f p by rw [hv]) hUq
  obtain ⟨hpa, hpb⟩ := h.apply_mem_Ioo_of_isCriticalPoint hp
  obtain ⟨η, hη, hηlt⟩ := exists_between (show (0 : ℝ) <
      min (min η₁ η₂) (min (min η₃ η₄) (min (b - f p) (f p - a))) from
    lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hη₃ hη₄) (lt_min (by linarith) (by linarith))))
  simp only [lt_min_iff] at hηlt
  obtain ⟨⟨hl₁, hl₂⟩, ⟨hl₃, hl₄⟩, hlb, hla⟩ := hηlt
  obtain ⟨Θ, hΘ, htr⟩ := h.exists_levelTransport (d := f p + η) (by linarith) fun x hx => by
    rcases hC.le hx with rfl | rfl <;> linarith
  obtain ⟨Θ', hΘ', htr'⟩ := h.reverse.exists_levelTransport (d := a + b - f p + η) (by linarith)
    fun x hx => by rcases hC'.le hx with rfl | rfl <;> linarith
  obtain ⟨B₁, hB₁⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨B, hB₀, hBφ, hBψ⟩ : ∃ B : ℝ, 0 ≤ B ∧ (∀ x, |φ x| ≤ B) ∧ ∀ x, |ψ x| ≤ B :=
    ⟨max 0 (max B₁ B₂), le_max_left _ _,
      fun x => (hB₁ x (mem_univ x)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun x => (hB₂ x (mem_univ x)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hMψ := h.eventually_add_mul hψ (fun x hx => by
    rcases hC.le hx with rfl | rfl
    · exact ⟨0, eventually_of_mem hUp hUp₀⟩
    · exact ⟨1, hψq⟩) ⟨εc, hεc, fun x hx => (hcol x hx).2⟩
  have hMφ := h.eventually_add_mul hφ (fun x hx => by
    rcases hC.le hx with rfl | rfl
    · exact ⟨1, hφp⟩
    · exact ⟨0, eventually_of_mem hUq hUq₀⟩) ⟨εc, hεc, fun x hx => (hcol x hx).1⟩
  obtain ⟨δ, hδ, hδM⟩ := Metric.eventually_nhds_iff.1 (hMψ.and hMφ)
  refine ⟨min δ (η / (1 + B)), lt_min hδ (div_pos hη (by linarith)), fun e he => ?_⟩
  obtain ⟨he₀, he₁⟩ := he
  rw [lt_min_iff] at he₁
  have heB : e + e * B < η := by
    have := (lt_div_iff₀ (by linarith)).1 he₁.2
    linarith
  have heB₀ : 0 ≤ e * B := mul_nonneg he₀.le hB₀
  obtain ⟨⟨hMq, hCq⟩, hMp, hCp⟩ := hδM (y := e) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos he₀]; exact he₁.1)
  rw [hC] at hCq hCp
  refine ⟨⟨hMq, hCq⟩, ⟨hMp, hCp⟩, @fun L L' W₁ W₂ j₁ j₂ W₁' W₂' j₁' j₂' C₁ C₂ p₁ q₂ q₁ p₂
    hp₁ hq₂ hq₁ hp₂ P Q Q' P' hP hQ hQ' hP' => ?_⟩
  set Fq := fun x => f x + e * ψ x with hFq
  set Fp := fun x => f x + e * φ x with hFp
  -- the two functions near the points and far from `f`
  have hqUp : ∀ x ∈ Up, Fq x = f x + 0 := fun x hx => by simp [Fq, hUp₀ x hx]
  have hpUp : ∀ x ∈ Up, Fp x = f x + e := fun x hx => by simp [Fp, hUp₁ x hx]
  have hqUq : ∀ x ∈ Uq, Fq x = f x + e := fun x hx => by simp [Fq, hUq₁ x hx]
  have hpUq : ∀ x ∈ Uq, Fp x = f x + 0 := fun x hx => by simp [Fp, hUq₀ x hx]
  have hκq : ∀ x, |Fq x - f x| ≤ e * B := fun x => by
    simp only [Fq, add_sub_cancel_left, abs_mul, abs_of_pos he₀]
    exact mul_le_mul_of_nonneg_left (hBψ x) he₀.le
  have hκp : ∀ x, |Fp x - f x| ≤ e * B := fun x => by
    simp only [Fp, add_sub_cancel_left, abs_mul, abs_of_pos he₀]
    exact mul_le_mul_of_nonneg_left (hBφ x) he₀.le
  have hqp : Fq p = f p := (hqUp p (mem_of_mem_nhds hUp)).trans (add_zero _)
  have hqq : Fq q = f p + e := (hqUq q (mem_of_mem_nhds hUq)).trans (by rw [hv])
  have hpp : Fp p = f p + e := hpUp p (mem_of_mem_nhds hUp)
  have hpq : Fp q = f p := (hpUq q (mem_of_mem_nhds hUq)).trans (by rw [hv, add_zero])
  have hrev : ∀ {F : W.carrier → ℝ} {S : Set W.carrier} {s : ℝ}, (∀ x ∈ S, F x = f x + s) →
      ∀ x ∈ S, a + b - F x = a + b - f x + -s := fun hF x hx => by rw [hF x hx]; ring
  have hrevκ : ∀ {F : W.carrier → ℝ}, (∀ x, |F x - f x| ≤ e * B) →
      ∀ x, |a + b - F x - (a + b - f x)| ≤ e * B := fun {F} hF x => by
    rw [show a + b - F x - (a + b - f x) = -(F x - f x) by ring, abs_neg]
    exact hF x
  have hCq' : {x : W.reverse.carrier |
      Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => a + b - Fq x) x} = {p, q} :=
    (Set.ext fun _ => Manifold.isCriticalPoint_const_sub_iff _).trans hCq
  have hCp' : {x : W.reverse.carrier |
      Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => a + b - Fp x) x} = {p, q} :=
    (Set.ext fun _ => Manifold.isCriticalPoint_const_sub_iff _).trans hCp
  -- the indices
  have hidx : ∀ {k k' : ℕ} {x : W.carrier}, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x →
      k ≤ 3 → k' ≤ 3 → HasIndexAt (𝓡∂ (2 + 1)) f x k (3 - k) →
      HasIndexAt (𝓡∂ (2 + 1)) f x k' (3 - k') → k = k' := fun hx hk hk' h₁ h₂ =>
    (h₁.unique h.contMDiff (h.isInteriorPoint hx) hx h₂
      (by rw [finrank_euclideanSpace_fin]; omega) (by rw [finrank_euclideanSpace_fin]; omega)).1
  have hiP : P.index = P'.index := hidx hp P.index_le_three P'.index_le_three
    (hasIndexAt_of_isPart C₁.isPart_left hP.hasIndexAt hp₁ (eventually_of_mem hUp hqUp))
    (hasIndexAt_of_isPart C₂.isPart_right hP'.hasIndexAt hp₂ (eventually_of_mem hUp hpUp))
  have hiQ : Q.index = Q'.index := hidx hq Q.index_le_three Q'.index_le_three
    (hasIndexAt_of_isPart C₁.isPart_right hQ.hasIndexAt hq₂ (eventually_of_mem hUq hqUq))
    (hasIndexAt_of_isPart C₂.isPart_left hQ'.hasIndexAt hq₁ (eventually_of_mem hUq hpUq))
  have soP : P.outCircle.isSome = P'.outCircle.isSome := by
    rw [P.isSome_outCircle, P'.isSome_outCircle, hiP]
  have siP : P.inCircle.isSome = P'.inCircle.isSome := by
    rw [P.isSome_inCircle, P'.isSome_inCircle, hiP]
  have soQ : Q'.outCircle.isSome = Q.outCircle.isSome := by
    rw [Q.isSome_outCircle, Q'.isSome_outCircle, hiQ]
  have siQ : Q'.inCircle.isSome = Q.inCircle.isSome := by
    rw [Q.isSome_inCircle, Q'.isSome_inCircle, hiQ]
  -- the four sides
  have outP := fun γ (hγ : γ ∈ P.outCircle) γ' (hγ' : γ' ∈ P'.outCircle) =>
    side₁ η hη hl₁ Θ hΘ htr Fq Fp 0 e (e * B) (f p + e / 2) (f p + e / 2) hMq hCq hMp hCp hqUp
      hpUp hκq hκp C₁ C₂ hp₁ hp₂ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) γ γ' (by simpa [Piece.index_eq_one hγ] using hP.hasIndexAt)
      (hP.outCircle γ hγ) (by simpa [Piece.index_eq_one hγ'] using hP'.hasIndexAt)
      (hP'.outCircle γ' hγ')
  have outQ := fun γ (hγ : γ ∈ Q'.outCircle) γ' (hγ' : γ' ∈ Q.outCircle) =>
    side₂ η hη hl₂ Θ hΘ htr Fp Fq 0 e (e * B) (f p + e / 2) (f p + e / 2) hMp
      (hCp.trans (pair_comm p q)) hMq (hCq.trans (pair_comm p q)) hpUq hqUq hκp hκq C₂ C₁ hq₁ hq₂
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) γ γ'
      (by simpa [Piece.index_eq_one hγ] using hQ'.hasIndexAt) (hQ'.outCircle γ hγ)
      (by simpa [Piece.index_eq_one hγ'] using hQ.hasIndexAt) (hQ.outCircle γ' hγ')
  have inP := fun γ (hγ : γ ∈ P.inCircle) γ' (hγ' : γ' ∈ P'.inCircle) =>
    side₃ η hη hl₃ Θ' hΘ' htr' (fun x => a + b - Fp x) (fun x => a + b - Fq x) (-e) (-0) (e * B)
      (a + b - (f p + e / 2)) (a + b - (f p + e / 2)) hMp.reverse hCp' hMq.reverse hCq'
      (hrev hpUp) (hrev hqUp) (hrevκ hκp) (hrevκ hκq) C₂.reverse C₁.reverse hp₂ hp₁
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) γ' γ
      ((show HasIndexAt (𝓡∂ (2 + 1)) (Fp ∘ j₂') p₂ 2 1 by
        simpa [Piece.index_eq_two hγ'] using hP'.hasIndexAt).const_sub (a + b))
      ((hP'.inCircle γ' hγ').const_sub_of_neg (a + b))
      ((show HasIndexAt (𝓡∂ (2 + 1)) (Fq ∘ j₁) p₁ 2 1 by
        simpa [Piece.index_eq_two hγ] using hP.hasIndexAt).const_sub (a + b))
      ((hP.inCircle γ hγ).const_sub_of_neg (a + b))
  have inQ := fun γ (hγ : γ ∈ Q'.inCircle) γ' (hγ' : γ' ∈ Q.inCircle) =>
    side₄ η hη hl₄ Θ' hΘ' htr' (fun x => a + b - Fq x) (fun x => a + b - Fp x) (-e) (-0) (e * B)
      (a + b - (f p + e / 2)) (a + b - (f p + e / 2)) hMq.reverse (hCq'.trans (pair_comm p q))
      hMp.reverse (hCp'.trans (pair_comm p q)) (hrev hqUq) (hrev hpUq) (hrevκ hκq) (hrevκ hκp)
      C₁.reverse C₂.reverse hq₂ hq₁
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) γ' γ
      ((show HasIndexAt (𝓡∂ (2 + 1)) (Fq ∘ j₂) q₂ 2 1 by
        simpa [Piece.index_eq_two hγ'] using hQ.hasIndexAt).const_sub (a + b))
      ((hQ.inCircle γ' hγ').const_sub_of_neg (a + b))
      ((show HasIndexAt (𝓡∂ (2 + 1)) (Fp ∘ j₁') q₁ 2 1 by
        simpa [Piece.index_eq_two hγ] using hQ'.hasIndexAt).const_sub (a + b))
      ((hQ'.inCircle γ hγ).const_sub_of_neg (a + b))
  refine R.exchange P Q Q' P' (C₁.mk_comp_mk.trans C₂.mk_comp_mk.symm) hiP hiQ
    (optionRel_of_isSome_eq soP fun γ hγ γ' hγ' => ?_)
    (optionRel_of_isSome_eq soQ fun γ hγ γ' hγ' => ?_)
    (optionRel_of_isSome_eq siQ fun γ hγ γ' hγ' => ?_)
    (optionRel_of_isSome_eq siP fun γ hγ γ' hγ' => ?_)
    (fun γ hγ γ' hγ' => ?_) (fun γ hγ γ' hγ' => ?_) (fun γ hγ γ' hγ' => ?_)
    fun γ hγ γ' hγ' => ?_
  · obtain ⟨σ, A, -, -, -, -, -, -, hc⟩ := outP γ hγ γ' hγ'
    exact ⟨W₂, rfl, hc⟩
  · obtain ⟨σ, A, -, -, -, -, -, -, hc⟩ := outQ γ hγ γ' hγ'
    exact ⟨W₂', rfl, hc⟩
  · obtain ⟨σ, A, -, -, -, -, -, -, hc⟩ := inQ γ hγ γ' hγ'
    exact ⟨W₁, rfl, hc.symm⟩
  · obtain ⟨σ, A, -, -, -, -, -, -, hc⟩ := inP γ hγ γ' hγ'
    exact ⟨W₁', rfl, hc.symm⟩
  · obtain ⟨γ₁, hγ₁⟩ := Option.isSome_iff_exists.1 (soP ▸ Option.isSome_of_mem hγ)
    obtain ⟨γ₂, hγ₂⟩ := Option.isSome_iff_exists.1 (siQ.symm ▸ Option.isSome_of_mem hγ')
    obtain ⟨σ, A, hσ, hσU, -, -, hs, -, -⟩ := outP γ hγ γ₁ hγ₁
    obtain ⟨σ', A', hσ', hσU', -, -, hs', -, -⟩ := inQ γ₂ hγ₂ γ' hγ'
    refine ⟨σ, σ', hs, hs', hσ, hσ', Set.disjoint_left.2 ?_⟩
    rintro _ ⟨u, rfl⟩ ⟨u', e'⟩
    refine hUpq.ne_of_mem (hσU u) (hσU' u') ?_
    exact (C₁.seam (σ u)).trans (congrArg (fun z => j₂ (W₂.inEnd z)) e'.symm)
  · obtain ⟨γ₁, hγ₁⟩ := Option.isSome_iff_exists.1 (soQ ▸ Option.isSome_of_mem hγ)
    obtain ⟨γ₂, hγ₂⟩ := Option.isSome_iff_exists.1 (siP.symm ▸ Option.isSome_of_mem hγ')
    obtain ⟨σ, A, hσ, hσU, -, -, hs, -, -⟩ := outQ γ hγ γ₁ hγ₁
    obtain ⟨σ', A', hσ', hσU', -, -, hs', -, -⟩ := inP γ₂ hγ₂ γ' hγ'
    refine ⟨σ, σ', hs, hs', hσ, hσ', Set.disjoint_left.2 ?_⟩
    rintro _ ⟨u, rfl⟩ ⟨u', e'⟩
    refine hUpq.symm.ne_of_mem (hσU u) (hσU' u') ?_
    exact (C₂.seam (σ u)).trans (congrArg (fun z => j₂' (W₂'.inEnd z)) e'.symm)
  · obtain ⟨γ₁, hγ₁⟩ := Option.isSome_iff_exists.1 (soP.symm ▸ Option.isSome_of_mem hγ)
    obtain ⟨γ₂, hγ₂⟩ := Option.isSome_iff_exists.1 (soQ.symm ▸ Option.isSome_of_mem hγ')
    obtain ⟨σ, A, -, -, hA, hAU, -, hs, -⟩ := outP γ₁ hγ₁ γ hγ
    obtain ⟨σ', A', -, -, hA', hAU', -, hs', -⟩ := outQ γ₂ hγ₂ γ' hγ'
    refine ⟨Θ.comp A, Θ.comp A', hs, hs', hA, hA', Set.disjoint_left.2 ?_⟩
    rintro _ ⟨u, rfl⟩ ⟨u', e'⟩
    exact hUpq.ne_of_mem (hAU u) (hAU' u') (congrArg Subtype.val (hΘ e').symm)
  · obtain ⟨γ₁, hγ₁⟩ := Option.isSome_iff_exists.1 (siP ▸ Option.isSome_of_mem hγ)
    obtain ⟨γ₂, hγ₂⟩ := Option.isSome_iff_exists.1 (siQ ▸ Option.isSome_of_mem hγ')
    obtain ⟨σ, A, -, -, hA, hAU, -, hs, -⟩ := inP γ hγ γ₁ hγ₁
    obtain ⟨σ', A', -, -, hA', hAU', -, hs', -⟩ := inQ γ' hγ' γ₂ hγ₂
    refine ⟨Θ'.comp A, Θ'.comp A', hs, hs', hA, hA', Set.disjoint_left.2 ?_⟩
    rintro _ ⟨u, rfl⟩ ⟨u', e'⟩
    exact hUpq.ne_of_mem (hAU u) (hAU' u') (congrArg Subtype.val (hΘ' e').symm)

end Surgery

end BordismPresentation
