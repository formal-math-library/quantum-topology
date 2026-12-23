/-
Contact manifolds as contact submanifolds of Euclidean spaces, and their open books.
-/
import Canon.Lemmas.ContactOpenBook.AdaptedSection
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SmoothRetraction

/-!
# Open books from functions on the ambient space

A closed contact three-manifold is embedded in a Euclidean space as a retract of an open set and
its form is extended by the retraction.  A positive function `H` and a complex function `S` on
the ambient space then give a supporting open book when the Reeb field of `a / H` turns the
argument of `S` and `dS` is positive on the planes at the zeros.

* `ContactOpenBook.Ambient.turningField`: the Reeb field of `a / H`, extended.
* `ContactOpenBook.exists_ambient`: the embedding and the reduction.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Module

noncomputable section

namespace ContactOpenBook

namespace Ambient

variable {N : ℕ} (A : Ambient N)

/-- The Reeb field of `a / H`, in the coordinates of the ambient space. -/
def turningField (H : EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  H y • A.reeb y + (2 / A.areaSq y) • ∑ i, ∑ j,
    (A.form y (A.spanning y i) (A.spanning y j) * fderiv ℝ H y (A.spanning y i)) •
      A.spanning y j

/-- In a frame the field is `H R + dH(e₁) e₂ - dH(e₂) e₁`. -/
theorem turningField_eq (H : EuclideanSpace ℝ (Fin N) → ℝ) {y e₁ e₂ : EuclideanSpace ℝ (Fin N)}
    (he : A.IsFrame y e₁ e₂) :
    A.turningField H y =
      H y • A.reeb y + (fderiv ℝ H y e₁ • e₂ - fderiv ℝ H y e₂ • e₁) := by
  refine congrArg (H y • A.reeb y + ·) (PiLp.ext fun k => ?_)
  let b : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj k
  set h := fderiv ℝ H y
  let l : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ := h.smulRight (1 : ℂ) + b.smulRight Complex.I
  have hl : ∀ u v, (conj (l u) * l v).im = h u * b v - b u * h v := fun u v => by
    simp [l, Complex.mul_im, sub_eq_add_neg]
  have key := he.pairing_eq l
  simp only [pairing, hl] at key
  set w := A.spanning y
  set F := A.form y
  have hsym : ∑ i, ∑ j, F (w i) (w j) * (h (w i) * b (w j) - b (w i) * h (w j)) =
      2 * ∑ i, ∑ j, F (w i) (w j) * h (w i) * b (w j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [two_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F, A.form_swap y (w i) (w j)]
      ring
  rw [hsym, mul_div_right_comm] at key
  show b ((2 / A.areaSq y) • ∑ i, ∑ j, (F (w i) (w j) * h (w i)) • w j) =
    b (h e₁ • e₂ - h e₂ • e₁)
  simp only [map_smul, map_sum, map_sub, smul_eq_mul]
  rw [key]
  ring

/-- The field is smooth near the manifold where `H` is. -/
theorem contDiffOn_turningField {H : EuclideanSpace ℝ (Fin N) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin N))} (hV : IsOpen V) (hH : ContDiffOn ℝ ∞ H V) :
    ContDiffOn ℝ ∞ (A.turningField H) (A.nhd ∩ V) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ H) (A.nhd ∩ V) :=
    (hH.fderiv_of_isOpen hV (by simp)).mono inter_subset_right
  have hs : ∀ i, ContDiffOn ℝ ∞ (A.spanning · i) (A.nhd ∩ V) := fun i =>
    (A.contDiffOn_spanning i).mono inter_subset_left
  have hf : ContDiffOn ℝ ∞ A.form (A.nhd ∩ V) :=
    A.contDiffOn_form.mono fun _ hy => hy.1.1
  exact ((hH.mono inter_subset_right).smul (A.contDiffOn_reeb.mono inter_subset_left)).add
    ((contDiffOn_const.div (A.contDiffOn_areaSq.mono inter_subset_left)
      fun _ hy => hy.1.2.2.ne').smul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (((hf.clm_apply (hs i)).clm_apply (hs j)).mul (hd.clm_apply (hs i))).smul (hs j)))

end Ambient

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed contact three-manifold is an ambient contact submanifold on which each adapted
section gives a supporting open book. -/
theorem exists_ambient {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold3.IsContactForm o α) :
    ∃ (N : ℕ) (A : Ambient N), ∀ (S : EuclideanSpace ℝ (Fin N) → ℂ)
      (H : EuclideanSpace ℝ (Fin N) → ℝ), A.IsAdaptedSection S H →
      ∃ B : Manifold3.OpenBook o, Manifold3.IsSupportingOpenBook o α B.binding B.proj := by
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := 3) (M := M)
  let η : (y : EuclideanSpace ℝ (Fin N)) → TangentSpace (𝓡 N) y [⋀^Fin 1]→L[ℝ] ℝ :=
    Manifold.pullback (𝓡 N) (𝓡 3) r α
  have hrev : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 N) (𝓡 3) ∞ r z := fun y hy =>
    eventually_of_mem (hU.mem_nhds hy) fun z hz => hr.contMDiffAt (hU.mem_nhds hz)
  let ηE : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) [⋀^Fin 1]→L[ℝ] ℝ := η
  have hη : ∀ y ∈ U, ContDiffAt ℝ ∞ ηE y := fun y hy => by
    have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓡 N) (I' := 𝓡 3) (hrev y hy)
      (hα.1.contDiffWithinAt (r y))
    rw [Manifold.formInChart_modelSpace] at h
    simp [chartAt_self_eq] at h
    exact h.contDiffAt univ_mem
  let slot := (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin N)) ℝ
    (0 : Fin 1)).symm
  let a : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun y => slot (ηE y)
  have hav : ∀ y v, a y v = ηE y ![v] := fun y v =>
    congrArg (ηE y) (funext fun k => by fin_cases k; rfl)
  have ha : ContDiffOn ℝ ∞ a U := fun y hy =>
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
      (F := ℝ) (0 : Fin 1)).symm.contDiff.contDiffAt.comp y (hη y hy)).contDiffWithinAt
  let Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun y => ι (r y)
  have hΦ : ContDiffOn ℝ ∞ Φ U := contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr)
  let dι : ∀ _x : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun x =>
    mfderiv (𝓡 3) (𝓡 N) ι x
  let dr : ∀ _x : M, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    mfderiv (𝓡 N) (𝓡 3) r (ι x)
  have hrd : ∀ x, MDifferentiableAt (𝓡 N) (𝓡 3) r (ι x) := fun x =>
    (hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp)
  have hιd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 N) ι x := fun x =>
    (hι x).mdifferentiableAt (by simp)
  have hdd : ∀ x v, dr x (dι x v) = v := fun x v => by
    show mfderiv (𝓡 N) (𝓡 3) r (ι x) (mfderiv (𝓡 3) (𝓡 N) ι x v) = v
    refine (mfderiv_comp_apply x (hrd x) (hιd x) v).symm.trans ?_
    rw [show r ∘ ι = id from funext hinv]
    rw [mfderiv_id]
    rfl
  have hTd : ∀ x v, fderiv ℝ Φ (ι x) v = dι x (dr x v) := fun x v => by
    rw [← mfderiv_eq_fderiv]
    show mfderiv (𝓡 N) (𝓡 N) (ι ∘ r) (ι x) v = _
    refine (mfderiv_comp_apply (ι x) (hιd _) (hrd x) v).trans ?_
    show mfderiv (𝓡 3) (𝓡 N) ι (r (ι x)) (dr x v) = _
    rw [hinv]
    rfl
  have ha1 : ∀ x v, a (ι x) (dι x v) = α x ![v] := fun x v => by
    rw [hav]
    refine (Manifold.pullback_apply (I := 𝓡 N) (I' := 𝓡 3) r α (ι x) _).trans ?_
    rw [show (fun i => mfderiv (𝓡 N) (𝓡 3) r (ι x) (![dι x v] i)) = ![v] by
      funext i; fin_cases i; exact hdd x v]
    exact congrArg (fun z => α z ![v]) (hinv x)
  have hda : ∀ x u v, fderiv ℝ a (ι x) (dι x u) (dι x v) - fderiv ℝ a (ι x) (dι x v) (dι x u) =
      Manifold.extDeriv (𝓡 3) α x ![u, v] := fun x u v => by
    have hd : DifferentiableAt ℝ a (ι x) :=
      ((ha _ (hmem x)).contDiffAt (hU.mem_nhds (hmem x))).differentiableAt (by simp)
    have he : ∀ p q, fderiv ℝ a (ι x) p q = fderiv ℝ (fun z => ηE z ![q]) (ι x) p := fun p q => by
      rw [show (fun z => ηE z ![q]) = fun z => a z q from funext fun z => (hav z q).symm,
        fderiv_clm_apply hd (differentiableAt_const q), fderiv_fun_const]
      simp
    have h1 := extDeriv_apply ((hη _ (hmem x)).differentiableAt (by simp)) ![dι x u, dι x v]
    rw [Fin.sum_univ_two] at h1
    have h2 : _root_.extDeriv ηE (ι x) ![dι x u, dι x v] =
        Manifold.pullback (𝓡 N) (𝓡 3) r (Manifold.extDeriv (𝓡 3) α) (ι x) ![dι x u, dι x v] := by
      rw [← Manifold.extDeriv_self ηE]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin N) [⋀^Fin 2]→L[ℝ] ℝ => L ![dι x u, dι x v])
        (Manifold.extDeriv_pullback_apply (hrev _ (hmem x))
          (hα.1.differentiableWithinAt (r (ι x))))
    have h3 : Manifold.pullback (𝓡 N) (𝓡 3) r (Manifold.extDeriv (𝓡 3) α) (ι x)
        ![dι x u, dι x v] = Manifold.extDeriv (𝓡 3) α x ![u, v] := by
      refine (Manifold.pullback_apply (I := 𝓡 N) (I' := 𝓡 3) r _ (ι x) _).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Manifold.extDeriv (𝓡 3) α z ![u, v]) (hinv x))
      refine congrArg (Manifold.extDeriv (𝓡 3) α (r (ι x))) ?_
      funext i
      fin_cases i
      · exact hdd x u
      · exact hdd x v
    rw [h2.trans h3] at h1
    rw [h1, he, he, show (0 : Fin 2).removeNth ![dι x u, dι x v] = ![dι x v] by
        funext i; fin_cases i; rfl,
      show (1 : Fin 2).removeNth ![dι x u, dι x v] = ![dι x u] by funext i; fin_cases i; rfl]
    simp
    ring
  let A : Ambient N :=
    { carrier := range ι
      dom := U
      Φ := Φ
      a := a
      isCompact := isCompact_range hι.continuous
      nonempty := range_nonempty ι
      isOpen_dom := hU
      subset_dom := range_subset_iff.2 hmem
      contDiffOn_Φ := hΦ
      contDiffOn_a := ha
      mapsTo_Φ := fun y _ => mem_range_self _
      Φ_eq := by rintro _ ⟨x, rfl⟩; exact congrArg ι (hinv x)
      contact := by
        rintro _ ⟨x, rfl⟩
        have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
          ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
        obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
            (TangentSpace (𝓡 3) x), b.orientation = o.toFun x :=
          ⟨_, Basis.orientation_adjustToOrientation
            ((Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))) : Basis _ ℝ (TangentSpace (𝓡 3) x)) _⟩
        let e : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
          fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
        refine ⟨fun k => dι x (e k), fun k => by rw [hTd, hdd], fun u => ?_, ?_⟩
        · rw [hTd, Submodule.mem_span_range_iff_exists_fun]
          refine ⟨fun k => b.repr (dr x u) (finCongr finrank_euclideanSpace_fin.symm k), ?_⟩
          conv_rhs => rw [show dr x u = (∑ j, b.repr (dr x u) j • b j :
            TangentSpace (𝓡 3) x) from (b.sum_repr (dr x u)).symm]
          rw [← Equiv.sum_comp (finCongr finrank_euclideanSpace_fin.symm)]
          exact ((map_sum (dι x) _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)).symm
        · simp only [ha1, hda]
          refine ne_of_gt ?_
          have h2 := hα.2 x b hb
          let e' : Fin 3 → TangentSpace (𝓡 3) x := e
          rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
              ![e' 0, e' 1, e' 2] by funext i; fin_cases i <;> rfl,
            Manifold.wedgeOne_apply_two] at h2
          exact h2 }
  refine ⟨N, A, fun S H hA => ?_⟩
  obtain ⟨V, hV, hAV, -, hH⟩ := hA.exists_contDiffOn
  obtain ⟨c, hc, hturn⟩ := hA.turns
  have hS : ContDiffOn ℝ ∞ S V := hA.contDiff.contDiffOn
  have hHpos := hA.pos
  have hpair := hA.regular
  have hzero := hA.exists_zero
  have hιA : ∀ x, ι x ∈ A.carrier := fun x => mem_range_self x
  have hform : ∀ x u v, A.form (ι x) (dι x u) (dι x v) = Manifold.extDeriv (𝓡 3) α x ![u, v] :=
    fun x u v => by rw [← hda]; rfl
  let W := A.turningField H
  let X : (x : M) → TangentSpace (𝓡 3) x := fun x => dr x (W (ι x))
  have hframe : ∀ x, ∃ e₁ e₂, A.IsFrame (ι x) e₁ e₂ := fun x => (A.exists_frame (hιA x)).1
  have hW : ∀ x, dι x (X x) = W (ι x) := fun x => by
    obtain ⟨e₁, e₂, he⟩ := hframe x
    refine (hTd x _).symm.trans ?_
    show A.T (ι x) (A.turningField H (ι x)) = A.turningField H (ι x)
    simp only [A.turningField_eq H he, map_add, map_sub, map_smul, (A.reeb_spec (hιA x)).1,
      he.T_left, he.T_right]
  have hHd : ∀ x, HasFDerivAt H (fderiv ℝ H (ι x)) (ι x) := fun x =>
    ((hH.contDiffAt (hV.mem_nhds (hAV (hιA x)))).differentiableAt (by simp)).hasFDerivAt
  have hSd : ∀ x v, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (S ∘ ι) x v) =
      fderiv ℝ S (ι x) (dι x v) := fun x v => by
    rw [mfderiv_comp_apply x ((hS.contDiffAt (hV.mem_nhds (hAV (hιA x)))).differentiableAt
      (by simp)).mdifferentiableAt (hιd x), mfderiv_eq_fderiv]
    rfl
  have hcomp : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : EuclideanSpace ℝ (Fin N) → F} {t : Set (EuclideanSpace ℝ (Fin N))},
      ContDiffOn ℝ ∞ g t → A.carrier ⊆ t → ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (g ∘ ι) :=
    fun hg ht => hg.contMDiffOn.comp_contMDiff hι fun x => ht (hιA x)
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M) := by
    have h0 : ContMDiff (𝓡 3) (𝓡 N).tangent ∞
        fun x => (⟨ι x, W (ι x)⟩ : TangentBundle (𝓡 N) (EuclideanSpace ℝ (Fin N))) := by
      have h1 : ContMDiff (𝓡 3) ((𝓡 N).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) ∞
          fun x => (ι x, W (ι x)) :=
        hι.prodMk (hcomp (A.contDiffOn_turningField hV hH) (subset_inter A.subset_nhd hAV))
      rw [show prodChartedSpace (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
        (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) =
          chartedSpaceSelf (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) from
            chartedSpaceSelf_prod] at h1
      exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h1
    have h2 := (hr.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).comp_contMDiff
      h0 fun x => hmem x
    refine h2.congr fun x => ?_
    show _ = (⟨r (ι x), mfderivWithin (𝓡 N) (𝓡 3) r U (ι x) (W (ι x))⟩ : TangentBundle (𝓡 3) M)
    rw [mfderivWithin_of_isOpen hU (hmem x), hinv]
    rfl
  refine exists_supportingOpenBook_of_turning hα (hcomp hS hAV) (hcomp hH hAV)
    (fun x => hHpos _ (hιA x)) hX (fun x => ?_) (fun x v => ?_) hc (fun x => ?_)
    (fun x hx u v hu hv huv => ?_) ?_
  · obtain ⟨e₁, e₂, he⟩ := hframe x
    rw [← ha1, hW]
    show A.a (ι x) (A.turningField H (ι x)) = H (ι x)
    simp [A.turningField_eq H he, (A.reeb_spec (hιA x)).2.1, he.a_left, he.a_right]
  · obtain ⟨e₁, e₂, he⟩ := hframe x
    obtain ⟨hTR, haR, hR, -⟩ := A.reeb_spec (hιA x)
    have hH0 : H (ι x) ≠ 0 := (hHpos _ (hιA x)).ne'
    have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (H (ι z))⁻¹ :=
      (hcomp hH hAV).inv₀ fun z => (hHpos _ (hιA z)).ne'
    have hdf : ∀ w, Manifold.differential (𝓡 3) (fun z => (H (ι z))⁻¹) x ![w] =
        -(H (ι x) ^ 2)⁻¹ * fderiv ℝ H (ι x) (dι x w) := fun w => by
      rw [Manifold.differential_apply ((hf x).mdifferentiableAt (by simp))]
      have hK := (hasDerivAt_inv hH0).comp_hasFDerivAt (ι x) (hHd x)
      rw [show (fun z => (H (ι z))⁻¹) = ((fun t => t⁻¹) ∘ H) ∘ ι from rfl,
        mfderiv_comp_apply x hK.differentiableAt.mdifferentiableAt (hιd x), mfderiv_eq_fderiv,
        hK.fderiv]
      rfl
    rw [show (fun y => ((H ∘ ι) y)⁻¹ • α y) = fun y => (fun z => (H (ι z))⁻¹) y • α y from rfl,
      Manifold.extDeriv_fun_smul hf hα.1]
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_one,
      ContinuousLinearMap.mul_apply', smul_eq_mul, hdf, hW]
    set w := dι x v
    have hw := he.expand w
    have hTw : A.T (ι x) w = w := by
      show fderiv ℝ Φ (ι x) (dι x v) = dι x v
      exact (hTd x _).trans (congrArg (dι x) (hdd x v))
    rw [hTw] at hw
    set p := fderiv ℝ H (ι x) e₁
    set q := fderiv ℝ H (ι x) e₂
    set f := A.form (ι x) w e₂
    set g := A.form (ι x) e₁ w
    have hRw : A.form (ι x) (A.reeb (ι x)) w = 0 := by rw [← hTw]; exact hR w
    have hdw : fderiv ℝ H (ι x) w = A.a (ι x) w * fderiv ℝ H (ι x) (A.reeb (ι x)) + f * p +
        g * q := by
      conv_lhs => rw [hw]
      simp only [map_add, map_smul, smul_eq_mul, p, q]
    have hXa : α x ![X x] = A.a (ι x) (W (ι x)) :=
      (ha1 x (X x)).symm.trans (congrArg (a (ι x)) (hW x))
    have hva : α x ![v] = A.a (ι x) w := (ha1 x v).symm
    have hXv : Manifold.extDeriv (𝓡 3) α x ![X x, v] = A.form (ι x) (W (ι x)) w :=
      (hform x (X x) v).symm.trans (congrArg (fun z => A.form (ι x) z w) (hW x))
    rw [hXa, hva, hXv]
    simp only [W, A.turningField_eq H he, map_add, map_sub, map_smul, add_apply, sub_apply,
      smul_apply, smul_eq_mul, haR, he.a_left, he.a_right, hRw, hdw, A.form_swap (ι x) w e₂]
    field_simp
    ring
  · obtain ⟨e₁, e₂, he⟩ := hframe x
    rw [hSd, hW]
    show _ ≤ (conj (S (ι x)) * fderiv ℝ S (ι x) (A.turningField H (ι x))).im
    simp only [A.turningField_eq H he, map_add, map_sub, map_smul]
    refine (hturn _ (hιA x) e₁ e₂ he).trans_eq ?_
    rw [sub_add_eq_add_sub, ← add_sub_assoc]
  · obtain ⟨e₁, e₂, he⟩ := hframe x
    have hexp : ∀ w, α x ![w] = 0 → dι x w = A.form (ι x) (dι x w) e₂ • e₁ +
        A.form (ι x) e₁ (dι x w) • e₂ := fun w hw => by
      have h := he.expand (dι x w)
      rw [show A.T (ι x) (dι x w) = dι x w from (hTd x _).trans (congrArg (dι x) (hdd x w)),
        show A.a (ι x) (dι x w) = 0 from (ha1 x w).trans hw, zero_smul, zero_add] at h
      exact h
    rw [hSd, hSd]
    replace huv := lt_of_lt_of_eq huv (hform x u v).symm
    rw [hexp u hu, hexp v hv] at huv
    rw [hexp u hu, hexp v hv]
    have hp := hpair _ (hιA x) hx
    rw [he.pairing_eq] at hp
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, A.form_self,
      A.form_swap (ι x) e₁ e₂, he.form_eq] at huv
    simp only [map_add, map_smul, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hp ⊢
    refine lt_of_lt_of_eq (mul_pos huv hp) ?_
    ring
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hzero
    exact ⟨x, hx⟩

end ContactOpenBook
