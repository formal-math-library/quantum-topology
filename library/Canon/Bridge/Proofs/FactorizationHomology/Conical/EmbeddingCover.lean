/-
Spaces of conically smooth embeddings of a shrinkable space are modelled by covers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskExchange
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SmallSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.HomologyTheories.Proofs.Sifted.EmbeddingSpace
import Canon.Lemmas.Topology.Conical.SimplexParameters
import Canon.Lemmas.Topology.Conical.Shrinking

/-!
# Embeddings of a shrinkable space are modelled by covers

For conically smooth stratified spaces `D` and `M` and a finite set of centres in `D`, the
simplices of embeddings which send the centres into an open subset `U` over the standard simplex
are closed under affine changes of parameters and are decided near each parameter, so they are
modelled by covers.  If `D` shrinks around the centres, they are weakly equivalent to the
simplices with whole image in `U`: compose with a collapse of the parameters onto the standard
simplex and with a shrinking by a fixed amount, along a homotopy which keeps the hyperplanes of
the faces.  Both pairs of spaces are Kan complexes as soon as the spaces of embeddings are.

## Main definitions

* `FactorizationHomology.Conical.imageIn D U`: the simplices with image in `U`.
* `FactorizationHomology.Conical.centresIn C U`: those sending the centres into `U`.

## Main results

* `FactorizationHomology.Conical.isModelledByCovers_centresIn`.
* `FactorizationHomology.Conical.isWeakEquivalence_imageIn_centresIn`.
* `FactorizationHomology.Conical.models_imageIn`: models of the centres give models of the images.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Topology TopologicalSpace
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FactorizationHomology.Conical

variable {D M : ConicallySmoothStratifiedSpace}

/-- A simplex of embeddings is continuous. -/
theorem continuous_simplex {n : SimplexCategoryᵒᵖ} (σ : (embeddingSpace D M).obj n) :
    Continuous σ.1 :=
  continuous_snd.comp σ.2.1.continuous

/-- The simplices of embeddings with image in an open subset. -/
def imageIn (D : ConicallySmoothStratifiedSpace) {M : ConicallySmoothStratifiedSpace}
    (U : Opens M.carrier) : (embeddingSpace D M).Subcomplex where
  obj n := {σ | ∀ z, σ.1 z ∈ U}
  map _ _ hσ z := hσ _

/-- The simplices of embeddings sending the centres into an open subset over the standard
simplex. -/
def centresIn (C : Set D.carrier) (U : Opens M.carrier) : (embeddingSpace D M).Subcomplex where
  obj n := {σ | ∀ t ∈ paramSimplex n.unop.len, ∀ c ∈ C, σ.1 (t, c) ∈ U}
  map θ _ hσ _ ht c hc := hσ _ (simplexMap_mem _ ht) c hc

variable {C : Set D.carrier}

/-- Simplices with image in an open subset send the centres into it. -/
theorem imageIn_le_centresIn (U : Opens M.carrier) : imageIn D U ≤ centresIn C U :=
  fun _ _ hσ _ _ _ _ => hσ _

/-- The simplices with image in larger open subsets are more. -/
theorem monotone_imageIn : Monotone (imageIn D (M := M)) :=
  fun _ _ h _ _ hσ z => h (hσ z)

/-- The simplices sending the centres into larger open subsets are more. -/
theorem monotone_centresIn : Monotone (centresIn C (M := M)) :=
  fun _ _ h _ _ hσ t ht c hc => h (hσ t ht c hc)

/-- Everything has image in the whole space. -/
theorem imageIn_top : imageIn D (⊤ : Opens M.carrier) = ⊤ :=
  top_unique fun _ _ _ _ => trivial

/-- Everything sends the centres into the whole space. -/
theorem centresIn_top : centresIn C (⊤ : Opens M.carrier) = ⊤ :=
  top_unique fun _ _ _ _ _ _ _ => trivial

/-- The parameters at which the centres are sent into an open subset are open. -/
theorem isOpen_setOf_centres (hC : C.Finite) {n : SimplexCategoryᵒᵖ}
    (σ : (embeddingSpace D M).obj n) (U : Opens M.carrier) :
    IsOpen {t | ∀ c ∈ C, σ.1 (t, c) ∈ U} := by
  have e : {t | ∀ c ∈ C, σ.1 (t, c) ∈ U} = ⋂ c ∈ C, (fun t => σ.1 (t, c)) ⁻¹' U := by
    ext t
    simp
  rw [e]
  exact hC.isOpen_biInter fun c _ => U.2.preimage ((continuous_simplex σ).comp
    (continuous_id.prodMk continuous_const))

/-- Affine pullbacks of the simplices sending the centres into an open subset. -/
def centresPullback (C : Set D.carrier) (U : Opens M.carrier) :
    Canon.AffinePullback (centresIn C U : SSet.{0}) where
  pull x σ := ⟨⟨fun z => σ.1.1 (affineParam (fun j => (x j).1) z.1, z.2),
    σ.1.2.pullback (contDiff_affineParam _)⟩,
    fun t ht c hc => σ.2 _ (affineParam_mem (fun j => (x j).2) ht) c hc⟩
  pull_face α σ := Subtype.ext (Subtype.ext (funext fun z =>
    congrArg (fun p => σ.1.1 (p, z.2))
      (congrFun (simplexMap_eq_affineParam ⇑α.toOrderHom).symm z.1)))
  pull_pull y x σ := Subtype.ext (Subtype.ext (funext fun z => congrArg (fun p => σ.1.1 (p, z.2))
    ((affineParam_affineParam (fun j => (y j).2.2) z.1).trans (congrArg (fun w => affineParam w z.1)
      (funext fun j => funext fun a => (Canon.TopologicalSimplex.affinePoint_apply x (y j) a).symm)))))

/-- **The simplices sending finitely many centres into open subsets are modelled by covers.** -/
theorem isModelledByCovers_centresIn (hC : C.Finite) :
    IsModelledByCovers (centresIn C (M := M)) := by
  refine ⟨monotone_centresIn, fun U 𝒮 hsub hmeet hfin => ⟨fun V hV => monotone_centresIn (hsub V hV),
    ?_⟩⟩
  let L : (embeddingSpace D M).Subcomplex := ⨆ V : 𝒮, centresIn C V.1
  have hL : ∀ V : 𝒮, centresIn C V.1 ≤ L := le_iSup (fun V : 𝒮 => centresIn C V.1)
  have hLU : L ≤ centresIn C U := iSup_le fun V => monotone_centresIn (hsub V.1 V.2)
  have h₁ : Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion (T := CategoryTheory.nerve 𝒮)
      (fun t => centresIn C (t.obj 0).1) L fun t => hL (t.obj 0)) := by
    refine SSet.mappingSimplex.isWeakEquivalence_toUnion _ _ _ fun {n} x hx => ?_
    rw [Subfunctor.iSup_obj, mem_iUnion] at hx
    obtain ⟨d, hd⟩ := hx
    exact SSet.isWeakEquivalence_terminal_nerve_part
      (fun a : 𝒮 => x ∈ (centresIn C a.1).obj _) (fun a => ⟨a.1 ⊓ d.1, hmeet _ a.2 _ d.2⟩) d hd
      (fun a ha => ⟨fun t ht c hc => ⟨ha t ht c hc, hd t ht c hc⟩,
        Subtype.coe_le_coe.1 inf_le_left, Subtype.coe_le_coe.1 inf_le_right⟩)
      fun a b _ _ hab => Subtype.coe_le_coe.1 (inf_le_inf_right d.1 hab)
  let L' : (centresIn C U : SSet.{0}).Subcomplex := L.preimage (centresIn C U).ι
  have h₂ : Canon.IsWeakEquivalence L'.ι := by
    refine (centresPullback C U).isWeakEquivalence_of_local (fun {m n} x σ hσ => ?_) fun n σ => ?_
    · change _ ∈ (L : (embeddingSpace D M).Subcomplex).obj _
      change σ.1 ∈ L.obj _ at hσ
      rw [Subfunctor.iSup_obj, mem_iUnion] at hσ ⊢
      obtain ⟨V, hV⟩ := hσ
      exact ⟨V, fun t ht c hc => hV _ (affineParam_mem (fun j => (x j).2) ht) c hc⟩
    · obtain ⟨δ, hδ, hδσ⟩ := lebesgue_number_lemma_of_metric (isCompact_paramSimplex n)
        (c := fun V : 𝒮 => {t | ∀ c ∈ C, σ.1.1 (t, c) ∈ V.1})
        (fun V => isOpen_setOf_centres hC σ.1 V.1) fun t ht => by
          obtain ⟨V, hV, hPV⟩ := hfin _ (hC.image fun c => σ.1.1 (t, c))
            (image_subset_iff.2 fun c hc => σ.2 t ht c hc)
          exact mem_iUnion.2 ⟨⟨V, hV⟩, fun c hc => hPV (mem_image_of_mem _ hc)⟩
      refine ⟨δ, hδ, fun m x hx => ?_⟩
      let p : Fin (m + 1) → Fin n → ℝ := fun j i => (x j).1 i.succ
      have hp : ∀ j, p j ∈ paramSimplex n := fun j a => by
        rw [barycentric_tail (x j).2.2]
        exact (x j).2.1 a
      obtain ⟨V, hV⟩ := hδσ (p 0) (hp 0)
      change _ ∈ (L : (embeddingSpace D M).Subcomplex).obj _
      rw [Subfunctor.iSup_obj, mem_iUnion]
      refine ⟨V, fun t ht c hc => hV ?_ c hc⟩
      have e : affineParam (fun j => (x j).1) t = ∑ j, barycentric t j • p j := by
        funext i
        simp [affineParam, p, Finset.sum_apply]
      rw [e]
      refine (convex_ball _ _).sum_mem (fun j _ => ht j) (sum_barycentric t) fun j _ => ?_
      refine Metric.mem_ball.2 (lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun i => ?_) (hx j 0))
      exact dist_le_pi_dist (x j).1 (x 0).1 i.succ
  let e : (L : SSet.{0}) ⟶ (L' : SSet.{0}) :=
    SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE hLU) fun m _ ⟨y, hy⟩ => hy ▸ y.2
  have : IsIso e := ⟨SSet.Subcomplex.lift (L'.ι ≫ (centresIn C U).ι) fun m _ ⟨y, hy⟩ => hy ▸ y.2,
    rfl, rfl⟩
  exact (h₁.comp ((Canon.IsWeakEquivalence.of_isIso e).comp h₂) :)

/-- The simplices sending finitely many centres into an open subset form a Kan complex if all
simplices of embeddings do: push the standard simplex of a filler towards the horn. -/
theorem kanComplex_centresIn (hC : C.Finite) [SSet.KanComplex (embeddingSpace D M)]
    (U : Opens M.carrier) : SSet.KanComplex (centresIn C U : SSet.{0}) := by
  refine SSet.KanComplex.iff.2 fun n k f hf => ?_
  obtain ⟨f₀, hf₀⟩ := hf.exists_desc
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling (f₀ ≫ (centresIn C U).ι)
  let x := SSet.yonedaEquiv φ
  have hface : ∀ j (hj : j ≠ k), (embeddingSpace D M).map (SimplexCategory.δ j).op x =
      (SSet.yonedaEquiv (f j hj)).1 := fun j hj => by
    have h : SSet.stdSimplex.δ j ≫ φ = f j hj ≫ (centresIn C U).ι := by
      rw [← hf₀ j hj, Category.assoc, hφ]
      simp
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp] at h'
    exact (SSet.yonedaEquiv_naturality _ φ).trans h'
  obtain ⟨ρ, hρ, hfix, hmaps⟩ := exists_push_param (k := k) (isOpen_setOf_centres hC x U)
    fun t ht a ha h0 c hc => by
      obtain ⟨s, rfl⟩ := exists_simplexMap_succAbove h0
      have hs : s ∈ paramSimplex n := fun b => by
        have := ht (a.succAbove b)
        rwa [barycentric_simplexMap, Finset.sum_eq_single b (fun b' _ hb =>
          if_neg fun e => hb (Fin.succAbove_right_injective e)) (fun h => absurd (Finset.mem_univ b) h),
          if_pos rfl] at this
      have h := (SSet.yonedaEquiv (f a ha)).2 s hs c hc
      rwa [← hface a ha] at h
  let y : (centresIn C U : SSet.{0}) _⦋n + 1⦌ :=
    ⟨⟨fun z => x.1 (ρ z.1, z.2), x.2.pullback hρ⟩, fun t ht => hmaps ht⟩
  refine ⟨SSet.yonedaEquiv.symm y, fun j hj => SSet.yonedaEquiv.injective ?_⟩
  refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ j) _).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  refine Subtype.ext (Eq.trans (Subtype.ext (funext fun z => ?_)) (hface j hj))
  exact congrArg (fun p => x.1 (p, z.2)) (hfix _ j hj
    (barycentric_simplexMap_eq_zero (fun b => Fin.succAbove_ne j b) z.1))

/-- The smooth step from `0` to `1` along the homotopy. -/
abbrev step (τ : ℝ) : ℝ :=
  Real.smoothTransition τ

/-- The parameters of a prism: those of the simplex and of the interval. -/
def prismParam {l : ℕ} {m : SimplexCategoryᵒᵖ} (a : (Δ[l] : SSet.{0}).obj m)
    (b : (Δ[1] : SSet.{0}).obj m) (t : Fin m.unop.len → ℝ) : (Fin l → ℝ) × ℝ :=
  (simplexMap ⇑(SSet.stdSimplex.objEquiv a).toOrderHom t,
    simplexMap ⇑(SSet.stdSimplex.objEquiv b).toOrderHom t 0)

/-- The parameters of a prism are smooth. -/
theorem contDiff_prismParam {l : ℕ} {m : SimplexCategoryᵒᵖ} (a : (Δ[l] : SSet.{0}).obj m)
    (b : (Δ[1] : SSet.{0}).obj m) : ContDiff ℝ (⊤ : ℕ∞) (prismParam a b) :=
  (contDiff_simplexMap _).prodMk ((contDiff_apply ℝ ℝ 0).comp (contDiff_simplexMap _))

/-- The prism of a family over the parameters of a simplex and the line. -/
def prism {l : ℕ} (G : ((Fin l → ℝ) × ℝ) × D.carrier → M.carrier)
    (hG : IsOpenEmbeddingFamily ((Fin l → ℝ) × ℝ) G) :
    Δ[l] ⊗ Δ[1] ⟶ embeddingSpace D M where
  app m := ↾fun z => ⟨fun w => G (prismParam z.1 z.2 w.1, w.2),
    hG.pullback (contDiff_prismParam z.1 z.2)⟩
  naturality m m' θ := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun w => by
    change G ((simplexMap (⇑(SSet.stdSimplex.objEquiv z.1).toOrderHom ∘ ⇑θ.unop.toOrderHom) w.1,
      simplexMap (⇑(SSet.stdSimplex.objEquiv z.2).toOrderHom ∘ ⇑θ.unop.toOrderHom) w.1 0), w.2) =
      G (prismParam z.1 z.2 (simplexMap ⇑θ.unop.toOrderHom w.1), w.2)
    rw [simplexMap_comp, simplexMap_comp]
    rfl)

/-- The value of a prism on a simplex of the simplex times the interval. -/
theorem prism_app_apply {l : ℕ} (G : ((Fin l → ℝ) × ℝ) × D.carrier → M.carrier)
    (hG : IsOpenEmbeddingFamily ((Fin l → ℝ) × ℝ) G) {m : SimplexCategoryᵒᵖ}
    (z : (Δ[l] ⊗ Δ[1] : SSet.{0}).obj m) (w : (Fin m.unop.len → ℝ) × D.carrier) :
    ((prism G hG).app m z).1 w = G (prismParam z.1 z.2 w.1, w.2) :=
  rfl

/-- **The simplices with image in an open subset are the simplices sending the centres into it**,
up to weak equivalence, for a space shrinking around the centres. -/
theorem isWeakEquivalence_imageIn_centresIn {s : ℝ × D.carrier → D.carrier}
    (hs : IsShrinking D C s) [SSet.KanComplex (embeddingSpace D M)] (U : Opens M.carrier)
    [SSet.KanComplex (imageIn D U : SSet.{0})] :
    Canon.IsWeakEquivalence (Subfunctor.homOfLe (imageIn_le_centresIn (C := C) U)) := by
  have := kanComplex_centresIn hs.finite U
  refine Canon.isWeakEquivalence_of_deformed_lifts _ (fst _ _) (fst _ _) (by simp) (by simp) rfl
    fun l σ τ hστ => ?_
  let x : (centresIn C U : SSet.{0}) _⦋l⦌ := SSet.yonedaEquiv τ
  have hbd : ∀ t a, barycentric t a = 0 → ∀ p, x.1.1 (t, p) ∈ U := by
    cases l with
    | zero =>
      intro t a h0
      obtain rfl : a = 0 := Fin.fin_one_eq_zero a
      simp [barycentric] at h0
    | succ n =>
      intro t a h0 p
      obtain ⟨q, rfl⟩ := exists_simplexMap_succAbove h0
      let e : (∂Δ[n + 1] : SSet.{0}) _⦋n⦌ :=
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ a),
          (SSet.mem_boundary_iff_notMem_range _).2 ⟨a, fun ⟨b, hb⟩ => Fin.succAbove_ne a b hb⟩⟩
      have h : (σ.app _ e).1 = (τ.app _ e.1).1 := congrArg (fun g => (g.app _ e).1) hστ
      have h' : τ.app _ e.1 = (centresIn C U : SSet.{0}).map (SimplexCategory.δ a).op x := by
        refine (congrArg (fun g => g.app _ e.1) (Equiv.symm_apply_apply SSet.yonedaEquiv τ).symm :)
      have := (σ.app _ e).2 (q, p)
      rw [h, h'] at this
      exact this
  obtain ⟨ρ, hρ, hρmem, hρface⟩ := exists_collapse_param l
  obtain ⟨u, v, -, hv, hu, hCv, huv⟩ := generalized_tube_lemma (isCompact_paramSimplex l)
    hs.finite.isCompact (U.2.preimage (continuous_simplex x.1))
    fun z hz => x.2 z.1 hz.1 z.2 hz.2
  obtain ⟨r, hr⟩ := hs.exists_subset v hv hCv
  let A₁ : (Fin l → ℝ) × ℝ → Fin l → ℝ := fun e => e.1 + step e.2 • (ρ e.1 - e.1)
  let A₂ : (Fin l → ℝ) × ℝ → ℝ := fun e => r * step e.2
  have hstep : ContDiff ℝ (⊤ : ℕ∞) fun e : (Fin l → ℝ) × ℝ => step e.2 :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd
  have hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁ :=
    contDiff_fst.add (hstep.smul ((hρ.comp contDiff_fst).sub contDiff_fst))
  have hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂ := contDiff_const.mul hstep
  let G : ((Fin l → ℝ) × ℝ) × D.carrier → M.carrier := fun z =>
    x.1.1 (A₁ z.1, s (A₂ z.1, z.2))
  have hG : IsOpenEmbeddingFamily ((Fin l → ℝ) × ℝ) G :=
    (x.1.2.pullback hA₁).comp (hs.family.pullback hA₂)
  have hGface : ∀ t a, barycentric t a = 0 → ∀ (τ' : ℝ) p, G ((t, τ'), p) ∈ U := fun t a h0 τ' p =>
    hbd _ a (barycentric_segment h0 (hρface t a h0) _) _
  have hGcentre : ∀ t ∈ paramSimplex l, ∀ τ', ∀ c ∈ C, G ((t, τ'), c) ∈ U := fun t ht τ' c hc => by
    change x.1.1 (A₁ (t, τ'), s (A₂ (t, τ'), c)) ∈ U
    rw [hs.fix _ c hc]
    exact x.2 _ ((convex_paramSimplex l).add_smul_sub_mem ht (hρmem t)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) c hc
  have hGone : ∀ t p, G ((t, 1), p) ∈ U := fun t p => by
    refine huv ⟨hu ?_, ?_⟩
    · simpa [A₁, step, Real.smoothTransition.one] using hρmem t
    · simpa [A₂, step, Real.smoothTransition.one] using hr p
  have hGzero : ∀ t p, G ((t, 0), p) = x.1.1 (t, p) := fun t p => by
    simp [G, A₁, A₂, step, Real.smoothTransition.zero, hs.zero]
  let H : Δ[l] ⊗ Δ[1] ⟶ (centresIn C U : SSet.{0}) :=
    SSet.Subcomplex.lift (prism G hG) (by
      rintro m _ ⟨z, rfl⟩ t ht c hc
      rw [prism_app_apply]
      exact hGcentre _ (simplexMap_mem _ ht) _ c hc)
  let S : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ (imageIn D U : SSet.{0}) :=
    SSet.Subcomplex.lift (∂Δ[l].ι ▷ _ ≫ prism G hG) (by
      rintro m _ ⟨z, rfl⟩ w
      obtain ⟨a, ha⟩ := (SSet.mem_boundary_iff_notMem_range z.1.1).1 z.1.2
      refine (prism_app_apply G hG ((z.1.1, z.2) : (Δ[l] ⊗ Δ[1] : SSet.{0}).obj m) w).symm ▸ ?_
      exact hGface _ a (barycentric_simplexMap_eq_zero (fun b hb => ha ⟨b, hb⟩) w.1) _ _)
  let L : Δ[l] ⟶ (imageIn D U : SSet.{0}) :=
    SSet.Subcomplex.lift (SSet.ι₁ ≫ prism G hG) (by
      rintro m _ ⟨a, rfl⟩ w
      change G ((_, simplexMap (fun _ => (1 : Fin 2)) w.1 0), w.2) ∈ U
      rw [← barycentric_succ (simplexMap (fun _ => (1 : Fin 2)) w.1) 0, simplexMap_const]
      exact hGone _ _)
  have hι₀ : SSet.ι₀ ≫ H = τ := by
    rw [← cancel_mono (centresIn C U).ι, Category.assoc]
    change SSet.ι₀ ≫ prism G hG = _
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (funext fun w => ?_)
    have ha : τ.app m a = (centresIn C U : SSet.{0}).map (SSet.stdSimplex.objEquiv a).op x :=
      (congrArg (fun g => g.app m a) (Equiv.symm_apply_apply SSet.yonedaEquiv τ).symm :)
    change G ((_, simplexMap (fun _ => (0 : Fin 2)) w.1 0), w.2) = (τ.app m a).1.1 w
    rw [← barycentric_succ (simplexMap (fun _ => (0 : Fin 2)) w.1) 0, simplexMap_const, ha]
    exact hGzero _ _
  refine ⟨L, H, S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SSet.ι₁_fst, Category.comp_id, ← cancel_mono (Subfunctor.homOfLe
      (imageIn_le_centresIn (C := C) U)), hστ, Category.assoc]
    change SSet.ι₀ ≫ ∂Δ[l].ι ▷ Δ[1] ≫ H = _
    rw [SSet.ι₀_comp_assoc, hι₀]
  · rw [← cancel_mono (imageIn D U).ι]
    change SSet.ι₁ ≫ ∂Δ[l].ι ▷ Δ[1] ≫ prism G hG = ∂Δ[l].ι ≫ SSet.ι₁ ≫ prism G hG
    rw [SSet.ι₁_comp_assoc]
  · rw [hι₀, SSet.ι₁_fst, Category.comp_id]
  · rfl
  · rfl

/-- A class modelling the simplices sending the centres into an open subset models those with
image in it, if these subcomplexes are weakly equivalent on the class and at that open subset. -/
theorem models_imageIn {s : ℝ × D.carrier → D.carrier} (hs : IsShrinking D C s)
    [SSet.KanComplex (embeddingSpace D M)] {𝒮 : Set (Opens M.carrier)} {U : Opens M.carrier}
    (hKan : ∀ V ∈ 𝒮, SSet.KanComplex (imageIn D V : SSet.{0}))
    [SSet.KanComplex (imageIn D U : SSet.{0})]
    (h : Models (centresIn C) 𝒮 (centresIn C U)) (hsub : ∀ V ∈ 𝒮, V ≤ U) :
    Models (imageIn D) 𝒮 (imageIn D U) := by
  refine ⟨fun V hV => monotone_imageIn (hsub V hV), ?_⟩
  obtain ⟨_, h⟩ := h
  exact HomologyTheories.isWeakEquivalence_toUnion_of_map (T := CategoryTheory.nerve 𝒮) (g := 𝟙 _)
    (fun t => imageIn_le_centresIn (t.obj 0).1)
    (fun e => monotone_imageIn (leOfHom (e.map' 0 1)))
    (fun e => monotone_centresIn (leOfHom (e.map' 0 1))) _ _
    (Subfunctor.homOfLe (imageIn_le_centresIn U)) rfl
    (fun t => by
      have := hKan _ (t.obj 0).2
      exact isWeakEquivalence_imageIn_centresIn hs _)
    (isWeakEquivalence_imageIn_centresIn hs U) h

end FactorizationHomology.Conical

end
