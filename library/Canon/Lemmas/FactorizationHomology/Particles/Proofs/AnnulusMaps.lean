import Canon.Lemmas.FactorizationHomology.Particles.Annulus
import Canon.Lemmas.FactorizationHomology.Particles.AnnulusReversal
import Canon.Lemmas.FactorizationHomology.Particles.FramedLogarithm
import Canon.Lemmas.FactorizationHomology.Particles.Proofs.Halves
import Canon.Lemmas.FactorizationHomology.Particles.Spaces

/-!
# The framed annulus cannot be turned inside out

A framed plane in the annulus decays into two points, and in a closed path of such planes these
points do not turn around each other. So configurations of points in the annulus cannot be turned
inside out in a way that comes from a map of configurations of planes.

* `FactorizationHomology.Surface.annulus.exists_log_sub_sq`: the points do not turn.
* `FactorizationHomology.Surface.annulus.false_of_homotopic`: there is no such map.
-/

open CategoryTheory MonoidalCategory Simplicial TopologicalSpace

noncomputable section

namespace FactorizationHomology.Surface.annulus

open ParticleKind
open AnnulusReversal (Homotopic tracks)

/-- Two points are disjoint when they are different. -/
theorem disjoint_body_iff {M : Surface.{0} true} (x y : (points true).space M) :
    Disjoint ((points true).body x) ((points true).body y) ↔ x ≠ y :=
  Set.disjoint_singleton.trans (not_congr Subtype.ext_iff.symm)

/-- The coordinates of the points of an open subset. -/
theorem range_pointCoordinate_eq {V : Opens annulus} {P : ℂ → Prop}
    (hV : ∀ x, x ∈ V ↔ P (coordinate x)) :
    Set.range (pointCoordinate V) = {w | w ≠ 0 ∧ P w} := by
  rw [range_pointCoordinate]
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨range_coordinate.subset ⟨x, rfl⟩, (hV x).1 hx⟩
  · rintro ⟨h₀, hP⟩
    obtain ⟨x, rfl⟩ := range_coordinate.superset h₀
    exact ⟨x, (hV x).2 hP, rfl⟩

/-- Inclusions do not change the coordinates of the points of a configuration. -/
theorem tracks_push {W V : Opens annulus} (h : V ≤ W) {d : SimplexCategoryᵒᵖ}
    (S : ((points true).config (annulus.restrict V)).obj d) :
    (fun σ => (pointCoordinate W).comp (TopCat.toSSetObjEquiv _ d σ)) ''
      ((points true).push (annulus.homOfLE h) '' S.1) = tracks (pointCoordinate V) S :=
  Set.image_image _ _ _

/-- When a single particle returns. -/
theorem δ_eq_iff_of_eq_singleton {X : TopCat.{0}} {R : X → X → Prop}
    {S : (TopCat.configurations X R) _⦋1⦌} {σ} (hS : S.1 = {σ}) :
    (TopCat.configurations X R).δ 0 S = (TopCat.configurations X R).δ 1 S ↔
      TopCat.toSSetObjEquiv X _ σ (stdSimplex.vertex 0) =
        TopCat.toSSetObjEquiv X _ σ (stdSimplex.vertex 1) := by
  have h (k : Fin 2) : ((TopCat.configurations X R).δ k S).1 = {(TopCat.toSSet.obj X).δ k σ} :=
    (congrArg _ hS).trans Set.image_singleton
  have h' (k : Fin 2) : TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).δ k σ)
      (stdSimplex.vertex 0) = TopCat.toSSetObjEquiv X _ σ (stdSimplex.vertex (k.succAbove 0)) :=
    (TopCat.toSSetObjEquiv_δ_apply σ k _).trans (congrArg _ (stdSimplex.map_vertex _ _))
  have e : (TopCat.configurations X R).δ 0 S = (TopCat.configurations X R).δ 1 S ↔
      (TopCat.toSSet.obj X).δ 0 σ = (TopCat.toSSet.obj X).δ 1 σ := by
    refine Subtype.ext_iff.trans ?_
    rw [h, h]
    exact Set.singleton_eq_singleton_iff
  refine e.trans ⟨fun H => ?_, fun H => (TopCat.toSSetObjEquiv X _).injective ?_⟩
  · exact (h' 1).symm.trans ((congrArg (TopCat.toSSetObjEquiv X _ · _) H.symm).trans (h' 0))
  · refine ContinuousMap.ext fun p => ?_
    obtain rfl : p = stdSimplex.vertex 0 := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
    exact (h' 0).trans (H.symm.trans (h' 1).symm)

variable (W : Opens annulus)

/-- A simplex of planes as a family of embeddings. -/
def moving (σ : (planes true).Simplex (annulus.restrict W) (.op ⦋1⦌)) :
    C(stdSimplex ℝ (Fin 2), plane.{0} true ⟶ annulus.restrict W) :=
  TopCat.toSSetObjEquiv _ _ σ

/-- The path of the image of the point `1 / 2` or `-1 / 2` of a moving plane. -/
def halfTrack (a : Bool) (σ : (planes true).Simplex (annulus.restrict W) (.op ⦋1⦌)) :
    C(stdSimplex ℝ (Fin 2), ℂ) :=
  (pointCoordinate W).comp (TopCat.toSSetObjEquiv _ _ ((halves true).partSimplex a _ σ))

/-- The coordinate of the point. -/
theorem halfTrack_apply (a : Bool) (σ) (p) : halfTrack W a σ p = coordinate (Hom.toContinuousMap
    (moving W σ p ≫ ofRestrict _ W) (halfPoint true (cond a 1 (-1)))) :=
  (congrArg coordinate (DFunLike.congr_fun
    (Hom.toContinuousMap_comp (moving W σ p) (ofRestrict _ W)) _)).symm

/-- The coordinates of the points into which planes decay. -/
theorem tracks_halves (S : ((planes true).config (annulus.restrict W)) _⦋1⦌) :
    tracks (pointCoordinate W) (((halves true).config _).app _ S) =
      ⋃ a, halfTrack W a '' S.1 :=
  Set.image_iUnion.trans (Set.iUnion_congr fun _ => Set.image_image _ _ _)

variable {W}

/-- The two points are different. -/
theorem halfTrack_ne {a b : Bool} (h : a ≠ b) (σ) : halfTrack W a σ ≠ halfTrack W b σ := fun h' =>
  Set.disjoint_left.1 ((halves true).disjoint h _) rfl (congrArg Subtype.val
    ((isEmbedding_pointCoordinate W).injective (DFunLike.congr_fun h' (stdSimplex.vertex 0))))

/-- Disjoint planes have no point in common. -/
theorem eq_of_halfTrack_eq {S : ((planes true).config (annulus.restrict W)) _⦋1⦌} {σ τ}
    (hσ : σ ∈ S.1) (hτ : τ ∈ S.1) {a b} (h : halfTrack W a σ = halfTrack W b τ) : σ = τ := by
  by_contra hne
  have h' := (isEmbedding_pointCoordinate W).injective
    (DFunLike.congr_fun h (stdSimplex.vertex 0))
  exact Set.disjoint_left.1 (S.2.2 hσ hτ hne (stdSimplex.vertex 0))
    ((halves true).body_part_subset a _ rfl)
    ((halves true).body_part_subset b _ (congrArg Subtype.val h'))

/-- Two points into which planes decay come from one plane. -/
theorem exists_eq_singleton {S : ((planes true).config (annulus.restrict W)) _⦋1⦌} {f g}
    (hS : tracks (pointCoordinate W) (((halves true).config _).app _ S) = {f, g}) (hfg : f ≠ g) :
    ∃ σ a, S.1 = {σ} ∧ f = halfTrack W a σ ∧ g = halfTrack W (!a) σ := by
  rw [tracks_halves] at hS
  have hm {a σ} (hσ : σ ∈ S.1) : halfTrack W a σ = f ∨ halfTrack W a σ = g :=
    hS.subset (Set.mem_iUnion.2 ⟨a, σ, hσ, rfl⟩)
  obtain ⟨a, σ, hσ, rfl⟩ := Set.mem_iUnion.1 (hS ▸ Set.mem_insert f {g})
  have hg : halfTrack W (!a) σ = g := (hm hσ).resolve_left (halfTrack_ne (by simp) σ)
  refine ⟨σ, a, Set.eq_singleton_iff_unique_mem.2 ⟨hσ, fun τ hτ => ?_⟩, rfl, hg.symm⟩
  exact (hm (a := a) hτ).elim (eq_of_halfTrack_eq hτ hσ) fun h =>
    eq_of_halfTrack_eq hτ hσ (h.trans hg.symm)

/-- The difference of the two points into which a moving plane decays does not turn. -/
theorem exists_log_sub_sq {S : ((planes true).config (annulus.restrict W)) _⦋1⦌}
    (hS' : ((planes true).config (annulus.restrict W)).δ 0 S =
      ((planes true).config (annulus.restrict W)).δ 1 S) {f g}
    (hS : tracks (pointCoordinate W) (((halves true).config _).app _ S) = {f, g}) (hfg : f ≠ g) :
    ∃ l : C(stdSimplex ℝ (Fin 2), ℂ), l (stdSimplex.vertex 0) = l (stdSimplex.vertex 1) ∧
      ∀ p, Complex.exp (l p) = (f p - g p) ^ 2 := by
  obtain ⟨σ, a, hσ, rfl, rfl⟩ := exists_eq_singleton hS hfg
  obtain ⟨l, hl, hl'⟩ := Surface.exists_log_sub _ ⟨fun p => moving W σ p ≫ ofRestrict _ W,
    (continuous_comp true _ _ _).comp ((moving W σ).continuous.prodMk continuous_const)⟩
    (congrArg (· ≫ ofRestrict _ W) ((δ_eq_iff_of_eq_singleton hσ).1 hS'))
  have hc (f : plane.{0} true ⟶ annulus) (x) :
      coordinate (Hom.toContinuousMap f x) =
        complexCoordinate true (Hom.toContinuousMap (f ≫ ofRestrict _ _) x) :=
    congrArg (complexCoordinate true)
      (DFunLike.congr_fun (Hom.toContinuousMap_comp f (ofRestrict (plane.{0} true) _)) x).symm
  have hl'' (p) : Complex.exp (l p) = halfTrack W true σ p - halfTrack W false σ p := by
    rw [hl', halfTrack_apply, halfTrack_apply, hc, hc]
    rfl
  refine ⟨l + l, by simp [hl], fun p => ?_⟩
  rw [ContinuousMap.add_apply, Complex.exp_add, hl'']
  cases a
  · exact (sq _).symm.trans (sub_sq_comm _ _)
  · exact (sq _).symm

/-- **No map of configurations turns the framed annulus inside out.** A map would exchange the
parts `V₁` and `V₂` on both sides of the circle and respect unions of configurations on them. -/
theorem false_of_homotopic {W W' V₁ V₁' V₂ V₂' : Opens annulus} (hW : ∀ x, x ∈ W)
    (hW' : ∀ x, x ∈ W') (hV₁ : ∀ x, x ∈ V₁ ↔ ‖coordinate x‖ < 1)
    (hV₂ : ∀ x, x ∈ V₂ ↔ 1 < ‖coordinate x‖) (hV₁' : ∀ x, x ∈ V₁' ↔ 1 < ‖coordinate x‖)
    (hV₂' : ∀ x, x ∈ V₂' ↔ ‖coordinate x‖ < 1)
    {h₁ : V₁ ≤ W} {h₂ : V₂ ≤ W} {h₁' : V₁' ≤ W'} {h₂' : V₂' ≤ W'}
    {φ : (points true).config (annulus.restrict W) ⟶ (points true).config (annulus.restrict W')}
    {χ : (points true).config (annulus.restrict W') ⟶ (points true).config (annulus.restrict W)}
    {φ₁ : (points true).config (annulus.restrict V₁) ⟶ (points true).config (annulus.restrict V₁')}
    {φ₂ : (points true).config (annulus.restrict V₂) ⟶ (points true).config (annulus.restrict V₂')}
    {χ₁ : (points true).config (annulus.restrict V₁') ⟶ (points true).config (annulus.restrict V₁)}
    {μ : (points true).config (annulus.restrict V₁) ⊗ (points true).config (annulus.restrict V₂) ⟶
      (points true).config (annulus.restrict W)}
    {μ' : (points true).config (annulus.restrict V₁') ⊗
      (points true).config (annulus.restrict V₂') ⟶ (points true).config (annulus.restrict W')}
    {ψ : (planes true).config (annulus.restrict W) ⟶ (planes true).config (annulus.restrict W')}
    (hμ : ∀ d S T, (μ.app d (S, T)).1 = (points true).push (annulus.homOfLE h₁) '' S.1 ∪
      (points true).push (annulus.homOfLE h₂) '' T.1)
    (hμ' : ∀ d S T, (μ'.app d (S, T)).1 = (points true).push (annulus.homOfLE h₁') '' S.1 ∪
      (points true).push (annulus.homOfLE h₂') '' T.1)
    (hφμ : Homotopic (μ ≫ φ) ((φ₁ ⊗ₘ φ₂) ≫ μ'))
    (hφ₀ : ∀ S : ((points true).config (annulus.restrict W)) _⦋0⦌, S.1 = ∅ → (φ.app _ S).1 = ∅)
    (hφχ : Homotopic (φ ≫ χ) (𝟙 _)) (hχφ : Homotopic (χ ≫ φ) (𝟙 _))
    (hφχ₁ : Homotopic (φ₁ ≫ χ₁) (𝟙 _))
    (hψ : Homotopic (ψ ≫ (halves true).config _) ((halves true).config _ ≫ φ)) : False := by
  obtain rfl : W' = W := Opens.ext (Set.ext fun x => iff_of_true (hW' x) (hW x))
  obtain rfl : V₁' = V₂ := Opens.ext (Set.ext fun x => (hV₁' x).trans (hV₂ x).symm)
  obtain rfl : V₂' = V₁ := Opens.ext (Set.ext fun x => (hV₂' x).trans (hV₁ x).symm)
  obtain rfl : μ' = (β_ _ _).hom ≫ μ := by
    ext d ⟨S, T⟩
    exact Subtype.ext ((hμ' d S T).trans ((Set.union_comm _ _).trans (hμ d T S).symm))
  obtain ⟨r, hr, hr', e, he, hre⟩ := exists_loop_of_planes W' hW
  let σ₀ : (planes true).Simplex (annulus.restrict W') (.op ⦋1⦌) :=
    (TopCat.toSSetObjEquiv _ _).symm e
  have hσ₀ : moving W' σ₀ = e := Equiv.apply_symm_apply _ e
  have hσ₀' : moving W' σ₀ (stdSimplex.vertex 0) = moving W' σ₀ (stdSimplex.vertex 1) := by
    rw [hσ₀, he]
  refine AnnulusReversal.false_of_homotopic (isEmbedding_pointCoordinate W') ?_
    (isEmbedding_pointCoordinate V₂') ?_ (isEmbedding_pointCoordinate V₁') ?_ disjoint_body_iff
    disjoint_body_iff disjoint_body_iff φ φ₁ φ₂ μ (fun d S T => ?_) hφμ hφ₀ χ hφχ hχφ χ₁ hφχ₁
    ((halves true).config _) ψ hψ (fun S hS f g => exists_log_sub_sq hS)
    ⟨{σ₀}, Set.finite_singleton _, Set.pairwise_singleton _ _⟩
    ((δ_eq_iff_of_eq_singleton rfl).2 hσ₀') hr hr' (f₀ := halfTrack W' true σ₀)
    (f₁ := halfTrack W' false σ₀) ?_ (fun p => ?_) fun p => ?_
  · exact (range_pointCoordinate_eq (P := fun _ => True) fun x => iff_true_intro (hW x)).trans
      (by simp)
  · exact range_pointCoordinate_eq hV₁
  · refine (range_pointCoordinate_eq hV₂).trans (Set.ext fun w => and_iff_right_of_imp fun h => ?_)
    exact norm_pos_iff.1 (one_pos.trans h)
  · exact (congrArg _ (hμ d S T)).trans ((Set.image_union _ _ _).trans
      (congrArg₂ _ (tracks_push h₁ S) (tracks_push h₂ T)))
  · refine (tracks_halves W' _).trans (Set.ext fun f => ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨a, σ, rfl, rfl⟩ := Set.mem_iUnion.1 h
      cases a
      exacts [Or.inr rfl, Or.inl rfl]
    · rcases h with rfl | rfl
      exacts [Set.mem_iUnion.2 ⟨true, _, rfl, rfl⟩, Set.mem_iUnion.2 ⟨false, _, rfl, rfl⟩]
  · rw [halfTrack_apply, hσ₀]
    simpa using hre p 1 (Or.inl rfl)
  · rw [halfTrack_apply, hσ₀]
    simpa [sub_eq_add_neg] using hre p (-1) (Or.inr rfl)

end FactorizationHomology.Surface.annulus

end
