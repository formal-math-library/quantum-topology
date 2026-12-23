/-
Fillers along maps of homotopy fibre products from the gap of a square.
-/
import Canon.FusionFieldTheory.Proofs.FixedPoints.RetractFibres
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Shift
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Fillers from the gap of a square

For a square of Kan complexes over a Kan fibration whose gap map has homotopy fibres filling the
boundaries of dimension at least `N`, such a boundary in a homotopy fibre product of the source
fills over a simplex of the other factor as soon as its image fills. The gap map lifts one
dimension below the comparison map of a second square to which the first becomes equivalent.

## Main results

* `FusionFieldTheory.exists_filler_over_of_map`: maps over a base.
* `FusionFieldTheory.exists_filler_hoPullback_of_gap`: fillers from the gap map.
* `FusionFieldTheory.exists_filler_hoPullback_of_gap_of_isWeakEquivalence`: equivalent bases.
* `FusionFieldTheory.liftsFrom_hoPullback_snd_gap`: **the gap of a square with a retraction.**
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra HigherCat MonoidalClosed

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {E E' R R' R₀ R₀' T T' B B' : SSet.{u}} {N m : ℕ}

/-- A boundary in the source of a map over a base fills over a simplex when its image does and
the homotopy fibres of the map fill boundaries of this dimension. -/
theorem exists_filler_over_of_map [SSet.KanComplex E] [SSet.KanComplex E'] {p : E ⟶ R}
    [Fibration p] {p' : E' ⟶ R} {θ : E ⟶ E'} (w : θ ≫ p' = p)
    (hθ : LiftsFrom (hoPullback.snd θ (𝟙 E')) N) (hm : N ≤ m) (c : (∂Δ[m] : SSet.{u}) ⟶ E)
    (g : Δ[m] ⟶ R) (σ : Δ[m] ⟶ E') (hσ : ∂Δ[m].ι ≫ σ = c ≫ θ) (hσp : σ ≫ p' = g) :
    ∃ τ : Δ[m] ⟶ E, ∂Δ[m].ι ≫ τ = c ∧ τ ≫ p = g := by
  let l : E ⟶ hoPullback θ (𝟙 E') :=
    hoPullback.lift (a := 𝟙 E) (b := θ) (f := θ) (g := 𝟙 E') (by simp)
  have := hθ m hm
  have sq : CommSq (c ≫ l) (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι (hoPullback.snd θ (𝟙 E')) σ :=
    ⟨by rw [Category.assoc, hoPullback.lift_snd, hσ]⟩
  let y := sq.lift ≫ hoPullback.fst θ (𝟙 E')
  let P : (Δ[1] : SSet.{u}) ⊗ Δ[m] ⟶ R := uncurry (sq.lift ≫ hoPullback.path θ (𝟙 E')) ≫ p'
  have hincl : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      (β_ (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u})).hom = pathSpace.incl _ i := fun i => by
    ext n x <;> rfl
  have hP : ∀ i : Fin 2, pathSpace.incl _ i ≫ P =
      sq.lift ≫ hoPullback.path θ (𝟙 E') ≫ pathSpace.ev E' i ≫ p' := fun i => by
    rw [← Category.assoc _ (uncurry _), ← pathSpace.comp_ev]
    simp only [Category.assoc]
  have hP₀ : pathSpace.incl _ 0 ≫ P = y ≫ p := by
    rw [hP, ← hoPullback.condition₀_assoc, w]
    simp [y]
  have hP₁ : pathSpace.incl _ 1 ≫ P = g := by
    rw [hP, ← hoPullback.condition₁_assoc, Category.id_comp, reassoc_of% sq.fac_right, hσp]
  have hb : (Δ[1] : SSet.{u}) ◁ ∂Δ[m].ι ≫ P = snd _ _ ≫ c ≫ p := by
    have e : ∂Δ[m].ι ≫ sq.lift ≫ hoPullback.path θ (𝟙 E') = (c ≫ θ) ≫ pathSpace.const E' := by
      rw [reassoc_of% sq.fac_left, hoPullback.lift_path]
      simp
    rw [← Category.assoc, ← uncurry_natural_left, e, uncurry_natural_left]
    refine Eq.trans (congrArg (fun t => ((Δ[1] : SSet.{u}) ◁ (c ≫ θ) ≫ t) ≫ p')
      (uncurry_curry _)) ?_
    rw [whiskerLeft_snd, Category.assoc, Category.assoc, w]
  obtain ⟨G, hG, hGc, hG₀⟩ := exists_lift_cylinder_of_mono ∂Δ[m].ι (p := p)
    ((β_ _ _).hom ≫ P) (fst _ _ ≫ c) 0 y
    (by rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc, hb]; simp)
    (by rw [← Category.assoc (lift _ _), hincl, hP₀])
    (by simp [y, reassoc_of% sq.fac_left, l])
  refine ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G, ?_, ?_⟩
  · rw [← Category.assoc, lift_id_const_whiskerRight, Category.assoc, hGc, lift_fst_assoc,
      Category.id_comp]
  · rw [Category.assoc, hG, ← Category.assoc, hincl, hP₁]

/-- **Fillers from the gap map.** Over a Kan fibration, a boundary in a homotopy fibre product
fills over a simplex as soon as its image in that of the image square does, when the homotopy
fibres of the gap map fill boundaries of this dimension. -/
theorem exists_filler_hoPullback_of_gap [SSet.KanComplex T] [SSet.KanComplex T']
    [SSet.KanComplex R] [SSet.KanComplex R'] {f : T ⟶ R} {f' : T' ⟶ R'} {a : T ⟶ T'}
    {b : R ⟶ R'} [Fibration b] (w : a ≫ f' = f ≫ b)
    (hτ : LiftsFrom (hoPullback.snd (pullback.lift a f w) (𝟙 _)) N) (hm : N ≤ m) (Φ : B ⟶ R)
    (c : (∂Δ[m] : SSet.{u}) ⟶ hoPullback f Φ) (g : Δ[m] ⟶ B)
    (hc : c ≫ hoPullback.snd f Φ = ∂Δ[m].ι ≫ g) (σ : Δ[m] ⟶ hoPullback f' (Φ ≫ b))
    (hσ : ∂Δ[m].ι ≫ σ = c ≫ hoPullback.map a (𝟙 B) b w.symm (Category.id_comp _).symm)
    (hσg : σ ≫ hoPullback.snd f' (Φ ≫ b) = g) :
    ∃ τ : Δ[m] ⟶ hoPullback f Φ, ∂Δ[m].ι ≫ τ = c ∧ τ ≫ hoPullback.snd f Φ = g := by
  let p₁ := pullback.fst f' b
  let p₂ := pullback.snd f' b
  let τ : T ⟶ pullback f' b := pullback.lift a f w
  have : Fibration p₁ := fibration_of_isPullback (IsPullback.of_hasPullback f' b).flip
  have : SSet.KanComplex (pullback f' b) := isFibrant_of_fibration p₁
  have := kanComplex_hoPullback f (𝟙 R)
  have := kanComplex_hoPullback p₂ (𝟙 R)
  let θ : hoPullback f (𝟙 R) ⟶ hoPullback p₂ (𝟙 R) :=
    hoPullback.map τ (𝟙 R) (𝟙 R)
      ((Category.comp_id f).trans (pullback.lift_snd a f w).symm) (by simp)
  have hθ : LiftsFrom (hoPullback.snd θ (𝟙 _)) N :=
    (liftsFrom_hoPullback_snd_iff
      (f := τ) (α := hoPullback.lift (a := 𝟙 T) (b := f) (f := f) (g := 𝟙 R) (by simp))
      (k := hoPullback.lift (a := 𝟙 _) (b := p₂) (f := p₂) (g := 𝟙 R) (by simp))
      (by
        refine hoPullback.hom_ext ?_ ?_ ?_
        · simp [θ, τ]
        · simpa [θ] using pullback.lift_snd a f w
        · simp [θ, τ, p₂, hoPullback.lift_eq_mk, pullback.lift_snd_assoc])
      (isWeakEquivalence_hoPullback_lift_id f) (isWeakEquivalence_hoPullback_lift_id p₂)).1 hτ
  -- the image lifts through the fibration
  have hincl : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      (β_ (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u})).hom = pathSpace.incl _ i := fun i => by
    ext n x <;> rfl
  have hincl' : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      (β_ (∂Δ[m] : SSet.{u}) (Δ[1] : SSet.{u})).hom = pathSpace.incl _ i := fun i => by
    ext n x <;> rfl
  have hσp : (∂Δ[m].ι ≫ σ ≫ hoPullback.path _ _) =
      (c ≫ hoPullback.path f Φ) ≫ (ihom Δ[1]).map b := by
    rw [← Category.assoc, hσ, Category.assoc, hoPullback.map_path, ← Category.assoc]
  have hend : pathSpace.incl _ 1 ≫ uncurry (σ ≫ hoPullback.path f' (Φ ≫ b)) = g ≫ Φ ≫ b := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, reassoc_of% hσg]
  obtain ⟨L, hL, hLc, hL₁⟩ := exists_lift_cylinder_of_mono ∂Δ[m].ι (p := b)
    ((β_ _ _).hom ≫ uncurry (σ ≫ hoPullback.path f' (Φ ≫ b)))
    ((β_ _ _).hom ≫ uncurry (c ≫ hoPullback.path f Φ)) 1 (g ≫ Φ)
    (by
      rw [Category.assoc, ← uncurry_natural_right, ← hσp, uncurry_natural_left,
        BraidedCategory.braiding_naturality_left_assoc])
    (by rw [← Category.assoc (lift _ _), hincl, hend, Category.assoc])
    (by
      rw [← Category.assoc (lift _ _), hincl', ← pathSpace.comp_ev, Category.assoc,
        ← hoPullback.condition₁, reassoc_of% hc])
  let s : Δ[m] ⟶ R := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ L
  have hs : (σ ≫ hoPullback.fst f' (Φ ≫ b)) ≫ f' = s ≫ b := by
    rw [Category.assoc, Category.assoc, hL, ← Category.assoc (lift _ _), hincl,
      ← pathSpace.comp_ev, Category.assoc, hoPullback.condition₀]
  let γ : Δ[m] ⟶ pathSpace R := curry ((β_ (Δ[m] : SSet.{u}) Δ[1]).inv ≫ L)
  have hγ : ∀ i : Fin 2, γ ≫ pathSpace.ev R i =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ L := fun i => by
    rw [pathSpace.comp_ev, uncurry_curry, ← hincl]
    simp
  let σG : Δ[m] ⟶ hoPullback p₂ (𝟙 R) :=
    hoPullback.mk (pullback.lift (σ ≫ hoPullback.fst _ _) s hs) (g ≫ Φ) γ
      (by
        rw [hγ]
        exact (pullback.lift_snd _ s hs))
      (by rw [hγ, hL₁, Category.comp_id])
  let ĉ : (∂Δ[m] : SSet.{u}) ⟶ hoPullback f (𝟙 R) :=
    c ≫ hoPullback.map (𝟙 T) Φ (𝟙 R) (by simp) (by simp)
  have hπ : ∂Δ[m].ι ≫ γ = c ≫ hoPullback.path f Φ := by
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_inv_naturality_right_assoc,
      hLc, Iso.inv_hom_id_assoc]
  have hσG : ∂Δ[m].ι ≫ σG = ĉ ≫ θ := by
    have hs₀ : ∂Δ[m].ι ≫ s = c ≫ hoPullback.fst f Φ ≫ f := by
      rw [show s = γ ≫ pathSpace.ev R 0 from (hγ 0).symm, reassoc_of% hπ,
        hoPullback.condition₀]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · refine pullback.hom_ext ?_ ?_
      · have h := congrArg (· ≫ hoPullback.fst f' (Φ ≫ b)) hσ
        simp only [Category.assoc, hoPullback.map_fst] at h
        simp only [σG, θ, ĉ, τ, Category.assoc, hoPullback.mk_fst, hoPullback.map_fst_assoc,
          Category.id_comp]
        erw [pullback.lift_fst, pullback.lift_fst]
        exact h
      · simp only [σG, θ, ĉ, τ, Category.assoc, hoPullback.mk_fst, hoPullback.map_fst_assoc,
          Category.id_comp]
        erw [pullback.lift_snd, pullback.lift_snd]
        exact hs₀
    · simp [σG, θ, ĉ, reassoc_of% hc]
    · simpa [σG, θ, ĉ] using hπ
  have : Fibration (hoPullback.snd f (𝟙 R)) := fibration_hoPullback_snd _ _
  obtain ⟨t, ht, htg⟩ := exists_filler_over_of_map
    (show θ ≫ hoPullback.snd p₂ (𝟙 R) = hoPullback.snd f (𝟙 R) by simp [θ]) hθ hm ĉ (g ≫ Φ) σG
    hσG (hoPullback.mk_snd _ _ _ _ _)
  refine ⟨hoPullback.mk (t ≫ hoPullback.fst _ _) g (t ≫ hoPullback.path _ _)
    (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
    (by rw [Category.assoc, ← hoPullback.condition₁, Category.comp_id, htg]), ?_,
    hoPullback.mk_snd _ _ _ _ _⟩
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullback.mk_fst, ← Category.assoc, ht]
    simp [ĉ]
  · simp [hc]
  · rw [Category.assoc, hoPullback.mk_path, ← Category.assoc, ht]
    simp [ĉ]

/-- The same after replacing the bases of both squares, that of the source by a weakly
equivalent one. -/
theorem exists_filler_hoPullback_of_gap_of_isWeakEquivalence [SSet.KanComplex T]
    [SSet.KanComplex T'] [SSet.KanComplex R] [SSet.KanComplex R'] [SSet.KanComplex R₀]
    [SSet.KanComplex B] {f₀ : T ⟶ R₀} {f₀' : T' ⟶ R₀'} {k : R₀ ⟶ R} {k' : R₀' ⟶ R'}
    {a : T ⟶ T'} {b₀ : R₀ ⟶ R₀'} {b : R ⟶ R'} [Fibration b]
    (hk : HigherCat.IsWeakEquivalence k) (w₀ : f₀ ≫ b₀ = a ≫ f₀') (wk : k ≫ b = b₀ ≫ k')
    (hτ : LiftsFrom (hoPullback.snd (pullback.lift a (f₀ ≫ k)
      (show a ≫ f₀' ≫ k' = (f₀ ≫ k) ≫ b by
        rw [← reassoc_of% w₀, Category.assoc, wk]) : T ⟶ pullback (f₀' ≫ k') b) (𝟙 _)) N)
    (hm : N ≤ m) {φ : B ⟶ R₀} {φ' : B' ⟶ R₀'} {Q : B ⟶ B'} (wφ : φ ≫ b₀ = Q ≫ φ')
    (c : (∂Δ[m] : SSet.{u}) ⟶ hoPullback f₀ φ) (g : Δ[m] ⟶ B)
    (hc : c ≫ hoPullback.snd f₀ φ = ∂Δ[m].ι ≫ g) (σ : Δ[m] ⟶ hoPullback f₀' φ')
    (hσ : ∂Δ[m].ι ≫ σ = c ≫ hoPullback.map a Q b₀ w₀ wφ)
    (hσg : σ ≫ hoPullback.snd f₀' φ' = g ≫ Q) :
    ∃ τ : Δ[m] ⟶ hoPullback f₀ φ, ∂Δ[m].ι ≫ τ = c ∧ τ ≫ hoPullback.snd f₀ φ = g := by
  let M : hoPullback f₀ φ ⟶ hoPullback (f₀ ≫ k) (φ ≫ k) :=
    hoPullback.map (𝟙 T) (𝟙 B) k (Category.id_comp _).symm (Category.id_comp _).symm
  have := kanComplex_hoPullback f₀ φ
  have := kanComplex_hoPullback (f₀ ≫ k) (φ ≫ k)
  have := fibration_hoPullback_snd f₀ φ
  have hM : HigherCat.IsWeakEquivalence M :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id T)
      (isWeakEquivalence_id B) hk _ _
  have := fibration_hoPullback_snd M (𝟙 _)
  have := kanComplex_hoPullback M (𝟙 _)
  have hM₀ : LiftsFrom (hoPullback.snd M (𝟙 _)) 0 := fun n _ =>
    hasLiftingProperty_of_fibration_of_isWeakEquivalence
      (IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id M)
        (by rw [hoPullback.lift_snd]; exact hM)) _
  let σ' : Δ[m] ⟶ hoPullback (f₀' ≫ k') ((φ ≫ k) ≫ b) :=
    hoPullback.mk (σ ≫ hoPullback.fst _ _) g (σ ≫ hoPullback.path _ _ ≫ (ihom Δ[1]).map k')
      (by simp [pathSpace.map_ev, hoPullback.condition₀_assoc])
      (by simp [pathSpace.map_ev, ← hoPullback.condition₁_assoc, reassoc_of% hσg, wk,
        reassoc_of% wφ])
  obtain ⟨t, ht, htg⟩ := exists_filler_hoPullback_of_gap _ hτ hm (φ ≫ k) (c ≫ M) g
    (by simp [M, hc]) σ'
    (by
      refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [σ', M, reassoc_of% hσ]
      · simp [σ', M, hc]
      · simp [σ', M, reassoc_of% hσ, ← Functor.map_comp, wk])
    (hoPullback.mk_snd _ _ _ _ _)
  exact exists_filler_over_of_map
    (show M ≫ hoPullback.snd (f₀ ≫ k) (φ ≫ k) = hoPullback.snd f₀ φ by simp [M]) hM₀
    (Nat.zero_le m) c g t ht htg

variable {P P' : SSet.{u}}

/-- **The gap of a square with a retraction.** Let a square over a Kan fibration `b` be followed
by one over a Kan fibration `d` which makes both horizontal composites weak equivalences. If the
comparison map of the second square is a Kan fibration that lifts against the boundaries of
dimension at least `N + 1`, the gap map of the first has homotopy fibres filling those of
dimension at least `N`. -/
theorem liftsFrom_hoPullback_snd_gap [SSet.KanComplex T] [SSet.KanComplex T'] [SSet.KanComplex R]
    [SSet.KanComplex R'] [SSet.KanComplex P] [SSet.KanComplex P'] {f : T ⟶ R} {f' : T' ⟶ R'}
    {a : T ⟶ T'} {b : R ⟶ R'} [Fibration b] (w : a ≫ f' = f ≫ b) {g : R ⟶ P} {g' : R' ⟶ P'}
    {d : P ⟶ P'} [Fibration d] {L : SSet.{u}} {l₁ : L ⟶ R'} {l₂ : L ⟶ P}
    (hL : IsPullback l₁ l₂ g' d) {lam : R ⟶ L} [Fibration lam] (h₁ : lam ≫ l₁ = b)
    (h₂ : lam ≫ l₂ = g) (hlam : LiftsFrom lam (N + 1))
    (hf : HigherCat.IsWeakEquivalence (f ≫ g)) (hf' : HigherCat.IsWeakEquivalence (f' ≫ g')) :
    LiftsFrom (hoPullback.snd (pullback.lift a f w) (𝟙 _)) N := by
  let G := pullback f' b
  let GP := pullback (f' ≫ g') d
  let q₁ := pullback.fst (f' ≫ g') d
  let q₂ := pullback.snd (f' ≫ g') d
  have : Fibration q₁ := fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  have : SSet.KanComplex GP := isFibrant_of_fibration q₁
  have : Fibration (pullback.fst f' b) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  have : SSet.KanComplex G := isFibrant_of_fibration (pullback.fst f' b)
  have hbd : b ≫ g' = g ≫ d := by rw [← h₁, ← h₂, Category.assoc, hL.w, Category.assoc]
  let c : GP ⟶ L := hL.lift (q₁ ≫ f') q₂ (by rw [Category.assoc]; exact pullback.condition)
  let ρ : G ⟶ GP := pullback.lift (pullback.fst f' b) (pullback.snd f' b ≫ g)
    (by rw [← Category.assoc, pullback.condition, Category.assoc, hbd, Category.assoc])
  have sqR : IsPullback q₁ c f' l₁ :=
    IsPullback.of_bot (v₂₁ := l₂) (v₂₂ := g') (h₃₁ := d)
      (by rw [hL.lift_snd]; exact IsPullback.of_hasPullback (f' ≫ g') d)
      (hL.lift_fst _ _ _).symm hL
  have sqρ : IsPullback ρ (pullback.snd f' b) c lam := by
    refine IsPullback.of_right ?_ (hL.hom_ext ?_ ?_) sqR
    · rw [pullback.lift_fst, h₁]
      exact IsPullback.of_hasPullback f' b
    · rw [Category.assoc, hL.lift_fst, pullback.lift_fst_assoc, Category.assoc, h₁,
        pullback.condition]
    · rw [Category.assoc, hL.lift_snd, pullback.lift_snd, Category.assoc, h₂]
  have : Fibration ρ := fibration_of_isPullback sqρ.flip
  have hρ : LiftsFrom (hoPullback.snd ρ (𝟙 GP)) (N + 1) :=
    (liftsFrom_hoPullback_snd_iff_liftsFrom ρ).2 (LiftsFrom.of_isPullback sqρ.flip hlam)
  have hq₂ : HigherCat.IsWeakEquivalence q₂ := (Bridge.isWeakEquivalence_iff _).1
    (((Bridge.isWeakEquivalence_iff _).2 hf').of_isPullback (IsPullback.of_hasPullback _ _).flip)
  have hη : LiftsFrom (hoPullback.snd (pullback.snd f' b ≫ g) (𝟙 P)) (N + 1) :=
    (liftsFrom_hoPullback_snd_iff (f := ρ) (α := 𝟙 G) (k := q₂)
      (by rw [pullback.lift_snd, Category.id_comp]) (isWeakEquivalence_id G) hq₂).1 hρ
  exact liftsFrom_hoPullback_snd_of_comp _ _ (by rwa [pullback.lift_snd_assoc]) hη

end FusionFieldTheory
