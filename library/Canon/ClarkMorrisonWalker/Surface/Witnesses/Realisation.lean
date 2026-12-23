/-
Every type of closed disoriented surfaces is that of a smooth one.
-/
import Canon.ClarkMorrisonWalker.LocalPicture
import Canon.ClarkMorrisonWalker.Surface.Witnesses.SmoothType
import Canon.ClarkMorrisonWalker.Surface.Witnesses.Tubes
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeCompact

/-!
# Realisation of the types of closed disoriented surfaces

The closed surfaces of the genera of the regions, with a tube joining two discs for every seam, form
a closed disoriented surface of the given type.

## Main result

* `ClarkMorrisonWalker.SmoothSurface.exists_hasType`.
-/

open Set Topology Module Manifold Filter Metric Sum FieldTheoryResults.RTDefect FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothSurface

attribute [local instance] sigmaChartedSpace isManifold_shells

section tubes

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {V : TopologicalSpace.Opens N} {o : Manifold.Orientation 𝓘(ℝ, E) N}
  {w : Orientation ℝ E (Fin (finrank ℝ E))}
  {Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
  {D : Y.Seam × Bool → E → N} {G : OpenGluing (Σ _ : Y.Seam, shell E) V}
  [IsManifold 𝓘(ℝ, E) ∞ G.Space]

/-- **The type of a surface with tubes**: the regions are what is left of the pieces `reg = R` of
the surface, and the seams are the unit spheres of the shells. -/
theorem hasType_tubes [Nonempty Y.Seam] (hE : 1 < Module.rank ℝ E)
    (hU : ∀ a, a ∈ G.U ↔ ‖(a.2 : E)‖ ≠ 1)
    (hσ : ∀ a, ‖(a.2 : E)‖ ≠ 1 → (G.σ a : N) = D (a.1, decide (1 < ‖(a.2 : E)‖)) (turn a.2))
    (hG : G.IsSmooth 𝓘(ℝ, E) ∞) (hD : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D k))
    (ho : ∀ k, (Orientation.ofModel 𝓘(ℝ, E) w).Preserves o (D k)) {reg : N → Y.Region}
    (hreg : IsLocallyConstant reg) (hDreg : ∀ k x, reg (D k x) = Y.regionOf (inr (inr k)))
    (hg : ∀ R, Y.dots R = 0 ∧ ∃ g n : ℕ,
      Surface.IsOfType {y : V // reg y = R} g 0 n ∧ Y.euler R = 2 - 2 * g - n) :
    HasType (tubes hU hσ hG hD ho) Y := by
  obtain ⟨z₀⟩ := ‹Nonempty Y.Seam›
  let s : (Σ _ : Y.Seam, shell E) ⊕ V → Y.Seam := Sum.elim Sigma.fst fun _ => z₀
  let r : (Σ _ : Y.Seam, shell E) ⊕ V → Y.Region :=
    Sum.elim (fun a => Y.regionOf (inr (inr (a.1, decide (1 < ‖(a.2 : E)‖))))) fun y => reg y
  have hr : ∀ a ∈ G.U, r (.inl a) = r (.inr (G.σ a)) := fun a ha => by
    show Y.regionOf _ = reg (G.σ a)
    rw [hσ a ((hU a).1 ha), hDreg]
  have hseam : ∀ p : (Σ _ : Y.Seam, shell E) ⊕ V, (∃ n : ℤ, tubeHeight p = n) ↔
      ∃ a, p = .inl a ∧ ‖(a.2 : E)‖ = 1 := fun p =>
    ⟨fun ⟨n, hn⟩ => ((tubeHeight_eq_intCast_iff p n).1 hn).2,
      fun h => ⟨0, (tubeHeight_eq_intCast_iff p 0).2 ⟨rfl, h⟩⟩⟩
  have hregion : ∀ R, G.proj '' {p | (¬ ∃ n : ℤ, tubeHeight p = n) ∧ r p = R} =
      range fun y : {y : V // reg y = R} => G.inr y := by
    intro R
    ext x
    constructor
    · rintro ⟨a | y, ⟨hp, hR⟩, rfl⟩
      · have ha : a ∈ G.U := (hU a).2 fun h => hp ((hseam _).2 ⟨a, rfl, h⟩)
        exact ⟨⟨G.σ a, (hr a ha).symm.trans hR⟩, G.inr_σ ha⟩
      · exact ⟨⟨y, hR⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨.inr y, ⟨fun h => by simpa using (hseam _).1 h, y.2⟩, rfl⟩
  have hlevel : ∀ (z : Y.Seam) (x : shell E), ‖(x : E)‖ = 1 →
      tubeHeight (.inl ⟨z, x⟩ : (Σ _ : Y.Seam, shell E) ⊕ V) = 0 := fun z x hx => by
    show (‖(x : E)‖ ^ 2 - 1) / 4 = 0
    rw [hx]
    norm_num
  refine hasType_descend Y s r (fun p q h ⟨n, hn⟩ => by rw [eq_of_proj_eq_of_tubeHeight hU h hn])
    (fun p q h _ => eq_of_proj_eq hr h) ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨z, x⟩, rfl, hx⟩ := (hseam p).1 hp
    rw [nhds_inl, Sigma.nhds_mk, eventually_map, eventually_map]
    exact Eventually.of_forall fun _ _ => rfl
  · rintro (⟨z, x⟩ | y) hp
    · have hx : ‖(x : E)‖ ≠ 1 := fun h => hp ((hseam _).2 ⟨_, rfl, h⟩)
      rw [nhds_inl, Sigma.nhds_mk, eventually_map, eventually_map]
      filter_upwards [continuous_subtype_val.continuousAt.eventually (turn_eventuallyEq hx).1]
        with y hy
      exact congrArg (fun b => Y.regionOf (inr (inr (z, b)))) hy
    · rw [nhds_inr, eventually_map]
      exact continuous_subtype_val.continuousAt.eventually (hreg.eventually_eq y)
  · intro z
    have h : ConnectedSpace (sphere (0 : E) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere hE 0 zero_le_one)
    let f : sphere (0 : E) 1 → shell E := fun x => ⟨x, by
      have hx := mem_sphere_zero_iff_norm.1 x.2
      show 2⁻¹ < ‖(x : E)‖ ∧ ‖(x : E)‖ < 2
      rw [hx]
      norm_num⟩
    have hf : Continuous fun x : sphere (0 : E) 1 => G.inl ⟨z, f x⟩ :=
      G.continuous_inl.comp ((continuous_sigmaMk (σ := fun _ : Y.Seam => shell E)).comp
        (continuous_subtype_val.subtype_mk _))
    refine (congrArg IsConnected (Subset.antisymm ?_ ?_)).mpr (isConnected_range hf)
    · rintro _ ⟨p, ⟨hp, rfl⟩, rfl⟩
      obtain ⟨⟨z, x⟩, rfl, hx⟩ := (hseam p).1 hp
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨.inl ⟨z, f x⟩, ⟨(hseam _).2 ⟨_, rfl, mem_sphere_zero_iff_norm.1 x.2⟩, rfl⟩, rfl⟩
  · intro R
    refine (congrArg IsConnected (hregion R)).mpr ?_
    obtain ⟨g, n, h, -⟩ := (hg R).2
    have := h.connectedSpace
    exact isConnected_range (G.continuous_inr.comp continuous_subtype_val)
  · intro p hp
    obtain ⟨⟨z, x⟩, rfl, hx⟩ := (hseam p).1 hp
    refine ⟨tubeHeight, hlevel z x hx, contMDiff_tubeHeight.mdifferentiable (by simp) _, rfl, ?_⟩
    rw [nhds_inl, Sigma.nhds_mk, eventually_map, eventually_map]
    refine Eventually.of_forall fun y _ => congrArg (fun b => Y.regionOf (inr (inr (z, b)))) ?_
    refine decide_eq_decide.2 ?_
    show _ ↔ 0 < (‖(y : E)‖ ^ 2 - 1) / 4
    have h := norm_nonneg (y : E)
    constructor <;> intro h1
    · nlinarith
    · by_contra h2
      nlinarith [not_lt.1 h2]
  · intro R
    obtain ⟨h0, g, n, h, he⟩ := hg R
    refine ⟨h0, g, n, h.of_homeomorph (((G.isOpenEmbedding_inr.isEmbedding.comp
      IsEmbedding.subtypeVal).toHomeomorph).trans (Homeomorph.setCongr (hregion R).symm)), he⟩

end tubes

/-- Oriented coordinates of the standard surface of genus `g`, defined on the whole plane. -/
theorem exists_disc_standard (g : ℕ) (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃ i : EuclideanSpace ℝ (Fin 2) → Surface.standard g, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ i ∧
      Function.Injective i ∧
      (Orientation.ofModel (𝓡 2) w).Preserves (Surface.standardOrientation g) i := by
  obtain ⟨x⟩ := Surface.nonempty_standard g
  obtain ⟨i, hi, hinj, -⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) x
  obtain ⟨w', hw'⟩ := Orientation.exists_ofModel_preserves (by simp) hi
    (Surface.standardOrientation g)
  rcases w'.eq_or_eq_neg w (Fintype.card_fin _) with rfl | rfl
  · exact ⟨i, hi, hinj, hw'⟩
  · let m : Surface.standard g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface.standard g :=
      { (Surface.standardMirror g).toEquiv with
        contMDiff_toFun := Surface.contMDiff_standardMirror g
        contMDiff_invFun := Surface.contMDiff_standardMirror_symm g }
    refine ⟨m ∘ i, fun v => (hi v).comp _ _ (m.isLocalDiffeomorph _), m.injective.comp hinj,
      fun v => Orientation.PreservesAt.comp (o' := -Surface.standardOrientation g) ?_
        (Orientation.preservesAt_neg_left_iff.1 ?_) (m.mdifferentiable (by simp) _)
        ((hi v).mdifferentiableAt (by simp))⟩
    · exact Orientation.preservesAt_neg_left_iff.2 (Surface.reverses_standardMirror g _)
    · rw [Orientation.neg_ofModel]
      exact hw' v

/-- The type of a disoriented surface without seams. -/
theorem hasType_of_isEmpty {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty} [IsEmpty Y.Seam]
    {d : Khovanov.DisorientedManifold I M} (hd : ∀ x, x ∉ d.seam) {reg : M → Y.Region}
    (hreg : IsLocallyConstant reg)
    (hg : ∀ R, Y.dots R = 0 ∧ ∃ g n : ℕ,
      Surface.IsOfType {y : M // reg y = R} g 0 n ∧ Y.euler R = 2 - 2 * g - n) : HasType d Y := by
  have h1 : IsEmpty d.seam := ⟨fun x => hd x x.2⟩
  have h2 : IsEmpty (ConnectedComponents d.seam) := ⟨fun c => by
    induction c using Quotient.inductionOn with
    | h x => exact h1.false x⟩
  let r' : (d.seamᶜ : Set M) → Y.Region := fun x => reg x
  let e : ∀ R, {y : M // reg y = R} ≃ₜ r' ⁻¹' {R} := fun R =>
    { toFun := fun y => ⟨⟨y, hd y⟩, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc : ∀ R, IsConnected (r' ⁻¹' {R}) := fun R => by
    obtain ⟨g, n, h, -⟩ := (hg R).2
    have := h.connectedSpace
    exact isConnected_iff_connectedSpace.2 ((e R).surjective.connectedSpace (e R).continuous)
  have hr : IsLocallyConstant r' := hreg.comp_continuous continuous_subtype_val
  refine ⟨Equiv.equivOfIsEmpty _ _, componentsEquiv r' hr hc, fun x => isEmptyElim x, fun R => ?_⟩
  obtain ⟨h0, g, n, h, he⟩ := hg R
  exact ⟨h0, g, n, h.of_homeomorph ((e R).trans (Homeomorph.setCongr (by
    ext x
    exact Eq.congr_left (componentsEquiv_mk r' hr hc x).symm))), he⟩

/-- A closed surface of genus `g` without finitely many disjoint closed discs has type `(g, 0, n)`,
`n` being the number of discs. -/
theorem isOfType_compl_discs {g : ℕ} {ι : Type} [Finite ι]
    (D : ι → EuclideanSpace ℝ (Fin 2) → Surface.standard g) (hD : ∀ j, IsOpenEmbedding (D j))
    (hdis : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) :
    Surface.IsOfType ↥(⋃ j, D j '' closedBall 0 1)ᶜ g 0 (Nat.card ι) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_compl_closedDiscs D ∅ hD hdis finite_empty fun _ =>
    disjoint_empty _
  have h0 : ∀ j, D j 0 ∈ D j '' closedBall 0 1 := fun j =>
    mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  have hinj : Function.Injective fun j => D j 0 := fun i j (hij : D i 0 = D j 0) => by
    by_contra hne
    exact (hdis hne).le_bot ⟨h0 i, hij ▸ h0 j⟩
  refine ⟨fun j => Fin.elim0 j, Finset.univ.image fun j => D j 0, fun j => Fin.elim0 j,
    fun i => Fin.elim0 i, fun j => Fin.elim0 j, ?_, ⟨(Homeomorph.setCongr (by simp)).trans
      (e.trans (Homeomorph.setCongr (by simp)))⟩⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Translations, as diffeomorphisms of the plane. -/
def translation (c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) where
  toEquiv := Equiv.addLeft c
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

theorem preserves_translation (c : EuclideanSpace ℝ (Fin 2))
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (Orientation.ofModel (𝓡 2) w).Preserves (Orientation.ofModel (𝓡 2) w) (translation c) := by
  rw [Orientation.preserves_iff]
  intro x
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), fun v => ?_,
    Orientation.map_refl_apply (V := EuclideanSpace ℝ (Fin 2)) w⟩
  exact (DFunLike.congr_fun ((hasFDerivAt_id x).const_add c).hasMFDerivAt.mfderiv v).symm

/-- **Every type of closed disoriented surfaces is that of a smooth one.** -/
theorem exists_hasType
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (hY : ∀ R, Y.dots R = 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : IsManifold (𝓡 2) ∞ M), T2Space M ∧ CompactSpace M ∧
        ∃ d : Khovanov.DisorientedManifold (𝓡 2) M, HasType d Y := by
  choose g hg using Y.exists_genus
  have hcpt : ∀ n, CompactSpace (Surface.standard n) := fun n =>
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard n)
  let w := (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  choose i hi hinj ho using fun R => exists_disc_standard (g R) w
  -- the disjoint union of the closed surfaces
  let N := Σ R : Y.Region, Surface.standard (g R)
  have hN : ∀ n : ℕ∞, IsManifold (𝓡 2) n N := fun n =>
    have := fun R : Y.Region => IsManifold.of_le (I := 𝓡 2) (M := Surface.standard (g R))
      (show (n : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
    isManifold_sigmaChartedSpace (fun R : Y.Region => Surface.standard (g R)) (𝓡 2)
  have hN1 : IsManifold (𝓡 2) 1 N := hN 1
  have hN2 : IsManifold (𝓡 2) ∞ N := hN ⊤
  let o : Manifold.Orientation (𝓡 2) N :=
    sigmaOrientation fun R : Y.Region => Surface.standardOrientation (g R)
  have hreg : IsLocallyConstant (Sigma.fst : N → Y.Region) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨R, x⟩
    rw [Sigma.nhds_mk, eventually_map]
    exact Eventually.of_forall fun _ => rfl
  -- two discs for every seam, in the regions at its sides
  let R' : Y.Seam × Bool → Y.Region := fun k => Y.regionOf (inr (inr k))
  obtain ⟨m, ⟨num⟩⟩ := Finite.exists_equiv_fin (Y.Seam × Bool)
  let c : Y.Seam × Bool → EuclideanSpace ℝ (Fin 2) := fun k =>
    EuclideanSpace.single 0 (5 * (num k : ℕ))
  have hc : ∀ {k l x y}, ‖x‖ < 2 → ‖y‖ < 2 → c k + x = c l + y → k = l ∧ x = y := by
    intro k l x y hx hy h
    have h1 : 5 * ((num k : ℕ) : ℝ) + x 0 = 5 * ((num l : ℕ) : ℝ) + y 0 := by
      simpa [c] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h2 := abs_lt.1 ((PiLp.norm_apply_le x 0).trans_lt hx)
    have h3 := abs_lt.1 ((PiLp.norm_apply_le y 0).trans_lt hy)
    have h4 : ((num k : ℕ) : ℝ) < (num l : ℕ) + 1 := by linarith
    have h5 : ((num l : ℕ) : ℝ) < (num k : ℕ) + 1 := by linarith
    have h6 : (num k : ℕ) < (num l : ℕ) + 1 := by exact_mod_cast h4
    have h7 : (num l : ℕ) < (num k : ℕ) + 1 := by exact_mod_cast h5
    obtain rfl : k = l := num.injective (Fin.ext (by omega))
    exact ⟨rfl, add_left_cancel h⟩
  let D : Y.Seam × Bool → EuclideanSpace ℝ (Fin 2) → N := fun k x => ⟨R' k, i (R' k) (c k + x)⟩
  have hmk : ∀ {R S : Y.Region} {x y}, (⟨R, i R x⟩ : N) = ⟨S, i S y⟩ → x = y := by
    intro R S x y h
    obtain rfl : R = S := congrArg Sigma.fst h
    exact hinj R (eq_of_heq (Sigma.mk.inj h).2)
  have hDi : InjOn (fun p : (Y.Seam × Bool) × EuclideanSpace ℝ (Fin 2) => D p.1 p.2)
      (univ ×ˢ ball 0 2) := by
    rintro ⟨k, x⟩ ⟨-, hx⟩ ⟨l, y⟩ ⟨-, hy⟩ h
    obtain ⟨h1, h2⟩ := hc (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hy) (hmk h)
    exact Prod.ext h1 h2
  have hmkd := fun R : Y.Region =>
    isLocalDiffeomorph_sigmaMk (fun R : Y.Region => Surface.standard (g R)) (𝓡 2) (n := ∞) R
  have hDd : ∀ k, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (D k) := fun k x =>
    (((translation (c k)).isLocalDiffeomorph x).comp _ _ (hi (R' k) _)).comp _ _ (hmkd _ _)
  have hDo : ∀ k, (Orientation.ofModel (𝓡 2) w).Preserves o (D k) := fun k x =>
    have h1 := (translation (c k)).mdifferentiable (by simp) x
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) (i (R' k)) (translation (c k) x) :=
      (hi (R' k) _).mdifferentiableAt (by simp)
    Orientation.PreservesAt.comp (f := i (R' k) ∘ translation (c k))
      (preserves_sigmaMk (fun R : Y.Region => Surface.standardOrientation (g R)) (R' k) _)
      (Orientation.PreservesAt.comp (ho _ _) (preserves_translation (c k) w x) h2 h1)
      ((hmkd _ _).mdifferentiableAt (by simp)) (h2.comp x h1)
  have hDc : ∀ k, Continuous (D k) := fun k => (hDd k).contMDiff.continuous
  -- the regions
  have htype : ∀ R, Y.dots R = 0 ∧ ∃ g n : ℕ,
      Surface.IsOfType {y : outside D hDc // (y : N).1 = R} g 0 n ∧ Y.euler R = 2 - 2 * g - n := by
    intro R
    let ι := {k : Y.Seam × Bool // R' k = R}
    let F : ι → EuclideanSpace ℝ (Fin 2) → Surface.standard (g R) := fun j x => i R (c j + x)
    have hF : ∀ j, IsOpenEmbedding (F j) := fun j =>
      (IsOpenEmbedding.of_continuous_injective_isOpenMap (hi R).contMDiff.continuous (hinj R)
        (hi R).isLocalHomeomorph.isOpenMap).comp (Homeomorph.addLeft (c j)).isOpenEmbedding
    have hFdis : Pairwise fun a b => Disjoint (F a '' closedBall 0 1) (F b '' closedBall 0 1) := by
      refine fun a b hab => disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      refine hab (Subtype.ext (hc ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two)
        ((mem_closedBall_zero_iff.1 hy).trans_lt one_lt_two) (hinj R hxy).symm).1)
    refine ⟨hY R, g R, Nat.card ι, (isOfType_compl_discs F hF hFdis).of_homeomorph ?_, ?_⟩
    · have h1 : IsEmbedding fun x : ↥(⋃ j, F j '' closedBall 0 1)ᶜ => (⟨R, x⟩ : N) :=
        IsEmbedding.sigmaMk.comp IsEmbedding.subtypeVal
      have h2 : IsEmbedding fun y : {y : outside D hDc // (y : N).1 = R} => (y : N) :=
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      refine h1.toHomeomorph.trans ((Homeomorph.setCongr (Subset.antisymm ?_ ?_)).trans
        h2.toHomeomorph.symm)
      · rintro _ ⟨x, rfl⟩
        refine ⟨⟨⟨⟨R, x⟩, fun h => x.2 ?_⟩, rfl⟩, rfl⟩
        obtain ⟨k, y, hy, hxy⟩ := mem_iUnion.1 h
        obtain rfl : R' k = R := congrArg Sigma.fst hxy
        exact mem_iUnion.2 ⟨⟨k, rfl⟩, y, hy, eq_of_heq (Sigma.mk.inj hxy).2⟩
      · rintro _ ⟨⟨⟨⟨S, x⟩, hx⟩, hS⟩, rfl⟩
        obtain rfl : S = R := hS
        refine ⟨⟨x, fun h => hx ?_⟩, rfl⟩
        obtain ⟨⟨k, hk⟩, y, hy, hxy⟩ := mem_iUnion.1 h
        refine mem_iUnion.2 ⟨k, y, hy, ?_⟩
        rw [← hxy]
        show (⟨R' k, i (R' k) (c k + y)⟩ : N) = ⟨S, i S (c k + y)⟩
        rw [hk]
    · rw [hg R, DisorientedSurface.natCard_boundaryCurve_of_isEmpty]
      refine congrArg (fun n : ℕ => 2 - 2 * (g R : ℤ) - n) (Nat.card_congr ?_)
      exact
        { toFun := fun p => match p with
            | ⟨inl c, _⟩ => c.elim
            | ⟨inr (inl c), _⟩ => c.elim
            | ⟨inr (inr k), h⟩ => ⟨k, h⟩
          invFun := fun k => ⟨inr (inr k.1), k.2⟩
          left_inv := by
            rintro ⟨c | c | k, h⟩
            · exact c.elim
            · exact c.elim
            · rfl
          right_inv := fun _ => rfl }
  rcases isEmpty_or_nonempty Y.Seam with hZ | hZ
  · have h0 : ∀ n : ℤ, (1 / 2 : ℝ) ≠ n := fun n hn => by
      have h1 : (1 : ℝ) = 2 * n := by linarith
      have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
      omega
    refine ⟨N, inferInstance, inferInstance, hN2, inferInstance, inferInstance,
      stripes o (fun _ => 1 / 2) contMDiff_const fun _ n hn => absurd hn (h0 n),
      hasType_of_isEmpty (fun _ ⟨n, hn⟩ => h0 n hn) hreg fun R => ?_⟩
    obtain ⟨hR, g, n, h, he⟩ := htype R
    have h2 : ∀ y, y ∈ outside D hDc := fun y hy => by
      obtain ⟨k, -⟩ := mem_iUnion.1 hy
      exact hZ.false k.1
    exact ⟨hR, g, n, h.of_homeomorph
      { toFun := fun y => ⟨y.1, y.2⟩
        invFun := fun y => ⟨⟨y, h2 y⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, he⟩
  · obtain ⟨G, hU, hσ, hG, hT2, hcompact⟩ := exists_tubes D hDd hDi
    have := OpenGluing.isManifold hG
    exact ⟨G.Space, inferInstance, inferInstance, this, hT2, hcompact, tubes hU hσ hG hDd hDo,
      hasType_tubes (by rw [← Module.finrank_eq_rank]; simp) hU hσ hG hDd hDo hreg
        (fun _ _ => rfl) htype⟩

end ClarkMorrisonWalker.SmoothSurface
