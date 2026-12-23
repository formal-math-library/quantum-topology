import Canon.AlgebraicTopology.Spectrum.Equivariant.StrongLevelFibration
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyFiberLoops
import Canon.Models.WirthmullerSpectra
import Canon.Lemmas.OrthogonalSpectrum.Const

/-!
Tests for `OrthogonalGSpectrum.strongLevelFibrations`: the morphism to the one-point spectrum, the
projection of the homotopy fiber (the path fibration of the sphere spectrum among them), closure
under composition, the inclusion of the base point of the sphere spectrum (not a strong level
fibration), the fixed points of the sphere under the defining representation of `O(1)`, of the
real line under multiplication by the units and of the real line under the determinant.
-/

noncomputable section

namespace OrthogonalGSpectrum.StrongLevelFibrationExample

open CategoryTheory OnePoint Topology Filter

/-- The one-point orthogonal spectrum `∗`: every level is a point. -/
def pointSpectrum : OrthogonalSpectrum.{0} where
  X _ := PUnit.{1}
  base _ := PUnit.unit
  act _ _ x := x
  σ _ _ _ _ _ _ := PUnit.unit
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ _ _ _ := continuous_const
  σ_base _ _ _ _ _ := rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl

open unitInterval

/-- The one-point orthogonal `G`-spectrum `∗` (trivial action). -/
def pointG (G : Type) [Group G] [TopologicalSpace G] : OrthogonalGSpectrum.{0} G :=
  (OrthogonalSpectrum.trivialAction G).obj pointSpectrum

/-- The morphism `X → ∗` of orthogonal `G`-spectra. -/
def toPointG {G : Type} [Group G] [TopologicalSpace G] (X : OrthogonalGSpectrum.{0} G) :
    X ⟶ pointG G :=
  ObjectProperty.homMk
    { hom := ⟨fun _ _ => PUnit.unit, fun _ => continuous_const, fun _ => rfl,
        fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
      comm := fun _ => rfl }

/-- The inclusion `∗ → Y` of the base point of an orthogonal spectrum. -/
def fromPoint (Y : OrthogonalSpectrum.{0}) : pointSpectrum ⟶ Y where
  f k _ := Y.base k
  continuous_f _ := continuous_const
  f_base _ := rfl
  f_act k A _ := (Y.act_base k A).symm
  f_σ n p k h _ v := (Y.σ_base n p k h v).symm

/-- The sphere spectrum with the trivial action of `G`; its level `1` is `(ℝ¹)⁺`, based at `∞`. -/
abbrev sphereG (G : Type) [Group G] [TopologicalSpace G] : OrthogonalGSpectrum.{0} G :=
  (OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum

/-- A path in `(ℝ¹)⁺` from `∞` (at time `0`) to the point `1` (at time `1`): `t ↦ 1/t`. -/
def pathFromInfty (t : I) : OnePoint (Fin 1 → ℝ) :=
  if (t : ℝ) = 0 then ∞ else ((fun _ => (t : ℝ)⁻¹ : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))

/-- `t ↦ 1/t`, `0 ↦ ∞` is continuous on `[0,1]` into `(ℝ¹)⁺`. -/
theorem continuous_pathFromInfty : Continuous pathFromInfty := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : (t : ℝ) = 0
  · have hγ : pathFromInfty t = ∞ := if_pos ht
    rw [ContinuousAt, hγ, (nhds_basis_opens (∞ : OnePoint (Fin 1 → ℝ))).tendsto_right_iff]
    rintro s ⟨hsi, hso⟩
    obtain ⟨-, hcpt⟩ := (isOpen_iff_of_mem hsi).1 hso
    obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
    have hpos : (0 : ℝ) < (max R 0 + 1)⁻¹ := inv_pos.2 (by positivity)
    have hev : ∀ᶠ u : I in 𝓝 t, (u : ℝ) < (max R 0 + 1)⁻¹ :=
      (continuous_subtype_val.tendsto t).eventually (Iio_mem_nhds (ht ▸ hpos))
    filter_upwards [hev] with u hu
    by_cases hu0 : (u : ℝ) = 0
    · simp only [pathFromInfty, if_pos hu0]
      exact hsi
    · simp only [pathFromInfty, if_neg hu0]
      by_contra hns
      have hmem := hR (show (fun _ => (u : ℝ)⁻¹ : Fin 1 → ℝ) ∈ ((↑) : _ → OnePoint _) ⁻¹' sᶜ
        from hns)
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_const, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (lt_of_le_of_ne u.2.1 (Ne.symm hu0)))] at hmem
      have h1 : (max R 0 + 1) < (u : ℝ)⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) (lt_of_le_of_ne u.2.1 (Ne.symm hu0))]
        exact hu
      linarith [le_max_left R 0]
  · have hev : ∀ᶠ u : I in 𝓝 t, (u : ℝ) ≠ 0 :=
      (continuous_subtype_val.tendsto t).eventually (isOpen_ne.mem_nhds ht)
    have heq : (fun u : I => ((fun _ => (u : ℝ)⁻¹ : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))
        =ᶠ[𝓝 t] pathFromInfty := by
      filter_upwards [hev] with u hu
      simp only [pathFromInfty, if_neg hu]
    refine ContinuousAt.congr ?_ heq
    refine continuous_coe.continuousAt.comp ?_
    exact continuousAt_pi.2 fun _ =>
      (continuous_subtype_val.continuousAt).inv₀ ht

/-- A loop in `(ℝ¹)⁺` at `∞` through the point `1`: `s ↦ 1/(4s(1-s))`, `0, 1 ↦ ∞`. -/
def loopAtInfty : C(I, OnePoint (Fin 1 → ℝ)) :=
  ⟨fun s => pathFromInfty (Set.projIcc 0 1 zero_le_one (4 * (s : ℝ) * (1 - s))),
    continuous_pathFromInfty.comp (continuous_projIcc.comp
      ((continuous_const.mul continuous_subtype_val).mul
        (continuous_const.sub continuous_subtype_val)))⟩

end OrthogonalGSpectrum.StrongLevelFibrationExample

namespace OrthogonalGSpectrum.StrongLevelFibrationsSanity

open CategoryTheory OnePoint Topology
open OrthogonalGSpectrum.StrongLevelFibrationExample

variable {G : Type} [Group G] [TopologicalSpace G]

section

open unitInterval

/-- The identity of an orthogonal `G`-spectrum is a strong level fibration. -/
theorem strongLevelFibrations_id (X : OrthogonalGSpectrum.{0} G) :
    strongLevelFibrations (𝟙 X) := fun _ _ _ _ _ _ _ K hK =>
  ⟨K, fun p => (hK p).trans (Subtype.ext rfl), fun _ => Subtype.ext rfl⟩

/-- The strong level fibrations contain the identities and are closed under composition. -/
theorem strongLevelFibrations_isMultiplicative :
    (strongLevelFibrations : MorphismProperty (OrthogonalGSpectrum.{0} G)).IsMultiplicative where
  id_mem X := strongLevelFibrations_id X
  comp_mem f g hf hg := by
    intro H hH n ρ hρ k c K hK
    have hc : Continuous fun p => fixedPointsMap f H ρ (c p) :=
      ((f.hom.hom.continuous_f n).comp (continuous_subtype_val.comp c.continuous)).subtype_mk _
    obtain ⟨L₁, hL₁0, hL₁⟩ := hg H hH n ρ hρ k ⟨_, hc⟩ K fun p => (hK p).trans (Subtype.ext rfl)
    obtain ⟨L, hL0, hL⟩ := hf H hH n ρ hρ k c L₁ hL₁0
    refine ⟨L, hL0, fun q => (hL₁ q).trans ?_⟩
    rw [hL q]
    rfl

/-- For every orthogonal `G`-spectrum `X` the morphism from `X` to the one-point spectrum is a
strong level fibration: a homotopy into a point lifts as the constant homotopy. -/
theorem strongLevelFibrations_toPointG (X : OrthogonalGSpectrum.{0} G) :
    strongLevelFibrations (toPointG X) := fun _ _ _ _ _ _ c _ _ =>
  ⟨c.comp ContinuousMap.fst, fun _ => rfl, fun _ => Subtype.ext rfl⟩

/-- The morphism from the sphere spectrum to the one-point spectrum is a strong level fibration
between spectra that differ: the level `1` of the sphere spectrum has two distinct points. -/
theorem strongLevelFibrations_sphere_toPoint :
    strongLevelFibrations (toPointG (sphereG Unit)) ∧
      (∃ x y : (sphereG Unit).obj.V.X 1, x ≠ y) ∧ ∀ x y : (pointG Unit).obj.V.X 1, x = y :=
  ⟨strongLevelFibrations_toPointG _,
    ⟨∞, ((fun _ => 1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)), (OnePoint.coe_ne_infty _).symm⟩,
    fun _ _ => rfl⟩

/-- The inclusion of the base point of the sphere spectrum is not a strong level fibration: at the
whole group the path `t ↦ 1/t` in the level `1` starts at the base point and has no lift to a
point. -/
theorem not_strongLevelFibrations_fromPoint :
    ¬ strongLevelFibrations
      ((OrthogonalSpectrum.trivialAction Unit).map
        (fromPoint WirthmullerSanity.sphereSpectrum)) := by
  intro h
  obtain ⟨L, -, hL⟩ := h ⊤ (by rw [Subgroup.coe_top]; exact isClosed_univ) 1 1
    continuous_const 0 ⟨fun _ => ⟨PUnit.unit, fun _ => rfl⟩, continuous_const⟩
    ⟨fun q => ⟨pathFromInfty q.2, fun _ => WirthmullerSanity.sphereSpectrum.act_one 1 _⟩,
      (continuous_pathFromInfty.comp continuous_snd).subtype_mk _⟩
    (fun _ => Subtype.ext (if_pos rfl))
  have h1 : pathFromInfty 1 = ∞ := congrArg Subtype.val (hL (fun i => i.elim0, 1))
  have h2 : pathFromInfty 1 = ((fun _ => ((1 : I) : ℝ)⁻¹ : Fin 1 → ℝ) :
      OnePoint (Fin 1 → ℝ)) := if_neg (by norm_num)
  exact OnePoint.coe_ne_infty _ (h2.symm.trans h1)

/-- For every morphism `f : X → Y` of orthogonal `G`-spectra the projection `p : F(f) → X`,
`(λ, x) ↦ x`, of the homotopy fiber is a strong level fibration. A homotopy `K` in `X(V)^H` with initial lift `(λ, x)` lifts to `(λ_t, K(t))`, where
`λ_t` runs along `λ` and then along `f ∘ K` on `[0, t]`, reparametrised to `[0,1]`; the lift stays
in the `H`-fixed points because `λ` is fixed pointwise and `f` is equivariant. -/
theorem strongLevelFibrations_homotopyFiberProj {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    strongLevelFibrations (homotopyFiberProj f) := by
  intro H _ n ρ _ k c K hK₀
  have hK : ∀ p, (K (p, 0)).1 = (homotopyFiberProj f).hom.hom.f n (c p).1 := fun p =>
    congrArg Subtype.val (hK₀ p)
  let fn : X.obj.V.X n → Y.obj.V.X n := f.hom.hom.f n
  let pj : ℝ → I := Set.projIcc 0 1 zero_le_one
  let r : ((I^(Fin k)) × I) × I → ℝ := fun z => (z.2 : ℝ) * (1 + (z.1.2 : ℝ))
  let b1 : ((I^(Fin k)) × I) × I → Y.obj.V.X n := fun z => (c z.1.1).1.1.1 (pj (r z))
  let b2 : ((I^(Fin k)) × I) × I → Y.obj.V.X n := fun z => fn (K (z.1.1, pj (r z - 1))).1
  let μ : ((I^(Fin k)) × I) × I → Y.obj.V.X n := fun z => if r z ≤ 1 then b1 z else b2 z
  have hr : Continuous r :=
    (continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.add (continuous_subtype_val.comp continuous_fst.snd))
  have hpj : Continuous pj := continuous_projIcc
  have hpj1 : pj 1 = 1 := by
    simp only [pj, Set.projIcc_right]
    rfl
  have hpj0 : pj 0 = 0 := by
    simp only [pj, Set.projIcc_left]
    rfl
  have hagree : ∀ z, r z = 1 → b1 z = b2 z := by
    intro z hz
    simp only [b1, b2, hz, sub_self, hpj1, hpj0]
    rw [(c z.1.1).1.2.2]
    exact congrArg fn (hK z.1.1).symm
  have hμ : Continuous μ := by
    refine Continuous.if_le ?_ ?_ hr continuous_const hagree
    · exact continuous_eval.comp
        (((continuous_fst.comp (continuous_subtype_val.comp
          ((@continuous_subtype_val _ ((homotopyFiberSpectrum f).obj.V.top n) _).comp
          c.continuous))).comp continuous_fst.fst).prodMk
          (hpj.comp hr))
    · exact (f.hom.hom.continuous_f n).comp (continuous_subtype_val.comp (K.continuous.comp
        (continuous_fst.fst.prodMk (hpj.comp (hr.sub continuous_const)))))
  have hμ2 : ∀ z, 1 ≤ r z → μ z = b2 z := by
    intro z hz
    by_cases h : r z ≤ 1
    · simp only [μ, if_pos h]
      exact hagree z (le_antisymm h hz)
    · simp only [μ, if_neg h]
  let M : C(((I^(Fin k)) × I) × I, Y.obj.V.X n) := ⟨μ, hμ⟩
  have hM0 : ∀ q, M.curry q 0 = Y.obj.V.base n := by
    intro q
    have h0 : r (q, 0) ≤ 1 := by simp [r]
    change μ (q, 0) = _
    simp only [μ, if_pos h0, b1]
    have : r (q, 0) = 0 := by simp [r]
    rw [this, hpj0]
    exact (c q.1).1.2.1
  have hM1 : ∀ q, M.curry q 1 = fn (K q).1 := by
    intro q
    have h1 : 1 ≤ r (q, 1) := by
      simp only [r, Set.Icc.coe_one, one_mul, le_add_iff_nonneg_right]
      exact q.2.2.1
    change μ (q, 1) = _
    rw [hμ2 _ h1]
    simp only [b2, r, Set.Icc.coe_one, one_mul, add_sub_cancel_left]
    rw [show pj (q.2 : ℝ) = q.2 from Set.projIcc_val zero_le_one q.2]
  have hfix : ∀ q, ∀ h : H,
      (homotopyFiberSpectrum f).obj.V.act n (ρ h)
        (((homotopyFiberSpectrum f).obj.ρ h).f n ⟨(M.curry q, (K q).1), hM0 q, hM1 q⟩) =
        ⟨(M.curry q, (K q).1), hM0 q, hM1 q⟩ := by
    intro q h
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) ((K q).2 h))
    change Y.obj.V.act n (ρ h) ((Y.obj.ρ h).f n (μ (q, s))) = μ (q, s)
    by_cases hs : r (q, s) ≤ 1
    · simp only [μ, if_pos hs, b1]
      exact congrArg (fun z : (homotopyFiberSpectrum f).obj.V.X n => z.1.1 (pj (r (q, s))))
        ((c q.1).2 h)
    · simp only [μ, if_neg hs, b2]
      have hc' : Y.obj.V.act n (ρ h) ((Y.obj.ρ h).f n (fn (K (q.1, pj (r (q, s) - 1))).1)) =
          fn (X.obj.V.act n (ρ h) ((X.obj.ρ h).f n (K (q.1, pj (r (q, s) - 1))).1)) := by
        refine Eq.trans ?_ (f.hom.hom.f_act n (ρ h) _).symm
        congr 1
        have hc2 := congrArg (fun ψ : X.obj.V ⟶ Y.obj.V =>
          ψ.f n (K (q.1, pj (r (q, s) - 1))).1) (f.hom.comm h)
        exact hc2.symm
      rw [hc']
      exact congrArg fn ((K (q.1, pj (r (q, s) - 1))).2 h)
  refine ⟨⟨fun q => ⟨⟨(M.curry q, (K q).1), hM0 q, hM1 q⟩, hfix q⟩, ?_⟩, fun p => ?_,
    fun _ => Subtype.ext rfl⟩
  · exact ((M.curry.continuous.prodMk (continuous_subtype_val.comp K.continuous)).subtype_mk
      _).subtype_mk _
  · refine Subtype.ext (Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) (hK p)))
    change μ ((p, 0), s) = (c p).1.1.1 s
    have hs : r ((p, 0), s) ≤ 1 := by simpa [r] using s.2.2
    simp only [μ, if_pos hs, b1]
    have : r ((p, 0), s) = s := by simp [r]
    rw [this, show pj (s : ℝ) = s from Set.projIcc_val zero_le_one s]

/-- The path fibration of the sphere spectrum (trivial `Unit`-action): `p : F(id) → 𝕊`,
`(λ, x) ↦ x = λ(1)`, is a strong level fibration, and it is not injective, hence not an
isomorphism: at level `1` the constant path at `∞` and the loop `s ↦ 1/(4s(1-s))` at `∞` are two
distinct points over `∞`. -/
theorem strongLevelFibrations_pathFibration_sphere :
    strongLevelFibrations (homotopyFiberProj (𝟙 (sphereG Unit))) ∧
      ∃ a b : (homotopyFiberSpectrum (𝟙 (sphereG Unit))).obj.V.X 1, a ≠ b ∧
        (homotopyFiberProj (𝟙 (sphereG Unit))).hom.hom.f 1 a =
          (homotopyFiberProj (𝟙 (sphereG Unit))).hom.hom.f 1 b := by
  have hl0 : loopAtInfty 0 = ∞ := by
    simp [loopAtInfty, pathFromInfty]
  have hl1 : loopAtInfty 1 = ∞ := by
    simp [loopAtInfty, pathFromInfty]
  refine ⟨strongLevelFibrations_homotopyFiberProj _,
    ⟨(ContinuousMap.const I ∞, ∞), rfl, rfl⟩, ⟨(loopAtInfty, ∞), hl0, hl1⟩, ?_, rfl⟩
  intro h
  have hh := congrArg (fun z : (homotopyFiberSpectrum (𝟙 (sphereG Unit))).obj.V.X 1 =>
    z.1.1 ⟨1 / 2, by norm_num, by norm_num⟩) h
  have hmid : (Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (1 / 2) * (1 - 1 / 2)) : ℝ) = 1 := by
    norm_num
  change (∞ : OnePoint (Fin 1 → ℝ)) =
    pathFromInfty (Set.projIcc 0 1 zero_le_one (4 * (1 / 2) * (1 - 1 / 2))) at hh
  rw [pathFromInfty, hmid, if_neg one_ne_zero] at hh
  exact OnePoint.coe_ne_infty _ hh.symm

/-- At the trivial subgroup the fixed points are the whole level: every level of a strong level
fibration has the homotopy lifting property for the cubes. -/
theorem exists_lift_of_strongLevelFibrations [T1Space G] {X Y : OrthogonalGSpectrum.{0} G}
    {f : X ⟶ Y} (hf : strongLevelFibrations f) (n k : ℕ) (c : C(I^(Fin k), X.obj.V.X n))
    (K : C((I^(Fin k)) × I, Y.obj.V.X n)) (hK : ∀ p, K (p, 0) = f.hom.hom.f n (c p)) :
    ∃ L : C((I^(Fin k)) × I, X.obj.V.X n),
      (∀ p, L (p, 0) = c p) ∧ ∀ q, K q = f.hom.hom.f n (L q) := by
  have fix : ∀ (Z : OrthogonalGSpectrum.{0} G) (z : Z.obj.V.X n),
      z ∈ Z.fixedPoints ⊥ (1 : (⊥ : Subgroup G) →* Matrix.orthogonalGroup (Fin n) ℝ) := by
    intro Z z h
    have h1 : (h : G) = 1 := Subgroup.mem_bot.1 h.2
    rw [h1, map_one, MonoidHom.one_apply]
    exact Z.obj.V.act_one n z
  obtain ⟨L, hL0, hL⟩ := hf ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton) n 1
    continuous_const k ⟨fun p => ⟨c p, fix X _⟩, c.continuous.subtype_mk _⟩
    ⟨fun q => ⟨K q, fix Y _⟩, K.continuous.subtype_mk _⟩ fun p => Subtype.ext (hK p)
  exact ⟨⟨fun q => (L q).1, continuous_subtype_val.comp L.continuous⟩,
    fun p => congrArg Subtype.val (hL0 p), fun q => congrArg Subtype.val (hL q)⟩

end

/-- Under the trivial representation of a subgroup, every point of a level of a spectrum with the
trivial action of `G` is fixed. -/
theorem fixedPoints_trivialAction_one (S : OrthogonalSpectrum.{0}) (H : Subgroup G) (n : ℕ) :
    ((OrthogonalSpectrum.trivialAction G).obj S).fixedPoints H
      (1 : H →* Matrix.orthogonalGroup (Fin n) ℝ) = Set.univ :=
  Set.eq_univ_of_forall fun x _ => S.act_one n x

/-- Multiplication by a unit `u` of `ℝ` on every level of the constant spectrum at the real line
based at `0`. -/
def scaleEnd (u : ℝˣ) : End (OrthogonalSpectrum.const ℝ 0) where
  f := fun _ (x : ℝ) => ((u : ℝ) * x : ℝ)
  continuous_f _ := continuous_const_mul (u : ℝ)
  f_base _ := mul_zero (u : ℝ)
  f_act _ _ _ := rfl
  f_σ n m k h (x : ℝ) v := by
    change (u : ℝ) * (if m = 0 then v.elim (0 : ℝ) fun _ => x else 0) =
      if m = 0 then v.elim (0 : ℝ) fun _ => (u : ℝ) * x else 0
    split_ifs
    · induction v using OnePoint.rec with
      | infty => exact mul_zero _
      | coe w => rfl
    · exact mul_zero _

/-- The constant spectrum at the real line based at `0`, with the group of units of `ℝ` acting on
every level by multiplication. -/
def scaleG : OrthogonalGSpectrum.{0} ℝˣ :=
  ⟨⟨OrthogonalSpectrum.const ℝ 0,
      { toFun := scaleEnd
        map_one' := by
          change scaleEnd 1 = 𝟙 _
          unfold scaleEnd
          congr 1
          funext n x
          exact one_mul (x : ℝ)
        map_mul' := fun u v => by
          change scaleEnd (u * v) = scaleEnd v ≫ scaleEnd u
          unfold scaleEnd
          congr 1
          funext n x
          exact mul_assoc (u : ℝ) (v : ℝ) (x : ℝ) }⟩,
    fun _ => by
      change Continuous fun p : ℝˣ × ℝ => (p.1 : ℝ) * p.2
      exact (Units.continuous_val.comp continuous_fst).mul continuous_snd⟩

/-- The fixed points of the whole group of units of `ℝ` on a level of `scaleG` are the point `0`,
whatever the representation: the orthogonal groups act trivially on the levels. -/
theorem fixedPoints_scaleG_top (n : ℕ)
    (ρ : (⊤ : Subgroup ℝˣ) →* Matrix.orthogonalGroup (Fin n) ℝ) :
    scaleG.fixedPoints ⊤ ρ = ({0} : Set ℝ) := by
  refine Set.ext fun (x : ℝ) => ⟨fun hx => ?_, fun hx h => ?_⟩
  · have h2 : (2 : ℝ) * x = x := hx ⟨Units.mk0 2 two_ne_zero, Subgroup.mem_top _⟩
    have h0 : x = 0 := by linarith
    exact h0
  · have h0 : x = 0 := hx
    rw [h0]
    exact mul_zero ((h : ℝˣ) : ℝ)

/-- The fixed points of the trivial subgroup on a level of `scaleG` are the whole level. -/
theorem fixedPoints_scaleG_bot (n : ℕ)
    (ρ : (⊥ : Subgroup ℝˣ) →* Matrix.orthogonalGroup (Fin n) ℝ) :
    scaleG.fixedPoints ⊥ ρ = (Set.univ : Set ℝ) := by
  refine Set.eq_univ_of_forall fun (x : ℝ) h => ?_
  have h1 : (h : ℝˣ) = 1 := Subgroup.mem_bot.1 h.2
  change ((h : ℝˣ) : ℝ) * x = x
  rw [h1, Units.val_one, one_mul]

/-- The identity of `scaleG` is a strong level fibration, and the fixed points between which it
induces maps are computed: for the whole group of units they are the one point `0`, whatever the
representation. -/
theorem strongLevelFibrations_id_scaleG :
    strongLevelFibrations (𝟙 scaleG) ∧
      ∀ (n : ℕ) (ρ : (⊤ : Subgroup ℝˣ) →* Matrix.orthogonalGroup (Fin n) ℝ),
        scaleG.fixedPoints ⊤ ρ = ({0} : Set ℝ) :=
  ⟨strongLevelFibrations_id _, fixedPoints_scaleG_top⟩

/-- The orthogonal spectrum whose every level is the real line based at `0`, on which an
orthogonal matrix acts by multiplication by its determinant: the structure map sends `x ∧ v` to
`x` for the point `v` of `S⁰` other than `∞`, and to `0` in positive sphere dimension. -/
def detSpectrum : OrthogonalSpectrum.{0} where
  X _ := ℝ
  base _ := (0 : ℝ)
  act := fun n A (x : ℝ) => ((A : Matrix (Fin n) (Fin n) ℝ).det * x : ℝ)
  σ := fun _ m _ _ (x : ℝ) v => if m = 0 then v.elim (0 : ℝ) fun _ => x else (0 : ℝ)
  act_one n (x : ℝ) := by
    change (1 : Matrix (Fin n) (Fin n) ℝ).det * x = x
    rw [Matrix.det_one, one_mul]
  act_mul n A B (x : ℝ) := by
    change ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)).det * x =
      (A : Matrix (Fin n) (Fin n) ℝ).det * ((B : Matrix (Fin n) (Fin n) ℝ).det * x)
    rw [Matrix.det_mul, mul_assoc]
  act_base n A := mul_zero (A : Matrix (Fin n) (Fin n) ℝ).det
  continuous_act _ :=
    ((continuous_subtype_val.comp continuous_fst).matrix_det).mul continuous_snd
  continuous_σ n m k h := by
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      exact continuous_prod_of_discrete_right.2 fun v => by
        induction v using OnePoint.rec <;> simp only [elim_infty, elim_some,
          continuous_const, continuous_id']
    · simp only [hm, ↓reduceIte]
      exact continuous_const
  σ_base _ m _ _ v := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]
      induction v using OnePoint.rec <;> rfl
    · simp only [hm, ↓reduceIte]
  σ_infty _ m _ _ _ := by split_ifs <;> rfl
  σ_zero _ _ := rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    by_cases hm : m = 0 <;> by_cases hp : p = 0 <;> simp only [hm, hp, ↓reduceIte,
      elim_some, add_zero, zero_add, Nat.add_eq_zero_iff, and_self]
  σ_equivariant n m k h A B C hC (x : ℝ) v := by
    by_cases hm : m = 0
    · subst hm
      have hB : (B : Matrix (Fin 0) (Fin 0) ℝ).det = 1 := Matrix.det_isEmpty
      have hdet : (C : Matrix (Fin k) (Fin k) ℝ).det = (A : Matrix (Fin n) (Fin n) ℝ).det := by
        rw [hC, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hB, mul_one]
      induction v using OnePoint.rec with
      | infty => exact (mul_zero (C : Matrix (Fin k) (Fin k) ℝ).det).symm
      | coe w => exact congrArg (· * x) hdet.symm
    · have h0 : (C : Matrix (Fin k) (Fin k) ℝ).det * 0 = 0 := mul_zero _
      simp only [hm, ↓reduceIte]
      exact h0.symm

/-- The fixed points of the level `1` of `detSpectrum` under the group `O(1)` acting through its
defining representation are the point `0`: the matrix `-1` acts by `x ↦ -x`. -/
theorem fixedPoints_detSpectrum_defining :
    ((OrthogonalSpectrum.trivialAction (Matrix.orthogonalGroup (Fin 1) ℝ)).obj
        detSpectrum).fixedPoints ⊤
        (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)).subtype = ({0} : Set ℝ) := by
  refine Set.ext fun (x : ℝ) => ⟨fun hx => ?_, fun hx h => ?_⟩
  · have h1 : ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det * x = x :=
      hx ⟨-1, Subgroup.mem_top _⟩
    have hneg : ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 :=
      rfl
    rw [hneg, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, pow_one, mul_one] at h1
    have h0 : x = 0 := by linarith
    exact h0
  · have h0 : x = 0 := hx
    rw [h0]
    exact mul_zero ((h : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det

/-- The identity of `detSpectrum` with the trivial action of `O(1)` is a strong level fibration,
and the fixed points between which it induces maps are computed: for the level `1` and the whole
group `O(1)` acting through its defining representation they are the one point `0`. -/
theorem strongLevelFibrations_id_detSpectrum :
    strongLevelFibrations
        (𝟙 ((OrthogonalSpectrum.trivialAction (Matrix.orthogonalGroup (Fin 1) ℝ)).obj
          detSpectrum)) ∧
      ((OrthogonalSpectrum.trivialAction (Matrix.orthogonalGroup (Fin 1) ℝ)).obj
          detSpectrum).fixedPoints ⊤
          (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)).subtype = ({0} : Set ℝ) :=
  ⟨strongLevelFibrations_id _, fixedPoints_detSpectrum_defining⟩

/-- The fixed points of the level `1` of the sphere spectrum, which is the circle `ℝ ∪ {∞}`, under
the group `O(1)` acting through its defining representation are the two points `∞` and `0`. -/
theorem fixedPoints_sphere_defining :
    ((OrthogonalSpectrum.trivialAction (Matrix.orthogonalGroup (Fin 1) ℝ)).obj
        WirthmullerSanity.sphereSpectrum).fixedPoints ⊤
        (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)).subtype =
      {∞, ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))} := by
  ext x
  constructor
  · intro hx
    induction x using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe v =>
      right
      have h1 := hx ⟨-1, Subgroup.mem_top _⟩
      have h2 : (((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).mulVec v :
          Fin 1 → ℝ) = v := OnePoint.coe_injective h1
      have hneg : ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 :=
        rfl
      have h3 : -v = v := by
        rw [hneg, Matrix.neg_mulVec, Matrix.one_mulVec] at h2
        exact h2
      have h4 : v = 0 := by
        funext i
        have := congrFun h3 i
        simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
        linarith
      rw [h4]
      rfl
  · rintro (rfl | rfl)
    · intro h
      rfl
    · intro h
      change OnePoint.map _ ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) = _
      simp

/-- The fixed points enter the notion. With the trivial action of `O(1)` on the sphere spectrum,
the inclusion of the base point is not a strong level fibration: at the trivial subgroup a path in
the level `1` leaves the base point. Yet between the fixed points of the levels `1` under the
whole group `O(1)` acting through its defining representation it has the homotopy lifting property
for all cubes: the fixed points of the circle are the two points `∞` and `0`, and a homotopy in
them is constant. -/
theorem not_strongLevelFibrations_fromPoint_of_defining :
    ¬ strongLevelFibrations
        ((OrthogonalSpectrum.trivialAction (Matrix.orthogonalGroup (Fin 1) ℝ)).map
          (fromPoint WirthmullerSanity.sphereSpectrum)) ∧
      HasCubeLifting (fixedPointsMap
        ((OrthogonalSpectrum.trivialAction (Matrix.orthogonalGroup (Fin 1) ℝ)).map
          (fromPoint WirthmullerSanity.sphereSpectrum)) ⊤
        (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)).subtype) := by
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨L, -, hL⟩ := exists_lift_of_strongLevelFibrations hf 1 0
      ⟨fun _ => PUnit.unit, continuous_const⟩
      ⟨fun q => pathFromInfty q.2, continuous_pathFromInfty.comp continuous_snd⟩
      (fun _ => if_pos rfl)
    have h1 : pathFromInfty 1 = ∞ := hL (fun i => i.elim0, 1)
    have h2 : pathFromInfty 1 = ((fun _ => ((1 : unitInterval) : ℝ)⁻¹ : Fin 1 → ℝ) :
        OnePoint (Fin 1 → ℝ)) := if_neg one_ne_zero
    exact OnePoint.coe_ne_infty _ (h2.symm.trans h1)
  · intro k c K hK
    have hdisc : DiscreteTopology
        ↥(((OrthogonalSpectrum.trivialAction (Matrix.orthogonalGroup (Fin 1) ℝ)).obj
          WirthmullerSanity.sphereSpectrum).fixedPoints ⊤
          (⊤ : Subgroup (Matrix.orthogonalGroup (Fin 1) ℝ)).subtype) := by
      have h2 : DiscreteTopology
          ({∞, ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))} : Set (OnePoint (Fin 1 → ℝ))) := by
        have : Finite
            ({∞, ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))} : Set (OnePoint (Fin 1 → ℝ))) :=
          ((Set.finite_singleton _).insert _).to_subtype
        infer_instance
      rw [fixedPoints_sphere_defining]
      exact h2
    refine ⟨⟨fun _ => ⟨PUnit.unit, fun _ => rfl⟩, continuous_const⟩, fun p => Subtype.ext rfl,
      fun q => ?_⟩
    have hconst : K q = K (q.1, 0) := PreconnectedSpace.constant inferInstance K.continuous
    rw [hconst, hK]
    rfl

end OrthogonalGSpectrum.StrongLevelFibrationsSanity

end
