/-
Tests of the loop group as a Banach Lie group.
-/
import Canon.FurtherTheory.BanachLoopGroup
import Canon.Lemmas.FurtherTheory.BanachLoopGroup.BasedLoops
import Canon.Lemmas.FurtherTheory.BanachLoopGroup.Embedding
import Canon.Lemmas.Geometry.Manifold.LieGroup.HomBracket
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyEquivariance

/-!
# Tests of the Banach Lie group of loops

The elements of `LG` are the maps of class `H^s` from the circle to `G`, with the pointwise product.
The topology is that of the functions of class `H^s`, and the smooth structure is the only one for
which a map into the loops is smooth exactly when its composites with smooth functions are; it is
not the only structure of a Banach Lie group with this model space.  The Lie algebra is the loop
algebra with the pointwise bracket, the loops act on the connections by gauge transformations, and
they are the semidirect product of the based loops and `G`.
-/

namespace FurtherTheory.BanachLoopGroupSanity

open SobolevCircle LieGroup Function Topology
open scoped Manifold ContDiff

noncomputable section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

variable (E G s) in
/-- The elements of the loop group. -/
def Loops : Type := (BanachLoopGroup E G s).carrier

instance : Group (Loops E G s) := (BanachLoopGroup E G s).group

instance : TopologicalSpace (Loops E G s) := (BanachLoopGroup E G s).topologicalSpace

instance : ChartedSpace (LoopAlgebra E s) (Loops E G s) := (BanachLoopGroup E G s).chartedSpace

instance : LieGroup 𝓘(ℝ, LoopAlgebra E s) ∞ (Loops E G s) := (BanachLoopGroup E G s).lieGroup

instance : FunLike (Loops E G s) (AddCircle (1 : ℝ)) G :=
  inferInstanceAs (FunLike (SobolevLoop E G s) (AddCircle (1 : ℝ)) G)

/-- The elements of `LG` are the maps of class `H^s` from the circle to `G`: the continuous maps
whose composites with the smooth functions on `G` are functions of class `H^s`. -/
theorem exists_coe_eq_iff (f : AddCircle (1 : ℝ) → G) : (∃ γ : Loops E G s, ⇑γ = f) ↔
    Continuous f ∧ ∀ h : G → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h →
      ∃ ξ : LoopAlgebra ℝ s, ∀ x, Vec.vals hs.out ξ x = h (f x) := by
  refine ⟨?_, fun ⟨hf, h⟩ => ⟨⟨⟨f, hf⟩, fun g hg => ?_⟩, rfl⟩⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.1.continuous, fun g hg =>
      ⟨SobolevLoop.comp γ g hg, SobolevLoop.vals_comp hs.out γ g hg⟩⟩
  · obtain ⟨ξ, hξ⟩ := h g hg
    let i : Fin (Module.finrank ℝ ℝ) := ⟨0, Module.finrank_pos⟩
    have : Subsingleton (Fin (Module.finrank ℝ ℝ)) := by rw [Module.finrank_self]; infer_instance
    have hi : Vec.coordEquiv ℝ 1 i ≠ 0 := fun h0 => one_ne_zero ((Vec.coordEquiv ℝ).injective
      (funext fun j => by rw [Subsingleton.elim j i, h0, map_zero]; rfl) : (1 : ℝ) = 0)
    have hv x : Space.toFun hs.out ((Vec.coordEquiv ℝ 1 i)⁻¹ • ξ i) x = g (f x) := by
      have h1 := congrFun (map_smul (Vec.coordEquiv ℝ) (g (f x)) (1 : ℝ)) i
      rw [smul_eq_mul, mul_one] at h1
      rw [map_smul, ContinuousMap.smul_apply, ← Vec.coord_vals, hξ, h1, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_comm, mul_inv_cancel_right₀ hi]
    have he := Space.energy_toFun (T := (1 : ℝ)) hs.out ((Vec.coordEquiv ℝ 1 i)⁻¹ • ξ i)
    simp only [hv] at he
    exact he ▸ ENNReal.pow_ne_top enorm_ne_top

/-- The product is pointwise. -/
theorem mul_apply (γ δ : Loops E G s) (x : AddCircle (1 : ℝ)) : (γ * δ) x = γ x * δ x :=
  rfl

/-- A map into the loops is smooth exactly when its composites with smooth functions are. -/
theorem contMDiff_iff {P N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace N]
    [ChartedSpace P N] (φ : N → Loops E G s) : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
      ∀ (f : G → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f),
        ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra ℝ s) ∞ fun p => SobolevLoop.comp (φ p) f hf :=
  LoopGroup.contMDiff_iff_forall_real

/-- **The smooth structure is unique**: any other manifold of loops with these smooth maps is
diffeomorphic to `LG`, by the identity of loops. -/
theorem contMDiff_of_forall_iff {M : Type} [TopologicalSpace M] [ChartedSpace (LoopAlgebra E s) M]
    (e : M ≃ Loops E G s)
    (h : ∀ {P N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace N]
      [ChartedSpace P N] (φ : N → M), ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
        ∀ (f : G → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f),
          ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra ℝ s) ∞ fun p => SobolevLoop.comp (e (φ p)) f hf) :
    ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ e ∧
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ e.symm :=
  ⟨(contMDiff_iff _).2 ((h id).1 contMDiff_id), (h _).2 fun f hf =>
    ((contMDiff_iff (id : Loops E G s → _)).1 contMDiff_id f hf).congr fun γ => by
      rw [e.apply_symm_apply]; rfl⟩

/-- **Not every structure of a Banach Lie group on the loops is the loop group**: on the loops in a
group of positive dimension there is another one with the same model space. -/
theorem exists_lieGroup_ne [Nontrivial E] :
    ∃ (t : TopologicalSpace (Loops E G s))
      (C : @ChartedSpace (LoopAlgebra E s) _ (Loops E G s) t),
      @LieGroup ℝ _ (LoopAlgebra E s) _ (LoopAlgebra E s) _ _ 𝓘(ℝ, LoopAlgebra E s) ∞
        (Loops E G s) _ t C ∧ t ≠ (BanachLoopGroup E G s).topologicalSpace := by
  obtain ⟨t, C, hC, ht⟩ := LoopGroup.exists_lieGroup_isOpen_basedSubgroup (E := E) (G := G)
    (s := s)
  exact ⟨t, C, hC, fun h => LoopGroup.not_isOpen_basedSubgroup (h ▸ ht)⟩

/-- The topology is that of the functions of class `H^s`: an embedding of the group in a vector
space embeds the loops. -/
theorem isEmbedding_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {e : G → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (hemb : IsClosedEmbedding e) (himm : ∀ g, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e g)) :
    IsEmbedding fun γ : Loops E G s => SobolevLoop.comp γ e he :=
  LoopGroup.isEmbedding_comp he hemb himm

/-- Evaluation at a point of the circle is smooth. -/
theorem contMDiff_eval (x : AddCircle (1 : ℝ)) :
    ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) ∞ fun γ : Loops E G s => γ x :=
  SobolevLoop.contMDiff_evalHom x

/-- The value of a loop at a point of the circle is continuous in both: the topology is finer than
that of uniform convergence. -/
theorem continuous_eval : Continuous fun p : Loops E G s × AddCircle (1 : ℝ) => p.1 p.2 :=
  LoopGroup.continuous_uncurry_apply

/-- The constant loops are a smooth copy of the group. -/
theorem exists_constLoop : ∃ c : G →* Loops E G s,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LoopAlgebra E s) ∞ c ∧ ∀ g x, c g x = g :=
  SobolevLoop.exists_constLoop

/-- Unlike the based loops, the loops contain a copy of the group. -/
theorem exists_injective_monoidHom : ∃ c : G →* Loops E G s,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LoopAlgebra E s) ∞ c ∧ Injective c := by
  obtain ⟨c, hc, hv⟩ := exists_constLoop (E := E) (G := G) (s := s)
  exact ⟨c, hc, fun g h hgh => by rw [← hv g 0, ← hv h 0, hgh]⟩

/-- The loops act smoothly on the connections by gauge transformations. -/
theorem gaugeAction_laws :
    (∀ A : LoopConnection E s, SobolevLoop.gaugeAction (1 : Loops E G s) A = A) ∧
      (∀ (γ δ : Loops E G s) (A : LoopConnection E s), SobolevLoop.gaugeAction (γ * δ) A =
        SobolevLoop.gaugeAction γ (SobolevLoop.gaugeAction δ A)) ∧
      ContMDiff (M := Loops E G s × LoopConnection E s)
        (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, LoopConnection E s)) 𝓘(ℝ, LoopConnection E s) ∞
        fun p => SobolevLoop.gaugeAction p.1 p.2 :=
  ⟨SobolevLoop.gaugeAction_one, SobolevLoop.gaugeAction_mul,
    SobolevLoop.contMDiff_uncurry_gaugeAction⟩

/-- A gauge transformation takes a connection `a` to `Ad γ a - γ^* θ̄`. -/
theorem gaugeAction_incl (γ : Loops E G s) (a : LoopAlgebra E s) : ∃ b : LoopAlgebra E s,
    (∀ x, Vec.vals hs.out b x = adjointMap E (γ x) (Vec.vals hs.out a x)) ∧
      SobolevLoop.gaugeAction γ (Vec.incl (sub_le_self s zero_le_one) a) =
        Vec.incl (sub_le_self s zero_le_one) b - SobolevLoop.rightLogDeriv γ := by
  refine ⟨_, fun x => ?_, (congrArg (· - _) (Vec.incl_bilin _ hs.out
    (LoopGauge.abs_sub_one_le hs.out) (LoopGauge.abs_self_le hs.out) _ _ _).symm)⟩
  rw [Vec.vals_bilin _ hs.out _ hs.out]
  exact congrArg (fun L : E →L[ℝ] E => L (Vec.vals hs.out a x))
    (SobolevLoop.vals_comp hs.out γ _ _ x)

/-- A gauge transformation multiplies the holonomy of a connection from `0` to `t` by the values of
the loop at `0` and at `t`. -/
theorem loopHolonomy_gaugeAction (γ : Loops E G s) (A : LoopConnection E s) (t : ℝ) :
    loopHolonomy (SobolevLoop.gaugeAction γ A) t =
      γ 0 * loopHolonomy A t * (γ (t : AddCircle (1 : ℝ)))⁻¹ :=
  loopHolonomy_gaugeAction_apply γ A t

/-- The based loops act freely, and their orbits are the fibres of the holonomy. -/
theorem loopHolonomy_eq_iff (A B : LoopConnection E s) :
    ((loopHolonomy A 1 : G) = loopHolonomy B 1 ↔
      ∃ γ : Loops E G s, γ 0 = 1 ∧ SobolevLoop.gaugeAction γ A = B) ∧
      ∀ γ : Loops E G s, γ 0 = 1 → SobolevLoop.gaugeAction γ A = A → γ = 1 :=
  ⟨LieGroup.loopHolonomy_eq_iff A B, fun _ hγ => eq_one_of_gaugeAction_eq hγ⟩

/-- Every loop is in one way a based loop times a constant one, and both depend continuously on
it. -/
theorem exists_homeomorph_based_prod :
    ∃ h : {γ : Loops E G s // γ 0 = 1} × G ≃ₜ Loops E G s, ∀ p x, h p x = p.1.1 x * p.2 := by
  have : IsTopologicalGroup (Loops E G s) :=
    topologicalGroup_of_lieGroup 𝓘(ℝ, LoopAlgebra E s) ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨c, hc, hv⟩ := exists_constLoop (E := E) (G := G) (s := s)
  have hev := (contMDiff_eval (E := E) (G := G) (s := s) 0).continuous
  have hinv : ∀ (γ : Loops E G s) x, γ⁻¹ x = (γ x)⁻¹ := fun γ x => SobolevLoop.inv_apply γ x
  refine ⟨⟨⟨fun p => p.1.1 * c p.2, fun γ => (⟨γ * (c (γ 0))⁻¹, ?_⟩, γ 0), fun p => ?_,
    fun γ => ?_⟩, ?_, ?_⟩, fun p x => ?_⟩
  · rw [mul_apply, hinv, hv, mul_inv_cancel]
  · have h0 : (p.1.1 * c p.2) 0 = p.2 := by rw [mul_apply, p.1.2, hv, one_mul]
    refine Prod.ext (Subtype.ext ?_) h0
    show p.1.1 * c p.2 * (c ((p.1.1 * c p.2) 0))⁻¹ = p.1.1
    rw [h0, mul_inv_cancel_right]
  · exact inv_mul_cancel_right _ _
  · exact (continuous_subtype_val.comp continuous_fst).mul (hc.continuous.comp continuous_snd)
  · exact ((continuous_id.mul (hc.continuous.comp hev).inv).subtype_mk _).prodMk hev
  · exact (mul_apply _ _ x).trans (congrArg _ (hv _ _))

/-- **The loop group is the semidirect product** of the based loops and the group. -/
theorem exists_semidirectProduct_equiv :
    ∃ (φ : G →* MulAut (SobolevLoop.basedSubgroup E G s))
      (e : SobolevLoop.basedSubgroup E G s ⋊[φ] G ≃* Loops E G s),
      ∀ γ g x, e ⟨γ, g⟩ x = γ.1 x * g :=
  LoopGroup.exists_semidirectProduct_equiv

/-- Near the unit the loops are `q ∘ ξ`, for the inverse `q` of a chart of the group and small
functions `ξ` of class `H^s` with values in the Lie algebra. -/
theorem exists_unitChart :
    ∃ (p : G → E) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p) (q : E → G)
      (D : LoopAlgebra E s → Loops E G s),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q ∧
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ D ∧
      (∀ ξ x, D ξ x = q (Vec.vals hs.out ξ x)) ∧ D 0 = 1 ∧
      (∀ᶠ γ : Loops E G s in 𝓝 1, D (SobolevLoop.comp γ p hp) = γ) ∧
      ∀ᶠ ξ in 𝓝 (0 : LoopAlgebra E s), SobolevLoop.comp (D ξ) p hp = ξ :=
  LoopGroup.exists_unitChart

/-- **The Lie algebra of the loop group is the loop algebra with the pointwise bracket**: a tangent
vector at the unit is given by its velocities at the points of the circle. -/
theorem exists_lieAlgebraEquiv :
    ∃ e : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (Loops E G s) ≃L[ℝ] LoopAlgebra E s,
      (∀ X x, Vec.vals hs.out (e X) x =
        mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (fun γ : Loops E G s => γ x) 1 X) ∧
      ∀ X Y (x : AddCircle (1 : ℝ)), Vec.vals hs.out (e ⁅X, Y⁆) x =
        lieBracketCLM 𝓘(ℝ, E) G (Vec.vals hs.out (e X) x) (Vec.vals hs.out (e Y) x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h3 : minSmoothness ℝ 3 ≤ ∞ := by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast
  have : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le h3
  have : LieGroup 𝓘(ℝ, LoopAlgebra E s) (minSmoothness ℝ 3) (Loops E G s) := LieGroup.of_le h3
  have hv : ∀ (X : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (Loops E G s)) x,
      Vec.vals hs.out (SobolevLoop.velocity (E := E) (G := G) (s := s) X) x =
        mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (fun γ : Loops E G s => γ x) 1 X :=
    (SobolevLoop.existsUnique_velocity (E := E) (G := G) (s := s)).choose_spec.1
  have hb := SobolevLoop.bijective_velocity (E := E) (G := G) (s := s)
  refine ⟨ContinuousLinearEquiv.ofBijective (E := LoopAlgebra E s)
    (SobolevLoop.velocity (E := E) (G := G)) (LinearMap.ker_eq_bot.2 hb.injective)
    (LinearMap.range_eq_top.2 hb.surjective), hv, fun X Y x => ?_⟩
  let ev : Loops E G s →* G := SobolevLoop.evalHom x
  refine (hv _ x).trans ((GroupLieAlgebra.mfderiv_map_lie ev (contMDiff_eval x) X Y).trans ?_)
  exact congrArg₂ (fun a b => lieBracketCLM 𝓘(ℝ, E) G a b) (hv X x).symm (hv Y x).symm

end

end FurtherTheory.BanachLoopGroupSanity
