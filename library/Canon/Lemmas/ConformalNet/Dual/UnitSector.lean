/-
The unit sector of a finite net.
-/
import Canon.Lemmas.ConformalNet.Dual.BoundaryFusion
import Canon.Lemmas.ConformalNet.Dual.BoundaryRep
import Canon.Lemmas.ConformalNet.Dual.ConstantDualizable
import Canon.Lemmas.VonNeumann.CornerEmbedding
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# The unit sector

The coevaluation fused with the evaluation is constant on the boundary algebra, and the
representation of that algebra on the standard space of the inner arc, turned upside down, is a
sector from the identity of the trivial net to the fusion. For a finite net it is dualisable, and
as a right module it is a corner of a standard space of the algebra.

## Main results

* `ConformalNet.BicolouredNet.exists_unitEmbedding`: the embedding on the corner.
* `ConformalNet.BicolouredNet.isDualizable_unit`: dualisability of the sector.
* `ConformalNet.Net.IsEvaluation.exists_unitRep`: the representation and its image.
* `ConformalNet.Net.IsEvaluation.exists_unitCorner`: the unit on a corner.
-/

open VonNeumannAlgebra TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard)

namespace BicolouredNet

variable {G : BicolouredNet Net.trivial Net.trivial} {M : VonNeumannAlgCat.{0}}
  {θ : ∀ I, M.Elements →ₗ[ℂ] (G.alg I).Elements}
  {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements}
  (hθ' : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ' I))
  (hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : M.Elements →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsNormalMap fun m => π m)
  {j : H ≃ₗᵢ⋆[ℂ] H} (hj : ∀ v, j (j v) = v)

/-- The algebra acts from the right on a turned constant sector by the transpose. -/
theorem turned_constantSector_right (x : (G.alg standard).Elements) :
    ((((constantSector θ' hθ' π hnat hπ).turned (j := j) hj).toBimodule).right x).unop =
      transpose j (π (θ' standard x)) :=
  congrArg (fun m => transpose j (π m)) (((hnat _ _).trans (hnat _ _)))

/-- **The unit sector on a corner of the standard space.** -/
theorem exists_unitEmbedding (h₁ : ∀ I x, θ' I (θ I x) = x) (Sₘ : StandardForm M.alg)
    {κ : Type*} [Fintype κ] {z : κ → H →L[ℂ] H} {e : κ → M.alg.toStarSubalgebra} {s : κ → H}
    (hz : ∀ i, IsStarProjection (z i)) (hz₀ : ∀ i j, i ≠ j → z i * z j = 0) (hone : ∑ i, z i = 1)
    (hzc : ∀ i m, Commute (z i) (π m)) (hs : ∀ i, ‖s i‖ = 1) (hzs : ∀ i, z i (s i) = s i)
    (hrank : ∀ i v, π (e i) v = ⟪s i, v⟫_ℂ • s i)
    (horb : ∀ i v, z i v = v → ∃ m, π m (s i) = v)
    (hmin : ∀ i m, ∃ c : ℂ, e i * m * e i = c • e i) (hstar : ∀ i, star (e i) = e i)
    (hidem : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0) :
    ∃ W₀ : ((constantSector θ' hθ' π hnat hπ).turned (j := j) hj).space →ₗᵢ[ℂ] Sₘ.space,
      (∀ v, Sₘ.rep (∑ i, e i) v = v ↔ v ∈ Set.range W₀) ∧
      ∀ m w, W₀ (((((constantSector θ' hθ' π hnat hπ).turned (j := j) hj).toBimodule).right
        (θ standard m)).unop w) = (Sₘ.right m).unop (W₀ w) := by
  obtain ⟨W, hW, hWr⟩ := Sₘ.exists_cornerEmbedding π hz hz₀ hone hzc hs hzs hrank horb hmin
    hstar hidem horth j hj
  refine ⟨W, hWr, fun m w => (congrArg W ?_).trans (hW m w)⟩
  rw [turned_constantSector_right hθ' hnat π hπ hj, h₁]
  rfl

include hj in
/-- **The unit sector is dualisable** when the image of the representation is what commutes with
finitely many blocks. -/
theorem isDualizable_unit (hθ : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x) (Sₘ : StandardForm M.alg)
    {n : ℕ} (q : Fin n → H →L[ℂ] H) (hq : ∀ i, IsStarProjection (q i))
    (ho : ∀ i j, i ≠ j → q i * q j = 0) (hone : ∑ i, q i = 1)
    (hfull : ∀ b, (∃ m, π m = b) ↔ ∀ i, Commute (q i) b) :
    (constantSector θ' hθ' π hnat hπ).IsDualizable ∧
      ((constantSector θ' hθ' π hnat hπ).turned (j := j) hj).IsDualizable := by
  let θh' : NormalStarAlgHom (G.alg standard).alg M.alg :=
    (hθ' standard).toNormalStarAlgHom rfl
  have h := isDualizable_constantSector hθ hθ' h₁ h₂ hnat π hπ (Sₘ.pullback θh'
    (Function.bijective_iff_has_inverse.2 ⟨θ standard, h₂ standard, h₁ standard⟩)) q hq ho hone
    hfull
  exact ⟨h, Sector.IsDualizable.turned hj h⟩

end BicolouredNet

namespace Net.IsEvaluation

section Corner

variable {A : Net} {S₁ : StandardForm (A.alg innerArc).alg} {M : VonNeumannAlgCat.{0}}
  {G : BicolouredNet trivial trivial} {θ : ∀ I, M.Elements →ₗ[ℂ] (G.alg I).Elements}
  {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements}

/-- **The unit on a corner.** When the image of a representation of a constant defect is what
commutes with the blocks, the sum of minimal elements, one over each block, cuts the space of its
constant sector, turned upside down, out of a standard space; both sectors are dualisable. -/
theorem exists_unitCorner [SeparableSpace M.space]
    (hθ : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ I))
    (hθ' : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ' I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x)
    (hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x)
    (π : M.Elements →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space)) (hπ : IsNormalMap fun m => π m)
    {n : ℕ} (P : Fin n → CentralFamily A)
    (ho : ∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0)
    (hone : ∀ I, ∑ i, (P i).proj I = 1)
    (hfull : ∀ b, (∃ m, π m = b) ↔ ∀ i, Commute (S₁.rep ((P i).proj innerArc)) b)
    (e : Fin n → M.Elements) (v : Fin n → S₁.space) (hv₁ : ∀ i, ‖v i‖ = 1)
    (hvfix : ∀ i, S₁.rep ((P i).proj innerArc) (v i) = v i)
    (hrank : ∀ i w, π (e i) w = inner ℂ (v i) w • v i)
    (horb : ∀ i w, S₁.rep ((P i).proj innerArc) w = w → ∃ m, π m (v i) = w)
    (hmin : ∀ i m, ∃ c : ℂ, e i * m * e i = c • e i) (hstar : ∀ i, star (e i) = e i)
    (hidem : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0)
    {j : S₁.space ≃ₗᵢ⋆[ℂ] S₁.space} (hj : ∀ w, j (j w) = w) :
    ∃ (Sₘ : StandardForm M.alg)
      (W₀ : ((BicolouredNet.constantSector θ' hθ' π hnat hπ).turned (j := j) hj).space →ₗᵢ[ℂ]
          Sₘ.space),
      (∀ w, Sₘ.rep (∑ i, e i) w = w ↔ w ∈ Set.range W₀) ∧
      (∀ m w, W₀ (((((BicolouredNet.constantSector θ' hθ' π hnat hπ).turned (j := j)
          hj).toBimodule).right
        (θ standard m)).unop w) = (Sₘ.right m).unop (W₀ w)) ∧
      (∑ i, e i) * ∑ i, e i = ∑ i, e i ∧
      ((BicolouredNet.constantSector θ' hθ' π hnat hπ).turned (j := j) hj).IsDualizable := by
  obtain ⟨Sₘ⟩ := nonempty_standardForm M.alg
  have hz : ∀ i, IsStarProjection (S₁.rep ((P i).proj innerArc)) := fun i =>
    ((P i).isStarProjection innerArc).map S₁.rep
  have hz₀ : ∀ i l, i ≠ l →
      S₁.rep ((P i).proj innerArc) * S₁.rep ((P l).proj innerArc) = 0 := fun i l hil => by
    rw [← _root_.map_mul, ho i l hil innerArc, _root_.map_zero]
  have hz₁ : ∑ i, S₁.rep ((P i).proj innerArc) = 1 := by
    rw [← _root_.map_sum, hone, _root_.map_one]
  obtain ⟨W₀, hW₀, hW₀r⟩ := BicolouredNet.exists_unitEmbedding hθ' hnat π hπ hj h₁ Sₘ hz hz₀ hz₁
    (fun i m => (hfull (π m)).1 ⟨m, rfl⟩ i) hv₁ hvfix hrank horb hmin hstar hidem horth
  refine ⟨Sₘ, W₀, hW₀, hW₀r, ?_,
    (BicolouredNet.isDualizable_unit hθ' hnat π hπ hj hθ h₁ h₂ Sₘ _ hz hz₀ hz₁ hfull).2⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun l _ hl => horth i l (Ne.symm hl))
    (fun h => (h (Finset.mem_univ i)).elim), hidem]

end Corner

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  (hA : A.IsConformal) {C : CircleRep A}
  {SL : StandardForm (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  {Tn : StandardForm (T.alg gluingInterval).alg}
  {Y : Bimodule (T.alg gluingInterval).alg
    (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  (a : Bimodule.Adjunction SL Tn (IsCoevaluation.annulusBimodule hs hA C) Y)
  (W : Y.space ≃ₗᵢ[ℂ] C.space)
  (hW : ∀ n v, W (Y.left n v) = (hr.vacuumSector hA C).secondBimodule.left n (W v))
  (hW' : ∀ x v, W ((Y.right (rightFactor _ x)).unop v) =
    C.act outerArc separated_innerArc_outerArc.right_length
      (A.map outerArcReflect x) (W v))
  (hW'' : ∀ x v, W ((Y.right (leftFactor _ x)).unop v) =
    C.act innerArc separated_innerArc_outerArc.left_length
      (A.map innerArcReflect x) (W v))
  {S₁ : StandardForm (A.alg innerArc).alg} {S₂ : StandardForm (A.alg outerArc).alg}
  (k : SL.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
  (hkl : ∀ u v, k (SL.rep (leftFactor _ u) v) = leftAmp (S₁.rep u) (k v))
  (hkr : ∀ u v, k ((SL.right (leftFactor _ u)).unop v) = leftAmp (S₁.right u).unop (k v))
  (W₁ : S₁.space ≃ₗᵢ[ℂ] C.space)
  (hW₁ : ∀ u v, W₁ (S₁.rep u v) =
    C.act innerArc separated_innerArc_outerArc.left_length u (W₁ v))
  (hW₁' : ∀ b, b ∈ C.algebra (⟨1 / 3, 11 / 3, by norm_num⟩ : Interval) (by norm_num) ↔
    ∃ u, ∀ v, W₁ ((S₁.right u).unop v) = b (W₁ v))

-- the linter scans the whole proof term once for every variable
set_option linter.unusedSectionVars false in
include hW'' hkl hkr hW₁ hW₁' in
/-- **The representation of the unit.** For the boundary algebra of a constant fusion the
representation on the standard space of the inner arc has as image what commutes with the blocks
of irreducible summands. -/
theorem exists_unitRep (hC : C.IsVacuum) {n : ℕ} (P : Fin n → CentralFamily A)
    (hirr : ∀ i, (P i).summand.IsIrreducible) (hone : ∑ i, C.projAct (P i) = 1)
    {M : VonNeumannAlgebra a.fusion.toBimodule.space} {G : BicolouredNet trivial trivial}
    {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φ : BicolouredNet.Fusion s r G)
    (hfirst : ∀ x, (annulusGluing hr hs hA a W hW hW').ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x)
      (θ' _ (φ.left standard x)).1)
    (hsecond : ∀ y, (annulusGluing hr hs hA a W hW hW').ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
      (θ' _ (φ.right standard y)).1)
    (hgen : M ≤ generated (Set.range (fun x => (θ' _ (φ.left standard x)).1) ∪
      Set.range fun y => (θ' _ (φ.right standard y)).1)) :
    ∃ π : M.toStarSubalgebra →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space), IsNormalMap (fun m => π m) ∧
      (∀ (m : M.toStarSubalgebra) t, m.1 (ContinuousLinearMap.adjoint a.counit.toCLM (k.symm t)) =
        ContinuousLinearMap.adjoint a.counit.toCLM (k.symm (leftAmp (π m) t))) ∧
      (∀ u, ∃ x, π (θ' _ (φ.left standard x)) = S₁.rep u ∧
        (θ' _ (φ.left standard x)).1 = a.fusion.toBimodule.left (leftFactor _ u)) ∧
      (∀ u, ∃ y, π (θ' _ (φ.right standard y)) = (S₁.right u).unop ∧
        (θ' _ (φ.right standard y)).1 = (a.fusion.toBimodule.right (leftFactor _ u)).unop) ∧
      ∀ b, (∃ m, π m = b) ↔ ∀ i, Commute (W₁.symm.conjStarAlgEquiv (C.projAct (P i))) b := by
  refine (exists_boundaryRep W₁ hW₁ hr hs hA a W hW hW' hW'' k hkl hkr (M := M)
    (fun x => θ' standard (φ.left standard x)) (fun y => θ' standard (φ.right standard y))
    hfirst hsecond hgen).elim fun π h =>
      ⟨π, h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun b => ?_⟩
  refine hA.mem_range_boundaryRep_iff W₁ hW₁ hW₁' hgen π h.1
    (fun u => (h.2.2.1 u).elim fun x hx => ⟨_, hx.1⟩)
    (fun u => (h.2.2.2.1 u).elim fun y hy => ⟨_, hy.1⟩)
    (fun g hg => ?_) (fun i => C.projAct (P i)) (fun i J hJ x => C.commute_projAct (P i) hJ x)
    (fun T hu hl b hb => hC.commute_of_centralFamily P hirr hone hu hl hb) b
  rcases hg with ⟨x, rfl⟩ | ⟨y, rfl⟩
  exacts [⟨_, rfl, .inl (h.2.2.2.2.1 x)⟩, ⟨_, rfl, .inr (h.2.2.2.2.2 y)⟩]

end Net.IsEvaluation

end ConformalNet
