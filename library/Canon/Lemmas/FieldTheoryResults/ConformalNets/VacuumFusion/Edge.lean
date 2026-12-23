/-
The standard space of an edge of a defect, inside a tensor product with the vacuum space.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.CompressedInclusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.ConePositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.EdgeIsometry
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.EdgeSlice
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable
import Canon.Lemmas.ConformalNet.Intertwiners

/-!
# The standard space along one edge

An algebra `N` on a space with a normal representation `π` of a window of the circle, cut out by
the operators commuting with a set `Cs` and with the image of an arc `F` of the window, has its
standard space isometrically inside a tensor product `X ⊗ V` with the vacuum space, cone into
cone, with the gluing arc `G` acting on the second factor and `N` by the algebra of the product.

## Main results

* `FieldTheoryResults.ConformalNets.exists_edge`: the isometry.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki TopologicalSpace
open HilbertTensor (star_map leftAmp_eq_map rightAmp_eq_map map_tensorVector)
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {B : Net} {V : B.CircleRep}

/-- An inclusion of subintervals followed by another one is the inclusion. -/
theorem map_incl_incl {I J K : Interval} (hI : J.lo ≤ I.lo ∧ I.hi ≤ J.hi)
    (hJ : K.lo ≤ J.lo ∧ J.hi ≤ K.hi) (hIK : K.lo ≤ I.lo ∧ I.hi ≤ K.hi) (x : (B.alg I).Elements) :
    B.map (Interval.Emb.incl hJ.1 hJ.2) (B.map (Interval.Emb.incl hI.1 hI.2) x) =
      B.map (Interval.Emb.incl hIK.1 hIK.2) x := by
  rw [← B.map_comp, B.map_congr (f := (Interval.Emb.incl hJ.1 hJ.2).comp
    (Interval.Emb.incl hI.1 hI.2)) (g := Interval.Emb.incl hIK.1 hIK.2) fun _ => rfl]

/-- The adjoint of an operator moved to another space. -/
theorem comp_star_comp_adjoint {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (W : H →L[ℂ] K) (n : H →L[ℂ] H) :
    W ∘L star n ∘L W.adjoint = star (W ∘L n ∘L W.adjoint) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

set_option maxHeartbeats 1600000 in
-- the Hilbert tensor products make the unification of instances slow
/-- **The standard space of an edge inside a tensor product with the vacuum space.** -/
theorem exists_edge (hB : B.IsConformal) (hV : V.IsVacuum) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [SeparableSpace V.space]
    {Jw A₀ F G Gn Gf U Th : Interval} (hw : Jw.hi - Jw.lo < 4) (hA : A₀.hi - A₀.lo < 4)
    (hF : F.hi - F.lo < 4) (hG : G.hi - G.lo < 4) (hn : Gn.hi - Gn.lo < 4)
    (hf : Gf.hi - Gf.lo < 4) (hU : U.hi - U.lo < 4) (hT : Th.hi - Th.lo < 4)
    (aF : F.lo ≤ A₀.lo ∧ A₀.hi ≤ F.hi) (aJ : Jw.lo ≤ A₀.lo ∧ A₀.hi ≤ Jw.hi)
    (FJ : Jw.lo ≤ F.lo ∧ F.hi ≤ Jw.hi) (gJ : Jw.lo ≤ G.lo ∧ G.hi ≤ Jw.hi)
    (nG : G.lo ≤ Gn.lo ∧ Gn.hi ≤ G.hi) (fG : G.lo ≤ Gf.lo ∧ Gf.hi ≤ G.hi)
    (fF : F.lo ≤ Gf.lo ∧ Gf.hi ≤ F.hi) (nJ : Jw.lo ≤ Gn.lo ∧ Gn.hi ≤ Jw.hi)
    (fJ : Jw.lo ≤ Gf.lo ∧ Gf.hi ≤ Jw.hi)
    (nT : Th.lo ≤ Gn.lo ∧ Gn.hi ≤ Th.hi) (nU : U.lo ≤ Gn.lo ∧ Gn.hi ≤ U.hi)
    (hcov : Gn.carrier ∪ Gf.carrier = G.carrier)
    (hcomm : (V.algebra Gf hf).commutant = V.algebra Th hT)
    (f : Interval.Emb Th U) (hfp : f.IsPreserving) (hfr : f.range = U.carrier)
    (hf₀ : ∀ t, (f (Interval.Emb.incl nT.1 nT.2 t) : ℝ) = t)
    (π : (B.alg Jw).Elements →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsNormalMap fun x => π x)
    {N : VonNeumannAlgebra H} {ζ : H} (hζ : IsCyclicSeparating N ζ)
    {η : V.space} (hη : IsCyclicSeparating (V.algebra U hU) η)
    {Cs : Set (H →L[ℂ] H)} (hCs : ∀ c ∈ Cs, star c ∈ Cs)
    (hCπ : ∀ c ∈ Cs, ∀ x, c * π x = π x * c) (hNC : ∀ n ∈ N, ∀ c ∈ Cs, c * n = n * c)
    (hNF : ∀ n ∈ N, ∀ x, π (B.map (Interval.Emb.incl FJ.1 FJ.2) x) * n =
      n * π (B.map (Interval.Emb.incl FJ.1 FJ.2) x))
    (hgen : ∀ y, (∀ c ∈ Cs, c * y = y * c) →
      (∀ x, π (B.map (Interval.Emb.incl FJ.1 FJ.2) x) * y =
        y * π (B.map (Interval.Emb.incl FJ.1 FJ.2) x)) → y ∈ N)
    (hNn : ∀ x, π (B.map (Interval.Emb.incl nJ.1 nJ.2) x) ∈ N)
    (hJ : ∀ x, ∃ x', π (B.map (Interval.Emb.incl fJ.1 fJ.2) x) =
        hζ.subspace.conjOp (π (B.map (Interval.Emb.incl nJ.1 nJ.2) x')) ∧
      V.act Gf hf x = hη.subspace.conjOp (V.act Gn hn x'))
    (hslice : ∃ (κ : Type) (R : κ → (V.space →L[ℂ] V.space)), IsResolution R ∧
      (∀ k, R k ∈ V.algebra F hF) ∧
        ∀ g, (∀ a ∈ V.algebra A₀ hA, a * g = g * a) →
          (∀ a ∈ V.algebra Gf hf, a * g = g * a) →
            (∃ y ∈ (V.algebra F hF).commutant, Compresses R g y) ∧
              ((∀ k, g ∘L R k = 0) → g = 0))
    {κ : Type} [Countable κ] (W : H →ₗᵢ[ℂ] HilbertTensor (lp (fun _ : κ => H) 2) V.space)
    (hWc : ∀ a : H →L[ℂ] H, (∀ x, a * π x = π x * a) →
      ∀ v, W (a v) = HilbertTensor.map (ampCLM a) 1 (W v))
    (hWA : ∀ x v, W (π (B.map (Interval.Emb.incl aJ.1 aJ.2) x) v) =
      HilbertTensor.map (ampCLM (π (B.map (Interval.Emb.incl aJ.1 aJ.2) x))) 1 (W v))
    (hWG : ∀ x v, W (π (B.map (Interval.Emb.incl gJ.1 gJ.2) x) v) =
      HilbertTensor.map 1 (V.act G hG x) (W v)) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (A₁ : VonNeumannAlgebra X) (ξ : X) (hξ : IsCyclicSeparating A₁ ξ)
      (v : H →ₗᵢ[ℂ] HilbertTensor X V.space),
      (∀ u ∈ hζ.naturalCone, v u ∈ (isCyclicSeparating_tensorVector hξ hη).naturalCone) ∧
      (∀ u, v (hζ.subspace.J u) = (isCyclicSeparating_tensorVector hξ hη).subspace.J (v u)) ∧
      (∀ x u, v (π (B.map (Interval.Emb.incl gJ.1 gJ.2) x) u) =
        HilbertTensor.map 1 (V.act G hG x) (v u)) ∧
      ∀ n ∈ N, ∃ m ∈ spatialTensor A₁ (V.algebra U hU), (∀ u, v (n u) = m (v u)) ∧
        (∀ u, v (star n u) = star m (v u)) ∧
          ((∀ x, π (B.map (Interval.Emb.incl nJ.1 nJ.2) x) * n =
              n * π (B.map (Interval.Emb.incl nJ.1 nJ.2) x)) →
            ∀ x, HilbertTensor.map 1 (V.act Gn hn x) * m =
              m * HilbertTensor.map 1 (V.act Gn hn x)) := by
  classical
  let iF := Interval.Emb.incl FJ.1 FJ.2
  let iA := Interval.Emb.incl aJ.1 aJ.2
  -- the slice on the space of `π`
  obtain ⟨ι₀, T, hTr, hTπ⟩ := exists_resolution π hπ (V.act Jw hw) (V.act_normal Jw hw)
    (hV.act_injective hB Jw hw)
  obtain ⟨κ', R, hR, hRF, hRg⟩ := hslice
  choose r hr using fun k => IsNormalMap.mem_range.1 (hRF k)
  obtain rfl : (fun k => V.act F hF (r k)) = R := funext hr
  obtain ⟨hR', hsl⟩ := exists_compresses_slice hw π hTr
    (fun p x v => DFunLike.congr_fun (hTπ p x) v) hF hA hf iF (fun _ => rfl) iA (fun _ => rfl)
    (Interval.Emb.incl fJ.1 fJ.2) (fun _ => rfl) r hR hRg
  let R' : κ' → (H →L[ℂ] H) := fun k => π (B.map iF (r k))
  -- the isometry on the two sorts of operators
  let Wc := W.toContinuousLinearMap
  have hWW : ∀ v, Wc.adjoint (W v) = v := adjoint_apply_isometry W
  have hWn : ∀ x v, W (π (B.map (Interval.Emb.incl nJ.1 nJ.2) x) v) =
      HilbertTensor.map 1 (V.act Gn hn x) (W v) := fun x v => by
    rw [← map_incl_incl nG gJ nJ, hWG, V.act_incl hn hG _ (fun _ => rfl)]
  have hWf : ∀ x v, W (π (B.map (Interval.Emb.incl fJ.1 fJ.2) x) v) =
      HilbertTensor.map 1 (V.act Gf hf x) (W v) := fun x v => by
    rw [← map_incl_incl fG gJ fJ, hWG, V.act_incl hf hG _ (fun _ => rfl)]
  have hNA : ∀ n ∈ N, ∀ x, π (B.map iA x) * n = n * π (B.map iA x) := fun n hn' x => by
    rw [← map_incl_incl aF FJ aJ]
    exact hNF n hn' _
  have hNf : ∀ n ∈ N, ∀ x, π (B.map (Interval.Emb.incl fJ.1 fJ.2) x) * n =
      n * π (B.map (Interval.Emb.incl fJ.1 fJ.2) x) := fun n hn' x => by
    rw [← map_incl_incl fF FJ fJ]
    exact hNF n hn' _
  -- operators moved along the isometry
  let e : (H →L[ℂ] H) → (HilbertTensor (lp (fun _ : κ => H) 2) V.space →L[ℂ]
      HilbertTensor (lp (fun _ : κ => H) 2) V.space) := fun n => Wc ∘L n ∘L Wc.adjoint
  have hpush : ∀ {a : H →L[ℂ] H} {z : HilbertTensor (lp (fun _ : κ => H) 2) V.space →L[ℂ]
      HilbertTensor (lp (fun _ : κ => H) 2) V.space}, (∀ v, W (star a v) = star z (W v)) →
      ∀ u, Wc.adjoint (z u) = a (Wc.adjoint u) := fun {a z} h u => ext_inner_left ℂ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left z,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left a,
      ← ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun w => ⟪w, u⟫_ℂ) (h v).symm
  have he : ∀ {a : H →L[ℂ] H} {z : HilbertTensor (lp (fun _ : κ => H) 2) V.space →L[ℂ]
      HilbertTensor (lp (fun _ : κ => H) 2) V.space}, (∀ v, W (a v) = z (W v)) →
      (∀ v, W (star a v) = star z (W v)) → ∀ n, a * n = n * a → z * e n = e n * z :=
    fun {a z} h₁ h₂ n hc => ContinuousLinearMap.ext fun u => by
      show z (W (n (Wc.adjoint u))) = W (n (Wc.adjoint (z u)))
      rw [← h₁, hpush h₂]
      exact congrArg W (DFunLike.congr_fun hc _)
  have he' : ∀ {a : H →L[ℂ] H} {z : HilbertTensor (lp (fun _ : κ => H) 2) V.space →L[ℂ]
      HilbertTensor (lp (fun _ : κ => H) 2) V.space}, (∀ v, W (a v) = z (W v)) →
      (∀ v, W (star a v) = star z (W v)) → ∀ m, z * m = m * z →
        a * (Wc.adjoint ∘L m ∘L Wc) = (Wc.adjoint ∘L m ∘L Wc) * a :=
    fun {a z} h₁ h₂ m hc => ContinuousLinearMap.ext fun u => by
      show a (Wc.adjoint (m (W u))) = Wc.adjoint (m (W (a u)))
      rw [h₁, ← hpush h₂]
      exact congrArg Wc.adjoint (DFunLike.congr_fun hc _)
  let S₀ : Set (lp (fun _ : κ => H) 2 →L[ℂ] lp (fun _ : κ => H) 2) :=
    ampCLM '' (Cs ∪ Set.range fun x => π (B.map iA x))
  have hamp : ∀ a : H →L[ℂ] H, star (ampCLM a : lp (fun _ : κ => H) 2 →L[ℂ] _) =
      ampCLM (star a) := fun a => by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    exact inner_ampCLM_star a
  have hstar : ∀ a : H →L[ℂ] H, star (HilbertTensor.map (ampCLM a :
      lp (fun _ : κ => H) 2 →L[ℂ] _) (1 : V.space →L[ℂ] V.space)) =
      HilbertTensor.map (ampCLM (star a)) 1 := fun a => by rw [star_map, star_one, hamp]
  have hS₀W : ∀ s ∈ Cs ∪ Set.range fun x => π (B.map iA x),
      star s ∈ (Cs ∪ Set.range fun x => π (B.map iA x)) ∧
        ∀ v, W (s v) = HilbertTensor.map (ampCLM s) 1 (W v) := by
    rintro s (hs | ⟨x, rfl⟩)
    · exact ⟨Or.inl (hCs s hs), hWc s (hCπ s hs)⟩
    · exact ⟨Or.inr ⟨star x, by simp only [B.map_star, map_star]⟩, hWA x⟩
  have hS₀ : ∀ s ∈ S₀, star s ∈ S₀ := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨star s, (hS₀W s hs).1, (hamp s).symm⟩
  have hNS : ∀ n ∈ N, ∀ s ∈ Cs ∪ Set.range fun x => π (B.map iA x), s * n = n * s := by
    rintro n hn' s (hs | ⟨x, rfl⟩)
    · exact hNC n hn' s hs
    · exact hNA n hn' x
  let Q := (generated S₀).commutant
  let M := spatialTensor Q (V.algebra Th hT)
  have hM : M = (spatialTensor (generated S₀) (V.algebra Gf hf)).commutant := by
    rw [commutant_spatialTensor, hcomm]
  have hWfs : ∀ x v, W (star (π (B.map (Interval.Emb.incl fJ.1 fJ.2) x)) v) =
      star (HilbertTensor.map 1 (V.act Gf hf x) :
        HilbertTensor (lp (fun _ : κ => H) 2) V.space →L[ℂ] _) (W v) := fun x v => by
    rw [← map_star, ← B.map_star, hWf, star_map, star_one, map_star]
  have hmem : ∀ n ∈ N, e n ∈ M := fun n hn' => by
    rw [hM, mem_commutant_spatialTensor_iff]
    refine ⟨fun x hx => commute_leftAmp_of_generated hS₀ ?_ hx, fun y hy => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      rw [leftAmp_eq_map]
      refine he (hS₀W s hs).2 (fun v => ?_) n (hNS n hn' s hs)
      rw [hstar]
      exact (hS₀W _ (hS₀W s hs).1).2 v
    · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hy
      rw [rightAmp_eq_map]
      exact he (hWf x) (hWfs x) n (hNf n hn' x)
  have hz : ∀ m ∈ M, ∀ s ∈ Cs ∪ Set.range fun x => π (B.map iA x),
      s * (Wc.adjoint ∘L m ∘L Wc) = (Wc.adjoint ∘L m ∘L Wc) * s := fun m hm s hs => by
    rw [hM, mem_commutant_spatialTensor_iff] at hm
    refine he' (hS₀W s hs).2 (fun v => ?_) m ?_
    · rw [hstar]
      exact (hS₀W _ (hS₀W s hs).1).2 v
    · rw [← leftAmp_eq_map]
      exact hm.1 _ (subset_generated _ ⟨s, hs, rfl⟩)
  have hzf : ∀ m ∈ M, ∀ x, π (B.map (Interval.Emb.incl fJ.1 fJ.2) x) * (Wc.adjoint ∘L m ∘L Wc) =
      (Wc.adjoint ∘L m ∘L Wc) * π (B.map (Interval.Emb.incl fJ.1 fJ.2) x) := fun m hm x => by
    rw [hM, mem_commutant_spatialTensor_iff] at hm
    refine he' (hWf x) (hWfs x) m ?_
    rw [← rightAmp_eq_map]
    exact hm.2 _ (V.act_mem_algebra Gf hf x)
  have hzA : ∀ m ∈ M, ∀ x, π (B.map iA x) * (Wc.adjoint ∘L m ∘L Wc) =
      (Wc.adjoint ∘L m ∘L Wc) * π (B.map iA x) := fun m hm x => hz m hm _ (Or.inr ⟨x, rfl⟩)
  -- the two standard forms
  let S₁ := hζ.standardForm
  have := separableSpace_lp (H := H) (κ := κ)
  have hsepT : SeparableSpace (HilbertTensor (lp (fun _ : κ => H) 2) V.space) :=
    HilbertTensor.separableSpace
  obtain ⟨SX⟩ := nonempty_standardForm Q
  obtain ⟨ξ, -, hξ⟩ := SX.exists_isCyclicSeparating
  let actT := IsNormalMap.toRange (V.act Th hT) (V.act_normal Th hT)
  let actU := IsNormalMap.toRange (V.act U hU) (V.act_normal U hU)
  obtain ⟨τ, hτ, hτ'⟩ := actT.exists_inverse
    ⟨fun a b h => hV.act_injective hB Th hT (congrArg Subtype.val h),
      IsNormalMap.toRange_surjective _ _⟩
  let σ : NormalStarAlgHom (V.algebra Th hT) (V.algebra U hU) :=
    (actU.comp (B.normalMapHom f hfp)).comp τ
  have hτb : Function.Bijective τ := Function.bijective_iff_has_inverse.2
    ⟨actT, fun y => congrArg (fun g => g y) hτ', fun x => congrArg (fun g => g x) hτ⟩
  have hσ : Function.Bijective σ := by
    refine Function.Bijective.comp (g := fun z => actU (B.map f z)) ?_ hτb
    exact Function.Bijective.comp
      ⟨fun a b h => hV.act_injective hB U hU (congrArg Subtype.val h),
        IsNormalMap.toRange_surjective _ _⟩
      ⟨B.map_injective f, hB.map_surjective_of_range f hfp hfr⟩
  obtain ⟨Φ, hΦ, -, hΦr⟩ := (IsNormalMap.toRange SX.rep SX.rep_normal).exists_bijective_tensor
    ⟨fun a b h => SX.rep_injective (congrArg Subtype.val h),
      IsNormalMap.toRange_surjective _ _⟩ σ hσ
  let hΩ := isCyclicSeparating_tensorVector hξ hη
  let SM : StandardForm M := hΩ.standardForm.pullback Φ hΦ
  let ι : N.toStarSubalgebra → M.toStarSubalgebra := fun n => ⟨e n, hmem n n.2⟩
  have he1 : ∀ n : H →L[ℂ] H, e n * e 1 = e n := fun n => ContinuousLinearMap.ext fun u => by
    show W (n (Wc.adjoint (W (Wc.adjoint u)))) = W (n (Wc.adjoint u))
    rw [hWW]
  let K : κ' → (H →L[ℂ] HilbertTensor (lp (fun _ : κ => H) 2) V.space) := fun k => Wc ∘L R' k
  have hK : IsResolution K := IsResolution.of_hasSum fun u =>
    (hR'.hasSum_norm_sq u).congr_fun fun k => by
      show ‖W (R' k u)‖ ^ 2 = _
      rw [W.norm_map]
  obtain ⟨v, hvc, hv⟩ := exists_isometry_standardForm S₁ SM hK ι
    (fun n => Subtype.ext (comp_star_comp_adjoint Wc n))
    (fun n => Subtype.ext (he1 n))
    (fun k n u => by
      show W (R' k ((n : H →L[ℂ] H) u)) = W ((n : H →L[ℂ] H) (Wc.adjoint (W (R' k u))))
      rw [hWW]
      exact congrArg W (DFunLike.congr_fun (hNF n n.2 (r k)) u))
    (fun m hm => by
      obtain ⟨⟨y, hyF, hy⟩, -⟩ := hsl _ (hzA m hm) (hzf m hm)
      refine ⟨y, hgen y (fun c hc => hy.commute (fun k => (hCπ c hc _).symm)
        (fun k => (hCπ _ (hCs c hc) _).symm) (hz m hm c (Or.inl hc)).symm) hyF, fun u w => ?_⟩
      refine (hy u w).congr_fun fun k => ?_
      show ⟪W (R' k w), m (W (R' k u))⟫_ℂ = ⟪R' k w, Wc.adjoint (m (W (R' k u)))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl)
    (fun m hm h => by
      have hm2 : star m * m ∈ M := mul_mem (star_mem hm) hm
      have hZ := (hsl _ (hzA _ hm2) (hzf _ hm2)).2 fun k => ContinuousLinearMap.ext fun u => by
        show Wc.adjoint (star m (m (W (R' k u)))) = 0
        rw [show m (W (R' k u)) = 0 from h k u, map_zero, map_zero]
      refine ContinuousLinearMap.ext fun u => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      show ‖m (W ((1 : H →L[ℂ] H) (Wc.adjoint u)))‖ ^ 2 = 0
      rw [one_apply_eq_self, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have h0 : ⟪Wc.adjoint u, Wc.adjoint (star m (m (W (Wc.adjoint u))))⟫_ℂ = 0 := by
        rw [show Wc.adjoint (star m (m (W (Wc.adjoint u)))) = 0 from DFunLike.congr_fun hZ _,
          inner_zero_right]
      rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right] at h0
      exact (congrArg Complex.re h0).trans Complex.zero_re)
  -- the conjugations
  have hvJ : ∀ u, v (S₁.J u) = SM.J (v u) := fun u => by
    refine S₁.cone_induction (P := fun u => v (S₁.J u) = SM.J (v u))
      (isClosed_eq (v.continuous.comp S₁.J.continuous) (SM.J.continuous.comp v.continuous))
      (fun a b ha hb => by rw [map_add, map_add, map_add, map_add, ha, hb])
      (fun c a ha => by rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, ha])
      (fun a ha => by rw [S₁.J_of_mem_cone a ha, SM.J_of_mem_cone _ (hvc a ha)]) u
  -- the near half
  have hnT : ∀ x, V.act Gn hn x ∈ V.algebra Th hT := fun x =>
    Net.CircleRep.algebra_mono hn hT nT.1 nT.2 (V.act_mem_algebra Gn hn x)
  let zn : (B.alg Gn).Elements → M.toStarSubalgebra := fun x => rightFactor Q ⟨_, hnT x⟩
  have hΦn : ∀ x, ((Φ (zn x) : (spatialTensor SX.algebra (V.algebra U hU)).toStarSubalgebra) :
      HilbertTensor SX.space V.space →L[ℂ] HilbertTensor SX.space V.space) =
      HilbertTensor.map 1 (V.act Gn hn x) := fun x => by
    rw [show zn x = rightFactor Q ⟨_, hnT x⟩ from rfl, hΦr, ← rightAmp_eq_map]
    refine congrArg rightAmp ?_
    show V.act U hU (B.map f (τ ⟨V.act Gn hn x, hnT x⟩)) = V.act Gn hn x
    have hin : (⟨V.act Gn hn x, hnT x⟩ : (V.algebra Th hT).toStarSubalgebra) =
        actT (B.map (Interval.Emb.incl nT.1 nT.2) x) :=
      Subtype.ext (V.act_incl hn hT _ (fun _ => rfl) x).symm
    refine (congrArg (fun z => V.act U hU (B.map f z))
      ((congrArg τ hin).trans (congrArg (fun g : NormalStarAlgHom (B.alg Th).alg (B.alg Th).alg =>
        g (B.map (Interval.Emb.incl nT.1 nT.2) x)) hτ))).trans ?_
    show V.act U hU (B.map f (B.map (Interval.Emb.incl nT.1 nT.2) x)) = _
    rw [← B.map_comp, B.map_congr (f := f.comp (Interval.Emb.incl nT.1 nT.2))
      (g := Interval.Emb.incl nU.1 nU.2) hf₀]
    exact V.act_incl hn hU _ (fun _ => rfl) x
  have hv1 : ∀ u, v u = SM.rep (ι 1) (v u) := fun u => by
    have h := hv 1 u
    rwa [map_one, one_apply_eq_self] at h
  have hvn : ∀ x u, v (π (B.map (Interval.Emb.incl nJ.1 nJ.2) x) u) =
      HilbertTensor.map 1 (V.act Gn hn x) (v u) := fun x u => by
    refine (hv ⟨_, hNn x⟩ u).trans ?_
    have hι : ι ⟨_, hNn x⟩ = zn x * ι 1 := Subtype.ext <| ContinuousLinearMap.ext fun w => by
      show W (π (B.map (Interval.Emb.incl nJ.1 nJ.2) x) (Wc.adjoint w)) =
        rightAmp (V.act Gn hn x) (W ((1 : H →L[ℂ] H) (Wc.adjoint w)))
      rw [hWn, rightAmp_eq_map]
      rfl
    rw [hι, map_mul, mul_apply_eq_comp]
    exact (congrArg (SM.rep (zn x)) (hv1 u).symm).trans (DFunLike.congr_fun (hΦn x) (v u))
  -- the far half
  have hvf : ∀ x u, v (π (B.map (Interval.Emb.incl fJ.1 fJ.2) x) u) =
      HilbertTensor.map 1 (V.act Gf hf x) (v u) := fun x u => by
    obtain ⟨x', hx, hx'⟩ := hJ x
    rw [hx, hx', StandardSubspace.conjOp_apply]
    refine (hvJ _).trans ?_
    refine (congrArg SM.J ((hvn x' _).trans (congrArg (HilbertTensor.map (1 : SX.space →L[ℂ]
      SX.space) (V.act Gn hn x')) (hvJ u)))).trans ?_
    show hΩ.subspace.J (HilbertTensor.map (1 : SX.space →L[ℂ] SX.space) (V.act Gn hn x')
      (hΩ.subspace.J (v u))) = _
    refine (StandardSubspace.conjOp_apply hΩ.subspace _ _).symm.trans
      (congrArg (fun g : HilbertTensor SX.space V.space →L[ℂ] _ => g (v u))
      (HilbertTensor.ext fun a b => ?_))
    rw [StandardSubspace.conjOp_apply, J_tensorVector hξ hη hΩ, HilbertTensor.map_tensorVector,
      J_tensorVector hξ hη hΩ, HilbertTensor.map_tensorVector, one_apply_eq_self,
      StandardSubspace.J_J, StandardSubspace.conjOp_apply]
    rfl
  refine ⟨SX.space, inferInstance, inferInstance, inferInstance, SX.algebra, ξ, hξ, v, hvc, hvJ,
    fun x u => ?_, fun n hn' => ⟨Φ (ι ⟨n, hn'⟩), (Φ (ι ⟨n, hn'⟩)).2, fun u => hv ⟨n, hn'⟩ u,
      fun u => ?_, fun h x => ?_⟩⟩
  · -- the whole gluing arc
    let iG := Interval.Emb.incl gJ.1 gJ.2
    let p := π.comp (B.mapHom iG (Interval.Emb.isPreserving_incl _ _))
    let actG := IsNormalMap.toRange (V.act G hG) (V.act_normal G hG)
    let q := (rightAmpHom SX.space (V.algebra G hG)).comp actG.toStarAlgHom
    refine (DFunLike.congr_fun (Sector.comp_eq_of_generated (M := B.alg G) (π := p) (π' := q)
      (IsNormalMap.comp hπ (B.normalMapHom iG (Interval.Emb.isPreserving_incl _ _)))
      (IsNormalMap.comp (isNormalMap_rightAmp _) actG)
      (B.map_star (Interval.Emb.incl nG.1 nG.2)) (B.map_star (Interval.Emb.incl fG.1 fG.2))
      (hB.strongAdditivity _ _ (by rwa [Interval.Emb.range_incl, Interval.Emb.range_incl]))
      v.toContinuousLinearMap (fun y => ?_) (fun y => ?_) x) u).trans ?_
    · refine ContinuousLinearMap.ext fun w => ?_
      show v (π (B.map iG (B.map _ y)) w) = rightAmp (V.act G hG (B.map _ y)) (v w)
      rw [map_incl_incl nG gJ nJ, V.act_incl hn hG _ (fun _ => rfl), rightAmp_eq_map]
      exact hvn y w
    · refine ContinuousLinearMap.ext fun w => ?_
      show v (π (B.map iG (B.map _ y)) w) = rightAmp (V.act G hG (B.map _ y)) (v w)
      rw [map_incl_incl fG gJ fJ, V.act_incl hf hG _ (fun _ => rfl), rightAmp_eq_map]
      exact hvf y w
    · show rightAmp (V.act G hG x) (v u) = _
      rw [rightAmp_eq_map]
      rfl
  · refine (hv (star ⟨n, hn'⟩) u).trans ?_
    rw [show ι (star ⟨n, hn'⟩) = star (ι ⟨n, hn'⟩) from
      Subtype.ext (comp_star_comp_adjoint Wc n)]
    show ((Φ (star (ι ⟨n, hn'⟩)) : (spatialTensor SX.algebra (V.algebra U hU)).toStarSubalgebra) :
      HilbertTensor SX.space V.space →L[ℂ] HilbertTensor SX.space V.space) (v u) = _
    rw [map_star Φ.toStarAlgHom]
    rfl
  · have hcm : zn x * ι ⟨n, hn'⟩ = ι ⟨n, hn'⟩ * zn x := Subtype.ext <| by
      show rightAmp (V.act Gn hn x) * e n = e n * rightAmp (V.act Gn hn x)
      rw [rightAmp_eq_map]
      refine he (hWn x) (fun v => ?_) n (h x)
      rw [← map_star, ← B.map_star, hWn, star_map, star_one, map_star]
    have h2 := congrArg (fun z =>
      ((Φ z : (spatialTensor SX.algebra (V.algebra U hU)).toStarSubalgebra) :
        HilbertTensor SX.space V.space →L[ℂ] HilbertTensor SX.space V.space)) hcm
    simp only [map_mul Φ.toStarAlgHom, MulMemClass.coe_mul, hΦn] at h2
    exact h2

end FieldTheoryResults.ConformalNets
