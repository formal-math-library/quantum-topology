/-
Simplices of bands over a surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandGraph
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.UnitFaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Surfaces
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.FusionFieldTheory.Closed.FamilyBordism
import Canon.Lemmas.FusionFieldTheory.Closed.TangentContinuity
import Canon.Lemmas.Manifold.TimeDerivative

/-!
# Bands as simplices of bordisms

A smooth family of embeddings of the product of a closed surface with a line, strictly between
the intervals of the first two directions and with the height running affinely over the last
interval, is proper over time and height, so its part over the open unit interval is a simplex of
embedded bordisms. A continuous family of injective linear maps of the tangent spaces to the
fibres of a bundle structures it, and the graph of that structure is the graph of the band.

## Main results

* `FusionFieldTheory.exists_bandSimplex`: **the simplex of a band.**
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {r l : ℕ}

/-- **The simplex of a band.** See the module's doc. -/
theorem exists_bandSimplex (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l)
    (J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ))
    (hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) ∞ (fun q : (Fin l → ℝ) × (S × ℝ) => J q.1 q.2))
    (hinj : ∀ t, Function.Injective (J t))
    (hd : ∀ t p, Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 3 → ℝ)) (J t) p))
    (hbdd : Bornology.IsBounded (range fun q : (Fin l → ℝ) × (S × ℝ) => (J q.1 q.2).1))
    (hbtw : ∀ t p, ∀ i : Fin 3, (i : ℕ) < 2 → (I i).b 0 (timePoint t) < (J t p).2 i ∧
      (J t p).2 i < (I i).a (Fin.last _) (timePoint t))
    (hh : ∀ t x u, (J t (x, u)).2 2 =
      (1 - u) * (I 2).a 0 (timePoint t) + u * (I 2).b (Fin.last _) (timePoint t))
    (g : (Fin l → ℝ) × (S × ℝ) → X) (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q))
    (hA : Continuous fun z : (Fin l → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (z.1, z.2.1)) (A (z.1, z.2.1) z.2.2))
    (hker : ∀ q w, A q w = 0 → w = 0) :
    ∃ σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌,
      σ.1.1 = I ∧ σ.1.2 0 = bandGraph J g A ∧ IsBetween σ := by
  let P := (Fin l → ℝ) × (S × ℝ)
  let V := (Fin r → ℝ) × (Fin 3 → ℝ)
  let a : (Fin l → ℝ) → ℝ := fun t => (I 2).a 0 (timePoint t)
  let b : (Fin l → ℝ) → ℝ := fun t => (I 2).b (Fin.last _) (timePoint t)
  have htc : Continuous (timePoint (l := l)) := contDiff_timePoint.continuous.subtype_mk _
  have hac : Continuous a := ((I 2).continuous_a 0).comp htc
  have hbc : Continuous b := ((I 2).continuous_b (Fin.last _)).comp htc
  have hab : ∀ t, a t < b t := fun t =>
    ((I 2).lt 0 _).trans_le ((I 2).b_mono _ _ (Fin.le_last _) _)
  -- the family is closedly embedded
  let e : P → Ambient r 3 l := fun q => (familyPoint J q).toAmbient
  have hec : Continuous e := (continuous_fst.comp hJ.continuous).prodMk
    ((continuous_snd.comp hJ.continuous).prodMk
      (contDiff_timePoint.continuous.comp continuous_fst))
  have einj : Function.Injective e := fun p q h => by
    have h1 : p.1 = q.1 := funext fun i => by
      simpa [e, familyPoint, timePoint, Total.toAmbient] using
        congrFun (congrArg (fun z : Ambient r 3 l => z.2.2) h) i.succ
    refine Prod.ext h1 (hinj p.1 ?_)
    have h2 : ((J p.1 p.2).1, (J p.1 p.2).2) = ((J q.1 q.2).1, (J q.1 q.2).2) :=
      Prod.ext (congrArg (fun z : Ambient r 3 l => z.1) h)
        (congrArg (fun z : Ambient r 3 l => z.2.1) h)
    rw [h1] at h2 ⊢
    exact h2
  let Λ : ((Fin l → ℝ) × ℝ) ≃ₜ ((Fin l → ℝ) × ℝ) :=
    { toFun := fun z => (z.1, (1 - z.2) * a z.1 + z.2 * b z.1)
      invFun := fun z => (z.1, (z.2 - a z.1) / (b z.1 - a z.1))
      left_inv := fun z => Prod.ext rfl (by
        have := sub_ne_zero.2 (hab z.1).ne'
        field_simp
        ring)
      right_inv := fun z => Prod.ext rfl (by
        have := sub_ne_zero.2 (hab z.1).ne'
        field_simp
        ring)
      continuous_toFun := continuous_fst.prodMk (((continuous_const.sub continuous_snd).mul
        (hac.comp continuous_fst)).add (continuous_snd.mul (hbc.comp continuous_fst)))
      continuous_invFun := continuous_fst.prodMk ((continuous_snd.sub
        (hac.comp continuous_fst)).div ((hbc.comp continuous_fst).sub (hac.comp continuous_fst))
          fun z => sub_ne_zero.2 (hab z.1).ne') }
  let ψ : Ambient r 3 l →L[ℝ] (Fin l → ℝ) × ℝ :=
    ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
      ((ContinuousLinearMap.proj 2).comp ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)))
  have hψ : ψ ∘ e = Λ ∘ fun q : P => (q.1, q.2.2) := funext fun q => by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [ψ, e, Λ, familyPoint, timePoint, Total.toAmbient]
    · exact hh q.1 q.2.1 q.2.2
  have hemb : IsClosedEmbedding e := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap hec einj ?_
    refine (isProperMap_of_comp_of_t2 hec ψ.continuous ?_).isClosedMap
    rw [hψ]
    exact Λ.isProperMap.comp (isProperMap_id.prodMap isProperMap_snd_of_compactSpace)
  -- the simplex of bordisms
  have hbox : ∀ q : P, (familyPoint J q).2 ∈ boxFamily I ↔ q.2.2 ∈ Ioo (0 : ℝ) 1 := by
    intro q
    have h2 : (J q.1 q.2).2 2 = (1 - q.2.2) * a q.1 + q.2.2 * b q.1 := hh q.1 q.2.1 q.2.2
    have hlt := hab q.1
    constructor
    · intro hq
      obtain ⟨h3, h4⟩ := hq 2
      change a q.1 < (J q.1 q.2).2 2 at h3
      change (J q.1 q.2).2 2 < b q.1 at h4
      constructor <;> nlinarith
    · intro hu i
      obtain ⟨h3, h4⟩ := hu
      by_cases hi : i = 2
      · subst hi
        change a q.1 < (J q.1 q.2).2 2 ∧ (J q.1 q.2).2 2 < b q.1
        constructor <;> nlinarith
      · have hi' : (i : ℕ) < 2 := by
          have := i.2
          have : (i : ℕ) ≠ 2 := fun h => hi (Fin.ext h)
          omega
        exact ⟨((I i).lt 0 _).trans (hbtw q.1 q.2 i hi').1,
          (hbtw q.1 q.2 i hi').2.trans ((I i).lt (Fin.last _) _)⟩
  have hJt : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hup : ∀ t (p : S × ℝ),
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) (J t) p
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).2 2 = b t - a t := by
    intro t p
    let ρ : V →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ _ _)
    have hρ : ρ ∘ J t = (fun u : ℝ => a t + u * (b t - a t)) ∘ Prod.snd := funext fun z => by
      change (J t z).2 2 = _
      rw [show (J t z).2 2 = (1 - z.2) * a t + z.2 * b t from hh t z.1 z.2]
      simp only [comp_apply]
      ring
    have hφ : HasFDerivAt (fun u : ℝ => a t + u * (b t - a t))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b t - a t)) p.2 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b t - a t)).hasFDerivAt.const_add (a t)
    have hm := (hφ.hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) p)).mfderiv
    refine ((Manifold.mfderiv_clm_comp_apply ρ ((hJt t).mdifferentiableAt (by simp))
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).symm.trans ?_)
    rw [hρ, hm]
    exact one_smul ℝ (b t - a t)
  obtain ⟨τ, hτI, hτM, hfe, hvert⟩ := exists_pBordSimplex_of_isClosedEmbedding
    (IM := (𝓡 2).prod 𝓘(ℝ, ℝ)) (n := 3) (by simp) I J hJ hemb hd hbdd
    (fun q hq => absurd (BoundarylessManifold.isInteriorPoint (x := q.2))
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.not.2 (not_not.2 hq)))
    fun t p hp i j h1 h2 w => by
      by_cases hi : i = 2
      · subst hi
        refine ⟨((w 2 / (b t - a t)) • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 2) × ℝ), fun i' hi' => ?_⟩
        obtain rfl : i' = 2 := le_antisymm (Fin.le_last i') hi'
        refine (congrArg (fun z : V => z.2 2) (map_smul _ _ _)).trans ?_
        refine (congrArg (fun c : ℝ => (w 2 / (b t - a t)) * c) (hup t p)).trans ?_
        exact div_mul_cancel₀ _ (sub_ne_zero.2 (hab t).ne')
      · have hi' : (i : ℕ) < 2 := by
          have := i.2
          have : (i : ℕ) ≠ 2 := fun h => hi (Fin.ext h)
          omega
        have hj : (j : ℕ) = 0 ∨ (j : ℕ) = surfaceSteps i := by
          have hs : surfaceSteps i = 1 := by
            fin_cases i <;> first
              | rfl
              | exact absurd hi' (by norm_num)
          have := j.2
          omega
        rcases hj with hj | hj
        · obtain rfl : j = 0 := Fin.ext hj
          exact absurd h2 (not_le.2 (hbtw t p i hi').1)
        · obtain rfl : j = Fin.last _ := Fin.ext hj
          exact absurd h1 (not_le.2 (hbtw t p i hi').2)
  -- the points of the simplex and their vertical vectors
  let B : Set P := {q | (familyPoint J q).2 ∈ boxFamily I}
  let φ : B ≃ₜ τ.M := (hfe.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe, hτM]))
  have hφ : ∀ y : τ.M, familyPoint J (φ.symm y).1 = y := fun y =>
    congrArg Subtype.val (φ.apply_symm_apply y)
  let D : P → EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] V := fun q =>
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) (J q.1) q.2).toLinearMap
  have hD : ∀ q, Function.Injective (D q) := fun q => hd q.1 q.2
  let base : τ.M → X := fun y => g (φ.symm y).1
  have hfin : ∀ x, finrank ℝ (E x) = 3 := fun x =>
    ((trivializationAt (EuclideanSpace ℝ (Fin 3)) E x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ _ x)).finrank_eq.trans finrank_euclideanSpace_fin
  have hvD : ∀ q ∈ B, verticalSpace τ.M (familyPoint J q) = LinearMap.range (D q) := hvert
  let vec : ∀ y : τ.M, verticalSpace τ.M y ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := fun y =>
    (LinearEquiv.ofEq _ _ ((congrArg (verticalSpace τ.M) (hφ y)).symm.trans
      (hvD _ (φ.symm y).2))).trans (LinearEquiv.ofInjective (D _) (hD _)).symm
  have hvec : ∀ y u, D (φ.symm y).1 (vec y u) = u := fun y u =>
    congrArg Subtype.val ((LinearEquiv.ofInjective (D (φ.symm y).1) (hD _)).apply_symm_apply _)
  let triv : ∀ y : τ.M, verticalSpace τ.M y ≃ₗ[ℝ] E (base y) := fun y =>
    have : FiniteDimensional ℝ (E (base y)) :=
      Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    (vec y).trans (LinearEquiv.ofInjectiveOfFinrankEq (A _)
      ((injective_iff_map_eq_zero _).2 fun w hw => hker _ w hw) (by rw [hfin]; simp))
  -- continuity of the tangent vectors
  let pt : verticalBundle τ.M → P := fun z => (φ.symm ⟨z.1.1, z.2.1⟩).1
  have hpt : Continuous pt := (continuous_subtype_val.comp φ.symm.continuous).comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  let L : ∀ q : P, TangentSpace (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) q →ₗ[ℝ]
      V × (Fin l → ℝ) := fun q =>
    (mfderiv (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, V)
      (fun p : P => J p.1 p.2) q).toLinearMap.prod (LinearMap.fst ℝ _ _)
  have hL0 : ∀ (q : P) (v : EuclideanSpace ℝ (Fin 2) × ℝ),
      L q ((0 : Fin l → ℝ), v) = (D q v, 0) := fun q v => Prod.ext
    ((mfderiv_prod_eq_add_apply (hJ.mdifferentiableAt (by simp))).trans
      ((congrArg (· + _) (map_zero _)).trans (zero_add _))) rfl
  have hL : ∀ q, Function.Injective (L q) := fun q => (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨w₁, w₂⟩ := w
    obtain rfl : w₁ = 0 := congrArg Prod.snd hw
    have h2 : D q w₂ = 0 := congrArg Prod.fst ((hL0 q w₂).symm.trans hw)
    exact Prod.ext rfl ((injective_iff_map_eq_zero _).1 (hD q) w₂ h2)
  have hLc : Continuous fun ξ : TangentBundle (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) P =>
      L ξ.1 ξ.2 :=
    ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).comp
      (hJ.continuous_tangentMap (by simp))).prodMk
      ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin l → ℝ)).continuous).comp
        ((contMDiff_fst (I := 𝓘(ℝ, Fin l → ℝ)) (J := (𝓡 2).prod 𝓘(ℝ, ℝ)) (n := ∞)
          ).continuous_tangentMap (by simp)) |>.congr fun ξ =>
            congrArg (fun F => F ξ.2) mfderiv_fst)
  have htan : Continuous fun z : verticalBundle τ.M =>
      (⟨(pt z).2, vec ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩⟩ :
        TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) := by
    have h := continuous_mk_of_comp_injective hL hLc hpt
      (v := fun z => ((0 : Fin l → ℝ), vec ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩))
      (((continuous_snd.comp continuous_subtype_val).prodMk continuous_const).congr fun z =>
        ((hL0 (pt z) _).trans (congrArg (fun w : V => (w, (0 : Fin l → ℝ)))
          (hvec ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩))).symm)
    refine (((contMDiff_snd (I := 𝓘(ℝ, Fin l → ℝ)) (J := (𝓡 2).prod 𝓘(ℝ, ℝ)) (n := ∞)
      ).continuous_tangentMap (by simp)).comp h).congr fun z => ?_
    exact congrArg (TotalSpace.mk (pt z).2)
      (DFunLike.congr_fun (mfderiv_snd (x := pt z)) _)
  have hcont : Continuous fun z : verticalBundle τ.M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (base ⟨z.1.1, z.2.1⟩)
        (triv ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩) :=
    (hA.comp ((continuous_fst.comp hpt).prodMk htan)).congr fun z => rfl
  have hbase : Continuous base := by
    have h0 : Continuous fun y : τ.M => (⟨((y : Total r 3 l), 0), y.2, Submodule.zero_mem _⟩ :
        verticalBundle τ.M) := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) E).comp (hcont.comp h0))
  let σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E r 3 3 surfaceSteps l :=
    StrSimplex.ofContinuous τ base hbase triv hcont
  have hG : σ.graphInf = bandGraph J g A := by
    ext z
    constructor
    · rintro ⟨⟨⟨p, w⟩, hp, hw⟩, rfl⟩
      refine ⟨(φ.symm ⟨p, hp⟩).1, (hbox _).1 (φ.symm ⟨p, hp⟩).2, vec ⟨p, hp⟩ ⟨w, hw⟩,
        Prod.ext (Prod.ext (congrArg Total.toInf (hφ ⟨p, hp⟩)) ?_) rfl⟩
      exact congrArg (extendZeroProd r 3) (hvec ⟨p, hp⟩ ⟨w, hw⟩)
    · rintro ⟨q, hq, w, rfl⟩
      have hqB : (familyPoint J q).2 ∈ boxFamily I := (hbox q).2 hq
      have hy : familyPoint J q ∈ τ.M := hτM.ge (mem_image_of_mem _ hqB)
      have hu : D q w ∈ verticalSpace τ.M (familyPoint J q) := (hvert q hqB).ge ⟨w, rfl⟩
      refine ⟨⟨(familyPoint J q, D q w), hy, hu⟩, Prod.ext rfl ?_⟩
      have hq' : (φ.symm ⟨_, hy⟩).1 = q :=
        congrArg Subtype.val (φ.symm_apply_apply ⟨q, hqB⟩)
      have key : ∀ (q' : P) (w' : EuclideanSpace ℝ (Fin 2) × ℝ), q' = q → D q' w' = D q w →
          (⟨g q', A q' w'⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨g q, A q w⟩ := by
        rintro q' w' rfl h
        rw [hD q' h]
      exact key _ _ hq' (hvec _ _)
  refine ⟨⟨(I, fun _ => bandGraph J g A), ⟨r, fun _ => ⟨σ, hτI, hG⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, rfl, ?_⟩
  rintro _ ⟨z, ⟨q, -, w, rfl⟩, rfl⟩ i hi
  exact hbtw q.1 q.2 i hi

end FusionFieldTheory
