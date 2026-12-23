/-
The intersection form of a double cover of the ball branched along a pushed-in spanning surface.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleHalfSpace
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Lemmas.GordonLitherland.Branched.ConeHom
import Canon.Lemmas.GordonLitherland.Branched.DiscClass
import Canon.Lemmas.GordonLitherland.Branched.EmbeddedLoop
import Canon.Lemmas.GordonLitherland.Branched.LoopCycles
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.LinkingDetection
import Canon.Manifold.BranchedDoubleCoverBall

/-!
# The intersection form of the branched double cover

For a double cover of the ball branched along a pushed-in spanning surface, connected or not, the
cone classes are the second homology, every class has a dual cocycle with a prescribed linking
number on each disc, and the intersection form is the Gordon–Litherland form.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology Filter

noncomputable section

namespace Knot.GordonLitherland

open Manifold.IsHomologyIntersectionForm Knot.IsGordonLitherlandForm FurtherTheorems.GordonLitherland

/-- The closed curve of `ℝ³` under a curve of a subset. -/
def curveOf {F : Set E3} (a : C(Circle, F)) : C(ℝ, E3) :=
  ⟨fun t => (a (Circle.exp t) : E3), by fun_prop⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] {o : Manifold.Orientation (𝓡∂ 4) M} {π : M → E4}
  {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {f : E3 → ℝ}
  (D : BranchFrame F L.carrier f π)

/-- **The intersection form from the pieces.**  If the cone classes are all of the second
homology, the sheet cocycles and the pushed cochains have their values on the cone classes and on
the discs, and the doubled discs give twice a cone class, then the intersection form exists, is
unique, and is the Gordon–Litherland form, which is therefore symmetric. -/
theorem exists_addEquiv_form [T2Space M] [CompactSpace M] (hF : L.IsSpanningSurface F)
    (hbd : (𝓡∂ 4).boundary M ⊆ π ⁻¹' sphere 0 1)
    {G : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}
    (hG : IsGordonLitherlandForm F G)
    (hsurjS : ∀ x : singularChain M 2, singularChainBoundary M 2 x = 0 →
      ∃ a, singularChainBoundary F 1 a = 0 ∧ D.IsConeClass a (cycleClass ℤ
        (singularChainComplexB ℤ M) 2 ((singularChainLinearEquivFinsupp ℤ M 2).symm x)))
    (hsheet : ∀ K : Link (𝓡 3) E3 1, (∀ t, K 0 t ∉ F) → ∀ i : Fin 2,
      ∃ φ : singularCocyclesB ℤ M ℤ 2,
        (∀ b : C(Circle, F), ContDiff ℝ ∞ (curveOf b) → ∀ y,
          D.IsConeClass
            (Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop b)) 1) y →
          singularCocycleEval ℤ 2 φ y =
            (-1) ^ (i : ℕ) * curveLinkingNumber (K 0) (curveOf b)) ∧
        ∀ r < (1 : ℝ), ∀ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
          ∀ μ : singularChain M (2 + 2), Manifold.IsFundamentalCycle o μ →
          ∀ (x : C(ℝ, E3)), (∀ t, x t = K 0 t) → ∀ c, IsDisc F f x c →
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ.1 α) μ =
              Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) c))
    (hpush : ∀ b : C(Circle, F), ContDiff ℝ ∞ (curveOf b) → (∀ z, (b z : E3) ∉ L.carrier) →
      ∃ r < (1 : ℝ), ∃ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
        ∀ x : C(ℝ, E3), ContDiff ℝ ∞ x → Function.Periodic x (2 * Real.pi) → (∀ t, x t ∉ F) →
          ∀ c, IsDisc F f x c →
            Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) c) =
              curveLinkingNumber (curveOf b) x)
    (hdouble : ∀ (b : C(Circle, F)), ContDiff ℝ ∞ (curveOf b) →
      (∀ z, (b z : E3) ∉ L.carrier) →
      ∀ ν, IsTransferLinkingNumber.IsNormalAlong F (curveOf b) ν → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∃ zp zm : C(ℝ, E3), (⇑zp = fun t => curveOf b (2 * t) + ε • ν (2 * t)) ∧
          (⇑zm = fun t => curveOf b (2 * t) - ε • ν (2 * t)) ∧
          IsLoopIn Fᶜ zp ∧ IsLoopIn Fᶜ zm ∧
          ∀ r < (1 : ℝ), ∀ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
            ∀ cp cm, IsDisc F f zp cp → IsDisc F f zm cm → ∀ (c : singularChain _ 2),
              singularChainBoundary (coneDomain F f) 2 c = singularChainPush 1 D.pushMap
                (Finsupp.single (SingularSimplex.ofPath (FundamentalGroup.circleLoop b)) 1) →
              Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 0) cp) -
                  Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) cm) =
                2 * Finsupp.linearCombination ℤ α (D.lift c)) :
    ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      Manifold.IsHomologyIntersectionForm o Q ∧
      (∀ Q', Manifold.IsHomologyIntersectionForm o Q' → Q' = Q) ∧
      G.IsSymm ∧
      ∃ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F)) ≃+
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
        ∀ a b, Q (φ a) (φ b) = G a b := by
  have := Manifold.secondCountableTopology_of_halfSpace (M := M) 4
  obtain ⟨φ, hφ⟩ := D.exists_coneHom
  -- loops carrying a basis, and their cones
  obtain ⟨m, v, b, hb, hbC, hv⟩ := exists_loop_basis hF
  replace hb : ∀ i, ContDiff ℝ ∞ (curveOf (b i)) := hb
  have hper : ∀ i, Function.Periodic (curveOf (b i)) (2 * Real.pi) := fun i t => by
    simp [curveOf, Circle.exp_add, Circle.exp_two_pi]
  choose y cone hcone hy using fun i =>
    D.exists_isConeClass (singularChainBoundary_single_circleLoop (b i))
  have hφv : ∀ i, φ (v i) = cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm (D.lift (cone i))) := fun i => by
    rw [hv, curveClass_eq_cycleClass]
    exact hφ _ _ (singularChainBoundary_single_circleLoop (b i)) ⟨cone i, hcone i, rfl⟩
  -- linking numbers
  obtain ⟨lk, hlk, hlk0⟩ := exists_linkingHom hF
  have hω : ∀ z, IsLoopIn Fᶜ z → ∀ i, lk z (v i) = curveLinkingNumber (curveOf (b i)) z :=
    fun z hz i => by rw [hv]; exact hlk z hz (b i) (hb i)
  -- a closed curve off the surface moves to an embedded one
  have hemb : ∀ z, IsLoopIn Fᶜ z → ∃ K : Link (𝓡 3) E3 1, IsLoopIn Fᶜ (K 0) ∧
      (∀ t, segment ℝ (z t) (K 0 t) ⊆ Fᶜ) ∧ lk z = lk (K 0) := by
    intro z hz
    obtain ⟨K, hK⟩ := exists_link_segment_subset hF.1.isClosed.isOpen_compl hz.contDiff.continuous
      hz.periodic hz.mem
    have hK' : IsLoopIn Fᶜ (K 0) :=
      ⟨K.contDiff 0, K.periodic 0, fun t => hK t (right_mem_segment ℝ _ _)⟩
    refine ⟨K, hK', hK, v.ext fun i => ?_⟩
    have hbi : ∀ t, (curveOf (b i) t) ∈ F := fun t => (b i _).2
    have hne : ∀ w, IsLoopIn Fᶜ w → ∀ s t, curveOf (b i) s ≠ w t := fun w hw s t he =>
      hw.mem t (he ▸ hbi s)
    rw [hω _ hz, hω _ hK', curveLinkingNumber_symm ((hb i).of_le ENat.LEInfty.out)
      (hz.contDiff.of_le ENat.LEInfty.out) (hne z hz),
      curveLinkingNumber_symm ((hb i).of_le ENat.LEInfty.out)
      (hK'.contDiff.of_le ENat.LEInfty.out) (hne _ hK')]
    refine curveLinkingNumber_eq_of_homotopy (F := (range (curveOf (b i)))ᶜ)
      (H := fun s t => (1 - s) • z t + s • K 0 t)
      ⟨hz.contDiff, hz.periodic, fun t ⟨s, hs⟩ => hne z hz s t hs⟩
      ⟨hK'.contDiff, hK'.periodic, fun t ⟨s, hs⟩ => hne _ hK' s t hs⟩
      ⟨hb i, hper i, fun t h => h (mem_range_self t)⟩
      (by
        have h1 := hz.contDiff.continuous
        have h2 := hK'.contDiff.continuous
        fun_prop)
      (fun s hs t _ ⟨u, hu⟩ => hK t ⟨_, _, sub_nonneg.2 hs.2, hs.1, sub_add_cancel _ _, rfl⟩
        (show (1 - s) • z t + s • K 0 t ∈ F from hu ▸ hbi u))
      (fun s _ => ?_) (fun t _ => by simp) (fun t _ => by simp)
    rw [← zero_add (2 * Real.pi), hz.periodic, hK'.periodic]
  -- the value of the sheet cocycles on the cone classes
  have hsheet' : ∀ (K : Link (𝓡 3) E3 1), IsLoopIn Fᶜ (K 0) → ∀ i : Fin 2,
      ∃ ψ : singularCocyclesB ℤ M ℤ 2,
        (∀ x, singularCocycleEval ℤ 2 ψ (φ x) = (-1) ^ (i : ℕ) * lk (K 0) x) ∧
        ∀ r < (1 : ℝ), ∀ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
          ∀ μ : singularChain M (2 + 2), Manifold.IsFundamentalCycle o μ →
          ∀ (x : C(ℝ, E3)), (∀ t, x t = K 0 t) → ∀ c, IsDisc F f x c →
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 ψ.1 α) μ =
              Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap i) c) := by
    intro K hK i
    obtain ⟨ψ, h1, h2⟩ := hsheet K hK.mem i
    refine ⟨ψ, LinearMap.congr_fun (f := (singularCocycleEval ℤ 2 ψ).comp φ)
      (g := (-1) ^ (i : ℕ) • lk (K 0)) (v.ext fun j => ?_), h2⟩
    rw [LinearMap.comp_apply, LinearMap.smul_apply, h1 _ (hb j) _ ⟨_, hcone j, hφv j⟩, hω _ hK,
      curveLinkingNumber_symm ((hb j).of_le ENat.LEInfty.out)
        (hK.contDiff.of_le ENat.LEInfty.out) fun s t he => hK.mem t (he ▸ (b j _).2), smul_eq_mul]
  -- linking numbers with links off the surface detect the classes
  have hdetect : ∀ x, (∀ K : Link (𝓡 3) E3 1, IsLoopIn Fᶜ (K 0) → lk (K 0) x = 0) → x = 0 :=
    fun x hx => hlk0 x fun z hz => by
      obtain ⟨K, hK, -, hKe⟩ := hemb z hz
      rw [hKe, hx K hK]
  have hdisc : ∀ x : C(ℝ, E3), IsLoopIn Fᶜ x → ∃ c, IsDisc F f x c := fun x hx =>
    D.exists_isDisc hx.periodic hx.mem
  have hlink : ∀ (K : Link (𝓡 3) E3 1), IsLoopIn Fᶜ (K 0) →
      IsLoopIn Fᶜ (⟨K 0, (K.contDiff 0).continuous⟩ : C(ℝ, E3)) := fun K hK => hK
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x hx =>
    hdetect x fun K hK => by
      obtain ⟨ψ, h1, -⟩ := hsheet' K hK 0
      simpa [hx] using (h1 x).symm
  have hsurj : Function.Surjective φ := fun x => by
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass ℤ 2 x
    obtain ⟨a, ha, hy⟩ := hsurjS _ (singularChainBoundary_eq_zero_of_isCycle z hz)
    exact ⟨_, (hφ a _ ha hy).trans (by rw [LinearEquiv.symm_apply_apply])⟩
  -- dual cocycles
  have hmono : ∀ {r s : ℝ}, r ≤ s → relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2 ≤
      relativeCocycles ℤ M ℤ (π ⁻¹' {y | s < ‖y‖}) 2 := fun hrs α hα =>
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => mem_relativeCochains_iff_forall.1 hα.1 σ
      fun t => hrs.trans_lt (hσ t), hα.2⟩
  have hdual : ∀ x, ∃ r < (1 : ℝ), ∃ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
      ∀ z : C(ℝ, E3), IsLoopIn Fᶜ z → ∀ c, IsDisc F f z c →
        Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) c) = lk z x := fun x => by
    induction v.mem_span x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨r, hr, α, hα, h⟩ := hpush (b i) (hb i) (hbC i)
      exact ⟨r, hr, α, hα, fun z hz c hc =>
        (h z hz.contDiff hz.periodic hz.mem c hc).trans (hω z hz i).symm⟩
    | zero => exact ⟨0, one_pos, 0, zero_mem _, fun z _ c _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr, α, hα, h⟩ := hx
      obtain ⟨s, hs, β, hβ, h'⟩ := hy
      exact ⟨max r s, max_lt hr hs, α + β,
        add_mem (hmono (le_max_left r s) hα) (hmono (le_max_right r s) hβ), fun z hz c hc => by
          rw [linearCombination_add_fun, h z hz c hc, h' z hz c hc, map_add]⟩
    | smul k x _ hx =>
      obtain ⟨r, hr, α, hα, h⟩ := hx
      exact ⟨r, hr, k • α, Submodule.smul_mem _ k hα, fun z hz c hc => by
        rw [linearCombination_zsmul_fun, h z hz c hc]
        exact ((lk z).map_smul k x).symm⟩
  choose r hr α hα hαdisc using hdual
  have hαbd : ∀ x, α x ∈ relativeCocycles ℤ M ℤ ((𝓡∂ 4).boundary M) 2 := fun x =>
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => mem_relativeCochains_iff_forall.1 (hα x).1 σ
      fun t => show r x < ‖π _‖ by
        rw [mem_sphere_zero_iff_norm.1 (hbd (hσ t))]; exact hr x, (hα x).2⟩
  have hcap : ∀ μ : singularChain M (2 + 2), Manifold.IsFundamentalCycle o μ → ∀ x,
      IsCapClass μ (α x) (φ (-x)) := fun μ hμ x => by
    obtain ⟨y, hy⟩ := exists_isCapClass (p := 2) (q := 2) (hαbd x) hμ.2.1
    obtain ⟨w, rfl⟩ := hsurj y
    suffices x + w = 0 by rwa [neg_eq_of_add_eq_zero_right this]
    refine hdetect _ fun K hK => ?_
    obtain ⟨ψ, h1, h2⟩ := hsheet' K hK 1
    obtain ⟨c, hc⟩ := hdisc _ (hlink K hK)
    have h3 := (hy.eq_singularCocycleEval ψ).symm.trans
      (h2 _ (hr x) _ (hα x) μ hμ _ (fun _ => rfl) c hc)
    rw [h1, hαdisc x _ (hlink K hK) c hc] at h3
    rw [map_add]
    simp only [Fin.val_one, pow_one, ContinuousMap.coe_mk] at h3
    linarith
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_halfSpace (m := 2) o
  have hall : ∀ μ : singularChain M (2 + 2), Manifold.IsFundamentalCycle o μ → ∀ x,
      ∃ β : relativeCocycles ℤ M ℤ ((𝓡∂ 4).boundary M) 2, IsCapClass μ β.1 x := fun μ hμ x => by
    obtain ⟨x, rfl⟩ := hsurj x
    exact ⟨⟨α (-x), hαbd _⟩, by simpa using hcap μ hμ (-x)⟩
  obtain ⟨Q, hQ, huniq⟩ := Manifold.existsUnique_isHomologyIntersectionForm_halfSpace o hall
  have hrig : ∀ μ μ' : singularChain M (2 + 2), Manifold.IsFundamentalCycle o μ →
      Manifold.IsFundamentalCycle o μ' → ∃ v ∈ singularChainsIn M ((𝓡∂ 4).boundary M) (2 + 2),
        ∃ w : singularChain M (2 + 2 + 1),
          singularChainBoundary M (2 + 2 + 1) w = μ - μ' - v := fun μ μ' h h' =>
    h.exists_boundary_eq_sub_sub_halfSpace h'
  have hQφ : ∀ x j, Q (φ x) (φ (v j)) =
      -Finsupp.linearCombination ℤ (α x) (D.lift (cone j)) := fun x j => by
    have h1 := Manifold.IsHomologyIntersectionForm.apply_eq_singularCocycleEval hrig hQ hμ
      (α := ⟨α x, hαbd x⟩) (hcap μ hμ x) (φ (v j))
    rw [map_neg, map_neg, LinearMap.neg_apply] at h1
    rw [← neg_neg (Q (φ x) (φ (v j))), h1, hφv j]
    exact congrArg Neg.neg (kronecker_mk_cycleClass_symm ⟨α x, (hα x).2⟩ _
      (D.boundary_lift (hcone j)))
  -- the discs in the first sheet
  have hdisc0 : ∀ x (z : C(ℝ, E3)), IsLoopIn Fᶜ z → ∀ c, IsDisc F f z c →
      Finsupp.linearCombination ℤ (α x) (singularChainPush 2 (D.sheetMap 0) c) = -lk z x :=
    fun x z hz c hc => by
      obtain ⟨K, hK, hseg, hKe⟩ := hemb z hz
      obtain ⟨c', hc'⟩ := hdisc _ (hlink K hK)
      obtain ⟨ψ, h1, h2⟩ := hsheet' K hK 0
      rw [D.linearCombination_disc_eq_of_segment 0 (hr x) (hα x) hz.periodic
        (x' := ⟨K 0, (K.contDiff 0).continuous⟩) hK.periodic hseg hc hc',
        ← h2 _ (hr x) _ (hα x) μ hμ _ (fun _ => rfl) c' hc',
        (hcap μ hμ x).eq_singularCocycleEval ψ, h1, hKe]
      simp
  have hval : Q.comp φ φ = G := LinearMap.BilinForm.ext_basis v fun i j => by
    have hgl := hG.2 (b i) (b j) (hb i) (hb j)
    rw [← hv, ← hv] at hgl
    obtain ⟨ν, hν, hev⟩ := hgl
    obtain ⟨ε, ⟨zp, zm, hzp, hzm, hp, hm, hd⟩, he⟩ :=
      ((hdouble (b j) (hb j) (hbC j) ν hν).and hev).exists
    obtain ⟨cp, hcp⟩ := hdisc zp hp
    obtain ⟨cm, hcm⟩ := hdisc zm hm
    have key := hd _ (hr (v i)) _ (hα (v i)) cp cm hcp hcm _ (hcone j)
    rw [hdisc0 _ zp hp cp hcp, hαdisc _ zm hm cm hcm, hω _ hp, hω _ hm] at key
    change curveLinkingNumber (curveOf (b i)) (fun t => curveOf (b j) (2 * t) + ε • ν (2 * t)) +
      curveLinkingNumber (curveOf (b i)) (fun t => curveOf (b j) (2 * t) - ε • ν (2 * t)) =
        2 * G (v i) (v j) at he
    rw [← hzp, ← hzm] at he
    rw [LinearMap.BilinForm.comp_apply, hQφ]
    linarith
  have hval' : ∀ x y, Q (φ x) (φ y) = G x y := fun x y => by
    rw [← hval, LinearMap.BilinForm.comp_apply]
  refine ⟨Q, hQ, huniq, ⟨fun x y => ?_⟩,
    (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).toAddEquiv, hval'⟩
  rw [← hval', ← hval']
  obtain ⟨⟨μ₀, hμ₀, hsurj₀⟩, hv⟩ := hQ
  obtain ⟨β, hβ⟩ := hsurj₀ (φ x)
  obtain ⟨γ, hγ⟩ := hsurj₀ (φ y)
  rw [hv μ₀ β γ _ _ hμ₀ hβ hγ, hv μ₀ γ β _ _ hμ₀ hγ hβ,
    Manifold.linearCombination_cochainCup_comm_of_mem_relativeCocycles hμ₀.2.1 β.2 γ.2]
  norm_num

end Knot.GordonLitherland
