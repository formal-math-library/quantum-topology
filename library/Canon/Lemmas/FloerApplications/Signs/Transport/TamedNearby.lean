/-
Paths of nearby parameters are tamed after being carried to each other.
-/
import Canon.Lemmas.FloerAnalysis.CONT.UniformTaming
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric

/-!
# Tamed paths at nearby parameters

Along a trivialised family the complex structure at the parameter `a`, pulled back to the base, is
tamed with the one at the base by one form at every point, for `a` near the base, and off the
support the two forms of the area correspond.  So the pullbacks of all nearly symmetric paths at
`a` are tamed at the base.

## Main results

* `FarFloer.Signs.eventually_forall_pos_mixed`: one form at every point.
* `FarFloer.Signs.eventually_isTamedPath_pullbackPath`: the pullbacks.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov
  HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.IndexBridge

noncomputable section

namespace FarFloer.Signs

/-- A metric and a complex structure `A` give an alternating form that `A` keeps and that is
positive on `v` and `A v`. -/
theorem exists_alternatingForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hA : ∀ v, A (A v) = -v) :
    ∃ β : E →L[ℝ] E →L[ℝ] ℝ, (∀ v w, β v w = B (A v) w - B v (A w)) ∧
      (∀ v w, β v w = -β w v) ∧ (∀ v w, β (A v) (A w) = β v w) ∧
      ∀ v, v ≠ 0 → 0 < β v (A v) := by
  refine ⟨B.bilinearComp A (ContinuousLinearMap.id ℝ E) -
    B.bilinearComp (ContinuousLinearMap.id ℝ E) A, fun v w => by simp, fun v w => ?_,
    fun v w => ?_, fun v hv => ?_⟩
  · simp [hsymm (A v) w, hsymm v (A w)]
  · simp [hA]
    ring
  · have hAv : A v ≠ 0 := fun h0 => hv (by simpa [h0] using hA v)
    have h1 := hpos v hv
    have h2 := hpos _ hAv
    simp [hA]
    linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ a : P} {W V : Set (SymmetricProductSpace S d)}

/-- Off the support `Φ a` carries the tuples and their tangent vectors by the map of the
surfaces. -/
theorem mfderiv_apply_mkDeriv (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (ha : a ∈ U)
    {p : Fin d → S} (hp : SymmetricProductSpace.mk p ∉ W) (v : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a) (SymmetricProductSpace.mk p) (mkDeriv p v) =
      mkDeriv (fun k => h a (p k)) fun k => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (v k) := by
  rw [← hF.mfderiv_tupleMap_of_notMem ha hp v, ← hF.tupleMap_of_notMem ha hp]
  exact mfderiv_apply_tupleMap a p v

/-- The derivative of the quotient map is that for the complex structures. -/
theorem mkDeriv_eq_quotientDeriv (p : Fin d → S) (v : Fin d → ℂ) :
    mkDeriv p v = quotientDeriv SymmetricProductSpace.mk p v :=
  ComplexStructurePath.mfderiv_mk_real p v

/-- **One form at every point**: for parameters near the base a metric gives, with the complex
structure and endomorphisms that are it at the base, forms that tame both. -/
theorem eventually_forall_pos_mixed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {P : Type*} [TopologicalSpace P]
    {a₀ : P} (j : P → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (hact : ∀ q : TangentBundle 𝓘(ℝ, Fin d → ℂ) X, ContinuousAt
      (fun z : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        (⟨z.2.1, j z.1 z.2.1 z.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (a₀, q))
    (hbase : ∀ x (v : Fin d → ℂ), j a₀ x v = Complex.I • v)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ∀ᶠ a in 𝓝 a₀, ∀ (x : X) (v : Fin d → ℂ), v ≠ 0 →
      let B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := G.inner x
      0 < B (Complex.I • v) (j a x v) - B v (Complex.I • j a x v) := by
  -- near one point
  have hloc : ∀ x₀ : X, ∀ᶠ z in 𝓝 (a₀, x₀), ∀ v : Fin d → ℂ, v ≠ 0 →
      let B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := G.inner z.2
      0 < B (Complex.I • v) (j z.1 z.2 v) - B v (Complex.I • j z.1 z.2 v) := by
    intro x₀
    set e := trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) x₀ with he
    have hbs : Prod.snd ⁻¹' e.baseSet ∈ 𝓝 (a₀, x₀) :=
      continuous_snd.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))
    let vec : (P × X) × (Fin d → ℂ) → Fin d → ℂ := fun b => e.symmL ℝ b.1.2 b.2
    have hvec : ∀ u, ContinuousAt (fun b : (P × X) × (Fin d → ℂ) =>
        (⟨b.1.2, vec b⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) ((a₀, x₀), u) := fun u => by
      have hmem : (x₀, u) ∈ e.target := by
        rw [e.mem_target]
        exact FiberBundle.mem_baseSet_trivializationAt' x₀
      have hsymm : ContinuousAt (fun b : X × (Fin d → ℂ) =>
          (⟨b.1, e.symmL ℝ b.1 b.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (x₀, u) := by
        refine (e.toOpenPartialHomeomorph.continuousAt_symm hmem).congr ?_
        filter_upwards [e.open_target.mem_nhds hmem] with b hb
        refine (Bundle.Trivialization.mk_symm e (e.mem_target.1 hb) b.2).symm.trans ?_
        exact congrArg (Bundle.TotalSpace.mk' (Fin d → ℂ) b.1)
          (e.symmL_apply (R := ℝ) (e.mem_target.1 hb) b.2).symm
      exact hsymm.comp_of_eq (continuous_fst.snd.prodMk continuous_snd).continuousAt rfl
    -- applying the pulled back structure or the base one keeps continuity
    have hj : ∀ {w : (P × X) × (Fin d → ℂ) → Fin d → ℂ} {u : Fin d → ℂ},
        ContinuousAt (fun b => (⟨b.1.2, w b⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) ((a₀, x₀), u) →
        ContinuousAt (fun b => (⟨b.1.2, j b.1.1 b.1.2 (w b)⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) ((a₀, x₀), u) := fun {w u} hw =>
      (hact ⟨x₀, w ((a₀, x₀), u)⟩).comp_of_eq
        (continuous_fst.fst.continuousAt.prodMk hw) rfl
    have hI : ∀ {w : (P × X) × (Fin d → ℂ) → Fin d → ℂ} {u : Fin d → ℂ},
        ContinuousAt (fun b => (⟨b.1.2, w b⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) ((a₀, x₀), u) →
        ContinuousAt (fun b => (⟨b.1.2, (Complex.I • w b : Fin d → ℂ)⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) ((a₀, x₀), u) := fun {w u} hw =>
      ((hact ⟨x₀, w ((a₀, x₀), u)⟩).comp_of_eq
        (continuousAt_const.prodMk hw) rfl).congr (Eventually.of_forall fun b =>
          congrArg (Bundle.TotalSpace.mk' (Fin d → ℂ) b.1.2) (hbase b.1.2 (w b)))
    have hG : ∀ {w w' : (P × X) × (Fin d → ℂ) → Fin d → ℂ} {u : Fin d → ℂ},
        ContinuousAt (fun b => (⟨b.1.2, w b⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) ((a₀, x₀), u) →
        ContinuousAt (fun b => (⟨b.1.2, w' b⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) ((a₀, x₀), u) →
        ContinuousAt (fun b => G.inner b.1.2 (w b) (w' b)) ((a₀, x₀), u) :=
      fun {w w' u} hw hw' =>
      letI : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
        ⟨G.toRiemannianMetric⟩
      haveI : IsContinuousRiemannianBundle (Fin d → ℂ)
          (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
        ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
      ContinuousAt.inner_bundle (F := Fin d → ℂ)
        (E := fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (b := fun b : (P × X) × _ => b.1.2)
        (v := w) (w := w') hw hw'
    let J : (P × X) × (Fin d → ℂ) → (Fin d → ℂ) → Fin d → ℂ := fun b u =>
      j b.1.1 b.1.2 u
    let f : (P × X) × (Fin d → ℂ) → ℝ := fun b => G.inner b.1.2 (vec b) (vec b)
    let k₁ : (P × X) × (Fin d → ℂ) → ℝ := fun b =>
      G.inner b.1.2 (Complex.I • vec b) (J b (vec b)) -
        G.inner b.1.2 (vec b) (Complex.I • J b (vec b))
    have hc₁ : ∀ u, ContinuousAt k₁ ((a₀, x₀), u) := fun u =>
      (hG (hI (hvec u)) (hj (hvec u))).sub (hG (hvec u) (hI (hj (hvec u))))
    -- both are quadratic
    have hsq : ∀ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (c : ℝ) (v w : Fin d → ℂ),
        B (c • v) (c • w) = c ^ 2 * B v w := fun B c v w => by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hv : ∀ (b : P × X) (u : Fin d → ℂ) (c : ℝ), vec (b, c • u) = c • vec (b, u) :=
      fun b u c => map_smul (e.symmL ℝ b.2) c u
    have hJ : ∀ (b : P × X) (u u' : Fin d → ℂ) (c : ℝ),
        J (b, u') (c • u) = c • J (b, u') u := fun b u u' c =>
      map_smul (j b.1 b.2) c u
    have hJc : ∀ (b : P × X) (u u' w : Fin d → ℂ), J (b, u) w = J (b, u') w := fun _ _ _ _ => rfl
    have hom : ∀ x ∈ (univ : Set (P × X)), ∀ u, ∀ c : ℝ, f (x, c • u) = c ^ 2 * f (x, u) ∧
        k₁ (x, c • u) = c ^ 2 * k₁ (x, u) := by
      intro b _ u c
      refine ⟨?_, ?_⟩
      · show G.inner b.2 (vec (b, c • u)) (vec (b, c • u)) = _
        rw [hv]
        exact hsq (G.inner b.2) c _ _
      · show G.inner b.2 _ _ - G.inner b.2 _ _ = _
        rw [hv, hJc b (c • u) u, hJ, smul_comm Complex.I c, smul_comm Complex.I c, mul_sub]
        exact congrArg₂ (· - ·) (hsq (G.inner b.2) c _ _) (hsq (G.inner b.2) c _ _)
    have hne : ∀ u : Fin d → ℂ, u ≠ 0 → vec ((a₀, x₀), u) ≠ 0 := fun u hu h0 => hu (by
      rw [← e.continuousLinearMapAt_symmL (R := ℝ)
        (FiberBundle.mem_baseSet_trivializationAt' x₀) u]
      exact (congrArg _ h0).trans (map_zero _))
    have hpos₀ : ∀ u : Fin d → ℂ, u ≠ 0 → 0 < k₁ ((a₀, x₀), u) := by
      intro u hu
      set v := vec ((a₀, x₀), u) with hvdef
      let B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := G.inner x₀
      have hII : Complex.I • Complex.I • v = -v := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      have hIv : Complex.I • v ≠ 0 := fun h0 => hne u hu
        ((smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero)
      have p1 : 0 < B v v := G.pos x₀ v (hne u hu)
      have p2 : 0 < B (Complex.I • v) (Complex.I • v) := G.pos x₀ _ hIv
      have e₁ : ∀ w, J ((a₀, x₀), u) w = (Complex.I • w : Fin d → ℂ) := hbase x₀
      show 0 < B (Complex.I • v) (J ((a₀, x₀), u) v) - B v (Complex.I • J ((a₀, x₀), u) v)
      rw [e₁, hII, map_neg]
      linarith
    have hfc : ∀ u, ContinuousAt f ((a₀, x₀), u) := fun u => hG (hvec u) (hvec u)
    obtain ⟨C₁, hC₁, h₁⟩ := exists_eventually_forall_le_mul (R := univ) univ_mem hfc hc₁
      (fun v hv => absurd (mem_univ _) hv) (fun _ _ _ _ h => h)
      (fun x hx u c => (hom x hx u c).1) (fun x hx u c => (hom x hx u c).2)
      fun u hu _ => hpos₀ u hu
    filter_upwards [h₁, hbs] with z h1 hz v hv
    obtain ⟨u, hu⟩ : ∃ u, vec (z, u) = v := ⟨_, e.symmL_continuousLinearMapAt (R := ℝ) hz v⟩
    subst hu
    have hp : 0 < f (z, u) := G.pos z.2 _ hv
    exact pos_of_mul_pos_right (hp.trans_le (h1 u (mem_univ _))) hC₁.le
  exact (isCompact_univ.eventually_forall_of_forall_eventually fun x _ => hloc x).mono
    fun a ha x => ha x (mem_univ x)

/-- The pulled back complex structures of a trivialised family are tamed with the one at the base
by the forms of a metric. -/
theorem eventually_pullback_pos_mixed [CompactSpace S]
    (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
    (h₀ : pullbackPath (Φ a₀) (complexStructurePath (SymmetricProductSpace (T a₀) d)) =
      complexStructurePath (SymmetricProductSpace S d))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ∀ᶠ a in 𝓝 a₀, ∀ (x : SymmetricProductSpace S d) (v : Fin d → ℂ), v ≠ 0 →
      let B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := G.inner x
      let j : (Fin d → ℂ) → Fin d → ℂ := fun u =>
        pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)) 0 x u
      0 < B (Complex.I • v) (j v) - B v (Complex.I • j v) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  exact eventually_forall_pos_mixed
    (fun a x => pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)) 0 x)
    (fun q => hF.continuousOn_pullbackPath.continuousAt
      ((hF.isOpen_params.prod isOpen_univ).mem_nhds ⟨hF.base_mem, mem_univ _⟩))
    (fun _ _ => by rw [h₀]; rfl) G

variable (hF : IsTrivialisedFamily h Φ g g' U a₀ W) (hWV : W ⊆ V)
  (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
  (h₀ : pullbackPath (Φ a₀) (complexStructurePath (SymmetricProductSpace (T a₀) d)) =
    complexStructurePath (SymmetricProductSpace S d))

include hF hWV hdiag h₀

/-- **Pullbacks are tamed.**  Near the base parameter the pullbacks of all nearly symmetric paths
are tamed for tori of smooth circles away from the open set. -/
theorem eventually_isTamedPath_pullbackPath [CompactSpace S] (hg : IsInvariantI g)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀)
    {α β : Fin d → Circle → S} (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α k (Circle.exp θ))
    (hβs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β k (Circle.exp θ))
    (hVT : Disjoint V (torus (range ∘ α) ∪ torus (range ∘ β))) :
    ∀ᶠ a in 𝓝 a₀, ∀ K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T a) d),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ a '' V) (g' a) K →
        IsTamedPath (torus (range ∘ α)) (torus (range ∘ β)) (pullbackPath (Φ a) K) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin d → ℂ) (M := SymmetricProductSpace S d)
  filter_upwards [eventually_pullback_pos_mixed hF h₀ G, hF.isOpen_params.mem_nhds hF.base_mem]
    with a hmix ha K hK
  set J := pullbackPath (Φ a) K with hJdef
  have hint : Intertwines (Φ a) J K := intertwines_pullbackPath (Φ a) K
  refine ⟨(isAlmostComplexPath_iff hint).1 hK.1, fun z => ?_⟩
  by_cases hz : z ∈ V
  · let B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := G.inner z
    obtain ⟨γ, hγ, hskew, hinv, hpos⟩ := exists_alternatingForm B (Gauge.mulI d)
      (fun v w => G.symm z v w) (fun v hv => G.pos z v hv)
      fun v => by
        show Complex.I • Complex.I • v = -v
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    refine ⟨γ, ⟨hskew, hinv, hpos⟩, fun s hs v hv => ?_,
      fun hz' => absurd (Or.inl hz') (disjoint_left.1 hVT hz),
      fun hz' => absurd (Or.inr hz') (disjoint_left.1 hVT hz)⟩
    have hj : GLUB.flatPath J s z v =
        pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)) 0 z v := by
      refine ModuliTransport.mfderiv_injective (Φ a) z ?_
      show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a) z (J s z v) = _
      rw [hint s z v, intertwines_pullbackPath (Φ a) _ 0 z v]
      exact hK.2.1 s hs _ (mem_image_of_mem _ hz) _
    rw [hγ, hj]
    exact hmix z v hv
  · obtain ⟨γ, hγ, -, hf⟩ := exists_productForm hdiag hg hJ₀ hz
    refine ⟨γ, hγ, fun s hs v hv => ?_, fun h v hv w hw => isotropic_torus hg hα hαs h hf hv hw,
      fun h v hv w hw => isotropic_torus hg hβ hβs h hf hv hw⟩
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective z
    have hinj : Injective p := by_contra fun hn => hz (hdiag ⟨p, hn, rfl⟩)
    obtain ⟨v₀, hv₀⟩ := (bijective_mkDeriv hinj).2 v
    obtain ⟨w₀, hw₀⟩ := (bijective_mkDeriv hinj).2
      (GLUB.flatPath J s (SymmetricProductSpace.mk p) v)
    have hzW : SymmetricProductSpace.mk p ∉ W := fun hh => hz (hWV hh)
    have hmkp := hF.apply_of_notMem a ha p hzW
    rw [← hv₀] at hw₀ hv ⊢
    rw [← hw₀]
    refine lt_of_lt_of_eq ?_ ((hf p rfl v₀ w₀).symm.trans
      (by rw [mkDeriv_eq_quotientDeriv, mkDeriv_eq_quotientDeriv]))
    rw [Finset.sum_congr rfl fun k _ => (hF.area_eq a ha (p k) (v₀ k) (w₀ k)).symm]
    refine hK.2.2 s hs (fun k => h a (p k)) (fun hn => ?_) _ _ (fun h0 => hv ?_) ?_
    · rw [← hmkp] at hn
      exact hz ((Φ a).injective.mem_set_image.1 hn)
    · rw [show v₀ = 0 from funext fun k => ModuliTransport.mfderiv_injective (h a) (p k)
        ((congrFun h0 k).trans (map_zero _).symm), map_zero]
    · show mkDeriv _ _ = K s _ (mkDeriv _ _)
      rw [← mfderiv_apply_mkDeriv hF ha hzW w₀, ← mfderiv_apply_mkDeriv hF ha hzW v₀, hw₀,
        ← hmkp]
      exact hint s _ _

end FarFloer.Signs

end
