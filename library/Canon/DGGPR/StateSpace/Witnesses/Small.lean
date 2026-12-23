import Canon.DGGPR.StateSpace
import Mathlib.Algebra.Module.Shrink
import Mathlib.Logic.Small.Basic

/-!
# The diffeomorphism classes of cobordisms form a small set

A bijection between manifolds which carries the preferred charts to the preferred charts is a
diffeomorphism. So a compact manifold is determined by a description of its charts on a set of sets
of natural numbers, and a cobordism with a coloured graph by its description there.
-/

noncomputable section

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff Topology

universe w v u

namespace DGGPR.StateSpaceTest

section Charts

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M']

/-- A map which carries the preferred charts to the preferred charts. -/
def KeepsCharts (H : Type*) [TopologicalSpace H] {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] (f : M → M') : Prop :=
  ∀ x, ∀ y ∈ (chartAt H x).source, f y ∈ (chartAt H (f x)).source ∧
    chartAt H (f x) (f y) = chartAt H x y

/-- A map which carries the preferred charts to the preferred charts is smooth. -/
theorem KeepsCharts.contMDiff [IsManifold I ∞ M] [IsManifold I ∞ M'] {f : M → M'}
    (hf : KeepsCharts H f) : ContMDiff I I ∞ f := fun x => by
  have h : f =ᶠ[𝓝 x] (chartAt H (f x)).symm ∘ chartAt H x := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    rw [Function.comp_apply, ← (hf x y hy).2, (chartAt H (f x)).left_inv (hf x y hy).1]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h
  refine ContMDiffAt.comp x ?_ (contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source H x))
  refine contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) ?_
  rw [← (hf x x (mem_chart_source H x)).2]
  exact (chartAt H (f x)).map_source (mem_chart_source H (f x))

/-- Its differential is the identity in these charts. -/
theorem KeepsCharts.mfderiv_apply [IsManifold I ∞ M] [IsManifold I ∞ M'] {f : M → M'}
    (hf : KeepsCharts H f) (x : M) (v : E) : mfderiv I I f x v = v := by
  have hd : MDifferentiableAt I I f x := (hf.contMDiff x).mdifferentiableAt (by simp)
  have h : writtenInExtChartAt I I x f =ᶠ[𝓝[range I] extChartAt I x x] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
    have hy := (extChartAt I x).map_target hz
    rw [extChartAt_source] at hy
    show I (chartAt H (f x) (f ((extChartAt I x).symm z))) = z
    rw [(hf x _ hy).2]
    exact (extChartAt I x).right_inv hz
  have e : fderivWithin ℝ (writtenInExtChartAt I I x f) (range I) (extChartAt I x x) =
      ContinuousLinearMap.id ℝ E :=
    (h.fderivWithin_eq (h.self_of_nhdsWithin (mem_range_self _))).trans
      (fderivWithin_id (I.uniqueDiffOn _ (mem_range_self _)))
  exact (DFunLike.congr_fun hd.mfderiv v).trans (DFunLike.congr_fun e v)

/-- A bijection which carries the preferred charts to the preferred charts, in both directions, is a
diffeomorphism. -/
def diffeomorphOfCharts [IsManifold I ∞ M] [IsManifold I ∞ M'] (e : M ≃ M')
    (h : KeepsCharts H e) (h' : KeepsCharts H e.symm) : M ≃ₘ^∞⟮I, I⟯ M' where
  toEquiv := e
  contMDiff_toFun := h.contMDiff
  contMDiff_invFun := h'.contMDiff

end Charts

/-- A compact manifold has at most as many points as there are sets of natural numbers. -/
theorem exists_injective_setNat {m : ℕ} {S S' : ClosedOrientedManifold m} (W : BordismB S S') :
    ∃ f : W.carrier → Set ℕ, Function.Injective f := by
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) W.carrier
  obtain ⟨B, hB, -, hb⟩ := TopologicalSpace.exists_countable_basis W.carrier
  have := hB.to_subtype
  obtain ⟨n, hn⟩ := exists_injective_nat B
  refine ⟨fun x => n '' {U | x ∈ U.1}, fun x y h => ?_⟩
  have h' : {U : B | x ∈ U.1} = {U | y ∈ U.1} := hn.image_injective h
  refine hb.eq_iff.2 fun U hU => ?_
  exact Set.ext_iff.1 h' ⟨U, hU⟩

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  {S S' : DecoratedSurface K}

/-- The description of a coloured framed point by a set of natural numbers in place of the point. -/
def pointCode {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (f : X → Set ℕ)
    (w : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × K) :
    Set ℕ × EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1)) × K :=
  (f w.1, w.2.1, w.2.2.1, w.2.2.2)

omit [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K] in
theorem injective_pointCode {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {f : X → Set ℕ} (hf : Function.Injective f) :
    Function.Injective (pointCode (K := K) f) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain rfl : x = y := hf (congrArg Prod.fst h)
  exact congrArg (Sigma.mk x) (congrArg Prod.snd h)

/-- The description of a cobordism with a graph by sets of natural numbers in place of points. -/
def code (M : DecoratedCobordism S S') (f : M.toBordismB.carrier → Set ℕ) :=
  let E := EuclideanSpace ℝ (Fin (2 + 1))
  let H := EuclideanHalfSpace (2 + 1)
  (range f,
    ({z | ∃ x, ∃ y ∈ (chartAt H x).source, z = (f x, f y, chartAt H x y)} :
      Set (Set ℕ × Set ℕ × H)),
    ({z | ∃ x, z = (f x, M.toBordismB.orientation.toFun x)} :
      Set (Set ℕ × Orientation ℝ E (Fin (Module.finrank ℝ E)))),
    f ∘ M.toBordismB.inCollar, f ∘ M.toBordismB.outCollar, pointCode f '' M.graph.figure.1,
    (fun w : (unitSquare → M.toBordismB.carrier) × Arrow K => (f ∘ w.1, w.2)) '' M.graph.figure.2,
    M.weight)

/-- Cobordisms with the same description are diffeomorphic. -/
theorem isDiffeomorphic_of_code_eq {M M' : DecoratedCobordism S S'}
    {f : M.toBordismB.carrier → Set ℕ} {f' : M'.toBordismB.carrier → Set ℕ}
    (hf : Function.Injective f) (hf' : Function.Injective f') (h : code M f = code M' f') :
    M.IsDiffeomorphic M' := by
  simp only [code, Prod.mk.injEq] at h
  obtain ⟨hr, hc, ho, hin, hout, h1, h2, hw⟩ := h
  let e : M.toBordismB.carrier ≃ M'.toBordismB.carrier :=
    (Equiv.ofInjective f hf).trans ((Equiv.setCongr hr).trans (Equiv.ofInjective f' hf').symm)
  have he (x) : f' (e x) = f x := Equiv.apply_ofInjective_symm hf' _
  have he' (x) : f (e.symm x) = f' x := by rw [← he, e.apply_symm_apply]
  have hk : KeepsCharts (EuclideanHalfSpace (2 + 1)) e := fun x y hy => by
    obtain ⟨x', y', hy', h⟩ := hc.le ⟨x, y, hy, rfl⟩
    obtain ⟨hx, hyy, h⟩ : f x = f' x' ∧ f y = f' y' ∧ _ := by simpa using h
    obtain rfl : x' = e x := hf' (hx.symm.trans (he x).symm)
    obtain rfl : y' = e y := hf' (hyy.symm.trans (he y).symm)
    exact ⟨hy', h.symm⟩
  have hk' : KeepsCharts (EuclideanHalfSpace (2 + 1)) e.symm := fun x y hy => by
    obtain ⟨x', y', hy', h⟩ := hc.ge ⟨x, y, hy, rfl⟩
    obtain ⟨hx, hyy, h⟩ : f' x = f x' ∧ f' y = f y' ∧ _ := by simpa using h
    obtain rfl : x' = e.symm x := hf (hx.symm.trans (he' x).symm)
    obtain rfl : y' = e.symm y := hf (hyy.symm.trans (he' y).symm)
    exact ⟨hy', h.symm⟩
  let ψ := diffeomorphOfCharts (I := 𝓡∂ (2 + 1)) e hk hk'
  have hd (x) (v : EuclideanSpace ℝ (Fin (2 + 1))) : mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x v = v :=
    hk.mfderiv_apply x v
  refine ⟨ψ, ⟨fun x => ?_, ⟨1, one_pos, fun p _ => hf' ?_⟩, 1, one_pos, fun p _ => hf' ?_⟩,
    Prod.ext ?_ ?_, hw⟩
  · obtain ⟨x', h⟩ := ho.le ⟨x, rfl⟩
    obtain ⟨hx, h⟩ := Prod.mk.inj h
    obtain rfl : x' = e x := hf' (hx.symm.trans (he x).symm)
    refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (2 + 1))), fun v => (hd x v).symm, ?_⟩
    refine Eq.trans ?_ h
    exact (DFunLike.congr_fun (Orientation.reindex_refl ℝ _) _).trans
      (DFunLike.congr_fun (Orientation.map_refl (R := ℝ) _) _)
  · exact (he _).trans (congrFun hin p)
  · exact (he _).trans (congrFun hout p)
  · refine (injective_pointCode hf').image_injective (Eq.trans ?_ h1)
    refine (image_image _ _ _).trans (image_congr fun z _ => ?_)
    exact Prod.ext (he z.1) (Prod.ext (hd z.1 _) (Prod.ext (hd z.1 _) rfl))
  · have hi : Function.Injective
        (fun w : (unitSquare → M'.toBordismB.carrier) × Arrow K => (f' ∘ w.1, w.2)) :=
      fun w w' h => Prod.ext (hf'.comp_left (Prod.mk.inj h).1) (Prod.mk.inj h).2
    refine hi.image_injective (Eq.trans ?_ h2)
    refine (image_image _ _ _).trans (image_congr fun w _ => ?_)
    exact Prod.ext (funext fun p => he (w.1 p)) rfl

section Spaces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The diffeomorphism classes of cobordisms between two surfaces form a small set. -/
instance small_admissibleClass (S S' : DecoratedSurface C) :
    Small.{max u v} (AdmissibleClass i S S') :=
  small_of_injective (f := fun q => code q.out.1.toDecorated
      (exists_injective_setNat q.out.1.toDecorated.toBordismB).choose) fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    exact Quot.sound (isDiffeomorphic_of_code_eq (exists_injective_setNat _).choose_spec
      (exists_injective_setNat _).choose_spec h)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}

/-- The state spaces are small. -/
instance small_stateSpace (S : DecoratedSurface C) :
    Small.{max w u v} (StateSpace k θ hF Λ t D δ S) := by
  have : Small.{max w u v} (AdmissibleClass i DecoratedSurface.empty S) :=
    small_lift _
  have : Small.{max w u v} (AdmissibleClass i DecoratedSurface.empty S →₀ k) :=
    small_of_injective DFunLike.coe_injective
  exact small_of_surjective (Submodule.mkQ_surjective _)

end Spaces

end DGGPR.StateSpaceTest

end
