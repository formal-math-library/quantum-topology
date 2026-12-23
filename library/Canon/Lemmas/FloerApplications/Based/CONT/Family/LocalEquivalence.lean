/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Family.PulledComplex
import Canon.Lemmas.FloerApplications.Based.CONT.Isothermal.DeformedDiagram
import Canon.Lemmas.FloerApplications.Based.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.CONT.Family.LocalEquivalence

/-!
# Equivalence at nearby parameters, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Family.LocalEquivalence`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

/-- A generic property holds at paths arbitrarily close to a given path of the data. -/
theorem NearlySymmetricData.exists_generic_near {D : BasedDiagram} (A : NearlySymmetricData D)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hO : O ∈ 𝓝 J) : ∃ K ∈ O, A.IsPath K ∧ P K := by
  obtain ⟨G, -, hG, hGP⟩ := hP
  have h0 : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F} := by
    rw [A.nearlySymmetricPaths_eq]
    exact hJ
  obtain ⟨K, hKO, hKG⟩ := mem_closure_iff_nhds.1 (hG ⟨J, h0⟩) (Subtype.val ⁻¹' O)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
  exact ⟨K.1, hKO, K.2.1, hGP K hKG⟩

namespace Beltrami.Deformation

open FloerAnalysis.Beltrami
open FloerAnalysis.Beltrami.Deformation

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S')

/-- The data at a parameter: the same marked points, the same open set and the metric with the
same area form. -/
def dataAt (A₀ : AnalyticData D₀) (t : ℝ) : AnalyticData (Beltrami.Deformation.diagramAt F t) :=
  (Beltrami.Deformation.exists_dataAt F A₀ t).choose

/-- The further points at a parameter. -/
def pointsAt (z : Finset D₀.Surface) (t : ℝ) : Finset (Beltrami.Deformation.diagramAt F t).Surface
    :=
  z.map (F.toBase t).symm.toEquiv.toEmbedding

/-- The identity between the surfaces at two parameters preserves orientation. -/
theorem isOrientationPreservingOn_identify (s t : ℝ) :
    IsOrientationPreservingOn (F.identify s t) univ := by
  intro p _
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.toBase s) p
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.toBase t).symm (F.toBase s p)
  have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.identify s t) p : ℂ →L[ℝ] ℂ) = M.comp L :=
    mfderiv_comp (I' := 𝓘(ℝ, ℂ)) (f := F.toBase s) (g := (F.toBase t).symm) p
      ((F.toBase t).symm.mdifferentiable (by simp) _)
      ((F.toBase s).mdifferentiable (by simp) p)
  refine ((congrArg ContinuousLinearMap.det h1).trans
    (LinearMap.det_comp M.toLinearMap L.toLinearMap)).symm ▸ ?_
  exact mul_pos (F.isOrientationPreservingOn_fromBase t _ (mem_univ _))
    (F.det_mfderiv_toBase_pos s p)

/-- The further points at one parameter are the images of those at another. -/
theorem pointsAt_eq_map (z : Finset D₀.Surface) (s t : ℝ) :
    Beltrami.Deformation.pointsAt F z t = (Beltrami.Deformation.pointsAt F z s).map (F.identify s
      t).toEquiv.toEmbedding := by
  rw [pointsAt, pointsAt, Finset.map_map]
  exact congrArg z.map (Embedding.ext fun _ => rfl)

/-- The open sets at two parameters correspond. -/
theorem nearDiagonal_dataAt_eq (A₀ : AnalyticData D₀) (s t : ℝ) :
    (Beltrami.Deformation.dataAt F A₀ t).nearDiagonal =
      symmetricHomeomorph (F.identify s t) '' (Beltrami.Deformation.dataAt F A₀ s).nearDiagonal :=
        by
  rw [show (Beltrami.Deformation.dataAt F A₀ t).nearDiagonal = _ from
    (Beltrami.Deformation.exists_dataAt F A₀ t).choose_spec.2.1,
    show (Beltrami.Deformation.dataAt F A₀ s).nearDiagonal = _ from
      (Beltrami.Deformation.exists_dataAt F A₀ s).choose_spec.2.1, image_image]
  refine image_congr' fun x => ?_
  exact (SymmetricProductSpace.map_map _ _ x).symm

/-- The area forms at two parameters correspond. -/
theorem metric_dataAt_identify (A₀ : AnalyticData D₀) (s t : ℝ) (x :
    (Beltrami.Deformation.diagramAt F s).Surface)
    (v w : ℂ) :
    (Beltrami.Deformation.dataAt F A₀ t).metric.inner (F.identify s t x)
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.identify s t) x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.identify s t) x w) =
      (Beltrami.Deformation.dataAt F A₀ s).metric.inner x (Complex.I * v) w := by
  obtain ⟨b, rfl⟩ : ∃ b, (F.toBase s).symm b = x :=
    ⟨F.toBase s x, (F.toBase s).symm_apply_apply x⟩
  obtain ⟨v', rfl⟩ := mfderiv_surjective (F.toBase s).symm b v
  obtain ⟨w', rfl⟩ := mfderiv_surjective (F.toBase s).symm b w
  have h1 := (Beltrami.Deformation.exists_dataAt F A₀ t).choose_spec.2.2 b v' w'
  have h2 := (Beltrami.Deformation.exists_dataAt F A₀ s).choose_spec.2.2 b v' w'
  have hd : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.identify s t)
      ((F.toBase s).symm b) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.toBase s).symm b u)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.toBase t).symm b u := fun u => by
    have h := ContinuousLinearMap.ext_iff.1 (mfderiv_comp b
      ((F.identify s t).mdifferentiable (by simp) _)
      ((F.toBase s).symm.mdifferentiable (by simp) b)) u
    exact h.symm
  refine Eq.trans ?_ (h1.trans h2.symm)
  show _ = _
  rw [← hd v', ← hd w']
  rfl

variable (A₀ : AnalyticData D₀) (z : Finset D₀.Surface) {t₀ : ℝ} {τ : ℝ → ℝ}
  {Φ : ∀ a, SymmetricProductSpace (F.At t₀) D₀.d ≃ₘ^∞⟮𝓘(ℝ, Fin D₀.d → ℂ), 𝓘(ℝ, Fin D₀.d → ℂ)⟯
    SymmetricProductSpace (F.At (τ a)) D₀.d}
  {W : Set (SymmetricProductSpace (F.At t₀) D₀.d)}

/-- The paths near an almost complex path whose pullbacks lie in a given open set. -/
private theorem exists_isOpen_pullbackPath_mem {S S' : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] {d : ℕ}
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} (hO : IsOpen O)
    (hJO : pullbackPath Φ J ∈ O) :
    ∃ O', IsOpen O' ∧ J ∈ O' ∧ ∀ K ∈ O', IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K →
      pullbackPath Φ K ∈ O ∩ {A | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) A} := by
  obtain ⟨O', hO', hJO', hsub⟩ :=
    mem_nhdsWithin.1 (tendsto_pullbackPath Φ hJ (hO.mem_nhds hJO))
  exact ⟨O', hO', hJO', fun K hK hK' => ⟨hsub ⟨hK, hK'⟩,
    (isAlmostComplexPath_iff (intertwines_pullbackPath Φ K)).1 hK'⟩⟩

/-- **Generic paths at nearby parameters.**  Let `Φ a` be the diffeomorphisms of the symmetric
products near `t₀`, entrywise the identity off `W`, and let `Q` hold at the paths close to a path
`J₀` of the data at `t₀` that are pullbacks of paths of the data at nearby parameters.  Then at
every parameter `τ a`, `a` near `t₀`, `Φ a` is the identity on the tori and homotopic to it on the
discs, and every generic set of paths contains one that pulls back to one with `Q`. -/
theorem eventually_forall_generic_pullback (hW : IsClosed W)
    (hWV : W ⊆ (Beltrami.Deformation.dataAt F A₀ t₀).nearDiagonal) (hτ₀ : τ t₀ = t₀)
    (hid : ∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
    (hcont : Continuous fun q : ℝ × SymmetricProductSpace (F.At t₀) D₀.d =>
      SymmetricProductSpace.map (F.toBase (τ q.1)) (Φ q.1 q.2))
    (hbase : ∀ a, τ a = t₀ → ∀ x, SymmetricProductSpace.map (F.toBase (τ a)) (Φ a x) =
      SymmetricProductSpace.map (F.toBase t₀) x)
    (h₀ : pullbackPath (Φ t₀) (complexStructurePath (SymmetricProductSpace (F.At (τ t₀)) D₀.d)) =
      complexStructurePath (SymmetricProductSpace (F.At t₀) D₀.d))
    (hsmooth : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin D₀.d → ℂ)) => coefficients
        (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (F.At (τ b.1)) D₀.d)))
        x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D₀.d → ℂ) x₀).target)))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (Beltrami.Deformation.dataAt F A₀ t₀).IsPath J₀)
    {Q : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d) → Prop}
    (hcount : ∀ᶠ q : ℝ × EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
          (SymmetricProductSpace (F.At t₀) D₀.d) in
        𝓝 t₀ ×ˢ 𝓝[{A | IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) A}] J₀,
      ∀ J, (Beltrami.Deformation.dataAt F A₀ (τ q.1)).IsPath J → pullbackPath (Φ q.1) J = q.2 → Q
        q.2) :
    ∀ᶠ a in 𝓝 t₀,
      (∀ Reg, (Beltrami.Deformation.dataAt F A₀ (τ a)).HoldsForGenericPath Reg →
        ∃ K, (Beltrami.Deformation.dataAt F A₀ (τ a)).IsPath K ∧ Reg K ∧
          Q (pullbackPath (Φ a) K)) ∧
      (∀ s ∈ torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower) ∪ torus (range ∘
        (Beltrami.Deformation.diagramAt F t₀).upper),
        Φ a s = symmetricHomeomorph (F.identify t₀ (τ a)) s) ∧
      ∀ (x y : (Beltrami.Deformation.diagramAt F t₀).Generator)
        (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace (F.At t₀) D₀.d)),
        IsWhitneyDisk (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower))
            (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper)) x.1 y.1 u →
          (((Φ a).toHomeomorph : C(_, _)).comp u).HomotopicWith
            ((symmetricMap (F.identify t₀ (τ a))).comp u)
            (IsWhitneyDisk
              (torus (range ∘ ((Beltrami.Deformation.diagramAt F t₀).pushforward (F.identify t₀ (τ
                a))
                (Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a))).lower))
              (torus (range ∘ ((Beltrami.Deformation.diagramAt F t₀).pushforward (F.identify t₀ (τ
                a))
                (Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a))).upper))
              (symmetricHomeomorph (F.identify t₀ (τ a)) x.1)
              (symmetricHomeomorph (F.identify t₀ (τ a)) y.1)) := by
  set A := Beltrami.Deformation.dataAt F A₀ t₀ with hA
  obtain ⟨J, hJpath, hJlim⟩ := exists_nearlySymmetric_family isOpen_univ (mem_univ t₀)
    (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ A.isOpen_nearDiagonal
    A.diagonal_subset hW hWV (fun a _ => hid a) A.metric_mul_I
    (g' := fun a => (Beltrami.Deformation.dataAt F A₀ (τ a)).metric)
    (fun a _ => Beltrami.Deformation.metric_dataAt_identify F A₀ t₀ (τ a)) hsmooth h₀ hJ₀
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 hcount
  obtain ⟨O, hO, hJ₀O, hOpb⟩ := mem_nhdsWithin.1 hpb
  filter_upwards [hJpath, hpa, hJlim.eventually (hO.mem_nhds hJ₀O)] with a hJa hpaa hJaO
  have hoff : EqOn (Φ a) (symmetricHomeomorph (F.identify t₀ (τ a))) Wᶜ := by
    intro x hx
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact (hid a p hx).trans (symmetricMap_mk _ p).symm
  have hJa' : (Beltrami.Deformation.dataAt F A₀ (τ a)).IsPath (J a) := by
    show IsNearlySymmetricPathFor _ (Beltrami.Deformation.dataAt F A₀ (τ a)).nearDiagonal _ (J a)
    rw [Beltrami.Deformation.nearDiagonal_dataAt_eq F A₀ t₀ (τ a),
      ← image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV hoff]
    exact hJa
  obtain ⟨O', hO', hJaO', hO'sub⟩ := exists_isOpen_pullbackPath_mem (Φ a) hJa'.1 hO hJaO
  have htori : ∀ s ∈ torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower) ∪
      torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper), s ∉ W := fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) hs
  refine ⟨fun Reg hReg => ?_, fun s hs => hoff (htori s hs), fun x y u hu => ?_⟩
  · obtain ⟨K, hKO', hK, hKreg⟩ :=
      (Beltrami.Deformation.dataAt F A₀ (τ a)).exists_generic_near hReg hJa' (hO'.mem_nhds hJaO')
    exact ⟨K, hK, hKreg, hab hpaa (hOpb (hO'sub K hKO' hK.1)) K hK rfl⟩
  obtain ⟨H⟩ := F.homotopicWith_comp hτ₀ hid hcont hbase
    (disjoint_left.2 fun s hs => htori s (Or.inl hs))
    (disjoint_left.2 fun s hs => htori s (Or.inr hs))
    (htori _ (Or.inl x.2.1)) (htori _ (Or.inl y.2.1)) hu a
  refine ⟨{ H.toHomotopy with prop' := fun r => ?_ }⟩
  obtain ⟨h1, h2, h3, h4⟩ := H.prop' r
  refine ⟨h1, h2, fun w hw hre => ?_, fun w hw hre => ?_⟩
  · obtain ⟨s, hs, he⟩ := h3 w hw hre
    exact he ▸ (Beltrami.Deformation.diagramAt F t₀).mapsTo_push (F.identify t₀ (τ a)) _ hs
  · obtain ⟨s, hs, he⟩ := h4 w hw hre
    exact he ▸ (Beltrami.Deformation.diagramAt F t₀).mapsTo_push (F.identify t₀ (τ a)) _ hs

/-- **Generic paths at nearby parameters.**  In the situation of
`eventually_forall_generic_pullback` let a generic property be given at every parameter: it holds
at paths that pull back to ones with `Q`. -/
theorem eventually_exists_generic_pullback (hW : IsClosed W)
    (hWV : W ⊆ (Beltrami.Deformation.dataAt F A₀ t₀).nearDiagonal) (hτ₀ : τ t₀ = t₀)
    (hid : ∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
    (hcont : Continuous fun q : ℝ × SymmetricProductSpace (F.At t₀) D₀.d =>
      SymmetricProductSpace.map (F.toBase (τ q.1)) (Φ q.1 q.2))
    (hbase : ∀ a, τ a = t₀ → ∀ x, SymmetricProductSpace.map (F.toBase (τ a)) (Φ a x) =
      SymmetricProductSpace.map (F.toBase t₀) x)
    (h₀ : pullbackPath (Φ t₀) (complexStructurePath (SymmetricProductSpace (F.At (τ t₀)) D₀.d)) =
      complexStructurePath (SymmetricProductSpace (F.At t₀) D₀.d))
    (hsmooth : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin D₀.d → ℂ)) => coefficients
        (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (F.At (τ b.1)) D₀.d)))
        x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D₀.d → ℂ) x₀).target)))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (Beltrami.Deformation.dataAt F A₀ t₀).IsPath J₀)
    (Reg : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t) D₀.d) → Prop)
    (hgen : ∀ t, (Beltrami.Deformation.dataAt F A₀ t).HoldsForGenericPath (Reg t))
    {Q : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d) → Prop}
    (hcount : ∀ᶠ q : ℝ × EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
          (SymmetricProductSpace (F.At t₀) D₀.d) in
        𝓝 t₀ ×ˢ 𝓝[{A | IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) A}] J₀,
      ∀ J, (Beltrami.Deformation.dataAt F A₀ (τ q.1)).IsPath J → pullbackPath (Φ q.1) J = q.2 → Q
        q.2) :
    ∀ᶠ a in 𝓝 t₀, ∃ K, (Beltrami.Deformation.dataAt F A₀ (τ a)).IsPath K ∧ Reg (τ a) K ∧
      Q (pullbackPath (Φ a) K) ∧
      (∀ s ∈ torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower) ∪ torus (range ∘
        (Beltrami.Deformation.diagramAt F t₀).upper),
        Φ a s = symmetricHomeomorph (F.identify t₀ (τ a)) s) ∧
      ∀ (x y : (Beltrami.Deformation.diagramAt F t₀).Generator)
        (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace (F.At t₀) D₀.d)),
        IsWhitneyDisk (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).lower))
            (torus (range ∘ (Beltrami.Deformation.diagramAt F t₀).upper)) x.1 y.1 u →
          (((Φ a).toHomeomorph : C(_, _)).comp u).HomotopicWith
            ((symmetricMap (F.identify t₀ (τ a))).comp u)
            (IsWhitneyDisk
              (torus (range ∘ ((Beltrami.Deformation.diagramAt F t₀).pushforward (F.identify t₀ (τ
                a))
                (Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a))).lower))
              (torus (range ∘ ((Beltrami.Deformation.diagramAt F t₀).pushforward (F.identify t₀ (τ
                a))
                (Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a))).upper))
              (symmetricHomeomorph (F.identify t₀ (τ a)) x.1)
              (symmetricHomeomorph (F.identify t₀ (τ a)) y.1)) := by
  filter_upwards [eventually_forall_generic_pullback F A₀ hW hWV hτ₀ hid hcont hbase h₀ hsmooth
    hJ₀ hcount] with a ⟨hex, htori, hhom⟩
  obtain ⟨K, hK, hKreg, hKQ⟩ := hex _ (hgen (τ a))
  exact ⟨K, hK, hKreg, hKQ, htori, hhom⟩

/-- **Equivalence at nearby parameters.**  Let `Φ a` be the diffeomorphisms of the symmetric
products near `t₀`, entrywise the identity off `W`, and suppose that the paths close to a path
`J₀` of the data at `t₀` that are pullbacks of paths of the data at nearby parameters have the
differential of `J₀`.  Then at every parameter `τ a`, `a` near `t₀`, a path with the generic
property has a complex equivalent to that of `J₀`. -/
theorem eventually_exists_areEquivalent (hW : IsClosed W)
    (hWV : W ⊆ (Beltrami.Deformation.dataAt F A₀ t₀).nearDiagonal) (hτ₀ : τ t₀ = t₀)
    (hid : ∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
    (hcont : Continuous fun q : ℝ × SymmetricProductSpace (F.At t₀) D₀.d =>
      SymmetricProductSpace.map (F.toBase (τ q.1)) (Φ q.1 q.2))
    (hbase : ∀ a, τ a = t₀ → ∀ x, SymmetricProductSpace.map (F.toBase (τ a)) (Φ a x) =
      SymmetricProductSpace.map (F.toBase t₀) x)
    (h₀ : pullbackPath (Φ t₀) (complexStructurePath (SymmetricProductSpace (F.At (τ t₀)) D₀.d)) =
      complexStructurePath (SymmetricProductSpace (F.At t₀) D₀.d))
    (hsmooth : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin D₀.d → ℂ)) => coefficients
        (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (F.At (τ b.1)) D₀.d)))
        x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D₀.d → ℂ) x₀).target)))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (Beltrami.Deformation.dataAt F A₀ t₀).IsPath J₀)
    (Reg : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t) D₀.d) → Prop)
    (hgen : ∀ t, (Beltrami.Deformation.dataAt F A₀ t).HoldsForGenericPath (Reg t))
    (hrefl : AreHatEquivalent (Beltrami.Deformation.diagramAt F t₀) J₀
      (Beltrami.Deformation.pointsAt F z t₀)
      (Beltrami.Deformation.diagramAt F t₀) J₀ (Beltrami.Deformation.pointsAt F z t₀))
    (hcount : ∀ᶠ q : ℝ × EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
          (SymmetricProductSpace (F.At t₀) D₀.d) in
        𝓝 t₀ ×ˢ 𝓝[{A | IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) A}] J₀,
      ∀ J, (Beltrami.Deformation.dataAt F A₀ (τ q.1)).IsPath J → pullbackPath (Φ q.1) J = q.2 →
        (Beltrami.Deformation.diagramAt F t₀).hatDifferential q.2 = (Beltrami.Deformation.diagramAt
          F t₀).hatDifferential J₀) :
    ∀ᶠ a in 𝓝 t₀, ∃ J, (Beltrami.Deformation.dataAt F A₀ (τ a)).IsPath J ∧ Reg (τ a) J ∧
      AreHatEquivalent (Beltrami.Deformation.diagramAt F t₀) J₀ (Beltrami.Deformation.pointsAt F z
        t₀)
        (Beltrami.Deformation.diagramAt F (τ a)) J (Beltrami.Deformation.pointsAt F z (τ a)) := by
  filter_upwards [Beltrami.Deformation.eventually_exists_generic_pullback F A₀ hW hWV hτ₀ hid hcont
    hbase h₀ hsmooth
    hJ₀ Reg hgen (Q := fun q => (Beltrami.Deformation.diagramAt F t₀).hatDifferential q =
      (Beltrami.Deformation.diagramAt F t₀).hatDifferential J₀) hcount] with a ⟨K, hK, hKreg,
        hdiff, htori, hhom⟩
  refine ⟨K, hK, hKreg, ?_⟩
  rw [Beltrami.Deformation.pointsAt_eq_map F z t₀ (τ a)]
  refine (Beltrami.Deformation.diagramAt F t₀).areEquivalent_pushforward (F.identify t₀ (τ a))
    (Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a)) (fun v => ?_) hrefl
  rw [← hdiff]
  exact (Beltrami.Deformation.diagramAt F t₀).hatDifferential_pushforward_of_intertwines _ _
    (fun s hs => htori s (Or.inl hs)) (fun s hs => htori s (Or.inr hs)) hhom
    (intertwines_pullbackPath (Φ a) K) v

end Beltrami.Deformation

end FarFloer.Based
