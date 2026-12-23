/-
Along a deformation the hat complexes of nearby parameters are equivalent.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.CONT.Family.PulledComplex
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.DeformedDiagram
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DeformedHomotopy
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Equivalence at nearby parameters

Along a deformation of the complex structure the same circles, basepoints and data give diagrams
with data at every parameter.  Suppose that near a parameter `t₀` the paths that come from paths
of the data at nearby parameters and are close to a path `J₀` of the data at `t₀` have the same
differential as `J₀`.  Then at every parameter near `t₀` some generic path has a complex
equivalent to that of `J₀`: the deformed path can be moved to a generic one, and the identity of
the surface matches generators, classes, indices and multiplicities (Ozsváth and Szabó,
Holomorphic disks, p.50).

## Main definitions

* `FloerAnalysis.Beltrami.Deformation.dataAt`: the data at a parameter.
* `FloerAnalysis.Beltrami.Deformation.pointsAt`: the further points at a parameter.

## Main results

* `FloerAnalysis.Beltrami.Deformation.eventually_exists_generic_pullback`: the generic paths.
* `FloerAnalysis.Beltrami.Deformation.eventually_exists_areEquivalent`: the equivalence.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

noncomputable section

namespace FloerAnalysis

/-- Two bijections that agree off a set inside `V` have the same image of `V`. -/
theorem image_eq_image_of_eqOn_compl {X Y : Type*} {f g : X → Y} (hf : Bijective f)
    (hg : Bijective g) {V W : Set X} (hWV : W ⊆ V) (h : EqOn f g Wᶜ) : f '' V = g '' V := by
  rw [← compl_inj_iff, ← image_compl_eq hf, ← image_compl_eq hg]
  exact (h.mono (compl_subset_compl.2 hWV)).image_eq

/-- A generic property holds at paths arbitrarily close to a given path of the data. -/
theorem NearlySymmetricData.exists_generic_near {D : PointedDiagram} (A : NearlySymmetricData D)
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

variable {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S')

/-- The data at a parameter: the same marked points, the same open set and the metric with the
same area form. -/
def dataAt (A₀ : AnalyticData D₀) (t : ℝ) : AnalyticData (F.diagramAt t) :=
  (F.exists_dataAt A₀ t).choose

/-- The further points at a parameter. -/
def pointsAt (z : Finset D₀.Surface) (t : ℝ) : Finset (F.diagramAt t).Surface :=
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
    F.pointsAt z t = (F.pointsAt z s).map (F.identify s t).toEquiv.toEmbedding := by
  rw [pointsAt, pointsAt, Finset.map_map]
  exact congrArg z.map (Embedding.ext fun _ => rfl)

/-- The open sets at two parameters correspond. -/
theorem nearDiagonal_dataAt_eq (A₀ : AnalyticData D₀) (s t : ℝ) :
    (F.dataAt A₀ t).nearDiagonal =
      symmetricHomeomorph (F.identify s t) '' (F.dataAt A₀ s).nearDiagonal := by
  rw [show (F.dataAt A₀ t).nearDiagonal = _ from (F.exists_dataAt A₀ t).choose_spec.2.1,
    show (F.dataAt A₀ s).nearDiagonal = _ from (F.exists_dataAt A₀ s).choose_spec.2.1, image_image]
  refine image_congr' fun x => ?_
  exact (SymmetricProductSpace.map_map _ _ x).symm

/-- The area forms at two parameters correspond. -/
theorem metric_dataAt_identify (A₀ : AnalyticData D₀) (s t : ℝ) (x : (F.diagramAt s).Surface)
    (v w : ℂ) :
    (F.dataAt A₀ t).metric.inner (F.identify s t x)
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.identify s t) x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (F.identify s t) x w) =
      (F.dataAt A₀ s).metric.inner x (Complex.I * v) w := by
  obtain ⟨b, rfl⟩ : ∃ b, (F.toBase s).symm b = x :=
    ⟨F.toBase s x, (F.toBase s).symm_apply_apply x⟩
  obtain ⟨v', rfl⟩ := mfderiv_surjective (F.toBase s).symm b v
  obtain ⟨w', rfl⟩ := mfderiv_surjective (F.toBase s).symm b w
  have h1 := (F.exists_dataAt A₀ t).choose_spec.2.2 b v' w'
  have h2 := (F.exists_dataAt A₀ s).choose_spec.2.2 b v' w'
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

/-- **Generic paths at nearby parameters.**  Let `Φ a` be the diffeomorphisms of the symmetric
products near `t₀`, entrywise the identity off `W`, and let `Q` hold at the paths close to a path
`J₀` of the data at `t₀` that are pullbacks of paths of the data at nearby parameters.  Then at
every parameter `τ a`, `a` near `t₀`, a path with the generic property pulls back to one with `Q`,
and `Φ a` is the identity on the tori and homotopic to it on the discs. -/
theorem eventually_exists_generic_pullback (hW : IsClosed W)
    (hWV : W ⊆ (F.dataAt A₀ t₀).nearDiagonal) (hτ₀ : τ t₀ = t₀)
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
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀)
    (Reg : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t) D₀.d) → Prop)
    (hgen : ∀ t, (F.dataAt A₀ t).HoldsForGenericPath (Reg t))
    {Q : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d) → Prop}
    (hcount : ∀ᶠ q : ℝ × EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
          (SymmetricProductSpace (F.At t₀) D₀.d) in
        𝓝 t₀ ×ˢ 𝓝[{A | IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) A}] J₀,
      ∀ J, (F.dataAt A₀ (τ q.1)).IsPath J → pullbackPath (Φ q.1) J = q.2 → Q q.2) :
    ∀ᶠ a in 𝓝 t₀, ∃ K, (F.dataAt A₀ (τ a)).IsPath K ∧ Reg (τ a) K ∧
      Q (pullbackPath (Φ a) K) ∧
      (∀ s ∈ torus (range ∘ (F.diagramAt t₀).lower) ∪ torus (range ∘ (F.diagramAt t₀).upper),
        Φ a s = symmetricHomeomorph (F.identify t₀ (τ a)) s) ∧
      ∀ (x y : (F.diagramAt t₀).Generator)
        (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace (F.At t₀) D₀.d)),
        IsWhitneyDisk (torus (range ∘ (F.diagramAt t₀).lower))
            (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 u →
          (((Φ a).toHomeomorph : C(_, _)).comp u).HomotopicWith
            ((symmetricMap (F.identify t₀ (τ a))).comp u)
            (IsWhitneyDisk
              (torus (range ∘ ((F.diagramAt t₀).pushforward (F.identify t₀ (τ a))
                (F.isOrientationPreservingOn_identify t₀ (τ a))).lower))
              (torus (range ∘ ((F.diagramAt t₀).pushforward (F.identify t₀ (τ a))
                (F.isOrientationPreservingOn_identify t₀ (τ a))).upper))
              (symmetricHomeomorph (F.identify t₀ (τ a)) x.1)
              (symmetricHomeomorph (F.identify t₀ (τ a)) y.1)) := by
  set A := F.dataAt A₀ t₀ with hA
  obtain ⟨J, hJpath, hJlim⟩ := exists_nearlySymmetric_family isOpen_univ (mem_univ t₀)
    (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ A.isOpen_nearDiagonal
    A.diagonal_subset hW hWV (fun a _ => hid a) A.metric_mul_I
    (g' := fun a => (F.dataAt A₀ (τ a)).metric)
    (fun a _ => F.metric_dataAt_identify A₀ t₀ (τ a)) hsmooth h₀ hJ₀
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 hcount
  obtain ⟨O, hO, hJ₀O, hOpb⟩ := mem_nhdsWithin.1 hpb
  filter_upwards [hJpath, hpa, hJlim.eventually (hO.mem_nhds hJ₀O)] with a hJa hpaa hJaO
  have hoff : EqOn (Φ a) (symmetricHomeomorph (F.identify t₀ (τ a))) Wᶜ := by
    intro x hx
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact (hid a p hx).trans (symmetricMap_mk _ p).symm
  have hJa' : (F.dataAt A₀ (τ a)).IsPath (J a) := by
    show IsNearlySymmetricPathFor _ (F.dataAt A₀ (τ a)).nearDiagonal _ (J a)
    rw [F.nearDiagonal_dataAt_eq A₀ t₀ (τ a),
      ← image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV hoff]
    exact hJa
  obtain ⟨O', hO', hJaO', hO'sub⟩ := mem_nhdsWithin.1
    (Filter.mem_map.1 (tendsto_pullbackPath (Φ a) hJa'.1 (hO.mem_nhds hJaO)))
  obtain ⟨K, hKO', hK, hKreg⟩ :=
    (F.dataAt A₀ (τ a)).exists_generic_near (hgen (τ a)) hJa' (hO'.mem_nhds hJaO')
  have hKac : IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) (pullbackPath (Φ a) K) :=
    (isAlmostComplexPath_iff (intertwines_pullbackPath (Φ a) K)).1 hK.1
  have hpbK : pb (pullbackPath (Φ a) K) := hOpb ⟨mem_preimage.1 (hO'sub ⟨hKO', hK.1⟩), hKac⟩
  have htori : ∀ s ∈ torus (range ∘ (F.diagramAt t₀).lower) ∪
      torus (range ∘ (F.diagramAt t₀).upper), s ∉ W := fun s hs hsW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hsW)) hs
  refine ⟨K, hK, hKreg, hab hpaa hpbK K hK rfl, fun s hs => hoff (htori s hs),
    fun x y u hu => ?_⟩
  obtain ⟨H⟩ := F.homotopicWith_comp hτ₀ hid hcont hbase
    (disjoint_left.2 fun s hs => htori s (Or.inl hs))
    (disjoint_left.2 fun s hs => htori s (Or.inr hs))
    (htori _ (Or.inl x.2.1)) (htori _ (Or.inl y.2.1)) hu a
  refine ⟨{ H.toHomotopy with prop' := fun r => ?_ }⟩
  obtain ⟨h1, h2, h3, h4⟩ := H.prop' r
  refine ⟨h1, h2, fun w hw hre => ?_, fun w hw hre => ?_⟩
  · obtain ⟨s, hs, he⟩ := h3 w hw hre
    exact he ▸ (F.diagramAt t₀).mapsTo_push (F.identify t₀ (τ a)) _ hs
  · obtain ⟨s, hs, he⟩ := h4 w hw hre
    exact he ▸ (F.diagramAt t₀).mapsTo_push (F.identify t₀ (τ a)) _ hs

/-- **Equivalence at nearby parameters.**  Let `Φ a` be the diffeomorphisms of the symmetric
products near `t₀`, entrywise the identity off `W`, and suppose that the paths close to a path
`J₀` of the data at `t₀` that are pullbacks of paths of the data at nearby parameters have the
differential of `J₀`.  Then at every parameter `τ a`, `a` near `t₀`, a path with the generic
property has a complex equivalent to that of `J₀`. -/
theorem eventually_exists_areEquivalent (hW : IsClosed W)
    (hWV : W ⊆ (F.dataAt A₀ t₀).nearDiagonal) (hτ₀ : τ t₀ = t₀)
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
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀)
    (Reg : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t) D₀.d) → Prop)
    (hgen : ∀ t, (F.dataAt A₀ t).HoldsForGenericPath (Reg t))
    (hrefl : AreHatEquivalent (F.diagramAt t₀) J₀ (F.pointsAt z t₀)
      (F.diagramAt t₀) J₀ (F.pointsAt z t₀))
    (hcount : ∀ᶠ q : ℝ × EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
          (SymmetricProductSpace (F.At t₀) D₀.d) in
        𝓝 t₀ ×ˢ 𝓝[{A | IsAlmostComplexPath 𝓘(ℝ, Fin D₀.d → ℂ) A}] J₀,
      ∀ J, (F.dataAt A₀ (τ q.1)).IsPath J → pullbackPath (Φ q.1) J = q.2 →
        (F.diagramAt t₀).hatDifferential q.2 = (F.diagramAt t₀).hatDifferential J₀) :
    ∀ᶠ a in 𝓝 t₀, ∃ J, (F.dataAt A₀ (τ a)).IsPath J ∧ Reg (τ a) J ∧
      AreHatEquivalent (F.diagramAt t₀) J₀ (F.pointsAt z t₀)
        (F.diagramAt (τ a)) J (F.pointsAt z (τ a)) := by
  filter_upwards [F.eventually_exists_generic_pullback A₀ hW hWV hτ₀ hid hcont hbase h₀ hsmooth
    hJ₀ Reg hgen (Q := fun q => (F.diagramAt t₀).hatDifferential q =
      (F.diagramAt t₀).hatDifferential J₀) hcount] with a ⟨K, hK, hKreg, hdiff, htori, hhom⟩
  refine ⟨K, hK, hKreg, ?_⟩
  rw [F.pointsAt_eq_map z t₀ (τ a)]
  refine (F.diagramAt t₀).areEquivalent_pushforward (F.identify t₀ (τ a))
    (F.isOrientationPreservingOn_identify t₀ (τ a)) (fun v => ?_) hrefl
  rw [← hdiff]
  exact (F.diagramAt t₀).hatDifferential_pushforward_of_intertwines _ _
    (fun s hs => htori s (Or.inl hs)) (fun s hs => htori s (Or.inr hs)) hhom
    (intertwines_pullbackPath (Φ a) K) v

end Beltrami.Deformation

end FloerAnalysis
