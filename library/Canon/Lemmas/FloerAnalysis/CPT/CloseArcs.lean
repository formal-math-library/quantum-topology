/-
Whitney disks that are uniformly close have the same class.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.CPT.TorusRetraction
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.MaslovUnique
import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# Close Whitney disks

In a compact manifold with two embedded tori, two Whitney disks that are pointwise close to each
other are homotopic through Whitney disks.  Hence the class of a Whitney disk is locally constant
in the topology of uniform convergence.
-/

open Set Topology Filter unitInterval HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

namespace FloerAnalysis.CPT

variable {X : Type*} [TopologicalSpace X]

/-- Short paths between nearby points, respecting two subsets: an open set around the diagonal
and a continuous family of paths on it, constant for equal points, in the second subset at
`s = 0` and in the first at `s = 1` when both ends are there. -/
structure ShortPaths (Ta Tb : Set X) where
  /-- The pairs of points that are joined. -/
  domain : Set (X × X)
  /-- The paths, as a function of `(s, τ, p, q)`. -/
  path : I × I × X × X → X
  /-- The domain is open. -/
  isOpen : IsOpen domain
  /-- Equal points are joined. -/
  self_mem : ∀ x, (x, x) ∈ domain
  /-- The paths depend continuously on all the variables. -/
  continuousOn : ContinuousOn path {a | a.2.2 ∈ domain}
  /-- The paths lead from the first point to the second. -/
  endpoints : ∀ s p q, (p, q) ∈ domain → path (s, 0, p, q) = p ∧ path (s, 1, p, q) = q
  /-- The paths between equal points are constant. -/
  const : ∀ s τ x, path (s, τ, x, x) = x
  /-- At `s = 0` the second subset is respected. -/
  mem_right : ∀ τ p q, (p, q) ∈ domain → p ∈ Tb → q ∈ Tb → path (0, τ, p, q) ∈ Tb
  /-- At `s = 1` the first subset is respected. -/
  mem_left : ∀ τ p q, (p, q) ∈ domain → p ∈ Ta → q ∈ Ta → path (1, τ, p, q) ∈ Ta

/-- Short paths respecting two embedded tori exist in a compact manifold. -/
theorem nonempty_shortPaths_tori {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X]
    [T2Space X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (fa : C(ι → Circle, X)) (ha : Function.Injective fa)
    (fb : C(κ → Circle, X)) (hb : Function.Injective fb) :
    Nonempty (ShortPaths (range fa) (range fb)) := by
  have : Nonempty X := ⟨fa fun _ => 1⟩
  obtain ⟨N, h, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_twoTargetPaths_tori (E := E) fa ha fb hb
  exact ⟨⟨N, h, h1, h2, h3, h4, h5, h6, h7⟩⟩

section Torus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The torus of a family of disjoint simple curves is the image of an embedded product of
circles. -/
theorem exists_torusMap (hq : Continuous q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' → ∃ π : Equiv.Perm (Fin d), p' = p ∘ π)
    {c : Fin d → Circle → S} (hc : IsCurveFamily c) :
    ∃ f : C(Fin d → Circle, X), Function.Injective f ∧
      range f = torus.model q fun k => range (c k) := by
  refine ⟨⟨fun z => q fun j => c j (z j), hq.comp (continuous_pi fun j =>
    (hc.continuous j).comp (continuous_apply j))⟩, fun z z' h => funext fun j => hc.injective j ?_,
    Subset.antisymm ?_ ?_⟩
  · exact (congrFun (MaslovUnique.eq_of_forall_mem hfib
      (c := fun k => range (c k)) hc.disjoint (p := fun j => c j (z j))
      (p' := fun j => c j (z' j)) (fun k => mem_range_self _) (fun k => mem_range_self _) h) j).symm
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, fun k => mem_range_self _, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    choose z hz using hp
    exact ⟨z, congrArg q (funext hz)⟩

/-- Short paths respecting the two tori of two curve families exist in a compact model of the
symmetric product. -/
theorem nonempty_shortPaths [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [CompactSpace X] [T2Space X]
    (hq : Continuous q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' → ∃ π : Equiv.Perm (Fin d), p' = p ∘ π)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) :
    Nonempty (ShortPaths (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k))) := by
  obtain ⟨fa, hfa, hra⟩ := exists_torusMap hq hfib ha
  obtain ⟨fb, hfb, hrb⟩ := exists_torusMap hq hfib hb
  rw [← hra, ← hrb]
  exact nonempty_shortPaths_tori (E := Fin d → ℂ) fa hfa fb hfb

end Torus

namespace ShortPaths

variable {Ta Tb : Set X} (P : ShortPaths Ta Tb)

/-- The family of arcs between two arcs that are pointwise close is continuous. -/
theorem continuous_path {A : Type*} [TopologicalSpace A] {cs τ : A → I} {p q : A → X}
    (hcs : Continuous cs) (hτ : Continuous τ) (hp : Continuous p) (hq : Continuous q)
    (h : ∀ a, (p a, q a) ∈ P.domain) : Continuous fun a => P.path (cs a, τ a, p a, q a) :=
  P.continuousOn.comp_continuous (hcs.prodMk (hτ.prodMk (hp.prodMk hq))) h

/-- The arc at time `τ` on the way between two pointwise close arcs. -/
noncomputable def between (f g : ArcSpace Ta Tb) (h : ∀ s, (f.1 s, g.1 s) ∈ P.domain) (τ : I) :
    ArcSpace Ta Tb :=
  ⟨⟨fun s => P.path (s, τ, f.1 s, g.1 s),
      P.continuous_path continuous_id continuous_const f.1.continuous g.1.continuous h⟩,
    P.mem_right τ _ _ (h 0) f.2.1 g.2.1, P.mem_left τ _ _ (h 1) f.2.2 g.2.2⟩

/-- **Close paths of arcs are homotopic** with fixed ends. -/
theorem homotopic_of_forall_mem {f g : ArcSpace Ta Tb} (γ γ' : Path f g)
    (h : ∀ t s, ((γ t).1 s, (γ' t).1 s) ∈ P.domain) : γ.Homotopic γ' := by
  have hev : ∀ δ : Path f g, Continuous fun p : (I × I) × I => (δ p.1.2).1 p.2 := fun δ =>
    continuous_eval.comp (((continuous_subtype_val.comp δ.continuous).comp
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have hc : Continuous fun p : (I × I) × I =>
      P.path (p.2, p.1.1, (γ p.1.2).1 p.2, (γ' p.1.2).1 p.2) :=
    P.continuous_path continuous_snd (continuous_fst.comp continuous_fst) (hev γ) (hev γ')
      fun p => h p.1.2 p.2
  refine ⟨{ toFun := fun p => P.between (γ p.2) (γ' p.2) (h p.2) p.1
            continuous_toFun := ?_
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := ?_ }⟩
  · exact Continuous.subtype_mk ((⟨_, hc⟩ : C((I × I) × I, X)).curry.continuous) _
  · exact Subtype.ext (ContinuousMap.ext fun s => (P.endpoints s _ _ (h t s)).1)
  · exact Subtype.ext (ContinuousMap.ext fun s => (P.endpoints s _ _ (h t s)).2)
  · rintro τ t (rfl | rfl)
    · refine Subtype.ext (ContinuousMap.ext fun s => ?_)
      change P.path (s, τ, (γ 0).1 s, (γ' 0).1 s) = (γ 0).1 s
      rw [γ.source, γ'.source]
      exact P.const _ _ _
    · refine Subtype.ext (ContinuousMap.ext fun s => ?_)
      change P.path (s, τ, (γ 1).1 s, (γ' 1).1 s) = (γ 1).1 s
      rw [γ.target, γ'.target]
      exact P.const _ _ _

include P in
/-- **Close Whitney disks have the same class.** -/
theorem whitneyClass_eq_of_forall_mem {x y : X} (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Ta ∩ Tb)
    {u v : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Ta Tb x y u)
    (hv : IsWhitneyDisk Ta Tb x y v) (h : ∀ z, (u z, v z) ∈ P.domain) :
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass Ta Tb x y) = Quot.mk _ ⟨v, hv⟩ := by
  apply (WhitneyPath.classEquiv hx hy).injective
  exact Path.Homotopic.Quotient.eq.2 (P.homotopic_of_forall_mem _ _ fun t s =>
    h (WhitneyPath.strip (t, s)))

/-- The disks that are close to a given one form an open set for uniform convergence. -/
theorem isOpen_setOf_forall_mem_domain (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    IsOpen {v : C(Metric.closedBall (0 : ℂ) 1, X) | ∀ z, (u z, v z) ∈ P.domain} := by
  refine isOpen_iff_eventually.2 fun v hv => ?_
  have hc : Continuous fun a : C(Metric.closedBall (0 : ℂ) 1, X) × Metric.closedBall (0 : ℂ) 1 =>
      (u a.2, a.1 a.2) :=
    (u.continuous.comp continuous_snd).prodMk continuous_eval
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (w : C(Metric.closedBall (0 : ℂ) 1, X)) z => (u z, w z) ∈ P.domain) (x₀ := v)
    fun z _ => hc.continuousAt.eventually_mem (P.isOpen.mem_nhds (x := (u z, v z)) (hv z))]
    with w hw z using hw z (mem_univ z)

include P in
/-- **The class is locally constant**: near a Whitney disk, in the topology of uniform
convergence, all Whitney disks with the same ends have its class. -/
theorem eventually_whitneyClass_eq {x y : X} (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Ta ∩ Tb)
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Ta Tb x y u) :
    ∀ᶠ v in 𝓝 u, ∀ hv : IsWhitneyDisk Ta Tb x y v,
      (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Ta Tb x y) = Quot.mk _ ⟨u, hu⟩ :=
  Filter.mem_of_superset ((P.isOpen_setOf_forall_mem_domain u).mem_nhds fun _ => P.self_mem _)
    fun _ hv hv' => (P.whitneyClass_eq_of_forall_mem hx hy hu hv' hv).symm

end ShortPaths

end FloerAnalysis.CPT
