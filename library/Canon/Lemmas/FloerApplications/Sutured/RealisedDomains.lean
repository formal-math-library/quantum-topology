/-
Domains of classes of a balanced diagram realised inside a compact part of the surface.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer
import Canon.Sutured.Floer

/-!
# Realising all domains in a compact set

The domains of the classes of discs of a balanced diagram between two of its finitely many
generators are those of one class plus those of the periodic classes, and these form a finitely
generated group, as a domain is determined by its values at finitely many marked points.  So
finitely many discs realise all domains by juxtaposition, and the points of these lie in a
compact set.

## Main definitions and results

* `FarFloer.Sutured.RealisesDomains`: every domain is that of a disc with points in a set.
* `FarFloer.Sutured.exists_compact_realisesDomains`: some compact set realises all domains.
-/

open scoped Manifold ContDiff
open Set Function Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- Every class of discs between generators has the domain of a class with a representative all
of whose points lie in the set. -/
def RealisesDomains (D : BalancedDiagram γ) [Nonempty D.Surface] (K : Set D.Surface) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∃ (u : C(closedBall (0 : ℂ) 1, D.SymProduct))
      (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
      (f : D.Surface → ℤ),
      (∀ z, ∀ p ∈ points (u z), p ∈ K) ∧ IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) f

/-- A larger set realises all domains too. -/
theorem RealisesDomains.mono {K K' : Set D.Surface} (h : RealisesDomains D K) (hKK : K ⊆ K') :
    RealisesDomains D K' := fun x y φ => by
  obtain ⟨u, hu, f, hpts, h₁, h₂⟩ := h x y φ
  exact ⟨u, hu, f, fun z p hp => hKK (hpts z p hp), h₁, h₂⟩

/-- **A compact set realises all domains.** -/
theorem exists_compact_realisesDomains
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ K : Set D.Surface, IsCompact K ∧ RealisesDomains D K := by
  classical
  set a := range ∘ D.lower
  set b := range ∘ D.upper
  have : Finite D.Generator := by
    have := D.t2Space_surface
    exact (FloerAnalysis.finite_generators D.isCurveFamily_lower D.isCurveFamily_upper
      D.transverse).to_subtype
  have : Finite T.marked := T.exists_isNearlySymmetric.choose_spec.1.1.to_subtype
  -- values at the marked points determine a domain
  have hdet : ∀ {x y : D.Generator} {φ φ' : WhitneyClass (torus a) (torus b) x.1 y.1}
      {f f' : D.Surface → ℤ}, IsDomain a b φ f → IsDomain a b φ' f' →
      (∀ m : T.marked, f m = f' m) → IsDomain a b φ' f := by
    intro x y φ φ' f f' hf hf' hm p hp n
    obtain ⟨m, hmm, hmc⟩ := T.meetsEveryRegion p (by rwa [offCurves_eq] at hp)
    rw [← offCurves_eq] at hmc
    have hca : ∀ k, IsClosed (a k) := D.isCurveFamily_lower.isClosed_range
    have hcb : ∀ k, IsClosed (b k) := D.isCurveFamily_upper.isClosed_range
    rw [hf' p hp n, show f p = f' p by
      rw [← hf.eq_of_mem_connectedComponentIn hca hcb hp hmc,
        ← hf'.eq_of_mem_connectedComponentIn hca hcb hp hmc, hm ⟨m, hmm⟩]]
  -- the periodic domains at a generator, at the marked points
  let P : D.Generator → AddSubgroup (T.marked → ℤ) := fun x =>
    { carrier := {v | ∃ (φ : WhitneyClass (torus a) (torus b) x.1 x.1) (f : D.Surface → ℤ),
        IsDomain a b φ f ∧ ∀ m : T.marked, f m = v m}
      zero_mem' := ⟨_, 0, Signs.isDomain_refl x.2, fun _ => rfl⟩
      add_mem' := by
        rintro v w ⟨φ, f, hf, hv⟩ ⟨ψ, g, hg, hw⟩
        exact ⟨_, f + g, isDomain_juxtapose x.2 x.2 x.2 hf hg, fun m => by simp [hv m, hw m]⟩
      neg_mem' := by
        rintro v ⟨φ, f, hf, hv⟩
        obtain ⟨ψ, -, hψ⟩ := Signs.exists_inverse x.2 x.2 φ
        exact ⟨ψ, -f, hψ f hf, fun m => by simp [hv m]⟩ }
  have hfg : ∀ x, ∃ S : Finset (T.marked → ℤ), AddSubgroup.closure (S : Set _) = P x := fun x => by
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian (AddSubgroup.toIntSubmodule (P x))
    refine ⟨S, ?_⟩
    rw [← Submodule.span_int_eq_addSubgroupClosure, hS]
    rfl
  choose S hS using hfg
  -- chosen discs: constants, one per joined pair, generators of the periodic domains
  have hbase : ∀ q : (x : D.Generator) × {y : D.Generator //
      Nonempty (WhitneyClass (torus a) (torus b) x.1 y.1)},
      ∃ u : C(closedBall (0 : ℂ) 1, D.SymProduct),
        IsWhitneyDisk (torus a) (torus b) q.1.1 q.2.1.1 u := by
    rintro ⟨x, y, ⟨φ⟩⟩
    obtain ⟨u, -⟩ := Quot.exists_rep φ
    exact ⟨u.1, u.2⟩
  choose ub hub using hbase
  have hgen : ∀ q : (x : D.Generator) × ↥((S x : Set (T.marked → ℤ)) ∪ -(S x : Set _)),
      ∃ (u : C(closedBall (0 : ℂ) 1, D.SymProduct))
        (hu : IsWhitneyDisk (torus a) (torus b) q.1.1 q.1.1 u) (f : D.Surface → ℤ),
        IsDomain a b (Quot.mk _ ⟨u, hu⟩) f ∧ ∀ m : T.marked, f m = q.2.1 m := by
    rintro ⟨x, v, hv⟩
    have hmem : v ∈ P x := by
      rw [← hS x]
      rcases hv with hv | hv
      · exact AddSubgroup.subset_closure hv
      · exact neg_neg v ▸ neg_mem (AddSubgroup.subset_closure hv)
    obtain ⟨φ, f, hf, hm⟩ := hmem
    obtain ⟨u, rfl⟩ := Quot.exists_rep φ
    exact ⟨u.1, u.2, f, hf, hm⟩
  choose ug hug fg hfgd hfgm using hgen
  choose Kb hKb hKbm using fun q => D.exists_compact_points (ub q)
  choose Kg hKg hKgm using fun q => D.exists_compact_points (ug q)
  choose Kc hKc hKcm using fun x : D.Generator =>
    D.exists_compact_points (ContinuousMap.const (closedBall (0 : ℂ) 1) x.1)
  have : ∀ x, Finite ↥((S x : Set (T.marked → ℤ)) ∪ -(S x : Set _)) := fun x =>
    ((S x).finite_toSet.union (S x).finite_toSet.neg).to_subtype
  refine ⟨(⋃ q, Kb q) ∪ ((⋃ q, Kg q) ∪ ⋃ x, Kc x),
    (isCompact_iUnion hKb).union ((isCompact_iUnion hKg).union (isCompact_iUnion hKc)), ?_⟩
  set K := (⋃ q, Kb q) ∪ ((⋃ q, Kg q) ∪ ⋃ x, Kc x)
  -- discs in the set may be juxtaposed
  have hjux : ∀ {x y z : D.Generator} (u : {u // IsWhitneyDisk (torus a) (torus b) x.1 y.1 u})
      (v : {v // IsWhitneyDisk (torus a) (torus b) y.1 z.1 v}),
      (∀ w, ∀ p ∈ points (u.1 w), p ∈ K) → (∀ w, ∀ p ∈ points (v.1 w), p ∈ K) →
      ∀ w, ∀ p ∈ points (juxtaposeDisk u v w), p ∈ K := fun u v hu hv w p hp => by
    simp only [juxtaposeDisk, ContinuousMap.coe_mk] at hp
    split_ifs at hp
    exacts [hu _ p hp, hv _ p hp]
  -- every periodic domain is realised
  have hper : ∀ x, ∀ v ∈ P x, ∃ (u : C(closedBall (0 : ℂ) 1, D.SymProduct))
      (hu : IsWhitneyDisk (torus a) (torus b) x.1 x.1 u) (f : D.Surface → ℤ),
      (∀ z, ∀ p ∈ points (u z), p ∈ K) ∧ IsDomain a b (Quot.mk _ ⟨u, hu⟩) f ∧
        ∀ m : T.marked, f m = v m := by
    intro x v hv
    rw [← hS x, ← AddSubgroup.mem_toAddSubmonoid, AddSubgroup.closure_toAddSubmonoid] at hv
    induction hv using AddSubmonoid.closure_induction with
    | mem w hw => exact ⟨_, hug ⟨x, w, hw⟩, _, fun z p hp =>
        Or.inr (Or.inl (mem_iUnion.2 ⟨_, hKgm ⟨x, w, hw⟩ z p hp⟩)), hfgd ⟨x, w, hw⟩,
        hfgm ⟨x, w, hw⟩⟩
    | zero =>
      have hc : IsWhitneyDisk (torus a) (torus b) x.1 x.1 (ContinuousMap.const _ x.1) :=
        ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
      obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨_, hc⟩ :
        WhitneyClass (torus a) (torus b) x.1 x.1)
      refine ⟨_, hc, f, fun z p hp => Or.inr (Or.inr (mem_iUnion.2 ⟨x, hKcm x z p hp⟩)), hf,
        fun m => ?_⟩
      have hmo : (m : D.Surface) ∈ offCurves a b := by
        rw [offCurves_eq]
        exact fun h => disjoint_left.1 T.exists_isNearlySymmetric.choose_spec.1.2.1 m.2 h
      refine ((hf _ hmo 0).1 (Stab.hasClassMultiplicity_zero_of_notMem_points hc fun z hz =>
        ?_)).symm
      obtain ⟨Q, hQ, he⟩ := x.2.1
      rw [ContinuousMap.const_apply, ← he] at hz
      obtain ⟨k, hk⟩ := mem_points_mk.1 hz
      exact (notMem_of_mem_offCurves hmo).1 k (hk ▸ hQ k)
    | add v w _ _ hv hw =>
      obtain ⟨u₁, h₁, f₁, hp₁, hd₁, hm₁⟩ := hv
      obtain ⟨u₂, h₂, f₂, hp₂, hd₂, hm₂⟩ := hw
      exact ⟨_, isWhitneyDisk_juxtaposeDisk ⟨u₁, h₁⟩ ⟨u₂, h₂⟩, f₁ + f₂, hjux _ _ hp₁ hp₂,
        isDomain_juxtapose x.2 x.2 x.2 hd₁ hd₂, fun m => by simp [hm₁ m, hm₂ m]⟩
  intro x y φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  set q : (x : D.Generator) × {y : D.Generator //
    Nonempty (WhitneyClass (torus a) (torus b) x.1 y.1)} := ⟨x, y, ⟨φ⟩⟩
  obtain ⟨f₀, hf₀⟩ := exists_isDomain (Quot.mk _ ⟨ub q, hub q⟩ :
    WhitneyClass (torus a) (torus b) x.1 y.1)
  obtain ⟨ψ, -, hψ⟩ := Signs.exists_inverse x.2 y.2 (Quot.mk _ ⟨ub q, hub q⟩)
  obtain ⟨u, hu, g, hup, hg, hgm⟩ := hper x (fun m => f m - f₀ m)
    ⟨_, f + -f₀, isDomain_juxtapose x.2 y.2 x.2 hf (hψ f₀ hf₀), fun m => by
      simp [sub_eq_add_neg]⟩
  refine ⟨_, isWhitneyDisk_juxtaposeDisk ⟨u, hu⟩ ⟨ub q, hub q⟩, f,
    hjux _ _ hup (fun z p hp => Or.inl (mem_iUnion.2 ⟨q, hKbm q z p hp⟩)), hf,
    hdet hf (isDomain_juxtapose x.2 x.2 y.2 hg hf₀) fun m => by simp [hgm m]⟩

end FarFloer.Sutured

end
