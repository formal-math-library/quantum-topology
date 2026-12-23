import Canon.CobordismSingularities.Bord

/-!
# Strata without corners and bordisms of length zero

A stratum with no corners is a tuple of disjoint bordisms with a structure for the trivial bundle
over the discrete space of labels.  For such bundles a structure can be moved along any continuous
map of the base.  So, when there is one label, strata without corners are the tuples of disjoint
framed bordisms.  In length `0` a tuple of bordisms with singularities is one stratum without
corners.

## Main results

* `CobordismSingularities.isStratum_zero_iff`: strata without corners are structured tuples.
* `HigherBord.StableStrTuple.relabel_property`: relabelling keeps structured tuples.
* `CobordismSingularities.relabel_isStratum`: forgetting the labels leaves framed tuples.
* `CobordismSingularities.SingularityShape.isTuple_zero_iff`: the simplices of length `0`.
-/

open Bundle

namespace HigherBord

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {r n d l m : ℕ} {k : Fin d → ℕ}

/-- A simplex with a structure for the trivial bundle over `X` gives one over `Y` along every
continuous map `X → Y`, with the same bordisms and the graph moved point by point. -/
theorem StrSimplex.exists_relabel {h : X → Y} (hh : Continuous h)
    (σ : StrSimplex F (Trivial X F) r n d k l) :
    ∃ τ : StrSimplex F (Trivial Y F) r n d k l, τ.toPBordSimplex = σ.toPBordSimplex ∧
      τ.graphInf = (fun z => (z.1, (⟨h z.2.proj, z.2.snd⟩ : TotalSpace F (Trivial Y F)))) ''
        σ.graphInf := by
  refine ⟨StrSimplex.ofContinuous σ.toPBordSimplex (fun x => h (σ.base x))
    (hh.comp σ.continuous_base) (fun x => σ.triv x)
    (((Trivial.homeomorphProd Y F).symm.continuous).comp
      ((hh.prodMap continuous_id).comp
        ((Trivial.homeomorphProd X F).continuous.comp σ.continuous_triv))), rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩

/-- Relabelling the graphs of a tuple of disjoint structured bordisms gives such a tuple. -/
theorem StableStrTuple.relabel_property {h : X → Y} (hh : Continuous h)
    (p : StableStrTuple F (Trivial X F) n d m k l) :
    (∃ r : ℕ, ∀ β : Fin m, ∃ τ : StrSimplex F (Trivial Y F) r n d k l, τ.I = p.1.1 ∧
      τ.graphInf = (fun z => (z.1, (⟨h z.2.proj, z.2.snd⟩ : TotalSpace F (Trivial Y F)))) ''
        p.1.2 β) ∧
    Pairwise (Function.onFun Disjoint fun β => GraphInf.support F (Trivial Y F)
      ((fun z => (z.1, (⟨h z.2.proj, z.2.snd⟩ : TotalSpace F (Trivial Y F)))) '' p.1.2 β)) := by
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := p.2
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hne => ?_⟩
  · obtain ⟨σ, hI, hG⟩ := hσ β
    obtain ⟨τ, hτ, hτG⟩ := σ.exists_relabel hh
    exact ⟨τ, (congrArg PBordSimplex.I hτ).trans hI, hG ▸ hτG⟩
  · simpa [Function.onFun, GraphInf.support, Set.image_image] using hdisj hne

end HigherBord

namespace CobordismSingularities

open HigherBord

variable {r n j l m : ℕ} {L : Type} {K : Fin n → ℕ}

/-- A framing of a part without corners is a structure for the trivial bundle over the labels. -/
theorem isFramedGraph_zero_iff (σ : PBordSimplex r (n - j) n K l)
    (G : Set (StratumGraph n j L l)) :
    IsFramedGraph σ 0 G ↔
      ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n - j)))
          (Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) r (n - j) n K l,
        τ.toPBordSimplex = σ ∧ τ.graphInf = G := by
  have hcb : cornerBundle σ.M 0 = verticalBundle σ.M :=
    Set.ext fun q => ⟨And.left, fun hq => ⟨hq, fun p hp => absurd hp (Nat.not_lt_zero _)⟩⟩
  constructor
  · rintro ⟨F, hF, hlin, rfl⟩
    choose a e he using fun x : σ.M => hlin x.1 x.2 fun p hp => absurd hp (Nat.not_lt_zero _)
    have hF' : ∀ q : verticalBundle σ.M, F ⟨q.1, hcb.symm ▸ q.2⟩ =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (n - j))) (a ⟨q.1.1, q.2.1⟩)
          (e ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :=
      fun q => he ⟨q.1.1, q.2.1⟩ _ rfl
    have hm : Continuous fun q : verticalBundle σ.M =>
        (⟨q.1, hcb.symm ▸ q.2⟩ : cornerBundle σ.M 0) :=
      Continuous.subtype_mk continuous_subtype_val _
    have hc := (hF.comp hm).congr hF'
    have hbase : Continuous a :=
      ((FiberBundle.continuous_proj _ _).comp (hc.comp (Continuous.subtype_mk
        (continuous_subtype_val.prodMk continuous_const)
        fun x : σ.M => ⟨x.2, Submodule.zero_mem _⟩)))
    refine ⟨StrSimplex.ofContinuous σ a hbase e hc, rfl, ?_⟩
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.1, hcb.symm ▸ q.2⟩, Prod.ext rfl (hF' q)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.1, q.2.1⟩, Prod.ext rfl (hF' ⟨q.1, q.2.1⟩).symm⟩
  · rintro ⟨τ, rfl, rfl⟩
    refine ⟨fun q => τ.total ⟨q.1, q.2.1⟩,
      τ.continuous_total.comp (Continuous.subtype_mk continuous_subtype_val _),
      fun x hx _ => ⟨τ.base ⟨x, hx⟩, τ.triv ⟨x, hx⟩, ?_⟩, ?_⟩
    · rintro ⟨⟨y, v⟩, hq⟩ rfl
      rfl
    · ext z
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨⟨q.1, hcb.symm ▸ q.2⟩, rfl⟩
      · rintro ⟨q, rfl⟩
        exact ⟨⟨q.1, q.2.1⟩, rfl⟩

/-- Strata without corners are the tuples of disjoint bordisms with a structure for the trivial
bundle over the labels. -/
theorem isStratum_zero_iff (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : Fin m → Set (StratumGraph n j L l)) :
    IsStratum 0 I G ↔
      (∃ r : ℕ, ∀ β : Fin m, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n - j)))
          (Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) r (n - j) n K l,
        τ.I = I ∧ τ.graphInf = G β) ∧
      Pairwise (Function.onFun Disjoint fun β => GraphInf.support (EuclideanSpace ℝ (Fin (n - j)))
        (Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) (G β)) := by
  constructor
  · rintro ⟨r, σ, hdisj, hσ⟩
    choose τ hτ hτG using fun β => (isFramedGraph_zero_iff _ _).1 (hσ β).2.2
    refine ⟨⟨r, fun β => ⟨τ β, (congrArg PBordSimplex.I (hτ β)).trans (hσ β).1, hτG β⟩⟩,
      fun β β' hne => ?_⟩
    rw [Function.onFun, GraphInf.support, GraphInf.support, ← hτG β, ← hτG β',
      StrSimplex.image_graphInf, StrSimplex.image_graphInf,
      Set.disjoint_image_iff Total.toInf_injective, hτ β, hτ β']
    exact hdisj hne
  · rintro ⟨⟨r, h⟩, hdisj⟩
    choose τ hI hG using h
    refine ⟨r, fun β => (τ β).toPBordSimplex, fun β β' hne => ?_, fun β => ⟨hI β,
      fun x _ p hp => absurd hp (Nat.not_lt_zero _),
      (isFramedGraph_zero_iff _ _).2 ⟨τ β, rfl, hG β⟩⟩⟩
    have hd := hdisj hne
    rw [Function.onFun, GraphInf.support, GraphInf.support, ← hG β, ← hG β',
      StrSimplex.image_graphInf, StrSimplex.image_graphInf,
      Set.disjoint_image_iff Total.toInf_injective] at hd
    exact hd

/-- Forgetting the labels of a stratum without corners leaves a tuple of disjoint framed
bordisms. -/
theorem relabel_isStratum {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum 0 I G) :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin (n - j)))
        (Trivial PUnit (EuclideanSpace ℝ (Fin (n - j)))) (n - j) n m K l,
      p.1.1 = I ∧ ∀ β, p.1.2 β = (fun z => ((z.1, ⟨PUnit.unit, z.2.snd⟩) :
        GraphInf (EuclideanSpace ℝ (Fin (n - j)))
          (Trivial PUnit (EuclideanSpace ℝ (Fin (n - j)))) n l)) '' G β := by
  obtain ⟨h1, h2⟩ := StableStrTuple.relabel_property (Y := PUnit)
    (h := fun _ => PUnit.unit) continuous_const ⟨(I, G), (isStratum_zero_iff I G).1 h⟩
  exact ⟨⟨(I, _), h1, h2⟩, rfl, fun _ => rfl⟩

namespace SingularityShape

/-- In length `0` there are no corners, so the conditions at the cone points hold. -/
theorem hasCones_zero (X : SingularityShape n 0) (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ i : Fin 1, Fin m → Set (X.Graph i l)) : X.HasCones I G :=
  ⟨fun i _ _ _ p hp => absurd
      (Or.inr ⟨Nat.zero_le p, by rw [Fin.eq_zero i]; exact one_dvd _⟩) hp,
    fun i => i.elim0⟩

/-- In length `0` the simplices of the bordisms are the strata without corners. -/
theorem isTuple_zero_iff (X : SingularityShape n 0) (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ i : Fin 1, Fin m → Set (X.Graph i l)) :
    X.IsTuple I G ↔ IsStratum 0 I (G 0) :=
  ⟨fun h => h.1 0, fun h =>
    ⟨fun i => by
      obtain rfl : i = 0 := Fin.eq_zero i
      exact h,
    hasCones_zero X I G, fun i => i.elim0, Nat.zero_le n⟩⟩

end SingularityShape

end CobordismSingularities
