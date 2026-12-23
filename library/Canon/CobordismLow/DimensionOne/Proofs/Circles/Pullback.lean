import Canon.CobordismLow.DimensionOne.Proofs.Setting

/-!
# Families of bordisms pulled back along continuous maps of parameters

The simplicial maps of the continuous bordisms pull a family back along an affine map of simplices.
A family pulls back along every continuous map of simplices, compatibly with the simplicial maps
and with the maps of labels and intervals; this is what covers of the parameters need.

## Main definitions

* `CobordismLow.DimensionOne.pullFamily`: the pullback of a family along a continuous map.
* `CobordismLow.DimensionOne.pullPoint`: the point under a point of a pullback.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism

namespace CobordismLow.DimensionOne

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b c : ℕ}

/-- A grid of intervals composed with a continuous map of parameters. -/
def pullGrid (u : C(TopologicalSimplex a, TopologicalSimplex b)) (I : IntervalGrid k b) :
    IntervalGrid k a := fun i ↦
  { lo := fun j ↦ (I i).lo j ∘ u
    hi := fun j ↦ (I i).hi j ∘ u
    continuous_lo := fun j ↦ ((I i).continuous_lo j).comp u.continuous
    continuous_hi := fun j ↦ ((I i).continuous_hi j).comp u.continuous
    lo_lt_hi := fun j s ↦ (I i).lo_lt_hi j (u s)
    monotone_lo := fun s ↦ (I i).monotone_lo (u s)
    monotone_hi := fun s ↦ (I i).monotone_hi (u s) }

/-- A family of bordisms pulls back along a continuous map of parameters. -/
theorem isBordismFamily_pull (u : C(TopologicalSimplex a, TopologicalSimplex b))
    {I : IntervalGrid k b} {M : Set (Point n b)} (hM : IsBordismFamily I M) :
    IsBordismFamily (pullGrid u I) (Prod.map id u ⁻¹' M) where
  mem_box _ hp := hM.mem_box _ hp
  exists_chart := by
    obtain ⟨N, hN, hfam⟩ := hM.exists_chart
    exact ⟨N, fun p hp j hj ↦ hN _ hp j hj, hfam.preimage u.continuous⟩
  isClosed _ hp hbox :=
    hM.isClosed _ ((continuous_id.prodMap u.continuous).closure_preimage_subset M hp) hbox
  proper K hK hKbox := by
    have hK'box : Prod.map id u '' K ⊆ I.box := by
      rintro _ ⟨x, hx, rfl⟩
      exact hKbox hx
    have hL := hM.proper _ (hK.image (continuous_id.prodMap u.continuous)) hK'box
    have heq : Prod.map id u ⁻¹' M ∩ timeParam ⁻¹' K = timeParam ⁻¹' K ∩
        (fun q : Point n a ↦ (q.1, u q.2)) ⁻¹' (M ∩ timeParam ⁻¹' (Prod.map id u '' K)) :=
      Set.ext fun q ↦ ⟨fun h ↦ ⟨h.2, h.1, _, h.2, rfl⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
    rw [heq]
    exact ((hL.image continuous_fst).prod (hK.image continuous_snd)).of_isClosed_subset
      ((hK.isClosed.preimage continuous_timeParam).inter
        (hL.isClosed.preimage (continuous_id.prodMap u.continuous)))
      fun q hq ↦ ⟨⟨_, hq.2, rfl⟩, ⟨_, hq.1, rfl⟩⟩
  bounded := hM.bounded.subset (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hq, rfl⟩)
  submersive p hp i j hij := hM.submersive _ hp i j hij

/-- The pullback of a family along a continuous map of parameters. -/
def pullFamily (u : C(TopologicalSimplex a, TopologicalSimplex b))
    (σ : BordismFamily n m k b) : BordismFamily n m k a where
  intervals := pullGrid u σ.intervals
  part β := Prod.map id u ⁻¹' σ.part β
  isBordismFamily β := isBordismFamily_pull u (σ.isBordismFamily β)
  disjoint _ _ h := (σ.disjoint h).preimage _

/-- The members of a pullback are members of the family. -/
theorem fibre_total_pullFamily (u : C(TopologicalSimplex a, TopologicalSimplex b))
    (σ : BordismFamily n m k b) (s : TopologicalSimplex a) :
    fibre (pullFamily u σ).total s = fibre σ.total (u s) := by
  simp only [fibre, BordismFamily.total, pullFamily, mem_iUnion, mem_preimage]
  rfl

/-- Pullbacks along continuous maps compose. -/
theorem pullFamily_pullFamily (v : C(TopologicalSimplex a, TopologicalSimplex b))
    (u : C(TopologicalSimplex b, TopologicalSimplex c)) (σ : BordismFamily n m k c) :
    pullFamily v (pullFamily u σ) = pullFamily (u.comp v) σ :=
  rfl

/-- The pullback along an affine map of simplices is the simplicial map. -/
theorem pullFamily_map {a b : SimplexCategory} (f : a ⟶ b) (σ : BordismFamily n m k b.len) :
    pullFamily (TopologicalSimplex.map f) σ = σ.reindex some (fun _ ↦ OrderHom.id) f := by
  refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  exact ⟨fun hp ↦ ⟨(σ.isBordismFamily β).mem_box _ hp, β, rfl, hp⟩,
    fun ⟨_, _, h, hp⟩ ↦ Option.some_injective _ h ▸ hp⟩

variable {a b c : SimplexCategory}

/-- The point of a family under a point of its pullback. -/
def pullPoint (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (σ : BordismFamily n m k b.len) (p : (pullFamily u σ).total) : σ.total :=
  ⟨(p.1.1, u p.1.2), show p.1.1 ∈ fibre σ.total (u p.1.2) from
    fibre_total_pullFamily u σ p.1.2 ▸ p.2⟩

/-- The map to the base is continuous. -/
theorem continuous_pullPoint (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (σ : BordismFamily n m k b.len) : Continuous (pullPoint u σ) :=
  ((continuous_id.prodMap u.continuous).comp continuous_subtype_val).subtype_mk _

end CobordismLow.DimensionOne
