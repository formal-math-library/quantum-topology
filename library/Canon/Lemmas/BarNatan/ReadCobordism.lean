/-
Cobordisms between smoothings read in another numbering of the boundary points.
-/
import Canon.Lemmas.BarNatan.LoopIso

/-!
# Smoothings and cobordisms read along a numbering

A bijection of the boundary points that carries the arcs of one smoothing to those of another,
with a bijection of the loops, carries cobordisms to cobordisms.  The weights of the components
depend on the arcs alone, so they are kept.  This compares pieces that stand at holes whose
numbers of marked points are equal, but not by definition.

## Main definitions

* `BarNatan.Smoothing.Reading`: one smoothing is another read in a numbering of the points.
* `BarNatan.Cobordism.IsReading`: the same for cobordisms.
-/

namespace BarNatan

variable {m n : ℕ}

/-- The smoothing `O'` is the smoothing `O` with the boundary point `q` read as `φ q`, the loops
of the two being in bijection. -/
structure Smoothing.Reading (φ : Fin m ≃ Fin n) (O : Smoothing m) (O' : Smoothing n) where
  /-- The arcs correspond. -/
  pair_map : ∀ q, O'.pair (φ q) = φ (O.pair q)
  /-- The bijection of the loops. -/
  loop : O.Loop ≃ O'.Loop

variable {φ : Fin m ≃ Fin n} {O₁ O₂ : Smoothing m} {O₁' O₂' : Smoothing n}

/-- The ports of cobordisms between two smoothings, read between the other two. -/
def readPort (a : Smoothing.Reading φ O₁ O₁') (b : Smoothing.Reading φ O₂ O₂') :
    Port O₁ O₂ ≃ Port O₁' O₂' :=
  Equiv.sumCongr φ (Equiv.sumCongr a.loop b.loop)

/-- The cobordism `C'` is the cobordism `C` read along the readings of its two ends. -/
structure Cobordism.IsReading (a : Smoothing.Reading φ O₁ O₁') (b : Smoothing.Reading φ O₂ O₂')
    (C : Cobordism O₁ O₂) (C' : Cobordism O₁' O₂') : Prop where
  /-- Components go to components. -/
  rel_iff : ∀ x y, C'.rel.r (readPort a b x) (readPort a b y) ↔ C.rel.r x y
  /-- The genera are kept. -/
  genus_eq : ∀ x, C'.genus (readPort a b x) = C.genus x
  /-- The components without boundary are the same. -/
  closed_eq : C'.closed = C.closed

/-- Every smoothing is a reading of itself. -/
def Smoothing.Reading.refl (O : Smoothing m) : Smoothing.Reading (Equiv.refl _) O O :=
  ⟨fun _ => rfl, Equiv.refl _⟩

/-- Every cobordism is a reading of itself. -/
theorem Cobordism.IsReading.refl {O O' : Smoothing m} (C : Cobordism O O') :
    Cobordism.IsReading (Smoothing.Reading.refl O) (Smoothing.Reading.refl O') C C := by
  have h : ∀ x, readPort (Smoothing.Reading.refl O) (Smoothing.Reading.refl O') x = x := fun x => by
    rcases x with i | l | l <;> rfl
  exact ⟨fun x y => by rw [h x, h y], fun x => congrArg C.genus (h x), rfl⟩

variable (a : Smoothing.Reading φ O₁ O₁') (b : Smoothing.Reading φ O₂ O₂')

include a b in
/-- The same boundary points lie on one circle. -/
theorem sameCircle_read (i j : Fin m) :
    O₁'.SameCircle O₂' (φ i) (φ j) ↔ O₁.SameCircle O₂ i j := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨φ⟩
  have hturn : Function.Semiconj φ (O₁.turn O₂) (O₁'.turn O₂') := fun q => by
    change φ (O₂.pair (O₁.pair q)) = O₂'.pair (O₁'.pair (φ q))
    rw [a.pair_map, b.pair_map]
  unfold Smoothing.SameCircle
  refine exists_congr fun t => ?_
  rw [← (hturn.iterate_right t) i, a.pair_map, φ.apply_eq_iff_eq, φ.apply_eq_iff_eq]

/-- The weight of a set of ports is kept. -/
theorem partWeight_readPort (g : ℕ) (K : Finset (Port O₁ O₂)) :
    partWeight O₁' O₂' g (K.map (readPort a b).toEmbedding) = partWeight O₁ O₂ g K := by
  have hp : (Finset.univ.filter fun i : Fin n => Sum.inl i ∈ K.map (readPort a b).toEmbedding) =
      (Finset.univ.filter fun i : Fin m => Sum.inl i ∈ K).map φ.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact Iff.rfl
  have hc : ∀ i, Finset.univ.filter (O₁'.SameCircle O₂' (φ i)) =
      (Finset.univ.filter (O₁.SameCircle O₂ i)).map φ.toEmbedding := by
    intro i
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [← sameCircle_read a b, φ.apply_symm_apply]
  have hl : (Finset.univ.filter fun l : O₁'.Loop ⊕ O₂'.Loop =>
      Sum.inr l ∈ K.map (readPort a b).toEmbedding).card =
      (Finset.univ.filter fun l : O₁.Loop ⊕ O₂.Loop => Sum.inr l ∈ K).card := by
    refine (Finset.card_equiv (Equiv.sumCongr a.loop b.loop) fun l => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    have h : (readPort a b).symm (Sum.inr (Equiv.sumCongr a.loop b.loop l)) = Sum.inr l :=
      (Equiv.symm_apply_eq _).2 rfl
    rw [h]
  have hi : ((Finset.univ.filter fun i : Fin n =>
      Sum.inl i ∈ K.map (readPort a b).toEmbedding).image
        fun i => Finset.univ.filter (O₁'.SameCircle O₂' i)) =
      ((Finset.univ.filter fun i : Fin m => Sum.inl i ∈ K).image
        fun i => Finset.univ.filter (O₁.SameCircle O₂ i)).map
        ⟨Finset.map φ.toEmbedding, Finset.map_injective _⟩ := by
    rw [hp, Finset.map_eq_image, Finset.image_image, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => hc i
  unfold partWeight circleCount pointCount
  rw [hi, hl, hp, Finset.card_map, Finset.card_map]

variable {a b} {C : Cobordism O₁ O₂} {C' : Cobordism O₁' O₂'}

/-- The weights of the components inside a set of ports are kept. -/
theorem Cobordism.IsReading.sum_partWeight (h : Cobordism.IsReading a b C C')
    (S : Finset (Port O₁ O₂)) :
    ∑ r ∈ (S.map (readPort a b).toEmbedding).image C'.cls,
        partWeight O₁' O₂' (r.sup C'.genus) r =
      ∑ r ∈ S.image C.cls, partWeight O₁ O₂ (r.sup C.genus) r := by
  have hcls : ∀ x, C'.cls (readPort a b x) = (C.cls x).map (readPort a b).toEmbedding := by
    intro x
    ext y
    rw [Cobordism.mem_cls, Finset.mem_map_equiv, Cobordism.mem_cls, ← h.rel_iff,
      Equiv.apply_symm_apply]
  have h1 : (S.map (readPort a b).toEmbedding).image C'.cls =
      (S.image C.cls).map ⟨Finset.map (readPort a b).toEmbedding, Finset.map_injective _⟩ := by
    rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun p _ => hcls p
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [partWeight_readPort, Finset.sup_map]
  congr 1
  exact Finset.sup_congr rfl fun p _ => h.genus_eq p

end BarNatan
