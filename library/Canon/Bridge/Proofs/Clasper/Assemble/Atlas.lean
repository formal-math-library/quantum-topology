/-
A graph clasper of the other part of the library as a graph clasper over star charts.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Chart
import Canon.Bridge.Proofs.Clasper.TreeIncidence
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.YSurgery

/-!
# A graph clasper of the other part of the library as a graph clasper over star charts

The constituents are numbered kind by kind; the star charts of a model then form an atlas, whose
neighbourhood lies in the region of the clasper.

## Main definitions and results

* `Clasper.exists_kindEquiv`: constituents numbered kind by kind.
* `Clasper.StarModel.clasper`: the graph clasper for the empty link.
* `Clasper.StarModel.isAtlas_starChart`: the star charts form an atlas.
* `Clasper.StarModel.isConnected_carrier_clasper`: it is connected if the clasper is.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

open Canon.Clasper (Constituent)

variable {nl nd nn : ℕ}

/-- The kind of a numbered constituent. -/
def kindOf : Fin nl ⊕ Fin nd ⊕ Fin nn → Constituent :=
  Sum.elim (fun _ => .leaf) (Sum.elim (fun _ => .diskLeaf) fun _ => .node)

/-- The domains of the star charts agree with those of the numbered constituents. -/
theorem starDomain_kindOf (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    starDomain (kindOf c) = chartDomain c := by
  rcases c with l | d | v <;> rfl

/-- Constituents of given kinds can be numbered kind by kind. -/
theorem exists_kindEquiv {N : ℕ} (kind : Fin N → Constituent) :
    ∃ (nl nd nn : ℕ) (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin N), ∀ c, kind (f c) = kindOf c := by
  let e := fun k => (Fintype.equivFin {v // kind v = k}).symm
  let g : _ ⊕ _ ⊕ _ → Fin N := Sum.elim (fun l => (e .leaf l).1)
    (Sum.elim (fun d => (e .diskLeaf d).1) fun v => (e .node v).1)
  have hk : ∀ c, kind (g c) = kindOf c := by
    rintro (l | d | v)
    exacts [(e .leaf l).2, (e .diskLeaf d).2, (e .node v).2]
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => ?_, fun v => ?_⟩
    · have hab := (hk a).symm.trans ((congrArg kind h).trans (hk b))
      rcases a with a | a | a <;> rcases b with b | b | b <;> simp [kindOf] at hab
      all_goals simp only [g, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl ((e .leaf).injective (Subtype.ext h))
      · exact congrArg (Sum.inr ∘ Sum.inl) ((e .diskLeaf).injective (Subtype.ext h))
      · exact congrArg (Sum.inr ∘ Sum.inr) ((e .node).injective (Subtype.ext h))
    · rcases hv : kind v with _ | _ | _
      · exact ⟨.inr (.inr ((e .node).symm ⟨v, hv⟩)), by simp [g]⟩
      · exact ⟨.inl ((e .leaf).symm ⟨v, hv⟩), by simp [g]⟩
      · exact ⟨.inr (.inl ((e .diskLeaf).symm ⟨v, hv⟩)), by simp [g]⟩
  exact ⟨_, _, _, Equiv.ofBijective g hg, hk⟩

/-- The places of a kind-by-kind numbering are the ends of the constituents. -/
def placeEnd : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃
    Σ c : Fin nl ⊕ Fin nd ⊕ Fin nn, Fin (kindOf c).numEnds where
  toFun
    | .inl l => ⟨.inl l, ⟨0, Nat.one_pos⟩⟩
    | .inr (.inl d) => ⟨.inr (.inl d), ⟨0, Nat.one_pos⟩⟩
    | .inr (.inr (v, i)) => ⟨.inr (.inr v), i⟩
  invFun
    | ⟨.inl l, _⟩ => .inl l
    | ⟨.inr (.inl d), _⟩ => .inr (.inl d)
    | ⟨.inr (.inr v), i⟩ => .inr (.inr (v, i))
  left_inv := by rintro (l | d | ⟨v, i⟩) <;> rfl
  right_inv := by
    rintro ⟨l | d | v, j⟩
    · exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
    · exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
    · rfl

/-- A place lies at its constituent and slot. -/
theorem placeEnd_spec (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (placeEnd x).1 = endConstituent x ∧ endSlotOf _ (placeEnd x).2 = endSlot x := by
  rcases x with l | d | ⟨v, i⟩ <;> exact ⟨rfl, rfl⟩

namespace StarModel

variable (m : StarModel) {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (P : Canon.GraphClasper o.toOther)
  (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
  (hf : ∀ c, P.kind (f c) = kindOf c)

/-- A place as an end of the clasper. -/
def endAt : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Σ v, Fin (P.kind v).numEnds :=
  placeEnd.trans (Equiv.sigmaCongr f fun c => finCongr (congrArg Constituent.numEnds (hf c).symm))

omit m in
/-- An end lies at the numbered constituent and slot of its place. -/
theorem endAt_spec (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (endAt P f hf x).1 = f (endConstituent x) ∧
      endSlotOf _ (endAt P f hf x).2 = endSlot x := by
  obtain ⟨h1, h2⟩ := placeEnd_spec x
  refine ⟨congrArg f h1, ?_⟩
  rw [← h2]
  exact Fin.ext rfl

/-- The incidences over star charts. -/
def starEnds : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin P.numEdges × Bool :=
  (endAt P f hf).trans P.endEquiv

/-- The star chart of a numbered constituent. -/
def starChart (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : ℝ × ℂ → M := m.chart P (f c)

include hf in
omit m in
/-- The domain of the star chart of a numbered constituent. -/
theorem starDomain_eq (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    starDomain (P.kind (f c)) = chartDomain c := by
  rw [hf, starDomain_kindOf]

omit [IsManifold (𝓡 3) ∞ M] m in
/-- A point of a band at a place lies in the box of overlap. -/
theorem stdBand_subset_stdOverlap : stdBand ⊆ stdOverlap := fun p ⟨h1, h2, h3, h4⟩ =>
  ⟨by simp [h1], by linarith, by linarith, lt_of_le_of_lt h4 (by norm_num)⟩

/-- At the two ends of an edge a band has one image. -/
theorem image_band_eq (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    m.starChart P f (endConstituent x) '' (slotRot (endSlot x) '' stdBand) =
      m.boxPoint P (endAt P f hf x) '' stdBand := by
  obtain ⟨h1, h2⟩ := endAt_spec P f hf x
  rw [image_image]
  refine image_congr fun q hq => ?_
  rw [← h2, starChart, ← h1]
  exact m.chart_slotRot _ _ (stdBand_subset_stdOverlap hq)

/-- The star charts form an atlas, in standard position with respect to the empty set. -/
theorem isAtlas_starChart : IsAtlas o ∅ (fun l => m.starChart P f (.inl l) '' stdAnnulus)
    (fun d => m.starChart P f (.inr (.inl d)) '' stdDisc)
    (fun v => m.starChart P f (.inr (.inr v)) '' stdDisc)
    (fun e => m.starChart P f (endConstituent ((starEnds P f hf).symm (e, false))) ''
      (slotRot (endSlot ((starEnds P f hf).symm (e, false))) '' stdBand))
    (starEnds P f hf) (m.edgeTwist P) (m.starChart P f) := by
  refine ⟨fun c p hp => ?_, fun c p hp => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun x => ?_, fun c c' p p' hp hp' => ?_, fun l p _ h => h, fun v p _ h => h,
    fun d => ⟨∅, by simp, fun p _ => by simp⟩⟩
  · rw [← starDomain_eq P f hf] at hp
    exact (m.contMDiffAt_chart hp).1.contMDiffWithinAt
  · rw [← starDomain_eq P f hf] at hp
    exact ⟨by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _,
      (m.contMDiffAt_chart hp).2⟩
  · set y := (starEnds P f hf).symm (((starEnds P f hf) x).1, false)
    change m.starChart P f (endConstituent y) '' (slotRot (endSlot y) '' stdBand) = _
    rw [m.image_band_eq P f hf, m.image_band_eq P f hf]
    by_cases hxy : endAt P f hf y = endAt P f hf x
    · rw [hxy]
    have he : (P.endEquiv (endAt P f hf y)).1 = (P.endEquiv (endAt P f hf x)).1 := by
      show ((starEnds P f hf) y).1 = ((starEnds P f hf) x).1
      rw [(starEnds P f hf).apply_symm_apply]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, stdFlip_mem_stdBand _ hq, ((m.boxPoint_eq_iff he hxy
        (stdBand_subset_stdOverlap hq)
        (stdBand_subset_stdOverlap (stdFlip_mem_stdBand _ hq))).2 rfl).symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, stdFlip_mem_stdBand _ hq, (m.boxPoint_eq_iff he hxy
        (stdBand_subset_stdOverlap (stdFlip_mem_stdBand _ hq))
        (stdBand_subset_stdOverlap hq)).2 (stdFlip_stdFlip _ q).symm⟩
  · rw [← starDomain_eq P f hf] at hp hp'
    refine (m.chart_eq_iff hp hp').trans
      (or_congr (and_congr f.injective.eq_iff Iff.rfl) ?_)
    constructor
    · rintro ⟨a, b, hne, he, ha, hb, q, hq, hp, hp'⟩
      obtain ⟨x, rfl⟩ := (endAt P f hf).surjective a
      obtain ⟨y, rfl⟩ := (endAt P f hf).surjective b
      obtain ⟨h1, h2⟩ := endAt_spec P f hf x
      obtain ⟨g1, g2⟩ := endAt_spec P f hf y
      rw [h2] at hp
      rw [g2] at hp'
      exact ⟨x, y, fun h => hne (congrArg _ h), he, f.injective (h1.symm.trans ha),
        f.injective (g1.symm.trans hb), q, hq, hp, hp'⟩
    · rintro ⟨x, y, hne, he, rfl, rfl, q, hq, hp, hp'⟩
      obtain ⟨h1, h2⟩ := endAt_spec P f hf x
      obtain ⟨g1, g2⟩ := endAt_spec P f hf y
      rw [← h2] at hp
      rw [← g2] at hp'
      exact ⟨_, _, (endAt P f hf).injective.ne hne, he, h1, g1, q, hq, hp, hp'⟩

/-- The graph clasper over star charts, for the empty link. -/
def clasper : GraphClasper o (∅ : Set M) where
  numLeaves := nl
  numDiskLeaves := nd
  numNodes := nn
  numEdges := P.numEdges
  leaf l := m.starChart P f (.inl l) '' stdAnnulus
  diskLeaf d := m.starChart P f (.inr (.inl d)) '' stdDisc
  node v := m.starChart P f (.inr (.inr v)) '' stdDisc
  edge e := m.starChart P f (endConstituent ((starEnds P f hf).symm (e, false))) ''
    (slotRot (endSlot ((starEnds P f hf).symm (e, false))) '' stdBand)
  exists_atlas' := ⟨_, _, _, m.isAtlas_starChart P f hf⟩

include hf in
/-- The neighbourhood covered by the star charts lies in the region. -/
theorem image_starChart_subset (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    m.starChart P f c '' chartDomain c ⊆ P.region := by
  rintro _ ⟨p, hp, rfl⟩
  rw [← starDomain_eq P f hf] at hp
  obtain hA | ⟨j, q, hq, rfl⟩ := m.mem_body_or_box hp
  · rw [starChart, m.chart_of_mem hA]
    exact Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (m.mapsTo_bodyMap _ hA)⟩)
  · rw [starChart, m.chart_slotRot _ j hq]
    exact Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ (m.mapsTo_endMap _ _ hq)⟩)

/-- The surface of the clasper over star charts is connected when the clasper is. -/
theorem isConnected_carrier_clasper [T2Space M] (hP : P.IsConnected) :
    IsConnected (m.clasper P f hf).carrier := by
  have : Nonempty (Fin nl ⊕ Fin nd ⊕ Fin nn) := ⟨f.symm ⟨0, hP.1⟩⟩
  refine (m.isAtlas_starChart P f hf).isConnected_of_incidenceGraph ⟨fun c c' => ?_⟩
  suffices H : ∀ w, P.InSameComponent (f c) w →
      (incidenceGraph (starEnds P f hf)).Reachable c (f.symm w) by
    simpa using H _ (hP.2 (f c) (f c'))
  intro w hw
  induction hw with
  | refl => rw [f.symm_apply_apply]
  | @tail a b _ hab ih =>
    obtain ⟨i, j, hij⟩ := hab
    by_cases hne : a = b
    · exact hne ▸ ih
    refine ih.trans (SimpleGraph.Adj.reachable ⟨f.symm.injective.ne hne,
      (endAt P f hf).symm ⟨a, i⟩, (endAt P f hf).symm ⟨b, j⟩, ?_, ?_, ?_⟩)
    · rw [eq_comm, f.symm_apply_eq, ← (endAt_spec P f hf _).1, Equiv.apply_symm_apply]
    · rw [eq_comm, f.symm_apply_eq, ← (endAt_spec P f hf _).1, Equiv.apply_symm_apply]
    · show (P.endEquiv _).1 = (P.endEquiv _).1
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hij

end StarModel

end Clasper
