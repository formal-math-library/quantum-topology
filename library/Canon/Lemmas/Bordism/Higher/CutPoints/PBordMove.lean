import Canon.Lemmas.Bordism.Higher.CutPoints.Simplices
import Canon.Lemmas.Bordism.Higher.CutPoints.SpreadSmooth
import Canon.Lemmas.Bordism.Higher.CutPoints.Transport

/-!
# Tuples of bordisms pulled back along changes of the times

A change of the times that sends each interval of a new sequence into the corresponding interval of
an old one pulls bordisms with the old intervals back to bordisms with the new ones.  This holds for
tuples of disjoint structured bordisms and for those with coloured boundary and boundary theory.

## Main definitions

* `HigherBord.IsTimeMove φ φ' I I'`: the change of the times sends `I'` into `I`.
* `HigherBord.StableStrTuple.timePull`, `HigherBord.StableFrBdryTuple.timePull`: the pulled back
  tuples.
-/

open Bundle

noncomputable section

namespace HigherBord

variable {n d l l' m m' : ℕ} {k : Fin d → ℕ}

/-- The change of the times `φ` sends each interval of `I'` into the same interval of `I`. -/
structure IsTimeMove (φ φ' : Fin d → ℝ → ExtSimplex l → ℝ)
    (I I' : ∀ i : Fin d, IntSimplex (k i) l) : Prop extends IsTimeChange φ φ' where
  mem : ∀ i j t s, (I' i).a j s ≤ t → t ≤ (I' i).b j s →
    (I i).a j s ≤ φ i t s ∧ φ i t s ≤ (I i).b j s

variable {φ φ' : Fin d → ℝ → ExtSimplex l → ℝ} {I I' : ∀ i : Fin d, IntSimplex (k i) l}

/-- The new boxes are sent into the old ones. -/
theorem IsTimeMove.boxFamily_subset (h : IsTimeMove φ φ' I I') :
    boxFamily I' ⊆ timeBase φ ⁻¹' boxFamily I := fun q hq i =>
  ⟨(h.mem i 0 _ q.2 le_rfl ((I' i).lt 0 q.2).le).1.trans_lt (h.strictMono i q.2 (hq i).1),
    (h.strictMono i q.2 (hq i).2).trans_le
      (h.mem i (Fin.last _) _ q.2 ((I' i).lt _ q.2).le le_rfl).2⟩

/-- Bending every time towards its box sends the intervals in between into the given ones. -/
theorem isTimeMove_spread (I : ∀ i : Fin d, IntSimplex (k i) l) (w : Fin (l + 1) → ℝ) :
    IsTimeMove (spreadMap I w) (spreadRate I w) I fun i => (I i).spread w where
  toIsTimeChange := isTimeChange_spreadMap I w
  mem _ _ _ _ ha hb := ⟨le_spreadMap ha, spreadMap_le hb⟩

/-- The graph `G` with its times bent towards the boxes of `I`, at the time given by the values `w`
at the vertices. -/
def spreadGraph {X F : Type} {E : X → Type} (I : ∀ i : Fin d, IntSimplex (k i) l)
    (w : Fin (l + 1) → ℝ) (G : Set (GraphInf F E d l)) : Set (GraphInf F E d l) :=
  timePull (spreadMap I w) (spreadRate I w) (boxFamily fun i => (I i).spread w) G

/-- With the value zero at all vertices a graph does not change. -/
theorem spreadGraph_zero {X F : Type} {E : X → Type} {G : Set (GraphInf F E d l)}
    (hG : G ⊆ {z | z.1.1.2 ∈ boxFamily I}) : spreadGraph I (fun _ => 0) G = G := by
  have hI : (fun i => (I i).spread fun _ => 0) = I := funext fun i => IntSimplex.spread_zero
  ext z
  rw [spreadGraph, timePull, Set.mem_ofPred_eq, timeGraph_spread_zero, hI]
  exact ⟨fun h => h.2, fun h => ⟨hG h, h⟩⟩

/-- Bending the times is compatible with maps of extended simplices. -/
theorem preimage_map_spreadGraph {X F : Type} {E : X → Type} (f : Fin (l' + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ) (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' spreadGraph I w G =
      spreadGraph (fun i => (I i).spatial f) (w ∘ f) (GraphInf.map f ⁻¹' G) := by
  have h : (fun i => ((I i).spread w).spatial f) =
      fun i => ((I i).spatial f).spread (w ∘ f) := funext fun i => IntSimplex.spatial_spread f
  ext z
  rw [spreadGraph, spreadGraph, ← h]
  exact and_congr_right fun _ => Iff.of_eq (congrArg (· ∈ G) (map_timeGraph_spread f z).symm)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A structured bordism is pulled back along a change of the times. -/
theorem StrSimplex.exists_timePull {r : ℕ} (σ : StrSimplex F E r n d k l)
    (h : IsTimeMove φ φ' σ.I I') : ∃ τ : StrSimplex F E r n d k l,
      τ.I = I' ∧ τ.graphInf = HigherBord.timePull φ φ' (boxFamily I') σ.graphInf := by
  obtain ⟨hG, hr, ⟨C, hC⟩, hcut⟩ := exists_strSimplex_iff.1 ⟨σ, rfl, rfl⟩
  refine exists_strSimplex_iff.2 ⟨hG.timePull h.toIsTimeChange (isOpen_boxes I')
    h.boxFamily_subset, fun z hz => hr (timeGraph φ φ' z) hz.2,
      ⟨C, fun z hz => hC (timeGraph φ φ' z) hz.2⟩,
      fun i j z hz ha hb u => ?_⟩
  obtain ⟨hA, hB⟩ := h.mem i j _ _ ha hb
  obtain ⟨w, hw, hp, hu⟩ := hcut i j _ hz.2 hA hB fun i' => φ' i' (z.1.1.2.1 i') z.1.1.2.2 * u i'
  obtain ⟨z', hz', hzw, -, h2⟩ := h.exists_timeGraph_eq z hp
  exact ⟨z', ⟨show z'.1.1.2 ∈ _ by rw [hz']; exact hz.1, by rwa [hzw]⟩, hz', fun i' hi' => by
    rw [h2, hu i' hi', inv_mul_cancel_left₀ (h.pos i' _ _).ne']⟩

/-- **A tuple of disjoint structured bordisms is pulled back** along a change of the times. -/
def StableStrTuple.timePull (p : StableStrTuple F E n d m k l) (h : IsTimeMove φ φ' p.1.1 I') :
    StableStrTuple F E n d m k l :=
  ⟨(I', fun β => HigherBord.timePull φ φ' (boxFamily I') (p.1.2 β)),
    ⟨p.2.1.choose, fun β => by
      obtain ⟨σ, hI, hG⟩ := p.2.1.choose_spec β
      obtain ⟨τ, hτ, hτG⟩ := σ.exists_timePull (hI ▸ h)
      exact ⟨τ, hτ, hτG.trans (congrArg _ hG)⟩⟩,
    fun β β' hβ => disjoint_support_timePull (p.2.2 hβ)⟩

/-- A tuple of disjoint bordisms with coloured boundary is pulled back along a change of the
times. -/
def StableBdryTuple.timePull (p : StableBdryTuple F E n d m k l) (h : IsTimeMove φ φ' p.1.1 I') :
    StableBdryTuple F E n d m k l :=
  ⟨(I', fun β => HigherBord.timePull φ φ' (boxFamily I') (p.1.2 β)), by
    obtain ⟨q, hI, htr, hG⟩ := p.2
    exact ⟨q.timePull (hI ▸ h), rfl, fun β => (htr β).timePull h.toIsTimeChange h.mem,
      fun β => (congrArg _ (hG β)).trans (timePull_inter_halfSpace φ φ' _ _)⟩⟩

/-- A tuple of disjoint framed bordisms with boundary theory is pulled back along a change of the
times. -/
def StableFrBdryTuple.timePull (p : StableFrBdryTuple n d m k l)
    (h : IsTimeMove φ φ' p.1.1.1 I') : StableFrBdryTuple n d m k l :=
  ⟨p.1.timePull h, fun β => (p.2 β).timePull⟩

namespace StableStrTuple

/-- The graphs of a tuple of structured bordisms lie over its boxes. -/
theorem subset_boxFamily (p : StableStrTuple F E n d m k l) (β : Fin m) :
    p.1.2 β ⊆ {z | z.1.1.2 ∈ boxFamily p.1.1} := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  rw [← hG, ← hI]
  rintro _ ⟨q, rfl⟩
  exact σ.subset_box _ q.2.1

/-- A tuple of structured bordisms with its times bent towards its boxes. -/
def spread (w : Fin (l + 1) → ℝ) (p : StableStrTuple F E n d m k l) :
    StableStrTuple F E n d m k l :=
  p.timePull (isTimeMove_spread p.1.1 w)

/-- With the value zero at all vertices a tuple does not change. -/
theorem spread_zero (p : StableStrTuple F E n d m k l) : p.spread (fun _ => 0) = p :=
  Subtype.ext (Prod.ext (funext fun _ => IntSimplex.spread_zero)
    (funext fun β => spreadGraph_zero (p.subset_boxFamily β)))

/-- Bending the times is compatible with the spatial structure maps. -/
theorem spatial_spread (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (p : StableStrTuple F E n d m k l) : (p.spread w).spatial f = (p.spatial f).spread (w ∘ f) :=
  Subtype.ext (Prod.ext (funext fun _ => IntSimplex.spatial_spread f)
    (funext fun β => preimage_map_spreadGraph f w (p.1.2 β)))

end StableStrTuple

namespace StableFrBdryTuple

/-- A tuple of framed bordisms with boundary theory with its times bent towards its boxes. -/
def spread (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n d m k l) :
    StableFrBdryTuple n d m k l :=
  p.timePull (isTimeMove_spread p.1.1.1 w)

/-- With the value zero at all vertices a tuple does not change. -/
theorem spread_zero (p : StableFrBdryTuple n d m k l) : p.spread (fun _ => 0) = p :=
  Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.spread_zero)
    (funext fun β => spreadGraph_zero (p.1.subset_box β))))

/-- Bending the times is compatible with the spatial structure maps. -/
theorem spatial_spread (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (p : StableFrBdryTuple n d m k l) : (p.spread w).spatial f = (p.spatial f).spread (w ∘ f) :=
  Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.spatial_spread f)
    (funext fun β => preimage_map_spreadGraph f w (p.1.1.2 β))))

end StableFrBdryTuple

end HigherBord
