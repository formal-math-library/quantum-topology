import Canon.Bordism.Higher.ColouredBoundary
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Image
import Canon.CobordismSingularities.Reduction.Proofs.ShiftPath

/-!
# The closed bordisms among the bordisms with coloured boundary

A closed manifold is a manifold with empty boundary.  A bordism whose coloured boundary is empty is
a structured bordism in the open half-space of `ℝ^∞`, and the inclusion moves every structured
bordism there by the shift that puts the coordinate `1` in front.  The straight path from the
identity to this shift consists of embeddings that keep the open half-space, so the inclusion is a
homotopy equivalence onto the bordisms with empty coloured boundary.

## Main definitions

* `HigherBord.PBordStrBdryGamma.emptyBoundary F E n d m K`: the bordisms with empty coloured
  boundary, at each level.

## Main results

* `HigherBord.StrSimplex.exists_inter`: a part of a family of structured bordisms that is open and
  closed in it is such a family.
* `HigherBord.PBordStrBdryGamma.isWeakEquivalence_inclusion`: the inclusion of the structured
  bordisms is a weak equivalence onto the bordisms with empty coloured boundary.
-/

open CategoryTheory Opposite Bundle HigherCat CobordismSingularities

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A part of a family of structured bordisms that is open and closed in it is a family of
structured bordisms, with the same intervals. -/
theorem StrSimplex.exists_inter (σ : StrSimplex F E r n d k l) {U C : Set (Total r d l)}
    (hU : IsOpen U) (hC : IsClosed C) (h : σ.M ∩ U = σ.M ∩ C) :
    ∃ τ : StrSimplex F E r n d k l,
      τ.I = σ.I ∧ τ.graphInf = σ.graphInf ∩ {z | z.1.1 ∈ Total.toInf '' (σ.M ∩ U)} := by
  have hi : ∀ P : Set (Total r d l), Looping.imagePoint id '' P = P := fun P => Set.image_id P
  obtain ⟨τ, hI, -, hG⟩ := Looping.exists_strSimplex_image σ hU rfl (Ψ := id) contDiff_id
    (fun _ => rfl) (fun x _ y _ hxy => hxy) (fun x _ => by
      rw [fderiv_id]; exact Function.injective_id) σ.I (fun x hx => σ.subset_box x hx.1)
    (by rw [hi]; exact σ.isBounded.subset (Set.image_mono Set.inter_subset_left))
    (fun K hK hKc => by
      rw [h, Set.inter_right_comm]
      exact (σ.proper K hK hKc).inter_right hC)
    (fun i j x hx h1 h2 => by
      rw [fderiv_id]
      exact σ.cut_submersive i j x hx.1 h1 h2) id
    (fun x _ u _ v => by rw [Looping.imageVec_apply, fderiv_id]; rfl)
  exact ⟨τ, hI, by rw [hG, Set.image_id]⟩

/-- A bordism with empty coloured boundary is a structured bordism, in the open half-space. -/
theorem StableBdryTuple.exists_of_colouredBoundary_eq_empty (p : StableBdryTuple F E n d m k l)
    (hp : ∀ β, p.colouredBoundary β = ∅) :
    (∀ β, ∀ z ∈ p.1.2 β, 0 < z.1.1.1 0) ∧ ∃ q : StableStrTuple F E n d m k l, q.1 = p.1 := by
  have hpos : ∀ β, ∀ z ∈ p.1.2 β, 0 < z.1.1.1 0 := fun β z hz => by
    obtain ⟨q, -, -, hG⟩ := p.2
    have h0 : 0 ≤ z.1.1.1 0 := (hG β ▸ hz : z ∈ q.1.2 β ∩ GraphInf.halfSpace F E d l).2
    refine h0.lt_of_ne fun h => ?_
    have : z ∈ p.colouredBoundary β := ⟨hz, h.symm⟩
    rw [hp β] at this
    exact this
  refine ⟨hpos, ?_⟩
  obtain ⟨q, hI, -, hG⟩ := p.2
  obtain ⟨⟨r, h⟩, hdisj⟩ := q.2
  have hsub : ∀ β, p.1.2 β ⊆ q.1.2 β := fun β => by rw [hG]; exact Set.inter_subset_left
  refine ⟨⟨p.1, ⟨r, fun β => ?_⟩, fun β β' hne =>
    (hdisj hne).mono (Set.image_mono (hsub β)) (Set.image_mono (hsub β'))⟩, rfl⟩
  obtain ⟨σ, hσI, hσG⟩ := h β
  have hc : Continuous fun x : Total r d l => x.toInf.1 0 := by
    simp only [Total.toInf, extendZero]
    split_ifs with h
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  have hM : ∀ x ∈ σ.M, 0 ≤ x.toInf.1 0 → 0 < x.toInf.1 0 := fun x hx h0 => by
    obtain ⟨z, hz, hzx⟩ : x.toInf ∈ (fun z : GraphInf F E d l => z.1.1) '' σ.graphInf := by
      rw [σ.image_graphInf]
      exact ⟨x, hx, rfl⟩
    rw [← hzx] at h0 ⊢
    exact hpos β z (hG β ▸ ⟨hσG ▸ hz, h0⟩)
  obtain ⟨τ, hτI, hτG⟩ := σ.exists_inter (isOpen_lt continuous_const hc)
    (isClosed_le continuous_const hc) (Set.ext fun x => and_congr_right fun hx =>
      ⟨fun h0 => (show 0 < x.toInf.1 0 from h0).le, hM x hx⟩)
  refine ⟨τ, hτI.trans (hσI.trans hI), hτG.trans ?_⟩
  rw [hG, ← hσG]
  refine Set.ext fun z => and_congr_right fun hz => ⟨?_, fun h0 => ?_⟩
  · rintro ⟨x, hx, hxz⟩
    exact (hxz ▸ hx.2.le : 0 ≤ z.1.1.1 0)
  · obtain ⟨x, hx, hxz⟩ : z.1.1 ∈ Total.toInf '' σ.M := σ.image_graphInf ▸ ⟨z, hz, rfl⟩
    exact ⟨x, ⟨hx, hM x hx (hxz ▸ h0)⟩, hxz⟩

/-- A tuple of structured bordisms in the open half-space as a tuple of bordisms with coloured
boundary. -/
def StableStrTuple.toBdryOfPos (q : StableStrTuple F E n d m k l)
    (hq : ∀ β, ∀ z ∈ q.1.2 β, 0 < z.1.1.1 0) : StableBdryTuple F E n d m k l :=
  ⟨q.1, q, rfl, fun β => GraphInf.isTransverse_of_disjoint_wall _
      (Set.disjoint_left.2 fun z hz h0 => (hq β z hz).ne' h0),
    fun β => (Set.inter_eq_left.2 fun z hz => (hq β z hz).le).symm⟩

/-- The tuple of structured bordisms moved along the straight path to the shift that puts `1` in
front, at the time given by the values `w` at the vertices. -/
def StableStrTuple.shiftPath (w : Fin (l + 1) → ℝ) (q : StableStrTuple F E n d m k l) :
    StableStrTuple F E n d m k l :=
  ⟨(q.1.1, fun β => Reduction.enumTriple id w 1 '' q.1.2 β), by
    obtain ⟨p, hI, hG⟩ := Reduction.exists_stableStrTuple_enumTriple strictMono_id w 1 q
    rw [← hI, ← show p.1.2 = fun β => Reduction.enumTriple id w 1 '' q.1.2 β from funext hG]
    exact p.2⟩

/-- At time `0` the tuple has not moved. -/
theorem StableStrTuple.shiftPath_zero (q : StableStrTuple F E n d m k l) :
    q.shiftPath (fun _ => 0) = q := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  show Reduction.enumTriple id (fun _ => 0) 1 '' q.1.2 β = q.1.2 β
  rw [Set.image_congr' (Reduction.enumTriple_zero 1), Set.image_id']

/-- At time `1` the tuple is shifted. -/
theorem StableStrTuple.shiftPath_one (q : StableStrTuple F E n d m k l) :
    (q.shiftPath fun _ => 1).1 = q.toBdry.1 := by
  refine Prod.ext rfl (funext fun β => Set.image_congr' fun z => ?_)
  have h : ∀ c v, Reduction.enumShift id c v = shiftInf c v := fun c v =>
    funext fun i => Reduction.enumShift_apply Function.injective_id v i
  rw [Reduction.enumTriple_one, h, h]
  rfl

/-- The path keeps the open half-space. -/
theorem StableStrTuple.shiftPath_pos {q : StableStrTuple F E n d m k l}
    (hq : ∀ β, ∀ z ∈ q.1.2 β, 0 < z.1.1.1 0) (w : Fin (l + 1) → ℝ) (β : Fin m) :
    ∀ z ∈ (q.shiftPath w).1.2 β, 0 < z.1.1.1 0 := by
  rintro _ ⟨z, hz, rfl⟩
  exact Reduction.enumPath_apply_zero_pos Function.injective_id (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _) one_pos (hq β z hz)

variable (F E) in
/-- The bordisms with empty coloured boundary, at each level of the space of tuples of disjoint
bordisms with coloured boundary. -/
def PBordStrBdryGamma.emptyBoundary (n d : ℕ) (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex (((PBordStrBdryGamma F E n d).obj m).obj K) where
  obj L := {p | ∀ β, StableBdryTuple.colouredBoundary p β = ∅}
  map f p hp β := by
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have : GraphInf.map f.unop.toOrderHom z ∈ StableBdryTuple.colouredBoundary p β := hz
    rw [hp β] at this
    exact this

/-- The inclusion sends structured bordisms to bordisms with empty coloured boundary. -/
theorem PBordStrBdryGamma.range_inclusion_le (n d : ℕ) (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range (((PBordStrBdryGamma.inclusion F E n d).app m).app K) ≤
      PBordStrBdryGamma.emptyBoundary F E n d m K := by
  rintro L _ ⟨p, rfl⟩ β
  exact Set.disjoint_iff_inter_eq_empty.1 (GraphInf.disjoint_shift_wall _)

/-- **The closed bordisms are the bordisms with empty coloured boundary.**  The inclusion of the
structured bordisms among the bordisms with coloured boundary is, at every level, a weak equivalence
onto the bordisms with empty coloured boundary. -/
theorem PBordStrBdryGamma.isWeakEquivalence_inclusion (n d : ℕ) (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (SSet.Subcomplex.lift (((PBordStrBdryGamma.inclusion F E n d).app m).app K)
      (PBordStrBdryGamma.range_inclusion_le n d m K)) := by
  let S := (PBordStrBdryGamma.emptyBoundary F E n d m K).toSSet
  let i : ((PBordStrGamma F E n d).obj m).obj K ⟶ S := SSet.Subcomplex.lift _
    (PBordStrBdryGamma.range_inclusion_le n d m K)
  choose hpos q hq using fun (L : SimplexCategoryᵒᵖ) (p : S.obj L) =>
    StableBdryTuple.exists_of_colouredBoundary_eq_empty p.1 p.2
  have hw := fun (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ) (p : S.obj L) =>
    StableStrTuple.shiftPath_pos (fun β z hz => hpos L p β z (hq L p ▸ hz)) w
  have hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (p : S.obj L),
      q L' (S.map f p) = (q L p).spatial f.unop.toOrderHom := fun {L L'} f p =>
    Subtype.ext ((hq L' (S.map f p)).trans
      (congrArg (fun x : (∀ a, IntSimplex (K.unop a).len L.unop.len) × (Fin m → _) =>
        (fun a => (x.1 a).spatial f.unop.toOrderHom,
          fun β => GraphInf.map f.unop.toOrderHom ⁻¹' x.2 β)) (hq L p).symm))
  refine Reduction.isWeakEquivalence_of_timed i
    { app := fun L => TypeCat.ofHom (q L)
      naturality := fun L L' f => by ext p : 3; exact hnat f p }
    (fun L w p => StableStrTuple.shiftPath w p)
    (fun f w p =>
      Subtype.ext (Prod.ext rfl (funext fun β => Reduction.preimage_map_enumTriple _ w 1 _)))
    (fun L p => StableStrTuple.shiftPath_zero p)
    (fun L p => Subtype.ext ((StableStrTuple.shiftPath_one p).trans (hq L (i.app L p)).symm))
    (fun L w p => ⟨(StableStrTuple.shiftPath w (q L p)).toBdryOfPos (hw L w p), fun β =>
      Set.eq_empty_iff_forall_notMem.2 fun z hz => (hw L w p β z hz.1).ne' hz.2⟩)
    (fun {L L'} f w p => Subtype.ext (Subtype.ext ?_))
    (fun L p => Subtype.ext (Subtype.ext
      ((congrArg Subtype.val (StableStrTuple.shiftPath_zero (q L p))).trans (hq L p))))
    fun L p => Subtype.ext (Subtype.ext (StableStrTuple.shiftPath_one (q L p)))
  refine Eq.trans ?_ (congrArg (fun x => (StableStrTuple.shiftPath
    (w ∘ f.unop.toOrderHom) x).1) (hnat f p).symm)
  exact Prod.ext rfl (funext fun β => Reduction.preimage_map_enumTriple _ w 1 _)

end HigherBord
