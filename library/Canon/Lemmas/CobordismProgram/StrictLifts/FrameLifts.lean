import Canon.Lemmas.CobordismProgram.ChangeOfBundle
import Canon.Lemmas.CobordismProgram.StrictLifts.LiftGraph

/-!
# Bundle maps are lifts of the Gauss map through the space of frames

Let `θ : X → BO(d)` be a tangential structure.  The inverse isomorphisms of the frames are a bundle
map from the planes of the space of frames to `θ*γ_d`.  Each bundle map from a family of manifolds
to `θ*γ_d` is the composite of this one with a lift of the Gauss map through the space of frames,
and there is one such lift.  So the objects and the morphisms of the cobordism category are
manifolds with lifts of their Gauss maps through the space of frames.

## Main definitions

* `CobordismProgram.StrictLifts.fromFrames θ`: the bundle map.
* `CobordismProgram.StrictLifts.frameGraph G`: the lift of a bundle map.

## Main results

* `CobordismProgram.StrictLifts.existsUnique_frameObject`: objects.
* `CobordismProgram.StrictLifts.existsUnique_frameBordism`: morphisms.
-/

open Bundle CobordismProgram.Theta CobordismProgram.Topological HigherBord TopCat Topology

noncomputable section

namespace CobordismProgram.StrictLifts

variable {k l d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, infiniteGrassmannian d))

/-- The inverse isomorphisms of the frames. -/
def fromFrames (t : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ))) :
    TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
  framePoint t.proj t.snd

/-- The inverse isomorphisms of the frames are continuous. -/
theorem continuous_fromFrames : Continuous (fromFrames θ) := by
  have hp := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ))
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ (continuous_pi fun n ↦ ?_))
  · exact continuous_fst.comp (continuous_subtype_val.comp hp)
  · exact continuous_framePoint hp
      (fun n ↦ (continuous_apply n).comp (TangentialFibre.continuous_vec (frames θ)))
      (fun t ↦ t.snd.2) n

/-- The inverse isomorphisms of the frames are isomorphisms of the fibres. -/
theorem exists_fromFrames (e : FrameSpace θ) :
    ∃ (x : X) (L : TangentialFibre (frames θ) e ≃ₗ[ℝ] TangentialFibre θ x), ∀ w,
      fromFrames θ (TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) e w) =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) x (L w) :=
  ⟨e.1.1, (frameEquiv θ e).symm, fun _ ↦ rfl⟩

variable {θ} {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)}

/-- The graph of the lift of the Gauss map through the space of frames that a bundle map with the
graph `G` gives. -/
def frameGraph (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ)) k l) :=
  {z | IsFrameAt G z.1.1 z.2.proj ∧ ⇑(TangentialFibre.vec z.2.snd) = place z.1.2}

/-- The frames of a bundle map at a point depend only on its part there. -/
theorem isFrameAt_congr {G' : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)}
    {x : TotalInf k l} (h : ∀ v t, ((x, v), t) ∈ G ↔ ((x, v), t) ∈ G') {e : FrameSpace θ} :
    IsFrameAt G x e ↔ IsFrameAt G' x e :=
  forall₂_congr fun v t ↦ iff_congr (h v t) .rfl

/-- A lift goes to the bundle map that it gives. -/
theorem changeValue_mem {z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ)) k l}
    (hz : z ∈ frameGraph G) : changeValue (fromFrames θ) z ∈ G :=
  (hz.1 z.1.2 _).2 ⟨z.2.snd, hz.2, rfl⟩

/-- A bundle map with frames is the composite of its lift with the inverses of the frames. -/
theorem changeValue_image_frameGraph (h : ∀ z ∈ G, ∃ e, IsFrameAt G z.1.1 e) :
    changeValue (fromFrames θ) '' frameGraph G = G := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun z ↦ changeValue_mem) fun z hz ↦ ?_
  obtain ⟨e, he⟩ := h z hz
  obtain ⟨w, hw, ht⟩ := (he z.1.2 z.2).1 hz
  exact ⟨(z.1, ⟨e, w⟩), ⟨he, hw⟩, Prod.ext rfl ht.symm⟩

/-- A set of lifts of the Gauss map through `q` has one lift at the point `x`. -/
def HasLiftAt {Y : Type} [TopologicalSpace Y] {q : C(Y, infiniteGrassmannian d)}
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre q) k l)) (x : TotalInf k l)
    (y : Y) : Prop :=
  ∀ v t, ((x, v), t) ∈ G ↔ t.proj = y ∧ ⇑(TangentialFibre.vec t.snd) = place v

/-- The frames of the bundle map of a lift through the space of frames. -/
theorem HasLiftAt.isFrameAt {x : TotalInf k l} {e : FrameSpace θ}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ)) k l)}
    (h : HasLiftAt G x e) : IsFrameAt (changeValue (fromFrames θ) '' G) x e := fun v t ↦ by
  constructor
  · rintro ⟨⟨⟨x', v'⟩, t'⟩, hz, ht⟩
    obtain rfl : x' = x := congrArg (fun z ↦ z.1.1) ht
    obtain rfl : v' = v := congrArg (fun z ↦ z.1.2) ht
    obtain rfl : fromFrames θ t' = t := congrArg Prod.snd ht
    obtain ⟨e', w⟩ := t'
    obtain ⟨rfl, hv⟩ := (h v' _).1 hz
    exact ⟨w, hv, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨((x, v), ⟨e, w⟩), (h v _).2 ⟨rfl, hw⟩, rfl⟩

/-- A lift through the space of frames is that of the bundle map that it gives. -/
theorem frameGraph_changeValue_image
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ)) k l)}
    (h : ∀ z ∈ G, ∃ e, HasLiftAt G z.1.1 e) :
    frameGraph (changeValue (fromFrames θ) '' G) = G := by
  ext z
  constructor
  · intro hz
    obtain ⟨z', hz', e⟩ := changeValue_mem hz
    obtain ⟨y, hy⟩ := h z' hz'
    have e' : z'.1.1 = z.1.1 := congrArg (fun z ↦ z.1.1) e
    rw [e'] at hy
    exact (hy z.1.2 z.2).2 ⟨hz.1.unique hy.isFrameAt, hz.2⟩
  · intro hz
    obtain ⟨y, hy⟩ := h z hz
    obtain ⟨hp, hv⟩ := (hy z.1.2 z.2).1 hz
    exact ⟨hp ▸ hy.isFrameAt, hv⟩

/-- The lifts of a structured family. -/
theorem IsLift.exists_hasLiftAt {Y : Type} [TopologicalSpace Y] {q : C(Y, infiniteGrassmannian d)}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre q) k l)} (hl : IsLift G)
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre q) d Ω G) :
    ∀ z ∈ G, ∃ y, HasLiftAt G z.1.1 y := fun z hz ↦ by
  obtain ⟨c, hc, -⟩ := hl.exists_eq_liftGraph hG
  exact ⟨c ⟨_, z, hz, rfl⟩, fun v t ↦ (Set.ext_iff.1 hc _).trans
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨z, hz, rfl⟩, h⟩⟩⟩

/-- The frames of a structured family. -/
theorem exists_isFrameAt
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G) :
    ∀ z ∈ G, ∃ e, IsFrameAt G z.1.1 e := fun z hz ↦
  ⟨_, (exists_frameMap hG).choose_spec ⟨_, z, hz, rfl⟩⟩

/-- The lift of a structured family is one. -/
theorem isStructuredFamily_frameGraph
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ)) d Ω
      (frameGraph G) := by
  obtain ⟨g, hg⟩ := exists_frameMap hG
  have h := isStructuredFamily_liftGraph hG hg g fun _ ↦ rfl
  refine (Set.ext fun z ↦ ⟨fun ⟨hx, he, hv⟩ ↦ ⟨he ▸ hg ⟨_, hx⟩, hv⟩, fun hz ↦ ?_⟩ :
    liftGraph (frames θ) g = frameGraph G) ▸ h
  have hx : z.1.1 ∈ (fun z ↦ z.1.1) '' G := ⟨_, changeValue_mem hz, rfl⟩
  exact ⟨hx, hz.1.unique (hg ⟨_, hx⟩), hz.2⟩

/-- **The objects of the cobordism category are those with lifts of their Gauss maps through the
space of frames.** -/
theorem existsUnique_frameObject (A : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d l) :
    ∃! A' : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ)) d l,
      IsLift A'.cylinder ∧
        A'.changeBundle (continuous_fromFrames θ) (exists_fromFrames θ) = A := by
  have key : ∀ c z, graphTranslate c z ∈ A.cylinder ↔ z ∈ A.cylinder := fun c z ↦
    ⟨fun h ↦ by simpa [graphTranslate] using A.translate_mem (-c) _ h, A.translate_mem c z⟩
  refine ⟨{
    time := A.time
    isSmooth_time := A.isSmooth_time
    cylinder := frameGraph A.cylinder
    translate_mem := fun c z hz ↦ ⟨fun v t ↦ (key c ((z.1.1, v), t)).trans (hz.1 v t), hz.2⟩
    isFamily := isStructuredFamily_frameGraph A.isFamily }, ⟨fun z hz ↦ hz.2,
      CobObj.ext rfl (changeValue_image_frameGraph (exists_isFrameAt A.isFamily))⟩, ?_⟩
  rintro A' ⟨hl, rfl⟩
  exact CobObj.ext rfl (frameGraph_changeValue_image (hl.exists_hasLiftAt A'.isFamily)).symm

/-- A point of a bordism lies between the ends, or the bordism agrees there with one of them. -/
theorem eq_end_or_mem_timeSlab {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {A B : CobObj F E d l}
    (W : Bordism A B) {z : GraphInf F E 1 l} (hz : z ∈ W.graph) :
    (∀ v t, ((z.1.1, v), t) ∈ W.graph ↔ ((z.1.1, v), t) ∈ A.cylinder) ∨
      (∀ v t, ((z.1.1, v), t) ∈ W.graph ↔ ((z.1.1, v), t) ∈ B.cylinder) ∨
        z.1.1.2 ∈ timeSlab A.time B.time := by
  rcases (W.time_le_graphTime z hz).eq_or_lt with ha | ha
  · obtain ⟨ε, -, hε, h⟩ := W.collar_left
    exact .inl fun v t ↦ h ((z.1.1, v), t) ha.le (ha.ge.trans_lt (lt_add_of_pos_right _ (hε _)))
  rcases (W.graphTime_le_time z hz).eq_or_lt with hb | hb
  · obtain ⟨ε, -, hε, h⟩ := W.collar_right
    exact .inr (.inl fun v t ↦
      h ((z.1.1, v), t) hb.le ((sub_lt_self _ (hε _)).trans_le hb.ge))
  exact .inr (.inr ⟨ha, hb⟩)

/-- **The morphisms of the cobordism category are those with lifts of their Gauss maps through the
space of frames.** -/
theorem existsUnique_frameBordism
    {A B : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ)) d l}
    (hA : IsLift A.cylinder) (hB : IsLift B.cylinder)
    (W : Bordism (A.changeBundle (continuous_fromFrames θ) (exists_fromFrames θ))
      (B.changeBundle (continuous_fromFrames θ) (exists_fromFrames θ))) :
    ∃! W' : Bordism A B, IsLift W'.graph ∧
      W'.changeBundle (continuous_fromFrames θ) (exists_fromFrames θ) = W := by
  have end_eq : ∀ {C : CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre (frames θ)) d l},
      IsLift C.cylinder → ∀ {z}, (∀ v t, ((z.1.1, v), t) ∈ W.graph ↔
        ((z.1.1, v), t) ∈ changeValue (fromFrames θ) '' C.cylinder) →
          (z ∈ frameGraph W.graph ↔ z ∈ C.cylinder) := fun {C} hC z h ↦ by
    conv_rhs => rw [← frameGraph_changeValue_image (hC.exists_hasLiftAt C.isFamily)]
    exact and_congr_left' (isFrameAt_congr h)
  have hfr : ∀ z ∈ W.graph, ∃ e, IsFrameAt W.graph z.1.1 e := fun z hz ↦ by
    rcases eq_end_or_mem_timeSlab W hz with h | h | h
    · exact (exists_isFrameAt (CobObj.isFamily _) z ((h _ _).1 hz)).imp fun _ ↦
        (isFrameAt_congr h).2
    · exact (exists_isFrameAt (CobObj.isFamily _) z ((h _ _).1 hz)).imp fun _ ↦
        (isFrameAt_congr h).2
    · exact (exists_isFrameAt W.isFamily z ⟨hz, h⟩).imp fun _ ↦
        (isFrameAt_congr fun v t ↦ (and_iff_left h).symm).2
  refine ⟨{
    graph := frameGraph W.graph
    time_lt := W.time_lt
    time_le_graphTime := fun z hz ↦ W.time_le_graphTime _ (changeValue_mem hz)
    graphTime_le_time := fun z hz ↦ W.graphTime_le_time _ (changeValue_mem hz)
    collar_left := by
      obtain ⟨ε, hε, hpos, h⟩ := W.collar_left
      exact ⟨ε, hε, hpos, fun z h₁ h₂ ↦ end_eq hA fun v t ↦ h ((z.1.1, v), t) h₁ h₂⟩
    collar_right := by
      obtain ⟨ε, hε, hpos, h⟩ := W.collar_right
      exact ⟨ε, hε, hpos, fun z h₁ h₂ ↦ end_eq hB fun v t ↦ h ((z.1.1, v), t) h₁ h₂⟩
    isFamily := by
      have e : frameGraph (W.graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time}) =
          frameGraph W.graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time} := Set.ext fun z ↦ by
        refine ⟨fun hz ↦ ?_, fun ⟨hz, h⟩ ↦
          ⟨(isFrameAt_congr fun v t ↦ (and_iff_left h).symm).1 hz.1, hz.2⟩⟩
        have h := (changeValue_mem hz).2
        exact ⟨⟨(isFrameAt_congr fun v t ↦ (and_iff_left h).symm).2 hz.1, hz.2⟩, h⟩
      exact e ▸ isStructuredFamily_frameGraph W.isFamily },
    ⟨fun z hz ↦ hz.2, Bordism.ext (changeValue_image_frameGraph hfr)⟩, ?_⟩
  rintro W' ⟨hl, rfl⟩
  refine Bordism.ext (frameGraph_changeValue_image fun z hz ↦ ?_).symm
  rcases eq_end_or_mem_timeSlab W' hz with h | h | h
  · exact (hA.exists_hasLiftAt A.isFamily z ((h _ _).1 hz)).imp fun _ hy v t ↦
      (h v t).trans (hy v t)
  · exact (hB.exists_hasLiftAt B.isFamily z ((h _ _).1 hz)).imp fun _ hy v t ↦
      (h v t).trans (hy v t)
  · exact (IsLift.exists_hasLiftAt (fun z hz ↦ hl z hz.1) W'.isFamily z ⟨hz, h⟩).imp fun _ hy v t ↦
      (and_iff_left h).symm.trans (hy v t)

end CobordismProgram.StrictLifts
