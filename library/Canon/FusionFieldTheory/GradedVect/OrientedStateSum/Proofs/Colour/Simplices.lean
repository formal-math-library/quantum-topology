/-
Structured bordisms with colours: a structure and a continuous map of the points to the colours.
-/
import Canon.Bordism.Higher.Structured
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Pair

/-!
# Colours on structured bordisms

Over the base of colours `ColourBase X B`, with the bundle pulled back from `X`, a
structured simplex is a structured simplex over `X` with a continuous map of its points to `B`.
Forgetting the colours is a map of `Γ`-objects, and a continuous map of the points colours a
simplex over `X`.

## Main definitions and results

* `HigherBord.PBordStrGamma.forgetColour`: forgetting colours.
* `HigherBord.StableStrTuple.colour`: colouring a tuple.
* `HigherBord.StableStrTuple.forgetColour_colour`, `HigherBord.StableStrTuple.spatial_colour`.
-/

open CategoryTheory Opposite Bundle FusionFieldTheory

noncomputable section

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {B : Type} [TopologicalSpace B] {F : Type} {E : X → Type}
  {n d m m' l l' : ℕ} {k k' : Fin d → ℕ}

/-- A point of the graph with the colour of its point added. -/
def GraphInf.colour (c : TotalInf d l → B) (z : GraphInf F E d l) :
    GraphInf F (colourBundle B E) d l :=
  (z.1, ⟨ColourBase.mk z.2.proj (c z.1.1), z.2.2⟩)

/-- A point of the graph with its colour forgotten. -/
def GraphInf.forgetColour (z : GraphInf F (colourBundle B E) d l) : GraphInf F E d l :=
  (z.1, ⟨ColourBase.fst z.2.proj, z.2.2⟩)

/-- The points of a coloured graph are those of the graph. -/
theorem GraphInf.support_image_colour (c : TotalInf d l → B) (G : Set (GraphInf F E d l)) :
    GraphInf.support F (colourBundle B E) (GraphInf.colour c '' G) = GraphInf.support F E G := by
  rw [GraphInf.support, GraphInf.support, Set.image_image]
  rfl

/-- Forgetting colours does not move the points. -/
theorem GraphInf.support_image_forgetColour (G : Set (GraphInf F (colourBundle B E) d l)) :
    GraphInf.support F E (GraphInf.forgetColour '' G) =
      GraphInf.support F (colourBundle B E) G := by
  rw [GraphInf.support, GraphInf.support, Set.image_image]
  rfl

variable [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A continuous map of the points colours a structured simplex. -/
theorem StrSimplex.exists_colour {r : ℕ} (σ : StrSimplex F E r n d k l) (c : TotalInf d l → B)
    (hc : ContinuousOn c (GraphInf.support F E σ.graphInf)) :
    ∃ τ : StrSimplex F (colourBundle B E) r n d k l,
      τ.I = σ.I ∧ τ.graphInf = GraphInf.colour c '' σ.graphInf := by
  have hcM : Continuous fun x : σ.M => c x.1.toInf := by
    refine hc.comp_continuous ?_ fun x => σ.image_graphInf.ge ⟨x.1, x.2, rfl⟩
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_snd.comp continuous_subtype_val)
    by_cases h : i < r
    · simp only [extendZero, dif_pos h]
      fun_prop
    · simp only [extendZero, dif_neg h]
      fun_prop
  refine ⟨StrSimplex.ofContinuous σ.toPBordSimplex (fun x => ColourBase.mk (σ.base x) (c x.1.toInf))
    (ColourBase.continuous_mk σ.continuous_base hcM) (fun x => σ.triv x) ?_, rfl, ?_⟩
  · refine (inducing_pullbackTotalSpaceEmbedding F E
      (ColourBase.fst : C(ColourBase X B, X))).continuous_iff.2 (Continuous.prodMk ?_ σ.continuous_triv)
    exact (ColourBase.continuous_mk σ.continuous_base hcM).comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  · refine Eq.trans ?_ (Set.range_comp (GraphInf.colour c) _)
    rfl

/-- The structure under a coloured one. -/
theorem StrSimplex.exists_forgetColour {r : ℕ} (σ : StrSimplex F (colourBundle B E) r n d k l) :
    ∃ τ : StrSimplex F E r n d k l,
      τ.I = σ.I ∧ τ.graphInf = GraphInf.forgetColour '' σ.graphInf := by
  refine ⟨StrSimplex.ofContinuous σ.toPBordSimplex (fun x => ColourBase.fst (σ.base x))
    (ColourBase.fst.continuous.comp σ.continuous_base) (fun x => σ.triv x)
    ((Pullback.continuous_lift F E (ColourBase.fst : C(ColourBase X B, X))).comp σ.continuous_triv),
    rfl, ?_⟩
  refine Eq.trans ?_ (Set.range_comp GraphInf.forgetColour _)
  rfl

namespace StableStrTuple

/-- The tuple of structured bordisms under a coloured one. -/
def forgetColour (p : StableStrTuple F (colourBundle B E) n d m k l) :
    StableStrTuple F E n d m k l :=
  ⟨(p.1.1, fun β => GraphInf.forgetColour '' p.1.2 β), by
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    refine ⟨⟨r, fun β => ?_⟩, fun β β' hβ => ?_⟩
    · obtain ⟨σ, hI, hG⟩ := h β
      obtain ⟨τ, hτI, hτG⟩ := σ.exists_forgetColour
      exact ⟨τ, hτI.trans hI, hτG.trans (by rw [hG])⟩
    · simp only [Function.onFun, GraphInf.support_image_forgetColour]
      exact hdisj hβ⟩

/-- A tuple of structured bordisms coloured by a map that is continuous on their points. -/
def colour (p : StableStrTuple F E n d m k l) (c : TotalInf d l → B)
    (hc : ∀ β, ContinuousOn c (GraphInf.support F E (p.1.2 β))) :
    StableStrTuple F (colourBundle B E) n d m k l :=
  ⟨(p.1.1, fun β => GraphInf.colour c '' p.1.2 β), by
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    refine ⟨⟨r, fun β => ?_⟩, fun β β' hβ => ?_⟩
    · obtain ⟨σ, hI, hG⟩ := h β
      obtain ⟨τ, hτI, hτG⟩ := σ.exists_colour c (hG ▸ hc β)
      exact ⟨τ, hτI.trans hI, hτG.trans (by rw [hG])⟩
    · simp only [Function.onFun, GraphInf.support_image_colour]
      exact hdisj hβ⟩

/-- Forgetting the colours of a coloured tuple gives the tuple. -/
theorem forgetColour_colour (p : StableStrTuple F E n d m k l) (c : TotalInf d l → B)
    (hc : ∀ β, ContinuousOn c (GraphInf.support F E (p.1.2 β))) :
    (p.colour c hc).forgetColour = p :=
  Subtype.ext (Prod.ext rfl (funext fun β =>
    (Set.image_image GraphInf.forgetColour (GraphInf.colour c) (p.1.2 β)).trans (Set.image_id _)))

/-- Colours that agree on the points give the same coloured tuple. -/
theorem colour_congr (p : StableStrTuple F E n d m k l) {c c' : TotalInf d l → B}
    (hc : ∀ β, ContinuousOn c (GraphInf.support F E (p.1.2 β)))
    (hc' : ∀ β, ContinuousOn c' (GraphInf.support F E (p.1.2 β)))
    (h : ∀ β, Set.EqOn c c' (GraphInf.support F E (p.1.2 β))) :
    p.colour c hc = p.colour c' hc' :=
  Subtype.ext (Prod.ext rfl (funext fun β => Set.image_congr fun z hz => 
    congrArg (fun u => ((z.1, ⟨ColourBase.mk z.2.proj u, z.2.2⟩) : GraphInf F (colourBundle B E) d l))
      (h β ⟨z, hz, rfl⟩)))

/-- Colouring commutes with the spatial structure maps. -/
theorem spatial_colour (f : Fin (l' + 1) → Fin (l + 1)) (p : StableStrTuple F E n d m k l)
    (c : TotalInf d l → B) (hc : ∀ β, ContinuousOn c (GraphInf.support F E (p.1.2 β)))
    (hc' : ∀ β, ContinuousOn (fun x => c (TotalInf.map f x))
      (GraphInf.support F E ((p.spatial f).1.2 β))) :
    (p.colour c hc).spatial f = (p.spatial f).colour (fun x => c (TotalInf.map f x)) hc' := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  constructor
  · rintro ⟨w, hw, hwz⟩
    have h1 : w.1 = (TotalInf.map f z.1.1, z.1.2) := congrArg Prod.fst hwz
    refine ⟨(z.1, w.2), ?_, ?_⟩
    · change ((TotalInf.map f z.1.1, z.1.2), w.2) ∈ p.1.2 β
      rw [← h1]
      exact hw
    · refine Prod.ext rfl ?_
      have h2 := congrArg Prod.snd hwz
      have h3 : c w.1.1 = c (TotalInf.map f z.1.1) := congrArg (fun y => c y.1) h1
      exact (congrArg (fun u => (⟨ColourBase.mk w.2.proj u, w.2.2⟩ : TotalSpace F (colourBundle B E)))
        h3.symm).trans h2
  · rintro ⟨w, hw, rfl⟩
    exact ⟨GraphInf.map f w, hw, rfl⟩

/-- Forgetting colours commutes with the spatial structure maps. -/
theorem forgetColour_spatial (f : Fin (l' + 1) → Fin (l + 1))
    (p : StableStrTuple F (colourBundle B E) n d m k l) :
    (p.spatial f).forgetColour = p.forgetColour.spatial f := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨GraphInf.map f w, hw, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    have h1 : w.1 = (TotalInf.map f z.1.1, z.1.2) := congrArg Prod.fst hwz
    refine ⟨(z.1, w.2), ?_, Prod.ext rfl (congrArg Prod.snd hwz :)⟩
    change ((TotalInf.map f z.1.1, z.1.2), w.2) ∈ p.1.2 β
    rw [← h1]
    exact hw

/-- Forgetting colours commutes with the simplicial structure maps. -/
theorem forgetColour_reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (p : StableStrTuple F (colourBundle B E) n d m k l) :
    (p.reindex g).forgetColour = p.forgetColour.reindex g :=
  Subtype.ext (Prod.ext rfl (funext fun β => Set.image_inter_preimage GraphInf.forgetColour
    (p.1.2 β) {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}))

/-- Forgetting colours commutes with the action of pointed maps. -/
theorem forgetColour_gamma (f : Fin (m + 1) → Fin (m' + 1))
    (p : StableStrTuple F (colourBundle B E) n d m k l) :
    (p.gamma f).forgetColour = p.forgetColour.gamma f :=
  Subtype.ext (Prod.ext rfl (funext fun _ => Set.image_iUnion₂ _ _))

end StableStrTuple

variable (F B E)

/-- Forgetting the colours, from the bordisms with structure and colours to those with
structure. -/
def PBordStrGamma.forgetColour (n d : ℕ) :
    PBordStrGamma F (colourBundle B E) n d ⟶ PBordStrGamma F E n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom StableStrTuple.forgetColour
          naturality := fun L L' f => by
            ext p : 3
            exact StableStrTuple.forgetColour_spatial f.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StableStrTuple.forgetColour_reindex (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    exact StableStrTuple.forgetColour_gamma f.hom.toFun p

end HigherBord
