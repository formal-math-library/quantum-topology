import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Slide
import Canon.CobordismSingularities.Proofs.Structured.Assembly.SlideStratum

/-!
# Bordisms with singularities are globular

At a level with a single interval in a direction the intervals of this and the later directions
slide to any selection of them: the doubles of all strata may be cut down to the slid boxes, and
the other conditions are local over the times. So the bordisms of any shape are essentially
constant behind an index `0`.

## Main results

* `CobordismSingularities.Constancy.isEssentiallyConstant_freeze_bord`: globularity.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Bundle Simplicial
  HigherBord

noncomputable section

namespace CobordismSingularities.Constancy

variable {n j c m l l' k : ℕ} {L : Type} {K : Fin n → ℕ}

/-- The parts of the graphs of a stratum over slid intervals form a stratum. -/
theorem isStratum_slide {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    (w : Fin (l + 1) → ℝ) :
    IsStratum c (slideIntervals w I g) fun β =>
      G β ∩ {z | z.1.1.2 ∈ boxFamily (slideIntervals w I g)} :=
  isBundleStratum_iff.1 (isBundleStratum_slide (isBundleStratum_iff.2 h) hi g hg w)

variable {X : SingularityShape n k}

/-- The parts of the graphs of a tuple over slid intervals form a tuple. -/
theorem slide_property (p : X.Tuple m K l) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    (w : Fin (l + 1) → ℝ) :
    X.IsTuple (slideIntervals w p.1.1 g) fun a β =>
      p.1.2 a β ∩ {z | z.1.1.2 ∈ boxFamily (slideIntervals w p.1.1 g)} := by
  refine ⟨fun a => isStratum_slide (p.2.1 a) hi g hg w, ⟨fun a β z hz => p.2.2.1 a β z hz.1,
    fun a b β => ?_⟩, p.2.links, p.2.length_le⟩
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 a b β
  refine ⟨ε, hc.mono (boxFamily_slideIntervals_subset w p.1.1 g),
    fun q hq => hpos q (boxFamily_slideIntervals_subset w p.1.1 g hq), fun z hz => ?_⟩
  rw [X.coneGraph_inter]
  exact and_congr_left fun _ => hε z hz

/-- A tuple slid towards a selection of intervals. -/
def slide (p : X.Tuple m K l) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    (w : Fin (l + 1) → ℝ) : X.Tuple m K l :=
  ⟨(slideIntervals w p.1.1 g,
    fun a β => p.1.2 a β ∩ {z | z.1.1.2 ∈ boxFamily (slideIntervals w p.1.1 g)}),
    slide_property p hi g hg w⟩

/-- Sliding commutes with restriction of the parameter. -/
theorem slide_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) {i : Fin n}
    (hi : K i = 0) (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1))
    (hg : ∀ d, d < i → g d = OrderHom.id) (w : Fin (l + 1) → ℝ) :
    (slide p hi g hg w).spatial f = slide (p.spatial f) hi g hg (w ∘ f) := by
  have e := slideIntervals_spatial f w p.1.1 g
  refine Subtype.ext (Prod.ext e (funext fun a => funext fun β => ?_))
  exact congrArg (fun B => GraphInf.map f ⁻¹' p.1.2 a β ∩ {z | z.1.1.2 ∈ B})
    (congrArg boxFamily e)

/-- With the weight zero sliding does nothing. -/
theorem slide_zero (p : X.Tuple m K l) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    {w : Fin (l + 1) → ℝ} (hw : ∀ v, w v = 0) : slide p hi g hg w = p := by
  refine Subtype.ext (Prod.ext (slideIntervals_zero hw _ _) (funext fun a => funext fun β => ?_))
  show p.1.2 a β ∩ _ = _
  rw [slideIntervals_zero hw]
  exact Set.inter_eq_left.2 (p.subset_box a β)

/-- With the weight one sliding selects. -/
theorem slide_one (p : X.Tuple m K l) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    {w : Fin (l + 1) → ℝ} (hw : ∀ v, w v = 1) : slide p hi g hg w = p.reindex g :=
  Subtype.ext (Prod.ext (slideIntervals_one hw _ _) (funext fun a => funext fun β =>
    congrArg (fun J => p.1.2 a β ∩ {z | z.1.1.2 ∈ boxFamily J}) (slideIntervals_one hw _ _)))

variable (X) in
/-- Selections fixing the directions before one with a single interval act as the identity up to
homotopy. -/
theorem mk_map_eq_id (m : ℕ) (x : Fin n → SimplexCategory) (i : Fin n) (hi : (x i).len = 0)
    (g : x ⟶ x) (hg : ∀ d, d < i → g d = 𝟙 (x d)) :
    HigherCat.HomotopyClass.mk ((X.bord.obj m).map g.op) =
      HigherCat.HomotopyClass.mk (𝟙 ((X.bord.obj m).obj (op x))) :=
  mk_eq_id_of_weighted _
    (fun _ p w => slide p hi (fun d => (g d).toOrderHom) (fun d hd => by rw [hg d hd]; rfl) w)
    (fun f p w => slide_spatial f.unop.toOrderHom p hi _ _ w)
    (fun _ p _ hw => slide_zero p hi _ _ hw) fun _ p _ hw => slide_one p hi _ _ hw

variable (X) in
/-- **Bordisms with singularities are globular.** -/
theorem isEssentiallyConstant_freeze_bord (m : HigherCat.SegalGamma) (i : Fin n)
    (κ : Fin n → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i κ).op ⋙ X.bord.obj m) :=
  isEssentiallyConstant_freeze_of_homotopic (X.bord.obj m) (fun x j hj g hg =>
    mk_map_eq_id X m x j hj g hg) i κ

end CobordismSingularities.Constancy
