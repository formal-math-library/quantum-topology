/-
The upright leaf of a reference region read in the frames of a block.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.RayLines
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Reading.ExactLeaf
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Reading.FrameMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.ReferenceBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SceneExists

/-!
# The reading of the upright leaf

The upright leaf between the layers of a separated position is a diagram in the slab of a scene.
Read in the fan coordinate, and moved in a band of times to the ray frame, it is a diagram of the
block of the region whose figure holds the legs with all their scalings, the crossings and the
coupons of the layers with their parameters, and apart from them only the slots and points of the
lower part of space.

## Main results

* `FurtherProofs.Orbifold.exists_readBlock`: the diagram with its frame and its members.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT Autonomous
open DefectTQFT.BookPicture (signedIso)
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand restPath)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace)
open Canon.HandlebodyProfile (edge)

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] SpecialOrbifoldDatum.CrossingObject.monoidalCategory

/-- Near a point over a set where two frames agree in a band of times, a narrower band of times
reads the second frame. -/
private theorem eventually_frame_eq {Mo : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P R : ℝ × ℝ → ℝ × ℝ}
    {K : Set (ℝ × ℝ)} {fin a : ℝ} (ha : fin < a)
    (h : ∀ᶠ q in 𝓝ˢ K, ∀ T ∈ Icc (1 / 2 - a) (1 / 2 + a),
      Mo ((P q).1, (P q).2, T) = ((R q).1, (R q).2, T))
    {q : ℝ × ℝ} (hq : q ∈ K) {T : ℝ} (hT : |T - 1 / 2| ≤ fin) :
    ∀ᶠ y in 𝓝 (((q.1, q.2, T)) : ℝ × ℝ × ℝ), Mo ((P (y.1, y.2.1)).1, (P (y.1, y.2.1)).2, y.2.2) =
      ((R (y.1, y.2.1)).1, (R (y.1, y.2.1)).2, y.2.2) := by
  have h1 : Continuous fun y : ℝ × ℝ × ℝ => (y.1, y.2.1) := by fun_prop
  have h2 : ∀ᶠ y in 𝓝 (((q.1, q.2, T)) : ℝ × ℝ × ℝ), y.2.2 ∈ Icc (1 / 2 - a) (1 / 2 + a) := by
    refine (continuous_snd.snd.continuousAt (x := ((q.1, q.2, T) : ℝ × ℝ × ℝ))).preimage_mem_nhds
      (Icc_mem_nhds ?_ ?_) <;> linarith [abs_le.1 hT]
  filter_upwards [(h1.tendsto (q.1, q.2, T)).eventually (h.filter_mono (nhds_le_nhdsSet hq)), h2]
    with y hy hy' using hy _ hy'

/-- A slot of the fan holds its curve at each time, with the unit framing. -/
private theorem slot_mem_fanSlots {C : Type u} [Category.{v} C] {n a g : ℕ} (h : a + g ≤ n)
    (sl : Fin g → C) (k' : Fin g)
    {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) :
    (((1 / 2 : ℝ), fanPlace n (regionEmb h (.inr k')), T),
      outward false • ((0 : ℝ), (0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ), (0 : ℝ)), sl k') ∈
        (fanSlots h sl).1 := by
  simp only [fanSlots, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
  refine ⟨k', T, hT, 1, one_pos, 1, one_pos, 0, ?_⟩
  rw [((hasDerivAt_const T (1 / 2 : ℝ)).prodMk
    ((hasDerivAt_const T (fanPlace n (regionEmb h (.inr k')))).prodMk (hasDerivAt_id' T))).deriv,
    one_mul, one_smul, zero_smul, add_zero]

/-- A time of a box of the fan inside the unit interval comes from inside the slab. -/
private theorem mem_Ioo_of_time {t₀ m t : ℝ} (h : t₀ < m)
    (ht : (m - t) / (m - t₀) ∈ Ioo (0 : ℝ) 1) : t ∈ Ioo t₀ m := by
  have hd := sub_pos.2 h
  rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd] at ht
  constructor <;> linarith

variable {k : Type w} [Field k] {Cat : Type u} [Category.{v} Cat] [Preadditive Cat] [Linear k Cat]
  [MonoidalCategory Cat] [BraidedCategory Cat] [RightRigidCategory Cat]
  [MonoidalPreadditive Cat] [MonoidalLinear k Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}
  (D : SpecialOrbifoldDatum k θ) {g N : ℕ}
  {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-- **The upright leaf read in the frames**: the diagram of a block with the value of the leaf, the
frame between the fan and the rays, and what the figure holds in it. -/
theorem exists_readBlock (hθ : TensorCat.IsRibbon θ) (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      (layerScreen (regionAbove x) p).1 = 0 → |(layerScreen (regionAbove x) p).2.1| ≤ 1 / 20 →
        ∀ᶠ u in 𝓝 (referenceTriangle g N x
          (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    (A : RegionCollar hδ hK) (v : Fin A.system.card → Fin 4 → Fin 4 → ℕ)
    (hv : ∀ x c, v (layerTetrahedron hδ hK x c) = layerExponent x c)
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface Cat))
      (S' := halfDualSurface D (atomSurface g) A.triangulation) (Model.bordism g))
    (G' : CobordismGraph (S := halfDualSurface D (atomSurface g) A.triangulation)
      (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)
      (BordismB.cylinder (atomSurface g).surface))
    (hfig : G'.figure = (datumData D A.system v).innerFigure)
    {Ks ε η r₀ d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}
    (S : LayerSeparation P d w₁ w₂ σ)
    {μ : ℝ} (hμ : 0 < μ) {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl)
    {Pf R : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hPf : IsPlanePath fanDomain Pf ∧
        (∀ x, pagePlace (g + 2) (restPath (g + 2) x) ∈ fanDomain ∧
          (∀ t, (fderiv ℝ (Pf t) (pagePlace (g + 2) (restPath (g + 2) x))
            (1, frameSlope (g + 2) x)).1 = 1) ∧
          Pf 1 (pagePlace (g + 2) (restPath (g + 2) x)) =
            (1 / 2, fanHeight (g + 2) (fanAcross (g + 2) (restPath (g + 2) x))) ∧
          fderiv ℝ (Pf 1) (pagePlace (g + 2) (restPath (g + 2) x))
            (1, frameSlope (g + 2) x) = (1, 0)) ∧
        (∀ t x x', x ≠ x' → (Pf t (pagePlace (g + 2) (restPath (g + 2) x))).2 =
            (Pf t (pagePlace (g + 2) (restPath (g + 2) x'))).2 →
          segDepth (g + 2) x ≠ segDepth (g + 2) x' ∧ (segDepth (g + 2) x < segDepth (g + 2) x' →
            (Pf t (pagePlace (g + 2) (restPath (g + 2) x))).1 <
              (Pf t (pagePlace (g + 2) (restPath (g + 2) x'))).1)) ∧
        ∀ z ∈ openHexagon (g + 2), ∃ u, (Pf 1 (pagePlace (g + 2) z)).2 = fanHeight (g + 2) u ∧
          |u - fanAcross (g + 2) z| ≤ 1 / 1000)
    (hR : IsPlanePath fanDomain R ∧ (∀ t, ∀ q ∈ fanDomain, (R t q).1 = q.1) ∧
        ∀ z ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) z) =
          ((pagePlace (g + 2) z).1, fanHeight (g + 2) (fanRay (g + 2) z)))
    (hU : ∃ U : RegionStrand g → Set ((ℝ × ℝ) × (ℝ × ℝ)),
        (∀ s, IsOpen (U s) ∧
          (pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s)),
            ((1 : ℝ), frameSlope (g + 2) (regionEmb (reference_le g) s))) ∈ U s) ∧
        ∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ fanDomain → ∀ {lo lo' up' up : ℝ},
          0 < lo → lo < lo' → lo' ≤ up' → up' < up → up < 1 →
        ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)),
          ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact S ∧ S ⊆ openCube ∧
          (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ S, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
          (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
            (fderiv ℝ (G t) x (0, 0, 1))) ∧
          (∀ t x v, (G t x).2.2 = x.2.2 ∧ (fderiv ℝ (G t) x v).2.2 = v.2.2) ∧
          (∀ t (x : ℝ × ℝ × ℝ), x.2.2 ∉ Ioo lo up → G t x = x) ∧
          (∀ᶠ q in 𝓝ˢ K, ∀ T ∈ Icc lo' up',
            G 1 ((Pf 1 q).1, (Pf 1 q).2, T) = ((R 1 q).1, (R 1 q).2, T)) ∧
          ∀ s, ∀ qu ∈ U s, qu.1 ∈ K → ∀ T : ℝ,
            |(G 1 ((Pf 1 qu.1).1, (Pf 1 qu.1).2, T)).2.1 - rayPlace s| < rayGap g ∧
            0 < (fderiv ℝ (G 1) ((Pf 1 qu.1).1, (Pf 1 qu.1).2, T)
              ((fderiv ℝ (Pf 1) qu.1 qu.2).1, (fderiv ℝ (Pf 1) qu.1 qu.2).2, 0)).1)
    {fin : ℝ} (hfin : √(edge - cl (1 / 2)) / (2 * √edge) < fin) (hfin' : fin < 1 / 2) :
    ∃ (w₀ : List (Fin (g + 2 - 1) × Bool)) (s₀ : BookShears w₀) (slack : ℝ)
      (C₀ : BookChoices s₀ slack) (E₀ : BookScene C₀) (t₀ : ℝ)
      (X : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T))
      (j₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.toBordismB.carrier)
      (j₀ : X.toBordismB.carrier → ℝ × ℝ × ℝ) (κ₀ : ℝ × ℝ × ℝ → X.toBordismB.carrier)
      (T' : CobordismGraph (S := DecoratedSurface.empty)
        (S' := lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T) X.toBordismB)
      (F₀ : Figure Cat) (K' : Set (ℝ × ℝ × ℝ)),
      t₀ < E₀.margin ∧
      BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface)
        X.toBordismB j₁ j₂ ∧
      X.graph.support = j₁ '' G.support ∪ j₂ '' G'.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1 ∧
      X.graph.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2 ∧
      (∀ x, j₀ (j₁ x) = Model.toSpace g x) ∧ (∀ z, j₀ (j₂ z) = (bandMap hc z).1) ∧
      (∀ x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier,
        j₀ x ∈ openRounded g ∧ κ₀ (lensPlace (referenceChart g N) t₀ E₀.margin (j₀ x)) = x) ∧
      (∀ p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g,
        κ₀ p ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier ∧
          lensPlace (referenceChart g N) t₀ E₀.margin (j₀ (κ₀ p)) = p) ∧
      (∀ m, (⟨X.toBordismB, X.graph, m⟩ : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK (inv_pos.2 (two_pos (α := ℝ))) D.T)).IsDiffeomorphic
          ⟨X.toBordismB, T', m⟩) ∧
      (∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
        p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
          straightPoint p =
              centroid (slots (g + 2)) (rowTable (g + 2) (regionTri (reference_le g) x)) ∧
            p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) κ₀
        (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ E₀.margin}, F₀.2) : Figure Cat) ∧
      IsCompact K' ∧ LiesIn F₀ K' ∧
      (∀ p ∈ K', p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' openRounded g ∨
        ∃ x : RegionIndex g, straightPoint p =
            centroid (slots (g + 2)) (rowTable (g + 2) (regionTri (reference_le g) x)) ∧
          p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
      ∀ sl : Fin g → Cat, ∃ D₀ : Diagram (blockBoundary D.T sl) (blockBoundary D.T sl),
        D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl ∧
        ∃ (A' : Boundary Cat) (hA : A'.IsCentred) (E : Diagram A' A')
          (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
          A'.colWord = (regionOrder g).map (regionFactor D.T sl) ∧
          (∀ eA : A'.colWord.map TangleB.RibbonCat.signedObj =
              (regionWord D.T sl).map sweepObj,
            regionValue hθ D.T sl D₀ = (Boundary.evalObjIso A' ≪≫ signedIso sweepObj eA).inv ≫
              E.presentedVal hθ hA hA ≫ (Boundary.evalObjIso A' ≪≫ signedIso sweepObj eA).hom) ∧
          let place := fun z => Φ (frameRead N (fun q => q) hc z)
          let b := √(edge - cl (1 / 2)) / (2 * √edge)
          let low := fun y : ℝ × ℝ × ℝ => |y.2.2 - 1 / 2| < b ∧ ∃ p ∈ openRounded g,
            cl (1 / 2) < planeProfile g (p.1, p.2.1) - p.2.2 ^ 2 ∧
            y = Φ ((pagePlace (g + 2) (referenceChart g N p)).1,
              (pagePlace (g + 2) (referenceChart g N p)).2, 1 / 2 + p.2.2 / (2 * √edge)) ∧
            y = ((R 1 (pagePlace (g + 2) (referenceChart g N p))).1,
              (R 1 (pagePlace (g + 2) (referenceChart g N p))).2, 1 / 2 + p.2.2 / (2 * √edge))
          -- the frame: the ray frame in the band, over the strands near their places
          (∀ z, (((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1) →
            ContDiffAt ℝ ∞ Φ (frameRead N (fun q => q) hc z) ∧
            ∀ w, (Φ (frameRead N (fun q => q) hc z)).2.2 = (frameRead N (fun q => q) hc z).2.2 ∧
              (fderiv ℝ Φ (frameRead N (fun q => q) hc z) w).2.2 = w.2.2) ∧
          (∀ z, ((∃ a u, u ∈ Icc (0 : ℝ) 1 ∧ 1 / 2 ≤ S.legHeight a u ∧ S.legHeight a u < 1 ∧
              z = S.move (P.legPlace a u)) ∨ ∃ x c, ∃ p ∈ unitSquare, z = S.move (P.map
                ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) p))) →
            |(frameRead N (fun q => q) hc z).2.2 - 1 / 2| ≤ fin →
            ∀ᶠ y in 𝓝 (frameRead N (fun q => q) hc z),
              Φ y = ((R 1 (y.1, y.2.1)).1, (R 1 (y.1, y.2.1)).2, y.2.2)) ∧
          (∀ s : RegionStrand g, ∀ T ∈ Ioo (0 : ℝ) 1,
            let q := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s))
            ContDiffAt ℝ ∞ Φ (q.1, q.2, T) ∧ (Φ (q.1, q.2, T)).2.2 = T ∧
              (∀ w, (fderiv ℝ Φ (q.1, q.2, T) w).2.2 = w.2.2) ∧
              |(Φ (q.1, q.2, T)).2.1 - rayPlace s| < rayGap g ∧
              0 < (fderiv ℝ Φ (q.1, q.2, T)
                (1, frameSlope (g + 2) (regionEmb (reference_le g) s), 0)).1 ∧
              ∀ k, s = .inr k →
                (|T - 1 / 2| ≤ fin → Φ (q.1, q.2, T) = (1 / 2, rayPlace s, T)) ∧
                let γ := fun T => Φ (q.1, q.2, T)
                ∃ ν, IsToViewer (deriv γ T) ν ∧
                  (γ T, outward (regionFactor D.T sl s).2 • deriv γ T, ν,
                    (regionFactor D.T sl s).1) ∈ E.figure.1) ∧
          -- the layers
          (∀ a : Fin (doubleCollar hδ hK).card × Fin 4, ∀ u ∈ Ico (0 : ℝ) 1,
            1 / 2 ≤ S.legHeight a u → S.legHeight a u < 1 →
            ∀ α β m : ℝ, 0 < α → 0 < β →
            (place (S.move (P.legPlace a u)),
              (α * outward ((doubleCollar hδ hK).positive a.1 == DualModel.isUpper a.2)) •
                deriv (fun t => place (S.move (P.legPlace a t))) u,
              β • fderiv ℝ (fun p => place (S.move (P.map ((doubleCollar hδ hK).chart a.1 p))))
                (DualModel.leg a.2 u) (DualModel.legFraming a.2 u) +
                m • deriv (fun t => place (S.move (P.legPlace a t))) u, D.T) ∈ E.figure.1) ∧
          (∀ a b : Fin (doubleCollar hδ hK).card × Fin 4, (doubleCollar hδ hK).mate a = some b →
            (doubleCollar hδ hK).outgoing a = true →
            1 / 2 ≤ S.legHeight a 1 → S.legHeight a 1 < 1 →
            ∀ α β m : ℝ, 0 < α → 0 < β →
            (place (S.move (P.legPlace a 1)),
              α • deriv (fun t => place (S.move (P.legPlace a t))) 1,
              β • fderiv ℝ (fun y => place (S.move (P.map ((doubleCollar hδ hK).sew a b y))))
                0 (1, 0, 0) + m • deriv (fun t => place (S.move (P.legPlace a t))) 1,
              D.T) ∈ E.figure.1) ∧
          (∀ x c, ∃ w ∈ E.figure.2, w.2 = Arrow.mk (datumCoupon D (layerPositive x c)
              (layerExponent x c)) ∧ ∀ a, w.1 a = place (S.move (P.map
            ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a)))) ∧
          -- nothing else
          (∀ z ∈ E.figure.1, z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
            (∃ k : Fin g, z.1 = Φ
              ((pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inr k)))).1,
              (pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inr k)))).2,
              z.1.2.2)) ∨ low z.1 ∨
            ∃ a u, u ∈ Icc (0 : ℝ) 1 ∧ 1 / 2 ≤ S.legHeight a u ∧ S.legHeight a u < 1 ∧
              z.1 = place (S.move (P.legPlace a u))) ∧
          ∀ w ∈ E.figure.2, (∀ a, low (w.1 a)) ∨ ∃ x c, w.2 = Arrow.mk (datumCoupon D
              (layerPositive x c) (layerExponent x c)) ∧
            range w.1 = (fun a => place (S.move (P.map
              ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a)))) '' unitSquare := by
  classical
  have hb0 : (0 : ℝ) ≤ √(edge - cl (1 / 2)) / (2 * √edge) := by positivity
  have hfin0 : 0 < fin := hb0.trans_lt hfin
  obtain ⟨s₀, slack, C₀, ⟨E₀⟩⟩ := exists_scene ([] : List (Fin (g + 2 - 1) × Bool))
  set t₀ := E₀.margin - 1
  have ht₀ : t₀ < E₀.margin := by simp [t₀]
  obtain ⟨X, j₁, j₂, j₀, κ₀, T', F₀, K', f, hg, hsupp, hX₁, hX₂, hj₁, hj₂, hκj, hκ, hdiff, hpts,
      hT'fig, hK'c, hlies, hK', hD₀, hmemB, hlegK, hf, hcpn, honly, honlyC⟩ :=
    S.exists_exactLeaf D hN hflat v hv G G' hfig E₀ ht₀ hμ hc
  set B := fun z => lensPlace (referenceChart g N) t₀ E₀.margin (bandMap hc z).1 with hB
  -- the places at which the frames agree
  obtain ⟨U, hU₀, hU'⟩ := hU
  let pl : RegionStrand g → ℝ × ℝ := fun s =>
    pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s))
  set K : Set (ℝ × ℝ) := (fun p => pagePlace (g + 2) (straightPoint p)) '' K' ∪ range pl
  have hKc : IsCompact K :=
    (hK'c.image (contDiff_pagePlace_straightPoint (g + 2)).continuous).union
      (finite_range pl).isCompact
  have hKdom : K ⊆ fanDomain := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩)
    · exact pagePlace_mem_of_lens hδ hK (hK' p hp)
    · exact (hPf.2.1 _).1
  set fin' := (fin + 1 / 2) / 2 with hfin''
  obtain ⟨Mo, Sm, hMo, hSc, hSo, hMo0, hMoid, hMoinj, hModet, hMot, -, hMoR, hMos⟩ :=
    hU' hKc hKdom (lo := (1 / 2 - fin') / 2) (lo' := 1 / 2 - fin') (up' := 1 / 2 + fin')
      (up := (1 / 2 + fin' + 1) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y =>
    Mo 1 ((Pf 1 (y.1, y.2.1)).1, (Pf 1 (y.1, y.2.1)).2, y.2.2)
  have hMd : ContDiff ℝ ∞ (Mo 1) := hMo.comp (contDiff_const.prodMk contDiff_id)
  have hΦs := fun (y : ℝ × ℝ × ℝ) (hy : (y.1, y.2.1) ∈ fanDomain) =>
    frameMap_spec hMd (hMot 1) hPf.1 hy
  have hR1 : ∀ q ∈ K, ∀ T, |T - 1 / 2| ≤ fin →
      ∀ᶠ y in 𝓝 (((q.1, q.2, T)) : ℝ × ℝ × ℝ),
        Φ y = ((R 1 (y.1, y.2.1)).1, (R 1 (y.1, y.2.1)).2, y.2.2) := fun q hq T hT =>
    eventually_frame_eq (a := fin') (by linarith) hMoR hq hT
  have hR0 : ∀ q ∈ K, ∀ T, |T - 1 / 2| ≤ fin →
      Φ (q.1, q.2, T) = ((R 1 q).1, (R 1 q).2, T) := fun q hq T hT => (hR1 q hq T hT).self_of_nhds
  have hread : ∀ z, Φ (frameRead N (fun q => q) hc z) =
      Mo 1 (fanBox (g + 2) Pf t₀ E₀.margin (B z)) := fun z =>
    (congrArg (Mo 1) (fanBox_bandMap hc Pf ht₀ z)).symm
  refine ⟨[], s₀, slack, C₀, E₀, t₀, X, j₁, j₂, j₀, κ₀, T', F₀, K', ht₀, hg, hsupp, hX₁, hX₂,
    hj₁, hj₂, hκj, hκ, hdiff, hpts, hT'fig, hK'c, hlies, hK', fun sl => ?_⟩
  obtain ⟨Dx, hDx⟩ := hD₀ sl
  refine ⟨Dx, hDx, ?_⟩
  let slN : Fin (g + 2) → Cat := fun i =>
    if h : 1 ≤ i.1 ∧ i.1 - 1 < g then sl ⟨i.1 - 1, h.2⟩ else D.T
  have hsl : ∀ k : Fin g, slN ⟨1 + k, by omega⟩ = sl k := fun k => by
    simp only [slN]
    rw [dif_pos ⟨by simp, by simp⟩]
    congr 1
    exact Fin.ext (by simp)
  obtain ⟨Df, hDf, -, -, hval⟩ := exists_referenceBlock hθ hδ hK E₀ ht₀ hPf.1 hPf.2.1 hPf.2.2.1
    hPf.2.2.2 D.T slN hsl F₀ hK'c hlies hK' Dx hDx
  have hA := isCentred_fanBoundary (pageFactor D.T slN) (regionEmb (reference_le g))
  obtain ⟨E, -, hEfig, hEval⟩ := exists_motionShape hθ hA hA Df hMo hSc hSo hMo0 hMoid hMoinj
    hModet fun c q hq => by
      rw [(hMot 1 _ _).2]
      exact Df.plaque_upward c q hq
  refine ⟨_, hA, E, Φ, ?_, fun eA => by rw [hval eA, hEval], ?_⟩
  · rw [colWord_fanBoundary _ _ (pairwise_regionOrder (reference_le g)) fun x =>
      ⟨fun hx => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
        exact mem_range_self s,
       fun ⟨s, hs⟩ => hs ▸ List.mem_map.2 ⟨s, mem_regionOrder s, rfl⟩⟩, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    show pageFactor D.T slN (regionEmb (reference_le g) s) = _
    rw [pageFactor_regionEmb]
    congr 1
    exact funext fun k => hsl k
  intro place b low
  have hzdom : ∀ z, ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1 →
      ((frameRead N (fun q => q) hc z).1, (frameRead N (fun q => q) hc z).2.1) ∈ fanDomain :=
    fun z hz => pagePlace_mem_fanDomain (referenceChart_mem_openHexagon hK hc hz).2
  have hE₁ : ∀ p ∈ F₀.1, (Mo 1 (fanBox (g + 2) Pf t₀ E₀.margin p.1),
      fderiv ℝ (Mo 1) (fanBox (g + 2) Pf t₀ E₀.margin p.1)
        (fderiv ℝ (fanBox (g + 2) Pf t₀ E₀.margin) p.1 p.2.1),
      fderiv ℝ (Mo 1) (fanBox (g + 2) Pf t₀ E₀.margin p.1)
        (fderiv ℝ (fanBox (g + 2) Pf t₀ E₀.margin) p.1 p.2.2.1), p.2.2.2) ∈ E.figure.1 := by
    intro p hp
    rw [hEfig, hDf]
    exact ⟨_, Or.inl ⟨p, hp, rfl⟩, rfl⟩
  have hshow : ∀ (F : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier)
      (x v₁ v₂ : ℝ × ℝ × ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F x →
      1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface (F x)).1 : ℝ) →
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface (F x)).1 : ℝ) < 1 →
      (⟨F x, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F x v₁,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F x v₂, D.T⟩ :
        Σ x : (BordismB.cylinder (atomSurface g).surface).carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat) ∈
        (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.1 →
      DifferentiableAt ℝ (fun y => place (F y)) x ∧
      (place (F x), fderiv ℝ (fun y => place (F y)) x v₁, fderiv ℝ (fun y => place (F y)) x v₂,
        D.T) ∈ E.figure.1 := by
    intro F x v₁ v₂ hF h₁ h₂ hm
    obtain ⟨hd, hp, hv'⟩ := frameMap_member hMd hPf.1 hK hc ht₀ hF h₂
    refine ⟨hd, ?_⟩
    rw [hv', hv', show place (F x) = _ from hp]
    exact hE₁ _ (hmemB _ hm h₁ h₂)
  have hlow : ∀ p ∈ lensPlace (referenceChart g N) t₀ E₀.margin '' lowerPart hc, p ∈ K' →
      low (Mo 1 (fanBox (g + 2) Pf t₀ E₀.margin p)) := by
    rintro _ ⟨p, hp, rfl⟩ hpK
    obtain ⟨hex, htime⟩ := lowerPart_excess hc hp
    have hqK : pagePlace (g + 2) (referenceChart g N p) ∈ K := by
      rw [← straightPoint_lens (K := referenceChart g N) t₀ E₀.margin p]
      exact Or.inl ⟨_, hpK, rfl⟩
    have hT : |(1 / 2 + p.2.2 / (2 * √edge)) - 1 / 2| < b := by rwa [add_sub_cancel_left]
    rw [fanBox_lensPlace _ _ _ ht₀ p]
    refine ⟨by rw [(hMot 1 _ 0).1]; exact hT, p, hp.1, hex, rfl, ?_⟩
    exact hR0 _ hqK (1 / 2 + p.2.2 / (2 * √edge)) (hT.trans hfin).le
  refine ⟨fun z hz => ⟨(hΦs _ (hzdom z hz)).1, (hΦs _ (hzdom z hz)).2.1⟩,
    fun z hz hT => ?_, fun s T hT => ?_,
    fun a u hu h₁ h₂ => S.legShown (place := place) hshow a hu h₁ h₂,
    fun a b' hab ho h₁ h₂ => S.sewShown (place := place) hshow hab ho h₁ h₂,
    fun x c => ?_, fun z hz hzt => ?_, fun w hw => ?_⟩
  · -- the germ
    have hzK : B z ∈ K' := by
      rcases hz with ⟨a, u, hu, h₁, h₂, rfl⟩ | ⟨x, c, p, hp, rfl⟩
      · exact hlegK a u hu h₁ h₂
      · exact hf x c p hp ▸ hlies.2 _ (hcpn x c) ⟨p, hp⟩
    exact hR1 ((frameRead N (fun q => q) hc z).1, (frameRead N (fun q => q) hc z).2.1)
      (Or.inl ⟨B z, hzK, congrArg (pagePlace (g + 2)) (straightPoint_lens _ _ _)⟩) _ hT
  · -- the strands
    intro q
    have hq : q ∈ fanDomain := (hPf.2.1 _).1
    have hqK : q ∈ K := Or.inr ⟨s, rfl⟩
    obtain ⟨hs₁, hs₂⟩ := hMos s _ (hU₀ s).2 hqK T
    obtain ⟨hΦC, hΦt, hΦd⟩ := hΦs (q.1, q.2, T) hq
    obtain ⟨-, -, hPq, hPd⟩ := hPf.2.1 (regionEmb (reference_le g) s)
    refine ⟨hΦC, (hΦt 0).1, fun w => (hΦt w).2, hs₁, ?_, fun k' hk => ⟨fun hTf => ?_, ?_⟩⟩
    · rw [hΦd]
      exact hs₂
    · subst hk
      rw [hR0 q hqK T hTf, hR.2.2 _ (Coordinates.restPath_mem_openHexagon _)]
      refine Prod.ext ?_ rfl
      simp [pagePlace, regionEmb, restPath, slots]
    · subst hk
      intro γ
      obtain ⟨hview, hγT, hτ⟩ := frameMap_slot hMd (hMot 1) hPq hPd hs₂
      refine ⟨_, hview, ?_⟩
      rw [show γ T = _ from hγT, show deriv γ T = _ from hτ, hEfig, hDf]
      refine ⟨_, Or.inr (slot_mem_fanSlots (reference_le g) sl k' (Ioo_subset_Icc_self hT)), ?_⟩
      have hfac : regionFactor D.T sl (.inr k') = (sl k', false) := by
        simp [regionFactor, pageFactor, regionEmb]
      rw [hfac]
      exact Prod.ext rfl (Prod.ext (map_smul _ _ _) rfl)
  · -- the coupons of the layers
    refine ⟨(fun p : unitSquare => Mo 1 (fanBox (g + 2) Pf t₀ E₀.margin (f (x, c) p)), _), ?_,
      rfl, fun p => ?_⟩
    · rw [hEfig, hDf]
      exact ⟨_, Or.inl ⟨_, hcpn x c, rfl⟩, rfl⟩
    · show Mo 1 (fanBox (g + 2) Pf t₀ E₀.margin (f (x, c) p)) = _
      rw [hf x c p p.2]
      exact (hread _).symm
  · -- no other strands
    rw [hEfig, hDf] at hz
    obtain ⟨_, ⟨p, hp, rfl⟩ | hs, rfl⟩ := hz
    · have ht' : (E₀.margin - p.1.2.2) / (E₀.margin - t₀) ∈ Ioo (0 : ℝ) 1 := by
        simpa [(hMot 1 _ 0).1, fanBox] using hzt
      have ht : p.1.2.2 ∈ Ioo t₀ E₀.margin := mem_Ioo_of_time ht₀ ht'
      rcases honly p hp ht with hl | ⟨a, u, hu, h₁, h₂, hp'⟩
      · exact .inr (.inl (hlow _ hl (hlies.1 p hp)))
      · exact .inr (.inr ⟨a, u, hu, h₁, h₂,
          (congrArg (fun r => Mo 1 (fanBox (g + 2) Pf t₀ E₀.margin r)) hp').trans
            (hread _).symm⟩)
    · simp only [fanSlots, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hs
      obtain ⟨k', u, -, a, -, b', -, e', rfl⟩ := hs
      refine .inl ⟨k', ?_⟩
      have hPq := (hPf.2.1 (regionEmb (reference_le g) (.inr k'))).2.2.1
      show Mo 1 ((1 / 2 : ℝ), fanPlace (g + 2) (regionEmb (reference_le g) (.inr k')), u) =
        Mo 1 ((Pf 1 (pagePlace (g + 2)
          (restPath (g + 2) (regionEmb (reference_le g) (.inr k'))))).1,
          (Pf 1 (pagePlace (g + 2)
            (restPath (g + 2) (regionEmb (reference_le g) (.inr k'))))).2,
          (Mo 1 ((1 / 2 : ℝ), fanPlace (g + 2) (regionEmb (reference_le g) (.inr k')), u)).2.2)
      rw [hPq, (hMot 1 _ 0).1]
      rfl
  · -- no other coupons
    rw [hEfig, hDf] at hw
    obtain ⟨_, ⟨w₀, hw₀, rfl⟩ | hs, rfl⟩ := hw
    · rcases honlyC w₀ hw₀ with hl | ⟨x, c, rfl⟩
      · exact .inl fun p => hlow _ (hl p) (hlies.2 _ hw₀ p)
      refine .inr ⟨x, c, rfl, ?_⟩
      show range (fun p : unitSquare => Mo 1 (fanBox (g + 2) Pf t₀ E₀.margin (f (x, c) p))) = _
      rw [show (fun p : unitSquare => Mo 1 (fanBox (g + 2) Pf t₀ E₀.margin (f (x, c) p))) =
        fun p : unitSquare => place (S.move (P.map ((doubleCollar hδ hK).plaque
          (layerTetrahedron hδ hK x c) p))) from funext fun p => by
            rw [hf x c p p.2]
            exact (hread _).symm]
      ext y
      simp [mem_image]
    · simp [fanSlots, Prod.snd_iSup] at hs

end FurtherProofs.Orbifold
