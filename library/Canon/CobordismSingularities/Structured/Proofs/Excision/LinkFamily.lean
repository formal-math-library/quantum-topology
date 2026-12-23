import Canon.CobordismSingularities.Structured.Proofs.Excision.Config
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkData

/-!
# Links as configurations and as families

A stratum of a link of codimension `I + 1`, read through a frame, consists of points with values of
the shape cut to length `I`: their representatives carry walls along the links of that length,
translated at the corners, and near a wall the stratum is the product with the cones.  Over nearby
frames the links lie in one compact set, form a closed family, and their representatives vary
continuously.

## Main definitions

* `CobordismSingularities.Structured.Excision.ConfigShape.cutLength X I`: the shape of length
  `I` below the links of codimension `I + 1`.
* `CobordismSingularities.Structured.Excision.IsLinkFamily X`: the laws.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ}

/-- The frames and links of codimension at most `I`. -/
def ConfigShape.cutLength (X : ConfigShape n k) (I : Fin k) : ConfigShape n (I : ℕ) where
  Frame j := X.Frame (j.castLE (Nat.succ_le_succ I.isLt.le))
  topology j := X.topology (j.castLE (Nat.succ_le_succ I.isLt.le))
  action (j : Fin ((I : ℕ) + 1)) := X.action (j.castLE (Nat.succ_le_succ I.isLt.le))
  continuous_smul j g := X.continuous_smul (j.castLE (Nat.succ_le_succ I.isLt.le)) g
  link i f j := X.link (i.castLE I.isLt.le) f j
  smul_mem_link i f j g e r h := X.smul_mem_link (i.castLE I.isLt.le) f j g e r h
  mem_link_smul i f j g e r h := X.mem_link_smul (i.castLE I.isLt.le) f j g e r h

/-- The laws of links as configurations and as families.

* (`walls_zero`, `walls`, `radial`, `corner`) the representatives of the points of a link have
  wall maps into it, none at the stratum `0`, zero on the radial vector and keeping corners;
* (`wall_zero`, `corner_zero`) the points of the stratum `i + 1` have the radial coordinates up
  to `i` zero;
* (`translated`, `collar`) near every frame with one width the walls move with the radial
  coordinates at corners and the strata are products with the cones on their links;
* (`compact`, `isClosed`) near every frame the points lie in one compact set, and the points with
  their frames form closed sets;
* (`eventually_rep`, `continuous_vec`) the representatives vary continuously;
* (`regular`) the walls inside the links are regular. -/
structure IsLinkFamily (X : ConfigShape n k) : Prop where
  walls_zero : ∀ (I : Fin k) (f : X.Frame I.succ) e
    (r : StratumRep (X.cutLength I) 0), (e, r) ∈ X.link I f 0 → r.walls = fun _ ↦ ∅
  walls : ∀ (I : Fin k) (f : X.Frame I.succ) (i : Fin (I : ℕ)) e
    (r : StratumRep (X.cutLength I) i.succ), (e, r) ∈ X.link I f i.succ → IsWalls i r
  radial : ∀ (I : Fin k) (f : X.Frame I.succ) (i : Fin (I : ℕ)) e
    (r : StratumRep (X.cutLength I) i.succ), (e, r) ∈ X.link I f i.succ →
      ∀ (j : ℕ) e' pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
        ((e', (0, a)), (pt, V)) ∈ r.walls j → V = 0
  corner : ∀ (I : Fin k) (f : X.Frame I.succ) (i : Fin (I : ℕ)) e
    (r : StratumRep (X.cutLength I) i.succ), (e, r) ∈ X.link I f i.succ →
      ∀ (i' : Fin (i : ℕ)) (j : ℕ), j ≤ (i' : ℕ) → ∀ w ∈ r.walls j,
        w.1.1 (radialCoord i i') = 0 → w.2.1 (radialCoord I i') = 0
  wall_zero : ∀ (I : Fin k) (f : X.Frame I.succ) (i : Fin (I : ℕ)) e
    (r : StratumRep (X.cutLength I) i.succ), (e, r) ∈ X.link I f i.succ → e (radialCoord I i) = 0
  corner_zero : ∀ (I : Fin k) (f : X.Frame I.succ) (i : Fin (I : ℕ)) e
    (r : StratumRep (X.cutLength I) i.succ), (e, r) ∈ X.link I f i.succ →
      ∀ i' : Fin (i : ℕ), e (radialCoord I i') = 0
  translated : ∀ (I : Fin k) (f₀ : X.Frame I.succ), ∃ U, IsOpen U ∧ f₀ ∈ U ∧ ∃ c : ℝ, 0 < c ∧
    ∀ f ∈ U, ∀ (i : Fin (I : ℕ)) e (r : StratumRep (X.cutLength I) i.succ),
      (e, r) ∈ X.link I f i.succ → ∀ i' : Fin (i : ℕ), IsTranslated i i' c r
  collar : ∀ (I : Fin k) (f₀ : X.Frame I.succ), ∃ U, IsOpen U ∧ f₀ ∈ U ∧ ∃ c : ℝ, 0 < c ∧
    ∀ f ∈ U, ∀ (i : Fin (I : ℕ)) (j : Fin ((i : ℕ) + 1)) e
      (r : StratumRep (X.cutLength I) (j.castLE (Nat.succ_le_succ i.isLt.le))),
      e (radialCoord I i) < c →
        ((e, r) ∈ X.link I f (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
          ∃ e₀, ∃ r₀ : StratumRep (X.cutLength I) i.succ, (e₀, r₀) ∈ X.link I f i.succ ∧
            ∃ e' r', (e', r') ∈ (X.cutLength I).link i r₀.frame j ∧ ∃ a p, 0 ≤ a ∧
              IsOver (r₀.addRadial I) e' r' p r ∧ e = p + Pi.single (radialCoord I i) a + e₀)
  compact : ∀ (I : Fin k) (f₀ : X.Frame I.succ), ∃ U, IsOpen U ∧ f₀ ∈ U ∧
    ∃ C : Set (ℕ → ℝ), IsCompact C ∧ ∀ f ∈ U, ∀ j, ∀ z ∈ X.link I f j, z.1 ∈ C
  isClosed : ∀ (I : Fin k) (j : Fin ((I : ℕ) + 1)),
    IsClosed {x : X.Frame I.succ × (ℕ → ℝ) | ∃ r, (x.2, r) ∈ X.link I x.1 j}
  eventually_rep : ∀ (I : Fin k) (f : X.Frame I.succ) (j : Fin ((I : ℕ) + 1)) e r,
    (e, r) ∈ X.link I f j → ∀ V ∈ 𝓝 r,
      ∀ᶠ x in 𝓝[{x : X.Frame I.succ × (ℕ → ℝ) | ∃ r, (x.2, r) ∈ X.link I x.1 j}] (f, e),
        ∃ r' ∈ V, (x.2, r') ∈ X.link I x.1 j
  continuous_vec : ∀ (I : Fin k) (j : Fin ((I : ℕ) + 1)),
    ∃ G : (X.Frame I.succ × (ℕ → ℝ)) × X.Frame (j.castLE (Nat.succ_le_succ I.isLt.le)) →
        Fin n → Ambient n,
      ContinuousOn G {x | ∃ r, (x.1.2, r) ∈ X.link I x.1.1 j ∧ r.frame = x.2} ∧
        ∀ f e r, (e, r) ∈ X.link I f j → r.vec = G ((f, e), r.frame)
  regular : ∀ (I : Fin k) (i : Fin (I : ℕ)) (j : ℕ), IsRegularWalls
    {w : (((MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin (n - I.succ)) ℝ)
          (X.Frame I.succ) × (ℕ → ℝ)) × (X.cutLength I).Frame i.succ) ×
        ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) |
      ∃ f e, ∃ r : StratumRep (X.cutLength I) i.succ,
        w.1.1.1 = (Quotient.mk _ f, e) ∧ (e, r) ∈ X.link I f i.succ ∧ r.frame = w.1.1.2 ∧
          (w.1.2, w.2) ∈ r.walls j}

end CobordismSingularities.Structured.Excision
