import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.CircleInterval
import Canon.Lemmas.Bordism.Higher.ClosedFibreBetween
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# Circles of one colour as 1-morphisms

The framed circle times an interval gives, for a colour `c`, a 1-morphism of coloured framed
surfaces, in which every manifold diffeomorphic to the circle is embedded.

## Main definitions

* `HigherBord.colouredCircle c`: this 1-morphism.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {r n d l : ℕ} {k : Fin d → ℕ}

/-- The structured simplex over one colour `c` given by a framed one. -/
def StrSimplex.recolour (c : X) (σ : StrSimplex F (Bundle.Trivial PUnit F) r n d k l) :
    StrSimplex F (Bundle.Trivial X F) r n d k l :=
  StrSimplex.ofContinuous σ.toPBordSimplex (fun _ => c) continuous_const (fun x => σ.triv x)
    (((Bundle.Trivial.homeomorphProd X F).symm.continuous).comp (continuous_const.prodMk
      (continuous_snd.comp
        ((Bundle.Trivial.homeomorphProd PUnit F).continuous.comp σ.continuous_triv))))

/-- A point of the graph space over a new colour `c`. -/
def GraphInf.recolour (c : X) (z : GraphInf F (Bundle.Trivial PUnit F) d l) :
    GraphInf F (Bundle.Trivial X F) d l :=
  (z.1, ⟨c, z.2.2⟩)

/-- The graph of a recoloured simplex. -/
theorem StrSimplex.graphInf_recolour (c : X)
    (σ : StrSimplex F (Bundle.Trivial PUnit F) r n d k l) :
    (σ.recolour c).graphInf = GraphInf.recolour c '' σ.graphInf := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩

/-- The position in front of the circle of colour `c`. -/
def colourPosition (c : Bool) : ℝ := if c then 1 else 0

/-- The graph of the circle times an interval with colour `c`, at its position. -/
def colouredCircleGraph (c : Bool) :
    Set (GraphInf (EuclideanSpace ℝ (Fin (1 + 1)))
      (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) 0) :=
  GraphInf.shift (colourPosition c) '' (GraphInf.recolour c '' circleInterval.1.2 0)

/-- The circle times an interval, coloured `c`. -/
def colouredCircle (c : Bool) :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌ :=
  (⟨(circleInterval.1.1, fun _ : Fin 1 => GraphInf.recolour c '' circleInterval.1.2 0), by
    refine ⟨?_, fun β β' hne => absurd (Subsingleton.elim β β') hne⟩
    obtain ⟨⟨r, hr⟩, -⟩ := circleInterval.2
    obtain ⟨σ, hI, hG⟩ := hr 0
    exact ⟨r, fun _ => ⟨σ.recolour c, hI, (σ.graphInf_recolour c).trans (hG ▸ rfl)⟩⟩⟩ :
      StableStrTuple (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1) 1
        (fun i => ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌) i).len) 0)

/-- The coloured circle has no other colour. -/
theorem proj_colouredCircle (c : Bool) : ∀ z ∈ (colouredCircle c).1.2 0, z.2.proj = c := by
  rintro _ ⟨x, -, rfl⟩
  rfl

/-- The coloured circle has a point. -/
theorem exists_mem_colouredCircle (c : Bool) : ∃ z, z ∈ (colouredCircle c).1.2 0 := by
  obtain ⟨z, hz, -⟩ : circleMid 1 ∈ GraphInf.support (EuclideanSpace ℝ (Fin (1 + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (circleInterval.1.2 0) := by
    obtain ⟨r, j', -, -, -, -, hr⟩ := isEmbeddedClosedManifold_circleInterval
    exact (hr.subset ⟨(1 : Circle), rfl⟩).1
  exact ⟨_, z, hz, rfl⟩

/-- The points of the coloured circle are those of the circle times an interval. -/
theorem support_colouredCircle (c : Bool) :
    GraphInf.support (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) ((colouredCircle c).1.2 0) =
      GraphInf.support (EuclideanSpace ℝ (Fin (1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) (circleInterval.1.2 0) :=
  (Set.image_image _ _ _).trans rfl

/-- Every manifold diffeomorphic to the circle is embedded as the coloured circle. -/
theorem exists_isEmbeddedClosedManifold_colouredCircle (c : Bool)
    {M : Unoriented.BordismB.ClosedManifold 1}
    (e : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
    ∃ j, PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 1)
      ((((PBordStrGamma.forget (F := EuclideanSpace ℝ (Fin (1 + 1)))
          (E := Bundle.Trivial Bool (EuclideanSpace ℝ (Fin (1 + 1)))) (1 + 1) (1 + 1)).app
            (1 : ℕ)).app _).app (op ⦋0⦌) (colouredCircle c)) M j := by
  obtain ⟨r, j', hsm, hinj, hd, hj, hr⟩ := isEmbeddedClosedManifold_circleInterval
  refine ⟨fun x => circleMid (e x), r, fun x => j' (e x), hsm.comp e.contMDiff,
    hinj.comp e.injective, fun x => ?_, fun x => hj (e x), ?_⟩
  · rw [show (fun x => j' (e x)) = j' ∘ e from rfl, mfderiv_comp x
      (hsm.mdifferentiableAt (by simp)) (e.contMDiff.mdifferentiableAt (by simp))]
    exact (hd (e x)).comp (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  · refine ((e.toEquiv.surjective.range_comp circleMid).trans hr).trans (Set.ext fun y => ?_)
    exact and_congr_left' (Set.ext_iff.1 (support_colouredCircle c) y).symm

end HigherBord
