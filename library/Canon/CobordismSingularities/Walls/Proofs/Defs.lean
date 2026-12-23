import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismSingularities.Test.Proofs.Defs
import Canon.Lemmas.CobordismSingularities.Test.Reflect
import Canon.CobordismSingularities.Walls.Proofs.Motion
import Canon.Lemmas.CobordismProgram.DomainWall.Sides

/-!
# The two sides of a wall and the model of two points as link

The reflection in the hyperplane of the wall, with the last value negated, is an involution of the
bordisms with a domain wall; followed by the positive part it gives the negative part as a bordism
with free boundary.  The bordisms of a datum with two points as link, at the positions `e` and
`e'`, are modelled by the bordisms with a wall whose sides have exact collars, whose wall is
supported on the even positions and whose sides, translated by `e` and `e'`, stay apart.

## Main definitions

* `CobordismSingularities.Walls.reflWall n d`: the reflection.
* `CobordismSingularities.Walls.minusPart n d`: the negative part.
* `CobordismSingularities.Walls.modelSub n d e e'`: the model.
-/

open CategoryTheory Simplicial Opposite Bundle Set Function HigherBord CobordismLow
  CobordismLow.Local CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Walls

open Test

variable {r n d l l' m : ℕ} {k : Fin d → ℕ}

/-! ### The reflection -/

/-- A sequence with the first entry negated. -/
def reflSeq (v : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then -(v 0) else v i

/-- The first entry is negated. -/
@[simp]
theorem reflSeq_zero (v : ℕ → ℝ) : reflSeq v 0 = -(v 0) := rfl

/-- The other entries are kept. -/
theorem reflSeq_of_ne {i : ℕ} (hi : i ≠ 0) (v : ℕ → ℝ) : reflSeq v i = v i := if_neg hi

/-- Negating the first entry twice changes nothing. -/
@[simp]
theorem reflSeq_reflSeq (v : ℕ → ℝ) : reflSeq (reflSeq v) = v := by
  funext i
  by_cases hi : i = 0 <;> simp [reflSeq, hi]

/-- The reflection is a motion. -/
theorem isSeqMotion_reflSeq : IsSeqMotion (l := l) fun _ => reflSeq := fun r =>
  let A : (Fin r → ℝ) →L[ℝ] Fin r → ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v i => if (i : ℕ) = 0 then -(v i) else v i
      map_add' := fun v w => funext fun i => by
        by_cases hi : (i : ℕ) = 0 <;> simp [hi, add_comm]
      map_smul' := fun c v => funext fun i => by by_cases hi : (i : ℕ) = 0 <;> simp [hi] }
  ⟨r, fun _ => A, ‖A‖, contDiff_const, fun _ v w h => funext fun i => by
      have hi' : (if (i : ℕ) = 0 then -(v i) else v i) = if (i : ℕ) = 0 then -(w i) else w i :=
        congrFun h i
      split_ifs at hi' <;> linarith,
    fun _ => le_rfl, fun _ v => funext fun i => by
      by_cases hi : i < r
      · by_cases h0 : i = 0
        · subst h0
          simp [reflSeq, extendZero, hi, A]
        · simp [reflSeq, extendZero, hi, h0, A]
      · by_cases h0 : i = 0
        · subst h0
          simp [reflSeq, extendZero, hi]
        · simp [reflSeq, extendZero, hi, h0]⟩

/-- Negating the last coordinate, as a linear equivalence. -/
def negLastEquiv (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearEquiv.ofLinearMap (negLast n) (negLast n) (LinearMap.ext negLast_negLast)
    (LinearMap.ext negLast_negLast)

/-- A triple reflected in the hyperplane of the wall, its last value negated. -/
def reflTriple (z : FrGraph n d l) : FrGraph n d l :=
  (((reflSeq z.1.1.1, z.1.1.2), (reflSeq z.1.2.1, z.1.2.2)),
    TotalSpace.mk' _ PUnit.unit (negLast n (frameCoord z)))

/-- The reflection of triples is an involution. -/
@[simp]
theorem reflTriple_reflTriple (z : FrGraph n d l) : reflTriple (reflTriple z) = z := by
  refine Prod.ext (Prod.ext (Prod.ext (reflSeq_reflSeq _) rfl) (Prod.ext (reflSeq_reflSeq _) rfl))
    (TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq ?_))
  exact negLast_negLast (frameCoord z)

/-- The last value of a reflected triple. -/
theorem lastCoord_reflTriple (z : FrGraph n d l) :
    GraphInf.lastCoord (reflTriple z) = -GraphInf.lastCoord z := by
  show negLast n (frameCoord z) (Fin.last n) = -(frameCoord z (Fin.last n))
  simp [negLast_apply]
  ring

/-- The value change of the reflection. -/
def reflValue (p : ExtSimplex l ×
    TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))) :
    TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) :=
  TotalSpace.mk' _ PUnit.unit (negLast n p.2.2)

/-- It is a family of fibrewise isomorphisms. -/
theorem isFibrewiseIso_reflValue : IsFibrewiseIso (reflValue (n := n) (l := l)) := by
  refine ⟨?_, fun _ _ => PUnit.unit, fun _ _ => negLastEquiv n, continuous_const, fun _ => rfl⟩
  rw [(Bundle.Trivial.isInducing_toProd _ _).continuous_iff]
  exact continuous_const.prodMk ((negLast n).continuous_of_finiteDimensional.comp
    ((continuous_snd.comp (Bundle.Trivial.isInducing_toProd _ _).continuous).comp continuous_snd))

/-- A tuple with a domain wall reflected in the wall. -/
def reflTuple (p : StableWallTuple n d m k l) : StableWallTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β => reflTriple '' p.1.1.2 β), by
      obtain ⟨q', hI, hG⟩ := exists_motionTuple isSeqMotion_reflSeq p.1
      have e : ∀ β, reflTriple '' p.1.1.2 β = GraphInf.post reflValue '' q'.1.2 β := fun β => by
        rw [hG β, Set.image_image]
        rfl
      rw [← hI, funext e]
      exact (q'.postcomp reflValue isFibrewiseIso_reflValue).2⟩,
    fun β => ⟨by
      have h := isTransverse_seqMove (f := fun _ => reflSeq) (fun _ v => Or.inr (reflSeq_zero v))
        (p.2 β).1
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ h0
        obtain ⟨_, ⟨u', hu', rfl⟩, hp, hv⟩ := h.1 _ ⟨u, hu, rfl⟩ h0
        exact ⟨_, ⟨u', hu', rfl⟩, hp, hv⟩
      · rintro i j _ ⟨u, hu, rfl⟩ h0 h1 h2
        obtain ⟨_, ⟨u', hu', rfl⟩, hp, hv, hz⟩ := h.2 i j _ ⟨u, hu, rfl⟩ h0 h1 h2
        exact ⟨_, ⟨u', hu', rfl⟩, hp, hv, hz⟩, by
      rintro _ ⟨u, hu, rfl⟩ h0
      have h0' : u.1.1.1 0 = 0 := neg_eq_zero.1 h0
      show _ = SignType.sign (-(u.1.2.1 0))
      rw [lastCoord_reflTriple, Left.sign_neg, Left.sign_neg, (p.2 β).2 u hu h0']⟩⟩

/-- The image under the reflection is the preimage. -/
theorem image_reflTriple (G : Set (FrGraph n d l)) : reflTriple '' G = reflTriple ⁻¹' G :=
  congrFun (Set.image_eq_preimage_of_inverse reflTriple_reflTriple reflTriple_reflTriple) G

variable (n d)

/-- **The reflection in the wall** of the bordisms with a domain wall. -/
def reflWall : PBordFrWallGamma n d ⟶ PBordFrWallGamma n d where
  app M :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom reflTuple
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
            show reflTriple '' (GraphInf.map f.unop.toOrderHom ⁻¹' p.1.1.2 β) =
              GraphInf.map f.unop.toOrderHom ⁻¹' (reflTriple '' p.1.1.2 β)
            rw [image_reflTriple, image_reflTriple]
            rfl }
      naturality := fun K K' g => by
        ext L p : 4
        refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
        exact Set.image_inter_preimage reflTriple (p.1.1.2 β)
          {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1.1 i).reindex (g.unop i).toOrderHom} }
  naturality M M' f := by
    ext K L p : 6
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
    exact Set.image_iUnion₂ _ _

/-- The negative part, as bordisms with free boundary. -/
def minusPart : PBordFrWallGamma n d ⟶ PBordFrBdryGamma n d :=
  reflWall n d ≫ PBordFrWallGamma.plusPart n d


variable {n d}

/-! ### The model of the bordisms of two points as link -/

/-- The bordisms with a domain wall, as a diagram. -/
abbrev wallDiagram (n d : ℕ) : Diagram d := Functor.uncurry.obj (PBordFrWallGamma n d)

variable (n d)

/-- The bordisms with a domain wall whose two sides have exact collars and whose wall is supported
on the even positions. -/
def collaredWallSub : Sub (wallDiagram n d) :=
  Sub.inter
    (Sub.preimage (Functor.uncurry.map (PBordFrWallGamma.plusPart n d))
      (Sub.inter (collaredSub n d) (supportedSub n d)))
    (Sub.preimage (Functor.uncurry.map (minusPart n d))
      (Sub.inter (collaredSub n d) (supportedSub n d)))

/-- The translated sides are apart: no point of the positive side, moved by `e`, is the mirror
image of one of the negative side, moved by `e'`. -/
def IsSeparated (e e' : ℕ → ℝ) {m l : ℕ} (G : Fin m → Set (FrGraph n d l)) : Prop :=
  ∀ β β', ∀ z ∈ G β, ∀ z' ∈ G β', z'.1.1.2 = z.1.1.2 → 0 ≤ z.1.1.1 0 → z'.1.1.1 0 ≤ 0 →
    z.1.1.1 + e ≠ reflSeq z'.1.1.1 + e'

/-- The bordisms whose translated sides are apart. -/
def separatedSub (e e' : ℕ → ℝ) : Sub (wallDiagram n d) :=
  Sub.ofMem (fun {_ _} p => IsSeparated n d e e' p.1.1.2)
    (fun f p h β β' z hz z' hz' hq h0 h0' => h β β' (GraphInf.map f.unop.toOrderHom z) hz
      (GraphInf.map f.unop.toOrderHom z') hz'
      (congrArg (fun q : (Fin d → ℝ) × ExtSimplex _ =>
        (q.1, ExtSimplex.map f.unop.toOrderHom q.2)) hq) h0 h0')
    fun a _ p h β β' z hz z' hz' => by
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hz.1
      obtain ⟨γ', hγ'⟩ := Set.mem_iUnion.1 hz'.1
      exact h γ γ' z (Set.mem_iUnion.1 hγ).2 z' (Set.mem_iUnion.1 hγ').2

/-- **The model**: collared sides, supported wall, translated sides apart. -/
def modelSub (e e' : ℕ → ℝ) : Sub (wallDiagram n d) :=
  Sub.inter (collaredWallSub n d) (separatedSub n d e e')

end CobordismSingularities.Walls
