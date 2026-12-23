import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ExchangeableBlock
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalTropical

/-!
# Cluster Donaldson–Thomas transformations among all cluster transformations

For Goncharov and Shen a cluster transformation is any composition of mutations and permutations
of the vertices of quivers, and one from a quiver to itself is a Donaldson–Thomas transformation
when its tropicalisation sends every basic positive lamination of the quiver to the negative one.
The library asks this of a run of mutations followed by one relabelling.  Here every composition
is brought to this form, and the two conditions are compared.

## Main definitions

* `Checks.QuiverMove`: the mutations and the permutations of the vertices.
* `Checks.IsDonaldsonThomas`: the condition of the source on a composition of them.

## Main results

* `Checks.exists_isDonaldsonThomas_iff`: a composition satisfies it exactly when the run of
  mutations and the relabelling to which it reduces do.
* `Checks.hasClusterDTTransformation_iff_exists`: so the two notions of existence agree.
* `Checks.isClusterDTSequence_iff_hasTropicalValue`: the condition in terms of the rational map.
-/

namespace Checks

open Cluster GarsideBaxter.DonaldsonThomas

/-- An elementary cluster transformation: the mutation at a vertex or a permutation of the
vertices. -/
inductive QuiverMove (I : Type*)
  /-- The mutation at a vertex. -/
  | mutation (k : I)
  /-- A permutation of the vertices. -/
  | permutation (σ : Equiv.Perm I)

variable {I : Type*} [DecidableEq I]

/-- The matrix of the new quiver.  After the permutation `σ` the basis vector `i` is the old one
with the index `σ⁻¹ i`. -/
def QuiverMove.matrix (ε : Matrix I I ℤ) : QuiverMove I → Matrix I I ℤ
  | mutation k => matrixMutation id ε k
  | permutation σ => Matrix.of fun i j => ε (σ⁻¹ i) (σ⁻¹ j)

/-- The coordinates of a tropical point in the new quiver. -/
def QuiverMove.tropical (ε : Matrix I I ℤ) (x : I → ℤ) : QuiverMove I → I → ℤ
  | mutation k => tropicalXMutation ε k x
  | permutation σ => fun i => x (σ⁻¹ i)

/-- The matrix of the quiver to which a composition of elementary transformations leads. -/
def moveMatrix : Matrix I I ℤ → List (QuiverMove I) → Matrix I I ℤ
  | ε, [] => ε
  | ε, s :: c => moveMatrix (s.matrix ε) c

/-- The tropicalisation of a composition of elementary transformations, the first one first, each
made in the quiver that it is applied to. -/
def moveTropical : Matrix I I ℤ → List (QuiverMove I) → (I → ℤ) → I → ℤ
  | _, [], x => x
  | ε, s :: c, x => moveTropical (s.matrix ε) c (s.tropical ε x)

/-- A composition of mutations and permutations leads from the quiver to itself, and its
tropicalisation sends every basic positive lamination to the basic negative one. -/
def IsDonaldsonThomas (ε : Matrix I I ℤ) (c : List (QuiverMove I)) : Prop :=
  moveMatrix ε c = ε ∧ ∀ l, moveTropical ε c (Pi.single l 1) = -Pi.single l 1

/-- Every composition of mutations and permutations is a run of mutations followed by one
relabelling. -/
theorem exists_moveTropical_eq (c : List (QuiverMove I)) : ∃ (ks : List I) (π : Equiv.Perm I),
    ∀ ε : Matrix I I ℤ, moveMatrix ε c = (ks.foldl (matrixMutation id) ε).submatrix π π ∧
      ∀ x, moveTropical ε c x = tropicalXRun ε ks x ∘ π := by
  induction c with
  | nil => exact ⟨[], 1, fun ε => ⟨rfl, fun x => rfl⟩⟩
  | cons s c ih =>
    obtain ⟨ks, π, h⟩ := ih
    cases s with
    | mutation k => exact ⟨k :: ks, π, fun ε => ⟨(h _).1, fun x => (h _).2 _⟩⟩
    | permutation σ =>
      refine ⟨ks.map ⇑σ⁻¹, π.trans σ⁻¹, fun ε => ⟨(h _).1.trans ?_, fun x => ((h _).2 _).trans ?_⟩⟩
      · exact congrArg (Matrix.submatrix · π π)
          (submatrix_foldl_matrixMutation (σ⁻¹).injective ε ks).symm
      · exact funext fun i => (tropicalXRun_comp (σ⁻¹).injective ε ks x (π i)).symm

/-- The condition of the library as two equations. -/
theorem isClusterDTSequence_iff_eq (ε : Matrix I I ℤ) (ks : List I) (π : Equiv.Perm I) :
    IsClusterDTSequence ε ks π ↔ (ks.foldl (matrixMutation id) ε).submatrix π π = ε ∧
      ∀ l, tropicalXRun ε ks (Pi.single l 1) ∘ π = -Pi.single l 1 :=
  and_congr Matrix.ext_iff (forall_congr' fun _ => funext_iff.symm)

/-- **A composition of mutations and permutations satisfies the condition of the source exactly
when the run of mutations and the relabelling to which it reduces satisfy that of the library.** -/
theorem exists_isDonaldsonThomas_iff (c : List (QuiverMove I)) :
    ∃ (ks : List I) (π : Equiv.Perm I), (∀ (ε : Matrix I I ℤ) x,
        moveTropical ε c x = tropicalXRun ε ks x ∘ π) ∧
      ∀ ε : Matrix I I ℤ, IsDonaldsonThomas ε c ↔ IsClusterDTSequence ε ks π := by
  obtain ⟨ks, π, h⟩ := exists_moveTropical_eq c
  exact ⟨ks, π, fun ε => (h ε).2, fun ε => by
    rw [isClusterDTSequence_iff_eq, IsDonaldsonThomas, (h ε).1]
    simp only [(h ε).2]⟩

/-- Every run of mutations with a relabelling is such a composition. -/
theorem isClusterDTSequence_iff_isDonaldsonThomas (ε : Matrix I I ℤ) (ks : List I)
    (π : Equiv.Perm I) : IsClusterDTSequence ε ks π ↔
      IsDonaldsonThomas ε (ks.map .mutation ++ [.permutation π⁻¹]) := by
  have h : ∀ ε : Matrix I I ℤ, moveMatrix ε (ks.map .mutation ++ [.permutation π⁻¹]) =
      (ks.foldl (matrixMutation id) ε).submatrix π π ∧
        ∀ x, moveTropical ε (ks.map .mutation ++ [.permutation π⁻¹]) x =
          tropicalXRun ε ks x ∘ π := by
    induction ks with
    | nil => exact fun ε => ⟨rfl, fun x => rfl⟩
    | cons k ks ih => exact fun ε => ⟨(ih _).1, fun x => (ih _).2 _⟩
  rw [isClusterDTSequence_iff_eq, IsDonaldsonThomas, (h ε).1]
  simp only [(h ε).2]

/-- **A cluster Poisson variety has a Donaldson–Thomas transformation in the library's sense
exactly when some composition of mutations and permutations is one in that of the source.** -/
theorem hasClusterDTTransformation_iff_exists (ε : Matrix I I ℤ) :
    HasClusterDTTransformation ε ↔ ∃ c, IsDonaldsonThomas ε c :=
  ⟨fun ⟨ks, π, h⟩ => ⟨_, (isClusterDTSequence_iff_isDonaldsonThomas ε ks π).1 h⟩, fun ⟨c, h⟩ =>
    let ⟨ks, π, _, hc⟩ := exists_isDonaldsonThomas_iff c
    ⟨ks, π, (hc ε).1 h⟩⟩

/-- **The condition on the rational map.**  The mutations and the relabelling lead back to the
quiver, and in the new coordinate `i`, a quotient of polynomials with natural coefficients in the
old coordinates, the least exponent of the coordinate `l` is `-1` for `l = i` and `0` otherwise. -/
theorem isClusterDTSequence_iff_hasTropicalValue (ε : Matrix I I ℤ) (ks : List I)
    (π : Equiv.Perm I) : IsClusterDTSequence ε ks π ↔
      (∀ i j, ks.foldl (matrixMutation id) ε (π i) (π j) = ε i j) ∧ ∀ l i,
        HasTropicalValue l
          (xMutationRun ε ks (fun j => algebraMap (MvPolynomial I ℚ)
            (FractionRing (MvPolynomial I ℚ)) (MvPolynomial.X j)) (π i))
          (if i = l then -1 else 0) := by
  refine and_congr_right fun _ => forall_congr' fun l => forall_congr' fun i => ?_
  have h := hasTropicalValue_xMutationRun ks ε (fun j => hasTropicalValue_X l j) (π i)
  have hl : (fun j => if j = l then 1 else 0) = (Pi.single l 1 : I → ℤ) :=
    funext fun j => (Pi.single_apply l 1 j).symm
  have hi : -(Pi.single l (1 : ℤ) : I → ℤ) i = if i = l then -1 else 0 := by
    rw [Pi.single_apply]
    split_ifs <;> rfl
  rw [hl] at h
  rw [hi]
  exact ⟨fun e => e ▸ h, fun h' => h.unique h'⟩

end Checks
