import Canon.Lemmas.DerivedGeometry.ArtinStack.FormalCompletion
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelIndependence
import Canon.Lemmas.DerivedGeometry.ArtinStack.SequenceGerms

/-!
# The germs of sequences form no Artin stack

Let `c` be an element of the ground ring `k`.  The sequences of the powers of `c` and of `0` have
one germ over an algebra exactly when `c` is nilpotent in it.  So a base change of the diagonal of
the stack of germs of sequences is the completion of `Spec k` along `c = 0`, which is in general no
Artin stack.

## Main results

* `DerivedGeometry.exists_isEquivalence_diagonalFibre_sequenceGerms`: the base change.
* `DerivedGeometry.Prestack.not_isHigherArtinStack_sequenceGerms`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Filter MonoidalCategory
  CartesianMonoidalCategory
open DerivedGeometry.FurtherTheory FurtherNotions
open scoped nonZeroDivisors

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {b c : k}

/-- The germ of the powers of an element of the ground ring. -/
def powerGerm (b : k) (A : (animatedAlgebras k) _⦋0⦌) :
    (elementsPrestack (sequenceGerms k)).points _⦋0⦌ :=
  elementsOverVertex (animatedAlgebras.piZero k) (sequenceGerms k) A
    (sequenceGerm fun n ↦ algebraMap k _ (b ^ n))

theorem proj_powerGerm (b : k) (A : (animatedAlgebras k) _⦋0⦌) :
    (elementsPrestack (sequenceGerms k)).proj.app _ (powerGerm b A) = A :=
  hom_elementsOverVertex _ _ _ _

/-- Maps of algebras keep the powers. -/
theorem eq_powerGerm_of_edge {A : (animatedAlgebras k) _⦋0⦌}
    {v : (elementsPrestack (sequenceGerms k)).points _⦋0⦌} (e : SSet.Edge (powerGerm b A) v) :
    v = powerGerm b ((elementsPrestack (sequenceGerms k)).proj.app _ v) := by
  have h := map_eq_of_elementsOver_edge (animatedAlgebras.piZero k) (sequenceGerms k)
    ((e.map (elementsPrestack (sequenceGerms k)).proj).ofEq (proj_powerGerm b A) rfl) e.edge rfl
    ((vertexOf_zero_one _).trans e.src_eq)
    (((vertexOf_edge_one _).trans e.tgt_eq).trans (eq_elementsOverVertex v))
  exact (eq_elementsOverVertex v).trans (congrArg _ (h.symm.trans
    (sequenceGerm_eq_iff.2 (.of_forall fun n ↦ AlgHom.commutes _ _))))

/-- The powers of `b` have the germ of those of `0` where `b` is nilpotent. -/
theorem powerGerm_eq_iff {A : (animatedAlgebras k) _⦋0⦌} : powerGerm b A = powerGerm 0 A ↔
    IsNilpotent (algebraMap k (pointRing (animatedAlgebras.piZero k) (𝟙 _) A) b) := by
  refine (elementsOverVertex_injective _ _ A).eq_iff.trans (sequenceGerm_eq_iff.trans
    ⟨fun h ↦ ?_, fun ⟨N, h⟩ ↦ ?_⟩)
  · obtain ⟨n, hn, h0⟩ := (h.and (eventually_ge_atTop 1)).exists
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact hn.trans ((congrArg _ (zero_pow (Nat.one_le_iff_ne_zero.1 h0))).trans (map_zero _))
  · filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    rw [zero_pow (by omega), map_zero, map_pow]
    exact pow_eq_zero_of_le (by omega) h

/-- **The pairs of points that agree** over the germs of the powers of `c` and of `0` form the
completion along `c = 0`. -/
theorem exists_isEquivalence_diagonalFibre_sequenceGerms (c : k) :
    ∃ (z : (fibreProduct (elementsPrestack (sequenceGerms k)).proj
        (elementsPrestack (sequenceGerms k)).proj : SSet.{u + 1}) _⦋0⦌)
      (Φ : diagonalFibre (elementsPrestack (sequenceGerms k)).obj z ⟶ (nilpotentLocus c).obj),
        InfinityCat.IsEquivalence Φ.left := by
  have := animatedAlgebras.quasicategory k
  let Y := elementsPrestack (sequenceGerms k)
  have hd : IsDiscreteLeftFibration Y.proj := isDiscreteLeftFibration_nerveElements _ _
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : (animatedAlgebras k) _⦋0⦌, IsStronglyInitial A₀ :=
    ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩
  let W : SSet.{u + 1} := (fibreProduct Y.proj Y.proj : SSet.{u + 1})
  let z : W _⦋0⦌ := ⟨(powerGerm c A₀, powerGerm 0 A₀),
    (proj_powerGerm c A₀).trans (proj_powerGerm 0 A₀).symm⟩
  let q : W ⟶ animatedAlgebras k := ((fibreProduct Y.proj Y.proj).ι ≫ fst _ _) ≫ Y.proj
  have hq : leftFibrations q := leftFibrations_fibreProduct_self Y.property
  let t := altSlice.forget (SSet.const z : Δ[0] ⟶ W)
  have ht : trivialFibrations (t ≫ q) := by
    have hz : SSet.const z ≫ q = (SSet.const A₀ : Δ[0] ⟶ animatedAlgebras k) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (proj_powerGerm c A₀))
    rw [← altSlice.postcomp_forget q hz]
    exact trivialFibrations_comp (altSlice.trivialFibrations_postcomp_vertex hq z hz)
      (HomInitial.trivialFibrations_forget hA₀.isHomInitial)
  let D : SSet.{u + 1} := (pointFibreProduct (diagonal Y.proj) z : SSet.{u + 1})
  let sq : IsPullback _ _ (diagonal Y.proj) t := isPullback_fibreProduct (diagonal Y.proj) t
  -- the two germs over a point of the affine of `z`
  have h₁ (x : (altSlice (SSet.const z : Δ[0] ⟶ W)) _⦋0⦌) :
      (t.app _ x).1.1 = powerGerm c (q.app _ (t.app _ x)) :=
    eq_powerGerm_of_edge ((slicePointEdge x).map ((fibreProduct Y.proj Y.proj).ι ≫ fst _ _))
  have h₂ (x : (altSlice (SSet.const z : Δ[0] ⟶ W)) _⦋0⦌) :
      (t.app _ x).1.2 = powerGerm 0 (q.app _ (t.app _ x)) :=
    (eq_powerGerm_of_edge ((slicePointEdge x).map ((fibreProduct Y.proj Y.proj).ι ≫ snd _ _))).trans
      (congrArg (powerGerm 0) (t.app _ x).2.symm)
  have hD (v : D _⦋0⦌) : IsNilpotent (algebraMap k (pointRing (animatedAlgebras.piZero k) (𝟙 _)
      (Y.proj.app _ v.1.1)) c) := by
    have h : (diagonal Y.proj).app _ v.1.1 = t.app _ v.1.2 := v.2
    have h' : Y.proj.app _ v.1.1 = q.app _ (t.app _ v.1.2) := congrArg (q.app _) h
    rw [h', ← powerGerm_eq_iff, ← h₁, ← h₂, ← h]
    rfl
  let Φ : D ⟶ (nilpotentLocus c).obj.left :=
    SSet.Subcomplex.lift (((pointFibreProduct (diagonal Y.proj) z).ι ≫ fst _ _) ≫ Y.proj)
      (range_le_fullSubcomplex _ hD)
  have hΦ : Φ ≫ (nilpotentLocus c).obj.hom =
      ((pointFibreProduct (diagonal Y.proj) z).ι ≫ fst _ _) ≫ Y.proj :=
    SSet.Subcomplex.lift_ι _ _
  have hΦ' : ((pointFibreProduct (diagonal Y.proj) z).ι ≫ snd _ _) ≫ t ≫ q =
      Φ ≫ (nilpotentLocus c).obj.hom := (sq.w_assoc q).symm.trans hΦ.symm
  have := quasicategory_of_leftFibrations (nilpotentLocus c).property
  have : Quasicategory D :=
    quasicategory_of_leftFibrations (leftFibrations_diagonalFibre Y.property z)
  refine ⟨z, Over.homMk Φ hΦ, isEquivalence_of_trivialFibration Φ fun n ↦ ⟨fun {f g} sq' ↦ ?_⟩⟩
  have hf : (f ≫ (pointFibreProduct (diagonal Y.proj) z).ι ≫ snd _ _) ≫ t ≫ q =
      ∂Δ[n].ι ≫ g ≫ (nilpotentLocus c).obj.hom :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hΦ').trans (sq'.w_assoc _))
  obtain ⟨⟨l, hl, hl'⟩⟩ := (ht _ (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift ⟨hf⟩
  let l₁ : Δ[n] ⟶ Y.points := l ≫ t ≫ (fibreProduct Y.proj Y.proj).ι ≫ fst _ _
  have hl₁ : l₁ ≫ diagonal Y.proj = l ≫ t := by
    refine (cancel_mono (fibreProduct Y.proj Y.proj).ι).1
      (CartesianMonoidalCategory.hom_ext _ _ rfl (hd.hom_ext ?_ fun v ↦ ?_))
    · exact congrArg (fun φ ↦ (l ≫ t) ≫ φ) (isPullback_fibreProduct Y.proj Y.proj).w
    · have hv : q.app _ (t.app _ (l.app _ v)) = (nilpotentLocus c).obj.hom.app _ (g.app _ v) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hl' (op ⦋0⦌)) v
      refine (h₁ (l.app _ v)).trans (Eq.trans ?_ (h₂ (l.app _ v)).symm)
      rw [hv, powerGerm_eq_iff]
      exact (vertex_mem_fullSubcomplex_iff _).1 (g.app _ v).2
  have hL : sq.lift l₁ l hl₁ ≫ _ = l := sq.lift_snd _ _ _
  refine ⟨⟨sq.lift l₁ l hl₁, sq.hom_ext ?_ ?_, ?_⟩⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_fst _ _ _)).trans ?_)
    refine (congrArg (· ≫ t ≫ (fibreProduct Y.proj Y.proj).ι ≫ fst _ _) hl).trans ?_
    exact congrArg (f ≫ · ≫ (fibreProduct Y.proj Y.proj).ι ≫ fst _ _) sq.w.symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hL).trans hl)
  · refine (cancel_mono (InfinityCat.fullSubcomplex (animatedAlgebras k) _).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΦ'.symm).trans ?_))
    exact (congrArg (· ≫ t ≫ q) hL).trans hl'

/-- **The germs of sequences form no Artin stack** if `k` has a non-zero-divisor that is no unit. -/
theorem Prestack.not_isHigherArtinStack_sequenceGerms (hc : c ∈ k⁰) (hu : ¬IsUnit c) :
    ¬IsHigherArtinStack (elementsPrestack (sequenceGerms k)) := fun ⟨_, n, hn⟩ ↦ by
  let Y := elementsPrestack (sequenceGerms k)
  obtain ⟨z, Φ, hΦ⟩ := exists_isEquivalence_diagonalFibre_sequenceGerms c
  have h := isArtinOfLevel_of_isEquivalence n (leftFibrations_diagonalFibre Y.property z)
    (nilpotentLocus c).property Φ hΦ ((hn.succ n Y.property).1 z)
  exact Prestack.not_isArtinStack_nilpotentLocus hc hu (Prestack.isArtinStack_iff.2
    ⟨⟨isDerivedStack_nilpotentLocus c, n, h⟩, hasAffineDiagonal_nilpotentLocus c⟩)

end DerivedGeometry
