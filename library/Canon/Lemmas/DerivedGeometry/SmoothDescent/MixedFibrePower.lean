import Canon.Lemmas.DerivedGeometry.SmoothDescent.SequentialSections
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Canon.Lemmas.SatakeTheory.CrystalMaps.FamilyPoints

/-!
# Fibre powers of a base change

Let `U` be the fibre product of `K` and `P` over `L`, where `L` is a discrete left fibration over
`S`, and let `A` be equivalent to `U`.  If the simplices of `E` are the families of one simplex of
`A` and `m` simplices of `P` over one simplex of `S`, the fibre power of `m + 1` copies of `U` over
`K` is equivalent to the full part of `E` on the vertices whose members have one image in `L`.

## Main results

* `DerivedGeometry.isPullback_mixed`: the comparison with the fibre power is a base change;
* `DerivedGeometry.hasContractibleSections_of_mixed`: sections of left fibrations over fibre powers.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open InfinityCat hiding const_app_vertex

noncomputable section

namespace DerivedGeometry

variable {K L S P A E U : SSet.{u}} {π : K ⟶ L} {φ : P ⟶ L} {q : L ⟶ S} {f : U ⟶ K} {s : U ⟶ P}
  {t : A ⟶ U} {m : SimplexCategory} {r₀ : E ⟶ A} {r : Fin m.len → (E ⟶ P)}

variable (s φ t r₀ r) in
/-- The vertices whose members have one image. -/
def mixedImage : Set (E _⦋0⦌) :=
  {w | ∀ i, φ.app _ ((r i).app _ w) = (r₀ ≫ t ≫ s ≫ φ).app _ w}

variable (s φ t r₀ r) in
/-- The part of `E` on the vertices whose members have one image. -/
abbrev mixedPart : E.Subcomplex := InfinityCat.fullSubcomplex E (mixedImage φ s t r₀ r)

variable (hq : IsDiscreteLeftFibration q) (sq : IsPullback f s π φ)
  (hr : ∀ i, r i ≫ φ ≫ q = r₀ ≫ t ≫ s ≫ φ ≫ q)

include hq hr in
/-- There all members have one image. -/
theorem mixedPart_comp (i : Fin m.len) :
    (mixedPart φ s t r₀ r).ι ≫ r i ≫ φ = (mixedPart φ s t r₀ r).ι ≫ r₀ ≫ t ≫ s ≫ φ :=
  hq.hom_ext (by simp only [Category.assoc, hr i]) fun v => by
    have h := v.2 (𝟙 _) i
    rw [op_id, Functor.map_id_apply] at h
    exact h

/-- The members of a tuple. -/
def mixedMember (i : Fin (m.len + 1)) : (mixedPart φ s t r₀ r : SSet.{u}) ⟶ U :=
  Fin.cases ((mixedPart φ s t r₀ r).ι ≫ r₀ ≫ t)
    (fun i => sq.lift ((mixedPart φ s t r₀ r).ι ≫ r₀ ≫ t ≫ f) ((mixedPart φ s t r₀ r).ι ≫ r i) (by
      simp only [Category.assoc, sq.w, mixedPart_comp hq hr i])) i

/-- The members of a tuple have one image in `K`. -/
theorem mixedMember_comp (i : Fin (m.len + 1)) :
    mixedMember hq sq hr i ≫ f = (mixedPart φ s t r₀ r).ι ≫ r₀ ≫ t ≫ f := by
  cases i using Fin.cases with
  | zero => simp [mixedMember]
  | succ i => exact sq.lift_fst _ _ _

variable (f) in
/-- A member of a tuple. -/
def tupleMember (i : Fin (m.len + 1)) : fibrePowerObj f m ⟶ U where
  app _ := ↾fun p => p.1.2 i
  naturality _ _ _ := rfl

variable (hu : ∀ (n : SimplexCategoryᵒᵖ) (a : A.obj n) (x : Fin m.len → P.obj n),
  (∀ i, (φ ≫ q).app n (x i) = (t ≫ s ≫ φ ≫ q).app n a) →
    ∃! z : E.obj n, r₀.app n z = a ∧ ∀ i, (r i).app n z = x i)

include hu in
/-- **The part of `E` is the fibre power** up to replacing one copy of `U` by `A`. -/
theorem isPullback_mixed :
    IsPullback ((mixedPart φ s t r₀ r).ι ≫ r₀)
      (SatakeTheory.tupleMap _ _ (mixedMember_comp hq sq hr)) t (tupleMember f 0) := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  have hsq := (Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj n))
  have hi : ∀ (z : (mixedPart φ s t r₀ r : SSet.{u}).obj n) (i : Fin m.len),
      s.app n ((mixedMember hq sq hr i.succ).app n z) = (r i).app n z.1 := fun z i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd _ _ _ :
      mixedMember hq sq hr i.succ ≫ s = _) n) z
  have hr' : ∀ (z : E.obj n) (i : Fin m.len),
      (φ ≫ q).app n ((r i).app n z) = (t ≫ s ≫ φ ≫ q).app n (r₀.app n z) := fun z i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (hr i) n) z
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro z z' ⟨h₁, h₂⟩
    refine Subtype.ext ((hu n (r₀.app n z'.1) (fun i => (r i).app n z'.1) (hr' z'.1)).unique
      ⟨h₁, fun i => ?_⟩ ⟨rfl, fun i => rfl⟩)
    rw [← hi z, ← hi z']
    exact congrArg (fun p => s.app n (p.1.2 i.succ)) h₂
  · rintro a ⟨⟨b, u⟩, hb⟩ (ha : t.app n a = u 0)
    have hπ : ∀ i, φ.app n (s.app n (u i)) = π.app n b := fun i =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) (u i)).symm.trans
        (congrArg (π.app n) (hb i))
    obtain ⟨z, ⟨hz₀, hz⟩, -⟩ := hu n a (fun i => s.app n (u i.succ)) fun i => by
      refine (congrArg (q.app n) (hπ i.succ)).trans (Eq.trans ?_ (congrArg (fun y =>
        q.app n (φ.app n (s.app n y))) ha).symm)
      exact congrArg (q.app n) (hπ 0).symm
    have hzD : z ∈ (mixedPart φ s t r₀ r).obj n := fun v i => by
      have h₁ : (r i).app _ (E.map v.op z) = P.map v.op (s.app n (u i.succ)) := by
        rw [NatTrans.naturality_apply, hz]
      have h₂ : r₀.app _ (E.map v.op z) = A.map v.op a := by
        rw [NatTrans.naturality_apply, hz₀]
      refine (congrArg (φ.app _) h₁).trans (Eq.trans ?_ (congrArg ((t ≫ s ≫ φ).app _) h₂).symm)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hπ]
      refine congrArg (L.map v.op) (((hπ 0).symm.trans ?_))
      exact congrArg (fun y => φ.app n (s.app n y)) ha.symm
    refine ⟨⟨z, hzD⟩, hz₀, ?_⟩
    have h₀ : f.app n (t.app n (r₀.app n z)) = b := by
      rw [hz₀, ha]
      exact hb 0
    refine Subtype.ext (Prod.ext h₀ (funext fun i => ?_))
    cases i using Fin.cases with
    | zero => exact (congrArg (t.app n) hz₀).trans ha
    | succ i =>
      refine hsq.2.1 _ _ ⟨?_, ?_⟩
      · refine Eq.trans ?_ (h₀.trans (hb i.succ).symm)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (mixedMember_comp hq sq hr i.succ) n) (⟨z, hzD⟩ : (mixedPart φ s t r₀ r : SSet.{u}).obj n)
      · exact (hi ⟨z, hzD⟩ i).trans (hz i)

include hq sq hr hu in
/-- **Sections over the fibre powers.** -/
theorem hasContractibleSections_of_mixed (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t)
    {W : Over K} (hW : SSet.leftFibrations W.hom)
    (h : HasContractibleSections W ((mixedPart φ s t r₀ r).ι ≫ r₀ ≫ t ≫ f)) :
    HasContractibleSections W (fibrePowerObj.image f m) :=
  h.of_isLocalAlong hW (Over.homMk (SatakeTheory.tupleMap _ _ (mixedMember_comp hq sq hr)) rfl :
      Over.mk ((mixedPart φ s t r₀ r).ι ≫ r₀ ≫ t ≫ f) ⟶ Over.mk (fibrePowerObj.image f m))
    (isLocalAlong_of_rlp hW _ (MorphismProperty.of_isPullback (isPullback_mixed hq sq hr hu) ht))

end DerivedGeometry
