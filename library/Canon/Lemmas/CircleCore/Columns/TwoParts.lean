/-
Walled cells over a finite set that is divided into two parts.
-/
import Canon.Lemmas.CircleCore.Columns.Fillers
import Canon.Lemmas.CircleCore.Fillers.Partitions
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Walled cells over two parts of a set

The members of a finite pointed set are numbered by those of two others.  So cells over the set are
pairs of cells over the two parts, and walled cells can be chosen with given parts and with given
faces in the second direction.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsDivision e φ φ'`: the morphisms that keep the members of either part.
* `AdditionalLemmas.CircleCore.isDivision_two`, `AdditionalLemmas.CircleCore.isDivision_three`: the first of
  two or three members, and the other ones.
* `AdditionalLemmas.CircleCore.IsDivision.isWeakEquivalence`: cells over a set are pairs of cells.
* `AdditionalLemmas.CircleCore.IsDivision.exists_walled`: walled cells with given parts and faces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {m m₁ m₂ : ℕ} {e : Fin m₁ ⊕ Fin m₂ ≃ Fin m} {φ : @Quiver.Hom SegalGamma _ m m₁}
  {φ' : @Quiver.Hom SegalGamma _ m m₂}

/-- The members of a finite pointed set are divided into two parts by the numbering `e`: the first
morphism keeps the members of the first part and forgets the others, the second one keeps the
others. -/
structure IsDivision (e : Fin m₁ ⊕ Fin m₂ ≃ Fin m) (φ : @Quiver.Hom SegalGamma _ m m₁)
    (φ' : @Quiver.Hom SegalGamma _ m m₂) : Prop where
  fst l : φ.hom.toFun (e l).succ = Sum.elim Fin.succ (fun _ => 0) l
  snd l : φ'.hom.toFun (e l).succ = Sum.elim (fun _ => 0) Fin.succ l

/-- The first of two members and the second one. -/
theorem isDivision_two : IsDivision (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
    (SegalGamma.ofFun ![1, 0]) (SegalGamma.ofFun ![0, 1]) :=
  ⟨by decide, by decide⟩

/-- The first of three members and the other two. -/
theorem isDivision_three : IsDivision (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3)
    (SegalGamma.ofFun ![1, 0, 0]) (SegalGamma.ofFun ![0, 1, 2]) :=
  ⟨by decide, by decide⟩

/-- Two morphisms from a finite pointed set, as a family. -/
def twoParts (φ : @Quiver.Hom SegalGamma _ m m₁) (φ' : @Quiver.Hom SegalGamma _ m m₂) :
    ∀ j : Bool, @Quiver.Hom SegalGamma _ m (bif j then m₂ else m₁ : ℕ)
  | false => φ
  | true => φ'

namespace IsDivision

variable {n : ℕ} (h : IsDivision e φ φ')
include h

/-- The members of a part are members of the whole set. -/
theorem surjective : ∀ j, Function.Surjective (twoParts φ φ' j).hom.toFun
  | false => Fin.cases ⟨0, φ.hom.map_point⟩ fun i => ⟨_, h.fst (.inl i)⟩
  | true => Fin.cases ⟨0, φ'.hom.map_point⟩ fun i => ⟨_, h.snd (.inr i)⟩

/-- No member belongs to both parts. -/
theorem disjoint (x : Fin (m + 1)) : φ.hom.toFun x = 0 ∨ φ'.hom.toFun x = 0 := by
  induction x using Fin.cases with
  | zero => exact .inl φ.hom.map_point
  | succ i =>
    obtain ⟨l | l, rfl⟩ := e.surjective i
    · exact .inr (h.snd (.inl l))
    · exact .inl (h.fst (.inr l))

/-- **Cells over a set are pairs of cells over its parts.** -/
theorem isWeakEquivalence {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R) (K) :
    IsWeakEquivalence (Limits.Pi.lift fun j => (R.map (twoParts φ φ' j)).app K) := by
  refine isWeakEquivalence_partition hR hR' (twoParts φ φ') (s := fun
    | false => fun i => e (.inl i)
    | true => fun i => e (.inr i)) ⟨?_, fun i => ?_⟩ (fun j i => SegalGamma.hom_ext fun x => ?_) K
  · rintro ⟨_ | _, i⟩ ⟨_ | _, i'⟩ hi <;> have hi := e.injective hi <;> simp_all
  · obtain ⟨l | l, rfl⟩ := e.surjective i
    · exact ⟨⟨false, l⟩, rfl⟩
    · exact ⟨⟨true, l⟩, rfl⟩
  · induction x using Fin.cases with
    | zero =>
      exact (twoParts φ φ' j ≫ SegalGamma.segalMorphism _ i).hom.map_point.trans
        (SegalGamma.segalMorphism m _).hom.map_point.symm
    | succ x =>
      obtain ⟨l, rfl⟩ := e.surjective x
      rw [SegalGamma.comp_toFun]
      obtain _ | _ := j
      · exact (congrArg _ (h.fst l)).trans (if_congr (by
          obtain l | l := l <;> simp [Fin.val_inj]) rfl rfl)
      · exact (congrArg _ (h.snd l)).trans (if_congr (by
          obtain l | l := l <;> simp [Fin.val_inj]) rfl rfl)

/-- **Walled cells with two given parts** and given faces in the second direction. -/
theorem exists_walled {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {x : (R.obj (1 : ℕ)).Obj} {Y Y' : NUpleSimplicialSpace.{u} n} {a : SimplexCategory}
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)
    (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (i : Y' ⟶ Y) [Mono i]
    {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {b : SimplexCategoryᵒᵖ} {κ : Type} [LinearOrder κ]
    {d : κ → SimplexCategoryᵒᵖ} {w : ∀ l, b ⟶ d l} (hw : ∀ l, Epi (w l))
    {u : Y' ⟶ (grids R).obj (m, op a, b)} (hu : IsWalled x ξ u)
    {y : Y ⟶ (grids R).obj (m₁, op a, b)} (hy : IsWalled x (ξ ≫ φ) y)
    {y' : Y ⟶ (grids R).obj (m₂, op a, b)} (hy' : IsWalled x (ξ ≫ φ') y')
    {z : ∀ l, Y ⟶ (grids R).obj (m, op a, d l)} (hz : ∀ l, IsWalled x ξ (z l))
    (yz : ∀ l, y ≫ stepMap (𝟙 _) (w l) = z l ≫ stepMap φ (𝟙 _))
    (yz' : ∀ l, y' ≫ stepMap (𝟙 _) (w l) = z l ≫ stepMap φ' (𝟙 _))
    (zz : ∀ l l', l < l' → ∀ {c} (t : d l ⟶ c) (t' : d l' ⟶ c), w l ≫ t = w l' ≫ t' →
      z l ≫ stepMap (𝟙 _) t = z l' ≫ stepMap (𝟙 _) t')
    (iy : i ≫ y = u ≫ stepMap φ (𝟙 _)) (iy' : i ≫ y' = u ≫ stepMap φ' (𝟙 _))
    (iz : ∀ l, i ≫ z l = u ≫ stepMap (𝟙 _) (w l)) :
    ∃ T : Y ⟶ (grids R).obj (m, op a, b), i ≫ T = u ∧ IsWalled x ξ T ∧
      T ≫ stepMap φ (𝟙 _) = y ∧ T ≫ stepMap φ' (𝟙 _) = y' ∧
        ∀ l, T ≫ stepMap (𝟙 _) (w l) = z l := by
  obtain ⟨T, h₁, h₂, h₃, h₄⟩ := exists_walled_parts (φ := twoParts φ φ')
    (y := fun | false => y | true => y') hR i hR₀ h.surjective
    (fun
      | false, false, _, hj => (hj rfl).elim
      | false, true, x, _ => h.disjoint x
      | true, false, x, _ => (h.disjoint x).symm
      | true, true, _, hj => (hj rfl).elim)
    (h.isWeakEquivalence hR hR') hu (fun | false => hy | true => hy') hz
    (fun | false => yz | true => yz')
    (fun {l l'} => (lt_trichotomy l l').elim (fun hl => zz l l' hl) fun hl => hl.elim
      (fun hl => by
        subst hl
        exact fun t t' ht => congrArg (z l ≫ stepMap _ ·) ((cancel_epi (w l)).1 ht))
      fun hl t t' ht => (zz l' l hl t' t ht.symm).symm)
    (fun | false => iy | true => iy') iz
  exact ⟨T, h₁, h₂, h₃ false, h₃ true, h₄⟩

end IsDivision

end AdditionalLemmas.CircleCore

end
