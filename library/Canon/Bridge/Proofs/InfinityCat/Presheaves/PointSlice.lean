import Canon.InfinityFoundations.MappingSpace.Proofs.FatFibres
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# The slice under an object as a family of arrows

A map into the fat slice `C^{s/}` under an object `s` is a family of arrows starting at `s`, its
projection being the targets.  A map `q : X ⟶ D` sends such families to such families, and if `q`
is a left fibration every family in `D` lifts, relative to a lift on a simplicial subset, to one
starting at a given object over the source.

## Main results

* `InfinityCat.altSlice.exists_family_eq`, `InfinityCat.altSlice.family_injective`: maps into the
  slice are the families.
* `InfinityCat.altSlice.exists_lift_family`: lifting of families along a left fibration.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace InfinityCat

variable {C D Z Z' : SSet.{u}}

/-- The family of arrows that a map into the simplicial set of arrows is. -/
def arrowsFamily (a : Z ⟶ (ihom Δ[1]).obj C) : Z ⊗ Δ[1] ⟶ C :=
  lift (snd Z Δ[1]) (fst Z Δ[1]) ≫ uncurry a

/-- Restriction of a family. -/
theorem whiskerRight_arrowsFamily (i : Z' ⟶ Z) (a : Z ⟶ (ihom Δ[1]).obj C) :
    i ▷ Δ[1] ≫ arrowsFamily a = arrowsFamily (i ≫ a) := by
  rw [arrowsFamily, arrowsFamily, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Image of a family. -/
theorem arrowsFamily_comp (a : Z ⟶ (ihom Δ[1]).obj C) (F : C ⟶ D) :
    arrowsFamily a ≫ F = arrowsFamily (a ≫ (ihom Δ[1]).map F) := by
  rw [arrowsFamily, arrowsFamily, uncurry_natural_right, Category.assoc]

/-- A family determines the map into the arrows. -/
theorem arrowsFamily_injective {a b : Z ⟶ (ihom Δ[1]).obj C}
    (h : arrowsFamily a = arrowsFamily b) : a = b :=
  uncurry_injective (SSet.eq_of_lift_snd_fst_comp_eq h)

/-- The family of a curried map. -/
theorem arrowsFamily_curry (k : Δ[1] ⊗ Z ⟶ C) :
    arrowsFamily (curry k) = lift (snd Z Δ[1]) (fst Z Δ[1]) ≫ k := by
  rw [arrowsFamily, uncurry_curry]

/-- The first ends of a family. -/
theorem ι₀_arrowsFamily (a : Z ⟶ (ihom Δ[1]).obj C) :
    SSet.ι₀ ≫ arrowsFamily a =
      a ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C := by
  rw [arrowsFamily, uncurry_eq]
  simp only [← Category.assoc]
  congr 1

/-- The last ends of a family. -/
theorem ι₁_arrowsFamily (a : Z ⟶ (ihom Δ[1]).obj C) :
    SSet.ι₁ ≫ arrowsFamily a =
      a ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C := by
  rw [arrowsFamily, uncurry_eq]
  simp only [← Category.assoc]
  congr 1

namespace altSlice

variable {s : C _⦋0⦌}

/-- The tautological family of arrows on the slice under an object. -/
def eval (s : C _⦋0⦌) : altSlice (SSet.const s : Δ[0] ⟶ C) ⊗ Δ[1] ⟶ C :=
  arrowsFamily (InfinityFoundations.fatSliceUnderArrow _)

/-- It starts at the object. -/
theorem ι₀_eval : SSet.ι₀ ≫ eval s = SSet.const s := by
  have h := congrArg (· ≫ fst C C) (InfinityFoundations.fatSliceUnderArrow_ends s)
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst] at h
  exact (ι₀_arrowsFamily _).trans h

/-- It ends at the projection. -/
theorem ι₁_eval : SSet.ι₁ ≫ eval s = forget _ := by
  have h := congrArg (· ≫ snd C C) (InfinityFoundations.fatSliceUnderArrow_ends s)
  simp only [Category.assoc, CartesianMonoidalCategory.lift_snd] at h
  exact (ι₁_arrowsFamily _).trans h

/-- The family of a map into the slice. -/
def family (f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)) : Z ⊗ Δ[1] ⟶ C :=
  f ▷ Δ[1] ≫ eval s

/-- Restriction of the family of a map. -/
theorem family_comp (i : Z' ⟶ Z) (f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)) :
    family (i ≫ f) = i ▷ Δ[1] ≫ family f := by
  rw [family, family, comp_whiskerRight, Category.assoc]

/-- The family as that of the arrows. -/
theorem family_eq (f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)) :
    family f = arrowsFamily (f ≫ InfinityFoundations.fatSliceUnderArrow _) :=
  whiskerRight_arrowsFamily _ _

/-- A family starts at the object. -/
@[reassoc]
theorem ι₀_family (f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)) :
    SSet.ι₀ ≫ family f = SSet.const s := by
  rw [family, SSet.ι₀_comp_assoc, ι₀_eval, SSet.comp_const]

/-- A family ends at the projection. -/
@[reassoc]
theorem ι₁_family (f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)) :
    SSet.ι₁ ≫ family f = f ≫ forget _ := by
  rw [family, SSet.ι₁_comp_assoc, ι₁_eval]

/-- A map into the slice is determined by its family. -/
theorem family_injective {f g : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)}
    (h : family f = family g) : f = g := by
  refine InfinityFoundations.altSlice_hom_ext ?_ ?_
  · exact arrowsFamily_injective ((family_eq f).symm.trans (h.trans (family_eq g)))
  · rw [← ι₁_family, h, ι₁_family]

/-- Every family starting at the object is that of a map into the slice. -/
theorem exists_family_eq (h : Z ⊗ Δ[1] ⟶ C) (h₀ : SSet.ι₀ ≫ h = SSet.const s) :
    ∃ f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C), family f = h := by
  let G : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ C := snd Δ[0] Z ▷ Δ[1] ≫ h
  let f := altSlice.lift (p := (SSet.const s : Δ[0] ⟶ C)) G (SSet.ι₁ ≫ h)
    (by simp only [G]; rw [SSet.ι₀_comp_assoc, h₀, SSet.comp_const, SSet.comp_const])
    (by simp only [G]; rw [SSet.ι₁_comp_assoc])
  refine ⟨f, ?_⟩
  rw [family_eq, InfinityFoundations.lift_fatSliceUnderArrow, arrowsFamily_curry]
  simp only [G, ← Category.assoc]
  refine (congrArg (· ≫ h) ?_).trans (Category.id_comp h)
  exact CartesianMonoidalCategory.hom_ext _ _
    (by simp [InfinityFoundations.prismUnderMap]) (by simp [InfinityFoundations.prismUnderMap])

/-- Along a left fibration `q`, a family of arrows of `D` starting at `q x` lifts to one starting
at `x`, relative to a lift on a simplicial subset. -/
theorem exists_lift_family {X : SSet.{u}} {q : X ⟶ D} (hq : SSet.leftFibrations q) {x : X _⦋0⦌}
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (a : A ⟶ altSlice (SSet.const x : Δ[0] ⟶ X))
    (h : B ⊗ Δ[1] ⟶ D) (h₀ : SSet.ι₀ ≫ h = SSet.const (q.app _ x))
    (ha : family a ≫ q = i ▷ Δ[1] ≫ h) :
    ∃ b : B ⟶ altSlice (SSet.const x : Δ[0] ⟶ X), i ≫ b = a ∧ family b ≫ q = h := by
  let jΛ : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ Δ[1] := Λ[1, (0 : Fin 2)].ι
  let v₀ : (Λ[1, (0 : Fin 2)] : SSet.{u}) _⦋0⦌ := ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
    rw [SSet.mem_horn_iff]
    intro hu
    rcases (hu ▸ Set.mem_univ (1 : Fin 2) : (1 : Fin 2) ∈ _ ∪ ({0} : Set (Fin 2))) with ⟨l, hl⟩ | h'
    · exact absurd hl (by fin_cases l; decide)
    · exact absurd h' (by decide)⟩
  have hzero : jΛ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    ext d ⟨t, ht⟩
    refine SSet.stdSimplex.ext _ _ fun l ↦ ?_
    change SSet.stdSimplex.asOrderHom t l = 0
    by_contra hl
    refine (SSet.mem_horn_iff _ t).1 ht (Set.eq_univ_of_forall fun z ↦ ?_)
    by_cases hz : z = 0
    · exact Or.inr hz
    · exact Or.inl ⟨l, by omega⟩
  have e (W : SSet.{u}) : W ◁ jΛ = fst W _ ≫ SSet.ι₀ := by
    rw [hzero]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]
  obtain ⟨L, hLq, hLa, hLv⟩ := hq.exists_lift_unionProd i 0 h (family a)
    (SSet.const x) ha
    (by rw [SSet.const_comp, e, Category.assoc, h₀, SSet.comp_const])
    (by rw [SSet.comp_const, e, Category.assoc, ι₀_family, SSet.comp_const])
  have hL₀ : SSet.ι₀ ≫ L = SSet.const x := by
    have := congrArg (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const v₀) ≫ ·) hLv
    rw [e, SSet.comp_const, ← Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp] at this
    exact this
  obtain ⟨b, rfl⟩ := exists_family_eq L hL₀
  exact ⟨b, family_injective ((family_comp i b).trans hLa), hLq⟩

end altSlice

end InfinityCat
