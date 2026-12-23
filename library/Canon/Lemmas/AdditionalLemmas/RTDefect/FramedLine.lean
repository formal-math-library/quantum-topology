/-
Lines framed by a transparent wall.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.ParallelLines
import Canon.Lemmas.FurtherTheory.RTDefect.TransparentLine

/-!
# Lines framed by a transparent wall

A line without walls has no framing and carries objects of trivial twist only.  A line in a
transparent wall of a region, that is in a wall of the unit, is framed by this wall and may carry
any object of the region.

## Main definitions

* `AdditionalLemmas.RTDefect.framedLine P E r X h`: this line with the object `X` of the region `r`.

## Main results

* `AdditionalLemmas.RTDefect.nonempty_iso_framedLine`: its object on a surface with the region `r`.
* `AdditionalLemmas.RTDefect.nonempty_linearEquiv_framedLines`: the morphisms between the products of
  such objects are those of the region.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace AdditionalLemmas.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

attribute [local instance] regionPivotal

/-- The line with the object `X` of the region `r` in the transparent wall of `r`.  The wall leaves
the line at the first end and arrives at the second one. -/
def framedLine (r : ι) (X : C r) (h : IsRibbon (regionProduct E (insideRegions r 2)).twist) :
    LineLabel P E :=
  let w := transparentWall P (mem_insideRegions r 2) (mem_insideRegions r 2)
  have hw : ¬ ∀ i, ![(w, (-1 : ℤˣ)), (w, 1)] ((finRotate 2 ^ 1) i) = ![(w, -1), (w, 1)] i :=
    fun h => absurd (congrArg Prod.snd (h 0)) (show ¬ (1 : ℤˣ) = -1 by decide)
  regionLine h ![(w, -1), (w, 1)] (.ofUnits
    (fun i => by fin_cases i <;> exact isIso_one_transparent P E h _ _ _)
    ((regionFunctor E _ (mem_insideRegions r 2)).obj X)
    (fun p _ _ => if p = 0 then Iso.refl _ else (regionProduct E _).twist.app _)
    (fun _ _ => rfl)
    (fun p q _ _ _ hp hq _ => by
      have hp' : p ≠ 1 := fun e => hw (e ▸ hp)
      have hq' : q ≠ 1 := fun e => hw (e ▸ hq)
      obtain rfl | rfl : p = 0 ∨ q = 0 := by omega
      all_goals simp)
    fun _ _ => rfl)

variable {P E} {r : ι}

/-- On a surface with the region `r` there is the object `X` at this line. -/
theorem nonempty_iso_framedLine (X : C r)
    (h : IsRibbon (regionProduct E (insideRegions r 2)).twist) {R : Finset ι} (hr : r ∈ R)
    (hR : loopRegions (framedLine P E r X h).region ⊆ R) :
    Nonempty ((regionFunctor E R hr).obj X ≅
      StrandLabel.obj (.inl ⟨framedLine P E r X h, hR⟩)) :=
  ⟨((FurtherNotions.RTDefect.regionInclusionIso E hR r (mem_insideRegions r 2)).app X).symm⟩

/-- If such lines are the punctures of a sphere around a point of the region, the morphisms between
the products of their objects are those of the region. -/
theorem nonempty_linearEquiv_framedLines (h : IsRibbon (regionProduct E (insideRegions r 2)).twist)
    (d : SphereDrawing P E) (hd : d.regions = {r}) {n : Bool → ℕ}
    (hn : ∀ b, (d.marks b).length = n b) (X : ∀ b, Fin (n b) → C r)
    (hX : ∀ b (i : Fin (d.marks b).length), d.sphere.label {(d.marks b)[i]} =
      some ⟨1, framedLine P E r (X b (i.cast (hn b))) h⟩) :
    ∃ hr : r ∈ d.regions,
      (∀ b i, Nonempty ((regionFunctor E d.regions hr).obj (X b (i.cast (hn b))) ≅ d.obj b i)) ∧
      Nonempty ((orderedTensor (X false) ⟶ orderedTensor (X true)) ≃ₗ[k]
        (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))) := by
  have hr : r ∈ d.regions := hd ▸ Finset.mem_singleton_self r
  have hX' (b) (i : Fin (d.marks b).length) :
      Nonempty ((regionFunctor E d.regions hr).obj (X b (i.cast (hn b))) ≅ d.obj b i) := by
    obtain ⟨hR, h'⟩ := exists_strand_line d b i (hX b i)
    exact (nonempty_iso_framedLine _ h hr hR).map
      (· ≪≫ eqToIso (congrArg StrandLabel.obj h').symm)
  exact ⟨hr, hX', nonempty_linearEquiv_rows hr hd hn X hX'⟩

end AdditionalLemmas.RTDefect

end
