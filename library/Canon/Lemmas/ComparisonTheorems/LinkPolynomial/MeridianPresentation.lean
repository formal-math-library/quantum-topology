/-
Finite presentations of link groups by meridians.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosureGroup
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SphereFramingLinking

/-!
# Presentations of link groups by meridians

Let `L` be an oriented link in the 3-sphere.  If `L` is a closure of a braid, its group has the
presentation by the Artin relators of any word of the braid, the inverses of the generators being
positively oriented meridians; after the substitution of the inverses for the generators, the
generators themselves are positively oriented meridians.  By Alexander's theorem every link has
such a presentation.

## Main results

* `ComparisonTheorems.LinkPolynomial.exists_mulEquiv_presentedGroup_of_isClosure`: the group of a
  closure of a braid in the Artin presentation of a word of the braid.
* `ComparisonTheorems.LinkPolynomial.exists_meridian_presentation_of_isClosure`: the presentation in
  which the generators are meridians.
* `ComparisonTheorems.LinkPolynomial.exists_isClosure_of_link`: every link is isotopic to a closure of a
  braid.
* `ComparisonTheorems.LinkPolynomial.exists_meridian_presentation`: every link has a finite
  presentation of its group whose generators are meridians.
-/

open scoped Manifold
open Metric FundamentalGroup Knot

namespace ComparisonTheorems.LinkPolynomial

/-! ### Inverting the generators of a presentation -/

section Invert

variable {α ι : Type*}

/-- The substitution of the inverses for the generators is an involution of the free group. -/
theorem lift_inv_lift_inv (g : FreeGroup α) :
    FreeGroup.lift (fun a => (FreeGroup.of a)⁻¹) (FreeGroup.lift (fun a => (FreeGroup.of a)⁻¹) g) =
      g :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift fun a => (FreeGroup.of a)⁻¹).comp
    (FreeGroup.lift fun a => (FreeGroup.of a)⁻¹)) (MonoidHom.id (FreeGroup α)) fun a => by simp) g

/-- **Inverting the generators of a presentation.**  If the inverses of the generators are
substituted in the relators of a presentation, the group presented does not change, up to an
isomorphism that sends every generator to the inverse of the old one. -/
theorem exists_mulEquiv_presentedGroup_inv (r : ι → FreeGroup α) :
    ∃ e : PresentedGroup (Set.range fun i => FreeGroup.lift (fun a => (FreeGroup.of a)⁻¹) (r i)) ≃*
        PresentedGroup (Set.range r),
      ∀ a, e (PresentedGroup.of a) = (PresentedGroup.of a)⁻¹ := by
  let θ : FreeGroup α →* FreeGroup α := FreeGroup.lift fun a => (FreeGroup.of a)⁻¹
  have h1 : (Set.range fun i => θ (r i)).MapsTo θ (Set.range r) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, (lift_inv_lift_inv (r i)).symm⟩
  have h2 : (Set.range r).MapsTo θ (Set.range fun i => θ (r i)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  have hof : ∀ {s t : Set (FreeGroup α)} (h : s.MapsTo θ t) (a : α),
      PresentedGroup.map θ h (PresentedGroup.of a) = (PresentedGroup.of a)⁻¹ := by
    intro s t h a
    show PresentedGroup.mk t (θ (FreeGroup.of a)) = _
    rw [FreeGroup.lift_apply_of, map_inv]
    rfl
  exact ⟨MonoidHom.toMulEquiv (PresentedGroup.map θ h1) (PresentedGroup.map θ h2)
    (PresentedGroup.ext fun a => by simp [hof]) (PresentedGroup.ext fun a => by simp [hof]),
    fun a => hof h1 a⟩

end Invert

/-! ### Closed braids -/

section ClosedBraid

open Braid

variable {n μ : ℕ}

/-- **The group of a closed braid.**  Let `L` be the closed braid of a word `w`, possibly empty,
seen in the 3-sphere, the component `c` starting in the slot `f c`.  At every base point the
group of `L` has a presentation by the Artin relators of `w` in which the inverse of the
generator `x_k` is a meridian of the component through the slot `k`. -/
theorem exists_mulEquiv_presentedGroup_of_isClosedBraidFrom {w : List (Fin (n - 1) × Bool)}
    {k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ} {f : Fin μ → Fin n}
    (hk : IsClosedBraidFrom w f k) (x : k.toSphere.complement) :
    ∃ E : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup k.toSphere.complement x,
      ∀ c j, (strandPerm w).SameCycle (f c) j →
        k.toSphere.IsMeridian c (E (PresentedGroup.of j))⁻¹ := by
  rcases eq_or_ne w [] with rfl | hw
  · obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    · obtain ⟨T, -⟩ :=
        Tube.exists_isZeroFramed_preservesOrientation_sphere k.toSphere isOpen_univ
          (Set.subset_univ _)
      obtain ⟨E, hE, -⟩ := hk.hasPeripheralPresentation_zero T x
      exact ⟨E, hE⟩
    · obtain ⟨T, hT, -⟩ :=
        Tube.exists_isZeroFramed_preservesOrientation_sphere k.toSphere isOpen_univ
          (Set.subset_univ _)
      obtain ⟨E, hE, -⟩ := hk.hasPeripheralPresentation_one T (fun c =>
        (T.abelianization_parallel_eq_one_iff c (T.parallelLoop c) fun _ => rfl).1 (hT c)) x
      exact ⟨E, hE⟩
    · exact hk.exists_mulEquiv_presentedGroup_isMeridian_of_two_le hn x
  · exact hk.exists_mulEquiv_presentedGroup_isMeridian hw x

variable {β : BraidGroup n}
  {k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ}
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ}

/-- **The group of a closure of a braid.**  If the link `L` of the 3-sphere is isotopic to a
closure of the braid `β`, some word `w` of `β` is such that the group of `L`, at every base point,
has a presentation by the Artin relators of `w` in which the inverses of the generators are
meridians. -/
theorem exists_mulEquiv_presentedGroup_of_isClosure (hβ : IsClosure β k)
    (hL : L.IsotopicB k.toSphere) :
    ∃ w : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk w) = β ∧
      ∀ x : L.complement,
        ∃ E : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup L.complement x,
          ∀ j, ∃ c, L.IsMeridian c (E (PresentedGroup.of j))⁻¹ := by
  obtain ⟨w, k', hw, ⟨f, hk'⟩, hiso⟩ := hβ
  refine ⟨w, hw, fun x => ?_⟩
  obtain ⟨E, hE⟩ := (hL.trans hiso.toSphere.symm).exists_mulEquiv_isMeridian
    (G := PresentedGroup (Set.range (artinRelator w)))
    (fun c g => ∃ j, (strandPerm w).SameCycle (f c) j ∧ g = (PresentedGroup.of j)⁻¹)
    (fun x' => by
      obtain ⟨E', hE'⟩ := exists_mulEquiv_presentedGroup_of_isClosedBraidFrom hk' x'
      refine ⟨E', ?_⟩
      rintro c g ⟨j, hj, rfl⟩
      rw [map_inv]
      exact hE' c j hj) x
  refine ⟨E, fun j => ?_⟩
  obtain ⟨c, hc, -⟩ := hk'.1 j
  exact ⟨c, by simpa using hE c _ ⟨j, hc, rfl⟩⟩

/-- **A presentation of the group of a closure of a braid by meridians.**  If the link `L` of the
3-sphere is isotopic to a closure of the braid `β` on `n` strands, some word `w` of `β` is such
that the group of `L`, at every base point, is generated by `n` meridians with the relators that
arise from the Artin relators of `w` when the inverses of the generators are substituted. -/
theorem exists_meridian_presentation_of_isClosure (hβ : IsClosure β k)
    (hL : L.IsotopicB k.toSphere) :
    ∃ w : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk w) = β ∧
      ∀ x : L.complement,
        ∃ E : PresentedGroup (Set.range fun j =>
            FreeGroup.lift (fun a => (FreeGroup.of a)⁻¹) (artinRelator w j)) ≃*
              FundamentalGroup L.complement x,
          ∀ j, ∃ c, L.IsMeridian c (E (PresentedGroup.of j)) := by
  obtain ⟨w, hw, H⟩ := exists_mulEquiv_presentedGroup_of_isClosure hβ hL
  refine ⟨w, hw, fun x => ?_⟩
  obtain ⟨E, hE⟩ := H x
  obtain ⟨e, he⟩ := exists_mulEquiv_presentedGroup_inv (artinRelator w)
  refine ⟨e.trans E, fun j => ?_⟩
  obtain ⟨c, hc⟩ := hE j
  exact ⟨c, by rwa [MulEquiv.trans_apply, he, map_inv]⟩

/-- Every link of the 3-sphere is isotopic to a closure of a braid. -/
theorem exists_isClosure_of_link (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) :
    ∃ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ) (n : ℕ)
      (β : BraidGroup n), L.IsotopicB k.toSphere ∧ IsClosure β k := by
  obtain ⟨k, hLk⟩ := L.exists_isotopic_toSphere
  obtain ⟨k', hkk', hbr⟩ := k.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := IsBraided.exists_isClosure (K := k') hbr
  exact ⟨k, n, β, hLk, hβ.of_isotopic hkk'.symm⟩

/-- **Presentations by meridians exist.**  The group of a link of the 3-sphere, at every base
point, has a finite presentation whose generators are positively oriented meridians. -/
theorem exists_meridian_presentation
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) (x : L.complement) :
    ∃ (n : ℕ) (r : Fin n → FreeGroup (Fin n))
      (E : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x),
      ∀ j, ∃ c, L.IsMeridian c (E (PresentedGroup.of j)) := by
  obtain ⟨k, n, β, hLk, hβ⟩ := exists_isClosure_of_link L
  obtain ⟨w, -, H⟩ := exists_meridian_presentation_of_isClosure hβ hLk
  exact ⟨n, _, H x⟩

end ClosedBraid

end ComparisonTheorems.LinkPolynomial
