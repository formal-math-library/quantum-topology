/-
The classes of string links in vertical position and the classes of all string links.
-/
import Canon.Lemmas.Checks.Clasper.Proofs.StringLinkMonoid
import Canon.Lemmas.Clasper.VerticalStringLinkStack
import Canon.Lemmas.Links2.Proofs.StringLink.Isotopy

/-!
# String links in vertical position represent all string links

Let `x 0, …, x (n - 1)` be distinct points of the interior of a surface `S`.  The string links over
these points in vertical position, up to smooth families with a common collar, form the monoid
`Clasper.StringLinkClass`.  The string links over these points in the thickened surface, up to
ambient isotopy relative to the end points, form a monoid under composition.  Sending a string link
in vertical position to the link that it traces is an isomorphism of the first monoid with the
second.

## Main results

* `ComparisonTheorems.StringLinkMonoid.exists_equivalent_vertical`: every string link is equivalent to one
  that is vertical near both faces.
* `ComparisonTheorems.StringLinkMonoid.bijective_linkClass`: every class of string links is the class of
  the link traced by a string link in vertical position, unique up to isotopy.
* `ComparisonTheorems.StringLinkMonoid.exists_mulEquiv`: the isomorphism of monoids.
* `ComparisonTheorems.StringLinkMonoid.eq_monoid_iff`: the product of the first monoid is composition.
-/

open Clasper Function Module
open Published2.Links.VerticalStringLink (isotopic_iff_equivalent exists_toStringLink_eq carried
  carried_equivalent_iff)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

/-- Every string link over distinct points of the interior of a surface is equivalent to one whose
arcs are vertical near both faces. -/
theorem exists_equivalent_vertical (hE : finrank ℝ E = 2) {y : Fin n → S}
    (hy : ∀ i, y i ∈ I.interior S) (hyi : Injective y) (L : StringLink I y) :
    ∃ L' : StringLink I y, L.Equivalent L' ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ i (t : unitInterval), (t : ℝ) ≤ ε ∨ 1 - ε ≤ t → L'.arc i t = (y i, t) := by
  have := FiniteDimensional.of_finrank_pos (K := ℝ) (V := E) (by omega)
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  have hy' : ∀ i, (I.transContinuousLinearEquiv e).IsInteriorPoint (y i) := fun i =>
    isInteriorPoint_transContinuousLinearEquiv e (hy i)
  obtain ⟨g, hg, he⟩ := CylinderLink.exists_equivalent_straight hy' hyi (carried e L)
  obtain ⟨L', hL'⟩ := Link.exists_mapDiffeomorph_eq (cylinderDiffeomorph I e)
    (P := fun p : Fin n × Bool => (y p.1, if p.2 then 1 else 0)) (fun _ => rfl)
    (CylinderLink.ofSurface hy' g)
  obtain ⟨η, hη, -, hb, ht⟩ :=
    Canon.SurfaceStringLink.exists_straight_of_isStraightNearEnds (γ := g.arcs) hg
  have hc : carried e L' = CylinderLink.ofSurface hy' g := hL'
  refine ⟨L', (carried_equivalent_iff e).1 (hc ▸ he), η, hη, fun i t h => ?_⟩
  refine (congrFun (congrFun (congrArg Link.arc hL') i) t : L'.arc i t = g.arcs i t).trans ?_
  have h1 : Canon.SurfaceStringLink.cylinderPoint (y i) t = (y i, t) :=
    Prod.ext rfl (Set.projIcc_val zero_le_one t)
  rw [← h1]
  exact h.elim (fun h => hb i t ⟨t.2.1, h⟩) fun h => ht i t ⟨h, t.2.2⟩

variable [FiniteDimensional ℝ E] {x : Fin n ↪ I.interior S}

/-- The class up to ambient isotopy of the link traced by a string link in vertical position. -/
def linkClass (hE : finrank ℝ E = 2) : StringLinkClass I x →
    Quot (Link.Equivalent : StringLink I (fun i => (x i : S)) → StringLink I _ → Prop) :=
  Quot.map VerticalStringLink.toStringLink fun _ _ => (isotopic_iff_equivalent hE).1

/-- Every class of string links is the class of the link traced by a string link in vertical
position, and two string links in vertical position that trace links of one class are isotopic. -/
theorem bijective_linkClass (hE : finrank ℝ E = 2) :
    Bijective (linkClass hE : StringLinkClass I x → _) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨γ⟩ ⟨γ'⟩ h
    exact Quot.sound ((isotopic_iff_equivalent hE).2
      ((Link.equivalent_equivalence.eqvGen_iff).1 (Quot.eqvGen_exact h)))
  · rintro ⟨L⟩
    obtain ⟨L', h, ε, hε, hv⟩ := exists_equivalent_vertical hE (fun i => (x i).2)
      (fun i j h => x.injective (Subtype.ext h)) L
    obtain ⟨γ, rfl⟩ := exists_toStringLink_eq L' hε hv
    exact ⟨StringLinkClass.mk γ, (Quot.sound h).symm⟩

/-- **The isomorphism of the monoids.**  When the classes of all string links carry the product
given by composition, sending the class of a string link in vertical position to the class of the
link that it traces is an isomorphism of monoids. -/
theorem exists_mulEquiv (hE : finrank ℝ E = 2)
    (M : Monoid (Quot (Link.Equivalent :
      StringLink I (fun i => (x i : S)) → StringLink I _ → Prop)))
    (hM : ∀ γ γ' δ : StringLink I fun i => (x i : S), IsComposition γ γ' δ →
      M.mul (Quot.mk _ γ) (Quot.mk _ γ') = Quot.mk _ δ) :
    ∃ Φ : StringLinkClass I x ≃*
        Quot (Link.Equivalent : StringLink I (fun i => (x i : S)) → StringLink I _ → Prop),
      ∀ γ, Φ (StringLinkClass.mk γ) = Quot.mk _ γ.toStringLink := by
  refine ⟨{ Equiv.ofBijective _ (bijective_linkClass hE) with map_mul' := ?_ }, fun _ => rfl⟩
  rintro ⟨γ⟩ ⟨γ'⟩
  exact (hM _ _ _ (VerticalStringLink.isStacking_toStringLink_stack γ γ')).symm

/-- **The product of the monoid of string links is composition.**  Over a surface the monoid
`Clasper.StringLinkClass.monoid` is the only monoid of the classes of string links in vertical
position in which the product of two classes is the class of every composition. -/
theorem eq_monoid_iff (hE : finrank ℝ E = 2) (M : Monoid (StringLinkClass I x)) :
    M = StringLinkClass.monoid ↔ ∀ γ γ' δ : VerticalStringLink I x,
      IsComposition γ.toStringLink γ'.toStringLink δ.toStringLink →
        M.mul (.mk γ) (.mk γ') = .mk δ := by
  constructor
  · rintro rfl γ γ' δ h
    obtain ⟨M', hM', -⟩ := Checks.StringLinks.existsUnique_monoid (I := I) hE (fun i => (x i).2)
      fun i j h => x.injective (Subtype.ext h)
    obtain ⟨Φ, hΦ⟩ := exists_mulEquiv (x := x) hE M' hM'.1
    exact Φ.injective ((Φ.map_mul _ _).trans (by rw [hΦ, hΦ, hΦ]; exact hM'.1 _ _ _ h))
  · refine fun h => Monoid.ext (funext₂ ?_)
    rintro ⟨γ⟩ ⟨γ'⟩
    exact h _ _ _ (VerticalStringLink.isStacking_toStringLink_stack γ γ')

end ComparisonTheorems.StringLinkMonoid
