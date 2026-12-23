import Canon.ClassicalLanglands.BunDeterminant.TwistedBundle
import Canon.Lemmas.ClassicalLanglands.Curve.FieldChange
import Canon.Lemmas.ClassicalLanglands.DetCohomology.FibreIndex
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeIdempotents
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Coproduct
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.AnyField
import Canon.Lemmas.FurtherNotions.IntegralCurve.RiemannRoch

/-!
# The degree of the fibres of a line bundle

Let `X` be a geometrically connected curve over any field and `L` a line bundle on `X × S`.  The
degree of `L` on the fibres over the points of `S` is a locally constant function.  So if `S` is
affine, finitely many idempotents cut it into parts on which the degree is constant.

## Main results

* `AlgebraicGeometry.exists_isLocallyConstant_degree`: the degree as a function on `S`.
* `AlgebraicGeometry.exists_distinct_degree_idempotents`: the idempotents of an affine base.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory ClassicalLanglands
open AlgebraicGeometry.DetCohomology ClassicalLanglands.Picard

namespace AlgebraicGeometry

/-- A smooth curve has dimension at most one. -/
theorem coheight_le_one_of_curve {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] (x : X) : Order.coheight x ≤ 1 := by
  have := AnyField.isPrincipalIdealRing_stalk f x
  have h : ringKrullDim (X.presheaf.stalk x) ≤ 1 := Order.KrullDimLE.krullDim_le
  rw [ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom] {S : Over (Spec (.of k))}

/-- **The fibres of a line bundle on `X × S` have the same degree near every point of `S`.** -/
theorem exists_hasLineDegree_near {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible) (x : S.left) :
    ∃ (W : S.left.Opens) (d : ℤ), x ∈ W ∧ ∀ (K : Type u) [Field K]
      (b : Spec (.of K) ⟶ Spec (.of k)) (s : Over.mk b ⟶ S), ⊤ ≤ s.left ⁻¹ᵁ W →
        Scheme.Modules.HasLineDegree (snd X (Over.mk b)).left
          ((Scheme.Modules.pullback (X ◁ s).left).obj L) d := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨C⟩ := nonempty_twoChartCover X.hom
  have hO := Scheme.Modules.isInvertible_unit (X ⊗ S).left
  obtain ⟨W, c, hW, h⟩ := exists_index_near C hL.isVectorBundle x
  obtain ⟨W', c', hW', h'⟩ := exists_index_near C hO.isVectorBundle x
  refine ⟨W ⊓ W', c - c', ⟨hW, hW'⟩, fun K _ b s hs => ?_⟩
  let q : pullback X.hom b ⟶ Spec (.of K) := pullback.snd X.hom b
  have : IsSmoothProjectiveCurve q := .of_isPullback (.of_hasPullback X.hom b)
  have := CurveBridge.isIntegral q
  have h₀ : IsAffineOpen (box X.hom (Over.mk b) C.U₀ ⊤) :=
    isAffineOpen_box C.isAffineOpen₀ (isAffineOpen_top (Spec (.of K)))
  have h₁ : IsAffineOpen (box X.hom (Over.mk b) C.U₁ ⊤) :=
    isAffineOpen_box C.isAffineOpen₁ (isAffineOpen_top (Spec (.of K)))
  have hcov : box X.hom (Over.mk b) C.U₀ ⊤ ⊔ box X.hom (Over.mk b) C.U₁ ⊤ = ⊤ :=
    top_unique fun y _ => (show pullback.fst X.hom b y ∈ C.U₀ ⊔ C.U₁ from
      C.sup_eq_top ▸ trivial).imp (fun h => ⟨h, trivial⟩) fun h => ⟨h, trivial⟩
  have : Nonempty ↑(box X.hom (Over.mk b) C.U₀ ⊤ ⊓ box X.hom (Over.mk b) C.U₁ ⊤) := by
    obtain ⟨z, hz⟩ := C.nonempty_inf
    have : Surjective b := ⟨fun p => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
    obtain ⟨y, rfl⟩ := (pullback.fst X.hom b).surjective z
    exact ⟨⟨y, ⟨hz.1, trivial⟩, ⟨hz.2, trivial⟩⟩⟩
  have key {M : (pullback X.hom b).Modules} {d : ℤ} :=
    FurtherNotions.IntegralCurve.hasLineDegree_iff_index (q := q) (L := M) h₀ h₁ hcov
      (coheight_le_one_of_curve q) (d := d)
  have hc' := (key.1 (Scheme.Modules.HasLineDegree.of_iso
    (key.2 ⟨Scheme.Modules.isInvertible_unit _, (zero_add _).symm⟩)
      (Scheme.Modules.pullbackUnitIso (totalMap X.hom s)).symm)).2
  rw [Bun.whiskerLeft_left_eq_totalMap]
  refine key.2 ⟨hL.pullback _, ?_⟩
  have e := (h' K b s (hs.trans fun _ h => h.2)).symm.trans hc'
  rw [zero_add] at e
  exact (h K b s (hs.trans fun _ h => h.1)).trans (by rw [← e, sub_add_cancel])

/-- **The degree of the fibres of a line bundle** on `X × S` is a locally constant function on
`S`. -/
theorem exists_isLocallyConstant_degree {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible) :
    ∃ d : S.left → ℤ, IsLocallyConstant d ∧ ∀ (K : Type u) [Field K]
      (b : Spec (.of K) ⟶ Spec (.of k)) (s : Over.mk b ⟶ S) (p : Spec (.of K)),
        Scheme.Modules.HasLineDegree (snd X (Over.mk b)).left
          ((Scheme.Modules.pullback (X ◁ s).left).obj L) (d (s.left p)) := by
  choose W d hW h using exists_hasLineDegree_near hL
  have key (K : Type u) [Field K] (b : Spec (.of K) ⟶ Spec (.of k)) (s : Over.mk b ⟶ S)
      (p : Spec (.of K)) (x : S.left) (hx : s.left p ∈ W x) :=
    h x K b s fun q _ => (Subsingleton.elim (α := Spec (.of K)) p q) ▸ hx
  refine ⟨d, (IsLocallyConstant.iff_exists_open d).2 fun x => ⟨W x, (W x).2, hW x, fun y hy => ?_⟩,
    fun K _ b s p => key K b s p _ (hW _)⟩
  let s : Over.mk (S.left.fromSpecResidueField y ≫ S.hom) ⟶ S :=
    Over.homMk (S.left.fromSpecResidueField y) rfl
  have hs (p) : s.left p = y := Scheme.fromSpecResidueField_apply _ _
  have p : Spec (S.left.residueField y) := IsLocalRing.closedPoint (S.left.residueField y)
  exact Scheme.Modules.HasLineDegree.eq (hL.pullback _)
    (key (S.left.residueField y) _ s p y ((hs p).symm ▸ hW y))
    (key (S.left.residueField y) _ s p x ((hs p).symm ▸ hy))

/-- **The base of a line bundle on `X × Spec R` splits** by finitely many orthogonal idempotents,
none of them zero, such that the bundle has one degree wherever one of them becomes the identity.
The degrees are distinct. -/
theorem exists_distinct_degree_idempotents {R : Type u} [CommRing R] [Algebra k R]
    (L : (X ⊗ specOver k R).left.LineBundle) :
    ∃ (n : ℕ) (e : Fin n → R) (d : Fin n → ℤ), Function.Injective d ∧
      CompleteOrthogonalIdempotents e ∧ (∀ i, e i ≠ 0) ∧
        ∀ (i : Fin n) (A : Type u) [CommRing A] [Algebra k A] (f : R →ₐ[k] A), f (e i) = 1 →
          HasFibreDegree ((Scheme.LineBundle.pullback (X ◁ specOverMap f).left).obj L).1 (d i) := by
  obtain ⟨deg, hlc, h⟩ := exists_isLocallyConstant_degree L.2
  let deg' : PrimeSpectrum R → ℤ := deg
  have hlc' : IsLocallyConstant deg' := hlc
  obtain ⟨n, d, hd, hrange, hmem⟩ : ∃ (n : ℕ) (d : Fin n → ℤ), Function.Injective d ∧
      (∀ p, ∃ i, d i = deg' p) ∧ ∀ i, ∃ p, deg' p = d i := by
    have hfin := hlc'.range_finite
    exact ⟨_, fun i => (hfin.toFinset.equivFin.symm i).1, Subtype.val_injective.comp
      (Equiv.injective _), fun p => ⟨hfin.toFinset.equivFin ⟨deg' p, by simp⟩, by simp⟩,
      fun i => hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2⟩
  choose e he heq using fun i => PrimeSpectrum.isClopen_iff.1 (hlc'.isClopen_fiber (d i))
  have hne (i : Fin n) (p : PrimeSpectrum R) : e i ∉ p.asIdeal ↔ deg' p = d i :=
    (Set.ext_iff.1 (heq i) p).symm
  refine ⟨n, e, d, hd, .of_existsUnique_notMem he fun p => ?_, fun i h0 => ?_,
    fun i A _ _ f hf => ?_⟩
  · obtain ⟨i, hi⟩ := hrange p
    exact ⟨i, (hne i p).2 hi.symm, fun j hj => hd (((hne j p).1 hj).symm.trans hi.symm)⟩
  · obtain ⟨p, hp⟩ := hmem i
    exact (hne i p).2 hp (h0 ▸ zero_mem _)
  · intro K _ b s
    let p : PrimeSpectrum A := s.left (IsLocalRing.closedPoint K)
    have hp : deg' (p.comap f.toRingHom) = d i :=
      (hne i _).1 fun hi => p.isPrime.one_notMem (hf ▸ (show f (e i) ∈ p.asIdeal from hi))
    have e₁ : (X ◁ s).left ≫ (X ◁ specOverMap f).left = (X ◁ (s ≫ specOverMap f)).left := by
      rw [← Over.comp_left, MonoidalCategory.whiskerLeft_comp]
    rw [← hp]
    exact (h K b (s ≫ specOverMap f) (IsLocalRing.closedPoint K)).of_iso
      ((Scheme.Modules.pullbackCongr e₁).app L.1).symm |>.of_iso
        ((Scheme.Modules.pullbackComp _ _).app L.1).symm

end AlgebraicGeometry
