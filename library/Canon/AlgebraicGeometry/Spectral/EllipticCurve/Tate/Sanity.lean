import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Tate
import Canon.AlgebraicGeometry.Spectral.MonoidAlgebra.Sanity
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LinearAffineLine
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LinearTate
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.OrdinaryRings
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Spec
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.TateFan
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Tests for toric varieties and the Tate curve over ring spectra

The cones `σₙ` with their faces form a fan. The monoid `σₙ∨` is free on two elements `x` and `y`,
and `q = xy` in its monoid algebra. The automorphism `τ` sends `σₙ` to `σₙ₊₁` and its powers fix no
cone but the origin. The torus `Spec R[Λ∨]` and the affine line are toric varieties. Over the
Eilenberg-MacLane ring spectrum of a ring the affine pieces of the Tate curve exist. They cover the
Tate curve, which has no closed subset over `q ≠ 0`.
-/

namespace PointedCone.RationalPolyhedralFan

/-- A cone of a fan in `ℤ` with an element `a ≠ 0` is the half-line through `a`. -/
theorem mem_iff_of_mem (F : RationalPolyhedralFan ℤ) {σ : PointedCone ℤ ℤ} (hσ : σ ∈ F.cones)
    {a b : ℤ} (ha : a ∈ σ) (h0 : a ≠ 0) : b ∈ σ ↔ 0 ≤ a * b := by
  refine ⟨fun hb => le_of_not_gt fun h => ?_, fun h => ?_⟩
  · have h1 := F.salient σ hσ _ (σ.smul_mem (mul_self_nonneg a) hb) (by
      convert σ.smul_mem (neg_nonneg.2 h.le) ha using 1
      simp only [smul_eq_mul]
      ring)
    rw [smul_eq_mul, mul_assoc] at h1
    exact h.ne ((mul_eq_zero.1 h1).resolve_left h0)
  · refine F.saturated σ hσ (a * a).natAbs b (Int.natAbs_ne_zero.2 (mul_self_ne_zero.2 h0)) ?_
    convert σ.smul_mem h ha using 1
    rw [← natCast_zsmul, Int.natAbs_of_nonneg (mul_self_nonneg a), smul_eq_mul, smul_eq_mul]
    ring

/-- A cone of a fan has finitely many faces. -/
theorem finite_faces {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (F : RationalPolyhedralFan Λ) {σ : PointedCone ℤ Λ} (hσ : σ ∈ F.cones) :
    {τ : PointedCone ℤ Λ | τ.IsFaceOf σ}.Finite := by
  obtain ⟨S, rfl⟩ := F.fg σ hσ
  have key {τ : PointedCone ℤ Λ} (h : τ.IsFaceOf (Submodule.span _ (S : Set Λ))) :
      Submodule.span _ ((S : Set Λ) ∩ τ) = τ := by
    refine le_antisymm (Submodule.span_le.2 Set.inter_subset_right) fun v hv => ?_
    have h1 := h.le hv
    induction h1 using Submodule.span_induction with
    | mem v hS => exact Submodule.subset_span ⟨hS, hv⟩
    | zero => exact zero_mem _
    | add v w hv' hw' h1 h2 =>
      obtain ⟨h3, h4⟩ := (h.add_mem_iff_mem hv' hw').1 hv
      exact add_mem (h1 h3) (h2 h4)
    | smul c v hv' h1 =>
      obtain hc | hc := eq_or_lt_of_le c.2
      · obtain rfl : c = 0 := Subtype.ext hc.symm
        rw [zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ (h1 (h.mem_of_smul_add_mem (y := 0) (a := c.1) hv'
          (zero_mem _) hc (by rw [add_zero]; exact hv)))
  refine Set.Finite.of_finite_image (f := fun τ => (S : Set Λ) ∩ τ)
    (S.finite_toSet.finite_subsets.subset ?_) fun τ h τ' h' e => ?_
  · rintro _ ⟨τ, -, rfl⟩
    exact Set.inter_subset_left
  · exact (key h).symm.trans ((congrArg (Submodule.span _) e).trans (key h'))

end PointedCone.RationalPolyhedralFan

namespace AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory
  PointedCone ComplementaryLemmas ComplementaryLemmas.TateFan ComplementaryLemmas.SpectralScheme FurtherNotions

namespace Spectral

/-- The cones `σₙ` with their faces form a fan. -/
theorem exists_tateFan : ∃ F : RationalPolyhedralFan (ℤ × ℤ), F.cones = tateCones :=
  exists_fan

/-- The monoid `σₙ∨` is free on two elements, whose sum is `(a, b) ↦ a`: in the monoid algebra `q`
is the product of two variables. -/
theorem exists_dual_equiv (n : ℤ) : ∃ e : ℕ × ℕ ≃+ latticeDual (tateCone n),
    (e (1, 1)).1 = LinearMap.fst ℤ ℤ ℤ := by
  let f : Module.Dual ℤ (ℤ × ℤ) := LinearMap.snd ℤ ℤ ℤ - n • LinearMap.fst ℤ ℤ ℤ
  let g : Module.Dual ℤ (ℤ × ℤ) := (n + 1) • LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ
  have h (i : ℕ × ℕ) (v : ℤ × ℤ) : (i.1 • f + i.2 • g) v =
      i.1 * (v.2 - n * v.1) + i.2 * ((n + 1) * v.1 - v.2) := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    rfl
  refine ⟨{ toFun i := ⟨i.1 • f + i.2 • g, fun v hv => ?_⟩
            invFun u := ((u.1 (1, n + 1)).toNat, (u.1 (1, n)).toNat)
            left_inv i := ?_
            right_inv u := Subtype.ext (LinearMap.ext fun v => ?_)
            map_add' i j := Subtype.ext ?_ }, LinearMap.ext fun v => ?_⟩
  · refine (h i v).symm ▸ add_nonneg ?_ ?_
    · exact mul_nonneg i.1.cast_nonneg (sub_nonneg.2 (mem_tateCone.1 hv).1)
    · exact mul_nonneg i.2.cast_nonneg (sub_nonneg.2 (mem_tateCone.1 hv).2)
  · refine Prod.ext ?_ ?_ <;> simp only [h] <;> simp
  · have h1 : ((u.1 (1, n + 1)).toNat : ℤ) = _ := Int.toNat_of_nonneg (u.2 (right_mem n))
    have h2 : ((u.1 (1, n)).toNat : ℤ) = _ := Int.toNat_of_nonneg (u.2 (left_mem n))
    refine (h _ v).trans ?_
    conv_rhs => rw [eq_combination n v, map_add, map_smul, map_smul]
    simp only [h1, h2, smul_eq_mul]
    exact (add_comm _ _).trans (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _))
  · change (i + j).1 • f + (i + j).2 • g = i.1 • f + i.2 • g + (j.1 • f + j.2 • g)
    rw [Prod.fst_add, Prod.snd_add, add_nsmul, add_nsmul, add_add_add_comm]
  · refine (h (1, 1) v).trans ?_
    simp only [LinearMap.fst_apply]
    push_cast
    ring

/-- Where `q` is invertible, all functions on the lattice `ℤ × ℤ` are functions on the affine piece
of `σₙ`: it is a torus there. -/
theorem exists_add_mem (n : ℤ) (u : Module.Dual ℤ (ℤ × ℤ)) :
    ∃ k : ℕ, u + k • LinearMap.fst ℤ ℤ ℤ ∈ latticeDual (tateCone n) := by
  refine ⟨(-u (1, n)).toNat + (-u (1, n + 1)).toNat, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := mem_tateCone.1 hv
  have h3 := Int.self_le_toNat (-u (1, n))
  have h4 := Int.self_le_toNat (-u (1, n + 1))
  change 0 ≤ u v + (_ • LinearMap.fst ℤ ℤ ℤ) v
  conv_rhs => rw [eq_combination n v, map_add, map_smul, map_smul]
  simp only [LinearMap.smul_apply, nsmul_eq_mul, smul_eq_mul, map_add, map_smul,
    LinearMap.fst_apply]
  push_cast
  nlinarith

/-- The automorphism `τ` sends `σₙ` to `σₙ₊₁`. -/
theorem shear_mem_iff {i n : ℤ} {v : ℤ × ℤ} :
    TateCone.shear i v ∈ tateCone (n + i) ↔ v ∈ tateCone n := by
  have h : TateCone.shear i v = (v.1, v.2 + i * v.1) := rfl
  rw [mem_tateCone, mem_tateCone, h]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The powers of `τ` fix no cone but the origin. -/
theorem eq_id {σ : TateCone} (hσ : σ.cone ≠ ⊥) (f : σ ⟶ σ) : f = 𝟙 σ := by
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 hσ
  obtain ⟨n, hn⟩ := σ.mem
  have h1 := hn.le hv
  have h2 := hn.le (f.2 v hv)
  have h3 := hn.le (f.2 _ (f.2 v hv))
  rw [mem_tateCone] at h1 h2 h3
  have e1 : TateCone.shear f.1 v = (v.1, v.2 + f.1 * v.1) := rfl
  have e2 : TateCone.shear f.1 (TateCone.shear f.1 v) = (v.1, v.2 + f.1 * v.1 + f.1 * v.1) := rfl
  rw [e1] at h2
  rw [e2] at h3
  have h4 : 0 < v.1 := by
    refine lt_of_le_of_ne (fst_nonneg (hn.le hv)) fun h => h0 (Prod.ext h.symm ?_)
    rw [← h] at h1
    show v.2 = 0
    omega
  refine Subtype.ext ?_
  show f.1 = 0
  by_contra h5
  obtain h5 | h5 := lt_or_gt_of_ne h5 <;> nlinarith

/-- The fan with no other cone than the origin. -/
def originFan (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    RationalPolyhedralFan Λ where
  cones := {⊥}
  fg _ h := h ▸ Submodule.fg_bot
  saturated := by
    rintro _ rfl n v hn h
    rw [Submodule.mem_bot, ← natCast_zsmul] at h
    exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hn)).1 h
  salient := by
    rintro _ rfl v h _
    exact h
  face_mem := by
    rintro _ rfl τ h
    exact le_bot_iff.1 h.le
  inf_isFaceOf := by
    rintro _ rfl _ rfl
    rw [inf_idem]

namespace ToricVariety

variable {R B : CommutativeRingSpectrum} {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {F : RationalPolyhedralFan Λ}

/-- The inclusions `σ∨ ⊆ 0∨`. -/
noncomputable def inclusion : dualMonoids (originFan Λ).cones ⟶ (Functor.const _).obj
    (CommMonCat.of (Multiplicative (latticeDual (⊥ : PointedCone ℤ Λ)))) where
  app σ := (dualMonoids (originFan Λ).cones).map (Y := op ⟨⊥, rfl⟩)
    (homOfLE (show (⊥ : PointedCone ℤ Λ) ≤ σ.unop.1 from bot_le)).op

/-- Example: the torus. If `B = R[Λ∨]` is the monoid algebra of the dual of the lattice `Λ`, then
`Spec B` is the toric variety of the fan with the only cone `0`. -/
noncomputable def torus (φ : R ⟶ B)
    (χ : Multiplicative (latticeDual (⊥ : PointedCone ℤ Λ)) →* strictPoints.obj B)
    (h : IsMonoidAlgebra φ χ) : ToricVariety R (originFan Λ) where
  total := CostructuredArrow.mk (Y := spec B) φ.op
  chart := (Functor.const _).obj ⊤
  isAffineFor _ := ⟨⟨PUnit.unit, trivial⟩, isAffineOpen_top (Spec (FurtherNotions.homotopyRing.obj B))⟩
  iSup_chart := have : Nonempty (originFan Λ).cones := ⟨⊥, rfl⟩; iSup_const
  chart_inf _ _ _ _ := (inf_idem _).symm
  character := inclusion ≫
    { app σ := ConcreteCategory.ofHom χ
      naturality σ _ f := (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (strictPoints.map_id B).symm)) }
  isMonoidAlgebra := by
    rintro ⟨σ, rfl⟩
    exact (Category.comp_id φ).symm ▸ h

/-- Example: the torus over the Eilenberg-MacLane ring spectrum of a ring `A`. -/
noncomputable def linearTorus (A Λ : Type) [CommRing A] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] : ToricVariety (linearSphereRing A) (originFan Λ) :=
  torus _ _ (LinearSphereRing.isMonoidAlgebra A _)

/-- Example: the affine line over the Eilenberg-MacLane ring spectrum of a ring `A`. -/
theorem exists_affineLine (A : Type) [CommRing A] : ∃ F : RationalPolyhedralFan ℤ,
    F.cones = {⊥, positive ℤ ℤ} ∧ Nonempty (ToricVariety (linearSphereRing A) F) :=
  have ⟨F, hF⟩ := AffineLine.exists_fan
  ⟨F, hF, ⟨LinearSphereRing.affineLine A hF⟩⟩

/-- The toric variety of the fan without cones is empty. -/
theorem isEmpty_space (hF : F.cones = ∅) (X : ToricVariety R F) : IsEmpty X.total.left.space := by
  have := Set.isEmpty_coe_sort.2 hF
  have h := X.iSup_chart
  rw [iSup_of_empty] at h
  exact ⟨fun x => (h ▸ trivial : x ∈ (⊥ : Opens X.total.left.space))⟩

/-- Different elements of `σ∨` are different functions on the affine piece of `σ`. -/
theorem injective_character [Nontrivial (FurtherTheory.HomotopyPiece R.obj 0)]
    (X : ToricVariety R F) (σ : F.cones) : Function.Injective (X.character.app (op σ)).hom :=
  injective_of_isMonoidAlgebra (X.isMonoidAlgebra σ)

end ToricVariety

end Spectral

/-- An open subscheme that contains the images of the schemes of a diagram contains the points of
their colimit over a base change. -/
theorem fst_mem_of_isColimit {B : Scheme.{0}} {J : Type*} [Category* J] {D : J ⥤ Over B}
    (c : Cocone D) {S : Over B} (hc : IsColimit ((tensorRight S).mapCocone c))
    {U : c.pt.left.Opens} (hU : ∀ j x, (c.ι.app j).left x ∈ U) (w : (c.pt ⊗ S).left) :
    (fst c.pt S).left w ∈ U := by
  let V : Over B := Over.mk (U.ι ≫ c.pt.hom)
  let i : V ⟶ c.pt := Over.homMk U.ι
  have hi : Mono i := Over.mono_of_mono_left i
  have h1 (j) : ∃ g : D.obj j ⟶ V, g ≫ i = c.ι.app j := by
    have h := IsOpenImmersion.lift_fac U.ι (c.ι.app j).left
      (by rintro _ ⟨x, rfl⟩; exact U.range_ι.symm ▸ hU j x)
    exact ⟨Over.homMk _ ((congrArg (· ≫ c.pt.hom) h).trans (Over.w _)), Over.OverMorphism.ext h⟩
  choose g hg using h1
  let c' : Cocone D :=
    { pt := V
      ι := { app := g
             naturality j k f := by
              rw [← cancel_mono i, Category.assoc, Category.assoc, hg, c.w]
              exact (hg j).symm.trans (congrArg (· ≫ i) (Category.comp_id _).symm) } }
  have hd : hc.desc ((tensorRight S).mapCocone c') ≫ i ▷ S = 𝟙 (c.pt ⊗ S) := hc.hom_ext fun j => by
    refine (hc.fac_assoc ((tensorRight S).mapCocone c') j _).trans ?_
    refine (comp_whiskerRight _ _ _).symm.trans ?_
    refine (congrArg (· ▷ S) (hg j)).trans (Category.comp_id _).symm
  have h3 : hc.desc ((tensorRight S).mapCocone c') ≫ fst V S ≫ i = fst c.pt S := by
    rw [← whiskerRight_fst, reassoc_of% hd]
    exact Category.id_comp _
  rw [← h3]
  exact Subtype.prop (p := (· ∈ U)) _

namespace Spectral

open SchemeOver FurtherTheory

/-- Example: over the Eilenberg-MacLane ring spectrum of a ring the affine pieces of the Tate curve
exist. -/
theorem nonempty_tateStacksOver (A : Type) [CommRing A] :
    Nonempty (TateStacksOver (linearSphereRing A)) :=
  ⟨LinearSphereRing.tateStacks A⟩

/-- The class of `q` lies in every maximal ideal of `π₀R⟦q⟧`. -/
theorem parameterClass_mem_jacobson {R : CommutativeRingSpectrum} (D : PowerSeriesRing R) :
    D.parameterClass ∈ Ideal.jacobson (⊥ : Ideal (FurtherNotions.homotopyRing.obj D.ring)) := by
  have hq : powersHom _ D.parameter (Multiplicative.ofAdd 1) = D.parameter := pow_one _
  have hc := (D.isCompletedMonoidAlgebra 0).1
  rw [hq] at hc
  have h1 := IsAdicComplete.le_jacobson_bot (Ideal.span {pointClass D.parameter})
  have h2 := Ideal.mem_jacobson_bot.1 (h1 (Ideal.mem_span_singleton_self _))
  refine Ideal.mem_jacobson_bot.2 fun (y : HomotopyRing D.ring) => ?_
  have h3 := (h2 (pi0Equiv _ y)).map (pi0Equiv D.ring).symm
  rw [map_add, map_mul, map_one, RingEquiv.symm_apply_apply] at h3
  exact h3

variable {R : CommutativeRingSpectrum} {A : TateStacksOver R} (T : TateCurve A)

/-- A closed subset of the Tate curve over the part `q ≠ 0` is empty. -/
theorem TateCurve.eq_empty {Z : Set (underlying.obj T.cocone.pt).left} (hZ : IsClosed Z)
    (hq : ∀ z ∈ Z, (underlying.obj T.cocone.pt).hom z ∈ PrimeSpectrum.basicOpen A.parameterClass) :
    Z = ∅ := by
  have := T.isProper
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  let f := (underlying.obj T.cocone.pt).hom
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (f z).asIdeal (f z).isPrime.ne_top
  obtain ⟨w, hw, hwm⟩ : (⟨m, hm.isPrime⟩ : PrimeSpectrum _) ∈ f '' Z :=
    ((PrimeSpectrum.le_iff_specializes (f z) ⟨m, hm.isPrime⟩).1 hle).mem_closed
      (f.isClosedMap _ hZ) ⟨z, hz, rfl⟩
  exact (hwm ▸ hq w hw : _ ∈ PrimeSpectrum.basicOpen A.parameterClass)
    (Ideal.mem_sInf.1 (parameterClass_mem_jacobson _) ⟨bot_le, hm⟩)

/-- The affine pieces cover the Tate curve. -/
theorem TateCurve.eq_top {U : Opens (underlying.obj T.cocone.pt).left}
    (hU : ∀ σ x, (underlying.map (T.cocone.ι.app σ)).left x ∈ U) : U = ⊤ := by
  refine Opens.ext (Set.compl_empty_iff.1 (T.eq_empty U.isOpen.isClosed_compl fun z hz => ?_))
  by_contra h
  let S := (FormalAffineScheme.exhaustion ![A.parameterClass]).obj 1
  have hS : (underlying.obj T.cocone.pt).hom z ∈ Set.range S.hom := by
    refine (congrArg (_ ∈ ·) (range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective)).mpr ?_
    rw [Ideal.mk_ker]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (congrArg (· ∈ ((underlying.obj T.cocone.pt).hom z).asIdeal) (pow_one _)).mpr
      (not_not.1 h)
  obtain ⟨s, hs⟩ := hS
  obtain ⟨w, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback z s hs.symm
  exact hz (fst_mem_of_isColimit (underlying.mapCocone T.cocone) (T.nonempty_isColimit 1).some hU w)

end Spectral

end AlgebraicGeometry
