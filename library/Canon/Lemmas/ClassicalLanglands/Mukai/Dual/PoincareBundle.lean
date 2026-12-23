import Canon.Lemmas.ClassicalLanglands.Connection.AbelianCommutative
import Canon.Lemmas.ClassicalLanglands.Mukai.Biextension
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.QuotientGroup
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.RigidifiedDescent
import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.PicZeroFibres
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Square
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.TrivialOnReduced
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiFunctions
import Mathlib.AlgebraicGeometry.Group.Abelian

/-!
# The Poincaré bundle on the quotient by translations fixing a line bundle

Let `A` be an abelian variety over an algebraically closed field of characteristic zero, `λ` the
class of a line bundle and `G` a finite group of rational points whose translations fix `λ`. The
bundle `λ(x + y) - λ(x) - λ(y)` on `A × A` is invariant under `G` in the second variable, so it
descends to a rigidified bundle on `A × (A/G)`. Its fibres are in `Pic⁰` as it has a trivial one,
and this gives the theorem of the square, so addition in `A/G` is the tensor product.

## Main results

* `AlgebraicGeometry.pairing_mul_right_of_point`: the theorem of the square.
* `AlgebraicGeometry.exists_poincareBundle`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite

noncomputable section

namespace AlgebraicGeometry

open Scheme Modules Scheme.LineClass Autoduality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))}

/-- Functions on the opens of a base are all functions over their preimages, for a proper integral
scheme with a rational point. -/
theorem surjective_app_snd_of_isIntegral [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]
    (x : 𝟙_ _ ⟶ A) (T : Over (Spec (CommRingCat.of k))) (V : T.left.Opens) :
    Function.Surjective ((snd A T).left.app V) :=
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  surjective_app_snd (IsPullback.of_hasPullback A.hom T.hom)
    (bijective_appTop_of_universallyClosed A.hom) (sectionAlong x T).left (sectionAlong_snd x T) V

/-- Rigidified bundles with isomorphic bundles are isomorphic when the projection has no other
functions. -/
theorem RigidifiedLineBundle.isomorphic_of_iso {B : Scheme.{u}} {X S : Over B}
    {x : 𝟙_ (Over B) ⟶ X}
    (hS : ∀ (U : Over B) (V : U.left.Opens), Function.Surjective ((snd X U).left.app V))
    {L L' : RigidifiedLineBundle x S} (e : L.bundle.1 ≅ L'.bundle.1) : L.Isomorphic L' := by
  obtain ⟨e', he'⟩ := exists_iso_map_eq x hS L.bundle.2 L'.bundle.2 (.of_iso e)
    (L.rigidification ≪≫ L'.rigidification.symm)
  refine ⟨e', ?_⟩
  rw [he']
  simp

/-- A rational point of the target of a surjection of schemes locally of finite type over an
algebraically closed field comes from a rational point of the source. -/
theorem exists_point_comp_eq [IsAlgClosed k] {B : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom] {q : A ⟶ B}
    (hq : Function.Surjective q.left) (b : 𝟙_ _ ⟶ B) : ∃ y : 𝟙_ _ ⟶ A, y ≫ q = b := by
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.hom
  obtain ⟨z, hz⟩ : ∃ z, z = b.left (IsLocalRing.closedPoint k) := ⟨_, rfl⟩
  have hzc : IsClosed ({z} : Set B.left) := by
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have : IsClosedImmersion b.left := isClosedImmersion_of_comp_eq_id _ _ (Over.w b)
    convert b.left.isClosedEmbedding.isClosed_range using 1
    exact (Set.range_eq_singleton_iff.2 fun x =>
      (congrArg b.left (Subsingleton.elim (α := PrimeSpectrum k) x _)).trans hz.symm).symm
  obtain ⟨c, hcz, hc⟩ := nonempty_inter_closedPoints (Z := q.left ⁻¹' {z}) (hq z)
    (hzc.preimage q.left.continuous).isLocallyClosed
  refine ⟨Over.homMk (pointOfClosedPoint A.hom c hc) (pointOfClosedPoint_comp _ _ _),
    Over.OverMorphism.ext (ext_of_apply_closedPoint_eq B.hom ?_ (Over.w b) ?_)⟩
  · change (pointOfClosedPoint A.hom c hc ≫ q.left) ≫ B.hom = 𝟙 _
    rw [Category.assoc, Over.w q, pointOfClosedPoint_comp]
  · change q.left (pointOfClosedPoint A.hom c hc (IsLocalRing.closedPoint k)) = _
    exact (congrArg q.left (pointOfClosedPoint_apply _ _ _ _)).trans
      ((show q.left c = z from hcz).trans hz)

variable [GrpObj A] [IsAbelianVariety A] [IsAlgClosed k] [CharZero k] [IsCommMonObj A]

/-- **The theorem of the square.** The pairing of a class with rational second argument is
additive in that argument. -/
theorem pairing_mul_right_of_point (Λ : A.left.LineClass) (y y' : 𝟙_ _ ⟶ A) :
    pairing Λ (𝟙 A) (toUnit A ≫ (y * y')) =
      pairing Λ (𝟙 A) (toUnit A ≫ y) * pairing Λ (𝟙 A) (toUnit A ≫ y') := by
  obtain ⟨N, hN, hNc⟩ := mk_surjective (pairing Λ (fst A A) (snd A A))
  have htriv : Nonempty ((Scheme.Modules.pullback (A ◁ η[A]).left).obj N ≅
      SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf) := by
    have h : along (A ◁ η[A]) (LineClass.mk N hN) = 1 := by
      rw [hNc, along_pairing, whiskerLeft_fst, whiskerLeft_snd, pairing,
        show snd A (𝟙_ _) ≫ η[A] = (1 : A ⊗ 𝟙_ _ ⟶ A) from
          (congrArg (· ≫ η[A]) (toUnit_unique (snd A _) (toUnit _))).trans (Hom.one_def).symm,
        _root_.mul_one, Hom.one_def, along_toUnit_comp, _root_.mul_one, div_self']
    exact mk_eq_one_iff.1 h
  obtain ⟨-, ⟨φ⟩⟩ := ClassicalLanglands.hasPicZeroFibres_of_trivial_fibre
    (IsAbelianVariety.bijective_appTop A) hN η[A] htriv k (𝟙 _) y
  have hy : ((Scheme.Modules.pullback (A ◁ y).left).obj N).IsInvertible := hN.pullback _
  have h : along (μ[A] ▷ 𝟙_ _) (LineClass.mk _ hy) =
      along (fst A A ▷ 𝟙_ _) (LineClass.mk _ hy) * along (snd A A ▷ 𝟙_ _) (LineClass.mk _ hy) :=
    mk_eq_mk_iff.2 ⟨φ⟩
  have hyc : LineClass.mk _ hy = pairing Λ (fst A (𝟙_ _)) (toUnit _ ≫ y) := by
    change along (A ◁ y) (LineClass.mk N hN) = _
    rw [hNc, along_pairing, whiskerLeft_fst, whiskerLeft_snd, toUnit_unique (snd A _) (toUnit _)]
  rw [hyc] at h
  have h' := congrArg (along (lift (lift (𝟙 A) (toUnit A ≫ y')) (toUnit A))) h
  simp only [along_mul, along_pairing, whiskerRight_fst, lift_fst_assoc, comp_toUnit_assoc,
    lift_fst, lift_snd, ← Hom.mul_def] at h'
  have hc : pairing Λ (toUnit A ≫ y') (toUnit A ≫ y) = 1 := by
    rw [← along_pairing]
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [eq_one_of_subsingleton (pairing Λ y' y), along_one]
  rw [hc, _root_.mul_one] at h'
  simp only [pairing, along_toUnit_comp, _root_.mul_one] at h' ⊢
  have hxy : 𝟙 A * (toUnit A ≫ (y * y')) = 𝟙 A * (toUnit A ≫ y') * (toUnit A ≫ y) := by
    simp only [MonObj.comp_mul, mul_comm, mul_left_comm]
  rw [hxy]
  rw [div_eq_iff_eq_mul] at h'
  rw [h']
  simp only [div_eq_mul_inv]
  ac_rfl

variable {B : Over (Spec (CommRingCat.of k))} [GrpObj B] [IsAbelianVariety B]

/-- Addition in the target is the tensor product of the bundles when the family pulls back to the
pairing of a class along a surjective homomorphism. -/
theorem classAt_mul_of_pairing {q : A ⟶ B} [IsMonHom q] (hq : Function.Surjective q.left)
    {P : RigidifiedLineBundle η[A] B} (Λ : A.left.LineClass)
    (hP : classAt P (fst A A) (snd A A ≫ q) = pairing Λ (fst A A) (snd A A))
    {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ A) (b b' : S ⟶ B) :
    classAt P a (b * b') = classAt P a b * classAt P a b' := by
  have hq' : ∀ {T : Over (Spec (CommRingCat.of k))} (c y : T ⟶ A),
      classAt P c (y ≫ q) = pairing Λ c y := fun c y => by
    have h := congrArg (along (lift c y)) hP
    simpa only [along_classAt, along_pairing, lift_fst, lift_snd, lift_snd_assoc] using h
  let X := A ⊗ (B ⊗ B)
  let a₀ : X ⟶ A := fst A (B ⊗ B)
  let b₀ : X ⟶ B := snd A (B ⊗ B) ≫ fst B B
  let b₁ : X ⟶ B := snd A (B ⊗ B) ≫ snd B B
  suffices h : classAt P a₀ (b₀ * b₁) = classAt P a₀ b₀ * classAt P a₀ b₁ by
    have := congrArg (along (lift a (lift b b'))) h
    simpa only [X, a₀, b₀, b₁, along_mul, along_classAt, comp_mul, lift_fst, lift_snd,
      lift_snd_assoc] using this
  have : IsIntegral A.left := IsAbelianVariety.isIntegral A
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  have : IsReduced B.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian B.hom
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : IsReduced (B ⊗ B).left := inferInstanceAs (IsReduced (Limits.pullback B.hom B.hom))
  have hw : (B ⊗ B).hom = (fst B B).left ≫ B.hom := (Over.w (fst B B)).symm
  have : LocallyOfFiniteType (B ⊗ B).hom := by
    rw [hw, Over.fst_left]
    infer_instance
  rw [← div_eq_one]
  refine eq_one_of_forall_rational_point η[A] _ ?_ fun s => ?_
  · simp only [along_div, along_mul, along_classAt, a₀, b₀, b₁, comp_mul, lift_fst,
      lift_snd_assoc, Category.id_comp]
    rw [← Hom.one_def, classAt_one_left, classAt_one_left, classAt_one_left, _root_.mul_one,
      div_self']
  · obtain ⟨y, hy⟩ := exists_point_comp_eq hq (s ≫ fst B B)
    obtain ⟨y', hy'⟩ := exists_point_comp_eq hq (s ≫ snd B B)
    simp only [along_div, along_mul, along_classAt, a₀, b₀, b₁, comp_mul, whiskerLeft_fst,
      whiskerLeft_snd_assoc, ← hy, ← hy']
    rw [toUnit_unique (snd A (𝟙_ _)) (toUnit _), ← comp_mul, ← MonObj.mul_comp, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, hq', hq', hq', div_eq_one]
    have h := congrArg (along (fst A (𝟙_ (Over (Spec (CommRingCat.of k))))))
      (pairing_mul_right_of_point Λ y y')
    simpa only [along_mul, along_pairing, Category.comp_id, comp_toUnit_assoc] using h

omit [GrpObj B] [IsAbelianVariety B] in
/-- **The Poincaré bundle.** For a finite group of rational points whose translations fix a class,
the quotient abelian variety carries a rigidified family with fibres in `Pic⁰`, with addition
corresponding to the tensor product, which pulls back to the pairing of the class. -/
theorem exists_poincareBundle (Λ : A.left.LineClass) {G : Type*} [Group G] [Finite G]
    (a : G →* (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A)) (ha : Function.Injective a)
    (hΛ : ∀ g, along (GrpObj.mulRight (a g)).hom Λ = Λ) :
    ∃ (B : Over (Spec (CommRingCat.of k))) (q : A ⟶ B) (_ : GrpObj B) (_ : IsCommMonObj B)
      (P : RigidifiedLineBundle η[A] B),
      Scheme.IsInvariantQuotient (translationAction a) q.left ∧ IsMonHom q ∧ IsAbelianVariety B ∧
        HasPicZeroFibres P.bundle.1 ∧
        (∀ (T : Over (Spec (CommRingCat.of k))) (f g : T ⟶ B),
          Nonempty ((P.pullback (f * g)).bundle.1 ≅
            Scheme.Modules.tensorObj (P.pullback f).bundle.1 (P.pullback g).bundle.1)) ∧
        classAt P (fst A A) (snd A A ≫ q) = pairing Λ (fst A A) (snd A A) := by
  have : IsIntegral A.left := IsAbelianVariety.isIntegral A
  obtain ⟨B, q, grp, comm, hq, hmon, hB⟩ := exists_quotientAbelianVariety a
  obtain ⟨N, hN, hNc⟩ := mk_surjective (pairing Λ (fst A A) (snd A A))
  obtain ⟨ρ⟩ : Nonempty ((Scheme.Modules.pullback (sectionAlong η[A] A).left).obj N ≅
      SheafOfModules.unit A.left.ringCatSheaf) := by
    have h : along (sectionAlong η[A] A) (LineClass.mk N hN) = 1 := by
      rw [hNc, along_pairing, sectionAlong, lift_fst, lift_snd, pairing, ← Hom.one_def,
        _root_.one_mul, Hom.one_def, along_toUnit_comp, _root_.one_mul, div_self']
    exact mk_eq_one_iff.1 h
  let L : RigidifiedLineBundle η[A] A := ⟨⟨N, hN⟩, ρ⟩
  have hS := surjective_app_snd_of_isIntegral η[A]
  obtain ⟨P, hP⟩ := RigidifiedLineBundle.exists_pullback_isomorphic hS hq
    (isFreeAction_translationAction a ha) L fun g => by
      refine (mk_eq_mk_iff.1 (?_ : LineClass.mk (L.pullback
        (translationOver (comp_hom_of_isInvariantQuotient hq) g)).bundle.1
          (hN.pullback _) = LineClass.mk N hN)).elim fun e => RigidifiedLineBundle.isomorphic_of_iso hS e
      change along (A ◁ translationOver _ g) (LineClass.mk N hN) = _
      rw [show translationOver (comp_hom_of_isInvariantQuotient hq) g =
        (GrpObj.mulRight (a g)).hom from Over.OverMorphism.ext rfl, hNc, along_pairing,
        whiskerLeft_fst, whiskerLeft_snd]
      simp only [pairing]
      congr 1
      · conv_rhs => rw [← hΛ g, along_along]
        simp only [mulRight_hom_eq, MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc, _root_.mul_assoc]
      · rw [← along_along, hΛ]
  obtain ⟨e, -⟩ := hP
  have hPq : classAt P (fst A A) (snd A A ≫ q) = pairing Λ (fst A A) (snd A A) := by
    rw [← mk_pullback_bundle, ← hNc]
    exact mk_eq_mk_iff.2 ⟨e⟩
  refine ⟨B, q, grp, comm, P, hq, hmon, hB, ?_, fun T f g => ?_, hPq⟩
  · have hη : η[A] ≫ q = η[B] := IsMonHom.one_hom q
    have h : along (A ◁ η[B]) (LineClass.mk P.bundle.1 P.bundle.2) = 1 := by
      rw [← hη, MonoidalCategory.whiskerLeft_comp, ← along_along]
      change along (A ◁ η[A]) (LineClass.mk _ (P.bundle.2.pullback (A ◁ q).left)) = 1
      rw [show LineClass.mk _ (P.bundle.2.pullback (A ◁ q).left) = LineClass.mk N hN from
        mk_eq_mk_iff.2 ⟨e⟩, hNc, along_pairing, whiskerLeft_fst, whiskerLeft_snd,
        toUnit_unique (snd A (𝟙_ _)) (toUnit _)]
      rw [pairing, along_toUnit_comp, _root_.mul_one, ← Hom.one_def, _root_.mul_one, div_self']
    exact ClassicalLanglands.hasPicZeroFibres_of_trivial_fibre
      (IsAbelianVariety.bijective_appTop B) P.bundle.2 η[B] (mk_eq_one_iff.1 h)
  · have h := classAt_mul_of_pairing hq.surjective Λ hPq (fst A T) (snd A T ≫ f) (snd A T ≫ g)
    rw [← comp_mul, ← mk_pullback_bundle, ← mk_pullback_bundle, ← mk_pullback_bundle] at h
    exact mk_eq_mk_iff.1 h

end AlgebraicGeometry
