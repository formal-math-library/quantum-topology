import Canon.Lemmas.ClassicalLanglands.Connection.Seesaw
import Canon.Lemmas.ClassicalLanglands.Connection.RationalPointTriviality
import Canon.Lemmas.ClassicalLanglands.Connection.TrivialLocus
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Nakayama

/-!
# A family of line bundles trivial only at the origin

Let `B` be a group scheme locally of finite type over an algebraically closed field of
characteristic zero, `A` a proper scheme with only constant functions and `M` a line bundle on
`A × B`. Suppose that the points along which `M` is trivial are closed under addition and that the
origin is the only rational one among them. Then the origin is the only point of any kind along
which `M` is trivial: a morphism `h : T ⟶ B` with `(1 × h)^*M` trivial is constant at the origin.

The image of such a point with values in a field is the origin, as a generator spreads over an
open part of the closure of the image. At the origin the ideal of the trivial locus is therefore
primary to the maximal ideal, and it is stable under the derivations given by the tangent vectors
which lie in the locus; in characteristic zero it is the maximal ideal.

## Main results

* `AlgebraicGeometry.apply_eq_of_trivialAlong_field`: points with values in fields.
* `AlgebraicGeometry.maximalIdeal_le_ker_of_trivialAlong`: the ideal at the origin.
* `AlgebraicGeometry.eq_one_of_trivialAlong`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite TopologicalSpace
  DerivedGeometry ClassicalLanglands TrivSqZeroExt Limits

open scoped DualNumber

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A B T T' : Over (Spec (CommRingCat.of k))}

/-- The pullback of `M` along `1 × f` is trivial. -/
abbrev TrivialAlong (M : (A ⊗ B).left.Modules) (f : T ⟶ B) : Prop :=
  Nonempty ((Scheme.Modules.pullback (A ◁ f).left).obj M ≅
    SheafOfModules.unit (A ⊗ T).left.ringCatSheaf)

variable {M : (A ⊗ B).left.Modules}

/-- Triviality along a point passes to the points through it. -/
theorem TrivialAlong.comp {f : T ⟶ B} (h : TrivialAlong M f) (g : T' ⟶ T) :
    TrivialAlong M (g ≫ f) := by
  obtain ⟨e⟩ := h
  exact ⟨(Scheme.Modules.pullbackPullbackIso
    (show (A ◁ g).left ≫ (A ◁ f).left = (A ◁ (g ≫ f)).left by
      rw [← Over.comp_left, whiskerLeft_comp]) M).symm ≪≫
    (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _⟩

/-- Triviality along a composite is triviality of the pulled back module. -/
theorem trivialAlong_pullback_iff (g : T' ⟶ T) (f : T ⟶ B) :
    TrivialAlong ((Scheme.Modules.pullback (A ◁ f).left).obj M) g ↔ TrivialAlong M (g ≫ f) := by
  let e := Scheme.Modules.pullbackPullbackIso
    (show (A ◁ g).left ≫ (A ◁ f).left = (A ◁ (g ≫ f)).left by
      rw [← Over.comp_left, whiskerLeft_comp]) M
  exact ⟨fun ⟨a⟩ => ⟨e.symm ≪≫ a⟩, fun ⟨a⟩ => ⟨e ≪≫ a⟩⟩

variable [GrpObj B]

/-- Triviality along the unit gives triviality along every constant point at the origin. -/
theorem TrivialAlong.one (h : TrivialAlong M η[B]) : TrivialAlong M (1 : T ⟶ B) :=
  Hom.one_def (M := B) (X := T) ▸ h.comp (toUnit T)

variable [IsAlgClosed k] [LocallyOfFiniteType B.hom] [IsProper A.hom]
  (hA : Function.Bijective A.hom.appTop) (hM : Scheme.Modules.IsInvertible M)

include hA hM

set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- A point with values in a field along which `M` is trivial lies over the origin, if this holds
for the rational points. -/
theorem apply_eq_of_trivialAlong_field (hzero : ∀ y : 𝟙_ _ ⟶ B, TrivialAlong M y → y = η[B])
    {K : Type u} [Field K] [Algebra k K]
    (h : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ B) (ht : TrivialAlong M h)
    (x : ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left) :
    h.left x = (η[B]).left (IsLocalRing.closedPoint k) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show h.left x ∈ (⊤ : B.left.Opens) from trivial)
  have : Subsingleton ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let := chartAlgebra B U
  obtain ⟨ψ, hψ⟩ := exists_affineChart_factor hU h fun x' => Subsingleton.elim x x' ▸ hxU
  -- the closure of the image in the chart
  let p : Ideal (chartRing B U) := RingHom.ker ψ.hom.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  let C : CommAlgCat.{u} k := CommAlgCat.of k (chartRing B U ⧸ p)
  let Y := (algSpec (CommRingCat.of k)).obj (op C)
  let π : chartRing B U →ₐ[k] C := Ideal.Quotient.mkₐ k p
  let ψ' : C →ₐ[k] K := Ideal.Quotient.liftₐ p ψ.hom fun _ ha => RingHom.mem_ker.1 ha
  let j : Y ⟶ B := specMap π ≫ affineChart hU
  let g : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y := specMap ψ'
  have hgj : g ≫ j = h := by
    rw [← hψ]
    change specMap ψ' ≫ specMap π ≫ affineChart hU = _
    rw [← Category.assoc, ← specMap_comp]
    rfl
  have : LocallyOfFiniteType Y.hom := by
    have : LocallyOfFiniteType (specMap π).left :=
      show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom π.toRingHom)) from
        have : IsClosedImmersion (Spec.map (CommRingCat.ofHom π.toRingHom)) :=
          IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
        inferInstance
    rw [← Over.w j]
    change LocallyOfFiniteType (((specMap π).left ≫ (affineChart hU).left) ≫ B.hom)
    infer_instance
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  let y : Y.left := g.left (IsLocalRing.closedPoint K)
  -- the local ring at the generic point is a field inside `K`
  have hy : y.asIdeal = ⊥ := by
    change Ideal.comap ψ'.toRingHom (IsLocalRing.maximalIdeal K) = ⊥
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
      ← RingHom.injective_iff_ker_eq_bot]
    exact RingHom.lift_injective_of_ker_le_ideal p (fun _ ha => ha) le_rfl
  have hfield : IsField (stalkRing Y y) := by
    let y' : PrimeSpectrum C := y
    let : Algebra C ((Spec.structureSheaf C).presheaf.stalk y') :=
      StructureSheaf.stalkAlgebra C y'
    have : IsLocalization.AtPrime ((Spec.structureSheaf C).presheaf.stalk y') y'.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk C y'
    have : IsLocalRing ((Spec.structureSheaf C).presheaf.stalk y') :=
      inferInstanceAs (IsLocalRing (Y.left.presheaf.stalk y))
    change IsField ((Spec.structureSheaf C).presheaf.stalk y')
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal y'.asIdeal, show y'.asIdeal = ⊥ from hy,
      Ideal.map_bot]
  let := hfield.toField
  obtain ⟨u, -, hu⟩ := exists_stalkPoint_factor (z := y) (S := CommAlgCat.of k K) g rfl
  let MY := (Scheme.Modules.pullback (A ◁ j).left).obj M
  have htriv : TrivialAlong MY (stalkPoint Y y) := by
    refine nonempty_iso_unit_of_pullback_field hA (K := stalkRing Y y) (F := CommAlgCat.of k K)
      (CommAlgCat.ofHom u) ((hM.pullback _).pullback _) ?_
    rw [← hgj, ← hu] at ht
    exact (trivialAlong_pullback_iff _ _).2 ((trivialAlong_pullback_iff _ _).2 ht)
  obtain ⟨W, hyW, e, he⟩ := exists_isGenerator_preimage hA (hM.pullback _) htriv
  -- every closed point of that open is carried to the origin
  have hclosed : (W : Set Y.left) ∩ closedPoints Y.left ⊆
      j.left ⁻¹' {(η[B]).left (IsLocalRing.closedPoint k)} := by
    rintro c ⟨hcW, hc⟩
    let b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y :=
      Over.homMk (pointOfClosedPoint Y.hom c hc) (pointOfClosedPoint_comp _ _ _)
    have hb : ∀ s, b.left s = c := fun s => pointOfClosedPoint_apply _ _ _ s
    have htop : (⊤ : (A ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.Opens) ≤
        (A ◁ b).left ⁻¹ᵁ ((snd A Y).left ⁻¹ᵁ W) := fun s _ => by
      change (snd A Y).left ((A ◁ b).left s) ∈ W
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_snd, Over.comp_left,
        Scheme.Hom.comp_apply, hb]
      exact hcW
    have hgen : Scheme.Modules.IsGenerator ((Scheme.Modules.pullback (A ◁ b).left).obj MY)
        (((Scheme.Modules.pullback (A ◁ b).left).obj MY).res htop
          (Scheme.Modules.pullbackSectionHom (A ◁ b).left MY le_rfl e)) :=
      (he.pullbackSection _ (hM.pullback _).isQuasicoherent).res htop
    obtain ⟨φ, -⟩ := hgen.exists_iso_unit
    have hbj : b ≫ j = η[B] := hzero _ ((trivialAlong_pullback_iff b j).1 ⟨φ⟩)
    change j.left c ∈ ({_} : Set B.left)
    rw [Set.mem_singleton_iff, ← hb (IsLocalRing.closedPoint k), ← Scheme.Hom.comp_apply,
      ← Over.comp_left, hbj]
  have he₀ : IsClosed ({(η[B]).left (IsLocalRing.closedPoint k)} : Set B.left) :=
    ((pointEquivClosedPoint B.hom) ⟨(η[B]).left, Over.w η[B]⟩).2
  have hmem : y ∈ j.left ⁻¹' {(η[B]).left (IsLocalRing.closedPoint k)} := by
    refine closure_minimal hclosed (he₀.preimage j.left.continuous) ?_
    rw [JacobsonSpace.closure_inter_closedPoints_eq_closure (S := (W : Set Y.left))
      W.2.isLocallyClosed]
    exact subset_closure hyW
  rw [← hgj, Over.comp_left, Scheme.Hom.comp_apply, Subsingleton.elim x (IsLocalRing.closedPoint K)]
  exact hmem

omit hA hM [IsAlgClosed k] [LocallyOfFiniteType B.hom] in
set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- The origin as a point of its local ring: evaluation there. -/
theorem exists_originPoint {z : B.left} (hz : (η[B]).left (IsLocalRing.closedPoint k) = z) :
    ∃ π : stalkRing B z →ₐ[k] k, IsLocalHom π.toRingHom ∧
      specMap π ≫ stalkPoint B z = 1 ∧
      (∀ (S : CommAlgCat.{u} k) (ψ : k →ₐ[k] S), specMap (ψ.comp π) ≫ stalkPoint B z = 1) ∧
      (∀ a ∈ IsLocalRing.maximalIdeal (stalkRing B z), π a = 0) ∧
      ∀ a, a - algebraMap k (stalkRing B z) (π a) ∈ IsLocalRing.maximalIdeal (stalkRing B z) := by
  let o : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ B := 1
  have ho : o.left (IsLocalRing.closedPoint k) = z := by
    have e : o = toUnit _ ≫ η[B] := Hom.one_def
    rw [e, Over.comp_left, Scheme.Hom.comp_apply, ← hz]
    congr 1
  obtain ⟨π, hπloc, hπ⟩ := exists_stalkPoint_factor (z := z) (S := CommAlgCat.of k k) o ho
  refine ⟨π, hπloc, hπ, fun S ψ => ?_, fun a ha => ?_, fun a h => ?_⟩
  · rw [specMap_comp, Category.assoc, hπ]
    exact MonObj.comp_one _
  · by_contra h
    exact ha (hπloc.map_nonunit a (isUnit_iff_ne_zero.2 h))
  · refine (h.map π).ne_zero ?_
    rw [map_sub, AlgHom.commutes]
    exact sub_self _

omit hA hM [IsAlgClosed k] [LocallyOfFiniteType B.hom] in
set_option maxHeartbeats 2000000 in
-- morphisms into products are slow to unify
/-- Translation by a tangent vector at the origin, on the local ring at the origin. -/
theorem exists_translationLift {z : B.left} {π : stalkRing B z →ₐ[k] k}
    (hπloc : IsLocalHom π.toRingHom)
    (hπ : ∀ (S : CommAlgCat.{u} k) (ψ : k →ₐ[k] S), specMap (ψ.comp π) ≫ stalkPoint B z = 1)
    (v : stalkRing B z →ₐ[k] k[ε]) (hv : (fstHom k k k).comp v = π) :
    ∃ Φ : stalkRing B z →ₐ[k] (stalkRing B z)[ε], (∀ b, (Φ b).fst = b) ∧
      (∀ b, π (Φ b).snd = (v b).snd) ∧
      specMap Φ ≫ stalkPoint B z =
        (specMap (TrivSqZeroExt.inlAlgHom k (stalkRing B z) (stalkRing B z)) ≫ stalkPoint B z) *
          (specMap ((dualNumberMap (Algebra.ofId k (stalkRing B z))).comp v) ≫ stalkPoint B z) := by
  let R := stalkRing B z
  let s := stalkPoint B z
  let ι₁ : R →ₐ[k] R[ε] := TrivSqZeroExt.inlAlgHom k R R
  let ι₂ : k[ε] →ₐ[k] R[ε] := dualNumberMap (Algebra.ofId k R)
  let P : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R[ε])) ⟶ B :=
    (specMap ι₁ ≫ s) * (specMap (ι₂.comp v) ≫ s)
  have hfstι : (fstHom k R R).comp ι₂ = (Algebra.ofId k R).comp (fstHom k k k) :=
    AlgHom.ext fun b => by simp [ι₂, dualNumberMap]
  have hPfst : specMap (fstHom k R R) ≫ P = s := by
    rw [MonObj.comp_mul, ← Category.assoc, ← specMap_comp, ← Category.assoc, ← specMap_comp,
      ← AlgHom.comp_assoc, hfstι, AlgHom.comp_assoc, hv, hπ, _root_.mul_one,
      show (fstHom k R R).comp ι₁ = AlgHom.id k R from AlgHom.ext fun b => by simp [ι₁]]
    exact (congrArg (· ≫ s) ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _)
  have := DualNumber.isLocalRing_of_isLocalRing R
  have hPz : P.left (IsLocalRing.closedPoint (CommAlgCat.of k R[ε])) = z := by
    have : IsLocalHom (fstHom k R R).toRingHom := ⟨fun b hb =>
      TrivSqZeroExt.isUnit_iff_isUnit_fst.2 hb⟩
    have hcl : (specMap (fstHom k R R)).left (IsLocalRing.closedPoint R) =
        IsLocalRing.closedPoint (CommAlgCat.of k R[ε]) :=
      IsLocalRing.comap_closedPoint (fstHom k R R).toRingHom
    rw [← hcl, ← Scheme.Hom.comp_apply, ← Over.comp_left, hPfst]
    exact Scheme.fromSpecStalk_closedPoint
  obtain ⟨Φ, hΦloc, hΦ⟩ := exists_stalkPoint_factor (z := z) (S := CommAlgCat.of k R[ε]) P hPz
  have hfst : ∀ b, (Φ b).fst = b := by
    have : IsLocalHom ((fstHom k R R).comp Φ).toRingHom := ⟨fun b hb => hΦloc.map_nonunit b
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 hb)⟩
    have : IsLocalHom (AlgHom.id k R).toRingHom := ⟨fun b hb => hb⟩
    have e : (fstHom k R R).comp Φ = AlgHom.id k R := by
      refine stalkPoint_hom_ext (S := R) _ _ ?_
      rw [specMap_comp, Category.assoc, hΦ, hPfst]
      exact ((congrArg (· ≫ s) ((algSpec (CommRingCat.of k)).map_id _)).trans
        (Category.id_comp _)).symm
    exact fun b => DFunLike.congr_fun e b
  refine ⟨Φ, hfst, ?_, hΦ⟩
  have := DualNumber.isLocalRing_of_isLocalRing k
  let πε : R[ε] →ₐ[k] k[ε] := dualNumberMap π
  have : IsLocalHom (πε.comp Φ).toRingHom := ⟨fun b hb => hπloc.map_nonunit b <| by
    have h := TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hb
    simpa [πε, dualNumberMap, hfst] using h⟩
  have : IsLocalHom v.toRingHom := ⟨fun b hb => hπloc.map_nonunit b <| by
    rw [← hv]
    exact TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hb⟩
  have e : πε.comp Φ = v := by
    refine stalkPoint_hom_ext (S := CommAlgCat.of k k[ε]) _ _ ?_
    rw [specMap_comp, Category.assoc, hΦ, MonObj.comp_mul, ← Category.assoc, ← specMap_comp,
      ← Category.assoc, ← specMap_comp,
      show πε.comp ι₁ = (TrivSqZeroExt.inlAlgHom k k k).comp π from
        AlgHom.ext fun b => TrivSqZeroExt.ext (by simp [πε, ι₁, dualNumberMap])
          (by simp [πε, ι₁, dualNumberMap]),
      hπ, _root_.one_mul, ← AlgHom.comp_assoc,
      show πε.comp ι₂ = AlgHom.id k k[ε] from AlgHom.ext fun b =>
        TrivSqZeroExt.ext (by simp [πε, ι₂, dualNumberMap]) (by simp [πε, ι₂, dualNumberMap]),
      AlgHom.id_comp]
  intro b
  have h := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e b)
  simpa [πε, dualNumberMap] using h

omit hA hM [IsAlgClosed k] in
/-- Functionals killing `1` and `m²` are tangent vectors at the origin. -/
theorem exists_dualNumber_lift {R : CommAlgCat.{u} k} [IsLocalRing R] (π : R →ₐ[k] k)
    (hsub : ∀ a, a - algebraMap k R (π a) ∈ IsLocalRing.maximalIdeal R) (l : R →ₗ[k] k)
    (h1 : l 1 = 0)
    (hsq : ∀ x ∈ IsLocalRing.maximalIdeal R, ∀ y ∈ IsLocalRing.maximalIdeal R, l (x * y) = 0) :
    ∃ v : R →ₐ[k] k[ε], (fstHom k k k).comp v = π ∧ ∀ a, (v a).snd = l a := by
  refine ⟨{ toFun := fun b => inl (π b) + inr (l b)
            map_one' := TrivSqZeroExt.ext (by simp) (by simp [h1])
            map_mul' := fun b c => ?_
            map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
            map_add' := fun b c => TrivSqZeroExt.ext (by simp) (by simp)
            commutes' := fun t => TrivSqZeroExt.ext (by simp [algebraMap_eq_inl']) (by
              simp [Algebra.algebraMap_eq_smul_one, h1]) },
    AlgHom.ext fun b => by simp, fun b => by simp⟩
  have e : b * c = π b • c + π c • b - (π b * π c) • (1 : R) +
      (b - algebraMap k R (π b)) * (c - algebraMap k R (π c)) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  have h : l (b * c) = π b * l c + π c * l b := by
    conv_lhs => rw [e]
    rw [map_add, map_sub, map_add, map_smul, map_smul, map_smul, h1, hsq _ (hsub b) _ (hsub c)]
    simp
  refine TrivSqZeroExt.ext (by simp) ?_
  simp [h, mul_comm]

set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- An ideal at the origin over whose quotient `M` is trivial is primary to the maximal ideal. -/
theorem maximalIdeal_le_radical_of_trivialAlong
    (hzero : ∀ y : 𝟙_ _ ⟶ B, TrivialAlong M y → y = η[B]) {z : B.left}
    (hz : (η[B]).left (IsLocalRing.closedPoint k) = z) (I : Ideal (stalkRing B z))
    (hI : TrivialAlong M (specMap (Ideal.Quotient.mkₐ k I) ≫ stalkPoint B z)) :
    IsLocalRing.maximalIdeal (stalkRing B z) ≤ I.radical := by
  intro a ha
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro q ⟨hIq, hq⟩
  let R := stalkRing B z
  let K : Type u := FractionRing (R ⧸ q)
  let σ : R →ₐ[k] K := (IsScalarTower.toAlgHom k (R ⧸ q) K).comp (Ideal.Quotient.mkₐ k q)
  have hσ : TrivialAlong M (specMap σ ≫ stalkPoint B z) := by
    rw [show σ = (Ideal.Quotient.liftₐ I σ fun b hb => by
        change algebraMap (R ⧸ q) K (Ideal.Quotient.mk q b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (hIq hb), map_zero]).comp (Ideal.Quotient.mkₐ k I) from
          AlgHom.ext fun _ => rfl,
      specMap_comp, Category.assoc]
    exact hI.comp _
  have himage := apply_eq_of_trivialAlong_field hA hM hzero _ hσ (IsLocalRing.closedPoint K)
  have hpre : (specMap σ).left (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint R := by
    refine (B.left.fromSpecStalk z).isEmbedding.injective ?_
    rw [Over.comp_left, Scheme.Hom.comp_apply, hz] at himage
    exact himage.trans Scheme.fromSpecStalk_closedPoint.symm
  have hmem : a ∈ Ideal.comap σ.toRingHom (IsLocalRing.maximalIdeal K) :=
    (congrArg PrimeSpectrum.asIdeal hpre).ge ha
  rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.1 (IsFractionRing.injective (R ⧸ q) K
    (hmem.trans (map_zero _).symm))

variable [CharZero k] (hone : TrivialAlong M η[B])
  (hzero : ∀ y : 𝟙_ _ ⟶ B, TrivialAlong M y → y = η[B])
  (hmul : ∀ (T : Over (Spec (CommRingCat.of k))) (f g : T ⟶ B),
    TrivialAlong M f → TrivialAlong M g → TrivialAlong M (f * g))

include hone hzero hmul

set_option maxHeartbeats 2000000 in
-- morphisms into products are slow to unify
/-- The maximal ideal at the origin vanishes in every algebra over the local ring over which `M`
is trivial. -/
theorem maximalIdeal_le_ker_of_trivialAlong {z : B.left}
    (hz : (η[B]).left (IsLocalRing.closedPoint k) = z) {S : CommAlgCat.{u} k}
    (φ : stalkRing B z →ₐ[k] S) (hφ : TrivialAlong M (specMap φ ≫ stalkPoint B z)) :
    IsLocalRing.maximalIdeal (stalkRing B z) ≤ RingHom.ker φ.toRingHom := by
  classical
  let Y : CommAlgCat.{u} k → Over (Spec (CommRingCat.of k)) := fun S =>
    (algSpec (CommRingCat.of k)).obj (op S)
  let R := stalkRing B z
  let s := stalkPoint B z
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (B.left.presheaf.stalk z))
  obtain ⟨π, hπloc, -, hone', hker, hsub⟩ := exists_originPoint hz
  -- the ideal of the trivial locus
  let f : (A ⊗ Y R).left ⟶ Spec (CommRingCat.of R) := (snd A (Y R)).left
  have hflatA : Flat A.hom := inferInstance
  have : IsProper f :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom (Y R).hom)
      inferInstance
  have : Flat f :=
    MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback A.hom (Y R).hom) hflatA
  let MR := (Scheme.Modules.pullback (A ◁ s).left).obj M
  let κ : CommAlgCat.{u} k := CommAlgCat.of k (IsLocalRing.ResidueField R)
  let r : R →ₐ[k] κ := IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R)
  have hr : (Algebra.ofId k κ).comp π = r := AlgHom.ext fun a => Eq.symm <| by
    refine sub_eq_zero.1 ((map_sub (IsLocalRing.residue R) a (algebraMap k R (π a))).symm.trans ?_)
    rw [IsLocalRing.residue_eq_zero_iff]
    exact hsub a
  obtain ⟨I, hIm, hI₁, hI₂⟩ := Scheme.Modules.exists_trivialLocus (R := CommRingCat.of R)
    (M := MR) (f := f) (hM.pullback _)
    (Scheme.Modules.isFlatOverSpec_of_isInvertible f (hM.pullback _))
    (isPullback_whiskerLeft_left (A := A) (specMap r))
    ((trivialAlong_pullback_iff (specMap r) s).2 (by rw [← hr, hone']; exact hone.one))
    (bijective_baseToSections_snd hA κ)
  have hle : ∀ (S : CommAlgCat.{u} k) (φ : R →ₐ[k] S), TrivialAlong M (specMap φ ≫ s) →
      ∀ b : R, b ∈ I → φ b = 0 := fun S φ hφ b hb => by
    let := φ.toRingHom.toAlgebra
    refine RingHom.mem_ker.1 (?_ : b ∈ RingHom.ker (algebraMap R S))
    exact hI₂ (CommRingCat.of S) _ _ _ (isPullback_whiskerLeft_left (A := A) (specMap φ))
      (bijective_baseToSections_snd hA S).1 ((trivialAlong_pullback_iff (specMap φ) s).2 hφ) hb
  suffices h : IsLocalRing.maximalIdeal R ≤ I from
    fun b hb => RingHom.mem_ker.2 (hle S φ hφ b (h hb))
  let mkI : R →ₐ[k] R ⧸ I := Ideal.Quotient.mkₐ k I
  have htrivI : TrivialAlong M (specMap mkI ≫ s) := (trivialAlong_pullback_iff (specMap mkI) s).1
    (hI₁ _ _ _ (isPullback_whiskerLeft_left (A := A) (specMap mkI)))
  -- so it suffices that it contains the maximal ideal up to squares
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R)
    (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) fun a ha => ?_
  by_contra hna
  let J : Ideal R := I ⊔ IsLocalRing.maximalIdeal R • IsLocalRing.maximalIdeal R
  let N : Submodule k R := J.restrictScalars k ⊔ Submodule.span k {1}
  have haN : a ∉ N := fun h => by
    obtain ⟨i, hi, c, hc, hic⟩ := Submodule.mem_sup.1 h
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have hi' : π i = 0 := hker i (sup_le hIm Ideal.mul_le_right hi)
    have h0 : π (i + t • 1) = 0 := hic ▸ hker _ ha
    rw [map_add, hi', map_smul, map_one, zero_add, smul_eq_mul, _root_.mul_one] at h0
    rw [h0, zero_smul, add_zero] at hic
    exact hna (hic ▸ hi)
  obtain ⟨l, hla, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem haN inferInstance
  have hlN : ∀ x ∈ N, l x = 0 := fun x hx =>
    (Submodule.mem_bot k).1 (hl ▸ Submodule.mem_map_of_mem hx)
  have hl1 : l 1 = 0 := hlN 1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨v, hvfst, hvsnd⟩ := exists_dualNumber_lift π hsub l hl1 fun x hx y hy =>
    hlN _ (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.smul_mem_smul hx hy)))
  have hv : ∀ b ∈ I, v b = 0 := fun b hb => TrivSqZeroExt.ext
    ((DFunLike.congr_fun hvfst b).trans (hker b (hIm hb)))
    ((hvsnd b).trans (hlN b (Submodule.mem_sup_left (Submodule.mem_sup_left hb))))
  obtain ⟨Φ, hΦfst, hΦv, hΦ⟩ := exists_translationLift hπloc hone' v hvfst
  -- the translation preserves the ideal
  have hstable : ∀ b ∈ I, (Φ b).snd ∈ I := by
    intro b hb
    let Ψ : R →ₐ[k] (R ⧸ I)[ε] := (dualNumberMap mkI).comp Φ
    let v' : R ⧸ I →ₐ[k] k[ε] := Ideal.Quotient.liftₐ I v hv
    have hΨ : TrivialAlong M (specMap Ψ ≫ s) := by
      rw [specMap_comp, Category.assoc, hΦ, MonObj.comp_mul, ← Category.assoc, ← specMap_comp,
        ← Category.assoc, ← specMap_comp,
        show (dualNumberMap mkI).comp (TrivSqZeroExt.inlAlgHom k R R) =
            (TrivSqZeroExt.inlAlgHom k (R ⧸ I) (R ⧸ I)).comp mkI from
          AlgHom.ext fun c => TrivSqZeroExt.ext (by simp [dualNumberMap])
            (by simp [dualNumberMap]),
        show (dualNumberMap mkI).comp ((dualNumberMap (Algebra.ofId k R)).comp v) =
            (((dualNumberMap mkI).comp (dualNumberMap (Algebra.ofId k R))).comp v').comp mkI from
          AlgHom.ext fun _ => rfl]
      refine hmul _ _ _ ?_ ?_ <;> rw [specMap_comp, Category.assoc] <;> exact htrivI.comp _
    have h := congrArg TrivSqZeroExt.snd (hle (CommAlgCat.of k (R ⧸ I)[ε]) Ψ hΨ b hb)
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [Ψ, dualNumberMap, mkI] using h)
  -- the derivative of the least power of `a` in the ideal
  have hunit : IsUnit (Φ a).snd := by
    by_contra h
    exact hla ((hvsnd a).symm.trans ((hΦv a).symm.trans (hker _ h)))
  have hne : ∃ N, a ^ N ∈ I :=
    maximalIdeal_le_radical_of_trivialAlong hA hM hzero hz I htrivI ha
  have hN : Nat.find hne ≠ 0 := fun h => by
    have h1 := Nat.find_spec hne
    rw [h, pow_zero] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 (hIm h1))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have h := hstable _ (Nat.find_spec hne)
  rw [hm, map_pow, TrivSqZeroExt.snd_pow, hΦfst, Nat.pred_succ, nsmul_eq_mul, smul_eq_mul] at h
  have hu : IsUnit ((m.succ : ℕ) : R) := by
    have h := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 m.succ_ne_zero : (m.succ : k) ≠ 0)).map
      (algebraMap k R)
    rwa [map_natCast] at h
  exact Nat.find_min hne (hm ▸ m.lt_succ_self)
    ((Ideal.mul_unit_mem_iff_mem _ hunit).1 ((Ideal.unit_mul_mem_iff_mem _ hu).1 h))

set_option maxHeartbeats 2000000 in
-- morphisms into products are slow to unify
/-- **The trivial locus is the origin**: `M` is trivial along no other point. -/
theorem eq_one_of_trivialAlong (h : T ⟶ B) (ht : TrivialAlong M h) : h = 1 := by
  classical
  let Y : CommAlgCat.{u} k → Over (Spec (CommRingCat.of k)) := fun S =>
    (algSpec (CommRingCat.of k)).obj (op S)
  let z := (η[B]).left (IsLocalRing.closedPoint k)
  -- reduction to affine parameters
  suffices key : ∀ (S : CommAlgCat.{u} k) (g : Y S ⟶ B), TrivialAlong M g → g = 1 by
    refine Over.OverMorphism.ext
      (Scheme.Cover.hom_ext (Scheme.openCoverOfIsOpenCover T.left
        (fun V : T.left.affineOpens => (V : T.left.Opens)) (iSup_affineOpens_eq_top T.left)) _ _
        fun V => ?_)
    have e₁ : affineChart V.2 ≫ h = affineChart V.2 ≫ 1 := by
      rw [key _ _ (ht.comp (affineChart V.2)), MonObj.comp_one]
    have e : V.2.fromSpec ≫ h.left = V.2.fromSpec ≫ (1 : T ⟶ B).left :=
      congrArg CommaMorphism.left e₁
    exact (cancel_epi V.2.isoSpec.inv).1 (by simpa using e)
  intro S g hg
  -- all points go to the origin
  have hpt : ∀ x : (Y S).left, g.left x = z := fun x => by
    let x' : PrimeSpectrum S := x
    let K : Type u := x'.asIdeal.ResidueField
    let χ : S →ₐ[k] K := IsScalarTower.toAlgHom k S K
    have hx : (specMap χ).left (IsLocalRing.closedPoint K) = x := by
      refine PrimeSpectrum.ext ?_
      change Ideal.comap (algebraMap S K) (IsLocalRing.maximalIdeal K) = _
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
        Ideal.ker_algebraMap_residueField]
    have h' := apply_eq_of_trivialAlong_field hA hM hzero (specMap χ ≫ g) (hg.comp (specMap χ))
      (IsLocalRing.closedPoint K)
    rw [Over.comp_left, Scheme.Hom.comp_apply] at h'
    exact (congrArg g.left hx.symm).trans h'
  -- so it factors through the local ring at the origin
  obtain ⟨U, hU, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : B.left.Opens) from trivial)
  let := chartAlgebra B U
  obtain ⟨ψ, hψ⟩ := exists_affineChart_factor hU g fun x => (hpt x).symm ▸ hzU
  obtain ⟨γ, hγ⟩ := exists_affineChart_factor hU (stalkPoint B z) fun y => by
    have hy : B.left.fromSpecStalk z y ∈ {q | q ⤳ z} := by
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨y, rfl⟩
    exact Specializes.mem_open hy U.2 hzU
  have hgerm : CommRingCat.ofHom γ.hom.toRingHom = B.left.presheaf.germ U z hzU := by
    refine Spec.map_injective ((cancel_mono hU.fromSpec).1 ?_)
    exact (congrArg CommaMorphism.left hγ).trans (hU.fromSpecStalk_eq_fromSpecStalk hzU).symm
  let := (B.left.presheaf.germ U z hzU).hom.toAlgebra
  have : IsLocalization.AtPrime (B.left.presheaf.stalk z) (hU.primeIdealOf ⟨z, hzU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨z, hzU⟩
  have hunits : ∀ c : (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl, IsUnit (ψ.hom c.1) := by
    intro c
    by_contra hc
    obtain ⟨m, hm, hcm⟩ := exists_max_ideal_of_mem_nonunits hc
    let x : PrimeSpectrum S := ⟨m, hm.isPrime⟩
    have hx : ((algSpec (CommRingCat.of k)).map ψ.op).left x = hU.primeIdealOf ⟨z, hzU⟩ := by
      refine hU.fromSpec.isOpenEmbedding.injective ?_
      rw [hU.fromSpec_primeIdealOf ⟨z, hzU⟩]
      exact (congrArg (fun q : Y S ⟶ B => q.left x) hψ).trans (hpt x)
    exact c.2 ((congrArg PrimeSpectrum.asIdeal hx).le hcm)
  let φ₀ : B.left.presheaf.stalk z →+* S :=
    IsLocalization.lift (M := (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl)
      (g := ψ.hom.toRingHom) hunits
  have hφ₀ : ∀ c, φ₀ (γ.hom c) = ψ.hom c := fun c => by
    rw [show γ.hom c = algebraMap _ (B.left.presheaf.stalk z) c from
      ConcreteCategory.congr_hom hgerm c]
    exact IsLocalization.lift_eq hunits c
  let φ : stalkRing B z →ₐ[k] S :=
    { φ₀ with
      commutes' := fun t => by
        rw [← γ.hom.commutes t]
        exact (hφ₀ _).trans (ψ.hom.commutes t) }
  have hφg : specMap φ ≫ stalkPoint B z = g := by
    rw [← hγ, ← hψ, ← Category.assoc, ← Functor.map_comp]
    congr 2
    exact congrArg Quiver.Hom.op (CommAlgCat.hom_ext (AlgHom.ext hφ₀))
  -- where the maximal ideal vanishes
  have hle := maximalIdeal_le_ker_of_trivialAlong hA hM hone hzero hmul rfl φ (hφg.symm ▸ hg)
  obtain ⟨π, -, -, hone', -, hsub⟩ := exists_originPoint (B := B) (z := z) rfl
  have hφπ : φ = (Algebra.ofId k S).comp π := AlgHom.ext fun a => by
    have h := RingHom.mem_ker.1 (hle (hsub a))
    rw [map_sub, sub_eq_zero] at h
    exact h.trans (φ.commutes _)
  rw [← hφg, hφπ]
  exact hone' S _

end AlgebraicGeometry
