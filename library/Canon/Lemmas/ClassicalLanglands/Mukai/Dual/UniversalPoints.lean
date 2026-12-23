import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Properties
import Canon.Lemmas.ClassicalLanglands.Mukai.AffineTranslate
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.DimensionLower
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.FibrewiseVanishing
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.PoincareBundle
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.Universal
import Canon.Lemmas.ClassicalLanglands.Mukai.TranslationKernel

/-!
# The rational points of the dual abelian variety

For a line bundle fixed by finitely many translations only, the quotient of `A` by these
translations, with the descent of the pairing of the bundle, has the dimension of `A` and its
rational points are in bijection with `Pic⁰(A)`. Injectivity holds by the choice of the group;
if a class in `Pic⁰(A)` were missed, the pairing twisted by its inverse would have no cohomology
on any of the fibres `A × y`, hence none on `1 × A`, where it is trivial
(Mumford, Abelian varieties, §8, Theorem 1).

## Main results

* `AlgebraicGeometry.exists_poincareBundle_surjective_on_points`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj TopologicalSpace
  Opposite

noncomputable section

namespace AlgebraicGeometry

open Scheme Modules Scheme.LineClass Autoduality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Dimension

attribute [local instance] specializationOrder

/-- A closed surjection does not raise the dimension. -/
theorem topologicalKrullDim_le_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]
    [UniversallyClosed f] : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  refine iSup_le fun p ↦ ?_
  suffices ∃ q : LTSeries X, q.length = p.length ∧ f q.head = p.head by
    obtain ⟨q, hq, -⟩ := this
    exact le_iSup_of_le q (by rw [hq])
  induction p using RelSeries.inductionOn with
  | singleton y =>
    obtain ⟨x, hx⟩ := f.surjective y
    exact ⟨RelSeries.singleton _ x, rfl, hx⟩
  | cons p y hy ih =>
    obtain ⟨q, hq, hqh⟩ := ih
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.1 (show y < p.head from hy)
    obtain ⟨x, hx, hxy⟩ := f.isClosedMap.specializingMap
      (show f q.head ⤳ y from hqh.symm ▸ hle)
    have hlt : x < q.head := lt_of_le_of_ne (show x ≤ q.head from hx)
      fun h ↦ hne (hxy.symm.trans ((congrArg f h).trans hqh))
    exact ⟨q.cons x hlt, by simp [hq], by simpa using hxy⟩

end Dimension

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The class on `A` of a member of `Pic⁰` pulls back along the addition to its exterior square. -/
theorem IsPicZero.along_mul_eq {L : (A ⊗ 𝟙_ _).left.Modules} (hL : L.IsInvertible)
    (h : IsPicZero A L) :
    along μ[A] (along (lift (𝟙 A) (toUnit A)) (LineClass.mk L hL)) =
      along (fst A A) (along (lift (𝟙 A) (toUnit A)) (LineClass.mk L hL)) *
        along (snd A A) (along (lift (𝟙 A) (toUnit A)) (LineClass.mk L hL)) := by
  have h' : along (μ[A] ▷ 𝟙_ _) (LineClass.mk L hL) =
      along (fst A A ▷ 𝟙_ _) (LineClass.mk L hL) * along (snd A A ▷ 𝟙_ _) (LineClass.mk L hL) :=
    mk_eq_mk_iff.2 h.2
  have h'' := congrArg (along (lift (𝟙 (A ⊗ A)) (toUnit (A ⊗ A)))) h'
  simpa only [LineClass.along_mul, along_along, lift_whiskerRight, Category.id_comp, comp_lift,
    Category.comp_id, comp_toUnit] using h''

variable [IsAbelianVariety A]

/-- A non-trivial class pulled back to its exterior square by the addition has no cohomology. -/
theorem forall_openCohomology_eq_zero_of_along_mul [IsIntegral A.left] {N : A.left.Modules}
    (hN : N.IsInvertible)
    (h : along μ[A] (LineClass.mk N hN) =
      along (fst A A) (LineClass.mk N hN) * along (snd A A) (LineClass.mk N hN))
    (h1 : LineClass.mk N hN ≠ 1) (n : ℕ) (α : openCohomology (⊤ : A.left.Opens) N n) : α = 0 := by
  obtain ⟨φ⟩ := mk_eq_mk_iff.1 h
  exact forall_openCohomology_eq_zero_of_not_trivial hN φ (fun e ↦ h1 (mk_eq_one_iff.2 e)) n α

omit [IsAbelianVariety A] in
/-- The structure sheaf of a group scheme has a non-zero section. -/
theorem not_forall_openCohomology_zero_eq_zero_of_iso_unit {N : A.left.Modules}
    (e : N ≅ SheafOfModules.unit A.left.ringCatSheaf) :
    ¬ ∀ α : openCohomology (⊤ : A.left.Opens) N 0, α = 0 := fun h ↦ by
  have h1 := forall_openCohomology_zero_eq_zero_iff.1
    (forall_openCohomology_eq_zero_of_iso e h)
  have : Nonempty (⊤ : A.left.Opens) := ⟨⟨(η[A]).left (IsLocalRing.closedPoint k), trivial⟩⟩
  exact one_ne_zero (α := Γ(A.left, ⊤)) (h1 (1 : Γ(A.left, ⊤)))

variable [IsAlgClosed k] [CharZero k]

/-- **`Pic⁰` is parametrised by an abelian variety on rational points**: there is a family with fibres in
`Pic⁰`, parametrised additively by an abelian variety of the dimension of `A`, which is trivial
only at the origin and contains every member of `Pic⁰(A)`. -/
theorem exists_poincareBundle_surjective_on_points (A : Over (Spec (CommRingCat.of k))) [GrpObj A]
    [IsAbelianVariety A] :
    ∃ (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B) (P : RigidifiedLineBundle η[A] B),
      IsAbelianVariety B ∧ HasPicZeroFibres P.bundle.1 ∧ P.IsTensorLaw ∧
      topologicalKrullDim B.left = topologicalKrullDim A.left ∧
      (∀ y : 𝟙_ _ ⟶ B, along (A ◁ y) P.lineClass = 1 → y = 1) ∧
      ∀ L : RigidifiedLineBundle η[A] (𝟙_ _), IsPicZero A L.bundle.1 →
        ∃ b : 𝟙_ _ ⟶ B, along (A ◁ b) P.lineClass = L.lineClass := by
  have : IsCommMonObj A := IsAbelianVariety.isCommMonObj A
  have : IsIntegral A.left := IsAbelianVariety.isIntegral A
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨L, hL, hfin⟩ := IsAbelianVariety.exists_isInvertible_finite_translationStabilizer A
  let G := translationStabilizer L
  let Λ : A.left.LineClass := LineClass.mk L hL
  obtain ⟨B, q, grp, comm, P, hq, hmon, hB, hpic, htens, hPq⟩ :=
    exists_poincareBundle Λ G.subtype Subtype.val_injective fun g ↦ by
      exact mk_eq_mk_iff.2 (mem_translationStabilizer.1 g.2)
  let j : A ⟶ A ⊗ 𝟙_ _ := lift (𝟙 A) (toUnit A)
  have hj : fst A (𝟙_ _) ≫ j = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j]) (toUnit_unique _ _)
  have hinj {c d : (A ⊗ 𝟙_ _).left.LineClass} (h : along j c = along j d) : c = d := by
    have := congrArg (along (fst A (𝟙_ _))) h
    rw [along_along, along_along, hj] at this
    exact (LineClass.pullback_id c).symm.trans (this.trans (LineClass.pullback_id d))
  -- the fibres of the family
  have hfib (a : 𝟙_ _ ⟶ A) : along j (along (A ◁ (a ≫ q)) P.lineClass) =
      pairing Λ (𝟙 A) (toUnit A ≫ a) := by
    have h := congrArg (along (lift (𝟙 A) (toUnit A ≫ a))) hPq
    simp only [along_classAt, along_pairing, lift_fst, lift_snd, lift_snd_assoc] at h
    rw [along_along, ← h, classAt, RigidifiedLineBundle.lineClass]
    congr 1
    ext <;> simp [j]
  have hadd (b : 𝟙_ _ ⟶ B) : along μ[A] (along j (along (A ◁ b) P.lineClass)) =
      along (fst A A) (along j (along (A ◁ b) P.lineClass)) *
        along (snd A A) (along j (along (A ◁ b) P.lineClass)) :=
    IsPicZero.along_mul_eq (P.bundle.2.pullback _) (hpic k (𝟙 _) b)
  have htriv {a : 𝟙_ _ ⟶ A} (h : pairing Λ (𝟙 A) (toUnit A ≫ a) = 1) : a ∈ G := by
    rw [pairing, along_toUnit_comp, _root_.mul_one, div_eq_one,
      show along (𝟙 A) Λ = Λ from LineClass.pullback_id Λ] at h
    exact mem_translationStabilizer.2 (mk_eq_mk_iff.1 h)
  -- the dimension
  have : Finite G := hfin
  have := hq.isFinite A.hom (translationAction_comp_hom G.subtype)
  have : Surjective q.left := ⟨hq.surjective⟩
  refine ⟨B, grp, P, hB, hpic, htens, le_antisymm (topologicalKrullDim_le_of_surjective q.left)
    (topologicalKrullDim_le_of_locallyQuasiFinite q.left), fun y hy ↦ ?_, fun L₁ hL₁ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := exists_point_comp_eq hq.surjective y
    have ha : a ∈ G := htriv (by rw [← hfib, hy, along_one])
    have h : η[A] ≫ (GrpObj.mulRight a).hom = a := by
      rw [mulRight_hom_eq, MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc, toUnit_unit,
        Category.id_comp, show η[A] = (1 : 𝟙_ _ ⟶ A) by simp [Hom.one_def], _root_.one_mul]
    rw [← h, Category.assoc, show (GrpObj.mulRight a).hom ≫ q = q from
      Over.OverMorphism.ext (hq.comp_eq ⟨a, ha⟩), IsMonHom.one_hom]
    rfl
  by_contra hne
  rw [not_exists] at hne
  obtain ⟨M, hM, hMc⟩ := mk_surjective
    (pairing Λ (fst A A) (snd A A) / along (fst A A) (along j L₁.lineClass))
  obtain ⟨E, hE, hGE⟩ := exists_isAffineOpen_forall_mem A (fun g : G ↦ g.1)
  have key := forall_openCohomology_fibre_eq_zero hM (F := (G : Set (𝟙_ _ ⟶ A)))
    (Set.toFinite _) hE (fun a ha ↦ top_le_iff.1 fun x _ ↦ ?_) (fun y ↦ ?_) (fun a ha ↦ ?_) 1 0
  · obtain ⟨e⟩ : Nonempty ((Scheme.Modules.pullback ((λ_ A).inv ≫ (1 : 𝟙_ _ ⟶ A) ▷ A).left).obj M ≅
        SheafOfModules.unit A.left.ringCatSheaf) := by
      refine mk_eq_one_iff.1 (show along ((λ_ A).inv ≫ (1 : 𝟙_ _ ⟶ A) ▷ A)
        (LineClass.mk M hM) = 1 from ?_)
      rw [hMc, along_div, along_pairing, along_along]
      simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, leftUnitor_inv_snd, comp_one]
      simp only [pairing, _root_.one_mul]
      simp only [Hom.one_def, along_toUnit_comp, _root_.one_mul, div_self']
    exact not_forall_openCohomology_zero_eq_zero_of_iso_unit e key
  · obtain rfl : x = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact hGE ⟨a, ha⟩
  · -- the fibres `A × y`
    intro i α
    have hslice : along ((ρ_ A).inv ≫ A ◁ y) (LineClass.mk M hM) =
        along j (along (A ◁ (y ≫ q)) P.lineClass) / along j L₁.lineClass := by
      rw [hMc, hfib, along_div, along_pairing, along_along]
      simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, rightUnitor_inv_fst,
        rightUnitor_inv_snd_assoc]
      rw [show along (𝟙 A) (along j L₁.lineClass) = along j L₁.lineClass from
        LineClass.pullback_id _]
    refine forall_openCohomology_eq_zero_of_along_mul (hM.pullback _) ?_ ?_ i α
    · change along μ[A] (along ((ρ_ A).inv ≫ A ◁ y) (LineClass.mk M hM)) =
        along (fst A A) (along ((ρ_ A).inv ≫ A ◁ y) (LineClass.mk M hM)) *
          along (snd A A) (along ((ρ_ A).inv ≫ A ◁ y) (LineClass.mk M hM))
      simp only [hslice, along_div]
      rw [hadd, show along μ[A] (along j L₁.lineClass) = _ from
        IsPicZero.along_mul_eq L₁.bundle.2 hL₁, mul_div_mul_comm]
    · change along ((ρ_ A).inv ≫ A ◁ y) (LineClass.mk M hM) ≠ 1
      rw [hslice, div_ne_one]
      exact fun h ↦ hne _ (hinj h)
  · -- the fibres `a × A` off the group
    intro i α
    have hslice : along ((λ_ A).inv ≫ a ▷ A) (LineClass.mk M hM) =
        pairing Λ (𝟙 A) (toUnit A ≫ a) := by
      rw [hMc, along_div, along_pairing, along_along, pairing_comm]
      simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, leftUnitor_inv_snd,
        leftUnitor_inv_fst_assoc, along_toUnit_comp, div_one]
    refine forall_openCohomology_eq_zero_of_along_mul (hM.pullback _) ?_ ?_ i α
    · change along μ[A] (along ((λ_ A).inv ≫ a ▷ A) (LineClass.mk M hM)) =
        along (fst A A) (along ((λ_ A).inv ≫ a ▷ A) (LineClass.mk M hM)) *
          along (snd A A) (along ((λ_ A).inv ≫ a ▷ A) (LineClass.mk M hM))
      rw [hslice, ← hfib]
      exact hadd _
    · change along ((λ_ A).inv ≫ a ▷ A) (LineClass.mk M hM) ≠ 1
      rw [hslice]
      exact fun h ↦ ha (htriv h)

end AlgebraicGeometry
