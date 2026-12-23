/-
The homomorphism of an ample line bundle is an isogeny.
-/
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.ClassifyingMap
import Canon.Lemmas.FurtherNotions.DualAbelianVariety
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Geometry

/-!
# Isogenies to the dual abelian variety

Let `(B, P)` be the dual of an abelian variety `A` over an algebraically closed field of
characteristic zero and `φ_Λ : A → B` the homomorphism of a class `Λ` on `A`. If its kernel is
finite, of order `n`, then `φ_Λ` is onto and there is a homomorphism `ψ : B → A` with
`ψ ∘ φ_Λ = n` and `φ_Λ ∘ ψ = n`.

## Main results

* `ComplementaryLemmas.NeronSeveri.surjective_of_finite_kernel`: a homomorphism with finite kernel of
  abelian varieties of the same dimension is onto.
* `ComplementaryLemmas.NeronSeveri.exists_comp_eq_of_kernel`: `φ_Λ` is the quotient by its kernel.
* `ComplementaryLemmas.NeronSeveri.exists_comp_eq_pow`: the inverse up to a positive integer.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme LineClass Autoduality

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B]

/-- A homomorphism with finite kernel of abelian varieties of the same dimension is onto. -/
theorem surjective_of_finite_kernel (φ : A ⟶ B) [IsMonHom φ]
    (hφ : {a : 𝟙_ _ ⟶ A | a ≫ φ = 1}.Finite) {g : ℕ} (hA : topologicalKrullDim A.left = g)
    (hB : topologicalKrullDim B.left = g) : Function.Surjective φ.left := by
  have : IsProper (φ.left ≫ B.hom) := by rw [Over.w]; infer_instance
  have : IsProper φ.left := IsProper.of_comp φ.left B.hom
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.hom
  let pt : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hpt (z : A.left) (hz : IsClosed {z}) : ∃ a : 𝟙_ _ ⟶ A, a.left pt = z :=
    ⟨Over.homMk (pointOfClosedPoint A.hom z hz) (pointOfClosedPoint_comp _ _ _),
      pointOfClosedPoint_apply A.hom z hz pt⟩
  have : LocallyQuasiFinite φ.left := by
    refine LocallyQuasiFinite.of_finite_closedPoints φ.left fun z hz => ?_
    obtain ⟨a', ha'⟩ := hpt z hz
    refine (hφ.image fun b => (a' * b).left pt).subset fun z' hz' => ?_
    obtain ⟨a, ha⟩ := hpt z' hz'.2
    have h : a ≫ φ = a' ≫ φ := rationalPoint_injective
      ((congrArg φ.left ha).trans (hz'.1.trans (congrArg φ.left ha').symm))
    refine ⟨a'⁻¹ * a, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, MonObj.mul_comp, GrpObj.inv_comp, h, inv_mul_cancel]
    · simp only [mul_inv_cancel_left]
      exact ha
  have : LocallyQuasiFinite (φ.left.toImage ≫ φ.left.imageι) := by
    rwa [φ.left.toImage_imageι]
  have : LocallyQuasiFinite φ.left.toImage := .of_comp _ φ.left.imageι
  have : AlgebraicGeometry.IsIntegral B.left := IsAbelianVariety.isIntegral B
  have hrange : Set.range φ.left.imageι = Set.range φ.left := by
    rw [IdealSheafData.range_subschemeι, Hom.support_ker]
    exact φ.left.isClosedMap.isClosed_range.closure_eq
  by_contra h
  have h1 := SatakeTheory.topologicalKrullDim_lt_of_isClosed φ.left.imageι.isClosedMap.isClosed_range
    (fun h' => h (Set.range_eq_univ.1 (hrange.symm.trans h'))) hB.le
  have h2 := topologicalKrullDim_le_of_locallyQuasiFinite φ.left.toImage
  rw [φ.left.imageι.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq, hA] at h2
  exact h2.not_gt h1

variable [CharZero k] {P : RigidifiedLineBundle η[A] B} (hP : IsDualAbelianVariety A B P)
  (hT : P.IsTensorLaw) (Λ : A.left.LineClass)

/-- The homomorphism of a class with finite kernel is onto. -/
theorem surjective_polarizationMap
    (hfin : {a : 𝟙_ _ ⟶ A | a ≫ polarizationMap hP hT Λ = 1}.Finite) :
    Function.Surjective (polarizationMap hP hT Λ).left := by
  have : Nonempty A.left := (IsAbelianVariety.connectedSpace (A := A)).toNonempty
  obtain ⟨g, hg⟩ := FurtherNotions.DualAbelianVariety.exists_topologicalKrullDim_eq A.hom
  exact surjective_of_finite_kernel _ hfin hg (hP.topologicalKrullDim_eq hT hg)

/-- The homomorphism of a class with finite kernel is the quotient by its kernel: a homomorphism
which vanishes on the kernel factors through it. -/
theorem exists_comp_eq_of_kernel
    (hfin : {a : 𝟙_ _ ⟶ A | a ≫ polarizationMap hP hT Λ = 1}.Finite)
    {D : Over (Spec (CommRingCat.of k))} [GrpObj D] (f : A ⟶ D) [IsMonHom f]
    (hf : ∀ a : 𝟙_ _ ⟶ A, a ≫ polarizationMap hP hT Λ = 1 → a ≫ f = 1) :
    ∃ g : B ⟶ D, polarizationMap hP hT Λ ≫ g = f := by
  have hsurj := surjective_polarizationMap hP hT Λ hfin
  have hclass {S : Over (Spec (CommRingCat.of k))} (a b : S ⟶ A) :=
    classAt_polarizationMap hP hT Λ a b
  have : IsMonHom (polarizationMap hP hT Λ) := inferInstance
  generalize polarizationMap hP hT Λ = φ at *
  have : IsCommMonObj A := IsAbelianVariety.isCommMonObj A
  let G := (IsMonHom.monoidHom φ (𝟙_ _)).ker
  have : Finite G := hfin.to_subtype
  have hG (g : G) : g.1 ≫ φ = 1 := g.2
  obtain ⟨C, q, grp, comm, P', hq, hmon, hC, hpic, hT', hPq⟩ :=
    exists_poincareBundle Λ G.subtype Subtype.val_injective fun g => by
      have h := hclass (𝟙 A) (toUnit A ≫ g.1)
      rw [Category.assoc, hG, comp_one, hT.classAt_one_right, pairing, along_toUnit_comp,
        _root_.mul_one, eq_comm, div_eq_one] at h
      exact h.trans (LineClass.pullback_id Λ)
  have hclass' {S : Over (Spec (CommRingCat.of k))} (a b : S ⟶ A) :
      classAt P' a (b ≫ q) = classAt P a (b ≫ φ) := by
    have h := congrArg (along (lift a b)) hPq
    rw [along_classAt, along_pairing, lift_fst, lift_snd, lift_snd_assoc] at h
    rw [h, hclass]
  have hmul {D : Over (Spec (CommRingCat.of k))} [GrpObj D] (f : A ⟶ D) [IsMonHom f] (g : G)
      (h : g.1 ≫ f = 1) : (GrpObj.mulRight g.1).hom ≫ f = f := by
    rw [mulRight_hom_eq, MonObj.mul_comp, Category.id_comp, Category.assoc, h, comp_one,
      _root_.mul_one]
  -- the quotient with the descended bundle is the dual of `A`, which is `B`
  have : Nonempty A.left := (IsAbelianVariety.connectedSpace (A := A)).toNonempty
  obtain ⟨g, hg⟩ := FurtherNotions.DualAbelianVariety.exists_topologicalKrullDim_eq A.hom
  have hP' : IsDualAbelianVariety A C P' := by
    have := hq.isFinite A.hom (translationAction_comp_hom G.subtype)
    have : Surjective q.left := ⟨hq.surjective⟩
    refine isDualAbelianVariety_of_forall_point hpic hT' (fun y hy => ?_) hg
      ((le_antisymm (topologicalKrullDim_le_of_surjective q.left)
        (topologicalKrullDim_le_of_locallyQuasiFinite q.left)).trans hg) fun L hL => ?_
    · obtain ⟨a, rfl⟩ := exists_point_comp_eq hq.surjective y
      have h := (mk_pullback_bundle (P := P') (a ≫ q)).symm.trans hy
      rw [← Category.assoc, hclass', Category.assoc] at h
      have ha : a ∈ G := hP.eq_of_classAt_eq hT (h.trans (by rw [comp_one, hT.classAt_one_right]))
      have h1 : 1 ≫ (GrpObj.mulRight a).hom = a := by
        rw [mulRight_hom_eq, comp_mul, Category.comp_id, _root_.one_mul, comp_toUnit_assoc,
          toUnit_unit, Category.id_comp]
      have h2 : (GrpObj.mulRight a).hom ≫ q = q := Over.OverMorphism.ext (hq.comp_eq ⟨a, ha⟩)
      rw [← h1, Category.assoc, h2, MonObj.one_comp]
    · obtain ⟨f, ⟨e, -⟩, -⟩ := hP.universal _ L fun K _ b s =>
        FurtherNotions.DualAbelianVariety.isPicZero_pullback hL s
      obtain ⟨a, rfl⟩ := exists_point_comp_eq hsurj f
      refine ⟨a ≫ q, (mk_pullback_bundle (P := P') (a ≫ q)).trans ?_⟩
      rw [← Category.assoc, hclass', Category.assoc, ← mk_pullback_bundle]
      exact mk_eq_mk_iff.2 ⟨e⟩
  obtain ⟨e, ⟨m, -⟩, -⟩ := hP'.universal B P hP.hasPicZeroFibres
  have he : φ ≫ e = q := by
    have h : classAt P' (fst A B) (snd A B ≫ e) = classAt P (fst A B) (snd A B) := by
      rw [← mk_pullback_bundle, classAt, lift_fst_snd]
      exact (mk_eq_mk_iff.2 ⟨m⟩).trans (LineClass.pullback_id _).symm
    have h := congrArg (along (A ◁ φ)) h
    rw [along_classAt, along_classAt, whiskerLeft_fst, whiskerLeft_snd, whiskerLeft_snd_assoc] at h
    exact hP'.eq_of_classAt_eq hT' (h.trans (hclass' _ _).symm)
  obtain ⟨r, hr, -⟩ := hq.existsUnique_comp_eq (h := f.left) fun g =>
    congrArg (fun f : A ⟶ D => f.left) (hmul f g (hf _ (hG g)))
  have := hq.epi
  have hw : r ≫ D.hom = C.hom := by
    rw [← cancel_epi q.left, Over.w q, ← Category.assoc, hr, Over.w]
  refine ⟨e ≫ Over.homMk r hw, ?_⟩
  rw [← Category.assoc, he]
  exact Over.OverMorphism.ext hr

/-- **The homomorphism of a class with finite kernel is an isogeny**: it has an inverse up to a
positive integer. -/
theorem exists_comp_eq_pow (hfin : {a : 𝟙_ _ ⟶ A | a ≫ polarizationMap hP hT Λ = 1}.Finite) :
    ∃ (n : ℕ) (ψ : B ⟶ A), 0 < n ∧ IsMonHom ψ ∧ polarizationMap hP hT Λ ≫ ψ = 𝟙 A ^ n ∧
      ψ ≫ polarizationMap hP hT Λ = 𝟙 B ^ n := by
  let φ := polarizationMap hP hT Λ
  let G := (IsMonHom.monoidHom φ (𝟙_ _)).ker
  have : Finite G := hfin.to_subtype
  have hη : η ≫ 𝟙 A ^ Nat.card G = η := by
    have h : η[A] = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [comp_pow, Category.comp_id, h, one_pow]
  have : IsMonHom (𝟙 A ^ Nat.card G) := FurtherNotions.AbelianVariety.isMonHom hη
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_kernel hP hT Λ hfin (𝟙 A ^ Nat.card G) fun a ha => by
    rw [comp_pow, Category.comp_id]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨a, ha⟩ : G)))
  refine ⟨Nat.card G, ψ, Nat.card_pos, FurtherNotions.AbelianVariety.isMonHom ?_, hψ, ?_⟩
  · rw [← IsMonHom.one_hom φ, Category.assoc, hψ, hη]
  · have : AlgebraicGeometry.IsIntegral B.left := IsAbelianVariety.isIntegral B
    have : IsDominant φ.left := ⟨(surjective_polarizationMap hP hT Λ hfin).denseRange⟩
    have h : φ ≫ ψ ≫ φ = φ ≫ 𝟙 B ^ Nat.card G := by
      rw [← Category.assoc, hψ, pow_comp, comp_pow, Category.id_comp, Category.comp_id]
    exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.hom
      ((Over.w _).trans (Over.w _).symm) φ.left (congrArg (fun f : A ⟶ B => f.left) h))

end ComplementaryLemmas.NeronSeveri

end
