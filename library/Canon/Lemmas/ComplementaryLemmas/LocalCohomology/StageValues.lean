import Canon.Lemmas.ComplementaryLemmas.LocalCohomology.Values

/-!
# Right adjoints of the direct images from the thickenings

The homology in degree zero of the Koszul algebra on some functions is the quotient by them.
Restriction of scalars keeps the homology of modules. So a right adjoint of it, on modules with
support somewhere, makes no homology in positive degrees, and each module is a direct summand of
what the right adjoint makes of its restriction.

## Main results

* `ComplementaryLemmas.LocalCohomology.surjective_and_ker_zeroHomologyMap_koszulIncl`: functions on the
  zero locus.
* `ComplementaryLemmas.LocalCohomology.homologyVanishes_restriction_iff`: restriction of scalars.
* `ComplementaryLemmas.LocalCohomology.homologyVanishes_rightAdjoint`: positive degrees.
* `ComplementaryLemmas.LocalCohomology.homologyVanishes_of_rightAdjoint_restriction`: direct summands.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry
open CommDGAlgCat

noncomputable section

namespace ComplementaryLemmas.LocalCohomology

section

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- One cell of degree one bounding a function divides the homology in degree zero by it. -/
theorem surjective_and_ker_zeroHomologyMap_of_isOddCell (hA : ∀ m < 0, A.obj.deg m = ⊥)
    {φ : A ⟶ B} {c : zeroCycles A} {e : B.obj.carrier} (h : IsOddCell φ.hom c.1 e) :
    Function.Surjective (zeroHomologyMap φ) ∧
      RingHom.ker (zeroHomologyMap φ) = Ideal.span {toZeroHomology A c} := by
  have h₀ {x : A.obj.carrier} (hx : x ∈ A.obj.deg (0 - 1)) : x = 0 :=
    (Submodule.mem_bot k).1 ((hA _ (by norm_num)).le hx)
  refine ⟨fun y => ?_, Ideal.ext fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := DG.toZeroHomology_surjective y
    have h₂ : φ.hom.toAlgHom (h.fst x.1) = x.1 := by
      simpa [h₀ (h.snd_mem x.2.1)] using h.map_fst_add_gen_mul_snd x.1
    exact ⟨toZeroHomology A ⟨h.fst x.1, h.fst_mem x.2.1, h₀ (A.obj.d_mem (h.fst_mem x.2.1))⟩,
      (zeroHomologyMap_toZeroHomology _ _).trans (congrArg (toZeroHomology B) (Subtype.ext h₂))⟩
  · obtain ⟨x, rfl⟩ := DG.toZeroHomology_surjective y
    rw [RingHom.mem_ker, zeroHomologyMap_toZeroHomology, Ideal.mem_span_singleton']
    refine ⟨fun hx => ?_, fun ⟨b, hb⟩ => ?_⟩
    · obtain ⟨w, hw, hdw⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hx
      have hb : h.snd w ∈ A.obj.deg 0 := by simpa using h.snd_mem hw
      have hdb := congrArg h.fst hdw
      rw [h.fst_d] at hdb
      refine ⟨toZeroHomology A ⟨h.snd w, hb, h₀ (A.obj.d_mem hb)⟩, ?_⟩
      rw [← map_mul, eq_comm, ← sub_eq_zero, ← map_sub]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨h.fst w, h.fst_mem hw, ?_⟩
      refine eq_sub_of_add_eq ?_
      rw [mul_comm]
      exact hdb.trans (h.fst_map x.1)
    · obtain ⟨b, rfl⟩ := DG.toZeroHomology_surjective b
      rw [← map_mul, eq_comm, ← sub_eq_zero, ← map_sub] at hb
      obtain ⟨w, hw, hdw⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hb
      refine Ideal.Quotient.eq_zero_iff_mem.2
        ⟨φ.hom.toAlgHom w + e * φ.hom.toAlgHom b.1, add_mem (φ.hom.map_mem hw) ?_, ?_⟩
      · simpa using SetLike.mul_mem_graded h.gen_mem (φ.hom.map_mem b.2.1)
      · have hdb : A.obj.d b.1 = 0 := b.2.2
        have hdw' : A.obj.d w = x.1 - b.1 * c.1 := hdw
        have hc : c.1 * b.1 = b.1 * c.1 := congrArg Subtype.val (mul_comm c b)
        rw [h.d_eq, hdb, hdw', hc, sub_add_cancel, neg_zero, map_zero, mul_zero, add_zero]
        rfl

variable [Algebra ℚ k]

/-- **The homology in degree zero of the Koszul algebra** is the quotient by the functions. -/
theorem surjective_and_ker_zeroHomologyMap_koszulIncl (hA : IsSemifree A) {m : ℕ}
    (f : Fin m → zeroCycles A) : Function.Surjective (zeroHomologyMap (koszulIncl f)) ∧
      RingHom.ker (zeroHomologyMap (koszulIncl f)) =
        Ideal.span (Set.range fun i => toZeroHomology A (f i)) := by
  induction m with
  | zero =>
    have h : zeroHomologyMap (koszulIncl f) = AlgHom.id k _ := zeroHomologyMap_id
    rw [h]
    refine ⟨Function.surjective_id, ?_⟩
    rw [Set.range_eq_empty, Ideal.span_empty]
    exact (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id
  | succ m ih =>
    obtain ⟨h₁, h₁'⟩ := ih (Fin.init f)
    let c := zeroCyclesMap (koszulIncl (Fin.init f)) (f (Fin.last m))
    obtain ⟨h₂, h₂'⟩ := surjective_and_ker_zeroHomologyMap_of_isOddCell
      (isSemifree_koszulAlgebra hA (Fin.init f)).deg_eq_bot (φ := (koszulLastCell f).incl) (c := c)
      (oneCell_isOddCell c.2.1 c.2.2)
    have h : zeroHomologyMap (koszulIncl f) =
      (zeroHomologyMap (koszulLastCell f).incl).comp (zeroHomologyMap (koszulIncl (Fin.init f))) :=
      zeroHomologyMap_comp _ _
    rw [h]
    refine ⟨h₂.comp h₁, ?_⟩
    have hc : toZeroHomology _ c =
      zeroHomologyMap (koszulIncl (Fin.init f)) (toZeroHomology A (f (Fin.last m))) := rfl
    have hs : Set.range (fun i => toZeroHomology A (f i)) =
        {toZeroHomology A (f (Fin.last m))} ∪ Set.range fun i => toZeroHomology A (Fin.init f i) :=
      Set.ext fun x => by simp [Fin.exists_fin_succ', Fin.init, eq_comm, or_comm]
    rw [hs, Ideal.span_union, ← h₁', ← Ideal.comap_map_of_surjective' _ h₁, Ideal.map_span,
      Set.image_singleton]
    refine Ideal.ext fun x => ?_
    exact Ideal.ext_iff.1 h₂' (zeroHomologyMap (koszulIncl (Fin.init f)) x)

end

variable {k : Type u} [Field k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The shifts of the algebra have no homology below their degree. -/
theorem homologyVanishes_shift_unit {n j : ℤ} (h : j < n) :
    ((SemifreeModule.unit R.1.obj).shift n).toDGModule.HomologyVanishes j := fun x hx => by
  have : x = 0 := Finsupp.ext fun i => (Submodule.mem_bot k).1
    ((R.2.deg_eq_bot (j - (0 + n)) (by omega)).le (hx.1 i))
  rw [this]
  exact zero_mem _

variable [CharZero k]

/-- **Restriction of scalars keeps the homology.** -/
theorem homologyVanishes_restriction_iff {φ : R.1 ⟶ S.1} {G : moduleCategory S ⟶ moduleCategory R}
    (hG : IsRestrictionOfScalars φ G) {N : SemifreeModule S.1.obj} {M : SemifreeModule R.1.obj}
    (hM : G.app _ (moduleObject S N) = moduleObject R M) (n : ℤ) :
    M.toDGModule.HomologyVanishes n ↔ N.toDGModule.HomologyVanishes n := by
  obtain ⟨a⟩ := nonempty_adjunction_restriction hG
  have h : Subsingleton ((hoObj ((moduleCategoryBaseChange φ).app _
      (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) :
        hoFunctor.obj (moduleCategory S)) ⟶ hoObj (moduleObject S N)) ↔
      Subsingleton ((hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
        hoFunctor.obj (moduleCategory R)) ⟶ hoObj (G.app _ (moduleObject S N))) :=
    (a.homEquiv (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))
      (hoObj (moduleObject S N))).subsingleton_congr
  rw [moduleCategoryBaseChange_moduleObject, SemifreeModule.baseChange_shift_unit, hM] at h
  rw [homologyVanishes_iff_subsingleton, homologyVanishes_iff_subsingleton]
  exact h.symm

variable {P : Set ((moduleCategory R) _⦋0⦌)}

/-- **A right adjoint of restriction of scalars makes no homology in positive degrees.** -/
theorem homologyVanishes_rightAdjoint {φ : R.1 ⟶ S.1}
    {G : moduleCategory S ⟶ InfinityCat.fullSubcomplex (moduleCategory R) P}
    (hG : IsRestrictionOfScalars φ (G ≫ (InfinityCat.fullSubcomplex (moduleCategory R) P).ι))
    {U : (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet.{u + 1}) ⟶ moduleCategory S}
    (hU : InfinityCat.IsLeftAdjoint G U)
    {x : (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule R.1.obj} (hM : x.1 = moduleObject R M) {N : SemifreeModule S.1.obj}
    (hN : U.app _ x = moduleObject S N) (h : ∀ n, 0 < n → M.toDGModule.HomologyVanishes n) {n : ℤ}
    (hn : 0 < n) : N.toDGModule.HomologyVanishes n := by
  have := quasicategory_moduleCategory R
  have := quasicategory_moduleCategory S
  have := quasicategory_fullSubcomplex P
  let B := (SemifreeModule.unit S.1.obj).shift n
  obtain ⟨A, hA⟩ := exists_eq_moduleObject (G.app _ (moduleObject S B)).1
  have hA₀ (m : ℤ) (hm : m < n) : A.toDGModule.HomologyVanishes m :=
    (homologyVanishes_restriction_iff hG hA m).2 (homologyVanishes_shift_unit hm)
  obtain ⟨adj⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction
    (C := ⟨moduleCategory S, inferInstance⟩)
    (D := ⟨InfinityCat.fullSubcomplex (moduleCategory R) P, inferInstance⟩)
    (F := ObjectProperty.homMk G) (G := ObjectProperty.homMk U) hU
  have h₁ : Subsingleton (DGModule.homHomology A.toDGModule M.toDGModule 0) := by
    have : Subsingleton (A.toDGModule.homology 0) := subsingleton_of_forall_eq 0 fun c => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (hA₀ 0 hn y.2))
    exact (SemifreeModule.homologyZeroMap_bijective R.2.deg_eq_bot (fun m hm => hA₀ m (hm.trans hn))
      h).1.subsingleton
  rw [homologyVanishes_iff_subsingleton, hoModule, hoModule, ← hN]
  refine (adj.homotopyCategoryAdjunction.homEquiv (hoObj (moduleObject S B))
    (hoObj x)).subsingleton_congr.1 ?_
  refine (Equiv.ofBijective _ (bijective_map_ι_fullSubcomplex (G.app _ (moduleObject S B))
    x)).subsingleton_congr.2 ?_
  have h₂ : Subsingleton ((hoObj (moduleObject R A) : hoFunctor.obj (moduleCategory R)) ⟶
      hoObj (moduleObject R M)) := (Equiv.ofBijective _ hoClass_bijective).subsingleton_congr.1 h₁
  rw [← hA, ← hM] at h₂
  exact h₂

/-- **A module is a direct summand of what a right adjoint of restriction of scalars makes of its
restriction**, so the homology of the latter detects its own. -/
theorem homologyVanishes_of_rightAdjoint_restriction {φ : R.1 ⟶ S.1}
    {G : moduleCategory S ⟶ InfinityCat.fullSubcomplex (moduleCategory R) P}
    (hG : IsRestrictionOfScalars φ (G ≫ (InfinityCat.fullSubcomplex (moduleCategory R) P).ι))
    {U : (InfinityCat.fullSubcomplex (moduleCategory R) P : SSet.{u + 1}) ⟶ moduleCategory S}
    (hU : InfinityCat.IsLeftAdjoint G U) {B N : SemifreeModule S.1.obj}
    (hN : U.app _ (G.app _ (moduleObject S B)) = moduleObject S N) {n : ℤ}
    (h : N.toDGModule.HomologyVanishes n) : B.toDGModule.HomologyVanishes n := by
  have := quasicategory_moduleCategory R
  have := quasicategory_moduleCategory S
  have := quasicategory_fullSubcomplex P
  obtain ⟨adj⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction
    (C := ⟨moduleCategory S, inferInstance⟩)
    (D := ⟨InfinityCat.fullSubcomplex (moduleCategory R) P, inferInstance⟩)
    (F := ObjectProperty.homMk G) (G := ObjectProperty.homMk U) hU
  let a := adj.homotopyCategoryAdjunction
  let J := (hoFunctor.map (InfinityCat.fullSubcomplex (moduleCategory R) P).ι).toFunctor
  obtain ⟨A, hA⟩ := exists_eq_moduleObject (G.app _ (moduleObject S B)).1
  obtain ⟨A', hA'⟩ := exists_eq_moduleObject (G.app _ (moduleObject S N)).1
  rw [← homologyVanishes_restriction_iff hG hA', homologyVanishes_iff_subsingleton] at h
  rw [← homologyVanishes_restriction_iff hG hA, homologyVanishes_iff_subsingleton]
  obtain ⟨s, r, hsr⟩ : ∃ (s : (hoObj (moduleObject R A) : hoFunctor.obj (moduleCategory R)) ⟶
      hoObj (moduleObject R A')) (r : (hoObj (moduleObject R A') :
        hoFunctor.obj (moduleCategory R)) ⟶ hoObj (moduleObject R A)), s ≫ r = 𝟙 _ := by
    rw [← hA, ← hA', ← hN]
    let L := (hoFunctor.map G).toFunctor
    let b : hoFunctor.obj (moduleCategory S) := hoObj (moduleObject S B)
    exact ⟨J.map (L.map (a.unit.app b)), J.map (a.counit.app (L.obj b)),
      (J.map_comp _ _).symm.trans ((congrArg J.map (a.left_triangle_components b)).trans
        (J.map_id _))⟩
  refine ⟨fun f g => ?_⟩
  have e (f : hoModule ((SemifreeModule.unit R.1.obj).shift n) ⟶ hoModule A) :
      (f ≫ s) ≫ r = f :=
    (Category.assoc f s r).trans ((congrArg (f ≫ ·) hsr).trans (Category.comp_id f))
  exact (e f).symm.trans ((congrArg (· ≫ r) (h.elim (f ≫ s) (g ≫ s))).trans (e g))

end ComplementaryLemmas.LocalCohomology
