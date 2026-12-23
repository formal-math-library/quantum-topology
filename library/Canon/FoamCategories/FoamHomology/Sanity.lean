/-
Tests for the homology of foams out of the identity web.
-/
import Canon.FoamCategories.FoamHomology
import Canon.FoamCategories.BulletHomology.Sanity
import Canon.Lemmas.FoamCategories.Comparison.BulletScalars
import Canon.Lemmas.FoamCategories.Comparison.DigonSum
import Canon.Lemmas.FoamCategories.Foam.SingleStrand
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Tests for the homology of foams out of the identity web

* The web `q^j 1` is the empty web with the shift `-j`.
* The homology of a complex alone in one degree is the module of foams of `nFoam•` into it in that
  degree and zero in every other; for the identity web of the empty sequence it is not zero at
  `(0, 0)`.
* On the empty sequence `q^m 1` has its class in quantum degree `m` alone.
* Where the foams on an identity web are the scalars the homology is one-dimensional at its
  shift and zero elsewhere; the boundary of a link, any number of `n`-labelled strands of any
  `sl_n`, is an instance over `ℚ`; on the strand `1` of any `sl_n` it is one-dimensional in
  degree zero and zero in negative degrees.
* A dot, of degree two, is a class of quantum degree `-2`, and `n` dots on a `1`-facet are no
  differential: the relation of `nFoam•` enters.
* The crossingless unknot of colour `1` of any `sl_n`, the digon of `1` and `n - 1` on the strand
  `n`, has the graded dimension `[n]`: `ℚ` in the quantum degrees `1 - n, 3 - n, …, n - 1` and
  nothing else.
* A complex of two terms with an identity between them has no homology: the foams are not just
  counted in the terms, the differential enters.
* For an identity web the dual has the same homology with the two gradings exchanged as the
  source says; over a field, where the foams of degree zero pair perfectly, as they do on the
  empty sequence, the homology of the dual is the dual space of the homology.
-/

noncomputable section

namespace FoamCat.FoamHomologySanity

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory
open BulletHomologySanity (hasZeroObject_webs)

variable {k : Type} [CommRing k] {n : ℕ}

/-- The web `q^j 1` is the identity web shifted by `-j`. -/
theorem qIdentity_value (a : NFoam k n) (j : ℤ) :
    Nonempty (qIdentity a j).X.ι ∧
      ∀ x, ((qIdentity a j).X.X x).2 = -j ∧ ((qIdentity a j).X.X x).1 = 𝟙 (underObj a) :=
  ⟨⟨PUnit.unit⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The homology of a complex alone in degree `d` is zero in the other degrees. -/
theorem foamHomology_single {a : NFoam k n} [Limits.HasZeroObject (Idempotents.Karoubi (a ⟶ a))]
    (P : Idempotents.Karoubi (a ⟶ a)) (d i j : ℤ) (h : i ≠ d) :
    Limits.IsZero (foamHomology
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj P) i j) := by
  let : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  let : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear k
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _ ?_)
  exact Functor.map_isZero ((linearCoyoneda k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj
      (Opposite.op ((toBullet a a).obj (qIdentity a j))))
    ((toBullet a a).map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) d P i h))

/-- The homology of a complex alone in degree `d` is, in degree `d`, the module of foams of
`nFoam•` into its term out of `q^j 1`. -/
theorem foamHomology_single_self {a : NFoam k n}
    [Limits.HasZeroObject (Idempotents.Karoubi (a ⟶ a))] (P : Idempotents.Karoubi (a ⟶ a))
    (d j : ℤ) :
    Nonempty ((foamHomology ((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj P) d j :
      ModuleCat k) ≃+ ((toBullet a a).obj (qIdentity a j) ⟶ (toBullet a a).obj P)) := by
  let : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  let : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear k
  let G := (linearCoyoneda k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj
    (Opposite.op ((toBullet a a).obj (qIdentity a j)))
  let K := (HomologicalComplex.single (Idempotents.Karoubi (a ⟶ a)) (ComplexShape.up ℤ) d).obj P
  let L := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((toBullet a a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  have hz : ∀ p : ℤ, p ≠ d → Limits.IsZero (L.X p) := fun p hp =>
    G.map_isZero ((toBullet a a).map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) d P p hp))
  let e₂ : L.X d ≅ G.obj ((toBullet a a).obj P) :=
    G.mapIso ((toBullet a a).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) d P))
  exact ⟨((ShortComplex.LeftHomologyData.ofZeros (L.sc d)
    ((hz _ (by simp)).eq_of_src _ _) ((hz _ (by simp)).eq_of_tgt _ _)).homologyIso ≪≫
      e₂).toLinearEquiv.toAddEquiv⟩

/-- For an identity web the homology of the dual, read with both gradings reversed, is that of
the complex itself: both are the foams of `nFoam•` from `q^t 1` to `q^j 1`. -/
theorem foamHomology_eq_dual_identity (a : NFoam k n) (d t j : ℤ) :
    Nonempty ((dualFoamHomology ((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj
        (qIdentity a t)) (-d) j : ModuleCat k) ≃+
      (foamHomology ((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj (qIdentity a j)) d t :
        ModuleCat k)) := by
  obtain ⟨e⟩ := (BulletHomologySanity.dualFoamHomology_single (qIdentity a t) d 0 j).2
  obtain ⟨e'⟩ := foamHomology_single_self (qIdentity a j) d t
  exact ⟨e.trans e'.symm⟩

/-- The homology of the dual of a short complex of vector spaces is the dual of its homology. -/
theorem nonempty_homology_equiv_dual {K : Type*} [Field K] (S T : ShortComplex (ModuleCat K))
    (e₁ : T.X₁ ≃ₗ[K] Module.Dual K S.X₃) (e₂ : T.X₂ ≃ₗ[K] Module.Dual K S.X₂)
    (e₃ : T.X₃ ≃ₗ[K] Module.Dual K S.X₁) (hf : ∀ x, e₂ (T.f.hom x) = (e₁ x).comp S.g.hom)
    (hg : ∀ x, e₃ (T.g.hom x) = (e₂ x).comp S.f.hom) :
    Nonempty (T.homology ≃ₗ[K] Module.Dual K S.homology) := by
  let Z := LinearMap.ker T.g.hom
  let e : Z →ₗ[K] Module.Dual K (LinearMap.ker S.g.hom) :=
    (LinearMap.ker S.g.hom).subtype.dualMap ∘ₗ e₂.toLinearMap ∘ₗ Z.subtype
  have he : ∀ x, LinearMap.range S.moduleCatToCycles ≤ LinearMap.ker (e x) := fun x => by
    rintro _ ⟨y, rfl⟩
    have h := LinearMap.congr_fun (hg x.1) y
    rw [show T.g.hom x.1 = 0 from x.2, map_zero] at h
    exact h.symm
  let Ψ : Z →ₗ[K] Module.Dual K
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    { toFun := fun x => Submodule.liftQ _ (e x) (he x)
      map_add' := fun x y => Submodule.linearMap_qext _ (by ext z; simp)
      map_smul' := fun r x => Submodule.linearMap_qext _ (by ext z; simp) }
  have surj : Function.Surjective Ψ := fun φ => by
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
      (φ.comp (LinearMap.range S.moduleCatToCycles).mkQ)
    have hz : T.g.hom (e₂.symm ψ) = 0 := e₃.injective (by
      rw [hg, map_zero, LinearEquiv.apply_symm_apply]
      ext y
      refine (LinearMap.congr_fun hψ (S.moduleCatToCycles y)).trans ?_
      simp [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ y)])
    refine ⟨⟨e₂.symm ψ, hz⟩, Submodule.linearMap_qext _ ?_⟩
    ext z
    simpa [Ψ, e] using LinearMap.congr_fun hψ z
  have ker : LinearMap.ker Ψ = LinearMap.range T.moduleCatToCycles := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have h : e₂ x.1 ∈ (LinearMap.ker S.g.hom).dualAnnihilator :=
        (Submodule.mem_dualAnnihilator _).2 fun z hz =>
          LinearMap.congr_fun (LinearMap.mem_ker.1 hx) (Submodule.Quotient.mk ⟨z, hz⟩)
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h
      obtain ⟨φ, hφ⟩ := h
      exact ⟨e₁.symm φ, Subtype.ext (e₂.injective (by
        change e₂ (T.f.hom (e₁.symm φ)) = _
        rw [hf, LinearEquiv.apply_symm_apply, ← hφ]; rfl))⟩
    · rintro _ ⟨y, rfl⟩
      refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
      have h := LinearMap.congr_fun (hf y) z.1
      have h' : (e₂ (T.f.hom y)) z.1 = 0 := by simpa [LinearMap.mem_ker.1 z.2] using h
      exact h'
  exact ⟨T.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ _ ker.symm ≪≫ₗ
    Ψ.quotKerEquivOfSurjective surj ≪≫ₗ S.moduleCatHomologyIso.toLinearEquiv.dualMap⟩

/-- **The dual is harmless.**  Over a field, if the foams of degree zero from `q^j 1` into each
term and back pair perfectly (`dual_pairing_empty` is an example), then the homology of the dual is
the dual space of the homology, in the opposite homological degree. -/
theorem dualFoamHomology_equiv_dual {K : Type} [Field K] {a : NFoam K n}
    (C : CochainComplex (Idempotents.Karoubi (a ⟶ a)) ℤ) (j : ℤ) :
    letI : ∀ x y : NFoamBullet K n, Linear K (x ⟶ y) :=
      Shifted.formalSumsHomLinear K (NFoamBulletDiagrams K n) smul_mem_bulletDegree
    letI : Linear K (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) :=
      Idempotents.Karoubi.linear K
    ∀ c : ((toBullet a a).obj (qIdentity a j) ⟶ (toBullet a a).obj (qIdentity a j)) →ₗ[K] K,
      (∀ p, Function.Bijective fun (g : (toBullet a a).obj (C.X p) ⟶
          (toBullet a a).obj (qIdentity a j)) => c ∘ₗ Linear.rightComp K _ g) →
      ∀ i : ℤ, Nonempty ((dualFoamHomology C i j : ModuleCat K) ≃ₗ[K]
        Module.Dual K (foamHomology C (-i) j : ModuleCat K)) := by
  intro c hc i
  let : ∀ x y : NFoamBullet K n, Linear K (x ⟶ y) :=
    Shifted.formalSumsHomLinear K (NFoamBulletDiagrams K n) smul_mem_bulletDegree
  let : Linear K (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear K
  let X := (toBullet a a).obj (qIdentity a j)
  let F := toBullet a a
  let e : ∀ p, (F.obj (C.X p) ⟶ X) ≃ₗ[K] Module.Dual K (X ⟶ F.obj (C.X p)) := fun p =>
    LinearEquiv.ofBijective
      { toFun := fun g => c ∘ₗ Linear.rightComp K _ g
        map_add' := fun g g' => LinearMap.ext fun f =>
          (congrArg c (Preadditive.comp_add _ _ _ f g g')).trans (map_add c _ _)
        map_smul' := fun r g => LinearMap.ext fun f =>
          (congrArg c (Linear.comp_smul _ _ _ f r g)).trans (map_smul c _ _) }
      (hc p)
  let L := (((linearCoyoneda K _).obj (Opposite.op X)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
  let L' := (((linearYoneda K _).obj X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.opEquivalence _).functor.obj
      (Opposite.op ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj C)))
  have nat : ∀ p q (g : F.obj (C.X q) ⟶ X),
      e p (F.map (C.d p q) ≫ g) =
        (e q g) ∘ₗ Linear.rightComp K X (F.map (C.d p q)) := fun p q g =>
    LinearMap.ext fun f =>
      congrArg c (Category.assoc (f : X ⟶ F.obj (C.X p)) (F.map (C.d p q)) g).symm
  obtain ⟨E⟩ := nonempty_homology_equiv_dual (L.sc' (-(i + 1)) (-i) (-(i - 1)))
    (L'.sc' (i - 1) i (i + 1)) (e _) (e _) (e _) (fun g => nat _ _ g) (fun g => nat _ _ g)
  exact ⟨(L'.isoSc' (i - 1) i (i + 1) (by simp) (by simp) |>
      ShortComplex.homologyMapIso).toLinearEquiv ≪≫ₗ E ≪≫ₗ
    (L.isoSc' (-(i + 1)) (-i) (-(i - 1)) (by simp; omega) (by simp; omega) |>
      ShortComplex.homologyMapIso).toLinearEquiv.dualMap⟩

/-- On the empty sequence every foam of degree zero of `nFoam•` from `q^j 1` to itself is a
multiple of the identity, so the hypothesis of `dualFoamHomology_equiv_dual` holds for `q^j 1`
alone in any degree. -/
theorem dual_pairing_empty (a : NFoam ℚ n)
    (ha : a = sumsOf (FoamTwoCategory.obj (some []))) (j d : ℤ) :
    letI : ∀ x y : NFoamBullet ℚ n, Linear ℚ (x ⟶ y) :=
      Shifted.formalSumsHomLinear ℚ (NFoamBulletDiagrams ℚ n) smul_mem_bulletDegree
    letI : Linear ℚ (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) :=
      Idempotents.Karoubi.linear ℚ
    ∃ c : ((toBullet a a).obj (qIdentity a j) ⟶ (toBullet a a).obj (qIdentity a j)) →ₗ[ℚ] ℚ,
      ∀ p, Function.Bijective fun (g : (toBullet a a).obj
          (((HomologicalComplex.single _ (ComplexShape.up ℤ) d).obj (qIdentity a j)).X p) ⟶
          (toBullet a a).obj (qIdentity a j)) => c ∘ₗ Linear.rightComp ℚ _ g := by
  subst ha
  let a : NFoam ℚ n := sumsOf (FoamTwoCategory.obj (some []))
  let : ∀ x y : NFoamBullet ℚ n, Linear ℚ (x ⟶ y) :=
    Shifted.formalSumsHomLinear ℚ (NFoamBulletDiagrams ℚ n) smul_mem_bulletDegree
  let : Linear ℚ (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear ℚ
  let X := (toBullet a a).obj (qIdentity a j)
  have h1 : (𝟙 X : X ⟶ X) ≠ 0 := BulletHomologySanity.toBullet_empty_ne_zero j
  have hs : ∀ w : X ⟶ X, ∃ r : ℚ, w = r • 𝟙 X := fun w => by
    obtain ⟨ρ, -, hρ, he⟩ := BulletHomologySanity.exists_homogeneous
      (w.f PUnit.unit PUnit.unit).2
    have hw := BulletHomologySanity.word_bulletWeb
      (𝟙 (FoamTwoCategory.obj (some []) : NFoamDiagrams ℚ n))
    have hρ' : ρ ∈ foamCells ℚ n (some []) [] [] := by
      rw [FoamTwoCategory.cellsBetween] at hρ
      erw [hw] at hρ
      exact hρ
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (NFoamTest.cells_empty hρ').1
    refine ⟨r, Idempotents.Karoubi.Hom.ext (funext fun _ => funext fun _ => Subtype.ext ?_)⟩
    refine he.trans ((FoamTwoCategory.foam_smul r (PresentedBicategory.one_mem_cells _ _)).trans ?_)
    rw [FoamTwoCategory.foam_one]
    refine congrArg (r • ·) ?_
    exact congrArg Subtype.val (((bulletShifted a a).map_id _).symm.trans
      (congrArg (bulletShifted a a).map (Mat_.id_apply_self (qIdentity a j).X PUnit.unit).symm))
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ (X ⟶ X) (𝟙 X))
    ⟨fun r r' h => smul_left_injective ℚ h1 h, fun w => (hs w).imp fun _ h => h.symm⟩
  let K := (HomologicalComplex.single (Idempotents.Karoubi (a ⟶ a)) (ComplexShape.up ℤ) d).obj
    (qIdentity a j)
  refine ⟨e.symm.toLinearMap, fun p => ?_⟩
  rcases eq_or_ne p d with rfl | hp
  · let i : (toBullet a a).obj (K.X p) ≅ X :=
      (toBullet a a).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p _)
    refine ⟨fun g g' h => ?_, fun φ => ⟨φ i.inv • i.hom, LinearMap.ext fun f => ?_⟩⟩
    · exact (cancel_epi i.inv).1 (e.symm.injective (LinearMap.congr_fun h i.inv))
    · obtain ⟨r, hr⟩ := hs (f ≫ i.hom)
      have hf : f = r • i.inv := by
        rw [← Category.comp_id f, ← i.hom_inv_id, ← Category.assoc, hr, Linear.smul_comp,
          Category.id_comp]
      change e.symm (f ≫ (φ i.inv • i.hom)) = φ f
      apply e.symm_apply_eq.2
      rw [hf, Linear.smul_comp, Linear.comp_smul, i.inv_hom_id, map_smul, smul_smul]
      rfl
  · have hz := (toBullet a a).map_isZero (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℤ) d (qIdentity a j) p hp)
    exact ⟨fun g g' _ => hz.eq_of_src g g', fun φ => ⟨0, LinearMap.ext fun f => by
      obtain rfl : f = 0 := hz.eq_of_tgt f 0
      exact (map_zero _).trans (map_zero φ).symm⟩⟩

/-- The identity web of the empty sequence has non-zero homology in bidegree `(0, 0)`. -/
theorem foamHomology_empty [Nontrivial k]
    [Limits.HasZeroObject (Idempotents.Karoubi
      (sumsOf (FoamTwoCategory.obj (some []) : NFoamDiagrams k n) ⟶
        sumsOf (FoamTwoCategory.obj (some []))))] :
    Nontrivial (foamHomology ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (qIdentity (sumsOf (FoamTwoCategory.obj (some []) : NFoamDiagrams k n)) 0)) 0 0 :
        ModuleCat k) := by
  obtain ⟨e⟩ := foamHomology_single_self
    (qIdentity (sumsOf (FoamTwoCategory.obj (some []) : NFoamDiagrams k n)) 0) 0 0
  have : Nontrivial ((toBullet _ _).obj (qIdentity (sumsOf (FoamTwoCategory.obj (some []) : NFoamDiagrams k n)) 0) ⟶
      (toBullet _ _).obj (qIdentity (sumsOf (FoamTwoCategory.obj (some []) : NFoamDiagrams k n)) 0)) :=
    ⟨⟨𝟙 _, 0, BulletHomologySanity.toBullet_empty_ne_zero 0⟩⟩
  exact e.toEquiv.nontrivial

/-- The web `q^m 1` on the empty sequence, alone in degree `0`, has homology in the bidegree
`(0, m)`, and none in `(0, j)` for other `j`. -/
theorem foamHomology_empty_degree [Nontrivial k] (m : ℤ) :
    let a : NFoam k n := sumsOf (FoamTwoCategory.obj (some []))
    let K := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (qIdentity a m)
    Nontrivial (foamHomology K 0 m : ModuleCat k) ∧
      ∀ j ≠ m, Subsingleton (foamHomology K 0 j : ModuleCat k) := by
  intro a K
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨e⟩ := foamHomology_single_self (qIdentity a m) 0 m
    have : Nontrivial ((toBullet a a).obj (qIdentity a m) ⟶
        (toBullet a a).obj (qIdentity a m)) :=
      ⟨⟨𝟙 _, 0, BulletHomologySanity.toBullet_empty_ne_zero m⟩⟩
    exact e.toEquiv.nontrivial
  · obtain ⟨e⟩ := foamHomology_single_self (qIdentity a m) 0 j
    have : Subsingleton ((toBullet a a).obj (qIdentity a j) ⟶
        (toBullet a a).obj (qIdentity a m)) := by
      refine ⟨fun u v => ?_⟩
      have key : ∀ w : ((toBullet a a).obj (qIdentity a j) ⟶
          (toBullet a a).obj (qIdentity a m)), w = 0 := by
        unfold toBullet
        exact BulletHomologySanity.extension_hom_single_zero (bulletShifted a a) fun η => Subtype.ext
          (BulletHomologySanity.empty_eq_zero_of_degree (d := -j - -m) (by omega)
            (BulletHomologySanity.word_bulletWeb _) (BulletHomologySanity.word_bulletWeb _) η.2)
      rw [key u, key v]
    exact e.toEquiv.subsingleton

/-- A dot on an edge of label `1`, a foam of degree two that is not zero in `nFoam•` for `n = 2`,
gives a class in bidegree `(0, -2)` of the identity web of the sequence `(1)`. -/
theorem foamHomology_dot :
    Nontrivial (foamHomology ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (qIdentity (sumsOf (FoamTwoCategory.obj (some [1]) : NFoamDiagrams ℚ 2)) 0)) 0 (-2) :
        ModuleCat ℚ) := by
  let x : NFoamDiagrams ℚ 2 := FoamTwoCategory.obj (some [1])
  let a : NFoam ℚ 2 := FormalSums.of ⟨x⟩
  obtain ⟨e⟩ := foamHomology_single_self (qIdentity a 0) 0 (-2)
  let ρ : FoamCell ℚ := pieceCell ℚ [] (.dot 1 0) []
  have hd : FoamTwoCategory.foam (𝟙 x) (𝟙 x) ρ ∈ Grading.deg (𝟙 x) (𝟙 x) (- -2 - -0) :=
    Grading.mem_of_eq (by rfl) (NFoamTest.dot_degree x rfl)
  let φ : (qIdentity a (-2)).X ⟶ (qIdentity a 0).X := fun _ _ => ⟨_, hd⟩
  let ψ : qIdentity a (-2) ⟶ qIdentity a 0 :=
    ⟨φ, (Category.id_comp _).trans (Category.comp_id _)⟩
  have : Nontrivial ((toBullet a a).obj (qIdentity a (-2)) ⟶
      (toBullet a a).obj (qIdentity a 0)) := by
    refine ⟨⟨(toBullet a a).map ψ, 0, fun h => ?_⟩⟩
    refine NFoamTest.bullet_dots_ne_zero (n := 2) 1 (by decide)
      (FoamTwoCategory.obj (FoamTwoCategory.label x)) rfl ?_
    rw [pow_one]
    have h1 := congrArg Subtype.val
      (congrFun (congrFun (congrArg Idempotents.Karoubi.Hom.f h) PUnit.unit) PUnit.unit)
    exact (BulletHomologySanity.bulletFoam_foam (f := 𝟙 x) (g := 𝟙 x)
      (pieceCell_dot_mem (k := ℚ) (n := 2) [] 1 0 [])).symm.trans h1
  exact e.toEquiv.nontrivial

/-- **The source's `Hom(1_a, q^j 1_a)`.**  When the foams of `nFoam•` on the identity web of a
sequence are the scalars, as they are on `n`-labelled ends, the homology of `q^t 1` alone in
degree `0` is one-dimensional in bidegree `(0, t)` and zero in every other. -/
theorem foamHomology_of_hasScalarEnd {K : Type} [Field K] {L : List ℕ} (h : HasScalarEnd K n L)
    {a : NFoam K n} (hb : eraseObject (FoamTwoCategory.label (underObj a)) = some L) (t : ℤ) :
    let C := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (qIdentity a t)
    Nonempty ((foamHomology C 0 t : ModuleCat K) ≃+ K) ∧
      ∀ j ≠ t, Subsingleton (foamHomology C 0 j : ModuleCat K) := by
  intro C
  let : ∀ x y : NFoamBullet K n, Linear K (x ⟶ y) :=
    Shifted.formalSumsHomLinear K (NFoamBulletDiagrams K n) smul_mem_bulletDegree
  let : Linear K (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear K
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨e⟩ := foamHomology_single_self (qIdentity a t) 0 t
    let X := (toBullet a a).obj (qIdentity a t)
    exact ⟨e.trans (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K (X ⟶ X) (𝟙 X))
      ⟨fun r r' hr => smul_left_injective K (h.id_qIdentity_ne_zero hb t) hr,
        fun w => (h.exists_smul_qIdentity hb t w).imp fun _ hc => hc.symm⟩).symm.toAddEquiv⟩
  · obtain ⟨e⟩ := foamHomology_single_self (qIdentity a t) 0 j
    have : Subsingleton ((toBullet a a).obj (qIdentity a j) ⟶
        (toBullet a a).obj (qIdentity a t)) :=
      ⟨fun u v => by rw [h.qIdentity_hom_eq_zero hb hj u, h.qIdentity_hom_eq_zero hb hj v]⟩
    exact e.toEquiv.subsingleton

/-- **The boundary of a link in `sl_n`**: `s` strands labelled `n`, none of them for `s = 0`.
The identity web `q^t 1` alone in degree `0` has the homology `ℚ` in bidegree `(0, t)` and none in
any other quantum degree: the bullet relation leaves exactly the scalars. -/
theorem foamHomology_link_boundary [NeZero n] (s : ℕ) (t : ℤ) :
    let a : NFoam ℚ n := sumsOf (FoamTwoCategory.obj (some (List.replicate s (Fin.last n))))
    let C := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (qIdentity a t)
    Nonempty ((foamHomology C 0 t : ModuleCat ℚ) ≃+ ℚ) ∧
      ∀ j ≠ t, Subsingleton (foamHomology C 0 j : ModuleCat ℚ) := by
  refine foamHomology_of_hasScalarEnd
    (hasScalarEnd_replicate (NeZero.one_le (n := n)) s) ?_ t
  change eraseObject (some (List.replicate s (Fin.last n))) = some (List.replicate s n)
  simp [eraseObject, eraseZeros, NeZero.ne n]

/-- A combination of negative degree between identity webs of the strand `1` is zero: the dots
have positive degree. -/
theorem eq_zero_of_degree_neg {d : ℤ} (hd : d < 0) {ρ : FoamCell k}
    (h : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [])
    (hρ : ρ ∈ PreCell.homogeneousPart k FoamGen.degree d) : ρ = 0 := by
  have hp : proj k FoamGen.degree d ρ = ρ := by rw [proj_of_mem hρ, if_pos rfl]
  rw [← hp]
  refine LinearMap.mem_ker.1 ((Submodule.span_le.2 ?_) (mem_span_dots_of_mem_cells h))
  rintro x ⟨j, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, proj_of_mem (pow_mem_homogeneousPart
    (FoamHomogeneous.isDeg_pieceCell (k := k) [] (.dot 1 0) []).mem j), if_neg]
  simp [FoamGen.degree]
  omega

/-- The source's `Hom(1_a, q^j 1_a)` on the strand `1` of any `sl_n`: in degree zero one
dimension, in negative degree nothing. -/
theorem foamHomology_strand (h : 1 ≤ n) :
    let a : NFoam ℚ n := sumsOf (NFoamTest.seq false [⟨1, by omega⟩])
    let C := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (qIdentity a 0)
    Nonempty ((foamHomology C 0 0 : ModuleCat ℚ) ≃+ ℚ) ∧
      ∀ j, 0 < j → Subsingleton (foamHomology C 0 j : ModuleCat ℚ) := by
  intro a C
  let : ∀ x y : NFoamBullet ℚ n, Linear ℚ (x ⟶ y) :=
    Shifted.formalSumsHomLinear ℚ (NFoamBulletDiagrams ℚ n) smul_mem_bulletDegree
  let : Linear ℚ (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear ℚ
  let X := fun j => (toBullet a a).obj (qIdentity a j)
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨e⟩ := foamHomology_single_self (qIdentity a 0) 0 0
    have hs : ∀ w : X 0 ⟶ X 0, ∃ r : ℚ, r • 𝟙 (X 0) = w := fun w => by
      obtain ⟨ρ, hρd, hρ, he⟩ := BulletHomologySanity.exists_homogeneous
        (w.f PUnit.unit PUnit.unit).2
      obtain ⟨r, rfl⟩ := exists_smul_one_of_mem_cells (n := n) hρ (by simpa using hρd)
      refine ⟨r, (Idempotents.Karoubi.Hom.ext (funext fun p => funext fun q => Subtype.ext ?_))⟩
      refine Eq.trans ?_ ((he.trans (FoamTwoCategory.foam_smul r (one_mem_cells _ _))).trans
        (congrArg (r • ·) (FoamTwoCategory.foam_one _))).symm
      exact congrArg (r • ·) (p_val_qIdentity (a := a) 0 p q)
    have h1 : 𝟙 (X 0) ≠ 0 := fun e0 => by
      refine NFoamTest.bullet_dots_ne_zero (n := n) 0 h
        (FoamTwoCategory.obj (FoamTwoCategory.label (underObj a))) rfl ?_
      rw [pow_zero, FoamTwoCategory.foam_one]
      exact (p_val_qIdentity (a := a) 0 PUnit.unit PUnit.unit).symm.trans (congrArg Subtype.val
        (congrFun (congrFun (congrArg Idempotents.Karoubi.Hom.f e0) PUnit.unit) PUnit.unit))
    exact ⟨e.trans (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ (X 0 ⟶ X 0) (𝟙 _))
      ⟨fun r r' hr => smul_left_injective ℚ h1 hr, hs⟩).symm.toAddEquiv⟩
  · obtain ⟨e⟩ := foamHomology_single_self (qIdentity a 0) 0 j
    have hz : ∀ w : X j ⟶ X 0, w = 0 := fun w => by
      refine Idempotents.Karoubi.Hom.ext (funext fun p => funext fun q => Subtype.ext ?_)
      obtain ⟨ρ, hρd, hρ, he⟩ := BulletHomologySanity.exists_homogeneous (w.f p q).2
      rw [eq_zero_of_degree_neg (n := n) (show -j - -0 < 0 by omega) hρ hρd,
        FoamTwoCategory.foam_zero] at he
      exact he
    have : Subsingleton (X j ⟶ X 0) := ⟨fun u v => by rw [hz u, hz v]⟩
    exact e.toEquiv.subsingleton

/-- `n` dots on a `1`-facet are no differential: the identity of `q^(-2n) 1` is then a class in
degree `(0, -2n)`. -/
theorem foamHomology_dots_no_differential (h : 1 ≤ n) :
    let x : NFoamDiagrams ℚ n := NFoamTest.seq false [⟨1, by omega⟩]
    let a : NFoam ℚ n := FormalSums.of ⟨x⟩
    ∃ φ : qIdentity a (-(2 * (n : ℤ))) ⟶ qIdentity a 0, φ ≠ 0 ∧
      Nontrivial (foamHomology (HomologicalComplex.double φ
        (show (ComplexShape.up ℤ).Rel 0 1 by simp)) 0 (-(2 * (n : ℤ))) : ModuleCat ℚ) := by
  intro x a
  let ρ : FoamCell ℚ := pieceCell ℚ [] (.dot 1 0) [] ^ n
  have hd : FoamTwoCategory.foam (𝟙 x) (𝟙 x) ρ ∈
      Grading.deg (𝟙 x) (𝟙 x) (- -(2 * (n : ℤ)) - -0) := by
    refine NFoamDiagrams.foam_mem_deg (PresentedBicategory.mem_homogeneousPart_of_eq
      (pow_mem_homogeneousPart (FoamHomogeneous.isDeg_pieceCell [] (.dot 1 0) []).mem n) ?_)
    simp [FoamGen.degree]
    ring
  let f : (qIdentity a (-(2 * (n : ℤ)))).X ⟶ (qIdentity a 0).X := fun _ _ => ⟨_, hd⟩
  let φ : qIdentity a (-(2 * (n : ℤ))) ⟶ qIdentity a 0 :=
    ⟨f, (Category.id_comp _).trans (Category.comp_id _)⟩
  refine ⟨φ, fun e => NFoamTest.dots_ne_zero n x rfl (congrArg Subtype.val
    (congrFun (congrFun (congrArg Idempotents.Karoubi.Hom.f e) PUnit.unit) PUnit.unit)), ?_⟩
  let : ∀ x y : NFoamBullet ℚ n, Linear ℚ (x ⟶ y) :=
    Shifted.formalSumsHomLinear ℚ (NFoamBulletDiagrams ℚ n) smul_mem_bulletDegree
  let : Linear ℚ (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear ℚ
  let Q := (toBullet a a).obj (qIdentity a (-(2 * (n : ℤ))))
  let G := (linearCoyoneda ℚ (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj (Opposite.op Q)
  let hr : (ComplexShape.up ℤ).Rel 0 1 := by simp
  let K := HomologicalComplex.double φ hr
  let L := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((toBullet a a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  have h0 : (toBullet a a).map φ = 0 := by
    refine Idempotents.Karoubi.Hom.ext (funext fun p => funext fun q => Subtype.ext ?_)
    exact (BulletHomologySanity.bulletFoam_foam (f := 𝟙 x) (g := 𝟙 x)
      (pow_mem_cells (pieceCell_dot_mem (k := ℚ) (n := n) [] 1 0 []) n)).trans
        (NFoamTest.bullet_dots_zero _ rfl)
  have hd1 : L.d 0 1 = 0 := by
    change G.map ((toBullet a a).map (K.d 0 1)) = 0
    rw [show K.d 0 1 = _ from HomologicalComplex.double_d φ hr (by decide), Functor.map_comp,
      Functor.map_comp, Functor.map_comp, h0]
    simp only [Limits.zero_comp, Limits.comp_zero, Functor.map_zero]
  let e₂ : L.X 0 ≅ G.obj Q :=
    G.mapIso ((toBullet a a).mapIso (HomologicalComplex.doubleXIso₀ φ hr))
  have hz : Limits.IsZero (L.X (-1)) := G.map_isZero ((toBullet a a).map_isZero
    (HomologicalComplex.isZero_double_X φ hr (-1) (by decide) (by decide)))
  let e := ((ShortComplex.LeftHomologyData.ofZeros (L.sc' (-1) 0 1)
    (hz.eq_of_src _ _) hd1).homologyIso ≪≫ e₂)
  let e' := (L.homologyIsoSc' (-1) 0 1 (by simp) (by simp)) ≪≫ e
  have : Nontrivial (Q ⟶ Q) := by
    refine ⟨⟨𝟙 Q, 0, fun e0 => ?_⟩⟩
    refine NFoamTest.bullet_dots_ne_zero (n := n) 0 (by omega)
      (FoamTwoCategory.obj (FoamTwoCategory.label x)) rfl ?_
    rw [pow_zero]
    have h1 := congrArg Subtype.val
      (congrFun (congrFun (congrArg Idempotents.Karoubi.Hom.f e0) PUnit.unit) PUnit.unit)
    refine (BulletHomologySanity.bulletFoam_foam (f := 𝟙 x) (g := 𝟙 x) (one_mem_cells _ _)).symm.trans ?_
    rw [FoamTwoCategory.foam_one]
    exact (congrArg bulletFoam (congrArg Subtype.val
      (Mat_.id_apply_self (qIdentity a (-(2 * (n : ℤ)))).X PUnit.unit)).symm).trans h1
  have : Nontrivial (G.obj Q : ModuleCat ℚ) := this
  exact e'.toLinearEquiv.toEquiv.nontrivial

/-- A complex of two equal terms joined by the identity has no homology in any bidegree, though
its terms receive foams. -/
theorem foamHomology_double_id {a : NFoam k n}
    [Limits.HasZeroObject (Idempotents.Karoubi (a ⟶ a))] (P : Idempotents.Karoubi (a ⟶ a))
    (i j : ℤ) :
    Limits.IsZero (foamHomology (HomologicalComplex.double (𝟙 P)
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)) i j) := by
  let : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  let : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear k
  let G := (linearCoyoneda k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj
    (Opposite.op ((toBullet a a).obj (qIdentity a j)))
  let hr : (ComplexShape.up ℤ).Rel 0 1 := by simp
  let K := HomologicalComplex.double (𝟙 P) hr
  let L := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((toBullet a a).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  have hd : IsIso (K.d 0 1) := by
    rw [HomologicalComplex.double_d _ hr (by decide)]
    infer_instance
  have : IsIso (L.d 0 (0 + 1)) := inferInstanceAs (IsIso (G.map ((toBullet a a).map (K.d 0 1))))
  exact BulletHomologySanity.isZero_homology_of_isIso L 0
    (fun q h₀ h₁ => G.map_isZero ((toBullet a a).map_isZero
      (HomologicalComplex.isZero_double_X _ hr q h₀ h₁))) i

/-- Where the foams on an identity web are the scalars, those from `q^j 1` to `q^t 1` are `K`
for `j = t` and zero otherwise. -/
theorem hom_qIdentity {K : Type} [Field K] {L : List ℕ} (h : HasScalarEnd K n L)
    {a : NFoam K n} (hb : eraseObject (FoamTwoCategory.label (underObj a)) = some L) (t : ℤ) :
    Nonempty (((toBullet a a).obj (qIdentity a t) ⟶ (toBullet a a).obj (qIdentity a t)) ≃+ K) ∧
      ∀ j ≠ t, Subsingleton ((toBullet a a).obj (qIdentity a j) ⟶
        (toBullet a a).obj (qIdentity a t)) := by
  let : ∀ x y : NFoamBullet K n, Linear K (x ⟶ y) :=
    Shifted.formalSumsHomLinear K (NFoamBulletDiagrams K n) smul_mem_bulletDegree
  let : Linear K (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear K
  let X := (toBullet a a).obj (qIdentity a t)
  exact ⟨⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton K (X ⟶ X) (𝟙 X))
    ⟨fun r r' hr => smul_left_injective K (h.id_qIdentity_ne_zero hb t) hr,
      fun w => (h.exists_smul_qIdentity hb t w).imp fun _ hc => hc.symm⟩).symm.toAddEquiv⟩,
    fun j hj => ⟨fun u v => by
      rw [h.qIdentity_hom_eq_zero hb hj u, h.qIdentity_hom_eq_zero hb hj v]⟩⟩

/-- **The homology of the unknot is `[n]`.**  For `n = r + 1` the crossingless unknot of colour `1`
is the digon of `r` and `1` on the `n`-labelled strand, alone in degree `0`: its homology is `ℚ` in
the bidegrees `(0, -r), (0, 2 - r), …, (0, r)` and zero in all others. -/
theorem foamHomology_unknot (r : ℕ) (x : NFoamDiagrams ℚ (r + 1))
    (h : eraseObject (FoamTwoCategory.label x) = some (eraseZeros [r + 1])) (g : x ⟶ x)
    (hg : FoamTwoCategory.word g = mergeWord [] r 1 ++ splitWord [] r 1) :
    let a : NFoam ℚ (r + 1) := FormalSums.of ⟨x⟩
    let D : a ⟶ a := Shifted.oneSum (Shifted.shift g 0)
    let C := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      ((Idempotents.toKaroubi (a ⟶ a)).obj D)
    (∀ l : Fin (r + 1), Nonempty ((foamHomology C 0 (2 * (l : ℤ) - r) : ModuleCat ℚ) ≃+ ℚ)) ∧
      ∀ i j : ℤ, (i ≠ 0 ∨ ∀ l : Fin (r + 1), j ≠ 2 * (l : ℤ) - r) →
        Subsingleton (foamHomology C i j : ModuleCat ℚ) := by
  intro a D C
  obtain ⟨e⟩ := nonempty_digon_iso_sum le_rfl x h g hg
  let G := Idempotents.toKaroubi (a ⟶ a) ⋙ toBullet a a
  let Y := fun t : ℤ => (toBullet a a).obj (qIdentity a t)
  have hs : HasScalarEnd ℚ (r + 1) [r + 1] := hasScalarEnd_replicate (Nat.le_add_left 1 r) 1
  have hb : eraseObject (FoamTwoCategory.label (underObj a)) = some [r + 1] :=
    h.trans (by simp [eraseZeros])
  have hom := hom_qIdentity hs hb
  have split : ∀ j : ℤ, Nonempty ((foamHomology C 0 j : ModuleCat ℚ) ≃+
      ∀ l : Fin (r + 1), Y j ⟶ Y (2 * ((l : ℕ) : ℤ) - r)) := fun j => by
    obtain ⟨u⟩ := foamHomology_single_self ((Idempotents.toKaroubi (a ⟶ a)).obj D) 0 j
    let N : a ⟶ a := ⟨Fin (r + 1), fun l => Shifted.shift (𝟙 x) ((r : ℤ) - 2 * l)⟩
    obtain ⟨f⟩ := nonempty_hom_map_mat G N (Y j)
    have hX : ∀ l : Fin (r + 1), G.obj ((Mat_.embedding _).obj (N.X l)) =
        Y (2 * ((l : ℕ) : ℤ) - r) := fun l => by
      change G.obj (Shifted.oneSum (Shifted.shift (𝟙 x) _)) =
        G.obj (Shifted.oneSum (Shifted.shift (𝟙 x) _))
      rw [neg_sub]
    let v : (Y j ⟶ G.obj D) ≃+ (Y j ⟶ G.obj N) :=
      { (G.mapIso e).homToEquiv (Z := Y j) with
        map_add' := fun p q => Preadditive.add_comp .. }
    let w : (∀ l : Fin (r + 1), Y j ⟶ G.obj ((Mat_.embedding _).obj (N.X l))) ≃+
        ∀ l : Fin (r + 1), Y j ⟶ Y (2 * ((l : ℕ) : ℤ) - r) :=
      AddEquiv.piCongrRight fun l =>
        { (eqToIso (hX l)).homToEquiv (Z := Y j) with
          map_add' := fun p q => Preadditive.add_comp .. }
    exact ⟨u.trans (v.trans (f.trans w))⟩
  refine ⟨fun l => ?_, fun i j hij => ?_⟩
  · obtain ⟨s⟩ := split (2 * (l : ℤ) - r)
    obtain ⟨c⟩ := (hom (2 * (l : ℤ) - r)).1
    have hne : ∀ l' ≠ l, Subsingleton (Y (2 * (l : ℤ) - r) ⟶ Y (2 * ((l' : ℕ) : ℤ) - r)) :=
      fun l' hl => (hom _).2 _ fun e => hl (Fin.ext (by omega))
    let p : (∀ l' : Fin (r + 1), Y (2 * (l : ℤ) - r) ⟶ Y (2 * ((l' : ℕ) : ℤ) - r)) →+
        (Y (2 * (l : ℤ) - r) ⟶ Y (2 * (l : ℤ) - r)) := Pi.evalAddMonoidHom _ l
    refine ⟨s.trans ((AddEquiv.ofBijective p ⟨fun w w' hw => funext fun l' => ?_,
      fun y => ⟨Pi.single l y, by simp [p]⟩⟩).trans c)⟩
    rcases eq_or_ne l' l with rfl | hl
    · exact hw
    · exact (hne l' hl).elim _ _
  · by_cases hi : i = 0
    · subst hi
      obtain ⟨s⟩ := split j
      have : ∀ l : Fin (r + 1), Subsingleton (Y j ⟶ Y (2 * ((l : ℕ) : ℤ) - r)) := fun l =>
        (hom _).2 j (hij.resolve_left (fun e => e rfl) l)
      exact s.toEquiv.subsingleton
    · exact ModuleCat.subsingleton_of_isZero (foamHomology_single _ 0 i j hi)

/-- There are such webs: the test above is about a web for every `n`. -/
theorem exists_unknot_web (r : ℕ) : ∃ (x : NFoamDiagrams ℚ (r + 1)) (g : x ⟶ x),
    eraseObject (FoamTwoCategory.label x) = some (eraseZeros [r + 1]) ∧
      FoamTwoCategory.word g = mergeWord [] r 1 ++ splitWord [] r 1 := by
  let x : NFoamDiagrams ℚ (r + 1) := NFoamTest.seq false [⟨r + 1, by omega⟩]
  have h : eraseObject (FoamTwoCategory.label x) = some (eraseZeros [r + 1]) := rfl
  exact ⟨x, FoamTwoCategory.web (mergeWord [] r 1 ++ splitWord [] r 1) (by
    rw [h]
    rw [PresentedBicategory.wordAct_append]
    refine (congrArg _ (wordAct_splitWord (n := r + 1) [] r 1 [])).trans ?_
    exact wordAct_mergeWord [] r 1 [] le_rfl), h, rfl⟩

end FoamCat.FoamHomologySanity

end
