import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothWeakPushout
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.HomotopicMaps
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses

/-!
# Smooth squares of semifree algebras

A smooth map `ψ : R ⟶ S` of semifree algebras and a map `φ : R ⟶ T` are completed by the cobase
change of a cell model of `ψ` to a square, commutative up to homotopy, whose side opposite to `ψ`
is smooth and whose `H₀` has a point over each compatible pair of points of `H₀(S)` and `H₀(T)`.

## Main results

* `DerivedGeometry.exists_smooth_square`: the square.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Composites of maps give composites of classes of edges. -/
theorem homMk_algebraEdge_comp (f : R.1 ⟶ S.1) (g : S.1 ⟶ T.1) :
    homMk (V := (truncation 2).obj (DGAlgebra k)) (algebraEdge f).toTruncated ≫
        homMk (algebraEdge g).toTruncated =
      homMk (algebraEdge (f ≫ g)).toTruncated := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom f) (algebraMapHom g)
    (algebraMapHom (f ≫ g))).2 (homOfMap_comp f g).symm
  exact (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1
    ⟨c.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)⟩

/-- The identity map has the class of the identity edge. -/
theorem homMk_algebraEdge_id (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    homMk (V := (truncation 2).obj (DGAlgebra k)) (algebraEdge (𝟙 R.1)).toTruncated = 𝟙 _ :=
  (congrArg (fun e : Edge (algebraVertex R) (algebraVertex R) =>
      homMk (V := (truncation 2).obj (DGAlgebra k)) e.toTruncated)
    (Edge.ext (algebraEdge_id_edge_eq R))).trans (Truncated.HomotopyCategory.homMk_id _)

/-- Maps with one class induce one map on `H₀`. -/
theorem mapZeroHomology_eq_of_homMk_eq {f g : R.1 ⟶ S.1}
    (h : homMk (V := (truncation 2).obj (DGAlgebra k)) (algebraEdge f).toTruncated =
      homMk (algebraEdge g).toTruncated) :
    mapZeroHomology f = mapZeroHomology g := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (algebraEdge f)
    (algebraEdge (𝟙 S.1)) (algebraEdge g)).2 (by
      rw [homMk_algebraEdge_id]
      exact (Category.comp_id _).trans h)
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_compStruct c
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨GS⟩ := FreeGenerators.nonempty_of_isSemifree S.2
  have e := mapZeroHomology_eval GS GR H
  rw [h₀, h₁, Category.comp_id] at e
  exact e.symm

/-- **Smooth squares.** -/
theorem exists_smooth_square (ψ : R.1 ⟶ S.1) (hψ : IsFlatMap ψ)
    (hψs : (zeroHomologyMap ψ).toRingHom.Smooth) (φ : R.1 ⟶ T.1) :
    ∃ (U : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ U.1) (φ'' : S.1 ⟶ U.1),
      Nonempty (Edge.CompStruct (algebraEdge ψ) (algebraEdge φ'') (algebraEdge (φ ≫ χ))) ∧
      IsFlatMap χ ∧ (zeroHomologyMap χ).toRingHom.Smooth ∧
      ∀ (L : Type u) [Field L] (u : T.1.zeroHomology →+* L) (v : S.1.zeroHomology →+* L),
        u.comp (zeroHomologyMap φ).toRingHom = v.comp (zeroHomologyMap ψ).toRingHom →
        ∃ (L' : Type u) (_ : Field L') (j : L →+* L') (w : U.1.zeroHomology →+* L'),
          w.comp (zeroHomologyMap χ).toRingHom = j.comp u ∧
            w.comp (zeroHomologyMap φ'').toRingHom = j.comp v := by
  have := quasicategory_dgAlgebra k
  obtain ⟨E, q, hq, -, hb, hinv⟩ := CellExtension.exists_semifree_factorization ψ
  obtain ⟨hEf, hEs⟩ := isFlatMap_and_smooth_incl (X := R) (X₁ := S) (φ := ψ)
    ((isSmooth_toAnimated_morphismEdge_iff (X := R) (Y := S) ψ).2
      ⟨hψ, by rwa [mapZeroHomology_eq_zeroHomologyMap]⟩) E q hq hb
  let A : {R : CommDGAlgCat.{u} k // IsSemifree R} := E.semifreeTotal
  let U : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    CellExtension.semifreeTotal (B := T) (E.push φ)
  let χ : T.1 ⟶ U.1 := (E.push φ).incl
  let a : R.1 ⟶ A.1 := E.incl
  let b : A.1 ⟶ U.1 := E.pushHom φ
  have hcomm : a ≫ b = φ ≫ χ := E.incl_pushHom φ
  let cl {P Q : {R : CommDGAlgCat.{u} k // IsSemifree R}} (f : P.1 ⟶ Q.1) :=
    homMk (V := (truncation 2).obj (DGAlgebra k)) (algebraEdge f).toTruncated
  let q' : A.1 ⟶ S.1 := q
  have hiso : IsIso (cl q') := (isInvertibleEdge_iff_isIso_homMk _).1
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 hinv)
  obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := DGAlgebra k) (inv (cl q') ≫ cl b)
  obtain ⟨φ'', hφ''⟩ := exists_algebraEdge_eq e
  have hcl : cl φ'' = inv (cl q') ≫ cl b :=
    (congrArg (fun x : Edge (algebraVertex S) (algebraVertex U) =>
      homMk (V := (truncation 2).obj (DGAlgebra k)) x.toTruncated) (Edge.ext hφ'')).trans he
  have hq'' : cl q' ≫ cl φ'' = cl b := by rw [hcl, IsIso.hom_inv_id_assoc]
  have hsq : cl ψ ≫ cl φ'' = cl (φ ≫ χ) := by
    rw [← hcomm, show ψ = a ≫ q' from hq.symm]
    simp only [cl, ← homMk_algebraEdge_comp, Category.assoc] at hq'' ⊢
    rw [hq'']
  obtain ⟨hχf, hχs⟩ := E.isFlatMap_and_smooth_push φ R.2 T.2 hEf hEs
  refine ⟨U, χ, φ'', (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2 hsq, hχf,
    mapZeroHomology_eq_zeroHomologyMap χ ▸ hχs, fun L _ u v huv => ?_⟩
  -- the point of the cobase change
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨GT⟩ := FreeGenerators.nonempty_of_isSemifree T.2
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  let _ : Algebra k L := (u.comp (algebraMap k T.1.zeroHomology)).toAlgebra
  let χ₁ : T.1.zeroHomology →ₐ[k] L := { u with commutes' := fun _ => rfl }
  have hv : ∀ s, v (mapZeroHomology ψ s) = u (mapZeroHomology φ s) := fun s => by
    rw [mapZeroHomology_eq_zeroHomologyMap, mapZeroHomology_eq_zeroHomologyMap]
    exact (RingHom.congr_fun huv s).symm
  have hvk : ∀ c, v (algebraMap k S.1.zeroHomology c) = algebraMap k L c := fun c => by
    rw [← (mapZeroHomology ψ).commutes c, hv, (mapZeroHomology φ).commutes c]
    rfl
  let χ₂ : A.1.zeroHomology →ₐ[k] L :=
    ({ v with commutes' := hvk } : S.1.zeroHomology →ₐ[k] L).comp (mapZeroHomology q')
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := CellExtension.exists_zeroHomology_push_desc φ GR GT GA χ₁ χ₂ fun s => by
    show v (mapZeroHomology q' (mapZeroHomology a s)) = u (mapZeroHomology φ s)
    rw [← mapZeroHomology_comp_apply, show a ≫ q' = ψ from hq, hv]
  refine ⟨L, inferInstance, RingHom.id L, Ψ.toRingHom, RingHom.ext fun x => ?_,
    RingHom.ext fun x => ?_⟩
  · show Ψ (zeroHomologyMap χ x) = u x
    rw [← mapZeroHomology_eq_zeroHomologyMap]
    exact hΨ₁ x
  · show Ψ (zeroHomologyMap φ'' x) = v x
    obtain ⟨e', he'⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := DGAlgebra k) (inv (cl q'))
    obtain ⟨r, hr⟩ := exists_algebraEdge_eq e'
    have hclr : cl r = inv (cl q') :=
      (congrArg (fun x : Edge (algebraVertex S) (algebraVertex A) =>
        homMk (V := (truncation 2).obj (DGAlgebra k)) x.toTruncated) (Edge.ext hr)).trans he'
    have h₁ : mapZeroHomology φ'' = mapZeroHomology (r ≫ b) := by
      refine mapZeroHomology_eq_of_homMk_eq ?_
      rw [← homMk_algebraEdge_comp]
      exact hcl.trans (congrArg (· ≫ _) hclr.symm)
    have h₂ : mapZeroHomology (r ≫ q') = mapZeroHomology (𝟙 S.1) := by
      refine mapZeroHomology_eq_of_homMk_eq ?_
      rw [← homMk_algebraEdge_comp, homMk_algebraEdge_id]
      exact (congrArg (· ≫ _) hclr).trans (IsIso.inv_hom_id _)
    rw [← mapZeroHomology_eq_zeroHomologyMap, h₁, mapZeroHomology_comp_apply]
    refine (hΨ₂ _).trans ?_
    show v (mapZeroHomology q' (mapZeroHomology r x)) = v x
    rw [← mapZeroHomology_comp_apply, h₂, mapZeroHomology_id_apply]

end DerivedGeometry

end
