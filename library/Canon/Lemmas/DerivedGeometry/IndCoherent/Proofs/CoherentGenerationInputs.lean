import Canon.Bridge.Proofs.DerivedGeometry.ModuleExactSquares
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentGeneration
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.UnitHomologyAt
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology

/-!
# Inputs for the generation of quasi-coherent by coherent sheaves

Over an algebra coherent over itself, such as one with homology in degree zero alone, the algebra
is a coherent compact generator of the modules.  And if connectivity and coconnectivity of
quasi-coherent sheaves are detected on a finite family of affine opens, so are bounds on the
degrees of their homology that hold on every affine open.  These are the hypotheses of
`CoherentGeneration` on points and on boundedness.

## Main results

* `DerivedGeometry.isZero_of_forall_hom_unit_eq_zero`;
* `DerivedGeometry.exists_coherent_generator_at`;
* `DerivedGeometry.isCoherent_unit_of_homologyVanishes`;
* `DerivedGeometry.Prestack.isCoherent_unit_of_isClassical`;
* `DerivedGeometry.Prestack.exists_uniform_bounds_of_cover`;
* `DerivedGeometry.Prestack.coherentValues_evaluation_of_compact_of_isClassical`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
  InfinityFoundations InfinityCat
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- An algebra with homology in degree zero alone is coherent over itself. -/
theorem isCoherent_unit_of_homologyVanishes (A : DGAlgCat.{u} k)
    (h : ∀ n : ℤ, n ≠ 0 → (SemifreeModule.unit A).toDGModule.HomologyVanishes n) :
    (SemifreeModule.unit A).toDGModule.IsCoherent := by
  refine ⟨⟨0, 0, fun n hn => h n (by omega)⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact SemifreeModule.hasFiniteHomology_unit_zero
  · exact ⟨∅, by simp, (h n hn).trans le_sup_right⟩

/-- A module to which all maps from the shifts of the algebra vanish is zero. -/
theorem isZero_of_forall_hom_unit_eq_zero {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [HasShift (hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) ℤ]
    [Preadditive (hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
      (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) n).Additive]
    (φ : SuspensionIso (underlying (modProj (algebraVertex R)) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj
        (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) (1 : ℤ)))
    (b : hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}))
    (hb : ∀ (n : ℤ) (f : (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :
      hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}))⟦n⟧ ⟶ b), f = 0) :
    IsZero b := by
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := ‹_›
  have := quasicategory_moduleCategory R
  have := (isStableCategory_underlying_modProj (v := algebraVertex R)).quasicategory
  let U := (SemifreeModule.unit R.1.obj).shift 0
  obtain ⟨x, rfl⟩ : ∃ x, b = hoObj x := ⟨b.as.as, rfl⟩
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  have hM : ∀ n, M.toDGModule.HomologyVanishes n := fun n => by
    let X : hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) :=
      hoObj (moduleObject R M)
    let Y := X⟦-n⟧
    let E : hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) :=
      hoObj (moduleObject R U)
    let adj := (shiftEquiv (hoFunctor.obj
      (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) n).toAdjunction
    have hzero : ∀ g : E ⟶ Y, g = 0 := fun g => (adj.homEquiv E X).symm.injective
      ((hb n ((adj.homEquiv E X).symm g)).trans
        ((adj.homEquiv_counit E X 0).trans (by rw [Functor.map_zero, zero_comp]; rfl)).symm)
    obtain ⟨N, hN⟩ := exists_eq_moduleObject (R := R) Y.as.as
    have h0 : N.toDGModule.HomologyVanishes 0 :=
      (forall_hom_shift_unit_eq_zero_iff R 0 N).1 fun f => by
        let e : hoObj (moduleObject R N) ≅ Y := eqToIso (congrArg hoObj hN.symm)
        exact (cancel_mono e.hom).1 ((hzero (f ≫ e.hom)).trans zero_comp.symm)
    have h1 := (homologyVanishes_iff_of_shift_iso φ (x := moduleObject R M) (y := Y.as.as)
      (m := -n) (Iso.refl _) 0).1 ((forall_tupleOf_iff_of_iso (R := R) (x := Y.as.as)
        (eqToIso (congrArg hoObj hN)) (fun M => M.HomologyVanishes 0)
        (fun g h hgh hN => hN.of_maps g h hgh)).2 h0)
    have h2 := (forall_tupleOf_iff_of_iso (R := R) (x := moduleObject R M) (M := M) (Iso.refl _)
      (fun M => M.HomologyVanishes (0 - -n)) (fun g h hgh hN => hN.of_maps g h hgh)).1 h1
    rwa [zero_sub, neg_neg] at h2
  exact isZero_hoObj_of_isZeroVertex (toModuleCategory_vertexOf M ▸
    isZeroVertex_app_iso (moduleNerveIso R)
      (isZeroVertex_of_acyclic (W := (M : (semifreeModules R).Obj)) hM))

/-- Over an algebra coherent over itself the algebra is a coherent compact generator. -/
theorem exists_coherent_generator_at {v : (DGAlgebra k) _⦋0⦌}
    [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
      (underlying (modProj v) : SSet.{u + 1})) n).Additive]
    (φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    (hself : (SemifreeModule.unit (algebraOf v).1.obj).toDGModule.IsCoherent) :
    ∃ (γ : Type u) (G : γ → hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      (∀ a, factorsFiniteSums.{u} _ (G a) ∧ coherentValues v (G a)) ∧
      ∀ b, (∀ (a : γ) (n : ℤ) (f : (G a)⟦n⟧ ⟶ b), f = 0) → IsZero b := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := ‹_›
  have := quasicategory_moduleCategory R
  have := (isStableCategory_underlying_modProj (v := algebraVertex R)).quasicategory
  let U := (SemifreeModule.unit R.1.obj).shift 0
  refine ⟨PUnit, fun _ => hoObj (moduleObject R U), fun _ => ⟨factorsFiniteSums_shift_unit R 0,
    (forall_tupleOf_iff_of_iso (R := R) (x := moduleObject R U) (Iso.refl _)
      (fun M => M.IsCoherent) (fun g h hgh hN => hN.of_maps g h hgh)).2
        (SemifreeModule.isCoherent_shift hself 0)⟩,
      fun b hb => isZero_of_forall_hom_unit_eq_zero φ b fun n f => hb ⟨⟩ n f⟩

namespace Prestack

/-- On a classical prestack the algebra of each affine open is coherent over itself, so it is a
coherent compact generator there. -/
theorem isCoherent_unit_of_isClassical {Z : Prestack k} (hZ : IsClassical Z)
    {p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hp : IsAffineOpenPoint Z p.1.1) :
    (SemifreeModule.unit
      (algebraOf ((dgPoints.algebra Z).app _ p)).1.obj).toDGModule.IsCoherent := by
  refine isCoherent_unit_of_homologyVanishes _ fun n hn =>
    (SemifreeModule.homologyVanishes_unit_iff n).2 fun a ha hd => ?_
  rcases lt_or_gt_of_ne hn with hn | hn
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Z).app _ p)).2
    exact ⟨0, zero_mem _, by rw [G.eq_zero_of_neg hn ha, map_zero]⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    have h := hZ.isTruncated p.1.1 hp m (by omega)
    rw [show Z.proj.app _ p.1.1 = (toAnimated k).app _ ((dgPoints.algebra Z).app _ p) from p.2] at h
    have := (homotopyGroupEquiv ((dgPoints.algebra Z).app _ p) (0 : Fin 1)
      m).injective.subsingleton
    obtain ⟨b, hb, hba⟩ := (CommDGAlgCat.toHomologyModule_eq_zero_iff
      (A := (simplexAlgebra ((dgPoints.algebra Z).app _ p) (0 : Fin 1)).1) ⟨a, ha, hd⟩).1
        (Subsingleton.elim _ _)
    exact ⟨b, hb, hba⟩

variable {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]

/-- Bounds on the homology of a sheaf on finitely many affine opens give bounds on all of them,
if connectivity and coconnectivity are detected on those. -/
theorem exists_uniform_bounds_of_cover {κ : Type w} [Finite κ]
    {y : κ → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)))
    (hD : IsStableCategory (QCoh Z : SSet.{u + 1}))
    (hev : ∀ p, SSet.PreservesSmallColimits.{u} (underlyingEvaluation Z p))
    (hP : ∀ F, (∀ i a (n : ℤ), n < 0 →
        ((valueTuple Z F (y i)).obj a).toDGModule.HomologyVanishes n) → F ∈ connectiveSheaves Z)
    (hQ : ∀ F, (∀ i a (n : ℤ), 0 < n →
        ((valueTuple Z F (y i)).obj a).toDGModule.HomologyVanishes n) →
      ∀ p, IsAffineOpenPoint Z p.1.1 → ∀ a, ∀ n : ℤ, 0 < n →
        ((valueTuple Z F p).obj a).toDGModule.HomologyVanishes n)
    (X : hoFunctor.obj (QCoh Z : SSet.{u + 1}))
    (hX : ∀ i, coherentValues _
      ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X)) :
    ∃ b c : ℤ, ∀ p, IsAffineOpenPoint Z p.1.1 → ∀ a, ∀ n : ℤ, n < b ∨ c < n →
      ((valueTuple Z X.as.as p).obj a).toDGModule.HomologyVanishes n := by
  have := hD.quasicategory
  choose lo hi hlh using fun (q : Σ i, Fin (valueTuple Z X.as.as (y i)).index.card) =>
    (hX q.1 q.2).1
  obtain ⟨b, hb⟩ := Finite.exists_ge lo
  obtain ⟨c, hc⟩ := Finite.exists_le hi
  -- shifting moves the vanishing at every point
  have hshift : ∀ (p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (d m : ℤ),
      (∀ a, ((valueTuple Z (X⟦-d⟧).as.as p).obj a).toDGModule.HomologyVanishes m) ↔
        ∀ a, ((valueTuple Z X.as.as p).obj a).toDGModule.HomologyVanishes (m + d) :=
    fun p d m => by
      have hM := isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ p)
      have := hM.quasicategory
      refine (forall_homologyVanishes_shift_iff ψ hD (underlyingEvaluation Z p)
        ((preservesSmallColimits_iff _).1 (hev p) _ fun _ => inferInstance)
        (fun x hx => isZeroVertex_app_of_preservesSmallColimits (hev p) hM.exists_zero hx)
        X (-d) m).trans ?_
      rw [sub_neg_eq_add]
      exact Iff.rfl
  have hlow := hP (X⟦-b⟧).as.as fun i a n hn => (hshift (y i) b n).2
    (fun a => hlh ⟨i, a⟩ _ (Or.inl (by have := hb ⟨i, a⟩; omega))) a
  have hhigh := hQ (X⟦-c⟧).as.as fun i a n hn => (hshift (y i) c n).2
    (fun a => hlh ⟨i, a⟩ _ (Or.inr (by have := hc ⟨i, a⟩; omega))) a
  refine ⟨b, c, fun p hp a n hn => ?_⟩
  rcases hn with hn | hn
  · have h := (hshift p b (n - b)).1 fun a => hlow p a _ (by omega)
    rw [sub_add_cancel] at h
    exact h a
  · have h := (hshift p c (n - c)).1 fun a => hhigh p hp a _ (by omega)
    rw [sub_add_cancel] at h
    exact h a

section Classical

variable [∀ v : (DGAlgebra k) _⦋0⦌,
    HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
  [∀ v : (DGAlgebra k) _⦋0⦌, Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌, HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ (v : (DGAlgebra k) _⦋0⦌) (n : ℤ),
    (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) n).Additive]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    CategoryTheory.IsTriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ v : (DGAlgebra k) _⦋0⦌,
    HasCoproducts.{u} (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]

omit [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ] in
/-- On a classical prestack locally almost of finite type a compact sheaf is coherent at each
affine open from which pushforward preserves coproducts. -/
theorem coherentValues_evaluation_of_compact_of_isClassical
    (φ : ∀ v : (DGAlgebra k) _⦋0⦌, SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ v : (DGAlgebra k) _⦋0⦌,
      ∀ T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
        T ∈ distTriang _ ↔ IsCofiberTriangle (φ v) T)
    (hZ : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hcl : IsClassical Z)
    {p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hp : IsAffineOpenPoint Z p.1.1)
    {R : hoFunctor.obj (underlying (modProj ((dgPoints.algebra Z).app _ p)) : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh Z : SSet.{u + 1})}
    (adj : (hoFunctor.map (underlyingEvaluation Z p)).toFunctor ⊣ R) [R.Additive]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) R]
    {X : hoFunctor.obj (QCoh Z : SSet.{u + 1})} (hX : factorsFiniteSums.{u} _ X) :
    coherentValues _ ((hoFunctor.map (underlyingEvaluation Z p)).toFunctor.obj X) :=
  coherentValues_evaluation_of_compact hZ hp (φ _) (hdist _) adj
    (exists_coherent_generator_at (φ _) (isCoherent_unit_of_isClassical hcl hp)) hX

end Classical

end Prestack

end DerivedGeometry

end
