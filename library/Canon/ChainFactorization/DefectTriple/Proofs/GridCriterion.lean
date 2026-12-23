import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.BifunctorUniqueness
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherTheory.DefectTriples.GridRestriction

/-!
# Centres compared on grids

For a symmetric monoidal target, an algebra over the little `(d + 1)`-cubes agrees with the
algebra part of an action on the products of little intervals with little cubes as soon as it
does so on the products of grids with little cubes: the intervals are detected on grids.

## Main results

* `FurtherTheory.isHigherCentre_iff_grid`.
* `FurtherTheory.areNaturallyEquivalentOver_cubesProduct_of_grid`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
open SSet InfinityCat FactorizationHomology ChainFactorization FieldTheoryResults.DefectTriple

noncomputable section

namespace FurtherTheory


variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {d : ℕ}

/-- Two maps of two variables on little intervals and `L` are equivalent if they are so on grids
of intervals. -/
theorem areNaturallyEquivalentOver_of_grid [IsSymmetricMonoidal q] {L : SSet.{u}}
    [Quasicategory L] {p : L ⟶ NFin.{u}} (b b' : (cubeFamilies.{u} 1 : SSet.{u}) ⊗ L ⟶ V)
    (hb : b ≫ q = smashProj (cubeFamilies.proj 1) p)
    (hb' : b' ≫ q = smashProj (cubeFamilies.proj 1) p)
    (hbc : ∀ e x, IsCoCartesianEdge (cubeFamilies.proj 1) e →
      IsCoCartesianEdge q (b.app _ (e, L.σ 0 x)))
    (hbc' : ∀ e x, IsCoCartesianEdge (cubeFamilies.proj 1) e →
      IsCoCartesianEdge q (b'.app _ (e, L.σ 0 x)))
    (h : AreNaturallyEquivalentOver q (CubeGrid.toCubeFamilies 1 ▷ L ≫ b)
      (CubeGrid.toCubeFamilies 1 ▷ L ≫ b')) :
    AreNaturallyEquivalentOver q b b' := by
  have : InnerFibration (cubeFamilies.proj.{u} 1) := (isCoCartesianFibration_cubeFamilies 1).1
  exact areNaturallyEquivalentOver_of_grid_left (π := 𝟙 _) (σ := 𝟙 _)
    ⟨Category.id_comp _, fun e he => he⟩
    (by rw [Category.comp_id]; exact CatTransfer.areNaturallyEquivalentOver_rfl _)
    (by rw [Category.comp_id]; exact CatTransfer.areNaturallyEquivalentOver_rfl _)
    b b' hb hb' hbc hbc' h

/-- The map of two variables of a constant family. -/
theorem uncurry_const {X T : SSet.{u}} (c : ((ihom X).obj NFin.{u}) _⦋0⦌) :
    uncurry (SSet.const c : T ⟶ (ihom X).obj NFin.{u}) =
      fst X T ≫ (homVertexEquiv X NFin.{u}).symm c := by
  rw [homVertexEquiv_symm_eq_lift_ev, MonoidalClosed.uncurry_eq, ← Category.assoc]
  congr 1

/-- A family of maps over a map to pointed sets is a map of two variables over it. -/
theorem uncurry_comp {X T : SSet.{u}} (φ : X ⟶ NFin.{u}) (f : T ⟶ (ihom X).obj V)
    (hf : Subcomplex.range f ≤ fibre ((ihom X).map q) (homVertexEquiv X NFin.{u} φ)) :
    uncurry f ≫ q = fst X T ≫ φ := by
  have hc : f ≫ (ihom X).map q = SSet.const (homVertexEquiv X NFin.{u} φ) := by
    have := congrArg ((Subcomplex.lift f hf) ≫ ·) (fibre_ι_comp ((ihom X).map q)
      (homVertexEquiv X NFin.{u} φ))
    rw [← Category.assoc, Subcomplex.lift_ι, comp_const] at this
    exact this
  rw [← uncurry_natural_right, hc, uncurry_const, Equiv.symm_apply_apply]

/-- The map of two variables of a family, on an edge and a point, is the member at the point. -/
theorem uncurry_app_σ {X T : SSet.{u}} (f : T ⟶ (ihom X).obj V) (a : X _⦋1⦌) (t : T _⦋0⦌) :
    (uncurry f).app _ (a, T.σ 0 t) = ((homVertexEquiv X V).symm (f.app _ t)).app _ a := by
  have h : lift (𝟙 X) (SSet.const t) ≫ uncurry f = (homVertexEquiv X V).symm (f.app _ t) := by
    rw [homVertexEquiv_symm_eq_lift_ev, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
      const_comp]
  rw [← h]
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (uncurry f).app (op ⦋1⦌)
    ((a, T.map r.op t) : (X ⊗ T : SSet.{u}) _⦋1⦌)) (Subsingleton.elim _ _)

/-- A vertex of a full subcomplex satisfies the condition. -/
theorem of_mem_fullSubcomplex {X : SSet.{u}} {P : Set (X _⦋0⦌)} {x : X _⦋0⦌}
    (h : x ∈ (InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)) : x ∈ P := by
  have := h (𝟙 _)
  rwa [op_id, Functor.map_id_apply] at this

/-- A vertex in a fibre of post-composition is a map over the map of that fibre. -/
theorem vertex_over {X : SSet.{u}} {φ : X ⟶ NFin.{u}} (x : ((ihom X).obj V) _⦋0⦌)
    (hx : x ∈ (fibre ((ihom X).map q) (homVertexEquiv X NFin.{u} φ)).obj (op ⦋0⦌)) :
    (homVertexEquiv X V).symm x ≫ q = φ := by
  rw [← homVertexEquiv_symm_map_app]
  exact (Equiv.symm_apply_eq _).2 ((vertex_mem_fibre_iff _ _ _).1 hx)

variable (q d)

/-- The algebra part of an action, read on intervals and cubes, has coCartesian values at a
coCartesian edge and a point. -/
theorem isCoCartesianEdge_action (A : ((ihom (nerve ModuleFamily.{u} ⊗
      (cubeFamilies.{u} d : SSet.{u}))).obj V) _⦋0⦌)
    (hA : A ∈ (FunBitensor moduleEnvelope (cubeFamilies.proj d) q).obj _)
    (e : (cubeFamilies.{u} 1 : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge (cubeFamilies.proj 1) e)
    (x : (cubeFamilies.{u} d : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q (((homVertexEquiv _ V).symm A).app _
      (intervalModules.app _ e, (cubeFamilies.{u} d : SSet.{u}).σ 0 x)) :=
  of_mem_fullSubcomplex hA.2 _ _ (isCoCartesianEdge_intervalModules e he)
    (isCoCartesianEdge_σ_zero (D := FinPtd.{u}) (isCoCartesianFibration_cubeFamilies d).1 x)

/-- An algebra over the cubes, read on products, has coCartesian values at a coCartesian edge
and a point. -/
theorem isCoCartesianEdge_algebra (A : ((ihom (cubeFamilies.{u} (d + 1) : SSet.{u})).obj V) _⦋0⦌)
    (hA : A ∈ (FunTensor (cubeFamilies.proj (d + 1)) q).obj _)
    (e : (cubeFamilies.{u} 1 : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge (cubeFamilies.proj 1) e)
    (x : (cubeFamilies.{u} d : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q (((homVertexEquiv _ V).symm A).app _
      ((cubesProduct (Nat.add_comm 1 d)).app _ (e, (cubeFamilies.{u} d : SSet.{u}).σ 0 x))) :=
  (of_mem_fullSubcomplex hA.2).2 _ (isCoCartesianEdge_cubesProduct_σ _ e he x)

/-- The colours of intervals, paired with cubes, lie over their products. -/
theorem whiskerRight_smashProj :
    (intervalModules.{u} ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
      smashProj moduleEnvelope (cubeFamilies.proj d) =
      smashProj (cubeFamilies.proj 1) (cubeFamilies.proj d) := by
  rw [← intervalModules_comp_moduleEnvelope]
  rfl

/-- A centre, compared on products of grids with cubes. -/
theorem isHigherCentre_iff_grid [IsSymmetricMonoidal q]
    (B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌)
    (Z : (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) _⦋0⦌) :
    IsHigherCentre q d B Z ↔
      ∃ F : (algebraActions (cubeFamilies.proj.{u} d) q B : SSet.{u}) _⦋0⦌,
        IsCentre (cubeFamilies.proj.{u} d) q B F ∧
          AreNaturallyEquivalentOver q
            ((gridModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫ (homVertexEquiv _ V).symm F.1)
            (gridProduct d ≫ (homVertexEquiv _ V).symm Z.1) := by
  refine exists_congr fun F => and_congr_right fun _ => ?_
  rw [← toCubeFamilies_cubesProduct d (Nat.add_comm 1 d), ← toCubeFamilies_intervalModules,
    comp_whiskerRight, Category.assoc, Category.assoc]
  refine ⟨CatTransfer.areNaturallyEquivalentOver_comp_left _, fun h => ?_⟩
  have := quasicategory_cubeFamilies.{u} d
  refine areNaturallyEquivalentOver_of_grid (p := cubeFamilies.proj d) _ _ ?_ ?_
    (fun e x he => isCoCartesianEdge_action q d F.1 F.2.1 e he x)
    (fun e x he => isCoCartesianEdge_algebra q d Z.1 Z.2 e he x) h
  · rw [Category.assoc, (vertex_over F.1 F.2.1.1), whiskerRight_smashProj]
  · rw [Category.assoc, (of_mem_fullSubcomplex Z.2.2).1, cubesProduct_comp_proj]

/-- Two maps of two variables on intervals and cubes with a parameter are equivalent if they
are so on grids of intervals. -/
theorem areNaturallyEquivalentOver_of_grid_param [IsSymmetricMonoidal q] {T : SSet.{u}}
    [Quasicategory T]
    (b b' : ((cubeFamilies.{u} 1 : SSet.{u}) ⊗ (cubeFamilies.{u} d : SSet.{u})) ⊗ T ⟶ V)
    (hb : b ≫ q = fst _ _ ≫ smashProj (cubeFamilies.proj 1) (cubeFamilies.proj d))
    (hb' : b' ≫ q = fst _ _ ≫ smashProj (cubeFamilies.proj 1) (cubeFamilies.proj d))
    (hbc : ∀ e x t, IsCoCartesianEdge (cubeFamilies.proj 1) e → IsCoCartesianEdge q
      (b.app _ ((e, (cubeFamilies.{u} d : SSet.{u}).σ 0 x), T.σ 0 t)))
    (hbc' : ∀ e x t, IsCoCartesianEdge (cubeFamilies.proj 1) e → IsCoCartesianEdge q
      (b'.app _ ((e, (cubeFamilies.{u} d : SSet.{u}).σ 0 x), T.σ 0 t)))
    (h : AreNaturallyEquivalentOver q
      ((CubeGrid.toCubeFamilies 1 ▷ (cubeFamilies.{u} d : SSet.{u})) ▷ T ≫ b)
      ((CubeGrid.toCubeFamilies 1 ▷ (cubeFamilies.{u} d : SSet.{u})) ▷ T ≫ b')) :
    AreNaturallyEquivalentOver q b b' := by
  have := quasicategory_cubeFamilies.{u} d
  have : Quasicategory ((cubeFamilies.{u} d : SSet.{u}) ⊗ T : SSet.{u}) :=
    quasicategory_tensorObj _ _
  have key := areNaturallyEquivalentOver_of_grid (q := q)
    (p := fst (cubeFamilies.{u} d : SSet.{u}) T ≫ cubeFamilies.proj d)
    ((α_ _ _ _).inv ≫ b) ((α_ _ _ _).inv ≫ b') (by rw [Category.assoc, hb]; rfl)
    (by rw [Category.assoc, hb']; rfl) (fun e l he => hbc e l.1 l.2 he)
    (fun e l he => hbc' e l.1 l.2 he)
    (by
      rw [associator_inv_naturality_left_assoc, associator_inv_naturality_left_assoc]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left _ h)
  have := CatTransfer.areNaturallyEquivalentOver_comp_left (α_ _ _ _).hom key
  rwa [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc] at this

/-- The algebra parts of a family of actions agree with a family of algebras on the products of
little intervals with cubes if they do so on the products of grids with cubes. -/
theorem areNaturallyEquivalentOver_cubesProduct_of_grid [IsSymmetricMonoidal q]
    (HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u}))
    {S : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (ihom (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u}))).obj V}
    (hS : Subcomplex.range S ≤ FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q)
    (h : AreNaturallyEquivalentOver q
      (MonoidalClosed.uncurry
        (S ≫ (MonoidalClosed.pre (gridModules ▷ (cubeFamilies.{u} d : SSet.{u}))).app V))
      (MonoidalClosed.uncurry (HC ≫ (InfinityCat.core _).ι ≫
        (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
          (MonoidalClosed.pre (gridProduct d)).app V))) :
    AreNaturallyEquivalentOver q
      (MonoidalClosed.uncurry (S ≫ (MonoidalClosed.pre
        (FurtherTheory.intervalModules ▷ (cubeFamilies.{u} d : SSet.{u}))).app V))
      (MonoidalClosed.uncurry (HC ≫ (InfinityCat.core _).ι ≫
        (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
          (MonoidalClosed.pre (FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V)) := by
  let Z := HC ≫ (InfinityCat.core _).ι ≫ (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι
  have hT : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : KanComplex
      (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) :=
    kanComplex_core_of_innerHorns _
  have hZ : Subcomplex.range Z ≤ FunTensor (cubeFamilies.proj.{u} (d + 1)) q := by
    rintro Δ _ ⟨x, rfl⟩
    exact ((HC.app Δ x).1).2
  have e : ∀ {X : SSet.{u}} (g : X ⟶ (cubeFamilies.{u} (d + 1) : SSet.{u})),
      MonoidalClosed.uncurry (HC ≫ (InfinityCat.core _).ι ≫
        (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫ (MonoidalClosed.pre g).app V) =
        g ▷ _ ≫ MonoidalClosed.uncurry Z := fun g => by
    rw [← uncurry_pre_app]
    simp only [Z, Category.assoc]
  rw [e, uncurry_pre_app] at h ⊢
  rw [← toCubeFamilies_cubesProduct d (Nat.add_comm 1 d), ← toCubeFamilies_intervalModules] at h
  simp only [comp_whiskerRight, Category.assoc] at h
  refine areNaturallyEquivalentOver_of_grid_param q d _ _ ?_ ?_ (fun e x t he => ?_)
    (fun e x t he => ?_) h
  · rw [Category.assoc, uncurry_comp _ S (hS.trans inf_le_left), whiskerRight_fst_assoc,
      whiskerRight_smashProj]
  · rw [Category.assoc, uncurry_comp _ Z (hZ.trans inf_le_left), whiskerRight_fst_assoc,
      cubesProduct_comp_proj]
  · have hm := isCoCartesianEdge_action q d (S.app _ t) (hS _ ⟨t, rfl⟩) e he x
    exact (congrArg (IsCoCartesianEdge q) (uncurry_app_σ S _ t)).mpr hm
  · have hm := isCoCartesianEdge_algebra q d (Z.app _ t) (hZ _ ⟨t, rfl⟩) e he x
    exact (congrArg (IsCoCartesianEdge q) (uncurry_app_σ Z _ t)).mpr hm

end FurtherTheory
