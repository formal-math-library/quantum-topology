/-
Split families of left module colours at one cube, as families of single pieces.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.SingleCubeEvaluation
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.DoubledCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredFamilies

/-!
# Split families at one cube

A split family of left module colours times one cube is a family of single cubes, one for each
member, half open for the module colours; a morphism goes to a morphism of these with the same
indices (Lurie, *Higher algebra*, 4.2.1.13).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.cubesAsNerve_hom_app_oneCube`
* `FieldTheoryResults.DefectTriple.exists_edge_atOneCube`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.OperadicNerve ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- The family of one cube. -/
abbrev oneCubeFamily (d : ℕ) : CubeObj.Families d :=
  Fam.ofFn _ _ fun _ : Fin 1 => ULift.up 1

/-- One cube, among unions of cubes. -/
theorem cubesAsNerve_hom_app_oneCube :
    (cubesAsNerve d).hom.app (op ⦋0⦌) (oneCube.{1} d).1 = vertex (oneCubeFamily d) := by
  have e :
      (cubesAsNerve d).inv.app (op ⦋0⦌) (vertex (oneCubeFamily d)) = (oneCube.{1} d).1 := by
    refine Subtype.ext ?_
    change RectFam.nerveMap.app _ ((CubeObj.nerveMap d).app _ (vertex _)) = FrOp.vertex _
    exact (FrOp.vertex_family _).symm.trans rfl
  rw [← e, ← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id]
  rfl

/-- A union of one interval. -/
theorem halfCubes_eq_one {e : ℕ} (a : HalfCubes e) (h : a.card = 1) (c : Bool)
    (hc : ∀ i, a.marked i = c) : a = halfOne c := by
  obtain ⟨k, mk⟩ := a
  obtain rfl : k = 1 := h
  obtain rfl : mk = fun _ => c := funext hc
  rfl

/-- Families with the same numbers and members are equal. -/
theorem families_eq {C : Type*} {m m' : ℕ} (e : m = m') (S : Fin m → C) (S' : Fin m' → C)
    (h : ∀ (z : Fin m) (z' : Fin m'), z.val = z'.val → S z = S' z') :
    (⟨m, S⟩ : Σ m : ℕ, Fin m → C) = ⟨m', S'⟩ := by
  subst e
  exact congrArg (Sigma.mk m) (funext fun z => h z z rfl)

/-- The intervals of a split family times one cube are single cubes with the marks of the
family. -/
theorem famObj_oneCube (A : SplitFamily.{1}) (b : Fin A.obj.card → Bool)
    (hb : ∀ i, b (A.obj.index i) = true ↔ i ∈ A.obj.points.2) :
    (intervalCubes d).famObj (hE := HalfCubes.continuous_comp (d := d))
      (HalfIntervals.intervals A.obj) (oneCubeFamily d) = halfOnes b := by
  refine families_eq (C := HalfCubes d) (mul_one A.obj.card) _ _ fun z z' hz => ?_
  have hx : (finProdFinEquiv.symm z).1 = z' := by
    refine Fin.ext ?_
    rw [← hz, ← finProdFinEquiv.apply_symm_apply z]
    simp [finProdFinEquiv]
  have hmem : (HalfIntervals.intervals A.obj).2 (finProdFinEquiv.symm z).1 = halfOne (b z') := by
    obtain ⟨p, hp⟩ := A.property.2 (finProdFinEquiv.symm z).1
    have : Unique {q : Fin A.obj.points.1 // A.obj.index q = (finProdFinEquiv.symm z).1} :=
      { default := ⟨p, hp⟩
        uniq := fun q => Subtype.ext (A.property.1 (q.2.trans hp.symm)) }
    refine halfCubes_eq_one _ Nat.card_unique _ fun c => Bool.eq_iff_iff.2 ?_
    refine (HalfIntervals.marked_iff (⟨_, c⟩ : HalfIntervals.Pts _)).trans ?_
    rw [← hb, HalfIntervals.index_ptsEquiv]
    exact iff_of_eq (congrArg (b · = true) hx)
  exact (congrArg (fun a => pairObj a (ULift.up 1 : CubeObj d)) hmem).trans rfl

/-- A morphism between equal families. -/
theorem exists_edge_transport (h : d < n) {S S' T T' : HalfFamilies d} (G : S ⟶ S') (e : S = T)
    (e' : S' = T') :
    ∃ G' : T ⟶ T',
      edge ((defectFamilies (n := n) h).map G') = edge ((defectFamilies h).map G) := by
  subst e e'
  exact ⟨G, rfl⟩

variable {h : d < n}
  {Λ : nerve ModuleFamily.{1} ⟶
    OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
  {P : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶ defectNerve d n}

/-- **A morphism of split families at one cube** goes to a morphism of single cubes with the same
indices. -/
theorem exists_edge_atOneCube
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (hPeq : P = (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h))
    (hP : P ≫ defectProj d n = smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d))
    {A B : SplitFamily.{1}} (f : A ⟶ B) (bA : Fin A.obj.card → Bool)
    (hA : ∀ i, bA (A.obj.index i) = true ↔ i ∈ A.obj.points.2) (bB : Fin B.obj.card → Bool)
    (hB : ∀ i, bB (B.obj.index i) = true ↔ i ∈ B.obj.points.2) :
    ∃ G : halfOnes (d := d) bA ⟶ halfOnes bB, Fam.Hom.index G = f.hom.1.2 ∧
      P.app (op ⦋1⦌) (ComposableArrows.mk₁ f.hom,
          (cubeFamilies.{1} d : SSet.{1}).σ 0 (oneCube.{1} d).1) =
        edge ((defectFamilies h).map G) ∧
      P.app (op ⦋0⦌) (nerveEquiv.symm A.obj, (oneCube.{1} d).1) =
        vertex ((defectFamilies h).obj (halfOnes bA)) ∧
      P.app (op ⦋0⦌) (nerveEquiv.symm B.obj, (oneCube.{1} d).1) =
        vertex ((defectFamilies h).obj (halfOnes bB)) := by
  obtain ⟨F, hF, -⟩ := exists_edge_of_lift hΛ f.hom
  obtain ⟨G, hG⟩ := exists_edge_transport h
    ((intervalCubes d).famHom (hE := HalfCubes.continuous_comp (d := d)) F
      (𝟙 (oneCubeFamily d)))
    (famObj_oneCube (d := d) A bA hA) (famObj_oneCube (d := d) B bB hB)
  let c : (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌ := (oneCube.{1} d).1
  let e : (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) : SSet.{1}) _⦋1⦌ :=
    (ComposableArrows.mk₁ f.hom, (cubeFamilies.{1} d : SSet.{1}).σ 0 c)
  have hc : (cubesAsNerve d).hom.app (op ⦋1⦌) ((cubeFamilies.{1} d : SSet.{1}).σ 0 c) =
      edge (𝟙 (oneCubeFamily d)) := by
    rw [SSet.σ_naturality_apply, cubesAsNerve_hom_app_oneCube]
    exact σ_zero_vertex _
  have he : P.app _ e = edge ((defectFamilies h).map G) := by
    rw [hG, hPeq]
    change (operadicNerveMap _ _).app _ ((intervalCubes d).nerveProd.app (op ⦋1⦌)
      (Λ.app _ (ComposableArrows.mk₁ f.hom),
        (cubesAsNerve d).hom.app _ ((cubeFamilies.{1} d : SSet.{1}).σ 0 c))) = _
    rw [hF, hc, PairingData.nerveProd_app_edge]
    exact operadicNerveMap_app_edge _ _ _
  refine ⟨G, ?_, he, ?_, ?_⟩
  · have h₁ : (defectProj d n).app _ (P.app _ e) =
        (smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d)).app _ e :=
      congrArg (fun φ => φ.app (op ⦋1⦌) e) hP
    have hp : (cubeFamilies.proj.{1} d).app _ ((cubeFamilies.{1} d : SSet.{1}).σ 0 c) =
        (SSet.const (NFin.pt.{1} 1) : nerve ModuleFamily.{1} ⟶ NFin.{1}).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f.hom) := by
      rw [SSet.σ_naturality_apply]
      exact ((congrArg (NFin.σ 0) (proj_oneCube d)).trans (const_app_one _ _).symm)
    have h₂ : (smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d)).app _ e =
        moduleEnvelope.app (op ⦋1⦌) (ComposableArrows.mk₁ f.hom) := by
      refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f.hom))
        (lift_smashProj_const_one moduleEnvelope.{1}))
      exact congrArg (fun w => (smashProj (𝟙 NFin.{1}) (𝟙 NFin.{1})).app (op ⦋1⦌)
        (moduleEnvelope.app (op ⦋1⦌) (ComposableArrows.mk₁ f.hom), w)) hp
    have h₃ := ((congrArg ((defectProj d n).app _) he).symm.trans (h₁.trans h₂)).trans
      (nerveMap_app_mk₁ ModuleFamily.indexFunctor f.hom)
    rw [proj_app_edge] at h₃
    exact ((index_familyFunctor_map (keepsDisjoint_collarUnions h) G).symm.trans
      (mk₁_injective h₃))
  · refine Eq.trans ?_ (δ_one_edge ((defectFamilies h).map G))
    rw [← he, ← δ_naturality_apply]
    exact congrArg (P.app _) (Prod.ext (nerve.edgeMk f.hom).src_eq.symm
      (δ_comp_σ_succ_apply (i := 0) c).symm)
  · refine Eq.trans ?_ (δ_zero_edge ((defectFamilies h).map G))
    rw [← he, ← δ_naturality_apply]
    exact congrArg (P.app _) (Prod.ext (nerve.edgeMk f.hom).tgt_eq.symm
      (δ_comp_σ_self_apply (i := 0) c).symm)

end FieldTheoryResults.DefectTriple

end
