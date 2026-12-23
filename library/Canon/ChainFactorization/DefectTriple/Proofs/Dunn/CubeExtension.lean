import Canon.Bridge.Proofs.FactorizationHomology.Properties.Assembly
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.SplitMorphisms
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.UnitalLifts.Invertible

/-!
# Maps on numbers of cubes extend to unions of cubes

A map on the numbers of cubes over pointed finite sets with values in a coCartesian fibration
that sends projections to coCartesian edges extends to a symmetric monoidal map on the families
of unions of cubes: it is transported along the splitting of unions in single cubes.

## Main results

* `CoherentNerve.exists_replacement_app_ofNerve`.
* `InfinityCat.isCoCartesianEdge_end_of_cylinder`.
* `FactorizationHomology.CubeCollage.exists_isSymMonFunctor_of_cubesPart`.
-/

universe v w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace CoherentNerve

open SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {O : C → C} {u' : ∀ a, O a ⟶ a}
  (h : ∀ (a b : C) (d : SimplexCategoryᵒᵖ) (z : (sHom (O a) b).obj d),
    ∃! y : (sHom (O a) (O b)).obj d, sComp y (constSimplex (u' b) d) = z)

/-- The start of the replacement sends the edge of a map to the edge of its lift. -/
theorem exists_replacement_app_ofNerve {a b : C} (f : a ⟶ b) :
    ∃ y : O a ⟶ O b, y ≫ u' b = u' a ≫ f ∧
      (ι₀ ≫ replacement h).app (op ⦋1⦌) ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ y) := by
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    (ι₀ ≫ replacement h).app (op ⦋1⦌) S
  let p := edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  let y : O a ⟶ O b := (underlying T).map p
  refine ⟨y, (homEquiv' _ _).injective ?_, eq_ofOrderFunctor_mk₁ T⟩
  have hS : (S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (homEquiv' _ _ p) = homEquiv' a b f :=
    ((homEquiv' _ _).symm_apply_eq.1 ((underlying_map S p).symm.trans
      (underlying_ofOrderFunctor_map_edgePath _ _ _ _)))
  have hy : homEquiv' (O a) (O b) y = endLift h (s := (0 : Fin 2)) (t := 0) le_rfl
      ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (homEquiv' _ _ p)) :=
    (congrArg _ (underlying_map T p)).trans (Equiv.apply_symm_apply _ _)
  have e := sComp_endLift h (s := (0 : Fin 2)) (t := 0) le_rfl
    ((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (homEquiv' _ _ p))
  rw [← hy, hS] at e
  have e' : sComp (homEquiv' (O a) (O b) y) (homEquiv' (O b) b (u' b)) =
      sComp (homEquiv' (O a) a (u' a)) (homEquiv' a b f) := by
    rw [constSimplex_zero, constSimplex_zero] at e
    exact e
  exact (homEquiv'_comp y (u' b)).trans (e'.trans (homEquiv'_comp (u' a) f).symm)

/-- The map to the nerve of a category sends the edge of a map to that of its image. -/
theorem toNerveApp_ofNerve {D : Type*} [Category D] {G : C ⥤ D} (hG : IsConstantOnEdges G)
    {a b : C} (f : a ⟶ b) :
    toNerveApp hG 1 ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ (G.map f) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg G.map (underlying_ofOrderFunctor_map_edgePath _ _ _ _)

end CoherentNerve

namespace InfinityCat

variable {K X S : SSet.{w}} [Quasicategory S] {p : X ⟶ S}

/-- An edge is sent to a coCartesian edge at the end of a cylinder with coCartesian components if
it is at its start. -/
theorem isCoCartesianEdge_end_of_cylinder (hp : InnerFibration p) (G : K ⊗ Δ[1] ⟶ X)
    (hG : ∀ k, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
    {e : K _⦋1⦌} (he : IsCoCartesianEdge p ((ι₀ ≫ G).app _ e)) :
    IsCoCartesianEdge p ((ι₁ ≫ G).app _ e) := by
  let c : (Δ[1] : SSet.{w}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let v (i : Fin 2) : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  have hv₁ : (Δ[1] : SSet.{w}).δ 1 c = v 0 :=
    stdSimplex.obj₀Equiv.injective (by simp [c, v]; rfl)
  have hv₀ : (Δ[1] : SSet.{w}).δ 0 c = v 1 :=
    stdSimplex.obj₀Equiv.injective (by simp [c, v]; rfl)
  have hcomp : ∀ k, IsCoCartesianEdge p (G.app _ (K.σ 0 k, c)) := fun k => by
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (hG k)
    exact congrArg (G.app _) (Prod.ext (const_app_one (A := Δ[1]) k c) rfl)
  have hend : ∀ (i : Fin 2), (K ◁ SSet.const (X := Δ[0]) (v i)).app (op ⦋1⦌)
      (e, stdSimplex.const 0 0 _) = (e, (Δ[1] : SSet.{w}).σ 0 (v i)) := fun i =>
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
  let P := (K ⊗ Δ[1] : SSet.{w})
  let t : P _⦋2⦌ := (K.σ 1 e, (Δ[1] : SSet.{w}).σ 0 c)
  have t₂ : P.δ 2 t = (e, (Δ[1] : SSet.{w}).σ 0 (v 0)) :=
    Prod.ext (δ_comp_σ_succ_apply (S := K) (1 : Fin 2) e)
      ((δ_comp_σ_of_gt_apply (S := (Δ[1] : SSet.{w})) (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide) c).trans (congrArg _ hv₁))
  have t₀ : P.δ 0 t = (K.σ 0 (K.δ 0 e), c) :=
    Prod.ext (δ_comp_σ_of_le_apply (S := K) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e)
      (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{w})) (0 : Fin 2) c)
  have t₁ : P.δ 1 t = (e, c) :=
    Prod.ext (δ_comp_σ_self_apply (S := K) (1 : Fin 2) e)
      (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{w})) (0 : Fin 2) c)
  have hbot : IsCoCartesianEdge p (G.app _ (e, (Δ[1] : SSet.{w}).σ 0 (v 0))) :=
    (congrArg (IsCoCartesianEdge p) (congrArg (G.app _)
      (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)))).mp he
  have hlong : IsCoCartesianEdge p (G.app _ (e, c)) := by
    have h := IsCoCartesianEdge.long_of_triangle hp (G.app _ t)
      (by rw [← δ_naturality_apply, t₂]; exact hbot)
      (by rw [← δ_naturality_apply, t₀]; exact hcomp _)
    rwa [← δ_naturality_apply, t₁] at h
  let s : P _⦋2⦌ := (K.σ 0 e, (Δ[1] : SSet.{w}).σ 1 c)
  have s₂ : P.δ 2 s = (K.σ 0 (K.δ 1 e), c) :=
    Prod.ext (δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e)
      (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{w})) (1 : Fin 2) c)
  have s₁ : P.δ 1 s = (e, c) :=
    Prod.ext (δ_comp_σ_succ_apply (S := K) (0 : Fin 2) e)
      (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{w})) (1 : Fin 2) c)
  have s₀ : P.δ 0 s = (e, (Δ[1] : SSet.{w}).σ 0 (v 1)) :=
    Prod.ext (δ_comp_σ_self_apply (S := K) (0 : Fin 2) e)
      ((δ_comp_σ_of_le_apply (S := (Δ[1] : SSet.{w})) (i := (0 : Fin 2)) (j := (0 : Fin 1))
        le_rfl c).trans (congrArg _ hv₀))
  have h := IsCoCartesianEdge.second_of_triangle hp (G.app _ s)
    (by rw [← δ_naturality_apply, s₂]; exact hcomp _)
    (by rw [← δ_naturality_apply, s₁]; exact hlong)
  rw [← δ_naturality_apply, s₀] at h
  exact (congrArg (IsCoCartesianEdge p) (congrArg (G.app _)
    (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)))).mp h

end InfinityCat

namespace FactorizationHomology

namespace RectFam

variable {n : ℕ}

/-- The projection of the edge of a morphism of unions of cubes is that of its index map. -/
theorem proj_app_edge {a b : RectFam.{w} n} (f : a ⟶ b) :
    (cubeFamilies.proj.{w} n).app (op ⦋1⦌) (nerveIso.hom.app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) =
      ComposableArrows.mk₁ ((index.{w} n).map f) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app nerveIso_hom_comp_proj _) _).trans
    (CoherentNerve.toNerveApp_ofNerve isConstantOnEdges_index f)

/-- Every edge of the families of unions of cubes is the edge of a morphism. -/
theorem exists_edge_eq (e : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌) :
    ∃ (a b : RectFam.{w} n) (f : a ⟶ b), e = nerveIso.hom.app (op ⦋1⦌)
      ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  obtain ⟨T, rfl⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso ((RectFam.nerveIso.{w} (n := n)).hom.app (op ⦋1⦌)))).2 e
  exact ⟨_, _, _, congrArg _ (CoherentNerve.eq_ofOrderFunctor_mk₁ T)⟩

/-- The edge of a projection of single cubes is that of a projection of numbers of cubes. -/
theorem exists_projEdge_eq {a : RectFam.{w} n} (ha : ∀ p, a.1.piece p = Sum.inl 1) {r : ℕ}
    {ι : Fin r → Fin a.1.card} (hι : Function.Injective ι) :
    ∃ (k : ℕ) (e : Fin r → Fin k) (he : Function.Injective e),
      (CubeCollage.cubesToFamilies.{w} n).app (op ⦋1⦌) (Rectification.upSimplex
          (CubeCollage.projEdge n he)) =
        nerveIso.hom.app (op ⦋1⦌) ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (selectProj a hι))) := by
  obtain ⟨m, k, rfl⟩ := exists_eq_cubes a
  obtain rfl : k = fun _ => 1 := funext fun p => Sum.inl_injective (ha p)
  refine ⟨m, ι, hι, Subtype.ext ?_⟩
  exact (CubeCollage.upToFrOp_app_upSimplex
    (CubeCollage.partProjHom (CubeCollage.cubesObj n m) hι)).trans
    (nerveMap_app_edge (selectProj (cubes.{w} (n := n) fun _ : Fin m => 1) hι)).symm

end RectFam

namespace CubeCollage

variable {n : ℕ} {V : SSet.{w}} {q : V ⟶ NFin.{w}}

/-- A map on the numbers of cubes over pointed finite sets that sends projections to coCartesian
edges extends to a symmetric monoidal map on the families of unions of cubes. -/
theorem exists_isSymMonFunctor_of_cubesPart (hq : InfinityCat.IsCoCartesianFibration q)
    (g₀ : SSet.uliftFunctor.{w, 0}.obj (cubesPart n : SSet.{0}) ⟶ V)
    (hg₀ : g₀ ≫ q = cubesToFamilies n ≫ cubeFamilies.proj n)
    (hp : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
      IsCoCartesianEdge q (g₀.app _ (Rectification.upSimplex (projEdge n he)))) :
    ∃ F : (cubeFamilies.{w} n : SSet.{w}) ⟶ V, IsSymMonFunctor (cubeFamilies.proj n) q F ∧
      AreNaturallyEquivalentOver q (cubesToFamilies n ≫ F) g₀ := by
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (CategoryTheory.nerve FinPtd.{w}))
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := quasicategory_cubeFamilies.{w} n
  choose O u hO hne hu _ hr using RectFam.exists_singles.{w} (n := n)
  have h : ∀ (a b : RectFam.{w} n) (d : SimplexCategoryᵒᵖ)
      (z : (SimplicialCategory.sHom (O a) b).obj d),
      ∃! y : (SimplicialCategory.sHom (O a) (O b)).obj d,
        CoherentNerve.sComp y (CoherentNerve.constSimplex (u b) d) = z := fun a b _ z =>
    RectFam.existsUnique_sComp_of_isExact (hO a) (hne b) (hu b) (hr b (O a)) z
  let E {a b : RectFam.{w} n} (f : a ⟶ b) : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌ :=
    RectFam.nerveIso.hom.app (op ⦋1⦌)
      ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  let H : (cubeFamilies.{w} n : SSet.{w}) ⊗ Δ[1] ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
    RectFam.nerveIso.inv ▷ Δ[1] ≫ CoherentNerve.replacement h ≫ RectFam.nerveIso.hom
  have hH₁ : ι₁ ≫ H = 𝟙 _ := by
    simp only [H]
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, CoherentNerve.ι₁_comp_replacement,
      Category.id_comp, Iso.inv_hom_id]
  have hH₀ : ∀ v i, (FrOp.family ((ι₀ ≫ H).app _ v).1).piece i = Sum.inl 1 :=
    fun v p => hO _ p
  have hHv : ∀ v : (cubeFamilies.{w} n : SSet.{w}) _⦋0⦌, ∃ a : RectFam.{w} n,
      FrOp.family v.1 = a.1 ∧
        SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H) = E (u a) := fun v => by
    obtain ⟨S, rfl⟩ : ∃ S, RectFam.nerveIso.hom.app _ S = v :=
      ⟨RectFam.nerveIso.inv.app _ v, congrArg (fun f => f.app _ v) RectFam.nerveIso.inv_hom_id⟩
    let T : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1))) (RectFam.{w} n) := S
    refine ⟨T.obj ⟨⟨0⟩⟩, rfl, ?_⟩
    refine Eq.trans ?_ (congrArg (RectFam.nerveIso.hom.app (op ⦋1⦌))
      (CoherentNerve.replacement_app_edge h T))
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (fun z => RectFam.nerveIso.hom.app (op ⦋1⦌)
      ((CoherentNerve.replacement h).app (op ⦋1⦌) z)) ?_
    refine Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
    exact (congrArg (RectFam.nerveIso.inv.app (op ⦋1⦌))
      (const_app_one (A := Δ[1]) _ (SSet.yonedaEquiv (𝟙 Δ[1])))).trans
      ((σ_naturality_apply RectFam.nerveIso.inv 0 _).trans (congrArg _
        (congrArg (fun f => f.app _ S) RectFam.nerveIso.hom_inv_id)))
  -- the transport of the given map along the splitting
  have := isIso_toSingleCubes.{w} (n := n)
  let g₁ : (singleCubes.{w} n : SSet.{w}) ⟶ V := inv (toSingleCubes.{w} n) ≫ g₀
  have hg₁ : g₁ ≫ q = (singleCubes n).ι ≫ cubeFamilies.proj n := by
    simp only [g₁, Category.assoc, hg₀]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ cubeFamilies.proj n) ((IsIso.inv_comp_eq _).2 rfl))
  let S : (cubeFamilies.{w} n : SSet.{w}) ⟶ (singleCubes.{w} n : SSet.{w}) :=
    Subcomplex.lift (ι₀ ≫ H) (range_le_fullSubcomplex _ fun v => hH₀ v)
  have hS : S ≫ (singleCubes n).ι = ι₀ ≫ H := Subcomplex.lift_ι _ _
  have hS₁ : ∀ x : (cubeFamilies.{w} n : SSet.{w}) _⦋1⦌,
      (S.app (op ⦋1⦌) x).1 = (ι₀ ≫ H).app (op ⦋1⦌) x := fun x => rfl
  obtain ⟨G, hGq, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy (S ≫ g₁)
    (H ≫ cubeFamilies.proj n) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ cubeFamilies.proj n) hS.symm)).trans ((Category.assoc _ _ _).trans ((congrArg (S ≫ ·) hg₁.symm).trans (Category.assoc _ _ _).symm)))
  let L : (singleCubes.{w} n : SSet.{w}) ⊗ Δ[1] ⟶ (singleCubes.{w} n : SSet.{w}) :=
    Subcomplex.lift ((singleCubes n).ι ▷ Δ[1] ≫ H) (range_le_fullSubcomplex _ fun y => by
      obtain ⟨x, t⟩ := y
      obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      match b with
      | 0 => exact hH₀ x.1
      | 1 =>
        refine (congrArg (· ∈ {v | ∀ i, (FrOp.family v.1).piece i = Sum.inl 1})
          (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ (op ⦋0⦌)) x.1)).mpr ?_
        exact (vertex_mem_fullSubcomplex_iff _).1 x.2)
  have hL : L ≫ (singleCubes n).ι = (singleCubes n).ι ▷ Δ[1] ≫ H := Subcomplex.lift_ι _ _
  have hrestr : AreNaturallyEquivalentOver q ((singleCubes n).ι ≫ ι₁ ≫ G) g₁ := by
    have e := InfinityCat.IsCoCartesianFibration.areNaturallyEquivalentOver_of_transformations hq
      (G := (singleCubes n).ι ▷ Δ[1] ≫ G) (G' := L ≫ g₁)
      ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) hg₁).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ cubeFamilies.proj n) hL).trans ((Category.assoc _ _ _).trans
          ((congrArg ((singleCubes n).ι ▷ Δ[1] ≫ ·) hGq.symm).trans
            (Category.assoc _ _ _).symm))))))
      (fun k => by
        rw [lift_whiskerRight_assoc, const_comp]
        exact hGc _)
      (fun k => ?_) ?_
    · rw [← Category.assoc ι₁, ι₁_comp, Category.assoc, ← Category.assoc ι₁ L g₁] at e
      refine (congrArg (AreNaturallyEquivalentOver q _) ?_).mp e
      have : ι₁ ≫ L = 𝟙 _ := by
        rw [← cancel_mono (singleCubes n).ι, Category.assoc, hL, ι₁_comp_assoc, hH₁,
          Category.comp_id, Category.id_comp]
      rw [this, Category.id_comp]
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      refine isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _)
        (LocalizationExistence.isInvertibleEdge_app g₁ ?_)
      refine InfinityCat.isInvertibleEdge_restrict ?_
      obtain ⟨a, ha, hE⟩ := hHv k.1
      have e : (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ L)).1 = E (u a) := by
        refine Eq.trans ?_ hE
        have : lift (SSet.const k) (𝟙 Δ[1]) ≫ L ≫ (singleCubes n).ι =
            lift (SSet.const k.1) (𝟙 Δ[1]) ≫ H := by
          rw [hL, lift_whiskerRight_assoc, const_comp]
          rfl
        rw [← this, ← Category.assoc, SSet.yonedaEquiv_comp]
        rfl
      refine (congrArg _ e).mpr (LocalizationExistence.isInvertibleEdge_app _
        (LocalizationExistence.isInvertibleEdge_app _ ?_))
      have has : ∀ p, a.1.piece p = Sum.inl 1 := ha ▸ (vertex_mem_fullSubcomplex_iff _).1 k.2
      obtain ⟨v, hv⟩ := FrFam.exists_comp_eq_of_singles has (hu a) (𝟙 a.1)
      let v' : a ⟶ O a := ⟨v, hr a a v (hv.symm ▸ a.2)⟩
      have : IsIso (u a) := ⟨v', Subtype.ext (FrFam.eq_of_comp_eq (hO a) (f := (u a).1)
        (fun p => by
          change FrFam.Hom.index (((u a).1 ≫ v) ≫ (u a).1) p ≠ none
          rw [Category.assoc, hv, Category.comp_id]
          exact hne a p)
        (show ((u a).1 ≫ v) ≫ (u a).1 = 𝟙 _ ≫ (u a).1 by
          rw [Category.assoc, hv, Category.comp_id, Category.id_comp])), Subtype.ext hv⟩
      exact isInvertibleEdge_nerve_mk₁ (u a)
    · rw [← Category.assoc ι₀, ι₀_comp, Category.assoc, hG₀, ← Category.assoc ι₀ L g₁,
        ← Category.assoc (singleCubes n).ι]
      refine (congrArg (fun φ => AreNaturallyEquivalentOver q _ (φ ≫ g₁)) ?_).mpr
        (AreNaturallyEquivalentOver.refl_of_quasicategory q _)
      rw [← cancel_mono (singleCubes n).ι, Category.assoc, Category.assoc, hL, hS, ι₀_comp_assoc]
  refine ⟨ι₁ ≫ G, ⟨by rw [Category.assoc, hGq, reassoc_of% hH₁], fun ε hε => ?_⟩, ?_⟩
  · -- coCartesian edges
    obtain ⟨a, b, f, rfl⟩ := RectFam.exists_edge_eq ε
    obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
    have e : ∀ j, (Σ i : {i : Fin m // FrFam.Hom.index f.1 i = some j}, Fin (k i.1)) ≃
        Fin (Nat.card (Σ i : {i : Fin m // FrFam.Hom.index f.1 i = some j}, Fin (k i.1))) :=
      fun j => Finite.equivFin _
    let f₀ := RectFam.unionHom.{w} (n := n) e
    have hf₀ : IsCoCartesianEdge (cubeFamilies.proj.{w} n) (E f₀) := by
      have hm : (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f₀.1) ∈
          (cubeFamilies.{w} n).obj (op ⦋1⦌) :=
        RectFam.nerveMap_app_edge f₀ ▸ RectFam.nerveMap_app_mem _ _
      exact (congrArg (IsCoCartesianEdge _) (Subtype.ext (RectFam.nerveMap_app_edge f₀) :
        E f₀ = ⟨_, hm⟩)).mpr (RectFam.isCoCartesianEdge_of_isStrictlyCoCartesian f₀
          (RectFam.isStrictlyCoCartesian_unionHom e) hm)
    refine isCoCartesianEdge_app_of_same_source (isCoCartesianFibration_cubeFamilies.{w} n) hq.1
      hε hf₀ ?_ ?_ ?_
    · have hsrc : ∀ {b : RectFam.{w} n} (g : RectFam.cubes k ⟶ b),
          (cubeFamilies.{w} n : SSet.{w}).δ 1 (E g) = RectFam.nerveIso.hom.app (op ⦋0⦌)
            ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (RectFam.cubes k))) := fun g =>
        ((SSet.δ_naturality_apply RectFam.nerveIso.hom 1 _).symm).trans (congrArg _
          ((SSet.δ_naturality_apply (CoherentNerve.ofNerve _) 1 _).symm.trans
            (congrArg _ (ComposableArrows.ext₀ rfl))))
      exact (hsrc f).trans (hsrc f₀).symm
    · exact (RectFam.proj_app_edge f₀).trans ((congrArg ComposableArrows.mk₁
        (RectFam.index_unionHom e :)).trans (RectFam.proj_app_edge f).symm)
    refine isCoCartesianEdge_end_of_cylinder hq.1 G hGc ?_
    rw [hG₀, NatTrans.comp_app, CategoryTheory.comp_apply]
    obtain ⟨y, hy, hye⟩ := CoherentNerve.exists_replacement_app_ofNerve h f₀
    obtain ⟨r, σ, hσ, t, rfl⟩ := RectFam.exists_selectProj_comp_iso_of_split e (hO _) (hO _)
      (hu _) (hr _ _) (hne _) hy
    -- the triangle of the projection and the isomorphism
    let π := RectFam.selectProj (O (RectFam.cubes k)) hσ
    let T₀ : (cubeFamilies.{w} n : SSet.{w}) _⦋2⦌ := RectFam.nerveIso.hom.app (op ⦋2⦌)
      ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋2⦌) (ComposableArrows.mk₂ π t.hom))
    have hδ : ∀ i, (cubeFamilies.{w} n : SSet.{w}).δ i T₀ = RectFam.nerveIso.hom.app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌)
          ((CategoryTheory.nerve _).δ i (ComposableArrows.mk₂ π t.hom))) := fun i =>
      ((SSet.δ_naturality_apply RectFam.nerveIso.hom i _).symm).trans
        (congrArg _ (SSet.δ_naturality_apply (CoherentNerve.ofNerve _) i _).symm)
    have hT : T₀ ∈ (singleCubes.{w} n).obj (op ⦋2⦌) := by
      intro v i
      obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
        ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
      match j with
      | 0 => exact hO _ i
      | 1 => exact hO _ (σ i)
      | 2 => exact hO _ i
    let T : (singleCubes.{w} n : SSet.{w}) _⦋2⦌ := ⟨T₀, hT⟩
    have h₁ : (singleCubes.{w} n : SSet.{w}).δ 1 T = S.app _ (E f₀) := by
      refine Subtype.ext ((hδ 1).trans ?_)
      rw [CategoryTheory.nerve.δ₁_mk₂_eq]
      refine Eq.trans ?_ (hS₁ (E f₀)).symm
      refine (congrArg (RectFam.nerveIso.hom.app _) hye.symm).trans ?_
      refine congrArg (fun z => RectFam.nerveIso.hom.app _ ((CoherentNerve.replacement h).app _ z))
        (Prod.ext ?_ rfl)
      exact (congrArg (fun φ => φ.app _ ((CoherentNerve.ofNerve (RectFam.{w} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f₀))) RectFam.nerveIso.hom_inv_id).symm
    refine (congrArg (IsCoCartesianEdge q)
      ((congrArg (g₁.app _) h₁).symm.trans (SSet.δ_naturality_apply g₁ 1 T))).mpr ?_
    refine IsCoCartesianEdge.long_of_triangle hq.1 (g₁.app _ T) ?_ ?_ <;>
      rw [← SSet.δ_naturality_apply]
    · obtain ⟨k', e', he', hpe⟩ := RectFam.exists_projEdge_eq (hO (RectFam.cubes k)) hσ
      have : (singleCubes.{w} n : SSet.{w}).δ 2 T = (toSingleCubes.{w} n).app _
          (Rectification.upSimplex (projEdge n he')) := by
        refine Subtype.ext ((hδ 2).trans ?_)
        rw [CategoryTheory.nerve.δ₂_mk₂_eq]
        exact hpe.symm
      rw [this, ← CategoryTheory.comp_apply, ← NatTrans.comp_app, IsIso.hom_inv_id_assoc]
      exact hp he'
    · refine isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _)
        (LocalizationExistence.isInvertibleEdge_app g₁
          (InfinityCat.isInvertibleEdge_restrict ?_))
      refine (congrArg _ (hδ 0)).mpr ?_
      rw [CategoryTheory.nerve.δ₀_mk₂_eq]
      exact LocalizationExistence.isInvertibleEdge_app _
        (LocalizationExistence.isInvertibleEdge_app _ (isInvertibleEdge_nerve_mk₁ t.hom))
  · have e := hrestr.precomp_of_quasicategory (toSingleCubes.{w} n)
    simp only [g₁, IsIso.hom_inv_id_assoc] at e
    exact (congrArg (AreNaturallyEquivalentOver q · g₀)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι₁ ≫ G) rfl))).mp e

end CubeCollage

end FactorizationHomology
