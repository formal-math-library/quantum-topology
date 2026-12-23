/-
Pointed actions extended along tracks that keep the target.
-/
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SmallTracks
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionRestrictionLifts
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TrackEdgeLift

/-!
# Pointed actions pulled back along maps of the acting objects

Let a homotopy of `L` over `E` run from the identity into a part `L₀` and keep it.  A pointed
action on `B` over `L₀` and an object at the families of algebra colours over all of `L` that
agrees with it extend to a pointed action over `L`: the object acts through the tracks (Lurie,
*Higher algebra*, 4.2.3.2).

## Main results

* `FieldTheoryResults.DefectTriple.exists_pointed_extension`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat ChainFactorization InfinityCat.LeftModulesCartesian
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E L V : SSet.{u}}

/-- The module colour over the parameters. -/
abbrev smallModuleLine (L : SSet.{u}) : L ⟶ nerve SmallFamily.{u} ⊗ L :=
  lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 L)

/-- A homotopy of the parameters, on pairs with a small family. -/
def parameterTracks (H : Δ[1] ⊗ L ⟶ L) :
    Δ[1] ⊗ (nerve SmallFamily.{u} ⊗ L) ⟶ nerve SmallFamily.{u} ⊗ L :=
  lift (snd _ _ ≫ fst _ _) ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ H)

variable {t : L ⟶ E} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- **Extension of pointed actions.** -/
theorem exists_pointed_extension [Quasicategory L] (L₀ : L.Subcomplex) (H : Δ[1] ⊗ L ⟶ L)
    (h₀ : endIncl 0 L ≫ H = 𝟙 L)
    (hkeep : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ L₀.ι ≫ H) ≤ L₀)
    (hend : Subcomplex.range (endIncl 1 L ≫ H) ≤ L₀) (hHt : H ≫ t = snd _ _ ≫ t)
    (N : Set (L _⦋1⦌)) (hN : ∀ l : L _⦋0⦌, L.σ 0 l ∈ N) (B : E ⟶ V)
    (hBN : ∀ l ∈ N, IsCoCartesianEdge q (B.app _ (t.app _ l)))
    (g₀ : nerve SmallFamily.{u} ⊗ (L₀ : SSet.{u}) ⟶ V)
    (hg₀q : g₀ ≫ q = nerve SmallFamily.{u} ◁ L₀.ι ≫ smallProj t p)
    (hg₀B : smallModuleLine (L₀ : SSet.{u}) ≫ g₀ = L₀.ι ≫ t ≫ B)
    (hg₀ : ∀ (e : (nerve SmallFamily.{u}) _⦋1⦌) (l : (L₀ : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
        IsCoCartesianEdge q (g₀.app _ (e, (L₀ : SSet.{u}).σ 0 l)))
    (a : (smallAlgebra.{u} : SSet.{u}) ⊗ L ⟶ V)
    (haq : a ≫ q = smallAlgebra.ι ▷ L ≫ smallProj t p)
    (hag : smallAlgebra.ι ▷ (L₀ : SSet.{u}) ≫ g₀ = (smallAlgebra : SSet.{u}) ◁ L₀.ι ≫ a)
    (ha : ∀ (e : (smallAlgebra.{u} : SSet.{u}) _⦋1⦌), ∀ l ∈ N,
      IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e.1) →
        IsCoCartesianEdge q (a.app _ (e, l))) :
    ∃ f : nerve SmallFamily.{u} ⊗ L ⟶ V, f ≫ q = smallProj t p ∧
      smallModuleLine L ≫ f = t ≫ B ∧ smallAlgebra.ι ▷ L ≫ f = a ∧
      nerve SmallFamily.{u} ◁ L₀.ι ≫ f = g₀ ∧
      ∀ (e : (nerve SmallFamily.{u}) _⦋1⦌), ∀ l ∈ N,
        IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
          IsCoCartesianEdge q (f.app _ (e, l)) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let K : SSet.{u} := nerve SmallFamily.{u} ⊗ L
  have : Quasicategory K := quasicategory_tensorObj _ L
  have := fun k => quasicategory_moduleValues (p := p) (q := q) ((smallPairs t).app _ k)
  let u := smallProj t p
  let K₀ : K.Subcomplex := smallAlgebra.unionProd L₀
  let G₀ : (K₀ : SSet.{u}) ⟶ V := (Subcomplex.unionProd.isPushout smallAlgebra L₀).desc g₀ a hag
  have hG₁ : Subcomplex.unionProd.ι₁ smallAlgebra L₀ ≫ G₀ = g₀ := IsPushout.inl_desc _ _ _ _
  have hG₂ : Subcomplex.unionProd.ι₂ smallAlgebra L₀ ≫ G₀ = a := IsPushout.inr_desc _ _ _ _
  have hG₀q : G₀ ≫ q = K₀.ι ≫ u := by
    apply (Subcomplex.unionProd.isPushout smallAlgebra L₀).hom_ext
    · rw [reassoc_of% hG₁, hg₀q, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [reassoc_of% hG₂, haq, Subcomplex.unionProd.ι₂_ι_assoc]
  -- values of the glued data at edges with a degenerate parameter
  have hGdeg : ∀ (e : (nerve SmallFamily.{u}) _⦋1⦌) (l : L _⦋0⦌)
      (hm : (e, L.σ 0 l) ∈ K₀.obj (op ⦋1⦌)),
      IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
        IsCoCartesianEdge q (G₀.app _ ⟨_, hm⟩) := fun e l hm he => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hm with h | h
    · have hl : l ∈ L₀.obj (op ⦋0⦌) :=
        (congrArg (· ∈ L₀.obj _) (δ_comp_σ_self_apply (0 : Fin 1) l)).mp
        (L₀.map (SimplexCategory.δ (0 : Fin 2)).op h)
      exact (congrArg (IsCoCartesianEdge q) (congrArg
        (fun φ => φ.app (op ⦋1⦌) (e, (L₀ : SSet.{u}).σ 0 ⟨l, hl⟩)) hG₁)).mpr (hg₀ e ⟨l, hl⟩ he)
    · exact (congrArg (IsCoCartesianEdge q) (congrArg
        (fun φ => φ.app (op ⦋1⦌) ((⟨e, h⟩ : (smallAlgebra.{u} : SSet.{u}) _⦋1⦌), L.σ 0 l))
          hG₂)).mpr (ha ⟨e, h⟩ _ (hN l) he)
  have hσ : ∀ {A : SSet.{u}} (l : A _⦋1⦌),
      (SSet.const (nerveEquiv.symm smallModule.{u}) : A ⟶ nerve SmallFamily.{u}).app (op ⦋1⦌) l =
        (nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm smallModule.{u}) := fun l =>
    InfinityCat.const_app_one _ l
  -- the given data at the end, and along the tracks of the parameters
  let M := parameterTracks H
  have hM : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ K₀.ι ≫ M) ≤ K₀ := by
    rintro d _ ⟨⟨z, ⟨k, hk⟩⟩, rfl⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hk with h | h
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hkeep d ⟨(z, ⟨k.2, h⟩), rfl⟩))
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)
  let MK : Δ[1] ⊗ (K₀ : SSet.{u}) ⟶ (K₀ : SSet.{u}) := Subcomplex.lift _ hM
  let S₀ : Δ[1] ⊗ (K₀ : SSet.{u}) ⟶ V := MK ≫ G₀
  have hMu : M ≫ u = snd _ _ ≫ u := by
    simp only [M, u, smallProj, parameterTracks]
    rw [← Category.assoc, ← Category.assoc (snd _ _)]
    refine congrArg (· ≫ smashProj smallEnvelope p) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · rw [Category.assoc, whiskerLeft_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
        Category.assoc, hHt, whiskerLeft_snd_assoc]
  have hS₀ : S₀ ≫ q = snd _ _ ≫ K₀.ι ≫ u := by
    simp only [S₀, MK]
    rw [Category.assoc, hG₀q, Subcomplex.lift_ι_assoc, Category.assoc, hMu,
      whiskerLeft_snd_assoc]
  let d : L ⟶ (L₀ : SSet.{u}) := Subcomplex.lift (endIncl 1 L ≫ H) hend
  have hdt : d ≫ L₀.ι ≫ t = t := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc, hHt, lift_snd_assoc, Category.id_comp]
  let y : K ⟶ V := nerve SmallFamily.{u} ◁ d ≫ g₀
  have hy : y ≫ q = u := by
    simp only [y, u, smallProj]
    rw [Category.assoc, hg₀q]
    simp only [smallProj]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, hdt]
  have hS₁ : endIncl 1 _ ≫ S₀ = K₀.ι ≫ y := by
    have e : endIncl 1 (K₀ : SSet.{u}) ≫ MK =
        (K₀.ι ≫ nerve SmallFamily.{u} ◁ d) ≫ Subcomplex.unionProd.ι₁ smallAlgebra L₀ := by
      ext n x; rfl
    simp only [S₀, y]
    rw [reassoc_of% e, hG₁]
  have hpt : ∀ (k : K _⦋0⦌) (c : SmallPoint k),
      IsCoCartesianEdge q (y.app _ (smallPointEdge k c).edge) := fun k c => by
    refine (congrArg (fun z => IsCoCartesianEdge q (g₀.app (op ⦋1⦌) z))
      (Prod.ext rfl (σ_naturality_apply d 0 k.2) :
        ((nerve SmallFamily.{u} ◁ d).app _ (smallPointEdge k c).edge) =
          ((smallPointEdge k c).edge.1, (L₀ : SSet.{u}).σ 0 (d.app _ k.2)))).mpr ?_
    exact hg₀ _ _ (isCoCartesianEdge_smallPointEdge k c)
  have hHK₀ : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ K₀.ι ≫ smallTracks L) ≤ K₀ := by
    rintro d _ ⟨⟨z, ⟨k, hk⟩⟩, rfl⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hk with h | h
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (smallDrop_mem z h))
  have hHend : Subcomplex.range (endIncl 1 K ≫ smallTracks L) ≤ K₀ := by
    rintro d _ ⟨k, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (smallDrop_end_mem k.1))
  obtain ⟨Lh, A, hLq, hL₀, hL₁, hinv, hAq, hA₀, hA₁, hAc⟩ := exists_lift_trackEdge u (smallTracks L)
    endIncl_zero_smallTracks hq K₀ hHK₀ hHend (fun k => smallValues t p q k)
    (fun k => smallPoints t p q k) (fun k => exists_isEquivalence_smallPoints t p q k) y hy
    (fun k => by
      rw [cylinderEdge_comp, cylinderEdge_smallTracks]
      refine (congrArg (fun z => IsCoCartesianEdge q (g₀.app (op ⦋1⦌) z))
        (Prod.ext rfl (σ_naturality_apply d 0 k.2) :
          ((nerve SmallFamily.{u} ◁ d).app _ (toSmallDrop (nerveEquiv k.1), L.σ 0 k.2)) =
            (toSmallDrop (nerveEquiv k.1), (L₀ : SSet.{u}).σ 0 (d.app _ k.2)))).mpr ?_
      exact hg₀ _ _ (isCoCartesianEdge_toSmallDrop _))
    S₀ hS₀ hS₁
    (fun b => by
      obtain ⟨z, ⟨k, hk⟩⟩ := b
      let T := trackCylinder (smallTracks L) K₀ hHK₀
      have hv : (MK.app _ (T.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
          (Δ[1] ⊗ (K₀ : SSet.{u})).σ 0 (z, ⟨k, hk⟩)))).1 =
          (toSmallDrop (nerveEquiv k.1), L.σ 0 (H.app _ (z, k.2))) := by
        have hd : (smallTracks L).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), K.σ 0 k) =
            (toSmallDrop (nerveEquiv k.1), L.σ 0 k.2) :=
          (cylinderEdge_eq_app (smallTracks L) k).symm.trans (cylinderEdge_smallTracks k)
        refine Prod.ext (congrArg Prod.fst hd :) ?_
        exact σ_naturality_apply H 0 (z, k.2)
      have hm := (MK.app _ (T.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
          (Δ[1] ⊗ (K₀ : SSet.{u})).σ 0 (z, ⟨k, hk⟩)))).2
      rw [hv] at hm
      refine (congrArg (IsCoCartesianEdge q) ((cylinderEdge_eq_app (T ≫ S₀) _).trans
        (congrArg (G₀.app _) (Subtype.ext hv : _ = (⟨_, hm⟩ : (K₀ : SSet.{u}) _⦋1⦌))))).mpr ?_
      exact hGdeg _ _ hm (isCoCartesianEdge_toSmallDrop _))
    (fun k h => by
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 k.2 with hk | hk
      · let F : Δ[1] ⊗ (nerve SmallFamily.{u} ⊗ (L₀ : SSet.{u})) ⟶ V :=
          (Δ[1] : SSet.{u}) ◁ Subcomplex.unionProd.ι₁ smallAlgebra L₀ ≫ S₀
        let k₀ : (nerve SmallFamily.{u} ⊗ (L₀ : SSet.{u})) _⦋0⦌ := (k.1.1, ⟨k.1.2, hk⟩)
        let H₀ : Δ[1] ⊗ (L₀ : SSet.{u}) ⟶ (L₀ : SSet.{u}) := Subcomplex.lift _ hkeep
        have hF : F = lift (snd _ _ ≫ fst _ _) ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ H₀) ≫ g₀ := by
          have e : (Δ[1] : SSet.{u}) ◁ Subcomplex.unionProd.ι₁ smallAlgebra L₀ ≫ MK =
              lift (snd _ _ ≫ fst _ _) ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ H₀) ≫
                Subcomplex.unionProd.ι₁ smallAlgebra L₀ := by
            ext n x; rfl
          simp only [F, S₀]
          rw [reassoc_of% e, hG₁]
        have hFq : F ≫ q = snd _ _ ≫ smallProj (L₀.ι ≫ t) p := by
          simp only [F, S₀] at hS₀ ⊢
          rw [Category.assoc, hS₀, whiskerLeft_snd_assoc, Subcomplex.unionProd.ι₁_ι_assoc]
          simp only [u, smallProj, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        have hFk : cylinderEdge F k₀ = cylinderEdge S₀ k :=
          (cylinderEdge_eq_app F k₀).trans (cylinderEdge_eq_app S₀ k).symm
        have h' : cylinderEdge F k₀ ∈
            (fibre q ((smallProj (L₀.ι ≫ t) p).app _ k₀)).obj (op ⦋1⦌) := by
          rw [hFk]
          exact h
        have key := isInvertibleEdge_smallPoints (t := L₀.ι ≫ t) F hFq k₀ (fun c i => ?_)
          (fun c => ?_) h'
        · exact (congrArg (smallValues t p q k.1).IsInvertibleEdge
            (congrArg ((smallPoints t p q k.1).app _) (Subtype.ext hFk))).mp key
        · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hg₀ _ (H₀.app _
            (stdSimplex.obj₀Equiv.symm i, k₀.2)) (isCoCartesianEdge_smallPointEdge k₀ c))
          rw [hF]
          exact congrArg (g₀.app (op ⦋1⦌)) (Prod.ext rfl ((congrArg (H₀.app (op ⦋1⦌))
            (Prod.ext (InfinityCat.const_app_one (A := nerve SmallFamily.{u} ⊗ (L₀ : SSet.{u}))
              (stdSimplex.obj₀Equiv.symm i) (smallPointEdge k₀ c).edge) rfl)).trans
              (σ_naturality_apply H₀ 0 (stdSimplex.obj₀Equiv.symm i, k₀.2))))
        · refine (congrArg V.IsInvertibleEdge ?_).mpr
            ((isInvertibleEdge_iff_edge (Edge.id (B.app _ (t.app _ k.1.2)))).1
              (CoreKan.isInvertibleEdge_of_invStruct ((Edge.InvStruct.invStructId _).ofEq rfl)))
          rw [cylinderEdge_eq_app, hF]
          let l := H₀.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
            (L₀ : SSet.{u}).σ 0 k₀.2)
          refine Eq.trans (congrArg (g₀.app (op ⦋1⦌)) (Prod.ext (hσ l).symm rfl :
              ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm smallModule.{u}), l) =
                (smallModuleLine (L₀ : SSet.{u})).app _ l)) ?_
          refine (congrArg (fun φ => φ.app (op ⦋1⦌) l) hg₀B).trans ?_
          refine Eq.trans (congrArg (B.app (op ⦋1⦌)) ?_) (σ_naturality_apply B 0 (t.app _ k.1.2))
          refine ((congrArg (fun φ => φ.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
            L.σ 0 k.1.2)) hHt :) : _ = t.app _ (L.σ 0 k.1.2)).trans ?_
          exact σ_naturality_apply t 0 k.1.2
      · exact (isInvertibleEdge_iff_edge (Edge.mk' _)).1
          (isInvertibleEdge_pi _ fun c => absurd c.down.2
            ((show IsAlgebraFamily (nerveEquiv k.1.1).obj from hk (𝟙 _)) _)))
  -- the start, over the data
  let f₁ : K ⟶ V := endIncl 0 K ≫ Lh
  have hf₁q : f₁ ≫ q = u := by
    refine (Category.assoc _ _ _).trans ((congrArg (endIncl 0 K ≫ ·) hLq).trans ?_)
    exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
  have hf₁K : K₀.ι ≫ f₁ = G₀ := by
    simp only [f₁]
    rw [endIncl_naturality_assoc, hL₀]
    simp only [S₀]
    rw [← Category.assoc, show endIncl 0 (K₀ : SSet.{u}) ≫ MK = 𝟙 _ from ?_, Category.id_comp]
    rw [← cancel_mono K₀.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      ← endIncl_naturality_assoc, show endIncl 0 K ≫ M = 𝟙 K from ?_, Category.comp_id]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [M, parameterTracks, Category.assoc, lift_fst]
      exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)
    simp only [M, parameterTracks, Category.assoc, lift_snd]
    rw [← endIncl_naturality_assoc, h₀, Category.comp_id, Category.id_comp]
  -- at the module colour the lift is invertible
  let line := smallModuleLine L
  have hline : ∀ l : L _⦋0⦌,
      V.IsInvertibleEdge (cylinderEdge Lh (nerveEquiv.symm smallModule, l)) :=
    isInvertibleEdge_smallModule Lh hLq hinv
  have hyB : line ≫ y = t ≫ B := by
    have e : line ≫ nerve SmallFamily.{u} ◁ d = d ≫ smallModuleLine (L₀ : SSet.{u}) := by
      ext n l <;> rfl
    simp only [y]
    rw [reassoc_of% e, hg₀B, reassoc_of% hdt]
  -- the start is coCartesian on the pairs
  have hf₁N : ∀ (e : (nerve SmallFamily.{u}) _⦋1⦌), ∀ l ∈ N,
      IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
        IsCoCartesianEdge q (f₁.app _ (e, l)) := fun e l hl he => by
    refine isCoCartesianEdge_of_smallTracks f₁ hf₁q A hAq hA₀ hAc
      (fun k c => isCoCartesianEdge_smallPoint_start Lh hLq hinv k c
        ((congrArg (fun φ => IsCoCartesianEdge q (φ.app (op ⦋1⦌) (smallPointEdge k c).edge))
          hL₁).mpr (hpt k c))) e l he ?_ ?_
    · have hA₁' : endIncl 1 K ≫ A = Subcomplex.lift (endIncl 1 K ≫ smallTracks L) hHend ≫ G₀ := by
        rw [hA₁]
        refine congrArg (_ ≫ ·) ?_
        rw [← hL₀, ← endIncl_naturality_assoc, hf₁K]
      let k₁ := (Subcomplex.lift (endIncl 1 K ≫ smallTracks L) hHend).app (op ⦋1⦌) (e, l)
      have hm : k₁.1.1 ∈ smallAlgebra.obj (op ⦋1⦌) := smallDrop_end_mem e
      refine (congrArg (IsCoCartesianEdge q) ((congrArg (fun φ => φ.app (op ⦋1⦌) (e, l)) hA₁').trans
        (congrArg (fun φ => φ.app (op ⦋1⦌) ((⟨k₁.1.1, hm⟩ : (smallAlgebra.{u} : SSet.{u}) _⦋1⦌),
          k₁.1.2)) hG₂))).mpr ?_
      refine ha _ _ hl ?_
      obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
      change IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion).app _
        (smallInclusion.app _ (ComposableArrows.mk₁ φ))) at he
      rw [CategoryTheory.nerveMap_app_mk₁, CategoryTheory.nerveMap_app_mk₁] at he
      change IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion).app _
        ((smallInclusion.app (op ⦋1⦌) k₁.1.1 : (nerve SplitFamily.{u}) _⦋1⦌)))
      rw [show smallInclusion.app (op ⦋1⦌) k₁.1.1 =
          ComposableArrows.mk₁ (dropModules.map φ.hom) from
        (congrArg (fun g => g.app (op ⦋1⦌) (smallInclusion.app _ (ComposableArrows.mk₁ φ)))
          (HigherCat.nerveHomotopyMap_ι₁ dropUnit.{u})).trans
            ((congrArg ((nerveMap dropModules.{u}).app (op ⦋1⦌))
              (CategoryTheory.nerveMap_app_mk₁ isSmall.ι φ)).trans
                (CategoryTheory.nerveMap_app_mk₁ dropModules φ.hom)),
        CategoryTheory.nerveMap_app_mk₁]
      exact isCoCartesianEdge_dropModules_map φ.hom he
    · let ee := Edge.mk' l
      let m : Edge (X := K) (nerveEquiv.symm smallModule, L.δ 1 l)
          (nerveEquiv.symm smallModule, L.δ 0 l) :=
        pairEdge (Edge.id (X := nerve SmallFamily.{u}) (nerveEquiv.symm smallModule)) ee
      let M₀ :=
        (pairEdge unitArrow (Edge.id (X := K) (nerveEquiv.symm smallModule, L.δ 1 l))).map Lh
      let M₁ :=
        (pairEdge unitArrow (Edge.id (X := K) (nerveEquiv.symm smallModule, L.δ 0 l))).map Lh
      let M₂ := (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 1)) m).map Lh
      have hi : ∀ v, V.IsInvertibleEdge ((pairEdge unitArrow
          (Edge.id (X := K) (nerveEquiv.symm smallModule, v))).map Lh).edge :=
        fun v => (congrArg V.IsInvertibleEdge (cylinderEdge_eq_app Lh _)).mp (hline v)
      have hM₂ : IsCoCartesianEdge q M₂.edge := by
        refine (congrArg (IsCoCartesianEdge q) ((app_end Lh 1 m.edge).trans ?_)).mpr (hBN l hl)
        rw [hL₁, show m.edge = line.app _ l from
          Prod.ext (hσ l).symm rfl]
        exact congrArg (fun φ => φ.app (op ⦋1⦌) l) hyB
      obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
        (HomotopyCategory.homMk M₀.toTruncated ≫ HomotopyCategory.homMk M₂.toTruncated)
      exact (congrArg (IsCoCartesianEdge q) (app_end Lh 0 m.edge)).mp
        (isCoCartesianEdge_of_comp_invertible hq.1
          (e := (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm 0)) m).map Lh) (r := M₁) (k := g)
          ((homMk_square Lh unitArrow m).symm.trans hg.symm) (hi _)
          (IsCoCartesianEdge.comp_of_homMk_eq hq.1 hg.symm
            (isCoCartesianEdge_of_isInvertibleEdge hq.1 M₀ (hi _)) hM₂))
  -- correction at the module colour
  let Mline : K.Subcomplex := Subcomplex.range line
  let U₁ : (K ⊗ Δ[1] : SSet.{u}).Subcomplex := K₀.preimage (fst _ _)
  let U₂ : (K ⊗ Δ[1] : SSet.{u}).Subcomplex := Mline.preimage (fst _ _)
  obtain ⟨W, hW₁, hW₂⟩ := exists_desc_sup U₁ U₂
    (Subcomplex.lift (U₁.ι ≫ fst _ _) (by rintro n _ ⟨x, rfl⟩; exact x.2) ≫ G₀)
    (U₂.ι ≫ (β_ K Δ[1]).hom ≫ Lh) (fun n x h₁ h₂ => by
      obtain ⟨⟨s, l⟩, z⟩ := x
      refine Eq.trans ?_ (congrArg (fun φ => φ.app n (z, (⟨(s, l), h₁⟩ : (K₀ : SSet.{u}).obj n)))
        hL₀).symm
      obtain ⟨l', hl'⟩ := h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl'
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h₁ with hl₀ | hl₀
      · have e : ∀ (l₁ : (L₀ : SSet.{u}).obj n) (hm : _), G₀.app n ⟨(_, l₁.1), hm⟩ =
            (t ≫ B).app n l₁.1 := fun l₁ hm =>
          (congrArg (fun φ => φ.app n ((smallModuleLine (L₀ : SSet.{u})).app n l₁)) hG₁).trans
            (congrArg (fun φ => φ.app n l₁) hg₀B)
        refine (e ⟨l', hl₀⟩ h₁).trans (Eq.trans ?_
          (e ⟨H.app n (z, l'), hkeep n ⟨(z, ⟨l', hl₀⟩), rfl⟩⟩ _).symm)
        exact congrArg (B.app n) (congrArg (fun φ => φ.app n (z, l')) hHt).symm
      · let c := SimplexCategory.const ⦋0⦌ n.unop 0
        have h0 : (nerve SmallFamily.{u}).map c.op
            ((SSet.const (nerveEquiv.symm smallModule.{u}) : L ⟶ _).app n l') =
              nerveEquiv.symm smallModule.{u} :=
          (ConcreteCategory.congr_hom ((SSet.const (nerveEquiv.symm smallModule.{u}) :
            L ⟶ nerve SmallFamily.{u}).naturality c.op) l').symm.trans
              (InfinityCat.const_app_vertex (K := nerve SmallFamily.{u}) (X := L)
                (nerveEquiv.symm smallModule.{u}) (L.map c.op l'))
        have h1 : IsAlgebraFamily smallModule.{u}.obj := (congrArg
          (fun x : ComposableArrows SmallFamily.{u} 0 => IsAlgebraFamily (nerveEquiv x).obj)
            h0).mp (hl₀ c)
        exact absurd (Set.mem_univ (0 : Fin 1)) (h1 (0 : Fin 1)))
  let R : K.Subcomplex := K₀ ⊔ Mline
  let gR : (R : SSet.{u}) ⊗ Δ[1] ⟶ V :=
    Subcomplex.lift (R.ι ▷ Δ[1]) (by rintro n _ ⟨⟨⟨k, hk⟩, z⟩, rfl⟩; exact hk) ≫ W
  have hgR₁ : ∀ n (k : K.obj n) (hk : k ∈ K₀.obj n) (z : (Δ[1] : SSet.{u}).obj n),
      gR.app n (⟨k, Or.inl hk⟩, z) = G₀.app n ⟨k, hk⟩ := fun n k hk z => hW₁ n (k, z) hk
  have hgR₂ : ∀ n (k : K.obj n) (hk : k ∈ Mline.obj n) (z : (Δ[1] : SSet.{u}).obj n),
      gR.app n (⟨k, Or.inr hk⟩, z) = Lh.app n (z, k) := fun n k hk z => hW₂ n (k, z) hk
  obtain ⟨G, hGR, hG₀', hGq, hGc⟩ := exists_coCartesian_homotopy_extension (p := q) R gR f₁
    (fst K Δ[1] ≫ u)
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨k, hk⟩ => by
      rcases id hk with h | h
      · exact (hgR₁ n k h _).trans (congrArg (fun φ => φ.app n ⟨k, h⟩) hf₁K).symm
      · exact hgR₂ n k h _)
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨k, hk⟩, z⟩ => by
      change q.app n (gR.app n (⟨k, hk⟩, z)) = u.app n k
      rcases id hk with h | h
      · exact (congrArg (fun v => q.app n v) (hgR₁ n k h z)).trans
          (congrArg (fun φ => φ.app n ⟨k, h⟩) hG₀q)
      · exact (congrArg (fun v => q.app n v) (hgR₂ n k h z)).trans
          (congrArg (fun φ => φ.app n (z, k)) hLq))
    (by rw [hf₁q, ι₀_fst_assoc])
    (fun ⟨k, hk⟩ => by
      rcases id hk with h | h
      · refine (congrArg (IsCoCartesianEdge q) ?_).mpr
          (isCoCartesianEdge_σ hq.1 (G₀.app _ ⟨k, h⟩))
        exact (component_eq_app_σ gR _).trans
          ((hgR₁ _ (K.σ 0 k) (K₀.map _ h) _).trans (σ_naturality_apply G₀ 0 ⟨k, h⟩))
      · obtain ⟨l, rfl⟩ := h
        refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_of_isInvertibleEdge hq.1
          (Edge.mk' (cylinderEdge Lh (line.app _ l))) ?_)
        · exact (component_eq_app_σ gR _).trans
            ((hgR₂ _ (K.σ 0 (line.app _ l)) ⟨L.σ 0 l, σ_naturality_apply line 0 l⟩ _).trans
              (cylinderEdge_eq_app Lh _).symm)
        · exact (congrArg (fun v => V.IsInvertibleEdge (cylinderEdge Lh v)) (Prod.ext
            (InfinityCat.const_app_vertex (K := nerve SmallFamily.{u})
              (nerveEquiv.symm smallModule) l) rfl :
              line.app _ l = (nerveEquiv.symm smallModule, l))).mpr (hline l))
    fun b _ => ⟨V.σ 0 (f₁.app _ b), δ_comp_σ_succ_apply (0 : Fin 1) _, by
      rw [σ_naturality_apply, component_fst_comp]
      exact congrArg (NFin.{u}.σ 0) (ConcreteCategory.congr_hom (NatTrans.congr_app hf₁q _) b),
      isCoCartesianEdge_σ hq.1 _⟩
  have hGi : IsInvertibleTransformation G := fun k => by
    obtain ⟨J⟩ := (hGc k).invStruct_of_degenerate (s := u.app _ k) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hGq, component_fst_comp])
    exact CoreKan.isInvertibleEdge_of_invStruct J
  have hGq' : G ≫ q = fst K Δ[1] ≫ f₁ ≫ q := by rw [hGq, hf₁q]
  have hequiv : AreNaturallyEquivalentOver q f₁ (ι₁ ≫ G) :=
    areNaturallyEquivalentOver_of_transformation G hG₀' rfl hGq' hGi
  have hR₁ : ∀ n (k : K.obj n) (hk : k ∈ K₀.obj n), (ι₁ ≫ G).app n k = G₀.app n ⟨k, hk⟩ :=
    fun n k hk => (congrArg (fun φ => φ.app n ((⟨k, Or.inl hk⟩ : (R : SSet.{u}).obj n),
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app n k)) hGR).trans (hgR₁ n k hk _)
  refine ⟨ι₁ ≫ G, by rw [Category.assoc, hGq, ι₁_fst_assoc], ?_, ?_, ?_,
    fun e l hl he => (hequiv.isCoCartesianEdge_app_iff hq _).1 (hf₁N e l hl he)⟩
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun l => ?_
    have hk : line.app n l ∈ Mline.obj n := ⟨l, rfl⟩
    refine ((congrArg (fun φ => φ.app n ((⟨line.app n l, Or.inr hk⟩ : (R : SSet.{u}).obj n),
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : L ⟶ Δ[1]).app n l)) hGR).trans
        (hgR₂ n _ hk _)).trans ?_
    refine (congrArg (fun φ => φ.app n (line.app n l)) hL₁).trans ?_
    exact congrArg (fun φ => φ.app n l) hyB
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨e, l⟩ => ?_
    exact (hR₁ n (e.1, l) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr e.2))).trans
      (congrArg (fun φ => φ.app n (e, l)) hG₂)
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨e, l⟩ => ?_
    exact (hR₁ n (e, l.1) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl l.2))).trans
      (congrArg (fun φ => φ.app n (e, l)) hG₁)

end FieldTheoryResults.DefectTriple

end
