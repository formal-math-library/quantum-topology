/-
Sections with coCartesian values along the tracks of a homotopy, lifted along an edge from its end.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CartesianEdgeFamily
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TrackHorn

/-!
# Edges of sections that are coCartesian along tracks

In the setting of `FieldTheoryResults.DefectTriple.exists_lift_trackHorn`, a section over `K` that is
coCartesian along the tracks and an edge into its restriction to the part kept by the homotopy
give an edge into it whose images under the second components are invertible at every vertex,
together with coCartesian edges along the tracks out of its source (Lurie, *Higher algebra*, proof
of 4.2.3.2).

## Main results

* `FieldTheoryResults.DefectTriple.exists_lift_trackEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.LeftModulesCartesian InfinityCat.CartesianLifts
open InfinityCat.coCartesianArrowsOver
open MonoidalClosed

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {D : Type u} [Category.{0} D] {V K : SSet.{u}} {q : V ⟶ nerve D} (u : K ⟶ nerve D)
  (H : Δ[1] ⊗ K ⟶ K) (h₀ : endIncl 0 K ≫ H = 𝟙 K)

/-- The tracks of a cylinder on the part kept by the homotopy stay in it. -/
def trackCylinder (K₀ : K.Subcomplex)
    (hK₀ : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ K₀.ι ≫ H) ≤ K₀) :
    Δ[1] ⊗ (Δ[1] ⊗ (K₀ : SSet.{u})) ⟶ Δ[1] ⊗ (K₀ : SSet.{u}) :=
  lift (snd _ _ ≫ fst _ _)
    ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ K₀.ι ≫ H) hK₀)

/-- **Edges coCartesian along the tracks lift from their ends.**  The source comes with
coCartesian edges along the tracks to the given family at the ends of the tracks. -/
theorem exists_lift_trackEdge (hq : IsCoCartesianFibration q) [Quasicategory K]
    (K₀ : K.Subcomplex) (hK₀ : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ K₀.ι ≫ H) ≤ K₀)
    (hend : Subcomplex.range (endIncl 1 K ≫ H) ≤ K₀)
    (N : K _⦋0⦌ → SSet.{u}) [∀ k, Quasicategory (N k)]
    (ψ : ∀ k, (fibre q (u.app _ k) : SSet.{u}) ⟶ N k)
    (hψ : ∀ k, ∃ φ, IsAssociatedFunctor q (trackEdge u H h₀ k) φ ∧
      IsEquivalence (lift φ (ψ k)))
    (y : K ⟶ V) (hy : y ≫ q = u) (hycoc : ∀ k, IsCoCartesianEdge q (cylinderEdge (H ≫ y) k))
    (S₀ : Δ[1] ⊗ (K₀ : SSet.{u}) ⟶ V) (hS₀ : S₀ ≫ q = snd _ _ ≫ K₀.ι ≫ u)
    (hS₁ : endIncl 1 _ ≫ S₀ = K₀.ι ≫ y)
    (hcoc : ∀ b : (Δ[1] ⊗ (K₀ : SSet.{u})) _⦋0⦌,
      IsCoCartesianEdge q (cylinderEdge (trackCylinder H K₀ hK₀ ≫ S₀) b))
    (hinv : ∀ (k : (K₀ : SSet.{u}) _⦋0⦌)
      (h : cylinderEdge S₀ k ∈ (fibre q (u.app _ k.1)).obj (op ⦋1⦌)),
      (N k.1).IsInvertibleEdge ((ψ k.1).app _ ⟨_, h⟩)) :
    ∃ (L A : Δ[1] ⊗ K ⟶ V), L ≫ q = snd _ _ ≫ u ∧ (Δ[1] : SSet.{u}) ◁ K₀.ι ≫ L = S₀ ∧
      endIncl 1 K ≫ L = y ∧
      (∀ (k : K _⦋0⦌) (h : cylinderEdge L k ∈ (fibre q (u.app _ k)).obj (op ⦋1⦌)),
        (N k).IsInvertibleEdge ((ψ k).app _ ⟨_, h⟩)) ∧
      A ≫ q = H ≫ u ∧ endIncl 0 K ≫ A = endIncl 0 K ≫ L ∧
      endIncl 1 K ≫ A = Subcomplex.lift (endIncl 1 K ≫ H) hend ≫ endIncl 0 _ ≫ S₀ ∧
      ∀ k, IsCoCartesianEdge q (cylinderEdge A k) := by
  let W := nerve D
  let g := tracks u H
  let HD := trackCylinder H K₀ hK₀
  let d : K ⟶ (K₀ : SSet.{u}) := Subcomplex.lift (endIncl 1 K ≫ H) hend
  have hd : d ≫ K₀.ι = endIncl 1 K ≫ H := Subcomplex.lift_ι _ _
  have hHD : HD ≫ snd _ _ ≫ K₀.ι =
      (Δ[1] : SSet.{u}) ◁ (snd _ _ ≫ K₀.ι) ≫ H := by
    simp only [HD, trackCylinder]
    rw [lift_snd_assoc, Category.assoc, Subcomplex.lift_ι,
      MonoidalCategory.whiskerLeft_comp_assoc]
  have hq' : IsCoCartesianFibration (q ≫ 𝟙 W) := by rwa [Category.comp_id]
  have hid := isCoCartesianFibration_id W
  have hc : ∀ e : V _⦋1⦌, IsCoCartesianEdge (q ≫ 𝟙 W) e → IsCoCartesianEdge (𝟙 W) (q.app _ e) :=
    fun _ _ => isCoCartesianEdge_id _
  have hiso : InfinityCat.IsIsofibration q := isIsofibration_of_isCoCartesianFibration hq
  have hr : InfinityCat.IsIsofibration (toTrackEnds q u H) :=
    isIsofibration_toEndLifts hiso hid hq' hc
  have hp := isCoCartesianFibration_endLifts (f := g) hiso hid hq' hc
  have hrp : toTrackEnds q u H ≫ endLifts.proj q (𝟙 W) g = proj (q ≫ 𝟙 W) g :=
    toEndLifts_proj _ _ _ _
  have hlim : IsCoCartesianFibration (toTrackEnds q u H ≫ endLifts.proj q (𝟙 W) g) := by
    rw [hrp]; exact isCoCartesianFibration_proj hq'
  -- the arrows of the section at the end
  obtain ⟨y₁, hy₁τ, hy₁a⟩ := exists_lift (p := q ≫ 𝟙 W) (g := g) (𝟙 K) (H ≫ y)
    (by rw [Category.comp_id, Category.assoc, hy, Category.id_comp, uncurry_curry])
    (fun k => by rw [Category.comp_id]; exact hycoc k)
  -- the arrows on the given part
  obtain ⟨H₀, hH₀τ, hH₀a⟩ := exists_lift (p := q ≫ 𝟙 W) (g := g)
    (snd (Δ[1] : SSet.{u}) (K₀ : SSet.{u}) ≫ K₀.ι) (HD ≫ S₀)
    (by rw [Category.comp_id, Category.assoc, hS₀, reassoc_of% hHD, uncurry_natural_left,
      uncurry_curry])
    (fun b => by rw [Category.comp_id]; exact hcoc b)
  have hH₀₁ : endIncl 1 _ ≫ H₀ = K₀.ι ≫ y₁ := by
    refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (coCartesianArrows (q ≫ 𝟙 W)).ι]
      simp only [Category.assoc]
      change endIncl 1 _ ≫ H₀ ≫ arrow (q ≫ 𝟙 W) g = K₀.ι ≫ y₁ ≫ arrow (q ≫ 𝟙 W) g
      rw [hH₀a, hy₁a, ← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      have e : (Δ[1] : SSet.{u}) ◁ endIncl 1 (K₀ : SSet.{u}) ≫ HD =
          Subcomplex.lift ((Δ[1] : SSet.{u}) ◁ K₀.ι ≫ H) hK₀ ≫ endIncl 1 _ := by
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp [HD, trackCylinder, comp_const]) ?_
        simp only [HD, trackCylinder, Category.assoc, lift_snd, Category.comp_id]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rw [reassoc_of% e, hS₁, Subcomplex.lift_ι_assoc, Category.assoc]
    · simp only [Category.assoc]
      change endIncl 1 _ ≫ H₀ ≫ proj (q ≫ 𝟙 W) g = K₀.ι ≫ y₁ ≫ proj (q ≫ 𝟙 W) g
      rw [hH₀τ, hy₁τ, lift_snd_assoc, Category.id_comp, Category.comp_id]
  -- the family of ends
  obtain ⟨σ, hσ, -⟩ := exists_lift (p := 𝟙 W) (g := g) (snd (Δ[1] : SSet.{u}) K)
    (uncurry (snd (Δ[1] : SSet.{u}) K ≫ g)) (Category.comp_id _) fun _ => isCoCartesianEdge_id _
  let T : Δ[1] ⊗ K ⟶ endLifts q (𝟙 W) g := pullback.lift σ ((Δ[1] : SSet.{u}) ◁ d ≫ S₀) (by
    rw [Category.assoc, hS₀, whiskerLeft_snd_assoc, reassoc_of% hd]
    refine (congrArg (σ ≫ ·) ((Category.comp_id _).symm.trans finish_comp)).trans ?_
    rw [reassoc_of% hσ, curry_arrowEnd])
  have hT : T ≫ endLifts.proj q (𝟙 W) g = snd _ _ := by
    simp only [T, pullback.lift_fst_assoc]
    exact hσ
  have hfin : toTrackEnds q u H ≫ pullback.snd _ _ = finish (q ≫ 𝟙 W) g := pullback.lift_snd _ _ _
  have hT₁ : endIncl 1 K ≫ T = y₁ ≫ toTrackEnds q u H := by
    refine trackEnds_hom_ext u H ?_ ?_
    · rw [Category.assoc, hT, Category.assoc, hrp, hy₁τ, lift_snd]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hfin, ← Category.assoc y₁, hy₁a,
        curry_arrowEnd, ← endIncl_naturality_assoc, hS₁, reassoc_of% hd]
  have hH₀T : H₀ ≫ toTrackEnds q u H = (Δ[1] : SSet.{u}) ◁ K₀.ι ≫ T := by
    refine trackEnds_hom_ext u H ?_ ?_
    · rw [Category.assoc, hrp, hH₀τ, Category.assoc, hT, whiskerLeft_snd]
    · rw [Category.assoc, hfin, Category.assoc, pullback.lift_snd, ← Category.assoc H₀, hH₀a,
        curry_arrowEnd, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc (endIncl 1 _)]
      refine congrArg (· ≫ S₀) (CartesianMonoidalCategory.hom_ext _ _
        (by simp [HD, trackCylinder]) ?_)
      simp only [HD, trackCylinder, Category.assoc, lift_snd, whiskerLeft_snd]
      rw [← cancel_mono K₀.ι]
      simp only [Category.assoc, Subcomplex.lift_ι, hd]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← endIncl_naturality_assoc, Category.assoc]
  choose φ hφ hφe using hψ
  obtain ⟨m, hm₀, hm₁, hmr, hmi⟩ := exists_lift_lastEdge hr hp hlim
    (fun e he => isCoCartesianEdge_toEndLifts hiso hid hq' hc (hrp ▸ he)) N
    (fun k => trackStart u H h₀ k ≫ ψ k)
    (fun k => isEquivalence_lift_trackEnds u H h₀ hq k (hφ k) (hφe k)) K₀ y₁
    (by rw [hrp, hy₁τ]) T hT hT₁ H₀ hH₀T hH₀₁ (fun k h => by
      have e : cylinderEdge S₀ k = ((trackStart (q := q) u H h₀ k.1).app _ ⟨_, h⟩).1 := by
        refine Eq.trans ?_ (cylinderEdge_comp H₀ (start (q ≫ 𝟙 W) g) k)
        refine congrArg (fun f => cylinderEdge f k) ?_
        rw [← Category.assoc, hH₀a, curry_arrowEnd, ← Category.assoc, show endIncl 0 _ ≫ HD = 𝟙 _
          from ?_, Category.id_comp]
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp [HD, trackCylinder]) ?_
        rw [← cancel_mono K₀.ι]
        simp only [Category.id_comp, Category.assoc, hHD]
        rw [← endIncl_naturality_assoc, h₀, Category.comp_id]
      have hm := ((trackStart (q := q) u H h₀ k.1).app _ ⟨_, h⟩).2
      rw [← e] at hm
      have := hinv k hm
      rw [show (⟨_, hm⟩ : (fibre q (u.app _ k.1) : SSet.{u}) _⦋1⦌) =
        (trackStart (q := q) u H h₀ k.1).app _ ⟨_, h⟩ from Subtype.ext e] at this
      exact this)
  refine ⟨m ≫ start (q ≫ 𝟙 W) g, uncurry ((endIncl 0 K ≫ m) ≫ arrow (q ≫ 𝟙 W) g),
    ?_, ?_, ?_, fun k h => ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [Category.assoc]
    refine (congrArg (m ≫ ·) ((congrArg (_ ≫ ·) (Category.comp_id q)).symm.trans start_comp)).trans ?_
    rw [curry_arrowEnd, ← Category.assoc (endIncl 0 K), h₀, Category.id_comp, ← hrp,
      Category.assoc, reassoc_of% hmr, ← Category.assoc T, hT]
  · rw [reassoc_of% hm₀, ← Category.assoc, hH₀a, curry_arrowEnd, ← Category.assoc,
      show endIncl 0 _ ≫ HD = 𝟙 _ from ?_, Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [HD, trackCylinder]) ?_
    rw [← cancel_mono K₀.ι]
    simp only [Category.id_comp, Category.assoc, hHD]
    rw [← endIncl_naturality_assoc, h₀, Category.comp_id]
  · rw [reassoc_of% hm₁, ← Category.assoc, hy₁a, curry_arrowEnd, ← Category.assoc, h₀,
      Category.id_comp]
  · have hmem : cylinderEdge m k ∈
        (fibre (toTrackEnds q u H ≫ endLifts.proj q (𝟙 W) g) k).obj (op ⦋1⦌) := by
      refine mem_fibre_of_app_eq (SimplexCategory.σ 0) ?_
      rw [← cylinderEdge_comp, reassoc_of% hmr, hT, cylinderEdge, lift_snd]
      exact yonedaEquiv_const_one k
    have hi := hmi k hmem
    have e : ((trackStart (q := q) u H h₀ k).app _ ⟨_, hmem⟩).1 =
        cylinderEdge (m ≫ start (q ≫ 𝟙 W) g) k := (cylinderEdge_comp m (start (q ≫ 𝟙 W) g) k).symm
    rw [show (⟨_, h⟩ : (fibre q (u.app _ k) : SSet.{u}) _⦋1⦌) =
      (trackStart (q := q) u H h₀ k).app _ ⟨_, hmem⟩ from Subtype.ext e.symm]
    exact hi
  · rw [← uncurry_natural_right]
    refine Eq.trans (congrArg uncurry ?_) (uncurry_curry (H ≫ u))
    have e : arrow (q ≫ 𝟙 W) g ≫ (ihom (Δ[1] : SSet.{u})).map q = proj (q ≫ 𝟙 W) g ≫ g := by
      refine Eq.trans ?_ arrow_map
      rw [Category.comp_id]
    rw [Category.assoc, e, ← hrp, Category.assoc, Category.assoc, reassoc_of% hmr, ← Category.assoc T, hT,
      lift_snd_assoc, Category.id_comp]
  · rw [InfinityCat.lift_const_uncurry]
    simp only [Category.assoc]
  · rw [InfinityCat.lift_const_uncurry, Category.assoc, Category.assoc,
      show arrow (q ≫ 𝟙 W) g ≫ arrowEnd V 1 = toTrackEnds q u H ≫ pullback.snd _ _ from hfin.symm,
      reassoc_of% hmr, pullback.lift_snd, endIncl_naturality_assoc]
  · have h := isCoCartesianEdge_arrow (p := q ≫ 𝟙 W) (g := g) ((endIncl 0 K ≫ m).app _ k)
    rw [← NatTrans.comp_app_apply, ihomEdge_app] at h
    exact (congrArg (fun f : V ⟶ W => IsCoCartesianEdge f _) (Category.comp_id q)).mp h

end FieldTheoryResults.DefectTriple

end
