/-
The object of a disjoint union of surfaces in the looped target.
-/
import Canon.Bordism.BallsRemoved
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.EmptyCut
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathHom
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeparatedEmbedding
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeparatedSurface
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceTransport
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Disjoint unions of surfaces in the looped target

Under a natural map into the resolution of a target a closed oriented surface is a bimodule
functor in the looped target, the same for diffeomorphic surfaces.  A disjoint union is cut at an
empty slice with its summands as the sides, so its functor is the composite of theirs.  The
sphere is diffeomorphic to itself reversed, so if its functor is the identity, so is that of the
pair of spheres.

## Main results

* `FusionFieldTheory.Normalisation.nonempty_loopedTarget_iso_sum`: **disjoint unions.**
* `FusionFieldTheory.Normalisation.nonempty_loopedTarget_iso_spherePair`: the pair of spheres.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat BordismB
  HigherCat.NUpleSimplicialSpace TensorCat MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Normalisation

variable {k : Type} [Field k] [PerfectField k] {A₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e₀ : (A₀.obj (0 : ℕ)).Obj} (P : TCPresentation k A₀) (hP : P.IsStrictAtUnit e₀)
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  (α : oriented E ⟶ symmMonoidalFun.resolution A₀)
  {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S']
  [CompactSpace S'] {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] [T2Space S] [CompactSpace S] in
/-- A vertex that is the product of a framed surface is that surface. -/
theorem isSurface_of_eq_productGraph {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {r : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : S → X}
    {B : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hei : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (hI : ∀ x, ((p.1.1 0).b 0 (ExtSimplex.vertex 0) < (e x).2 0 ∧
        (e x).2 0 < (p.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      (p.1.1 1).b 0 (ExtSimplex.vertex 0) < (e x).2 1 ∧
        (e x).2 1 < (p.1.1 1).a (Fin.last _) (ExtSimplex.vertex 0))
    (hB : IsFraming φ o e g B)
    (hG : p.1.2 0 = productGraph (l := 0) (fun _ => e) p.1.1 (fun q => g q.2.1) fun q => B q.2.1) :
    IsSurface φ p o e :=
  ⟨he, hei, hd, hI, fun q => g q.1, fun q => B q.1, hB.1.comp continuous_fst,
    hB.2.1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd), fun _ => hB, hG⟩

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q] [T2Space S] [CompactSpace S]
  [T2Space S'] [CompactSpace S'] [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- A framing of a disjoint union frames the first summand. -/
theorem isFraming_comp_inl {r : ℕ} {e : S ⊕ S' → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : S ⊕ S' → X}
    {B : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hB : IsFraming φ (o.sum o') e g B) :
    IsFraming φ o (e ∘ Sum.inl) (fun x => g (Sum.inl x)) (fun x => B (Sum.inl x)) := by
  refine ⟨hB.1.comp continuous_inl,
    hB.2.1.comp ((continuous_inl.comp continuous_fst).prodMk continuous_snd), fun x b hb => ?_⟩
  obtain ⟨y, hy⟩ := hB.2.2 (Sum.inl x) b hb
  refine ⟨y, fun i => Eq.trans ?_ (hy i)⟩
  fin_cases i <;> first
    | rfl
    | exact congrArg (fun v => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (Sum.inl x))
        (B (Sum.inl x) (v, (0 : ℝ)))) (mfderiv_comp_sumInl he _)

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q] [T2Space S] [CompactSpace S]
  [T2Space S'] [CompactSpace S'] [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- A framing of a disjoint union frames the second summand. -/
theorem isFraming_comp_inr {r : ℕ} {e : S ⊕ S' → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : S ⊕ S' → X}
    {B : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g x)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (hB : IsFraming φ (o.sum o') e g B) :
    IsFraming φ o' (e ∘ Sum.inr) (fun x => g (Sum.inr x)) (fun x => B (Sum.inr x)) := by
  refine ⟨hB.1.comp continuous_inr,
    hB.2.1.comp ((continuous_inr.comp continuous_fst).prodMk continuous_snd), fun x b hb => ?_⟩
  obtain ⟨y, hy⟩ := hB.2.2 (Sum.inr x) b hb
  refine ⟨y, fun i => Eq.trans ?_ (hy i)⟩
  fin_cases i <;> first
    | rfl
    | exact congrArg (fun v => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (Sum.inr x))
        (B (Sum.inr x) (v, (0 : ℝ)))) (mfderiv_comp_sumInr he _)

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q] in
/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_reindex {n d m l : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E' : X → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
    [TopologicalSpace (TotalSpace F E')] [∀ x, TopologicalSpace (E' x)] [FiberBundle F E']
    [VectorBundle ℝ F E'] {k₀ k₁ k₂ : Fin d → ℕ} (t : StableStrTuple F E' n d m k₀ l)
    (a : ∀ i : Fin d, Fin (k₁ i + 1) →o Fin (k₀ i + 1))
    (b : ∀ i : Fin d, Fin (k₂ i + 1) →o Fin (k₁ i + 1)) :
    (t.reindex a).reindex b = t.reindex fun i => (a i).comp (b i) := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))
  exact ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, boxFamily_reindex_subset (fun i => (t.1.1 i).reindex (a i)) b h.2⟩, h.2⟩⟩

/-- The image of a face of a cell with unit faces has unit faces. -/
theorem hasUnitFaces_map_app {F R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α' : F ⟶ R)
    {L : Fin 3 → SimplexCategory} (g : loopIndex 2 (zeroIndex 1) ⟶ L)
    (u : ((F.obj (1 : ℕ)).obj (op L)) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 1) F (zeroIndex 1)
      (((F.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) u)) :
    closedCells.HasUnitFaces 2 (n := 1) R (zeroIndex 1)
      (((R.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) (((α'.app (1 : ℕ)).app (op L)).app (op ⦋0⦌) u)) := by
  have hn := congrArg (fun f => f.app (op ⦋0⦌) u) ((α'.app (1 : ℕ)).naturality g.op)
  exact hn ▸ h.app α'

/-- The closed cell on the image of a face is the image of the closed cell on the face. -/
theorem mk_ofCell_map_app {F R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α' : F ⟶ R)
    {L : Fin 3 → SimplexCategory} (g : loopIndex 2 (zeroIndex 1) ⟶ L)
    (u : ((F.obj (1 : ℕ)).obj (op L)) _⦋0⦌)
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (n := 1) F (zeroIndex 1) p)
    (h : ((F.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) u = p) (hq) :
    hoCat.mk (closedCells.ofCell 2 (n := 1) R (zeroIndex 1)
        (((R.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) (((α'.app (1 : ℕ)).app (op L)).app (op ⦋0⦌) u))
        hq) =
      (hoCat.map (closedCellsMap 2 (n := 1) α')).obj
        (hoCat.mk (closedCells.ofCell 2 (n := 1) F (zeroIndex 1) p hp)) := by
  subst h
  have hn := congrArg (fun f => f.app (op ⦋0⦌) u) ((α'.app (1 : ℕ)).naturality g.op)
  exact congrArg hoCat.mk ((closedCells.ofCell_congr 2 (n := 1) _ _ _ _ hn.symm).trans
    (closedCellsMap_app_ofCell 2 (n := 1) α' (zeroIndex 1) _ hp).symm)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- A face without points goes to the image of a cell of the unit part. -/
theorem exists_unit_eq_map_app {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α' : oriented E ⟶ R)
    {L M : Fin 3 → SimplexCategory} (g : M ⟶ L)
    (u : (((oriented E).obj (1 : ℕ)).obj (op L)) _⦋0⦌)
    (h : ((((oriented E).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) u).1.2 0 = ∅) :
    ∃ v, ((R.map (SegalGamma.unitHom (1 : ℕ))).app (op M)).app (op ⦋0⦌) v =
      ((R.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) (((α'.app (1 : ℕ)).app (op L)).app (op ⦋0⦌) u) := by
  refine ⟨((α'.app (0 : ℕ)).app (op M)).app (op ⦋0⦌) (StableStrTuple.empty
    (EuclideanSpace ℝ (Fin 3)) E 3 0
      ((((oriented E).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) u).1.1), ?_⟩
  refine (congrArg (fun f => ((f : (oriented E).obj (0 : ℕ) ⟶ R.obj (1 : ℕ)).app (op M)).app
    (op ⦋0⦌) (StableStrTuple.empty (EuclideanSpace ℝ (Fin 3)) E 3 0
      ((((oriented E).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) u).1.1))
    (α'.naturality (SegalGamma.unitHom (1 : ℕ)))).symm.trans ?_
  refine (congrArg (((α'.app (1 : ℕ)).app (op M)).app (op ⦋0⦌))
    ((StableStrTuple.empty_gamma 3 _ _).trans
      (StableStrTuple.eq_empty_of_eq_empty _ h).symm)).trans ?_
  exact congrArg (fun f => f.app (op ⦋0⦌) u) ((α'.app (1 : ℕ)).naturality g.op)

/-- The vertex of the cut at an empty slice, at the level of the cut. -/
def separatedSelect : ∀ i : Fin 3,
    Fin ((loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) i).len + 1) →o
      Fin (separatedSteps i + 1) := fun i =>
  match i with
  | 0 => OrderHom.id
  | 1 => OrderHom.id
  | 2 => OrderHom.id

variable (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)

omit [T2Space S'] [CompactSpace S'] in
include hφ in
/-- **Diffeomorphic surfaces have the same functor.** -/
theorem nonempty_loopedTarget_iso_of_preserves
    {p p' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌} {r r' : ℕ}
    {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)} {e' : S' → (Fin r' → ℝ) × (Fin 2 → ℝ)}
    (hp : IsSurface φ p o e) (hp' : IsSurface φ p' o' e') (h : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S')
    (ho : o.Preserves o' h)
    {x : FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)}
    (hx : Nonempty ((loopedTarget P hP).obj x ≅
      (hoCat.map (closedCellsMap 2 (n := 1) α)).obj (hoCat.mk (surfaceObj p hp.hasUnitFaces)))) :
    Nonempty ((loopedTarget P hP).obj x ≅
      (hoCat.map (closedCellsMap 2 (n := 1) α)).obj 
        (hoCat.mk (surfaceObj p' hp'.hasUnitFaces))) := by
  obtain ⟨γ, h₀, h₁⟩ := exists_path_of_isSurface hφ hp hp' h ho
  have := isIso_pathHom γ h₀ h₁
  exact hx.map fun i =>
    i ≪≫ (hoCat.map (closedCellsMap 2 (n := 1) α)).mapIso (asIso (pathHom γ h₀ h₁))

include hφ in
/-- **Disjoint unions.** The functor of a disjoint union of two surfaces is the composite of
theirs. -/
theorem nonempty_loopedTarget_iso_sum
    {pS pS' pL : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌} {rS rS' rL : ℕ}
    {eS : S → (Fin rS → ℝ) × (Fin 2 → ℝ)} {eS' : S' → (Fin rS' → ℝ) × (Fin 2 → ℝ)}
    {eL : S ⊕ S' → (Fin rL → ℝ) × (Fin 2 → ℝ)}
    (hS : IsSurface φ pS o eS) (hS' : IsSurface φ pS' o' eS')
    (hL : IsSurface φ pL (o.sum o') eL)
    {x y : FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)}
    (hx : Nonempty ((loopedTarget P hP).obj x ≅
      (hoCat.map (closedCellsMap 2 (n := 1) α)).obj (hoCat.mk (surfaceObj pS hS.hasUnitFaces))))
    (hy : Nonempty ((loopedTarget P hP).obj y ≅
      (hoCat.map (closedCellsMap 2 (n := 1) α)).obj (hoCat.mk (surfaceObj pS' hS'.hasUnitFaces)))) :
    Nonempty ((loopedTarget P hP).obj (x ≫ y) ≅
      (hoCat.map (closedCellsMap 2 (n := 1) α)).obj 
        (hoCat.mk (surfaceObj pL hL.hasUnitFaces))) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S'
  obtain ⟨r, e, he, hei, hde, hl, hr⟩ := exists_separatedEmbedding (S := S) (S' := S')
  obtain ⟨g, B, hB⟩ := exists_isFraming hφ (o.sum o') he hde
  obtain ⟨t, htI, htM, htl, htr, hslice⟩ := exists_separatedSurface he hei hde hl hr
    (g := fun q : (Fin 0 → ℝ) × (S ⊕ S') × ℝ => g q.2.1)
    (hB.1.comp (continuous_fst.comp continuous_snd)) (fun q => B q.2.1)
    (hB.2.1.comp (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
      continuous_snd)) fun q u c h => hB.eq_zero q.2.1 u c h
  let u : (((oriented E).obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))))) _⦋0⦌ :=
    t.reindex separatedSelect
  have hface : ∀ {m : SimplexCategory} (ψ : m ⟶ ⦋2⦌),
      (((oriented E).obj (1 : ℕ)).map (Handles.cutFace ψ).op).app (op ⦋0⦌) u =
        t.reindex fun i => (separatedSelect i).comp (Handles.cutFace ψ i).toOrderHom :=
    fun ψ => reindex_reindex t _ _
  have hu : closedCells.HasUnitFaces 1 (n := 2) (oriented E)
      ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) u := by
    intro L ψ i hi hψ
    have hz : ((((oriented E).map (SegalGamma.zeroHom (1 : ℕ))).app
        (op (loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))))).app (op ⦋0⦌) u) =
        StableStrTuple.empty (EuclideanSpace ℝ (Fin 3)) E 3 0 u.1.1 :=
      StableStrTuple.gamma_eq_empty _ u
    show _ = (((oriented E).obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌)
      ((((oriented E).map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌)
        ((((oriented E).map (SegalGamma.zeroHom (1 : ℕ))).app _).app (op ⦋0⦌) u))
    rw [hz]
    refine (StableStrTuple.eq_empty_of_eq_empty _ ?_).trans (Eq.symm
      ((congrArg (StableStrTuple.reindex fun i => (ψ i).toOrderHom)
        (StableStrTuple.empty_gamma 3 u.1.1 _)).trans (StableStrTuple.empty_reindex 3 1 u.1.1 _)))
    show (((t.reindex separatedSelect).reindex fun i => (ψ i).toOrderHom)).1.2 0 = ∅
    rw [reindex_reindex]
    exact hslice _ _ i (lt_trans hi (by norm_num)) fun a b => congrArg (separatedSelect i) (hψ a b)
  have hvert : ∀ j : Fin 3, (((((oriented E).obj (1 : ℕ)).map
      (Handles.cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)).op).app (op ⦋0⦌) u)).1.2 0 = ∅ :=
    fun j => by
      rw [hface]
      exact hslice _ _ 1 (by norm_num) fun _ _ => rfl
  have hpts : ∀ x, (e x).2 0 = 0 ∧ ((e x).2 1 = -1 / 2 ∨ (e x).2 1 = 1 / 2) := by
    rintro (x | x)
    · rw [hl]; exact ⟨rfl, Or.inl rfl⟩
    · rw [hr]; exact ⟨rfl, Or.inr rfl⟩
  -- the sides
  have hside : ∀ (ψ : ⦋1⦌ ⟶ ⦋2⦌) (c : Fin 2 →o Fin 3), c = ψ.toOrderHom →
      (((oriented E).obj (1 : ℕ)).map (Handles.cutFace ψ).op).app (op ⦋0⦌) u =
        t.reindex (separatedSide c) := fun ψ c hc => by
    rw [hface, hc]
    refine congrArg (fun w => t.reindex w) (funext fun i => OrderHom.ext _ _ (funext fun a => ?_))
    fin_cases i <;> rfl
  let p₂ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌ :=
    t.reindex (separatedSide ⟨![0, 1], by decide⟩)
  let p₀ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌ :=
    t.reindex (separatedSide ⟨![1, 2], by decide⟩)
  let p₁ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌ :=
    t.reindex (separatedSide ⟨![0, 2], by decide⟩)
  have h₂ : IsSurface φ p₂ o (e ∘ Sum.inl) := by
    refine isSurface_of_eq_productGraph (he.comp ContMDiff.inl) (hei.comp Sum.inl_injective)
      (fun x a b hab => hde _ ((mfderiv_comp_sumInl he a).symm.trans
        (hab.trans (mfderiv_comp_sumInl he b)))) (fun x => ?_) (isFraming_comp_inl he hB)
      (htl.trans (by rw [← htI]; rfl))
    simp only [p₂, Function.comp_apply, hl]
    show (((t.1.1 0).b 0 _) < _ ∧ _ < (t.1.1 0).a _ _) ∧ (t.1.1 1).b 0 _ < _ ∧ _ < (t.1.1 1).a _ _
    rw [htI]
    exact ⟨⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩,
      show (-1 : ℝ) < -1 / 2 by norm_num, show (-1 / 2 : ℝ) < -1 / 4 by norm_num⟩
  have h₀ : IsSurface φ p₀ o' (e ∘ Sum.inr) := by
    refine isSurface_of_eq_productGraph (he.comp ContMDiff.inr) (hei.comp Sum.inr_injective)
      (fun x a b hab => hde _ ((mfderiv_comp_sumInr he a).symm.trans
        (hab.trans (mfderiv_comp_sumInr he b)))) (fun x => ?_) (isFraming_comp_inr he hB)
      (htr.trans (by rw [← htI]; rfl))
    simp only [p₀, Function.comp_apply, hr]
    show (((t.1.1 0).b 0 _) < _ ∧ _ < (t.1.1 0).a _ _) ∧ (t.1.1 1).b _ _ < _ ∧ _ < (t.1.1 1).a _ _
    rw [htI]
    exact ⟨⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩,
      show (1 / 4 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have h₁ : IsSurface φ p₁ (o.sum o') e := by
    refine isSurface_of_eq_productGraph he hei hde (fun x => ?_) hB (htM.trans (by rw [← htI]; rfl))
    show (((t.1.1 0).b 0 _) < _ ∧ _ < (t.1.1 0).a _ _) ∧ (t.1.1 1).b _ _ < _ ∧ _ < (t.1.1 1).a _ _
    rw [htI, (hpts x).1]
    refine ⟨⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩, ?_⟩
    rcases (hpts x).2 with h | h <;> rw [h]
    · exact ⟨show (-1 : ℝ) < -1 / 2 by norm_num, show (-1 / 2 : ℝ) < 1 by norm_num⟩
    · exact ⟨show (-1 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have h2 := hside (SimplexCategory.δ 2) ⟨![0, 1], by decide⟩ (by decide)
  have h0 := hside (SimplexCategory.δ 0) ⟨![1, 2], by decide⟩ (by decide)
  have h1 := hside (SimplexCategory.δ 1) ⟨![0, 2], by decide⟩ (by decide)
  have hs : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) (oriented E) (zeroIndex 1)
      ((((oriented E).obj (1 : ℕ)).map (Handles.cutFace (SimplexCategory.δ i)).op).app
        (op ⦋0⦌) u) :=
    fun i => by
      fin_cases i
      · exact h0 ▸ h₀.hasUnitFaces
      · exact h1 ▸ h₁.hasUnitFaces
      · exact h2 ▸ h₂.hasUnitFaces
  have hq : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) (symmMonoidalFun.resolution A₀)
      (zeroIndex 1) ((((symmMonoidalFun.resolution A₀).obj (1 : ℕ)).map
        (Handles.cutFace (SimplexCategory.δ i)).op).app (op ⦋0⦌)
        (((α.app (1 : ℕ)).app _).app (op ⦋0⦌) u)) := fun i =>
    hasUnitFaces_map_app α _ u (hs i)
  have hxS := nonempty_loopedTarget_iso_of_preserves P hP α hφ hS h₂ (Diffeomorph.refl (𝓡 2) S ∞)
    (Manifold.Orientation.Preserves.id o) hx
  have hyS := nonempty_loopedTarget_iso_of_preserves P hP α hφ hS' h₀
    (Diffeomorph.refl (𝓡 2) S' ∞) (Manifold.Orientation.Preserves.id o') hy
  rw [← mk_ofCell_map_app α _ u h₂.hasUnitFaces h2 (hq 2)] at hxS
  rw [← mk_ofCell_map_app α _ u h₀.hasUnitFaces h0 (hq 0)] at hyS
  have key := Handles.nonempty_loopedTarget_iso_of_emptyCut P hP
    (closedCells.HasUnitFaces.app (k := 1) (n := 2) α hu) hq
    (fun j => exists_unit_eq_map_app α _ u (hvert j))
    hxS hyS
  exact nonempty_loopedTarget_iso_of_preserves P hP α hφ h₁ hL
    (Diffeomorph.refl (𝓡 2) (S ⊕ S') ∞) (Manifold.Orientation.Preserves.id _)
    (key.map fun i => i ≪≫ eqToIso (mk_ofCell_map_app α _ u h₁.hasUnitFaces h1 (hq 1)))

include hφ in
/-- **The pair of spheres.** If the functor of the sphere is the identity, so is that of the
sphere and the reversed sphere. -/
theorem nonempty_loopedTarget_iso_spherePair
    {p q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌} {r s : ℕ}
    {e : (ClosedOrientedManifold.sphere 2).carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
    {f : (ClosedOrientedManifold.sphere 2 ⊗ (ClosedOrientedManifold.sphere 2).reverse).carrier →
      (Fin s → ℝ) × (Fin 2 → ℝ)}
    (hp : IsSurface φ p (ClosedOrientedManifold.sphere 2).orientation e)
    (hq : IsSurface φ q
      (ClosedOrientedManifold.sphere 2 ⊗ (ClosedOrientedManifold.sphere 2).reverse).orientation f)
    (hsphere : Nonempty ((loopedTarget P hP).obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) ≅
      (hoCat.map (closedCellsMap 2 (n := 1) α)).obj (hoCat.mk (surfaceObj p hp.hasUnitFaces)))) :
    Nonempty ((loopedTarget P hP).obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) ≅
      (hoCat.map (closedCellsMap 2 (n := 1) α)).obj (hoCat.mk (surfaceObj q hq.hasUnitFaces))) := by
  obtain ⟨p', r', e', -, -, hp'⟩ :=
    exists_isSurface hφ (ClosedOrientedManifold.sphere 2).reverse.orientation
  have hrev := nonempty_loopedTarget_iso_of_preserves P hP α hφ hp hp' (sphereReflection 2)
    (preserves_sphereReflection 2) hsphere
  have h := nonempty_loopedTarget_iso_sum P hP α hφ hp hp' hq hsphere hrev
  exact h.map fun i => (loopedTarget P hP).mapIso (Bicategory.leftUnitor (𝟙 _)).symm ≪≫ i

end FusionFieldTheory.Normalisation
