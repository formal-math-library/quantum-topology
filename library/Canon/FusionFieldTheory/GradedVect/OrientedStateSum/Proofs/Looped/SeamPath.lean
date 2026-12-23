/-
Moving the cell of a bordism along a motion of its surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BordismCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.CellPath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamFamilyEdge
import Canon.Lemmas.FusionFieldTheory.Closed.SeamTransfer
import Canon.Lemmas.FusionFieldTheory.ClosedCells.LiftFaces

/-!
# Moving cells of bordisms along motions of surfaces

Let a bordism end at a framed surface and let the surface move, with its framings, to the framed
image under an orientation-preserving diffeomorphism. The motion is a path of objects of closed
cells, and the cell of the bordism followed by the morphism of this path is the cell of the
bordism composed with the diffeomorphism.

## Main results

* `FusionFieldTheory.loopedHom_comp_pathHom_familyLift`: a path of cells with a fixed source.
* `FusionFieldTheory.IsLowerCell.comp_pathHom_familyLift`: **the cell carried along the motion**.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat BordismB
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

section FamilyPath

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}

/-- An end of a family of closed cells on a path is the closed cell on the end. -/
theorem intervalVertex_comp_familyLift {K : Fin 1 → SimplexCategory}
    {σ : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex 2 K))} (hσ : HasUnitFaceFamily 2 F K σ)
    {i : Fin 2} {q : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 K))) _⦋0⦌}
    (hi : intervalVertex i ≫ σ = SSet.const q) (hq : closedCells.HasUnitFaces 2 F K q) :
    intervalVertex i ≫ familyLift 2 F K σ hσ = SSet.const (closedCells.ofCell 2 F K q hq) := by
  refine SSet.yonedaEquiv.injective ?_
  refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
  refine familyLift_app_vertex 2 F K σ hσ _ q ?_ hq
  rw [← SSet.yonedaEquiv_comp, hi, SSet.yonedaEquiv_const]

/-- **A path of cells with a fixed source.** The classes of the ends of a path of cells differ by
the morphism of the family of closed cells on the path of their targets. -/
theorem loopedHom_comp_pathHom_familyLift
    {q q' : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌}
    {σ : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))}
    (hσ : HasUnitFaceFamily 2 F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) σ)
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const q) (hσ₁ : intervalVertex 1 ≫ σ = SSet.const q')
    {p₀ : ((F.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}
    (hp₀ : closedCells.HasUnitFaces 2 F (zeroIndex 1) p₀)
    (hsrc : σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op = SSet.const p₀)
    {τ : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))}
    (hτ : HasUnitFaceFamily 2 F (zeroIndex 1) τ)
    (htgt : σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 1)).op = τ)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    (h' : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q')
    {x y y' : (closedCells 2 (n := 1) F).Obj}
    (hτ₀ : intervalVertex 0 ≫ familyLift 2 F (zeroIndex 1) τ hτ = SSet.const y)
    (hτ₁ : intervalVertex 1 ≫ familyLift 2 F (zeroIndex 1) τ hτ = SSet.const y')
    (hs : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero x)
    (ht : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero y)
    (hs' : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q' h') =
      (closedCells 2 (n := 1) F).objZero x)
    (ht' : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q' h') =
      (closedCells 2 (n := 1) F).objZero y') :
    loopedHom q h hs ht ≫ pathHom (familyLift 2 F (zeroIndex 1) τ hτ) hτ₀ hτ₁ =
      loopedHom q' h' hs' ht' := by
  subst htgt
  let Z := closedCells 2 (n := 1) F
  let γ : Δ[1] ⟶ Z.zeroSlice _⦋1⦌ := familyLift 2 F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) σ hσ
  have hγ₀ : intervalVertex 0 ≫ γ = SSet.const (loopedCell F ⦋1⦌ q h) :=
    intervalVertex_comp_familyLift hσ hσ₀ h
  have hγ₁ : intervalVertex 1 ≫ γ = SSet.const (loopedCell F ⦋1⦌ q' h') :=
    intervalVertex_comp_familyLift hσ hσ₁ h'
  have hsu : HasUnitFaceFamily 2 F (zeroIndex 1)
      (σ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op) := by
    rw [hsrc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _) p₀]
    exact ((hasUnitFaceFamily_const_iff 2 F _ _).2 hp₀).comp _
  -- the source of the path is constant
  have hc : γ ≫ Z.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const (Z.objZero (closedCells.ofCell 2 F (zeroIndex 1) p₀ hp₀)) := by
    refine (exists_loopedHom_comp_pathHom.endPath F γ 0).trans ?_
    have e : γ ≫ Z.map (endIndex 0).op =
        SSet.const (closedCells.ofCell 2 F (zeroIndex 1) p₀ hp₀) := by
      refine (familyLift_map hσ (endIndex 0) hsu).trans ?_
      refine (relFamilyLift_congr 2 _ _ hsrc (eq_whisker hsrc _) hsu
        (fun L φ i hi hφ => ?_)).trans (familyLift_const 2 F (zeroIndex 1) p₀ hp₀ ?_)
      all_goals
        rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _) p₀]
      · exact ((hasUnitFaceFamily_const_iff 2 F _ _).2 hp₀).comp _ L φ i hi hφ
      · exact ((hasUnitFaceFamily_const_iff 2 F _ _).2 hp₀).comp _
    exact (eq_whisker e _).trans (SSet.const_comp _ _)
  have hx : Z.objZero (closedCells.ofCell 2 F (zeroIndex 1) p₀ hp₀) = Z.objZero x := by
    refine Eq.trans ?_ hs
    have h0 := congrArg (intervalVertex 0 ≫ ·) hc
    rw [← Category.assoc, hγ₀, SSet.const_comp, SSet.comp_const] at h0
    have h1 := congrArg SSet.yonedaEquiv h0
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h1
    exact h1.symm
  have key := homOfEdge_comp_pathHom (X := Z) γ hγ₀ hγ₁ (SSet.const x) _
    (SSet.comp_const _ _) (SSet.comp_const _ _) hτ₀ hτ₁
    ((hc.trans (congrArg SSet.const hx)).trans (SSet.const_comp _ _).symm)
    ((exists_loopedHom_comp_pathHom.endPath F γ 1).trans
      (eq_whisker (familyLift_map hσ (endIndex 1) hτ) _)) hs ht hs' ht'
  refine key.trans ((congrArg (· ≫ loopedHom q' h' hs' ht') ?_).trans (Category.id_comp _))
  refine Eq.trans ?_ (homMk_degenerateArrow_self (x := x) (SSet.const (Z.objZero x))
    (SSet.comp_const _ _) (SSet.comp_const _ _))
  refine congrArg hoCat.homMk ?_
  have aux : ∀ (u : Δ[1] ⟶ Z.zeroSlice _⦋0⦌) (_ : u = SSet.const (Z.objZero x))
      (hu₀ : intervalVertex 0 ≫ u = SSet.const (Z.objZero x))
      (hu₁ : intervalVertex 1 ≫ u = SSet.const (Z.objZero x)),
      degenerateArrow (x := x) (SSet.const (Z.objZero x)) u (SSet.comp_const _ _)
        (SSet.comp_const _ _) hu₀ hu₁ =
      degenerateArrow (x := x) (SSet.const (Z.objZero x)) (SSet.const (Z.objZero x))
        (SSet.comp_const _ _) (SSet.comp_const _ _) (SSet.comp_const _ _)
        (SSet.comp_const _ _) := by
    rintro u rfl _ _
    rfl
  exact aux _ (SSet.const_comp _ _) _ _

end FamilyPath

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {L L' : ClosedOrientedManifold 2} {r r' R₂ : ℕ}
  {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)} {e' : L'.carrier → (Fin r' → ℝ) × (Fin 2 → ℝ)}
  {g : L.carrier → X} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  {g' : L'.carrier → X} {A' : ∀ y, ((Fin r' → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g' y)}

/-- **The cell of a bordism carried along a motion of its surface** is the cell of the bordism
composed with the diffeomorphism. -/
theorem IsLowerCell.comp_pathHom_familyLift
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e)
    (he' : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) ∞ e')
    {p p' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p)
    (hp' : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p')
    (hpI' : p'.1.1 = seamSurfaceIntervals)
    (hpG' : p'.1.2 0 = productGraph (l := 0) (fun _ => e') seamSurfaceIntervals
      (fun q => g' q.2.1) fun q => A' q.2.1)
    (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier)
    (hψ : L.orientation.Preserves L'.orientation ψ)
    (H : (Fin 1 → ℝ) → L.carrier → (Fin R₂ → ℝ) × (Fin 2 → ℝ))
    (hH : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) ∞
      (fun q : (Fin 1 → ℝ) × L.carrier => H q.1 q.2))
    (hHi : ∀ s, Function.Injective (H s))
    (hHd : ∀ s y, Function.Injective
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) y))
    (hH0 : ∀ s y, (H s y).2 = 0) (gt : (Fin 1 → ℝ) × L.carrier → X)
    (At : ∀ q, ((Fin R₂ → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (gt q)) (hgt : Continuous gt)
    (hAt : Continuous fun z : ((Fin 1 → ℝ) × L.carrier) × (((Fin R₂ → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (gt z.1) (At z.1 z.2))
    (hfr : ∀ s, IsFraming φ L.orientation (H s) (fun y => gt (s, y)) fun y => At (s, y))
    (h₀ : ∀ s : Fin 1 → ℝ, s 0 ≤ 1 / 3 → ∀ y,
      extendZeroProd R₂ 2 (H s y) = extendZeroProd r 2 (e y) ∧ ∀ u c,
      (⟨gt (s, y), At (s, y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) y u, c)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g y, A y (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e y u, c)⟩)
    (h₁ : ∀ s : Fin 1 → ℝ, 2 / 3 ≤ s 0 → ∀ y,
      extendZeroProd R₂ 2 (H s y) = extendZeroProd r' 2 (e' (ψ y)) ∧ ∀ u c,
      (⟨gt (s, y), At (s, y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R₂ → ℝ) × (Fin 2 → ℝ)) (H s) y u, c)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨g' (ψ y), A' (ψ y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r' → ℝ) × (Fin 2 → ℝ)) (e' ∘ ψ) y u, c)⟩)
    (σ : Δ[1] ⟶ ((oriented E).obj (1 : ℕ)).obj (op surfaceLevel))
    (hσ : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) σ)
    (hσI : ∀ i, (SSet.yonedaEquiv σ).1.1 i =
      (seamSurfaceIntervals i).spatial fun _ : Fin 2 => (0 : Fin 1))
    (hσG : (SSet.yonedaEquiv σ).1.2 0 = productGraph H
      (fun i => (seamSurfaceIntervals i).spatial fun _ : Fin 2 => (0 : Fin 1))
      (fun q => gt (q.1, q.2.1)) fun q => At (q.1, q.2.1))
    {f : ClosedOrientedManifold.empty 2 ⟶ L} {a} {a'}
    (ha : IsLowerCell (x := surfaceObj p hp) φ e g A f a)
    (ha' : IsLowerCell (x := surfaceObj p' hp') φ e' g' A'
      (f ≫ (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom) a')
    (hσ₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) σ hσ =
      SSet.const (surfaceObj p hp))
    (hσ₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) σ hσ =
      SSet.const (surfaceObj p' hp')) :
    a ≫ pathHom (familyLift 2 (oriented E) (zeroIndex 1) σ hσ) hσ₀ hσ₁ = a' := by
  obtain ⟨W, D, a₁, a₂, R, j, σD, t, h, hs, ht, rfl, hD, hr, hσD, ⟨htI, htG⟩, rfl⟩ := ha
  obtain ⟨W', D', b₁, b₂, R', j', σD', t', h', hs', ht', hW', hD', hr', hσD', ⟨htI', htG'⟩,
    rfl⟩ := ha'
  obtain ⟨Ψ, hΨ, hcol⟩ := exists_diffeomorph_of_comp_ofDiffeo hψ hW'.symm
  have hband := hσD.2.2.2.2.1
  have hband' := hσD'.2.2.2.2.1
  have hne : Nonempty D.carrier → Nonempty D'.carrier := fun ⟨x⟩ => by
    have hx : x ∈ range a₁ ∪ range a₂ := hD.range_union.ge (mem_univ x)
    rcases hx with ⟨w, -⟩ | ⟨w, -⟩
    · exact ⟨b₁ (Ψ w)⟩
    · exact ⟨b₁ (Ψ w)⟩
  obtain ⟨T, hT, hTi, hTs, hTβ, -, hTlow⟩ := exists_seamTransfer (f := fun x => (j x).2 2)
    (f' := fun x => (j' x).2 2) hD hD' hne hψ Ψ hΨ hcol hr hband.1 hband.2.1 hr' hband'.1
    hband'.2.1
  obtain ⟨R₁, j₁, σ₁, hσ₁', hup, hlow, hfaces⟩ := exists_seamSimplex_extension hφ hσD hσD'
    hD.isLocalDiffeomorph_bicollar he' ψ hT hTi hTs hTβ hTlow
  obtain ⟨t₁, k₁, ht₁I, ht₁G, hv₁⟩ := exists_seamVertex_edges hσ₁'.2.2.1.1 hσ₁'.2.2.1.2
    hσ₁'.2.1 hp' hpI' (((inter_middle_eq hfaces).trans hσD'.2.2.2.2.2).trans hpG'.symm)
  obtain ⟨hs₁, ht₁⟩ := exists_seamEdge k₁ hv₁ 2
  obtain ⟨γ, hγI, hγ₀, hγ₁, hγpt, hγmid⟩ := exists_seamFamilyEdge (oS := L.orientation)
    hφ hD.isLocalDiffeomorph_bicollar hD.injective_bicollar (exists_positive_basis_bicollar hD)
    he (he'.comp ψ.contMDiff) hσD hσ₁' hup hlow hH hHi hHd hH0 hgt hAt hfr h₀ h₁
    t t₁ htI htG ht₁I ht₁G
  let γ₂ : Δ[1] ⟶ ((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌)) :=
    SSet.yonedaEquiv.symm γ
  have hv : ∀ (i : Fin 2) (u : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌),
      γ.spatial (fun _ : Fin (0 + 1) => i) = u → intervalVertex i ≫ γ₂ = SSet.const u := by
    intro i u hu
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, ← hu]
    rfl
  let σ₂ : Δ[1] ⟶ ((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌)) :=
    γ₂ ≫ ((oriented E).obj (1 : ℕ)).map (loopedMap (SimplexCategory.δ (2 : Fin 3))).op
  have hσ₂v : ∀ (i : Fin 2) (u : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋2⦌))) _⦋0⦌),
      γ.spatial (fun _ : Fin (0 + 1) => i) = u →
        intervalVertex i ≫ σ₂ = SSet.const (seamFace (SimplexCategory.δ (2 : Fin 3)) u) :=
    fun i u hu => ((Category.assoc _ _ _).symm.trans
      (eq_whisker (hv i u hu) _)).trans (SSet.const_comp _ _)
  have hσ₂u : HasUnitFaceFamily 2 (oriented E) ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) σ₂ :=
    fun K ξ i hi hξ => by
    refine SSet.yonedaEquiv.injective ?_
    simp only [σ₂, SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    refine map_eq_map_unit_of_avoids (k := 2) (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      ?_ K ξ i hi hξ
    rintro y ⟨z, ⟨hz, -⟩, rfl⟩ i hi c
    obtain ⟨h0, h1, -⟩ := hγpt _ ⟨z, hz, rfl⟩
    change z.1.1.2.1 i ≤ ((γ.1.1 i).reindex _).a c _ ∨ ((γ.1.1 i).reindex _).b c _ ≤ z.1.1.2.1 i
    rw [hγI]
    fin_cases i
    · fin_cases c
      · exact Or.inr (show (-1 : ℝ) ≤ z.1.1.2.1 0 by rw [h0]; norm_num)
      · exact Or.inl (show z.1.1.2.1 0 ≤ (1 : ℝ) by rw [h0]; norm_num)
    · fin_cases c
      · exact Or.inr (show (-1 : ℝ) ≤ z.1.1.2.1 1 by rw [h1]; norm_num)
      · exact Or.inl (show z.1.1.2.1 1 ≤ (1 : ℝ) by rw [h1]; norm_num)
    · exact absurd hi (by simp)
  -- the ends of the edge
  let δ₂ := SimplexCategory.δ (2 : Fin 3)
  have hend : ∀ i : Fin 2, SSet.yonedaEquiv
      (σ₂ ≫ ((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex i)).op) =
      (((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex i) ≫ loopedMap δ₂).op).app
        (op ⦋1⦌) γ := fun i => by
    rw [op_comp, Functor.map_comp]
    simp only [σ₂, SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    rfl
  have hsrc : σ₂ ≫ ((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op =
      SSet.const ((((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 0)).op).app (op ⦋0⦌)
        (seamFace δ₂ t)) := by
    refine SSet.yonedaEquiv.injective ((hend 0).trans ?_)
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun b => ?_))
    · change (γ.1.1 i).reindex _ =
        (((t.1.1 i).reindex _).reindex _).spatial fun _ : Fin (1 + 1) => (0 : Fin (0 + 1))
      rw [hγI, htI]
      rfl
    · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Eq.trans (eq_empty_iff_forall_notMem.2 fun z hz => ?_) (Eq.symm ?_)
      · have h2 := abs_lt.1 (hγpt _ ⟨z, hz.1, rfl⟩).2.2
        have hb : z.1.1.2.1 2 < -4 := by
          have := (hz.2 2).2
          rw [hγI] at this
          exact this
        linarith [h2.1]
      · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
        have hb : z.1.1.2.1 2 < -4 := (hz.2 2).2.trans_eq
          (congrArg (fun J : ∀ i, IntSimplex (seamSteps i) 0 => (J 2).b
            ((loopedMap δ₂ 2).toOrderHom ((loopIndexMap 2 (endIndex 0) 2).toOrderHom (Fin.last _)))
              (GraphInf.map (fun _ : Fin (1 + 1) => (0 : Fin (0 + 1))) z).1.1.2.2) htI)
        have hlt : |z.1.1.2.1 2| < 4 := by
          obtain ⟨m, -, hm⟩ := exists_of_mem_graphInf (hσD.2.2.1.2.trans image_univ.symm)
            (htG.le hz.1.1)
          exact (congrArg (fun y : TotalInf 3 0 => |y.2.1 2|) hm).trans_lt (hσD.2.1 m).2.2
        linarith [(abs_lt.1 hlt).1]
  have htgt : σ₂ ≫ ((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 1)).op = σ := by
    refine SSet.yonedaEquiv.injective ((hend 1).trans ?_)
    have hI : (fun i => (γ.1.1 i).reindex (seamMiddle i)) = (SSet.yonedaEquiv σ).1.1 :=
      funext fun i => by
        rw [hσI, hγI]
        fin_cases i <;> rfl
    refine Subtype.ext (Prod.ext ?_ (funext fun b => ?_))
    · refine Eq.trans (funext fun i => ?_) hI
      fin_cases i <;> rfl
    · obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Eq.trans ?_ (hγmid.trans hσG.symm)
      change γ.1.2 0 ∩ {z | z.1.1.2 ∈ boxFamily _} = γ.1.2 0 ∩ {z | z.1.1.2 ∈ boxFamily _}
      refine congrArg (fun I => γ.1.2 0 ∩ {z | z.1.1.2 ∈ boxFamily I}) (funext fun i => ?_)
      fin_cases i <;> rfl
  have key := loopedHom_comp_pathHom_familyLift hσ₂u (hσ₂v 0 t hγ₀) (hσ₂v 1 t₁ hγ₁)
    (h.map_loopIndexMap (endIndex 0)) hsrc hσ htgt h (k₁.map_loopIndexMap _) hσ₀ hσ₁ hs ht
    hs₁ ht₁
  refine key.trans ?_
  have hq : seamFace δ₂ t₁ = seamFace δ₂ t' :=
    seamFace_two_eq ht₁I htI' (by rw [ht₁G, htG']; exact hfaces)
  have hcongr : ∀ (q₁ : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋0⦌)
      (h₁ : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q₁) (hs₂) (ht₂), q₁ = seamFace δ₂ t' →
      loopedHom (x := unitObject (oriented E) (seamUnit E 0)) (y := surfaceObj p' hp')
        q₁ h₁ hs₂ ht₂ = loopedHom (seamFace δ₂ t') h' hs' ht' := by
    rintro _ _ _ _ rfl
    rfl
  exact hcongr _ _ _ _ hq

end FusionFieldTheory
