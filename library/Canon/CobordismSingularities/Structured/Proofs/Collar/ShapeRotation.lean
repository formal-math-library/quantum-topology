import Canon.CobordismSingularities.Structured.FreeBoundaryAction
import Canon.CobordismSingularities.Structured.Proofs.Collar.PointMatrix

/-!
# Rotating the framings of all strata of a bordism with singularities

Continuous homomorphisms from `O(d)` to the orthogonal groups of the ranks of the strata rotate
all framings of a bordism of a shape at once.  When they carry products with cones to products
with cones the rotated strata are a bordism again, and the bordisms of the shape carry an action
of the simplicial group of `O(d)`.  For `g ↦ diag(g, 1)` on every stratum this asks that the
links see only the vectors after the first `d` ones; it holds when all links are empty.

## Main definitions

* `CobordismSingularities.Collar.strataBlock h`: `g ↦ diag(g, 1)` in the rank of every stratum.
* `CobordismSingularities.Collar.IsRotationStableGraphs X M`: cones are carried to cones.
* `CobordismSingularities.Collar.shapeMod X hX`: the bordisms with the action.

## Main results

* `CobordismSingularities.Collar.isRotationStableGraphs_of_link_eq_empty`: empty links.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Collar

variable {n k d l l' m m' : ℕ}

/-- `g ↦ diag(g, 1)` in the ranks of the strata of length `k`. -/
def strataBlock (h : ∀ j : Fin (k + 1), d ≤ n - (j : ℕ)) (j : Fin (k + 1)) :
    Matrix.orthogonalGroup (Fin d) ℝ →ₜ* Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ :=
  blockMatrix (h j)

variable (X : SingularityShape n k)
  (M : ∀ j : Fin (k + 1),
    Matrix.orthogonalGroup (Fin d) ℝ →ₜ* Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ)

/-- Rotated, the product of a stratum with the cones on the links lies in the product of the
rotated stratum with them. -/
def IsRotationStableGraphs : Prop :=
  ∀ {l : ℕ} (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (G : Set (X.Graph i.succ l))
    (z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l), z ∈ X.coneGraph i j G →
      rotateStratumGraph (fun s => M (j.castLE (Nat.succ_le_succ i.isLt.le)) (γ s)) z ∈
        X.coneGraph i j (rotateStratumGraph (fun s => M i.succ (γ s)) '' G)

variable {X M}

/-- Without links every rotation keeps the products with cones. -/
theorem isRotationStableGraphs_of_link_eq_empty
    (h : ∀ i x j, X.link i x j = ∅) : IsRotationStableGraphs X M := by
  rintro l γ i j G z ⟨zS, -, zE, hE, -⟩
  rw [h] at hE
  exact absurd hE (Set.notMem_empty zE)

variable (M) in
/-- The strata with all framings rotated. -/
def rotateShapeStrata (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)) :
    ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l) :=
  fun j β => rotateStratumGraph (fun s => M j (γ s)) '' G j β

/-- Rotations by inverse families cancel. -/
theorem rotateStratumGraph_cancel (δ δ' : ExtSimplex l → Matrix.orthogonalGroup (Fin d) ℝ)
    (h : ∀ s, δ s * δ' s = 1) (j : Fin (k + 1)) (z : X.Graph j l) :
    rotateStratumGraph (fun s => M j (δ s)) (rotateStratumGraph (fun s => M j (δ' s)) z) = z := by
  rw [← rotateStratumGraph_mul]
  simp only [← map_mul, h, map_one]
  exact rotateStratumGraph_one z

variable (hX : IsRotationStableGraphs X M) {K K' : Fin n → ℕ}

include hX in
/-- The rotated strata of a bordism form a bordism. -/
theorem isTuple_rotateShapeStrata (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (p : X.Tuple m K l) : X.IsTuple p.1.1 (rotateShapeStrata M γ p.1.2) := by
  refine ⟨fun j => (p.2.1 j).rotate ((M j).toContinuousMap.comp γ), ⟨?_, fun i j β => ?_⟩,
    p.2.links, p.2.length_le⟩
  · rintro j β _ ⟨z, hz, rfl⟩
    exact p.2.2.1 j β z hz
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2 i j β
  refine ⟨ε, hc, hpos, fun z hz => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact hX γ i j _ w ((hε w hz).1 hw)
  · let γ' : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) :=
      ⟨fun s => (γ s)⁻¹, γ.continuous.inv⟩
    have he : rotateStratumGraph (fun s => M i.succ (γ' s)) ''
        rotateShapeStrata M γ p.1.2 i.succ β = p.1.2 i.succ β :=
      (Set.image_image _ _ _).trans ((Set.image_congr fun w _ =>
        rotateStratumGraph_cancel γ' γ (fun s => inv_mul_cancel (γ s)) i.succ w).trans
          (Set.image_id' _))
    exact ⟨_, (hε (rotateStratumGraph _ z) hz).2 (he ▸ hX γ' i j _ z h),
      rotateStratumGraph_cancel γ γ' (fun s => mul_inv_cancel (γ s)) _ z⟩

/-- A bordism of the shape with all framings rotated. -/
def rotateShapeTuple (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (p : X.Tuple m K l) : X.Tuple m K l :=
  ⟨(p.1.1, rotateShapeStrata M γ p.1.2), isTuple_rotateShapeStrata hX γ p⟩

/-- Rotating commutes with restriction along maps of extended simplices. -/
theorem rotateShapeTuple_spatial (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (f : Fin (l' + 1) →o Fin (l + 1)) (p : X.Tuple m K l) :
    rotateShapeTuple hX (γ.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩)
        (SingularityShape.Tuple.spatial f p) =
      SingularityShape.Tuple.spatial f (rotateShapeTuple hX γ p) :=
  Subtype.ext (Prod.ext rfl (funext fun j => funext fun β =>
    image_rotateStratumGraph_preimage f (fun s => M j (γ s)) (p.1.2 j β)))

/-- The constant family at the unit matrix changes nothing. -/
theorem rotateShapeTuple_one (p : X.Tuple m K l) :
    rotateShapeTuple hX (ContinuousMap.const (ExtSimplex l) 1) p = p := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  refine (Set.image_congr fun z _ => ?_).trans (Set.image_id' _)
  show rotateStratumGraph (fun _ => M j 1) z = z
  rw [map_one]
  exact rotateStratumGraph_one z

/-- A pointwise product rotates twice. -/
theorem rotateShapeTuple_mul (γ γ' : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (p : X.Tuple m K l) :
    rotateShapeTuple hX (extSing.mulSimplex (n := op (SimplexCategory.mk l)) _ γ γ') p =
      rotateShapeTuple hX γ (rotateShapeTuple hX γ' p) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  refine Eq.trans (Set.image_congr fun z _ => ?_) (Set.image_image _ _ _).symm
  refine Eq.trans ?_ (rotateStratumGraph_mul _ _ z)
  exact congrArg (fun δ => rotateStratumGraph δ z) (funext fun s => map_mul (M j) _ _)

/-- Rotating commutes with the simplicial structure maps. -/
theorem rotateShapeTuple_reindex (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (g : ∀ i : Fin n, Fin (K' i + 1) →o Fin (K i + 1)) (p : X.Tuple m K l) :
    SingularityShape.Tuple.reindex g (rotateShapeTuple hX γ p) =
      rotateShapeTuple hX γ (SingularityShape.Tuple.reindex g p) :=
  Subtype.ext (Prod.ext rfl (funext fun j => funext fun β =>
    (Set.image_inter_preimage (rotateStratumGraph fun s => M j (γ s)) (p.1.2 j β)
      {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i)}).symm))

/-- Rotating commutes with the action of pointed maps. -/
theorem rotateShapeTuple_gamma (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ))
    (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) :
    SingularityShape.Tuple.gamma f (rotateShapeTuple hX γ p) =
      rotateShapeTuple hX γ (SingularityShape.Tuple.gamma f p) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => funext fun _ => (Set.image_iUnion₂ _ _).symm))

variable (X) in
/-- The bordisms of the shape with the action of the simplicial group of `O(d)` rotating all
framings. -/
def shapeMod : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤
    Mod SSet.{0} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin d) ℝ)) where
  obj m :=
    { obj := fun K =>
        { X := (X.bord.obj m).obj K
          mod :=
            { smul :=
                { app := fun L => ↾fun p => rotateShapeTuple hX p.1 p.2
                  naturality := fun L L' θ => by
                    ext p
                    exact rotateShapeTuple_spatial hX p.1 θ.unop.toOrderHom p.2 }
              one_smul := by
                ext L p
                exact rotateShapeTuple_one hX p.2
              mul_smul := by
                ext L p
                exact rotateShapeTuple_mul hX p.1.1 p.1.2 p.2 } }
      map := fun g => Mod.Hom.mk' ((X.bord.obj m).map g) (by
        ext L p
        exact rotateShapeTuple_reindex hX p.1 (fun i => (g.unop i).toOrderHom) p.2)
      map_id := fun K => Mod.hom_ext _ _ ((X.bord.obj m).map_id K)
      map_comp := fun g h => Mod.hom_ext _ _ ((X.bord.obj m).map_comp g h) }
  map f :=
    { app := fun K => Mod.Hom.mk' ((X.bord.map f).app K) (by
        ext L p
        exact rotateShapeTuple_gamma hX p.1 f.hom.toFun p.2)
      naturality := fun K K' g => Mod.hom_ext _ _ ((X.bord.map f).naturality g) }
  map_id m := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) (X.bord.map_id m)
  map_comp f g := by
    ext K : 3
    exact congrArg (fun φ => φ.app K) (X.bord.map_comp f g)

end CobordismSingularities.Collar
