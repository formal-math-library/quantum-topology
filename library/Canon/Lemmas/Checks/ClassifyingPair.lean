/-
The vector bundle that a classifying pair carries is the one associated to the universal bundle.
-/
import Canon.Topology.ClassifyingReduction

/-!
# Classifying pairs and the associated vector bundle

For a homomorphism `χ : G → O(n)` the source takes a weakly contractible space `EG` on which `G`
acts freely, with `BG = EG / G`, and the vector bundle `(ℝⁿ × EG) / G` over `BG`.  A vector bundle
`E` over `BG` is that bundle when a continuous map `ℝⁿ × EG → E` over `BG`, isometric on each
`ℝⁿ × {p}`, has the same value at `(χ(g) c, g p)` as at `(c, p)`.  Such maps are exactly the maps to
the frames of `E` that `Bundle.IsClassifyingReduction` asks for.

## Main results

* `Checks.ClassifyingPair.exists_iff`: a bundle has a classifying map to its frames exactly when it
  is the bundle of the source.
-/

open Bundle

namespace Checks.ClassifyingPair

variable {X : Type*} {n : ℕ} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- A frame over `x` gives a linear isometry from `ℝⁿ` onto the fibre over `x`. -/
theorem exists_isometry (w : OrthonormalFrameB n E) {x : X} (hx : w.proj = x) :
    ∃ f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E x, ∀ c : EuclideanSpace ℝ (Fin n),
      (⟨w.proj, ∑ i, c i • w.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨x, f c⟩ := by
  subst hx
  exact ⟨w.basis.repr.symm, fun c => congrArg _ (w.basis.sum_repr_symm c)⟩

/-- Two frames over one point are equal when their vectors are equal in the total space. -/
theorem ext_frame {w w' : OrthonormalFrameB n E} (hx : w.proj = w'.proj)
    (h : ∀ j, (⟨w.proj, w.basis j⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
      ⟨w'.proj, w'.basis j⟩) : w = w' := by
  obtain ⟨x, b⟩ := w
  obtain ⟨y, b'⟩ := w'
  obtain rfl : x = y := hx
  exact congrArg (TotalSpace.mk x) (DFunLike.ext _ _ fun j => eq_of_heq (TotalSpace.mk.inj (h j)).2)

variable {G P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- For a weakly contractible principal bundle `P` over `X`, a Riemannian vector bundle `E` over
`X` forms a classifying pair with `X` exactly when it is the bundle `(ℝⁿ × P) / G`: there is a
continuous map from `ℝⁿ × P` to `E` over `X` that is a linear isometry onto the fibre for each
point of `P` and is constant on the orbits of `G`, which acts on `ℝⁿ` through `χ`. -/
theorem exists_iff (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) {pr : P → X}
    (h : IsPrincipalBundle G pr) (hP : Nonempty P)
    (hπ : ∀ (k : ℕ) (p : P), Subsingleton (HomotopyGroup.Pi k P p)) :
    (∃ φ : P → (orthonormalFrameBundle n E).TotalSpace, IsClassifyingReduction χ pr φ) ↔
      ∃ q : EuclideanSpace ℝ (Fin n) × P → TotalSpace (EuclideanSpace ℝ (Fin n)) E,
        Continuous q ∧
        (∀ p, ∃ f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E (pr p), ∀ c, q (c, p) = ⟨pr p, f c⟩) ∧
        ∀ (g : G) (c : EuclideanSpace ℝ (Fin n)) (p : P),
          q (WithLp.toLp 2 ((χ g : Matrix (Fin n) (Fin n) ℝ).mulVec c), g • p) = q (c, p) := by
  constructor
  · rintro ⟨φ, -, -, hφ, hpr, hg⟩
    have hφ' : Continuous (fun p => (φ p : OrthonormalFrameB n E)) := hφ
    refine ⟨fun a => ⟨(φ a.2).proj, ∑ i, a.1 i • (φ a.2).basis i⟩, ?_, fun p =>
      exists_isometry (φ p) (hpr p), fun g c p => ?_⟩
    · exact continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
        (Finset.univ : Finset (Fin n)) (f := fun a : EuclideanSpace ℝ (Fin n) × P => (φ a.2).proj)
        (OrthonormalFrameB.continuous_proj.comp (hφ'.comp continuous_snd))
        (c := fun i a => a.1 i) (v := fun i a => (φ a.2).basis i)
        (fun i _ => (EuclideanSpace.proj i).continuous.comp continuous_fst)
        (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp (hφ'.comp continuous_snd))
    · change (⟨(φ (g • p)).proj, ∑ i, (χ g : Matrix (Fin n) (Fin n) ℝ).mulVec c i •
        (φ (g • p)).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = _
      rw [hg]
      exact congrArg (TotalSpace.mk (φ p).proj) (sum_mulVec_smul_rotateBasis _ (φ p).basis c)
  · rintro ⟨q, hq, hf, hg⟩
    choose f hf using hf
    have hb (p : P) (j : Fin n) : (OrthonormalBasis.ofRepr (f p).symm) j =
        f p (EuclideanSpace.single j 1) := congrFun (OrthonormalBasis.coe_ofRepr (f p).symm) j
    refine ⟨fun p => OrthonormalFrameB.mk (pr p) (OrthonormalBasis.ofRepr (f p).symm), h, ⟨hP, hπ⟩,
      OrthonormalFrameB.isInducing_toProd.continuous_iff.2 (h.continuous.prodMk
        (continuous_pi fun j => ?_)), fun _ => rfl,
      fun g p => ext_frame (h.map_smul g p) fun j => ?_⟩
    · exact (hq.comp (Continuous.prodMk_right (EuclideanSpace.single j (1 : ℝ)))).congr
        fun p => (hf p _).trans (congrArg (TotalSpace.mk (pr p)) (hb p j).symm)
    · have hc : (WithLp.toLp 2 ((χ g : Matrix (Fin n) (Fin n) ℝ).mulVec
          ((χ g : Matrix (Fin n) (Fin n) ℝ) j)) : EuclideanSpace ℝ (Fin n)) =
          EuclideanSpace.single j 1 := by
        ext k
        have h1 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (χ g).2) k) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using h1
      have h2 := hg g (WithLp.toLp 2 ((χ g : Matrix (Fin n) (Fin n) ℝ) j)) p
      change (⟨pr (g • p), (OrthonormalBasis.ofRepr (f (g • p)).symm) j⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨pr p, rotateBasis (χ g) (OrthonormalBasis.ofRepr (f p).symm) j⟩
      rw [hb, ← hf, ← hc]
      refine h2.trans ((hf p _).trans (congrArg (TotalSpace.mk (pr p)) ?_))
      rw [rotateBasis_apply]
      exact ((OrthonormalBasis.ofRepr (f p).symm).sum_repr_symm _).symm

end Checks.ClassifyingPair
