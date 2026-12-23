import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscTransport

/-!
# Continuous families of framed discs

A family of framed embeddings of the unit disc into a framed submanifold, smooth at each
parameter and continuous, with its derivative, in point and parameter. These are the families
which a topology of uniform convergence of first derivatives allows.

## Main definitions

* `Canon.ContinuousDisc M P`: a continuous family of framed discs in `M` over `P`;
* `Canon.ContinuousDisc.IsSmooth`: the family is smooth along the fibres.

## Main results

* `Canon.FramedSubmanifold.exists_coefficients`: coordinates of tangent vectors in the framing
  depend continuously on them;
* `Canon.ContinuousDisc.continuousOn_fibreDeriv`: the derivative is continuous.
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology unitInterval

namespace Canon

namespace Bordism.IsSmoothAlongFibres

universe u

variable {E F : Type u} {P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace P]

/-- Two maps smooth along fibres which agree on the slices over the seam of two functions of the
parameter glue to a map smooth along fibres. -/
theorem ite_le {a b : P → ℝ} (ha : Continuous a) (hb : Continuous b) {W : Set E} (hW : IsOpen W)
    {f g : E × P → F} (hf : IsSmoothAlongFibres f (W ×ˢ univ))
    (hg : IsSmoothAlongFibres g (W ×ˢ univ))
    (hfg : ∀ s, a s = b s → ∀ e ∈ W, f (e, s) = g (e, s)) :
    IsSmoothAlongFibres (fun q ↦ if a q.2 ≤ b q.2 then f q else g q) (W ×ˢ univ) := by
  let C : Bool → Set P := fun j ↦ cond j {s | a s ≤ b s} {s | b s ≤ a s}
  have hC : ∀ j, IsClosed (C j) := by
    rintro (_ | _)
    exacts [isClosed_le hb ha, isClosed_le ha hb]
  refine .of_closedCover hW hC
    (fun s _ ↦ (le_total (a s) (b s)).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩)
    (g := fun j q ↦ (cond j f g) (q.1, q.2.1)) (fun j ↦ ?_) fun j t _ e he ↦ ?_
  · cases j
    · exact (hg.pullback (g := fun t : C false ↦ t.1) continuous_subtype_val).mono
        fun q hq ↦ ⟨hq.1, mem_univ _⟩
    · exact (hf.pullback (g := fun t : C true ↦ t.1) continuous_subtype_val).mono
        fun q hq ↦ ⟨hq.1, mem_univ _⟩
  · cases j
    · show (if a t.1 ≤ b t.1 then f (e, t.1) else g (e, t.1)) = g (e, t.1)
      split_ifs with h
      exacts [hfg _ (le_antisymm h t.2) e he, rfl]
    · exact if_pos t.2

end Bordism.IsSmoothAlongFibres

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Coordinates of tangent vectors in the framing are continuous in the vectors. -/
theorem FramedSubmanifold.exists_coefficients (M : FramedSubmanifold n E) {X : Type*}
    [TopologicalSpace X] (p : C(X, M.carrier)) (v : C(X, Fin n → E))
    (hv : ∀ x a, v x a ∈ Submodule.span ℝ (range (M.vec (p x)))) :
    ∃ C : C(X, Matrix (Fin n) (Fin n) ℝ), ∀ x a, v x a = ∑ b, C x b a • M.vec (p x) b := by
  let J : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) × (Fin n → ℝ) :=
    (Module.finBasis ℝ E).equivFunL.toContinuousLinearMap.prod 0
  have hJ : Function.Injective J := fun x y h ↦
    (Module.finBasis ℝ E).equivFunL.injective (congrArg Prod.fst h)
  have hli : ∀ x, LinearIndependent ℝ fun b ↦ J (M.vec (p x) b) := fun x ↦
    (M.linearIndependent (p x)).map' J.toLinearMap (LinearMap.ker_eq_bot.2 hJ)
  refine ⟨⟨fun x ↦ Bordism.coefficientMatrix (fun b ↦ J (M.vec (p x) b)) fun a ↦ J (v x a),
    Bordism.continuous_coefficientMatrix
      (continuous_pi fun b ↦ J.continuous.comp
        ((continuous_apply b).comp (M.continuous_vec.comp p.continuous)))
      (continuous_pi fun a ↦ J.continuous.comp ((continuous_apply a).comp v.continuous)) hli⟩,
    fun x a ↦ ?_⟩
  choose c hc using fun a ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hv x a)
  have hC : Bordism.coefficientMatrix (fun b ↦ J (M.vec (p x) b)) (fun a ↦ J (v x a)) =
      Matrix.of fun b a ↦ c a b := Bordism.coefficientMatrix_eq (hli x) fun a ↦ by
    simp only [← hc a, map_sum, map_smul, Matrix.of_apply]
  show v x a = ∑ b, Bordism.coefficientMatrix (fun b ↦ J (M.vec (p x) b))
    (fun a ↦ J (v x a)) b a • M.vec (p x) b
  simp only [hC, Matrix.of_apply]
  exact (hc a).symm

/-- Coordinates in the framing are unique. -/
theorem FramedSubmanifold.eq_of_sum_smul_vec (M : FramedSubmanifold n E) (p : M.carrier)
    {C C' : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ a, ∑ b, C b a • M.vec p b = ∑ b, C' b a • M.vec p b) : C = C' := by
  ext b a
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (M.linearIndependent p)
    (fun b ↦ C b a - C' b a) ?_ b)
  simp only [sub_smul, Finset.sum_sub_distrib, h a, sub_self]

/-- A continuous family of framed discs in `M`: smooth maps of the disc, injective and continuous
in point and parameter, and a continuous homotopy from the standard framing to the pulled back
one, given by matrices as for `Canon.FramedEmbeddingFamily`. -/
@[ext]
structure ContinuousDisc (M : FramedSubmanifold n E) (P : Type) [TopologicalSpace P] where
  /-- The family of maps. -/
  toFun : C(Disc n × P, M.carrier)
  /-- The homotopy of framings. -/
  homotopy : C((Disc n × P) × I, Matrix (Fin n) (Fin n) ℝ)
  smooth : ∀ s, ContDiffOn ℝ ∞
    (fun z ↦ discExtend (fun x s ↦ (toFun (x, s) : E)) (z, s)) (ball 0 1)
  injective : ∀ s, Function.Injective fun x ↦ toFun (x, s)
  det_ne_zero : ∀ q, (homotopy q).det ≠ 0
  homotopy_zero : ∀ p, homotopy (p, 0) = 1
  homotopy_one : ∀ (x : Disc n) s a,
    Bordism.fibreDeriv (discExtend fun x s ↦ (toFun (x, s) : E)) (x.1, s)
        (EuclideanSpace.single a 1) =
      ∑ b, homotopy ((x, s), 1) b a • M.vec (toFun (x, s)) b

namespace ContinuousDisc

variable {M : FramedSubmanifold n E} {P P' P'' : Type} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace P''] (F : ContinuousDisc M P)

/-- The maps of a family, extended by zero to the whole space. -/
def extend (q : EuclideanSpace ℝ (Fin n) × P) : E :=
  discExtend (fun x s ↦ (F.toFun (x, s) : E)) q

theorem extend_coe (x : Disc n) (s : P) : F.extend (x.1, s) = F.toFun (x, s) :=
  discExtend_coe _ x s

/-- The family is smooth along fibres, with all derivatives continuous. -/
def IsSmooth : Prop :=
  Bordism.IsSmoothAlongFibres F.extend (ball 0 1 ×ˢ univ)

/-- The family pulled back along a map of parameters. -/
def comap (u : C(P', P)) : ContinuousDisc M P' where
  toFun := F.toFun.comp ⟨fun q ↦ (q.1, u q.2), by fun_prop⟩
  homotopy := F.homotopy.comp ⟨fun q ↦ ((q.1.1, u q.1.2), q.2), by fun_prop⟩
  smooth s := F.smooth (u s)
  injective s := F.injective (u s)
  det_ne_zero q := F.det_ne_zero _
  homotopy_zero _ := F.homotopy_zero _
  homotopy_one x s a := F.homotopy_one x (u s) a

theorem comap_comap (u : C(P', P)) (v : C(P'', P')) :
    (F.comap u).comap v = F.comap (u.comp v) :=
  rfl

variable {F} in
theorem IsSmooth.comap (h : F.IsSmooth) (u : C(P', P)) : (F.comap u).IsSmooth :=
  (h.pullback u.continuous).mono fun _ hq ↦ ⟨hq.1, mem_univ _⟩

theorem continuousOn_extend : ContinuousOn F.extend (ball 0 1 ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp (F.toFun.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun q ↦ q.2.1) |>.prodMk
      (continuous_snd.comp continuous_subtype_val)))).congr fun q ↦ ?_
  exact (F.extend_coe ⟨q.1.1, q.2.1⟩ q.1.2).symm

theorem contDiffAt_extend {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1) (s : P) :
    ContDiffAt ℝ ∞ (fun z ↦ F.extend (z, s)) z :=
  (F.smooth s).contDiffAt (isOpen_ball.mem_nhds hz)

theorem hasFDerivAt_extend {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 1) (s : P) :
    HasFDerivAt (fun z ↦ F.extend (z, s)) (Bordism.fibreDeriv F.extend (z, s)) z :=
  ((F.contDiffAt_extend hz s).differentiableAt (by simp)).hasFDerivAt

/-- The derivative at a vector of the standard basis. -/
theorem fibreDeriv_single (x : Disc n) (s : P) (a : Fin n) :
    Bordism.fibreDeriv F.extend (x.1, s) (EuclideanSpace.single a 1) =
      ∑ b, F.homotopy ((x, s), 1) b a • M.vec (F.toFun (x, s)) b :=
  F.homotopy_one x s a

/-- The derivatives of a continuous family are continuous in point and parameter. -/
theorem continuousOn_fibreDeriv :
    ContinuousOn (Bordism.fibreDeriv F.extend) (ball 0 1 ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_clm_apply.2 fun v ↦ ?_
  let π : ↥(ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ (univ : Set P)) → Disc n × P :=
    fun q ↦ (⟨q.1.1, q.2.1⟩, q.1.2)
  have hπ : Continuous π :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  refine (?_ : Continuous fun q ↦
    ∑ a, v a • ∑ b, F.homotopy (π q, 1) b a • M.vec (F.toFun (π q)) b).congr fun q ↦ ?_
  · refine continuous_finsetSum _ fun a _ ↦ (continuous_finsetSum _ fun b _ ↦ ?_).const_smul _
    exact (((F.homotopy.continuous.comp (hπ.prodMk continuous_const)).matrix_elem b a)).smul
      ((continuous_apply b).comp (M.continuous_vec.comp (F.toFun.continuous.comp hπ)))
  · have hv : v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
    show _ = Bordism.fibreDeriv F.extend q.1 v
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg _ (F.fibreDeriv_single _ _ a).symm

end ContinuousDisc

end Canon
