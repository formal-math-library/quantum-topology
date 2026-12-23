/-
Tests for generalized homotopy quantum field theories and for discs with two holes.
-/
import Canon.AlgebraicTopology.HQFT.Basic.Sanity
import Canon.AlgebraicTopology.HQFT.Loop.PantsGeneralized
import Canon.Lemmas.ComplementaryLemmas.HQFT.PantsType
import Canon.Lemmas.FundamentalGroup.PointPush

/-!
# Tests for generalized homotopy quantum field theories

* Every homotopy quantum field theory in dimension `1 + 1` is a generalized one, once its
  homomorphisms are restricted to surfaces of genus `0`: `ComplementaryLemmas.GeneralizedTheory.ofHQFT`.
* The order and the grouping of the pieces of a disjoint union do not matter: an X-homeomorphism
  that exchanges two equal pieces acts as the exchange of two tensor factors, also beside a third
  piece.

# Tests for discs with two holes

* For all classes `α` and `β` there is a disc with two holes for the product of `L_α` and `L_β`:
  `ComplementaryLemmas.PantsLoops.exists_pantsOver`. Its incoming loops have the classes `α` and `β`, and
  its outgoing loop has the class `αβ`.
* A disc with two holes lies in the plane, and an annulus is none.
-/

noncomputable section

namespace ComplementaryLemmas.GeneralizedTheory

open HQFT HQFT.BasicSanity
open scoped TensorProduct

universe u v w

variable {X : Type v} [TopologicalSpace X] {x : X} {K : Type w} [CommRing K]

/-- Every homotopy quantum field theory in dimension `1 + 1` is a generalized one: its homomorphisms
of surfaces of positive genus are forgotten. -/
def ofHQFT (H : HQFT.{u} X x 1 K) : GeneralizedHQFT.{u} X x K where
  space := H.space
  act := H.act
  τ W _ := H.τ W
  projective := H.projective
  finite := H.finite
  act_comp := H.act_comp
  act_isotopic := H.act_isotopic
  tensorIso := H.tensorIso
  tensorIso_natural := H.tensorIso_natural
  tensorIso_swap := H.tensorIso_swap
  tensorIso_assoc := H.tensorIso_assoc
  unitIso := H.unitIso
  tensorIso_unit_right := H.tensorIso_unit_right
  tensorIso_unit_left := H.tensorIso_unit_left
  τ_natural F _ _ := H.τ_natural F
  τ_disjointUnion D _ _ _ := H.τ_disjointUnion D
  τ_gluing f G _ _ _ := H.τ_gluing f G
  τ_cylinder C _ := H.τ_cylinder C
  τ_homotopy W _ := H.τ_homotopy W

variable (H : GeneralizedHQFT.{u} X x K)

/-- An X-homeomorphism that moves no point acts as the identity. -/
theorem act_eq_refl {M : XManifold.{u} X x 1} (e : M.XHomeomorph M)
    (he : ∀ m, e.toDiffeomorph m = m) : H.act e = LinearEquiv.refl K (H.space M) := by
  have h := H.act_comp e e e fun m => by rw [he, he]
  exact LinearEquiv.ext fun w => (H.act e).injective (LinearEquiv.congr_fun h w).symm

/-- An X-homeomorphism that exchanges the two pieces of `L = M ⊔ M` acts on `A_M ⊗ A_M` as the
exchange of the two factors. -/
theorem tensorIso_act_exchange {M L : XManifold.{u} X x 1} (D : M.DisjointUnion M L)
    (h : L.XHomeomorph L) (hi : ∀ m, h.toDiffeomorph (D.i m) = D.j m)
    (hj : ∀ m, h.toDiffeomorph (D.j m) = D.i m) (e : M.XHomeomorph M)
    (he : ∀ m, e.toDiffeomorph m = m) (v : H.space L) :
    H.tensorIso D (H.act h v) = TensorProduct.comm K (H.space M) (H.space M) (H.tensorIso D v) := by
  have hnat : H.tensorIso (disjointUnionSymm D) (H.act h v) =
      TensorProduct.map (H.act e).toLinearMap (H.act e).toLinearMap (H.tensorIso D v) :=
    LinearMap.congr_fun (H.tensorIso_natural D (disjointUnionSymm D) e e h
      (fun m => (hi m).trans (congrArg D.j (he m).symm))
      fun m => (hj m).trans (congrArg D.i (he m).symm)) v
  have hswap : H.tensorIso (disjointUnionSymm D) (H.act h v) =
      TensorProduct.comm K (H.space M) (H.space M) (H.tensorIso D (H.act h v)) :=
    LinearMap.congr_fun (H.tensorIso_swap D (disjointUnionSymm D) (fun _ => rfl) fun _ => rfl)
      (H.act h v)
  rw [act_eq_refl H e he, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_apply] at hnat
  rw [← hnat, hswap, ← LinearEquiv.symm_apply_eq, TensorProduct.comm_symm]

/-- An X-homeomorphism that exchanges the first two pieces of `L = M ⊔ (M ⊔ P)` and keeps the third
acts on `A_M ⊗ (A_M ⊗ A_P)` as the exchange of the first two factors. -/
theorem tensorIso_act_exchange_left {M P MM MP L : XManifold.{u} X x 1} (D₁ : M.DisjointUnion M MM)
    (D₂ : MM.DisjointUnion P L) (E₁ : M.DisjointUnion P MP) (E₂ : M.DisjointUnion MP L)
    (h₁ : ∀ m, D₂.i (D₁.i m) = E₂.i m) (h₂ : ∀ m, D₂.i (D₁.j m) = E₂.j (E₁.i m))
    (h₃ : ∀ m, D₂.j m = E₂.j (E₁.j m)) (e : M.XHomeomorph M) (he : ∀ m, e.toDiffeomorph m = m)
    (e' : P.XHomeomorph P) (he' : ∀ m, e'.toDiffeomorph m = m) (k : MM.XHomeomorph MM)
    (ki : ∀ m, k.toDiffeomorph (D₁.i m) = D₁.j m) (kj : ∀ m, k.toDiffeomorph (D₁.j m) = D₁.i m)
    (h : L.XHomeomorph L) (hi : ∀ m, h.toDiffeomorph (D₂.i m) = D₂.i (k.toDiffeomorph m))
    (hj : ∀ m, h.toDiffeomorph (D₂.j m) = D₂.j m) (v : H.space L) :
    (H.tensorIso E₁).toLinearMap.lTensor (H.space M) (H.tensorIso E₂ (H.act h v)) =
      TensorProduct.leftComm K (H.space M) (H.space M) (H.space P)
        ((H.tensorIso E₁).toLinearMap.lTensor (H.space M) (H.tensorIso E₂ v)) := by
  have key (w : H.space L) : (H.tensorIso E₁).toLinearMap.lTensor (H.space M) (H.tensorIso E₂ w) =
      TensorProduct.assoc K _ _ _
        ((H.tensorIso D₁).toLinearMap.rTensor (H.space P) (H.tensorIso D₂ w)) :=
    (LinearMap.congr_fun (H.tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃) w).symm
  have hnat : H.tensorIso D₂ (H.act h v) =
      TensorProduct.map (H.act k).toLinearMap (H.act e').toLinearMap (H.tensorIso D₂ v) :=
    LinearMap.congr_fun (H.tensorIso_natural D₂ D₂ k e' h hi
      fun m => (hj m).trans (congrArg D₂.j (he' m).symm)) v
  rw [key, key, hnat, act_eq_refl H e' he']
  generalize H.tensorIso D₂ v = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a p =>
    rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, tensorIso_act_exchange H D₁ k ki kj e he]
    change TensorProduct.assoc K _ _ _ (TensorProduct.comm K _ _ (H.tensorIso D₁ a) ⊗ₜ[K] p) = _
    generalize H.tensorIso D₁ a = s
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
    | tmul a b => rfl

end ComplementaryLemmas.GeneralizedTheory

namespace ComplementaryLemmas.PantsLoops

open Set HQFT FundamentalGroup

universe u v

variable {X : Type v} [TopologicalSpace X] {x : X} {α β ρ δ : Concat X x}

section PantsType

variable {W : XSurface.{u} X x} {ε μ ν : ℤˣ}

/-- The class of the third circle of a disc with two holes. -/
theorem loopClass_t (P : W.PantsType ε μ ν α β ρ δ) : P.t.loopClass =
    (ρ * α ^ ((-ε : ℤˣ) : ℤ) * ρ⁻¹ * (δ * β ^ ((-μ : ℤˣ) : ℤ) * δ⁻¹)) ^ (ν : ℤ) := by
  have hy := P.y.charMap_zero
  have hz := P.z.charMap_zero
  have ht := P.t.charMap_zero
  have h1 : pathClass W.charMap P.y.loop hy hy = α := P.loopClass_y
  have h2 : pathClass W.charMap P.z.loop hz hz = β := P.loopClass_z
  rw [XSurface.BoundaryLoop.loopClass, pathClass_congr P.homotopic, pathClass_loopPow,
    pathClass_trans _ _ ht ht ht, pathClass_trans _ _ ht hy ht, pathClass_trans _ _ hy hy ht,
    pathClass_trans _ _ ht hz ht, pathClass_trans _ _ hz hz ht, pathClass_symm, pathClass_symm,
    pathClass_loopPow, pathClass_loopPow, P.pathClass_ty, P.pathClass_tz, h1, h2]
  simp only [mul_assoc]

/-- A disc with two holes lies in the plane. -/
theorem exists_isEmbedding_plane (P : W.PantsType ε μ ν α β ρ δ) :
    ∃ f : W.W → EuclideanSpace ℝ (Fin 2), Topology.IsEmbedding f := by
  obtain ⟨_, _, _, -, -, ⟨e⟩⟩ := P.isDiscWithHoles
  exact ⟨_, Topology.IsEmbedding.subtypeVal.comp e.isEmbedding⟩

/-- An annulus is not a disc with two holes, nor is any surface whose incoming and outgoing
manifolds are connected. -/
theorem isEmpty_pantsType (h₀ : PreconnectedSpace W.base₀.M) (h₁ : PreconnectedSpace W.base₁.M) :
    IsEmpty (W.PantsType ε μ ν α β ρ δ) := by
  refine ⟨fun P => ?_⟩
  have closed {ε : ℤˣ} (c : W.BoundaryLoop ε) : IsClosed (range c.toFun) := by
    rw [← c.periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image c.contMDiff.continuous).isClosed
  have hy := closed P.y
  have hz := closed P.z
  have ht := closed P.t
  have no {C A B : Set W.W} (hC : IsPreconnected C) (hA : IsClosed A) (hB : IsClosed B)
      (hCb : C ⊆ A ∪ B) (hAB : Disjoint A B) (ha : (C ∩ A).Nonempty) (hb : (C ∩ B).Nonempty) :
      False := by
    obtain ⟨z, -, h1, h2⟩ := isPreconnected_closed_iff.1 hC A B hA hB hCb ha hb
    exact Set.disjoint_left.1 hAB h1 h2
  have key {C : Set W.W} (hC : IsPreconnected C)
      (hCb : C ⊆ range P.y.toFun ∪ range P.z.toFun ∪ range P.t.toFun) :
      ¬(range P.y.toFun ⊆ C ∧ range P.z.toFun ⊆ C) ∧
        ¬(range P.y.toFun ⊆ C ∧ range P.t.toFun ⊆ C) ∧
          ¬(range P.z.toFun ⊆ C ∧ range P.t.toFun ⊆ C) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact no hC hy (hz.union ht) (hCb.trans (union_assoc _ _ _).subset)
        (P.disjoint_range_yz.union_right P.disjoint_range_yt) ⟨_, h.1 ⟨0, rfl⟩, 0, rfl⟩
        ⟨_, h.2 ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩⟩
    · exact no hC hy (hz.union ht) (hCb.trans (union_assoc _ _ _).subset)
        (P.disjoint_range_yz.union_right P.disjoint_range_yt) ⟨_, h.1 ⟨0, rfl⟩, 0, rfl⟩
        ⟨_, h.2 ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩⟩
    · exact no hC (hy.union hz) ht hCb (P.disjoint_range_yt.union_left P.disjoint_range_zt)
        ⟨_, h.1 ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩⟩ ⟨_, h.2 ⟨0, rfl⟩, 0, rfl⟩
  have side {ε : ℤˣ} (c : W.BoundaryLoop ε) :
      range c.toFun ⊆ range W.incl₀ ∨ range c.toFun ⊆ range W.incl₁ := by
    have h := c.range_subset
    split_ifs at h
    exacts [Or.inr h, Or.inl h]
  have k₀ := key (isPreconnected_range W.isClosedEmbedding₀.continuous)
    (subset_union_left.trans (W.range_union.trans P.range_union.symm).subset)
  have k₁ := key (isPreconnected_range W.isClosedEmbedding₁.continuous)
    (subset_union_right.trans (W.range_union.trans P.range_union.symm).subset)
  have s₁ := side P.y
  have s₂ := side P.z
  have s₃ := side P.t
  tauto

end PantsType

section PantsOver

variable {q : LoopIndex.{u} X x}

/-- The first incoming loop of a disc with two holes for the product of `L_α` and `L_β` has the
class `α`. -/
theorem loopClass_pY (S : PantsOver α β q) : S.pY.2.loopClass = α := by
  refine Eq.trans (congrArg Concat.mk (Path.ext (funext fun s => ?_))) S.P.loopClass_y
  exact (S.D.charMap_i _).symm.trans (congrArg S.W.charMap (congrFun S.y_eq s).symm)

/-- The second incoming loop has the class `β`. -/
theorem loopClass_pZ (S : PantsOver α β q) : S.pZ.2.loopClass = β := by
  refine Eq.trans (congrArg Concat.mk (Path.ext (funext fun s => ?_))) S.P.loopClass_z
  exact (S.D.charMap_j _).symm.trans (congrArg S.W.charMap (congrFun S.z_eq s).symm)

/-- The outgoing loop has the class `αβ`: products of states of the classes `α` and `β` are states
of the class `αβ`. -/
theorem loopClass_eq_mul (S : PantsOver α β q) : q.2.loopClass = α * β := by
  have h := loopClass_t S.P
  simp only [neg_neg, Units.val_one, zpow_one, inv_one, one_mul, mul_one] at h
  refine Eq.trans (congrArg Concat.mk (Path.ext (funext fun s => ?_))) h
  exact (S.e.charMap_comp _).symm.trans (congrArg S.W.charMap (congrFun S.t_eq s).symm)

/-- For all classes there is a disc with two holes: the product is defined. -/
theorem exists_pantsOver (α β : Concat X x) :
    ∃ q : LoopIndex.{0} X x, Nonempty (PantsOver α β q) := by
  obtain ⟨a, rfl⟩ := Concat.exists_mk_eq α
  obtain ⟨b, rfl⟩ := Concat.exists_mk_eq β
  exact ⟨_, ⟨pantsOver a b⟩⟩

end PantsOver

end ComplementaryLemmas.PantsLoops

end
