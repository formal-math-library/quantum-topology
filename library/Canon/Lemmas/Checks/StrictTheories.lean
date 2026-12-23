/-
Strict unitary theories and symmetric monoidal functors to Hilbert spaces.
-/
import Canon.Bordism.HilbertTQFT
import Canon.Bordism.UnitaryTQFT3.Strict
import Canon.Lemmas.Bordism.AdjointForms
import Canon.Lemmas.FurtherTheory.BordismMapMonoidal
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.OfFunctor

/-!
# Strict unitary theories are functors

A unitary theory in vector form gives every surface a Hilbert space and every 3-manifold a vector
in the space of its boundary.  Through the duality of the spaces of a surface and of the reversed
surface a cobordism has a linear map.  When the theory is strict, these maps compose exactly as the
cobordisms do, disjoint unions have tensor products, the cylinder has the identity and the reversed
cobordism the adjoint map.  So the theory is a symmetric monoidal functor to Hilbert spaces, and its
own vector form up to isomorphism.  The converse, that the vector form of such a functor is strict,
is `FurtherTheory.FunctorForm.isStrict_ofFunctor`.

* `Checks.StrictTheories.bordismMap_comp`, `bordismMap_tensorHom`, `bordismMap_reverse`,
  `bordismMap_unit`: the laws of the maps.
* `Checks.StrictTheories.theory`, `isHilbertUnitary_theory`: the functor.
* `Checks.StrictTheories.exists_ofFunctor`: every strict theory is the vector form of its functor.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Checks.StrictTheories

variable {T : UnitaryTQFT3} (hT : T.IsStrict) {M N P A B C A' B' : ClosedOrientedManifold 2}

section Diffeomorphisms

include hT

/-- The identity diffeomorphism has the identity map. -/
theorem U_refl (x : T.H M) :
    T.U (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) x = x := by
  refine (T.U (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M)).injective ?_
  exact (hT.U_trans_eq (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M)
    (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) x).symm

/-- If `U f` carries `a` to `b` and `U g` carries `b` to `c`, then `U (g ∘ f)` carries `a` to
`c`. -/
theorem U_trans {f : SurfaceDiffeo M N} {hf : M.orientation.Preserves N.orientation f}
    {g : SurfaceDiffeo N P} {hg : N.orientation.Preserves P.orientation g} {a : T.H M} {b : T.H N}
    {c : T.H P} (h : T.U f hf a = b) (h' : T.U g hg b = c) :
    T.U (f.trans g) (preserves_trans hf hg) a = c := by
  rw [hT.U_trans_eq f hf g hg, h, h']

/-- If `U f` carries `a` to `b`, then the map of the inverse diffeomorphism carries `b` to `a`. -/
theorem U_symm {f : SurfaceDiffeo M N} {hf : M.orientation.Preserves N.orientation f} {a : T.H M}
    {b : T.H N} (h : T.U f hf a = b) : T.U f.symm (preserves_symm f hf) b = a := by
  have h' := hT.U_trans_eq f hf f.symm (preserves_symm f hf) a
  simp only [Diffeomorph.self_trans_symm] at h'
  rw [← h]
  exact h'.symm.trans (U_refl hT a)

/-- A disjoint union of diffeomorphisms acts on two factors separately. -/
theorem U_sumCongr {f : SurfaceDiffeo M N} {hf : M.orientation.Preserves N.orientation f}
    {g : SurfaceDiffeo A B} {hg : A.orientation.Preserves B.orientation g} {a : T.H M} {b : T.H N}
    {c : T.H A} {d : T.H B} (h : T.U f hf a = b) (h' : T.U g hg c = d) :
    T.U (sumCongr f g) (preserves_sumCongr hf hg) (T.tensor M A (a ⊗ₜ[ℂ] c)) =
      T.tensor N B (b ⊗ₜ[ℂ] d) := by
  rw [hT.U_sumCongr_eq f hf g hg, h, h']

/-- The diffeomorphism that exchanges the two middle ones of four surfaces exchanges the two middle
factors. -/
theorem exists_U_exchange (M N A B : ClosedOrientedManifold 2) :
    ∃ (f : SurfaceDiffeo ((M.sum N).sum (A.sum B)) ((M.sum A).sum (N.sum B)))
      (hf : ((M.sum N).sum (A.sum B)).orientation.Preserves
        ((M.sum A).sum (N.sum B)).orientation f),
      (∀ x, f x = Equiv.sumSumSumComm M.carrier N.carrier A.carrier B.carrier x) ∧
      ∀ (a : T.H M) (b : T.H N) (c : T.H A) (d : T.H B),
        T.U f hf (T.tensor (M.sum N) (A.sum B) (T.tensor M N (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ]
          T.tensor A B (c ⊗ₜ[ℂ] d))) =
        T.tensor (M.sum A) (N.sum B)
          (T.tensor M A (a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] T.tensor N B (b ⊗ₜ[ℂ] d)) := by
  have inner (b : T.H N) (c : T.H A) (d : T.H B) := U_trans hT
    (U_symm hT (hT.U_sumAssoc_eq N A B b c d))
    (U_trans hT (U_sumCongr hT (hT.U_sumComm_eq N A b c) (U_refl hT d))
      (hT.U_sumAssoc_eq A N B c b d))
  refine ⟨_, _, ?_, fun a b c d => U_trans hT
    (hT.U_sumAssoc_eq M N (A.sum B) a b (T.tensor A B (c ⊗ₜ[ℂ] d)))
    (U_trans hT (U_sumCongr hT (U_refl hT a) (inner b c d))
      (U_symm hT (hT.U_sumAssoc_eq M A (N.sum B) a c (T.tensor N B (b ⊗ₜ[ℂ] d)))))⟩
  rintro ((x | x) | (x | x)) <;> rfl

/-- Relabelling the boundary acts by the unitary map. -/
theorem vec_comp_ofDiffeo (f : SurfaceDiffeo A B)
    (hf : A.orientation.Preserves B.orientation f) (s : Hom (empty 2) A) :
    T.vec (s.comp (Hom.ofDiffeo f hf)) = T.U f hf (T.vec s) := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  rw [Hom.mk_comp_ofDiffeo]
  refine (hT.U_vec_eq f hf S (S.relabelOut f hf) (Diffeomorph.refl (𝓡∂ (2 + 1)) S.carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) fun x => ?_).symm
  change S.outCollar (_, x) = S.outCollar (_, f.symm (f x))
  rw [f.symm_apply_apply]
  rfl

/-- Exchanging the parts of a surface exchanges the factors. -/
theorem U_sumComm (a : T.H A ⊗[ℂ] T.H B) :
    T.U (sumComm A B) (preserves_sumComm A B) (T.tensor A B a) =
      T.tensor B A (TensorProduct.comm ℂ _ _ a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact hT.U_sumComm_eq A B x y
  | add u v hu hv => simp only [map_add, hu, hv]

end Diffeomorphisms

section Maps

include hT

/-- **The maps of cobordisms compose.** -/
theorem bordismMap_comp (f : Hom A B) (g : Hom B C) :
    T.bordismMap (f.comp g) = T.bordismMap g ∘ₗ T.bordismMap f := by
  set a := (T.tensor B A.reverse).symm (T.vec (Hom.bendSource f)) with ha
  set v := (T.tensor C B.reverse).symm (T.vec (Hom.bendSource g)) with hv
  set w := (T.tensor C A.reverse).symm (T.vec (Hom.bendSource (f.comp g))) with hw
  have hfa : T.vec (Hom.bendSource f) = T.tensor B A.reverse a := by simp [ha]
  have hcw : T.vec (Hom.bendSource (f.comp g)) = T.tensor C A.reverse w := by simp [hw]
  have hsum : T.vec ((Hom.bendSource (f.comp g) : Hom (empty 2) (C.sum A.reverse)).comp
      (Hom.ofDiffeo (sumComm C A.reverse) (preserves_sumComm C A.reverse))) =
      T.vec (((Hom.bendSource f : Hom (empty 2) (B.sum A.reverse)).comp
        (Hom.ofDiffeo (sumComm B A.reverse) (preserves_sumComm B A.reverse))).glueAlong
          (Hom.bendSource g)) :=
    congrArg T.vec (Hom.bendSource_comp (f : A ⟶ B) (g : B ⟶ C))
  rw [hT.vec_glueAlong_eq, vec_comp_ofDiffeo hT, vec_comp_ofDiffeo hT, hfa, hcw, U_sumComm hT,
    U_sumComm hT, LinearEquiv.symm_apply_apply, ← hv,
    (T.tensor A.reverse C).injective.eq_iff] at hsum
  refine LinearMap.ext fun x => ?_
  have hx := congrArg (fun t => T.tensorToLinearMap A C (TensorProduct.comm ℂ _ _ t) x) hsum
  simp only [TensorProduct.comm_comm, UnitaryTQFT3.tensorToLinearMap_contract] at hx
  exact hx

/-- The cylinder has the identity map. -/
theorem bordismMap_id (A : ClosedOrientedManifold 2) : T.bordismMap (Hom.id A) = LinearMap.id := by
  refine LinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  change inner ℂ y (T.bordismMap (Hom.mk (cylinder A)) x) = inner ℂ y x
  rw [UnitaryTQFT3.inner_bordismMap]
  exact hT.vec_cylinder_eq A y x

/-- The mapping cylinder of a diffeomorphism has its unitary map. -/
theorem bordismMap_ofDiffeo (f : SurfaceDiffeo A B)
    (hf : A.orientation.Preserves B.orientation f) (x : T.H A) :
    T.bordismMap (Hom.ofDiffeo f hf) x = T.U f hf x := by
  refine ext_inner_left ℂ fun y => ?_
  obtain ⟨y, rfl⟩ := (T.U f hf).surjective y
  have hvec := hT.U_vec_eq (sumCongr f (Diffeomorph.refl (𝓡 2) A.reverse.carrier ∞))
    (preserves_sumCongr hf (preserves_refl A.reverse)) (cylinder A).bendIn
    (BordismB.ofDiffeo f hf).bendIn
    (Diffeomorph.refl (𝓡∂ (2 + 1)) (cylinder A).carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x)
    (by
      rintro (x | x)
      · change (cylinder A).outCollar (_, x) = (cylinder A).outCollar (_, f.symm (f x))
        rw [f.symm_apply_apply]
        rfl
      · rfl)
  have h1 := hT.U_sumCongr_eq f hf (Diffeomorph.refl (𝓡 2) A.reverse.carrier ∞)
    (preserves_refl A.reverse) y (T.conj A x)
  rw [U_refl hT] at h1
  refine (T.inner_bordismMap (BordismB.ofDiffeo f hf) x (T.U f hf y)).trans ?_
  rw [← hvec, ← h1, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  exact hT.vec_cylinder_eq A y x

/-- **The map of a disjoint union of cobordisms is the tensor product of their maps.** -/
theorem bordismMap_tensorHom (s : A ⟶ B) (t : A' ⟶ B') (x : T.H A) (x' : T.H A') :
    T.bordismMap (s ⊗ₘ t : A ⊗ A' ⟶ B ⊗ B') (T.tensor A A' (x ⊗ₜ[ℂ] x')) =
      T.tensor B B' (T.bordismMap s x ⊗ₜ[ℂ] T.bordismMap t x') := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep s
  obtain ⟨W', rfl⟩ := Hom.exists_rep t
  obtain ⟨e, he, hex, hU⟩ := exists_U_exchange hT B A.reverse B' A'.reverse
  set F := e.trans (sumCongr (Diffeomorph.refl (𝓡 2) (B.sum B').carrier ∞)
    (Diffeomorph.refl (𝓡 2) (A.carrier ⊕ A'.carrier) ∞) :
      SurfaceDiffeo ((B.sum B').sum (A.reverse.sum A'.reverse))
        ((B.sum B').sum (A.sum A').reverse))
  have hF : ((B.sum A.reverse).sum (B'.sum A'.reverse)).orientation.Preserves
      ((B.sum B').sum (A.sum A').reverse).orientation F :=
    preserves_trans he (preserves_sumCongr (preserves_refl _) (preserves_refl_reverse_sum A A'))
  set X : BordismB (empty 2) ((B.sum A.reverse).sum (B'.sum A'.reverse)) :=
    (W.bendIn.sum W'.bendIn).relabelIn (emptySum (empty 2)).symm
      (preserves_emptySum _).diffeomorph_symm
  have hX : CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
      ((Hom.mk W.bendIn : 𝟙_ (ClosedOrientedManifold 2) ⟶ B ⊗ A.reverse) ⊗ₘ
        (Hom.mk W'.bendIn : 𝟙_ (ClosedOrientedManifold 2) ⟶ B' ⊗ A'.reverse)) = Hom.mk X := by
    rw [leftUnitor_eq, mk_tensorHom_mk]
    exact Hom.mk_ofDiffeo_comp_mk _ (preserves_emptySum _).diffeomorph_symm _
  have hvec := hT.U_vec_eq F hF X (W.sum W').bendIn
    (Diffeomorph.refl (𝓡∂ (2 + 1)) (W.carrier ⊕ W'.carrier) ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) (by
      rintro ((x | x) | (x | x)) <;>
      · change _ = (W.sum W').bendIn.outCollar (_, sumCongr _ _ (e _))
        erw [hex]
        rfl)
  have hsum : T.vec (Hom.mk X) = T.tensor (B.sum A.reverse) (B'.sum A'.reverse)
      (T.vec (Hom.mk W.bendIn) ⊗ₜ[ℂ] T.vec (Hom.mk W'.bendIn)) := by
    rw [← hX]
    exact hT.vec_sum_eq (Hom.mk W.bendIn) (Hom.mk W'.bendIn)
  refine ext_inner_left ℂ fun z => ?_
  change inner ℂ z (T.bordismMap (Hom.mk (W.sum W')) (T.tensor A A' (x ⊗ₜ[ℂ] x'))) =
    inner ℂ z (T.tensor B B' (T.bordismMap (Hom.mk W) x ⊗ₜ[ℂ] T.bordismMap (Hom.mk W') x'))
  obtain ⟨z, rfl⟩ := (T.tensor B B').surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, inner_add_left, hz, hz']
  | tmul y y' =>
    have h2 : T.U F hF (T.tensor _ _ (T.tensor B A.reverse (y ⊗ₜ[ℂ] T.conj A x) ⊗ₜ[ℂ]
          T.tensor B' A'.reverse (y' ⊗ₜ[ℂ] T.conj A' x'))) =
        T.tensor (B.sum B') (A.sum A').reverse (T.tensor B B' (y ⊗ₜ[ℂ] y') ⊗ₜ[ℂ]
          T.conj (A.sum A') (T.tensor A A' (x ⊗ₜ[ℂ] x'))) :=
      U_trans hT (hU y (T.conj A x) y' (T.conj A' x'))
        (U_sumCongr hT (U_refl hT _) (hT.conj_tensor_eq A A' x x').symm)
    rw [T.inner_bordismMap, ← h2, ← hvec, LinearIsometryEquiv.inner_map_map, hsum, T.inner_tensor,
      T.inner_tensor, T.inner_bordismMap, T.inner_bordismMap]

/-- The map of a cobordism beside a cylinder on the right. -/
theorem bordismMap_whiskerRight (s : A ⟶ B) (x : T.H A) (y : T.H N) :
    T.bordismMap (s ▷ N : A ⊗ N ⟶ B ⊗ N) (T.tensor A N (x ⊗ₜ[ℂ] y)) =
      T.tensor B N (T.bordismMap s x ⊗ₜ[ℂ] y) := by
  rw [← tensorHom_id, bordismMap_tensorHom hT]
  exact congrArg (fun L : T.H N →ₗ[ℂ] T.H N => T.tensor B N (T.bordismMap s x ⊗ₜ[ℂ] L y))
    (bordismMap_id hT N)

/-- The map of a cobordism beside a cylinder on the left. -/
theorem bordismMap_whiskerLeft (s : A ⟶ B) (y : T.H N) (x : T.H A) :
    T.bordismMap (N ◁ s : N ⊗ A ⟶ N ⊗ B) (T.tensor N A (y ⊗ₜ[ℂ] x)) =
      T.tensor N B (y ⊗ₜ[ℂ] T.bordismMap s x) := by
  rw [← id_tensorHom, bordismMap_tensorHom hT]
  exact congrArg (fun L : T.H N →ₗ[ℂ] T.H N => T.tensor N B (L y ⊗ₜ[ℂ] T.bordismMap s x))
    (bordismMap_id hT N)

/-- The map of the cobordism with the opposite orientation is the adjoint map. -/
theorem bordismMap_reverse (s : Hom A B) :
    T.bordismMap s.reverse = LinearMap.adjoint (T.bordismMap s) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep s
  set F := ((sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞)
      (Diffeomorph.refl (𝓡 2) B.carrier ∞) :
        SurfaceDiffeo (A.sum B.reverse) (A.reverse.reverse.sum B.reverse)).trans
      (sumComm A.reverse.reverse B.reverse)).trans
    (Diffeomorph.refl (𝓡 2) (B.carrier ⊕ A.carrier) ∞ :
      SurfaceDiffeo (B.reverse.sum A.reverse.reverse) (B.sum A.reverse).reverse)
  have hF : (A.sum B.reverse).orientation.Preserves (B.sum A.reverse).reverse.orientation F :=
    preserves_trans (preserves_trans
      (preserves_sumCongr (preserves_refl_reverse_reverse A) (preserves_refl B.reverse))
      (preserves_sumComm _ _)) (preserves_refl_reverse_sum B A.reverse)
  have hvec := hT.U_vec_eq F hF W.reverse.bendIn W.bendIn.opposite
    (Diffeomorph.refl (𝓡∂ (2 + 1)) W.carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) (by rintro (x | x) <;> rfl)
  refine LinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  have h1 : T.U F hF (T.tensor A B.reverse (x ⊗ₜ[ℂ] T.conj B y)) =
      T.conj (B.sum A.reverse) (T.tensor B A.reverse (y ⊗ₜ[ℂ] T.conj A x)) :=
    U_trans hT (U_trans hT
      (U_sumCongr hT (hT.conj_conj_eq A x).symm (U_refl hT (T.conj B y)))
      (hT.U_sumComm_eq A.reverse.reverse B.reverse (T.conj A.reverse (T.conj A x)) (T.conj B y)))
      (hT.conj_tensor_eq B A.reverse y (T.conj A x)).symm
  have h2 : T.vec (Hom.mk W.bendIn.opposite) = T.conj (B.sum A.reverse) (T.vec (Hom.mk W.bendIn)) :=
    hT.vec_opposite_eq (Hom.mk W.bendIn)
  refine (T.inner_bordismMap W.reverse y x).trans ?_
  rw [LinearMap.adjoint_inner_right, ← inner_conj_symm _ y, T.inner_bordismMap, inner_conj_symm,
    ← FurtherTheory.inner_conj_map T (T.tensor B A.reverse (y ⊗ₜ[ℂ] T.conj A x)), ← h1, ← h2,
    ← hvec, LinearIsometryEquiv.inner_map_map]

/-- The vector of the empty 3-manifold is also its own conjugate. -/
theorem unit_U_conj (j : SurfaceDiffeo (empty 2).reverse (empty 2))
    (hj : (empty 2).reverse.orientation.Preserves (empty 2).orientation j) :
    T.unit (T.U j hj (T.conj (empty 2) (T.unit.symm 1))) = 1 := by
  have h1 : T.unit.symm 1 = T.vec (Hom.id (empty 2)) := by
    rw [LinearIsometryEquiv.symm_apply_eq, hT.vec_empty_eq]
  have h2 := hT.U_vec_eq j hj (cylinder (empty 2)).opposite (cylinder (empty 2))
    (Diffeomorph.refl (𝓡∂ (2 + 1)) (cylinder (empty 2)).carrier ∞) (fun x => isEmptyElim x.2)
    fun x => isEmptyElim (α := (empty 2).carrier) x
  rw [h1, ← hT.vec_opposite_eq]
  exact (congrArg T.unit h2).trans hT.vec_empty_eq

/-- **The map of a 3-manifold with boundary, out of the empty surface, carries `1` to its
vector.** -/
theorem bordismMap_unit (s : Hom (empty 2) A) : T.bordismMap s (T.unit.symm 1) = T.vec s := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  let j : SurfaceDiffeo (empty 2).reverse (empty 2) :=
    Diffeomorph.refl (𝓡 2) (empty 2).carrier ∞
  have hj : (empty 2).reverse.orientation.Preserves (empty 2).orientation j :=
    fun x => isEmptyElim (α := (empty 2).carrier) x
  have hvec := hT.U_vec_eq
    ((sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞) j).trans (sumEmpty A))
    (preserves_trans (preserves_sumCongr (preserves_refl A) hj) (preserves_sumEmpty A))
    S.bendIn S (Diffeomorph.refl (𝓡∂ (2 + 1)) S.carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) (by
      rintro (x | x)
      · rfl
      · exact isEmptyElim (α := (empty 2).carrier) x)
  refine ext_inner_left ℂ fun y => ?_
  have h := U_trans hT (U_sumCongr hT (U_refl hT y)
    (rfl : T.U j hj (T.conj (empty 2) (T.unit.symm 1)) = _)) (hT.U_sumEmpty_eq A y _)
  rw [unit_U_conj hT, one_smul] at h
  rw [T.inner_bordismMap]
  conv_rhs => rw [← h, ← hvec]
  exact (LinearIsometryEquiv.inner_map_map _ _ _).symm

/-- The braiding of the bordism category exchanges the factors. -/
theorem bordismMap_braiding (x : T.H A) (y : T.H B) :
    T.bordismMap (β_ A B).hom (T.tensor A B (x ⊗ₜ[ℂ] y)) = T.tensor B A (y ⊗ₜ[ℂ] x) :=
  (bordismMap_ofDiffeo hT (sumComm A B) (preserves_sumComm A B) _).trans (hT.U_sumComm_eq A B x y)

/-- The associator of the bordism category regroups the factors. -/
theorem bordismMap_associator (x : T.H A) (y : T.H B) (z : T.H C) :
    T.bordismMap (α_ A B C).hom (T.tensor (A.sum B) C (T.tensor A B (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      T.tensor A (B.sum C) (x ⊗ₜ[ℂ] T.tensor B C (y ⊗ₜ[ℂ] z)) :=
  (bordismMap_ofDiffeo hT (sumAssoc A B C) (preserves_sumAssoc A B C) _).trans
    (hT.U_sumAssoc_eq A B C x y z)

/-- The right unitor of the bordism category multiplies by the number of the empty factor. -/
theorem bordismMap_rightUnitor (x : T.H A) (y : T.H (empty 2)) :
    T.bordismMap (ρ_ A).hom (T.tensor A (empty 2) (x ⊗ₜ[ℂ] y)) = T.unit y • x :=
  (bordismMap_ofDiffeo hT (sumEmpty A) (preserves_sumEmpty A) _).trans (hT.U_sumEmpty_eq A x y)

/-- The left unitor of the bordism category multiplies by the number of the empty factor. -/
theorem bordismMap_leftUnitor (x : T.H A) (y : T.H (empty 2)) :
    T.bordismMap (λ_ A).hom (T.tensor (empty 2) A (y ⊗ₜ[ℂ] x)) = T.unit y • x := by
  rw [← braiding_rightUnitor]
  refine (congrArg (fun L : T.H _ →ₗ[ℂ] T.H A => L (T.tensor (empty 2) A (y ⊗ₜ[ℂ] x)))
    (bordismMap_comp hT (β_ (𝟙_ (ClosedOrientedManifold 2)) A).hom (ρ_ A).hom)).trans ?_
  exact (congrArg (T.bordismMap (ρ_ A).hom) (bordismMap_braiding hT y x)).trans
    (bordismMap_rightUnitor hT x y)

end Maps

/-- The functor of a strict theory. -/
def functor : ClosedOrientedManifold 2 ⥤ ModuleCat.{0} ℂ where
  obj M := ModuleCat.of ℂ (T.H M)
  map s := ModuleCat.ofHom (T.bordismMap s)
  map_id M := congrArg ModuleCat.ofHom (bordismMap_id hT M)
  map_comp f g := congrArg ModuleCat.ofHom (bordismMap_comp hT f g)

/-- The functor of a strict theory is symmetric monoidal. -/
abbrev laxBraided : (functor hT).LaxBraided where
  ε := ModuleCat.ofHom T.unit.symm.toLinearEquiv.toLinearMap
  μ M N := ModuleCat.ofHom (T.tensor M N).toLinearMap
  μ_natural_left s N := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact (bordismMap_whiskerRight hT s x y).symm
  μ_natural_right M s := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact (bordismMap_whiskerLeft hT s x y).symm
  associativity M N P := by
    refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
    exact bordismMap_associator hT x y z
  left_unitality M := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun r x => ?_)
    exact (congrArg (· • x) (T.unit.apply_symm_apply r)).symm.trans
      (bordismMap_leftUnitor hT x (T.unit.symm r)).symm
  right_unitality M := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x r => ?_)
    exact (congrArg (· • x) (T.unit.apply_symm_apply r)).symm.trans
      (bordismMap_rightUnitor hT x (T.unit.symm r)).symm
  braided M N := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact bordismMap_braiding hT x y

/-- The functorial theory of a strict theory. -/
def theory : TQFT 2 (ModuleCat.{0} ℂ) :=
  letI := laxBraided hT
  { toFunctor := functor hT
    isIso_ε := (T.unit.symm.toLinearEquiv.toModuleIso).isIso_hom
    isIso_μ := fun M N => ((T.tensor M N).toModuleIso).isIso_hom }

/-- The reversed bordism has the adjoint map. -/
theorem inner_theory_map {M N : ClosedOrientedManifold 2} (W : M ⟶ N) (x : (theory hT).obj M)
    (y : (theory hT).obj N) :
    (innerₛₗ ℂ : T.H N →ₗ⋆[ℂ] T.H N →ₗ[ℂ] ℂ) (((theory hT).map W).hom x) y =
      (innerₛₗ ℂ : T.H M →ₗ⋆[ℂ] T.H M →ₗ[ℂ] ℂ) x
        (((theory hT).map (Hom.reverse W : N ⟶ M)).hom y) := by
  refine ((LinearMap.adjoint_inner_right (T.bordismMap W) x y).symm).trans ?_
  rw [← bordismMap_reverse hT]
  rfl

/-- The unit vector has norm one. -/
theorem inner_theory_unit :
    (innerₛₗ ℂ : T.H (empty 2) →ₗ⋆[ℂ] T.H (empty 2) →ₗ[ℂ] ℂ)
      ((Functor.LaxMonoidal.ε (theory hT).toFunctor).hom (1 : ℂ))
      ((Functor.LaxMonoidal.ε (theory hT).toFunctor).hom (1 : ℂ)) = 1 := by
  refine (LinearIsometryEquiv.inner_map_map T.unit.symm (1 : ℂ) 1).trans ?_
  simp

/-- The inner products make it unitary, with values in Hilbert spaces. -/
theorem isHilbertUnitary_theory :
    (theory hT).IsHilbertUnitary fun M => (innerₛₗ ℂ : T.H M →ₗ⋆[ℂ] T.H M →ₗ[ℂ] ℂ) where
  symm M x y := (inner_conj_symm (𝕜 := ℂ) (E := T.H M) y x).symm
  bijective M := by
    have := FiniteDimensional.complete ℂ (T.H M)
    refine ⟨fun x y h => ext_inner_right (E := T.H M) ℂ fun v => LinearMap.congr_fun h v,
      fun φ => ⟨(InnerProductSpace.toDual ℂ (T.H M)).symm
        (LinearMap.toContinuousLinearMap (E := T.H M) φ), LinearMap.ext fun v => ?_⟩⟩
    exact InnerProductSpace.toDual_symm_apply
  map_ofDiffeo f hf x y := by
    refine (congrArg₂ (inner ℂ) (bordismMap_ofDiffeo hT f hf x)
      (bordismMap_ofDiffeo hT f hf y)).trans ?_
    exact LinearIsometryEquiv.inner_map_map _ _ _
  map_reverse_vector W y := TQFT.map_reverse_vector_of_map_reverse (theory hT)
    (fun M => (innerₛₗ ℂ : T.H M →ₗ⋆[ℂ] T.H M →ₗ[ℂ] ℂ)) (inner_theory_unit hT)
    (inner_theory_map hT) W y
  map_reverse W x y := inner_theory_map hT W x y
  re_pos M x hx := by
    refine lt_of_lt_of_eq ?_ (inner_self_eq_norm_sq (𝕜 := ℂ) (E := T.H M) x).symm
    exact pow_pos (norm_pos_iff.2 hx) 2
  map_μ M N x x' y y' := T.inner_tensor M N x x' y y'
  map_ε := inner_theory_unit hT

/-- The vector of a 3-manifold in the functorial theory is its vector. -/
theorem vector_theory (s : Hom (empty 2) M) :
    FurtherTheory.FunctorForm.vector (theory hT) s = T.vec s :=
  bordismMap_unit hT s

include hT in
/-- The inner product with the vector of the bent cylinder pairs a space with its conjugate. -/
theorem inner_vec_cylinder (x y : T.H M) :
    inner ℂ (T.vec (Hom.mk (cylinder M).bendIn)) (T.tensor M M.reverse (y ⊗ₜ[ℂ] T.conj M x)) =
      inner ℂ x y := by
  rw [← inner_conj_symm, hT.vec_cylinder_eq, inner_conj_symm]

/-- The conjugation of the functorial theory is that of the strict theory. -/
theorem conjEquiv_theory (x : T.H M) :
    FurtherTheory.FunctorForm.conjEquiv (isHilbertUnitary_theory hT) M x = T.conj M x := by
  refine (FurtherTheory.FunctorForm.eq_conjEquiv (isHilbertUnitary_theory hT) fun y => ?_).symm
  refine (FurtherTheory.FunctorForm.form_copairing (isHilbertUnitary_theory hT) y
    (T.conj M x)).symm.trans ?_
  exact (congrArg (inner ℂ · (T.tensor M M.reverse (y ⊗ₜ[ℂ] T.conj M x)))
    (vector_theory hT (Hom.mk (cylinder M).bendIn))).trans (inner_vec_cylinder hT x y)

include hT in
open FurtherTheory.FunctorForm in
/-- **Strict theories are the symmetric monoidal functors to Hilbert spaces** that send the reversed
cobordism to the adjoint map: every strict theory is isomorphic, with all its data, to the vector
form of such a functor. -/
theorem exists_ofFunctor : ∃ (Z : TQFT 2 (ModuleCat.{0} ℂ))
    (h : ∀ M, Z.obj M →ₗ⋆[ℂ] Z.obj M →ₗ[ℂ] ℂ) (hZ : Z.IsHilbertUnitary h)
    (e : ∀ M, (ofFunctor hZ).H M ≃ₗᵢ[ℂ] T.H M),
    (∀ x, T.unit (e (empty 2) x) = (ofFunctor hZ).unit x) ∧
    (∀ {M} (s : Hom (empty 2) M), e M ((ofFunctor hZ).vec s) = T.vec s) ∧
    (∀ {M N} (f : SurfaceDiffeo M N) (hf : M.orientation.Preserves N.orientation f) x,
      e N ((ofFunctor hZ).U f hf x) = T.U f hf (e M x)) ∧
    (∀ M N x y, e (M.sum N) ((ofFunctor hZ).tensor M N (x ⊗ₜ[ℂ] y)) =
      T.tensor M N (e M x ⊗ₜ[ℂ] e N y)) ∧
    ∀ M x, e M.reverse ((ofFunctor hZ).conj M x) = T.conj M (e M x) := by
  let e (M : ClosedOrientedManifold 2) :
      (ofFunctor (isHilbertUnitary_theory hT)).H M ≃ₗᵢ[ℂ] T.H M :=
    { toLinearEquiv := LinearEquiv.refl ℂ (T.H M)
      norm_map' := fun x => by
        rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
        rfl }
  refine ⟨theory hT, _, isHilbertUnitary_theory hT, e, fun x => ?_, fun s => vector_theory hT s,
    fun f hf x => bordismMap_ofDiffeo hT f hf x, fun M N x y => rfl,
    fun M x => conjEquiv_theory hT x⟩
  have h : value (theory hT) x • T.unit.symm (1 : ℂ) = x := value_smul_one (theory hT) x
  change T.unit x = value (theory hT) x
  conv_lhs => rw [← h]
  simp

end Checks.StrictTheories
