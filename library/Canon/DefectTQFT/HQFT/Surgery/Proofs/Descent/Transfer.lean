/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Descent.Weight
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Assoc
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Without anomaly the Lagrangian subspace is not seen

If the weight of a filling is not seen, the vectors of fillings of a surface satisfy the same
linear relations for every Lagrangian subspace: paired with a filling of the reversed surface
under the elbow they give the vectors of one closed filling.  So an X-homeomorphism of the
surfaces under two extended X-surfaces identifies their spaces, compatibly with cobordisms and
disjoint unions.

## Main definitions

* `ShortProofs.SurgeryHQFT.pullSurface`: a surface with the pulled back Lagrangian subspace.
* `ShortProofs.SurgeryHQFT.PlainVectors.transfer`: the identification of the spaces.

## Main results

* `ShortProofs.SurgeryHQFT.PlainVectors.transfer_iso`: it extends the action of isomorphisms.
* `ShortProofs.SurgeryHQFT.PlainVectors.transfer_τ`: it commutes with cobordisms.
* `ShortProofs.SurgeryHQFT.PlainVectors.transfer_tensorIso`: it commutes with disjoint unions.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open AlgebraicTopology FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- X-homeomorphisms with the same underlying map are equal. -/
theorem xHomeomorph_ext {M N : XManifold.{0} X x 2} {f g : M.XHomeomorph N}
    (h : ∀ m, f.toDiffeomorph m = g.toDiffeomorph m) : f = g := by
  obtain ⟨f, _, _, _⟩ := f
  obtain ⟨g, _, _, _⟩ := g
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

/-- A surface over an extended X-surface, with the pulled back Lagrangian subspace. -/
@[reducible] def pullSurface {M : XManifold.{0} X x 2} (A : ExtendedXSurface X x)
    (f : M.XHomeomorph A.toXManifold) : ExtendedXSurface X x where
  toXManifold := M
  lagrangian := A.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
    (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(M.M, A.toXManifold.M)))
  isLagrangian := by
    rw [map_diffeomorph_eq_comap]
    exact isLagrangianB_comap_xHomeomorph f.symm A.isLagrangian

/-- The isomorphism from the pulled back surface. -/
def pullIso {M : XManifold.{0} X x 2} (A : ExtendedXSurface X x)
    (f : M.XHomeomorph A.toXManifold) : (pullSurface A f).Iso A :=
  ⟨f, rfl⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A filling of the surface `M`. -/
abbrev FillingOver (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    (M : XManifold.{0} X x 2) :=
  Σ P : Filling S φ, P.surface.XHomeomorph M

variable [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C} {D : k}
  {φ : FundamentalGroup.Concat X x ≃* G} {E : ExtendedHQFT X x k}

namespace PlainVectors

variable (V : PlainVectors S D φ E)

/-- The weight is not seen by the vectors. -/
def IsWeightFree : Prop :=
  ∀ (P : Filling S φ) (L : Submodule ℝ (singularCohomologyB ℝ P.surface.M ℝ 1))
    (hL : (toClosedSurface P.surface).IsLagrangianB L) (m n : ℤ),
    V.vec ⟨P, L, hL, m⟩ = V.vec ⟨P, L, hL, n⟩

/-- The vector of a filling of the surface under an extended X-surface. -/
def vecAt (A : ExtendedXSurface X x) (p : FillingOver S φ A.toXManifold) : E.space A :=
  E.act (pullIso A p.2)
    (V.vec ⟨p.1, (pullSurface A p.2).lagrangian, (pullSurface A p.2).isLagrangian, 0⟩)

variable {V} (hV : V.IsWeightFree)

include hV

/-- The vector of an extended filling, carried to a surface, is the vector of its filling. -/
theorem act_vec_eq (A : ExtendedXSurface X x) (P : ExtendedFilling S φ) (e : P.surface.Iso A) :
    E.act e (V.vec P) = V.vecAt A ⟨P.toFilling, e.toXHomeomorph⟩ := by
  obtain ⟨P, L, hL, n⟩ := P
  obtain ⟨e, he⟩ := e
  change P.surface.XHomeomorph A.toXManifold at e
  change (pullSurface A e).lagrangian = L at he
  subst he
  exact congrArg (E.act (pullIso A e)) (hV P _ _ n 0)

/-- An isomorphism carries the vectors to the vectors. -/
theorem act_vecAt {A B : ExtendedXSurface X x} (f : A.Iso B) (p : FillingOver S φ A.toXManifold) :
    E.act f (V.vecAt A p) = V.vecAt B ⟨p.1, p.2.trans f.toXHomeomorph⟩ :=
  (LinearEquiv.congr_fun (E.act_comp (pullIso A p.2) f (isoTrans (pullIso A p.2) f)
    fun _ => rfl) _).symm.trans (act_vec_eq hV B
      ⟨p.1, (pullSurface A p.2).lagrangian, (pullSurface A p.2).isLagrangian, 0⟩
      (isoTrans (pullIso A p.2) f))

/-- The vectors of fillings span the space of a surface. -/
theorem span_vecAt (A : ExtendedXSurface X x) :
    Submodule.span k (range (V.vecAt A)) = ⊤ := by
  refine top_le_iff.1 ((V.span A).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨P, e, rfl⟩
  exact Submodule.subset_span ⟨_, (act_vec_eq hV A P e).symm⟩

/-- Linear maps that agree on the vectors of fillings are equal. -/
theorem ext_vecAt {A : ExtendedXSurface X x} {N : Type*} [AddCommGroup N] [Module k N]
    {f g : E.space A →ₗ[k] N} (h : ∀ p, f (V.vecAt A p) = g (V.vecAt A p)) : f = g :=
  LinearMap.ext_on (span_vecAt hV A) (by rintro _ ⟨p, rfl⟩; exact h p)

omit hV in
/-- The vector of a disjoint union of fillings is the tensor product of their vectors. -/
theorem tensorIso_vecAt {A A' L : ExtendedXSurface X x} (De : A.DisjointUnion A' L)
    (p : FillingOver S φ A.toXManifold) (p' : FillingOver S φ A'.toXManifold) (Q : Filling S φ)
    (D₀ : XCobordism.DisjointUnion p.1.bare p'.1.bare Q.bare)
    (D₁ : XManifold.DisjointUnion p.1.surface p'.1.surface Q.surface)
    (F : p.1.GraphImage Q D₀.i) (F' : p'.1.GraphImage Q D₀.j)
    (hi : ∀ m, D₁.i m = D₀.base₁.i m) (hj : ∀ m, D₁.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index)) (h : Q.surface.XHomeomorph L.toXManifold)
    (hhi : ∀ m, h.toDiffeomorph (D₁.i m) = De.toDisjointUnion.i (p.2.toDiffeomorph m))
    (hhj : ∀ m, h.toDiffeomorph (D₁.j m) = De.toDisjointUnion.j (p'.2.toDiffeomorph m)) :
    E.tensorIso De (V.vecAt L ⟨Q, h⟩) = V.vecAt A p ⊗ₜ V.vecAt A' p' := by
  let PA : ExtendedFilling S φ :=
    ⟨p.1, (pullSurface A p.2).lagrangian, (pullSurface A p.2).isLagrangian, 0⟩
  let PA' : ExtendedFilling S φ :=
    ⟨p'.1, (pullSurface A' p'.2).lagrangian, (pullSurface A' p'.2).isLagrangian, 0⟩
  let QA : ExtendedFilling S φ :=
    ⟨Q, (pullSurface L h).lagrangian, (pullSurface L h).isLagrangian, 0⟩
  obtain ⟨⟨h', hh'⟩, hi', hj'⟩ :=
    exists_iso_of_unions (unionData PA.surface PA'.surface D₁) De (pullIso A p.2) (pullIso A' p'.2)
  obtain rfl : h' = h := xHomeomorph_ext fun m => by
    rcases (Set.ext_iff.1 D₁.isCompl_range.sup_eq_top m).2 trivial with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (hi' a).trans (hhi a).symm
    · exact (hj' a).trans (hhj a).symm
  let DA : PA.surface.DisjointUnion PA'.surface QA.surface := ⟨D₁, hh'⟩
  refine (LinearMap.congr_fun (E.tensorIso_natural DA De (pullIso A p.2) (pullIso A' p'.2)
    (pullIso L h') hhi hhj) (V.vec QA)).trans ?_
  show TensorProduct.map _ _ (E.tensorIso DA (V.vec QA)) = _
  rw [V.union PA PA' QA D₀ DA F F' hi hj hc (add_zero 0).symm]
  rfl

/-- A cobordism carries the vector of a filling to the vector of the glued filling. -/
theorem τ_vecAt (W : WeightedXCobordism X x) (P : Filling S φ)
    (f : P.surface.XHomeomorph W.toXCobordism.xBase₀) (Q : Filling S φ)
    (g : XCobordism.Gluing P.bare (W.toXCobordism.map (ContinuousMap.const X PUnit.unit) rfl)
      Q.bare (P.attachIso W.toXCobordism f))
    (e : W.toXCobordism.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀)
    (he : ∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) (hb : Function.Bijective F.index)
    (hmap : ∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) :
    E.τ W (V.vecAt W.base₀ ⟨P, f⟩) = V.vecAt W.base₁ ⟨Q, e.symm⟩ := by
  let PA : ExtendedFilling S φ :=
    ⟨P, (pullSurface W.base₀ f).lagrangian, (pullSurface W.base₀ f).isLagrangian, 0⟩
  let fA : PA.surface.Iso W.base₀ := pullIso W.base₀ f
  obtain ⟨β, hβ, -⟩ := PA.bare.isLagrangian₁
  let QA : ExtendedFilling S φ :=
    ⟨Q, W.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1
        (⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ :
          C(W.toXCobordism.xBase₁.M, Q.surface.M))),
      isLagrangianB_comap_xHomeomorph (M := W.toXCobordism.xBase₁) (N := Q.surface) e
        W.isLagrangian₁,
      PA.weight + W.weight - β.maslovIndexB PA.bare.pushLagrangian PA.bare.lagrangian₁
          (W.forgetTarget.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
            ⟨(PA.attachIso W fA).toXHomeomorph.toDiffeomorph,
              (PA.attachIso W fA).toXHomeomorph.toDiffeomorph.continuous⟩))⟩
  let eA : W.base₁.Iso QA.surface := ⟨e,
    Submodule.map_comap_eq_of_surjective (surjective_map_diffeomorph e.toDiffeomorph) _⟩
  have hgl : WeightedXCobordism.IsGluing PA.bare W.forgetTarget QA.bare (PA.attachIso W fA) g := by
    refine ⟨Submodule.map_bot _, ?_, β, hβ, rfl⟩
    have hc : (⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩ :
        C(W.toXCobordism.xBase₁.M, Q.surface.M)) =
          ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ :=
      ContinuousMap.ext fun m => (he m).symm
    exact (congrArg (fun c => Submodule.map (singularCohomologyB.map ℝ ℝ 1 c) QA.lagrangian)
      hc).trans eA.map_lagrangian
  refine Eq.trans ?_ (act_vec_eq hV W.base₁ QA (isoSymm eA))
  rw [act_symm_apply, LinearEquiv.eq_symm_apply]
  exact (V.glue PA W QA fA g eA F he hb hmap hgl).symm

end PlainVectors

/-- The combination of the vectors of fillings. -/
def PlainVectors.combination (V : PlainVectors S D φ E) (A : ExtendedXSurface X x) :
    (FillingOver S φ A.toXManifold →₀ k) →ₗ[k] E.space A :=
  Finsupp.linearCombination k (V.vecAt A)

namespace PlainVectors

variable {V : PlainVectors S D φ E} (hV : V.IsWeightFree)

include hV

omit hV in
/-- The combination of one filling. -/
theorem combination_single (A : ExtendedXSurface X x) (p : FillingOver S φ A.toXManifold) (r : k) :
    V.combination A (Finsupp.single p r) = r • V.vecAt A p :=
  Finsupp.linearCombination_single k r p

/-- Every vector is a combination of vectors of fillings. -/
theorem combination_surjective (A : ExtendedXSurface X x) :
    Function.Surjective (V.combination A) :=
  LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination k).trans (span_vecAt hV A))

/-- **Relations between vectors of fillings hold for every Lagrangian subspace.** -/
theorem combination_eq_zero (M : ExtendedXSurface X x)
    (L : Submodule ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1))
    (hL : (toClosedSurface M.toXManifold).IsLagrangianB L)
    (c : FillingOver S φ M.toXManifold →₀ k) (h : V.combination M c = 0) :
    V.combination ⟨M.toXManifold, L, hL⟩ c = 0 := by
  let B : ExtendedXSurface X x := ⟨M.toXManifold, L, hL⟩
  refine eq_zero_of_capPairing B E _ fun n z => ?_
  let pair : ∀ A : ExtendedXSurface X x, E.space A →ₗ[k]
      E.space (revSurface A) →ₗ[k] E.space (capW A n).base₁ := fun A =>
    LinearMap.compr₂ (TensorProduct.mk k _ _)
      (E.τ (capW A n) ∘ₗ
        (E.tensorIso (unionData A (revSurface A) (capUnion A.toXManifold))).symm.toLinearMap)
  show pair B (V.combination B c) z = 0
  have hz : pair B (V.combination B c) = 0 := ext_vecAt hV fun p' => by
    rw [LinearMap.zero_apply]
    have key : ((pair B).flip (V.vecAt (revSurface B) p') ∘ₗ V.combination B :
          (FillingOver S φ M.toXManifold →₀ k) →ₗ[k] E.space (capW M n).base₁) =
        (pair M).flip (V.vecAt (revSurface M) p') ∘ₗ V.combination M := by
      refine Finsupp.lhom_ext fun p r => ?_
      refine (congrArg ((pair B).flip (V.vecAt (revSurface B) p'))
        (combination_single (V := V) B p r)).trans (Eq.trans ?_
        (congrArg ((pair M).flip (V.vecAt (revSurface M) p'))
          (combination_single (V := V) M p r)).symm)
      rw [map_smul, map_smul]
      refine congrArg (HSMul.hSMul r) ?_
      obtain ⟨Q₀, D₀, D₁, F, F', hi, hj, hc⟩ := exists_filling_sum p.1 p'.1
      obtain ⟨h₀, hi₀, hj₀⟩ :=
        exists_xHomeomorph_of_unions D₁ (capUnion M.toXManifold) p.2 p'.2
      obtain ⟨Q, g, e, F₁, he, hb, hmap⟩ :=
        exists_filling_glued Q₀ (cap M.toXManifold.cylinderCobordism) h₀
      have hB : pair B (V.vecAt B p) (V.vecAt (revSurface B) p') =
          V.vecAt (capW B n).base₁ ⟨Q, e.symm⟩ := by
        refine (congrArg (E.τ (capW B n)) ?_).trans
          (τ_vecAt hV (capW B n) Q₀ h₀ Q g e F₁ he hb hmap)
        exact (LinearEquiv.symm_apply_eq _).2 (tensorIso_vecAt (V := V)
          (unionData B (revSurface B) (capUnion B.toXManifold)) p p' Q₀ D₀ D₁ F F' hi hj hc h₀
          hi₀ hj₀).symm
      have hM : pair M (V.vecAt M p) (V.vecAt (revSurface M) p') =
          V.vecAt (capW M n).base₁ ⟨Q, e.symm⟩ := by
        refine (congrArg (E.τ (capW M n)) ?_).trans
          (τ_vecAt hV (capW M n) Q₀ h₀ Q g e F₁ he hb hmap)
        exact (LinearEquiv.symm_apply_eq _).2 (tensorIso_vecAt (V := V)
          (unionData M (revSurface M) (capUnion M.toXManifold)) p p' Q₀ D₀ D₁ F F' hi hj hc h₀
          hi₀ hj₀).symm
      exact hB.trans hM.symm
    exact (LinearMap.congr_fun key c).trans
      ((congrArg ((pair M).flip (V.vecAt (revSurface M) p')) h).trans (map_zero _))
  exact LinearMap.congr_fun hz z

/-- Relations between vectors of fillings are carried by X-homeomorphisms of the surfaces. -/
theorem combination_mapDomain_eq_zero {A B : ExtendedXSurface X x}
    (f : A.toXManifold.XHomeomorph B.toXManifold) (c : FillingOver S φ A.toXManifold →₀ k)
    (h : V.combination A c = 0) :
    V.combination B (Finsupp.lmapDomain k k (fun p => ⟨p.1, p.2.trans f⟩) c) = 0 := by
  have key : (E.act (pullIso B f)).toLinearMap ∘ₗ V.combination (pullSurface B f) =
      V.combination B ∘ₗ Finsupp.lmapDomain k k (fun p => ⟨p.1, p.2.trans f⟩) :=
    Finsupp.lhom_ext fun p r => by
      refine (congrArg (E.act (pullIso B f)) (combination_single (pullSurface B f) p r)).trans
        (Eq.trans ?_ (congrArg (V.combination B) Finsupp.mapDomain_single).symm)
      rw [map_smul, act_vecAt hV (pullIso B f) p, combination_single]
      rfl
  exact (LinearMap.congr_fun key c).symm.trans ((congrArg (E.act (pullIso B f))
    (combination_eq_zero hV A _ (pullSurface B f).isLagrangian c h)).trans (map_zero _))

/-- The linear map between the spaces along an X-homeomorphism of the surfaces. -/
def transferMap {A B : ExtendedXSurface X x} (f : A.toXManifold.XHomeomorph B.toXManifold) :
    E.space A →ₗ[k] E.space B :=
  V.combination B ∘ₗ Finsupp.lmapDomain k k (fun p => ⟨p.1, p.2.trans f⟩) ∘ₗ
    (LinearMap.exists_rightInverse_of_surjective (V.combination A)
      (LinearMap.range_eq_top.2 (combination_surjective hV A))).choose

/-- The linear map carries vectors of fillings to vectors of fillings. -/
theorem transferMap_vecAt {A B : ExtendedXSurface X x}
    (f : A.toXManifold.XHomeomorph B.toXManifold) (p : FillingOver S φ A.toXManifold) :
    transferMap hV f (V.vecAt A p) = V.vecAt B ⟨p.1, p.2.trans f⟩ := by
  let s := LinearMap.exists_rightInverse_of_surjective (V.combination A)
    (LinearMap.range_eq_top.2 (combination_surjective hV A))
  have h : V.combination A (s.choose (V.vecAt A p) - Finsupp.single p 1) = 0 := by
    rw [map_sub, combination_single, one_smul]
    exact sub_eq_zero.2 (LinearMap.congr_fun s.choose_spec _)
  have h' := combination_mapDomain_eq_zero hV f _ h
  rw [map_sub, map_sub, sub_eq_zero, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, combination_single, one_smul] at h'
  exact h'

/-- An X-homeomorphism of the surfaces under two extended X-surfaces identifies their spaces. -/
def transfer {A B : ExtendedXSurface X x} (f : A.toXManifold.XHomeomorph B.toXManifold) :
    E.space A ≃ₗ[k] E.space B :=
  LinearEquiv.ofLinearMap (transferMap hV f) (transferMap hV f.symm)
    (ext_vecAt hV fun p => by
      rw [LinearMap.comp_apply, transferMap_vecAt, transferMap_vecAt, LinearMap.id_apply]
      exact congrArg (fun e => V.vecAt B ⟨p.1, e⟩)
        (xHomeomorph_ext fun m => f.toDiffeomorph.apply_symm_apply _))
    (ext_vecAt hV fun p => by
      rw [LinearMap.comp_apply, transferMap_vecAt, transferMap_vecAt, LinearMap.id_apply]
      exact congrArg (fun e => V.vecAt A ⟨p.1, e⟩)
        (xHomeomorph_ext fun m => f.toDiffeomorph.symm_apply_apply _))

/-- The identification carries vectors of fillings to vectors of fillings. -/
theorem transfer_vecAt {A B : ExtendedXSurface X x}
    (f : A.toXManifold.XHomeomorph B.toXManifold) (p : FillingOver S φ A.toXManifold) :
    transfer hV f (V.vecAt A p) = V.vecAt B ⟨p.1, p.2.trans f⟩ :=
  transferMap_vecAt hV f p

/-- Identifications compose. -/
theorem transfer_transfer {A B M : ExtendedXSurface X x}
    (f : A.toXManifold.XHomeomorph B.toXManifold) (g : B.toXManifold.XHomeomorph M.toXManifold)
    (h : A.toXManifold.XHomeomorph M.toXManifold)
    (hh : ∀ m, h.toDiffeomorph m = g.toDiffeomorph (f.toDiffeomorph m)) (a : E.space A) :
    transfer hV g (transfer hV f a) = transfer hV h a := by
  refine LinearMap.congr_fun (ext_vecAt hV (f := (transfer hV g).toLinearMap ∘ₗ
    (transfer hV f).toLinearMap) (g := (transfer hV h).toLinearMap) fun p => ?_) a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, transfer_vecAt]
  exact congrArg (fun e => V.vecAt M ⟨p.1, e⟩) (xHomeomorph_ext fun m => (hh _).symm)

/-- The identification along an isomorphism is its action. -/
theorem transfer_iso {A B : ExtendedXSurface X x} (f : A.Iso B) :
    transfer hV f.toXHomeomorph = E.act f :=
  LinearEquiv.toLinearMap_injective
    (ext_vecAt hV fun p => (transfer_vecAt hV _ p).trans (act_vecAt hV f p).symm)

/-- The identification along the identity of one extended surface is the identity. -/
theorem transfer_refl (A : ExtendedXSurface X x) (a : E.space A) :
    transfer hV (XManifold.XHomeomorph.refl A.toXManifold) a = a :=
  (LinearEquiv.congr_fun (transfer_iso hV (isoRefl A)) a).trans
    (act_eq_refl E (isoRefl A) (fun _ => rfl) a)

/-- Isotopic X-homeomorphisms give one identification. -/
theorem transfer_isotopic {A B : ExtendedXSurface X x}
    (f g : A.toXManifold.XHomeomorph B.toXManifold) (h : f.Isotopic g) :
    transfer hV f = transfer hV g := by
  obtain ⟨H, hH, h₀, h₁, hlevel⟩ := id h
  have hmap : singularCohomologyB.map ℝ ℝ 1 (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ :
        C(A.toXManifold.M, B.toXManifold.M)) =
      singularCohomologyB.map ℝ ℝ 1 ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ :=
    singularCohomologyB.map_eq_of_homotopic (R := ℝ) (A := ℝ) 1 (ContinuousMap.Homotopic.symm
      ⟨{ toFun := fun q => H (q.2, q.1)
         continuous_toFun := hH.comp continuous_swap
         map_zero_left := h₀
         map_one_left := h₁ }⟩)
  let g' : (pullSurface B f).Iso B := ⟨g, congrArg (fun u => Submodule.map u B.lagrangian) hmap⟩
  refine LinearEquiv.ext fun a => ?_
  let r : A.toXManifold.XHomeomorph (pullSurface B f).toXManifold :=
    XManifold.XHomeomorph.refl A.toXManifold
  rw [← transfer_transfer hV r (B := pullSurface B f) (pullIso B f).toXHomeomorph f (fun _ => rfl),
    ← transfer_transfer hV r (B := pullSurface B f) g'.toXHomeomorph g (fun _ => rfl),
    transfer_iso hV (pullIso B f), transfer_iso hV g',
    E.act_isotopic (pullIso B f) g' ⟨H, hH, h₀, h₁, hlevel⟩]

/-- The identification commutes with disjoint unions. -/
theorem transfer_tensorIso {A B L A' B' L' : ExtendedXSurface X x} (De : A.DisjointUnion B L)
    (De' : A'.DisjointUnion B' L') (f : A.toXManifold.XHomeomorph A'.toXManifold)
    (g : B.toXManifold.XHomeomorph B'.toXManifold) (h : L.toXManifold.XHomeomorph L'.toXManifold)
    (hi : ∀ m, h.toDiffeomorph (De.toDisjointUnion.i m) =
      De'.toDisjointUnion.i (f.toDiffeomorph m))
    (hj : ∀ m, h.toDiffeomorph (De.toDisjointUnion.j m) =
      De'.toDisjointUnion.j (g.toDiffeomorph m)) (z : E.space L) :
    E.tensorIso De' (transfer hV h z) =
      TensorProduct.map (transfer hV f).toLinearMap (transfer hV g).toLinearMap
        (E.tensorIso De z) := by
  have key : (E.tensorIso De').toLinearMap ∘ₗ (transfer hV h).toLinearMap ∘ₗ
      (E.tensorIso De).symm.toLinearMap =
        TensorProduct.map (transfer hV f).toLinearMap (transfer hV g).toLinearMap := by
    refine TensorProduct.ext (ext_vecAt hV fun p => ext_vecAt hV fun p' => ?_)
    obtain ⟨Q₀, D₀, D₁, F, F', hDi, hDj, hc⟩ := exists_filling_sum p.1 p'.1
    obtain ⟨h₀, hi₀, hj₀⟩ := exists_xHomeomorph_of_unions D₁ De.toDisjointUnion p.2 p'.2
    have e₁ := tensorIso_vecAt (V := V) De p p' Q₀ D₀ D₁ F F' hDi hDj hc h₀ hi₀ hj₀
    show E.tensorIso De' (transfer hV h ((E.tensorIso De).symm (V.vecAt A p ⊗ₜ V.vecAt B p'))) =
      transfer hV f (V.vecAt A p) ⊗ₜ transfer hV g (V.vecAt B p')
    rw [← e₁, LinearEquiv.symm_apply_apply, transfer_vecAt, transfer_vecAt, transfer_vecAt]
    exact tensorIso_vecAt (V := V) De' ⟨p.1, p.2.trans f⟩ ⟨p'.1, p'.2.trans g⟩ Q₀ D₀ D₁ F F' hDi hDj hc
      (h₀.trans h) (fun m => (congrArg h.toDiffeomorph (hi₀ m)).trans (hi _))
      fun m => (congrArg h.toDiffeomorph (hj₀ m)).trans (hj _)
  have h' := LinearMap.congr_fun key (E.tensorIso De z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h'
  exact h'

/-- The identification commutes with the cobordism maps of one cobordism with two extensions. -/
theorem transfer_τ_same (W : WeightedXCobordism X x)
    (L₀ : Submodule ℝ (singularCohomologyB ℝ W.toXCobordism.xBase₀.M ℝ 1))
    (h₀ : (toClosedSurface W.toXCobordism.xBase₀).IsLagrangianB L₀)
    (L₁ : Submodule ℝ (singularCohomologyB ℝ W.toXCobordism.xBase₁.M ℝ 1))
    (h₁ : (toClosedSurface W.toXCobordism.xBase₁).IsLagrangianB L₁) (n : ℤ)
    (z : E.space W.base₀) :
    E.τ ⟨W.toXCobordism, L₀, h₀, L₁, h₁, n⟩
        (transfer hV (A := W.base₀)
          (B := (WeightedXCobordism.mk W.toXCobordism L₀ h₀ L₁ h₁ n).base₀)
          (XManifold.XHomeomorph.refl W.toXCobordism.xBase₀) z) =
      transfer hV (A := W.base₁)
        (B := (WeightedXCobordism.mk W.toXCobordism L₀ h₀ L₁ h₁ n).base₁)
        (XManifold.XHomeomorph.refl W.toXCobordism.xBase₁) (E.τ W z) := by
  let W' : WeightedXCobordism X x := ⟨W.toXCobordism, L₀, h₀, L₁, h₁, n⟩
  let r₀ : W.base₀.toXManifold.XHomeomorph W'.base₀.toXManifold :=
    XManifold.XHomeomorph.refl W.toXCobordism.xBase₀
  let r₁ : W.base₁.toXManifold.XHomeomorph W'.base₁.toXManifold :=
    XManifold.XHomeomorph.refl W.toXCobordism.xBase₁
  show ((E.τ W' ∘ₗ (transfer hV r₀).toLinearMap) : E.space W.base₀ →ₗ[k] E.space W'.base₁) z =
    ((transfer hV r₁).toLinearMap ∘ₗ E.τ W) z
  refine LinearMap.congr_fun (ext_vecAt hV fun p => ?_) z
  obtain ⟨Q, g, e, F, he, hb, hmap⟩ := exists_filling_glued p.1 W.toXCobordism p.2
  refine (congrArg (E.τ W') ((transfer_vecAt hV r₀ p).trans
    (congrArg (fun e => V.vecAt W'.base₀ ⟨p.1, e⟩) (xHomeomorph_ext fun _ => rfl)))).trans ?_
  refine (τ_vecAt hV W' p.1 p.2 Q g e F he hb hmap).trans (Eq.symm ?_)
  refine (congrArg (transfer hV r₁) (τ_vecAt hV W p.1 p.2 Q g e F he hb hmap)).trans ?_
  exact (transfer_vecAt hV r₁ _).trans
    (congrArg (fun e => V.vecAt W'.base₁ ⟨Q, e⟩) (xHomeomorph_ext fun _ => rfl))

/-- **The identification commutes with the cobordism maps.** -/
theorem transfer_τ {W W' : WeightedXCobordism X x}
    (F : W.toXCobordism.XHomeomorph W'.toXCobordism) (z : E.space W.base₀) :
    E.τ W' (transfer hV (A := W.base₀) (B := W'.base₀) F.base₀ z) =
      transfer hV (A := W.base₁) (B := W'.base₁) F.base₁ (E.τ W z) := by
  let W'' : WeightedXCobordism X x :=
    ⟨W.toXCobordism, (pullSurface W'.base₀ F.base₀).lagrangian,
      (pullSurface W'.base₀ F.base₀).isLagrangian, (pullSurface W'.base₁ F.base₁).lagrangian,
      (pullSurface W'.base₁ F.base₁).isLagrangian, W'.weight⟩
  let F' : W''.Iso W' := ⟨F, rfl, rfl, rfl⟩
  let r₀ : W.base₀.toXManifold.XHomeomorph W''.base₀.toXManifold :=
    XManifold.XHomeomorph.refl W.toXCobordism.xBase₀
  let r₁ : W.base₁.toXManifold.XHomeomorph W''.base₁.toXManifold :=
    XManifold.XHomeomorph.refl W.toXCobordism.xBase₁
  rw [← transfer_transfer hV r₀ F'.base₀.toXHomeomorph F.base₀ (fun _ => rfl),
    transfer_iso hV F'.base₀,
    ← transfer_transfer hV r₁ F'.base₁.toXHomeomorph F.base₁ (fun _ => rfl),
    transfer_iso hV F'.base₁]
  exact (LinearMap.congr_fun (E.τ_natural F') _).trans (congrArg (E.act F'.base₁)
    (transfer_τ_same hV W _ (pullSurface W'.base₀ F.base₀).isLagrangian _
      (pullSurface W'.base₁ F.base₁).isLagrangian W'.weight z))

/-- On empty surfaces the identification is the identity of the ground ring. -/
theorem transfer_unitIso {A B : ExtendedXSurface X x}
    (f : A.toXManifold.XHomeomorph B.toXManifold) (hA : IsEmpty A.toXManifold.M)
    (hB : IsEmpty B.toXManifold.M) (a : E.space A) :
    E.unitIso B hB (transfer hV f a) = E.unitIso A hA a := by
  have : Subsingleton (singularCohomologyB ℝ A.toXManifold.M ℝ 1) :=
    subsingleton_singularCohomology_of_subsingleton ℝ A.toXManifold.M ℝ one_ne_zero
  let f' : A.Iso B := ⟨f, Subsingleton.elim _ _⟩
  rw [show transfer hV f = E.act f' from transfer_iso hV f']
  exact unitIso_act E f' hA hB a

end PlainVectors

end ShortProofs.SurgeryHQFT

end
