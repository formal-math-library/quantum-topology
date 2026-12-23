/-
A field theory with links on bordisms with p₁-structure from one on bordisms with weights.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.Lemmas.Bordism.P1.LinkTQFT
import Canon.Lemmas.Bordism.P1.Scalars
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Lemmas.Links2.FramedLink.Image
import Canon.Lemmas.Skein.ComponentCountUnion

/-!
# From weights to `p₁`-structures, with framed links

A field theory with framed links on surfaces with Lagrangian subspaces and bordisms with weights,
where a weight acts by a power of one number `lam`, and scalars `BordismB.P1Scalars lam` on bordisms
with `p₁`-structure give a field theory with framed links on bordisms with `p₁`-structure.

## Main definitions

* `BordismB.ExtendedLinkTQFT.IsWeightScalar`: the weights act by the powers of a number.
* `BordismB.P1Scalars.Marking`: vector spaces of the surfaces with `p₁`-structure that are
  identified with those of the given theory.
* `BordismB.P1Scalars.Marking.theory`: the theory on these spaces.
-/

open scoped Manifold ContDiff TensorProduct
open Manifold BordismB.ClosedOrientedManifold

noncomputable section

namespace BordismB

/-- Framed links in the two pieces of a gluing together are a framed link of the gluing. -/
theorem IsGluing.exists_framedLink {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (K₁ : Skein.FramedLink (𝓡∂ (2 + 1)) W₁.carrier)
    (K₂ : Skein.FramedLink (𝓡∂ (2 + 1)) W₂.carrier) :
    ∃ K : Skein.FramedLink (𝓡∂ (2 + 1)) X.carrier,
      (K : Set X.carrier) = j₁ '' (K₁ : Set W₁.carrier) ∪ j₂ '' (K₂ : Set W₂.carrier) := by
  have key : ∀ {M N : ClosedOrientedManifold 2} (W : BordismB M N) (w : W.carrier),
      (𝓡∂ (2 + 1)).IsInteriorPoint w →
        w ∉ W.inCollar '' {p | p.1.1 0 = 0} ∪ W.outCollar '' {p | p.1.1 0 = 0} :=
    fun W w hw hb => ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw
      (W.boundary_eq.ge hb)
  obtain ⟨n, b, hb, hK⟩ := Published2.exists_bands_union_image K₁ K₂ h.injective_left
    (fun w hw => h.isLocalDiffeomorphAt_left w fun hs => key W₁ w hw (Or.inr hs)) h.injective_right
    (fun w hw => h.isLocalDiffeomorphAt_right w fun hs => key W₂ w hw (Or.inl hs))
    (h.disjoint_image_framedLink K₁ K₂)
  exact ⟨⟨_, n, b, hb, hK⟩, rfl⟩

/-- The surface with the Lagrangian subspace `L` in place of the `p₁`-structure. -/
abbrev P1Surface.ext (S : P1Surface) (L : S.manifold.Lagr) : ExtendedSurface :=
  ⟨S.manifold, L.1, L.2⟩

/-- The direct sum of two Lagrangian subspaces, for a disjoint union with `p₁`-structure. -/
def P1Surface.lagrSum {S S' : P1Surface} (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) :
    (S.sum S').manifold.Lagr :=
  L.sum L'

open P1Surface (lagrSum)

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- Weights act by the powers of `lam`. -/
def ExtendedLinkTQFT.IsWeightScalar (Z : ExtendedLinkTQFT V) (lam : ℂ) : Prop :=
  ∀ {S T : ExtendedSurface} (W : ExtendedBordismB S T)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier),
    Z.linkMap W K = lam ^ W.weight • Z.linkMap ⟨W.toBordismB, 0⟩ K

namespace P1Scalars

variable {lam : ℂ} (C : P1Scalars lam) (Z : ExtendedLinkTQFT V) {S T S' T' U : P1Surface}

/-- The map of a bordism with a link between the spaces for two Lagrangian subspaces. -/
def linkPhi (W : P1Cobordism S T) (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier)
    (L : S.manifold.Lagr) (M : T.manifold.Lagr) : V (S.ext L) →ₗ[ℂ] V (T.ext M) :=
  C.c W L M • Z.linkMap (W.ext L M 0) K

/-- The product cylinder gives the identity. -/
theorem linkPhi_cylinder (L : S.manifold.Lagr) :
    C.linkPhi Z (P1Cobordism.cylinder S) ∅ L L = LinearMap.id := by
  rw [linkPhi, C.cylinder, one_smul]
  exact (Z.linkMap_empty _).trans (Z.map_cylinder (S.ext L))

/-- The isomorphism for a disjoint union with the direct sum of the Lagrangian subspaces. -/
def linkUnion (S S' : P1Surface) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) :
    V (S.ext L) ⊗[ℂ] V (S'.ext L') ≃ₗ[ℂ] V ((S.sum S').ext (lagrSum L L')) :=
  (Z.tensor (S.ext L) (S'.ext L')).trans
    (LinearEquiv.smulOfNeZero ℂ _ (C.v S S' L L') (C.v_ne_zero S S' L L'))

/-- It is that of the theory, times a scalar. -/
theorem linkUnion_apply (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) (t) :
    C.linkUnion Z S S' L L' t = C.v S S' L L' • Z.tensor (S.ext L) (S'.ext L') t := rfl

/-- A scalar comes out of the first factor. -/
theorem linkUnion_smul_left (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) (a : ℂ)
    (x : V (S.ext L)) (y : V (S'.ext L')) : C.linkUnion Z S S' L L' ((a • x) ⊗ₜ[ℂ] y) =
      (C.v S S' L L' * a) • Z.tensor (S.ext L) (S'.ext L') (x ⊗ₜ[ℂ] y) := by
  rw [linkUnion_apply, ← TensorProduct.smul_tmul', map_smul, smul_smul]

/-- A scalar comes out of the second factor. -/
theorem linkUnion_smul_right (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) (a : ℂ)
    (x : V (S.ext L)) (y : V (S'.ext L')) : C.linkUnion Z S S' L L' (x ⊗ₜ[ℂ] (a • y)) =
      (C.v S S' L L' * a) • Z.tensor (S.ext L) (S'.ext L') (x ⊗ₜ[ℂ] y) := by
  rw [linkUnion_apply, TensorProduct.tmul_smul, map_smul, smul_smul]

/-- The map of a disjoint union is the tensor product. -/
theorem linkPhi_linkUnion {W : P1Cobordism S T} {W' : P1Cobordism S' T'}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier}
    {K' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.bordism.carrier}
    {K'' : Skein.FramedLink (𝓡∂ (2 + 1)) (W.sum W').bordism.carrier}
    (hK : (K'' : Set (W.sum W').bordism.carrier) =
      Sum.inl '' (K : Set W.bordism.carrier) ∪ Sum.inr '' (K' : Set W'.bordism.carrier))
    (L L' M M') (x : V (S.ext L)) (y : V (S'.ext L')) :
    C.linkPhi Z (W.sum W') K'' (lagrSum L L') (lagrSum M M') (C.linkUnion Z S S' L L' (x ⊗ₜ[ℂ] y)) =
      C.linkUnion Z T T' M M' (C.linkPhi Z W K L M x ⊗ₜ[ℂ] C.linkPhi Z W' K' L' M' y) := by
  have e := Z.linkMap_sum (W.ext L M 0) K (W'.ext L' M' 0) K' K'' hK x y
  refine (LinearMap.map_smul (C.linkPhi Z _ _ _ _) (C.v S S' L L') _).trans ((smul_smul _ _ _).trans
    ((congrArg₂ (· • ·) ((mul_comm _ _).trans (C.sum W W' L L' M M')) e).trans ?_))
  refine Eq.trans ?_ (congrArg (C.linkUnion Z T T' M M')
    (TensorProduct.smul_tmul_smul (C.c W L M) (C.c W' L' M') (Z.linkMap (W.ext L M 0) K x)
      (Z.linkMap (W'.ext L' M' 0) K' y))).symm
  rw [map_smul]
  exact mul_smul _ _ _

/-- Bordisms with links have the same map if a diffeomorphism carries one to the other. -/
theorem linkPhi_congr {W W' : P1Cobordism S T}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier}
    {K' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.bordism.carrier}
    (ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier)
    (hψ : W.bordism.orientation.Preserves W'.bordism.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.manifold.carrier, p.1.1 0 < ε →
      ψ (W.bordism.inCollar p) = W'.bordism.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.manifold.carrier, p.1.1 0 < ε →
      ψ (W.bordism.outCollar p) = W'.bordism.outCollar p)
    (hp : ∃ φ : P1Structure W.bordism.orientation 0,
      (∀ (x : W.bordism.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x),
        φ.toFun x u = W'.p1Structure.toFun (ψ x) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) ψ x u.2)) ∧
      W.p1Structure.Homotopic φ)
    (hK : (K' : Set W'.bordism.carrier) = ψ '' (K : Set W.bordism.carrier)) (L M) :
    C.linkPhi Z W K L M = C.linkPhi Z W' K' L M := by
  rw [linkPhi, linkPhi, C.congr ⟨ψ, hψ, hin, hout, hp⟩]
  exact congrArg _ (Z.linkMap_congr (W.ext L M 0) (W'.ext L M 0) K K' ψ hψ hin hout rfl hK)

/-- Equivalent bordisms have the same map, with no link in them. -/
theorem linkPhi_empty_congr {W W' : P1Cobordism S T} (h : W.Equiv W') (L M) :
    C.linkPhi Z W ∅ L M = C.linkPhi Z W' ∅ L M := by
  obtain ⟨ψ, hψ, hin, hout, hp⟩ := h
  exact C.linkPhi_congr Z ψ hψ hin hout hp (Set.image_empty _).symm L M

/-- The map of a bordism from a disjoint union, with no link in it. -/
theorem linkPhi_linkUnion_apply (W : P1Cobordism (S.sum S') T) (L : S.manifold.Lagr)
    (L' : S'.manifold.Lagr) (M : T.manifold.Lagr) (t : V (S.ext L) ⊗[ℂ] V (S'.ext L')) :
    C.linkPhi Z W ∅ (lagrSum L L') M (C.linkUnion Z S S' L L' t) =
      (C.c W (lagrSum L L') M * C.v S S' L L') •
        Z.map (W.ext (lagrSum L L') M 0) (Z.tensor (S.ext L) (S'.ext L') t) := by
  refine (LinearMap.map_smul (C.linkPhi Z W ∅ _ M) (C.v S S' L L') _).trans
    ((smul_smul _ _ _).trans (congrArg₂ (· • ·) (mul_comm _ _) ?_))
  exact LinearMap.congr_fun (Z.linkMap_empty (W.ext (lagrSum L L') M 0)) _

variable {Z} (hZ : Z.IsWeightScalar lam)

include hZ

/-- The map of a gluing is the composition. -/
theorem linkPhi_gluing {W₁ : P1Cobordism S T} {W₂ : P1Cobordism T U} {X : P1Cobordism S U} {j₁ j₂}
    (h : W₁.IsGluing W₂ X j₁ j₂) {K₁ : Skein.FramedLink (𝓡∂ (2 + 1)) W₁.bordism.carrier}
    {K₂ : Skein.FramedLink (𝓡∂ (2 + 1)) W₂.bordism.carrier}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) X.bordism.carrier}
    (hK : (K : Set X.bordism.carrier) =
      j₁ '' (K₁ : Set W₁.bordism.carrier) ∪ j₂ '' (K₂ : Set W₂.bordism.carrier))
    (L : S.manifold.Lagr) (M : T.manifold.Lagr) (N : U.manifold.Lagr) :
    C.linkPhi Z X K L N = C.linkPhi Z W₂ K₂ M N ∘ₗ C.linkPhi Z W₁ K₁ L M := by
  obtain ⟨β, hβ, -⟩ := M.2
  let n : ℤ := 0 + 0 - β.maslovIndexB (W₁.bordism.pushLagrangian L.1) M.1
    (W₂.bordism.pullLagrangian N.1)
  have hg : (W₁.ext L M 0).IsGluing (W₂.ext M N 0) (X.ext L N n) j₁ j₂ := ⟨h.1, β, hβ, rfl⟩
  have e := Z.linkMap_gluing (W₁.ext L M 0) K₁ (W₂.ext M N 0) K₂ (X.ext L N n) K j₁ j₂ hg hK
  rw [linkPhi, linkPhi, linkPhi, C.gluing ⟨j₁, j₂, h, hg⟩, LinearMap.comp_smul,
    LinearMap.smul_comp, ← e, smul_smul, mul_smul]
  exact congrArg _ (hZ (X.ext L N n) K).symm

/-- A cylinder glued to the incoming end changes the Lagrangian subspace. -/
theorem linkPhi_comp_cylinder (W : P1Cobordism S T)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier) (L L' M) :
    C.linkPhi Z W K L' M ∘ₗ C.linkPhi Z (P1Cobordism.cylinder S) ∅ L L' = C.linkPhi Z W K L M := by
  obtain ⟨X, j₁, j₂, h⟩ := P1CobordismClass.exists_isGluing (P1Cobordism.cylinder S) W
  obtain ⟨K', hK'⟩ := h.1.exists_framedLink ∅ K
  rw [← C.linkPhi_gluing hZ h hK', C.linkPhi_gluing hZ h hK' L L M, linkPhi_cylinder,
    LinearMap.comp_id]

/-- A cylinder glued to the outgoing end changes the Lagrangian subspace. -/
theorem cylinder_comp_linkPhi (W : P1Cobordism S T)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier) (L M M') :
    C.linkPhi Z (P1Cobordism.cylinder T) ∅ M M' ∘ₗ C.linkPhi Z W K L M = C.linkPhi Z W K L M' := by
  obtain ⟨X, j₁, j₂, h⟩ := P1CobordismClass.exists_isGluing W (P1Cobordism.cylinder T)
  obtain ⟨K', hK'⟩ := h.1.exists_framedLink K ∅
  rw [← C.linkPhi_gluing hZ h hK', C.linkPhi_gluing hZ h hK' L M' M', linkPhi_cylinder,
    LinearMap.id_comp]

end P1Scalars

/-! ### The theory -/

variable {lam : ℂ} {C : P1Scalars lam} {Z : ExtendedLinkTQFT V} {S T S' T' S'' : P1Surface}
  {Q : P1Surface → Type*} [∀ S, AddCommGroup (Q S)] [∀ S, Module ℂ (Q S)]

/-- The spaces `Q S` are identified with those of the theory `Z` for all Lagrangian subspaces, and
the cylinders change the subspace. -/
structure P1Scalars.Marking (C : P1Scalars lam) (Z : ExtendedLinkTQFT V) (Q : P1Surface → Type*)
    [∀ S, AddCommGroup (Q S)] [∀ S, Module ℂ (Q S)] where
  /-- The identification for the Lagrangian subspace `L`. -/
  equiv : ∀ (S : P1Surface) (L : S.manifold.Lagr), Q S ≃ₗ[ℂ] V (S.ext L)
  /-- A change of the subspace is the map of the product cylinder. -/
  equiv_eq : ∀ (S : P1Surface) (L L' : S.manifold.Lagr) (x : Q S),
    equiv S L' x = C.linkPhi Z (P1Cobordism.cylinder S) ∅ L L' (equiv S L x)

namespace P1Scalars.Marking

/-- A Lagrangian subspace of the first cohomology of a surface. -/
def lagr (S : P1Surface) : S.manifold.Lagr :=
  ⟨_, (Published2.ExtendedSurface.exists_isLagrangianB S.manifold).choose_spec⟩

variable (e : C.Marking Z Q) (hZ : Z.IsWeightScalar lam)

/-- The map of a bordism with a link. -/
def map (W : P1Cobordism S T) (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier) :
    Q S →ₗ[ℂ] Q T :=
  (e.equiv T (lagr T)).symm.toLinearMap ∘ₗ C.linkPhi Z W K (lagr S) (lagr T) ∘ₗ
    (e.equiv S (lagr S)).toLinearMap

include hZ in
/-- It can be read in all Lagrangian subspaces. -/
theorem equiv_map (W : P1Cobordism S T) (K : Skein.FramedLink (𝓡∂ (2 + 1)) W.bordism.carrier) (L M)
    (x : Q S) : e.equiv T M (e.map W K x) = C.linkPhi Z W K L M (e.equiv S L x) := by
  rw [e.equiv_eq T (lagr T) M, map, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, e.equiv_eq S (lagr S) L]
  exact (LinearMap.congr_fun (C.cylinder_comp_linkPhi hZ W K _ _ M) _).trans
    (LinearMap.congr_fun (C.linkPhi_comp_cylinder hZ W K _ L M) _).symm

/-- The isomorphism for a disjoint union. -/
def tensor (S S' : P1Surface) : Q S ⊗[ℂ] Q S' ≃ₗ[ℂ] Q (S.sum S') :=
  (TensorProduct.congr (e.equiv S (lagr S)) (e.equiv S' (lagr S'))).trans
    ((C.linkUnion Z S S' (lagr S) (lagr S')).trans
      (e.equiv (S.sum S') (lagrSum (lagr S) (lagr S'))).symm)

/-- It can be read in all Lagrangian subspaces. -/
theorem equiv_tensor (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) (x : Q S) (y : Q S') :
    e.equiv (S.sum S') (lagrSum L L') (e.tensor S S' (x ⊗ₜ[ℂ] y)) =
      C.linkUnion Z S S' L L' (e.equiv S L x ⊗ₜ[ℂ] e.equiv S' L' y) := by
  have h : e.equiv (S.sum S') (lagrSum (lagr S) (lagr S')) (e.tensor S S' (x ⊗ₜ[ℂ] y)) =
      C.linkUnion Z S S' (lagr S) (lagr S') (e.equiv S (lagr S) x ⊗ₜ[ℂ] e.equiv S' (lagr S') y) :=
    LinearEquiv.apply_symm_apply _ _
  rw [e.equiv_eq (S.sum S') (lagrSum (lagr S) (lagr S')) (lagrSum L L'), h,
    ← C.linkPhi_empty_congr Z (P1Cobordism.cylinder_sum_equiv S S'), e.equiv_eq S (lagr S) L,
    e.equiv_eq S' (lagr S') L']
  exact C.linkPhi_linkUnion Z ((Set.union_self _).symm.trans
    (congrArg₂ (· ∪ ·) (Set.image_empty _).symm (Set.image_empty _).symm)) _ _ _ _ _ _

/-- The isomorphism for the surface without points. -/
def unit : Q P1Surface.empty ≃ₗ[ℂ] ℂ :=
  (e.equiv P1Surface.empty emptyLagr).trans Z.unit

/-- **The theory on bordisms with `p₁`-structure.** -/
def theory : P1LinkTQFT Q where
  map := e.map
  tensor := e.tensor
  unit := e.unit
  map_congr W W' K K' ψ hψ hin hout hp hK := by
    rw [map, map, C.linkPhi_congr Z ψ hψ hin hout hp hK]
  map_gluing W₁ K₁ W₂ K₂ X K j₁ j₂ h hK := by
    refine LinearMap.ext fun x => (e.equiv _ (lagr _)).injective ?_
    refine (e.equiv_map hZ X K (lagr _) _ x).trans
      ((LinearMap.congr_fun (C.linkPhi_gluing hZ h hK _ (lagr _) _) _).trans ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e.equiv_map hZ W₂ K₂ (lagr _),
      e.equiv_map hZ W₁ K₁ (lagr _)]
  map_cylinder S := by
    refine LinearMap.ext fun x => (e.equiv _ (lagr _)).injective ?_
    rw [e.equiv_map hZ _ _ (lagr _), linkPhi_cylinder]
    rfl
  map_sum W K W' K' K'' hK x y := by
    refine (e.equiv _ (lagrSum (lagr _) (lagr _))).injective ?_
    rw [e.equiv_map hZ _ _ (lagrSum (lagr _) (lagr _)), e.equiv_tensor, e.equiv_tensor,
      e.equiv_map hZ _ _ (lagr _), e.equiv_map hZ _ _ (lagr _)]
    exact C.linkPhi_linkUnion Z hK _ _ _ _ _ _
  map_associator S S' S'' x y z := by
    refine (e.equiv _ (lagrSum (lagr S) (lagrSum (lagr S') (lagr S'')))).injective ?_
    rw [e.equiv_map hZ _ _ (lagrSum (lagrSum (lagr S) (lagr S')) (lagr S'')), e.equiv_tensor,
      e.equiv_tensor, e.equiv_tensor, e.equiv_tensor]
    have h₁ : ∀ (L L' L'') (x : V (S.ext L)) (y : V (S'.ext L')) (z : V (S''.ext L'')),
        C.linkUnion Z (S.sum S') S'' (lagrSum L L') L''
          (C.linkUnion Z S S' L L' (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
        (C.v (S.sum S') S'' (lagrSum L L') L'' * C.v S S' L L') •
          Z.tensor ((S.sum S').ext (lagrSum L L')) (S''.ext L'')
            (Z.tensor (S.ext L) (S'.ext L') (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) :=
      fun _ _ _ _ _ z => C.linkUnion_smul_left Z _ _ _ _ z
    have h₂ : ∀ (L L' L'') (x : V (S.ext L)) (y : V (S'.ext L')) (z : V (S''.ext L'')),
        C.linkUnion Z S (S'.sum S'') L (lagrSum L' L'')
          (x ⊗ₜ[ℂ] C.linkUnion Z S' S'' L' L'' (y ⊗ₜ[ℂ] z)) =
        (C.v S (S'.sum S'') L (lagrSum L' L'') * C.v S' S'' L' L'') •
          Z.tensor (S.ext L) ((S'.sum S'').ext (lagrSum L' L''))
            (x ⊗ₜ[ℂ] Z.tensor (S'.ext L') (S''.ext L'') (y ⊗ₜ[ℂ] z)) :=
      fun _ _ _ x _ _ => C.linkUnion_smul_right Z _ _ _ x _
    rw [h₁, h₂]
    refine (LinearMap.map_smul (C.linkPhi Z _ _ _ _) _ _).trans ((smul_smul _ _ _).trans ?_)
    rw [mul_comm]
    exact congrArg₂ (· • ·) (C.sumAssoc S S' S'' _ _ _) ((LinearMap.congr_fun (Z.linkMap_empty _)
      _).trans (Z.map_associator (S.ext (lagr S)) (S'.ext (lagr S')) (S''.ext (lagr S'')) _ _ _))
  map_leftUnitor S v x := by
    refine (e.equiv _ (lagr S)).injective ?_
    rw [e.equiv_map hZ _ _ (lagrSum emptyLagr (lagr S)), e.equiv_tensor, linkPhi_linkUnion_apply,
      map_smul]
    exact (congrArg₂ (· • ·) (C.emptySum S _) (Z.map_leftUnitor (S.ext (lagr S)) _ _)).trans
      (one_smul _ _)
  map_rightUnitor S x v := by
    refine (e.equiv _ (lagr S)).injective ?_
    rw [e.equiv_map hZ _ _ (lagrSum (lagr S) emptyLagr), e.equiv_tensor, linkPhi_linkUnion_apply,
      map_smul]
    exact (congrArg₂ (· • ·) (C.sumEmpty S _) (Z.map_rightUnitor (S.ext (lagr S)) _ _)).trans
      (one_smul _ _)
  map_braiding S S' x y := by
    refine (e.equiv _ (lagrSum (lagr S') (lagr S))).injective ?_
    rw [e.equiv_map hZ _ _ (lagrSum (lagr S) (lagr S')), e.equiv_tensor, e.equiv_tensor,
      linkPhi_linkUnion_apply]
    exact congrArg₂ (· • ·) (C.sumComm S S' _ _)
      (Z.map_braiding (S.ext (lagr S)) (S'.ext (lagr S')) _ _)

end P1Scalars.Marking

end BordismB

end
