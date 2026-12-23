/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.GroupRestriction
import Canon.KTheory.TwistedPullback.Untwisted
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.FrameCharacters
import Canon.Lemmas.KTheory.FredholmSections
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.KTheory.RestrictionLaws
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pullback
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for `Canon.KTheory.GroupRestriction`

Restriction takes characters to characters, and is functorial; the product of two classes is their
exterior product restricted to the diagonal.  The twisting of the Pauli matrices, which comes from
no representation of the four-group, comes from one when it is read for a factor.

Restriction and pull-back of twisted classes are functorial, invariant under homotopy and commute
with Bott periodicity.  Every pull-back along a map of twistings factors through the pull-back
`f^*τ`.  For untwisted classes, given by matrices of functions on compactifications, pull-back along
`f` is composition with `f`, and the class of a representation is pulled back to that of the
representation, restricted to the group that acts.  The class of a section of Fredholm operators is
pulled back to that of the composite.
-/

noncomputable section

namespace KTheory.GroupRestrictionSanity

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

open Matrix equivariantK0 CompactOperatorBundle

/-! ### Restriction -/

section restrict

variable {G'' G' G : Type*} [Group G''] [Group G'] [Group G] [TopologicalSpace G'']
  [TopologicalSpace G'] [TopologicalSpace G]

/-- A restricted class of scalar representations, among those of `G'`. -/
def scalarRestrict (φ : G' →ₜ* G) :
    equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+ equivariantK0 (1 : G' →* (ℂ →ₐ[ℂ] ℂ)) :=
  (equivariantK0.map (AlgHom.id ℂ ℂ) fun _ _ => rfl).comp (restrict φ)

/-- The character of a restricted class at `g` is the character at `φ g`. -/
theorem character_restrict (φ : G' →ₜ* G) (g : G') (x : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    character g (scalarRestrict φ x) = character (φ g) x := by
  have key : (character g).comp (scalarRestrict φ) = character (φ g) := hom_ext fun P => by
    rw [AddMonoidHom.comp_apply, scalarRestrict, AddMonoidHom.comp_apply, restrict_of, map_of,
      character_of, character_of]
    rfl
  exact DFunLike.congr_fun key x

variable {R S D : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S] [Semiring D]
  [Algebra ℂ D] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (x : equivariantK0 α) : restrict (ContinuousMonoidHom.id G) x = x :=
  equivariantK0.restrict_id x

/-- Restricted along the identity, a class is mapped to itself by the identity of the ring. -/
theorem map_restrict_id (x : equivariantK0 α) :
    equivariantK0.map (β := α) (AlgHom.id ℂ R) (fun _ _ => rfl)
      (restrict (ContinuousMonoidHom.id G) x) = x := by
  have key : (equivariantK0.map (β := α) (AlgHom.id ℂ R) (fun _ _ => rfl)).comp
      (restrict (ContinuousMonoidHom.id G)) = AddMonoidHom.id (equivariantK0 α) :=
    hom_ext fun P => by
      exact (congrArg _ (restrict_of _ P)).trans (map_of _ _ _)
  exact DFunLike.congr_fun key x

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restrict_comp (φ : G' →ₜ* G) (ψ : G'' →ₜ* G') (x : equivariantK0 α) :
    restrict (φ.comp ψ) x = restrict ψ (restrict φ x) :=
  (equivariantK0.restrict_restrict φ ψ x).symm

/-- The exterior product of two classes, one for each factor of `G × G`, restricted along the
diagonal `G → G × G` is their product. -/
theorem restrict_diag_cross {δ : G × G →* (D →ₐ[ℂ] D)}
    (i : CommutingMaps (α.comp (ContinuousMonoidHom.fst G G).toMonoidHom)
      (β.comp (ContinuousMonoidHom.snd G G).toMonoidHom) δ) (x : equivariantK0 α)
    (y : equivariantK0 β) :
    restrict (ContinuousMonoidHom.diag G)
        (cross i (restrict (ContinuousMonoidHom.fst G G) x)
          (restrict (ContinuousMonoidHom.snd G G) y)) =
      cross (α := α) (β := β) (i.restrict (ContinuousMonoidHom.diag G)) x y :=
  equivariantK0.restrict_diagonal_cross i x y

end restrict

/-- The sign of the group with two elements, as a representation. -/
def signRep : ℤˣ →* Matrix (Fin 1) (Fin 1) ℂ :=
  (Matrix.scalar (Fin 1)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ))

/-- The class of the product of the signs of the two factors of `ℤˣ × ℤˣ`. -/
def signProduct : equivariantK0 (1 : ℤˣ × ℤˣ →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.of (EquivariantIdempotent.ofRep 1 (signRep.comp mulMonoidHom)
    continuous_of_discreteTopology)

/-- Example. The product of the signs is not trivial, and it restricts to the trivial
representation along the diagonal. -/
theorem scalarRestrict_diag_signProduct :
    character (-1, 1) signProduct = -1 ∧ scalarRestrict (ContinuousMonoidHom.diag ℤˣ) signProduct =
      equivariantK0.of (EquivariantIdempotent.ofRep 1 (1 : ℤˣ →* Matrix (Fin 1) (Fin 1) ℂ)
        continuous_const) := by
  refine ⟨?_, ?_⟩
  · rw [signProduct, character_of_ofRep]
    simp [signRep]
  · rw [signProduct, scalarRestrict, AddMonoidHom.comp_apply, restrict_of, map_of]
    refine congrArg equivariantK0.of ?_
    simp only [EquivariantIdempotent.map, restrictIdempotent, EquivariantIdempotent.ofRep]
    congr 1
    exact MonoidHom.ext fun g => (congrArg signRep (Int.units_mul_self g)).trans (map_one signRep)

/-- The classes of the trivial representation of `ℤˣ` and of the sign differ, and their
restrictions to the trivial group have one character: restriction is not injective. -/
theorem exists_ne_character_restrict_eq :
    ∃ x y : equivariantK0 (1 : ℤˣ →* (ℂ →ₐ[ℂ] ℂ)), x ≠ y ∧
      ∀ g : ℤˣ, character g (scalarRestrict 1 x) = character g (scalarRestrict 1 y) := by
  refine ⟨of (EquivariantIdempotent.ofRep 1 (1 : ℤˣ →* Matrix (Fin 1) (Fin 1) ℂ)
      continuous_of_discreteTopology),
    of (EquivariantIdempotent.ofRep 1 signRep continuous_of_discreteTopology), fun h => ?_,
    fun g => ?_⟩
  · have h' := congrArg (character (-1 : ℤˣ)) h
    rw [character_of_ofRep, character_of_ofRep] at h'
    simp [signRep] at h'
    norm_num at h'
  · rw [character_restrict, character_restrict, character_of_ofRep, character_of_ofRep]
    simp

/-! ### Twistings read for another group -/

section along

variable {G'' G' G X H P : Type*} [Group G''] [Group G'] [Group G] [TopologicalSpace G'']
  [TopologicalSpace G'] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- Along the identity the twisting is the twisting itself. -/
theorem isBundleMap_along_id :
    IsBundleMap (τ.along (ContinuousMonoidHom.id G)) τ Along.out Along.out :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Along a composite it is the twisting read for the two groups in turn. -/
theorem isBundleMap_along_comp (φ : G' →ₜ* G) (ψ : G'' →ₜ* G') :
    IsBundleMap ((τ.along φ).along ψ) (τ.along (φ.comp ψ)) (fun x => Along.mk _ x.out.out)
      (fun p => Along.mk _ p.out.out) :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable (G) in
/-- The diagonal of a power of a group. -/
def diagonal (k : ℕ) : G →ₜ* (Fin k → G) :=
  ⟨Pi.constMonoidHom (Fin k) G, continuous_pi fun _ => continuous_id⟩

omit [TopologicalSpace G] in
/-- Example. The power `G^k` acts on `k` elements of `G` by conjugation of each, and so the diagonal
conjugates them by one element. -/
theorem out_smul_along_diagonal [TopologicalSpace G] {k : ℕ} (g : G)
    (x : Along (diagonal G k) (Fin k → Conjugation G)) (i : Fin k) :
    ((g • x).out i).out = g * (x.out i).out * g⁻¹ :=
  rfl

end along

/-- Example. The twisting of the Pauli matrices comes from no representation of the four-group, but
read for its first factor it comes from one, in which `-1` is not a scalar. -/
theorem exists_smul_eq_along_pauli_act (X : Type*) [TopologicalSpace X] [Unique X]
    [MulAction (ℤˣ × ℤˣ) X] [ContinuousSMul (ℤˣ × ℤˣ) X] :
    ∃ (p : Along (ContinuousMonoidHom.inl ℤˣ ℤˣ) (pauliProjectiveRep.Frames X))
      (φ : ℤˣ →* unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      (∀ g, g • p = ((pauliTwisting X).along (ContinuousMonoidHom.inl ℤˣ ℤˣ)).act p (φ g)) ∧
        ∀ z : ℂ, (φ (-1) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ z • 1 := by
  refine ⟨Along.mk _ (default, Frame.one), MonoidHom.mk' (fun g => pauliUnitary (g, 1))
    fun g h => Subtype.ext ?_, fun g => Prod.ext (Subsingleton.elim _ _) rfl, fun z hz => ?_⟩
  · rw [Submonoid.coe_mul, coe_pauliUnitary, coe_pauliUnitary, coe_pauliUnitary, ← map_mul]
    simp [signPower_mul pauliX_mul_pauliX, signPower_one]
  · have h : pauliX = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      EquivLike.injective (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (by
        rw [map_smul, map_one, ← hz]
        simp [coe_pauliUnitary, signPower_neg_one, signPower_one])
    simpa [pauliX] using congrFun (congrFun h 0) 1

/-! ### Restriction and pull-back of twisted classes -/

section classes

variable {G'' G' G X Y Z H P Q : Type*} [Group G''] [Group G'] [Group G] [TopologicalSpace G'']
  [TopologicalSpace G'] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G' Y] [ContinuousSMul G' Y]
  [TopologicalSpace Z] [MulAction G'' Z] [ContinuousSMul G'' Z] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace Q] [MulAction G' Q] (τ : CompactOperatorBundle G X H P)
  {σ : CompactOperatorBundle G' Y H Q} {φ : G' →ₜ* G} {ψ : G'' →ₜ* G'}

section maps

variable (f : EquivariantMap G' Y (Along φ X)) (g : EquivariantMap G'' Z (Along ψ Y))

/-- A map of twistings over `f` as a map to the pull-back along `f`. -/
theorem isBundleMap_lift {F : Q → Along φ P} (hF : IsBundleMap σ (τ.along φ) f.1 F) :
    IsBundleMap σ (((τ.along φ).pullback f).along (ContinuousMonoidHom.id G')) (Along.mk _)
      (fun q => Along.mk _ ⟨(σ.proj q, F q), (hF.proj_map q).symm⟩) where
  continuous_map := Continuous.subtype_mk (σ.continuous_proj.prodMk hF.continuous_map) _
  proj_map _ := rfl
  map_act q u := Subtype.ext (Prod.ext (σ.proj_act q u) (hF.map_act q u))
  map_smul g q := Subtype.ext (Prod.ext (σ.proj_smul g q) (hF.map_smul g q))

/-- The composite of two equivariant maps along two homomorphisms. -/
def compMap : EquivariantMap G'' Z (Along (φ.comp ψ) X) :=
  ⟨⟨fun z => Along.mk _ (f.1 (g.1 z).out).out, f.1.continuous.comp g.1.continuous⟩, fun h z =>
    (congrArg f.1 (g.2 h z)).trans (f.2 (ψ h) (g.1 z).out)⟩

/-- The frames of the pull-back along a composite are mapped to those of the first pull-back. -/
theorem isBundleMap_compMap :
    IsBundleMap ((τ.along (φ.comp ψ)).pullback (compMap f g)) (((τ.along φ).pullback f).along ψ)
      g.1 (fun q => Along.mk ψ ⟨((g.1 q.1.1).out, Along.mk φ q.1.2.out), q.2⟩) where
  continuous_map := Continuous.subtype_mk ((g.1.continuous.comp (continuous_fst.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul h q := Subtype.ext (Prod.ext (g.2 h q.1.1) rfl)

/-- The frames of untwisted bundles are mapped by a map of the spaces. -/
theorem isBundleMap_untwisted :
    IsBundleMap (trivialTwisting G' Y ℂ) ((trivialTwisting G X ℂ).along φ) f.1
      (fun p => Along.mk _ ((f.1 p.1).out, p.2)) where
  continuous_map := (f.1.continuous.comp continuous_fst).prodMk continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := Prod.ext (f.2 g p.1) rfl

variable (G X) in
/-- The frames of the untwisted bundle over `X × ℝ^d`, as those of the suspension. -/
theorem isBundleMap_suspended (d : ℕ) :
    IsBundleMap (trivialTwisting G (Suspended G X d) ℂ)
      (((trivialTwisting G X ℂ).suspension d).along (ContinuousMonoidHom.id G)) (Along.mk _)
      (fun p => Along.mk _ ⟨(p.1, (p.1.1, p.2)), rfl⟩) where
  continuous_map := Continuous.subtype_mk (continuous_fst.prodMk
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- The product of an equivariant map with the identity of `ℝ^d`. -/
def suspendedMap (d : ℕ) : EquivariantMap G' (Suspended G' Y d) (Along φ (Suspended G X d)) :=
  ⟨⟨fun y => Along.mk φ ((f.1 y.1).out, WithTrivialAction.mk y.2.out),
    (f.1.continuous.comp continuous_fst).prodMk continuous_snd⟩,
    fun g y => Prod.ext (f.2 g y.1) rfl⟩

omit [ContinuousSMul G X] [ContinuousSMul G' Y] in
variable {f} in
/-- The product of a proper map with the identity of `ℝ^d` is proper. -/
theorem isProperMap_suspendedMap (hf : IsProperMap f.1) (d : ℕ) :
    IsProperMap (suspendedMap f d).1 :=
  hf.prodMap isProperMap_id

end maps

variable [IsTopologicalGroup G''] [CompactSpace G''] [IsTopologicalGroup G'] [CompactSpace G']
  [IsTopologicalGroup G] [CompactSpace G]

section twistedMap

variable {τ} {f : Y → Along φ X} {F : Q → Along φ P} (hF : IsBundleMap σ (τ.along φ) f F)
  (hf : IsProperMap f)

/-- Along the identity a class does not change. -/
theorem twistedMap_id
    (h : IsBundleMap τ (τ.along (ContinuousMonoidHom.id G)) (Along.mk _) (Along.mk _))
    (x : τ.twistedK) : h.twistedMap isProperMap_id x = x :=
  Subtype.ext (FurtherNotions.TwistedDegree.k0Map_id h x.1)

/-- Along a composite of maps of twistings a class is pulled back in two steps. -/
theorem twistedMap_twistedMap {R : Type*} [TopologicalSpace R] [MulAction G'' R]
    {ρ : CompactOperatorBundle G'' Z H R} {f' : Z → Along ψ Y} {F' : R → Along ψ Q}
    (hF' : IsBundleMap ρ (σ.along ψ) f' F') (hf' : IsProperMap f') (x : τ.twistedK) :
    hF'.twistedMap hf' (hF.twistedMap hf x) =
      (FurtherNotions.TwistedDegree.isBundleMap_comp hF hF').twistedMap (hf.comp hf') x :=
  Subtype.ext (FurtherNotions.TwistedDegree.k0Map_k0Map hF hf hF' hf' x.1)

/-- The trace of a pulled back class at a frame is the trace of the class at the image of the
frame. -/
theorem traceHom_twistedMap (q : Q) (x : τ.twistedK) :
    traceHom (σ.traceAt q) (σ.traceAt_mul_comm q) (hF.twistedMap hf x : equivariantK0 σ.action) =
      traceHom (τ.traceAt (F q).out) (τ.traceAt_mul_comm _) (x : equivariantK0 τ.action) := by
  have hunit (r : Unitization ℂ τ.sectionAlgebra) :
      σ.traceAt q (hF.unitMap hf r) = τ.traceAt (F q).out r := by
    induction r using Unitization.ind with
    | inl_add_inr z s => ?_
    simp [IsBundleMap.unitMap, Unitization.algebraMap_eq_inl, traceAt_apply]
    rfl
  have key : (traceHom (σ.traceAt q) (σ.traceAt_mul_comm q)).comp (hF.k0Map hf) =
      traceHom (τ.traceAt (F q).out) (τ.traceAt_mul_comm _) := hom_ext fun e => by
    simp only [AddMonoidHom.comp_apply, IsBundleMap.k0Map, restrict_of, map_of, traceHom_of]
    simp only [Matrix.trace, map_sum]
    exact Finset.sum_congr rfl fun i _ => hunit (e.matrix i i)
  exact DFunLike.congr_fun key x.1

/-- Value. The class of an invariant idempotent section `e` is pulled back to the class of the
section `e ∘ F`. -/
theorem twistedMap_of_idempotentOfSection {e : τ.sectionAlgebra} (he : e * e = e)
    (hi : ∀ g, τ.translate g e = e) {e' : σ.sectionAlgebra} (he' : e' * e' = e')
    (hi' : ∀ g, σ.translate g e' = e') (h : ∀ q, e'.1 q = e.1 (F q).out) :
    (hF.twistedMap hf ⟨_, τ.of_idempotentOfSection_mem_twistedK e he hi⟩ :
      equivariantK0 σ.action) = equivariantK0.of (σ.idempotentOfSection e' he' hi') := by
  change hF.k0Map hf (equivariantK0.of (τ.idempotentOfSection e he hi)) = _
  simp only [AddMonoidHom.comp_apply, IsBundleMap.k0Map, restrict_of, map_of]
  have hs : hF.sectionMap hf e = e' := Subtype.ext (funext fun q => (h q).symm)
  have hu : hF.unitMap hf (e : Unitization ℂ τ.sectionAlgebra) = e' := by
    simp [IsBundleMap.unitMap, hs]
  exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr (Matrix.ext fun _ _ => hu))

/-- The untwisted case. On matrices of functions on the compactifications pull-back is composition
with the map of the spaces. -/
theorem scalarValues_twistedMap [T2Space X] [T2Space Y] (f : EquivariantMap G' Y (Along φ X))
    (hf : IsProperMap f.1) (x : (trivialTwisting G X ℂ).twistedK) :
    equivariantK0.map (scalarValues G' Y) scalarValues_action
        ((isBundleMap_untwisted f).twistedMap hf x).1 =
      equivariantK0.map
        (ContinuousMap.compRightAlgHom ℂ ℂ (FurtherNotions.TwistedDegree.compactified hf))
        (FurtherNotions.TwistedDegree.compactified_action (isBundleMap_untwisted f) hf)
        (restrict φ (equivariantK0.map (scalarValues G X) scalarValues_action x.1)) :=
  FurtherNotions.TwistedDegree.map_scalarValues_k0Map (isBundleMap_untwisted f) hf x.1

/-- In the model of twisted `K`-theory by Fredholm operators, pull-back is composition: the class of
an invariant section `T` of Fredholm operators is pulled back to the class of `T ∘ F`. -/
theorem twistedMap_index (T : τ.FredholmSection) :
    hF.twistedMap hf T.index = (T.comp hF hf).index :=
  T.twistedMap_index hF hf

/-- The class of an invariant section of surjective partial isometries is that of the projection on
their kernels. -/
theorem index_eq_of_kernel (T : τ.FredholmSection) (h : ∀ p, T.op p * star (T.op p) = 1) :
    (T.index : equivariantK0 τ.action) = equivariantK0.of
      (τ.idempotentOfSection T.left (FredholmSection.left_mul_left h) T.translate_left) :=
  T.index_eq_of_kernel h

end twistedMap

section homotopy

variable {τ}

/-- **Homotopy invariance.** The pull-backs along maps of twistings `F t` over `f t` are equal, where
`t` runs through a connected space and `(y, t) ↦ f t y` is proper. -/
theorem twistedMap_eq_of_homotopy {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f : T → Y → Along φ X} {F : T → Q → Along φ P}
    (hF : ∀ t, IsBundleMap σ (τ.along φ) (f t) (F t)) (h : ∀ t, IsProperMap (f t))
    (hf : IsProperMap fun q : Y × T => f q.2 q.1) (hc : Continuous fun q : Q × T => F q.2 q.1)
    (s t : T) (x : τ.twistedK) : (hF s).twistedMap (h s) x = (hF t).twistedMap (h t) x := by
  have hb (t) := FurtherNotions.TwistedDegree.isBundleMapAlong_out (hF t)
  have hB : IsBundleMapAlong φ.toMonoidHom (σ.prodSpace (WithTrivialAction G' T)) τ
      (fun q => (f q.2.out q.1).out) (fun q => (F q.2.out q.1).out) :=
    ⟨hc, fun q => (hF _).proj_map q.1, fun q u => (hF _).map_act q.1 u,
      fun g q => (hF _).map_smul g q.1⟩
  have e := AlgAction.k0Map_eq_of_homotopy (fun t => (hb t).pullback (h t))
    (fun a => continuous_fibreSection (hB.pullback hf a)) (fun t =>
      (hb t).isEquivariant_pullback φ.continuous (h t)) s t
  let u := τ.twistedKEquiv.symm x
  have hu (t) : (hF t).k0Map (h t) x.1 = _ :=
    (FurtherNotions.TwistedDegree.k0Map_eq_pullClass _ _ x.1).trans <|
      (congrArg ((hb t).pullClass (h t) φ.continuous)
        (congrArg Subtype.val (τ.twistedKEquiv.apply_symm_apply x))).symm.trans
          ((hb t).pullClass_coe (h t) φ.continuous u)
  refine Subtype.ext ((hu s).trans (Eq.trans ?_ (hu t).symm))
  exact congrArg (fun ψ => (σ.twistedKEquiv (ψ (τ.sectionsAction.k0Restrict _ φ.continuous u)) :
    equivariantK0 σ.action)) e

end homotopy

/-- Restriction along the identity is the identity. -/
theorem alongClass_id (d : ℕ) (x : τ.TwistedKDegree d) :
    τ.alongClass (ContinuousMonoidHom.id G) d x = x :=
  FurtherNotions.TwistedDegree.alongClass_id d x

/-- Restriction along a composite is the composite of the restrictions. -/
theorem alongClass_alongClass (φ : G' →ₜ* G) (ψ : G'' →ₜ* G') (d : ℕ) (x : τ.TwistedKDegree d) :
    (τ.along φ).alongClass ψ d (τ.alongClass φ d x) = τ.alongClass (φ.comp ψ) d x :=
  FurtherNotions.TwistedDegree.alongClass_alongClass φ ψ d x

/-- The class in degree `-d` of a section of Fredholm operators over `X × ℝ^d` restricts to the
class of the same section. -/
theorem alongClass_index (φ : G' →ₜ* G) (d : ℕ) (T : (τ.suspension d).FredholmSection) :
    ∃ T' : ((τ.along φ).suspension d).FredholmSection,
      (∀ q, T'.op q = T.op ⟨(q.1.1, q.1.2.out), q.2⟩) ∧ τ.alongClass φ d T.index = T'.index :=
  ⟨_, fun _ => rfl, T.twistedMap_index _ _⟩

/-- A class of the pull-back of `τ` along `f`, read in a twisting that is mapped to `τ` over `f`. -/
def read (f : EquivariantMap G' Y (Along φ X)) {F : Q → Along φ P}
    (hF : IsBundleMap σ (τ.along φ) f.1 F) (d : ℕ) :
    ((τ.along φ).pullback f).TwistedKDegree d →+ σ.TwistedKDegree d :=
  IsBundleMap.classMap (φ := ContinuousMonoidHom.id G') (isBundleMap_lift τ f hF) isProperMap_id d

variable [T2Space X] [CompactSpace X]

/-- Pull-back along any map of twistings over `f` factors through the pull-back `f^*τ`. -/
theorem read_pullbackClass [CompactSpace Y] (f : EquivariantMap G' Y (Along φ X))
    {F : Q → Along φ P} (hF : IsBundleMap σ (τ.along φ) f.1 F) (d : ℕ) (x : τ.TwistedKDegree d) :
    read τ f hF d (τ.pullbackClass φ f d x) = hF.classMap f.1.continuous.isProperMap d x :=
  FurtherNotions.TwistedDegree.classMap_classMap (σ := (τ.along φ).pullback f)
    ((τ.along φ).isBundleMap_pullback f) _ (isBundleMap_lift τ f hF) isProperMap_id d x

/-- A class pulled back along the identity is the class itself. -/
theorem read_pullbackClass_id (d : ℕ) (x : τ.TwistedKDegree d) :
    read τ (⟨ContinuousMap.id X, fun _ _ => rfl⟩ :
        EquivariantMap G X (Along (ContinuousMonoidHom.id G) X)) (σ := τ) (F := id)
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ d
        (τ.pullbackClass (ContinuousMonoidHom.id G) ⟨ContinuousMap.id X, fun _ _ => rfl⟩ d x) = x :=
  (read_pullbackClass τ _ _ d x).trans (FurtherNotions.TwistedDegree.classMap_id _ d x)

/-- A class pulled back over the identity of the space is the restriction of the class. -/
theorem read_pullbackClass_along (φ : G' →ₜ* G) (d : ℕ) (x : τ.TwistedKDegree d) :
    read τ (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G' (Along φ X) (Along φ X))
      (σ := τ.along φ) (F := id) ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ d
        (τ.pullbackClass φ ⟨ContinuousMap.id _, fun _ _ => rfl⟩ d x) =
      τ.alongClass φ d x :=
  read_pullbackClass τ _ _ d x

/-- Pull-back along a composite is the composite of the pull-backs. -/
theorem read_pullbackClass_pullbackClass [CompactSpace Y] [T2Space Y] [CompactSpace Z]
    (f : EquivariantMap G' Y (Along φ X)) (g : EquivariantMap G'' Z (Along ψ Y)) (d : ℕ)
    (x : τ.TwistedKDegree d) :
    read _ g (isBundleMap_compMap τ f g) d
        (((τ.along φ).pullback f).pullbackClass ψ g d (τ.pullbackClass φ f d x)) =
      τ.pullbackClass (φ.comp ψ) (compMap f g) d x := by
  rw [read_pullbackClass _ g (isBundleMap_compMap τ f g)]
  exact FurtherNotions.TwistedDegree.classMap_classMap (σ := (τ.along φ).pullback f)
    ((τ.along φ).isBundleMap_pullback f) _ (isBundleMap_compMap τ f g) _ d x

/-- **Homotopy invariance** of the pull-back, in every degree: homotopic maps `f t`, covered by
homotopic maps `F t` from one twisting, pull a class back to one class. -/
theorem read_pullbackClass_eq_of_homotopy [CompactSpace Y] {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [PreconnectedSpace T]
    {f : T → EquivariantMap G' Y (Along φ X)} {F : T → Q → Along φ P}
    (hF : ∀ t, IsBundleMap σ (τ.along φ) (f t).1 (F t))
    (hf : Continuous fun q : Y × T => (f q.2).1 q.1) (hc : Continuous fun q : Q × T => F q.2 q.1)
    (d : ℕ) (s t : T) (x : τ.TwistedKDegree d) :
    read τ (f s) (hF s) d (τ.pullbackClass φ (f s) d x) =
      read τ (f t) (hF t) d (τ.pullbackClass φ (f t) d x) := by
  rw [read_pullbackClass, read_pullbackClass]
  refine twistedMap_eq_of_homotopy (fun t => (hF t).suspension (f t).1.continuous d)
    (fun t => (f t).1.continuous.isProperMap.prodMap isProperMap_id) ?_ ?_ s t x
  · exact (hf.isProperMap.prodMap isProperMap_id).comp
      (((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr
        (Homeomorph.prodComm _ _))).trans (Homeomorph.prodAssoc _ _ _).symm).isProperMap
  · exact Continuous.subtype_mk (((hf.comp ((continuous_fst.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)).prodMk
        (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_fst)))).prodMk (hc.comp ((continuous_snd.comp (continuous_subtype_val.comp
            continuous_fst)).prodMk continuous_snd))) _

/-- The class in degree `-d` of a section `T` of Fredholm operators over `X × ℝ^d` is pulled back
along `f` to the class of the composite of `T` and `f × id`. -/
theorem pullbackClass_index [CompactSpace Y] (f : EquivariantMap G' Y (Along φ X)) (d : ℕ)
    (T : (τ.suspension d).FredholmSection) :
    ∃ T' : (((τ.along φ).pullback f).suspension d).FredholmSection,
      (∀ q, T'.op q = T.op ⟨(((f.1 q.1.1.1).out, WithTrivialAction.mk q.1.1.2.out),
        q.1.2.1.2.out), (congrArg f.1 q.2).trans q.1.2.2⟩) ∧
          τ.pullbackClass φ f d T.index = T'.index :=
  ⟨_, fun _ => rfl, T.twistedMap_index _ _⟩

/-- Pull-back commutes with Bott periodicity. -/
theorem pullbackClass_periodicity [CompactSpace Y] [T2Space Y] (f : EquivariantMap G' Y (Along φ X))
    (d : ℕ) (x : τ.TwistedKDegree d) :
    τ.pullbackClass φ f (d + 2) (τ.twistedKDegreePeriodicity d x) =
      ((τ.along φ).pullback f).twistedKDegreePeriodicity d (τ.pullbackClass φ f d x) :=
  FurtherNotions.TwistedDegree.classMap_periodicity (σ := (τ.along φ).pullback f)
    ((τ.along φ).isBundleMap_pullback f) _ d x

/-- An untwisted class in degree `-d` as one of matrices of functions on the compactification of
`X × ℝ^d`. -/
def functionClass (d : ℕ) : (trivialTwisting G X ℂ).TwistedKDegree d →+
    equivariantK0
      (onePointAction (Suspended G X d) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) :=
  ((equivariantK0.map (scalarValues G (Suspended G X d)) scalarValues_action).comp
    ((isBundleMap_suspended G X d).k0Map isProperMap_id)).comp (AddSubgroup.subtype _)

/-- The untwisted case. On matrices of functions pull-back along `f` is composition with the product
of `f` and the identity of `ℝ^d`. -/
theorem functionClass_pullbackClass [CompactSpace Y] [T2Space Y]
    (f : EquivariantMap G' Y (Along φ X)) (d : ℕ) (x : (trivialTwisting G X ℂ).TwistedKDegree d) :
    functionClass d (read _ f (isBundleMap_untwisted f) d
        ((trivialTwisting G X ℂ).pullbackClass φ f d x)) =
      equivariantK0.map (ContinuousMap.compRightAlgHom ℂ ℂ
          (FurtherNotions.TwistedDegree.compactified
            (isProperMap_suspendedMap f.1.continuous.isProperMap d)))
        (FurtherNotions.TwistedDegree.compactified_action (isBundleMap_untwisted (suspendedMap f d)) _)
        (restrict φ (functionClass d x)) := by
  have hf := f.1.continuous.isProperMap
  have h₁ := FurtherNotions.TwistedDegree.map_scalarValues_k0Map
    (isBundleMap_untwisted (suspendedMap f d)) (isProperMap_suspendedMap hf d)
    ((isBundleMap_suspended G X d).k0Map isProperMap_id x.val)
  have h₂ := FurtherNotions.TwistedDegree.k0Map_k0Map
    ((isBundleMap_untwisted f).suspension hf.continuous d) (hf.prodMap isProperMap_id)
    (isBundleMap_suspended G' Y d) isProperMap_id x.val
  have h₃ := FurtherNotions.TwistedDegree.k0Map_k0Map (isBundleMap_suspended G X d) isProperMap_id
    (isBundleMap_untwisted (suspendedMap f d)) (isProperMap_suspendedMap hf d) x.val
  rw [read_pullbackClass _ f (isBundleMap_untwisted f)]
  refine Eq.trans ?_ h₁
  exact congrArg _ (h₂.trans h₃.symm)

end classes

/-! ### Classes of representations -/

section representations

open Supplements

variable {G' G X Y : Type} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [IsTopologicalGroup G'] [CompactSpace G'] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y]
  [CompactSpace Y] [MulAction G' Y] [ContinuousSMul G' Y] {φ : G' →ₜ* G} {k : ℕ}
  (V : G →ₜ* Matrix (Fin k) (Fin k) ℂ)

/-- Value. The class of the trivial bundle `X × V` is pulled back to that of `Y × V`, on which the
group acts through `φ`. -/
theorem classMap_representationClass {f : Y → Along φ X} {F : Y × Frame ℂ → Along φ (X × Frame ℂ)}
    (hF : IsBundleMap (trivialTwisting G' Y ℂ) ((trivialTwisting G X ℂ).along φ) f F)
    (hf : IsProperMap f) :
    hF.classMap hf 0 (representationClass X V) = representationClass Y (V.comp φ) := by
  refine Subtype.ext ((equivariantK0.map_of _ _ _).trans (congrArg equivariantK0.of ?_))
  refine EquivariantIdempotent.mk_congr (Matrix.ext fun (i j : Fin k) => ?_)
  refine (apply_ite (IsBundleMap.unitMap _ _) (i = j) _ _).trans (if_congr Iff.rfl ?_ (map_zero _))
  exact DFunLike.congr_fun (Unitization.lift.symm_apply_apply _) _

/-- Value. The class of `X × V` is pulled back along `f` to that of `Y × V`. -/
theorem read_pullbackClass_representationClass [T2Space X] (f : EquivariantMap G' Y (Along φ X)) :
    read _ f (isBundleMap_untwisted f) 0
        ((trivialTwisting G X ℂ).pullbackClass φ f 0 (representationClass X V)) =
      representationClass Y (V.comp φ) :=
  (read_pullbackClass _ f _ 0 _).trans (classMap_representationClass V _ _)

omit [IsTopologicalGroup G'] [CompactSpace G'] [IsTopologicalGroup G] [CompactSpace G]
  [CompactSpace X] in
variable (φ X) in
/-- The trivial twisting for `G'` is the trivial twisting read for `G'`. -/
theorem isBundleMap_alongTrivial :
    IsBundleMap (trivialTwisting G' (Along φ X) ℂ)
      (((trivialTwisting G X ℂ).along φ).along (ContinuousMonoidHom.id G')) (Along.mk _)
      (fun p => Along.mk _ (Along.mk φ (p.1.out, p.2))) :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Value. The class of `X × V` restricts to that of `X × V`, on which `G'` acts through `φ`. -/
theorem alongClass_representationClass :
    (isBundleMap_alongTrivial X φ).classMap isProperMap_id 0
        ((trivialTwisting G X ℂ).alongClass φ 0 (representationClass X V)) =
      representationClass (Along φ X) (V.comp φ) :=
  (FurtherNotions.TwistedDegree.classMap_classMap _ _ _ _ 0 _).trans
    (classMap_representationClass V _ _)

omit [CompactSpace G'] [IsTopologicalGroup G'] [CompactSpace Y] in
/-- Value. At a frame that `g` fixes, the class of `X × V` has the character of `V`. -/
theorem characterAt_representationClass {g : G} {p : (untwisted G X).bundle.PullbackFrames
    (EquivariantMap.fst : EquivariantMap G (Suspended G X 0) X)} (hp : g • p = p) :
    characterAt hp (representationClass X V).val = (V g).trace := by
  have e : (trivialBundle X V).matrix.map (evalAt _ p) = 1 :=
    (Matrix.diagonal_map (map_zero _)).trans ((congrArg Matrix.diagonal (funext fun _ =>
      DFunLike.congr_fun (Unitization.lift.symm_apply_apply _) _)).trans Matrix.diagonal_one)
  refine (characterOf_of _ _ _ _ _).trans ?_
  rw [e, mul_one]
  refine (congrArg (operatorTrace ℂ) (AddMonoidHom.map_trace
    (algebraMap ℂ (ℂ →L[ℂ] ℂ)).toAddMonoidHom (V g)).symm).trans ?_
  simp [operatorTrace, Algebra.algebraMap_eq_smul_one]

/-- A character of a finite group with values `1` and `-1`, as a representation. -/
def signHom {A : Type} [Group A] [TopologicalSpace A] [DiscreteTopology A] (χ : A →* ℤˣ) :
    A →ₜ* Matrix (Fin 1) (Fin 1) ℂ :=
  ⟨signRep.comp χ, continuous_of_discreteTopology⟩

/-- Its trace. -/
theorem trace_signHom {A : Type} [Group A] [TopologicalSpace A] [DiscreteTopology A] (χ : A →* ℤˣ)
    (a : A) : (signHom χ a).trace = ((χ a : ℤ) : ℂ) :=
  (Matrix.trace_fin_one _).trans
    (Matrix.diagonal_apply_eq (fun _ : Fin 1 => ((χ a : ℤ) : ℂ)) (0 : Fin 1))

/-- Example. Over a point, the class of the product of the signs of two factors differs from that of
the trivial representation, and restricts to it along the diagonal. -/
theorem alongClass_diag_signHom (X : Type) [TopologicalSpace X] [Unique X]
    [MulAction (ℤˣ × ℤˣ) X] [ContinuousSMul (ℤˣ × ℤˣ) X] :
    representationClass X (signHom mulMonoidHom) ≠
        representationClass X (signHom (1 : ℤˣ × ℤˣ →* ℤˣ)) ∧
      (isBundleMap_alongTrivial X (ContinuousMonoidHom.diag ℤˣ)).classMap isProperMap_id 0
          ((trivialTwisting (ℤˣ × ℤˣ) X ℂ).alongClass (ContinuousMonoidHom.diag ℤˣ) 0
            (representationClass X (signHom mulMonoidHom))) =
        representationClass (Along (ContinuousMonoidHom.diag ℤˣ) X) (signHom 1) := by
  have h₀ : (signHom mulMonoidHom).comp (ContinuousMonoidHom.diag ℤˣ) = signHom 1 :=
    ContinuousMonoidHom.ext fun g => congrArg signRep (Int.units_mul_self g)
  refine ⟨fun h => ?_, h₀ ▸ alongClass_representationClass _⟩
  let p : (trivialTwisting (ℤˣ × ℤˣ) X ℂ).PullbackFrames
      (EquivariantMap.fst : EquivariantMap (ℤˣ × ℤˣ) (Suspended (ℤˣ × ℤˣ) X 0) X) :=
    ⟨((default, WithTrivialAction.mk 0), (default, Frame.one)), rfl⟩
  have hp : ((-1, 1) : ℤˣ × ℤˣ) • p = p :=
    Subtype.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl)
      ((smul_trivialTwisting _ _).trans (Prod.ext (Subsingleton.elim _ _) rfl)))
  have h' := (characterAt_representationClass _ hp).symm.trans
    ((congrArg (fun x => characterAt hp x.val) h).trans (characterAt_representationClass _ hp))
  rw [trace_signHom, trace_signHom] at h'
  norm_num at h'

end representations

/-! ### The restriction to a point -/

section points

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The map from one point to the second of two points. -/
def secondPoint : EquivariantMap G (WithTrivialAction G PUnit.{1})
    (Along (ContinuousMonoidHom.id G) (WithTrivialAction G Bool)) :=
  ⟨⟨fun _ => Along.mk _ (WithTrivialAction.mk false), continuous_const⟩, fun _ _ => rfl⟩

/-- The section over two points that is `1` over the first one and `0` over the second. -/
def firstSection : (trivialTwisting G (WithTrivialAction G Bool) ℂ).sectionAlgebra :=
  ⟨fun p => p.2.1 (if p.1.out then 1 else 0),
    (trivialProjectiveRep G ℂ).function_mem_sectionAlgebra _
      (f₀ := fun x : WithTrivialAction G Bool => if x.out then 1 else 0)
      (continuous_of_discreteTopology (α := Bool))
      (fun _ => isCompactOperator_of_locallyCompactSpace_dom _)
      (fun _ _ => ⟨Set.univ, isCompact_univ (X := Bool), fun x hx => absurd (Set.mem_univ x) hx⟩)⟩

/-- It is an idempotent. -/
theorem firstSection_mul_self : firstSection G * firstSection G = firstSection G :=
  Subtype.ext (funext fun p => (p.2.map_mul _ _).symm.trans (congrArg p.2.1 (by
    split_ifs <;> simp)))

/-- It is invariant. -/
theorem translate_firstSection (g : G) :
    (trivialTwisting G (WithTrivialAction G Bool) ℂ).translate g (firstSection G) =
      firstSection G :=
  Subtype.ext (funext fun p => congrArg (firstSection G).1 (smul_trivialTwisting g⁻¹ p))

/-- The map of the second point is proper. -/
theorem isProperMap_secondPoint : IsProperMap (secondPoint G).1 :=
  have : CompactSpace (WithTrivialAction G PUnit.{1}) := inferInstanceAs (CompactSpace PUnit)
  (secondPoint G).1.continuous.isProperMap

/-- Example. The class of the first one of two points is not zero, and its restriction to the second
point is. -/
theorem exists_twistedMap_eq_zero [IsTopologicalGroup G] [CompactSpace G] :
    ∃ x : (trivialTwisting G (WithTrivialAction G Bool) ℂ).twistedK, x ≠ 0 ∧
      (isBundleMap_untwisted (secondPoint G)).twistedMap (isProperMap_secondPoint G) x = 0 := by
  let p : (trivialProjectiveRep G ℂ).Frames (WithTrivialAction G Bool) :=
    (WithTrivialAction.mk true, Frame.one)
  refine ⟨⟨_, of_idempotentOfSection_mem_twistedK _ _ (firstSection_mul_self G)
    (translate_firstSection G)⟩, fun h => ?_, Subtype.ext ?_⟩
  · have h₁ := congrArg (fun x => traceHom (traceAt _ p) (traceAt_mul_comm _ p) x.1) h
    have h₂ : (firstSection G).1 p = 1 := p.2.map_one
    simp only [traceHom_of_idempotentOfSection, ZeroMemClass.coe_zero, map_zero, h₂] at h₁
    have h₃ := (LinearMap.trace_one ℂ ℂ).symm.trans h₁
    simp at h₃
  · rw [twistedMap_of_idempotentOfSection _ _ _ _ (e' := 0) (mul_zero 0) (fun g => map_zero _)]
    · exact of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun _ _ => Unitization.inr_zero ℂ)
    · exact fun q => (norm_eq_zero.1 ((q.2.norm_apply 0).trans norm_zero)).symm

end points

/-! ### The shift -/

section shift

/-- The standard basis of the space of square-summable sequences. -/
def basis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  default

/-- The shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def shift : lp (fun _ : ℕ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  (basis.orthonormal.comp Nat.succ Nat.succ_injective).orthogonalFamily.linearIsometry

/-- The shift takes each basis vector to the next one. -/
theorem shift_basis (n : ℕ) : shift (basis n) = basis (n + 1) := by
  have h : basis n = lp.single 2 n (1 : ℂ) := by
    rw [← basis.repr_self]
    rfl
  rw [h, shift, OrthogonalFamily.linearIsometry_apply_single]
  exact one_smul ℂ _

/-- The shift is an isometry. -/
theorem star_shift_mul_shift :
    star shift.toContinuousLinearMap * shift.toContinuousLinearMap = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 shift.norm_map

/-- Its range has the first basis vector as complement. -/
theorem one_sub_shift_mul_star_shift :
    1 - shift.toContinuousLinearMap * star shift.toContinuousLinearMap =
      InnerProductSpace.rankOne ℂ (basis 0) (basis 0) := by
  have h₀ : star shift.toContinuousLinearMap (basis 0) = 0 := by
    refine basis.repr.injective (lp.ext (funext fun m => ?_))
    rw [basis.repr_apply_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, map_zero basis.repr]
    exact (congrArg (inner ℂ · (basis 0)) (shift_basis m)).trans
      (basis.orthonormal.inner_eq_zero (Nat.succ_ne_zero m))
  have h₁ (n : ℕ) : star shift.toContinuousLinearMap (basis (n + 1)) = basis n := by
    rw [← shift_basis]
    exact DFunLike.congr_fun star_shift_mul_shift (basis n)
  refine ContinuousLinearMap.ext_on (s := Set.range basis) ?_ ?_
  · exact Submodule.dense_iff_topologicalClosure_eq_top.2 basis.dense_span
  · rintro _ ⟨n, rfl⟩
    change basis n - shift (star shift.toContinuousLinearMap (basis n)) = _
    rw [InnerProductSpace.rankOne_apply]
    cases n with
    | zero =>
      rw [h₀, map_zero shift, sub_zero, inner_self_eq_norm_sq_to_K, basis.orthonormal.1]
      simp
    | succ n =>
      rw [h₁, shift_basis, sub_self, basis.orthonormal.inner_eq_zero (Nat.succ_ne_zero n).symm,
        zero_smul]

/-- There are square-summable sequences that are not zero. -/
theorem nontrivial_lp : Nontrivial (lp (fun _ : ℕ => ℂ) 2) :=
  ⟨basis 0, 0, basis.orthonormal.ne_zero 0⟩

attribute [local instance] nontrivial_lp

variable (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- The adjoint of the shift as a constant section of Fredholm operators. -/
def shiftSection : (trivialTwisting G X (lp (fun _ : ℕ => ℂ) 2)).FredholmSection :=
  .ofIsometry G X star_shift_mul_shift (by
    rw [one_sub_shift_mul_star_shift]
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (basis 0))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (basis 0)))

/-- Example. The class of the adjoint of the shift, a Fredholm operator of index one, is that of the
projection on the first basis vector. -/
theorem exists_index_shiftSection_eq [IsTopologicalGroup G] [CompactSpace G] :
    ∃ (e : (trivialTwisting G X (lp (fun _ : ℕ => ℂ) 2)).sectionAlgebra) (he : e * e = e)
      (hi : ∀ g, (trivialTwisting G X (lp (fun _ : ℕ => ℂ) 2)).translate g e = e),
      (∀ x, e.1 (x, Frame.one) = InnerProductSpace.rankOne ℂ (basis 0) (basis 0)) ∧
        ((shiftSection G X).index : equivariantK0 _) =
          equivariantK0.of (idempotentOfSection _ e he hi) := by
  have h (p : (trivialProjectiveRep G (lp (fun _ : ℕ => ℂ) 2)).Frames X) :=
    FredholmSection.frame_apply_mul_star star_shift_mul_shift p.2
  refine ⟨_, FredholmSection.left_mul_left h, (shiftSection G X).translate_left, fun x => ?_,
    (shiftSection G X).index_eq_of_kernel h⟩
  exact (FredholmSection.one_sub_star_mul_frame_apply _ Frame.one).trans
    one_sub_shift_mul_star_shift

end shift

end KTheory.GroupRestrictionSanity

end
