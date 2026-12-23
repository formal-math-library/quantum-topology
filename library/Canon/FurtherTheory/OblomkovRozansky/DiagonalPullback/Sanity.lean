import Canon.FurtherTheory.OblomkovRozansky.DiagonalMorphism.Sanity
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DiagonalRestriction
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.LeadingHomotopy
import Canon.MatrixFactorization.Equivariant.Pullback.Sanity
import Canon.MatrixFactorization.Equivariant.Restriction.Sanity
import Canon.OblomkovRozansky.ClosurePullback.Sanity
import Canon.OblomkovRozansky.Convolution
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Tests of the pullback along closure maps

* The differential, the corrections, the weights and the maps of a pullback, and pullbacks in two
  steps.  The generators of both copies restrict to those of the diagonal: two of the same root have
  product zero, and two that change their order give a sign, as they do on three strands.
* The functor `cl^*` along the closure map of the source, for any number of copies.  It undoes the
  pullback along the projections that forget the first or the last copy, and is defined on a
  factorization of the potential of `𝒳_2` on which only the diagonal acts.  The closure of a
  `B²`-equivariant factorization is `cl^*` after the restriction of the group to the diagonal.
* Closed up along `𝒳_1 → 𝒳_2`, a factorization that comes from either projection to `𝒳_1` is the
  one it comes from, the unit contracts with the entries below the diagonal of `g⁻¹ X g`, and a
  crossing with the difference of two diagonal entries.  On every factorization of the potential
  that is closed up the equations of the critical locus act by zero homotopy.
* The pullback from the reduced space to the free triples is `FurtherTheory.closurePullback`; on two
  strands the identity braid closes up to the Koszul complex of `[X, Y] = 0`, and the crossing to
  that of `x₁₁ = x₂₂`.  On every pullback of the reduced potential `[X, Y]` acts by zero homotopy.
* A line on which `G` and both copies of `B` act, closed up where `B` acts through `G` too.
-/

noncomputable section

open CategoryTheory Matrix OblomkovRozansky
open FurtherTheory (DiagonalMorphism ReducedPoint borelPointClosure closingCopies formFactorization
  formField_one_apply powerLine reducedPotential reducedPotential_unitPoint reducedSpace simpleRoot)
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.DiagonalPullbackSanity

open DiagonalMorphismSanity RestrictionSanity
open EquivariantHomotopyCategory (restrictGroup)

variable {n : ℕ}

/-! ### General laws -/

section General

variable {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S'' S' : BorelSpace G' R₀' n 1} {S : BorelSpace G R₀ n 2}
  (φ : DiagonalMorphism S' S) {F : S.Point → ℂ} {F' : S'.Point → ℂ}
  (hF : ∀ z, F (φ.toFun z) = F' z) {X Y : MixedFactorization S F}

/-- Property. The parity is unchanged. -/
theorem sign_pullback (w : X.carrier) : (φ.pullbackObj hF X).sign w = X.sign w :=
  rfl

/-- Property. There is no shift of degrees: `T_sc` acts as before, and through its part in `G`. -/
theorem rep_scalars (c : ℂˣ × ℂˣ) (w : X.carrier) :
    (φ.pullbackObj hF X).rep (1, 1, c) w = X.rep (φ.hom (1, 1, c), 1, c) w :=
  rfl

/-- Property. The differential is that at the image point. -/
theorem diff_empty (z : S'.Point) (w : X.carrier) :
    (φ.pullbackObj hF X).diff ∅ z w = X.diff ∅ (φ.toFun z) w := by
  refine (φ.pullField_apply X.diff ∅ z w).trans ?_
  simp [splitRoots]

/-- Property. A correction with one form is the sum of those of the two copies. -/
theorem diff_root (a : Root n 1) (z : S'.Point) (w : X.carrier) :
    (φ.pullbackObj hF X).diff {a} z w =
      X.diff {a.moveTo 0} (φ.toFun z) w + X.diff {a.moveTo 1} (φ.toFun z) w := by
  refine (φ.pullField_apply X.diff {a} z w).trans ?_
  rw [← insert_empty_eq a, Finset.sum_powerset_insert (Finset.notMem_empty a)]
  simp [splitRoots, add_comm]

/-- Property. In a correction with two forms each of them may come from each copy; they are
exchanged if the first comes from the second copy and the second from the first. -/
theorem diff_pair {a b : Root n 1} (hab : a < b) (z : S'.Point) (w : X.carrier) :
    (φ.pullbackObj hF X).diff {a, b} z w =
      X.diff {a.moveTo 0, b.moveTo 0} (φ.toFun z) w +
        X.diff {a.moveTo 0, b.moveTo 1} (φ.toFun z) w -
        X.diff {b.moveTo 0, a.moveTo 1} (φ.toFun z) w +
        X.diff {a.moveTo 1, b.moveTo 1} (φ.toFun z) w := by
  have hne : b ∉ ({a} : Finset (Root n 1)) := by simpa using hab.ne'
  have h₁ : ({a, b} : Finset (Root n 1)) \ {b} = {a} := by
    rw [Finset.insert_sdiff_of_notMem _ (by simpa using hab.ne), sdiff_self]
    rfl
  have h₂ : ({b} : Finset (Root n 1)) \ {a} = {b} :=
    Finset.sdiff_eq_self_of_disjoint (by simpa using hne)
  have h₃ : ({b} : Finset (Root n 1)) \ {a, b} = ∅ := Finset.sdiff_eq_empty_iff_subset.2 (by simp)
  refine (φ.pullField_apply X.diff {a, b} z w).trans ?_
  rw [Finset.sum_powerset_insert (by simpa using hab.ne), ← insert_empty_eq b,
    Finset.sum_powerset_insert (Finset.notMem_empty b),
    Finset.sum_powerset_insert (Finset.notMem_empty b)]
  simp [splitRoots, Forms.shuffle, hab, h₁, h₂, h₃, Finset.filter_singleton, hab.not_gt]
  abel

/-- Property. If the two copies of `B` act on a vector by two characters, then `B` acts on it by
their product. -/
theorem rep_weights {w : X.carrier} {χ ψ : borelSubgroup n → ℂ}
    (h : ∀ g b c, X.rep (g, ![b, c], 1) w = (χ b * ψ c) • w) (b : borelSubgroup n) :
    (φ.pullbackObj hF X).rep (1, fun _ => b, 1) w = (χ b * ψ b) • w := by
  refine Eq.trans (congrArg (fun c => X.rep (φ.hom (1, fun _ => b, 1), c, 1) w) ?_) (h _ b b)
  funext k
  fin_cases k <;> rfl

/-- Property. The product of generators of both copies restricts to zero if two of them have the
same root, and else to the product of the generators of these roots, up to the sign of the
shuffle. -/
theorem diff_form {A B : Finset (Root n 1)} {z : S'.Point} {v w : X.carrier}
    (h : ∀ U, X.diff U (φ.toFun z) w =
      if U = A.image (fun a => a.moveTo 0) ∪ B.image (fun b => b.moveTo 1) then v else 0)
    (U : Finset (Root n 1)) : (φ.pullbackObj hF X).diff U z w =
      if Disjoint A B ∧ U = A ∪ B then Forms.shuffle A B • v else 0 := by
  have e (a : Root n 1) (k : Fin 2) : ((a.moveTo k : Root n 2).moveTo 0 : Root n 1) = a :=
    Root.ext' (Subsingleton.elim _ _) rfl rfl
  have hs {C D : Finset (Root n 1)} (hC : splitRoots C D =
      A.image (fun a => a.moveTo 0) ∪ B.image (fun b => b.moveTo 1)) : C = A ∧ D \ C = B := by
    have h' (b : Root n 2) : (b.copy = 0 ∧ b.moveTo 0 ∈ C) ∨ (b.copy = 1 ∧ b.moveTo 0 ∈ D \ C) ↔
        (b.copy = 0 ∧ b.moveTo 0 ∈ A) ∨ (b.copy = 1 ∧ b.moveTo 0 ∈ B) := by
      rw [← mem_splitRoots, hC, Finset.mem_union, moveTo_mem_image_iff, moveTo_mem_image_iff]
    exact ⟨Finset.ext fun a => by simpa [e] using h' (a.moveTo 0),
      Finset.ext fun a => by simpa [e] using h' (a.moveTo 1)⟩
  refine (φ.pullField_apply X.diff U z w).trans ?_
  split_ifs with hU
  · obtain ⟨hd, rfl⟩ := hU
    rw [Finset.sum_eq_single A (fun C _ hC => by rw [h, if_neg fun h => hC (hs h).1, smul_zero])
      fun hA => absurd (Finset.mem_powerset.2 Finset.subset_union_left) hA, h,
      Finset.union_sdiff_cancel_left hd, if_pos]
    rw [splitRoots, Finset.union_sdiff_cancel_left hd]
  · refine Finset.sum_eq_zero fun C hC => ?_
    rw [h, if_neg, smul_zero]
    intro e
    obtain ⟨rfl, rfl⟩ := hs e
    exact hU ⟨Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hC)).symm⟩

/-- Property. The generator of a root in either copy restricts to that of the root. -/
theorem diff_generator {a : Root n 1} {k : Fin 2} {z : S'.Point} {v w : X.carrier}
    (h : ∀ U, X.diff U (φ.toFun z) w = if U = {a.moveTo k} then v else 0) (U : Finset (Root n 1)) :
    (φ.pullbackObj hF X).diff U z w = if U = {a} then v else 0 := by
  fin_cases k
  · simpa using diff_form φ hF (A := {a}) (B := ∅) (by simpa using h) U
  · simpa using diff_form φ hF (A := ∅) (B := {a}) (by simpa using h) U

/-- Property. The product of the generators of a root in the two copies restricts to zero. -/
theorem diff_square {a : Root n 1} {z : S'.Point} {v w : X.carrier}
    (h : ∀ U, X.diff U (φ.toFun z) w = if U = {a.moveTo 0, a.moveTo 1} then v else 0)
    (U : Finset (Root n 1)) : (φ.pullbackObj hF X).diff U z w = 0 :=
  (diff_form φ hF (A := {a}) (B := {a}) (by simpa using h) U).trans
    (if_neg fun h => by simp at h)

/-- Property. The product of the generators of two roots in different copies restricts to their
product, with a sign if the first root is that of the second copy. -/
theorem diff_product {a b : Root n 1} (hab : a < b) {k : Fin 2} {z : S'.Point} {v w : X.carrier}
    (h : ∀ U, X.diff U (φ.toFun z) w = if U = {a.moveTo k, b.moveTo k.rev} then v else 0)
    (U : Finset (Root n 1)) :
    (φ.pullbackObj hF X).diff U z w = if U = {a, b} then (-1 : ℂ) ^ k.val • v else 0 := by
  fin_cases k
  · simpa [hab.ne, hab.not_gt, Forms.shuffle, Finset.filter_singleton] using
      diff_form φ hF (A := {a}) (B := {b}) (by simpa using h) U
  · simpa [hab.ne', hab, Forms.shuffle, Finset.filter_singleton, Finset.pair_comm] using
      diff_form φ hF (A := {b}) (B := {a}) (by simpa [Finset.pair_comm] using h) U

/-- Property. A map pulls back to the map at the image point. -/
theorem map_empty (f : X ⟶ Y) (z : S'.Point) (w : X.carrier) :
    ((φ.pullback hF).map f).field ∅ z w = f.field ∅ (φ.toFun z) w := by
  refine (φ.pullField_apply f.field ∅ z w).trans ?_
  simp [splitRoots]

/-- A function acts by zero homotopy if it is the anticommutator of the differential and a regular
family of operators that commutes with the group `G`. -/
def ActsByZeroHomotopy (Z : MixedFactorization S' F') (e : S'.Point → ℂ) : Prop :=
  ∃ L : S'.Point → Module.End ℂ Z.carrier,
    (∀ w, (fun z => L z w) ∈ regularMaps S'.ring Z.carrier) ∧
    (∀ (g : G') z w, L (((g, 1, 1) : EquivGroup G' n 1) • z) (Z.rep (g, 1, 1) w) =
      Z.rep (g, 1, 1) (L z w)) ∧
    ∀ z w, Z.diff ∅ z (L z w) + L z (Z.diff ∅ z w) = e z • w

/-- Property. The derivative of the potential along curves of points that start on the image of the
closure map acts on the pullback by zero homotopy. -/
theorem actsByZeroHomotopy_pullback {c : ℂ → S'.Point → S.Point} (h₀ : ∀ z, c 0 z = φ.toFun z)
    (hG : ∀ g t z, c t (((g, 1, 1) : EquivGroup G' n 1) • z) = φ.groupHom (g, 1, 1) • c t z)
    (hc : ∀ a ∈ S.ring, (fun p : ℂ × S'.Point => a (c p.1 p.2)) ∈ prodRing polyRing S'.ring)
    {e : S'.Point → ℂ} (he : ∀ z, HasDerivAt (fun t => F (c t z)) (e z) 0) :
    ActsByZeroHomotopy (φ.pullbackObj hF X) e := by
  have hC (w : X.carrier) : (fun t z => X.diff ∅ (c t z) w) ∈
      regularMaps polyRing (S'.Point → X.carrier) :=
    curry_vec_mem_regularMaps
      (comp_mem_regularMaps (fun p : ℂ × S'.Point => c p.1 p.2) hc (X.homogeneous.regular ∅ w))
  have hD (z : S'.Point) (w : X.carrier) :
      (fun t => X.diff ∅ (c t z) w) ∈ regularMaps polyRing X.carrier :=
    linearMap_comp_mem_regularMaps
      (LinearMap.proj z : (S'.Point → X.carrier) →ₗ[ℂ] X.carrier) (hC w)
  let L (z : S'.Point) : Module.End ℂ X.carrier :=
    { toFun := fun w => curveDeriv fun t => X.diff ∅ (c t z) w
      map_add' := fun v w => by
        rw [← curveDeriv_add (hD z v) (hD z w)]
        exact congrArg curveDeriv (funext fun t => map_add _ v w)
      map_smul' := fun r w => by
        rw [RingHom.id_apply, ← curveDeriv_smul r (hD z w)]
        exact congrArg curveDeriv (funext fun t => map_smul _ r w) }
  have hL (w : X.carrier) : (fun z => L z w) ∈ regularMaps S'.ring X.carrier := by
    rw [show (fun z => L z w) = curveDeriv fun t z => X.diff ∅ (c t z) w from funext fun z =>
      curveDeriv_linearMap (LinearMap.proj z : (S'.Point → X.carrier) →ₗ[ℂ] X.carrier) (hC w)]
    exact BorelSpace.curveDeriv_mem (hC w) fun t => comp_mem_regularMaps (c t)
      (fun a ha => section_mem_of_mem_prodRing (hc a ha) t) (X.homogeneous.regular ∅ w)
  have h (z : S'.Point) (w : X.carrier) :
      X.diff ∅ (φ.toFun z) (L z w) + L z (X.diff ∅ (φ.toFun z) w) = e z • w := by
    have h := FurtherTheory.curveDeriv_apply (hD z) (hD z w)
    simp only [X.diff_empty_diff_empty] at h
    rw [curveDeriv_smul_vec (he z), h₀] at h
    exact (add_comm _ _).trans h.symm
  have hR (g : G') (z : S'.Point) (w : X.carrier) :
      L (((g, 1, 1) : EquivGroup G' n 1) • z) (X.rep (φ.groupHom (g, 1, 1)) w) =
        X.rep (φ.groupHom (g, 1, 1)) (L z w) := by
    refine Eq.trans (congrArg curveDeriv (funext fun t => ?_))
      (curveDeriv_linearMap (X.rep (φ.groupHom (g, 1, 1))) (hD z w))
    rw [hG]
    exact X.diff_empty_smul (φ.hom (g, 1, 1)) (c t z) w
  exact ⟨L, hL, hR, fun z w => (congrArg₂ (fun u v : X.carrier => u + v)
    (diff_empty φ hF z (L z w)) (congrArg (L z) (diff_empty φ hF z w))).trans (h z w)⟩

/-- The composite of a closure map with a map of spaces with one copy of `B`. -/
def compMorphism (ψ : BorelSpace.Morphism S'' S') : DiagonalMorphism S'' S where
  toFun z := φ.toFun (ψ.toFun z)
  hom := φ.hom.comp (restrictHom G' n ψ.copies)
  regular a ha := ψ.regular _ (φ.regular a ha)
  regular_hom a ha := mem_equivGroupRing_comp_restrictHom ψ.copies (φ.regular_hom a ha)
  map_smul h z := by
    rw [ψ.map_smul, φ.map_smul]
    refine congrArg (fun g : EquivGroup G n 2 => g • _) (Prod.ext rfl (Prod.ext ?_ rfl))
    funext k
    exact congrArg h.2.1 (Subsingleton.elim _ _)

/-- Property. A factorization pulls back along a composite in two steps. -/
theorem pullback_compMorphism (ψ : BorelSpace.Morphism S'' S') (X : MixedFactorization S F) :
    (compMorphism φ ψ).pullbackObj (fun z => hF (ψ.toFun z)) X =
      ψ.pullbackObj (φ.pullbackObj hF X) := by
  have hc : Root.mapCopy (n := n) ψ.copies = Function.Embedding.refl _ :=
    Function.Embedding.ext fun a => Root.ext' (Subsingleton.elim _ _) rfl rfl
  refine eq_of_rep_diff (ψ.pullbackObj (φ.pullbackObj hF X)) (MonoidHom.ext fun h => ?_)
    (funext fun T => ?_) _ _ _ _ _
  · refine congrArg X.rep (Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl))
    exact congrArg h.2.1 (Subsingleton.elim _ _)
  · show _ = Forms.comap (Root.mapCopy ψ.copies) ψ.toFun (φ.pullField X.diff) T
    rw [hc]
    conv_rhs => rw [← Finset.map_refl (s := T), Forms.comap_apply_map]
    rfl

/-- The points of the target, on which the groups of the source act through the homomorphism of the
closure map, the diagonal `B → B²` on `B`. -/
abbrev diagonalSpace : BorelSpace G' R₀' n 1 where
  Point := S.Point
  action := MulAction.compHom S.Point φ.groupHom
  ring := S.ring
  regular_inv := S'.regular_inv
  regular_smul _ ha := prodRing_comp_map φ.groupHom id (fun _ => φ.comp_groupHom_mem)
    (fun _ h => h) (S.regular_smul _ ha)

/-- The restriction of the group to the diagonal, as a closure map. -/
def restriction : DiagonalMorphism (diagonalSpace φ) S where
  toFun := id
  hom := φ.hom
  regular _ ha := ha
  regular_hom := φ.regular_hom
  map_smul _ _ := rfl

/-- The closure map as a map of spaces with one copy of `B`. -/
def equivariantMap : BorelSpace.Morphism S' (diagonalSpace φ) where
  toFun := φ.toFun
  copies := RelEmbedding.refl _
  regular := φ.regular
  map_smul := φ.map_smul

theorem comap_equivariantMap {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n 1) → S.Point → W) :
    (equivariantMap φ).comap m = fun T z => m T (φ.toFun z) := by
  funext T
  show Forms.comap (Function.Embedding.refl _) φ.toFun m T = _
  conv_lhs => rw [← Finset.map_refl (s := T), Forms.comap_apply_map]

/-- Property. The functor restricts the group from `B²` to its diagonal `B` and pulls the
`B`-equivariant factorizations back along the closure map. -/
theorem pullback_eq_comp (F : S.Point → ℂ) : φ.pullback (F := F) (fun _ => rfl) =
    (restriction φ).pullback (fun _ => rfl) ⋙ (equivariantMap φ).pullback :=
  functor_eq (fun X => (eq_of_rep_diff (φ.pullbackObj (fun _ => rfl) X) rfl
      (comap_equivariantMap φ _) _ _ _ _ _).symm)
    fun f => heq_of_eq (comap_equivariantMap φ ((restriction φ).pullField f.field)).symm

end General

/-! ### The functor `cl^*` for any number of copies -/

section AnyNumber

variable {ℓ ℓ' : ℕ}

section Laws

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S' : BorelSpace G R₀ n (ℓ + 1)}
  {S : BorelSpace G R₀ n (ℓ + 2)} (φ : BorelSpace.Morphism S' (S.restrictGroup (closingCopies ℓ)))
  {F : S.Point → ℂ} {F' : S'.Point → ℂ} (hF : ∀ z, F (φ.toFun z) = F' z)
  {X Y : MixedFactorization (S.restrictGroup (closingCopies ℓ)) F}

/-- Property. The parity is unchanged. -/
theorem sign_pullbackHomotopy :
    ((DiagonalMorphism.pullbackHomotopy φ hF).obj
      ((CategoryTheory.Quotient.functor _).obj X)).as.sign = X.sign :=
  rfl

/-- Property. The differential is that at the image point. -/
theorem diff_pullbackHomotopy (z : S'.Point) (w : X.carrier) :
    ((DiagonalMorphism.pullbackHomotopy φ hF).obj
      ((CategoryTheory.Quotient.functor _).obj X)).as.diff ∅ z w = X.diff ∅ (φ.toFun z) w :=
  PullbackSanity.diff_empty φ X z w

/-- Property. The class of a map goes to the class of the map at the image point. -/
theorem map_pullbackHomotopy (f : X ⟶ Y) :
    ∃ g, (DiagonalMorphism.pullbackHomotopy φ hF).map ((CategoryTheory.Quotient.functor _).map f) =
      (CategoryTheory.Quotient.functor _).map g ∧
        ∀ (z : S'.Point) (w : X.carrier), g.field ∅ z w = f.field ∅ (φ.toFun z) w := by
  refine ⟨(φ.pullback ⋙ EquivariantFactorization.ofPotentialEq hF).map f, rfl, fun z w => ?_⟩
  have h := Forms.comap_apply_map (e := Root.mapCopy φ.copies) φ.toFun f.field ∅
  exact LinearMap.congr_fun (congrFun h z) w

end Laws

/-- The point of `𝒳_ℓ` with the copies `σ` of a point of `𝒳_ℓ'`. -/
def copyPoint (σ : Fin ℓ → Fin ℓ') (z : ConfigPoint n ℓ') : ConfigPoint n ℓ :=
  ⟨z.X, z.g ∘ σ, z.Y ∘ σ, fun _ => z.Y_strict _⟩

theorem comp_copyPoint_mem (σ : Fin ℓ → Fin ℓ') {a : ConfigPoint n ℓ → ℂ}
    (ha : a ∈ configRing n ℓ) : (fun z => a (copyPoint σ z)) ∈ configRing n ℓ' := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · exact X_mem_configRing p.1 p.2
    · exact g_mem_configRing (σ p.1) p.2.1 p.2.2
    · exact detInv_mem_configRing (σ k)
    · exact Y_mem_configRing (σ p.1) p.2.1 p.2.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable (n ℓ) in
/-- The closure map, which repeats the first copy of `(g, Y)` as the last one. -/
def closeUp : BorelSpace.Morphism (configurationSpace n (ℓ + 1))
    ((configurationSpace n (ℓ + 2)).restrictGroup (closingCopies ℓ)) where
  toFun := copyPoint (closingCopies ℓ)
  copies := RelEmbedding.refl _
  regular _ := comp_copyPoint_mem _
  map_smul _ _ := rfl

/-- Example. The closure map of the source for any number of copies,
`(X, g_1, Y_1, …, g_ℓ, Y_ℓ) ↦ (X, g_1, Y_1, …, g_ℓ, Y_ℓ, g_1, Y_1)`. -/
theorem exists_closeUp (n ℓ : ℕ) :
    ∃ φ : BorelSpace.Morphism (configurationSpace n (ℓ + 1))
      ((configurationSpace n (ℓ + 2)).restrictGroup (closingCopies ℓ)),
      ∀ z : ConfigPoint n (ℓ + 1), ConfigPoint.X (φ.toFun z) = z.X ∧
        ConfigPoint.g (φ.toFun z) = Fin.snoc z.g (z.g 0) ∧
        ConfigPoint.Y (φ.toFun z) = Fin.snoc z.Y (z.Y 0) := by
  have h {α : Type} (x : Fin (ℓ + 1) → α) : x ∘ closingCopies ℓ = Fin.snoc x (x 0) := by
    rw [closingCopies, Fin.comp_snoc]
    rfl
  exact ⟨closeUp n ℓ, fun z => ⟨rfl, h z.g, h z.Y⟩⟩

variable (n ℓ) in
/-- The projection of `𝒳_ℓ` to its first and its last copy, for `ℓ + 2` in place of `ℓ`. -/
def ends : BorelSpace.Morphism (configurationSpace n (ℓ + 2)) (configurationSpace n 2) where
  toFun := copyPoint ![0, Fin.last _]
  copies := OrderEmbedding.ofStrictMono ![0, Fin.last _]
    (by simp [Fin.strictMono_iff_lt_succ, Fin.last_pos])
  regular _ := comp_copyPoint_mem _
  map_smul h z := ConfigPoint.ext rfl rfl rfl

/-- The potential `Tr (X (Ad g₁ Y₁ - Ad g_ℓ Y_ℓ))` of `𝒳_ℓ`, for `ℓ + 2` in place of `ℓ`. -/
abbrev endPotential (z : ConfigPoint n (ℓ + 2)) : ℂ :=
  potential n ((ends n ℓ).toFun z)

theorem endPotential_closeUp (z : ConfigPoint n (ℓ + 1)) :
    endPotential ((closeUp n ℓ).toFun z) = 0 := by
  simp [potential, ends, closeUp, copyPoint, closingCopies]

variable (n ℓ) in
/-- The functor `cl^*` of the source, from the factorizations of the potential of `𝒳_ℓ` to those of
`0` on `𝒳_(ℓ-1)`, for `ℓ + 2` in place of `ℓ`. -/
abbrev closePull : LargeHomotopyCategory
    ((configurationSpace n (ℓ + 2)).restrictGroup (closingCopies ℓ)) endPotential (split := false) ⥤
      LargeHomotopyCategory (split := false) (configurationSpace n (ℓ + 1)) fun _ => 0 :=
  DiagonalMorphism.pullbackHomotopy (closeUp n ℓ) endPotential_closeUp

/-- Example. A factorization on which every copy of `B` acts lies in the domain of `cl^*` after the
restriction of the group.  One that comes from the first and the last copy closes up to its
differential at the points `(X, g_1, Y_1, g_1, Y_1)`. -/
theorem diff_closePull (X : MixedFactorization (configurationSpace n 2) (potential n))
    (z : ConfigPoint n (ℓ + 1)) (w : X.carrier) :
    (((ends n ℓ).pullbackHomotopy ⋙ restrictGroup (closingCopies ℓ) ⋙ closePull n ℓ).obj
      ((CategoryTheory.Quotient.functor _).obj X)).as.diff ∅ z w =
        X.diff ∅ (copyPoint (fun _ => 0) z) w := by
  let Y := (ends n ℓ).pullbackObj X
  have h (k : Fin 2) : closingCopies ℓ (![0, Fin.last _] k) = 0 := by
    fin_cases k <;> simp [closingCopies]
  have h : (ends n ℓ).toFun ((closeUp n ℓ).toFun z) = copyPoint (fun _ => 0) z :=
    ConfigPoint.ext rfl (funext fun k => congrArg z.g (h k)) (funext fun k => congrArg z.Y (h k))
  refine (PullbackSanity.diff_empty (closeUp n ℓ) (Y.restrictGroupObj (closingCopies ℓ)) z
    w).trans ?_
  refine (LinearMap.congr_fun (RestrictionSanity.diff_empty Y (closingCopies ℓ) _) w).trans ?_
  exact (PullbackSanity.diff_empty (ends n ℓ) X _ w).trans (congrArg (fun z => X.diff ∅ z w) h)

/-- A projection to `𝒳_(ℓ-1)` that forgets one of the two copies that the closure map makes equal,
for `ℓ + 2` in place of `ℓ`. -/
def forgetEnd {σ : Fin (ℓ + 1) → Fin (ℓ + 2)} (hσ : closingCopies ℓ ∘ σ = id) :
    BorelSpace.Morphism ((configurationSpace n (ℓ + 2)).restrictGroup (closingCopies ℓ))
      (configurationSpace n (ℓ + 1)) where
  toFun := copyPoint σ
  copies := RelEmbedding.refl _
  regular _ := comp_copyPoint_mem _
  map_smul h z := by
    have hσ k : closingCopies ℓ (σ k) = k := congrFun hσ k
    refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_)
    · exact congrArg (fun j => h.1 * ConfigPoint.g z (σ k) * (h.2.1 j : GL (Fin n) ℂ)⁻¹) (hσ k)
    · exact congrArg (fun j => ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((h.2.1 j : GL (Fin n) ℂ).val * ConfigPoint.Y z (σ k) *
          ((h.2.1 j : GL (Fin n) ℂ)⁻¹).val)) (hσ k)

theorem forgetEnd_closeUp {σ : Fin (ℓ + 1) → Fin (ℓ + 2)} (hσ : closingCopies ℓ ∘ σ = id)
    (z : ConfigPoint n (ℓ + 1)) : (forgetEnd hσ).toFun ((closeUp n ℓ).toFun z) = z :=
  ConfigPoint.ext rfl (congrArg (z.g ∘ ·) hσ) (congrArg (z.Y ∘ ·) hσ)

theorem comap_refl {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S' S : BorelSpace G R₀ n ℓ}
    {φ : BorelSpace.Morphism S' S} (hφ : φ.copies = RelEmbedding.refl _) {W : Type*}
    [AddCommGroup W] [Module ℂ W] (m : Finset (Root n ℓ) → S.Point → W) :
    φ.comap m = fun T z => m T (φ.toFun z) := by
  have h : Root.mapCopy (n := n) φ.copies = Function.Embedding.refl _ := by rw [hφ]; rfl
  funext T
  rw [BorelSpace.Morphism.comap, h]
  conv_lhs => rw [← Finset.map_refl (s := T), Forms.comap_apply_map]

/-- Property. The functor `cl^*` undoes the pullback along a projection that forgets the first or
the last copy. -/
theorem forgetEnd_comp_pullbackHomotopy {σ : Fin (ℓ + 1) → Fin (ℓ + 2)}
    (hσ : closingCopies ℓ ∘ σ = id) (F : (configurationSpace n (ℓ + 1)).Point → ℂ) :
    (forgetEnd hσ).pullbackHomotopy (F := F) ⋙ DiagonalMorphism.pullbackHomotopy (closeUp n ℓ)
      (fun z => congrArg F (forgetEnd_closeUp hσ z)) = 𝟭 _ := by
  have h {W : Type} [AddCommGroup W] [Module ℂ W]
      (m : Finset (Root n (ℓ + 1)) → (configurationSpace n (ℓ + 1)).Point → W) :
      (closeUp n ℓ).comap ((forgetEnd hσ).comap m) = m := by
    rw [comap_refl (φ := forgetEnd hσ) rfl, comap_refl (φ := closeUp n ℓ) rfl]
    exact funext fun T => funext fun z => congrArg (m T) (forgetEnd_closeUp hσ z)
  refine lift_eq (Φ := (forgetEnd hσ).pullback (F := F) ⋙ (closeUp n ℓ).pullback ⋙
      EquivariantFactorization.ofPotentialEq fun z => congrArg F (forgetEnd_closeUp hσ z))
    (Ψ := 𝟭 (MixedFactorization (configurationSpace n (ℓ + 1)) F)) (fun X => ?_) (fun f => ?_)
    rfl rfl
  · have h := h X.diff
    exact eq_of_rep_diff X rfl h _ _ _ _ _
  · have h := h f.field
    exact heq_of_eq h

end AnyNumber

/-- Property. For two copies the closure of a factorization that is equivariant for `B²` is `cl^*`
of the factorization with its group restricted to the diagonal. -/
theorem restrictGroup_comp_pullbackHomotopy {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S' : BorelSpace G R₀ n 1} {S : BorelSpace G R₀ n 2} (φ : DiagonalMorphism S' S)
    (hφ : ∀ h, φ.hom h = h.1) {F : S.Point → ℂ} {F' : S'.Point → ℂ}
    (hF : ∀ z, F (φ.toFun z) = F' z) :
    CategoryTheory.Quotient.functor _ ⋙ restrictGroup (closingCopies 0) ⋙
        DiagonalMorphism.pullbackHomotopy (φ.toMorphism hφ) hF =
      φ.pullback hF ⋙ CategoryTheory.Quotient.functor _ :=
  congrArg (· ⋙ CategoryTheory.Quotient.functor _) (φ.restrictGroup_comp_pullback hφ hF)

theorem closeUp_zero (z : ConfigPoint n 1) : (closeUp n 0).toFun z =
    (⟨z.X, fun _ => z.g 0, fun _ => z.Y 0, fun _ => z.Y_strict 0⟩ : ConfigPoint n 2) :=
  ConfigPoint.ext rfl (funext fun _ => congrArg z.g (Subsingleton.elim (α := Fin 1) _ _))
    (funext fun _ => congrArg z.Y (Subsingleton.elim (α := Fin 1) _ _))

/-- The Koszul complex of `det (g₁⁻¹ g₂) - 1`, closed up. -/
abbrev closedKoszul : LargeHomotopyCategory (split := false) (configurationSpace 1 1) fun _ => 0 :=
  (DiagonalMorphism.pullbackHomotopy (closeUp 1 0) fun z =>
      (congrArg (potential 1) (closeUp_zero z)).trans (potential_closureMap z)).obj
    ((CategoryTheory.Quotient.functor _).obj (diagonalKoszul (closingCopies 0)))

/-- Example. The functor `cl^*` is defined on this complex, on which only the diagonal `B` acts; its
value has no differential. -/
theorem diff_closedKoszul (z : ConfigPoint 1 1) : closedKoszul.as.diff ∅ z = 0 := by
  refine LinearMap.ext fun v => (PullbackSanity.diff_empty (closeUp 1 0)
    (diagonalKoszul (closingCopies 0)) z v).trans ((diff_diagonalKoszul _ _ v).trans ?_)
  have h : ratio ((closeUp 1 0).toFun z) = 1 := by
    rw [closeUp_zero]
    exact inv_mul_cancel _
  rw [h, Units.val_one, sub_self, zero_mul]
  rfl

/-- Example. It is not zero up to homotopy. -/
theorem not_isZero_closedKoszul : ¬ Limits.IsZero closedKoszul := by
  intro h
  let f : closedKoszul.as ⟶ closedKoszul.as :=
    { field := 0
      homogeneous := BorelSpace.isHomogeneous_zero _
      comm := fun m _ => by simp }
  exact PullbackSanity.id_not_homotopic_zero_of_diff (f := f) rfl
    (⟨0, 1, 0, fun _ _ _ _ => rfl⟩ : ConfigPoint 1 1) (diff_closedKoszul _)
    (v := show closedKoszul.as.carrier from ((1, 0) : ℂ × ℂ))
    (fun h => one_ne_zero (α := ℂ) (congrArg Prod.fst h))
    ((Quotient.functor_map_eq_iff _ _ _).1 (h.eq_of_src _ _))

/-! ### The closure map from `𝒳_1` to `𝒳_2` -/

/-- Example. The closure map of the source, for two copies, is `(X, g, Y) ↦ (X, g, Y, g, Y)`. -/
theorem toFun_closureMap (z : ConfigPoint n 1) : (closureMap n).toFun z =
    (⟨z.X, fun _ => z.g 0, fun _ => z.Y 0, fun _ => z.Y_strict 0⟩ : ConfigPoint n 2) :=
  rfl

/-- The projection `𝒳_2 → 𝒳_1` that forgets the copy `k`. -/
abbrev projection (n : ℕ) (k : Fin 2) :
    BorelSpace.Morphism (configurationSpace n 2) (configurationSpace n 1) :=
  (forgetCopy n 1 k).toMorphism

theorem projection_closureMap (k : Fin 2) (z : ConfigPoint n 1) :
    (projection n k).toFun ((closureMap n).toFun z) = z :=
  ConfigPoint.ext rfl (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
    (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

theorem pullField_comap (k : Fin 2) {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (f : (configurationSpace n 1).Field W W') :
    (closureMap n).pullField ((projection n k).comap f) = f := by
  funext T z
  refine LinearMap.ext fun w => ((closureMap n).pullField_apply _ T z w).trans ?_
  have hT (A : Finset (Root n 1))
      (hA : splitRoots A T = T.map (Root.mapCopy (projection n k).copies)) :
      (projection n k).comap f (splitRoots A T) ((closureMap n).toFun z) w = f T z w := by
    rw [hA, BorelSpace.Morphism.comap, Forms.comap_apply_map]
    exact congrArg (fun y => f T y w) (projection_closureMap k z)
  have hc (a : Root n 1) : (projection n k).copies a.copy = k.rev := by
    rw [Subsingleton.elim a.copy 0]
    fin_cases k <;> rfl
  have h0 (A : Finset (Root n 1)) {b : Root n 2} (hb : b ∈ splitRoots A T) (hk : b.copy = k) :
      (projection n k).comap f (splitRoots A T) ((closureMap n).toFun z) w = 0 := by
    rw [BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne]
    · rfl
    rintro U hU
    rw [hU] at hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hb
    exact Fin.succAbove_ne k _ hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [Finset.sum_eq_single ∅]
    · rw [hT]
      · simp
      · ext b
        simp [splitRoots, Root.mapCopy, hc]
    · intro A hA hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
      rw [h0 A (b := a.moveTo 0) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)) rfl,
        smul_zero]
    · simp
  · rw [Finset.sum_eq_single T]
    · rw [hT]
      · simp
      · ext b
        simp [splitRoots, Root.mapCopy, hc]
    · intro A hA hne
      obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.2 fun h => hne ((Finset.mem_powerset.1 hA).antisymm h)
      rw [h0 A (b := a.moveTo 1) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)) rfl,
        smul_zero]
    · simp

theorem pullRep_comp_groupHom (k : Fin 2) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 1) W) :
    ((projection n k).pullRep ρ).comp (closureMap n).groupHom = ρ :=
  MonoidHom.ext fun h => congrArg ρ (Prod.ext rfl (Prod.ext (funext fun i => by
    rw [Subsingleton.elim i 0]; rfl) rfl))

/-- Property. A factorization on `𝒳_1`, pulled back to `𝒳_2` along either projection and then along
the closure map, is the factorization. -/
theorem pullback_projection (k : Fin 2) {F : (configurationSpace n 1).Point → ℂ}
    (Z : MixedFactorization (configurationSpace n 1) F) :
    (closureMap n).pullbackObj (fun z => congrArg F (projection_closureMap k z))
      ((projection n k).pullbackObj Z) = Z :=
  eq_of_rep_diff Z (pullRep_comp_groupHom k Z.rep) (pullField_comap k Z.diff) _ _ _ _ _

/-- Property. So is a map of factorizations. -/
theorem pullback_projection_comp (k : Fin 2) (F : (configurationSpace n 1).Point → ℂ) :
    (projection n k).pullback (F := F) ⋙
      (closureMap n).pullback (fun z => congrArg F (projection_closureMap k z)) = 𝟭 _ :=
  functor_eq (pullback_projection k) fun f => heq_of_eq (pullField_comap k f.field)

/-- A factorization of the potential of `𝒳_2`, closed up. -/
abbrev closure (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    MixedFactorization (configurationSpace n 1) fun _ => 0 :=
  (closureMap n).pullbackObj potential_closureMap X

theorem transition_closureMap (z : ConfigPoint n 1) : transition ((closureMap n).toFun z) = 1 :=
  congrArg (fun g : GL (Fin n) ℂ => g.val) (inv_mul_cancel (z.g 0))

/-- Example. Closed up, the unit contracts with the entries below the diagonal of `g⁻¹ X g`; the
entries of `g₁⁻¹ g₂` vanish. -/
theorem diff_unit (n : ℕ) :
    ∃ (X : MixedFactorization (configurationSpace n 2) (potential n))
      (e : Module.Basis (Finset (Root n 2)) ℂ X.carrier),
      (∀ z A A', A'.card < A.card → e.repr (X.diff ∅ z (e A)) A' = koszulCoeff unitRow z A A') ∧
      ∀ (a : Root n 2) (z : ConfigPoint n 1), e.repr ((closure X).diff ∅ z (e {a})) ∅ =
        if a.copy = 0 then ((z.g 0)⁻¹.val * z.X * (z.g 0).val) a.col a.row else 0 := by
  obtain ⟨X, e, -, -, hd, -⟩ := exists_isUnitFactorization n
  refine ⟨X, e, hd, fun a z => ?_⟩
  refine (congrArg (fun w => e.repr w ∅) (diff_empty (closureMap n) _ z (e {a}))).trans ?_
  refine (hd _ {a} ∅ (by simp)).trans ?_
  rw [koszulCoeff, Finset.sum_singleton, if_pos (by simp), Forms.shuffle_empty_right, one_mul,
    unitRow, transition_closureMap, one_apply_ne a.row_lt_col.ne']
  rfl

/-- Example. Closed up, the crossing of the strands `i` and `i + 1` contracts with the difference of
two diagonal entries of `g⁻¹ X g`. -/
theorem diff_crossing (i : Fin (n - 1)) :
    ∃ (X : MixedFactorization (configurationSpace n 2) (potential n))
      (e : Module.Basis (Finset (Root n 2)) ℂ X.carrier),
      (∀ z A A', A'.card < A.card →
        e.repr (X.diff ∅ z (e A)) A' = koszulCoeff (crossingRow i) z A A') ∧
      ∀ z : ConfigPoint n 1, e.repr ((closure X).diff ∅ z (e {crossingRoot i})) ∅ =
        ((z.g 0)⁻¹.val * z.X * (z.g 0).val) (leftStrand i) (leftStrand i) -
          ((z.g 0)⁻¹.val * z.X * (z.g 0).val) (rightStrand i) (rightStrand i) := by
  obtain ⟨X, e, -, -, hd, -⟩ := exists_isPositiveCrossing i
  refine ⟨X, e, hd, fun z => ?_⟩
  refine (congrArg (fun w => e.repr w ∅)
    (diff_empty (closureMap n) _ z (e {crossingRoot i}))).trans ?_
  refine (hd _ {crossingRoot i} ∅ (by simp)).trans ?_
  rw [koszulCoeff, Finset.sum_singleton, if_pos (by simp), Forms.shuffle_empty_right, one_mul,
    crossingRow, if_pos rfl, transition_closureMap, one_apply_eq, one_mul,
    one_apply_ne (show rightStrand i ≠ leftStrand i from (crossingRoot i).row_lt_col.ne'), zero_mul,
    add_zero]
  rfl

/-! ### The critical equations -/

/-- The curve from `(X, g, Y, g, Y)` along which the entry `(i, j)` of the first `Y` grows. -/
def raiseEntry {i j : Fin n} (hij : i < j) (t : ℂ) (z : ConfigPoint n 1) : ConfigPoint n 2 where
  X := z.X
  g _ := z.g 0
  Y k := z.Y 0 + (if k = 0 then t else 0) • Matrix.single i j 1
  Y_strict k p q hpq := by
    have h : ¬(i = p ∧ j = q) := fun h => not_lt.2 hpq (h.1 ▸ h.2 ▸ hij)
    rw [Matrix.add_apply, z.Y_strict 0 p q hpq, Matrix.smul_apply, Matrix.single_apply, if_neg h,
      smul_zero, add_zero]

/-- The elementary matrix `1 + t E_{ji}`. -/
def shear {i j : Fin n} (hij : i < j) (t : ℂ) : GL (Fin n) ℂ :=
  ⟨transvection j i t, transvection j i (-t),
    by rw [transvection_mul_transvection_same _ _ hij.ne']; simp,
    by rw [transvection_mul_transvection_same _ _ hij.ne']; simp⟩

theorem hasDerivAt_shear {i j : Fin n} (hij : i < j) (M Y : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t => (M * ((shear hij t).val * Y * (shear hij t)⁻¹.val)).trace)
      ((Y * M - M * Y) i j) 0 := by
  let E : Matrix (Fin n) (Fin n) ℂ := Matrix.single j i 1
  have hE (A : Matrix (Fin n) (Fin n) ℂ) : (A * E).trace = A i j := by
    rw [trace_mul_single]
    simp
  have hEY : E * Y * E = Y i j • E := by
    simp [E, Matrix.single_mul_mul_single, Matrix.smul_single]
  have h (t : ℂ) : (M * ((shear hij t).val * Y * (shear hij t)⁻¹.val)).trace =
      (M * Y).trace + (t * (Y * M - M * Y) i j - t ^ 2 * (Y i j * M i j)) := by
    have h₁ : (shear hij t).val = 1 + t • E := by simp [shear, transvection, E, Matrix.smul_single]
    have h₂ : (shear hij t)⁻¹.val = 1 - t • E := by
      show transvection j i (-t) = _
      simp [transvection, E, Matrix.smul_single, sub_eq_add_neg, Matrix.single_neg]
    have h₃ : (1 + t • E) * Y * (1 - t • E) = Y + (t • (E * Y - Y * E) - (t ^ 2 * Y i j) • E) := by
      rw [mul_smul, ← hEY]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul]
      module
    have h₄ : (M * (E * Y)).trace = (Y * M) i j := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE]
    rw [h₁, h₂, h₃, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_sub, trace_add, trace_sub, trace_smul, trace_smul, trace_sub, h₄,
      ← Matrix.mul_assoc, hE, hE, Matrix.sub_apply, smul_eq_mul, smul_eq_mul, mul_assoc (t ^ 2)]
  simp only [h]
  simpa using (((hasDerivAt_id (0 : ℂ)).mul_const ((Y * M - M * Y) i j)).fun_sub
    (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const (Y i j * M i j))).const_add (M * Y).trace

/-- The curve from `(X, g, Y, g, Y)` along which the first `g` is sheared. -/
def turnFrame {i j : Fin n} (hij : i < j) (t : ℂ) (z : ConfigPoint n 1) : ConfigPoint n 2 where
  X := z.X
  g k := z.g 0 * if k = 0 then shear hij t else 1
  Y _ := z.Y 0
  Y_strict _ := z.Y_strict 0

/-- Example. A factorization of the potential of `𝒳_2` closes up to one on which the equations of
the critical locus act by zero homotopy: the entries below the diagonal of `g⁻¹ X g`, and those
above the diagonal of its commutator with `Y`. -/
theorem actsByZeroHomotopy_closure
    (X : MixedFactorization (configurationSpace n 2) (potential n))
    {i j : Fin n} (hij : i < j) :
    (ActsByZeroHomotopy (closure X) fun z : ConfigPoint n 1 =>
      ((z.g 0)⁻¹.val * z.X * (z.g 0).val) j i) ∧
    ActsByZeroHomotopy (closure X) fun z : ConfigPoint n 1 =>
      (z.Y 0 * ((z.g 0)⁻¹.val * z.X * (z.g 0).val) -
        (z.g 0)⁻¹.val * z.X * (z.g 0).val * z.Y 0) i j := by
  have hE (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
      (M * Matrix.single a b 1).trace = M b a := by
    rw [trace_mul_single]
    simp
  have hT (z : ConfigPoint n 1) (M : Matrix (Fin n) (Fin n) ℂ) :
      (z.X * ((z.g 0).val * M * (z.g 0)⁻¹.val)).trace =
        ((z.g 0)⁻¹.val * z.X * (z.g 0).val * M).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have key (c : ℂ → ConfigPoint n 1 → ConfigPoint n 2) (e : ConfigPoint n 1 → ℂ)
      (h₀ : ∀ z, c 0 z = (closureMap n).toFun z)
      (hG : ∀ (g : GL (Fin n) ℂ) t (z : ConfigPoint n 1),
        c t (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 1) • z) =
          ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • c t z)
      (hX : ∀ p q, (fun x : ℂ × ConfigPoint n 1 => (c x.1 x.2).X p q) ∈
        prodRing polyRing (configRing n 1))
      (hg : ∀ k p q, (fun x : ℂ × ConfigPoint n 1 => ((c x.1 x.2).g k).val p q) ∈
        prodRing polyRing (configRing n 1))
      (hd : ∀ k, (fun x : ℂ × ConfigPoint n 1 => ((c x.1 x.2).g k).val.det⁻¹) ∈
        prodRing polyRing (configRing n 1))
      (hY : ∀ k p q, (fun x : ℂ × ConfigPoint n 1 => (c x.1 x.2).Y k p q) ∈
        prodRing polyRing (configRing n 1))
      (he : ∀ z, HasDerivAt (fun t => potential n (c t z)) (e z) 0) :
      ActsByZeroHomotopy (closure X) e := by
    refine actsByZeroHomotopy_pullback (closureMap n) potential_closureMap h₀ hG (fun a ha => ?_) he
    change a ∈ configRing n 2 at ha
    show _ ∈ prodRing polyRing (configRing n 1)
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨l, rfl⟩) | ⟨q, rfl⟩
      · exact hX q.1 q.2
      · exact hg q.1 q.2.1 q.2.2
      · exact hd l
      · exact hY q.1 q.2.1 q.2.2
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hX (p q : Fin n) : (fun x : ℂ × ConfigPoint n 1 => x.2.X p q) ∈
      prodRing polyRing (configRing n 1) := snd_mem_prodRing (X_mem_configRing p q)
  have hY (p q : Fin n) : (fun x : ℂ × ConfigPoint n 1 => x.2.Y 0 p q) ∈
      prodRing polyRing (configRing n 1) := snd_mem_prodRing (Y_mem_configRing 0 p q)
  have hg (p q : Fin n) : (fun x : ℂ × ConfigPoint n 1 => (x.2.g 0).val p q) ∈
      prodRing polyRing (configRing n 1) := snd_mem_prodRing (g_mem_configRing 0 p q)
  have hd : (fun x : ℂ × ConfigPoint n 1 => (x.2.g 0).val.det⁻¹) ∈
      prodRing polyRing (configRing n 1) := snd_mem_prodRing (detInv_mem_configRing 0)
  refine ⟨key (raiseEntry hij) _ (fun z => ?_) (fun g t z => ?_) hX (fun _ => hg) (fun _ => hd)
    (fun k p q => ?_) fun z => ?_, key (turnFrame hij) _ (fun z => ?_)
    (fun g t z => ?_) hX (fun k p q => ?_) (fun k => ?_) (fun _ => hY) fun z => ?_⟩
  · exact ConfigPoint.ext rfl rfl (funext fun k => by simp [raiseEntry, closureMap])
  · exact ConfigPoint.ext rfl rfl (funext fun k => by simp [raiseEntry, smul_Y])
  · convert add_mem (hY p q) (fst_mem_prodRing (R' := configRing n 1) (Subalgebra.smul_mem polyRing
      id_mem_polyRing ((if k = 0 then 1 else 0) *
        (Matrix.single i j 1 : Matrix (Fin n) (Fin n) ℂ) p q))) using 1
    funext x
    by_cases hk : k = 0 <;> simp [raiseEntry, hk, Matrix.single_apply, mul_comm]
  · have h (t : ℂ) : potential n (raiseEntry hij t z) =
        t * ((z.g 0)⁻¹.val * z.X * (z.g 0).val) j i := by
      simp only [potential, raiseEntry, if_true, one_ne_zero, if_false, zero_smul, add_zero,
        Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
        trace_smul, smul_eq_mul, hT, hE]
    simp only [h]
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const (((z.g 0)⁻¹.val * z.X * (z.g 0).val) j i)
  · have h : shear hij 0 = 1 := Units.ext (by simp [shear])
    exact ConfigPoint.ext rfl (funext fun k => by simp [turnFrame, closureMap, h]) rfl
  · exact ConfigPoint.ext rfl (funext fun k => by simp [turnFrame, smul_g, mul_assoc])
      (funext fun k => by simp [turnFrame, smul_Y])
  · by_cases hk : k = 0
    · convert add_mem (hg p q) (mul_mem (fst_mem_prodRing (R' := configRing n 1) id_mem_polyRing)
        (Subalgebra.smul_mem _ (hg p j) (if i = q then 1 else 0))) using 1
      funext x
      have e : (x.2.g 0).val * transvection j i x.1 =
          (x.2.g 0).val + x.1 • ((x.2.g 0).val * Matrix.single j i 1) := by
        rw [transvection, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_smul, Matrix.smul_single,
          smul_eq_mul, mul_one]
      show ((x.2.g 0) * if k = 0 then shear hij x.1 else 1).val p q = _
      rw [if_pos hk]
      refine (congrFun (congrFun e p) q).trans ?_
      by_cases h : i = q
      · subst h
        simp
      · simp [h, Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h)]
    · convert hg p q using 1
      funext x
      simp [turnFrame, hk]
  · by_cases hk : k = 0
    · convert hd using 3
      simp [turnFrame, hk, shear, det_transvection_of_ne _ _ hij.ne']
    · convert hd using 3
      simp [turnFrame, hk]
  · have h (t : ℂ) : potential n (turnFrame hij t z) =
        ((z.g 0)⁻¹.val * z.X * (z.g 0).val *
          ((shear hij t).val * z.Y 0 * (shear hij t)⁻¹.val)).trace -
        (z.X * ((z.g 0).val * z.Y 0 * (z.g 0)⁻¹.val)).trace := by
      rw [← hT, ← trace_sub, ← Matrix.mul_sub]
      simp only [potential, turnFrame, if_true, one_ne_zero, if_false, mul_one, _root_.mul_inv_rev,
        Units.val_mul, Matrix.mul_assoc]
    simp only [h]
    exact (hasDerivAt_shear hij _ _).sub_const _

/-! ### The closure map to the reduced space -/

/-- Property. From the reduced space to the free triples the functor is the pullback `j_e^*`. -/
theorem pullback_reducedClosure {F : (reducedSpace n).Point → ℂ}
    (hF : ∀ p, F (FurtherTheory.closureMap n p) = 0) :
    (reducedClosure n).pullback hF = FurtherTheory.closurePullback hF :=
  rfl

/-- Example. On two strands the identity braid closes up to the Koszul complex of `[X, Y] = 0`. -/
theorem diff_identityBraid (p : FreeTriple 2) (w : ℂ × ℂ) :
    ((reducedClosure 2).pullbackObj (F' := fun _ => 0)
      (fun p => neg_eq_zero.2 (reducedPotential_unitPoint p))
        FurtherTheory.ReducedPair.identityBraid).diff ∅ p w =
      (0, (p.X * p.Y - p.Y * p.X) 0 1 * w.1) :=
  FurtherTheory.ClosurePullbackSanity.pullback_identityBraid p w

/-- Example. The crossing of two strands closes up to the Koszul complex of `x₁₁ = x₂₂`. -/
theorem diff_reducedCrossing (p : FreeTriple 2) (w : ℂ × ℂ) :
    ((reducedClosure 2).pullbackObj (F' := fun _ => 0)
      (fun p => neg_eq_zero.2 (reducedPotential_unitPoint p))
        FurtherTheory.ReducedPair.crossing).diff ∅ p w = ((p.X 0 0 - p.X 1 1) * w.2, 0) :=
  FurtherTheory.ClosurePullbackSanity.pullback_crossing p w

/-- The curve from `(X, 1, Y)` along which the invertible matrix is sheared. -/
def turnUnit {i j : Fin n} (hij : i < j) (t : ℂ) (p : FreeTriple n) : ReducedPoint n :=
  ReducedPoint.mk p.X (shear hij t) p.Y p.upper fun _ _ h => p.strictlyUpper h

/-- Example. On every factorization of the reduced potential, pulled back to the free triples, the
entries of the commutator of the two matrices act by zero homotopy. -/
theorem actsByZeroHomotopy_reducedClosure
    (X : MixedFactorization (reducedSpace n) (reducedPotential n)) {i j : Fin n}
    (hij : i < j) :
    ActsByZeroHomotopy
      ((reducedClosure n).pullbackObj (F' := fun _ => 0) reducedPotential_unitPoint X)
      fun p : FreeTriple n => (p.Y * p.X - p.X * p.Y) i j := by
  refine actsByZeroHomotopy_pullback (reducedClosure n) reducedPotential_unitPoint
    (c := turnUnit hij) (fun p => ?_) (fun g t p => ?_) (fun a ha => ?_) fun p => ?_
  · have h : shear hij 0 = 1 := Units.ext (by simp [shear])
    exact ReducedPoint.ext rfl h rfl
  · exact (congrArg (turnUnit hij t) (one_smul (EquivGroup Unit n 1) (p : FreeTriple n))).trans
      (one_smul (EquivGroup Unit n 2) (turnUnit hij t p)).symm
  · change a ∈ FurtherTheory.reducedRing n at ha
    show _ ∈ prodRing polyRing (FreeTriple.functions n)
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | rfl) | ⟨q, rfl⟩
      · exact snd_mem_prodRing (FreeTriple.entry 0 q.1 q.2).2
      · refine Eq.mpr
          (congrArg (· ∈ prodRing polyRing (FreeTriple.functions n)) (funext fun x => ?_))
          (fst_mem_prodRing (R' := FreeTriple.functions n) (add_mem
            (Subalgebra.algebraMap_mem polyRing ((1 : Matrix (Fin n) (Fin n) ℂ) q.1 q.2))
            (Subalgebra.smul_mem polyRing id_mem_polyRing
              ((Matrix.single j i 1 : Matrix (Fin n) (Fin n) ℂ) q.1 q.2))))
        by_cases h : j = q.1 ∧ i = q.2 <;> simp [turnUnit, shear, transvection, h]
      · refine Eq.mpr
          (congrArg (· ∈ prodRing polyRing (FreeTriple.functions n)) (funext fun x => ?_))
          (one_mem (prodRing polyRing (FreeTriple.functions n)))
        simp [turnUnit, shear, det_transvection_of_ne _ _ hij.ne']
        rfl
      · exact snd_mem_prodRing (FreeTriple.entry 1 q.1 q.2).2
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · exact hasDerivAt_shear hij p.X p.Y

/-! ### Corrections -/

/-- Example. Over a point with three strands the product of the generators of the two simple roots,
the first of them in either copy and the second in the other, is the correction of a factorization;
it restricts to plus or minus the product. -/
theorem exists_diff_product (k : Fin 2) :
    ∃ (S' : BorelSpace Unit ⊤ 3 1) (S : BorelSpace Unit ⊤ 3 2) (φ : DiagonalMorphism S' S)
      (X : MixedFactorization S fun _ => 0) (z : S'.Point) (v w : X.carrier), v ≠ 0 ∧
      (∀ U, X.diff U (φ.toFun z) w =
        if U = {⟨k, 0, 1, by decide⟩, ⟨k.rev, 1, 2, by decide⟩} then v else 0) ∧
      (φ.pullbackObj (F' := fun _ => 0) (fun _ => rfl) X).diff
        {⟨0, 0, 1, by decide⟩, ⟨0, 1, 2, by decide⟩} z w = (-1 : ℂ) ^ k.val • v := by
  let T : Finset (Root 3 2) := {simpleRoot k 0, simpleRoot k.rev 1}
  have h (U : Finset (Root 3 2)) := formField_one_apply T U ()
  exact ⟨_, _, borelPointClosure 3, formFactorization (T := T) (by simp [T]) 1, (), (1, 0), (0, 1),
    fun e => one_ne_zero (α := ℂ) (congrArg Prod.fst e), h,
    (diff_product (borelPointClosure 3) _ (a := simpleRoot 0 0) (b := simpleRoot 0 1) (by decide) h
      _).trans (if_pos rfl)⟩

/-! ### Lines -/

/-- Example. If the two copies of `B` act on a line by powers of their entries, then `B` acts on the
closed line by the sum of the exponents. -/
theorem rep_powerLine (m : Fin 2 → ℕ) (h : EquivGroup Unit 1 1) (v : ℂ) :
    ((borelPointClosure 1).pullbackObj (F' := fun _ => 0) (fun _ => rfl) (powerLine m)).rep h v =
      (h.2.1 0 : GL (Fin 1) ℂ).val 0 0 ^ (m 0 + m 1) * v := by
  show (∏ k : Fin 2, (h.2.1 0 : GL (Fin 1) ℂ).val 0 0 ^ m k) * v = _
  rw [Fin.prod_univ_two, pow_add]

/-- Example. The lines on which one copy of `B` acts by its entry close up to the same line. -/
theorem pullbackObj_powerLine :
    (borelPointClosure 1).pullbackObj (F' := fun _ => 0) (fun _ => rfl) (powerLine ![1, 0]) =
      (borelPointClosure 1).pullbackObj (fun _ => rfl) (powerLine ![0, 1]) := by
  let φ := borelPointClosure 1
  have h : (powerLine ![1, 0]).rep.comp φ.groupHom = (powerLine ![0, 1]).rep.comp φ.groupHom :=
    MonoidHom.ext fun h => LinearMap.ext fun v =>
      (rep_powerLine ![1, 0] h v).trans (rep_powerLine ![0, 1] h v).symm
  exact eq_of_rep_diff (φ.pullbackObj (fun _ => rfl) (powerLine ![0, 1])) h rfl _ _ _ _ _

/-- The closure map of points for which `B` acts on the image through `B ⊂ G` too. -/
def pointClosure : DiagonalMorphism (pointSpace 1) (pointSpace 2) where
  toFun := id
  hom := ⟨⟨fun h => h.2.1 0, rfl⟩, fun _ _ => rfl⟩
  regular _ ha := ha
  regular_hom a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with ⟨⟨i, j⟩, rfl⟩ | rfl
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩)))
      · have h : (fun h : EquivGroup (GL (Fin 1) ℂ) 1 1 => ((h.2.1 0 : GL (Fin 1) ℂ).val 0 0)⁻¹) ∈
            equivGroupRing (regularFunctions (Fin 1) ℂ) 1 1 :=
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, 0), rfl⟩))
        simpa [det_fin_one] using! h
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul _ _ := rfl

/-- The character `g b₁² b₂³ λ⁵ μ⁷`. -/
def weight : EquivGroup (GL (Fin 1) ℂ) 1 2 →* ℂ where
  toFun h := h.1.val 0 0 * (h.2.1 0 : GL (Fin 1) ℂ).val 0 0 ^ 2 *
    (h.2.1 1 : GL (Fin 1) ℂ).val 0 0 ^ 3 * (h.2.2.1 : ℂ) ^ 5 * (h.2.2.2 : ℂ) ^ 7
  map_one' := by simp
  map_mul' g h := by
    simp [Matrix.mul_apply]
    ring

theorem weight_mem : ⇑weight ∈ equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 := by
  have hg : (fun h : EquivGroup (GL (Fin 1) ℂ) 1 2 => h.1.val 0 0) ∈
      equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 := Algebra.subset_adjoin (Or.inl (Or.inl
    (Or.inl ⟨fun g => g.val 0 0, Algebra.subset_adjoin (Or.inl ⟨(0, 0), rfl⟩), rfl⟩)))
  have hb (k : Fin 2) : (fun h : EquivGroup (GL (Fin 1) ℂ) 1 2 =>
      (h.2.1 k : GL (Fin 1) ℂ).val 0 0) ∈ equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, 0, 0), rfl⟩)))
  have hl : (fun h : EquivGroup (GL (Fin 1) ℂ) 1 2 => (h.2.2.1 : ℂ)) ∈
      equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hm : (fun h : EquivGroup (GL (Fin 1) ℂ) 1 2 => (h.2.2.2 : ℂ)) ∈
      equivGroupRing (regularFunctions (Fin 1) ℂ) 1 2 :=
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  exact mul_mem (mul_mem (mul_mem (mul_mem hg (pow_mem (hb 0) 2)) (pow_mem (hb 1) 3))
    (pow_mem hl 5)) (pow_mem hm 7)

/-- The line on which the groups act by the character. -/
def line : MixedFactorization (pointSpace 2) fun _ => 0 :=
  EquivariantFactorization.ofStrict (W := ℂ) (pointSpace 2) (fun _ => 0)
    { toFun := fun h => weight h • LinearMap.id
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' := fun g h => LinearMap.ext fun v => by simp [mul_assoc, mul_left_comm] }
    (smul_vec_mem_regularMaps weight_mem)
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl) (fun _ => 0) (fun _ => Submodule.zero_mem _)
    (fun _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ => by simp)

/-- Example. On the closed line `B` acts by the product of the characters of `G` and of the two
copies of `B`. -/
theorem rep_line (h : EquivGroup (GL (Fin 1) ℂ) 1 1) (v : ℂ) :
    (pointClosure.pullbackObj (fun _ => rfl) line).rep h v =
      (h.2.1 0 : GL (Fin 1) ℂ).val 0 0 ^ 6 * (h.2.2.1 : ℂ) ^ 5 * (h.2.2.2 : ℂ) ^ 7 * v := by
  generalize hb : (h.2.1 0 : GL (Fin 1) ℂ).val 0 0 = b
  show (h.2.1 0 : GL (Fin 1) ℂ).val 0 0 * (h.2.1 0 : GL (Fin 1) ℂ).val 0 0 ^ 2 *
    (h.2.1 0 : GL (Fin 1) ℂ).val 0 0 ^ 3 * (h.2.2.1 : ℂ) ^ 5 * (h.2.2.2 : ℂ) ^ 7 * v = _
  rw [hb]
  ring

/-- Example. The pullback does not collapse: the closed line is not zero up to homotopy. -/
theorem not_isZero_line : ¬ Limits.IsZero
    ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj
      (pointClosure.pullbackObj (F' := fun _ => 0) (fun _ => rfl) line)) := by
  intro h
  let X := pointClosure.pullbackObj (F' := fun _ => 0) (fun _ => rfl) line
  let f : X ⟶ X :=
    { field := 0
      homogeneous := BorelSpace.isHomogeneous_zero _
      comm := fun m _ => by simp }
  refine PullbackSanity.id_not_homotopic_zero_of_diff (f := f) rfl () ?_
    (v := show X.carrier from (1 : ℂ)) (one_ne_zero (α := ℂ))
    ((Quotient.functor_map_eq_iff _ _ _).1 (h.eq_of_src _ _))
  refine LinearMap.ext fun w => (diff_empty pointClosure _ () w).trans ?_
  show Forms.single ∅ (fun _ => (0 : ℂ →ₗ[ℂ] ℂ)) ∅ () w = 0
  rw [Forms.single_apply_self]
  rfl

end MatrixFactorization.DiagonalPullbackSanity

end
