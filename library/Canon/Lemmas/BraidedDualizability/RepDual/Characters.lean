/-
Representations of a finite commutative group with enough characters as families of vector
spaces indexed by the characters.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Points
import Canon.Lemmas.PrTensor.TwistedRep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Eigenspace decomposition of representations

* `BraidedDualizability.RepDual.IsCharBasis`: a finite family of characters with both
  orthogonality relations, for an order that is invertible in the field.
* `IsCharBasis.prod`: such families of two groups give one of their product.
* `IsCharBasis.equivalence`: the representations are the families of their eigenspaces, by a
  linear equivalence that takes the line of a character to its point family
  (`IsCharBasis.nonempty_charRepIso`).
* `BraidedDualizability.RepDual.isCharBasis_sign`: the two characters of `ℤˣ`, for `2 ≠ 0`.
-/

universe u

namespace BraidedDualizability.RepDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor PrTensorLemmas FamilyDual

variable {k : Type u} [Field k]

attribute [local instance] famPreadditive famLinear

/-- A finite family of characters of a finite commutative group satisfies both orthogonality
relations for a nonzero constant. -/
def IsCharBasis {G : Type} [CommGroup G] [Fintype G] {S : Type u} [Fintype S]
    (χ : S → G →* k) : Prop :=
  ∃ c : k, c ≠ 0 ∧ (∀ g : G, (g = 1 → ∑ s, χ s g = c) ∧ (g ≠ 1 → ∑ s, χ s g = 0)) ∧
    ∀ s t : S, (s = t → ∑ g, χ t g * χ s g⁻¹ = c) ∧ (s ≠ t → ∑ g, χ t g * χ s g⁻¹ = 0)

section Product

variable {G H R : Type} [CommGroup G] [Fintype G] [CommGroup H] [Fintype H] [CommGroup R]
  [Fintype R] {S T : Type u} [Fintype S] [Fintype T] {χ : S → G →* k} {ψ : T → H →* k}

/-- The products of characters of two groups form a family with both orthogonality relations
on a group that is their product by two homomorphisms. -/
theorem IsCharBasis.prod (hχ : IsCharBasis χ) (hψ : IsCharBasis ψ) {p : R →* G} {q : R →* H}
    (hpq : Function.Bijective fun r => (p r, q r)) :
    IsCharBasis fun st : S × T => (χ st.1).comp p * (ψ st.2).comp q := by
  obtain ⟨c, hc, hc₁, hc₂⟩ := hχ
  obtain ⟨d, hd, hd₁, hd₂⟩ := hψ
  refine ⟨c * d, mul_ne_zero hc hd, fun r => ?_, fun st st' => ?_⟩
  · have h : ∑ st : S × T, ((χ st.1).comp p * (ψ st.2).comp q) r =
        (∑ s, χ s (p r)) * ∑ t, ψ t (q r) := by
      rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
      rfl
    refine ⟨fun hr => ?_, fun hr => ?_⟩ <;> rw [h]
    · rw [(hc₁ _).1 (by rw [hr, map_one]), (hd₁ _).1 (by rw [hr, map_one])]
    · have : p r ≠ 1 ∨ q r ≠ 1 := by
        by_contra hh
        exact hr (hpq.1 (Prod.ext ((not_not.1 fun h₁ => hh (Or.inl h₁)).trans (map_one p).symm)
          ((not_not.1 fun h₂ => hh (Or.inr h₂)).trans (map_one q).symm)))
      rcases this with h' | h'
      · rw [(hc₁ _).2 h', zero_mul]
      · rw [(hd₁ _).2 h', mul_zero]
  · have h : ∑ r, ((χ st'.1).comp p * (ψ st'.2).comp q) r *
          ((χ st.1).comp p * (ψ st.2).comp q) r⁻¹ =
        (∑ g, χ st'.1 g * χ st.1 g⁻¹) * ∑ a, ψ st'.2 a * ψ st.2 a⁻¹ := by
      rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_bijective _ hpq _ _ fun r => ?_
      simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, map_inv]
      ring
    refine ⟨fun hst => ?_, fun hst => ?_⟩ <;> rw [h]
    · rw [(hc₂ _ _).1 (congrArg Prod.fst hst), (hd₂ _ _).1 (congrArg Prod.snd hst)]
    · by_cases h₁ : st.1 = st'.1
      · rw [(hd₂ _ _).2 fun h₂ => hst (Prod.ext h₁ h₂), mul_zero]
      · rw [(hc₂ _ _).2 h₁, zero_mul]

end Product

section Equivalence

variable {G : Type} [CommGroup G] [Fintype G] {S : Type u}

/-- The eigenspace of a character in a representation. -/
def eigenspace (χ : G →* k) (X : Action (ModuleCat.{u} k) G) : Submodule k X.V where
  carrier := {v | ∀ g, (X.ρ g).hom v = χ g • v}
  add_mem' hv hw g := by rw [map_add, hv g, hw g, smul_add]
  zero_mem' g := by rw [map_zero, smul_zero]
  smul_mem' a v hv g := by rw [map_smul, hv g, smul_comm]

omit [Fintype G] in
/-- A morphism of representations carries eigenvectors to eigenvectors. -/
theorem map_mem_eigenspace (χ : G →* k) {X Y : Action (ModuleCat.{u} k) G} (f : X ⟶ Y)
    {v : X.V} (hv : v ∈ eigenspace χ X) : f.hom.hom v ∈ eigenspace χ Y := fun g => by
  have h := congrArg (fun φ : X.V ⟶ Y.V => φ.hom v) (f.comm g)
  change f.hom.hom ((X.ρ g).hom v) = (Y.ρ g).hom (f.hom.hom v) at h
  rw [← h, hv g, map_smul]

/-- The eigenspace of a character, as a functor. -/
@[simps]
def eigenFunctor (χ : G →* k) : Action (ModuleCat.{u} k) G ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (eigenspace χ X)
  map f := ModuleCat.ofHom (f.hom.hom.restrict fun _ => map_mem_eigenspace χ f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The family of the eigenspaces of a family of characters. -/
abbrev eigenFamily (χ : S → G →* k) : Action (ModuleCat.{u} k) G ⥤ Fam k S :=
  Functor.pi' fun s => eigenFunctor (χ s)

/-- A family of vector spaces as the representation acting on each through its character. -/
noncomputable def diagonalRep (χ : S → G →* k) : Fam k S ⥤ Action (ModuleCat.{u} k) G where
  obj X :=
    { V := ModuleCat.of k (∀ s, X s)
      ρ :=
        { toFun g := ModuleCat.ofHom (LinearMap.pi fun s => χ s g • LinearMap.proj s)
          map_one' := by
            refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun s => ?_)
            simp
          map_mul' g h := by
            rw [End.mul_def]
            refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun s => ?_)
            simp [smul_smul] } }
  map f :=
    { hom := ModuleCat.ofHom (LinearMap.pi fun s => (f s).hom ∘ₗ LinearMap.proj s)
      comm g := by
        refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun s => ?_)
        exact (f s).hom.map_smul (χ s g) (v s) }
  map_id _ := rfl
  map_comp _ _ := rfl

omit [Fintype G] in
/-- The action of a diagonal representation in a degree. -/
theorem diagonalRep_ρ_apply (χ : S → G →* k) (X : Fam k S) (g : G) (v : ∀ s, X s) (s : S) :
    (((diagonalRep χ).obj X).ρ g).hom v s = χ s g • v s :=
  rfl

variable [Fintype S] {χ : S → G →* k} (hχ : IsCharBasis χ)

include hχ in
/-- Different members of the family are different characters. -/
theorem IsCharBasis.eq_of_eq {s t : S} (h : χ s = χ t) : s = t := by
  obtain ⟨c, hc, -, hc₂⟩ := hχ
  by_contra hst
  have h₁ := (hc₂ s t).2 hst
  rw [← h, (hc₂ s s).1 rfl] at h₁
  exact hc h₁

/-- The orthogonality constant. -/
noncomputable def IsCharBasis.const : k :=
  hχ.choose

/-- The orthogonality constant is invertible. -/
theorem IsCharBasis.inv_const_mul_const : hχ.const⁻¹ * hχ.const = 1 :=
  inv_mul_cancel₀ hχ.choose_spec.1

/-- The projection to the eigenspace of one of the characters. -/
noncomputable def IsCharBasis.projection (s : S) (X : Action (ModuleCat.{u} k) G) :
    X.V →ₗ[k] eigenspace (χ s) X :=
  LinearMap.codRestrict _ (hχ.const⁻¹ • ∑ g, χ s g⁻¹ • (X.ρ g).hom) fun v a => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rw [smul_comm (χ s a), Finset.smul_sum (r := χ s a)]
    refine congrArg _ (Fintype.sum_bijective _ (Group.mulLeft_bijective a) _ _ fun g => ?_)
    have h := congrArg (fun φ : X.V ⟶ X.V => φ.hom v) (X.ρ.map_mul a g)
    change (X.ρ (a * g)).hom v = (X.ρ a).hom ((X.ρ g).hom v) at h
    rw [h, smul_smul, ← map_mul, mul_inv_rev, mul_comm g⁻¹ a⁻¹, mul_inv_cancel_left]

/-- The projection on elements. -/
theorem IsCharBasis.coe_projection (s : S) (X : Action (ModuleCat.{u} k) G) (v : X.V) :
    (hχ.projection s X v : X.V) = hχ.const⁻¹ • ∑ g, χ s g⁻¹ • (X.ρ g).hom v := by
  simp [IsCharBasis.projection]

/-- A vector is the sum of its projections. -/
theorem IsCharBasis.sum_projection (X : Action (ModuleCat.{u} k) G) (v : X.V) :
    ∑ s, (hχ.projection s X v : X.V) = v := by
  simp only [hχ.coe_projection, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single 1]
  · rw [(hχ.choose_spec.2.1 _).1 inv_one, smul_smul]
    change (hχ.const⁻¹ * hχ.const) • (X.ρ 1).hom v = v
    rw [hχ.inv_const_mul_const, one_smul, map_one]
    rfl
  · intro g _ hg
    rw [(hχ.choose_spec.2.1 _).2 (by simpa using hg), zero_smul]
  · simp

/-- The projection is the identity on its eigenspace and vanishes on the others. -/
theorem IsCharBasis.projection_of_mem (s t : S) (X : Action (ModuleCat.{u} k) G) {v : X.V}
    (hv : v ∈ eigenspace (χ t) X) :
    (s = t → (hχ.projection s X v : X.V) = v) ∧ (s ≠ t → hχ.projection s X v = 0) := by
  have h : (hχ.projection s X v : X.V) = (hχ.const⁻¹ * ∑ g, χ t g * χ s g⁻¹) • v := by
    rw [hχ.coe_projection, mul_smul, Finset.sum_smul]
    exact congrArg _ (Finset.sum_congr rfl fun g _ => by rw [hv g, smul_smul, mul_comm])
  refine ⟨fun hst => ?_, fun hst => Subtype.ext ?_⟩
  · rw [h, (hχ.choose_spec.2.2 _ _).1 hst]
    change (hχ.const⁻¹ * hχ.const) • v = v
    rw [hχ.inv_const_mul_const, one_smul]
  · rw [h, (hχ.choose_spec.2.2 _ _).2 hst, mul_zero, zero_smul]
    rfl

include hχ in
/-- A vector of a diagonal representation that is an eigenvector of one of the characters is
concentrated in that degree. -/
theorem IsCharBasis.apply_eq_zero_of_mem {X : Fam k S} {v : ∀ s, X s} {s t : S}
    (hv : v ∈ eigenspace (χ s) ((diagonalRep χ).obj X)) (h : t ≠ s) : v t = 0 := by
  by_contra h0
  refine h (hχ.eq_of_eq (MonoidHom.ext fun g => ?_))
  have h₁ : χ t g • v t = χ s g • v t := congrFun (hv g) t
  exact smul_left_injective k h0 h₁

/-- A representation is the sum of its eigenspaces. -/
noncomputable def IsCharBasis.decompose (X : Action (ModuleCat.{u} k) G) :
    X ≅ (diagonalRep χ).obj ((eigenFamily χ).obj X) :=
  Action.mkIso
    (LinearEquiv.toModuleIso
      { LinearMap.pi (fun s => hχ.projection s X) with
        invFun := fun w => ∑ s, (w s : eigenspace (χ s) X).1
        left_inv := fun v => hχ.sum_projection X v
        right_inv := fun w => funext fun s => by
          classical
          change hχ.projection s X (∑ t, (w t : eigenspace (χ t) X).1) = w s
          rw [map_sum, Finset.sum_eq_single s]
          · exact Subtype.ext ((hχ.projection_of_mem s s X (w s).2).1 rfl)
          · exact fun t _ ht => (hχ.projection_of_mem s t X (w t).2).2 (Ne.symm ht)
          · simp })
    fun g => by
      refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun s => Subtype.ext ?_)
      change (hχ.projection s X ((X.ρ g).hom v) : X.V) = χ s g • (hχ.projection s X v : X.V)
      rw [← (hχ.projection s X v).2 g]
      simp only [hχ.coe_projection, map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
      have h₁ := congrArg (fun φ : X.V ⟶ X.V => φ.hom v) (X.ρ.map_mul a g)
      have h₂ := congrArg (fun φ : X.V ⟶ X.V => φ.hom v) (X.ρ.map_mul g a)
      rw [mul_comm g a] at h₂
      exact h₁.symm.trans h₂

open scoped Classical in
/-- The eigenspace of a diagonal representation is its member in that degree. -/
noncomputable def IsCharBasis.eigenspaceDiagonal (X : Fam k S) (s : S) :
    eigenspace (χ s) ((diagonalRep χ).obj X) ≃ₗ[k] X s where
  toFun v := v.1 s
  invFun x := ⟨(Pi.single s x : ∀ t, X t), fun g => funext fun t => by
    rw [diagonalRep_ρ_apply]
    change χ t g • (Pi.single s x : ∀ t, X t) t = χ s g • (Pi.single s x : ∀ t, X t) t
    by_cases h : t = s
    · subst h
      rfl
    · rw [Pi.single_eq_of_ne h, smul_zero, smul_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext (funext fun t => by
    by_cases h : t = s
    · subst h
      exact Pi.single_eq_same t _
    · exact (Pi.single_eq_of_ne h _).trans (hχ.apply_eq_zero_of_mem v.2 h).symm)
  right_inv x := Pi.single_eq_same (M := fun t => X t) s x

/-- Representations are the families of their eigenspaces. -/
noncomputable def IsCharBasis.equivalence : Action (ModuleCat.{u} k) G ≌ Fam k S :=
  CategoryTheory.Equivalence.mk (eigenFamily χ) (diagonalRep χ)
    (NatIso.ofComponents (fun X => hχ.decompose X) fun {X Y} f => by
      refine Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun v => funext fun s => ?_))
      refine Subtype.ext ?_
      change (hχ.projection s Y (f.hom.hom v) : Y.V) = f.hom.hom (hχ.projection s X v : X.V)
      simp only [hχ.coe_projection, map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun g _ => congrArg _ ?_)
      exact (congrArg (fun φ : X.V ⟶ Y.V => φ.hom v) (f.comm g)).symm)
    (NatIso.ofComponents (fun X => isoMk fun s => (hχ.eigenspaceDiagonal X s).toModuleIso)
      fun _ => funext fun _ => rfl)

/-- The equivalence is additive. -/
theorem IsCharBasis.additive_equivalence : hχ.equivalence.functor.Additive :=
  ⟨funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩

/-- The equivalence is linear. -/
theorem IsCharBasis.linear_equivalence : hχ.equivalence.functor.Linear k :=
  ⟨fun _ _ => funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩

include hχ in
/-- The line of a character of the family is taken to its point family. -/
theorem IsCharBasis.nonempty_charRepIso (r : S) :
    Nonempty (hχ.equivalence.functor.obj (charRep (χ r)) ≅ point k r) := by
  classical
  refine ⟨isoMk fun s => if h : r = s then ?_ else Limits.IsZero.iso ?_ (isZero_point h)⟩
  · subst h
    exact LinearEquiv.toModuleIso
      (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ (eq_top_iff.2 fun x _ g => rfl).symm)
        ).symm ≪≫ (pointIso r).symm
  · refine @ModuleCat.isZero_of_subsingleton k _ _ ⟨fun v w => ?_⟩
    have key : ∀ v : eigenspace (χ s) (charRep (χ r)), v = 0 := fun v => Subtype.ext (by
      by_contra h0
      refine h (hχ.eq_of_eq (MonoidHom.ext fun g => ?_))
      exact smul_left_injective k h0 (v.2 g))
    exact (key v).trans (key w).symm

end Equivalence

section Sign

/-- The trivial and the sign character of `ℤˣ`. -/
def signChars (k : Type u) [Field k] (b : ULift.{u} Bool) : ℤˣ →* k :=
  if b.down then (Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ) else 1

/-- For `2 ≠ 0` the two characters of `ℤˣ` satisfy both orthogonality relations. -/
theorem isCharBasis_sign (k : Type u) [Field k] [NeZero (2 : k)] :
    IsCharBasis (signChars k) := by
  have hS : ∀ f : ULift.{u} Bool → k, ∑ s, f s = f ⟨true⟩ + f ⟨false⟩ := fun f => by
    rw [← Equiv.ulift.symm.sum_comp f, Fintype.sum_bool]
    rfl
  have hG : ∀ f : ℤˣ → k, ∑ g, f g = f 1 + f (-1) := fun f => by
    rw [UnitsInt.univ, Finset.sum_pair (by decide)]
  refine ⟨2, NeZero.ne _, fun g => ?_, ?_⟩
  · rw [hS]
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp [signChars, one_add_one_eq_two]
    · simp [signChars]
  · rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rw [hG] <;> simp [signChars, one_add_one_eq_two]

end Sign

end BraidedDualizability.RepDual
