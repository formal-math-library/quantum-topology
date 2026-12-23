/-
Contractions of products of subquotients.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom
import Mathlib.Data.Matrix.Mul

/-!
# Contractions of products of subquotients

A linear map from the coordinates of one subquotient to those dual to another pairs their tensor
product into the functions on a closed subscheme.  On sections of a subquotient pulled back,
restricted and pulled back again, a point of that subscheme sees only the pullback.

## Main definitions and results

* `GradedRingDiagram.Subquotient.pairSum`, `GradedRingDiagram.Subquotient.contraction`
* `GradedRingDiagram.Subquotient.comp_mem_span_of_mem_num`, `comp_mem_span_of_mem_den`
-/

open Matrix

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {κ κ' : Type} [Fintype κ']

/-- The sum over the coordinates of the second factor of those of the image of the first. -/
def pairSum {R : Type} [CommRing R] (f : (κ → R) →ₗ[R] (κ' → R)) : (κ × κ' → R) →ₗ[R] R :=
  ∑ p, LinearMap.proj p ∘ₗ f ∘ₗ LinearMap.funLeft R R fun q => (q, p)

theorem pairSum_apply {R : Type} [CommRing R] (f : (κ → R) →ₗ[R] (κ' → R)) (v : κ × κ' → R) :
    pairSum f v = ∑ p, f (fun q => v (q, p)) p := by
  simp [pairSum, LinearMap.funLeft, Function.comp_def]

theorem pairSum_mul {R : Type} [CommRing R] (f : (κ → R) →ₗ[R] (κ' → R)) (a : κ → R) (b : κ' → R) :
    pairSum f (fun p => a p.1 * b p.2) = f a ⬝ᵥ b := by
  rw [pairSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  show f (fun q => a q * b p) p = f a p * b p
  rw [show (fun q => a q * b p) = b p • a from funext fun q => mul_comm _ _, map_smul]
  exact mul_comm _ _

variable {P : Type} [Preorder P] {Z : GradedRingDiagram P} {A : Z.Subquotient κ}
  {B : Z.Subquotient κ'} {W : Z.Subquotient PUnit} {m : ℤ}

/-- **The contraction of a product** by a natural map `f` of coordinates of degree `m`. -/
def contraction (f : ∀ U, (κ → Z.ring U) →ₗ[Z.ring U] (κ' → Z.ring U))
    (K : ∀ U, Ideal (Z.ring U)) (hexp : W.exp PUnit.unit = 0) (hnum : ∀ U, W.num U = ⊤)
    (hK : ∀ U, ∀ r ∈ K U, (fun _ => r) ∈ W.den U)
    (hnat : ∀ {U V : P} (h : U ≤ V) (v : κ → Z.ring U), Z.res h ∘ f U v = f V (Z.res h ∘ v))
    (hpiece : ∀ U (v : κ → Z.ring U) (k : ℤ), (∀ q, v q ∈ Z.piece U (k - A.exp q)) →
      ∀ p, f U v p ∈ Z.piece U (k + m + B.exp p))
    (hden : ∀ U a b, (a ∈ A.den U ∧ b ∈ B.num U) ∨ (a ∈ A.num U ∧ b ∈ B.den U) →
      f U a ⬝ᵥ b ∈ K U) :
    (A.tensorSpan B).LinearHom W m where
  lin U := LinearMap.pi fun _ => pairSum (f U)
  mem_num U _ _ := (hnum U).symm ▸ Submodule.mem_top
  mem_den U v hv' hv := by
    refine hK U (pairSum (f U) v) ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    clear hv hv'
    rw [map_add]
    refine add_mem ?_ ?_
    · induction hx using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hu
        rw [pairSum_mul]
        exact hden U a b (Or.inl ⟨ha, hb⟩)
      | zero => rw [map_zero]; exact zero_mem _
      | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
      | smul r s _ hs => rw [map_smul]; exact Ideal.mul_mem_left _ r hs
    · induction hy using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hu
        rw [pairSum_mul]
        exact hden U a b (Or.inr ⟨ha, hb⟩)
      | zero => rw [map_zero]; exact zero_mem _
      | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
      | smul r s _ hs => rw [map_smul]; exact Ideal.mul_mem_left _ r hs
  piece U v k _ hv j := by
    rw [hexp, sub_zero]
    show pairSum (f U) v ∈ _
    rw [pairSum_apply]
    refine Submodule.sum_mem _ fun p _ => ?_
    have h := hpiece U (fun q => v (q, p)) (k - B.exp p) (fun q => by
      rw [show k - B.exp p - A.exp q = k - (A.exp q + B.exp p) by ring]
      exact hv (q, p)) p
    rwa [show k - B.exp p + m + B.exp p = k + m by ring] at h
  natural {U V} h v _ := by
    have e : Z.res h (pairSum (f U) v) = pairSum (f V) (Z.res h ∘ v) := by
      rw [pairSum_apply, pairSum_apply, map_sum]
      exact Finset.sum_congr rfl fun p _ => congrFun (hnat h fun q => v (q, p)) p
    convert Submodule.zero_mem (W.den V) using 1
    exact funext fun _ => sub_eq_zero.2 e

variable {Q S : Type} [Preorder Q] [Preorder S] {Y : GradedRingDiagram Q} {D : GradedRingDiagram S}
  {T : D.Subquotient κ} (φ : Map Z Y) (ψ : Map Y D) {I : ∀ U, Ideal (Y.ring U)}
  {hI : ∀ {U V : Q} (h : U ≤ V), ∀ x ∈ I U, Y.res h x ∈ I V} {U : P} {C : Type} [CommRing C]
  (θ : Z.ring U →+* C)

omit [Fintype κ'] in
/-- A ring map sends a span into a submodule when it does so with its generators. -/
theorem comp_mem_of_mem_span {R : Type} [CommRing R] (g : R →+* C) {s : Set (κ → R)}
    {M : Submodule C (κ → C)} (h : ∀ x ∈ s, g ∘ x ∈ M) {u : κ → R}
    (hu : u ∈ Submodule.span R s) : g ∘ u ∈ M := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact (show g ∘ (0 : κ → R) = 0 from funext fun _ => map_zero g) ▸ zero_mem M
  | add x y _ _ hx hy =>
    exact (show g ∘ (x + y) = g ∘ x + g ∘ y from funext fun _ => map_add g _ _) ▸ add_mem hx hy
  | smul r x _ hx =>
    exact (show g ∘ (r • x) = g r • (g ∘ x) from funext fun _ => map_mul g _ _) ▸
      Submodule.smul_mem M _ hx

omit [Fintype κ'] in
/-- A point sees the sections of a pullback of a restricted pullback as pulled back sections. -/
theorem comp_mem_span_of_mem_num {a : κ → Z.ring U}
    (ha : a ∈ (((T.pullbackSpan ψ).restrictTo I hI).pullbackSpan φ).num U) :
    θ ∘ a ∈ Submodule.span C ((θ.comp ((φ.app U).comp (ψ.app (φ.base U))).toRingHom ∘ ·) ''
      (T.num (ψ.base (φ.base U)) : Set (κ → D.ring (ψ.base (φ.base U))))) := by
  refine comp_mem_of_mem_span θ ?_ ha
  rintro _ ⟨y, hy, rfl⟩
  refine comp_mem_of_mem_span (θ.comp (φ.app U).toRingHom) ?_ hy
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨x, hx, rfl⟩

omit [Fintype κ'] in
/-- A point of the subscheme sees the sections set to zero as pullbacks of such. -/
theorem comp_mem_span_of_mem_den (hθ : ∀ r ∈ I (φ.base U), θ (φ.app U r) = 0) {a : κ → Z.ring U}
    (ha : a ∈ (((T.pullbackSpan ψ).restrictTo I hI).pullbackSpan φ).den U) :
    θ ∘ a ∈ Submodule.span C ((θ.comp ((φ.app U).comp (ψ.app (φ.base U))).toRingHom ∘ ·) ''
      (T.den (ψ.base (φ.base U)) : Set (κ → D.ring (ψ.base (φ.base U))))) := by
  refine comp_mem_of_mem_span θ ?_ ha
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hy
  have ht' : θ ∘ (φ.app U ∘ t) = 0 := by
    refine Submodule.smul_induction_on ht (fun r hr x _ => funext fun i => ?_) fun x y hx hy => ?_
    · simp [hθ r hr]
    · exact funext fun i => by
        simpa using congrArg₂ (· + ·) (congrFun hx i) (congrFun hy i)
  rw [show θ ∘ (φ.app U ∘ (s + t)) = θ ∘ (φ.app U ∘ s) + θ ∘ (φ.app U ∘ t) from
    funext fun i => by simp, ht', add_zero]
  refine comp_mem_of_mem_span (θ.comp (φ.app U).toRingHom) ?_ hs
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨x, hx, rfl⟩

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
