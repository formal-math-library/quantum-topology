import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Evaluation
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Charts

/-!
# Duality of sheaves on products of affine opens

Let `E`, `E'` be modules on `X × S` with an evaluation into `W` which, on the boxes over two
affine charts and their overlap, identifies the sections of `E'` with the linear forms on those
of `E`. A duality of functions with the sections of `W` on these boxes gives a duality of the two
pairs of charts, hence a perfect pairing of the two complexes `pairDiff`. The functional defining
the form on a pullback of a module of the curve commutes with change of the base.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_sheafDuality`.
* `AlgebraicGeometry.DetCohomology.map_apply_of_pullbackFst`.
* `ClassicalLanglands.DetCohomology.Lattice.ChartDuality.diffPairing_isPerfect`.
-/

noncomputable section

universe u v

open CategoryTheory Limits Opposite TopologicalSpace Polynomial
open ClassicalLanglands.CurveBridge

namespace ClassicalLanglands.DetCohomology.Lattice

open _root_.DetCohomology

variable {R : Type u} [CommRing R] {M M' M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁]
  {t : M ≃ₗ[R] M} {ι : M₀ →ₗ[R] M} {ι' : M₁ →ₗ[R] M} {j : N₀ →ₗ[R] M'} {j' : N₁ →ₗ[R] M'}

/-- Negating the first chart on both sides keeps a duality. -/
def ChartDuality.negFirst (P : ChartDuality t ι ι' j j') : ChartDuality t (-ι) ι' (-j) j' where
  B := P.B
  bounded := P.bounded
  nondegenerate := P.nondegenerate
  exists_rep := P.exists_rep
  perp₀ n := by
    rw [LinearMap.range_neg, ← P.perp₀]
    simp
  perp₁ := P.perp₁
  injective₀ := neg_injective.comp P.injective₀
  injective₁ := P.injective₁

/-- The pairing of the differences `second chart - first chart` of two dual pairs of charts. -/
def ChartDuality.diffPairing (P : ChartDuality t ι ι' j j') :
    Pairing (ι'.comp (LinearMap.snd R M₀ M₁) - ι.comp (LinearMap.fst R M₀ M₁))
      (j'.comp (LinearMap.snd R N₀ N₁) - j.comp (LinearMap.fst R N₀ N₁)) where
  β := -P.B.comp (ι.comp (LinearMap.fst R M₀ M₁))
  γ := -P.B.compl₂ (j'.comp (LinearMap.snd R N₀ N₁))
  compat := fun m n => by
    have h₀ : P.B (ι m.1) (j n.1) = 0 := (P.perp₀ _).2 ⟨_, rfl⟩ m.1
    have h₁ : P.B (ι' m.2) (j' n.2) = 0 := (P.perp₁ _).2 ⟨_, rfl⟩ m.2
    simp [h₀, h₁]

theorem ChartDuality.diffPairing_β (P : ChartDuality t ι ι' j j') (m : M₀ × M₁) (n : M') :
    P.diffPairing.β m n = -P.B (ι m.1) n :=
  rfl

theorem ChartDuality.diffPairing_γ (P : ChartDuality t ι ι' j j') (m : M) (n : N₀ × N₁) :
    P.diffPairing.γ m n = -P.B m (j' n.2) :=
  rfl

variable [Module R[X] M₀] [IsScalarTower R R[X] M₀] [Module R[X] M₁] [IsScalarTower R R[X] M₁]

/-- The pairing of the differences of dual pairs of finite projective charts is perfect. -/
theorem ChartDuality.diffPairing_isPerfect [Module.Finite R[X] M₀] [Module.Projective R[X] M₀]
    [Module.Finite R[X] M₁] [Module.Projective R[X] M₁] [Module.Projective R M]
    (P : ChartDuality t ι ι' j j') (h : IsChart t ι) (h' : IsChart t.symm ι')
    (a : Res (ι'.comp (LinearMap.snd R M₀ M₁) - ι.comp (LinearMap.fst R M₀ M₁)))
    (b : Res (j'.comp (LinearMap.snd R N₀ N₁) - j.comp (LinearMap.fst R N₀ N₁))) :
    P.diffPairing.IsPerfect := by
  have key : ∀ (d : M₀ × M₁ →ₗ[R] M) (d' : N₀ × N₁ →ₗ[R] M') (Q : Pairing d d'),
      d = (-ι).coprod ι' → d' = (-j).coprod j' → Q.β = P.negFirst.pairing.β →
        Q.γ = P.negFirst.pairing.γ → Res d → Res d' → Q.IsPerfect := by
    rintro d d' ⟨β, γ, c⟩ rfl rfl rfl rfl a b
    exact P.negFirst.isPerfect h.neg h' a b
  refine key _ _ _ ?_ ?_ ?_ rfl a b
  · ext p <;> simp
  · ext p <;> simp
  · ext m n <;> simp [negFirst, pairing, diffPairing]

end ClassicalLanglands.DetCohomology.Lattice

namespace AlgebraicGeometry.DetCohomology

open ClassicalLanglands.DetCohomology.Lattice

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {V : S.left.Opens} {E E' W : (Total f S).Modules}

/-- On boxes over an affine open of the curve and the locus where a function on it is invertible,
every section is, up to a unit, the restriction of one on the larger box. -/
theorem exists_unit_smul_mem_range_resBox [E.IsQuasicoherent] {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (hV : IsAffineOpen V) (h : U' ≤ U)
    {t : Γ(X, U)} (ht : X.basicOpen t = U') {u : Γ(X, U')ˣ}
    (hu : X.presheaf.map (homOfLE h).op t = u) (m : Γ(E, box f S U' V)) :
    ∃ v : Γ(Total f S, box f S U' V)ˣ,
      (v : Γ(Total f S, box f S U' V)) • m ∈ LinearMap.range (resBox (E := E) (V := V) h) := by
  let g : Γ(Total f S, box f S U V) :=
    (pullback.fst f S.hom).appLE U (box f S U V) (box_le_preimage_fst U V) t
  have hg : (Total f S).basicOpen g ≤ box f S U' V := by
    intro z hz
    refine ⟨?_, ((Total f S).basicOpen_le g hz).2⟩
    rw [← ht, Scheme.preimage_basicOpen]
    simp only [g, Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res] at hz
    exact hz.2
  obtain ⟨n, x, hx⟩ := Scheme.Modules.exists_pow_smul_eq_res (M := E) (box_mono h le_rfl)
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (isAffineOpen_box hU hV))
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (isAffineOpen_box hU' hV)) g hg m
  refine ⟨Units.map ((pullback.fst f S.hom).appLE U' (box f S U' V)
    (box_le_preimage_fst U' V)).hom.toMonoidHom u ^ n, x, ?_⟩
  refine Eq.trans hx.symm ?_
  rw [Units.val_pow_eq_pow_val]
  refine congrArg (· ^ n • m) ?_
  exact (resFunBox_appLE_fst h t).trans (congrArg _ hu)

variable {U₀ U₁ : X.Opens}

/-- **Duality of sheaves on boxes.**  An evaluation identifying the sections of `E'` with the
linear forms with values in `W` on those of `E` makes the two pairs of charts dual, by a duality
of functions and sections of `W` whose form depends only on the product. -/
theorem exists_sheafDuality [E.IsQuasicoherent] (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
    (hU : IsAffineOpen (U₀ ⊓ U₁)) (hV : IsAffineOpen V) {t : Γ(X, U₀)} {s : Γ(X, U₁)}
    (ht : X.basicOpen t = U₀ ⊓ U₁) (hs : X.basicOpen s = U₀ ⊓ U₁) {u : Γ(X, U₀ ⊓ U₁)ˣ}
    (htu : X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op t = u)
    (hsu : X.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op s = ↑u⁻¹)
    {u' : Γ(Total f S, box f S (U₀ ⊓ U₁) V)ˣ}
    (P : ChartDuality (unitEquiv (R := Γ(S.left, V)) (M := Γ(Total f S, box f S (U₀ ⊓ U₁) V)) u')
      (resFunBox (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).toLinearMap
      (resFunBox (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).toLinearMap
      (resBox (E := W) inf_le_left) (resBox (E := W) inf_le_right))
    (hP : ∀ a w, P.B a w = P.B 1 (a • w))
    (ev : Γ(E, box f S (U₀ ⊓ U₁) V) →ₗ[Γ(Total f S, box f S (U₀ ⊓ U₁) V)]
      Γ(E', box f S (U₀ ⊓ U₁) V) →ₗ[Γ(Total f S, box f S (U₀ ⊓ U₁) V)]
        Γ(W, box f S (U₀ ⊓ U₁) V))
    (ev₀ : Γ(E, box f S U₀ V) →ₗ[Γ(Total f S, box f S U₀ V)]
      Γ(E', box f S U₀ V) →ₗ[Γ(Total f S, box f S U₀ V)] Γ(W, box f S U₀ V))
    (ev₁ : Γ(E, box f S U₁ V) →ₗ[Γ(Total f S, box f S U₁ V)]
      Γ(E', box f S U₁ V) →ₗ[Γ(Total f S, box f S U₁ V)] Γ(W, box f S U₁ V))
    (hev : Function.Bijective ev.flip) (hev₀ : Function.Bijective ev₀.flip)
    (hev₁ : Function.Bijective ev₁.flip)
    (h₀ : ∀ p n, ev (resBox inf_le_left p) (resBox inf_le_left n) =
      resBox inf_le_left (ev₀ p n))
    (h₁ : ∀ p n, ev (resBox inf_le_right p) (resBox inf_le_right n) =
      resBox inf_le_right (ev₁ p n)) :
    ∃ Q : ChartDuality (unitEquiv (R := Γ(S.left, V)) (M := Γ(E, box f S (U₀ ⊓ U₁) V)) u')
      (resBox (E := E) (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) (resBox (E := E) inf_le_right)
      (resBox (E := E') (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) (resBox (E := E') inf_le_right),
      ∀ m n, Q.B m n = P.B 1 (ev m n) :=
  P.exists_evaluation hP (fun a w => W.map_smul _ a w) (fun a w => W.map_smul _ a w)
    (fun a p => E.map_smul _ a p) (fun a p => E.map_smul _ a p)
    (exists_unit_smul_mem_range_resBox hU₀ hU hV inf_le_left ht htu)
    (exists_unit_smul_mem_range_resBox hU₁ hU hV inf_le_right hs hsu)
    (fun a m => (mul_smul (u' : Γ(Total f S, box f S (U₀ ⊓ U₁) V)) a m).symm)
    ev ev₀ ev₁ hev hev₀ hev₁ h₀ h₁

/-- Functionals on pullbacks of a module of the curve that agree on pulled back sections commute
with semilinear maps fixing pulled back sections. -/
theorem map_apply_of_pullbackFst {S' : Over (Spec (.of k))} {V' : S'.left.Opens}
    (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {ψ : Γ(S.left, V) →+* Γ(S'.left, V')}
    (hψ : ∀ c, ψ (constants S.hom V c) = constants S'.hom V' c) {ρ : Γ(M, U) → k}
    {r : Γ((Scheme.Modules.pullback (pullback.fst f S.hom)).obj M, box f S U V) →ₗ[Γ(S.left, V)]
      Γ(S.left, V)}
    {r' : Γ((Scheme.Modules.pullback (pullback.fst f S'.hom)).obj M, box f S' U V')
      →ₗ[Γ(S'.left, V')] Γ(S'.left, V')}
    (hr : ∀ w, r (pullbackFst M U V w) = constants S.hom V (ρ w))
    (hr' : ∀ w, r' (pullbackFst M U V' w) = constants S'.hom V' (ρ w))
    (j : Γ((Scheme.Modules.pullback (pullback.fst f S.hom)).obj M, box f S U V) →+
      Γ((Scheme.Modules.pullback (pullback.fst f S'.hom)).obj M, box f S' U V'))
    (hj : ∀ c x, j (c • x) = ψ c • j x)
    (hjp : ∀ w, j (pullbackFst M U V w) = pullbackFst M U V' w) (x) :
    r' (j x) = ψ (r x) := by
  let _ : Module k Γ(M, U) := Module.compHom _ (constants f U)
  have hx := ((isBaseChangeMap_pullbackSection_fst (f := f) (S := S) M hU hV).span_range).ge
    (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [hjp, hr, hr', hψ]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz, map_add]
  | smul c y _ hy =>
    rw [hj, map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul, map_mul]

end AlgebraicGeometry.DetCohomology

end
