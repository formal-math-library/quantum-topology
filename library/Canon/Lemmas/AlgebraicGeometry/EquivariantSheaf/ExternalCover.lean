import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductColimit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FlatCover

/-!
# Coherent sheaves on a product as quotients of external products

If the charts of two covers are complements of divisors, then the ideal sheaves of the products of
charts are external products, so that every coherent sheaf on the product is a quotient of a finite
sum of external products of flat coherent sheaves.

## Main results

* `FurtherTheory.exists_external_cover`
-/

open CategoryTheory Limits TensorProduct AlgebraicGeometry GradedRingDiagram External

open scoped nonZeroDivisors

noncomputable section

namespace FurtherTheory

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {M M' : X.Modules} {N N' : Y.Modules}

/-- A map of modules that is injective in all weights on an open is so on all its sections. -/
theorem injective_totMapLin (φ : M ⟶ M') (U : P)
    (h : ∀ i, Function.Injective (φ.hom.app (⟨U, i⟩ : X.Site))) :
    Function.Injective (totMapLin U φ) := fun y z hyz => DFinsupp.ext fun i => h i <| by
  rw [← totMapLin_apply, ← totMapLin_apply, hyz]

/-- A map of external products is bijective on an open if the two maps are. -/
theorem bijective_externalMap_app (φ : M ⟶ M') (ψ : N ⟶ N') (A : (X.prod Y).Site)
    (hφ : ∀ i, Function.Bijective (φ.hom.app (⟨A.pos.1, i⟩ : X.Site)))
    (hψ : ∀ i, Function.Bijective (ψ.hom.app (⟨A.pos.2, i⟩ : Y.Site))) :
    Function.Bijective ((External.map φ ψ).hom.app A) := by
  refine ⟨fun z z' hz => Subtype.ext (TensorProduct.map_injective_of_flat_flat _ _
    (injective_totMapLin φ _ fun i => (hφ i).1) (injective_totMapLin ψ _ fun i => (hψ i).1)
    (congrArg Subtype.val hz)), fun ⟨z, hz⟩ => ?_⟩
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hz'
    exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩
  | smul c z _ hz =>
    obtain ⟨a, ha⟩ := hz
    exact ⟨c • a, (map_smul _ c a).trans (congrArg (c • ·) ha)⟩
  | mem z hz =>
    obtain ⟨i, j, x, y, h, rfl⟩ := hz
    obtain ⟨x, rfl⟩ := (hφ i).2 x
    obtain ⟨y, rfl⟩ := (hψ j).2 y
    exact ⟨weightTmul M N A h x y, Subtype.ext (pairTotMap_totOf φ ψ A.pos i j x y)⟩

/-- **The tensor of free generators is a free generator** of the external product. -/
theorem bijective_map_weightTmul {A : X.Site} {B : Y.Site} {x : M.obj.obj A} {y : N.obj.obj B}
    (hx : ∀ D : X.Site, A.pos ≤ D.pos → Function.Bijective fun f : A ⟶ D => M.obj.map f x)
    (hy : ∀ D : Y.Site, B.pos ≤ D.pos → Function.Bijective fun f : B ⟶ D => N.obj.map f y)
    {k : ℤ} (hk : A.wt + B.wt = k) (D : (X.prod Y).Site) (hD : (A.pos, B.pos) ≤ D.pos) :
    Function.Bijective fun f : (⟨(A.pos, B.pos), k⟩ : (X.prod Y).Site) ⟶ D =>
      (External.obj M N).obj.map f (weightTmul M N ⟨(A.pos, B.pos), k⟩ hk x y) := by
  subst hk
  have h := (bijective_externalMap_app (corepDesc M x) (corepDesc N y) D
    (fun i => hx ⟨D.pos.1, i⟩ hD.1) fun i => hy ⟨D.pos.2, i⟩ hD.2).comp (freeToPair_bijective A B D)
  have hgen : (External.map (corepDesc M x) (corepDesc N y)).hom.app (pairSite A B)
      (pairGenerator A B) = weightTmul M N (pairSite A B) rfl x y :=
    Subtype.ext ((pairTotMap_totOf _ _ (A.pos, B.pos) _ _ _ _).trans
      (congrArg₂ (fun a b => totOf M _ _ a ⊗ₜ[ℂ] totOf N _ _ b) (corepDesc_one M x)
        (corepDesc_one N y)))
  have hf : (fun f : pairSite A B ⟶ D =>
      (External.obj M N).obj.map f (weightTmul M N (pairSite A B) rfl x y)) =
      (External.map (corepDesc M x) (corepDesc N y)).hom.app D ∘ freeToPair A B D := by
    rw [← hgen]
    exact funext fun f => (ConcreteCategory.congr_hom
      ((External.map (corepDesc M x) (corepDesc N y)).hom.naturality f) (pairGenerator A B)).symm
  rw [hf]
  exact h

/-- The ideal sheaves of a product of charts are external products. -/
theorem isPowerIdeal_external {v : P} {w : Q} {D : ChartDivisor X v} {E : ChartDivisor Y w} {k : ℕ}
    {d e : ℤ} (hM : IsPowerIdeal D k d M) (hN : IsPowerIdeal E k e N) :
    IsPowerIdeal (D.prod E) k (d + e) (External.obj M N) := by
  obtain ⟨x, hx, hx'⟩ := hM
  obtain ⟨y, hy, hy'⟩ := hN
  have hwt (U : P × Q) :
      d + k * D.wt U.1 + (e + k * E.wt U.2) = d + e + k * (D.prod E).wt U := by
    show _ = d + e + k * (D.wt U.1 + E.wt U.2)
    ring
  refine ⟨fun U => weightTmul M N ⟨U, _⟩ (hwt U) (x U.1) (y U.2), fun U A hA =>
    bijective_map_weightTmul (A := ⟨U.1, _⟩) (B := ⟨U.2, _⟩) (hx U.1) (hy U.2) (hwt U) A hA,
    fun U V h u hu => ?_⟩
  obtain ⟨a, -, ha⟩ := D.exists_unit h.1
  obtain ⟨b, -, hb⟩ := E.exists_unit h.2
  have hu' : u = (a ⊗ₜ[ℂ] b : X.ring V.1 ⊗[ℂ] Y.ring V.2) := by
    refine (mul_cancel_right_mem_nonZeroDivisors ((D.prod E).fn_regular V)).1 (hu.symm.trans ?_)
    show X.res h.1 (D.fn U.1) ⊗ₜ[ℂ] Y.res h.2 (E.fn U.2) = _
    rw [ha, hb]
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
  have e1 (W : P × Q) := sectionTmul_totOf M N (hwt W) (x W.1) (y W.2)
  refine (congrArg _ (e1 U).symm).trans (Eq.trans ?_ (congrArg _ (e1 V)))
  rw [totRes_sectionTmul, hx' _ _ h.1 a ha, hy' _ _ h.2 b hb, hu']
  refine (smul_sectionTmul M N (a ^ k) (b ^ k) _ _).symm.trans (congrArg (· • _) ?_)
  exact (Algebra.TensorProduct.tmul_pow a b k).symm

/-- **Every coherent sheaf on a product** of covers by complements of divisors is a quotient of a
finite sum of external products of flat coherent sheaves. -/
theorem exists_external_cover [IsNoetherianFlat X] [IsNoetherianFlat Y] [HasIntersections P]
    [HasIntersections Q] [Finite P] [Finite Q] [IsDivisorial X] [IsDivisorial Y]
    {K : (X.prod Y).Modules} (hK : IsCoherent K) :
    ∃ (J : Type) (_ : Finite J) (A : J → X.Modules) (B : J → Y.Modules)
      (f : ∀ j, ((externalProduct X Y).obj (A j)).obj (B j) ⟶ K),
      (∀ j, isCoherentFlat X (A j)) ∧ (∀ j, isCoherentFlat Y (B j)) ∧ Epi (Sigma.desc f) := by
  obtain ⟨J, hJ, L, f, hL, hf⟩ := exists_cover (fun L => ∃ A B, isCoherentFlat X A ∧
    isCoherentFlat Y B ∧ L = ((externalProduct X Y).obj A).obj B) (fun U => by
      obtain ⟨v, hv, ⟨D⟩⟩ := IsDivisorial.exists_divisor (X := X) U.1
      obtain ⟨w, hw, ⟨E⟩⟩ := IsDivisorial.exists_divisor (X := Y) U.2
      exact ⟨(v, w), ⟨hv, hw⟩, D.prod E, fun k e => ⟨_, ⟨_, _, isCoherentFlat_powerIdeal D k 0,
        isCoherentFlat_powerIdeal E k e, rfl⟩, by
          have := isPowerIdeal_external (isPowerIdeal_powerIdeal D k 0)
            (isPowerIdeal_powerIdeal E k e)
          rwa [zero_add] at this⟩⟩) hK
  choose A B hA hB hL using hL
  obtain rfl : L = _ := funext hL
  exact ⟨J, hJ, A, B, f, hA, hB, hf⟩

end FurtherTheory

end
