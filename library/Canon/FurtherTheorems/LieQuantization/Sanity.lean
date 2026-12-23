import Canon.Algebra.Lie.Bialgebra.Quantization.Sanity
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.FurtherTheorems.LieQuantization.Tensors
import Canon.Lemmas.Quantization.DrinfeldYetter.QuantizedMap
import Canon.FurtherTheorems.LieQuantization

/-!
# Tests for the categories of Lie bialgebras over power series and of QUE algebras

Lie bialgebras over `k⟦h⟧`: every Lie bialgebra over the ring `k⟦h⟧` in the sense of `LieBialgebra`
whose module is topologically free is one, and when the rank is finite there are no others; the
morphisms agree as well.  The reduction modulo `h` is a Lie bialgebra over `k`, and a Lie bialgebra
over `k` gives one with a bracket and a cobracket multiplied by power series.  A bracket need not
satisfy the Jacobi identity when all its coefficients do.

QUE algebras: a morphism is an isomorphism if and only if it is one modulo `h`, and the plane with
the zero bracket has two QUE algebras that are not isomorphic.

Quantisation: the functor of Etingof and Kazhdan for Lie bialgebras over `k` is a quantisation of
constant Lie bialgebras, every Lie bialgebra over `k⟦h⟧` has a quantisation, its comultiplication is
computed in order one for a Borel subalgebra, and quantisation sees a morphism modulo `h`.
-/

noncomputable section

universe u v w w'

open CategoryTheory FormalLinearMap
open Finset (antidiagonal)
open scoped TensorProduct PowerSeries

namespace FurtherTheorems.LieQuantization.Sanity

open Tensors

variable {k : Type u} [Field k]

section Ring

open FormalHom (Series applySeries_single applySeries_apply)
open FormalHom.Series (mk ofHom tmul tmulBilin coeff_ofHom coeff_mk)

variable {L : Type v} [LieRing L] [LieAlgebra k⟦X⟧ L]

/-- The Lie bialgebra `L` over the ring `k⟦h⟧`, in the sense of `LieBialgebra`, is the module `V⟦h⟧`
with the bracket and the cobracket of `X`, by the isomorphism `e`. -/
def IsModel (X : FormalLieBialgCat.{u, v} k) (B : LieBialgebra k⟦X⟧ L)
    (e : Series X.carrier ≃ₗ[k⟦X⟧] L) : Prop :=
  (∀ x y : X.carrier, ⁅e (cst x), e (cst y)⁆ = e (mk fun n => X.bracket n x y)) ∧
    ∀ x : X.carrier, two e (B.cobracket (e (cst x))) = mk fun n => X.cobracket n x

/-- **Example.** Every Lie bialgebra over the ring `k⟦h⟧`, in the sense of `LieBialgebra`, whose
module is topologically free is an object of the category. -/
theorem exists_isModel {V : Type v} [AddCommGroup V] [Module k V] (B : LieBialgebra k⟦X⟧ L)
    (e : Series V ≃ₗ[k⟦X⟧] L) :
    ∃ (X : FormalLieBialgCat.{u, v} k) (e : Series X.carrier ≃ₗ[k⟦X⟧] L), IsModel X B e := by
  -- the coefficients of the cobracket
  obtain ⟨d, hd⟩ := FormalHom.Series.ofHom_surjective (two e ∘ₗ B.cobracket ∘ₗ e.toLinearMap)
  have hd' : ∀ v, two e (B.cobracket (e v)) = ofHom d v := fun v =>
    (LinearMap.congr_fun hd v).symm
  -- the coefficients of the bracket
  let b : ℕ → V →ₗ[k] V →ₗ[k] V := fun n =>
    LinearMap.mk₂ k (fun x y => (e.symm ⁅e (cst x), e (cst y)⁆).coeff n)
      (fun x x' y => by simp only [cst_add, map_add, add_lie]; rfl)
      (fun c x y => by
        simp only [cst, FormalHom.Series.mk_single_smul, map_smul, smul_lie,
          FormalHom.Series.coeff_C_smul]
        rfl)
      (fun x y y' => by simp only [cst_add, map_add, lie_add]; rfl)
      (fun c x y => by
        simp only [cst, FormalHom.Series.mk_single_smul, map_smul, lie_smul,
          FormalHom.Series.coeff_C_smul]
        rfl)
  have hb (x y : V) : ⁅e (cst x), e (cst y)⁆ = e (mk fun n => b n x y) := by
    rw [← e.symm_apply_eq]
    rfl
  have hl (x : V) (v : Series V) : ⁅e (cst x), e v⁆ = e (ofHom (fun n => b n x) v) := by
    rw [← e.symm_apply_eq]
    exact LinearMap.congr_fun (linearMap_ext (F := e.symm.toLinearMap ∘ₗ br k⟦X⟧ L (e (cst x)) ∘ₗ
      e.toLinearMap) fun y => by rw [ofHom_cst]; rfl) v
  have hr (y : V) (v : Series V) : ⁅e v, e (cst y)⁆ = e (ofHom (fun n => (b n).flip y) v) := by
    rw [← e.symm_apply_eq]
    exact LinearMap.congr_fun (linearMap_ext (F := e.symm.toLinearMap ∘ₗ
      (br k⟦X⟧ L).flip (e (cst y)) ∘ₗ e.toLinearMap) fun x => by rw [ofHom_cst]; rfl) v
  refine ⟨{
    carrier := V
    bracket := b
    cobracket := d
    bracket_self := fun n x => ?_
    jacobi := fun n x y z => ?_
    cobracket_mem_span := fun n x => ?_
    coJacobi := fun n x => ?_
    cocycle := fun n x y => ?_ }, e, hb, fun x => by rw [hd', ofHom_cst]⟩
  · change (e.symm ⁅e (cst x), e (cst x)⁆).coeff n = 0
    rw [lie_self, map_zero]
    rfl
  · have h := congrArg (fun v => (e.symm v).coeff n)
      (leibniz_lie (e (cst x)) (e (cst y)) (e (cst z)))
    simpa only [hb y z, hb x y, hb x z, hr z, hl, ← map_add, e.symm_apply_apply, coeff_ofHom_apply,
      coeff_mk, FormalHom.Series.coeff_add, Pi.add_apply, LinearMap.flip_apply,
      ← Finset.sum_add_distrib] using h
  · have h := coeff_two_mem_span e (B.cobracket_mem_span (e (cst x))) n
    rwa [hd', ofHom_cst] at h
  · have h := congrArg (fun t => (three e t).coeff n) (LinearMap.congr_fun B.coJacobi (e (cst x)))
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe, ← leftComm_eq,
      map_add, three_leftComm, three_lTensor hd', three_rTensor hd', hd', ofHom_cst,
      FormalHom.Series.coeff_add, Pi.add_apply, coeff_ofHom_const] at h
    simp only [coeff_ofHom_apply, coeff_mk, map_sum, ← Finset.sum_add_distrib] at h
    exact h
  · have h := congrArg (fun t => (two e t).coeff n) (cobracket_lie B (e (cst x)) (e (cst y)))
    have hl' (x : V) : ∀ v, br k⟦X⟧ L (e (cst x)) (e v) = e (ofHom (fun n => b n x) v) := hl x
    simp only [hb, lie_eq, map_sub, map_add, two_rTensor (hl' _), two_lTensor (hl' _), hd',
      ofHom_cst, FormalHom.Series.coeff_add, FormalHom.Series.coeff_sub, Pi.add_apply,
      Pi.sub_apply, coeff_ofHom_apply, coeff_mk, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib] at h
    exact h

section Bracket

variable (X : FormalLieBialgCat.{u, v} k)

/-- The bracket of a Lie bialgebra over `k⟦h⟧` on the module `V⟦h⟧`. -/
def lieB : Series X.carrier →ₗ[k⟦X⟧] Series X.carrier →ₗ[k⟦X⟧] Series X.carrier :=
  (tmulBilin k X.carrier X.carrier).compr₂ (ofHom fun n => TensorProduct.lift (X.bracket n))

theorem lieB_cst_cst (x y : X.carrier) :
    lieB X (cst x) (cst y) = mk fun n => X.bracket n x y := by
  refine FormalHom.Series.ext (funext fun n => ?_)
  rw [lieB, LinearMap.compr₂_apply, FormalHom.Series.tmulBilin_apply,
    FormalHom.Series.tmul_mk_single, coeff_ofHom, coeff_mk, coeff_mk, applySeries_single,
    TensorProduct.lift.tmul]

theorem lieB_cst (x : X.carrier) : lieB X (cst x) = ofHom fun n => X.bracket n x :=
  linearMap_ext fun y => by
    rw [lieB_cst_cst]
    exact FormalHom.Series.ext (funext fun n => by simp [applySeries_single])

theorem lieB_flip_cst (y : X.carrier) :
    (lieB X).flip (cst y) = ofHom fun n => (X.bracket n).flip y :=
  linearMap_ext fun x => by
    rw [LinearMap.flip_apply, lieB_cst_cst]
    exact FormalHom.Series.ext (funext fun n => by simp [applySeries_single])

theorem lieB_self (v : Series X.carrier) : lieB X v v = 0 := by
  refine FormalHom.Series.ext (funext fun n => ?_)
  rw [lieB, LinearMap.compr₂_apply, FormalHom.Series.tmulBilin_apply, coeff_ofHom,
    applySeries_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [FormalHom.Series.coeff_tmul, map_sum]
  have hs : ∀ a b : X.carrier, X.bracket p.1 a b + X.bracket p.1 b a = 0 := fun a b => by
    have h := X.bracket_self p.1 (a + b)
    simpa [X.bracket_self, add_comm] using h
  refine Finset.sum_involution (fun q _ => q.swap) (fun q _ => ?_) (fun q _ h he => h ?_)
    (fun q hq => by simpa [add_comm] using hq) (fun q _ => Prod.swap_swap q)
  · simpa using hs _ _
  · have : q.1 = q.2 := congrArg Prod.snd he
    simp [this, X.bracket_self]

theorem lieB_leibniz (x y z : Series X.carrier) :
    lieB X x (lieB X y z) = lieB X (lieB X x y) z + lieB X y (lieB X x z) := by
  -- both sides are linear in each variable, so it suffices to take `x`, `y` and `z` constant
  have h₁ (x y z : X.carrier) : lieB X (cst x) (lieB X (cst y) (cst z)) =
      lieB X (lieB X (cst x) (cst y)) (cst z) + lieB X (cst y) (lieB X (cst x) (cst z)) := by
    refine FormalHom.Series.ext (funext fun n => ?_)
    rw [lieB_cst_cst, lieB_cst_cst, lieB_cst_cst, ← LinearMap.flip_apply (lieB X) _ (cst z),
      lieB_flip_cst, lieB_cst, lieB_cst]
    simpa [applySeries_apply, Finset.sum_add_distrib] using X.jacobi n x y z
  have h₂ (x y : X.carrier) (z : Series X.carrier) : lieB X (cst x) (lieB X (cst y) z) =
      lieB X (lieB X (cst x) (cst y)) z + lieB X (cst y) (lieB X (cst x) z) :=
    LinearMap.congr_fun (linearMap_ext (F := lieB X (cst x) ∘ₗ lieB X (cst y))
      (G := lieB X (lieB X (cst x) (cst y)) + lieB X (cst y) ∘ₗ lieB X (cst x)) (h₁ x y)) z
  have h₃ (x : X.carrier) (y z : Series X.carrier) : lieB X (cst x) (lieB X y z) =
      lieB X (lieB X (cst x) y) z + lieB X y (lieB X (cst x) z) :=
    LinearMap.congr_fun (linearMap_ext (F := lieB X (cst x) ∘ₗ (lieB X).flip z)
      (G := (lieB X).flip z ∘ₗ lieB X (cst x) + (lieB X).flip (lieB X (cst x) z))
      fun y => h₂ x y z) y
  exact LinearMap.congr_fun (linearMap_ext (F := (lieB X).flip (lieB X y z))
    (G := (lieB X).flip z ∘ₗ (lieB X).flip y + lieB X y ∘ₗ (lieB X).flip z) fun x => h₃ x y z) x

end Bracket

/-- **Property.** A Lie bialgebra over `k⟦h⟧` of finite rank, as an object of the category, is a Lie
bialgebra over the ring `k⟦h⟧` in the sense of `LieBialgebra`. -/
theorem exists_isModel_of_finiteDimensional (X : FormalLieBialgCat.{u, v} k)
    [FiniteDimensional k X.carrier] :
    ∃ (L : Type v) (_ : LieRing L) (_ : LieAlgebra k⟦X⟧ L) (B : LieBialgebra k⟦X⟧ L)
      (e : Series X.carrier ≃ₗ[k⟦X⟧] L), IsModel X B e := by
  let _ : LieRing (Series X.carrier) :=
    { FormalHom.Series.instAddCommGroup with
      bracket := fun v w => lieB X v w
      add_lie := fun u v w => by simp
      lie_add := fun u v w => by simp
      lie_self := lieB_self X
      leibniz_lie := lieB_leibniz X }
  let _ : LieAlgebra k⟦X⟧ (Series X.carrier) :=
    { FormalHom.Series.instModule with lie_smul := fun c v w => (lieB X v).map_smul c w }
  let e := LinearEquiv.refl k⟦X⟧ (Series X.carrier)
  let T := LinearEquiv.ofBijective (two e) (two_bijective e)
  let D : Series X.carrier →ₗ[k⟦X⟧] Series X.carrier ⊗[k⟦X⟧] Series X.carrier :=
    T.symm.toLinearMap ∘ₗ ofHom X.cobracket
  have hD (v : Series X.carrier) : two e (D (e v)) = ofHom X.cobracket v :=
    T.apply_symm_apply _
  refine ⟨Series X.carrier, inferInstance, inferInstance,
    { cobracket := D
      cobracket_mem_span := fun v => ?_
      coJacobi := ?_
      cocycle := ?_ }, e, lieB_cst_cst X, fun x => (hD _).trans (ofHom_cst _ _)⟩
  · -- the values of the cobracket are antisymmetric
    have h (n : ℕ) : ∃ t, (ofHom X.cobracket v).coeff n = t - TensorProduct.comm k _ _ t := by
      rw [← mem_span_iff, coeff_ofHom_apply]
      exact Submodule.sum_mem _ fun p _ => X.cobracket_mem_span _ _
    choose t ht using h
    obtain ⟨s, hs⟩ := (two_bijective e).2 (mk t)
    refine (mem_span_iff _).2 ⟨s, (two_bijective e).1 ?_⟩
    rw [map_sub, two_comm, hs]
    exact (hD v).trans (FormalHom.Series.ext (funext fun n => by
      rw [ht, FormalHom.Series.coeff_sub, Pi.sub_apply, coeff_ofHom_const]
      rfl))
  · refine (seriesBasis (Module.finBasis k X.carrier)).ext fun i => three_injective e ?_
    refine FormalHom.Series.ext (funext fun n => ?_)
    have h := X.coJacobi n (Module.finBasis k X.carrier i)
    simp only [seriesBasis_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe,
      ← leftComm_eq, map_add, three_leftComm, three_lTensor hD, three_rTensor hD,
      FormalHom.Series.coeff_add, Pi.add_apply, coeff_ofHom_const]
    have hx (x : X.carrier) : two e (D (cst x)) = mk fun n => X.cobracket n x :=
      (hD _).trans (ofHom_cst _ _)
    simp only [hx, coeff_ofHom_apply, coeff_mk, map_sum, ← Finset.sum_add_distrib]
    exact h
  · refine Subtype.ext ((seriesBasis (Module.finBasis k X.carrier)).ext fun i =>
      (seriesBasis (Module.finBasis k X.carrier)).ext fun j => (two_bijective e).1 ?_)
    rw [seriesBasis_apply, seriesBasis_apply]
    have h (x y : X.carrier) : two e (D ⁅cst x, cst y⁆) =
        two e ⁅cst x, D (cst y)⁆ - two e ⁅cst y, D (cst x)⁆ := by
      refine FormalHom.Series.ext (funext fun n => ?_)
      have hb (x : X.carrier) : ∀ v, br k⟦X⟧ (Series X.carrier) (cst x) (e v) =
          e (ofHom (fun n => X.bracket n x) v) :=
        fun v => LinearMap.congr_fun (lieB_cst X x) v
      have hx (x : X.carrier) : two e (D (cst x)) = mk fun n => X.cobracket n x :=
        (hD _).trans (ofHom_cst _ _)
      have hxy : two e (D ⁅cst x, cst y⁆) = ofHom X.cobracket (mk fun n => X.bracket n x y) :=
        (hD _).trans (congrArg _ (lieB_cst_cst X x y))
      simp only [hxy, lie_eq, map_add, two_rTensor (hb _), two_lTensor (hb _), hx,
        FormalHom.Series.coeff_add, FormalHom.Series.coeff_sub, Pi.add_apply, Pi.sub_apply,
        coeff_ofHom_apply, coeff_mk, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact X.cocycle n x y
    refine (congrArg (two e) (LieModule.Cohomology.d₁₂_apply_apply k⟦X⟧ (Series X.carrier)
      (Series X.carrier ⊗[k⟦X⟧] Series X.carrier) D _ _)).trans ?_
    rw [map_sub, map_sub, h, sub_self]
    exact (map_zero _).symm

/-- The bracket of `L` is that of `X`, extended to series. -/
theorem IsModel.lie_eq {X : FormalLieBialgCat.{u, v} k} {B : LieBialgebra k⟦X⟧ L}
    {e : Series X.carrier ≃ₗ[k⟦X⟧] L} (h : IsModel X B e) (v w : Series X.carrier) :
    ⁅e v, e w⁆ = e (lieB X v w) := by
  have h₁ (x : X.carrier) (w : Series X.carrier) : ⁅e (cst x), e w⁆ = e (lieB X (cst x) w) := by
    rw [← e.symm_apply_eq]
    exact LinearMap.congr_fun (linearMap_ext (F := e.symm.toLinearMap ∘ₗ br k⟦X⟧ L (e (cst x)) ∘ₗ
      e.toLinearMap) fun y => by
        rw [lieB_cst_cst]
        exact (e.symm_apply_eq).2 (h.1 x y)) w
  rw [← e.symm_apply_eq]
  exact LinearMap.congr_fun (linearMap_ext (F := e.symm.toLinearMap ∘ₗ
    (br k⟦X⟧ L).flip (e w) ∘ₗ e.toLinearMap) (G := (lieB X).flip w)
      fun x => (e.symm_apply_eq).2 (h₁ x w)) v

/-- The cobracket of `L` is that of `X`, extended to series. -/
theorem IsModel.two_cobracket {X : FormalLieBialgCat.{u, v} k} {B : LieBialgebra k⟦X⟧ L}
    {e : Series X.carrier ≃ₗ[k⟦X⟧] L} (h : IsModel X B e) (v : Series X.carrier) :
    two e (B.cobracket (e v)) = ofHom X.cobracket v :=
  LinearMap.congr_fun (linearMap_ext (F := two e ∘ₗ B.cobracket ∘ₗ e.toLinearMap) fun x =>
    (h.2 x).trans (ofHom_cst _ _).symm) v

theorem lieB_apply (X : FormalLieBialgCat.{u, v} k) (v w : Series X.carrier) :
    lieB X v w = ofHom (fun n => TensorProduct.lift (X.bracket n)) (tmul k v w) :=
  rfl

/-- **Property.** The morphisms of the category are the morphisms of Lie bialgebras over the ring
`k⟦h⟧`: a sequence `f` is a morphism from `X` to `Y` if and only if the `k⟦h⟧`-linear map `F` with
the coefficients `f` respects the bracket and the cobracket of these Lie bialgebras. -/
theorem isHom_iff_of_isModel {X Y : FormalLieBialgCat.{u, v} k} [FiniteDimensional k Y.carrier]
    {B : LieBialgebra k⟦X⟧ L} {e : Series X.carrier ≃ₗ[k⟦X⟧] L} (h : IsModel X B e)
    {L' : Type v} [LieRing L'] [LieAlgebra k⟦X⟧ L'] {B' : LieBialgebra k⟦X⟧ L'}
    {e' : Series Y.carrier ≃ₗ[k⟦X⟧] L'} (h' : IsModel Y B' e')
    (f : ℕ → X.carrier →ₗ[k] Y.carrier) (F : L →ₗ[k⟦X⟧] L') (hF : ∀ v, F (e v) = e' (ofHom f v)) :
    X.IsHom Y f ↔ (∀ a b : L, F ⁅a, b⁆ = ⁅F a, F b⁆) ∧
      TensorProduct.map F F ∘ₗ B.cobracket = B'.cobracket ∘ₗ F := by
  have h₂ (t : L ⊗[k⟦X⟧] L) : two e' (TensorProduct.map F F t) =
      ofHom (seriesTensor f f) (two e t) := by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      obtain ⟨⟨v, rfl⟩, w, rfl⟩ := e.surjective a, e.surjective b
      rw [TensorProduct.map_tmul, two_tmul, two_tmul, hF, hF, ofHom_seriesTensor_tmul]
      simp only [LinearEquiv.symm_apply_apply]
  refine and_congr ⟨fun hf a b => ?_, fun hf => ?_⟩ ⟨fun hf => LinearMap.ext fun a => ?_,
    fun hf => FormalHom.Series.ofHom_injective (linearMap_ext fun x => ?_)⟩
  · obtain ⟨⟨v, rfl⟩, w, rfl⟩ := e.surjective a, e.surjective b
    have h₃ := congr(ofHom $hf (tmul k v w))
    rw [seriesComp_eq_comp, seriesComp_eq_comp, FormalHom.Series.ofHom_comp,
      FormalHom.Series.ofHom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ofHom_seriesTensor_tmul] at h₃
    rw [h.lie_eq, hF, hF, hF, h'.lie_eq, lieB_apply, lieB_apply, h₃]
  · refine FormalHom.Series.ofHom_injective (linearMap_ext fun t => ?_)
    rw [seriesComp_eq_comp, seriesComp_eq_comp, FormalHom.Series.ofHom_comp,
      FormalHom.Series.ofHom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    induction t with
    | zero => simp only [cst_zero, map_zero]
    | add s t hs ht => simp only [cst_add, map_add, hs, ht]
    | tmul x y =>
      have h₃ := hf (e (cst x)) (e (cst y))
      rw [h.lie_eq, hF, hF, hF, h'.lie_eq, e'.injective.eq_iff, lieB_apply, lieB_apply,
        ← ofHom_seriesTensor_tmul, FormalHom.Series.tmul_mk_single] at h₃
      exact h₃
  · obtain ⟨v, rfl⟩ := e.surjective a
    refine (two_bijective e').1 ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂, h.two_cobracket, hF, h'.two_cobracket]
    have h₃ := congr(ofHom $hf v)
    rwa [seriesComp_eq_comp, seriesComp_eq_comp, FormalHom.Series.ofHom_comp,
      FormalHom.Series.ofHom_comp] at h₃
  · have h₃ := congr(two e' ($hf (e (cst x))))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂, h.two_cobracket, hF, h'.two_cobracket] at h₃
    rwa [seriesComp_eq_comp, seriesComp_eq_comp, FormalHom.Series.ofHom_comp,
      FormalHom.Series.ofHom_comp]

end Ring

section Coefficients

/-- **Property.** The reduction modulo `h` of a Lie bialgebra over `k⟦h⟧` is a Lie bialgebra over
`k`: the terms of index `0` of the bracket and of the cobracket are its bracket and cobracket. -/
theorem exists_reduction (X : FormalLieBialgCat.{u, v} k) :
    ∃ (L : Type v) (_ : LieRing L) (_ : LieAlgebra k L) (B : LieBialgebra k L)
      (e : X.carrier ≃ₗ[k] L), (∀ x y, e (X.bracket 0 x y) = ⁅e x, e y⁆) ∧
        ∀ x, TensorProduct.map e.toLinearMap e.toLinearMap (X.cobracket 0 x) =
          B.cobracket (e x) := by
  let _ : LieRing X.carrier :=
    { X.addCommGroup with
      bracket := fun x y => X.bracket 0 x y
      add_lie := fun x y z => by simp
      lie_add := fun x y z => by simp
      lie_self := fun x => X.bracket_self 0 x
      leibniz_lie := fun x y z => by simpa using X.jacobi 0 x y z }
  let _ : LieAlgebra k X.carrier :=
    { X.module with lie_smul := fun c x y => (X.bracket 0 x).map_smul c y }
  have hbr : br k X.carrier = X.bracket 0 := rfl
  refine ⟨X.carrier, inferInstance, inferInstance,
    { cobracket := X.cobracket 0
      cobracket_mem_span := X.cobracket_mem_span 0
      coJacobi := LinearMap.ext fun x => by simpa [leftComm_eq] using X.coJacobi 0 x
      cocycle := Subtype.ext <| LinearMap.ext fun x => LinearMap.ext fun y => ?_ },
    LinearEquiv.refl k _, fun x y => rfl, fun x => by simp⟩
  have h := X.cocycle 0 x y
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ← hbr, ← lie_eq] at h
  exact sub_eq_zero.2 h.symm

/-- **Non-example.** There is no Lie bialgebra over `k⟦h⟧` with `⁅x, y⁆ = z`, `⁅y, z⁆ = 0` and
`⁅z, x⁆ = h x` for `z ≠ 0`: each coefficient of this bracket satisfies the Jacobi identity, but the
bracket does not. -/
theorem eq_zero_of_bracket (X : FormalLieBialgCat.{u, v} k) {x y z : X.carrier}
    (hxy : (fun n => X.bracket n x y) = Pi.single 0 z) (hyz : ∀ n, X.bracket n y z = 0)
    (hzx : (fun n => X.bracket n z x) = Pi.single 1 x) : z = 0 := by
  have hs (n : ℕ) (a b : X.carrier) : X.bracket n a b = -X.bracket n b a := by
    have h := X.bracket_self n (a + b)
    simp only [map_add, LinearMap.add_apply, X.bracket_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have h := X.jacobi 1 x y z
  have h₀ := congrFun hxy 0
  have h₁ := congrFun hxy 1
  have h₂ := congrFun hzx 0
  have h₃ := congrFun hzx 1
  simpa [Finset.Nat.antidiagonal_succ, hyz, hs _ x z, h₂, h₃, hs _ y x, h₀, h₁, X.bracket_self,
    eq_comm] using h

end Coefficients

section Scaled

variable {g g' : Type v} [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']

/-- The Lie bialgebra `(g⟦h⟧, p ⁅ , ⁆, q δ)` over `k⟦h⟧` for a Lie bialgebra `(g, δ)` over `k` and
two power series `p` and `q`. -/
abbrev scaled (B : LieBialgebra k g) (p q : k⟦X⟧) : FormalLieBialgCat.{u, v} k where
  carrier := g
  bracket n := PowerSeries.coeff n p • br k g
  cobracket n := PowerSeries.coeff n q • B.cobracket
  bracket_self n x := by simp
  jacobi := scaled_jacobi p
  cobracket_mem_span := scaled_mem_span B q
  coJacobi := scaled_coJacobi B q
  cocycle := scaled_cocycle B p q

/-- **Example.** For a Lie bialgebra `(g, δ)` over `k` and power series `p`, `q` there is the Lie
bialgebra `(g⟦h⟧, p ⁅ , ⁆, q δ)` over `k⟦h⟧`. -/
theorem exists_scaled (B : LieBialgebra k g) (p q : k⟦X⟧) :
    ∃ (X : FormalLieBialgCat.{u, v} k) (e : g ≃ₗ[k] X.carrier),
      (∀ n x y, X.bracket n (e x) (e y) = PowerSeries.coeff n p • e ⁅x, y⁆) ∧
        ∀ n x, X.cobracket n (e x) =
          PowerSeries.coeff n q • TensorProduct.map e.toLinearMap e.toLinearMap (B.cobracket x) :=
  ⟨scaled B p q, LinearEquiv.refl k g, fun _ _ _ => rfl, fun n x => by
    rw [LinearEquiv.refl_toLinearMap]
    exact congrArg _ (LinearMap.congr_fun (TensorProduct.map_id (R := k) (M := g) (N := g)) _).symm⟩

/-- The bracket of a constant Lie bialgebra is constant. -/
theorem lift_bracket_scaled (B : LieBialgebra k g) :
    (fun n => TensorProduct.lift ((scaled B 1 1).bracket n)) =
      seriesConst (TensorProduct.lift (br k g)) := by
  funext n
  rcases n with _ | n <;>
    exact TensorProduct.ext' fun x y => by simp [seriesConst, PowerSeries.coeff_one]

/-- The cobracket of a constant Lie bialgebra is constant. -/
theorem cobracket_scaled (B : LieBialgebra k g) :
    (scaled B 1 1).cobracket = seriesConst B.cobracket := by
  funext n
  rcases n with _ | n <;> simp [seriesConst, PowerSeries.coeff_one]

theorem seriesConst_injective {V W : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W]
    [Module k W] : Function.Injective (seriesConst : (V →ₗ[k] W) → ℕ → V →ₗ[k] W) :=
  fun f f' h => by simpa [seriesConst] using congrFun h 0

/-- **Property.** A linear map `f` from `g` to `g'`, constant in `h`, is a morphism of the constant
Lie bialgebras `g⟦h⟧` and `g'⟦h⟧` if and only if it is a morphism of Lie bialgebras. -/
theorem isHom_seriesConst_iff (B : LieBialgebra k g) (B' : LieBialgebra k g') (f : g →ₗ[k] g') :
    (scaled B 1 1).IsHom (scaled B' 1 1) (seriesConst f) ↔ (∀ x y : g, f ⁅x, y⁆ = ⁅f x, f y⁆) ∧
      TensorProduct.map f f ∘ₗ B.cobracket = B'.cobracket ∘ₗ f := by
  rw [FormalLieBialgCat.IsHom, lift_bracket_scaled, lift_bracket_scaled, cobracket_scaled,
    cobracket_scaled, seriesTensor_seriesConst, seriesConst_seriesComp_seriesConst,
    seriesConst_seriesComp_seriesConst, seriesConst_seriesComp_seriesConst,
    seriesConst_seriesComp_seriesConst, seriesConst_injective.eq_iff, seriesConst_injective.eq_iff]
  exact and_congr_left fun _ => ⟨fun h x y => by simpa using congr($h (x ⊗ₜ y)),
    fun h => TensorProduct.ext' fun x y => by simpa using h x y⟩

end Scaled

section QUE

variable {A B : QUEAlgCat.{u, v} k}

/-- **Property.** A morphism of QUE algebras is an isomorphism if and only if it is bijective
modulo `h`. -/
theorem isIso_iff_bijective (F : A ⟶ B) : IsIso F ↔ Function.Bijective (F.1 0) := by
  refine ⟨fun h => FormalHom.bijective_of_inverse (f' := (inv F).1) ?_ ?_, fun h => ?_⟩
  · rw [← seriesConst_eq_const]
    exact congrArg Subtype.val (IsIso.hom_inv_id F)
  · rw [← seriesConst_eq_const]
    exact congrArg Subtype.val (IsIso.inv_hom_id F)
  · obtain ⟨G, h₁, h₂⟩ := FormalHom.exists_inverse_of_bijective F.1 h
    rw [← seriesComp_eq_comp, ← seriesConst_eq_const] at h₁ h₂
    have hT : seriesComp (seriesTensor F.1 F.1) (seriesTensor G G) = seriesConst LinearMap.id := by
      rw [seriesTensor_comp_seriesTensor, h₂, seriesTensor_seriesConst, TensorProduct.map_id]
    have hT' : seriesComp (seriesTensor G G) (seriesTensor F.1 F.1) = seriesConst LinearMap.id := by
      rw [seriesTensor_comp_seriesTensor, h₁, seriesTensor_seriesConst, TensorProduct.map_id]
    have hG : B.str.IsHom A.str G := by
      constructor
      · rw [← seriesComp_id (seriesComp G B.str.mul), ← hT, ← seriesComp_assoc,
          seriesComp_assoc G, ← F.2.map_mul, ← seriesComp_assoc G, h₁, id_seriesComp]
      · rw [← F.2.map_unit, ← seriesComp_assoc, h₁, id_seriesComp]
      · rw [← id_seriesComp (seriesComp A.str.comul G), ← hT', seriesComp_assoc,
          ← seriesComp_assoc _ A.str.comul, F.2.map_comul, seriesComp_assoc B.str.comul, h₂,
          seriesComp_id]
      · rw [← F.2.map_counit, seriesComp_assoc, h₂, seriesComp_id]
    exact ⟨⟨G, hG⟩, Subtype.ext h₁, Subtype.ext h₂⟩

/-- **Property.** Modulo `h` a morphism of QUE algebras respects the term of index `1` of the
difference of the comultiplication and its opposite. -/
theorem map_comul_one_sub_comm (F : A ⟶ B) (a : UniversalEnvelopingAlgebra k A.lie) :
    TensorProduct.map (F.1 0) (F.1 0)
        (A.str.comul 1 a - TensorProduct.comm k _ _ (A.str.comul 1 a)) =
      B.str.comul 1 (F.1 0 a) - TensorProduct.comm k _ _ (B.str.comul 1 (F.1 0 a)) := by
  have hs : ∀ z, TensorProduct.comm k _ _ (A.str.comul 0 z) = A.str.comul 0 z := fun z => by
    rw [A.str.comul_zero]; exact Coalgebra.comm_comul k z
  have hs' : ∀ z, TensorProduct.comm k _ _ (B.str.comul 0 z) = B.str.comul 0 z := fun z => by
    rw [B.str.comul_zero]; exact Coalgebra.comm_comul k z
  have h1 := congr($(F.2.map_comul) 1 a)
  simp [seriesComp, seriesTensor, Finset.Nat.antidiagonal_succ] at h1
  have hτ := congrArg (TensorProduct.comm k (UniversalEnvelopingAlgebra k B.lie)
    (UniversalEnvelopingAlgebra k B.lie)) h1
  simp only [map_add, ← TensorProduct.map_comm, hs, hs'] at hτ
  simp only [map_sub]
  linear_combination (norm := abel) h1 - hτ

/-- **Non-example.** On one Lie algebra, a QUE algebra whose cobracket is not zero is not isomorphic
to the undeformed one. -/
theorem isEmpty_iso {g : Type v} [LieRing g] [LieAlgebra k g] {A B : QUEAlgebra k g}
    (hA : A.comul = seriesConst Coalgebra.comul) (hB : B.cobracket ≠ 0) :
    IsEmpty (({ lie := g, str := A } : QUEAlgCat.{u, v} k) ≅ { lie := g, str := B }) := by
  refine ⟨fun F => hB (LinearMap.ext fun x => ?_)⟩
  obtain ⟨a, ha⟩ := ((isIso_iff_bijective F.hom).1 inferInstance).2
    (UniversalEnvelopingAlgebra.ι k x)
  have h := map_comul_one_sub_comm F.hom a
  rw [ha, hA] at h
  have h₀ : (seriesConst Coalgebra.comul : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] _) 1 = 0 :=
    Pi.single_eq_of_ne one_ne_zero _
  rw [h₀, LinearMap.zero_apply, map_zero, sub_zero, map_zero] at h
  exact h.symm

open QuantizationSanity QuantizationSanity.PrepWitness in
/-- **Non-example.** On the plane `ℚ²` with the zero bracket the undeformed QUE algebra is not
isomorphic to the one with `Δ y = y ⊗ exp (h x) + 1 ⊗ y`. -/
theorem isEmpty_iso_prepWitness {A : QUEAlgebra ℚ G} (hA : A.comul = seriesConst Coalgebra.comul) :
    IsEmpty (({ lie := G, str := A } : QUEAlgCat.{0, 0} ℚ) ≅
      { lie := G, str := queAlgebra_prepWitness }) :=
  isEmpty_iso hA fun h => cobracket_prepWitness_yG.2 (LinearMap.congr_fun h yG)

end QUE

section Functorial

theorem map_refl {V : Type*} [AddCommGroup V] [Module k V] (δ : V →ₗ[k] V ⊗[k] V) :
    TensorProduct.map (LinearEquiv.refl k V).toLinearMap (LinearEquiv.refl k V).toLinearMap ∘ₗ
      δ ∘ₗ (LinearEquiv.refl k V).symm.toLinearMap = δ := by
  ext; simp

/-- The Lie bialgebras over `k`. -/
structure LieBialgCat (k : Type u) [Field k] where
  /-- The Lie algebra. -/
  carrier : Type v
  [lieRing : LieRing carrier]
  [lieAlgebra : LieAlgebra k carrier]
  /-- The Lie bialgebra. -/
  str : LieBialgebra k carrier

instance (B : LieBialgCat.{u, v} k) : LieRing B.carrier :=
  B.lieRing

instance (B : LieBialgCat.{u, v} k) : LieAlgebra k B.carrier :=
  B.lieAlgebra

/-- The category of Lie bialgebras over `k`. -/
instance : Category (LieBialgCat.{u, v} k) where
  Hom B B' := {f : B.carrier →ₗ⁅k⁆ B'.carrier //
    TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ B.str.cobracket =
      B'.str.cobracket ∘ₗ f.toLinearMap}
  id B := ⟨LieHom.id, by
    refine LinearMap.ext fun x => ?_
    exact LinearMap.congr_fun (TensorProduct.map_id (R := k) (M := B.carrier) (N := B.carrier)) _⟩
  comp f g := ⟨g.1.comp f.1, by
    have h : (g.1.comp f.1).toLinearMap = g.1.toLinearMap ∘ₗ f.1.toLinearMap := rfl
    rw [h, TensorProduct.map_comp, LinearMap.comp_assoc, f.2, ← LinearMap.comp_assoc, g.2,
      LinearMap.comp_assoc]⟩

/-- The Lie bialgebras over `k` as constant ones over `k⟦h⟧`. -/
def constant : LieBialgCat.{u, v} k ⥤ FormalLieBialgCat.{u, v} k where
  obj B := scaled B.str 1 1
  map f := ⟨seriesConst f.1.toLinearMap, (isHom_seriesConst_iff _ _ _).2 ⟨f.1.map_lie, f.2⟩⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (seriesConst_seriesComp_seriesConst _ _).symm

variable [CharZero k]

/-- **Example.** The quantisation functor of Etingof and Kazhdan, defined by a Drinfeld associator,
quantises the Lie bialgebras over `k`, regarded as constant ones over `k⟦h⟧`. -/
theorem exists_isQuantizationFunctor_constant :
    ∃ Q : LieBialgCat.{u, v} k ⥤ QUEAlgCat.{u, v} k, IsQuantizationFunctor constant Q := by
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra k
  let φ : LieBialgebra.UnitAssociator k := ⟨Φ, hΦ⟩
  refine ⟨{
    obj := fun B => { lie := B.carrier, str := LieBialgebra.FormalDimod.quantQUE B.str φ }
    map := fun f => ⟨seriesConst (LieBialgebra.envMap f.1).toLinearMap, by
      rw [seriesConst_eq_const]
      exact LieBialgebra.FormalDimod.isHom_quantQUE φ f.1 f.2⟩
    map_id := fun B => Subtype.ext ?_
    map_comp := fun f g => Subtype.ext ?_ }, fun B => LinearEquiv.refl k _, ?_, ?_, ?_⟩
  · exact congrArg (fun F => seriesConst (AlgHom.toLinearMap F))
      LieBialgebra.FormalDimod.envMap_id
  · exact (congrArg (fun F => seriesConst (AlgHom.toLinearMap F))
      (LieBialgebra.FormalDimod.envMap_comp f.1 g.1)).trans
        (seriesConst_seriesComp_seriesConst (LieBialgebra.envMap g.1).toLinearMap
          (LieBialgebra.envMap f.1).toLinearMap).symm
  · intro B x y
    simp [constant]
    rfl
  · intro B
    have h : B.str.cobracket = PowerSeries.coeff 0 (1 : k⟦X⟧) • B.str.cobracket := by simp
    exact (congrArg _ (h.trans (map_refl _).symm)).mp
      (LieBialgebra.FormalDimod.isQuantization_quantQUE B.str φ)
  · intro B B' f x
    change (seriesConst (LieBialgebra.envMap f.1).toLinearMap : ℕ → _) 0
      (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.ι k
        ((seriesConst f.1.toLinearMap : ℕ → B.carrier →ₗ[k] B'.carrier) 0 x)
    rw [seriesConst, seriesConst, Pi.single_eq_same, Pi.single_eq_same]
    exact LieBialgebra.envMap_ι f.1 x

end Functorial

section Quantization

variable {C : Type w} [Category.{w'} C]

/-- **Property.** For constant functors: the QUE algebra `A` quantises the Lie bialgebra `a` over
`k⟦h⟧` if it is a quantisation of the cobracket of `a` modulo `h`. -/
theorem isQuantizationFunctor_const (a : FormalLieBialgCat.{u, v} k) (A : QUEAlgCat.{u, v} k)
    (e : a.carrier ≃ₗ[k] A.lie) (he : ∀ x y, e (a.bracket 0 x y) = ⁅e x, e y⁆)
    (hA : A.str.IsQuantization (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
      a.cobracket 0 ∘ₗ e.symm.toLinearMap)) :
    IsQuantizationFunctor ((Functor.const C).obj a) ((Functor.const C).obj A) := by
  refine ⟨fun _ => e, fun _ => he, fun _ => hA, fun c d f x => ?_⟩
  simp only [Functor.const_obj_map]
  change (seriesConst LinearMap.id : ℕ → _) 0 _ = UniversalEnvelopingAlgebra.ι k
    (e ((seriesConst LinearMap.id : ℕ → a.carrier →ₗ[k] a.carrier) 0 x))
  rw [seriesConst, seriesConst, Pi.single_eq_same, Pi.single_eq_same, LinearMap.id_apply,
    LinearMap.id_apply]

/-- **Example.** Every Lie bialgebra over `k⟦h⟧` has a quantisation. -/
theorem exists_isQuantizationFunctor_const [CharZero k] (a : FormalLieBialgCat.{u, v} k) :
    ∃ A : QUEAlgCat.{u, v} k,
      IsQuantizationFunctor ((Functor.const C).obj a) ((Functor.const C).obj A) := by
  obtain ⟨L, _, _, B, e, he, hB⟩ := exists_reduction a
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra k
  refine ⟨{ lie := L, str := LieBialgebra.FormalDimod.quantQUE B ⟨Φ, hΦ⟩ },
    isQuantizationFunctor_const a _ e he ?_⟩
  have h : TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ a.cobracket 0 ∘ₗ
      e.symm.toLinearMap = B.cobracket := LinearMap.ext fun x => by
    simpa using hB (e.symm x)
  rw [h]
  exact LieBialgebra.FormalDimod.isQuantization_quantQUE B ⟨Φ, hΦ⟩

/-- **Value.** Let `x` and `y ≠ 0` in a Lie bialgebra over `k⟦h⟧` satisfy `⁅x, y⁆ = y` and
`δ y = x ⊗ y - y ⊗ x` modulo `h`, as in the Borel subalgebra of `sl₂`.  Then the Lie algebra of its
quantisation has elements `x` and `y ≠ 0` with `⁅x, y⁆ = y` and
`Δ y - Δᵒᵖ y = h (x ⊗ y - y ⊗ x)` modulo `h²`. -/
theorem exists_cobracket_eq {a : FormalLieBialgCat.{u, v} k} {A : QUEAlgCat.{u, v} k}
    (h : IsQuantizationFunctor ((Functor.const (Discrete PUnit.{1})).obj a)
      ((Functor.const (Discrete PUnit.{1})).obj A)) {x y : a.carrier} (hy : y ≠ 0)
    (hb : a.bracket 0 x y = y) (hc : a.cobracket 0 y = x ⊗ₜ y - y ⊗ₜ x) :
    ∃ x y : A.lie, y ≠ 0 ∧ ⁅x, y⁆ = y ∧ A.str.cobracket y =
      UniversalEnvelopingAlgebra.ι k x ⊗ₜ UniversalEnvelopingAlgebra.ι k y -
        UniversalEnvelopingAlgebra.ι k y ⊗ₜ UniversalEnvelopingAlgebra.ι k x := by
  obtain ⟨e, he, hA, -⟩ := h
  let e : a.carrier ≃ₗ[k] A.lie := e ⟨PUnit.unit⟩
  have he : ∀ x y : a.carrier, e (a.bracket 0 x y) = ⁅e x, e y⁆ := he ⟨PUnit.unit⟩
  have hA : A.str.IsQuantization (TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
    a.cobracket 0 ∘ₗ e.symm.toLinearMap) := hA ⟨PUnit.unit⟩
  refine ⟨e x, e y, fun h => hy (e.map_eq_zero_iff.1 h), by rw [← he, hb], ?_⟩
  rw [hA]
  simp [hc, -UniversalEnvelopingAlgebra.ι_apply]

/-- **Property.** Quantisation sees a morphism modulo `h`: if two morphisms have the same
quantisation, then they agree modulo `h`. -/
theorem map_zero_eq_of_map_eq {C : Type w} [Category.{w'} C] {J : C ⥤ FormalLieBialgCat.{u, v} k}
    {Q : C ⥤ QUEAlgCat.{u, v} k} (h : IsQuantizationFunctor J Q) {c d : C} {f f' : c ⟶ d}
    (hι : Function.Injective
      (UniversalEnvelopingAlgebra.ι k : (Q.obj d).lie → UniversalEnvelopingAlgebra k (Q.obj d).lie))
    (hf : Q.map f = Q.map f') : (J.map f).1 0 = (J.map f').1 0 := by
  obtain ⟨e, -, -, hn⟩ := h
  refine LinearMap.ext fun x => (e d).injective (hι ?_)
  rw [← hn, ← hn, hf]

end Quantization

end FurtherTheorems.LieQuantization.Sanity

end
