/-
The value of a bubble at a simple object in the category of a modular object.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.PartialTraceForced
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleLaws

/-!
# Bubbles at simple objects

Let the category of cells `K` be multifusion, `θ` a twist on it, and let the left Rigidity
relation hold for adjunctions `m ⊣ Δ` and `Δ ⊣ m`.

* `CategoryOfModularObject.exists_bubble_scalar`: there are non-zero scalars `c b`, one for each
  class of simple objects, such that the scalar of a bubble at a simple object `z`, times the
  dimension of `z` on a factor, is the sum over the pairs `a`, `b` of the scalars of the two
  cells times `d a / c b` and the multiplicity of `z` in `a ⊗ b`; the dimension of every simple
  object on its factor is not zero.  Transposition over `b` is `c b` times the partial trace.
-/

universe w v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory Module
open scoped CategoryTheory.Prod TensorProduct

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace ModularObjectOfCategory TensorCat
open FactorScalars RibbonWeights

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k}

/-- A product of multiples of identities is a multiple of the identity. -/
theorem pureHom_smul_id (a b : k) (x y : A.carrier) :
    V.box.pureHom (a • 𝟙 x) (b • 𝟙 y) = (a * b) • 𝟙 (V.box.pure x y) := by
  obtain ⟨t, ht⟩ := (V.box.isDeligneProduct A A).exists_homEquiv x x y y
  refine (ht _ _).symm.trans ?_
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, ht, smul_smul,
    mul_comm]
  exact congrArg _ (V.box.pureHom_id _ _)

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [RightRigidCategory A.carrier]
  [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] [IsAlgClosed k]
  [IsMultifusion k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)]
  (K : V.BraidedCells A) {Δ : A ⟶ V.monoidal.tensorObj A A}
  (adjm : K.m.functor ⊣ Δ.functor) (adjd : Δ.functor ⊣ K.m.functor)
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  (h : frobLeft K adjm ≫ frobLeftInvOf K adjd = 𝟙 _)

omit [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- A summand `a ⊠ b` of `Δ z` relates the dimensions of `a` and of `z`. -/
theorem dimAt_summand (hθ : IsTwist θ)
    {a b z : A.carrier} (hb : ∀ f : b ⟶ b, ∃ c : k, f = c • 𝟙 b) (hb0 : 𝟙 b ≠ 0) {c r : k}
    (hc : ∀ {u u' : A.carrier} (G : u ⊗ b ⟶ u' ⊗ b), pureTranspose K adjm adjd G =
      V.box.pureHom (c • @Pivotal.rightPartialTrace A.carrier _ _ b (bᘁ : A.carrier) _
        (twistedPairing θ b) u u' G) (𝟙 b))
    {ι : V.box.pure a b ⟶ Δ.functor.obj z} {π : Δ.functor.obj z ⟶ V.box.pure a b}
    (hιπ : ι ≫ π = 𝟙 _)
    (hr : adjd.unit.app z ≫ K.m.functor.map (π ≫ ι) ≫ adjm.counit.app z = r • 𝟙 z)
    (s : UnitFactor A.carrier) : dimAt k θ s a = c * r * dimAt k θ s z := by
  let p : a ⊗ b ⟶ z := (K.μ a b).hom ≫ K.m.functor.map ι ≫ adjm.counit.app z
  let q : z ⟶ a ⊗ b := adjd.unit.app z ≫ K.m.functor.map π ≫ (K.μ a b).inv
  have hqp : q ≫ p = r • 𝟙 z := by
    rw [← hr]
    simp [p, q]
  have hG : pureTranspose K adjm adjd (p ≫ q) = V.box.pureHom (𝟙 a) (𝟙 b) := by
    rw [V.box.pureHom_id, ← hιπ,
      ← transpose_counit_comp_unit adjm adjd z ι π, pureTranspose]
    refine congrArg (transpose adjm adjd) ?_
    simp [p, q]
  have h1 : c • @Pivotal.rightPartialTrace A.carrier _ _ b (bᘁ : A.carrier) _
      (twistedPairing θ b) a a (p ≫ q) = 𝟙 a :=
    (existsUnique_pureHom_id hb hb0 (V.box.pureHom (𝟙 a) (𝟙 b))).unique
      (hG.symm.trans (hc _)) rfl
  calc dimAt k θ s a
      = s.scalar k (ribbonTrace θ (c • @Pivotal.rightPartialTrace A.carrier _ _ b
          (bᘁ : A.carrier) _ (twistedPairing θ b) a a (p ≫ q))) := by rw [h1]; rfl
    _ = c * s.scalar k (ribbonTrace θ (q ≫ p)) := by
        rw [ribbonTrace_smul, scalar_smul k s,
          ← ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ, ribbonTrace_comm]
    _ = _ := by
        rw [hqp, ribbonTrace_smul, scalar_smul k s, mul_assoc]
        rfl

include h in
/-- The scalar of a bubble at a simple object. -/
theorem exists_bubble_scalar (hθ : IsRibbon θ) :
    ∃ c : TensorCat.SimpleClass A.carrier → k,
      (∀ b, c b ≠ 0 ∧ dimAt k θ (factorOf k b) b.out ≠ 0) ∧
      (∀ (b : TensorCat.SimpleClass A.carrier) {u u' : A.carrier} (G : u ⊗ b.out ⟶ u' ⊗ b.out),
        pureTranspose K adjm adjd G = V.box.pureHom (c b • @Pivotal.rightPartialTrace A.carrier _ _
          b.out (b.outᘁ : A.carrier) _ (twistedPairing θ b.out) u u' G) (𝟙 b.out)) ∧
      ∀ (s : UnitFactor A.carrier) (z : TensorCat.SimpleClass A.carrier) (x y : 𝟙 A ⟶ 𝟙 A),
        cellScalar (bubbleOf K adjm adjd x y) z * dimAt k θ s z.out =
          ∑ a : TensorCat.SimpleClass A.carrier, ∑ b : TensorCat.SimpleClass A.carrier,
            cellScalar x a * cellScalar y b * (dimAt k θ s a.out * (c b)⁻¹) *
              (finrank k (a.out ⊗ b.out ⟶ z.out) : k) := by
  classical
  have := IsLocallyFinite.hasKernels k A.carrier
  have hs : ∀ (i : TensorCat.SimpleClass A.carrier) (f : i.out ⟶ i.out),
      ∃ c : k, f = c • 𝟙 i.out :=
    fun i f => IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f
  have hgen : GeneratesSummands fun i : TensorCat.SimpleClass A.carrier => i.out := fun x => by
    obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier) x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  choose c hc using fun b : TensorCat.SimpleClass A.carrier =>
    exists_transpose_eq_partialTrace K adjm adjd θ h (hs b) (SimpleClass.id_out_ne_zero b)
  let P : TensorCat.SimpleClass A.carrier × TensorCat.SimpleClass A.carrier →
      (V.monoidal.tensorObj A A).carrier := fun i => V.box.pure i.1.out i.2.out
  have o : HomOrthogonal P := homOrthogonal_pure V.box TensorCat.SimpleClass.homOrthogonal_out
    TensorCat.SimpleClass.homOrthogonal_out
  have sP : ∀ i (φ : P i ⟶ P i), ∃ c : k, φ = c • 𝟙 (P i) := fun i =>
    exists_eq_smul_id_pure V.box (hs i.1) (hs i.2)
  have h0 : ∀ i, 𝟙 (P i) ≠ 0 := fun i hi => SimpleClass.id_out_ne_zero i.1
    ((existsUnique_pureHom_id (hs i.2) (SimpleClass.id_out_ne_zero i.2) 0).unique
      (hi.symm.trans (V.box.pureHom_id _ _).symm) (V.box.pureHom_zero_left _).symm)
  have hd : ∀ z : A.carrier, Nonempty (Semisimple.Decomposition P (Δ.functor.obj z)) := fun z => by
    obtain ⟨n, j, p, t, hpt⟩ := V.box.generates_pure_of hgen hgen (Δ.functor.obj z)
    exact Decomposition.nonempty_of_sum_comp_eq_id o sP j p t hpt
  have hN : ∀ (z : A.carrier) i, finrank k (P i ⟶ Δ.functor.obj z) =
      finrank k (i.1.out ⊗ i.2.out ⟶ z) := fun z i =>
    (finrank_adjunction adjm (P i) z).symm.trans
      (Linear.homCongr k (K.μ i.1.out i.2.out).symm (Iso.refl z)).finrank_eq
  -- the scalar of one summand
  have hsum : ∀ (z : TensorCat.SimpleClass A.carrier)
      (d : Semisimple.Decomposition P (Δ.functor.obj z.out)), ∃ r : Fin d.n → k,
      (∀ j, adjd.unit.app z.out ≫ K.m.functor.map (d.π j ≫ d.ι j) ≫ adjm.counit.app z.out =
        r j • 𝟙 z.out) ∧
      ∀ (s : UnitFactor A.carrier) j,
        dimAt k θ s (d.idx j).1.out = c (d.idx j).2 * r j * dimAt k θ s z.out := by
    intro z d
    choose r hr using fun j =>
      hs z (adjd.unit.app z.out ≫ K.m.functor.map (d.π j ≫ d.ι j) ≫ adjm.counit.app z.out)
    exact ⟨r, hr, fun s j => dimAt_summand K adjm adjd hθ.1 (hs _) (SimpleClass.id_out_ne_zero _)
      (hc _) (d.ι_π j) (hr j) s⟩
  have hc0 : ∀ b, c b ≠ 0 ∧ dimAt k θ (factorOf k b) b.out ≠ 0 := by
    intro b
    obtain ⟨d⟩ := hd b.out
    obtain ⟨r, -, hr⟩ := hsum b d
    obtain ⟨e⟩ := (id (mem_simples_factorOf k b) :
      Nonempty (((factorOf k b).subobject : A.carrier) ⊗ b.out ≅ b.out))
    obtain ⟨u⟩ := nonempty_unitClass_iso (C := A.carrier) (factorOf k b)
    have hne : finrank k (P (unitClass (factorOf k b), b) ⟶ Δ.functor.obj b.out) ≠ 0 := by
      rw [hN, (Linear.homCongr k (whiskerRightIso u b.out ≪≫ e) (Iso.refl b.out)).finrank_eq]
      intro h1
      have := Linear.HomFinite.finiteDimensional_hom (k := k) (C := A.carrier)
      have := finrank_zero_iff.1 h1
      exact SimpleClass.id_out_ne_zero b (Subsingleton.elim _ _)
    rw [d.finrank_hom o sP h0] at hne
    obtain ⟨j, hj⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hne)
    have h1 := hr (factorOf k b) j
    rw [hj, (dimAt_unitClass k θ (factorOf k b) hθ).1] at h1
    exact ⟨fun hc => by simp [hc] at h1, fun hd0 => by simp [hd0] at h1⟩
  refine ⟨c, hc0, hc, fun s z x y => ?_⟩
  obtain ⟨d⟩ := hd z.out
  obtain ⟨r, hr, hrs⟩ := hsum z d
  have happ : cellScalar (bubbleOf K adjm adjd x y) z =
      ∑ j, cellScalar x (d.idx j).1 * cellScalar y (d.idx j).2 * r j := by
    refine TensorCat.smul_id_injective k (SimpleClass.id_out_ne_zero z) ?_
    dsimp only
    rw [← app_out, app_bubbleOf, Finset.sum_smul]
    have hp : NatTrans.app (productCell V x y) (Δ.functor.obj z.out) =
        ∑ j, (cellScalar x (d.idx j).1 * cellScalar y (d.idx j).2) • (d.π j ≫ d.ι j) := by
      refine Eq.trans (Category.id_comp _).symm ?_
      erw [← d.total, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hn : d.ι j ≫ NatTrans.app (productCell V x y) (Δ.functor.obj z.out) =
          NatTrans.app (productCell V x y) (P (d.idx j)) ≫ d.ι j :=
        NatTrans.naturality (productCell V x y) (d.ι j)
      erw [Category.assoc, hn, app_productCell_pure, app_out, app_out, pureHom_smul_id]
      rw [Linear.smul_comp, Linear.comp_smul]
      congr 1
      exact congrArg (d.π j ≫ ·) (Category.id_comp _)
    rw [hp, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, hr j, smul_smul]
  rw [happ, Finset.sum_mul]
  calc ∑ j, cellScalar x (d.idx j).1 * cellScalar y (d.idx j).2 * r j * dimAt k θ s z.out
      = ∑ j, (fun i : TensorCat.SimpleClass A.carrier × TensorCat.SimpleClass A.carrier =>
          cellScalar x i.1 * cellScalar y i.2 * (dimAt k θ s i.1.out * (c i.2)⁻¹)) (d.idx j) :=
        Finset.sum_congr rfl fun j _ => by
          dsimp only
          rw [hrs s j]
          field_simp [(hc0 (d.idx j).2).1]
    _ = _ := by
        refine (d.sum_idx (M := k) o sP h0 fun i : TensorCat.SimpleClass A.carrier ×
          TensorCat.SimpleClass A.carrier => cellScalar x i.1 * cellScalar y i.2 *
            (dimAt k θ s i.1.out * (c i.2)⁻¹)).trans ?_
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [nsmul_eq_mul, hN, mul_comm]

end CategoryOfModularObject

end BordismPresentation
