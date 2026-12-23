import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.PreFunctor

noncomputable section

open CategoryTheory Geometry
open Geometry.SimplicialComplex Set
open Topology TensorProduct
open ExtendedSurface
open ModularFunctor.LabelSet

namespace DijkgraafWitten

namespace Axioms

open DijkgraafWitten PreFunctor

variable {n : ℕ} [NeZero n]

lemma mapsLabels_of (hinv : IsoInv n) {A B : LES n}
    (u : A.Hom B) (v : Homeo A.toExtendedSurface B.toExtendedSurface)
    (hv : (Quot.mk _ v : MappingClass _ _) =
      u.toExtendedMorphism.mappingClass) :
    MapsLabels n A B v.toHomeomorph := by
  rcases u.exists_preservesLabels with ⟨w, hw, hlabels⟩
  intro c
  rcases hlabels c with ⟨c', hc, hcc'⟩
  refine ⟨c', fun θ => ?_, hcc'⟩
  have same := (quot_eq hinv (hw.trans hv.symm)).1 c θ
  rw [← same, hc θ]

lemma comp_inl_inr {P P₁ P₂ Q Q₁ Q₂ : Type}
    [TopologicalSpace P] [TopologicalSpace P₁] [TopologicalSpace P₂]
    [TopologicalSpace Q] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    (a : P ≃ₜ P₁ ⊕ P₂) (b : Q ≃ₜ Q₁ ⊕ Q₂)
    (k : P ≃ₜ Q) (k₁ : P₁ ≃ₜ Q₁) (k₂ : P₂ ≃ₜ Q₂)
    (hk : ∀ z, b (k z) = Sum.map k₁ k₂ (a z)) :
    (homC k).comp (inlC a) = (inlC b).comp (homC k₁) ∧
      (homC k).comp (inrC a) = (inrC b).comp (homC k₂) := by
  constructor
  · refine ContinuousMap.ext fun z => ?_
    change k (a.symm (Sum.inl z)) = b.symm (Sum.inl (k₁ z))
    rw [Homeomorph.eq_symm_apply, hk]
    simp
  · refine ContinuousMap.ext fun z => ?_
    change k (a.symm (Sum.inr z)) = b.symm (Sum.inr (k₂ z))
    rw [Homeomorph.eq_symm_apply, hk]
    simp

lemma tmap_right_cancel {U V W : Type}
    [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W]
    (i : V →ₗ[ℂ] W) (r : W →ₗ[ℂ] V)
    (hri : ∀ v, r (i v) = v) (z : U ⊗[ℂ] V) :
    TensorProduct.map LinearMap.id r
      (TensorProduct.map LinearMap.id i z) = z := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro u v
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hri]
  · intro z₁ z₂ hz₁ hz₂
    simp only [map_add, hz₁, hz₂]

lemma tmap_left_cancel {U V W : Type}
    [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W]
    (i : V →ₗ[ℂ] W) (r : W →ₗ[ℂ] V)
    (hri : ∀ v, r (i v) = v) (z : V ⊗[ℂ] U) :
    TensorProduct.map r LinearMap.id
      (TensorProduct.map i LinearMap.id z) = z := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro v u
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hri]
  · intro z₁ z₂ hz₁ hz₂
    simp only [map_add, hz₁, hz₂]

lemma comp_assoc_eq {T A B C AB BC : Type}
    [TopologicalSpace T] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace AB] [TopologicalSpace BC]
    (p : AB ≃ₜ A ⊕ B) (q : BC ≃ₜ B ⊕ C)
    (r : T ≃ₜ AB ⊕ C) (s : T ≃ₜ A ⊕ BC)
    (hrs : ∀ x, Equiv.sumAssoc _ _ _ (Sum.map p id (r x)) = Sum.map id q (s x)) :
    (inlC r).comp (inlC p) = inlC s ∧
      (inlC r).comp (inrC p) = (inrC s).comp (inlC q) ∧
        inrC r = (inrC s).comp (inrC q) := by
  have hs : ∀ x, s x =
      Sum.map id q.symm (Equiv.sumAssoc A B C (Sum.map p id (r x))) := by
    intro x
    rw [hrs x]
    rcases s x with y | y <;> simp
  refine ⟨ContinuousMap.ext fun z => ?_, ContinuousMap.ext fun z => ?_,
    ContinuousMap.ext fun z => ?_⟩
  · change r.symm (Sum.inl (p.symm (Sum.inl z))) = s.symm (Sum.inl z)
    rw [Homeomorph.eq_symm_apply, hs]
    simp
  · change r.symm (Sum.inl (p.symm (Sum.inr z))) = s.symm (Sum.inr (q.symm (Sum.inl z)))
    rw [Homeomorph.eq_symm_apply, hs]
    simp
  · change r.symm (Sum.inr z) = s.symm (Sum.inr (q.symm (Sum.inr z)))
    rw [Homeomorph.eq_symm_apply, hs]
    simp

section Du

variable (hmem : DuMem n)
variable (hbij : DuBij n hmem)
variable {Y₁ Y₂ Z : LES n}
  (d : Z.toExtendedSurface.carrier ≃ₜ Y₁.toExtendedSurface.carrier ⊕
    Y₂.toExtendedSurface.carrier)
  (hd : Y₁.IsDisjointUnionVia Y₂ Z d)

lemma duBack_tmul (v : Vsp n Y₁) (w : Vsp n Y₂) :
    (duBack hmem d hd (v ⊗ₜ w)).1 =
      res (inlC d) v.1 * res (inrC d) w.1 :=
  rfl

/-- The isomorphism of (2.1): the inverse of the product map, which is bijective. -/
def duIso : Vsp n Z ≃ₗ[ℂ] Vsp n Y₁ ⊗[ℂ] Vsp n Y₂ :=
  LinearEquiv.ofBijective (duBack hmem d hd) (hbij _ _ _ d hd) |>.symm

lemma duBack_duIso (v : Vsp n Z) :
    duBack hmem d hd (duIso hmem hbij d hd v) = v :=
  LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (duBack hmem d hd) (hbij _ _ _ d hd)) v

lemma duIso_duBack (z : Vsp n Y₁ ⊗[ℂ] Vsp n Y₂) :
    duIso hmem hbij d hd (duBack hmem d hd z) = z :=
  (hbij _ _ _ d hd).1 (duBack_duIso hmem hbij d hd (duBack hmem d hd z))

variable {S₁ S₂ S₃ S₁₂ S₂₃ T : LES n}
  (p : S₁₂.toExtendedSurface.carrier ≃ₜ
    S₁.toExtendedSurface.carrier ⊕ S₂.toExtendedSurface.carrier)
  (hp : S₁.IsDisjointUnionVia S₂ S₁₂ p)
  (q : S₂₃.toExtendedSurface.carrier ≃ₜ
    S₂.toExtendedSurface.carrier ⊕ S₃.toExtendedSurface.carrier)
  (hq : S₂.IsDisjointUnionVia S₃ S₂₃ q)
  (r : T.toExtendedSurface.carrier ≃ₜ
    S₁₂.toExtendedSurface.carrier ⊕ S₃.toExtendedSurface.carrier)
  (hr : S₁₂.IsDisjointUnionVia S₃ T r)
  (s : T.toExtendedSurface.carrier ≃ₜ
    S₁.toExtendedSurface.carrier ⊕ S₂₃.toExtendedSurface.carrier)
  (hs : S₁.IsDisjointUnionVia S₂₃ T s)

lemma duBack_assoc
    (hrs : ∀ x, Equiv.sumAssoc _ _ _ (Sum.map p id (r x)) = Sum.map id q (s x))
    (z : (Vsp n S₁ ⊗[ℂ] Vsp n S₂) ⊗[ℂ] Vsp n S₃) :
    duBack hmem s hs
        (TensorProduct.map LinearMap.id (duBack hmem q hq)
          (TensorProduct.assoc ℂ _ _ _ z)) =
      duBack hmem r hr
        (TensorProduct.map (duBack hmem p hp) LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  | tmul y v₃ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [TensorProduct.add_tmul, map_add, hy₁, hy₂]
    | tmul v₁ v₂ =>
      obtain ⟨first, second, third⟩ := comp_assoc_eq p q r s hrs
      simp only [LinearMap.id_apply, TensorProduct.map_tmul, TensorProduct.assoc_tmul]
      apply Subtype.ext
      rw [duBack_tmul, duBack_tmul]
      rw [duBack_tmul, duBack_tmul]
      rw [res_mul, res_mul]
      simp only [← res_comp]
      rw [first, second, third, mul_assoc]

lemma duIso_assoc
    (hrs : ∀ x, Equiv.sumAssoc _ _ _ (Sum.map p id (r x)) = Sum.map id q (s x))
    (v : Vsp n T) :
    TensorProduct.assoc ℂ _ _ _
        (TensorProduct.map (duIso hmem hbij p hp).toLinearMap LinearMap.id
          (duIso hmem hbij r hr v)) =
      TensorProduct.map LinearMap.id
        (duIso hmem hbij q hq).toLinearMap (duIso hmem hbij s hs v) := by
  have hsplit := tmap_left_cancel (duIso hmem hbij p hp).toLinearMap
    (duBack hmem p hp) (duBack_duIso hmem hbij p hp) (duIso hmem hbij r hr v)
  -- multiply the three factors back together, in either order
  have hprod := duBack_assoc hmem p hp q hq r hr s hs hrs
    (TensorProduct.map (duIso hmem hbij p hp).toLinearMap LinearMap.id
      (duIso hmem hbij r hr v))
  rw [hsplit, duBack_duIso hmem hbij r hr v] at hprod
  have hback := congrArg (⇑(duIso hmem hbij s hs)) hprod
  rw [duIso_duBack] at hback
  rw [← hback]
  exact (tmap_right_cancel (duBack hmem q hq) (duIso hmem hbij q hq).toLinearMap
    (duIso_duBack hmem hbij q hq) _).symm

variable (hmap : MapMem n)
variable (hinv : IsoInv n)

lemma duBack_map {M₁ M₂ M N₁ N₂ N : LES n}
    (a : M.toExtendedSurface.carrier ≃ₜ
      M₁.toExtendedSurface.carrier ⊕ M₂.toExtendedSurface.carrier)
    (ha : M₁.IsDisjointUnionVia M₂ M a)
    (b : N.toExtendedSurface.carrier ≃ₜ
      N₁.toExtendedSurface.carrier ⊕ N₂.toExtendedSurface.carrier)
    (hb : N₁.IsDisjointUnionVia N₂ N b)
    (u₁ : M₁.Hom N₁) (u₂ : M₂.Hom N₂) (u : M.Hom N)
    (k₁ : Homeo _ _) (k₂ : Homeo _ _) (k : Homeo _ _)
    (hk₁ : (Quot.mk _ k₁ : MappingClass _ _) =
      u₁.toExtendedMorphism.mappingClass)
    (hk₂ : (Quot.mk _ k₂ : MappingClass _ _) =
      u₂.toExtendedMorphism.mappingClass)
    (hk : (Quot.mk _ k : MappingClass _ _) =
      u.toExtendedMorphism.mappingClass)
    (hcomm : ∀ x, b (Homeo.toHomeomorph k x) =
      Sum.map k₁.toHomeomorph k₂.toHomeomorph (a x))
    (z : Vsp n M₁ ⊗[ℂ] Vsp n M₂) :
    duBack hmem b hb
        (TensorProduct.map (mapV n hmap hinv u₁).toLinearMap
          (mapV n hmap hinv u₂).toLinearMap z) =
      mapV n hmap hinv u (duBack hmem a ha z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  | tmul v w =>
    have hsq := comp_inl_inr a b k.toHomeomorph
      k₁.toHomeomorph k₂.toHomeomorph hcomm
    apply Subtype.ext
    rw [TensorProduct.map_tmul, duBack_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      mapV_coe n hmap hinv u₁ v k₁ hk₁, mapV_coe n hmap hinv u₂ w k₂ hk₂,
      mapV_coe n hmap hinv u _ k hk, duBack_tmul, res_mul]
    simp only [← res_comp]
    rw [hsq.1, hsq.2]

end Du

section Gl

variable (gmem : GlueMem n)
variable (gbij : GlueBij n gmem)
variable {Y : ExtendedSurface} {s : Equiv.Perm Y.boundaryIndex}
  {Z : LES n} (g : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace s)
  (hg : Y.IsGluingVia s Z.toExtendedSurface g)

/-- The isomorphism of (2.2): the inverse of the map that adds up the pull-backs over all
labelings of the glued circles. -/
def glIso :
    Vsp n Z ≃ₗ[ℂ] DirectSum (Y.GluingLabelings s Z g) fun c => Vsp n ⟨Y, c.1⟩ :=
  LinearEquiv.ofBijective (glueBack gmem g hg) (gbij _ _ _ g hg) |>.symm

lemma glueBack_glIso (v : Vsp n Z) :
    glueBack gmem g hg (glIso gmem gbij g hg v) = v :=
  LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (glueBack gmem g hg) (gbij _ _ _ g hg)) v

lemma glIso_assoc (hassoc : GlueAssoc n gmem)
    {P Q : ExtendedSurface} {a a₁ : Equiv.Perm P.boundaryIndex}
    {b : Equiv.Perm Q.boundaryIndex} {W : LES n}
    (k₁ : Q.carrier ≃ₜ P.GluedSpace a₁)
    (hk₁ : P.IsGluingVia a₁ Q k₁)
    (k₂ : W.toExtendedSurface.carrier ≃ₜ Q.GluedSpace b)
    (hk₂ : Q.IsGluingVia b W.toExtendedSurface k₂)
    (k : W.toExtendedSurface.carrier ≃ₜ P.GluedSpace a)
    (hk : P.IsGluingVia a W.toExtendedSurface k)
    (hcomm : ∀ y, k₂ (k.symm (P.gluingMap a y)) = Q.gluingMap b (k₁.symm (P.gluingMap a₁ y)))
    (v : Vsp n W) (c₂ : Q.GluingLabelings b W k₂)
    (c₁ : P.GluingLabelings a₁ (⟨Q, c₂.1⟩ : LES n) k₁)
    (c : P.GluingLabelings a W k) (hc : c₁.1 = c.1) :
    hc ▸ glIso gmem gbij (Z := (⟨Q, c₂.1⟩ : LES n)) k₁ hk₁ (glIso gmem gbij k₂ hk₂ v c₂) c₁ =
      glIso gmem gbij k hk v c := by
  obtain ⟨lab, hlab₁⟩ := c₁
  obtain ⟨lab', hlab⟩ := c
  dsimp only at hc
  subst hc
  apply Subtype.ext
  exact hassoc P Q a a₁ b W k₁ hk₁ k₂ hk₂ k hk hcomm
    (glIso gmem gbij k hk v) (glIso gmem gbij k₂ hk₂ v)
    (by rw [glueBack_glIso, glueBack_glIso])
    c₂
    (glIso gmem gbij (Z := (⟨Q, c₂.1⟩ : LES n)) k₁ hk₁
      (glIso gmem gbij k₂ hk₂ v c₂))
    (glueBack_glIso gmem gbij (Z := (⟨Q, c₂.1⟩ : LES n)) k₁ hk₁ _)
    ⟨lab, hlab₁⟩ ⟨lab, hlab⟩ rfl

end Gl

end Axioms

open PreFunctor Axioms

variable (n : ℕ) [NeZero n]
variable (h1 : MapMem n)
variable (h2 : IsoInv n) (h3 : VspFinite n)

section Du

variable (hm : DuMem n)
variable (hb : DuBij n hm)

/-- The isomorphism `V(Z) ≅ V(Y₁) ⊗ V(Y₂)` that (2.1) asks of `preMF`; its inverse multiplies a
vector of `V(Y₁)` with a vector of `V(Y₂)`. -/
def PreFunctor.preMF.duIso
    {Y₁ Y₂ Z : LabeledExtendedSurface (Lab n)}
    (d : _ ≃ₜ _ ⊕ _) (hd : Y₁.IsDisjointUnionVia Y₂ Z d) :
    (preMF n h1 h2 h3).space Z ≃ₗ[ℂ] (preMF n h1 h2 h3).space Y₁ ⊗[ℂ]
      (preMF n h1 h2 h3).space Y₂ :=
  Axioms.duIso hm hb d hd

/-- Naturality of the isomorphism of (2.1) for `preMF`: a morphism `u₁ ⊔ u₂`, with framing the
sum of the two framings, acts as `V(u₁) ⊗ V(u₂)`. -/
theorem PreFunctor.preMF.duIso_naturality
    {A B C A' B' C' : LabeledExtendedSurface (Lab n)}
    (d : _ ≃ₜ _ ⊕ _) (hd : A.IsDisjointUnionVia B C d)
    (d' : _ ≃ₜ _ ⊕ _) (hd' : A'.IsDisjointUnionVia B' C' d')
    (u₁ : A.Hom A') (u₂ : B.Hom B') (u : C.Hom C') :
    (∃ k₁ k₂ k,
      (Quot.mk _ k₁ : MappingClass _ _) = u₁.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ k₂ : MappingClass _ _) = u₂.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ k : MappingClass _ _) = u.toExtendedMorphism.mappingClass ∧
      ∀ y, d' (Homeo.toHomeomorph k y) =
        Sum.map k₁.toHomeomorph k₂.toHomeomorph (d y)) →
    u.toExtendedMorphism.framing =
      u₁.toExtendedMorphism.framing + u₂.toExtendedMorphism.framing →
    ∀ v, preMF.duIso n h1 h2 h3 hm hb d' hd'
        ((preMF n h1 h2 h3).map u v) =
      TensorProduct.map
        ((preMF n h1 h2 h3).map u₁).toLinearMap ((preMF n h1 h2 h3).map u₂).toLinearMap
        (preMF.duIso n h1 h2 h3 hm hb d hd v) := by
  rintro ⟨k₁, k₂, k, hk₁, hk₂, hk, hcomm⟩ - v
  -- the product map is onto, so `v` may be taken to be a product
  obtain ⟨z, rfl⟩ := (hb _ _ _ d hd).2 v
  change Axioms.duIso hm hb d' hd' (mapV n h1 h2 u (duBack hm d hd z)) =
    TensorProduct.map (mapV n h1 h2 u₁).toLinearMap
      (mapV n h1 h2 u₂).toLinearMap
      (Axioms.duIso hm hb d hd (duBack hm d hd z))
  rw [Axioms.duIso_duBack]
  rw [← duBack_map hm h1 h2 d hd d' hd' u₁ u₂ u k₁ k₂ k hk₁ hk₂ hk hcomm]
  exact Axioms.duIso_duBack hm hb d' hd' _

/-- For `preMF`, splitting off the pieces of a triple disjoint union by (2.1) does not depend on
the order, once the tensor factors are rebracketed. -/
theorem PreFunctor.preMF.duIso_assoc
    {A B C AB BC T : LabeledExtendedSurface (Lab n)}
    (p : _ ≃ₜ _ ⊕ _) (hp : A.IsDisjointUnionVia B AB p)
    (q : _ ≃ₜ _ ⊕ _) (hq : B.IsDisjointUnionVia C BC q)
    (r : _ ≃ₜ _ ⊕ _) (hr : AB.IsDisjointUnionVia C T r)
    (s : _ ≃ₜ _ ⊕ _) (hs : A.IsDisjointUnionVia BC T s)
    (hrs : ∀ x, Equiv.sumAssoc _ _ _ (Sum.map p id (r x)) = Sum.map id q (s x)) :
    ∀ v, TensorProduct.assoc ℂ _ _ _
        (TensorProduct.map
          (preMF.duIso n h1 h2 h3 hm hb p hp).toLinearMap
          LinearMap.id (preMF.duIso n h1 h2 h3 hm hb r hr v)) =
      TensorProduct.map LinearMap.id
        (preMF.duIso n h1 h2 h3 hm hb q hq).toLinearMap
        (preMF.duIso n h1 h2 h3 hm hb s hs v) :=
  fun v => Axioms.duIso_assoc hm hb p hp q hq r hr s hs hrs v

end Du

section Gl

variable (gm : GlueMem n)
variable (gb : GlueBij n gm)

/-- The isomorphism that (2.2) asks of `preMF`: the space of a glued surface is the direct sum,
over the labelings of the cut surface, of the spaces of the cut surface. Its inverse adds up the
pull-backs. -/
def PreFunctor.preMF.glIso
    {S : ExtendedSurface} {s : Equiv.Perm S.boundaryIndex}
    {Z : LabeledExtendedSurface (Lab n)}
    (g : _ ≃ₜ S.GluedSpace s) (hg : S.IsGluingVia s Z.toExtendedSurface g) :
    (preMF n h1 h2 h3).space Z ≃ₗ[ℂ] DirectSum (S.GluingLabelings s Z g)
      fun c => (preMF n h1 h2 h3).space ⟨S, c.1⟩ :=
  Axioms.glIso gm gb g hg

/-- Naturality of the isomorphism of (2.2) for `preMF`: if `w` is a morphism of cut surfaces and
`u` the one it induces on the glued surfaces, then `u` acts on components as `w` does. -/
theorem PreFunctor.preMF.glIso_naturality
    (hnat : GlueNat n gm) {S S' : ExtendedSurface}
    {s : Equiv.Perm S.boundaryIndex} {s' : Equiv.Perm S'.boundaryIndex}
    {M M' : LabeledExtendedSurface (Lab n)}
    (g : M.toExtendedSurface.carrier ≃ₜ
      S.GluedSpace s)
    (hg : S.IsGluingVia s M.toExtendedSurface g)
    (g' : M'.toExtendedSurface.carrier ≃ₜ
      S'.GluedSpace s')
    (hg' : S'.IsGluingVia s' M'.toExtendedSurface g')
    (u : M.Hom M')
    (c : S.GluingLabelings s M g)
    (c' : S'.GluingLabelings s' M' g')
    (w : (⟨S, c.1⟩ : LabeledExtendedSurface (Lab n)).Hom
      ⟨S', c'.1⟩)
    (hyp : ∃ (k : Homeo S S') (j : Homeo M.toExtendedSurface M'.toExtendedSurface),
      (Quot.mk _ k : MappingClass _ _) = w.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ j : MappingClass _ _) = u.toExtendedMorphism.mappingClass ∧
      ∀ y, g' (j.toHomeomorph (g.symm (S.gluingMap s y))) =
        S'.gluingMap s' (k.toHomeomorph y))
    (_ : w.toExtendedMorphism.framing =
      u.toExtendedMorphism.framing) :
    ∀ v, preMF.glIso n h1 h2 h3 gm gb g' hg'
        ((preMF n h1 h2 h3).map u v) c' =
      (preMF n h1 h2 h3).map w
        (preMF.glIso n h1 h2 h3 gm gb g hg v c) := by
  obtain ⟨k, j, hk, hj, hcomm⟩ := hyp
  have key : ∀ v : Vsp n M,
      Axioms.glIso gm gb g' hg' (mapV n h1 h2 u v) c' =
        mapV n h1 h2 w (Axioms.glIso gm gb g hg v c) := by
    intro v
    have hval := mapV_coe n h1 h2 w (Axioms.glIso gm gb g hg v c) k hk
    refine Subtype.ext (Eq.trans ?_ hval.symm)
    -- both families of components add up to the same vector
    refine hnat S S' s s' M M' g hg g' hg'
      k.toHomeomorph j.toHomeomorph k.map_param
      (mapsLabels_of h2 u j hj) hcomm
      (Axioms.glIso gm gb g hg v)
      (Axioms.glIso gm gb g' hg' (mapV n h1 h2 u v))
      ?_ c c' (mapsLabels_of h2 w k hk)
    rw [glueBack_glIso, glueBack_glIso, mapV_coe n h1 h2 u v j hj]
  exact key

/-- For `preMF`, the components given by (2.2) are the same whether the circles are glued in two
steps or in a single one. -/
theorem PreFunctor.preMF.glIso_assoc
    (hassoc : GlueAssoc n gm) {P Q : ExtendedSurface}
    {a a₁ : Equiv.Perm P.boundaryIndex} {b : Equiv.Perm Q.boundaryIndex}
    {W : LabeledExtendedSurface (Lab n)}
    (k₁ : Q.carrier ≃ₜ P.GluedSpace a₁)
    (hk₁ : P.IsGluingVia a₁ Q k₁)
    (k₂ : W.toExtendedSurface.carrier ≃ₜ
      Q.GluedSpace b)
    (hk₂ : Q.IsGluingVia b W.toExtendedSurface k₂)
    (k : W.toExtendedSurface.carrier ≃ₜ
      P.GluedSpace a)
    (hk : P.IsGluingVia a W.toExtendedSurface k)
    (hcomm : ∀ y, k₂ (k.symm (P.gluingMap a y)) =
      Q.gluingMap b (k₁.symm (P.gluingMap a₁ y))) :
    ∀ v (c₂ : Q.GluingLabelings b W k₂)
      (c₁ : P.GluingLabelings a₁ ⟨Q, c₂.1⟩ k₁)
      (c : P.GluingLabelings a W k)
      (hc : c₁.1 = c.1),
      hc ▸ preMF.glIso n h1 h2 h3 gm gb
          (Z := ⟨Q, c₂.1⟩) k₁ hk₁
          (preMF.glIso n h1 h2 h3 gm gb k₂ hk₂ v c₂) c₁ =
        preMF.glIso n h1 h2 h3 gm gb k hk v c :=
  Axioms.glIso_assoc gm gb hassoc k₁ hk₁ k₂ hk₂ k hk hcomm

end Gl

end DijkgraafWitten
