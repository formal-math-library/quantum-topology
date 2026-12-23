/-
Products of central algebras are unique up to monoidal equivalence compatible with the central
structures.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.PrTensor.CentralProduct

/-!
# Uniqueness of products of central algebras

* `BraidedDualizability.CentralProductUnique.isEquivalence_of_tensProduct`: a cocontinuous linear
  functor between two products of tensor categories that carries `c ⊠ d` to `c ⊠ d` is an
  equivalence.
* `BraidedDualizability.CentralProductUnique.natTrans_ext_pairs`,
  `BraidedDualizability.CentralProductUnique.exists_natIso_pairs`: natural transformations of
  functors on pairs of objects of two products are determined by, and can be defined on, the pairs
  of pure tensors.
* `PrTensor.CentralAlg.Product.exists_monoidal_equivalence`: two products `E`, `E'` of central
  algebras `C` and `C'` differ by a cocontinuous linear monoidal equivalence `E → E'` that carries
  `c ⊠ c'` to `c ⊠ c'` and the central structure of `E` to that of `E'`.
-/

universe u

namespace BraidedDualizability.CentralProductUnique

open CategoryTheory MonoidalCategory PrTensor TensDual
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k]

section Equivalence

variable {C D P Q : TensCat k}

/-- A cocontinuous linear functor between two products of tensor categories that carries
`c ⊠ d` to `c ⊠ d` is an equivalence. -/
theorem isEquivalence_of_tensProduct (T : TensCat.Product C D P) (T' : TensCat.Product C D Q)
    {G : P.carrier ⥤ Q.carrier} (hG : IsCocontinuousLinear k G)
    (θ : T.functor ⋙ G ≅ T'.functor) : G.IsEquivalence := by
  have := P.isPrTensor.locallyPresentable
  have := Q.isPrTensor.locallyPresentable
  obtain ⟨H, hH, ⟨η⟩⟩ := exists_linearExtension T'.isDeligneKellyProduct T.functor
    T.isDeligneKellyProduct.isCocontinuousBilinear
  let i : T.functor ⋙ G ⋙ H ≅ T.functor ⋙ 𝟭 P.carrier :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ H ≪≫ η
  let j : T'.functor ⋙ H ⋙ G ≅ T'.functor ⋙ 𝟭 Q.carrier :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight η G ≪≫ θ
  obtain ⟨a, -⟩ := (isCocontDense_tensProduct T).exists_natIso (hG.comp k hH)
    (isCocontinuousLinear_id k) (fun p => i.app p) fun f => i.hom.naturality f
  obtain ⟨b, -⟩ := (isCocontDense_tensProduct T').exists_natIso (hH.comp k hG)
    (isCocontinuousLinear_id k) (fun p => j.app p) fun f => j.hom.naturality f
  exact (CategoryTheory.Equivalence.mk G H a.symm b).isEquivalence_functor

end Equivalence

section Pairs

variable {X X' XX Y Y' YY : BrTensCat k} (PX : BrTensCat.Product X X' XX)
  (PY : BrTensCat.Product Y Y' YY) {L : TensCat k}
  {F G : XX.carrier × YY.carrier ⥤ L.carrier}

/-- Natural transformations of functors on pairs of objects of two products of braided tensor
categories, cocontinuous and linear in each variable, are determined on pairs of pure tensors. -/
theorem natTrans_ext_pairs (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (hG : IsCocontinuousBilinear k (Functor.curry.obj G)) {α β : F ⟶ G}
    (h : ∀ (p : X.carrier × X'.carrier) (q : Y.carrier × Y'.carrier),
      α.app (PX.functor.obj p, PY.functor.obj q) = β.app (PX.functor.obj p, PY.functor.obj q)) :
    α = β := by
  have := L.isPrTensor.locallyPresentable
  have e : Functor.curry.map α = Functor.curry.map β :=
    PrTensorLemmas.natTrans_ext_of_isDeligneKellyProduct₂ k PX.isDeligneKellyProduct
      PY.isDeligneKellyProduct hF hG h
  ext p
  exact congrArg (fun t => (t.app p.1).app p.2) e

/-- Isomorphisms at the pairs of pure tensors, natural in these, are the components of an
isomorphism of functors on pairs. -/
theorem exists_natIso_pairs (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (hG : IsCocontinuousBilinear k (Functor.curry.obj G))
    (θ : ∀ (p : X.carrier × X'.carrier) (q : Y.carrier × Y'.carrier),
      F.obj (PX.functor.obj p, PY.functor.obj q) ≅ G.obj (PX.functor.obj p, PY.functor.obj q))
    (hθ : ∀ {p p' : X.carrier × X'.carrier} {q q' : Y.carrier × Y'.carrier} (f : p ⟶ p')
      (g : q ⟶ q'), F.map (Prod.mkHom (PX.functor.map f) (PY.functor.map g)) ≫ (θ p' q').hom =
        (θ p q).hom ≫ G.map (Prod.mkHom (PX.functor.map f) (PY.functor.map g))) :
    ∃ e : F ≅ G, ∀ (p : X.carrier × X'.carrier) (q : Y.carrier × Y'.carrier),
      e.hom.app (PX.functor.obj p, PY.functor.obj q) = (θ p q).hom := by
  have := L.isPrTensor.locallyPresentable
  obtain ⟨φ, hφ⟩ := PrTensorLemmas.exists_natIso_of_isDeligneKellyProduct₂ k
    PX.isDeligneKellyProduct PY.isDeligneKellyProduct hF hG θ
    (fun {p p'} f q => by
      have h := hθ f (𝟙 q)
      rw [PY.functor.map_id] at h
      exact h)
    (fun p {q q'} g => by
      have h := hθ (𝟙 p) g
      rw [PX.functor.map_id] at h
      exact h)
  let e : F ≅ G := Functor.currying.symm.fullyFaithfulFunctor.preimageIso φ
  refine ⟨e, fun p q => (congrArg (fun t => (t.app (PX.functor.obj p)).app (PY.functor.obj q))
    (Functor.currying.symm.fullyFaithfulFunctor.map_preimage φ.hom)).trans (hφ p q)⟩

/-- The functor of pairs `(x, y) ↦ F ((x, y) ⊗ q)` is cocontinuous and linear in each variable
when `F` is. -/
theorem isCocontinuousBilinear_tensorRight (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (q : XX.carrier × YY.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (tensorRight q ⋙ F)) := by
  refine (hF.precomp (XX.isPrTensor.isCocontinuousBilinear_curriedTensor.2 q.1)
    (YY.isPrTensor.isCocontinuousBilinear_curriedTensor.2 q.2)).of_iso ?_
  refine NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => Iso.refl _) fun {y y'} g => ?_) fun {x x'} f => ?_
  · change F.map (Prod.mkHom (𝟙 (x ⊗ q.1)) (g ▷ q.2)) ≫ 𝟙 _ =
      𝟙 _ ≫ F.map (Prod.mkHom (𝟙 x ▷ q.1) (g ▷ q.2))
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]
  · ext y
    change F.map (Prod.mkHom (f ▷ q.1) (𝟙 (y ⊗ q.2))) ≫ 𝟙 _ =
      𝟙 _ ≫ F.map (Prod.mkHom (f ▷ q.1) (𝟙 y ▷ q.2))
    rw [id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The functor of pairs `(x, y) ↦ F (p ⊗ (x, y))` is cocontinuous and linear in each variable
when `F` is. -/
theorem isCocontinuousBilinear_tensorLeft (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (p : XX.carrier × YY.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (tensorLeft p ⋙ F)) := by
  refine (hF.precomp (XX.isPrTensor.isCocontinuousBilinear_curriedTensor.1 p.1)
    (YY.isPrTensor.isCocontinuousBilinear_curriedTensor.1 p.2)).of_iso ?_
  refine NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => Iso.refl _) fun {y y'} g => ?_) fun {x x'} f => ?_
  · change F.map (Prod.mkHom (𝟙 (p.1 ⊗ x)) (p.2 ◁ g)) ≫ 𝟙 _ =
      𝟙 _ ≫ F.map (Prod.mkHom (p.1 ◁ 𝟙 x) (p.2 ◁ g))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  · ext y
    change F.map (Prod.mkHom (p.1 ◁ f) (𝟙 (p.2 ⊗ y))) ≫ 𝟙 _ =
      𝟙 _ ≫ F.map (Prod.mkHom (p.1 ◁ f) (p.2 ◁ 𝟙 y))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- A natural transformation of monoidal functors on pairs is compatible with the tensor products
as soon as it is so on pairs of pure tensors. -/
theorem tensor_of_pairs [F.Monoidal] [G.Monoidal]
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (hG : IsCocontinuousBilinear k (Functor.curry.obj G)) (e : F ⟶ G)
    (h : ∀ (p p' : X.carrier × X'.carrier) (q q' : Y.carrier × Y'.carrier),
      μ F (PX.functor.obj p, PY.functor.obj q) (PX.functor.obj p', PY.functor.obj q') ≫
          e.app ((PX.functor.obj p, PY.functor.obj q) ⊗ (PX.functor.obj p', PY.functor.obj q')) =
        (e.app (PX.functor.obj p, PY.functor.obj q) ⊗ₘ
            e.app (PX.functor.obj p', PY.functor.obj q')) ≫
          μ G (PX.functor.obj p, PY.functor.obj q) (PX.functor.obj p', PY.functor.obj q'))
    (p q : XX.carrier × YY.carrier) :
    μ F p q ≫ e.app (p ⊗ q) = (e.app p ⊗ₘ e.app q) ≫ μ G p q := by
  have hL := L.isPrTensor.isCocontinuousBilinear_curriedTensor
  have h₁ : ∀ (p : XX.carrier × YY.carrier) (p' : X.carrier × X'.carrier)
      (q' : Y.carrier × Y'.carrier),
      μ F p (PX.functor.obj p', PY.functor.obj q') ≫
          e.app (p ⊗ (PX.functor.obj p', PY.functor.obj q')) =
        (e.app p ⊗ₘ e.app (PX.functor.obj p', PY.functor.obj q')) ≫
          μ G p (PX.functor.obj p', PY.functor.obj q') := fun p p' q' => by
    let q : XX.carrier × YY.carrier := (PX.functor.obj p', PY.functor.obj q')
    let α : F ⋙ tensorRight (F.obj q) ⟶ tensorRight q ⋙ G :=
      { app := fun p => μ F p q ≫ e.app (p ⊗ q)
        naturality := fun {x y} f => by
          change F.map f ▷ F.obj q ≫ _ = _ ≫ G.map (f ▷ q)
          rw [μ_natural_left_assoc, e.naturality, Category.assoc] }
    let β : F ⋙ tensorRight (F.obj q) ⟶ tensorRight q ⋙ G :=
      { app := fun p => (e.app p ⊗ₘ e.app q) ≫ μ G p q
        naturality := fun {x y} f => by
          change F.map f ▷ F.obj q ≫ _ = _ ≫ G.map (f ▷ q)
          simp only [tensorHom_def, Category.assoc]
          rw [← comp_whiskerRight_assoc, e.naturality, comp_whiskerRight_assoc, ← μ_natural_left,
            whisker_exchange_assoc] }
    exact congrArg (fun t => t.app p) (natTrans_ext_pairs PX PY
      (F := F ⋙ tensorRight (F.obj q)) (G := tensorRight q ⋙ G) (α := α) (β := β)
      (isCocontinuousBilinear_comp hF (hL.2 _)) (isCocontinuousBilinear_tensorRight hG q)
      fun p q => h p p' q q')
  let α : F ⋙ tensorLeft (F.obj p) ⟶ tensorLeft p ⋙ G :=
    { app := fun q => μ F p q ≫ e.app (p ⊗ q)
      naturality := fun {x y} f => by
        change F.obj p ◁ F.map f ≫ _ = _ ≫ G.map (p ◁ f)
        rw [μ_natural_right_assoc, e.naturality, Category.assoc] }
  let β : F ⋙ tensorLeft (F.obj p) ⟶ tensorLeft p ⋙ G :=
    { app := fun q => (e.app p ⊗ₘ e.app q) ≫ μ G p q
      naturality := fun {x y} f => by
        change F.obj p ◁ F.map f ≫ _ = _ ≫ G.map (p ◁ f)
        simp only [tensorHom_def', Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, e.naturality,
          MonoidalCategory.whiskerLeft_comp_assoc, ← μ_natural_right, whisker_exchange_assoc] }
  exact congrArg (fun t => t.app q) (natTrans_ext_pairs PX PY
    (F := F ⋙ tensorLeft (F.obj p)) (G := tensorLeft p ⋙ G) (α := α) (β := β)
    (isCocontinuousBilinear_comp hF (hL.1 _)) (isCocontinuousBilinear_tensorLeft hG p)
    fun p' q' => h₁ p p' q')

end Pairs

section Central

/-- A functor carries squares to squares, also when the sides are corrected by isomorphisms. -/
theorem map_square {M N : Type*} [Category M] [Category N] (G : M ⥤ N) {a a' b b' : M}
    {c c' d d' : N} {t : a ⟶ a'} {i : a ≅ b} {i' : a' ≅ b'} {w : b ⟶ b'}
    (h : t ≫ i'.hom = i.hom ≫ w) {u : G.obj a ⟶ c} {u' : G.obj a' ⟶ c'} {s : c ⟶ c'}
    (n : G.map t ≫ u' = u ≫ s) {j : c ⟶ d} {j' : c' ⟶ d'} {v : d ⟶ d'} (h' : s ≫ j' = j ≫ v) :
    G.map w ≫ G.map i'.inv ≫ u' ≫ j' = (G.map i.inv ≫ u ≫ j) ≫ v := by
  rw [← G.map_comp_assoc, (Iso.comp_inv_eq _).2 (by rw [Category.assoc, h, i.inv_hom_id_assoc]),
    G.map_comp_assoc, reassoc_of% n, h']
  simp only [Category.assoc]

section Transport

variable {M N : Type*} [Category M] [MonoidalCategory M] [Category N] [MonoidalCategory N]
  (G : M ⥤ N) [G.Monoidal]

/-- A comparison of tensor products carried along a monoidal functor. -/
theorem tensor_transport {t₁ t₂ s₁ s₂ t t' s s' : M} {c₁ : t₁ ≅ s₁} {c₂ : t₂ ≅ s₂}
    {m : t₁ ⊗ t₂ ⟶ t} {w : t ⟶ t'} {c : t' ⟶ s'} {n : s₁ ⊗ s₂ ⟶ s} {v : s ⟶ s'}
    (h : m ≫ w ≫ c = (c₁.hom ⊗ₘ c₂.hom) ≫ n ≫ v) {r₁ r₂ z₁ z₂ r r' z z' : N}
    {c₁' : r₁ ⟶ z₁} {c₂' : r₂ ⟶ z₂} {m' : r₁ ⊗ r₂ ⟶ r} {w' : r ⟶ r'} {c' : r' ⟶ z'}
    {n' : z₁ ⊗ z₂ ⟶ z} {v' : z ⟶ z'} [Mono v']
    (h' : m' ≫ w' ≫ c' = (c₁' ⊗ₘ c₂') ≫ n' ≫ v') {θ₁ : G.obj t₁ ⟶ r₁} {θ₂ : G.obj t₂ ⟶ r₂}
    {θ : G.obj t ⟶ r} {θ' : G.obj t' ⟶ r'} (hθ : μ G t₁ t₂ ≫ G.map m ≫ θ = (θ₁ ⊗ₘ θ₂) ≫ m')
    (hw : G.map w ≫ θ' = θ ≫ w') {e₁ : G.obj s₁ ⟶ z₁} {e₂ : G.obj s₂ ⟶ z₂} {e : G.obj s ⟶ z}
    {e' : G.obj s' ⟶ z'} (h₁ : G.map c₁.hom ≫ e₁ = θ₁ ≫ c₁')
    (h₂ : G.map c₂.hom ≫ e₂ = θ₂ ≫ c₂') (hc : G.map c ≫ e' = θ' ≫ c')
    (hv : G.map v ≫ e' = e ≫ v') :
    μ G s₁ s₂ ≫ G.map n ≫ e = (e₁ ⊗ₘ e₂) ≫ n' := by
  rw [← cancel_mono v', ← cancel_epi (G.map c₁.hom ⊗ₘ G.map c₂.hom)]
  simp only [Category.assoc]
  rw [← hv, μ_natural_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, ← h,
    G.map_comp_assoc, G.map_comp_assoc, hc, reassoc_of% hw, reassoc_of% hθ, h',
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h₁, h₂]

/-- A comparison of unit objects carried along a monoidal functor. -/
theorem unit_transport {t t' s s' : M} {m : 𝟙_ M ⟶ t} {w : t ⟶ t'} {c : t' ⟶ s'}
    {n : 𝟙_ M ⟶ s} {v : s ⟶ s'} (h : m ≫ w ≫ c = n ≫ v) {r r' z z' : N} {m' : 𝟙_ N ⟶ r}
    {w' : r ⟶ r'} {c' : r' ⟶ z'} {n' : 𝟙_ N ⟶ z} {v' : z ⟶ z'} [Mono v']
    (h' : m' ≫ w' ≫ c' = n' ≫ v') {θ : G.obj t ⟶ r} {θ' : G.obj t' ⟶ r'}
    (hθ : ε G ≫ G.map m ≫ θ = m') (hw : G.map w ≫ θ' = θ ≫ w') {e : G.obj s ⟶ z}
    {e' : G.obj s' ⟶ z'} (hc : G.map c ≫ e' = θ' ≫ c') (hv : G.map v ≫ e' = e ≫ v') :
    ε G ≫ G.map n ≫ e = n' := by
  rw [← cancel_mono v']
  simp only [Category.assoc]
  rw [← hv, ← G.map_comp_assoc, ← h, G.map_comp_assoc, G.map_comp_assoc, hc, reassoc_of% hw,
    reassoc_of% hθ, h']

/-- A half-braiding carried along a monoidal functor and a monoidal isomorphism. -/
theorem halfBraiding_transport {P : Type*} [Category P] [MonoidalCategory P] {T : P ⥤ M}
    [T.Monoidal] {T' : P ⥤ N} [T'.Monoidal] (θ : T ⋙ G ≅ T') (hθ : NatTrans.IsMonoidal θ.hom)
    {w x : P} {b : w ⊗ x ⟶ x ⊗ w} {z : M} {c : T.obj w ≅ z} {β : z ⊗ T.obj x ⟶ T.obj x ⊗ z}
    (h : c.hom ▷ T.obj x ≫ β = μ T w x ≫ T.map b ≫ δ T x w ≫ T.obj x ◁ c.hom) {z' : N}
    (β' : HalfBraiding z') {c' : T'.obj w ⟶ z'}
    (h' : c' ▷ T'.obj x ≫ (β'.β (T'.obj x)).hom =
      μ T' w x ≫ T'.map b ≫ δ T' x w ≫ T'.obj x ◁ c') {e : G.obj z ⟶ z'}
    (he : G.map c.hom ≫ e = θ.hom.app w ≫ c') :
    e ▷ G.obj (T.obj x) ≫ (β'.β (G.obj (T.obj x))).hom =
      μ G z (T.obj x) ≫ G.map β ≫ δ G (T.obj x) z ≫ G.obj (T.obj x) ◁ e := by
  have n : z' ◁ θ.hom.app x ≫ (β'.β (T'.obj x)).hom =
      (β'.β (G.obj (T.obj x))).hom ≫ θ.hom.app x ▷ z' := β'.naturality (θ.hom.app x)
  have t : ∀ x y : P, μ G (T.obj x) (T.obj y) ≫ G.map (μ T x y) ≫ θ.hom.app (x ⊗ y) =
      (θ.hom.app x ⊗ₘ θ.hom.app y) ≫ μ T' x y := fun x y =>
    (Category.assoc _ _ _).symm.trans (hθ.tensor x y)
  have d : G.map (δ T x w) ≫ δ G (T.obj x) (T.obj w) ≫ (θ.hom.app x ⊗ₘ θ.hom.app w) =
      θ.hom.app (x ⊗ w) ≫ δ T' x w := by
    rw [← cancel_mono (μ T' x w)]
    simp only [Category.assoc, ← t, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.map_δ_μ_assoc,
      Functor.Monoidal.δ_μ]
    exact (Category.comp_id _).symm
  rw [← cancel_epi (G.map c.hom ▷ G.obj (T.obj x)), ← cancel_mono (θ.hom.app x ▷ z')]
  have l : (G.map c.hom ▷ G.obj (T.obj x) ≫ e ▷ G.obj (T.obj x) ≫
      (β'.β (G.obj (T.obj x))).hom) ≫ θ.hom.app x ▷ z' =
        (θ.hom.app w ⊗ₘ θ.hom.app x) ≫ μ T' w x ≫ T'.map b ≫ δ T' x w ≫ T'.obj x ◁ c' := by
    simp only [Category.assoc]
    rw [← n, ← comp_whiskerRight_assoc, he, comp_whiskerRight_assoc, ← whisker_exchange_assoc, h',
      tensorHom_def_assoc]
    rfl
  have r : (G.map c.hom ▷ G.obj (T.obj x) ≫ μ G z (T.obj x) ≫ G.map β ≫ δ G (T.obj x) z ≫
      G.obj (T.obj x) ◁ e) ≫ θ.hom.app x ▷ z' =
        (θ.hom.app w ⊗ₘ θ.hom.app x) ≫ μ T' w x ≫ T'.map b ≫ δ T' x w ≫ T'.obj x ◁ c' := by
    simp only [Category.assoc]
    rw [μ_natural_left_assoc, ← G.map_comp_assoc, h]
    have m : G.map (T.map b) ≫ θ.hom.app (x ⊗ w) = θ.hom.app (w ⊗ x) ≫ T'.map b :=
      θ.hom.naturality b
    have s : G.obj (T.obj x) ◁ θ.hom.app w ≫ G.obj (T.obj x) ◁ c' ≫ θ.hom.app x ▷ z' =
        (θ.hom.app x ⊗ₘ θ.hom.app w) ≫ T'.obj x ◁ c' := by
      rw [tensorHom_def', Category.assoc]
      exact congrArg (_ ≫ ·) (whisker_exchange _ _)
    simp only [G.map_comp, Category.assoc]
    rw [← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, he,
      MonoidalCategory.whiskerLeft_comp_assoc, s, reassoc_of% d, reassoc_of% m, reassoc_of% t]
  exact l.trans r.symm

section Naturality

variable {z z₁ : M} {z' z₁' : N} {f : z ⟶ z₁} {f' : z' ⟶ z₁'} {e : G.obj z ⟶ z'}
  {e₁ : G.obj z₁ ⟶ z₁'} {b : HalfBraiding z} {b₁ : HalfBraiding z₁} {b' : HalfBraiding z'}
  {b₁' : HalfBraiding z₁'}

omit [MonoidalCategory M] [G.Monoidal] in
/-- The crossing after a comparison is natural in the object with the half-braiding. -/
theorem comp_halfBraiding_naturality {U : N}
    (h : f' ▷ U ≫ (b₁'.β U).hom = (b'.β U).hom ≫ U ◁ f') (n : G.map f ≫ e₁ = e ≫ f') :
    G.map f ▷ U ≫ e₁ ▷ U ≫ (b₁'.β U).hom = (e ▷ U ≫ (b'.β U).hom) ≫ U ◁ f' := by
  rw [← comp_whiskerRight_assoc, n, comp_whiskerRight_assoc, h, Category.assoc]

/-- The image of the crossing before a comparison is natural in the object with the
half-braiding. -/
theorem map_halfBraiding_naturality {q : M} (h : f ▷ q ≫ (b₁.β q).hom = (b.β q).hom ≫ q ◁ f)
    (n : G.map f ≫ e₁ = e ≫ f') :
    G.map f ▷ G.obj q ≫ μ G z₁ q ≫ G.map (b₁.β q).hom ≫ δ G q z₁ ≫ G.obj q ◁ e₁ =
      (μ G z q ≫ G.map (b.β q).hom ≫ δ G q z ≫ G.obj q ◁ e) ≫ G.obj q ◁ f' := by
  simp only [Category.assoc]
  rw [μ_natural_left_assoc, ← G.map_comp_assoc, h, G.map_comp_assoc, ← δ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, n, MonoidalCategory.whiskerLeft_comp]

omit [MonoidalCategory M] [G.Monoidal] in
/-- The crossing after a comparison is natural in the other object. -/
theorem comp_halfBraiding_naturality_right {q q' : M} (g : q ⟶ q') :
    G.obj z ◁ G.map g ≫ e ▷ G.obj q' ≫ (b'.β (G.obj q')).hom =
      (e ▷ G.obj q ≫ (b'.β (G.obj q)).hom) ≫ G.map g ▷ z' := by
  rw [whisker_exchange_assoc, HalfBraiding.naturality, Category.assoc]

/-- The image of the crossing before a comparison is natural in the other object. -/
theorem map_halfBraiding_naturality_right {q q' : M} (g : q ⟶ q') :
    G.obj z ◁ G.map g ≫ μ G z q' ≫ G.map (b.β q').hom ≫ δ G q' z ≫ G.obj q' ◁ e =
      (μ G z q ≫ G.map (b.β q).hom ≫ δ G q z ≫ G.obj q ◁ e) ≫ G.map g ▷ z' := by
  simp only [Category.assoc]
  rw [μ_natural_right_assoc, ← G.map_comp_assoc, HalfBraiding.naturality, G.map_comp_assoc,
    ← δ_natural_left_assoc, whisker_exchange]

end Naturality

end Transport

variable {X X' XX Y Y' YY : BrTensCat k} {PX : BrTensCat.Product X X' XX}
  {PY : BrTensCat.Product Y Y' YY} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
  {E E' : CentralAlg XX YY}

/-- The monoidal equivalence of two products carries the central functor of one to that of the
other. -/
theorem exists_centralIso (P : CentralAlg.Product C C' PX PY E)
    (P' : CentralAlg.Product C C' PX PY E') {G : E.carrier ⥤ E'.carrier}
    (hG : IsCocontinuousLinear k G) (θ : P.toProduct.functor ⋙ G ≅ P'.toProduct.functor) :
    ∃ e : (E.functor ⋙ Center.forget E.carrier) ⋙ G ≅ E'.functor ⋙ Center.forget E'.carrier,
      ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
        G.map (P.centralIso p p').hom ≫
            e.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) =
          θ.hom.app ((C.functor.obj p).1, (C'.functor.obj p').1) ≫ (P'.centralIso p p').hom := by
  obtain ⟨e, he⟩ := exists_natIso_pairs PX PY (L := E'.toTensCat)
    (F := (E.functor ⋙ Center.forget E.carrier) ⋙ G)
    (G := E'.functor ⋙ Center.forget E'.carrier)
    (isCocontinuousBilinear_comp E.isCocontinuousBilinear hG) E'.isCocontinuousBilinear
    (fun p q => (G.mapIso (P.centralIso (p.1, q.1) (p.2, q.2))).symm ≪≫
      θ.app ((C.functor.obj (p.1, q.1)).1, (C'.functor.obj (p.2, q.2)).1) ≪≫
        P'.centralIso (p.1, q.1) (p.2, q.2))
    (fun {p p' q q'} f g => by
      have h := P.centralIso_naturality (p := (p.1, q.1)) (q := (p'.1, q'.1)) (p' := (p.2, q.2))
        (q' := (p'.2, q'.2)) (Prod.mkHom f.1 g.1) (Prod.mkHom f.2 g.2)
      have h' := P'.centralIso_naturality (p := (p.1, q.1)) (q := (p'.1, q'.1))
        (p' := (p.2, q.2)) (q' := (p'.2, q'.2)) (Prod.mkHom f.1 g.1) (Prod.mkHom f.2 g.2)
      have n := θ.hom.naturality (Prod.mkHom (C.functor.map (Prod.mkHom f.1 g.1)).f
        (C'.functor.map (Prod.mkHom f.2 g.2)).f)
      exact map_square G h n h')
  refine ⟨e, fun p p' => ?_⟩
  rw [he (p.1, p'.1) (p.2, p'.2)]
  exact (G.mapIso (P.centralIso p p')).hom_inv_id_assoc _

/-- The comparison of the central functors is monoidal. -/
theorem isMonoidal_of_centralIso (P : CentralAlg.Product C C' PX PY E)
    (P' : CentralAlg.Product C C' PX PY E') {G : E.carrier ⥤ E'.carrier} [G.Monoidal]
    (hG : IsCocontinuousLinear k G) (θ : P.toProduct.functor ⋙ G ≅ P'.toProduct.functor)
    (hθ : NatTrans.IsMonoidal θ.hom)
    (e : (E.functor ⋙ Center.forget E.carrier) ⋙ G ≅ E'.functor ⋙ Center.forget E'.carrier)
    (he : ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
      G.map (P.centralIso p p').hom ≫
          e.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) =
        θ.hom.app ((C.functor.obj p).1, (C'.functor.obj p').1) ≫ (P'.centralIso p p').hom) :
    NatTrans.IsMonoidal e.hom := by
  have hm : ∀ {x x' : XX.carrier} {y y' : YY.carrier} (f : x ⟶ x') (g : y ⟶ y') [IsIso f]
      [IsIso g], Mono (E'.functor.map (Prod.mkHom f g)).f := fun f g _ _ => by
    have : IsIso (Prod.mkHom f g) := (isIso_prod_iff _ _).2 ⟨‹_›, ‹_›⟩
    exact inferInstanceAs (Mono ((E'.functor ⋙ Center.forget E'.carrier).map (Prod.mkHom f g)))
  refine ⟨?_, fun p q => ?_⟩
  · have := hm (ε PX.functor) (ε PY.functor)
    have h := unit_transport G P.centralIso_unit P'.centralIso_unit
      ((Category.assoc _ _ _).symm.trans hθ.unit) (θ.hom.naturality _) (he _ _)
      (e.hom.naturality (Prod.mkHom (ε PX.functor) (ε PY.functor)))
    have u : ε (E.functor ⋙ Center.forget E.carrier) = (ε E.functor).f := Category.id_comp _
    have u' : ε (E'.functor ⋙ Center.forget E'.carrier) = (ε E'.functor).f := Category.id_comp _
    change (ε G ≫ G.map (ε (E.functor ⋙ Center.forget E.carrier))) ≫ e.hom.app _ = _
    rw [u, u', Category.assoc]
    exact h
  · refine tensor_of_pairs PX PY (L := E'.toTensCat)
      (F := (E.functor ⋙ Center.forget E.carrier) ⋙ G)
      (G := E'.functor ⋙ Center.forget E'.carrier)
      (isCocontinuousBilinear_comp E.isCocontinuousBilinear hG) E'.isCocontinuousBilinear e.hom
      (fun p p' q q' => ?_) p q
    have := hm (μ PX.functor p p') (μ PY.functor q q')
    have h := tensor_transport G (P.centralIso_tensor (p.1, q.1) (p'.1, q'.1) (p.2, q.2)
      (p'.2, q'.2)) (P'.centralIso_tensor (p.1, q.1) (p'.1, q'.1) (p.2, q.2) (p'.2, q'.2))
      ((Category.assoc _ _ _).symm.trans (hθ.tensor _ _)) (θ.hom.naturality _) (he _ _) (he _ _)
      (he _ _) (e.hom.naturality (Prod.mkHom (μ PX.functor p p') (μ PY.functor q q')))
    have u : ∀ x y, μ (E.functor ⋙ Center.forget E.carrier) x y = (μ E.functor x y).f :=
      fun _ _ => Category.id_comp _
    have u' : ∀ x y, μ (E'.functor ⋙ Center.forget E'.carrier) x y = (μ E'.functor x y).f :=
      fun _ _ => Category.id_comp _
    change (μ G _ _ ≫ G.map (μ (E.functor ⋙ Center.forget E.carrier) _ _)) ≫ e.hom.app _ = _
    rw [u, u', Category.assoc]
    exact h

/-- The comparison of the central functors is compatible with the half-braidings. -/
theorem halfBraiding_of_centralIso (P : CentralAlg.Product C C' PX PY E)
    (P' : CentralAlg.Product C C' PX PY E') {G : E.carrier ⥤ E'.carrier} [G.Monoidal]
    (hG : IsCocontinuousLinear k G) (θ : P.toProduct.functor ⋙ G ≅ P'.toProduct.functor)
    (hθ : NatTrans.IsMonoidal θ.hom)
    (e : (E.functor ⋙ Center.forget E.carrier) ⋙ G ≅ E'.functor ⋙ Center.forget E'.carrier)
    (he : ∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
      G.map (P.centralIso p p').hom ≫
          e.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) =
        θ.hom.app ((C.functor.obj p).1, (C'.functor.obj p').1) ≫ (P'.centralIso p p').hom)
    (p : XX.carrier × YY.bop.carrier) (q : E.carrier) :
    e.hom.app p ▷ G.obj q ≫ ((E'.functor.obj p).2.β (G.obj q)).hom =
      μ G (E.functor.obj p).1 q ≫ G.map ((E.functor.obj p).2.β q).hom ≫
        δ G q (E.functor.obj p).1 ≫ G.obj q ◁ e.hom.app p := by
  have hE' := E'.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  have := E'.toTensCat.isPrTensor.locallyPresentable
  have n : ∀ {p p' : XX.carrier × YY.bop.carrier} (f : p ⟶ p'),
      G.map (E.functor.map f).f ≫ e.hom.app p' = e.hom.app p ≫ (E'.functor.map f).f :=
    fun f => e.hom.naturality f
  have h₀ : ∀ (p : XX.carrier × YY.bop.carrier) (x : C.carrier × C'.carrier),
      e.hom.app p ▷ G.obj (P.toProduct.functor.obj x) ≫
          ((E'.functor.obj p).2.β (G.obj (P.toProduct.functor.obj x))).hom =
        μ G (E.functor.obj p).1 (P.toProduct.functor.obj x) ≫
          G.map ((E.functor.obj p).2.β (P.toProduct.functor.obj x)).hom ≫
            δ G (P.toProduct.functor.obj x) (E.functor.obj p).1 ≫
              G.obj (P.toProduct.functor.obj x) ◁ e.hom.app p := fun p x => by
    let q := P.toProduct.functor.obj x
    let α : ((E.functor ⋙ Center.forget E.carrier) ⋙ G) ⋙ tensorRight (G.obj q) ⟶
        (E'.functor ⋙ Center.forget E'.carrier) ⋙ tensorLeft (G.obj q) :=
      { app := fun p => e.hom.app p ▷ G.obj q ≫ ((E'.functor.obj p).2.β (G.obj q)).hom
        naturality := fun _ _ f =>
          comp_halfBraiding_naturality G ((E'.functor.map f).comm _) (n f) }
    let β : ((E.functor ⋙ Center.forget E.carrier) ⋙ G) ⋙ tensorRight (G.obj q) ⟶
        (E'.functor ⋙ Center.forget E'.carrier) ⋙ tensorLeft (G.obj q) :=
      { app := fun p => μ G (E.functor.obj p).1 q ≫ G.map ((E.functor.obj p).2.β q).hom ≫
          δ G q (E.functor.obj p).1 ≫ G.obj q ◁ e.hom.app p
        naturality := fun _ _ f =>
          map_halfBraiding_naturality G ((E.functor.map f).comm _) (n f) }
    exact congrArg (fun t => t.app p) (natTrans_ext_pairs PX PY (L := E'.toTensCat)
      (F := ((E.functor ⋙ Center.forget E.carrier) ⋙ G) ⋙ tensorRight (G.obj q))
      (G := (E'.functor ⋙ Center.forget E'.carrier) ⋙ tensorLeft (G.obj q)) (α := α) (β := β)
      (isCocontinuousBilinear_comp
        (isCocontinuousBilinear_comp E.isCocontinuousBilinear hG) (hE'.2 (G.obj q)))
      (isCocontinuousBilinear_comp E'.isCocontinuousBilinear (hE'.1 (G.obj q)))
      fun p p' => halfBraiding_transport G θ hθ
        (P.centralIso_halfBraiding (p.1, p'.1) (p.2, p'.2) x.1 x.2) (E'.functor.obj _).2
        (P'.centralIso_halfBraiding (p.1, p'.1) (p.2, p'.2) x.1 x.2) (he _ _))
  let α : G ⋙ tensorLeft (G.obj (E.functor.obj p).1) ⟶ G ⋙ tensorRight (E'.functor.obj p).1 :=
    { app := fun q => e.hom.app p ▷ G.obj q ≫ ((E'.functor.obj p).2.β (G.obj q)).hom
      naturality := fun _ _ g => comp_halfBraiding_naturality_right G g }
  let β : G ⋙ tensorLeft (G.obj (E.functor.obj p).1) ⟶ G ⋙ tensorRight (E'.functor.obj p).1 :=
    { app := fun q => μ G (E.functor.obj p).1 q ≫ G.map ((E.functor.obj p).2.β q).hom ≫
        δ G q (E.functor.obj p).1 ≫ G.obj q ◁ e.hom.app p
      naturality := fun _ _ g => map_halfBraiding_naturality_right G g }
  exact congrArg (fun t => t.app q) ((isCocontDense_tensProduct P.toProduct).natTrans_ext
    (hG.comp k (hE'.1 _)) (hG.comp k (hE'.2 _)) (γ := α) (γ' := β) (h₀ p))

end Central

end BraidedDualizability.CentralProductUnique

namespace PrTensor

open CategoryTheory MonoidalCategory BraidedDualizability CentralProductUnique
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k] {X X' XX Y Y' YY : BrTensCat k}

/-- Products of central algebras are unique: two products `E` and `E'` of `C` and `C'`, over the
same products of the sources and of the targets, differ by a cocontinuous linear monoidal
equivalence `G : E → E'` that carries `c ⊠ c'` to `c ⊠ c'` monoidally, and the central functor of
`E` to that of `E'` monoidally and compatibly with the half-braidings and with the comparisons
`F_C (x, y) ⊠ F_C' (x', y') ≅ F_E (x ⊠ x', y ⊠ y')`. -/
theorem CentralAlg.Product.exists_monoidal_equivalence {PX : BrTensCat.Product X X' XX}
    {PY : BrTensCat.Product Y Y' YY} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
    {E E' : CentralAlg XX YY} (P : CentralAlg.Product C C' PX PY E)
    (P' : CentralAlg.Product C C' PX PY E') :
    ∃ (G : E.carrier ⥤ E'.carrier) (_ : G.Monoidal),
      G.IsEquivalence ∧ IsCocontinuousLinear k G ∧
      ∃ (θ : P.toProduct.functor ⋙ G ≅ P'.toProduct.functor)
        (e : (E.functor ⋙ Center.forget E.carrier) ⋙ G ≅ E'.functor ⋙ Center.forget E'.carrier),
        NatTrans.IsMonoidal θ.hom ∧ NatTrans.IsMonoidal e.hom ∧
        (∀ (p : X.carrier × Y.bop.carrier) (p' : X'.carrier × Y'.bop.carrier),
          G.map (P.centralIso p p').hom ≫
              e.hom.app (PX.functor.obj (p.1, p'.1), PY.functor.obj (p.2, p'.2)) =
            θ.hom.app ((C.functor.obj p).1, (C'.functor.obj p').1) ≫ (P'.centralIso p p').hom) ∧
        ∀ (p : XX.carrier × YY.bop.carrier) (q : E.carrier),
          e.hom.app p ▷ G.obj q ≫ ((E'.functor.obj p).2.β (G.obj q)).hom =
            μ G (E.functor.obj p).1 q ≫ G.map ((E.functor.obj p).2.β q).hom ≫
              δ G q (E.functor.obj p).1 ≫ G.obj q ◁ e.hom.app p := by
  obtain ⟨G, _, θ, hθ, hG⟩ := exists_tensorExtension P.toProduct P'.toProduct.functor
    P'.toProduct.isDeligneKellyProduct.isCocontinuousBilinear
  obtain ⟨e, he⟩ := exists_centralIso P P' hG θ
  exact ⟨G, _, isEquivalence_of_tensProduct P.toProduct P'.toProduct hG θ, hG, θ, e, hθ,
    isMonoidal_of_centralIso P P' hG θ hθ e he, he, halfBraiding_of_centralIso P P' hG θ hθ e he⟩

end PrTensor
