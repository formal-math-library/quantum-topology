/-
The representations of a product of two groups.
-/
import Canon.Lemmas.DeligneProduct.Subcategory
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.Deligne

/-!
# The representations of a product of two groups

Let `G` and `H` be finite groups whose orders are invertible in an algebraically closed field `k`.
The outer tensor product of representations exhibits the representations of `G × H` as the Deligne
product of those of `G` and of `H`, in the sense of `TensorCat.IsDeligneProduct` (Müger, *From
subfactors to categories and topology II*, 2.1).

* `Checks.ProductGroups.isDeligneProduct_outer`: the theorem.
-/

universe u

namespace Checks.ProductGroups

open CategoryTheory MonoidalCategory Limits TensorProduct TensorCat Semisimple

variable (k G H : Type u) [Field k] [Group G] [Group H]

/-- The outer tensor product of representations: `(g, h)` acts on `V ⊗ W` by `g ⊗ h`. -/
noncomputable def outer : FDRep k G × FDRep k H ⥤ FDRep k (G × H) :=
  (Action.res _ (MonoidHom.fst G H)).prod (Action.res _ (MonoidHom.snd G H)) ⋙
    tensor (FDRep k (G × H))

variable {k}

/-- The representations of `G` on which a homomorphism `N →* G` acts trivially. -/
def trivialOn {N G : Type u} [Group N] [Group G] (f : N →* G) : ObjectProperty (FDRep k G) :=
  fun V ↦ ∀ n, Action.ρ V (f n) = 𝟙 V.V

section TrivialOn

variable {N G : Type u} [Group N] [Group G] (f : N →* G)

instance : (trivialOn (k := k) f).IsStableUnderRetracts where
  of_retract {X Y} r hY n := by
    have h := r.i.comm (f n)
    rw [hY n, Category.comp_id] at h
    have hr : r.i.hom ≫ r.r.hom = 𝟙 X.V := congr(Action.Hom.hom $r.retract)
    rw [← Category.comp_id (Action.ρ X (f n)), ← hr, ← Category.assoc]
    exact congr($h ≫ r.r.hom)

variable {f}

/-- A tensor product of two trivial actions is trivial. -/
theorem trivialOn_tensor {X Y : FDRep k G} (hX : trivialOn f X) (hY : trivialOn f Y) :
    trivialOn f (X ⊗ Y) := fun n ↦ by
  rw [Action.tensor_ρ, hX n, hY n]
  exact id_tensorHom_id _ _

/-- The dual of a trivial action is trivial. -/
theorem trivialOn_rightDual {X : FDRep k G} (hX : trivialOn f X) : trivialOn f (Xᘁ) := fun n ↦ by
  rw [Action.rightDual_ρ, ← map_inv, hX, rightAdjointMate_id]
  rfl

end TrivialOn

variable [IsAlgClosed k] [Finite G] [Finite H] [NeZero (Nat.card G : k)]
  [NeZero (Nat.card H : k)]

instance : NeZero (Nat.card (G × H) : k) := ⟨by
  rw [Nat.card_prod, Nat.cast_mul]
  exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

/-- A simple representation of `G × H` on which both groups act trivially is the unit object. -/
theorem nonempty_iso_unit {Z : FDRep k (G × H)} [Simple Z] (hG : trivialOn (MonoidHom.inl G H) Z)
    (hH : trivialOn (MonoidHom.inr G H) Z) : Nonempty (𝟙_ (FDRep k (G × H)) ≅ Z) := by
  obtain ⟨x, hx⟩ : ∃ x : Z, x ≠ 0 := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (fdRep_finrank_pos Z (Simple.not_isZero Z))
  let f : 𝟙_ (FDRep k (G × H)) ⟶ Z :=
    { hom := fgModuleCatHomOfLinearMap (V := FGModuleCat.of k k) (LinearMap.toSpanSingleton k Z x)
      comm p := by
        have hp : Action.ρ Z p = 𝟙 Z.V := by
          have h : p = MonoidHom.inl G H p.1 * MonoidHom.inr G H p.2 := by simp
          rw [h, map_mul, hG, hH]
          exact Category.id_comp _
        rw [hp, Category.comp_id]
        exact Category.id_comp _ }
  have hf : f ≠ 0 := fun h ↦ hx (by
    have h1 : fdRepLin f (1 : k) = x := LinearMap.toSpanSingleton_apply_one k Z x
    rw [← h1, h]
    rfl)
  have := fdRep_isFusion k (G × H)
  have := simple_unit k (C := FDRep k (G × H))
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

variable {G H}

/-- The outer tensor product is an isomorphism on tensor products of morphism spaces. -/
theorem exists_homEquiv (V V' : FDRep k G) (W W' : FDRep k H) :
    ∃ e : ((V ⟶ V') ⊗[k] (W ⟶ W')) ≃ₗ[k]
        ((outer k G H).obj (V, W) ⟶ (outer k G H).obj (V', W')),
      ∀ (f : V ⟶ V') (g : W ⟶ W'), e (f ⊗ₜ[k] g) = (outer k G H).map (Prod.mkHom f g) := by
  have := fdRep_isFusion k (G × H)
  have hK (U : FDRep k G) : trivialOn (MonoidHom.inr G H)
      ((Action.res _ (MonoidHom.fst G H)).obj U) := fun _ ↦ map_one (Action.ρ U)
  have hL (U : FDRep k H) : trivialOn (MonoidHom.inl G H)
      ((Action.res _ (MonoidHom.snd G H)).obj U) := fun _ ↦ map_one (Action.ρ U)
  have := simple_unit k (C := FDRep k (G × H))
  have hbij := tensorHomLinear_bijective_of_objectProperty (k := k)
    (S := fun a : TensorCat.SimpleClass (FDRep k (G × H)) ↦ a.out) SimpleClass.homOrthogonal_out
    (fun a f ↦ IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (fun a ↦ id_nonzero a.out) (SimpleClass.nonempty_out_mk_iso (𝟙_ (FDRep k (G × H)))).some
    (nonempty_decomposition_out k) (trivialOn (MonoidHom.inr G H)) (trivialOn (MonoidHom.inl G H))
    (fun a hH hG ↦ SimpleClass.eq_of_nonempty_out_iso
      ⟨(nonempty_iso_unit G H hG hH).some.symm ≪≫ (SimpleClass.nonempty_out_mk_iso _).some.symm⟩)
    ((Action.res _ (MonoidHom.fst G H)).obj V) ((Action.res _ (MonoidHom.fst G H)).obj V')
    ((Action.res _ (MonoidHom.snd G H)).obj W) ((Action.res _ (MonoidHom.snd G H)).obj W')
    _ _ (trivialOn_tensor (trivialOn_rightDual (hK V')) (hK V))
    (trivialOn_tensor (hL W') (trivialOn_rightDual (hL W)))
  let R₁ := Action.res (FGModuleCat k) (MonoidHom.fst G H)
  let R₂ := Action.res (FGModuleCat k) (MonoidHom.snd G H)
  have : R₁.Full := Action.full_res _ _ Prod.fst_surjective
  have : R₂.Full := Action.full_res _ _ Prod.snd_surjective
  let e₁ := LinearEquiv.ofBijective (R₁.mapLinearMap k (X := V) (Y := V'))
    ⟨R₁.map_injective, R₁.map_surjective⟩
  let e₂ := LinearEquiv.ofBijective (R₂.mapLinearMap k (X := W) (Y := W'))
    ⟨R₂.map_injective, R₂.map_surjective⟩
  exact ⟨(TensorProduct.congr e₁ e₂).trans (LinearEquiv.ofBijective _ hbij), fun f g ↦ rfl⟩

/-- The linear map `k[G] ⊗ k[H] → Z` that sends `g ⊗ h` to `(g, h) • x`. -/
noncomputable def orbitLin (Z : FDRep k (G × H)) (x : Z) :
    MonoidAlgebra k G ⊗[k] MonoidAlgebra k H →ₗ[k] Z :=
  TensorProduct.lift (Finsupp.lift _ k G (fun g ↦ Finsupp.lift Z k H (fun h ↦ Z.ρ (g, h) x) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

omit [IsAlgClosed k] [Finite G] [Finite H] [NeZero (Nat.card G : k)] [NeZero (Nat.card H : k)] in
/-- On a pair of group elements the map `orbitLin` is the action of the pair on the vector `x`. -/
theorem orbitLin_single (Z : FDRep k (G × H)) (x : Z) (g : G) (h : H) :
    orbitLin Z x (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single h 1) = Z.ρ (g, h) x := by
  simp [orbitLin]

omit [IsAlgClosed k] [Finite G] [Finite H] [NeZero (Nat.card G : k)] [NeZero (Nat.card H : k)] in
/-- The map `orbitLin` commutes with the actions of `G × H`. -/
theorem orbitLin_map (Z : FDRep k (G × H)) (x : Z) (p : G × H) :
    orbitLin Z x ∘ₗ TensorProduct.map (Representation.leftRegular k G p.1)
      (Representation.leftRegular k H p.2) = Z.ρ p ∘ₗ orbitLin Z x := by
  refine TensorProduct.ext (MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring
    (MonoidAlgebra.lhom_ext' fun h ↦ LinearMap.ext_ring ?_))
  have h1 : Z.ρ (p.1 * g, p.2 * h) x = Z.ρ p (Z.ρ (g, h) x) := congr($(map_mul Z.ρ p (g, h)) x)
  simpa [orbitLin_single] using h1

/-- The morphism from the outer tensor product of the regular representations to a representation
`Z` of `G × H` that sends `g ⊗ h` to `(g, h) • x`. -/
noncomputable def orbitHom (Z : FDRep k (G × H)) (x : Z) :
    (outer k G H).obj (FDRep.of (Representation.leftRegular k G),
      FDRep.of (Representation.leftRegular k H)) ⟶ Z where
  hom := fgModuleCatHomOfLinearMap
    (V := FGModuleCat.of k (MonoidAlgebra k G ⊗[k] MonoidAlgebra k H)) (orbitLin Z x)
  comm p := by
    ext t : 2
    exact congr($(orbitLin_map Z x p) t)

/-- The outer tensor product of simple representations is simple. -/
theorem simple_outer (V : FDRep k G) (W : FDRep k H) [Simple V] [Simple W] :
    Simple ((outer k G H).obj (V, W)) := by
  have := fdRep_isFusion k (G × H)
  obtain ⟨e, -⟩ := exists_homEquiv V V W W
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [← e.finrank_eq, Module.finrank_tensorProduct, FDRep.finrank_hom_simple_simple,
    FDRep.finrank_hom_simple_simple, if_pos ⟨Iso.refl V⟩, if_pos ⟨Iso.refl W⟩]

/-- Every simple representation of `G × H` is an outer tensor product. -/
theorem exists_iso_outer (Z : FDRep k (G × H)) [Simple Z] :
    ∃ V W, Nonempty ((outer k G H).obj (V, W) ≅ Z) := by
  have := fdRep_isFusion k G
  have := fdRep_isFusion k H
  obtain ⟨x, hx⟩ : ∃ x : Z, x ≠ 0 := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
    (fdRep_finrank_pos Z (Simple.not_isZero Z))
  have hne : orbitHom Z x ≠ 0 := fun h ↦ hx (by
    have h1 := orbitLin_single Z x 1 1
    rw [show orbitLin Z x = 0 from congrArg fdRepLin h] at h1
    exact (h1.trans congr($(map_one Z.ρ) x)).symm)
  obtain ⟨P⟩ := nonempty_decomposition_out k (FDRep.of (Representation.leftRegular k G))
  obtain ⟨Q⟩ := nonempty_decomposition_out k (FDRep.of (Representation.leftRegular k H))
  obtain ⟨i, j, hij⟩ : ∃ i j,
      (outer k G H).map (Prod.mkHom (P.ι i) (Q.ι j)) ≫ orbitHom Z x ≠ 0 := by
    by_contra! h
    obtain ⟨e, he⟩ := exists_homEquiv (FDRep.of (Representation.leftRegular k G))
      (FDRep.of (Representation.leftRegular k G)) (FDRep.of (Representation.leftRegular k H))
      (FDRep.of (Representation.leftRegular k H))
    have h1 := he (𝟙 _) (𝟙 _)
    nth_rw 1 [← P.total, ← Q.total] at h1
    rw [TensorProduct.sum_tmul, map_sum] at h1
    simp_rw [TensorProduct.tmul_sum, map_sum, he] at h1
    refine hne ?_
    rw [← Category.id_comp (orbitHom Z x)]
    refine (congrArg (· ≫ orbitHom Z x) (h1.trans ((outer k G H).map_id _))).symm.trans ?_
    simp only [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    refine (congrArg (· ≫ orbitHom Z x) ((outer k G H).map_comp
      (Prod.mkHom (P.π i) (Q.π j)) (Prod.mkHom (P.ι i) (Q.ι j)))).trans ?_
    rw [Category.assoc, h, comp_zero]
  have := simple_outer (P.idx i).out (Q.idx j).out
  have := isIso_of_hom_simple hij
  exact ⟨_, _, ⟨asIso ((outer k G H).map (Prod.mkHom (P.ι i) (Q.ι j)) ≫ orbitHom Z x)⟩⟩

variable (k G H) in
/-- The outer tensor product exhibits the representations of `G × H` as the Deligne product of the
representations of `G` and of `H`. -/
theorem isDeligneProduct_outer : IsDeligneProduct k (outer k G H) := by
  have := fdRep_isFusion k (G × H)
  refine ⟨IsLocallyFinite.hasFiniteBiproducts k _, exists_homEquiv, fun Z ↦ ?_⟩
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  choose V W e using fun a : TensorCat.SimpleClass (FDRep k (G × H)) ↦ exists_iso_outer a.out
  obtain ⟨b, hZ, hb⟩ :=
    (D.mapIso (X' := (outer k G H).obj) (fun a ↦ (V a, W a)) fun a ↦ (e a).some.symm).exists_bicone
  exact ⟨_, _, _, b, hb, ⟨eqToIso hZ⟩⟩

end Checks.ProductGroups
