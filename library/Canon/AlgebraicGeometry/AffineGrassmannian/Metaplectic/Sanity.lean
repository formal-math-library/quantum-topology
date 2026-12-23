import Canon.AlgebraicGeometry.AffineGrassmannian.Metaplectic
import Canon.Lemmas.ComplementaryLemmas.Metaplectic.ProjectiveLine
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe w u

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped TensorProduct

namespace AlgebraicGeometry

open ComplementaryLemmas.BeilinsonDrinfeld

/-- (14.1) fails for the weight `1` of `𝔾_m` with multiplicity one: `1 ⊗ 1 ∉ 2 (ℤ ⊗ ℤ)`.
Catalogue: nt-con-metaplectic-datum-from-a-representation-via-determinant-of-c. -/
theorem not_isEvenWeights_single_one :
    ¬ BeilinsonDrinfeld.IsEvenWeights (Finsupp.single (1 : ℤ) (1 : ℤ)) := by
  rintro ⟨t, ht⟩
  rw [Finsupp.sum_single_index (by simp only [zero_smul]), one_smul] at ht
  have h := congrArg (TensorProduct.lid ℤ ℤ) ht
  rw [map_nsmul, TensorProduct.lid_tmul, one_smul, nsmul_eq_mul] at h
  push_cast at h
  omega

/-- (14.1) holds for the weight `1` with multiplicity two: `2 (1 ⊗ 1) ∈ 2 (ℤ ⊗ ℤ)`.
Catalogue: nt-con-metaplectic-datum-from-a-representation-via-determinant-of-c. -/
theorem isEvenWeights_single_one_two :
    BeilinsonDrinfeld.IsEvenWeights (Finsupp.single (1 : ℤ) (2 : ℤ)) :=
  ⟨1 ⊗ₜ 1, by rw [Finsupp.sum_single_index (by simp only [zero_smul]), two_smul, two_smul]⟩

namespace BeilinsonDrinfeld

section Factorization

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H] {C : Type u}

section Empty

/-- If `f ≫ t = s ≫ (𝟙 ⊗ u)` and `f₁ ≫ t' = s ≫ (u' ⊗ 𝟙)` for an epimorphism `s`, and the splittings
`t`, `v` and `t'`, `v'` are associative, then `𝟙 ⊗ u ≫ v = (u' ≫ v' ⊗ 𝟙) ≫ α`. -/
theorem _root_.ComplementaryLemmas.BeilinsonDrinfeld.whisker_eq_of_epi {D : Type*} [Category D]
    [MonoidalCategory D] {A E P Q Q' U W : D} {s : P ⟶ A ⊗ E} [Epi s] {f : P ⟶ Q} {f₁ : P ⟶ Q'}
    {f₂ : Q' ⟶ Q} {t : Q ⟶ A ⊗ W} {t' : Q' ⟶ U ⊗ E} {u : E ⟶ W} {v : W ⟶ E ⊗ E} {u' : A ⟶ U}
    {v' : U ⟶ A ⊗ E} (h : f ≫ t = s ≫ (𝟙 A ⊗ₘ u)) (hf : f = f₁ ≫ f₂)
    (ha : f₂ ≫ t ≫ (𝟙 A ⊗ₘ v) = t' ≫ (v' ⊗ₘ 𝟙 E) ≫ (α_ A E E).hom)
    (h' : f₁ ≫ t' = s ≫ (u' ⊗ₘ 𝟙 E)) :
    𝟙 A ⊗ₘ (u ≫ v) = ((u' ≫ v') ⊗ₘ 𝟙 E) ≫ (α_ A E E).hom := by
  rw [← cancel_epi s]
  calc s ≫ (𝟙 A ⊗ₘ (u ≫ v)) = f ≫ t ≫ (𝟙 A ⊗ₘ v) := by
        rw [reassoc_of% h, tensorHom_comp_tensorHom, Category.id_comp]
    _ = s ≫ ((u' ≫ v') ⊗ₘ 𝟙 E) ≫ (α_ A E E).hom := by
        rw [hf, Category.assoc, ha, reassoc_of% h', tensorHom_comp_tensorHom_assoc,
          Category.id_comp]

/-- If `E ≅ 𝟙` and `𝟙 ⊗ φ = (ψ ⊗ 𝟙) ≫ α` for `φ : E → E ⊗ E` and `ψ : A → A ⊗ E`, then `ψ` is the
tensor product with the section of `E` that `φ` gives. -/
theorem _root_.ComplementaryLemmas.BeilinsonDrinfeld.eq_of_whisker_eq {D : Type*} [Category D]
    [MonoidalCategory D] {A E : D} (i : E ≅ 𝟙_ D) {φ : E ⟶ E ⊗ E} {ψ : A ⟶ A ⊗ E}
    (h : 𝟙 A ⊗ₘ φ = (ψ ⊗ₘ 𝟙 E) ≫ (α_ A E E).hom) :
    ψ = (ρ_ A).inv ≫ (𝟙 A ⊗ₘ (i.inv ≫ φ ≫ (i.hom ⊗ₘ 𝟙 E) ≫ (λ_ E).hom)) := by
  rw [id_tensorHom, tensorHom_id] at h
  simp only [id_tensorHom, tensorHom_id, whiskerLeft_comp]
  rw [h, Category.assoc, ← associator_naturality_middle_assoc, triangle, whisker_exchange_assoc,
    whisker_exchange_assoc, whisker_exchange, ← rightUnitor_inv_naturality_assoc,
    ← rightUnitor_inv_naturality_assoc, ← rightUnitor_inv_naturality_assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The composite of `f₁ ≫ f₂` with `t`, when `f₂ ≫ t = t' ≫ g` and `s = f₁ ≫ t'`. -/
theorem _root_.ComplementaryLemmas.BeilinsonDrinfeld.comp_eq_of_eq {D : Type*} [Category D]
    {P P' Q R S : D} {f : P ⟶ Q} {f₁ : P ⟶ P'} {f₂ : P' ⟶ Q} {t : Q ⟶ R} {t' : P' ⟶ S} {g : S ⟶ R}
    {s : P ⟶ S} (hf : f = f₁ ≫ f₂) (h : f₂ ≫ t = t' ≫ g) (hs : s = f₁ ≫ t') : f ≫ t = s ≫ g := by
  rw [hf, Category.assoc, h, hs, Category.assoc]

variable {k H}
 {I : Type u} [Finite I]

end Empty

section Hecke

variable {A : Type u} [CommRing A] [Algebra k A] (e : C → A →ₐ[k] LaurentSeries k) {I : Type u}
  (x : I → C)

/-- Every bundle has its trivial modification, at any legs and for any partition of them.
Catalogue: nt-def-metaplectic-datum-a-b. -/
theorem _root_.ComplementaryLemmas.BeilinsonDrinfeld.HeckeStacks.exists_trivial {n : ℕ} (p : I → Fin n)
    (L : BunStack k H e) :
    ∃ h : HeckeStacks k H e x p, ∀ j, (HeckeStacks.bun k H e x p j).obj h = L := by
  let c : ActionCategory (outerLoops k H e) (Fin (n + 1) → C → AffineGrassmannian k H k) :=
    (fun _ => L.obj.back : Fin (n + 1) → C → AffineGrassmannian k H k)
  exact ⟨⟨c, fun _ => L.property, fun _ _ _ => rfl⟩, fun _ => rfl⟩

/-- Two chains of bundles are isomorphic if and only if one element of `G(A)` carries all terms of
one to those of the other, at all points at once.
Catalogue: nt-def-metaplectic-datum-a-b. -/
theorem _root_.ComplementaryLemmas.BeilinsonDrinfeld.HeckeStacks.nonempty_iso_iff {n : ℕ} (p : I → Fin n)
    (h h' : HeckeStacks k H e x p) : Nonempty (h ≅ h') ↔
      ∃ g : Points k H A, ∀ j c, pointsMap k H (e c) g • h.obj.back j c = h'.obj.back j c := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨⟨_, g, rfl⟩, hf⟩ := f.hom.hom
    exact ⟨g, fun j c => congrFun (congrFun hf j) c⟩
  · rintro ⟨g, hg⟩
    exact ⟨(ObjectProperty.ι _).preimageIso ((Groupoid.isoEquivHom _ _).symm
      ⟨⟨_, g, rfl⟩, funext fun j => funext fun c => hg j c⟩)⟩

/-- Two bundles are the ends of a point of the Hecke stack at the legs `x` if and only if they agree
outside the points of `x`.
Catalogue: nt-def-metaplectic-datum-a-b. -/
theorem _root_.ComplementaryLemmas.BeilinsonDrinfeld.HeckeStacks.exists_iff (L L' : BunStack k H e) :
    (∃ h : HeckeStacks k H e x (fun _ => (0 : Fin 1)), (HeckeStacks.bun k H e x _ 0).obj h = L ∧
      (HeckeStacks.bun k H e x _ 1).obj h = L') ↔
    Set.EqOn L.obj.back L'.obj.back (Set.range x)ᶜ := by
  refine ⟨?_, fun h => ⟨HeckeStacks.ofStep k H e x L L' h, rfl, rfl⟩⟩
  rintro ⟨h, rfl, rfl⟩
  exact fun c hc => h.property.2 0 fun ⟨i, _, hi⟩ => hc ⟨i, hi⟩

variable {e} [Finite I]

end Hecke

end Factorization

end BeilinsonDrinfeld

end AlgebraicGeometry

namespace CategoryTheory.ShriekSheafFormalism

variable {𝒞 : Type*} [Category 𝒞] (F : ShriekSheafFormalism.{w} 𝒞) {Cht Grt : 𝒞} (ℓ : Cht ⟶ Grt)
  (S : F.D Grt)

/-- Descent along the trivial action (`q = act = pr = 𝟙`) forces the equivariant structure to be
the identity.
Catalogue: nt-con-equivariant-descended-metaplectic-satake-sheaf-f-n-i-w-e. -/
theorem DescendedSheaf.eps_eq_id_of_trivial
    {ε : (F.pull (𝟙 Cht)).obj ((F.pull ℓ).obj S) ≅ (F.pull (𝟙 Cht)).obj ((F.pull ℓ).obj S)}
    (D : F.DescendedSheaf (𝟙 Cht) (𝟙 Cht) (𝟙 Cht) rfl ℓ S ε) : ε.hom = 𝟙 _ := by
  have h := D.compat
  simp only [eqToHom_refl, Category.id_comp, Iso.inv_hom_id_app_assoc] at h
  exact (cancel_epi _).mp (h.trans (Category.comp_id _).symm)

/-- Along the trivial action with `ε = 𝟙` the descent of `ℓ^*S` exists (`F = ℓ^*S`).
Catalogue: nt-con-equivariant-descended-metaplectic-satake-sheaf-f-n-i-w-e. -/
theorem DescendedSheaf.nonempty_of_trivial :
    Nonempty (F.DescendedSheaf (𝟙 Cht) (𝟙 Cht) (𝟙 Cht) rfl ℓ S (Iso.refl _)) :=
  ⟨⟨_, (F.pullId Cht).app _, by
    simp only [Iso.app_hom, Iso.refl_hom, Category.comp_id, Functor.comp_obj, eqToHom_refl,
      Category.id_comp, Iso.inv_hom_id_app_assoc]⟩⟩

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.BeilinsonDrinfeld

open ComplementaryLemmas.BeilinsonDrinfeld

section Scalar

variable {k : Type} [CommRing k] {𝒳 : Type*} [Category 𝒳]

/-- A natural isomorphism preserves the scalar by which an endomorphism acts. -/
theorem map_eq_smul_of_iso {L L' : 𝒳 ⥤ ModuleCat.{0} k} (α : L ≅ L') {c : 𝒳} (f : c ⟶ c)
    {r : k} (h : L.map f = r • 𝟙 _) : L'.map f = r • 𝟙 _ := by
  have := α.inv.naturality f
  rw [← cancel_mono (α.inv.app c), this, h, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- Conjugate endomorphisms act by the same scalar. -/
theorem map_eq_smul_of_conj (L : 𝒳 ⥤ ModuleCat.{0} k) {c d : 𝒳} (φ : c ≅ d)
    (f : c ⟶ c) (f' : d ⟶ d) (hf : φ.hom ≫ f' = f ≫ φ.hom) {r : k} (h : L.map f = r • 𝟙 _) :
    L.map f' = r • 𝟙 _ := by
  have h2 := congrArg L.map hf
  rw [L.map_comp, L.map_comp, h, Linear.smul_comp, Category.id_comp] at h2
  rw [← cancel_epi (L.map φ.hom), h2, Linear.comp_smul, Category.comp_id]

/-- Scalar endomorphisms multiply under the tensor product: `r • 𝟙 ⊗ s • 𝟙 = (r s) • 𝟙`. -/
theorem smul_id_tensor_smul_id (A B : ModuleCat.{0} k) (r s : k) :
    (r • 𝟙 A) ⊗ₘ (s • 𝟙 B) = (r * s) • 𝟙 (A ⊗ B) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.comp_id,
    smul_smul, mul_comm]

/-- On the unit `k`, over a nontrivial ring, `r • 𝟙 = s • 𝟙` only for `r = s`. -/
theorem smul_id_eq_iff [Nontrivial k] (r s : k) :
    r • 𝟙 (𝟙_ (ModuleCat.{0} k)) = s • 𝟙 (𝟙_ (ModuleCat.{0} k)) ↔ r = s := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg (fun f => f.hom (1 : k)) h
  simpa only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq, smul_eq_mul, mul_one] using this

/-- A scalar endomorphism tensored with the identity: `r • 𝟙 ⊗ 𝟙 = r • 𝟙`. -/
theorem smul_id_tensor_id (A B : ModuleCat.{0} k) (r : k) :
    (r • 𝟙 A) ⊗ₘ 𝟙 B = r • 𝟙 (A ⊗ B) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, id_whiskerRight,
    whiskerLeft_id, Category.comp_id]

/-- `T^m` is group-like in `ℚ[T, T⁻¹]`: `(f * g)(T^m) = f(T^m) g(T^m)`. -/
theorem gm_convMul_T {R : Type} [CommRing R] [Algebra ℚ R]
    (f g : WithConv (LaurentPolynomial ℚ →ₐ[ℚ] R)) (m : ℤ) :
    (f * g).ofConv (LaurentPolynomial.T m) =
      f.ofConv (LaurentPolynomial.T m) * g.ofConv (LaurentPolynomial.T m) := by
  have h : Coalgebra.comul (R := ℚ) (LaurentPolynomial.T m : LaurentPolynomial ℚ) =
      LaurentPolynomial.T m ⊗ₜ[ℚ] LaurentPolynomial.T m := LaurentPolynomial.comul_T m
  rw [AlgHom.convMul_apply, h, Algebra.TensorProduct.lift_tmul]

/-- Algebra maps out of `ℚ[T, T⁻¹]` agree if they agree on every `T^m`. -/
theorem gm_algHom_ext {R : Type} [CommRing R] [Algebra ℚ R] {φ ψ : LaurentPolynomial ℚ →ₐ[ℚ] R}
    (h : ∀ m : ℤ, φ (LaurentPolynomial.T m) = ψ (LaurentPolynomial.T m)) : φ = ψ :=
  AddMonoidAlgebra.algHom_ext h (AlgHom.ext fun r => by
    simp only [AlgHom.comp_apply]
    rw [show (AddMonoidAlgebra.singleZeroAlgHom r : LaurentPolynomial ℚ) =
      algebraMap ℚ (LaurentPolynomial ℚ) r from rfl, AlgHom.commutes, AlgHom.commutes])

/-- The loop group of `𝔾_m` is commutative. -/
theorem gm_loop_comm (a b : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) : a * b = b * a :=
  Units.ext (WithConv.ofConv_injective (gm_algHom_ext fun m => by
    rw [Units.val_mul, Units.val_mul, gm_convMul_T, gm_convMul_T, mul_comm]))

end Scalar

variable {k H : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]

section DualGroup

variable {C : Type u}

section

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

 {N : ℕ} {E : Type u} [Field E]
  {Ghat0 Gal : Type u} [Group Ghat0] [Group Gal] {F : ShriekSheafFormalism.{w} Cat.{u, u + 1}}

/-- At one leg, tensor products of admissible representations are admissible: they are the
restriction of external products along the diagonal.
Catalogue: nt-def-metaplectic-langlands-dual-group. -/
theorem _root_.ComplementaryLemmas.BeilinsonDrinfeld.admissible_tensor {Γ : Type u} [Group Γ]
    (R : AdmissibleReps E Γ)
    (V W : FDRep E (PUnit.{u + 1} → Γ)) (hV : R.admissible PUnit V) (hW : R.admissible PUnit W) :
    R.admissible PUnit (V ⊗ W) :=
  R.admissible_res (fun _ : PUnit.{u + 1} ⊕ PUnit.{u + 1} => PUnit.unit) _
    (R.admissible_box V W hV hW)

end

/-- The identity shift on any category. -/
def idShift (D : Type*) [Category D] : ShiftMkCore D ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      Functor.id_map, Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id]

variable (E : Type u) [Field E]

/-- Sheaves in the constant formalism: `E`-modules, whatever the space. -/
abbrev ConstSh : Type (u + 1) := Discrete (ULift.{u + 1} PUnit.{u + 1}) ⥤ ModuleCat.{u} E

/-- The constant sheaf formalism on `Cat`: `D(𝒳) = E`-modules, `f^* = f_! = 𝟭`, identity shift
(degenerate: it does not see the space).
Catalogue: nt-def-metaplectic-langlands-dual-group. -/
def constFormalism : ShriekSheafFormalism.{u + 1} Cat.{u, u + 1} where
  D _ := ConstSh E
  hasShift _ := hasShiftMk _ _ (idShift _)
  pull _ := 𝟭 _
  pushShriek _ := 𝟭 _
  pullId _ := Iso.refl _
  pullComp _ _ := (Functor.leftUnitor _).symm
  pushShriekId _ := Iso.refl _

/-- The point of the index category of `ConstSh`. -/
abbrev pt : Discrete (ULift.{u + 1} PUnit.{u + 1}) := ⟨⟨PUnit.unit⟩⟩

/-- `W ↦` its underlying `E`-module, a constant sheaf. -/
def constSatake (G : Type u) [Monoid G] : FDRep E G ⥤ ConstSh E :=
  Action.forget _ _ ⋙ forget₂ (FGModuleCat E) (ModuleCat E) ⋙ Functor.const _

/-- `constSatake` is faithful: it only forgets the action. -/
instance (G : Type u) [Monoid G] : (constSatake E G).Faithful := by
  unfold constSatake; infer_instance

/-- Over a trivial group `constSatake` is full: every linear map is equivariant. -/
theorem constSatake_full (G : Type u) [Monoid G] [Subsingleton G] : (constSatake E G).Full :=
  ⟨fun {W W'} α => ⟨⟨InducedCategory.homMk (α.app pt), fun g => by
      rw [Subsingleton.elim g 1, map_one, map_one]; rfl⟩,
    NatTrans.ext (funext fun ⟨⟨⟨⟩⟩⟩ => rfl)⟩⟩

/-- Every representation is admissible. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.allReps (Γ : Type u) [Group Γ] : AdmissibleReps E Γ where
  admissible _ _ := ⊤
  admissible_trivial _ _ := trivial
  admissible_res _ _ _ := trivial
  admissible_iff _ _ _ _ := ⟨fun _ _ => trivial, fun _ => trivial⟩
  admissible_box _ _ _ _ := trivial
  admissible_dual _ _ := trivial

end DualGroup

end AlgebraicGeometry.BeilinsonDrinfeld

namespace CategoryTheory.ShriekSheafFormalism

open Limits

/-- Sheaves of `ℚ`-vector spaces on the discrete space `X` (families `(M_x)_x`). -/
abbrev DiscSh (X : Type) : Type 1 := Discrete (ULift.{1} X) ⥤ ModuleCat.{0} ℚ

/-- The map of index categories induced by `f : X → Y`. -/
def discIdx {X Y : Type} (f : X → Y) : Discrete (ULift.{1} X) ⥤ Discrete (ULift.{1} Y) :=
  Discrete.functor fun x => ⟨⟨f x.down⟩⟩

/-- `(f_!M)_y = ⊕_{f x = y} M_x`. -/
def discPush {X Y : Type} (f : X → Y) : DiscSh X ⥤ DiscSh Y where
  obj M := Discrete.functor fun y => ∐ fun x : {x : X // f x = y.down} => M.obj ⟨⟨x.1⟩⟩
  map α := Discrete.natTrans fun y => Limits.Sigma.map fun x => α.app ⟨⟨x.1⟩⟩
  map_id M := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by
      simp only [Discrete.functor_obj_eq_as, NatTrans.id_app, Sigma.map_id, Discrete.natTrans_app,
        Category.comp_id]
  map_comp α β := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by
      simp only [Discrete.functor_obj_eq_as, NatTrans.comp_app, Discrete.natTrans_app, Sigma.ι_map,
        Category.assoc, Sigma.ι_map_assoc]

/-- The identity shift (only the heart is modelled). -/
def discShift (X : Type) : ShiftMkCore (DiscSh X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      Functor.id_map, Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id]

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def discPushIdIso {X : Type} (M : DiscSh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ≅ M.obj ⟨⟨y⟩⟩ where
  hom := Limits.Sigma.desc fun x => M.map (Discrete.eqToHom (ULift.ext _ _ x.2))
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    rw [Sigma.ι_desc_assoc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [Sigma.ι_desc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id]

/-- The inverse of `discPushIdIso` is natural in the sheaf. -/
theorem discPushIdIso_inv_naturality {X : Type} {M N : DiscSh X} (α : M ⟶ N) (y : X) :
    α.app ⟨⟨y⟩⟩ ≫ (discPushIdIso N y).inv =
      (discPushIdIso M y).inv ≫ ((discPush fun x : X => x).map α).app ⟨⟨y⟩⟩ := by
  simp only [discPushIdIso, discPush, Discrete.natTrans_app]
  exact (Sigma.ι_map (fun x : {x : X // x = y} => α.app ⟨⟨x.1⟩⟩) ⟨y, rfl⟩).symm

/-- `r • 𝟙 : M ≅ M` for `r² = 1`. -/
def smulIso (M : ModuleCat.{0} ℚ) (r : ℚ) (hr : r * r = 1) : M ≅ M where
  hom := r • 𝟙 M
  inv := r • 𝟙 M
  hom_inv_id := by rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, hr,
    one_smul]
  inv_hom_id := by rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, hr,
    one_smul]

/-- The sign character `ZMod 2 → {±1}`. -/
def sgn2 (a : ZMod 2) : ℚ := if a = 0 then 1 else -1

/-- The sign squares to `1`. -/
theorem sgn2_mul_self (a : ZMod 2) : sgn2 a * sgn2 a = 1 := by
  unfold sgn2; split_ifs <;> norm_num

/-- The sign is a character: `sgn(a + b) = sgn(a) sgn(b)`. -/
theorem sgn2_add (a b : ZMod 2) : sgn2 (a + b) = sgn2 a * sgn2 b := by
  fin_cases a <;> fin_cases b <;> simp only [sgn2, Nat.reduceAdd, Fin.zero_eta,
    Fin.isValue, Fin.mk_one, mul_ite, mul_one, mul_neg] <;> decide

/-- The sheaf formalism of sheaves of `ℚ`-vector spaces on discrete spaces: `f^*M = M ∘ f`,
`(f_!M)_y = ⊕_{f x = y} M_x`. -/
def discFormalism : ShriekSheafFormalism.{1} (Type) where
  D X := DiscSh X
  hasShift X := hasShiftMk _ _ (discShift X)
  pull f := (Functor.whiskeringLeft _ _ _).obj (discIdx fun x => f x)
  pushShriek f := discPush fun x => f x
  pullId X := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pullComp f g := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pushShriekId X := (NatIso.ofComponents
    (fun M => Discrete.natIso fun y => (discPushIdIso M y.as.down).symm)
    (fun α => by
      ext y : 2
      exact discPushIdIso_inv_naturality α y.as.down)).symm

/-- The constant sheaf `ℚ` on `Z`, extended by zero. -/
def discSky {X : Type} (Z : Set X) : discFormalism.D X :=
  (Discrete.functor fun x => ModuleCat.of ℚ (PLift (x.down ∈ Z) → ℚ) : DiscSh X)

/-- `Cht = ℤ/2 × {0, 1, 2}` with `Ξ = ℤ/2` acting freely on the first factor. -/
abbrev SignCht : Type := ZMod 2 × Fin 3

/-- The quotient `q : Cht → Cht/Ξ = {0, 1, 2}`. -/
def signQ : SignCht ⟶ Fin 3 := TypeCat.ofHom _root_.Prod.snd

/-- The action `Ξ × Cht → Cht`, `(ξ, (a, b)) ↦ (ξ + a, b)`. -/
def signAct : (ZMod 2 × SignCht : Type) ⟶ SignCht := TypeCat.ofHom fun a => (a.1 + a.2.1, a.2.2)

/-- The projection `Ξ × Cht → Cht`. -/
def signPr : (ZMod 2 × SignCht : Type) ⟶ SignCht := TypeCat.ofHom _root_.Prod.snd

/-- `S` on `Cht`: the constant `ℚ` on the orbit `{(0, 0), (1, 0)}`. -/
abbrev signS : discFormalism.D SignCht := discSky (_root_.Prod.snd ⁻¹' {(0 : Fin 3)})

/-- The `Ξ`-equivariant structure on `S = ℓ^*S` (`ℓ = 𝟙`) twisted by the sign: `ε` is `(-1)^ξ`
at `(ξ, c)`, not the identity. -/
def signEps : (discFormalism.pull signAct).obj ((discFormalism.pull (𝟙 SignCht)).obj signS) ≅
    (discFormalism.pull signPr).obj ((discFormalism.pull (𝟙 SignCht)).obj signS) :=
  Discrete.natIso fun a => smulIso _ (sgn2 a.as.down.1) (sgn2_mul_self _)

/-- Descent of the sign-twisted `ℓ^*S` (`ℓ = 𝟙 ≠ q`) along `q : ℤ/2 × {0,1,2} → {0,1,2}`: `F` is
the skyscraper `ℚ` at `0`, and `q^*F ≅ S` is `(-1)^a` at `(a, b)` (not the identity), which
intertwines the canonical structure of `q^*F` with `ε = (-1)^ξ`.
Catalogue: nt-con-equivariant-descended-metaplectic-satake-sheaf-f-n-i-w-e. -/
def signDescent : discFormalism.DescendedSheaf signQ signAct signPr rfl (𝟙 SignCht) signS
    signEps where
  obj := discSky {(0 : Fin 3)}
  iso := Discrete.natIso fun c => smulIso _ (sgn2 c.as.down.1) (sgn2_mul_self _)
  compat := by
    refine NatTrans.ext (funext fun ⟨⟨ξ, a, b⟩⟩ => ?_)
    change (sgn2 (ξ + a) • 𝟙 _) ≫ (sgn2 ξ • 𝟙 _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (sgn2 a • 𝟙 _)
    simp only [Category.id_comp]
    erw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [sgn2_add, mul_comm (sgn2 ξ), mul_assoc, sgn2_mul_self, mul_one]
    rfl

end CategoryTheory.ShriekSheafFormalism

namespace ComplementaryLemmas.Metaplectic

open AlgebraicGeometry BeilinsonDrinfeld ComplementaryLemmas.BeilinsonDrinfeld LaurentPolynomial

variable (k : Type u) [Field k]

/-- The `N`-th power map of the multiplicative group, on functions. -/
def power (N : ℕ) : k[T;T⁻¹] →ₐc[k] k[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom ℤ (N : ℤ))

/-- `T^n ↦ T^{nN}`. -/
theorem power_T (N : ℕ) (n : ℤ) : power k N (T n) = T (n * N) :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

variable {N : ℕ} (hN : N ≠ 0)

include hN

/-- The `N`-th power map is onto the centre, the whole group `𝔾_m`. -/
theorem isCenter_power : IsCenterPair.center k (RingHom.ker (power k N)) := by
  have h : Function.Injective (power k N) := AddMonoidAlgebra.mapDomain_injective fun a b h => by
    have h' : a * (N : ℤ) = b * N := by simpa using h
    exact mul_right_cancel₀ (by exact_mod_cast hN) h'
  have h' {x : k[T;T⁻¹]} (hx : x ∈ RingHom.ker (power k N)) : x = 0 :=
    h (hx.trans (map_zero _).symm)
  exact ⟨{
    counit_eq_zero := fun x hx => by rw [h' hx, map_zero]
    map_mkQ_comul_eq_zero := fun x hx => by rw [h' hx, map_zero, map_zero]
    antipode_mem := fun x hx => by rw [h' hx, map_zero]; exact zero_mem _ },
    fun R _ _ g => ⟨fun _ _ _ _ _ _ => mul_comm _ _, fun _ a ha => by rw [h' ha, map_zero]⟩⟩

/-- The `N`-th power map is finite. -/
theorem finite_power : RingHom.Finite (power k N : k[T;T⁻¹] →+* k[T;T⁻¹]) := by
  have hT (n : ℤ) : (power k N : k[T;T⁻¹] →+* k[T;T⁻¹]).IsIntegralElem (T n) := by
    let := (power k N : k[T;T⁻¹] →+* k[T;T⁻¹]).toAlgebra
    refine _root_.IsIntegral.of_pow (R := k[T;T⁻¹]) (Nat.pos_of_ne_zero hN) ?_
    rw [T_pow, mul_comm, ← power_T]
    exact isIntegral_algebraMap
  refine RingHom.IsIntegral.to_finite (fun p => ?_) ?_
  · induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact hp.add _ hq
    | C_mul_T n a =>
      refine RingHom.IsIntegralElem.mul _ ?_ (hT n)
      exact (AlgHomClass.commutes (power k N) a) ▸ RingHom.isIntegralElem_map _
  · refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k k[T;T⁻¹]) ?_
    rw [show (power k N : k[T;T⁻¹] →+* k[T;T⁻¹]).comp (algebraMap k _) = algebraMap k _ from
      RingHom.ext (AlgHomClass.commutes (power k N))]
    exact RingHom.finiteType_algebraMap.2
      (inferInstanceAs (Algebra.FiniteType k (AddMonoidAlgebra k ℤ)))

omit hN

variable {k}

/-- The `N`-th power map on arcs. -/
theorem pointsComap_power (N : ℕ) (a : ArcGroup k k[T;T⁻¹] k) :
    pointsComap (power k N) _ a = a ^ N := by
  refine gmPointValue_injective _ _ (Units.ext ?_)
  rw [map_pow, Units.val_pow_eq_pow_val]
  change a.val.ofConv (power k N (T 1)) = a.val.ofConv (T 1) ^ N
  rw [power_T, one_mul, ← map_pow, T_pow, mul_one]

/-- Arcs of the multiplicative group fix all points of its affine Grassmannian. -/
theorem toLoopGroup_smul (a : ArcGroup k k[T;T⁻¹] k) (y : AffineGrassmannian k k[T;T⁻¹] k) :
    ArcGroup.toLoopGroup k k[T;T⁻¹] k a • y = y :=
  degree_bijective.1 (by rw [degree_smul, order_toLoopGroup, toAdd_one, zero_add])

/-- Endomorphisms of all objects that are natural, and multiplicative in the elements of a group,
give automorphisms of the identity. -/
def autOfEnd {𝒟 : Type*} [Category 𝒟] {A : Type*} [Group A] (η : A → ∀ g : 𝒟, g ⟶ g)
    (hn : ∀ a {g g' : 𝒟} (f : g ⟶ g'), f ≫ η a g' = η a g ≫ f) (h₁ : ∀ g, η 1 g = 𝟙 g)
    (hm : ∀ a b g, η (a * b) g = η b g ≫ η a g) : A →* Aut (𝟭 𝒟) where
  toFun a :=
    { hom := { app := η a, naturality := fun _ _ f => hn a f }
      inv := { app := η a⁻¹, naturality := fun _ _ f => hn a⁻¹ f }
      hom_inv_id := NatTrans.ext (funext fun g => (hm a⁻¹ a g).symm.trans (by
        rw [inv_mul_cancel, h₁]; rfl))
      inv_hom_id := NatTrans.ext (funext fun g => (hm a a⁻¹ g).symm.trans (by
        rw [mul_inv_cancel, h₁]; rfl)) }
  map_one' := Iso.ext (NatTrans.ext (funext h₁))
  map_mul' a b := Iso.ext (NatTrans.ext (funext (hm a b)))

/-- `(r • 𝟙)^{⊗N} = r^N • 𝟙`. -/
theorem tensorPow_map_smul (M : ModuleCat.{u} k) (r : k) : ∀ N : ℕ,
    (tensorPowFunctor (ModuleCat.{u} k) N).map (r • 𝟙 M) = r ^ N • 𝟙 _
  | 0 => by rw [pow_zero, one_smul]; rfl
  | N + 1 => by
    change (tensorPowFunctor (ModuleCat.{u} k) N).map (r • 𝟙 M) ⊗ₘ (r • 𝟙 M) = _
    rw [tensorPow_map_smul M r N, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
      whiskerLeft_id, Category.comp_id, smul_smul, pow_succ]
    rfl

/-- Multiplication with a unit. -/
def unitIso (r : kˣ) (M : ModuleCat.{u} k) : M ≅ M where
  hom := (r : k) • 𝟙 M
  inv := (↑r⁻¹ : k) • 𝟙 M
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.mul_inv, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.inv_mul, one_smul]

/-- `unitIso` is multiplicative. -/
theorem unitIso_mul (r t : kˣ) (M : ModuleCat.{u} k) :
    unitIso (r * t) M = unitIso t M ≪≫ unitIso r M := by
  refine Iso.ext ?_
  change ((r * t : kˣ) : k) • 𝟙 M = ((t : k) • 𝟙 M) ≫ ((r : k) • 𝟙 M)
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, Units.val_mul, mul_comm]

variable {C I : Type u} {x : I → C} {n : ℕ} {p : I → Fin n}

variable (k x) in
/-- Arcs at the points of the legs, as loops. -/
def arcLoops : (Set.range x → ArcGroup k k[T;T⁻¹] k) →* (Set.range x → LoopGroup k k[T;T⁻¹] k) :=
  (ArcGroup.toLoopGroup k k[T;T⁻¹] k).compLeft _

/-- The automorphism of a chain given by arcs `w` at the points of the legs. -/
def arcAut (w : Set.range x → ArcGroup k k[T;T⁻¹] k) (c : ChainStack k k[T;T⁻¹] x p) : c ⟶ c :=
  ObjectProperty.homMk ⟨arcLoops k x w, funext fun _ => funext fun _ => toLoopGroup_smul _ _⟩

/-- `arcAut` is multiplicative. -/
theorem arcAut_mul (v w : Set.range x → ArcGroup k k[T;T⁻¹] k) (c : ChainStack k k[T;T⁻¹] x p) :
    arcAut (v * w) c = arcAut w c ≫ arcAut v c :=
  ObjectProperty.hom_ext _ (Subtype.ext (map_mul (arcLoops k x) v w))

/-- `arcAut` of the neutral element is the identity. -/
theorem arcAut_one (c : ChainStack k k[T;T⁻¹] x p) : arcAut 1 c = 𝟙 c :=
  ObjectProperty.hom_ext _ (Subtype.ext (map_one (arcLoops k x)))

/-- `arcAut` is natural. -/
theorem comp_arcAut (w : Set.range x → ArcGroup k k[T;T⁻¹] k) {c c' : ChainStack k k[T;T⁻¹] x p}
    (f : c ⟶ c') : f ≫ arcAut w c' = arcAut w c ≫ f :=
  ObjectProperty.hom_ext _ (Subtype.ext (funext fun _ => Units.ext (mul_comm _ _)))

variable [Finite I]

/-- The scalar by which arcs `w` act on a root over the chain `c`. -/
def rootScalar (r : ℤ) (c : ChainStack k k[T;T⁻¹] x p) :
    (Set.range x → ArcGroup k k[T;T⁻¹] k) →* kˣ where
  toFun w := ∏ᶠ s, lead (ArcGroup.toLoopGroup k k[T;T⁻¹] k (w s)) ^
    (r * (degree (c.obj.back s 0) - degree (c.obj.back s (Fin.last n))))
  map_one' := finprod_eq_one_of_forall_eq_one fun s => by
    rw [Pi.one_apply, map_one, map_one, one_zpow]
  map_mul' v w := by
    rw [← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    exact finprod_congr fun s => by rw [Pi.mul_apply, map_mul, map_mul, mul_zpow]

/-- It depends only on the isomorphism class of the chain. -/
theorem rootScalar_eq (r : ℤ) {c c' : ChainStack k k[T;T⁻¹] x p} (f : c ⟶ c') :
    rootScalar r c = rootScalar r c' := by
  refine MonoidHom.ext fun w => finprod_congr fun s => ?_
  have h : degree (c'.obj.back s 0) - degree (c'.obj.back s (Fin.last n)) =
      degree (c.obj.back s 0) - degree (c.obj.back s (Fin.last n)) := by
    rw [← show (show Set.range x → LoopGroup k k[T;T⁻¹] k from f.hom.1) • c.obj.back = c'.obj.back
      from f.hom.2]
    change degree (f.hom.1 s • c.obj.back s 0) - degree (f.hom.1 s • c.obj.back s (Fin.last n)) = _
    rw [degree_smul, degree_smul, add_sub_add_left_eq_sub]
  rw [h]

variable (k x) in
/-- The `N`-th power map on arcs at the points of the legs. -/
def arcPower (N : ℕ) :
    (Set.range x → ArcGroup k k[T;T⁻¹] k) →* (Set.range x → ArcGroup k k[T;T⁻¹] k) :=
  (pointsComap (power k N) _).compLeft _

variable (k)

/-- On the projective line there is for every `n` a line bundle of degree `n`, and only one up to
isomorphism.
Catalogue: nt-def-metaplectic-datum-a-b. -/
theorem exists_bundle_degree (n : ℤ) :
    ∃ L : BunStack k k[T;T⁻¹] (lineExpansion k), degree (L.obj.back ⟨⟩) = n ∧
      ∀ L' : BunStack k k[T;T⁻¹] (lineExpansion k), degree (L'.obj.back ⟨⟩) = n →
        Nonempty (L ≅ L') := by
  obtain ⟨L, hL⟩ := exists_degree_eq (k := k) n
  exact ⟨L, hL, fun L' hL' => (nonempty_iso_iff L L').2 (hL.trans hL'.symm)⟩

end ComplementaryLemmas.Metaplectic
