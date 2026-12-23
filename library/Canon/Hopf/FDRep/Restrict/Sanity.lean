import Canon.Hopf.FDRep.Restrict
import Canon.Hopf.FDRep.Tensor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for restriction of finite-dimensional representations

The morphisms are linear maps with the usual composition. Passing to the map is linear and
exact, it detects isomorphisms, and over a bialgebra it takes the tensor product, the associator
and the unitors to those of vector spaces: it is the fibre functor. Restriction keeps the space
and the maps and acts through `φ`; it is exact and faithful, full when `φ` is surjective, strict
monoidal along a morphism of bialgebras, and it forgets part of the action: the column
representation of the two by two matrices is simple, and its restriction to the upper triangular
matrices has an invariant line.
-/

namespace Hopf.FDRep.RestrictSanity

universe u v

open CategoryTheory MonoidalCategory
open scoped TensorProduct

section Map

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- Value. The map of an identity is the identity. -/
theorem underlyingMap_id (M : FDRep k A) : underlyingMap (𝟙 M) = LinearMap.id :=
  rfl

/-- Value. The map of a composite is the composite, the first morphism applied first. -/
theorem underlyingMap_comp {M N P : FDRep k A} (f : M ⟶ N) (g : N ⟶ P) :
    underlyingMap (f ≫ g) = underlyingMap g ∘ₗ underlyingMap f :=
  rfl

/-- Property. A morphism is determined by its map. -/
theorem underlyingMap_injective (M N : FDRep k A) :
    Function.Injective (underlyingMap : (M ⟶ N) → (M.V →ₗ[k] N.V)) :=
  fun _ _ h => hom_ext h

/-- Property. The map commutes with the action. -/
theorem underlyingMap_ρ {M N : FDRep k A} (f : M ⟶ N) (a : A) (m : M.V) :
    underlyingMap f (M.ρ a m) = N.ρ a (underlyingMap f m) :=
  IsRepHom.apply f.2 a m

/-- Property. Passing to the map is linear. -/
theorem underlyingMap_smul_add {M N : FDRep k A} (c : k) (f g : M ⟶ N) :
    underlyingMap (c • f + g) = c • underlyingMap f + underlyingMap g :=
  rfl

/-- Property. A morphism is an isomorphism exactly when its map is bijective. -/
theorem isIso_iff_underlyingMap_bijective {M N : FDRep k A} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective (underlyingMap f) := by
  refine ⟨fun h => ⟨Function.LeftInverse.injective (g := underlyingMap (inv f)) fun x => ?_,
    Function.RightInverse.surjective (g := underlyingMap (inv f)) fun x => ?_⟩, fun h => ?_⟩
  · exact LinearMap.congr_fun (congrArg underlyingMap (IsIso.hom_inv_id f)) x
  · exact LinearMap.congr_fun (congrArg underlyingMap (IsIso.inv_hom_id f)) x
  · rw [show f = (isoOfLinearEquiv (LinearEquiv.ofBijective _ h) f.2).hom from hom_ext rfl]
    infer_instance

/-- Property, exactness on the left. Every morphism has a kernel whose map is the inclusion of
the kernel of its map. -/
theorem exists_kernel {M N : FDRep k A} (f : M ⟶ N) :
    ∃ (K : FDRep k A) (i : K ⟶ M), Function.Injective (underlyingMap i) ∧
      LinearMap.range (underlyingMap i) = LinearMap.ker (underlyingMap f) ∧ i ≫ f = 0 ∧
      ∀ (L : FDRep k A) (g : L ⟶ M), g ≫ f = 0 → ∃! g' : L ⟶ K, g' ≫ i = g := by
  let W := LinearMap.ker (underlyingMap f)
  have hW : ∀ a, ∀ w ∈ W, M.ρ a w ∈ W := fun a w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [underlyingMap_ρ, hw, map_zero]
  let K : FDRep k A := ⟨W, AlgHom.ofLinearMap
    { toFun := fun a => (M.ρ a).restrict (hW a)
      map_add' := fun a b => by ext w; simp
      map_smul' := fun c a => by ext w; simp }
    (by ext w; simp) (fun a b => by ext w; simp)⟩
  let i : K ⟶ M := ⟨W.subtype, fun _ => rfl⟩
  refine ⟨K, i, W.injective_subtype, W.range_subtype,
    hom_ext (LinearMap.ext fun w => w.2), fun L g hg => ?_⟩
  have hmem : ∀ l, underlyingMap g l ∈ W := fun l =>
    LinearMap.congr_fun (congrArg underlyingMap hg) l
  refine ⟨⟨(underlyingMap g).codRestrict W hmem,
    fun a => LinearMap.ext fun l => Subtype.ext (underlyingMap_ρ g a l)⟩, hom_ext rfl,
    fun g' hg' => hom_ext (LinearMap.ext fun l => Subtype.ext ?_)⟩
  exact LinearMap.congr_fun (congrArg underlyingMap hg') l

/-- Property, exactness on the right. Every morphism has a cokernel whose map is onto, with
kernel the image of its map. -/
theorem exists_cokernel {M N : FDRep k A} (f : M ⟶ N) :
    ∃ (C : FDRep k A) (q : N ⟶ C), Function.Surjective (underlyingMap q) ∧
      LinearMap.ker (underlyingMap q) = LinearMap.range (underlyingMap f) ∧ f ≫ q = 0 ∧
      ∀ (L : FDRep k A) (g : N ⟶ L), f ≫ g = 0 → ∃! g' : C ⟶ L, q ≫ g' = g := by
  let W := LinearMap.range (underlyingMap f)
  have hW : ∀ a, W ≤ W.comap (N.ρ a) := by
    rintro a _ ⟨m, rfl⟩
    exact ⟨M.ρ a m, underlyingMap_ρ f a m⟩
  let C : FDRep k A := ⟨N.V ⧸ W, AlgHom.ofLinearMap
    { toFun := fun a => W.mapQ W (N.ρ a) (hW a)
      map_add' := fun a b => by ext w; simp
      map_smul' := fun c a => by ext w; simp }
    (by ext w; simp) (fun a b => by ext w; simp)⟩
  let q : N ⟶ C := ⟨W.mkQ, fun _ => rfl⟩
  refine ⟨C, q, W.mkQ_surjective, W.ker_mkQ,
    hom_ext (LinearMap.ext fun m => (Submodule.Quotient.mk_eq_zero W).2 ⟨m, rfl⟩),
    fun L g hg => ?_⟩
  have hle : W ≤ LinearMap.ker (underlyingMap g) := by
    rintro _ ⟨m, rfl⟩
    exact LinearMap.congr_fun (congrArg underlyingMap hg) m
  refine ⟨⟨W.liftQ (underlyingMap g) hle, fun a => LinearMap.ext fun c => ?_⟩,
    hom_ext (W.liftQ_mkQ _ hle), fun g' hg' => hom_ext (LinearMap.ext fun c => ?_)⟩
  · obtain ⟨n, rfl⟩ := W.mkQ_surjective c
    exact underlyingMap_ρ g a n
  · obtain ⟨n, rfl⟩ := W.mkQ_surjective c
    exact LinearMap.congr_fun (congrArg underlyingMap hg') n

/-- Property. The monomorphisms are the morphisms with injective map. -/
theorem mono_iff_underlyingMap_injective {M N : FDRep k A} (f : M ⟶ N) :
    Mono f ↔ Function.Injective (underlyingMap f) := by
  constructor
  · intro hf
    obtain ⟨K, i, _, hr, hi, _⟩ := exists_kernel f
    have h0 : i = 0 := (cancel_mono f).1 (hi.trans Limits.zero_comp.symm)
    rw [← LinearMap.ker_eq_bot, ← hr, h0]
    exact LinearMap.range_zero
  · intro h
    refine ⟨fun {L} g g' hgg => hom_ext (LinearMap.ext fun x => h ?_)⟩
    exact LinearMap.congr_fun (congrArg underlyingMap hgg) x

/-- Property. The epimorphisms are the morphisms with surjective map. -/
theorem epi_iff_underlyingMap_surjective {M N : FDRep k A} (f : M ⟶ N) :
    Epi f ↔ Function.Surjective (underlyingMap f) := by
  constructor
  · intro hf
    obtain ⟨C, q, _, hr, hq, _⟩ := exists_cokernel f
    have h0 : q = 0 := (cancel_epi f).1 (hq.trans Limits.comp_zero.symm)
    rw [← LinearMap.range_eq_top, ← hr, h0]
    exact LinearMap.ker_zero
  · intro h
    refine ⟨fun {L} g g' hgg => hom_ext (LinearMap.ext fun x => ?_)⟩
    obtain ⟨m, rfl⟩ := h x
    exact LinearMap.congr_fun (congrArg underlyingMap hgg) m

end Map

section Monoidal

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- Property, monoidality. The map of a tensor product of morphisms is the tensor product of the
maps. -/
theorem underlyingMap_tensorHom {M M' N N' : FDRep k A} (f : M ⟶ M') (g : N ⟶ N') :
    underlyingMap (f ⊗ₘ g) = TensorProduct.map (underlyingMap f) (underlyingMap g) :=
  rfl

/-- Property, monoidality. The maps of the whiskerings are the two partial tensor products. -/
theorem underlyingMap_whisker (L : FDRep k A) {M N : FDRep k A} (f : M ⟶ N) :
    underlyingMap (L ◁ f) = TensorProduct.map LinearMap.id (underlyingMap f) ∧
      underlyingMap (f ▷ L) = TensorProduct.map (underlyingMap f) LinearMap.id :=
  ⟨rfl, rfl⟩

/-- Property, monoidality. The maps of the associator and of the unitors are those of vector
spaces. -/
theorem underlyingMap_structure (M N P : FDRep k A) :
    underlyingMap (α_ M N P).hom = (TensorProduct.assoc k M.V N.V P.V).toLinearMap ∧
      underlyingMap (λ_ M).hom = (TensorProduct.lid k M.V).toLinearMap ∧
      underlyingMap (ρ_ M).hom = (TensorProduct.rid k M.V).toLinearMap :=
  ⟨rfl, rfl, rfl⟩

end Monoidal

section Restrict

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] (φ : A →ₐ[k] B)

/-- Value. In the restriction `a` acts as `φ a`. -/
theorem restrict_ρ_apply (M : FDRep k B) (a : A) (m : M.V) :
    ((restrict φ).obj M).ρ a m = M.ρ (φ a) m :=
  rfl

/-- Value. Restriction does not change maps. -/
theorem underlyingMap_restrict_map {M N : FDRep k B} (f : M ⟶ N) :
    underlyingMap ((restrict φ).map f) = underlyingMap f :=
  rfl

/-- Value. Restriction along a composite is the composite of the restrictions. -/
theorem restrict_comp_obj_ρ {C : Type u} [Ring C] [Algebra k C] (ψ : B →ₐ[k] C) (M : FDRep k C) :
    ((restrict φ).obj ((restrict ψ).obj M)).ρ = ((restrict (ψ.comp φ)).obj M).ρ :=
  rfl

/-- Degenerate case. Restriction along the identity changes nothing. -/
theorem restrict_id (M : FDRep k B) : ((restrict (AlgHom.id k B)).obj M).ρ = M.ρ :=
  rfl

/-- Example. Along the first projection of the rationals times the rationals, `(a, b)` acts on
the rationals as `a`. -/
theorem restrict_fst_apply (a b m : ℚ) :
    ((restrict (AlgHom.fst ℚ ℚ ℚ)).obj ⟨ℚ, Algebra.lmul ℚ ℚ⟩).ρ (a, b) m = a * m :=
  rfl

/-- Non-example. Restriction to the ground field is not full when `B` is not commutative: left
multiplication by a non-central element is linear and does not commute with the action. -/
theorem restrict_ofId_not_full {b c : B} (h : b * c ≠ c * b) [Module.Finite k B] :
    ∃ (M : FDRep k B) (g : (restrict (Algebra.ofId k B)).obj M ⟶
        (restrict (Algebra.ofId k B)).obj M),
      ∀ f : M ⟶ M, (restrict (Algebra.ofId k B)).map f ≠ g := by
  refine ⟨⟨B, Algebra.lmul k B⟩, ⟨LinearMap.mulLeft k b, fun r => LinearMap.ext fun x => ?_⟩,
    fun f hf => h ?_⟩
  · change b * (algebraMap k B r * x) = algebraMap k B r * (b * x)
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
  · have hb : ∀ x, underlyingMap f x = b * x := fun x =>
      LinearMap.congr_fun (congrArg Subtype.val hf) x
    have := underlyingMap_ρ f c (1 : B)
    rw [hb, hb] at this
    change b * (c * 1) = c * (b * 1) at this
    simpa using this

/-- Property. Restriction of the regular representation determines the morphism: its action on
the unit gives back `φ`, so two morphisms with the same restriction are equal. -/
theorem eq_of_restrict_regular [Module.Finite k B] {ψ : A →ₐ[k] B}
    (h : ∀ (a : A) (x : B), ((restrict φ).obj ⟨B, Algebra.lmul k B⟩).ρ a x =
      ((restrict ψ).obj ⟨B, Algebra.lmul k B⟩).ρ a x) : φ = ψ :=
  AlgHom.ext fun a => by simpa using h a 1

/-- Agreement. The action of `a` on a restriction is that of Mathlib's restriction of scalars
along the ring map of `φ`. -/
theorem restrict_eq_restrictScalars (M : FDRep k B) (a : A) (m : M.V) :
    letI : Module B M.V := Module.compHom M.V M.ρ.toRingHom
    ((restrict φ).obj M).ρ a m =
      (show M.V from a • (show (ModuleCat.restrictScalars φ.toRingHom).obj (ModuleCat.of B M.V)
        from m)) :=
  rfl

/-- Property. Restriction keeps the dimension. -/
theorem finrank_restrict (M : FDRep k B) :
    Module.finrank k ((restrict φ).obj M).V = Module.finrank k M.V :=
  rfl

/-- Property. Restriction is faithful. -/
theorem restrict_faithful : (restrict φ).Faithful where
  map_injective {_ _} _ _ h := hom_ext (congrArg Subtype.val h :)

/-- Property. Along a surjective morphism restriction is full: a map that commutes with the
action of `A` commutes with that of `B`. -/
theorem restrict_full_of_surjective (h : Function.Surjective φ) : (restrict φ).Full where
  map_surjective {M N} g := ⟨⟨g.1, fun b => by obtain ⟨a, rfl⟩ := h b; exact g.2 a⟩, rfl⟩

/-- Property. Restriction is exact: it takes injective and surjective morphisms to injective and
surjective ones, with the same kernels and images. -/
theorem ker_range_restrict_map {M N : FDRep k B} (f : M ⟶ N) :
    LinearMap.ker (underlyingMap ((restrict φ).map f)) = LinearMap.ker (underlyingMap f) ∧
      LinearMap.range (underlyingMap ((restrict φ).map f)) = LinearMap.range (underlyingMap f) :=
  ⟨rfl, rfl⟩

end Restrict

section Triangular

/-- The upper triangular two by two rational matrices. -/
def upperTriangular : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {a | a 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  algebraMap_mem' r := by simp [Matrix.algebraMap_matrix_apply]

/-- The representation of the matrices on columns. -/
noncomputable def column : FDRep ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨Fin 2 → ℚ, (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom⟩

/-- The column representation is simple: an invariant subspace is zero or everything. -/
theorem column_invariant_eq (W : Submodule ℚ column.V)
    (hW : ∀ a, ∀ w ∈ W, column.ρ a w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine (em (W = ⊥)).imp_right fun h => Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
  replace hj : (w : Fin 2 → ℚ) j ≠ 0 := hj
  have h' := hW (Matrix.of fun i l => if l = j then (x : Fin 2 → ℚ) i / (w : Fin 2 → ℚ) j else 0)
    w hw
  convert h' using 1
  funext i
  change (x : Fin 2 → ℚ) i = (Matrix.of fun i l =>
    if l = j then (x : Fin 2 → ℚ) i / (w : Fin 2 → ℚ) j else 0).mulVec w i
  simp [Matrix.mulVec, dotProduct, div_mul_cancel₀ _ hj]

/-- Example. Restricted to the upper triangular matrices, the column representation is not
simple: the first axis is invariant, and it is neither zero nor everything. -/
theorem restrict_upperTriangular_not_simple :
    ∃ W : Submodule ℚ ((restrict upperTriangular.val).obj column).V,
      (∀ a, ∀ w ∈ W, ((restrict upperTriangular.val).obj column).ρ a w ∈ W) ∧
        W ≠ ⊥ ∧ W ≠ ⊤ := by
  refine ⟨LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ), fun a w hw => ?_, ?_, ?_⟩
  · have hw' : (w : Fin 2 → ℚ) 1 = 0 := hw
    have ha : a.1 1 0 = 0 := a.2
    change a.1.mulVec w 1 = 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw', ha]
  · intro h
    have h2 : LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) = ⊥ := h
    have h0 : (Pi.single 0 1 : Fin 2 → ℚ) = 0 :=
      LinearMap.ker_eq_bot'.1 h2 (Pi.single 0 1)
        (Pi.single_eq_of_ne (M := fun _ : Fin 2 => ℚ) (by decide : (1 : Fin 2) ≠ 0) 1)
    simpa using congrFun h0 0
  · intro h
    have h2 : LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) = ⊤ := h
    simpa using LinearMap.congr_fun (LinearMap.ker_eq_top.1 h2) (Pi.single 1 1 : Fin 2 → ℚ)

/-- Value. Restricted to the scalars, the column representation is again a plane. -/
theorem finrank_restrict_column :
    Module.finrank ℚ ((restrict (Algebra.ofId ℚ (Matrix (Fin 2) (Fin 2) ℚ))).obj
      ⟨Fin 2 → ℚ,
        (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom⟩).V = 2 :=
  Module.finrank_fin_fun ℚ

/-- Value. The group algebra of the group of order two, restricted along its identity, keeps its
two dimensions. -/
theorem finrank_restrict_groupAlgebra :
    Module.finrank ℚ ((restrict (AlgHom.id ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))).obj
      ⟨MonoidAlgebra ℚ (Multiplicative (ZMod 2)),
        Algebra.lmul ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))⟩).V = 2 :=
  (Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ)).trans rfl

end Triangular

section RestrictMonoidal

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [Bialgebra k B] (φ : A →ₐc[k] B)

/-- Property. Along a morphism of bialgebras the restriction of a tensor product is the tensor
product of the restrictions, with the same action. -/
theorem restrict_tensor_ρ (M N : FDRep k B) (a : A) (t : M.V ⊗[k] N.V) :
    ((restrict (φ : A →ₐ[k] B)).obj (M ⊗ N)).ρ a t =
      ((restrict (φ : A →ₐ[k] B)).obj M ⊗ (restrict (φ : A →ₐ[k] B)).obj N).ρ a t := by
  change Module.endTensorEndAlgHom (S := k)
      (Algebra.TensorProduct.map M.ρ N.ρ (Coalgebra.comul (φ a))) t =
    Module.endTensorEndAlgHom (S := k) (Algebra.TensorProduct.map (M.ρ.comp (φ : A →ₐ[k] B))
      (N.ρ.comp (φ : A →ₐ[k] B)) (Coalgebra.comul a)) t
  rw [← CoalgHomClass.map_comp_comul_apply φ a]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => rfl

/-- Property. Along a morphism of bialgebras the trivial representation restricts to the trivial
one. -/
theorem restrict_unit_ρ (a : A) (t : k) :
    ((restrict (φ : A →ₐ[k] B)).obj (𝟙_ (FDRep k B))).ρ a t = (𝟙_ (FDRep k A)).ρ a t :=
  congrArg (fun c => c * t) (CoalgHomClass.counit_comp_apply φ a)

end RestrictMonoidal

end Hopf.FDRep.RestrictSanity
