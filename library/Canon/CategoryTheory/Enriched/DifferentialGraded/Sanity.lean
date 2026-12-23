import Canon.CategoryTheory.Enriched.DifferentialGraded
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Data.ZMod.Basic

universe v u

open CategoryTheory Limits ChainComplex CochainComplex.HomComplex

namespace DifferentialGradedSanity

/-- The complex of `ℤ[t, t⁻¹]`: `ℤ` in every degree, `d_n = id` for `n` odd, `0` for `n` even. -/
@[reducible] noncomputable def laurentComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if j + 1 = i ∧ i % 2 = 1 then 𝟙 _ else 0
  shape i j h := if_neg fun h' ↦ h h'.1
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.down_Rel] at hij hjl
    split_ifs <;> first | omega | simp

/-- The single object of the one-object dg category of the dg algebra `R[t, t⁻¹]`. -/
inductive LaurentObj (R : Type) : Type
  | star : LaurentObj R

/-- The complex of `R[t, t⁻¹]` over `ℤ`: `R` in every degree, `d_n = id` for `n` odd, `0` for `n`
even. -/
@[reducible] noncomputable def laurentComplexOf (R : Type) [CommRing R] :
    ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ R
  d i j := if j + 1 = i ∧ i % 2 = 1 then 𝟙 _ else 0
  shape i j h := if_neg fun h' ↦ h h'.1
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.down_Rel] at hij hjl
    split_ifs <;> first | omega | simp

/-- `R` in degree `0` and `0` elsewhere, as submodules of a `k`-algebra `R`. -/
def degZero (k R : Type) [CommRing k] [Ring R] [Algebra k R] (p : ℤ) : Submodule k R :=
  if p = 0 then ⊤ else ⊥

/-- The Leibniz rule with Lurie's sign `(-1)^p` holds for `ℤ[t, t⁻¹]`. -/
theorem laurent_leibniz (p q n p' q' n' : ℤ) (h : p + q = n) (hp : p' + 1 = p) (hq : q' + 1 = q)
    (hn : n' + 1 = n) (g : laurentComplex.X p) (f : laurentComplex.X q) :
    (laurentComplex.d n n').hom (LinearMap.mul ℤ ℤ g f) =
      LinearMap.mul ℤ ℤ ((laurentComplex.d p p').hom g) f +
        p.negOnePow • LinearMap.mul ℤ ℤ g ((laurentComplex.d q q').hom f) := by
  dsimp only [laurentComplex]
  rcases Int.emod_two_eq_zero_or_one p with hp2 | hp2
  · rw [Int.negOnePow_even p (Int.even_iff.2 hp2)]
    split_ifs <;> first | omega | simp
  · rw [Int.negOnePow_odd p (Int.odd_iff.2 hp2)]
    split_ifs <;> first | omega | simp

/-- The Leibniz rule with Lurie's sign `(-1)^p` holds for `R[t, t⁻¹]`. -/
theorem laurentOf_leibniz (R : Type) [CommRing R] (p q n p' q' n' : ℤ) (h : p + q = n)
    (hp : p' + 1 = p) (hq : q' + 1 = q) (hn : n' + 1 = n) (g : (laurentComplexOf R).X p)
    (f : (laurentComplexOf R).X q) :
    ((laurentComplexOf R).d n n').hom (LinearMap.mul ℤ R g f) =
      LinearMap.mul ℤ R (((laurentComplexOf R).d p p').hom g) f +
        p.negOnePow • LinearMap.mul ℤ R g (((laurentComplexOf R).d q q').hom f) := by
  dsimp only [laurentComplexOf]
  rcases Int.emod_two_eq_zero_or_one p with hp2 | hp2
  · rw [Int.negOnePow_even p (Int.even_iff.2 hp2)]
    split_ifs <;> first | omega | simp
  · rw [Int.negOnePow_odd p (Int.odd_iff.2 hp2)]
    split_ifs <;> first | omega | simp

/-- Products of elements of degree `p` and `q` have degree `p + q`. -/
theorem degZero_mul {k R : Type} [CommRing k] [Ring R] [Algebra k R] {p q n : ℤ}
    (h : p + q = n) {a b : R} (ha : a ∈ degZero k R p) (hb : b ∈ degZero k R q) :
    a * b ∈ degZero k R n := by
  unfold degZero at *
  split_ifs at ha hb ⊢ <;> simp_all

/-- The only index of a splitting in degree `[0]` is the identity. -/
abbrev uniqueIndexSetZero :
    Unique (SimplicialObject.Splitting.IndexSet (Opposite.op (SimplexCategory.mk 0))) where
  default := SimplicialObject.Splitting.IndexSet.id _
  uniq A := (SimplicialObject.Splitting.IndexSet.eqId_iff_len_le A).2 (Nat.zero_le _)

attribute [local instance] uniqueIndexSetZero

/-- `Γ₀ K` in degree `0` is `K_0`: its only summand is the one of the identity index. -/
noncomputable def gammaZeroIso {C : Type*} [Category C] [Preadditive C] [HasFiniteCoproducts C]
    (K : ChainComplex C ℕ) :
    (AlgebraicTopology.DoldKan.Γ₀.obj K).obj (Opposite.op (SimplexCategory.mk 0)) ≅ K.X 0 :=
  coproductUniqueIso (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K _)

/-- An object of the extension by zero along `n ↦ -n` in a positive degree is zero. -/
theorem isZero_extend_X_of_pos {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    [HasZeroObject A] (M : ChainComplex A ℕ) {q : ℤ} (hq : 0 < q) :
    IsZero ((M.extend (ComplexShape.embeddingUpIntLE 0)).X q) :=
  M.isZero_extend_X _ q fun n h ↦ by
    simp only [ComplexShape.embeddingUpIntLE_f] at h
    omega

/-- An object of the extension by zero along `n ↦ -n` of a complex concentrated in degree `0`
is zero outside degree `0`. -/
theorem isZero_extend_X_of_ne {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
    [HasZeroObject A] (M : ChainComplex A ℕ) (hM : ∀ n, n ≠ 0 → IsZero (M.X n)) {q : ℤ}
    (hq : q ≠ 0) : IsZero ((M.extend (ComplexShape.embeddingUpIntLE 0)).X q) := by
  rcases lt_or_gt_of_ne hq with hq | hq
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = 0 - n := ⟨q.natAbs, by omega⟩
    exact (hM n (by omega)).of_iso (M.extendXIso _ rfl)
  · exact isZero_extend_X_of_pos M hq

/-- The one-object dg category of `ℤ[t, t⁻¹]`, composition the product, identity `1`. -/
noncomputable scoped instance laurent : EnrichedDGCategory.{0} ℤ Unit where
  hom _ _ := laurentComplex
  comp _ _ _ _ := LinearMap.mul ℤ ℤ
  id _ := (1 : ℤ)
  leibniz := laurent_leibniz
  id_comp _ f := one_mul f
  comp_id _ g := mul_one g
  assoc _ _ _ _ _ _ _ _ _ _ h g f := mul_assoc h g f

/-- The object `*` of `C₀` of the Laurent dg category. -/
abbrev pt : EnrichedDGCategory.ZeroCycles ℤ Unit := (EnrichedDGCategory.ZeroCycles.mk ())

/-- The one-object dg category of `R[t, t⁻¹]`: composition the product, identity `1`. -/
noncomputable instance laurentDG (R : Type) [CommRing R] :
    EnrichedDGCategory.{0} ℤ (LaurentObj R) where
  hom _ _ := laurentComplexOf R
  comp _ _ _ _ := LinearMap.mul ℤ R
  id _ := (1 : R)
  leibniz := laurentOf_leibniz R
  id_comp _ f := one_mul f
  comp_id _ g := mul_one g
  assoc _ _ _ _ _ _ _ _ _ _ h g f := mul_assoc h g f

section Alg

variable (k R : Type) [CommRing k] [Ring R] [Algebra k R]

/-- The single object of the one-object dg category of a `k`-algebra `R` in degree `0`. -/
inductive AlgObj (k R : Type) : Type
  | star : AlgObj k R

/-- The multiplication of `R`, degreewise. -/
def algComp {p q n : ℤ} (h : p + q = n) :
    degZero k R p →ₗ[k] degZero k R q →ₗ[k] degZero k R n :=
  LinearMap.mk₂ k (fun g f ↦ ⟨(g : R) * f, degZero_mul h g.2 f.2⟩)
    (by intros; ext; simp [add_mul]) (by intros; ext; simp)
    (by intros; ext; simp [mul_add]) (by intros; ext; simp)

/-- `R` concentrated in degree `0`, with zero differential. -/
noncomputable def algComplex : ChainComplex (ModuleCat.{0} k) ℤ where
  X p := ModuleCat.of k (degZero k R p)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The differential of `algComplex` is zero. -/
theorem algComplex_d (i j : ℤ) : (algComplex k R).d i j = 0 := rfl

/-- A `k`-algebra `R` as a one-object dg category concentrated in degree `0`. -/
noncomputable instance algDG : EnrichedDGCategory.{0} k (AlgObj k R) where
  hom _ _ := algComplex k R
  comp _ _ _ h := algComp k R h
  id _ := ⟨1, by simp [degZero]⟩
  leibniz := by
    intros
    simp [algComplex_d]
    exact (LinearMap.map_zero₂ (algComp k R _) _).symm
  id_comp := by intros; exact Subtype.ext (one_mul _)
  comp_id := by intros; exact Subtype.ext (mul_one _)
  assoc := by intros; exact Subtype.ext (mul_assoc _ _ _)

/-- The object of `C₀` of the one-object dg category of `R`. -/
abbrev algPt : EnrichedDGCategory.ZeroCycles k (AlgObj k R) :=
  EnrichedDGCategory.ZeroCycles.mk .star

end Alg

/-- The empty dg category (degenerate). -/
noncomputable abbrev emptyDG : EnrichedDGCategory.{0} ℤ PEmpty.{1} where
  hom X := X.elim
  comp := by intro X; exact X.elim
  id X := X.elim
  leibniz := by intro X; exact X.elim
  id_comp := by intro X; exact X.elim
  comp_id := by intro X; exact X.elim
  assoc := by intro W; exact W.elim

section Ch

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The cochain complex `n ↦ M_{-n}` of a chain complex `M`. -/
abbrev cochainOf (M : ChainComplex A ℤ) : CochainComplex A ℤ :=
  (cochainComplexEquivalence A).functor.obj M

/-- `Map_{Ch(A)}(M, N)` as a complex of `ℤ`-modules: degree `p` is `Cochain M N (-p)` and `d` is
Mathlib's `δ`. -/
noncomputable def chHom (M N : ChainComplex A ℤ) : ChainComplex (ModuleCat.{v} ℤ) ℤ where
  X p := ModuleCat.of ℤ (Cochain (cochainOf M) (cochainOf N) (-p))
  d p q := ModuleCat.ofHom (δ_hom ℤ (cochainOf M) (cochainOf N) (-p) (-q))
  shape p q h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    exact δ_shape _ _ (fun h' ↦ h (by simp only [ComplexShape.down_Rel]; omega)) z
  d_comp_d' p q r _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
    exact δ_δ _ _ _ z

/-- Composition `g ∘ f = f.comp g` of `Ch(A)`, Mathlib's `Cochain.comp`. -/
noncomputable def chComp {M N P : ChainComplex A ℤ} (p q n : ℤ) (h : p + q = n) :
    (chHom N P).X p →ₗ[ℤ] (chHom M N).X q →ₗ[ℤ] (chHom M P).X n :=
  LinearMap.mk₂ ℤ
    (fun (g : Cochain (cochainOf N) (cochainOf P) (-p))
      (f : Cochain (cochainOf M) (cochainOf N) (-q)) ↦ f.comp g (by omega))
    (fun _ _ _ ↦ Cochain.comp_add _ _ _ _) (fun _ _ _ ↦ Cochain.comp_smul _ _ _ _)
    (fun _ _ _ ↦ Cochain.add_comp _ _ _ _) (fun _ _ _ ↦ Cochain.smul_comp _ _ _ _)

/-- The dg category `Ch(A)` over `ℤ` (Lurie, Higher Algebra, Definition 1.3.2.1). -/
noncomputable scoped instance chDG : EnrichedDGCategory.{v} ℤ (ChainComplex A ℤ) where
  hom := chHom
  comp p q n h := chComp p q n h
  id M := (Cochain.ofHom (𝟙 (cochainOf M)) : Cochain _ _ 0)
  leibniz p q n p' q' n' h hp hq hn g f := by
    show δ (-n) (-n') (Cochain.comp (f : Cochain _ _ (-q)) (g : Cochain _ _ (-p)) (by omega)) = _
    rw [δ_comp (f : Cochain _ _ (-q)) (g : Cochain _ _ (-p)) _ (-q') (-p') (-n') (by omega)
      (by omega) (by omega), Int.negOnePow_neg]
    rfl
  id_comp q f := Cochain.comp_id (f : Cochain _ _ (-q))
  comp_id p g := Cochain.id_comp (g : Cochain _ _ (-p))
  assoc p q r pq qr n h₁ h₂ h₃ h₄ h g f :=
    (Cochain.comp_assoc (f : Cochain _ _ (-r)) (g : Cochain _ _ (-q)) (h : Cochain _ _ (-p))
      (by omega) (by omega) (by omega)).symm

/-- The degree-0 cycle of `Map_{Ch(A)}(M, N)` given by a chain map. -/
noncomputable def chToC0 {M N : ChainComplex A ℤ} (φ : M ⟶ N) :
    EnrichedDGCategory.ZeroCycles.mk (k := ℤ) M ⟶ .mk N :=
  ⟨(Cochain.ofHom ((cochainComplexEquivalence A).functor.map φ) : Cochain _ _ 0),
    LinearMap.mem_ker.2 (δ_ofHom _)⟩

end Ch

/-- Lurie, Remark 1.3.1.2: in every dg category the identity is a cycle, `d(id_X) = 0`. -/
theorem d_id {k : Type*} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] (X : C) :
    ((EnrichedDGCategory.hom (k := k) X X).d 0 (-1)).hom (EnrichedDGCategory.id (k := k) X) =
      0 := by
  have h := EnrichedDGCategory.leibniz (k := k) (X := X) (Y := X) (Z := X) 0 0 0 (-1) (-1) (-1) rfl
    (by norm_num) (by norm_num) (by norm_num) (EnrichedDGCategory.id (k := k) X)
    (EnrichedDGCategory.id (k := k) X)
  simp only [EnrichedDGCategory.id_comp, EnrichedDGCategory.comp_id, Int.negOnePow_zero,
    one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- `Unit` carries a dg category structure (witness `laurent`; the statement forgets the
witness). -/
theorem nonempty_dgCategory_laurent : Nonempty (EnrichedDGCategory.{0} ℤ Unit) :=
  ⟨{ hom _ _ := laurentComplex, comp _ _ _ _ := LinearMap.mul ℤ ℤ, id _ := (1 : ℤ),
      leibniz := laurent_leibniz, id_comp _ f := one_mul f, comp_id _ g := mul_one g,
      assoc _ _ _ _ _ _ _ _ _ _ h g f := mul_assoc h g f }⟩

/-- A `k`-algebra `R` is a one-object dg category concentrated
in degree `0`, whose `C₀`-endomorphisms are `R`, with `f ≫ g ↦ g * f` and `𝟙 ↦ 1`. -/
theorem algDG_test (k R : Type) [CommRing k] [Ring R] [Algebra k R] :
    (∀ n : ℤ, n ≠ 0 →
      ∀ x : (EnrichedDGCategory.hom (k := k) (AlgObj.star : AlgObj k R) .star).X n, x = 0) ∧
    ∃ e : (algPt k R ⟶ algPt k R) ≃ R,
      (∀ f g : algPt k R ⟶ algPt k R, e (f ≫ g) = e g * e f) ∧ e (𝟙 _) = 1 := by
  refine ⟨fun n hn x ↦ Subtype.ext ?_, ⟨
    { toFun f := ((Subtype.val f : degZero k R 0) : R)
      invFun a := ⟨⟨a, by simp [degZero]⟩, LinearMap.mem_ker.2 rfl⟩
      left_inv _ := rfl
      right_inv _ := rfl }, fun _ _ ↦ rfl, rfl⟩⟩
  have hx := x.2
  simp only [degZero, hn, if_false, Submodule.mem_bot] at hx
  exact hx

/-- Degenerate case: the empty type carries a dg category structure. -/
theorem nonempty_dgCategory_empty : Nonempty (EnrichedDGCategory.{0} ℤ PEmpty.{1}) :=
  ⟨emptyDG⟩

/-- A degree-0 element of `Map(X, Y)` is a morphism of `C₀` exactly when it is a cycle. -/
theorem underlying_hom_iff {k : Type*} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    (X Y : C) (x : (EnrichedDGCategory.hom (k := k) X Y).X 0) :
    (∃ f : EnrichedDGCategory.ZeroCycles.mk (k := k) X ⟶ .mk Y, Subtype.val f = x) ↔
      ((EnrichedDGCategory.hom (k := k) X Y).d 0 (-1)).hom x = 0 :=
  ⟨fun ⟨f, hf⟩ ↦ hf ▸ LinearMap.mem_ker.1 (Subtype.property f), fun h ↦
    ⟨(⟨x, LinearMap.mem_ker.2 h⟩ :
        LinearMap.ker ((EnrichedDGCategory.hom (k := k) X Y).d 0 (-1)).hom),
      rfl⟩⟩

/-- In `C₀` of the Laurent dg category, the composite of the cycles `2` and `3` is `6`. -/
theorem laurent_underlying_comp :
    Subtype.val (((⟨(2 : ℤ), LinearMap.mem_ker.2 rfl⟩ : pt ⟶ pt) ≫
      (⟨(3 : ℤ), LinearMap.mem_ker.2 rfl⟩ : pt ⟶ pt) : pt ⟶ pt)) = (6 : ℤ) := rfl

/-- The homotopy relation of Lurie's Remark 1.3.1.5 is a congruence (our proof; the Remark states
only `[f ∘ g] = [f] ∘ [g]`): boundaries form a submodule,
and `g ∘ dz = d(g ∘ z)`, `dz ∘ f = d(z ∘ f)` for cycles `f`, `g`. -/
instance homotopyRel_congruence {k : Type*} [CommRing k] {C : Type u}
    [EnrichedDGCategory.{v} k C] : Congruence (EnrichedDGCategory.homotopyRel k C) where
  equivalence :=
    { refl f := ⟨0, by rw [map_zero, sub_self]⟩
      symm := fun ⟨z, hz⟩ ↦ ⟨-z, by rw [map_neg, hz, neg_sub]⟩
      trans := fun ⟨z, hz⟩ ⟨w, hw⟩ ↦ ⟨z + w, by rw [map_add, hz, hw, sub_add_sub_cancel]⟩ }
  comp_left f := fun ⟨z, hz⟩ ↦ ⟨EnrichedDGCategory.comp (k := k) 1 0 1 (by norm_num) z f.1, by
    rw [EnrichedDGCategory.leibniz (k := k) 1 0 1 0 (-1) 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), hz, LinearMap.mem_ker.1 f.2, map_zero, smul_zero, add_zero,
      LinearMap.map_sub₂]
    rfl⟩
  comp_right g := fun ⟨z, hz⟩ ↦ ⟨EnrichedDGCategory.comp (k := k) 0 1 1 (by norm_num) g.1 z,
    by
    rw [EnrichedDGCategory.leibniz (k := k) 0 1 1 (-1) 0 0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), LinearMap.mem_ker.1 g.2, LinearMap.map_zero₂,
      Int.negOnePow_zero, one_smul, zero_add, hz, map_sub]
    rfl⟩

/-- `Hom_{hC}(X, Y) = H_0(Map(X, Y))`: two cycles have the same class in `hC` exactly when
their difference is a boundary. -/
theorem homotopyCategory_map_eq_iff {k : Type*} [CommRing k] {C : Type u}
    [EnrichedDGCategory.{v} k C] {X Y : EnrichedDGCategory.ZeroCycles k C} (f g : X ⟶ Y) :
    (Quotient.functor (EnrichedDGCategory.homotopyRel k C)).map f =
        (Quotient.functor (EnrichedDGCategory.homotopyRel k C)).map g ↔
      ∃ z : (EnrichedDGCategory.hom (k := k) X.as Y.as).X 1,
        ((EnrichedDGCategory.hom (k := k) X.as Y.as).d 1 0).hom z =
          Subtype.val f - Subtype.val g :=
  Quotient.functor_map_eq_iff _ f g

/-- Cycles whose difference is a boundary have the same class in `hC`. -/
theorem homotopyCategory_map_eq_of_boundary {k : Type*} [CommRing k] {C : Type u}
    [EnrichedDGCategory.{v} k C] {X Y : C}
    (f g : EnrichedDGCategory.ZeroCycles.mk (k := k) X ⟶ .mk Y)
    (z : (EnrichedDGCategory.hom (k := k) X Y).X 1)
    (hz : ((EnrichedDGCategory.hom (k := k) X Y).d 1 0).hom z = Subtype.val f - Subtype.val g) :
    (CategoryTheory.Quotient.functor (EnrichedDGCategory.homotopyRel k C)).map f =
      (CategoryTheory.Quotient.functor (EnrichedDGCategory.homotopyRel k C)).map g :=
  CategoryTheory.Quotient.sound (r := EnrichedDGCategory.homotopyRel k C) ⟨z, hz⟩

/-- If every `Map(X, Y)_1` is zero, then `C₀ → hC` is faithful (`hC` agrees with
`C₀`). -/
theorem faithful_of_subsingleton {k : Type*} [CommRing k] {C : Type u}
    [EnrichedDGCategory.{v} k C]
    (h : ∀ X Y : C, Subsingleton ((EnrichedDGCategory.hom (k := k) X Y).X 1)) :
    (Quotient.functor (EnrichedDGCategory.homotopyRel k C) :
      EnrichedDGCategory.ZeroCycles k C ⥤ EnrichedDGCategory.HomotopyCategory k C).Faithful where
  map_injective {X Y} f g hfg := by
    obtain ⟨z, hz⟩ := (Quotient.functor_map_eq_iff _ f g).1 hfg
    rw [Subsingleton.elim z 0, map_zero] at hz
    exact Subtype.ext (sub_eq_zero.1 hz.symm)

/-- The homotopy relation at concrete inputs: for the algebra `ℤ` in degree `0` the identity is
not homotopic to `0` (`Map_1 = 0`); in the Laurent dg category it is (`id = d(t)`). -/
theorem homotopyRel_decide :
    ¬ EnrichedDGCategory.homotopyRel ℤ (AlgObj ℤ ℤ) (𝟙 (algPt ℤ ℤ)) ⟨0, Submodule.zero_mem _⟩ ∧
      EnrichedDGCategory.homotopyRel ℤ Unit (𝟙 pt) ⟨0, LinearMap.mem_ker.2 rfl⟩ := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, ⟨(1 : ℤ), rfl⟩⟩
  have h1 := congrArg Subtype.val hz
  exact one_ne_zero (h1.symm.trans rfl)

/-- In `hC` of the algebra `ℤ` in degree `0`, the identity and the zero cycle stay distinct. -/
theorem alg_homotopyCategory_id_ne_zero :
    (Quotient.functor (EnrichedDGCategory.homotopyRel ℤ (AlgObj ℤ ℤ))).map (𝟙 (algPt ℤ ℤ)) ≠
      (Quotient.functor (EnrichedDGCategory.homotopyRel ℤ (AlgObj ℤ ℤ))).map
        (⟨0, Submodule.zero_mem _⟩ : algPt ℤ ℤ ⟶ algPt ℤ ℤ) := by
  intro h
  obtain ⟨z, hz⟩ := (Quotient.functor_map_eq_iff _ _ _).1 h
  have h1 := congrArg Subtype.val hz
  exact one_ne_zero (h1.symm.trans rfl)

/-- `hC` of the Laurent dg category is trivial: any two morphisms `* → *` of `C₀` agree in `hC`,
as `d : Map_1 → Map_0` is the identity. -/
theorem laurent_homotopy_trivial (f g : EnrichedDGCategory.ZeroCycles.mk (k := ℤ) () ⟶ .mk ()) :
    (CategoryTheory.Quotient.functor (EnrichedDGCategory.homotopyRel ℤ Unit)).map f =
      (CategoryTheory.Quotient.functor (EnrichedDGCategory.homotopyRel ℤ Unit)).map g :=
  CategoryTheory.Quotient.sound (r := EnrichedDGCategory.homotopyRel ℤ Unit)
    ⟨Subtype.val f - Subtype.val g, rfl⟩

/-- For the dg category `Ch(A)`, two chain maps have the same class in `hC` exactly
when they agree in Mathlib's homotopy category `K(A)` (of the cochain complexes
`n ↦ M_{-n}`). -/
theorem chDG_homotopyCategory_map_eq_iff {A : Type u} [Category.{v} A] [Preadditive A]
    {M N : ChainComplex A ℤ} (φ ψ : M ⟶ N) :
    (Quotient.functor (EnrichedDGCategory.homotopyRel ℤ (ChainComplex A ℤ))).map (chToC0 φ) =
        (Quotient.functor (EnrichedDGCategory.homotopyRel ℤ (ChainComplex A ℤ))).map
          (chToC0 ψ) ↔
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
          ((cochainComplexEquivalence A).functor.map φ) =
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
          ((cochainComplexEquivalence A).functor.map ψ) := by
  rw [Quotient.functor_map_eq_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact HomotopyCategory.eq_of_homotopy _ _
      ((Cochain.equivHomotopy _ _).symm ⟨z, sub_eq_iff_eq_add.1 hz.symm⟩)
  · intro h
    obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ (HomotopyCategory.homotopyOfEq _ _ h)
    exact ⟨z, (sub_eq_iff_eq_add.2 hz).symm⟩

/-- A dg functor sends degree-0 cycles to degree-0 cycles (it is a chain map). -/
theorem dgFunctor_map_cycle {k : Type*} [CommRing k] {C D : Type u} [EnrichedDGCategory.{v} k C]
    [EnrichedDGCategory.{v} k D] (F : EnrichedDGFunctor k C D) {X Y : C}
    (x : (EnrichedDGCategory.hom (k := k) X Y).X 0)
    (hx : ((EnrichedDGCategory.hom (k := k) X Y).d 0 (-1)).hom x = 0) :
    ((EnrichedDGCategory.hom (k := k) (F.obj X) (F.obj Y)).d 0 (-1)).hom
      (((F.map X Y).f 0).hom x) = 0 := by
  have h := congrArg (fun φ ↦ φ.hom x) ((F.map X Y).comm 0 (-1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero] at h
  exact h

/-- A dg functor `F` induces a functor `C₀ → D₀` acting by `F` on objects (the statement says
nothing about morphisms). -/
theorem dgFunctor_underlying {k : Type*} [CommRing k] {C D : Type u}
    [EnrichedDGCategory.{v} k C] [EnrichedDGCategory.{v} k D] (F : EnrichedDGFunctor k C D) :
    ∃ G : EnrichedDGCategory.ZeroCycles k C ⥤ EnrichedDGCategory.ZeroCycles k D,
      ∀ X : EnrichedDGCategory.ZeroCycles k C, (G.obj X).as = F.obj X.as :=
  ⟨{ obj X := (EnrichedDGCategory.ZeroCycles.mk (F.obj X.as))
     map {X Y} f := (⟨((F.map X.as Y.as).f 0).hom f.1,
       LinearMap.mem_ker.2 (dgFunctor_map_cycle F f.1 (LinearMap.mem_ker.1 f.2))⟩ :
         EnrichedDGCategory.ZeroCycles.mk (k := k) (F.obj X.as) ⟶ .mk (F.obj Y.as))
     map_id X := Subtype.ext (F.map_id X.as)
     map_comp f g := Subtype.ext (F.map_comp 0 0 0 rfl g.1 f.1) },
    fun _ ↦ rfl⟩

/-- Every dg endofunctor of the Laurent dg category is nonzero in degree `0`, since it sends
`id = 1` to `1`. -/
theorem laurent_dgFunctor_ne_zero (F : EnrichedDGFunctor ℤ Unit Unit) :
    (F.map () ()).f 0 ≠ 0 := by
  intro h
  have h2 := F.map_id ()
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at h2
  exact (one_ne_zero : (1 : ℤ) ≠ 0) h2.symm

/-- The identity dg functor of the Laurent dg category fixes `5t`. -/
theorem dgFunctor_id_laurent :
    (((EnrichedDGFunctor.id (k := ℤ) Unit).map () ()).f 1).hom (5 : ℤ) = (5 : ℤ) := rfl

/-- The composite of two identity dg functors of the Laurent dg category fixes `5t`. -/
theorem dgFunctor_comp_laurent :
    ((((EnrichedDGFunctor.id (k := ℤ) Unit).comp (EnrichedDGFunctor.id Unit)).map () ()).f 1).hom
      (5 : ℤ) = (5 : ℤ) :=
  rfl

/-- `Unit` with the dg structure `laurent` has a dg endofunctor (witness the identity; the
statement forgets the witness). -/
theorem nonempty_dgFunctor_laurent : Nonempty (EnrichedDGFunctor ℤ Unit Unit) :=
  ⟨EnrichedDGFunctor.id Unit⟩

/-- `Cat_ℤ^dg` has an object (witness `Unit` with `laurent`; the statement forgets the
witness). -/
theorem nonempty_dgCat : Nonempty (DGCat.{0} ℤ) := ⟨⟨Unit⟩⟩

/-- Reduction mod 2 on the complexes: `ℤ[t, t⁻¹] → 𝔽₂[t, t⁻¹]`, a chain map. -/
noncomputable def reductionChainMap : laurentComplexOf ℤ ⟶ laurentComplexOf (ZMod 2) where
  f _ := ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    dsimp only [laurentComplexOf]
    split_ifs <;> simp

/-- Catalogue: ht-def-differential-graded-functor.
Reduction mod 2, `ℤ[t, t⁻¹] → 𝔽₂[t, t⁻¹]`, a map of dg algebras, as a dg functor between the
one-object dg categories (Lurie, Higher Algebra, Definition 1.3.1.18). -/
noncomputable def reductionModTwo :
    EnrichedDGFunctor ℤ (LaurentObj ℤ) (LaurentObj (ZMod 2)) where
  obj _ := .star
  map _ _ := reductionChainMap
  map_id _ := by simp [reductionChainMap, EnrichedDGCategory.id]
  map_comp _ _ _ _ g f := by
    simp only [reductionChainMap, EnrichedDGCategory.comp]
    exact map_mul (Int.castRingHom (ZMod 2)) (show ℤ from g) (show ℤ from f)

/-- The reduction dg functor sends `3t` to `t`. -/
theorem reductionModTwo_three :
    ((reductionModTwo.map .star .star).f 1).hom (3 : ℤ) = (1 : ZMod 2) := by
  simp [reductionModTwo, reductionChainMap]
  rfl

/-- Catalogue: ht-def-category-of-differential-graded-categories-over-k.
The dg algebra `ℤ[t, t⁻¹]` as an object of `Cat_ℤ^dg` (Lurie, Higher Algebra, Definition
1.3.1.18, final paragraph). `DGCat` has no clause of its own: its content is the parent
structure `str`. The object type is one point and the complex is acyclic. -/
noncomputable def laurentDGCat : DGCat.{0} ℤ := ⟨LaurentObj ℤ⟩

/-- `𝔽₂[t, t⁻¹]` as an object of `Cat_ℤ^dg`. -/
noncomputable def laurentModTwoDGCat : DGCat.{0} ℤ := ⟨LaurentObj (ZMod 2)⟩

/-- Reduction mod 2 is a morphism `ℤ[t, t⁻¹] ⟶ 𝔽₂[t, t⁻¹]` of `Cat_ℤ^dg`. -/
noncomputable def reductionModTwoHom : laurentDGCat ⟶ laurentModTwoDGCat := reductionModTwo

/-- In `Cat_ℤ^dg`, the composite `reductionModTwoHom ≫ 𝟙` sends `3t` to `t` (while `𝟙 ≫ 𝟙` on
`ℤ[t, t⁻¹]` fixes `3t`). -/
theorem dgCat_comp_reductionModTwo :
    (((reductionModTwoHom ≫ 𝟙 laurentModTwoDGCat : laurentDGCat ⟶ laurentModTwoDGCat).map
        .star .star).f 1).hom (3 : ℤ) = (1 : ZMod 2) ∧
      (((𝟙 laurentDGCat ≫ 𝟙 laurentDGCat : laurentDGCat ⟶ laurentDGCat).map
        .star .star).f 1).hom (3 : ℤ) = (3 : ℤ) :=
  ⟨reductionModTwo_three, rfl⟩

/-- Catalogue: ht-def-underlying-ordinary-category-of-a-differential-graded-catego. The object of the underlying category `C₀` of the dg algebra `ℤ[t, t⁻¹]` (Lurie, Higher
Algebra, Remark 1.3.1.4); here `d : Map_0 → Map_{-1}` is zero, so `Z_0 = Map_0` and the cycle
condition cuts nothing (degenerate). -/
def laurentUnderlyingObj : EnrichedDGCategory.ZeroCycles ℤ (LaurentObj ℤ) :=
  EnrichedDGCategory.ZeroCycles.mk .star

/-- `(τ≥0 M)_0` is the object of cycles `Z_0(M)` (of `d : M_0 → M_{-1}`). -/
theorem truncGEZero_X_zero {V : Type u} [Category.{v} V] [Abelian V] (M : ChainComplex V ℤ) :
    Nonempty (((truncGEZero V).obj M).X 0 ≅
      ((cochainComplexEquivalence V).functor.obj M).cycles 0) :=
  ⟨((cochainComplexEquivalence V).functor.obj M).truncLE'XIsoCycles
    (ComplexShape.embeddingUpIntLE 0) (by simp)
    ((ComplexShape.boundaryLE_embeddingUpIntLE_iff 0 0).2 rfl)⟩

/-- `(τ≥0 M)_{n+1} = M_{n+1}`. -/
theorem truncGEZero_X_succ {V : Type u} [Category.{v} V] [Abelian V] (M : ChainComplex V ℤ)
    (n : ℕ) : Nonempty (((truncGEZero V).obj M).X (n + 1) ≅ M.X (n + 1)) :=
  ⟨((cochainComplexEquivalence V).functor.obj M).truncLE'XIso
    (ComplexShape.embeddingUpIntLE 0) (i' := -(n + 1 : ℕ)) (by simp)
    (fun h ↦ by simp [ComplexShape.boundaryLE_embeddingUpIntLE_iff] at h) ≪≫
    M.XIsoOfEq (by simp)⟩

/-- The vertices of `dkNerve M = DK(τ≥0 M)` are the cycles `Z_0(M)`. -/
theorem dkNerve_vertices (M : ChainComplex AddCommGrpCat.{v} ℤ) :
    Nonempty ((dkNerve.obj M).obj (Opposite.op (SimplexCategory.mk 0)) ≃
      ((cochainComplexEquivalence AddCommGrpCat.{v}).functor.obj M).cycles 0) :=
  ⟨((forget AddCommGrpCat.{v}).mapIso (gammaZeroIso _ ≪≫
    ((cochainComplexEquivalence AddCommGrpCat.{v}).functor.obj M).truncLE'XIsoCycles
      (ComplexShape.embeddingUpIntLE 0) (by simp)
      ((ComplexShape.boundaryLE_embeddingUpIntLE_iff 0 0).2 rfl))).toEquiv⟩

/-- `Map_{Ch(A)_{≥0}}(M, N)_p = ∏ₙ Hom(M_n, N_{n+p})` vanishes in negative degrees when `M` is
concentrated in degree `0`. -/
theorem homComplexNat_X_isZero {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
    (M N : ChainComplex A ℕ) (hM : ∀ n, n ≠ 0 → IsZero (M.X n)) {p : ℤ} (hp : p < 0) :
    IsZero ((homComplexNat M N).X p) := by
  have : Subsingleton ((homComplexNat M N).X p) := by
    refine ⟨fun a b ↦ Cochain.ext _ _ fun q r hqr ↦ ?_⟩
    change q + -p = r at hqr
    by_cases hq : q = 0
    · exact ((isZero_extend_X_of_pos N (q := r) (by omega)).of_iso
        ((N.extend _).XIsoOfEq (neg_neg r))).eq_of_tgt _ _
    · exact ((isZero_extend_X_of_ne M hM (q := q) hq).of_iso
        ((M.extend _).XIsoOfEq (neg_neg q))).eq_of_src _ _
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- For `M = ℤ` concentrated in degree `0`, `Map_{Ch(Ab)_{≥0}}(M, M)_0 = Hom(ℤ, ℤ)` is nonzero: it
contains the identity cochain, whose degree-`0` component `𝟙 ℤ` is not zero. -/
theorem homComplexNat_single_X_zero_not_isZero :
    ¬ IsZero ((homComplexNat ((ChainComplex.single₀ AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of ℤ)) ((ChainComplex.single₀ AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of ℤ))).X 0) := by
  set M := (ChainComplex.single₀ AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)
  set K := (cochainComplexEquivalence AddCommGrpCat.{0}).functor.obj
    ((cochainComplexEquivalence AddCommGrpCat.{0}).inverse.obj
      (M.extend (ComplexShape.embeddingUpIntLE 0)))
  intro h
  have h1 : (Cochain.ofHom (𝟙 K) : Cochain K K 0) = 0 :=
    @Subsingleton.elim ((homComplexNat M M).X 0) (AddCommGrpCat.subsingleton_of_isZero h)
      (Cochain.ofHom (𝟙 K)) 0
  have h2 := congrArg (fun c : Cochain K K 0 ↦ c.v 0 0 (add_zero 0)) h1
  simp only [Cochain.ofHom_v, HomologicalComplex.id_f, Cochain.zero_v] at h2
  have hZ : IsZero (AddCommGrpCat.of ℤ) :=
    ((IsZero.iff_id_eq_zero _).2 h2).of_iso
      ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).symm ≪≫
        (M.extendXIso (ComplexShape.embeddingUpIntLE 0) (i := 0) (by simp)).symm ≪≫
        (M.extend _).XIsoOfEq (neg_neg 0).symm)
  exact zero_ne_one ((AddCommGrpCat.subsingleton_of_isZero hZ).elim (0 : ℤ) 1)

/-- The differential graded category `Ch(ℤ)`: chain complexes of abelian groups (`ℤ`-modules),
the source's own example, the instance `chDG` at `A = ModuleCat ℤ`. Degree `p` of `Map(M, N)` is
the product over `n` of `Hom(M_n, N_{n+p})` (Mathlib's cochains of degree `-p` of `n ↦ M_{-n}`),
the differential is Mathlib's `δ`, composition is composition of components.
See more: Lurie, Higher Algebra, §1.3.2, Definition 1.3.2.1, p. 88, which defines the dg category
`Ch(A)` of chain complexes; this declaration specializes it to `A = ModuleCat ℤ`.
Catalogue: ht-def-differential-graded-category. -/
noncomputable abbrev chModZDG :
    EnrichedDGCategory.{0} ℤ (ChainComplex (ModuleCat.{0} ℤ) ℤ) :=
  chDG

/-- Identification of the term (holds by `rfl`): degree `p` of
`Map(M, N)` in `Ch(ℤ)` is the group of families `M_n → N_{n+p}`, and `g ∘ f` is the composite
family `f` then `g`. -/
theorem chModZDG_hom_X_comp (M N P : ChainComplex (ModuleCat.{0} ℤ) ℤ) (p q n : ℤ)
    (h : p + q = n) (g : (EnrichedDGCategory.hom (self := chModZDG) N P).X p)
    (f : (EnrichedDGCategory.hom (self := chModZDG) M N).X q) :
    (EnrichedDGCategory.hom (self := chModZDG) M N).X p =
        ModuleCat.of ℤ (Cochain (cochainOf M) (cochainOf N) (-p)) ∧
      (EnrichedDGCategory.comp (self := chModZDG) p q n h g f : Cochain _ _ (-n)) =
        (f : Cochain (cochainOf M) (cochainOf N) (-q)).comp
          (g : Cochain (cochainOf N) (cochainOf P) (-p)) (by omega) :=
  ⟨rfl, rfl⟩

/-- Instance at `Ch(ℤ)` of the general `d_id` (true in every dg category; the first statement
specific to `Ch(ℤ)` is `chModZDG_homotopic_iff`): the identity of every chain complex is a
cycle, `d(id_M) = 0`.
See more: Lurie, Higher Algebra, Remark 1.3.1.2, p. 80, stated here for the dg category `Ch(ℤ)`.
-/
theorem chModZDG_d_id (M : ChainComplex (ModuleCat.{0} ℤ) ℤ) :
    ((EnrichedDGCategory.hom (self := chModZDG) M M).d 0 (-1)).hom
      (EnrichedDGCategory.id (self := chModZDG) M) = 0 :=
  @d_id ℤ _ _ chModZDG M

/-- The source's assertion on `Ch(A)` at `Ch(ℤ)`: two chain maps have the same class in the
homotopy category `hC` exactly when they are chain homotopic (agree in Mathlib's `K(ℤ)`).
See more: Lurie, Higher Algebra, Remark 1.3.2.2, p. 88; see also p. 79. -/
theorem chModZDG_homotopic_iff {M N : ChainComplex (ModuleCat.{0} ℤ) ℤ} (φ ψ : M ⟶ N) :
    (Quotient.functor (EnrichedDGCategory.homotopyRel ℤ (ChainComplex (ModuleCat.{0} ℤ) ℤ))).map
        (chToC0 φ) =
      (Quotient.functor
        (EnrichedDGCategory.homotopyRel ℤ (ChainComplex (ModuleCat.{0} ℤ) ℤ))).map (chToC0 ψ) ↔
      (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).map
          ((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.map φ) =
        (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).map
          ((cochainComplexEquivalence (ModuleCat.{0} ℤ)).functor.map ψ) :=
  chDG_homotopyCategory_map_eq_iff φ ψ

/-- In `Ch(ℤ)` the complex `ℤ[t, t⁻¹]` has a nonzero identity in `Map(M, M)_0`. `algDG` passes
this too; the separating clause is `chModZDG_unsigned_leibniz_fails`. -/
theorem chModZDG_separation :
    EnrichedDGCategory.id (self := chModZDG) laurentComplex ≠ 0 := by
  intro h
  have h2 := congrArg (fun c : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 0 ↦
    (c.v 0 0 (add_zero 0)).hom (1 : ℤ)) h
  change ((Cochain.ofHom (𝟙 (cochainOf laurentComplex)) : Cochain _ _ 0).v 0 0 _).hom (1 : ℤ) =
    ((0 : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 0).v 0 0 _).hom (1 : ℤ)
    at h2
  rw [Cochain.ofHom_v, Cochain.zero_v] at h2
  simp only [HomologicalComplex.id_f, ModuleCat.hom_id, ModuleCat.hom_zero] at h2
  exact (one_ne_zero : (1 : ℤ) ≠ 0) h2

/-- The degree-one element `s ∈ Map(M, M)_1` of `Ch(ℤ)` for `M = ℤ[t, t⁻¹]` whose every
component `M_n → M_{n+1}` is the identity of `ℤ`. -/
noncomputable def laurentContraction :
    (EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).X 1 :=
  (Cochain.mk fun _ _ _ ↦ 𝟙 (ModuleCat.of ℤ ℤ) : Cochain (cochainOf laurentComplex)
    (cochainOf laurentComplex) (-1))

/-- `ds = id`: the element `s` is a contracting homotopy of `ℤ[t, t⁻¹]` in `Ch(ℤ)`. -/
theorem laurentContraction_d :
    ((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 1 0).hom
      laurentContraction = EnrichedDGCategory.id (self := chModZDG) laurentComplex := by
  change δ (-1) 0 (Cochain.mk fun _ _ _ ↦ 𝟙 (ModuleCat.of ℤ ℤ) :
    Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) (-1)) = Cochain.ofHom (𝟙 _)
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  obtain rfl : p = q := by omega
  rw [δ_v (hnm := by norm_num) (q₁ := p - 1) (q₂ := p + 1) (hq₁ := rfl) (hq₂ := rfl),
    Cochain.ofHom_v, Int.negOnePow_zero, one_smul]
  show 𝟙 (ModuleCat.of ℤ ℤ) ≫ (if -p + 1 = -(p - 1) ∧ -(p - 1) % 2 = 1 then
      𝟙 (ModuleCat.of ℤ ℤ) else 0) + (if -(p + 1) + 1 = -p ∧ -p % 2 = 1 then
      𝟙 (ModuleCat.of ℤ ℤ) else 0) ≫ 𝟙 (ModuleCat.of ℤ ℤ) = 𝟙 (ModuleCat.of ℤ ℤ)
  split_ifs <;> first | omega | simp

/-- A failing competitor at `Ch(ℤ)`: the Leibniz rule without Lurie's sign,
`d(g ∘ f) = dg ∘ f + g ∘ df`, fails for `g = f = s` in degree `1` (it would give `s = -s`). -/
theorem chModZDG_unsigned_leibniz_fails :
    ¬ ∀ g f : (EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).X 1,
      ((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 2 1).hom
          (EnrichedDGCategory.comp (self := chModZDG) 1 1 2 rfl g f) =
        EnrichedDGCategory.comp (self := chModZDG) 0 1 1 rfl
            (((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 1
              0).hom g) f +
          EnrichedDGCategory.comp (self := chModZDG) 1 0 1 rfl g
            (((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 1
              0).hom f) := by
  intro h
  have h1 := h laurentContraction laurentContraction
  rw [EnrichedDGCategory.leibniz (self := chModZDG) 1 1 2 0 0 1 rfl rfl rfl rfl,
    laurentContraction_d, EnrichedDGCategory.comp_id, add_right_inj, Int.negOnePow_one] at h1
  have h3 : ((-1 : ℤˣ) • (laurentContraction : Cochain (cochainOf laurentComplex)
      (cochainOf laurentComplex) (-1))) = laurentContraction := h1
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at h3
  have h4 : -(laurentContraction : Cochain (cochainOf laurentComplex)
      (cochainOf laurentComplex) (-1)) = laurentContraction := h3
  have h2 := congrArg (fun c : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) (-1) ↦
    (c.v 0 (-1) rfl).hom (1 : ℤ)) h4
  change -(1 : ℤ) = 1 at h2
  omega

/-- A second failing competitor at `Ch(ℤ)`: the Leibniz rule with the sign `(-1)^q` of the right
factor, `d(g ∘ f) = dg ∘ f + (-1)^q g ∘ df`, fails for `g = id` (`p = 0`) and `f = s` (`q = 1`):
it would give `id = -id`. Lurie's sign `(-1)^p` gives `id = id` there. -/
theorem chModZDG_right_signed_leibniz_fails :
    ¬ ∀ (g : (EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).X 0)
      (f : (EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).X 1),
      ((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 1 0).hom
          (EnrichedDGCategory.comp (self := chModZDG) 0 1 1 rfl g f) =
        EnrichedDGCategory.comp (self := chModZDG) (-1) 1 0 rfl
            (((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 0
              (-1)).hom g) f +
          (1 : ℤ).negOnePow • EnrichedDGCategory.comp (self := chModZDG) 0 0 0 rfl g
            (((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 1
              0).hom f) := by
  intro h
  have h1 := h (EnrichedDGCategory.id (self := chModZDG) laurentComplex) laurentContraction
  rw [EnrichedDGCategory.id_comp (self := chModZDG), laurentContraction_d, chModZDG_d_id,
    map_zero (EnrichedDGCategory.comp (self := chModZDG) (-1) 1 0 rfl), LinearMap.zero_apply,
    zero_add, EnrichedDGCategory.id_comp (self := chModZDG),
    Int.negOnePow_one] at h1
  have h3 : (EnrichedDGCategory.id (self := chModZDG) laurentComplex : Cochain
      (cochainOf laurentComplex) (cochainOf laurentComplex) 0) =
      (-1 : ℤˣ) • (EnrichedDGCategory.id (self := chModZDG) laurentComplex : Cochain
      (cochainOf laurentComplex) (cochainOf laurentComplex) 0) := h1
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul] at h3
  have h2 := congrArg (fun c : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 0 ↦
    (c.v 0 0 (add_zero 0)).hom (1 : ℤ)) h3
  change (1 : ℤ) = -1 at h2
  omega

/-- Chain maps compose in `C₀` of `Ch(A)` as in `Ch(A)`: `chToC0 (φ ≫ ψ) = chToC0 φ ≫ chToC0 ψ`. -/
theorem chToC0_comp {A : Type u} [Category.{v} A] [Preadditive A] {M N P : ChainComplex A ℤ}
    (φ : M ⟶ N) (ψ : N ⟶ P) : chToC0 (φ ≫ ψ) = chToC0 φ ≫ chToC0 ψ := by
  refine Subtype.ext ?_
  change Cochain.ofHom ((cochainComplexEquivalence A).functor.map (φ ≫ ψ)) =
    (Cochain.ofHom ((cochainComplexEquivalence A).functor.map φ)).comp
      (Cochain.ofHom ((cochainComplexEquivalence A).functor.map ψ)) (add_zero 0)
  rw [Functor.map_comp, Cochain.ofHom_comp]

/-- Identification of `C₀` of `Ch(A)` (our proof; Lurie's Remark 1.3.1.4 prints the definition
only): the morphisms
`M ⟶ N` of `C₀` are exactly the chain maps `M ⟶ N`, via `chToC0`. -/
theorem chToC0_bijective {A : Type u} [Category.{v} A] [Preadditive A] (M N : ChainComplex A ℤ) :
    Function.Bijective
      (chToC0 : (M ⟶ N) → (EnrichedDGCategory.ZeroCycles.mk (k := ℤ) M ⟶ .mk N)) := by
  refine ⟨fun φ ψ h ↦ (cochainComplexEquivalence A).functor.map_injective
    (Cochain.ofHom_injective (congrArg Subtype.val h)), fun f ↦ ?_⟩
  let c : Cocycle (cochainOf M) (cochainOf N) 0 :=
    Cocycle.mk (f.1 : Cochain (cochainOf M) (cochainOf N) 0) 1 (zero_add 1)
      (LinearMap.mem_ker.1 f.2)
  refine ⟨(cochainComplexEquivalence A).functor.preimage (Cocycle.homOf c), Subtype.ext ?_⟩
  change Cochain.ofHom ((cochainComplexEquivalence A).functor.map
    ((cochainComplexEquivalence A).functor.preimage (Cocycle.homOf c))) = (c : Cochain _ _ 0)
  rw [Functor.map_preimage, Cocycle.cochain_ofHom_homOf_eq_coe]

/-- For `Ch(A)` the underlying ordinary category is the category of chain complexes and chain
maps. -/
theorem zeroCycleCategory_chainComplex {A : Type u} [Category.{v} A] [Preadditive A] :
    ∃ F : ChainComplex A ℤ ⥤ EnrichedDGCategory.zeroCycleCategory.{v} ℤ (ChainComplex A ℤ),
      F.IsEquivalence ∧ ∀ M,
        EnrichedDGCategory.ZeroCycles.as (k := ℤ) (C := ChainComplex A ℤ) (F.obj M) = M := by
  let F : ChainComplex A ℤ ⥤ EnrichedDGCategory.ZeroCycles ℤ (ChainComplex A ℤ) :=
    { obj := fun M => (EnrichedDGCategory.ZeroCycles.mk M)
      map := fun φ => chToC0 φ
      map_id := fun M => Subtype.ext ((congrArg Cochain.ofHom
        ((cochainComplexEquivalence A).functor.map_id M)).trans rfl)
      map_comp := fun φ ψ => chToC0_comp φ ψ }
  have hfull : F.Full := ⟨fun f => (chToC0_bijective _ _).2 f⟩
  have hfaithful : F.Faithful := ⟨fun h => (chToC0_bijective _ _).1 h⟩
  have hsurj : F.EssSurj := ⟨fun X => ⟨X.as, ⟨Iso.refl _⟩⟩⟩
  exact ⟨F, { faithful := hfaithful, full := hfull, essSurj := hsurj }, fun _ => rfl⟩

/-- Catalogue: ht-def-underlying-ordinary-category-of-a-differential-graded-catego. The complex `ℤ[t, t⁻¹]` (`ℤ` in every degree, `d_n = id` for `n` odd) as an object of the
underlying category `C₀` of `Ch(ℤ)` (Lurie, Higher Algebra, Remark 1.3.1.4). Here
`d : Map_0 → Map_{-1}` is not zero, so the cycle condition cuts (`underlying_cycle_separation`). -/
noncomputable def laurentChUnderlying :
    EnrichedDGCategory.ZeroCycles ℤ (ChainComplex (ModuleCat.{0} ℤ) ℤ) :=
  (EnrichedDGCategory.ZeroCycles.mk laurentComplex)

/-- First theorem at `laurentChUnderlying`: every endomorphism of `ℤ[t, t⁻¹]` in `C₀` of `Ch(ℤ)`
is `chToC0` of exactly one chain map `ℤ[t, t⁻¹] ⟶ ℤ[t, t⁻¹]`. -/
theorem laurentChUnderlying_hom_chainMap (f : laurentChUnderlying ⟶ laurentChUnderlying) :
    ∃! φ : laurentComplex ⟶ laurentComplex, chToC0 φ = f :=
  (chToC0_bijective laurentComplex laurentComplex).existsUnique f

/-- The degree-`0` element of `Map(M, M)` in `Ch(ℤ)`, `M = ℤ[t, t⁻¹]`, that is `𝟙` on `M_1` and
`0` on every other `M_n`. -/
noncomputable def laurentChNonCycle :
    (EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).X 0 :=
  (Cochain.mk fun p _ _ ↦ if p = -1 then 𝟙 (ModuleCat.of ℤ ℤ) else 0 :
    Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 0)

/-- `laurentChNonCycle` is not a cycle: `d` of it is `𝟙` on the component `M_1 → M_0`. -/
theorem laurentChNonCycle_d_ne_zero :
    ((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 0 (-1)).hom
      laurentChNonCycle ≠ 0 := by
  intro h
  have h2 := congrArg (fun c : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 1 ↦
    (c.v (-1) 0 (by norm_num)).hom (1 : ℤ)) h
  change ((δ 0 1 (Cochain.mk fun p _ _ ↦ if p = -1 then 𝟙 (ModuleCat.of ℤ ℤ) else 0 :
    Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 0)).v (-1) 0 _).hom (1 : ℤ) =
    ((0 : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 1).v (-1) 0
      (by norm_num)).hom (1 : ℤ) at h2
  rw [δ_v (hnm := by norm_num) (q₁ := -1) (q₂ := 0) (hq₁ := by norm_num) (hq₂ := by norm_num),
    Cochain.zero_v, Cochain.mk_v, Cochain.mk_v] at h2
  change (𝟙 (ModuleCat.of ℤ ℤ) ≫ (if (0 : ℤ) + 1 = -(-1) ∧ -(-1 : ℤ) % 2 = 1 then
      𝟙 (ModuleCat.of ℤ ℤ) else 0) + (1 : ℤ).negOnePow • ((if -(0 : ℤ) + 1 = -(-1) ∧
      -(-1 : ℤ) % 2 = 1 then 𝟙 (ModuleCat.of ℤ ℤ) else 0) ≫ 0)).hom (1 : ℤ) = 0 at h2
  rw [if_pos (by norm_num), Limits.comp_zero, smul_zero, add_zero, Category.id_comp,
    ModuleCat.hom_id, LinearMap.id_apply] at h2
  exact one_ne_zero h2

/-- Separation: at `laurentChUnderlying` some degree-`0` element of `Map(M, M)` is no morphism of
`C₀` (the cycle condition cuts); at the degenerate `laurentUnderlyingObj` every degree-`0` element
of `Map(*, *)` is a morphism of `C₀` (`d_0 = 0`, so the cycle condition cuts nothing). -/
theorem underlying_cycle_separation :
    (∃ x : (EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).X 0,
      ¬ ∃ f : laurentChUnderlying ⟶ laurentChUnderlying, Subtype.val f = x) ∧
    ∀ x : (EnrichedDGCategory.hom (k := ℤ) (LaurentObj.star : LaurentObj ℤ) .star).X 0,
      ∃ f : laurentUnderlyingObj ⟶ laurentUnderlyingObj, Subtype.val f = x :=
  ⟨⟨laurentChNonCycle, fun hf ↦ laurentChNonCycle_d_ne_zero
      ((underlying_hom_iff (k := ℤ) laurentComplex laurentComplex laurentChNonCycle).1 hf)⟩,
    fun x ↦ (underlying_hom_iff (k := ℤ) LaurentObj.star LaurentObj.star x).2 rfl⟩

/-- The cycle condition matters in `C₀`: some differential graded category has two objects with
a nonzero element of degree `0` between them and at most one morphism in the underlying ordinary
category, as the Laurent complex and `ℤ` in degree `0` in `Ch(ℤ)`. -/
theorem exists_degreeZero_not_morphism :
    ∃ (C : Type 1) (_ : EnrichedDGCategory.{0} ℤ C)
      (X Y : EnrichedDGCategory.zeroCycleCategory.{0} ℤ C),
        Subsingleton (X ⟶ Y) ∧
          Nontrivial ((EnrichedDGCategory.hom (k := ℤ)
            (EnrichedDGCategory.ZeroCycles.as (k := ℤ) (C := C) X)
            (EnrichedDGCategory.ZeroCycles.as (k := ℤ) (C := C) Y)).X 0) := by
  let N : ChainComplex (ModuleCat.{0} ℤ) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  refine ⟨ChainComplex (ModuleCat.{0} ℤ) ℤ, chModZDG,
    (laurentComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ), (N : ChainComplex (ModuleCat.{0} ℤ) ℤ),
    ?_, ?_⟩
  · have h0 : ∀ f : laurentComplex ⟶ N, f.f 0 = 0 := fun f => by
      have h := f.comm 1 0
      rw [HomologicalComplex.single_obj_d, Limits.comp_zero] at h
      change 0 = (if (0 : ℤ) + 1 = 1 ∧ (1 : ℤ) % 2 = 1 then
        𝟙 (ModuleCat.of ℤ ℤ) else 0) ≫ f.f 0 at h
      rw [if_pos (by norm_num), Category.id_comp] at h
      exact h.symm
    refine ⟨fun a b => ?_⟩
    obtain ⟨φ, rfl⟩ := (chToC0_bijective laurentComplex N).2 a
    obtain ⟨ψ, rfl⟩ := (chToC0_bijective laurentComplex N).2 b
    rw [HomologicalComplex.to_single_hom_ext ((h0 φ).trans (h0 ψ).symm)]
  · let c : Cochain (cochainOf laurentComplex) (cochainOf N) 0 := Cochain.ofHoms fun p =>
      if hp : -p = 0 then
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ) (-p)
          hp).inv
      else 0
    refine ⟨⟨c, 0, fun h => ?_⟩⟩
    have h1 := congrArg (fun d : Cochain (cochainOf laurentComplex) (cochainOf N) 0 =>
      d.v 0 0 (add_zero 0)) h
    simp only [c, Cochain.ofHoms_v] at h1
    have h2 : 𝟙 (ModuleCat.of ℤ ℤ) = 0 :=
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.down ℤ) 0 (ModuleCat.of ℤ ℤ) (-0)
        neg_zero).inv_hom_id.symm.trans
        ((congrArg (· ≫ _) ((dif_pos neg_zero).symm.trans (h1.trans rfl))).trans Limits.zero_comp)
    have h3 : (1 : ℤ) = 0 := congrArg (fun g => g.hom (1 : ℤ)) h2
    exact one_ne_zero h3

/-- The functor `C₀ → D₀` induced by a dg functor `F`: `F` on objects, and the degree-`0`
component of `F` on cycles. -/
def dgFunctorUnderlying {k : Type*} [CommRing k] {C D : Type u} [EnrichedDGCategory.{v} k C]
    [EnrichedDGCategory.{v} k D] (F : EnrichedDGFunctor k C D) :
    EnrichedDGCategory.ZeroCycles k C ⥤ EnrichedDGCategory.ZeroCycles k D where
  obj X := (EnrichedDGCategory.ZeroCycles.mk (F.obj X.as))
  map {X Y} f := ⟨((F.map X.as Y.as).f 0).hom f.1,
    LinearMap.mem_ker.2 (dgFunctor_map_cycle F f.1 (LinearMap.mem_ker.1 f.2))⟩
  map_id X := Subtype.ext (F.map_id X.as)
  map_comp f g := Subtype.ext (F.map_comp 0 0 0 rfl g.1 f.1)

/-- A dg functor `F` induces a functor `C₀ → D₀` acting by `F` on objects and by the degree-`0`
component of `F` on morphisms. -/
theorem dgFunctor_underlying_map {k : Type*} [CommRing k] {C D : Type u}
    [EnrichedDGCategory.{v} k C] [EnrichedDGCategory.{v} k D] (F : EnrichedDGFunctor k C D) :
    (∀ X : EnrichedDGCategory.ZeroCycles k C, ((dgFunctorUnderlying F).obj X).as = F.obj X.as) ∧
      ∀ {X Y : EnrichedDGCategory.ZeroCycles k C} (f : X ⟶ Y),
        Subtype.val ((dgFunctorUnderlying F).map f) = ((F.map X.as Y.as).f 0).hom f.1 :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- First theorem at `reductionModTwo`: on `End(*) = ℤ` of `C₀` the induced functor sends the
cycle `3` to `1`, and `C₀ → D₀` is not faithful. -/
theorem reductionModTwo_underlying :
    Subtype.val ((dgFunctorUnderlying reductionModTwo).map
        (⟨(3 : ℤ), LinearMap.mem_ker.2 rfl⟩ : laurentUnderlyingObj ⟶ laurentUnderlyingObj)) =
      (1 : ZMod 2) ∧ ¬ (dgFunctorUnderlying reductionModTwo).Faithful := by
  refine ⟨rfl, fun hF ↦ ?_⟩
  have h := (dgFunctorUnderlying reductionModTwo).map_injective (X := laurentUnderlyingObj)
    (Y := laurentUnderlyingObj) (a₁ := ⟨(2 : ℤ), LinearMap.mem_ker.2 rfl⟩)
    (a₂ := ⟨(0 : ℤ), LinearMap.mem_ker.2 rfl⟩) (Subtype.ext rfl)
  have h2 : (2 : ℤ) = 0 := congrArg Subtype.val h
  exact absurd h2 (by norm_num)

/-- Non-example at `EnrichedDGFunctor`: the chain map `2 • 𝟙` of `ℤ[t, t⁻¹]` is the map of no dg
endofunctor of `LaurentObj ℤ`, since `α(id) = id` would give `2 = 1`. -/
theorem twoId_not_dgFunctor_map (F : EnrichedDGFunctor ℤ (LaurentObj ℤ) (LaurentObj ℤ)) :
    F.map .star .star ≠ (2 : ℤ) • 𝟙 (laurentComplexOf ℤ) := by
  intro h
  have h1 := F.map_id .star
  rw [h, HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f, ModuleCat.hom_zsmul] at h1
  change (2 : ℤ) • (1 : ℤ) = 1 at h1
  exact absurd h1 (by norm_num)

/-- Reduction mod 4 on the complexes: `ℤ[t, t⁻¹] → (ℤ/4)[t, t⁻¹]`, a chain map. -/
noncomputable def reductionFourChainMap : laurentComplexOf ℤ ⟶ laurentComplexOf (ZMod 4) where
  f _ := ModuleCat.ofHom (Int.castRingHom (ZMod 4)).toAddMonoidHom.toIntLinearMap
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    dsimp only [laurentComplexOf]
    split_ifs <;> simp only [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_zero,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply, map_zero]

/-- Reduction mod 2 on the complexes: `(ℤ/4)[t, t⁻¹] → 𝔽₂[t, t⁻¹]`, a chain map. -/
noncomputable def reductionFourTwoChainMap :
    laurentComplexOf (ZMod 4) ⟶ laurentComplexOf (ZMod 2) where
  f _ := ModuleCat.ofHom
    (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    dsimp only [laurentComplexOf]
    split_ifs <;> simp only [ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_zero,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply, map_zero]

/-- Reduction mod 4, `ℤ[t, t⁻¹] → (ℤ/4)[t, t⁻¹]`, as a dg functor. -/
noncomputable def reductionModFour :
    EnrichedDGFunctor ℤ (LaurentObj ℤ) (LaurentObj (ZMod 4)) where
  obj _ := .star
  map _ _ := reductionFourChainMap
  map_id _ := map_one (Int.castRingHom (ZMod 4))
  map_comp _ _ _ _ g f := by
    simp only [reductionFourChainMap, EnrichedDGCategory.comp]
    exact map_mul (Int.castRingHom (ZMod 4)) (show ℤ from g) (show ℤ from f)

/-- Reduction mod 2, `(ℤ/4)[t, t⁻¹] → 𝔽₂[t, t⁻¹]`, as a dg functor. -/
noncomputable def reductionFourTwo :
    EnrichedDGFunctor ℤ (LaurentObj (ZMod 4)) (LaurentObj (ZMod 2)) where
  obj _ := .star
  map _ _ := reductionFourTwoChainMap
  map_id _ := map_one (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))
  map_comp _ _ _ _ g f := by
    simp only [reductionFourTwoChainMap, EnrichedDGCategory.comp]
    exact map_mul (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) (show ZMod 4 from g)
      (show ZMod 4 from f)

/-- `(ℤ/4)[t, t⁻¹]` as an object of `Cat_ℤ^dg`. -/
noncomputable def laurentModFourDGCat : DGCat.{0} ℤ := ⟨LaurentObj (ZMod 4)⟩

/-- Reduction mod 4 as a morphism `ℤ[t, t⁻¹] ⟶ (ℤ/4)[t, t⁻¹]` of `Cat_ℤ^dg`. -/
noncomputable def reductionModFourHom : laurentDGCat ⟶ laurentModFourDGCat := reductionModFour

/-- Reduction mod 2 as a morphism `(ℤ/4)[t, t⁻¹] ⟶ 𝔽₂[t, t⁻¹]` of `Cat_ℤ^dg`. -/
noncomputable def reductionFourTwoHom : laurentModFourDGCat ⟶ laurentModTwoDGCat :=
  reductionFourTwo

/-- Composition in `Cat_ℤ^dg` of two non-identity morphisms: `ℤ[t, t⁻¹] → (ℤ/4)[t, t⁻¹]` then
`(ℤ/4)[t, t⁻¹] → 𝔽₂[t, t⁻¹]` is reduction mod 2, and it sends `3t` to `t`. -/
theorem dgCat_comp_modFour :
    reductionModFourHom ≫ reductionFourTwoHom = reductionModTwoHom ∧
      (((reductionModFourHom ≫ reductionFourTwoHom : laurentDGCat ⟶ laurentModTwoDGCat).map
        .star .star).f 1).hom (3 : ℤ) = (1 : ZMod 2) := by
  have h : reductionFourChainMap ≫ reductionFourTwoChainMap = reductionChainMap := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    change ZMod.cast ((x : ℤ) : ZMod 4) = ((x : ℤ) : ZMod 2)
    exact ZMod.cast_intCast (by norm_num : 2 ∣ 4) x
  have h2 : reductionModFourHom ≫ reductionFourTwoHom = reductionModTwoHom := by
    change EnrichedDGFunctor.comp reductionModFour reductionFourTwo = reductionModTwo
    unfold EnrichedDGFunctor.comp reductionModFour reductionFourTwo reductionModTwo
    simp only [h]
  exact ⟨h2, h2 ▸ reductionModTwo_three⟩

/-- The complex `ℤ` in every degree with zero differential. -/
noncomputable def formalComplex : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0

/-- The full dg subcategory of a dg category `C` on a family `ι : I → C` of objects:
`Map(i, j) = Map(ι i, ι j)`, with the composition and the identities of `C`. -/
abbrev fullDG {k : Type*} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {I : Type*}
    (ι : I → C) : EnrichedDGCategory.{v} k I where
  hom i j := EnrichedDGCategory.hom (k := k) (ι i) (ι j)
  comp p q n h := EnrichedDGCategory.comp (k := k) p q n h
  id i := EnrichedDGCategory.id (k := k) (ι i)
  leibniz p q n p' q' n' h hp hq hn g f :=
    EnrichedDGCategory.leibniz (k := k) p q n p' q' n' h hp hq hn g f
  id_comp q f := EnrichedDGCategory.id_comp (k := k) q f
  comp_id p g := EnrichedDGCategory.comp_id (k := k) p g
  assoc p q r pq qr n h₁ h₂ h₃ h₄ h g f :=
    EnrichedDGCategory.assoc (k := k) p q r pq qr n h₁ h₂ h₃ h₄ h g f

/-- The objects `ℤ[t, t⁻¹]` (at `true`) and `ℤ` with zero differential (at `false`) of `Ch(ℤ)`. -/
noncomputable def boolComplex : Bool → ChainComplex (ModuleCat.{0} ℤ) ℤ
  | true => laurentComplex
  | false => formalComplex

/-- Catalogue: ht-def-category-of-differential-graded-categories-over-k.
The full dg subcategory of `Ch(ℤ)` on the two complexes `ℤ[t, t⁻¹]` (`true`, acyclic) and `ℤ` in
every degree with zero differential (`false`, not acyclic), an object of `Cat_ℤ^dg` (Lurie,
Higher Algebra, Definition 1.3.1.18, final paragraph). It is small: objects `Bool`, hom modules
in `Type`. `DGCat` has no clause of its own: its content is the parent structure `str`.
No morphism of `Cat_ℤ^dg` at this object is given here; composites are at `laurentDGCat`
(`dgCat_comp_modFour`). -/
noncomputable def chBoolDGCat : DGCat.{0} ℤ :=
  @DGCat.mk ℤ _ Bool (fullDG (k := ℤ) boolComplex)

/-- Identification of the term (holds by `rfl`): `Map(i, j)` in
`chBoolDGCat` is `Map(ι i, ι j)` in `Ch(ℤ)`. -/
theorem chBoolDGCat_hom (i j : Bool) :
    EnrichedDGCategory.hom (k := ℤ) (C := chBoolDGCat.α) i j =
      EnrichedDGCategory.hom (self := chModZDG) (boolComplex i) (boolComplex j) :=
  rfl

/-- In `Ch(ℤ)`, the identity of `ℤ` with zero differential is no boundary: `d = 0` on `Map_1`,
and the identity is not `0`. -/
theorem formalComplex_id_not_boundary
    (z : Cochain (cochainOf formalComplex) (cochainOf formalComplex) (-1)) :
    δ (-1) 0 z ≠ Cochain.ofHom (𝟙 (cochainOf formalComplex)) - 0 := by
  intro hz
  have h2 := congrArg (fun c : Cochain (cochainOf formalComplex) (cochainOf formalComplex) 0 ↦
    (c.v 0 0 (add_zero 0)).hom (1 : ℤ)) hz
  simp only [sub_zero, Cochain.ofHom_v] at h2
  rw [δ_v (hnm := by norm_num) (q₁ := -1) (q₂ := 1) (hq₁ := by norm_num) (hq₂ := by norm_num)]
    at h2
  have hd : ∀ i j : ℤ, (cochainOf formalComplex).d i j = 0 := fun _ _ ↦ rfl
  rw [hd, hd, Limits.comp_zero, Limits.zero_comp, smul_zero, add_zero, HomologicalComplex.id_f,
    ModuleCat.hom_id] at h2
  exact zero_ne_one (α := ℤ) h2

/-- First theorem at `chBoolDGCat`: in its homotopy category `hC` the identity of `ℤ[t, t⁻¹]`
(`true`) is homotopic to `0` (`id = ds`), while the identity of `ℤ` with zero differential
(`false`) is not, as `d = 0` on `Map_1` there and `id ≠ 0`. -/
theorem chBoolDGCat_homotopy :
    EnrichedDGCategory.homotopyRel ℤ chBoolDGCat.α
        (𝟙 (EnrichedDGCategory.ZeroCycles.mk (k := ℤ) (C := chBoolDGCat.α) true))
        ⟨0, Submodule.zero_mem _⟩ ∧
      ¬ EnrichedDGCategory.homotopyRel ℤ chBoolDGCat.α
        (𝟙 (EnrichedDGCategory.ZeroCycles.mk (k := ℤ) (C := chBoolDGCat.α) false))
        ⟨0, Submodule.zero_mem _⟩ :=
  ⟨⟨laurentContraction, (laurentContraction_d.trans (sub_zero _).symm :)⟩,
    fun ⟨z, hz⟩ ↦ formalComplex_id_not_boundary z hz⟩

/-- Separation: `chBoolDGCat` has an object whose identity is not homotopic to `0`; at
`laurentDGCat` (one object, acyclic) every identity is homotopic to `0`. -/
theorem dgCat_separation :
    (∃ X : EnrichedDGCategory.ZeroCycles ℤ chBoolDGCat.α,
      ¬ EnrichedDGCategory.homotopyRel ℤ chBoolDGCat.α (𝟙 X) ⟨0, Submodule.zero_mem _⟩) ∧
    ∀ X : EnrichedDGCategory.ZeroCycles ℤ laurentDGCat.α,
      EnrichedDGCategory.homotopyRel ℤ laurentDGCat.α (𝟙 X) ⟨0, Submodule.zero_mem _⟩ :=
  ⟨⟨(EnrichedDGCategory.ZeroCycles.mk false), chBoolDGCat_homotopy.2⟩, fun _ ↦ ⟨(1 : ℤ), rfl⟩⟩

/-- The one-object dg category of `𝔽₂[t, t⁻¹]` on `Unit`: `𝔽₂` in every degree, `d_n = id` for
`n` odd, composition the product, identity `1`. -/
noncomputable abbrev laurentModTwoUnitDG : EnrichedDGCategory.{0} ℤ Unit where
  hom _ _ := laurentComplexOf (ZMod 2)
  comp _ _ _ _ := LinearMap.mul ℤ (ZMod 2)
  id _ := (1 : ZMod 2)
  leibniz := laurentOf_leibniz (ZMod 2)
  id_comp _ f := one_mul f
  comp_id _ g := mul_one g
  assoc _ _ _ _ _ _ _ _ _ _ h g f := mul_assoc h g f

/-- In `Cat_ℤ^dg` there is no morphism from `𝔽₂[t, t⁻¹]` to `ℤ[t, t⁻¹]` (one-object dg categories
on `Unit`): a dg functor sends `id = 1` to `1`, and a `ℤ`-linear map `𝔽₂ → ℤ` sends `1` to an
element `a` with `2a = 0`. (Reduction mod 2 is a morphism the other way between the same dg
algebras on `LaurentObj`: `reductionModTwoHom`.)
Catalogue: ht-def-category-of-differential-graded-categories-over-k. -/
theorem dgCat_isEmpty_hom_modTwo_laurent :
    IsEmpty ((@DGCat.mk ℤ _ Unit laurentModTwoUnitDG : DGCat.{0} ℤ) ⟶ (⟨Unit⟩ : DGCat.{0} ℤ)) :=
  ⟨fun F ↦ by
    let φ : ZMod 2 →ₗ[ℤ] ℤ :=
      ((@EnrichedDGFunctor.map ℤ _ Unit Unit laurentModTwoUnitDG laurent F () ()).f 0).hom
    have h1 : φ 1 = 1 := @EnrichedDGFunctor.map_id ℤ _ Unit Unit laurentModTwoUnitDG laurent F ()
    have h2 : φ (1 + 1) = φ 1 + φ 1 := map_add φ 1 1
    rw [show (1 + 1 : ZMod 2) = 0 from rfl, map_zero, h1] at h2
    norm_num at h2⟩

/-- A dg endofunctor of `ℤ[t, t⁻¹]` (the one-object dg category `laurent` on `Unit`) sends `tⁿ` to
`tⁿ` in every degree `n`. -/
theorem laurent_dgEndo_map_one (F : EnrichedDGFunctor ℤ Unit Unit) (n : ℤ) :
    ((F.map () ()).f n).hom (1 : ℤ) = (1 : ℤ) := by
  let a : ℤ → ℤ := fun n ↦ ((F.map () ()).f n).hom (1 : ℤ)
  show a n = 1
  have h0 : a 0 = 1 := F.map_id ()
  have hmul : ∀ p q : ℤ, a (p + q) = a p * a q := fun p q ↦ by
    have h : ((F.map () ()).f (p + q)).hom ((1 : ℤ) * 1) = a p * a q :=
      F.map_comp p q (p + q) rfl (1 : ℤ) (1 : ℤ)
    rw [mul_one] at h
    exact h
  have hD : laurentComplex.d 1 0 = 𝟙 _ :=
    if_pos (show (0 : ℤ) + 1 = 1 ∧ (1 : ℤ) % 2 = 1 by decide)
      (e := (0 : laurentComplex.X 1 ⟶ laurentComplex.X 0))
  have h1 : a 1 = 1 := by
    have h := congrArg (fun φ ↦ φ.hom (1 : ℤ)) ((F.map () ()).comm 1 0)
    change (laurentComplex.d 1 0).hom (((F.map () ()).f 1).hom (1 : ℤ)) =
      ((F.map () ()).f 0).hom ((laurentComplex.d 1 0).hom (1 : ℤ)) at h
    rw [hD, ModuleCat.hom_id, LinearMap.id_apply, LinearMap.id_apply] at h
    exact h.trans h0
  refine Int.induction_on n h0 (fun i ih ↦ ?_) (fun i ih ↦ ?_)
  · rw [hmul, ih, h1, mul_one]
  · have h := hmul (-(i : ℤ) - 1) 1
    rw [show -(i : ℤ) - 1 + 1 = -i by ring, ih, h1, mul_one] at h
    exact h.symm

/-- Every dg endofunctor of `ℤ[t, t⁻¹]` (the one-object dg category `laurent` on `Unit`) is the
identity dg functor. -/
theorem laurent_dgEndo_eq_id (F : EnrichedDGFunctor ℤ Unit Unit) :
    F = EnrichedDGFunctor.id Unit := by
  have h := laurent_dgEndo_map_one F
  obtain ⟨obj, map, map_id, map_comp⟩ := F
  obtain rfl : obj = fun X ↦ X := funext fun _ ↦ rfl
  obtain rfl : map = fun _ _ ↦ 𝟙 _ := by
    funext X Y
    cases X
    cases Y
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact (h n).trans rfl
  rfl

/-- In `Cat_ℤ^dg` the only endomorphism of `ℤ[t, t⁻¹]` (one object `()`, `d(t) = 1`) is the
identity: a dg functor fixes `1` in degree `0` (`α(id) = id`), hence `t` in degree `1` (it commutes
with `d₁ = id`), hence every `tⁿ` (it is multiplicative).
Catalogue: ht-def-category-of-differential-graded-categories-over-k. -/
theorem dgCat_end_laurent_eq_id (F : (⟨Unit⟩ : DGCat.{0} ℤ) ⟶ ⟨Unit⟩) : F = 𝟙 _ :=
  laurent_dgEndo_eq_id F

/-- In `C₀` of `Ch(ℤ)` the identity of `ℤ[t, t⁻¹]` is not the zero morphism, although it is a
boundary, `id = ds` (`laurentContraction_d`): the morphisms of `C₀` are cycles, not classes modulo
boundaries.
Catalogue: ht-def-underlying-ordinary-category-of-a-differential-graded-catego. -/
theorem underlying_laurentCh_id_ne_zero :
    𝟙 laurentChUnderlying ≠ ⟨0, Submodule.zero_mem _⟩ ∧
      ∃ z : (EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).X 1,
        ((EnrichedDGCategory.hom (self := chModZDG) laurentComplex laurentComplex).d 1 0).hom z =
          Subtype.val (𝟙 laurentChUnderlying) :=
  ⟨fun h ↦ chModZDG_separation (congrArg Subtype.val h),
    ⟨laurentContraction, laurentContraction_d⟩⟩

/-- Every endomorphism `f` of `ℤ[t, t⁻¹]` in `C₀` of `Ch(ℤ)` commutes with `d₁ : M₁ → M₀` (the
identity of `ℤ`), so its components on `M₁` and on `M₀` agree: as a cochain of `n ↦ M_{-n}`,
`f₋₁ ≫ d = d ≫ f₀`. This is the cycle condition `df = 0` read at one component. The degree-`0`
element `laurentChNonCycle` (`𝟙` on `M₁`, `0` on `M₀`) does not have it.
Catalogue: ht-def-underlying-ordinary-category-of-a-differential-graded-catego. -/
theorem underlying_laurentCh_hom_comm_d (f : laurentChUnderlying ⟶ laurentChUnderlying) :
    (f.1 : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 0).v (-1) (-1)
        (add_zero _) ≫ (cochainOf laurentComplex).d (-1) 0 =
      (cochainOf laurentComplex).d (-1) 0 ≫
        (f.1 : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 0).v 0 0
          (add_zero _) := by
  suffices H : ∀ x : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 0,
      δ 0 1 x = 0 → x.v (-1) (-1) (add_zero _) ≫ (cochainOf laurentComplex).d (-1) 0 =
        (cochainOf laurentComplex).d (-1) 0 ≫ x.v 0 0 (add_zero _) from
    H f.1 (LinearMap.mem_ker.1 f.2)
  intro x hx
  have h := congrArg (fun c : Cochain (cochainOf laurentComplex) (cochainOf laurentComplex) 1 ↦
    c.v (-1) 0 (by norm_num)) hx
  beta_reduce at h
  rw [δ_v (hnm := by norm_num) (q₁ := -1) (q₂ := 0) (hq₁ := by norm_num) (hq₂ := by norm_num),
    Cochain.zero_v, Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg,
    sub_eq_zero] at h
  exact h

/-- In every dg category, if `id_X = ds` for some `s ∈ Map(X, X)_1`, then every `n`-cycle
`f ∈ Map(X, Y)_n` satisfies `d(f ∘ s) = (-1)^n f`: the Leibniz rule with the sign `(-1)^p` of the
left factor, `df = 0`, and `f ∘ id_X = f`. The hypothesis holds at `ℤ[t, t⁻¹]` in `Ch(ℤ)`
(`laurentContraction_d`).
Catalogue: ht-def-differential-graded-category. -/
theorem d_comp_contraction {k : Type*} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    {X Y : C} (s : (EnrichedDGCategory.hom (k := k) X X).X 1)
    (hs : ((EnrichedDGCategory.hom (k := k) X X).d 1 0).hom s = EnrichedDGCategory.id (k := k) X)
    (n : ℤ) (f : (EnrichedDGCategory.hom (k := k) X Y).X n)
    (hf : ((EnrichedDGCategory.hom (k := k) X Y).d n (n - 1)).hom f = 0) :
    ((EnrichedDGCategory.hom (k := k) X Y).d (n + 1) n).hom
        (EnrichedDGCategory.comp (k := k) n 1 (n + 1) rfl f s) =
      n.negOnePow • f := by
  rw [EnrichedDGCategory.leibniz (k := k) n 1 (n + 1) (n - 1) 0 n rfl (by omega) (by norm_num)
    rfl, hf, LinearMap.map_zero₂, zero_add, hs, EnrichedDGCategory.comp_id]

end DifferentialGradedSanity
